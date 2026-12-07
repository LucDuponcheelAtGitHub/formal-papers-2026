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

public import Papers.arxiv_2601_07547.SwapClaimEight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swap Cross-Term Intersections and Claim 5

This module formalizes Appendix A.5 Claims 9, 9', 10, and 5 of Wentu Song, Kui Cai, and
Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution
Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Source correspondence

* Appendix A.5, Claim 9 (lines 2869–3015) and Claim 9' (lines 3020–3039):
  `claim_nine_inter_rightCross`, `claim_nine_inter_leftCross`,
  `claim_nine_leftDiag_sdiff_inter_cross`, `claim_nine'_inter_leftCross`,
  `claim_nine'_inter_rightCross`, `claim_nine'_rightDiag_sdiff_inter_cross`.
* Appendix A.5, Claim 10 (lines 3041–3139): `card_cross_left`, `card_cross_right`,
  `claim_ten_one_left`, `claim_ten_one_right`, `claim_ten_two`.
* Appendix A.5, Claim 5 (lines 1271–1285, 3141–3185): `omegaSet`, `claim_five_left`,
  `claim_five_right`, `claim_five_both`, `card_omega_union_cross_le`.

## Formalization Notes

* Claim 9 Part 2.1) (lines 2883–2885, 2960–2974) and Claim 9' Part 2.1) (lines 3033–3035):
  Claim 9 omits $\ell = \tau - 1$ when $\sigma_1 = 0$ (and Claim 9' omits $\ell = \tau + 2$ when
  $\sigma_2 = 0$). Also the footnote on line 2965 evaluates the Hamming distance as $3$ instead of
  $2$ when $x_{j_{\tau-1}} = x_{i_2}$, whereas $E^{j_{\tau-1}}_{j_{\tau-1}} \subseteq
  E^{i_1} \cup E^{i_2}$ yields `(leftDiagUnion \ (eSingle i₁ ∪ eSingle i₂)) ∩ C₁` bounded by
  $6q$, preserving Claim 5 verbatim.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Core Omega Set and Cross-Term Definitions -/

/-- The union $\Omega = \big(\bigcup_{\ell < \tau} E^{j_\ell}_{j_\ell}\big) \cup
\big(\bigcup_{\ell \ge \tau + 2} E^{j_\ell}_{j_\ell}\big) \cup (E^{i_1} \cup E^{i_2})$
from Claim 5. -/
noncomputable def omegaSet {n q m : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n)
    (j : Fin m → Fin n) (τ : Fin m) : Finset (Fin (n - 1) → Fin q) :=
  leftDiagUnion x x' j τ ∪ rightDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂)

theorem omegaSet_def {n q m : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n)
    (j : Fin m → Fin n) (τ : Fin m) :
    omegaSet x x' i₁ i₂ j τ =
      leftDiagUnion x x' j τ ∪ rightDiagUnion x x' j τ ∪
        (eSingle x x' i₁ ∪ eSingle x x' i₂) := by
  rfl

@[simp, grind =]
theorem mem_omegaSet {n q m : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    {j : Fin m → Fin n} {τ : Fin m} {v : Fin (n - 1) → Fin q} :
    v ∈ omegaSet x x' i₁ i₂ j τ ↔
      v ∈ leftDiagUnion x x' j τ ∨ v ∈ rightDiagUnion x x' j τ ∨
        v ∈ eSingle x x' i₁ ∪ eSingle x x' i₂ := by
  simp [omegaSet_def]


section
variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma hammingDist_eq_sum_of_agree {N Q : ℕ} (v w : Fin N → Fin Q)
    (S : Finset (Fin N)) (hout : ∀ k ∉ S, v k = w k) :
    hammingDist v w = ∑ k ∈ S, if v k ≠ w k then 1 else 0 := by
  rw [hammingDist, Finset.card_filter]
  exact (Finset.sum_subset (Finset.subset_univ S)
    fun k _ hk ↦ ite_eq_right_iff.mpr fun hn ↦ absurd (hout k hk) hn).symm

private lemma hammingDist_eq3 {N Q : ℕ} (v w : Fin N → Fin Q)
    {k₀ p₁ p₂ : Fin N} (hk₀1 : k₀ ≠ p₁) (hk₀2 : k₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    (hout : ∀ k ∉ ({k₀, p₁, p₂} : Finset (Fin N)), v k = w k) :
    hammingDist v w =
      (if v k₀ ≠ w k₀ then 1 else 0) + (if v p₁ ≠ w p₁ then 1 else 0) +
        (if v p₂ ≠ w p₂ then 1 else 0) := by
  rw [hammingDist_eq_sum_of_agree v w {k₀, p₁, p₂} hout,
    Finset.sum_insert (by simp [hk₀1, hk₀2]), Finset.sum_pair hp12]
  omega

private lemma hammingDist_eq4 {N Q : ℕ} (v w : Fin N → Fin Q)
    {k k₀ p₁ p₂ : Fin N} (hk0 : k ≠ k₀) (hk1 : k ≠ p₁) (hk2 : k ≠ p₂)
    (hk₀1 : k₀ ≠ p₁) (hk₀2 : k₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    (hout : ∀ r ∉ ({k, k₀, p₁, p₂} : Finset (Fin N)), v r = w r) :
    hammingDist v w =
      (if v k ≠ w k then 1 else 0) + (if v k₀ ≠ w k₀ then 1 else 0) +
        (if v p₁ ≠ w p₁ then 1 else 0) + (if v p₂ ≠ w p₂ then 1 else 0) := by
  rw [hammingDist_eq_sum_of_agree v w {k, k₀, p₁, p₂} hout,
    Finset.sum_insert (by simp [hk0, hk1, hk2]),
    Finset.sum_insert (by simp [hk₀1, hk₀2]), Finset.sum_pair hp12]
  omega


private lemma deleteAt_lt {n q : ℕ} (w : Fin n → Fin q) (d : Fin n) (k : Fin (n - 1))
    (h : k.val < d.val) : TauCeti.deleteAt w d k = w ⟨k.val, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]; congr 1; exact Fin.ext (Fin.deleteIdx_of_lt h)

private lemma deleteAt_ge {n q : ℕ} (w : Fin n → Fin q) (d : Fin n) (k : Fin (n - 1))
    (h : d.val ≤ k.val) : TauCeti.deleteAt w d k = w ⟨k.val + 1, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]; congr 1; exact Fin.ext (Fin.deleteIdx_of_ge h)


private lemma card_inter_le_of_dist {N q : ℕ} (hq : 2 ≤ q) {u u' : Fin N → Fin q}
    {A B : Finset (Fin N → Fin q)}
    (hA : A ⊆ subBallFinset 2 u) (hB : B ⊆ subBallFinset 2 u') :
    (3 ≤ hammingDist u u' → (A ∩ B).card ≤ 6 * q - 6) ∧
    (4 ≤ hammingDist u u' → (A ∩ B).card ≤ 6) ∧
    (5 ≤ hammingDist u u' → Disjoint A B) := by
  have hsub : A ∩ B ⊆ subBallInter 2 u u' := fun v hv ↦
    mem_subBallInter.mpr ⟨mem_subBallFinset.mp (hA (mem_inter.mp hv).1),
      mem_subBallFinset.mp (hB (mem_inter.mp hv).2)⟩
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_, fun h5 ↦ ?_⟩
  · have hc := (card_le_card hsub).trans (lem_sub_int_size 2 rfl (by omega)).le
    split_ifs at hc with hle
    · rcases show hammingDist u u' = 3 ∨ hammingDist u u' = 4 by omega with h | h <;> rw [h] at hc
      · rwa [xi_three_two hq] at hc
      · rw [xi_four_two] at hc; omega
    · omega
  · have hc := (card_le_card hsub).trans (lem_sub_int_size 2 rfl (by omega)).le
    split_ifs at hc with hle
    · have : hammingDist u u' = 4 := by omega
      rwa [this, xi_four_two] at hc
    · omega
  · exact disjoint_iff_inter_eq_empty.mpr
      (subset_empty.mp (hsub.trans (subBallInter_eq_empty_of_gt rfl h5).subset))


/-! ### Claim 9, Repaired Omission, and Claim 9' -/

private lemma dist_diag_right_self (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) (h2 : τ.val + 2 < m) :
    hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x (j ⟨τ.val + 2, h2⟩)) =
      τ.val + 2 - ℓ.val := by
  have hmono := (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
  have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
    (r₁ := ℓ) (r₂ := ⟨τ.val + 2, h2⟩) (p₁ := j ℓ) (p₂ := j ⟨τ.val + 2, h2⟩)
    (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
    (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by dsimp; omega))) le_rfl
  dsimp at h; omega

private lemma runEPair_leftCross_sub (_ : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ'.val + 2 < m') :
    runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) =
      ePair x x' (j ⟨τ.val - 1, by omega⟩) (j' ⟨τ'.val + 2, h2⟩) := by
  rw [runEPair_of_bounds x x' j j' (by omega)]
  simp [show ((τ.val : ℤ) - 1).toNat = τ.val - 1 by omega,
    show ((τ'.val : ℤ) + 2).toNat = τ'.val + 2 by omega]

private lemma runEPair_rightCross_sub (_ : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : τ.val + 2 < m) (h2 : 1 ≤ τ'.val) :
    runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) =
      ePair x x' (j ⟨τ.val + 2, h1⟩) (j' ⟨τ'.val - 1, by omega⟩) := by
  rw [runEPair_of_bounds x x' j j' (by omega)]
  simp [show ((τ.val : ℤ) + 2).toNat = τ.val + 2 by omega,
    show ((τ'.val : ℤ) - 1).toNat = τ'.val - 1 by omega]

private lemma dist_xp_left_to_tau2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) (h2 : τ'.val + 2 < m') :
    hammingDist (TauCeti.deleteAt x' (j ℓ)) (TauCeti.deleteAt x' (j' ⟨τ'.val + 2, h2⟩)) =
      τ'.val + 2 - runIndex x' (j ℓ) := by
  have hmono' := (isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right).1
  have h := hammingDist_deleteAt_self_eq_natAbs x' (j ℓ) (j' ⟨τ'.val + 2, h2⟩)
  rw [hs.isRunEndpoints_right.runIndex_eq ⟨τ'.val + 2, h2⟩] at h
  have hjℓ_lt_i1 : j ℓ < i₁ := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr hℓ)
  have hi1_lt_j' : i₁ < j' ⟨τ'.val + 2, h2⟩ := by
    rw [← hs.end_eq_i1_right]; exact hmono' (Fin.mk_lt_mk.mpr (by omega))
  have hm := mono_runIndex x' (le_of_lt (lt_trans hjℓ_lt_i1 hi1_lt_j'))
  rw [hs.isRunEndpoints_right.runIndex_eq ⟨τ'.val + 2, h2⟩] at hm; dsimp at h hm ⊢; omega

private lemma runIndex_xp_prev_of_sigma1_zero (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : sigma1 j τ = 0) (hτ : 1 ≤ τ.val) (hx : x (j ⟨τ.val - 1, by omega⟩) ≠ x i₂) :
    runIndex x' (j ⟨τ.val - 1, by omega⟩) + 1 = τ'.val := by
  let prev : Fin n := j ⟨τ.val - 1, by omega⟩
  have hprev_lt : prev.val + 1 = i₁.val := by
    have h1 := hs.prev_lt_left hτ; rw [sigma1_of_pos j hτ, hs.end_eq_i1_left] at hσ₁
    change prev.val < i₁.val at h1; omega
  obtain ⟨heq_lt, _, ⟨hb_xp, _⟩, _⟩ := form_x_xp_1 hs
  have hprev_end : prev ∈ runEndpoints x' := mem_runEndpoints.mpr fun h1 ↦ by
    rw [show (⟨prev.val + 1, h1⟩ : Fin n) = i₁ from Fin.ext hprev_lt,
      heq_lt prev (by omega), hb_xp]; exact hx
  have hf : (runEndpoints x').filter (fun e ↦ e < i₁) =
      insert prev ((runEndpoints x').filter (fun e ↦ e < prev)) := by
    ext e; simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨he, hlt⟩ ↦ by
      rcases eq_or_lt_of_le (show e.val ≤ prev.val by have : e.val < i₁.val := hlt; omega) with
        heq | hlt'
      exacts [Or.inl (Fin.ext heq), Or.inr ⟨he, Fin.lt_def.mpr hlt'⟩],
      by rintro (rfl | ⟨he, hlt⟩)
         exacts [⟨hprev_end, Fin.lt_def.mpr (by omega)⟩,
           ⟨he, lt_trans hlt (Fin.lt_def.mpr (by omega))⟩]⟩
  have hτ'_eq : τ'.val = runIndex x' i₁ := by
    rw [← hs.end_eq_i1_right, hs.isRunEndpoints_right.runIndex_eq τ']
  rw [hτ'_eq, runIndex_def x' i₁, hf, card_insert_of_notMem (by simp), runIndex_def, add_comm]

/-- Claim 9 (right cross term $C_2 = E^{j_{\tau+2}}_{j'_{\tau'-1}}$): for all $\ell < \tau$,
$|E^{j_\ell}_{j_\ell} \cap C_2|$ is $\le 6q - 6$ for $\ell = \tau - 1$, $\le 6$ for
$\ell = \tau - 2$, and $0$ for $\ell + 3 \le \tau$. -/
theorem claim_nine_inter_rightCross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) :
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    (ℓ.val + 1 = τ.val → (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6 * q - 6) ∧
    (ℓ.val + 2 = τ.val → (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6) ∧
    (ℓ.val + 3 ≤ τ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₂) := by
  intro C₂
  by_cases hb : τ.val + 2 < m ∧ 1 ≤ τ'.val
  · have hA : ePair x x' (j ℓ) (j ℓ) ⊆ subBallFinset 2 (TauCeti.deleteAt x (j ℓ)) :=
      fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).1
    have hB : C₂ ⊆ subBallFinset 2 (TauCeti.deleteAt x (j ⟨τ.val + 2, hb.1⟩)) := by
      dsimp [C₂]; rw [runEPair_rightCross_sub hs hb.1 hb.2]
      exact fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).1
    have hcard := card_inter_le_of_dist hs.swap.two_le_q hA hB
    rw [dist_diag_right_self hs hℓ hb.1] at hcard
    exact ⟨fun h ↦ hcard.1 (by omega), fun h ↦ hcard.2.1 (by omega), fun h ↦ hcard.2.2 (by omega)⟩
  · have hC : C₂ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega); simp [hC]

/-- Claim 9 & Repaired Omission (left cross term $C_1 = E^{j_{\tau-1}}_{j'_{\tau'+2}}$):
bounds for $\ell < \tau$ including the repaired $\ell = \tau - 1$ boundary when $\sigma_1 = 0$. -/
theorem claim_nine_inter_leftCross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) :
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    (0 < sigma1 j τ →
      (ℓ.val + 1 = τ.val → (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6) ∧
      (ℓ.val + 2 ≤ τ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₁)) ∧
    (sigma1 j τ = 0 →
      (ℓ.val + 1 = τ.val →
        Disjoint (ePair x x' (j ℓ) (j ℓ) \ (eSingle x x' i₁ ∪ eSingle x x' i₂)) C₁ ∧
          (∀ h1 : 1 ≤ τ.val, x (j ⟨τ.val - 1, by omega⟩) ≠ x i₂ →
            (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6 * q - 6)) ∧
      (ℓ.val + 2 = τ.val → (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6 * q - 6) ∧
      (ℓ.val + 3 = τ.val → (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6) ∧
      (ℓ.val + 4 ≤ τ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₁)) := by
  intro C₁
  by_cases hb : 1 ≤ τ.val ∧ τ'.val + 2 < m'
  · have hA : ePair x x' (j ℓ) (j ℓ) ⊆ subBallFinset 2 (TauCeti.deleteAt x' (j ℓ)) :=
      fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).2
    have hB : C₁ ⊆ subBallFinset 2 (TauCeti.deleteAt x' (j' ⟨τ'.val + 2, hb.2⟩)) := by
      dsimp [C₁]; rw [runEPair_leftCross_sub hs hb.1 hb.2]
      exact fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).2
    have hcard := card_inter_le_of_dist hs.swap.two_le_q hA hB
    rw [dist_xp_left_to_tau2 hs hℓ hb.2] at hcard
    refine ⟨fun hσ ↦ ?_, fun hσ0 ↦ ?_⟩
    · obtain ⟨hτ', hidx⟩ := hs.runIndex_xp_left.1 hσ; rw [hidx ℓ hℓ, hτ'] at hcard
      exact ⟨fun h ↦ hcard.2.1 (by omega), fun h ↦ hcard.2.2 (by omega)⟩
    · obtain ⟨hτ', hidx⟩ := hs.runIndex_xp_left.2 hσ0 hb.1
      refine ⟨fun h1 ↦ ⟨?_, fun _ hx ↦ ?_⟩, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩
      · have hℓ_eq : ℓ = ⟨τ.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hℓ_eq, sdiff_eq_empty_iff_subset.mpr (claim_eight_two_one hs hσ0 hb.1)]
        exact disjoint_empty_left _
      · have hℓ_eq : ℓ = ⟨τ.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi := runIndex_xp_prev_of_sigma1_zero hs hσ0 hb.1 hx
        rw [hℓ_eq]; rw [hℓ_eq] at hcard; exact hcard.1 (by omega)
      · rw [hidx ℓ (by omega)] at hcard; exact hcard.1 (by omega)
      · rw [hidx ℓ (by omega)] at hcard; exact hcard.2.1 (by omega)
      · rw [hidx ℓ (by omega)] at hcard; exact hcard.2.2 (by omega)
  · have hC : C₁ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega); simp [hC]

/-- Claim 9 (union form): `leftDiagUnion \ (eSingle i₁ ∪ eSingle i₂)` intersects $C_1$ in at most
$6q$ elements, and `leftDiagUnion` intersects $C_2$ in at most $6q$ elements. -/
theorem claim_nine_leftDiag_sdiff_inter_cross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    ((leftDiagUnion x x' j τ \ M) ∩ C₁).card ≤ 6 * q ∧
      (leftDiagUnion x x' j τ ∩ C₂).card ≤ 6 * q := by
  intro M C₁ C₂; have hq := hs.swap.two_le_q
  let S (k : ℕ) (B : Finset (Fin (n - 1) → Fin q)) :=
    if hk : k ≤ τ.val then ePair x x' (j ⟨τ.val - k, by omega⟩) (j ⟨τ.val - k, by omega⟩) ∩ B
    else ∅
  have hS_mem : ∀ {k : ℕ} (hk : k ≤ τ.val) {B} {ℓ : Fin m} {v}, ℓ.val + k = τ.val →
      v ∈ ePair x x' (j ℓ) (j ℓ) → v ∈ B → v ∈ S k B := fun {k} hk {B ℓ v} hlk hv hb ↦ by
    dsimp [S]; rw [dite_eq_left hk]; refine mem_inter.mpr ⟨?_, hb⟩
    rwa [show (⟨τ.val - k, by omega⟩ : Fin m) = ℓ from Fin.ext (by dsimp; omega)]
  refine ⟨?_, ?_⟩
  · by_cases hσ : 0 < sigma1 j τ
    · have hsub : (leftDiagUnion x x' j τ \ M) ∩ C₁ ⊆ S 1 C₁ := fun v hv ↦ by
        obtain ⟨hvL, hvC⟩ := mem_inter.mp hv
        obtain ⟨ℓ, hℓ, hv_ℓ⟩ := mem_leftDiagUnion.mp (mem_sdiff.mp hvL).1
        by_cases h2 : ℓ.val + 2 ≤ τ.val
        · exact False.elim
            (disjoint_left.mp (((claim_nine_inter_leftCross hs hℓ).1 hσ).2 h2) hv_ℓ hvC)
        · exact hS_mem (by omega) (by omega) hv_ℓ hvC
      have hc1 : (S 1 C₁).card ≤ 6 := by
        dsimp [S]; split_ifs with h1
        · exact ((claim_nine_inter_leftCross hs (ℓ := ⟨τ.val - 1, by omega⟩)
            (by dsimp; omega)).1 hσ).1 (by dsimp; omega)
        · simp
      exact (card_le_card hsub).trans (hc1.trans (by omega))
    · have hσ0 : sigma1 j τ = 0 := by omega
      have hsub : (leftDiagUnion x x' j τ \ M) ∩ C₁ ⊆ S 2 C₁ ∪ S 3 C₁ := fun v hv ↦ by
        obtain ⟨hvL, hvC⟩ := mem_inter.mp hv; obtain ⟨hv_u, hv_nm⟩ := mem_sdiff.mp hvL
        obtain ⟨ℓ, hℓ, hv_ℓ⟩ := mem_leftDiagUnion.mp hv_u
        by_cases h1 : ℓ.val + 1 = τ.val
        · exact False.elim (disjoint_left.mp
            (((claim_nine_inter_leftCross hs hℓ).2 hσ0).1 h1).1 (mem_sdiff.mpr ⟨hv_ℓ, hv_nm⟩) hvC)
        · by_cases h4 : ℓ.val + 4 ≤ τ.val
          · exact False.elim (disjoint_left.mp
              (((claim_nine_inter_leftCross hs hℓ).2 hσ0).2.2.2 h4) hv_ℓ hvC)
          · rcases show ℓ.val + 2 = τ.val ∨ ℓ.val + 3 = τ.val by omega with ha | ha
            · exact mem_union_left _ (hS_mem (by omega) ha hv_ℓ hvC)
            · exact mem_union_right _ (hS_mem (by omega) ha hv_ℓ hvC)
      have hc2 : (S 2 C₁).card ≤ 6 * q - 6 := by
        dsimp [S]; split_ifs with h2
        · exact (((claim_nine_inter_leftCross hs (ℓ := ⟨τ.val - 2, by omega⟩)
            (by dsimp; omega)).2 hσ0).2.1 (by dsimp; omega))
        · simp
      have hc3 : (S 3 C₁).card ≤ 6 := by
        dsimp [S]; split_ifs with h3
        · exact (((claim_nine_inter_leftCross hs (ℓ := ⟨τ.val - 3, by omega⟩)
            (by dsimp; omega)).2 hσ0).2.2.1 (by dsimp; omega))
        · simp
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  · have hsub : leftDiagUnion x x' j τ ∩ C₂ ⊆ S 1 C₂ ∪ S 2 C₂ := fun v hv ↦ by
      obtain ⟨hvL, hvC⟩ := mem_inter.mp hv; obtain ⟨ℓ, hℓ, hv_ℓ⟩ := mem_leftDiagUnion.mp hvL
      by_cases h3 : ℓ.val + 3 ≤ τ.val
      · exact False.elim (disjoint_left.mp ((claim_nine_inter_rightCross hs hℓ).2.2 h3) hv_ℓ hvC)
      · rcases show ℓ.val + 1 = τ.val ∨ ℓ.val + 2 = τ.val by omega with ha | ha
        · exact mem_union_left _ (hS_mem (by omega) ha hv_ℓ hvC)
        · exact mem_union_right _ (hS_mem (by omega) ha hv_ℓ hvC)
    have hc1 : (S 1 C₂).card ≤ 6 * q - 6 := by
      dsimp [S]; split_ifs with h1
      · exact (claim_nine_inter_rightCross hs (ℓ := ⟨τ.val - 1, by omega⟩)
          (by dsimp; omega)).1 (by dsimp; omega)
      · simp
    have hc2 : (S 2 C₂).card ≤ 6 := by
      dsimp [S]; split_ifs with h2
      · exact (claim_nine_inter_rightCross hs (ℓ := ⟨τ.val - 2, by omega⟩)
          (by dsimp; omega)).2.1 (by dsimp; omega)
      · simp
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

private lemma revWord_cross_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    runEPair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left)
        (revRunEnd hs.isRunEndpoints_right)
        ((((⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val : ℤ)) - 1)
        ((((⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ : Fin m').val : ℤ)) + 2) =
      (runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)).map
        (revWordEquiv (n - 1) q).toEmbedding := by
  dsimp only
  rw [show ((m - 2 - τ.val : ℕ) : ℤ) - 1 = (m : ℤ) - 1 - ((τ.val : ℤ) + 2) by
      have := hs.tau_succ_lt_left; omega,
    show ((m' - 2 - τ'.val : ℕ) : ℤ) + 2 = (m' : ℤ) - 1 - ((τ'.val : ℤ) - 1) by
      have := hs.tau_succ_lt_right; omega]
  exact runEPair_revWord hs.isRunEndpoints_left hs.isRunEndpoints_right _ _

private lemma revWord_cross_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    runEPair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left)
        (revRunEnd hs.isRunEndpoints_right)
        ((((⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val : ℤ)) + 2)
        ((((⟨m' - 2 - τ'.val, by have := hs.tau_succ_lt_right; omega⟩ : Fin m').val : ℤ)) - 1) =
      (runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)).map
        (revWordEquiv (n - 1) q).toEmbedding := by
  dsimp only
  rw [show ((m - 2 - τ.val : ℕ) : ℤ) + 2 = (m : ℤ) - 1 - ((τ.val : ℤ) - 1) by
      have := hs.tau_succ_lt_left; omega,
    show ((m' - 2 - τ'.val : ℕ) : ℤ) - 1 = (m' : ℤ) - 1 - ((τ'.val : ℤ) + 2) by
      have := hs.tau_succ_lt_right; omega]
  exact runEPair_revWord hs.isRunEndpoints_left hs.isRunEndpoints_right _ _

/-- Claim 9' (left cross term $C_1 = E^{j_{\tau-1}}_{j'_{\tau'+2}}$): for all $\ell \ge \tau + 2$,
$|E^{j_\ell}_{j_\ell} \cap C_1|$ is $\le 6q - 6$ for $\ell = \tau + 2$, $\le 6$ for
$\ell = \tau + 3$, and $0$ for $\tau + 4 \le \ell$. -/
theorem claim_nine'_inter_leftCross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 2 ≤ ℓ.val) :
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    (ℓ.val = τ.val + 2 → (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6 * q - 6) ∧
    (ℓ.val = τ.val + 3 → (ePair x x' (j ℓ) (j ℓ) ∩ C₁).card ≤ 6) ∧
    (τ.val + 4 ≤ ℓ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₁) := by
  have hc := claim_nine_inter_rightCross hs.rev (ℓ := ℓ.rev)
    (by rw [Fin.val_rev]; have := ℓ.isLt; dsimp; omega)
  dsimp only at hc
  rw [hs.ePair_diag_revWord_of_ge hℓ, revWord_cross_right hs, ← map_inter, card_map,
    disjoint_map] at hc
  have hlen : (ℓ.rev.val + 1 = m - 2 - τ.val ↔ ℓ.val = τ.val + 2) ∧
      (ℓ.rev.val + 2 = m - 2 - τ.val ↔ ℓ.val = τ.val + 3) ∧
      (ℓ.rev.val + 3 ≤ m - 2 - τ.val ↔ τ.val + 4 ≤ ℓ.val) := by
    rw [Fin.val_rev]; have := ℓ.isLt; have := hs.tau_succ_lt_left; omega
  exact ⟨fun h ↦ hc.1 (hlen.1.mpr h), fun h ↦ hc.2.1 (hlen.2.1.mpr h),
    fun h ↦ hc.2.2 (hlen.2.2.mpr h)⟩

private lemma revRunEnd_prev_eq_cond (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) (h2 : τ.val + 2 < m) :
    let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
    have : 1 ≤ τr.val := by dsimp [τr]; omega
    revWord x (revRunEnd hs.isRunEndpoints_left ⟨τr.val - 1, by omega⟩) = revWord x i₁.rev ↔
      x (j ⟨τ.val + 2, h2⟩) = x i₁ := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hτ1 := hs.tau_succ_lt_left; have hs2 := (eq_seqx_form hs).2.1; rw [hσ₂, add_zero] at hs2
  have hmono := (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
  have hconst := (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).2.2.1
  have hlt12 : (j ⟨τ.val + 1, hτ1⟩).val < (j ⟨τ.val + 2, h2⟩).val :=
    hmono (Fin.mk_lt_mk.mpr (by omega))
  have hi2_succ : i₂.val + 1 < n := hs.i2_succ_lt h2
  have hrev_eq : revRunEnd hs.isRunEndpoints_left ⟨τr.val - 1, by omega⟩ =
      (⟨i₂.val + 1, hi2_succ⟩ : Fin n).rev := by
    ext; rw [val_revRunEnd_of_lt hs.isRunEndpoints_left (by dsimp [τr]; omega), Fin.val_rev]
    rw [show (⟨m - 2 - (⟨τr.val - 1, by omega⟩ : Fin m).val, by omega⟩ : Fin m) =
      ⟨τ.val + 1, hτ1⟩ from Fin.ext (by dsimp [τr]; omega), hs2]
    change n - 2 - i₂.val = n - (i₂.val + 1 + 1); omega
  have hx_eq : x ⟨i₂.val + 1, hi2_succ⟩ = x (j ⟨τ.val + 2, h2⟩) :=
    hconst ⟨τ.val + 2, h2⟩ _ (j ⟨τ.val + 2, h2⟩)
      (fun _ ↦ Fin.lt_def.mpr (by
        rw [show (⟨(⟨τ.val + 2, h2⟩ : Fin m).val - 1, by omega⟩ : Fin m) = ⟨τ.val + 1, hτ1⟩ from
          Fin.ext rfl]; change (j ⟨τ.val + 1, hτ1⟩).val < i₂.val + 1; omega))
      (Fin.le_iff_val_le_val.mpr (by change i₂.val + 1 ≤ (j ⟨τ.val + 2, h2⟩).val; omega))
      (fun _ ↦ hlt12) le_rfl
  dsimp only; rw [hrev_eq, revWord_apply, revWord_apply, Fin.rev_rev, Fin.rev_rev, hx_eq]

/-- Claim 9' & Repaired Omission (right cross term $C_2 = E^{j_{\tau+2}}_{j'_{\tau'-1}}$):
bounds for $\ell \ge \tau + 2$ including the repaired $\ell = \tau + 2$ boundary when
$\sigma_2 = 0$. -/
theorem claim_nine'_inter_rightCross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 2 ≤ ℓ.val) :
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    (0 < sigma2 j τ →
      (ℓ.val = τ.val + 2 → (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6) ∧
      (τ.val + 3 ≤ ℓ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₂)) ∧
    (sigma2 j τ = 0 →
      (ℓ.val = τ.val + 2 →
        Disjoint (ePair x x' (j ℓ) (j ℓ) \ (eSingle x x' i₁ ∪ eSingle x x' i₂)) C₂ ∧
          (∀ h2 : τ.val + 2 < m, x (j ⟨τ.val + 2, h2⟩) ≠ x i₁ →
            (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6 * q - 6)) ∧
      (ℓ.val = τ.val + 3 → (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6 * q - 6) ∧
      (ℓ.val = τ.val + 4 → (ePair x x' (j ℓ) (j ℓ) ∩ C₂).card ≤ 6) ∧
      (τ.val + 5 ≤ ℓ.val → Disjoint (ePair x x' (j ℓ) (j ℓ)) C₂)) := by
  have hc := claim_nine_inter_leftCross hs.rev (ℓ := ℓ.rev)
    (by rw [Fin.val_rev]; have := ℓ.isLt; dsimp; omega)
  dsimp only at hc
  rw [hs.sigma1_rev_left, hs.ePair_diag_revWord_of_ge hℓ, revWord_cross_left hs,
    eSingle_revWord, eSingle_revWord, union_comm, ← map_union, ← map_sdiff, ← map_inter,
    card_map] at hc
  simp_rw [disjoint_map] at hc
  have hlen : ∀ k : ℕ, (ℓ.rev.val + k = m - 2 - τ.val ↔ ℓ.val = τ.val + (k + 1)) ∧
      (ℓ.rev.val + k ≤ m - 2 - τ.val ↔ τ.val + (k + 1) ≤ ℓ.val) := fun k ↦ by
    rw [Fin.val_rev]; have := ℓ.isLt; have := hs.tau_succ_lt_left; omega
  refine ⟨fun hσ ↦ ⟨fun h ↦ (hc.1 hσ).1 ((hlen 1).1.mpr h),
      fun h ↦ (hc.1 hσ).2 ((hlen 2).2.mpr h)⟩,
    fun hσ0 ↦ ⟨fun h ↦ ⟨((hc.2 hσ0).1 ((hlen 1).1.mpr h)).1, fun hτ2 hx ↦ ?_⟩,
      fun h ↦ (hc.2 hσ0).2.1 ((hlen 2).1.mpr h), fun h ↦ (hc.2 hσ0).2.2.1 ((hlen 3).1.mpr h),
      fun h ↦ (hc.2 hσ0).2.2.2 ((hlen 4).2.mpr h)⟩⟩
  have hcond := revRunEnd_prev_eq_cond hs hσ0 hτ2; dsimp only at hcond
  exact ((hc.2 hσ0).1 ((hlen 1).1.mpr h)).2 (by have := hs.tau_succ_lt_left; omega)
    (fun heq ↦ hx (hcond.mp heq))

/-- Claim 9' (union form): `rightDiagUnion` intersects $C_1$ in at most $6q$ elements, and
`rightDiagUnion \ (eSingle i₁ ∪ eSingle i₂)` intersects $C_2$ in at most $6q$ elements. -/
theorem claim_nine'_rightDiag_sdiff_inter_cross (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    (rightDiagUnion x x' j τ ∩ C₁).card ≤ 6 * q ∧
      ((rightDiagUnion x x' j τ \ M) ∩ C₂).card ≤ 6 * q := by
  have hc := claim_nine_leftDiag_sdiff_inter_cross hs.rev; dsimp only at hc
  rw [hs.leftDiagUnion_revWord, eSingle_revWord, eSingle_revWord, union_comm, ← map_union,
    ← map_sdiff, revWord_cross_left hs, revWord_cross_right hs, ← map_inter, ← map_inter,
    card_map, card_map] at hc
  exact ⟨hc.2, hc.1⟩

end

/-! ### Claim 10 and Claim 5: Cross-Term Cardinalities, Intersections, and Union Bounds -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma omegaSet_revWord (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    omegaSet (revWord x) (revWord x') i₂.rev i₁.rev (revRunEnd hs.isRunEndpoints_left)
        ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ =
      (omegaSet x x' i₁ i₂ j τ).map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [omegaSet_def, omegaSet_def, hs.leftDiagUnion_revWord, hs.rightDiagUnion_revWord,
    eSingle_revWord, eSingle_revWord, ← map_union, ← map_union, ← map_union,
    union_comm (rightDiagUnion x x' j τ), union_comm (eSingle x x' i₂)]

private lemma card_cross_aux (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ'.val + 2 < m') :
    3 ≤ n ∧
      (runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)).card = xi q (n - 1) 2 2 := by
  have hj0 : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hs.prev_lt_left h1
  have hj2 : i₂.val < (j' ⟨τ'.val + 2, h2⟩).val := lt_of_le_of_lt
    (hs.i2_le_succ_right hs.tau_succ_lt_right)
    ((isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right).1 (Fin.mk_lt_mk.mpr (by omega)))
  have hn : 3 ≤ n := by have := hs.swap.consec; have := (j' ⟨τ'.val + 2, h2⟩).isLt; omega
  have hd : hammingDist (TauCeti.deleteAt x (j ⟨τ.val - 1, by omega⟩))
      (TauCeti.deleteAt x' (j' ⟨τ'.val + 2, h2⟩)) = 2 := by
    rw [rem_dst_subseq_right hs (ℓ := ⟨τ.val - 1, by omega⟩) (ℓ' := ⟨τ'.val + 2, h2⟩)
      (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  refine ⟨hn, ?_⟩
  rw [runEPair_leftCross_sub hs h1 h2, ePair_def]
  exact lem_sub_int_size_of_le hd (by decide) (by decide)

/-- Claim 10 prep (left cross term): when $1 \le \tau$ and $\tau' + 2 < m'$ ($0$-based),
$|C_1| = \xi^{q,n-1}_{2,2} = 2(q - 1)n + q^2 - 6q + 6$. -/
theorem card_cross_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ'.val + 2 < m') :
    (runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)).card = xi q (n - 1) 2 2 ∧
      ((runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)).card : ℤ) =
        2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 6 * (q : ℤ) + 6 := by
  obtain ⟨hn, hc⟩ := card_cross_aux hs h1 h2
  exact ⟨hc, by rw [hc, xi_two_two_int hs.swap.two_le_q hn]⟩

/-- Claim 10 prep (right cross term): when $\tau + 2 < m$ and $1 \le \tau'$ ($0$-based),
$|C_2| = \xi^{q,n-1}_{2,2} = 2(q - 1)n + q^2 - 6q + 6$. -/
theorem card_cross_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : τ.val + 2 < m) (h2 : 1 ≤ τ'.val) :
    (runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)).card = xi q (n - 1) 2 2 ∧
      ((runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)).card : ℤ) =
        2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 6 * (q : ℤ) + 6 := by
  have := hs.tau_succ_lt_left; have := hs.tau_succ_lt_right
  have hc := card_cross_left hs.rev (by dsimp; omega) (by dsimp; omega)
  rwa [revWord_cross_left hs, card_map] at hc

private lemma count_pairs_one_outside_agree {N q : ℕ} (hq : 2 ≤ q)
    (u : Fin N → Fin q) {p₁ p₂ : Fin N} (hp12 : p₁ < p₂) (a b d₁ d₂ : Fin q)
    (hda : d₁ ≠ a) (k₀ : Fin N) (hk01 : k₀ ≠ p₁) (hk02 : k₀ ≠ p₂)
    (huk : u k₀ = b) (hab : a ≠ b) :
    ((Finset.univ.filter fun v : Fin N → Fin q ↦
        (∀ k ∉ ({p₁, p₂} : Finset (Fin N)), v k = u k) ∨
          ((Finset.univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ u k)).card = 1 ∧
            ((v p₁ = a ∧ v p₂ = a) ∨ (v p₁ = d₁ ∧ v p₂ = d₂)) ∧
          (v p₁ = d₁ ∧ v p₂ = d₂ → True) ∧
          (v p₁ = a ∧ v p₂ = a →
            ∀ r ∉ ({p₁, p₂} : Finset (Fin N)), r ≠ k₀ → v r = u r) ∧
          (v p₁ = a ∧ v p₂ = a → v k₀ = a)).card : ℤ) =
      ((q : ℤ) - 1) * ((N : ℤ) + 1) + (q : ℤ) ^ 2 - 3 * (q : ℤ) + 4 := by
  let S₁₂ : Finset (Fin N) := {p₁, p₂}
  let A₀ := Finset.univ.filter fun v : Fin N → Fin q ↦ ∀ k ∉ S₁₂, v k = u k
  let A₁ := Finset.univ.filter fun v : Fin N → Fin q ↦
    ((univ \ S₁₂).filter (fun k ↦ v k ≠ u k)).card = 1 ∧ v p₁ = d₁ ∧ v p₂ = d₂
  let A₂ := Finset.univ.filter fun v : Fin N → Fin q ↦
    ((univ \ S₁₂).filter (fun k ↦ v k ≠ u k)).card = 1 ∧ v p₁ = a ∧ v p₂ = a ∧ v k₀ = a ∧
      ∀ r ∉ S₁₂, r ≠ k₀ → v r = u r
  have hdisj12 : Disjoint A₁ A₂ := disjoint_left.mpr fun v h1 h2 ↦
    hda ((mem_filter.mp h1).2.2.1.symm.trans (mem_filter.mp h2).2.2.1)
  have hdisj0 : Disjoint A₀ (A₁ ∪ A₂) := disjoint_left.mpr fun v h0 h12 ↦ by
    have h0' : ((univ \ S₁₂).filter (fun k ↦ v k ≠ u k)).card = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k hk ↦
        not_not.mpr ((mem_filter.mp h0).2 k (mem_sdiff.mp hk).2))
    rcases mem_union.mp h12 with h | h <;> have := (mem_filter.mp h).2.1 <;> omega
  have hF_eq : Finset.univ.filter (fun v : Fin N → Fin q ↦
      (∀ k ∉ S₁₂, v k = u k) ∨ ((univ \ S₁₂).filter (fun k ↦ v k ≠ u k)).card = 1 ∧
        ((v p₁ = a ∧ v p₂ = a) ∨ (v p₁ = d₁ ∧ v p₂ = d₂)) ∧
        (v p₁ = d₁ ∧ v p₂ = d₂ → True) ∧
        (v p₁ = a ∧ v p₂ = a → ∀ r ∉ S₁₂, r ≠ k₀ → v r = u r) ∧
        (v p₁ = a ∧ v p₂ = a → v k₀ = a)) = A₀ ∪ (A₁ ∪ A₂) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_union, A₀, A₁, A₂]
    refine ⟨?_, ?_⟩
    · rintro (h0 | ⟨hc1, hpair, _, hrest, hk0⟩)
      · exact Or.inl h0
      · rcases hpair with ⟨ha1, ha2⟩ | ⟨hd1, hd2⟩
        · exact Or.inr (Or.inr ⟨hc1, ha1, ha2, hk0 ⟨ha1, ha2⟩, hrest ⟨ha1, ha2⟩⟩)
        · exact Or.inr (Or.inl ⟨hc1, hd1, hd2⟩)
    · rintro (h0 | ⟨hc1, hd1, hd2⟩ | ⟨hc1, ha1, ha2, hk0, hrest⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨hc1, Or.inr ⟨hd1, hd2⟩, fun _ ↦ trivial,
          fun h ↦ absurd (hd1.symm.trans h.1) hda, fun h ↦ absurd (hd1.symm.trans h.1) hda⟩
      · exact Or.inr ⟨hc1, Or.inl ⟨ha1, ha2⟩, fun _ ↦ trivial, fun _ ↦ hrest, fun _ ↦ hk0⟩
  have hA0 : A₀.card = q * q := by
    have hqq : q * q = (Finset.univ : Finset (Fin q × Fin q)).card := by simp
    rw [hqq]
    refine card_bij (fun v _ ↦ (v p₁, v p₂)) (fun _ _ ↦ mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ funext fun k ↦ by
        by_cases h1 : k = p₁; · exact h1 ▸ congrArg Prod.fst heq
        · by_cases h2 : k = p₂; · exact h2 ▸ congrArg Prod.snd heq
          · exact ((mem_filter.mp hv₁).2 k (by simp [S₁₂, h1, h2])).trans
              ((mem_filter.mp hv₂).2 k (by simp [S₁₂, h1, h2])).symm)
      (fun ⟨y₁, y₂⟩ _ ↦ ⟨fun k ↦ if k = p₁ then y₁ else if k = p₂ then y₂ else u k,
        mem_filter.mpr ⟨mem_univ _, fun k hk ↦ by
          simp only [S₁₂, mem_insert, mem_singleton, not_or] at hk; simp [hk.1, hk.2]⟩,
        by simp [hp12.ne.symm]⟩)
  have hA2 : A₂.card = 1 := by
    let v₀ : Fin N → Fin q := fun k ↦ if k = p₁ then a else if k = p₂ then a
      else if k = k₀ then a else u k
    have hv₀ : A₂ = {v₀} := Subset.antisymm (fun v hv ↦ mem_singleton.mpr (funext fun k ↦ by
      obtain ⟨_, h1, h2, hk0, hrest⟩ := (mem_filter.mp hv).2
      dsimp [v₀]; split_ifs with c1 c2 c3
      exacts [c1 ▸ h1, c2 ▸ h2, c3 ▸ hk0, hrest k (by simp [S₁₂, c1, c2]) c3]))
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by
        have hf : (univ \ S₁₂).filter (fun k ↦ v₀ k ≠ u k) = {k₀} := Subset.antisymm
          (fun k hk ↦ by rw [mem_filter, mem_sdiff] at hk; by_contra hne
                         simp only [S₁₂, mem_insert, mem_singleton, not_or] at hk
                         exact hk.2 (by simp [v₀, hk.1.2.1, hk.1.2.2, by simpa using hne]))
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr
            ⟨mem_univ _, by simp [S₁₂, hk01, hk02]⟩, by simp [v₀, hk01, hk02, huk, hab]⟩))
        refine ⟨by rw [hf, card_singleton], by simp [v₀], by simp [v₀, hp12.ne.symm],
          by simp [v₀, hk01, hk02], fun r hr hne ↦ by
            simp only [S₁₂, mem_insert, mem_singleton, not_or] at hr; simp [v₀, hr, hne]⟩⟩))
    rw [hv₀, card_singleton]
  have hA1 : A₁.card = (N - 2) * (q - 1) := by
    let G := (univ \ S₁₂).sigma (fun k ↦ univ.erase (u k))
    have hG : G.card = (N - 2) * (q - 1) := by
      rw [card_sigma, sum_congr rfl (fun k _ ↦ by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]),
        sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair hp12.ne, smul_eq_mul]
    rw [← hG]; symm
    refine card_bij (fun p _ k ↦ if k = p₁ then d₁ else if k = p₂ then d₂
        else if k = p.1 then p.2 else u k) (fun ⟨k, c⟩ hkc ↦ ?_)
      (fun ⟨k₁, c₁⟩ hk₁ ⟨k₂, c₂⟩ hk₂ heq ↦ ?_) (fun v hv ↦ ?_)
    · rw [mem_sigma, mem_sdiff, mem_erase] at hkc
      simp only [S₁₂, mem_insert, mem_singleton, not_or] at hkc
      have hf : (univ \ S₁₂).filter (fun r ↦ (if r = p₁ then d₁ else if r = p₂ then d₂
          else if r = k then c else u r) ≠ u r) = {k} := Subset.antisymm
        (fun r hr ↦ by rw [mem_filter, mem_sdiff] at hr
                       simp only [S₁₂, mem_insert, mem_singleton, not_or] at hr
                       by_contra hne; simp [hr.1.2, by simpa using hne] at hr)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr
          ⟨mem_univ _, by simp [S₁₂, hkc.1.2]⟩, by simp [hkc.1.2, hkc.2.1]⟩))
      exact mem_filter.mpr ⟨mem_univ _, by rw [hf, card_singleton], by simp, by simp [hp12.ne.symm]⟩
    · rw [mem_sigma, mem_sdiff, mem_erase] at hk₁ hk₂
      simp only [S₁₂, mem_insert, mem_singleton, not_or] at hk₁
      have hkeq : k₁ = k₂ := by_contra fun hne ↦
        hk₁.2.1 (by simpa [hk₁.1.2, hne] using congrFun heq k₁)
      subst hkeq; exact Sigma.ext rfl (heq_of_eq (by simpa [hk₁.1.2] using congrFun heq k₁))
    · obtain ⟨hc1, h1, h2⟩ := (mem_filter.mp hv).2
      obtain ⟨k, hk_eq⟩ := card_eq_one.mp hc1
      have hkm : k ∈ ({k} : Finset (Fin N)) := mem_singleton_self k
      rw [← hk_eq, mem_filter, mem_sdiff] at hkm
      refine ⟨⟨k, v k⟩, mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hkm.1.2⟩,
        mem_erase.mpr ⟨hkm.2, mem_univ _⟩⟩, funext fun r ↦ ?_⟩
      split_ifs with r1 r2 r3
      exacts [r1 ▸ h1.symm, r2 ▸ h2.symm, r3 ▸ rfl, by
        by_contra hne; exact r3 (mem_singleton.mp (hk_eq ▸ mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [S₁₂, r1, r2]⟩, Ne.symm hne⟩))]
  have hN2 : 2 ≤ N := by have := hp12; omega
  rw [hF_eq, card_union_of_disjoint hdisj0, card_union_of_disjoint hdisj12, hA0, hA1, hA2]
  zify [show 1 ≤ q by omega, hN2]; ring

/-- Claim 10, Part 1 (left cross term): when $1 \le \tau$ and $\tau' + 2 < m'$ ($0$-based),
$|E^{j_{\tau-1}}_{j'_{\tau'+2}} \cap (E^{i_1} \cup E^{i_2})| = (q - 1)n + q^2 - 3q + 4$. -/
theorem claim_ten_one_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ'.val + 2 < m') :
    ((runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 3 * (q : ℤ) + 4 := by
  let prev : Fin m := ⟨τ.val - 1, by omega⟩; let nxt2 : Fin m' := ⟨τ'.val + 2, h2⟩
  have hlt_prev : (j prev).val < i₁.val := hs.prev_lt_left h1
  have hmono := (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
  have hmono' := (isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right).1
  have hconsec := hs.swap.consec; have hτ'1 := hs.tau_succ_lt_right
  have hi2_le' : i₂.val ≤ (j' ⟨τ'.val + 1, hτ'1⟩).val := hs.i2_le_succ_right hτ'1
  have hlt_nxt12 : (j' ⟨τ'.val + 1, hτ'1⟩).val < (j' nxt2).val :=
    hmono' (Fin.mk_lt_mk.mpr (by omega))
  have hn4 : 4 ≤ n := by have := (j' nxt2).isLt; omega
  let p₁ : Fin (n - 1) := ⟨(j prev).val, by omega⟩
  let p₂ : Fin (n - 1) := ⟨(j' ⟨τ'.val + 1, hτ'1⟩).val, by omega⟩
  let k₀ : Fin (n - 1) := ⟨i₁.val, by omega⟩
  have hp12 : p₁ < p₂ := Fin.lt_def.mpr (by dsimp [p₁, p₂]; omega)
  obtain ⟨heq_lt, _, ⟨hb_xp, _, hab⟩, heq_gt, _, hsep_prev, hsep_nxt2⟩ := form_x_xp_1 hs
  obtain ⟨_, hj'1, _, hcxp2'⟩ := eq_seqxp_form hs
  have hconst' := (isRunEndpoints_def x' j' ▸ hs.isRunEndpoints_right).2.2.1
  let u := TauCeti.deleteAt x (j prev); let u' := TauCeti.deleteAt x' (j' nxt2)
  let w₁ := TauCeti.deleteAt x i₁; let w₂ := TauCeti.deleteAt x i₂
  have hx_lt : ∀ k : Fin n, (j prev).val < k.val → k.val ≤ i₁.val → x k = x i₁ := fun k hk1 hk2 ↦ by
    have : i₁.val - sigma1 j τ ≤ (j prev).val + 1 := by
      rw [sigma1_of_pos j h1, hs.end_eq_i1_left]; dsimp [prev]; omega
    exact (eq_seqx_form hs).2.2.1 k (by omega) hk2
  have hxp_mid : ∀ k : Fin n, i₂.val ≤ k.val → k.val ≤ (j' ⟨τ'.val + 1, hτ'1⟩).val →
      x' k = x i₁ := fun k hk1 hk2 ↦ hcxp2' k hk1 (hj'1 ▸ hk2)
  have hx_nxt2 : ∀ k : Fin n, (j' ⟨τ'.val + 1, hτ'1⟩).val < k.val → k.val ≤ (j' nxt2).val →
      x' k = x' (j' nxt2) := fun k hk1 hk2 ↦
    hconst' nxt2 k (j' nxt2) (fun _ ↦ Fin.lt_def.mpr (by dsimp [nxt2]; exact hk1))
      (Fin.le_iff_val_le_val.mpr hk2) (fun _ ↦ hlt_nxt12) le_rfl
  have hu_p1 : u p₁ = x i₁ := (deleteAt_ge x (j prev) p₁ le_rfl).trans
    (hx_lt _ (by dsimp [p₁]; omega) (by dsimp [p₁]; omega))
  have hup_p1 : u' p₁ = x (j prev) :=
    ((deleteAt_lt x' (j' nxt2) p₁ (by dsimp [p₁]; omega)).trans (heq_lt _ (by dsimp [p₁]; omega)))
  have hu_p2 : u p₂ = x' (j' nxt2) := (deleteAt_ge x (j prev) p₂ (by dsimp [p₂]; omega)).trans
    ((heq_gt _ (by dsimp [p₂]; omega)).trans
      (hx_nxt2 _ (by dsimp [p₂]; omega) (by dsimp [p₂]; omega)))
  have hup_p2 : u' p₂ = x i₁ := (deleteAt_lt x' (j' nxt2) p₂ (by dsimp [p₂]; omega)).trans
    (hxp_mid _ (by dsimp [p₂]; omega) le_rfl)
  have hw1_p1 : w₁ p₁ = x (j prev) := deleteAt_lt x i₁ p₁ (by dsimp [p₁]; exact hlt_prev)
  have hw2_p1 : w₂ p₁ = x (j prev) := deleteAt_lt x i₂ p₁ (by dsimp [p₁]; omega)
  have hw1_p2 : w₁ p₂ = x' (j' nxt2) := (deleteAt_ge x i₁ p₂ (by dsimp [p₂]; omega)).trans
    ((heq_gt _ (by dsimp [p₂]; omega)).trans
      (hx_nxt2 _ (by dsimp [p₂]; omega) (by dsimp [p₂]; omega)))
  have hw2_p2 : w₂ p₂ = x' (j' nxt2) := (deleteAt_ge x i₂ p₂ (by dsimp [p₂]; omega)).trans
    ((heq_gt _ (by dsimp [p₂]; omega)).trans
      (hx_nxt2 _ (by dsimp [p₂]; omega) (by dsimp [p₂]; omega)))
  have hu_k0 : u k₀ = x i₂ := (deleteAt_ge x (j prev) k₀ (by dsimp [k₀]; omega)).trans
    (congrArg x (Fin.ext (by dsimp [k₀]; omega)))
  have hup_k0 : u' k₀ = x i₂ := (deleteAt_lt x' (j' nxt2) k₀ (by dsimp [k₀]; omega)).trans
    ((congrArg x' (Fin.ext rfl)).trans hb_xp)
  have hw1_k0 : w₁ k₀ = x i₂ := (deleteAt_ge x i₁ k₀ le_rfl).trans
    (congrArg x (Fin.ext (by dsimp [k₀]; omega)))
  have hw2_k0 : w₂ k₀ = x i₁ := (deleteAt_lt x i₂ k₀ (by dsimp [k₀]; omega)).trans
    (congrArg x (Fin.ext rfl))
  have hout : ∀ k ∉ ({k₀, p₁, p₂} : Finset (Fin (n - 1))),
      u k = u' k ∧ u k = w₁ k ∧ u k = w₂ k := fun k hk ↦ by
    simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hk
    have h1 : k.val ≠ i₁.val := hk.1; have h2 : k.val ≠ (j prev).val := hk.2.1
    have h3 : k.val ≠ (j' ⟨τ'.val + 1, hτ'1⟩).val := hk.2.2
    dsimp only [u, u', w₁, w₂]
    rcases lt_or_ge k.val (j prev).val with hlt | hge
    · rw [deleteAt_lt x (j prev) k hlt, deleteAt_lt x' (j' nxt2) k (by omega),
        deleteAt_lt x i₁ k (by omega), deleteAt_lt x i₂ k (by omega), heq_lt _ (by dsimp; omega)]
      exact ⟨rfl, rfl, rfl⟩
    · rcases lt_or_ge k.val i₁.val with hlt1 | hge1
      · have hk_gt : (j prev).val < k.val := by omega
        have hx1 := hx_lt ⟨k.val + 1, by have := k.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hx2 := hx_lt ⟨k.val, by have := k.isLt; omega⟩ hk_gt (by dsimp; omega)
        rw [deleteAt_ge x (j prev) k hge, deleteAt_lt x' (j' nxt2) k (by omega),
          deleteAt_lt x i₁ k hlt1, deleteAt_lt x i₂ k (by omega), heq_lt _ hlt1, hx1, hx2]
        exact ⟨rfl, rfl, rfl⟩
      · rcases le_or_gt k.val (j' ⟨τ'.val + 1, hτ'1⟩).val with hle2 | hgt2
        · have hk_gt : i₂.val ≤ k.val := by omega
          have hxp1 := hxp_mid ⟨k.val + 1, by have := k.isLt; omega⟩
            (by dsimp; omega) (by dsimp; omega)
          have hxp2 := hxp_mid ⟨k.val, by have := k.isLt; omega⟩ hk_gt hle2
          rw [deleteAt_ge x (j prev) k (by omega), deleteAt_lt x' (j' nxt2) k (by omega),
            deleteAt_ge x i₁ k hge1, deleteAt_ge x i₂ k hk_gt,
            heq_gt _ (by dsimp; omega), hxp1, hxp2]
          exact ⟨rfl, rfl, rfl⟩
        · rcases lt_or_ge k.val (j' nxt2).val with hlt3 | hge3
          · have hxn1 := hx_nxt2 ⟨k.val + 1, by have := k.isLt; omega⟩
              (by dsimp; omega) (by dsimp; omega)
            have hxn2 := hx_nxt2 ⟨k.val, by have := k.isLt; omega⟩ hgt2 (by dsimp; omega)
            rw [deleteAt_ge x (j prev) k (by omega), deleteAt_lt x' (j' nxt2) k hlt3,
              deleteAt_ge x i₁ k (by omega), deleteAt_ge x i₂ k (by omega),
              heq_gt _ (by dsimp; omega), hxn1, hxn2]
            exact ⟨rfl, rfl, rfl⟩
          · rw [deleteAt_ge x (j prev) k (by omega), deleteAt_ge x' (j' nxt2) k hge3,
              deleteAt_ge x i₁ k (by omega), deleteAt_ge x i₂ k (by omega),
              heq_gt _ (by dsimp; omega)]
            exact ⟨rfl, rfl, rfl⟩
  have hsp : x (j prev) ≠ x i₁ := hsep_prev h1
  have hsn : x' (j' nxt2) ≠ x i₁ := hsep_nxt2 h2
  have hS : diffSupp u u' = {p₁, p₂} := by
    ext k; rw [mem_diffSupp, mem_insert, mem_singleton]
    constructor
    · intro hk; by_contra hn
      have hk0 : k ≠ k₀ := fun h ↦ hk (h ▸ hu_k0.trans hup_k0.symm)
      exact hk (hout k (by simp only [mem_insert, mem_singleton] at hn ⊢; tauto)).1
    · rintro (rfl | rfl)
      · rw [hu_p1, hup_p1]; exact hsp.symm
      · rw [hu_p2, hup_p2]; exact hsn
  have hk01 : k₀ ≠ p₁ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [k₀, p₁]; omega))
  have hk02 : k₀ ≠ p₂ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [k₀, p₂]; omega))
  have h_eq : runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∩
      (eSingle x x' i₁ ∪ eSingle x x' i₂) = Finset.univ.filter fun v ↦
        (∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))), v k = u k) ∨
          ((univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ u k)).card = 1 ∧
            ((v p₁ = x i₁ ∧ v p₂ = x i₁) ∨ (v p₁ = x (j prev) ∧ v p₂ = x' (j' nxt2))) ∧
            (v p₁ = x (j prev) ∧ v p₂ = x' (j' nxt2) → True) ∧
            (v p₁ = x i₁ ∧ v p₂ = x i₁ →
              ∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), r ≠ k₀ → v r = u r) ∧
            (v p₁ = x i₁ ∧ v p₂ = x i₁ → v k₀ = x i₁) := by
    ext v; rw [runEPair_leftCross_sub hs h1 h2, ePair_def,
      (claim_one_eSingle_first hs.swap).1, (claim_one_eSingle_second hs.swap).1,
      mem_inter, mem_union, mem_subBallFinset, mem_subBallFinset, mem_filter,
      lem_Cap_SE_two hp12 hS v, hu_p1, hu_p2, hup_p1, hup_p2]
    simp only [mem_univ, true_and]
    have h4_eq : ∀ {w : Fin (n - 1) → Fin q} {k : Fin (n - 1)}, k ≠ k₀ → k ≠ p₁ → k ≠ p₂ →
        (∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), r ≠ k → v r = u r) →
        (∀ r ∉ ({k₀, p₁, p₂} : Finset (Fin (n - 1))), u r = w r) →
        hammingDist w v = (if v k₀ ≠ w k₀ then 1 else 0) + (if v p₁ ≠ w p₁ then 1 else 0) +
          (if v p₂ ≠ w p₂ then 1 else 0) + (if v k ≠ w k then 1 else 0) :=
      fun {w k} h0 h1' h2' hr huw ↦ by
        rw [hammingDist_comm, hammingDist_eq4 v w h0 h1' h2' hk01 hk02 hp12.ne]
        · omega
        · intro r hr'; simp only [mem_insert, mem_singleton, not_or] at hr'
          exact (hr r (by simp [hr'.2]) hr'.1).trans (huw r (by simp [hr'.2]))
    constructor
    · rintro ⟨(h0 | ⟨hc1, hpair⟩), hw⟩
      · exact Or.inl h0
      · right; refine ⟨hc1, hpair, fun _ ↦ trivial, fun ⟨ha1, ha2⟩ ↦ ?_, fun ⟨ha1, ha2⟩ ↦ ?_⟩
        · obtain ⟨k, hk_eq⟩ := card_eq_one.mp hc1
          have hkm : k ∈ ({k} : Finset (Fin (n - 1))) := mem_singleton_self k
          rw [← hk_eq, mem_filter, mem_sdiff] at hkm
          have hrest : ∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), r ≠ k → v r = u r :=
            fun r hr hne ↦ by
              by_contra hn; exact hne (mem_singleton.mp (hk_eq ▸
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hr⟩, hn⟩))
          have hkk0 : k = k₀ := by
            by_contra hne_k0
            simp only [mem_insert, mem_singleton, not_or] at hkm
            have h1d := h4_eq hne_k0 hkm.1.2.1 hkm.1.2.2 hrest
              (fun r hr ↦ (hout r hr).2.1) (w := w₁)
            have h2d := h4_eq hne_k0 hkm.1.2.1 hkm.1.2.2 hrest
              (fun r hr ↦ (hout r hr).2.2) (w := w₂)
            have hvk0 := (hrest k₀ (by simp [hk01, hk02]) (Ne.symm hne_k0)).trans hu_k0
            have hkm' : k ∉ ({k₀, p₁, p₂} : Finset (Fin (n - 1))) := by simp [hne_k0, hkm.1.2]
            rw [hvk0, hw1_k0, hw1_p1, hw1_p2, ha1, ha2, ← (hout k hkm').2.1] at h1d
            rw [hvk0, hw2_k0, hw2_p1, hw2_p2, ha1, ha2, ← (hout k hkm').2.2] at h2d
            have hvk := hkm.2
            rcases hw with hd | hd <;> [rw [h1d] at hd; rw [h2d] at hd]
            · simp [hsp.symm, hsn.symm, hvk] at hd
            · simp [hsp.symm, hsn.symm, hvk, hab.symm] at hd
          exact fun r hr hne ↦ hrest r hr (hkk0 ▸ hne)
        · obtain ⟨k, hk_eq⟩ := card_eq_one.mp hc1
          have hkm : k ∈ ({k} : Finset (Fin (n - 1))) := mem_singleton_self k
          rw [← hk_eq, mem_filter, mem_sdiff] at hkm
          have hrest : ∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), r ≠ k → v r = u r :=
            fun r hr hne ↦ by
              by_contra hn; exact hne (mem_singleton.mp (hk_eq ▸
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hr⟩, hn⟩))
          have hkk0 : k = k₀ := by
            by_contra hne_k0
            simp only [mem_insert, mem_singleton, not_or] at hkm
            have h1d := h4_eq hne_k0 hkm.1.2.1 hkm.1.2.2 hrest
              (fun r hr ↦ (hout r hr).2.1) (w := w₁)
            have h2d := h4_eq hne_k0 hkm.1.2.1 hkm.1.2.2 hrest
              (fun r hr ↦ (hout r hr).2.2) (w := w₂)
            have hvk0 := (hrest k₀ (by simp [hk01, hk02]) (Ne.symm hne_k0)).trans hu_k0
            have hkm' : k ∉ ({k₀, p₁, p₂} : Finset (Fin (n - 1))) := by simp [hne_k0, hkm.1.2]
            rw [hvk0, hw1_k0, hw1_p1, hw1_p2, ha1, ha2, ← (hout k hkm').2.1] at h1d
            rw [hvk0, hw2_k0, hw2_p1, hw2_p2, ha1, ha2, ← (hout k hkm').2.2] at h2d
            have hvk := hkm.2
            rcases hw with hd | hd <;> [rw [h1d] at hd; rw [h2d] at hd]
            · simp [hsp.symm, hsn.symm, hvk] at hd
            · simp [hsp.symm, hsn.symm, hvk, hab.symm] at hd
          subst hkk0
          have h2d := hammingDist_eq3 v w₂ hk01 hk02 hp12.ne fun r hr ↦
            (hrest r (fun hm ↦ hr (mem_insert_of_mem hm))
              (fun he ↦ hr (he ▸ mem_insert_self _ _))).trans (hout r hr).2.2
          have h1d := hammingDist_eq3 v w₁ hk01 hk02 hp12.ne fun r hr ↦
            (hrest r (fun hm ↦ hr (mem_insert_of_mem hm))
              (fun he ↦ hr (he ▸ mem_insert_self _ _))).trans (hout r hr).2.1
          rw [hammingDist_comm, hw1_k0, hw1_p1, hw1_p2, ha1, ha2] at h1d
          rw [hammingDist_comm, hw2_k0, hw2_p1, hw2_p2, ha1, ha2] at h2d
          rcases hw with hd | hd
          · rw [h1d] at hd
            have hvk : v k₀ ≠ x i₂ := hu_k0 ▸ hkm.2
            simp [hsp.symm, hsn.symm, hvk] at hd
          · rw [h2d] at hd; by_contra hne
            simp [hsp.symm, hsn.symm, hne] at hd
    · rintro (h0 | ⟨hc1, ⟨ha1, ha2⟩ | ⟨hd1, hd2⟩, _, hrest, hk0⟩)
      · refine ⟨Or.inl h0, Or.inl ?_⟩
        rw [hammingDist_comm, hammingDist_eq3 v w₁ hk01 hk02 hp12.ne fun r hr ↦
          (h0 r (fun hm ↦ hr (mem_insert_of_mem hm))).trans (hout r hr).2.1,
          (h0 k₀ (by simp [hk01, hk02])).trans hu_k0, hw1_k0, hw1_p1, hw1_p2]
        simp; split_ifs <;> omega
      · refine ⟨Or.inr ⟨hc1, Or.inl ⟨ha1, ha2⟩⟩, Or.inr ?_⟩
        rw [hammingDist_comm, hammingDist_eq3 v w₂ hk01 hk02 hp12.ne fun r hr ↦
          (hrest ⟨ha1, ha2⟩ r (fun hm ↦ hr (mem_insert_of_mem hm))
            (fun he ↦ hr (he ▸ mem_insert_self _ _))).trans (hout r hr).2.2,
          hk0 ⟨ha1, ha2⟩, hw2_k0, ha1, ha2, hw2_p1, hw2_p2]
        simp; split_ifs <;> omega
      · refine ⟨Or.inr ⟨hc1, Or.inr ⟨hd1, hd2⟩⟩, Or.inl ?_⟩
        obtain ⟨k, hk_eq⟩ := card_eq_one.mp hc1
        have hkm : k ∈ ({k} : Finset (Fin (n - 1))) := mem_singleton_self k
        rw [← hk_eq, mem_filter, mem_sdiff] at hkm
        have hrest' : ∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), r ≠ k → v r = u r :=
          fun r hr hne ↦ by
            by_contra hn; exact hne (mem_singleton.mp (hk_eq ▸
              mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hr⟩, hn⟩))
        by_cases hkk0 : k = k₀
        · subst hkk0; rw [hammingDist_comm, hammingDist_eq3 v w₁ hk01 hk02 hp12.ne fun r hr ↦
            (hrest' r (fun hm ↦ hr (mem_insert_of_mem hm))
              (fun he ↦ hr (he ▸ mem_insert_self _ _))).trans (hout r hr).2.1,
            hw1_p1, hw1_p2, hd1, hd2]; simp; split_ifs <;> omega
        · simp only [mem_insert, mem_singleton, not_or] at hkm
          rw [h4_eq hkk0 hkm.1.2.1 hkm.1.2.2 hrest' (fun r hr ↦ (hout r hr).2.1),
            (hrest' k₀ (by simp [hk01, hk02]) (Ne.symm hkk0)).trans hu_k0, hw1_k0,
            hw1_p1, hw1_p2, hd1, hd2]
          simp; split_ifs <;> omega
  rw [h_eq]
  have hcnt := count_pairs_one_outside_agree hs.swap.two_le_q u hp12 (x i₁) (x i₂)
    (x (j prev)) (x' (j' nxt2)) hsp k₀ hk01 hk02 hu_k0 hab
  simpa [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega] using hcnt

/-- Claim 10, Part 1 (right cross term): when $\tau + 2 < m$ and $1 \le \tau'$ ($0$-based),
$|E^{j_{\tau+2}}_{j'_{\tau'-1}} \cap (E^{i_1} \cup E^{i_2})| = (q - 1)n + q^2 - 3q + 4$. -/
theorem claim_ten_one_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : τ.val + 2 < m) (h2 : 1 ≤ τ'.val) :
    ((runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 3 * (q : ℤ) + 4 := by
  have := hs.tau_succ_lt_left; have := hs.tau_succ_lt_right
  have hc := claim_ten_one_left hs.rev (by dsimp; omega) (by dsimp; omega)
  rwa [revWord_cross_left hs, eSingle_revWord, eSingle_revWord, union_comm, ← map_union,
    ← map_inter, card_map] at hc

/-- Claim 10, Part 2: the two cross terms $C_1 = E^{j_{\tau-1}}_{j'_{\tau'+2}}$ and
$C_2 = E^{j_{\tau+2}}_{j'_{\tau'-1}}$ intersect in at most $6q - 6$ elements. -/
theorem claim_ten_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    (runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∩
      runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)).card ≤ 6 * q - 6 := by
  by_cases h1 : 1 ≤ τ.val ∧ τ'.val + 2 < m' ∧ τ.val + 2 < m ∧ 1 ≤ τ'.val
  · have hA : runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ⊆
        subBallFinset 2 (TauCeti.deleteAt x (j ⟨τ.val - 1, by omega⟩)) := by
      rw [runEPair_leftCross_sub hs h1.1 h1.2.1]
      exact fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).1
    have hB : runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) ⊆
        subBallFinset 2 (TauCeti.deleteAt x (j ⟨τ.val + 2, h1.2.2.1⟩)) := by
      rw [runEPair_rightCross_sub hs h1.2.2.1 h1.2.2.2]
      exact fun _ hv ↦ mem_subBallFinset.mpr (mem_ePair.mp hv).1
    have hcard := (card_inter_le_of_dist hs.swap.two_le_q hA hB).1
    have hmono := (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
    have hd := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
      (r₁ := ⟨τ.val - 1, by omega⟩) (r₂ := ⟨τ.val + 2, h1.2.2.1⟩)
      (p₁ := j ⟨τ.val - 1, by omega⟩) (p₂ := j ⟨τ.val + 2, h1.2.2.1⟩)
      (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by dsimp at hr ⊢; omega))) le_rfl
      (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by dsimp; omega))) le_rfl
    dsimp at hd; exact hcard (by omega)
  · by_cases hA : 1 ≤ τ.val ∧ τ'.val + 2 < m'
    · rw [runEPair_eq_empty_of_out x x' j j' (r := (τ.val : ℤ) + 2) (r' := (τ'.val : ℤ) - 1)
        (by omega), inter_empty, card_empty]; omega
    · rw [runEPair_eq_empty_of_out x x' j j' (r := (τ.val : ℤ) - 1) (r' := (τ'.val : ℤ) + 2)
        (by omega), empty_inter, card_empty]; omega

/-- Claim 5 (left cross term): when $1 \le \tau$ and $\tau' + 2 < m'$ ($0$-based), explicit
integer lower and upper bounds on $|C_1 \cup \Omega|$ around $|\Omega| + (q - 1)n$. -/
theorem claim_five_left (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ'.val + 2 < m') :
    let Ω := omegaSet x x' i₁ i₂ j τ
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    (Ω.card : ℤ) + ((q : ℤ) - 1) * (n : ℤ) - 15 * (q : ℤ) + 2 ≤ ((C₁ ∪ Ω).card : ℤ) ∧
      ((C₁ ∪ Ω).card : ℤ) ≤ (Ω.card : ℤ) + ((q : ℤ) - 1) * (n : ℤ) - 3 * (q : ℤ) + 2 := by
  intro Ω C₁; have hq := hs.swap.two_le_q
  set M := eSingle x x' i₁ ∪ eSingle x x' i₂
  set L := leftDiagUnion x x' j τ; set R := rightDiagUnion x x' j τ
  have hC1 := (card_cross_left hs h1 h2).2
  have hM := claim_ten_one_left hs h1 h2
  have hL := (claim_nine_leftDiag_sdiff_inter_cross hs).1
  have hR := (claim_nine'_rightDiag_sdiff_inter_cross hs).1
  have hsub_cov : C₁ ∩ Ω ⊆ ((L \ M) ∩ C₁) ∪ (R ∩ C₁) ∪ (C₁ ∩ M) := fun v hv ↦ by
    rcases mem_inter.mp hv with ⟨hvC, hvΩ⟩
    rcases mem_omegaSet.mp hvΩ with hvL | hvR | hvM
    · by_cases hm : v ∈ M
      · exact mem_union_right _ (mem_inter.mpr ⟨hvC, hm⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvL, hm⟩, hvC⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hvR, hvC⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hvC, hvM⟩)
  have h_ge : (C₁ ∩ M).card ≤ (C₁ ∩ Ω).card := card_le_card fun v hv ↦
    mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_omegaSet.mpr (Or.inr (Or.inr (mem_inter.mp hv).2))⟩
  have h_le : (C₁ ∩ Ω).card ≤ ((L \ M) ∩ C₁).card + (R ∩ C₁).card + (C₁ ∩ M).card :=
    (card_le_card hsub_cov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hu := card_union_add_card_inter C₁ Ω
  zify at hL hR h_ge h_le hu; constructor <;> linarith

/-- Claim 5 (right cross term): when $\tau + 2 < m$ and $1 \le \tau'$ ($0$-based), explicit
integer lower and upper bounds on $|C_2 \cup \Omega|$ around $|\Omega| + (q - 1)n$. -/
theorem claim_five_right (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : τ.val + 2 < m) (h2 : 1 ≤ τ'.val) :
    let Ω := omegaSet x x' i₁ i₂ j τ
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    (Ω.card : ℤ) + ((q : ℤ) - 1) * (n : ℤ) - 15 * (q : ℤ) + 2 ≤ ((C₂ ∪ Ω).card : ℤ) ∧
      ((C₂ ∪ Ω).card : ℤ) ≤ (Ω.card : ℤ) + ((q : ℤ) - 1) * (n : ℤ) - 3 * (q : ℤ) + 2 := by
  have := hs.tau_succ_lt_left; have := hs.tau_succ_lt_right
  have hc := claim_five_left hs.rev (by dsimp; omega) (by dsimp; omega)
  dsimp only at hc
  rwa [revWord_cross_left hs, omegaSet_revWord hs, ← map_union, card_map, card_map] at hc

/-- Claim 5 (both cross terms): when $1 \le \tau < m - 2$ and $1 \le \tau' < m' - 2$ ($0$-based),
explicit integer lower and upper bounds on $|C_1 \cup C_2 \cup \Omega|$ around
$|\Omega| + 2(q - 1)n$. -/
theorem claim_five_both (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ.val + 2 < m) (h3 : 1 ≤ τ'.val) (h4 : τ'.val + 2 < m') :
    let Ω := omegaSet x x' i₁ i₂ j τ
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    (Ω.card : ℤ) + 2 * ((q : ℤ) - 1) * (n : ℤ) - 36 * (q : ℤ) + 10 ≤
        ((C₁ ∪ C₂ ∪ Ω).card : ℤ) ∧
      ((C₁ ∪ C₂ ∪ Ω).card : ℤ) ≤
        (Ω.card : ℤ) + 2 * ((q : ℤ) - 1) * (n : ℤ) - 6 * (q : ℤ) + 4 := by
  intro Ω C₁ C₂; have hq := hs.swap.two_le_q
  obtain ⟨hl1, hl2⟩ := claim_five_left hs h1 h4
  obtain ⟨hr1, hr2⟩ := claim_five_right hs h2 h3
  have h12 := claim_ten_two hs
  have heq : C₁ ∪ C₂ ∪ Ω = (C₁ ∪ Ω) ∪ (C₂ ∪ Ω) := by ext v; simp [or_comm, or_left_comm]
  have hinter : (C₁ ∪ Ω) ∩ (C₂ ∪ Ω) = Ω ∪ (C₁ ∩ C₂) := by ext v; simp; tauto
  have hu := card_union_add_card_inter (C₁ ∪ Ω) (C₂ ∪ Ω)
  have hΩ_le : Ω.card ≤ ((C₁ ∪ Ω) ∩ (C₂ ∪ Ω)).card :=
    card_le_card (by rw [hinter]; exact subset_union_left)
  have hΩ_up : ((C₁ ∪ Ω) ∩ (C₂ ∪ Ω)).card ≤ Ω.card + (C₁ ∩ C₂).card := by
    rw [hinter]; exact card_union_le Ω (C₁ ∩ C₂)
  rw [← heq] at hu; zify [show 6 ≤ 6 * q by omega] at hu hΩ_le hΩ_up h12
  constructor <;> linarith

/-- Unconditional upper bound on $|\Omega \cup C_1 \cup C_2|$ covering all boundary values of
$\tau$ and $\tau'$ via indicator terms for $1 \le \tau \land \tau' + 2 < m'$ and
$\tau + 2 < m \land 1 \le \tau'$. -/
theorem card_omega_union_cross_le (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    let Ω := omegaSet x x' i₁ i₂ j τ
    let C₁ := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
    let C₂ := runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
    ((Ω ∪ C₁ ∪ C₂).card : ℤ) ≤ (Ω.card : ℤ) +
      (if 1 ≤ τ.val ∧ τ'.val + 2 < m' then ((q : ℤ) - 1) * (n : ℤ) else 0) +
      (if τ.val + 2 < m ∧ 1 ≤ τ'.val then ((q : ℤ) - 1) * (n : ℤ) else 0) + 4 := by
  intro Ω C₁ C₂; have hq : (2 : ℤ) ≤ q := by exact_mod_cast hs.swap.two_le_q
  by_cases hA : 1 ≤ τ.val ∧ τ'.val + 2 < m' <;> by_cases hB : τ.val + 2 < m ∧ 1 ≤ τ'.val
  · have h := (claim_five_both hs hA.1 hB.1 hB.2 hA.2).2
    have heq : Ω ∪ C₁ ∪ C₂ = C₁ ∪ C₂ ∪ Ω := by ext v; simp [or_comm, or_left_comm]
    rw [heq]; simp only [hA, hB, and_self, ↓reduceIte]; linarith
  · have hC2 : C₂ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega)
    have h := (claim_five_left hs hA.1 hA.2).2
    have heq : Ω ∪ C₁ ∪ C₂ = C₁ ∪ Ω := by rw [hC2, union_empty, union_comm]
    rw [heq]; simp only [hA, hB, and_self, ↓reduceIte]; linarith
  · have hC1 : C₁ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega)
    have h := (claim_five_right hs hB.1 hB.2).2
    have heq : Ω ∪ C₁ ∪ C₂ = C₂ ∪ Ω := by rw [hC1, union_empty, union_comm]
    rw [heq]; simp only [hA, hB, and_self, ↓reduceIte]; linarith
  · have hC1 : C₁ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega)
    have hC2 : C₂ = ∅ := runEPair_eq_empty_of_out x x' j j' (by omega)
    simp [hC1, hC2, hA, hB]

end

end Papers.arxiv_2601_07547

