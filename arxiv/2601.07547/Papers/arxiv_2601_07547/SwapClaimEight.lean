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

public import Papers.arxiv_2601_07547.SwapDiagonals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swap Ball Intersections with Single-Deletion Balls (Claims 8, 8', and Claim 4 Bounds)

This module formalizes Appendix A.4 Claims 8 and 8' and the left/right diagonal difference bounds
used in Claim 4 of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction
Problem for the Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard
Lean axioms.

## Source correspondence

* Appendix A.4, Claim 8 (lines 2492–2756): `claim_eight_one_one`, `claim_eight_one_two`,
  `claim_eight_one_three`, `claim_eight_two_one`, `claim_eight_two_two_exact`,
  `claim_eight_two_two_tail`, `claim_eight_two_three`.
* Appendix A.4, Claim 8' (lines 2758–2782): `claim_eight'_one_one`, `claim_eight'_one_two`,
  `claim_eight'_one_three`, `claim_eight'_two_one`, `claim_eight'_two_two_exact`,
  `claim_eight'_two_two_tail`, `claim_eight'_two_three`.
* Appendix A.4, proof of Claim 4 (lines 2820–2863): `card_leftDiagUnion_sdiff_eSingle`,
  `card_rightDiagUnion_sdiff_eSingle`.

## Formalization Notes

* Claim 8 Part 2.2) (lines 2508–2510, 2740–2746): when $\sigma_1 = 0$ and
  $x_{j_{\tau-1}} = x_{i_2}$, $|E^{j_{\tau-2}}_{j_{\tau-2}} \cap (E^{i_1} \cup E^{i_2})| =
  (q - 1)n + q$ rather than $O_q(1)$ (and symmetrically in Claim 8' Part 2.2) when $\sigma_2 = 0$
  and $x_{j_{\tau+2}} = x_{i_1}$).
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Private Counting and Coordinate Helpers -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma deleteAt_diag_diffSupp_of_lt (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) {p₁ p₂ : Fin (n - 1)}
    (hp₁ : p₁.val + 1 = i₁.val) (hp₂ : p₂.val + 1 = i₂.val) :
    p₁ < p₂ ∧
      diffSupp (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j ℓ)) = {p₁, p₂} ∧
      TauCeti.deleteAt x (j ℓ) p₁ = x i₁ ∧
      TauCeti.deleteAt x' (j ℓ) p₁ = x i₂ ∧
      TauCeti.deleteAt x (j ℓ) p₂ = x i₂ ∧
      TauCeti.deleteAt x' (j ℓ) p₂ = x i₁ := by
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr hℓ)
  have hconsec := hs.swap.consec
  obtain ⟨_, ha, hb, hne_ab, _⟩ := rem_both_i1_i2 hs.swap
  have hdi1 : Fin.deleteIdx (j ℓ) p₁ = i₁ :=
    Fin.ext ((Fin.deleteIdx_of_ge (by omega : (j ℓ).val ≤ p₁.val)).trans hp₁)
  have hdi2 : Fin.deleteIdx (j ℓ) p₂ = i₂ :=
    Fin.ext ((Fin.deleteIdx_of_ge (by omega : (j ℓ).val ≤ p₂.val)).trans hp₂)
  refine ⟨Fin.lt_def.mpr (by omega), ?_,
    by rw [TauCeti.deleteAt_apply, hdi1],
    by rw [TauCeti.deleteAt_apply, hdi1, hb],
    by rw [TauCeti.deleteAt_apply, hdi2],
    by rw [TauCeti.deleteAt_apply, hdi2, ha]⟩
  ext k
  rw [mem_diffSupp, Finset.mem_insert, Finset.mem_singleton,
    TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  constructor
  · intro hne
    have hmem : Fin.deleteIdx (j ℓ) k ∈ diffSupp x x' := mem_diffSupp.mpr hne
    rw [hs.swap.diffSupp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hk1 | hk2
    · exact Or.inl (Fin.deleteIdx_injective (j ℓ) (hk1.trans hdi1.symm))
    · exact Or.inr (Fin.deleteIdx_injective (j ℓ) (hk2.trans hdi2.symm))
  · rintro (rfl | rfl)
    · rw [hdi1, ← hb]; exact hne_ab
    · rw [hdi2, ← ha]; exact hne_ab.symm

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

private lemma card_pair_or3 {q : ℕ} (hq : 2 ≤ q) (a b d₀ : Fin q) (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin q × Fin q)).filter
        (fun y ↦ y.1 = d₀ ∨ y.2 = a ∨ y.2 = b)).card = 3 * q - 2 := by
  let F := (Finset.univ : Finset (Fin q × Fin q)).filter (fun y ↦ y.1 = d₀ ∨ y.2 = a ∨ y.2 = b)
  have hcomp : Finset.univ \ F = (Finset.univ.erase d₀) ×ˢ ((Finset.univ.erase a).erase b) := by
    ext ⟨y₁, y₂⟩
    simp only [mem_sdiff, mem_univ, mem_filter, true_and, mem_product, mem_erase, ne_eq, not_or, F]
    tauto
  have hdiff := card_sdiff_add_card_eq_card (subset_univ F)
  rw [hcomp, card_product, card_erase_of_mem (mem_univ _),
    card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_prod,
    Fintype.card_fin, show q - 1 - 1 = q - 2 by omega] at hdiff
  change F.card = 3 * q - 2
  zify [show 1 ≤ q by omega, hq] at hdiff; zify [show 2 ≤ 3 * q by omega]; linarith

private lemma deleteAt_lt {n q : ℕ} (w : Fin n → Fin q) (d : Fin n) (k : Fin (n - 1))
    (h : k.val < d.val) : TauCeti.deleteAt w d k = w ⟨k.val, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]; congr 1; exact Fin.ext (Fin.deleteIdx_of_lt h)

private lemma deleteAt_ge {n q : ℕ} (w : Fin n → Fin q) (d : Fin n) (k : Fin (n - 1))
    (h : d.val ≤ k.val) : TauCeti.deleteAt w d k = w ⟨k.val + 1, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]; congr 1; exact Fin.ext (Fin.deleteIdx_of_ge h)

private lemma card_T_branch {N q : ℕ}
    {u u' w wo : Fin N → Fin q} {k₀ p₁ p₂ : Fin N}
    (hp12 : p₁ < p₂) (hk₀1 : k₀ ≠ p₁) (hk₀2 : k₀ ≠ p₂)
    {y z c₁ c₂ d₀ : Fin q} (hyz : y ≠ z) (hc : c₁ ≠ c₂)
    (hu_k0 : u k₀ = c₂) (hw_k0 : w k₀ = c₁) (hwo_k0 : wo k₀ = c₁)
    (hw_p1 : w p₁ = d₀) (hw_p2 : w p₂ = y) (hwo_p1 : wo p₁ = d₀) (hwo_p2 : wo p₂ = z)
    (hp_mem : ∀ v : Fin N → Fin q,
      ((Finset.univ \ ({p₁, p₂} : Finset (Fin N))).filter (fun k ↦ v k ≠ u k)).card = 1 →
      v p₁ = y → v p₂ = y → v ∈ subBallInter 2 u u')
    (hout : ∀ k ∉ ({k₀, p₁, p₂} : Finset (Fin N)), u k = w k ∧ u k = wo k) :
    ((subBallInter 2 u u' ∩ (subBallFinset 2 w ∪ subBallFinset 2 wo)).filter
        (fun v ↦ ((Finset.univ \ ({p₁, p₂} : Finset (Fin N))).filter
          (fun k ↦ v k ≠ u k)).card = 1 ∧ v p₁ = y ∧ v p₂ = y)).card =
      if d₀ = y then (N - 2) * (q - 1) else q - 1 := by
  let S₁₂ : Finset (Fin N) := {p₁, p₂}
  let B := (subBallInter 2 u u' ∩ (subBallFinset 2 w ∪ subBallFinset 2 wo)).filter
    (fun v ↦ ((univ \ S₁₂).filter (fun k ↦ v k ≠ u k)).card = 1 ∧ v p₁ = y ∧ v p₂ = y)
  have hout4 : ∀ {v : Fin N → Fin q} {k : Fin N}, (∀ r ∉ S₁₂, r ≠ k → v r = u r) →
      ∀ r ∉ ({k, k₀, p₁, p₂} : Finset (Fin N)), v r = w r ∧ v r = wo r := fun {v k} h r hr ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hr
    have h1 := h r (by simp [S₁₂, hr.2.2]) hr.1
    have h2 := hout r (by simp [hr.2])
    exact ⟨h1.trans h2.1, h1.trans h2.2⟩
  have hB_iff : ∀ v : Fin N → Fin q, v ∈ B ↔ ∃ k ∉ S₁₂, v k ≠ u k ∧
      (∀ r ∉ S₁₂, r ≠ k → v r = u r) ∧ v p₁ = y ∧ v p₂ = y ∧ (k ≠ k₀ → d₀ = y) := fun v ↦ by
    simp only [mem_filter, mem_inter, mem_union, mem_subBallFinset, B]
    refine ⟨fun ⟨⟨_, hw⟩, hc1, hp1_v, hp2_v⟩ ↦ ?_, fun ⟨k, hk, hvk, hrest, hp1_v, hp2_v, hd0⟩ ↦ ?_⟩
    · obtain ⟨k, hk_eq⟩ := card_eq_one.mp hc1
      have hkm : k ∈ ({k} : Finset (Fin N)) := mem_singleton_self k
      rw [← hk_eq, mem_filter, mem_sdiff] at hkm
      have hrest : ∀ r ∉ S₁₂, r ≠ k → v r = u r := fun r hr hne ↦ by
        by_contra hr_ne; exact hne (mem_singleton.mp
          (hk_eq ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hr⟩, hr_ne⟩))
      refine ⟨k, hkm.1.2, hkm.2, hrest, hp1_v, hp2_v, fun hne_k0 ↦ ?_⟩
      simp only [S₁₂, mem_insert, mem_singleton, not_or] at hkm
      have hd1 := hammingDist_eq4 v w hne_k0 hkm.1.2.1 hkm.1.2.2 hk₀1 hk₀2 hp12.ne
        fun r hr ↦ (hout4 hrest r hr).1
      have hd2 := hammingDist_eq4 v wo hne_k0 hkm.1.2.1 hkm.1.2.2 hk₀1 hk₀2 hp12.ne
        fun r hr ↦ (hout4 hrest r hr).2
      have hvk0 : v k₀ = c₂ := (hrest k₀ (by simp [S₁₂, hk₀1, hk₀2]) hne_k0.symm).trans hu_k0
      have hkm' : k ∉ ({k₀, p₁, p₂} : Finset (Fin N)) := by simp [hne_k0, hkm.1.2]
      rw [hvk0, hw_k0, hw_p1, hw_p2, hp1_v, hp2_v, ← (hout k hkm').1, hammingDist_comm] at hd1
      rw [hvk0, hwo_k0, hwo_p1, hwo_p2, hp1_v, hp2_v, ← (hout k hkm').2, hammingDist_comm] at hd2
      have hvk := hkm.2
      rcases hw with hd | hd
      · by_contra hne
        rw [hd1, ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr fun h ↦ absurd hc.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Ne.symm hne) h,
          ite_eq_right_iff.mpr fun h ↦ absurd rfl h] at hd; omega
      · rw [hd2, ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr fun h ↦ absurd hc.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd hyz h] at hd; split_ifs at hd <;> omega
    · have hf1 : (univ \ S₁₂).filter (fun r ↦ v r ≠ u r) = {k} := Subset.antisymm
        (fun r hr ↦ by rw [mem_filter, mem_sdiff] at hr; by_contra hne
                       exact hr.2 (hrest r hr.1.2 (by simpa using hne)))
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hk⟩, hvk⟩))
      have hc1 : ((univ \ S₁₂).filter (fun r ↦ v r ≠ u r)).card = 1 := by rw [hf1, card_singleton]
      have hvw : hammingDist w v ≤ 2 := by
        rw [hammingDist_comm]
        by_cases hkk0 : k = k₀
        · subst hkk0; rw [hammingDist_eq3 v w hk₀1 hk₀2 hp12.ne fun r hr ↦ (hrest r (fun hm ↦
            hr (mem_insert_of_mem hm)) (fun heq ↦ hr (heq ▸ mem_insert_self _ _))).trans
            (hout r hr).1, hw_p1, hw_p2, hp1_v, hp2_v]; split_ifs <;> omega
        · simp only [S₁₂, mem_insert, mem_singleton, not_or] at hk
          rw [hammingDist_eq4 v w hkk0 hk.1 hk.2 hk₀1 hk₀2 hp12.ne fun r hr ↦
            (hout4 hrest r hr).1, hw_p1, hw_p2, hp1_v, hp2_v, hd0 hkk0]; split_ifs <;> omega
      exact ⟨⟨hp_mem v hc1 hp1_v hp2_v, Or.inl hvw⟩, hc1, hp1_v, hp2_v⟩
  let f (k : Fin N) (c : Fin q) : Fin N → Fin q :=
    fun r ↦ if r = p₁ then y else if r = p₂ then y else if r = k then c else u r
  have hf_ext : ∀ {v : Fin N → Fin q} {k : Fin N}, (∀ r ∉ S₁₂, r ≠ k → v r = u r) →
      v p₁ = y → v p₂ = y → f k (v k) = v := fun {v k} hrest h1 h2 ↦ funext fun r ↦ by
    dsimp [f]; split_ifs with a1 a2 a3
    exacts [a1 ▸ h1.symm, a2 ▸ h2.symm, a3 ▸ rfl, (hrest r (by simp [S₁₂, a1, a2]) a3).symm]
  change B.card = _; split_ifs with hdy
  · let G := (univ \ S₁₂).sigma (fun k ↦ univ.erase (u k))
    have hG : G.card = (N - 2) * (q - 1) := by
      rw [card_sigma, sum_congr rfl (fun k _ ↦ by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]),
        sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair hp12.ne, smul_eq_mul]
    rw [← hG]; symm
    refine card_bij (fun p _ ↦ f p.1 p.2) (fun ⟨k, c⟩ hkc ↦ ?_)
      (fun ⟨k₁, c₁⟩ hk₁ ⟨k₂, c₂⟩ hk₂ heq ↦ ?_) (fun v hv ↦ ?_)
    · rw [mem_sigma, mem_sdiff, mem_erase] at hkc
      simp only [S₁₂, mem_insert, mem_singleton, not_or] at hkc
      exact (hB_iff _).mpr ⟨k, by simp [S₁₂, hkc.1.2], by simp [f, hkc.1.2, hkc.2.1],
        fun r hr hne ↦ by simp only [S₁₂, mem_insert, mem_singleton, not_or] at hr
                          simp [f, hr, hne],
        by simp [f], by simp [f, hp12.ne.symm], fun _ ↦ hdy⟩
    · rw [mem_sigma, mem_sdiff, mem_erase] at hk₁ hk₂
      simp only [S₁₂, mem_insert, mem_singleton, not_or] at hk₁
      have hk_eq : k₁ = k₂ := by_contra fun hne ↦
        hk₁.2.1 (by simpa [f, hk₁.1.2, hne] using congrFun heq k₁)
      subst hk_eq
      exact Sigma.ext rfl (heq_of_eq (by simpa [f, hk₁.1.2] using congrFun heq k₁))
    · obtain ⟨k, hk, hvk, hrest, h1, h2, _⟩ := (hB_iff v).mp hv
      exact ⟨⟨k, v k⟩, mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hk⟩,
        mem_erase.mpr ⟨hvk, mem_univ _⟩⟩, hf_ext hrest h1 h2⟩
  · have hcc : (univ.erase c₂).card = q - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← hcc]; symm
    refine card_bij (fun c _ ↦ f k₀ c) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_) (fun v hv ↦ ?_)
    · rw [mem_erase] at hc
      exact (hB_iff _).mpr ⟨k₀, by simp [S₁₂, hk₀1, hk₀2], by simp [f, hk₀1, hk₀2, hu_k0, hc.1],
        fun r hr hne ↦ by
          simp only [S₁₂, mem_insert, mem_singleton, not_or] at hr; simp [f, hr, hne],
        by simp [f], by simp [f, hp12.ne.symm], fun hn ↦ absurd rfl hn⟩
    · simpa [f, hk₀1, hk₀2] using congrFun heq k₀
    · obtain ⟨k, _, hvk, hrest, h1, h2, hd0⟩ := (hB_iff v).mp hv
      have hkk0 : k = k₀ := by_contra fun hn ↦ hdy (hd0 hn)
      exact ⟨v k₀, mem_erase.mpr ⟨hu_k0 ▸ hkk0 ▸ hvk, mem_univ _⟩,
        hf_ext (fun r hr hn ↦ hrest r hr (hkk0 ▸ hn)) h1 h2⟩

private lemma card_diag_inter_eSingle_common {N q : ℕ} (hq : 2 ≤ q) (hN : 3 ≤ N)
    {u u' w₁ w₂ : Fin N → Fin q} {k₀ p₁ p₂ : Fin N}
    (hp12 : p₁ < p₂) (hk₀1 : k₀ ≠ p₁) (hk₀2 : k₀ ≠ p₂) (hS : diffSupp u u' = {p₁, p₂})
    {a b c₁ c₂ d₀ : Fin q} (hab : a ≠ b) (hc : c₁ ≠ c₂)
    (hu_p1 : u p₁ = a) (hu_p2 : u p₂ = b) (hup_p1 : u' p₁ = b) (hup_p2 : u' p₂ = a)
    (hu_k0 : u k₀ = c₂) (hw1_k0 : w₁ k₀ = c₁) (hw2_k0 : w₂ k₀ = c₁)
    (hw1_p1 : w₁ p₁ = d₀) (hw1_p2 : w₁ p₂ = b) (hw2_p1 : w₂ p₁ = d₀) (hw2_p2 : w₂ p₂ = a)
    (hout : ∀ k ∉ ({k₀, p₁, p₂} : Finset (Fin N)), u k = w₁ k ∧ u k = w₂ k) :
    ((subBallInter 2 u u' ∩ (subBallFinset 2 w₁ ∪ subBallFinset 2 w₂)).card : ℤ) =
      if d₀ = a ∨ d₀ = b then ((q : ℤ) - 1) * ((N : ℤ) + 1) + (q : ℤ) else 5 * (q : ℤ) - 4 := by
  let T := subBallInter 2 u u' ∩ (subBallFinset 2 w₁ ∪ subBallFinset 2 w₂)
  let T₀ := T.filter (fun v ↦ ∀ k ∉ ({p₁, p₂} : Finset (Fin N)), v k = u k)
  let Taa := T.filter (fun v ↦ ((univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ u k)).card = 1 ∧
      v p₁ = a ∧ v p₂ = a)
  let Tbb := T.filter (fun v ↦ ((univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ u k)).card = 1 ∧
      v p₁ = b ∧ v p₂ = b)
  have hT_eq : T = T₀ ∪ (Taa ∪ Tbb) := by
    ext v; simp only [mem_union, mem_filter, T₀, Taa, Tbb]
    refine ⟨fun hv ↦ ?_, by rintro (⟨hv, _⟩ | (⟨hv, _⟩ | ⟨hv, _⟩)) <;> exact hv⟩
    have hmem := (lem_Cap_SE_two hp12 hS v).mp (mem_inter.mp hv).1
    rw [hu_p1, hu_p2, hup_p1, hup_p2] at hmem
    rcases hmem with h0 | ⟨hc1, ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩⟩
    exacts [Or.inl ⟨hv, h0⟩, Or.inr (Or.inl ⟨hv, hc1, ha1, ha2⟩),
      Or.inr (Or.inr ⟨hv, hc1, hb1, hb2⟩)]
  have hdisj_ab : Disjoint Taa Tbb := disjoint_left.mpr fun v h1 h2 ↦
    hab (((mem_filter.mp h1).2.2.1).symm.trans (mem_filter.mp h2).2.2.1)
  have hdisj_0 : Disjoint T₀ (Taa ∪ Tbb) := disjoint_left.mpr fun v h0 h12 ↦ by
    rcases mem_union.mp h12 with h | h <;> exact lem_Cap_SE_two_exclusive v u u' p₁ p₂
      ⟨(mem_filter.mp h0).2, (mem_filter.mp h).2.1, by
        first | exact Or.inl (hu_p1 ▸ hup_p2 ▸ (mem_filter.mp h).2.2)
              | exact Or.inr (hup_p1 ▸ hu_p2 ▸ (mem_filter.mp h).2.2)⟩
  have hcard_T : T.card = T₀.card + (Taa.card + Tbb.card) := by
    rw [hT_eq, card_union_of_disjoint hdisj_0, card_union_of_disjoint hdisj_ab]
  have hd_pair : ∀ v : Fin N → Fin q, (∀ k ∉ ({p₁, p₂} : Finset (Fin N)), v k = u k) →
      hammingDist w₁ v =
        (if c₂ ≠ c₁ then 1 else 0) + (if v p₁ ≠ d₀ then 1 else 0) + (if v p₂ ≠ b then 1 else 0) ∧
      hammingDist w₂ v =
        (if c₂ ≠ c₁ then 1 else 0) + (if v p₁ ≠ d₀ then 1 else 0) +
          (if v p₂ ≠ a then 1 else 0) := fun v h0 ↦ by
    have hvk0 : v k₀ = c₂ := (h0 k₀ (by simp [hk₀1, hk₀2])).trans hu_k0
    have hd1 := hammingDist_eq3 v w₁ hk₀1 hk₀2 hp12.ne fun k hk ↦
      (h0 k fun hm ↦ hk (mem_insert_of_mem hm)).trans (hout k hk).1
    have hd2 := hammingDist_eq3 v w₂ hk₀1 hk₀2 hp12.ne fun k hk ↦
      (h0 k fun hm ↦ hk (mem_insert_of_mem hm)).trans (hout k hk).2
    rw [hvk0, hw1_k0, hw1_p1, hw1_p2, hammingDist_comm v w₁] at hd1
    rw [hvk0, hw2_k0, hw2_p1, hw2_p2, hammingDist_comm v w₂] at hd2; exact ⟨hd1, hd2⟩
  have hT0_iff : ∀ v : Fin N → Fin q,
      v ∈ T₀ ↔ (∀ k ∉ ({p₁, p₂} : Finset (Fin N)), v k = u k) ∧
        (v p₁ = d₀ ∨ v p₂ = a ∨ v p₂ = b) := fun v ↦ by
    simp only [mem_filter, mem_inter, mem_union, mem_subBallFinset, T₀, T]
    refine ⟨fun ⟨⟨_, hw⟩, h0⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hdisj⟩ ↦ ?_⟩
    · obtain ⟨hd1, hd2⟩ := hd_pair v h0
      rcases hw with hd | hd <;> [rw [hd1] at hd; rw [hd2] at hd] <;>
        by_cases h1 : v p₁ = d₀ <;> by_cases h2 : v p₂ = b <;> by_cases h3 : v p₂ = a <;>
        simp_all [hc.symm]
    · obtain ⟨hd1, hd2⟩ := hd_pair v h0
      refine ⟨⟨(lem_Cap_SE_two hp12 hS v).mpr (Or.inl h0), ?_⟩, h0⟩
      rcases hdisj with h1 | h2 | h3
      · left; rw [hd1, h1]; split_ifs <;> omega
      · right; rw [hd2, h2]; split_ifs <;> omega
      · left; rw [hd1, h3]; split_ifs <;> omega
  have hT0_card : T₀.card = 3 * q - 2 := by
    let F := (univ : Finset (Fin q × Fin q)).filter (fun y ↦ y.1 = d₀ ∨ y.2 = a ∨ y.2 = b)
    have hbij : T₀.card = F.card := card_bij (fun v _ ↦ (v p₁, v p₂))
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, ((hT0_iff v).mp hv).2⟩)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ funext fun k ↦ by
        by_cases h1 : k = p₁; · exact h1 ▸ congrArg Prod.fst heq
        · by_cases h2 : k = p₂; · exact h2 ▸ congrArg Prod.snd heq
          · exact (((hT0_iff v₁).mp hv₁).1 k (by simp [h1, h2])).trans
              (((hT0_iff v₂).mp hv₂).1 k (by simp [h1, h2])).symm)
      (fun ⟨y₁, y₂⟩ hy ↦ ⟨fun k ↦ if k = p₁ then y₁ else if k = p₂ then y₂ else u k,
        (hT0_iff _).mpr ⟨fun k hk ↦ by
            simp only [mem_insert, mem_singleton, not_or] at hk; simp [hk.1, hk.2],
          by simp [hp12.ne.symm, (mem_filter.mp hy).2]⟩, by simp [hp12.ne.symm]⟩)
    rw [hbij, card_pair_or3 hq a b d₀ hab]
  have hTaa_card : Taa.card = if d₀ = a then (N - 2) * (q - 1) else q - 1 := by
    have hcomm : subBallFinset 2 w₁ ∪ subBallFinset 2 w₂ =
        subBallFinset 2 w₂ ∪ subBallFinset 2 w₁ := Finset.union_comm _ _
    simpa [T, Taa, hcomm] using card_T_branch hp12 hk₀1 hk₀2 hab hc hu_k0 hw2_k0 hw1_k0
      hw2_p1 hw2_p2 hw1_p1 hw1_p2 (fun v hc1 h1 h2 ↦
        (lem_Cap_SE_two hp12 hS v).mpr (Or.inr ⟨hc1, Or.inl ⟨hu_p1.symm ▸ h1, hup_p2.symm ▸ h2⟩⟩))
      (fun k hk ↦ ⟨(hout k hk).2, (hout k hk).1⟩)
  have hTbb_card : Tbb.card = if d₀ = b then (N - 2) * (q - 1) else q - 1 :=
    card_T_branch hp12 hk₀1 hk₀2 hab.symm hc hu_k0 hw1_k0 hw2_k0 hw1_p1 hw1_p2 hw2_p1 hw2_p2
      (fun v hc1 h1 h2 ↦
        (lem_Cap_SE_two hp12 hS v).mpr (Or.inr ⟨hc1, Or.inr ⟨hup_p1.symm ▸ h1, hu_p2.symm ▸ h2⟩⟩))
      hout
  change (T.card : ℤ) = _; rw [hcard_T, hT0_card, hTaa_card, hTbb_card]
  by_cases hda : d₀ = a <;> by_cases hdb : d₀ = b
  · exact absurd (hda.symm.trans hdb) hab
  · simp only [hda, hab, true_or, ↓reduceIte]
    zify [show 1 ≤ q by omega, show 2 ≤ N by omega, show 2 ≤ 3 * q by omega]; ring
  · simp only [hdb, hab.symm, or_true, ↓reduceIte]
    zify [show 1 ≤ q by omega, show 2 ≤ N by omega, show 2 ≤ 3 * q by omega]; ring
  · simp only [hda, hdb, or_self, ↓reduceIte]
    zify [show 1 ≤ q by omega, show 2 ≤ 3 * q by omega]; ring

private lemma runIndex_xp_i1_i2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    runIndex x' i₁ = τ'.val ∧ runIndex x' i₂ = τ'.val + 1 := by
  have h1 : runIndex x' i₁ = τ'.val := by
    rw [← hs.end_eq_i1_right, hs.isRunEndpoints_right.runIndex_eq τ']
  have hconsec := hs.swap.consec
  have hi1_end : i₁ ∈ runEndpoints x' := by
    rw [← hs.end_eq_i1_right]
    exact ((isRunEndpoints_iff_range.mp hs.isRunEndpoints_right).2 _).mp ⟨τ', rfl⟩
  have hfxp : (runEndpoints x').filter (fun e ↦ e < i₂) =
      insert i₁ ((runEndpoints x').filter (fun e ↦ e < i₁)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨he, hlt⟩ ↦ ?_, by
        rintro (rfl | ⟨he, hlt⟩)
        exacts [⟨hi1_end, hs.swap.lt⟩, ⟨he, lt_trans hlt hs.swap.lt⟩]⟩
    rcases eq_or_lt_of_le (show e.val ≤ i₁.val by have : e.val < i₂.val := hlt; omega) with
      heq | hlt'
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr ⟨he, Fin.lt_def.mpr hlt'⟩
  refine ⟨h1, ?_⟩
  rw [runIndex_def, hfxp, card_insert_of_notMem (by simp), ← runIndex_def, h1, add_comm]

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

private lemma card_ePair_inter_eSingle_le (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (ℓ : Fin m) {y : Fin n → Fin q} {d₁ d₂ : ℕ}
    (hy : ∀ v ∈ ePair x x' (j ℓ) (j ℓ), hammingDist (TauCeti.deleteAt y (j ℓ)) v ≤ 2)
    (hd1 : hammingDist (TauCeti.deleteAt y (j ℓ)) (TauCeti.deleteAt x' i₁) = d₁)
    (hd2 : hammingDist (TauCeti.deleteAt y (j ℓ)) (TauCeti.deleteAt x' i₂) = d₂) :
    ((3 ≤ d₁ ∧ 4 ≤ d₂) ∨ (4 ≤ d₁ ∧ 3 ≤ d₂) →
      (ePair x x' (j ℓ) (j ℓ) ∩ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6 * q) ∧
    ((4 ≤ d₁ ∧ 5 ≤ d₂) ∨ (5 ≤ d₁ ∧ 4 ≤ d₂) →
      (ePair x x' (j ℓ) (j ℓ) ∩ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6) ∧
    (5 ≤ d₁ → 5 ≤ d₂ →
      Disjoint (ePair x x' (j ℓ) (j ℓ)) (eSingle x x' i₁ ∪ eSingle x x' i₂)) := by
  have hq := hs.swap.two_le_q
  have hA : ePair x x' (j ℓ) (j ℓ) ⊆ subBallFinset 2 (TauCeti.deleteAt y (j ℓ)) :=
    fun v hv ↦ mem_subBallFinset.mpr (hy v hv)
  have hB1 : eSingle x x' i₁ ⊆ subBallFinset 2 (TauCeti.deleteAt x' i₂) := by
    rw [(claim_one_eSingle_first hs.swap).1, (claim_one_eSingle_first hs.swap).2]
  have hB2 : eSingle x x' i₂ ⊆ subBallFinset 2 (TauCeti.deleteAt x' i₁) := by
    rw [(claim_one_eSingle_second hs.swap).1, (claim_one_eSingle_second hs.swap).2]
  have b1 := card_inter_le_of_dist hq hA hB1; have b2 := card_inter_le_of_dist hq hA hB2
  rw [hd2] at b1; rw [hd1] at b2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 ↦ disjoint_union_right.mpr ⟨b1.2.2 h2, b2.2.2 h1⟩⟩
  · rw [inter_union_distrib_left]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (card_union_le _ _).trans (by have := b1.2.1 h2; have := b2.1 h1; omega)
    · exact (card_union_le _ _).trans (by have := b1.1 h2; have := b2.2.1 h1; omega)
  · rw [inter_union_distrib_left]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [disjoint_iff_inter_eq_empty.mp (b1.2.2 h2), empty_union]; exact b2.2.1 h1
    · rw [disjoint_iff_inter_eq_empty.mp (b2.2.2 h1), union_empty]; exact b1.2.1 h2

end

/-! ### Claim 8 and Repaired Claim 8 Part 2.2 -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma card_diag_inter_eSingle_interval (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) {qhi : Fin n}
    (hk₀_lt : (j ℓ).val + 1 < i₁.val)
    (hq1 : (j ℓ).val < qhi.val) (hq2 : qhi.val ≤ i₁.val) (hi1_le : i₁.val - 1 ≤ qhi.val)
    (hconst_q : ∀ r : Fin n, (j ℓ).val < r.val → r.val ≤ qhi.val → x r = x qhi)
    (hc : x (j ℓ) ≠ x qhi) :
    ((ePair x x' (j ℓ) (j ℓ) ∩ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      if x qhi = x i₁ ∨ x qhi = x i₂ then ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ)
      else 5 * (q : ℤ) - 4 := by
  have hconsec := hs.swap.consec; have hn4 : 4 ≤ n := by have := i₂.isLt; omega
  let p₁ : Fin (n - 1) := ⟨i₁.val - 1, by omega⟩; let p₂ : Fin (n - 1) := ⟨i₂.val - 1, by omega⟩
  let k₀ : Fin (n - 1) := ⟨(j ℓ).val, by omega⟩
  obtain ⟨hp12, hS, hux1, hupx1, hux2, hupx2⟩ := deleteAt_diag_diffSupp_of_lt hs hℓ
    (p₁ := p₁) (p₂ := p₂) (by dsimp [p₁]; omega) (by dsimp [p₂]; omega)
  obtain ⟨_, _, _, hne_ab, _⟩ := rem_both_i1_i2 hs.swap
  rw [ePair_def, (claim_one_eSingle_first hs.swap).1, (claim_one_eSingle_second hs.swap).1]
  have hout : ∀ k ∉ ({k₀, p₁, p₂} : Finset (Fin (n - 1))),
      TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x i₁ k ∧
      TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x i₂ k := fun k hk ↦ by
    simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hk
    rcases lt_or_ge k.val (j ℓ).val with h1 | h1
    · rw [deleteAt_lt x (j ℓ) k h1, deleteAt_lt x i₁ k (by omega), deleteAt_lt x i₂ k (by omega)]
      exact ⟨rfl, rfl⟩
    · rcases lt_or_ge k.val qhi.val with h2 | h2
      · have hkn : k.val + 1 < n := by have := k.isLt; omega
        have hk_gt : (j ℓ).val < k.val := by
          have : k.val ≠ (j ℓ).val := hk.1
          change (j ℓ).val ≤ k.val at h1; omega
        rw [deleteAt_ge x (j ℓ) k h1, deleteAt_lt x i₁ k (by omega), deleteAt_lt x i₂ k (by omega),
          hconst_q ⟨k.val + 1, hkn⟩ (by dsimp; omega) h2,
          hconst_q ⟨k.val, Nat.lt_of_succ_lt hkn⟩ hk_gt h2.le]
        exact ⟨rfl, rfl⟩
      · have hk_n1 : k.val ≠ i₁.val - 1 := fun h ↦ hk.2.1 (by dsimp [p₁]; exact h)
        have hk_n2 : k.val ≠ i₂.val - 1 := fun h ↦ hk.2.2 (by dsimp [p₂]; exact h)
        rw [deleteAt_ge x (j ℓ) k (by omega), deleteAt_ge x i₁ k (by omega),
          deleteAt_ge x i₂ k (by omega)]; exact ⟨rfl, rfl⟩
  have hmain := card_diag_inter_eSingle_common (u := TauCeti.deleteAt x (j ℓ))
    (u' := TauCeti.deleteAt x' (j ℓ)) (w₁ := TauCeti.deleteAt x i₁)
    (w₂ := TauCeti.deleteAt x i₂) hs.swap.two_le_q (by omega) hp12
    (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [k₀, p₁]; omega)))
    (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [k₀, p₂]; omega))) hS hne_ab hc hux1 hux2 hupx1 hupx2
    ((deleteAt_ge x (j ℓ) k₀ (by dsimp [k₀]; omega)).trans
      (hconst_q _ (by dsimp [k₀]; omega) (by dsimp [k₀]; omega)))
    ((deleteAt_lt x i₁ k₀ (by dsimp [k₀]; omega)).trans (by simp [k₀]))
    ((deleteAt_lt x i₂ k₀ (by dsimp [k₀]; omega)).trans (by simp [k₀]))
    ((deleteAt_lt x i₁ p₁ (by dsimp [p₁]; omega)).trans
      (hconst_q _ (by dsimp [p₁]; omega) (by dsimp [p₁]; omega)))
    ((deleteAt_ge x i₁ p₂ (by dsimp [p₂]; omega)).trans
      (congrArg x (Fin.ext (by dsimp [p₂]; omega))))
    ((deleteAt_lt x i₂ p₁ (by dsimp [p₁]; omega)).trans
      (hconst_q _ (by dsimp [p₁]; omega) (by dsimp [p₁]; omega)))
    ((deleteAt_lt x i₂ p₂ (by dsimp [p₂]; omega)).trans
      (congrArg x (Fin.ext (by dsimp [p₂]; omega)))) hout
  rwa [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega] at hmain

/-- Claim 8, Part 1.1: if $\sigma_1 > 0$ and $1 \le \tau$ ($0$-based), then
$|E^{j_{\tau-1}}_{j_{\tau-1}} \cap (E^{i_1} \cup E^{i_2})| = (q - 1)n + q$. -/
theorem claim_eight_one_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : 0 < sigma1 j τ) (hτ : 1 ≤ τ.val) :
    ((ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) := by
  let ℓ : Fin m := ⟨τ.val - 1, by omega⟩; have hlt := hs.prev_lt_left hτ
  have hlt1 : (j ℓ).val + 1 < i₁.val := by
    have : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hlt
    rw [sigma1_of_pos j hτ, hs.end_eq_i1_left] at hσ₁; dsimp [ℓ]; omega
  simpa using card_diag_inter_eSingle_interval hs (ℓ := ℓ) (by dsimp [ℓ]; omega)
    (qhi := i₁) hlt1 hlt le_rfl (by omega)
    (fun r hr1 hr2 ↦ by
      have : i₁.val - sigma1 j τ = (j ℓ).val + 1 := by
        rw [sigma1_of_pos j hτ, hs.end_eq_i1_left]; dsimp [ℓ]; omega
      exact (eq_seqx_form hs).2.2.1 r (by omega) hr2)
    ((form_x_xp_1 hs).2.2.2.2.2.1 hτ)

/-- Claim 8, Part 1.2: if $\sigma_1 > 0$, then $|E^{j_\ell}_{j_\ell} \cap (E^{i_1} \cup E^{i_2})|
\le 6q$ for $\ell = \tau - 2$ and $\le 6$ for $\ell = \tau - 3$ ($0$-based). -/
theorem claim_eight_one_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : 0 < sigma1 j τ) :
    (∀ h2 : 2 ≤ τ.val,
      (ePair x x' (j ⟨τ.val - 2, by omega⟩) (j ⟨τ.val - 2, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6 * q) ∧
    (∀ h3 : 3 ≤ τ.val,
      (ePair x x' (j ⟨τ.val - 3, by omega⟩) (j ⟨τ.val - 3, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6) := by
  obtain ⟨hτ', hidx⟩ := hs.runIndex_xp_left.1 hσ₁; obtain ⟨hi1, hi2⟩ := runIndex_xp_i1_i2 hs
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · let ℓ : Fin m := ⟨τ.val - 2, by omega⟩
    exact (card_ePair_inter_eSingle_le hs ℓ (d₁ := 3) (d₂ := 4) (fun _ hv ↦ (mem_ePair.mp hv).2)
      (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by dsimp [ℓ]; omega), hi1, hτ']
          dsimp [ℓ]; omega)
      (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by dsimp [ℓ]; omega), hi2, hτ']
          dsimp [ℓ]; omega)).1 (Or.inl ⟨by omega, by omega⟩)
  · let ℓ : Fin m := ⟨τ.val - 3, by omega⟩
    exact (card_ePair_inter_eSingle_le hs ℓ (d₁ := 4) (d₂ := 5) (fun _ hv ↦ (mem_ePair.mp hv).2)
      (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by dsimp [ℓ]; omega), hi1, hτ']
          dsimp [ℓ]; omega)
      (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by dsimp [ℓ]; omega), hi2, hτ']
          dsimp [ℓ]; omega)).2.1 (Or.inl ⟨by omega, by omega⟩)

/-- Claim 8, Part 1.3: if $\sigma_1 > 0$ and $\ell + 4 \le \tau$ ($0$-based), then
$E^{j_\ell}_{j_\ell}$ is disjoint from $E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight_one_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : 0 < sigma1 j τ) {ℓ : Fin m} (hℓ : ℓ.val + 4 ≤ τ.val) :
    Disjoint (ePair x x' (j ℓ) (j ℓ)) (eSingle x x' i₁ ∪ eSingle x x' i₂) := by
  obtain ⟨hτ', hidx⟩ := hs.runIndex_xp_left.1 hσ₁; obtain ⟨hi1, hi2⟩ := runIndex_xp_i1_i2 hs
  exact (card_ePair_inter_eSingle_le hs ℓ
    (d₁ := τ.val + 1 - ℓ.val) (d₂ := τ.val + 2 - ℓ.val) (fun _ hv ↦ (mem_ePair.mp hv).2)
    (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by omega), hi1, hτ']; omega)
    (by rw [hammingDist_deleteAt_self_eq_natAbs, hidx ℓ (by omega), hi2, hτ']; omega)).2.2
    (by omega) (by omega)

/-- Claim 8, Part 2.1: if $\sigma_1 = 0$ and $1 \le \tau$ ($0$-based), then
$E^{j_{\tau-1}}_{j_{\tau-1}} \subseteq E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight_two_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : sigma1 j τ = 0) (hτ : 1 ≤ τ.val) :
    ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩) ⊆
      eSingle x x' i₁ ∪ eSingle x x' i₂ := by
  let ℓ : Fin m := ⟨τ.val - 1, by omega⟩; have hℓ : ℓ.val < τ.val := by dsimp [ℓ]; omega
  have hjℓ_eq : (j ℓ).val + 1 = i₁.val := by
    have hlt := hs.prev_lt_left hτ; rw [sigma1_of_pos j hτ, hs.end_eq_i1_left] at hσ₁
    have : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hlt
    change (j ⟨τ.val - 1, by omega⟩).val + 1 = i₁.val; omega
  have hconsec := hs.swap.consec; have hn3 : 3 ≤ n := by have := i₂.isLt; omega
  let p₁ : Fin (n - 1) := ⟨i₁.val - 1, by omega⟩; let p₂ : Fin (n - 1) := ⟨i₂.val - 1, by omega⟩
  obtain ⟨hp12, hS, hux1, hupx1, hux2, hupx2⟩ := deleteAt_diag_diffSupp_of_lt hs hℓ
    (p₁ := p₁) (p₂ := p₂) (by dsimp [p₁]; omega) (by dsimp [p₂]; omega)
  have hagree : ∀ (d : Fin n), (j ℓ).val + 1 ≤ d.val → d.val ≤ i₂.val → ∀ k : Fin (n - 1),
      k ∉ ({p₁, p₂} : Finset (Fin (n - 1))) →
      TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x d k := fun d hd1 hd2 k hk ↦ by
    simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hk; dsimp [p₁, p₂] at hk
    rcases lt_or_ge k.val (j ℓ).val with hlt | hge
    · rw [deleteAt_lt x (j ℓ) k hlt, deleteAt_lt x d k (by omega)]
    · rw [deleteAt_ge x (j ℓ) k hge, deleteAt_ge x d k (by omega)]
  have hp2_i1 : TauCeti.deleteAt x i₁ p₂ = x i₂ :=
    (deleteAt_ge x i₁ p₂ (by dsimp [p₂]; omega)).trans (congrArg x (Fin.ext (by dsimp [p₂]; omega)))
  have hp2_i2 : TauCeti.deleteAt x i₂ p₂ = x i₁ :=
    (deleteAt_lt x i₂ p₂ (by dsimp [p₂]; omega)).trans (congrArg x (Fin.ext (by dsimp [p₂]; omega)))
  intro v hv
  rw [ePair_def, lem_Cap_SE_two hp12 hS v, hux1, hux2, hupx1, hupx2] at hv
  rw [mem_union, (claim_one_eSingle_first hs.swap).1, (claim_one_eSingle_second hs.swap).1,
    mem_subBallFinset, mem_subBallFinset]
  have dist_le2 : ∀ {w : Fin (n - 1) → Fin q} {S : Finset (Fin (n - 1))},
      S.card ≤ 2 → (∀ k ∉ S, v k = w k) → hammingDist w v ≤ 2 := fun {w S} hS hw ↦ by
    rw [hammingDist_comm]; exact (card_le_card fun k hk ↦ by
      rw [mem_filter] at hk; by_contra hn; exact hk.2 (hw k hn)).trans hS
  have h1_step : ∀ {w : Fin (n - 1) → Fin q},
      ((univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k)).card = 1 →
      (∀ r ∉ ({p₁, p₂} : Finset (Fin (n - 1))), TauCeti.deleteAt x (j ℓ) r = w r) →
      v p₂ = w p₂ → hammingDist w v ≤ 2 := fun {w} hc1 hag hp2_eq ↦ by
    obtain ⟨k₀, hk₀⟩ := card_eq_one.mp hc1
    have hkm : k₀ ∈ ({k₀} : Finset (Fin (n - 1))) := mem_singleton_self k₀
    rw [← hk₀, mem_filter, mem_sdiff] at hkm
    refine dist_le2 (S := {p₁, k₀})
      (card_pair (fun h : p₁ = k₀ ↦ hkm.1.2 (by simp [h]))).le fun r hr ↦ ?_
    simp only [mem_insert, mem_singleton, not_or] at hr
    by_cases hr2 : r = p₂
    · exact hr2 ▸ hp2_eq
    · have hvr : v r = TauCeti.deleteAt x (j ℓ) r := by
        by_contra hne_v; exact hr.2 (mem_singleton.mp (hk₀ ▸ mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hr.1, hr2]⟩, hne_v⟩))
      exact hvr.trans (hag r (by simp [hr.1, hr2]))
  rcases hv with h0 | ⟨hc1, ⟨_, ha2⟩ | ⟨_, hb2⟩⟩
  · exact Or.inr (dist_le2 (card_pair hp12.ne).le fun k hk ↦
      (h0 k hk).trans (hagree i₂ (by omega) le_rfl k hk))
  · exact Or.inr (h1_step hc1 (hagree i₂ (by omega) le_rfl) (by rw [ha2, hp2_i2]))
  · exact Or.inl (h1_step hc1 (hagree i₁ (by omega) (by omega)) (by rw [hb2, hp2_i1]))

/-- Repaired Claim 8, Part 2.2 ($\ell = \tau - 2$): if $\sigma_1 = 0$ and $2 \le \tau$ ($0$-based),
then $|E^{j_{\tau-2}}_{j_{\tau-2}} \cap (E^{i_1} \cup E^{i_2})|$ equals $(q - 1)n + q$ when
$x_{j_{\tau-1}} = x_{i_2}$ and $5q - 4$ when $x_{j_{\tau-1}} \neq x_{i_2}$. -/
theorem claim_eight_two_two_exact (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₁ : sigma1 j τ = 0) (h2 : 2 ≤ τ.val) :
    ((ePair x x' (j ⟨τ.val - 2, by omega⟩) (j ⟨τ.val - 2, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ)
      else 5 * (q : ℤ) - 4 := by
  let ℓ : Fin m := ⟨τ.val - 2, by omega⟩; let prev : Fin m := ⟨τ.val - 1, by omega⟩
  obtain ⟨hmono, _, hconst, hsep⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  have hj_prev : (j prev).val + 1 = i₁.val := by
    have hlt := hs.prev_lt_left (by omega : 0 < τ.val)
    rw [sigma1_of_pos j (by omega), hs.end_eq_i1_left] at hσ₁
    have : (j ⟨τ.val - 1, by omega⟩).val < i₁.val := hlt; dsimp [prev]; omega
  have hjℓ : (j ℓ).val < (j prev).val := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hc_prev : ∀ r : Fin n, (j ℓ).val < r.val → r.val ≤ (j prev).val → x r = x (j prev) :=
    fun r hr1 hr2 ↦ hconst prev r (j prev) (fun _ ↦ Fin.lt_def.mpr hr1)
      (Fin.le_iff_val_le_val.mpr hr2) (fun _ ↦ hjℓ) le_rfl
  have hxp_sep : x (j ℓ) ≠ x (j prev) := by
    have hsuc : (j ℓ).val + 1 < n := by have := i₁.isLt; omega
    simpa [hc_prev ⟨(j ℓ).val + 1, hsuc⟩ (by dsimp; omega) (by dsimp; omega)] using hsep ℓ hsuc
  have hne_prev_a : x (j prev) ≠ x i₁ := (form_x_xp_1 hs).2.2.2.2.2.1 (by omega)
  have hmain := card_diag_inter_eSingle_interval hs (ℓ := ℓ) (by dsimp [ℓ]; omega) (qhi := j prev)
    (by omega) hjℓ (by omega) (by omega) hc_prev hxp_sep
  dsimp only [ℓ, prev] at hmain hne_prev_a
  rw [hmain]; by_cases hx : x (j ⟨τ.val - 1, by omega⟩) = x i₂ <;> simp [hx, hne_prev_a]

/-- Claim 8, Part 2.2 (tail indices $\ell \in \{\tau - 3, \tau - 4\}$): if $\sigma_1 = 0$, then
$|E^{j_\ell}_{j_\ell} \cap (E^{i_1} \cup E^{i_2})| \le 6q$ for $\ell = \tau - 3$ and $\le 6$ for
$\ell = \tau - 4$ ($0$-based). -/
theorem claim_eight_two_two_tail (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (_ : sigma1 j τ = 0) :
    (∀ h3 : 3 ≤ τ.val,
      (ePair x x' (j ⟨τ.val - 3, by omega⟩) (j ⟨τ.val - 3, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6 * q) ∧
    (∀ h4 : 4 ≤ τ.val,
      (ePair x x' (j ⟨τ.val - 4, by omega⟩) (j ⟨τ.val - 4, by omega⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6) := by
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · let ℓ : Fin m := ⟨τ.val - 3, by omega⟩
    exact (card_ePair_inter_eSingle_le hs ℓ (d₁ := 4) (d₂ := 3) (fun _ hv ↦ (mem_ePair.mp hv).1)
      (by rw [rem_dst_subseq_i1 hs (by dsimp [ℓ]; omega)]; dsimp [ℓ]; omega)
      (by rw [rem_dst_subseq_i2 hs (by dsimp [ℓ]; omega)]; dsimp [ℓ]; omega)).1
      (Or.inr ⟨by omega, by omega⟩)
  · let ℓ : Fin m := ⟨τ.val - 4, by omega⟩
    exact (card_ePair_inter_eSingle_le hs ℓ (d₁ := 5) (d₂ := 4) (fun _ hv ↦ (mem_ePair.mp hv).1)
      (by rw [rem_dst_subseq_i1 hs (by dsimp [ℓ]; omega)]; dsimp [ℓ]; omega)
      (by rw [rem_dst_subseq_i2 hs (by dsimp [ℓ]; omega)]; dsimp [ℓ]; omega)).2.1
      (Or.inr ⟨by omega, by omega⟩)

/-- Claim 8, Part 2.3: if $\sigma_1 = 0$ and $\ell + 5 \le \tau$ ($0$-based), then
$E^{j_\ell}_{j_\ell}$ is disjoint from $E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight_two_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (_ : sigma1 j τ = 0) {ℓ : Fin m} (hℓ : ℓ.val + 5 ≤ τ.val) :
    Disjoint (ePair x x' (j ℓ) (j ℓ)) (eSingle x x' i₁ ∪ eSingle x x' i₂) :=
  (card_ePair_inter_eSingle_le hs ℓ (fun _ hv ↦ (mem_ePair.mp hv).1)
    (rem_dst_subseq_i1 hs (by omega)) (rem_dst_subseq_i2 hs (by omega))).2.2
    (by omega) (by omega)

private lemma ePair_diag_inter_card_le_two_mul_q (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (h2 : 2 ≤ τ.val) :
    (ePair x x' (j ⟨τ.val - 2, by omega⟩) (j ⟨τ.val - 2, by omega⟩) ∩
      ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩)).card ≤ 2 * q := by
  have h1 := claim_seven_sdiff_one hs (ℓ := ⟨τ.val - 2, by omega⟩) (by dsimp; omega)
  have h0 := (card_ePair_diag_of_lt_tau hs (ℓ := ⟨τ.val - 2, by omega⟩) (by dsimp; omega)).2
  have hc := card_sdiff_add_card_inter
    (ePair x x' (j ⟨τ.val - 2, by omega⟩) (j ⟨τ.val - 2, by omega⟩))
    (ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩))
  rw [show (⟨(⟨τ.val - 2, by omega⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) =
      ⟨τ.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
  zify at hc; linarith

/-- Claim 4 (left diagonal union minus $E^{i_1} \cup E^{i_2}$): for $1 \le \tau$ ($0$-based),
explicit lower and upper integer bounds on `|(leftDiagUnion \ (eSingle i₁ ∪ eSingle i₂))|`, where
$\delta_1 = 1$ iff $\sigma_1 = 0 \land 2 \le \tau \land x_{j_{\tau-1}} = x_{i_2}$. -/
theorem card_leftDiagUnion_sdiff_eSingle (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : 1 ≤ τ.val) :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let δ₁ : ℤ := if sigma1 j τ = 0 ∧ 2 ≤ τ.val then
        if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then 1 else 0 else 0
    let main : ℤ := ((q : ℤ) - 1) *
        (2 * (τ.val : ℤ) - 2 + (if 0 < sigma1 j τ then 1 else 0) - δ₁) * (n : ℤ) +
      ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((τ.val : ℤ) + 1)
    main - (2 * (q : ℤ) ^ 2 + 18 * (q : ℤ)) ≤ ((leftDiagUnion x x' j τ \ M).card : ℤ) ∧
      ((leftDiagUnion x x' j τ \ M).card : ℤ) ≤ main + 18 * (q : ℤ) := by
  have hq : 2 ≤ q := hs.swap.two_le_q
  set M := eSingle x x' i₁ ∪ eSingle x x' i₂; set L := leftDiagUnion x x' j τ
  have hL_card := card_leftDiagUnion hs hτ
  have hsd_eq : L.card = (L \ M).card + (L ∩ M).card := (card_sdiff_add_card_inter L M).symm
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  let S (k : ℕ) :=
    if hk : k ≤ τ.val then ePair x x' (j ⟨τ.val - k, by omega⟩) (j ⟨τ.val - k, by omega⟩) ∩ M
    else ∅
  have hS_mem : ∀ {k : ℕ} (hk : k ≤ τ.val) {ℓ : Fin m} {v}, ℓ.val + k = τ.val →
      v ∈ ePair x x' (j ℓ) (j ℓ) → v ∈ M → v ∈ S k := fun {k} hk {ℓ v} hlk hv hvm ↦ by
    dsimp [S]; rw [dite_eq_left hk]; refine mem_inter.mpr ⟨?_, hvm⟩
    rwa [show (⟨τ.val - k, by omega⟩ : Fin m) = ℓ from Fin.ext (by dsimp; omega)]
  have hS_sub : ∀ {k : ℕ} (hk : k ≤ τ.val) (_ : 1 ≤ k), S k ⊆ L ∩ M := fun {k} hk _ v hv ↦ by
    dsimp [S] at hv; rw [dite_eq_left hk, mem_inter] at hv
    exact mem_inter.mpr ⟨mem_leftDiagUnion.mpr ⟨⟨τ.val - k, by omega⟩, by dsimp; omega, hv.1⟩,
      hv.2⟩
  have h_alg2 : ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((τ.val : ℤ) + 1) =
      ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (τ.val : ℤ) + (q : ℤ) ^ 2 - 8 * (q : ℤ) + 4 := by ring
  by_cases hσ : 0 < sigma1 j τ
  · have hsub : L ∩ M ⊆ S 1 ∪ S 2 ∪ S 3 := fun v hv ↦ by
      rw [mem_inter, mem_leftDiagUnion] at hv; obtain ⟨⟨ℓ, hℓ, hv_ℓ⟩, hv_m⟩ := hv
      by_cases h4 : ℓ.val + 4 ≤ τ.val
      · exact False.elim (disjoint_left.mp (claim_eight_one_three hs hσ h4) hv_ℓ hv_m)
      · rcases show ℓ.val + 1 = τ.val ∨ ℓ.val + 2 = τ.val ∨ ℓ.val + 3 = τ.val by omega with
          ha | ha | ha
        exacts [mem_union_left _ (mem_union_left _ (hS_mem hτ ha hv_ℓ hv_m)),
          mem_union_left _ (mem_union_right _ (hS_mem (by omega) ha hv_ℓ hv_m)),
          mem_union_right _ (hS_mem (by omega) ha hv_ℓ hv_m)]
    have hc1 : ((S 1).card : ℤ) = ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) := by
      dsimp [S]; rw [dite_eq_left hτ]; exact claim_eight_one_one hs hσ hτ
    have hc2 : ((S 2).card : ℤ) ≤ 6 * (q : ℤ) := by
      dsimp [S]; split_ifs with h2
      · exact_mod_cast (claim_eight_one_two hs hσ).1 h2
      · simp
    have hc3 : ((S 3).card : ℤ) ≤ 6 := by
      dsimp [S]; split_ifs with h3
      · exact_mod_cast (claim_eight_one_two hs hσ).2 h3
      · simp
    have hL_inter_le : ((L ∩ M).card : ℤ) ≤ ((q : ℤ) - 1) * (n : ℤ) + 7 * (q : ℤ) + 6 := by
      have h1 := card_le_card hsub; have h2 := card_union_le (S 1 ∪ S 2) (S 3)
      have h3 := card_union_le (S 1) (S 2); zify at h1 h2 h3; linarith
    have hL_inter_ge : ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ≤ ((L ∩ M).card : ℤ) := by
      have hle := card_le_card (hS_sub hτ le_rfl); zify at hle; linarith
    have hite2 : (if 2 ≤ τ.val then (2 : ℤ) else 0) ≤ 2 := by split_ifs <;> omega
    have hite2' : (0 : ℤ) ≤ if 2 ≤ τ.val then 2 else 0 := by split_ifs <;> omega
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
    have h_alg : ((q : ℤ) - 1) * (2 * (τ.val : ℤ) - 2 + 1 - 0) * (n : ℤ) =
        2 * ((q : ℤ) - 1) * (τ.val : ℤ) * (n : ℤ) - ((q : ℤ) - 1) * (n : ℤ) := by ring
    zify at hsd_eq; constructor <;> linarith
  · have hσ0 : sigma1 j τ = 0 := by omega
    have hite1 : (if 0 < sigma1 j τ then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hσ
    let E₁ := ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩)
    have hE1_card := (card_ePair_diag_of_lt_tau hs (ℓ := ⟨τ.val - 1, by omega⟩) (by dsimp; omega)).2
    have hS1_eq : S 1 = E₁ := by
      dsimp [S]; rw [dite_eq_left hτ, inter_eq_left.mpr (claim_eight_two_one hs hσ0 hτ)]
    by_cases h2 : 2 ≤ τ.val
    · have hsub_LM : L ∩ M ⊆ S 1 ∪ S 2 ∪ S 3 ∪ S 4 := fun v hv ↦ by
        rw [mem_inter, mem_leftDiagUnion] at hv; obtain ⟨⟨ℓ, hℓ, hv_ℓ⟩, hv_m⟩ := hv
        by_cases h5 : ℓ.val + 5 ≤ τ.val
        · exact False.elim (disjoint_left.mp (claim_eight_two_three hs hσ0 h5) hv_ℓ hv_m)
        · rcases show ℓ.val + 1 = τ.val ∨ ℓ.val + 2 = τ.val ∨
              ℓ.val + 3 = τ.val ∨ ℓ.val + 4 = τ.val by omega with ha | ha | ha | ha
          exacts [mem_union_left _ (mem_union_left _ (mem_union_left _ (hS_mem hτ ha hv_ℓ hv_m))),
            mem_union_left _ (mem_union_left _ (mem_union_right _ (hS_mem h2 ha hv_ℓ hv_m))),
            mem_union_left _ (mem_union_right _ (hS_mem (by omega) ha hv_ℓ hv_m)),
            mem_union_right _ (hS_mem (by omega) ha hv_ℓ hv_m)]
      have hc2_exact : ((S 2).card : ℤ) = if x (j ⟨τ.val - 1, by omega⟩) = x i₂ then
          ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) else 5 * (q : ℤ) - 4 := by
        dsimp [S]; rw [dite_eq_left h2]; exact claim_eight_two_two_exact hs hσ0 h2
      have hc3 : ((S 3).card : ℤ) ≤ 6 * (q : ℤ) := by
        dsimp [S]; split_ifs with h3
        · exact_mod_cast (claim_eight_two_two_tail hs hσ0).1 h3
        · simp
      have hc4 : ((S 4).card : ℤ) ≤ 6 := by
        dsimp [S]; split_ifs with h4
        · exact_mod_cast (claim_eight_two_two_tail hs hσ0).2 h4
        · simp
      have hLM_le : ((L ∩ M).card : ℤ) ≤
          (E₁.card : ℤ) + ((S 2).card : ℤ) + ((S 3).card : ℤ) + ((S 4).card : ℤ) := by
        have h1 := card_le_card hsub_LM; have h2' := card_union_le (S 1 ∪ S 2 ∪ S 3) (S 4)
        have h3' := card_union_le (S 1 ∪ S 2) (S 3); have h4' := card_union_le (S 1) (S 2)
        rw [hS1_eq] at h2' h3' h4' h1; zify at h1 h2' h3' h4'; linarith
      have hLM_ge : (E₁.card : ℤ) + ((S 2).card : ℤ) - 2 * (q : ℤ) ≤ ((L ∩ M).card : ℤ) := by
        have hc_u := card_union_add_card_inter (S 1) (S 2)
        have h1 := card_le_card (union_subset (hS_sub hτ le_rfl) (hS_sub h2 (by omega)))
        have hov : S 1 ∩ S 2 ⊆ ePair x x' (j ⟨τ.val - 2, by omega⟩) (j ⟨τ.val - 2, by omega⟩) ∩
            E₁ := fun v hv ↦ by
          rw [mem_inter, hS1_eq] at hv; dsimp [S] at hv; rw [dite_eq_left h2, mem_inter] at hv
          exact mem_inter.mpr ⟨hv.2.1, hv.1⟩
        have h2' := (card_le_card hov).trans (ePair_diag_inter_card_le_two_mul_q hs h2)
        rw [hS1_eq] at hc_u h1 h2'; zify at hc_u h1 h2'; linarith
      dsimp only; rw [hite1, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ0, h2⟩ h]; zify at hsd_eq
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hL_card
      by_cases hx : x (j ⟨τ.val - 1, by omega⟩) = x i₂ <;> simp only [hx, ↓reduceIte] at hc2_exact ⊢
      · have : ((q : ℤ) - 1) * (2 * (τ.val : ℤ) - 2 + 0 - 1) * (n : ℤ) =
            2 * ((q : ℤ) - 1) * (τ.val : ℤ) * (n : ℤ) - 3 * ((q : ℤ) - 1) * (n : ℤ) := by ring
        constructor <;> linarith
      · have : ((q : ℤ) - 1) * (2 * (τ.val : ℤ) - 2 + 0 - 0) * (n : ℤ) =
            2 * ((q : ℤ) - 1) * (τ.val : ℤ) * (n : ℤ) - 2 * ((q : ℤ) - 1) * (n : ℤ) := by ring
        constructor <;> linarith
    · have hτ1 : τ.val = 1 := by omega
      have hL_inter_E1 : L ∩ M = E₁ := Subset.antisymm (fun v hv ↦ by
        rw [mem_inter, mem_leftDiagUnion] at hv; rcases hv with ⟨⟨ℓ, hℓ, hv_ℓ⟩, _⟩
        dsimp [E₁]; rwa [show (⟨τ.val - 1, by omega⟩ : Fin m) = ℓ from Fin.ext (by dsimp; omega)])
        (by rw [← hS1_eq]; exact hS_sub hτ le_rfl)
      dsimp only; rw [hite1, ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2]; zify at hsd_eq
      rw [hL_inter_E1, hE1_card] at hsd_eq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hL_card
      rw [show (τ.val : ℤ) = 1 by exact_mod_cast hτ1] at hL_card ⊢
      have hLM0 : ((L \ M).card : ℤ) = 0 := by
        have : 2 * ((q : ℤ) - 1) * (1 : ℤ) * (n : ℤ) = 2 * ((q : ℤ) - 1) * (n : ℤ) := by ring
        linarith
      rw [hLM0]; constructor <;> nlinarith [show (0 : ℤ) ≤ q - 2 by omega]

/-! ### Claim 8' and Right Diagonal Difference Bounds via Word Reversal -/

section

private lemma revWord_diag_inter_eSingle_card (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 2 ≤ ℓ.val) :
    (ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left ℓ.rev)
        (revRunEnd hs.isRunEndpoints_left ℓ.rev) ∩
      (eSingle (revWord x) (revWord x') i₂.rev ∪
        eSingle (revWord x) (revWord x') i₁.rev)).card =
    (ePair x x' (j ℓ) (j ℓ) ∩ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card := by
  rw [hs.ePair_diag_revWord_of_ge hℓ, eSingle_revWord, eSingle_revWord, union_comm,
    ← map_union, ← map_inter, card_map]

private lemma rev_sub_fin_eq (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {k : ℕ}
    (ha : τ.val + k < m) (hk : 1 ≤ k) :
    (⟨(m - 2 - τ.val) - (k - 1), by have := hs.tau_succ_lt_left; omega⟩ : Fin m) =
      (⟨τ.val + k, ha⟩ : Fin m).rev :=
  Fin.ext (by rw [Fin.val_rev]; dsimp; omega)

/-- Claim 8', Part 1.1: if $\sigma_2 > 0$ and $\tau + 2 < m$ ($0$-based), then
$|E^{j_{\tau+2}}_{j_{\tau+2}} \cap (E^{i_1} \cup E^{i_2})| = (q - 1)n + q$. -/
theorem claim_eight'_one_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : 0 < sigma2 j τ) (hτ : τ.val + 2 < m) :
    ((ePair x x' (j ⟨τ.val + 2, hτ⟩) (j ⟨τ.val + 2, hτ⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) := by
  have hc := claim_eight_one_one hs.rev (by rwa [hs.sigma1_rev_left]) (by dsimp; omega)
  rwa [rev_sub_fin_eq hs hτ (k := 2) (by omega),
    revWord_diag_inter_eSingle_card hs (by dsimp; omega)]
    at hc

/-- Claim 8', Part 1.2: if $\sigma_2 > 0$, then $|E^{j_\ell}_{j_\ell} \cap (E^{i_1} \cup E^{i_2})|
\le 6q$ for $\ell = \tau + 3$ and $\le 6$ for $\ell = \tau + 4$ ($0$-based). -/
theorem claim_eight'_one_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : 0 < sigma2 j τ) :
    (∀ h3 : τ.val + 3 < m,
      (ePair x x' (j ⟨τ.val + 3, h3⟩) (j ⟨τ.val + 3, h3⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6 * q) ∧
    (∀ h4 : τ.val + 4 < m,
      (ePair x x' (j ⟨τ.val + 4, h4⟩) (j ⟨τ.val + 4, h4⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6) := by
  have hc := claim_eight_one_two hs.rev (by rwa [hs.sigma1_rev_left])
  refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · have h := hc.1 (by dsimp; omega)
    rwa [rev_sub_fin_eq hs h3 (k := 3) (by omega),
      revWord_diag_inter_eSingle_card hs (by dsimp; omega)] at h
  · have h := hc.2 (by dsimp; omega)
    rwa [rev_sub_fin_eq hs h4 (k := 4) (by omega),
      revWord_diag_inter_eSingle_card hs (by dsimp; omega)] at h

/-- Claim 8', Part 1.3: if $\sigma_2 > 0$ and $\tau + 5 \le \ell$ ($0$-based), then
$E^{j_\ell}_{j_\ell}$ is disjoint from $E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight'_one_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : 0 < sigma2 j τ) {ℓ : Fin m} (hℓ : τ.val + 5 ≤ ℓ.val) :
    Disjoint (ePair x x' (j ℓ) (j ℓ)) (eSingle x x' i₁ ∪ eSingle x x' i₂) := by
  have hd := claim_eight_one_three hs.rev (by rwa [hs.sigma1_rev_left])
    (ℓ := ℓ.rev) (by rw [Fin.val_rev]; have := hs.tau_succ_lt_left; have := ℓ.isLt; dsimp; omega)
  rw [hs.ePair_diag_revWord_of_ge (by omega), eSingle_revWord, eSingle_revWord,
    union_comm, ← map_union] at hd; exact (disjoint_map _).mp hd

/-- Claim 8', Part 2.1: if $\sigma_2 = 0$ and $\tau + 2 < m$ ($0$-based), then
$E^{j_{\tau+2}}_{j_{\tau+2}} \subseteq E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight'_two_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) (hτ : τ.val + 2 < m) :
    ePair x x' (j ⟨τ.val + 2, hτ⟩) (j ⟨τ.val + 2, hτ⟩) ⊆
      eSingle x x' i₁ ∪ eSingle x x' i₂ := by
  have hs_r := claim_eight_two_one hs.rev (by rwa [hs.sigma1_rev_left]) (by dsimp; omega)
  rw [rev_sub_fin_eq hs hτ (k := 2) (by omega), hs.ePair_diag_revWord_of_ge (by dsimp; omega),
    eSingle_revWord, eSingle_revWord, union_comm, ← map_union] at hs_r
  exact map_subset_map.mp hs_r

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

/-- Repaired Claim 8', Part 2.2 ($\ell = \tau + 3$): if $\sigma_2 = 0$ and $\tau + 3 < m$
($0$-based), then $|E^{j_{\tau+3}}_{j_{\tau+3}} \cap (E^{i_1} \cup E^{i_2})|$ equals
$(q - 1)n + q$ when $x_{j_{\tau+2}} = x_{i_1}$ and $5q - 4$ when $x_{j_{\tau+2}} \neq x_{i_1}$. -/
theorem claim_eight'_two_two_exact (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) (h3 : τ.val + 3 < m) :
    ((ePair x x' (j ⟨τ.val + 3, h3⟩) (j ⟨τ.val + 3, h3⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card : ℤ) =
      if x (j ⟨τ.val + 2, by omega⟩) = x i₁ then ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ)
      else 5 * (q : ℤ) - 4 := by
  have hc := claim_eight_two_two_exact hs.rev (by rwa [hs.sigma1_rev_left]) (by dsimp; omega)
  have hcond_eq := revRunEnd_prev_eq_cond hs hσ₂ (by omega : τ.val + 2 < m); dsimp only at hcond_eq
  rw [rev_sub_fin_eq hs h3 (k := 3) (by omega),
    revWord_diag_inter_eSingle_card hs (by dsimp; omega)]
    at hc
  split_ifs with hx
  · rwa [ite_eq_left_iff.mpr fun h ↦ absurd (hcond_eq.mpr hx) h] at hc
  · rwa [ite_eq_right_iff.mpr fun h ↦ absurd (hcond_eq.mp h) hx] at hc

/-- Claim 8', Part 2.2 (tail indices $\ell \in \{\tau + 4, \tau + 5\}$): if $\sigma_2 = 0$, then
$|E^{j_\ell}_{j_\ell} \cap (E^{i_1} \cup E^{i_2})| \le 6q$ for $\ell = \tau + 4$ and $\le 6$ for
$\ell = \tau + 5$ ($0$-based). -/
theorem claim_eight'_two_two_tail (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) :
    (∀ h4 : τ.val + 4 < m,
      (ePair x x' (j ⟨τ.val + 4, h4⟩) (j ⟨τ.val + 4, h4⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6 * q) ∧
    (∀ h5 : τ.val + 5 < m,
      (ePair x x' (j ⟨τ.val + 5, h5⟩) (j ⟨τ.val + 5, h5⟩) ∩
        (eSingle x x' i₁ ∪ eSingle x x' i₂)).card ≤ 6) := by
  have hc := claim_eight_two_two_tail hs.rev (by rwa [hs.sigma1_rev_left])
  refine ⟨fun h4 ↦ ?_, fun h5 ↦ ?_⟩
  · have h := hc.1 (by dsimp; omega)
    rwa [rev_sub_fin_eq hs h4 (k := 4) (by omega),
      revWord_diag_inter_eSingle_card hs (by dsimp; omega)] at h
  · have h := hc.2 (by dsimp; omega)
    rwa [rev_sub_fin_eq hs h5 (k := 5) (by omega),
      revWord_diag_inter_eSingle_card hs (by dsimp; omega)] at h

/-- Claim 8', Part 2.3: if $\sigma_2 = 0$ and $\tau + 6 \le \ell$ ($0$-based), then
$E^{j_\ell}_{j_\ell}$ is disjoint from $E^{i_1} \cup E^{i_2}$. -/
theorem claim_eight'_two_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hσ₂ : sigma2 j τ = 0) {ℓ : Fin m} (hℓ : τ.val + 6 ≤ ℓ.val) :
    Disjoint (ePair x x' (j ℓ) (j ℓ)) (eSingle x x' i₁ ∪ eSingle x x' i₂) := by
  have hd := claim_eight_two_three hs.rev (by rwa [hs.sigma1_rev_left])
    (ℓ := ℓ.rev) (by rw [Fin.val_rev]; have := hs.tau_succ_lt_left; have := ℓ.isLt; dsimp; omega)
  rw [hs.ePair_diag_revWord_of_ge (by omega), eSingle_revWord, eSingle_revWord,
    union_comm, ← map_union] at hd; exact (disjoint_map _).mp hd

/-- Claim 4 (right diagonal union minus $E^{i_1} \cup E^{i_2}$): for $\tau + 2 < m$ ($0$-based),
explicit lower and upper integer bounds via word reversal, where $\delta_2 = 1$ iff
$\sigma_2 = 0 \land \tau + 3 < m \land x_{j_{\tau+2}} = x_{i_1}$. -/
theorem card_rightDiagUnion_sdiff_eSingle (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : τ.val + 2 < m) :
    let M := eSingle x x' i₁ ∪ eSingle x x' i₂
    let δ₂ : ℤ := if sigma2 j τ = 0 ∧ τ.val + 3 < m then
        if x (j ⟨τ.val + 2, by omega⟩) = x i₁ then 1 else 0 else 0
    let r : ℤ := ((m - 2 - τ.val : ℕ) : ℤ)
    let main : ℤ := ((q : ℤ) - 1) *
        (2 * r - 2 + (if 0 < sigma2 j τ then 1 else 0) - δ₂) * (n : ℤ) +
      ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (r + 1)
    main - (2 * (q : ℤ) ^ 2 + 18 * (q : ℤ)) ≤ ((rightDiagUnion x x' j τ \ M).card : ℤ) ∧
      ((rightDiagUnion x x' j τ \ M).card : ℤ) ≤ main + 18 * (q : ℤ) := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hc := card_leftDiagUnion_sdiff_eSingle hs.rev (by dsimp [τr]; omega)
  have heq_sdiff :
      (leftDiagUnion (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left) τr \
          (eSingle (revWord x) (revWord x') i₂.rev ∪
            eSingle (revWord x) (revWord x') i₁.rev)).card =
        (rightDiagUnion x x' j τ \ (eSingle x x' i₁ ∪ eSingle x x' i₂)).card := by
    rw [hs.leftDiagUnion_revWord, eSingle_revWord, eSingle_revWord, union_comm, ← map_union,
      ← map_sdiff, card_map]
  dsimp only at hc ⊢; rw [heq_sdiff] at hc
  have hσ_eq : sigma1 (revRunEnd hs.isRunEndpoints_left) τr = sigma2 j τ := hs.sigma1_rev_left
  rw [show (if 0 < sigma1 (revRunEnd hs.isRunEndpoints_left) τr then (1 : ℤ) else 0) =
      if 0 < sigma2 j τ then 1 else 0 by simp [hσ_eq]] at hc
  by_cases hcond : sigma2 j τ = 0 ∧ τ.val + 3 < m
  · have hcond_r : sigma1 (revRunEnd hs.isRunEndpoints_left) τr = 0 ∧ 2 ≤ τr.val :=
      ⟨hσ_eq.trans hcond.1, by dsimp [τr]; omega⟩
    have hcond_eq := revRunEnd_prev_eq_cond hs hcond.1 (by omega : τ.val + 2 < m)
    dsimp only at hcond_eq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_r h] at hc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    by_cases hx : x (j ⟨τ.val + 2, by omega⟩) = x i₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond_eq.mpr hx) h] at hc; exact hc
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond_eq.mp h) hx] at hc; exact hc
  · have hcond_r : ¬ (sigma1 (revRunEnd hs.isRunEndpoints_left) τr = 0 ∧ 2 ≤ τr.val) := by
      rw [hσ_eq]; dsimp [τr]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond_r] at hc; exact hc

end

end

end Papers.arxiv_2601_07547
