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

public import Papers.arxiv_2601_07547.SwapStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Pairwise Ball Cardinalities, Disjointness, and Union Sizes

This module formalizes Appendix A.4 Claims 7 and 7' together with the exact left and right
diagonal union cardinality formulas from the proof of Claim 4 of Wentu Song, Kui Cai, and
Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the Single-Deletion
Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.card_ePair_diag_of_lt_tau`,
  `Papers.arxiv_2601_07547.card_ePair_diag_of_ge_tau_add_two`:
  exact diagonal ball size $|E^{j_\ell}_{j_\ell}| = \xi^{q,n-1}_{2,2} =
  2(q - 1)n + q^2 - 6q + 6$ for every left run $\ell < \tau$ and right run $\ell \ge \tau + 2$.
* `Papers.arxiv_2601_07547.claim_seven_disjoint`,
  `Papers.arxiv_2601_07547.claim_seven_biUnion_disjoint`,
  `Papers.arxiv_2601_07547.claim_seven_sdiff_one`,
  `Papers.arxiv_2601_07547.claim_seven_sdiff_two`:
  Claim 7 establishing disjointness of left diagonal balls at run separation $\ge 3$ and exact
  set-difference cardinalities after removing the next one or two diagonal balls.
* `Papers.arxiv_2601_07547.claim_seven'_disjoint`,
  `Papers.arxiv_2601_07547.claim_seven'_biUnion_disjoint`,
  `Papers.arxiv_2601_07547.claim_seven'_sdiff_one`,
  `Papers.arxiv_2601_07547.claim_seven'_sdiff_two`:
  Claim 7' (symmetric right-run disjointness and difference sizes via word reversal).
* `Papers.arxiv_2601_07547.card_leftDiagUnion`,
  `Papers.arxiv_2601_07547.card_rightDiagUnion`:
  exact integer-valued cardinalities of `leftDiagUnion` (for $1 \le \tau$) and `rightDiagUnion`
  (for $\tau + 2 < m$).

## Source correspondence

* Appendix A.4, Claim 7 (lines 2373–2473): `card_ePair_diag_of_lt_tau`,
  `claim_seven_disjoint`, `claim_seven_biUnion_disjoint`, `claim_seven_sdiff_two`,
  `claim_seven_sdiff_one`.
* Appendix A.4, Claim 7' (lines 2475–2490): `card_ePair_diag_of_ge_tau_add_two`,
  `claim_seven'_disjoint`, `claim_seven'_biUnion_disjoint`, `claim_seven'_sdiff_two`,
  `claim_seven'_sdiff_one`.
* Appendix A.4, proof of Claim 4 (Eqs. `\label{eq-Lcup-size}` and `\label{eq-Rcup-size}`,
  lines 2784–2819): `card_leftDiagUnion`, `card_rightDiagUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Claim 7: Left Diagonal Ball Cardinalities, Disjointness, and Differences -/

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

/-- For every left run $\ell < \tau$, $|E^{j_\ell}_{j_\ell}| = \xi^{q,n-1}_{2,2} =
2(q - 1)n + q^2 - 6q + 6$. -/
theorem card_ePair_diag_of_lt_tau (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) :
    (ePair x x' (j ℓ) (j ℓ)).card = xi q (n - 1) 2 2 ∧
      ((ePair x x' (j ℓ) (j ℓ)).card : ℤ) =
        2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 6 * (q : ℤ) + 6 := by
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr hℓ)
  have hconsec := hs.swap.consec
  let p₁ : Fin (n - 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
  let p₂ : Fin (n - 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
  obtain ⟨hp12, hS, _⟩ := deleteAt_diag_diffSupp_of_lt hs hℓ (p₁ := p₁) (p₂ := p₂)
    (by dsimp [p₁]; omega) (by dsimp [p₂]; omega)
  have hd : hammingDist (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x' (j ℓ)) = 2 := by
    rw [← card_diffSupp_eq_hammingDist, hS, Finset.card_pair hp12.ne]
  have hn3 : 3 ≤ n := by have := i₂.isLt; omega
  have h1 : (ePair x x' (j ℓ) (j ℓ)).card = xi q (n - 1) 2 2 := by
    rw [ePair_def]; exact lem_sub_int_size_of_le hd (by omega) (by omega)
  exact ⟨h1, by rw [h1, xi_two_two_int hs.swap.two_le_q hn3]⟩

/-- For every right run $\ell \ge \tau + 2$, $|E^{j_\ell}_{j_\ell}| = \xi^{q,n-1}_{2,2} =
2(q - 1)n + q^2 - 6q + 6$. -/
theorem card_ePair_diag_of_ge_tau_add_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 2 ≤ ℓ.val) :
    (ePair x x' (j ℓ) (j ℓ)).card = xi q (n - 1) 2 2 ∧
      ((ePair x x' (j ℓ) (j ℓ)).card : ℤ) =
        2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 6 * (q : ℤ) + 6 := by
  have hℓ_r :
      ℓ.rev.val < (⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ : Fin m).val := by
    rw [Fin.val_rev]; dsimp; omega
  have hc := card_ePair_diag_of_lt_tau hs.rev hℓ_r
  have heq := hs.ePair_diag_revWord_of_ge hℓ
  rwa [heq, Finset.card_map] at hc

private lemma mem_ePair_diag_iff (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val < τ.val) {p₁ p₂ : Fin (n - 1)}
    (hp₁ : p₁.val + 1 = i₁.val) (hp₂ : p₂.val + 1 = i₂.val)
    (v : Fin (n - 1) → Fin q) :
    v ∈ ePair x x' (j ℓ) (j ℓ) ↔
      (∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))), v k = TauCeti.deleteAt x (j ℓ) k) ∨
        (((Finset.univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k)).card = 1 ∧
          ((v p₁ = x i₁ ∧ v p₂ = x i₁) ∨ (v p₁ = x i₂ ∧ v p₂ = x i₂))) := by
  obtain ⟨hp12, hS, hx1, hxp1, hx2, hxp2⟩ := deleteAt_diag_diffSupp_of_lt hs hℓ hp₁ hp₂
  rw [ePair_def, lem_Cap_SE_two hp12 hS v, hx1, hxp1, hx2, hxp2]

private lemma deleteAt_step_coords_of_lt (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ ℓ1 : Fin m} (hℓ1_eq : ℓ1.val = ℓ.val + 1) (hℓ1_lt : ℓ1.val < τ.val)
    {k₀ : Fin (n - 1)} (hk₀_eq : k₀.val = (j ℓ).val) :
    k₀.val < i₁.val - 1 ∧
      TauCeti.deleteAt x (j ℓ) k₀ = x (j ℓ1) ∧
      TauCeti.deleteAt x (j ℓ1) k₀ = x (j ℓ) ∧
      x (j ℓ) ≠ x (j ℓ1) ∧
      (∀ k : Fin (n - 1), k ≠ k₀ →
        k.val ≠ i₁.val - 1 → k.val ≠ i₂.val - 1 →
        TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x (j ℓ1) k) := by
  obtain ⟨hmono, _, hconst, hsep⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  have hjℓ1 : (j ℓ1).val < i₁.val := by
    rw [← hs.end_eq_i1_left]; exact hmono (Fin.mk_lt_mk.mpr hℓ1_lt)
  have hjℓ_lt : (j ℓ).val < (j ℓ1).val := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hk₀_lt : k₀.val < i₁.val - 1 := by omega
  have hjℓ_succ : (j ℓ).val + 1 < n := by have := (j ℓ1).isLt; omega
  have hx_sep : x (j ℓ) ≠ x ⟨(j ℓ).val + 1, hjℓ_succ⟩ := hsep ℓ hjℓ_succ
  have hℓ1_prev : (⟨ℓ1.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (by dsimp; omega)
  have hx_succ : x ⟨(j ℓ).val + 1, hjℓ_succ⟩ = x (j ℓ1) :=
    hconst ℓ1 _ (j ℓ1)
      (fun _ ↦ by rw [hℓ1_prev]; exact Fin.lt_def.mpr (Nat.lt_succ_self _))
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
  have h1 : TauCeti.deleteAt x (j ℓ) k₀ = x (j ℓ1) := by
    have hd : Fin.deleteIdx (j ℓ) k₀ = ⟨(j ℓ).val + 1, hjℓ_succ⟩ :=
      Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans (by dsimp; omega))
    rw [TauCeti.deleteAt_apply, hd, hx_succ]
  have h2 : TauCeti.deleteAt x (j ℓ1) k₀ = x (j ℓ) := by
    have hd : Fin.deleteIdx (j ℓ1) k₀ = j ℓ :=
      Fin.ext ((Fin.deleteIdx_of_lt (by omega)).trans hk₀_eq)
    rw [TauCeti.deleteAt_apply, hd]
  refine ⟨hk₀_lt, h1, h2, hx_succ ▸ hx_sep, fun k hne _ _ ↦ ?_⟩
  have hk_ne : k.val ≠ (j ℓ).val := fun hv ↦ hne (Fin.ext (hv.trans hk₀_eq.symm))
  rcases lt_or_ge k.val (j ℓ).val with hlt | hge
  · rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
    congr 1; ext
    rw [Fin.deleteIdx_of_lt hlt, Fin.deleteIdx_of_lt (lt_trans hlt hjℓ_lt)]
  · rcases le_or_gt (j ℓ1).val k.val with hge1 | hlt1
    · rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
      congr 1; ext
      rw [Fin.deleteIdx_of_ge (le_trans hjℓ_lt.le hge1), Fin.deleteIdx_of_ge hge1]
    · have hd1 : Fin.deleteIdx (j ℓ) k = ⟨k.val + 1, by have := (j ℓ1).isLt; omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge hge)
      have hd2 : Fin.deleteIdx (j ℓ1) k = ⟨k.val, by have := (j ℓ1).isLt; omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_lt hlt1)
      have ha1 : x ⟨k.val + 1, by have := (j ℓ1).isLt; omega⟩ = x (j ℓ1) :=
        hconst ℓ1 _ (j ℓ1)
          (fun _ ↦ by rw [hℓ1_prev]; exact Fin.lt_def.mpr (by dsimp; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
      have ha2 : x ⟨k.val, by have := (j ℓ1).isLt; omega⟩ = x (j ℓ1) :=
        hconst ℓ1 _ (j ℓ1)
          (fun _ ↦ by rw [hℓ1_prev]; exact Fin.lt_def.mpr (by dsimp; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          (fun _ ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hd1, hd2, ha1, ha2]

/-- Claim 7, Part 1: for $\ell_1 < \ell_2 < \tau$ with $\ell_2 \ge \ell_1 + 3$,
$E^{j_{\ell_1}}_{j_{\ell_1}}$ and $E^{j_{\ell_2}}_{j_{\ell_2}}$ are disjoint. -/
theorem claim_seven_disjoint (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ₁ ℓ₂ : Fin m} (h12 : ℓ₁.val + 3 ≤ ℓ₂.val) (hℓ₂ : ℓ₂.val < τ.val) :
    Disjoint (ePair x x' (j ℓ₁) (j ℓ₁)) (ePair x x' (j ℓ₂) (j ℓ₂)) := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  have hconsec := hs.swap.consec
  have hj1 : (j ℓ₁).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega))
  have hj2 : (j ℓ₂).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr hℓ₂)
  set p₁ : Fin (n - 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
  set p₂ : Fin (n - 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
  have hp₁ : p₁.val + 1 = i₁.val := by dsimp [p₁]; omega
  have hp₂ : p₂.val + 1 = i₂.val := by dsimp [p₂]; omega
  have card_le1 : ∀ {r : Fin m} (hr : r.val < τ.val), v ∈ ePair x x' (j r) (j r) →
      ((Finset.univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ TauCeti.deleteAt x (j r) k)).card ≤ 1 := by
    intro r hr hvr
    rcases (mem_ePair_diag_iff hs hr hp₁ hp₂ v).mp hvr with h0 | h1
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk ↦
        not_not.mpr (h0 k (Finset.mem_sdiff.mp hk).2))]; omega
    · exact h1.1.le
  have c1 := card_le1 (by omega : ℓ₁.val < τ.val) hv1
  have c2 := card_le1 hℓ₂ hv2
  have hsub : (Finset.univ \ {p₁, p₂}).filter
      (fun k ↦ TauCeti.deleteAt x (j ℓ₁) k ≠ TauCeti.deleteAt x (j ℓ₂) k) ⊆
      (Finset.univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ₁) k) ∪
      (Finset.univ \ {p₁, p₂}).filter (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ₂) k) := by
    intro k hk; rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot; push Not at hnot
    exact hk.2 ((hnot.1 hk.1).symm.trans (hnot.2 hk.1))
  have hcard_le2 : ((Finset.univ \ {p₁, p₂}).filter
      (fun k ↦ TauCeti.deleteAt x (j ℓ₁) k ≠ TauCeti.deleteAt x (j ℓ₂) k)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hdist_full : hammingDist (TauCeti.deleteAt x (j ℓ₁)) (TauCeti.deleteAt x (j ℓ₂)) =
      ℓ₂.val - ℓ₁.val := by
    have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
      (r₁ := ℓ₁) (r₂ := ℓ₂) (p₁ := j ℓ₁) (p₂ := j ℓ₂)
      (fun h0 ↦ (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega)))
      le_rfl
      (fun h0 ↦ (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega)))
      le_rfl
    rw [h]; omega
  have hfilter_eq : Finset.univ.filter
      (fun k ↦ TauCeti.deleteAt x (j ℓ₁) k ≠ TauCeti.deleteAt x (j ℓ₂) k) =
      (Finset.univ \ {p₁, p₂}).filter
        (fun k ↦ TauCeti.deleteAt x (j ℓ₁) k ≠ TauCeti.deleteAt x (j ℓ₂) k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hne ↦ ⟨?_, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩
    rintro (rfl | rfl)
    · have hd1 : Fin.deleteIdx (j ℓ₁) p₁ = i₁ :=
        Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans hp₁)
      have hd2 : Fin.deleteIdx (j ℓ₂) p₁ = i₁ :=
        Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans hp₁)
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hd1, hd2] at hne
      exact hne rfl
    · have hd1 : Fin.deleteIdx (j ℓ₁) p₂ = i₂ :=
        Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans hp₂)
      have hd2 : Fin.deleteIdx (j ℓ₂) p₂ = i₂ :=
        Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans hp₂)
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hd1, hd2] at hne
      exact hne rfl
  rw [hammingDist, hfilter_eq] at hdist_full
  omega

/-- Claim 7, Part 1 (union form): for every $\ell$, $E^{j_\ell}_{j_\ell}$ is disjoint from
$\bigcup_{\ell' = \ell + 3}^{\tau - 1} E^{j_{\ell'}}_{j_{\ell'}}$. -/
theorem claim_seven_biUnion_disjoint (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} :
    Disjoint (ePair x x' (j ℓ) (j ℓ))
      ((Finset.univ.filter (fun ℓ' : Fin m ↦ ℓ.val + 3 ≤ ℓ'.val ∧ ℓ'.val < τ.val)).biUnion
        (fun ℓ' ↦ ePair x x' (j ℓ') (j ℓ'))) := by
  refine Finset.disjoint_left.mpr fun v hv hbu ↦ ?_
  obtain ⟨ℓ', hℓ', hv'⟩ := Finset.mem_biUnion.mp hbu
  obtain ⟨h12, hτ⟩ := (Finset.mem_filter.mp hℓ').2
  exact Finset.disjoint_left.mp (claim_seven_disjoint hs h12 hτ) hv hv'

private lemma card_ePair_diag_step_inter (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ ℓ1 : Fin m} (hℓ1_eq : ℓ1.val = ℓ.val + 1) (hℓ1_lt : ℓ1.val < τ.val)
    {p₁ p₂ k₀ : Fin (n - 1)} (hp₁ : p₁.val + 1 = i₁.val) (hp₂ : p₂.val + 1 = i₂.val)
    (hk₀_eq : k₀.val = (j ℓ).val) :
    (∀ v : Fin (n - 1) → Fin q,
      v ∈ ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ1) (j ℓ1) ↔
        (∀ k ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))), v k = TauCeti.deleteAt x (j ℓ) k) ∧
          (v p₁ = x i₁ ∧ v p₂ = x i₁ ∨ v p₁ = x i₂ ∧ v p₂ = x i₂)) ∧
      (ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ1) (j ℓ1)).card = 2 * q := by
  have hconsec := hs.swap.consec
  have hp12 : p₁ < p₂ := Fin.lt_def.mpr (by omega)
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hk₀_lt, h0_ℓ, h0_ℓ1, hsep0, hagree⟩ :=
    deleteAt_step_coords_of_lt hs hℓ1_eq hℓ1_lt hk₀_eq
  have hk₀_not : k₀ ∉ ({p₁, p₂} : Finset (Fin (n - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hagree_all : ∀ k : Fin (n - 1), k ≠ k₀ → k ∉ ({p₁, p₂} : Finset (Fin (n - 1))) →
      TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x (j ℓ1) k := fun k hne hk ↦
    hagree k hne (fun hv ↦ hk (Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega)))))
      (fun hv ↦ hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by omega))))))
  have hinter_iff : ∀ v : Fin (n - 1) → Fin q,
      v ∈ ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ1) (j ℓ1) ↔
        (∀ k ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))), v k = TauCeti.deleteAt x (j ℓ) k) ∧
          (v p₁ = x i₁ ∧ v p₂ = x i₁ ∨ v p₁ = x i₂ ∧ v p₂ = x i₂) := by
    intro v
    rw [Finset.mem_inter, mem_ePair_diag_iff hs (by omega : ℓ.val < τ.val) hp₁ hp₂,
      mem_ePair_diag_iff hs hℓ1_lt hp₁ hp₂]
    constructor
    · rintro ⟨hL, hR⟩
      rcases hL with h0 | ⟨hc1, hp⟩
      · refine ⟨fun k hk ↦ h0 k (fun h ↦ hk (by simp at h ⊢; tauto)), ?_⟩
        rcases hR with h0' | ⟨_, hp'⟩
        · exact False.elim (hsep0 (h0_ℓ1.symm.trans ((h0' k₀ hk₀_not).symm.trans
            ((h0 k₀ hk₀_not).trans h0_ℓ))))
        · exact hp'
      · refine ⟨fun k hk ↦ ?_, hp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases hR with h0' | ⟨hc1', _⟩
        · exact (h0' k (by simp [hk.1, hk.2.1])).trans
            (hagree_all k hk.2.2 (by simp [hk.1, hk.2.1])).symm
        · have hk_diff : k₀ ∈ (Finset.univ \ {p₁, p₂}).filter
              (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k) ∨
              k₀ ∈ (Finset.univ \ {p₁, p₂}).filter
                (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ1) k) := by
            by_contra hnot
            have hm1 : v k₀ = TauCeti.deleteAt x (j ℓ) k₀ := by
              by_contra hne
              exact hnot (Or.inl (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hne⟩))
            have hm2 : v k₀ = TauCeti.deleteAt x (j ℓ1) k₀ := by
              by_contra hne
              exact hnot (Or.inr (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hne⟩))
            exact hsep0 (h0_ℓ1.symm.trans (hm2.symm.trans (hm1.trans h0_ℓ)))
          rcases hk_diff with hm | hm
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
            have ha1 : a = k₀ := (Finset.mem_singleton.mp (ha ▸ hm)).symm
            by_contra hne
            have hmem : k ∈ ({a} : Finset (Fin (n - 1))) := by
              rw [← ha, Finset.mem_filter]
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hk.1, hk.2.1]⟩, hne⟩
            rw [Finset.mem_singleton, ha1] at hmem; exact hk.2.2 hmem
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1'
            have ha1 : a = k₀ := (Finset.mem_singleton.mp (ha ▸ hm)).symm
            by_contra hne
            have hne' : v k ≠ TauCeti.deleteAt x (j ℓ1) k := by
              rwa [← hagree_all k hk.2.2 (by simp [hk.1, hk.2.1])]
            have hmem : k ∈ ({a} : Finset (Fin (n - 1))) := by
              rw [← ha, Finset.mem_filter]
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hk.1, hk.2.1]⟩, hne'⟩
            rw [Finset.mem_singleton, ha1] at hmem; exact hk.2.2 hmem
    · rintro ⟨hout, hp⟩
      have hsub1 : (Finset.univ \ {p₁, p₂}).filter
          (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k) ⊆ {k₀} := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hk
        by_contra hne; rw [Finset.mem_singleton] at hne
        exact hk.2 (hout k (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto))
      have hsub2 : (Finset.univ \ {p₁, p₂}).filter
          (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ1) k) ⊆ {k₀} := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hk
        by_contra hne; rw [Finset.mem_singleton] at hne
        have hk_out : k ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
        exact hk.2 ((hout k hk_out).trans (hagree_all k hne hk.1.2))
      constructor
      · by_cases hv0 : v k₀ = TauCeti.deleteAt x (j ℓ) k₀
        · left; intro k hk; by_cases hkk0 : k = k₀
          · exact hkk0 ▸ hv0
          · exact hout k (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto)
        · right; refine ⟨?_, hp⟩
          have heq : (Finset.univ \ {p₁, p₂}).filter
              (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k) = {k₀} :=
            Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hv0⟩))
          rw [heq, Finset.card_singleton]
      · by_cases hv1 : v k₀ = TauCeti.deleteAt x (j ℓ1) k₀
        · left; intro k hk; by_cases hkk0 : k = k₀
          · exact hkk0 ▸ hv1
          · have hk_out : k ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
            exact (hout k hk_out).trans (hagree_all k hkk0 hk)
        · right; refine ⟨?_, hp⟩
          have heq : (Finset.univ \ {p₁, p₂}).filter
              (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ1) k) = {k₀} :=
            Finset.Subset.antisymm hsub2 (Finset.singleton_subset_iff.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hv1⟩))
          rw [heq, Finset.card_singleton]
  refine ⟨hinter_iff, ?_⟩
  let G : Finset (Fin (n - 1) → Fin q) :=
    (Fintype.piFinset fun k : Fin (n - 1) ↦
      if k = p₁ then {x i₁, x i₂} else if k = p₂ then {x i₁, x i₂}
      else if k = k₀ then Finset.univ else {TauCeti.deleteAt x (j ℓ) k}).filter
      (fun v ↦ v p₁ = v p₂)
  have hinter_eq : ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ1) (j ℓ1) = G := by
    ext v; rw [hinter_iff, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hout, hp⟩
      refine ⟨fun k ↦ ?_, by rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]⟩
      by_cases h1 : k = p₁
      · subst h1; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rcases hp with ⟨ha, _⟩ | ⟨hb, _⟩ <;> [exact Or.inl ha; exact Or.inr hb]
      · by_cases h2 : k = p₂
        · subst h2; simp only [h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          rcases hp with ⟨_, ha⟩ | ⟨_, hb⟩ <;> [exact Or.inl ha; exact Or.inr hb]
        · by_cases h3 : k = k₀
          · subst h3; simp [h1, h2]
          · simp only [h1, h2, h3, ↓reduceIte, Finset.mem_singleton]
            exact hout k (by simp [h1, h2, h3])
    · rintro ⟨hpi, heq_p⟩
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have := hpi k
        simp only [hk.1, hk.2.1, hk.2.2, ↓reduceIte, Finset.mem_singleton] at this; exact this
      · have hp1 := hpi p₁; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp1
        rcases hp1 with ha | hb
        · left; exact ⟨ha, heq_p.symm.trans ha⟩
        · right; exact ⟨hb, heq_p.symm.trans hb⟩
  rw [hinter_eq]
  have hne_ab : x i₁ ≠ x i₂ := (rem_both_i1_i2 hs.swap).2.2.2.1
  have hbij :
      G.card = ({x i₁, x i₂} : Finset (Fin q)).card * (Finset.univ : Finset (Fin q)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun v _ ↦ (v p₁, v k₀)) (fun v hv ↦ ?_)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun ⟨a, c⟩ hac ↦ ?_)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
      have := hv.1 p₁; simp only [↓reduceIte] at this
      exact Finset.mem_product.mpr ⟨this, Finset.mem_univ _⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hv₁ hv₂
      funext k
      by_cases h1 : k = p₁
      · exact h1 ▸ congrArg Prod.fst heq
      · by_cases h2 : k = p₂
        · exact h2 ▸ hv₁.2.symm.trans ((congrArg Prod.fst heq).trans hv₂.2)
        · by_cases h3 : k = k₀
          · exact h3 ▸ congrArg Prod.snd heq
          · have ha1 := hv₁.1 k; have ha2 := hv₂.1 k
            simp only [h1, h2, h3, ↓reduceIte, Finset.mem_singleton] at ha1 ha2
            exact ha1.trans ha2.symm
    · rw [Finset.mem_product] at hac
      refine ⟨fun k ↦ if k = p₁ then a else if k = p₂ then a else if k = k₀ then c
          else TauCeti.deleteAt x (j ℓ) k, ?_, ?_⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun k ↦ ?_, by simp [hp12.ne.symm]⟩
        split_ifs <;> [exact hac.1; exact hac.1; exact Finset.mem_univ _;
          exact Finset.mem_singleton_self _]
      · have hne1 : p₁ ≠ k₀ := fun h ↦ hk₀_not (h ▸ Finset.mem_insert_self _ _)
        have hne2 : p₂ ≠ k₀ := fun h ↦ hk₀_not (h ▸ by simp)
        simp [hne1.symm, hne2.symm]
  rw [hbij, Finset.card_pair hne_ab, Finset.card_univ, Fintype.card_fin]

/-- Claim 7, Part 3: for $\ell + 1 < \tau$ ($0$-based),
$|E^{j_\ell}_{j_\ell} \setminus E^{j_{\ell+1}}_{j_{\ell+1}}| =
2(q - 1)n + q^2 - 8q + 6$. -/
theorem claim_seven_sdiff_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val + 1 < τ.val) :
    ((ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ⟨ℓ.val + 1, by omega⟩)
        (j ⟨ℓ.val + 1, by omega⟩)).card : ℤ) =
      2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 8 * (q : ℤ) + 6 := by
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]
    exact (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1 (Fin.mk_lt_mk.mpr (by omega))
  have hconsec := hs.swap.consec
  let p₁ : Fin (n - 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
  let p₂ : Fin (n - 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
  let k₀ : Fin (n - 1) := ⟨(j ℓ).val, by have := i₁.isLt; omega⟩
  have hdiag := (card_ePair_diag_of_lt_tau hs (by omega : ℓ.val < τ.val)).2
  have hcard_inter := (card_ePair_diag_step_inter hs (ℓ := ℓ) (ℓ1 := ⟨ℓ.val + 1, by omega⟩)
    rfl hℓ (p₁ := p₁) (p₂ := p₂) (k₀ := k₀)
    (by dsimp [p₁]; omega) (by dsimp [p₂]; omega) rfl).2
  have hsdiff_card := Finset.card_sdiff_add_card_inter
    (ePair x x' (j ℓ) (j ℓ)) (ePair x x' (j ⟨ℓ.val + 1, by omega⟩) (j ⟨ℓ.val + 1, by omega⟩))
  zify at hsdiff_card hcard_inter; linarith

private lemma mem_diag_sdiff_mid_iff (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ ℓ1 ℓ2 : Fin m} (hℓ1_eq : ℓ1.val = ℓ.val + 1) (hℓ2_eq : ℓ2.val = ℓ.val + 2)
    (hℓ2_lt : ℓ2.val < τ.val) {p₁ p₂ k₀ k₁ : Fin (n - 1)}
    (hp₁ : p₁.val + 1 = i₁.val) (hp₂ : p₂.val + 1 = i₂.val)
    (hk₀_eq : k₀.val = (j ℓ).val) (hk₁_eq : k₁.val = (j ℓ1).val)
    (v : Fin (n - 1) → Fin q) :
    v ∈ (ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ2) (j ℓ2)) \ ePair x x' (j ℓ1) (j ℓ1) ↔
      (∀ k ∉ ({p₁, p₂, k₁} : Finset (Fin (n - 1))), v k = TauCeti.deleteAt x (j ℓ) k) ∧
        v k₁ = x (j ℓ1) ∧
        (v p₁ = x i₁ ∧ v p₂ = x i₁ ∨ v p₁ = x i₂ ∧ v p₂ = x i₂) := by
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  have hconsec := hs.swap.consec
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
  have hjℓ1 : (j ℓ1).val < i₁.val := by
    rw [← hs.end_eq_i1_left]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hk₀_lt, h0_ℓ, h0_ℓ1, hsep0, hagree0⟩ :=
    deleteAt_step_coords_of_lt hs hℓ1_eq (by omega) hk₀_eq
  obtain ⟨hk₁_lt, h1_ℓ1, h1_ℓ2, hsep1, hagree1⟩ :=
    deleteAt_step_coords_of_lt hs (ℓ := ℓ1) (ℓ1 := ℓ2) (by omega) hℓ2_lt hk₁_eq
  have hk₀_lt_k₁ : k₀ < k₁ := by
    rw [Fin.lt_def, hk₀_eq, hk₁_eq]
    exact hmono (Fin.mk_lt_mk.mpr (by omega))
  have hk₀_not : k₀ ∉ ({p₁, p₂} : Finset (Fin (n - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hk₁_not : k₁ ∉ ({p₁, p₂} : Finset (Fin (n - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have notMem_ins3 : ∀ {c d : Fin (n - 1)},
      d ∉ ({p₁, p₂} : Finset (Fin (n - 1))) → d ≠ c →
      d ∉ ({p₁, p₂, c} : Finset (Fin (n - 1))) := fun {c d} hd hne hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hd (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      · exact hne (Finset.mem_singleton.mp hm)
  have hk₀_not3 : k₀ ∉ ({p₁, p₂, k₁} : Finset (Fin (n - 1))) :=
    notMem_ins3 hk₀_not hk₀_lt_k₁.ne
  have hk₁_not3 : k₁ ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))) :=
    notMem_ins3 hk₁_not hk₀_lt_k₁.ne.symm
  have hagree02 : ∀ k : Fin (n - 1), k ≠ k₀ → k ≠ k₁ →
      k ∉ ({p₁, p₂} : Finset (Fin (n - 1))) →
      TauCeti.deleteAt x (j ℓ) k = TauCeti.deleteAt x (j ℓ2) k := fun k hne0 hne1 hk ↦ by
    have hi1 : k.val ≠ i₁.val - 1 := fun hv ↦
      hk (Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega))))
    have hi2 : k.val ≠ i₂.val - 1 := fun hv ↦
      hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by omega)))))
    exact (hagree0 k hne0 hi1 hi2).trans (hagree1 k hne1 hi1 hi2)
  have hk₀_ℓ2 : TauCeti.deleteAt x (j ℓ2) k₀ = x (j ℓ) := by
    have hi1 : k₀.val ≠ i₁.val - 1 := fun hv ↦
      hk₀_not (Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega))))
    have hi2 : k₀.val ≠ i₂.val - 1 := fun hv ↦
      hk₀_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by omega)))))
    rw [← hagree1 k₀ hk₀_lt_k₁.ne hi1 hi2, h0_ℓ1]
  have hk₁_ℓ : TauCeti.deleteAt x (j ℓ) k₁ = x (j ℓ2) := by
    have hi1 : k₁.val ≠ i₁.val - 1 := fun hv ↦
      hk₁_not (Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega))))
    have hi2 : k₁.val ≠ i₂.val - 1 := fun hv ↦
      hk₁_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by omega)))))
    exact (hagree0 k₁ hk₀_lt_k₁.ne.symm hi1 hi2).trans h1_ℓ1
  rw [Finset.mem_sdiff, Finset.mem_inter,
    mem_ePair_diag_iff hs (by omega : ℓ.val < τ.val) hp₁ hp₂,
    mem_ePair_diag_iff hs hℓ2_lt hp₁ hp₂,
    mem_ePair_diag_iff hs (by omega : ℓ1.val < τ.val) hp₁ hp₂]
  constructor
  · rintro ⟨⟨hL, hR⟩, hnot1⟩
    have hdiff0 : TauCeti.deleteAt x (j ℓ) k₀ ≠ TauCeti.deleteAt x (j ℓ2) k₀ := by
      rw [h0_ℓ, hk₀_ℓ2]; exact hsep0.symm
    have hdiff1 : TauCeti.deleteAt x (j ℓ) k₁ ≠ TauCeti.deleteAt x (j ℓ2) k₁ := by
      rw [hk₁_ℓ, h1_ℓ2]; exact hsep1.symm
    have hL_not0 : ¬ (∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))),
        v k = TauCeti.deleteAt x (j ℓ) k) := by
      intro h0
      rcases hR with h0' | ⟨hc1', _⟩
      · exact hdiff0 ((h0 k₀ hk₀_not).symm.trans (h0' k₀ hk₀_not))
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1'
        have hk0_m : k₀ ∈ ({a} : Finset (Fin (n - 1))) := by
          rw [← ha, Finset.mem_filter]
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩,
            fun h ↦ hdiff0 ((h0 k₀ hk₀_not).symm.trans h)⟩
        have hk1_m : k₁ ∈ ({a} : Finset (Fin (n - 1))) := by
          rw [← ha, Finset.mem_filter]
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₁_not⟩,
            fun h ↦ hdiff1 ((h0 k₁ hk₁_not).symm.trans h)⟩
        rw [Finset.mem_singleton] at hk0_m hk1_m
        exact hk₀_lt_k₁.ne (hk0_m.trans hk1_m.symm)
    have hR_not0 : ¬ (∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))),
        v k = TauCeti.deleteAt x (j ℓ2) k) := by
      intro h0'
      rcases hL with h0 | ⟨hc1, _⟩
      · exact hL_not0 h0
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        have hk0_m : k₀ ∈ ({a} : Finset (Fin (n - 1))) := by
          rw [← ha, Finset.mem_filter]
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩,
            fun h ↦ hdiff0 (h.symm.trans (h0' k₀ hk₀_not))⟩
        have hk1_m : k₁ ∈ ({a} : Finset (Fin (n - 1))) := by
          rw [← ha, Finset.mem_filter]
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₁_not⟩,
            fun h ↦ hdiff1 (h.symm.trans (h0' k₁ hk₁_not))⟩
        rw [Finset.mem_singleton] at hk0_m hk1_m
        exact hk₀_lt_k₁.ne (hk0_m.trans hk1_m.symm)
    rcases hL with h0 | ⟨hc1, hp⟩
    · exact False.elim (hL_not0 h0)
    · rcases hR with h0' | ⟨hc1', _⟩
      · exact False.elim (hR_not0 h0')
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1'
        have ha_eq : ∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))),
            k ≠ a → v k = TauCeti.deleteAt x (j ℓ) k := fun k hk hka ↦ by
          by_contra hne
          have hm : k ∈ ({a} : Finset (Fin (n - 1))) := by
            rw [← ha, Finset.mem_filter]
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩, hne⟩
          exact hka (Finset.mem_singleton.mp hm)
        have hb_eq : ∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))),
            k ≠ b → v k = TauCeti.deleteAt x (j ℓ2) k := fun k hk hkb ↦ by
          by_contra hne
          have hm : k ∈ ({b} : Finset (Fin (n - 1))) := by
            rw [← hb, Finset.mem_filter]
            exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩, hne⟩
          exact hkb (Finset.mem_singleton.mp hm)
        have ha_cases : a = k₀ ∨ a = k₁ := by
          by_contra hnot_k
          push Not at hnot_k
          have h1 := hb_eq k₀ hk₀_not
          have h2 := hb_eq k₁ hk₁_not
          by_cases hkb0 : k₀ = b
          · have hk1_ne_b : k₁ ≠ b := fun h ↦ hk₀_lt_k₁.ne (hkb0.trans h.symm)
            exact hdiff1 ((ha_eq k₁ hk₁_not hnot_k.2.symm).symm.trans (h2 hk1_ne_b))
          · exact hdiff0 ((ha_eq k₀ hk₀_not hnot_k.1.symm).symm.trans (h1 hkb0))
        have ha1 : a = k₁ := by
          rcases ha_cases with ha0 | ha1
          · exfalso
            have hnot_1 : ¬ (∀ k ∉ ({p₁, p₂} : Finset (Fin (n - 1))),
                v k = TauCeti.deleteAt x (j ℓ1) k) := fun h ↦ hnot1 (Or.inl h)
            have hne_on_1 : ∀ k ∉ ({p₁, p₂, k₀} : Finset (Fin (n - 1))),
                v k = TauCeti.deleteAt x (j ℓ1) k := fun k hk ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have := ha_eq k (by simp [hk.1, hk.2.1]) (ha0 ▸ hk.2.2)
              exact this.trans (hagree0 k hk.2.2
                (fun hv ↦ hk.1 (Fin.ext (by omega)))
                (fun hv ↦ hk.2.1 (Fin.ext (by omega))))
            have hv_k0 : v k₀ ≠ TauCeti.deleteAt x (j ℓ1) k₀ := fun h ↦
              hnot_1 fun k hk ↦ if hk0 : k = k₀ then hk0 ▸ h
                else hne_on_1 k (notMem_ins3 hk hk0)
            have hsub1 : (Finset.univ \ {p₁, p₂}).filter
                (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ1) k) = {k₀} :=
              Finset.Subset.antisymm (fun k hk ↦ by
                rw [Finset.mem_filter, Finset.mem_sdiff] at hk
                by_contra hne; rw [Finset.mem_singleton] at hne
                exact hk.2 (hne_on_1 k (notMem_ins3 hk.1.2 hne)))
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hv_k0⟩))
            exact hnot1 (Or.inr ⟨by rw [hsub1, Finset.card_singleton], hp⟩)
          · exact ha1
        refine ⟨fun k hk ↦ ha_eq k (fun h ↦ hk ?_) (fun h ↦ hk ?_), ?_, hp⟩
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp h]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
        · rw [h, ha1]
          exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
        · have hk₀_diff2 : v k₀ ≠ TauCeti.deleteAt x (j ℓ2) k₀ := by
            rw [ha_eq k₀ hk₀_not (ha1 ▸ hk₀_lt_k₁.ne)]; exact hdiff0
          have hb_eq_k₀ : b = k₀ := by
            have hm : k₀ ∈ ({b} : Finset (Fin (n - 1))) := by
              rw [← hb, Finset.mem_filter]
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hk₀_diff2⟩
            exact (Finset.mem_singleton.mp hm).symm
          rw [hb_eq k₁ hk₁_not (hb_eq_k₀ ▸ hk₀_lt_k₁.ne.symm), h1_ℓ2]
  · rintro ⟨hout, hk1_val, hp⟩
    have hk1_diff : v k₁ ≠ TauCeti.deleteAt x (j ℓ) k₁ := by
      rw [hk1_val, hk₁_ℓ]; exact hsep1
    have hk0_diff2 : v k₀ ≠ TauCeti.deleteAt x (j ℓ2) k₀ := by
      rw [hout k₀ hk₀_not3, h0_ℓ, hk₀_ℓ2]; exact hsep0.symm
    have hf1 : (Finset.univ \ {p₁, p₂}).filter
        (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ) k) = {k₁} :=
      Finset.Subset.antisymm (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hk; by_contra hne
        rw [Finset.mem_singleton] at hne
        exact hk.2 (hout k (notMem_ins3 hk.1.2 hne)))
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₁_not⟩, hk1_diff⟩))
    have hf2 : (Finset.univ \ {p₁, p₂}).filter
        (fun k ↦ v k ≠ TauCeti.deleteAt x (j ℓ2) k) = {k₀} :=
      Finset.Subset.antisymm (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hk; by_contra hne
        rw [Finset.mem_singleton] at hne
        by_cases hk1 : k = k₁
        · rw [hk1, hk1_val, h1_ℓ2] at hk; exact hk.2 rfl
        · exact hk.2 ((hout k (notMem_ins3 hk.1.2 hk1)).trans (hagree02 k hne hk1 hk.1.2)))
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀_not⟩, hk0_diff2⟩))
    refine ⟨⟨Or.inr ⟨by rw [hf1, Finset.card_singleton], hp⟩,
      Or.inr ⟨by rw [hf2, Finset.card_singleton], hp⟩⟩, ?_⟩
    intro hmem1
    have hm_inter : v ∈ ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ1) (j ℓ1) := by
      rw [Finset.mem_inter,
        mem_ePair_diag_iff hs (by omega : ℓ.val < τ.val) hp₁ hp₂,
        mem_ePair_diag_iff hs (by omega : ℓ1.val < τ.val) hp₁ hp₂]
      exact ⟨Or.inr ⟨by rw [hf1, Finset.card_singleton], hp⟩, hmem1⟩
    rw [(card_ePair_diag_step_inter hs hℓ1_eq (by omega) hp₁ hp₂ hk₀_eq).1] at hm_inter
    have h1 := hm_inter.1 k₁ hk₁_not3
    rw [hk1_val, hk₁_ℓ] at h1; exact hsep1 h1

/-- Claim 7, Part 2: for $\ell + 2 < \tau$ ($0$-based),
$|E^{j_\ell}_{j_\ell} \setminus (E^{j_{\ell+1}}_{j_{\ell+1}} \cup E^{j_{\ell+2}}_{j_{\ell+2}})| =
2(q - 1)n + q^2 - 8q + 4$. -/
theorem claim_seven_sdiff_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : ℓ.val + 2 < τ.val) :
    ((ePair x x' (j ℓ) (j ℓ) \
        (ePair x x' (j ⟨ℓ.val + 1, by omega⟩) (j ⟨ℓ.val + 1, by omega⟩) ∪
          ePair x x' (j ⟨ℓ.val + 2, by omega⟩) (j ⟨ℓ.val + 2, by omega⟩))).card : ℤ) =
      2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 8 * (q : ℤ) + 4 := by
  let ℓ1 : Fin m := ⟨ℓ.val + 1, by omega⟩
  let ℓ2 : Fin m := ⟨ℓ.val + 2, by omega⟩
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hs.isRunEndpoints_left
  have hconsec := hs.swap.consec
  have hjℓ : (j ℓ).val < i₁.val := by
    rw [← hs.end_eq_i1_left]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
  have hjℓ1 : (j ℓ1).val < (j ℓ2).val :=
    hmono (Fin.lt_def.mpr (by dsimp [ℓ1, ℓ2]; omega))
  have hjℓ2 : (j ℓ2).val < i₁.val := by
    rw [← hs.end_eq_i1_left]; exact hmono (Fin.lt_def.mpr (by dsimp [ℓ2]; omega))
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Fin (n - 1), p₁.val + 1 = i₁.val :=
    ⟨⟨i₁.val - 1, by have := i₁.isLt; omega⟩, by dsimp; omega⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : Fin (n - 1), p₂.val + 1 = i₂.val :=
    ⟨⟨i₂.val - 1, by have := i₂.isLt; omega⟩, by dsimp; omega⟩
  obtain ⟨k₀, hk₀_eq⟩ : ∃ k₀ : Fin (n - 1), k₀.val = (j ℓ).val :=
    ⟨⟨(j ℓ).val, by have := i₁.isLt; omega⟩, rfl⟩
  obtain ⟨k₁, hk₁_eq⟩ : ∃ k₁ : Fin (n - 1), k₁.val = (j ℓ1).val :=
    ⟨⟨(j ℓ1).val, by have := i₁.isLt; omega⟩, rfl⟩
  have hp12 : p₁ < p₂ := Fin.lt_def.mpr (by omega)
  have hk₁_not : k₁ ∉ ({p₁, p₂} : Finset (Fin (n - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hp1_ne_k1 : p₁ ≠ k₁ := fun h ↦ hk₁_not (h ▸ Finset.mem_insert_self _ _)
  have hp2_ne_k1 : p₂ ≠ k₁ := fun h ↦
    hk₁_not (h ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
  let D : Finset (Fin (n - 1) → Fin q) :=
    (ePair x x' (j ℓ) (j ℓ) ∩ ePair x x' (j ℓ2) (j ℓ2)) \ ePair x x' (j ℓ1) (j ℓ1)
  have hD_iff : ∀ v : Fin (n - 1) → Fin q,
      v ∈ D ↔
        (∀ k ∉ ({p₁, p₂, k₁} : Finset (Fin (n - 1))), v k = TauCeti.deleteAt x (j ℓ) k) ∧
          v k₁ = x (j ℓ1) ∧
          (v p₁ = x i₁ ∧ v p₂ = x i₁ ∨ v p₁ = x i₂ ∧ v p₂ = x i₂) :=
    fun v ↦ mem_diag_sdiff_mid_iff hs (ℓ1 := ℓ1) (ℓ2 := ℓ2) rfl rfl hℓ hp₁ hp₂ hk₀_eq hk₁_eq v
  have hne_ab : x i₁ ≠ x i₂ := (rem_both_i1_i2 hs.swap).2.2.2.1
  have hD_card : D.card = 2 := by
    have hbij : D.card = ({x i₁, x i₂} : Finset (Fin q)).card := by
      refine Finset.card_bij (fun v _ ↦ v p₁) (fun v hv ↦ ?_)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun a ha ↦ ?_)
      · rcases ((hD_iff v).mp hv).2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
      · obtain ⟨hout₁, hk₁₁, hp₁_rel⟩ := (hD_iff v₁).mp hv₁
        obtain ⟨hout₂, hk₁₂, hp₂_rel⟩ := (hD_iff v₂).mp hv₂
        have hp₂_eq₁ : v₁ p₁ = v₁ p₂ := by
          rcases hp₁_rel with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        have hp₂_eq₂ : v₂ p₁ = v₂ p₂ := by
          rcases hp₂_rel with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        funext k
        by_cases h1 : k = p₁
        · exact h1 ▸ heq
        · by_cases h2 : k = p₂
          · exact h2 ▸ hp₂_eq₁.symm.trans (heq.trans hp₂_eq₂)
          · by_cases h3 : k = k₁
            · exact h3 ▸ hk₁₁.trans hk₁₂.symm
            · exact (hout₁ k (by simp [h1, h2, h3])).trans (hout₂ k (by simp [h1, h2, h3])).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        refine ⟨fun k ↦ if k = p₁ then a else if k = p₂ then a else if k = k₁ then x (j ℓ1)
            else TauCeti.deleteAt x (j ℓ) k, ?_, by simp⟩
        rw [hD_iff]
        refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.1, hk.2.1, hk.2.2]
        · simp [hp1_ne_k1.symm, hp2_ne_k1.symm]
        · rcases ha with rfl | rfl
          · left; simp [hp12.ne.symm]
          · right; simp [hp12.ne.symm]
    rw [hbij, Finset.card_pair hne_ab]
  have hsdiff_eq :
      ePair x x' (j ℓ) (j ℓ) \ (ePair x x' (j ℓ1) (j ℓ1) ∪ ePair x x' (j ℓ2) (j ℓ2)) =
        (ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ℓ1) (j ℓ1)) \ D := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, D]
    by_cases h1 : v ∈ ePair x x' (j ℓ) (j ℓ) <;>
      by_cases h2 : v ∈ ePair x x' (j ℓ1) (j ℓ1) <;>
      by_cases h3 : v ∈ ePair x x' (j ℓ2) (j ℓ2) <;> simp [h1, h2, h3]
  have hD_sub : D ⊆ ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ℓ1) (j ℓ1) := fun v hv ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_inter, D] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  have hcard_eq := Finset.card_sdiff_add_card_inter
    (ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ℓ1) (j ℓ1)) D
  rw [← hsdiff_eq, Finset.inter_eq_right.mpr hD_sub] at hcard_eq
  have h1 := claim_seven_sdiff_one hs (by omega : ℓ.val + 1 < τ.val)
  zify at hcard_eq hD_card
  linarith

end

/-! ### Claim 7': Right Diagonal Ball Disjointness and Differences via Word Reversal -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

/-- Claim 7', Part 1: for $\tau + 2 \le \ell_1$ and $\ell_1 + 3 \le \ell_2$,
$E^{j_{\ell_1}}_{j_{\ell_1}}$ and $E^{j_{\ell_2}}_{j_{\ell_2}}$ are disjoint. -/
theorem claim_seven'_disjoint (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ₁ ℓ₂ : Fin m} (hℓ₁ : τ.val + 2 ≤ ℓ₁.val) (h12 : ℓ₁.val + 3 ≤ ℓ₂.val) :
    Disjoint (ePair x x' (j ℓ₁) (j ℓ₁)) (ePair x x' (j ℓ₂) (j ℓ₂)) := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have h12_r : ℓ₂.rev.val + 3 ≤ ℓ₁.rev.val := by
    rw [Fin.val_rev, Fin.val_rev]; have := ℓ₂.isLt; omega
  have hℓ₁_r : ℓ₁.rev.val < τr.val := by
    rw [Fin.val_rev]; dsimp [τr]; have := ℓ₁.isLt; omega
  have hdisj := claim_seven_disjoint hs.rev h12_r hℓ₁_r
  have heq₁ := hs.ePair_diag_revWord_of_ge hℓ₁
  have heq₂ := hs.ePair_diag_revWord_of_ge (by omega : τ.val + 2 ≤ ℓ₂.val)
  change ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left ℓ₁.rev)
      (revRunEnd hs.isRunEndpoints_left ℓ₁.rev) =
    (ePair x x' (j ℓ₁) (j ℓ₁)).map (revWordEquiv (n - 1) q).toEmbedding at heq₁
  change ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left ℓ₂.rev)
      (revRunEnd hs.isRunEndpoints_left ℓ₂.rev) =
    (ePair x x' (j ℓ₂) (j ℓ₂)).map (revWordEquiv (n - 1) q).toEmbedding at heq₂
  rw [heq₁, heq₂] at hdisj
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_map.mpr ⟨v, hv2, rfl⟩) (Finset.mem_map.mpr ⟨v, hv1, rfl⟩)

/-- Claim 7', Part 1 (union form): for every $\ell$, $E^{j_\ell}_{j_\ell}$ is disjoint from
$\bigcup_{\ell' = \tau + 2}^{\ell - 3} E^{j_{\ell'}}_{j_{\ell'}}$. -/
theorem claim_seven'_biUnion_disjoint (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} :
    Disjoint (ePair x x' (j ℓ) (j ℓ))
      ((Finset.univ.filter (fun ℓ' : Fin m ↦ τ.val + 2 ≤ ℓ'.val ∧ ℓ'.val + 3 ≤ ℓ.val)).biUnion
        (fun ℓ' ↦ ePair x x' (j ℓ') (j ℓ'))) := by
  refine Finset.disjoint_left.mpr fun v hv hbu ↦ ?_
  obtain ⟨ℓ', hℓ', hv'⟩ := Finset.mem_biUnion.mp hbu
  obtain ⟨hτ, h12⟩ := (Finset.mem_filter.mp hℓ').2
  exact Finset.disjoint_left.mp (claim_seven'_disjoint hs hτ h12).symm hv hv'

/-- Claim 7', Part 3: for $\tau + 3 \le \ell$ ($0$-based),
$|E^{j_\ell}_{j_\ell} \setminus E^{j_{\ell-1}}_{j_{\ell-1}}| =
2(q - 1)n + q^2 - 8q + 6$. -/
theorem claim_seven'_sdiff_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 3 ≤ ℓ.val) :
    ((ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ⟨ℓ.val - 1, by omega⟩)
        (j ⟨ℓ.val - 1, by omega⟩)).card : ℤ) =
      2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 8 * (q : ℤ) + 6 := by
  let ℓ₁ : Fin m := ⟨ℓ.val - 1, by omega⟩
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hℓ_r : ℓ.rev.val + 1 < τr.val := by
    rw [Fin.val_rev]; dsimp [τr]; have := ℓ.isLt; omega
  have hc := claim_seven_sdiff_one hs.rev hℓ_r
  have hidx : (⟨ℓ.rev.val + 1, by omega⟩ : Fin m) = ℓ₁.rev := by
    ext; simp only [Fin.val_rev, ℓ₁]; have := ℓ.isLt; omega
  have heq_map :
      ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left ℓ.rev)
          (revRunEnd hs.isRunEndpoints_left ℓ.rev) \
        ePair (revWord x) (revWord x')
          (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 1, by omega⟩)
          (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 1, by omega⟩) =
      (ePair x x' (j ℓ) (j ℓ) \ ePair x x' (j ℓ₁) (j ℓ₁)).map
        (revWordEquiv (n - 1) q).toEmbedding := by
    rw [hidx, hs.ePair_diag_revWord_of_ge (by omega : τ.val + 2 ≤ ℓ.val),
      hs.ePair_diag_revWord_of_ge (by dsimp [ℓ₁]; omega)]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply]
  rwa [heq_map, Finset.card_map] at hc

/-- Claim 7', Part 2: for $\tau + 4 \le \ell$ ($0$-based),
$|E^{j_\ell}_{j_\ell} \setminus (E^{j_{\ell-1}}_{j_{\ell-1}} \cup E^{j_{\ell-2}}_{j_{\ell-2}})| =
2(q - 1)n + q^2 - 8q + 4$. -/
theorem claim_seven'_sdiff_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {ℓ : Fin m} (hℓ : τ.val + 4 ≤ ℓ.val) :
    ((ePair x x' (j ℓ) (j ℓ) \
        (ePair x x' (j ⟨ℓ.val - 1, by omega⟩) (j ⟨ℓ.val - 1, by omega⟩) ∪
          ePair x x' (j ⟨ℓ.val - 2, by omega⟩) (j ⟨ℓ.val - 2, by omega⟩))).card : ℤ) =
      2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 8 * (q : ℤ) + 4 := by
  let ℓ₁ : Fin m := ⟨ℓ.val - 1, by omega⟩
  let ℓ₂ : Fin m := ⟨ℓ.val - 2, by omega⟩
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hℓ_r : ℓ.rev.val + 2 < τr.val := by
    rw [Fin.val_rev]; dsimp [τr]; have := ℓ.isLt; omega
  have hc := claim_seven_sdiff_two hs.rev hℓ_r
  have hidx₁ : (⟨ℓ.rev.val + 1, by omega⟩ : Fin m) = ℓ₁.rev := by
    ext; simp only [Fin.val_rev, ℓ₁]; have := ℓ.isLt; omega
  have hidx₂ : (⟨ℓ.rev.val + 2, by omega⟩ : Fin m) = ℓ₂.rev := by
    ext; simp only [Fin.val_rev, ℓ₂]; have := ℓ.isLt; omega
  have heq_map :
      ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left ℓ.rev)
          (revRunEnd hs.isRunEndpoints_left ℓ.rev) \
        (ePair (revWord x) (revWord x')
            (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 1, by omega⟩)
            (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 1, by omega⟩) ∪
          ePair (revWord x) (revWord x')
            (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 2, by omega⟩)
            (revRunEnd hs.isRunEndpoints_left ⟨ℓ.rev.val + 2, by omega⟩)) =
      (ePair x x' (j ℓ) (j ℓ) \ (ePair x x' (j ℓ₁) (j ℓ₁) ∪ ePair x x' (j ℓ₂) (j ℓ₂))).map
        (revWordEquiv (n - 1) q).toEmbedding := by
    rw [hidx₁, hidx₂, hs.ePair_diag_revWord_of_ge (by omega : τ.val + 2 ≤ ℓ.val),
      hs.ePair_diag_revWord_of_ge (by dsimp [ℓ₁]; omega),
      hs.ePair_diag_revWord_of_ge (by dsimp [ℓ₂]; omega)]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map_equiv,
      revWordEquiv_symm, revWordEquiv_apply]
  rwa [heq_map, Finset.card_map] at hc

end

/-! ### Exact Cardinalities of Left and Right Diagonal Unions -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma card_leftDiagTail (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (d : ℕ) (hd1 : 1 ≤ d) (hdτ : d ≤ τ.val) :
    (((Finset.univ.filter (fun ℓ : Fin m ↦ τ.val - d ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))).card : ℤ) =
      2 * ((q : ℤ) - 1) * (d : ℤ) * (n : ℤ) +
        ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (d : ℤ) + 2 * (q : ℤ) + 2 +
        if 2 ≤ d then 2 else 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hsingle :
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val - 1 ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) =
            ePair x x' (j ⟨τ.val - 1, by omega⟩) (j ⟨τ.val - 1, by omega⟩) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨ℓ, ⟨h1, h2⟩, hv⟩ ↦ ?_,
          fun hv ↦ ⟨⟨τ.val - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hv⟩⟩
        have hℓ_eq : ℓ = ⟨τ.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← hℓ_eq]
      rw [hsingle, (card_ePair_diag_of_lt_tau hs (ℓ := ⟨τ.val - 1, by omega⟩)
        (by dsimp; omega)).2]
      simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
      push_cast
      ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with h_one | h_ge2
      · obtain rfl : d = 1 := h_one.symm
        let ℓ₀ : Fin m := ⟨τ.val - 2, by omega⟩
        let ℓ₁ : Fin m := ⟨τ.val - 1, by omega⟩
        have hS2 :
            (Finset.univ.filter
                (fun ℓ : Fin m ↦ τ.val - (1 + 1) ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
                (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) =
              (ePair x x' (j ℓ₀) (j ℓ₀) \ ePair x x' (j ℓ₁) (j ℓ₁)) ∪
                ePair x x' (j ℓ₁) (j ℓ₁) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨ℓ, ⟨h1, h2⟩, hv⟩
            have hcases : ℓ.val = τ.val - 2 ∨ ℓ.val = τ.val - 1 := by omega
            rcases hcases with h | h
            · have heq : ℓ = ℓ₀ := Fin.ext (by dsimp [ℓ₀]; exact h)
              rw [heq] at hv; by_cases hv1 : v ∈ ePair x x' (j ℓ₁) (j ℓ₁)
              · exact Or.inr hv1
              · exact Or.inl ⟨hv, hv1⟩
            · have heq : ℓ = ℓ₁ := Fin.ext (by dsimp [ℓ₁]; exact h)
              exact Or.inr (heq ▸ hv)
          · rintro (⟨hv0, _⟩ | hv1)
            · exact ⟨ℓ₀, ⟨by dsimp [ℓ₀]; omega, by dsimp [ℓ₀]; omega⟩, hv0⟩
            · exact ⟨ℓ₁, ⟨by dsimp [ℓ₁]; omega, by dsimp [ℓ₁]; omega⟩, hv1⟩
        rw [hS2, Finset.card_union_of_disjoint
          (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 h2)]
        have hs1 := claim_seven_sdiff_one hs (ℓ := ℓ₀) (by dsimp [ℓ₀]; omega)
        have hℓ₁_eq : (⟨ℓ₀.val + 1, by dsimp [ℓ₀]; omega⟩ : Fin m) = ℓ₁ :=
          Fin.ext (by dsimp [ℓ₀, ℓ₁]; omega)
        rw [hℓ₁_eq] at hs1
        have hd1 := (card_ePair_diag_of_lt_tau hs (ℓ := ℓ₁) (by dsimp [ℓ₁]; omega)).2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ 1 + 1) h]
        push_cast
        rw [hs1, hd1]
        ring
      · let ℓ₀ : Fin m := ⟨τ.val - (d + 1), by omega⟩
        let ℓ₁ : Fin m := ⟨ℓ₀.val + 1, by dsimp [ℓ₀]; omega⟩
        let ℓ₂ : Fin m := ⟨ℓ₀.val + 2, by dsimp [ℓ₀]; omega⟩
        let Sd : Finset (Fin (n - 1) → Fin q) :=
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val - d ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
            (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))
        have hdecomp :
            (Finset.univ.filter
                (fun ℓ : Fin m ↦ τ.val - (d + 1) ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
                (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) =
              (ePair x x' (j ℓ₀) (j ℓ₀) \
                (ePair x x' (j ℓ₁) (j ℓ₁) ∪ ePair x x' (j ℓ₂) (j ℓ₂))) ∪ Sd := by
          ext v
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, Sd]
          constructor
          · rintro ⟨ℓ, ⟨h1, h2⟩, hv⟩
            by_cases h0 : ℓ.val = τ.val - (d + 1)
            · have heq : ℓ = ℓ₀ := Fin.ext (by dsimp [ℓ₀]; exact h0)
              rw [heq] at hv
              by_cases hv12 : v ∈ ePair x x' (j ℓ₁) (j ℓ₁) ∪ ePair x x' (j ℓ₂) (j ℓ₂)
              · rcases Finset.mem_union.mp hv12 with hv1 | hv2
                · exact Or.inr ⟨ℓ₁, ⟨by dsimp [ℓ₁, ℓ₀]; omega, by dsimp [ℓ₁, ℓ₀]; omega⟩, hv1⟩
                · exact Or.inr ⟨ℓ₂, ⟨by dsimp [ℓ₂, ℓ₀]; omega, by dsimp [ℓ₂, ℓ₀]; omega⟩, hv2⟩
              · exact Or.inl ⟨hv, fun h ↦ hv12 (Finset.mem_union.mpr h)⟩
            · exact Or.inr ⟨ℓ, ⟨by omega, h2⟩, hv⟩
          · rintro (⟨hv0, _⟩ | ⟨ℓ, ⟨h1, h2⟩, hv⟩)
            · exact ⟨ℓ₀, ⟨by dsimp [ℓ₀]; omega, by dsimp [ℓ₀]; omega⟩, hv0⟩
            · exact ⟨ℓ, ⟨by omega, h2⟩, hv⟩
        have hdisj :
            Disjoint (ePair x x' (j ℓ₀) (j ℓ₀) \
              (ePair x x' (j ℓ₁) (j ℓ₁) ∪ ePair x x' (j ℓ₂) (j ℓ₂))) Sd := by
          refine Finset.disjoint_left.mpr fun v hvL hvR ↦ ?_
          obtain ⟨hv₀, hv_not⟩ := Finset.mem_sdiff.mp hvL
          obtain ⟨ℓ', hℓ'_f, hv'⟩ := Finset.mem_biUnion.mp hvR
          obtain ⟨hℓ'_lo, hℓ'_hi⟩ := (Finset.mem_filter.mp hℓ'_f).2
          have hcases : ℓ'.val = ℓ₁.val ∨ ℓ'.val = ℓ₂.val ∨ ℓ₀.val + 3 ≤ ℓ'.val := by
            dsimp [ℓ₁, ℓ₂, ℓ₀] at *; omega
          rcases hcases with h1 | h2 | h3
          · have heq : ℓ' = ℓ₁ := Fin.ext h1
            exact hv_not (Finset.mem_union_left _ (heq ▸ hv'))
          · have heq : ℓ' = ℓ₂ := Fin.ext h2
            exact hv_not (Finset.mem_union_right _ (heq ▸ hv'))
          · exact Finset.disjoint_left.mp (claim_seven_disjoint hs h3 hℓ'_hi) hv₀ hv'
        rw [hdecomp, Finset.card_union_of_disjoint hdisj]
        have hs2 := claim_seven_sdiff_two hs (ℓ := ℓ₀) (by dsimp [ℓ₀]; omega)
        have hℓ₁_eq : (⟨ℓ₀.val + 1, by dsimp [ℓ₀]; omega⟩ : Fin m) = ℓ₁ := rfl
        have hℓ₂_eq : (⟨ℓ₀.val + 2, by dsimp [ℓ₀]; omega⟩ : Fin m) = ℓ₂ := rfl
        rw [hℓ₁_eq, hℓ₂_eq] at hs2
        have hih := ih h_ge2.le (by omega)
        change (Sd.card : ℤ) = _ at hih
        have h2d : 2 ≤ d := h_ge2
        have h2d1 : 2 ≤ d + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2d h] at hih
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2d1 h]
        push_cast
        rw [hs2, hih]
        ring

/-- Exact cardinality of the left diagonal union $\bigcup_{\ell < \tau} E^{j_\ell}_{j_\ell}$ for
$1 \le \tau$ ($0$-based, i.e., $\tau > 1$ in $1$-based indexing). -/
theorem card_leftDiagUnion (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : 1 ≤ τ.val) :
    ((leftDiagUnion x x' j τ).card : ℤ) =
      2 * ((q : ℤ) - 1) * (τ.val : ℤ) * (n : ℤ) +
        ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (τ.val : ℤ) + 2 * (q : ℤ) + 2 +
        if 2 ≤ τ.val then 2 else 0 := by
  have heq : leftDiagUnion x x' j τ =
      (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val - τ.val ≤ ℓ.val ∧ ℓ.val < τ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by
    simp [leftDiagUnion_def]
  rw [heq]
  exact card_leftDiagTail hs τ.val hτ le_rfl

/-- Exact cardinality of the right diagonal union $\bigcup_{\ell \ge \tau + 2} E^{j_\ell}_{j_\ell}$
for $\tau + 2 < m$ ($0$-based, i.e., $\tau < m - 1$ in $1$-based indexing). -/
theorem card_rightDiagUnion (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (hτ : τ.val + 2 < m) :
    ((rightDiagUnion x x' j τ).card : ℤ) =
      2 * ((q : ℤ) - 1) * ((m - 2 - τ.val : ℕ) : ℤ) * (n : ℤ) +
        ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((m - 2 - τ.val : ℕ) : ℤ) +
        2 * (q : ℤ) + 2 + if 2 ≤ m - 2 - τ.val then 2 else 0 := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hc := card_leftDiagUnion hs.rev (by dsimp [τr]; omega : 1 ≤ τr.val)
  have heq := hs.leftDiagUnion_revWord
  change leftDiagUnion (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left) τr =
      (rightDiagUnion x x' j τ).map (revWordEquiv (n - 1) q).toEmbedding at heq
  rwa [heq, Finset.card_map] at hc

end

end Papers.arxiv_2601_07547
