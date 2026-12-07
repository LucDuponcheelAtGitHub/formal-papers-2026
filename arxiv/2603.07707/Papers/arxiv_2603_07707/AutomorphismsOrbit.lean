module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.TwinAutomorphisms

/-!
# Orbit Rigidity on Blocks `6, 7, 8` of `byzovPushkarevDigraph n` (`2 ≤ n`)

This module establishes the bottom-block rigidity needed for the automorphism classification of
$D_n = \mathrm{byzovPushkarevDigraph}\ n$ (`n ≥ 2`) in Section 4 of
Viktor A. Byzov and Igor A. Pushkarev, `arXiv:2603.07707v2`:

1. Out-neighborhood equivalence classes have size `≥ 6` on top blocks (`0..5`) and `≤ 3` on bottom
   blocks (`6, 7, 8`).
2. Unique in-neighborhood characterization of block `6` among bottom vertices, forcing every
   automorphism `φ` of `byzovPushkarevDigraph n` (`n ≥ 2`) to stabilize block `6` setwise
   (`iso_six_fst_eq_six`).
3. After shifting to fix `(6, 0)`, every automorphism fixes all vertices in blocks `6`, `7`, and `8`
   pointwise (`iso_fix_six`, `iso_fix_seven_eight`).

## Main declarations

- `Papers.arxiv_2603_07707.adj_bot_unique_in_iff`,
  `Papers.arxiv_2603_07707.adj_six_five_self_and_succ`
- `Papers.arxiv_2603_07707.iso_six_fst_eq_six`,
  `Papers.arxiv_2603_07707.iso_fix_six`,
  `Papers.arxiv_2603_07707.iso_fix_seven_eight`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`, Conjecture at
  `lines 394–396`): orbit rigidity lemmas on blocks `6..8` for `n ≥ 2`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators

namespace Papers.arxiv_2603_07707

section OrbitRigidity

private lemma fin_ofNat_add_one {m : ℕ} [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext; simp [Fin.val_add, Nat.add_mod_mod]

private lemma fin_ofNat_add {m : ℕ} [NeZero m] (a b : ℕ) :
    Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b := by
  ext; simp [Fin.val_add]

private lemma ofNat_sub_ofNat {m a b : ℕ} [NeZero m] (h : b ≤ a) :
    Fin.ofNat m a - Fin.ofNat m b = Fin.ofNat m (a - b) := by
  conv_lhs => rw [← Nat.add_sub_cancel' h, fin_ofNat_add]
  rw [add_sub_cancel_left]

private lemma ofNat_ne_of_lt {m a b : ℕ} [NeZero m] (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    Fin.ofNat m a ≠ Fin.ofNat m b := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hne hv

private lemma sameOutNeighbor_top_blocks {n : ℕ} (hn : 2 ≤ n) {b b' : Fin 9}
    (hb : (b : ℕ) < 6) (hb' : (b' : ℕ) < 6) (i : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).SameOutNeighbor (b, i)
      (b', i + Fin.ofNat (2 * n + 3) (b : ℕ) - Fin.ofNat (2 * n + 3) (b' : ℕ)) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [sameOutNeighbor_iff]
  rintro ⟨bc, k⟩
  rw [byzovPushkarevDigraph_adj_top_iff hn hb, byzovPushkarevDigraph_adj_top_iff hn hb']
  set j := i + Fin.ofNat (2 * n + 3) (b : ℕ) - Fin.ofNat (2 * n + 3) (b' : ℕ)
  have hdiff : k - j = (k - i) - Fin.ofNat (2 * n + 3) (b : ℕ) +
      Fin.ofNat (2 * n + 3) (b' : ℕ) := by dsimp only [j]; abel
  have hadd : ∀ c : ℕ, (k - j) - Fin.ofNat (2 * n + 3) ((b' : ℕ) + c) =
      (k - i) - Fin.ofNat (2 * n + 3) ((b : ℕ) + c) := fun c ↦ by
    rw [hdiff, fin_ofNat_add (b' : ℕ) c, fin_ofNat_add (b : ℕ) c]; abel
  have hle : ∀ c : ℕ,
      (((k - i - Fin.ofNat (2 * n + 3) ((b : ℕ) + c) : Fin (2 * n + 3)) : ℕ) ≤ n) ↔
      (((k - j - Fin.ofNat (2 * n + 3) ((b' : ℕ) + c) : Fin (2 * n + 3)) : ℕ) ≤ n) :=
    fun c ↦ by rw [hadd c]
  have hEq : ∀ c : ℕ, (k - i = Fin.ofNat (2 * n + 3) ((b : ℕ) + c)) ↔
      (k - j = Fin.ofNat (2 * n + 3) ((b' : ℕ) + c)) := fun c ↦ by
    rw [hdiff, fin_ofNat_add (b' : ℕ) c, fin_ofNat_add (b : ℕ) c]
    exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by
      calc k - i = (k - i - Fin.ofNat (2 * n + 3) (b : ℕ) + Fin.ofNat (2 * n + 3) (b' : ℕ)) -
            Fin.ofNat (2 * n + 3) (b' : ℕ) + Fin.ofNat (2 * n + 3) (b : ℕ) := by abel
        _ = Fin.ofNat (2 * n + 3) (b : ℕ) + Fin.ofNat (2 * n + 3) c := by rw [h]; abel⟩
  fin_cases bc
  · exact Iff.rfl
  · exact hle 0
  · exact hle 1
  · exact hle (n - 1)
  · exact hle (n - 2)
  · exact hEq (2 * n)
  · exact or_congr (hEq 1) (by simpa [add_assoc] using hEq (n + 1))
  · exact hle 2
  · exact hle 1

private lemma six_le_ncard_outEquivClass_top {n : ℕ} (hn : 2 ≤ n) {b : Fin 9} (hb : (b : ℕ) < 6)
    (i : Fin (2 * n + 3)) :
    6 ≤ ((byzovPushkarevDigraph n).outEquivClass (b, i)).ncard := by
  let g : {b' : Fin 9 // (b' : ℕ) < 6} → Fin 9 × Fin (2 * n + 3) :=
    fun b' ↦ (b'.1, i + Fin.ofNat (2 * n + 3) (b : ℕ) - Fin.ofNat (2 * n + 3) (b'.1 : ℕ))
  have hginj : Function.Injective g := fun b₁ b₂ h ↦ Subtype.ext (congrArg Prod.fst h)
  have hsub : g '' Set.univ ⊆ (byzovPushkarevDigraph n).outEquivClass (b, i) := by
    rintro _ ⟨b', _, rfl⟩
    exact (sameOutNeighbor_top_blocks hn hb b'.2 i).symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ hginj, Set.ncard_univ, Nat.card_eq_fintype_card,
    show Fintype.card {b' : Fin 9 // (b' : ℕ) < 6} = 6 by decide] at hle
  exact hle

private lemma outEquivClass_bot_eq {n : ℕ} (hn : 2 ≤ n) {b : Fin 9} (hb : ¬ (b : ℕ) < 6)
    (i : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).outEquivClass (b, i) = {(6, i), (7, i), (8, i)} := by
  ext ⟨bc, j⟩
  rw [mem_outEquivClass_iff]
  constructor
  · intro hsame
    have h00 : (byzovPushkarevDigraph n).Adj (b, i) (0, 0) :=
      (byzovPushkarevDigraph_adj_bot_iff hn hb i 0).mpr trivial
    have hbc00 := (sameOutNeighbor_iff.mp hsame (0, 0)).mpr h00
    have hbc : ¬ (bc : ℕ) < 6 := fun hlt ↦ (byzovPushkarevDigraph_adj_top_iff hn hlt j 0).mp hbc00
    have h7 : (byzovPushkarevDigraph n).Adj (b, i) (7, i + Fin.ofNat (2 * n + 3) 2) := by
      rw [byzovPushkarevDigraph_adj_bot_iff hn hb]
      change i + Fin.ofNat (2 * n + 3) 2 - i = Fin.ofNat (2 * n + 3) 2
      abel_nf
    have hbc7 := (sameOutNeighbor_iff.mp hsame (7, i + Fin.ofNat (2 * n + 3) 2)).mpr h7
    rw [byzovPushkarevDigraph_adj_bot_iff hn hbc] at hbc7
    change i + Fin.ofNat (2 * n + 3) 2 - j = Fin.ofNat (2 * n + 3) 2 at hbc7
    have hj : j = i := by
      have h' := sub_eq_iff_eq_add.mp hbc7
      exact (add_right_cancel (h'.trans (add_comm _ j))).symm
    subst hj
    fin_cases bc <;> simp at hbc ⊢
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [sameOutNeighbor_iff]; rintro ⟨c, k⟩
        rw [byzovPushkarevDigraph_adj_bot_iff hn (by decide : ¬ (_ : ℕ) < 6),
          byzovPushkarevDigraph_adj_bot_iff hn hb]

private lemma ncard_outEquivClass_bot_le_three {n : ℕ} (hn : 2 ≤ n) {b : Fin 9}
    (hb : ¬ (b : ℕ) < 6) (i : Fin (2 * n + 3)) :
    ((byzovPushkarevDigraph n).outEquivClass (b, i)).ncard ≤ 3 := by
  rw [outEquivClass_bot_eq hn hb i]
  exact (Set.ncard_insert_le _ _).trans
    (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))

private lemma sameInNeighbor_seven_eight {n : ℕ} (hn : 2 ≤ n) (j : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).SameInNeighbor (7, j) (8, j - 1) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [sameInNeighbor_iff]
  rintro ⟨br, k⟩
  by_cases hbr : (br : ℕ) < 6
  · rw [byzovPushkarevDigraph_adj_top_iff hn hbr, byzovPushkarevDigraph_adj_top_iff hn hbr]
    change (((j - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + 2) : Fin (2 * n + 3)) : ℕ) ≤ n) ↔
      (((j - 1 - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) : Fin (2 * n + 3)) : ℕ) ≤ n)
    rw [show (br : ℕ) + 2 = ((br : ℕ) + 1) + 1 by omega, fin_ofNat_add_one,
      show j - 1 - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) =
        j - k - (Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) + 1) by abel]
  · rw [byzovPushkarevDigraph_adj_bot_iff hn hbr, byzovPushkarevDigraph_adj_bot_iff hn hbr]
    change (j - k = Fin.ofNat (2 * n + 3) 2) ↔
      (j - 1 - k = Fin.ofNat (2 * n + 3) 1)
    have h2eq : Fin.ofNat (2 * n + 3) 2 = Fin.ofNat (2 * n + 3) 1 + 1 := by
      rw [← fin_ofNat_add_one]
    rw [h2eq, show j - 1 - k = (j - k) - 1 by abel]
    exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩

private lemma fin_mul_four_cancel {n : ℕ} (d : Fin (2 * n + 3)) (hd : 4 • d = 0) : d = 0 := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  set e := ZMod.finEquiv (2 * n + 3)
  have he : (4 : ZMod (2 * n + 3)) * e d = 0 := by
    have h1 := congrArg e hd
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h1
    simpa using h1
  have hinv : (n + 2 : ZMod (2 * n + 3)) * 2 = 1 := by
    have h2n3 : ((2 * n + 3 : ℕ) : ZMod (2 * n + 3)) = 0 := ZMod.natCast_self (2 * n + 3)
    have hlin : (n + 2 : ZMod (2 * n + 3)) * 2 = ((2 * n + 3 : ℕ) : ZMod (2 * n + 3)) + 1 := by
      push_cast; ring
    rw [hlin, h2n3, zero_add]
  have he0 : e d = 0 := by
    calc e d = ((n + 2 : ZMod (2 * n + 3)) * 2) * ((n + 2 : ZMod (2 * n + 3)) * 2) * e d := by
          rw [hinv, one_mul, one_mul]
      _ = (n + 2 : ZMod (2 * n + 3)) ^ 2 * (4 * e d) := by ring
      _ = 0 := by rw [he, mul_zero]
  exact e.injective (he0.trans (map_zero e).symm)

/-- Unique in-neighbor characterization from `(6, k)` to `(b, x)` for `b ∈ {1, 2, 3, 4, 7, 8}`. -/
theorem adj_bot_unique_in_iff {n : ℕ} (hn : 2 ≤ n) {b : Fin 9}
    (hb : b ∈ ({1, 2, 3, 4, 7, 8} : Set (Fin 9))) (x k : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).Adj (6, k) (b, x) ↔
      k = x - Fin.ofNat (2 * n + 3)
        (match (b : ℕ) with | 1 => 0 | 2 => 1 | 3 => n - 1 | 4 => n - 2 | 7 => 2 | _ => 1) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
  fin_cases b <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.isValue] at hb ⊢ <;>
    try contradiction
  all_goals
    try simp only [Fin.ofNat_zero]
    exact ⟨fun h ↦ eq_sub_of_add_eq (by rw [← h]; abel), fun h ↦ by rw [h]; abel⟩

private lemma adj_six_six_of_ne {n : ℕ} (hn : 2 ≤ n) {x k : Fin (2 * n + 3)} {s : ℕ}
    (hs : s < 2 * n + 3) (hdiff : x - k = Fin.ofNat (2 * n + 3) s)
    (h0 : s ≠ 0) (h2 : s ≠ 2) (hn2 : s ≠ n + 2) (hn3 : s ≠ n + 3) :
    (byzovPushkarevDigraph n).Adj (6, k) (6, x) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [byzovPushkarevDigraph_adj_bot_iff hn (by decide : ¬ ((6 : Fin 9) : ℕ) < 6), hdiff]
  rintro (h | h | h | h)
  · exact ofNat_ne_of_lt hs (by omega) h0 h
  · exact ofNat_ne_of_lt hs (by omega) h2 h
  · exact ofNat_ne_of_lt hs (by omega) hn2 h
  · exact ofNat_ne_of_lt hs (by omega) hn3 h

/-- Both `(6, i)` and `(6, i + 1)` have directed edges to `(5, i)` for `n ≥ 2`. -/
theorem adj_six_five_self_and_succ {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).Adj (6, i) (5, i) ∧
      (byzovPushkarevDigraph n).Adj (6, i + 1) (5, i) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  constructor
  · rw [byzovPushkarevDigraph_adj_bot_iff hn h6, sub_self]
    rintro (h | h)
    · exact ofNat_ne_of_lt (by omega : 0 < 2 * n + 3) (by omega : n - 1 < 2 * n + 3)
        (by omega) h
    · exact ofNat_ne_of_lt (by omega : 0 < 2 * n + 3) (by omega : 2 * n + 1 < 2 * n + 3)
        (by omega) h
  · rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
    have h2n3 : (Fin.ofNat (2 * n + 3) (2 * n + 3) : Fin (2 * n + 3)) = 0 :=
      Fin.ext (Nat.mod_self _)
    have hd : i - (i + 1) = Fin.ofNat (2 * n + 3) (2 * n + 2) := by
      rw [show i - (i + 1) = 0 - Fin.ofNat (2 * n + 3) 1 by abel, ← h2n3,
        ofNat_sub_ofNat (by omega : 1 ≤ 2 * n + 3)]
      rfl
    rw [hd]
    rintro (h | h)
    · exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 2 * n + 2 ≠ n - 1) h
    · exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 2 * n + 2 ≠ 2 * n + 1) h

private lemma eq_of_sameInNeighbor_six {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n + 3))
    {w : Fin 9 × Fin (2 * n + 3)} (hsame : (byzovPushkarevDigraph n).SameInNeighbor (6, i) w) :
    w = (6, i) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rcases w with ⟨bc, j⟩
  have h01 : (byzovPushkarevDigraph n).Adj (0, i - 1) (6, i) := by
    rw [byzovPushkarevDigraph_adj_top_iff hn (by decide : ((0 : Fin 9) : ℕ) < 6)]
    left; change i - (i - 1) = Fin.ofNat (2 * n + 3) 1; rw [sub_sub_cancel]; rfl
  have h0n1 : (byzovPushkarevDigraph n).Adj (0, i - Fin.ofNat (2 * n + 3) (n + 1)) (6, i) := by
    rw [byzovPushkarevDigraph_adj_top_iff hn (by decide : ((0 : Fin 9) : ℕ) < 6)]
    right; simp
  have h1_ne_n1 : (1 : Fin (2 * n + 3)) ≠ Fin.ofNat (2 * n + 3) (n + 1) := by
    change Fin.ofNat (2 * n + 3) 1 ≠ Fin.ofNat (2 * n + 3) (n + 1)
    exact ofNat_ne_of_lt (by omega) (by omega) (by omega)
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  have h6_1 : (byzovPushkarevDigraph n).Adj (6, i - 1) (6, i) :=
    adj_six_six_of_ne hn (by omega : 1 < 2 * n + 3) (by abel)
      (by omega) (by omega) (by omega) (by omega)
  have h6_n1 : (byzovPushkarevDigraph n).Adj (6, i - Fin.ofNat (2 * n + 3) (n + 1)) (6, i) :=
    adj_six_six_of_ne hn (by omega : n + 1 < 2 * n + 3) (by rw [sub_sub_cancel])
      (by omega) (by omega) (by omega) (by omega)
  have h01' := (sameInNeighbor_iff.mp hsame (0, i - 1)).mp h01
  have h0n1' := (sameInNeighbor_iff.mp hsame (0, i - Fin.ofNat (2 * n + 3) (n + 1))).mp h0n1
  have h6_1' := (sameInNeighbor_iff.mp hsame (6, i - 1)).mp h6_1
  have h6_n1' := (sameInNeighbor_iff.mp hsame (6, i - Fin.ofNat (2 * n + 3) (n + 1))).mp h6_n1
  by_cases hmem : bc ∈ ({1, 2, 3, 4, 7, 8} : Set (Fin 9))
  · rw [adj_bot_unique_in_iff hn hmem] at h6_1' h6_n1'
    exact absurd (sub_right_inj.mp (h6_1'.trans h6_n1'.symm)) h1_ne_n1
  · fin_cases bc <;>
      try exact absurd hmem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
    · rw [byzovPushkarevDigraph_adj_top_iff hn (by decide : ((0 : Fin 9) : ℕ) < 6)] at h01'
      exact h01'.elim
    · rw [byzovPushkarevDigraph_adj_top_iff hn (by decide : ((0 : Fin 9) : ℕ) < 6)] at h01' h0n1'
      have heq : j - (i - 1) = j - (i - Fin.ofNat (2 * n + 3) (n + 1)) := h01'.trans h0n1'.symm
      have h' : (j - i) + 1 = (j - i) + Fin.ofNat (2 * n + 3) (n + 1) := by
        calc (j - i) + 1 = j - (i - 1) := by abel
          _ = j - (i - Fin.ofNat (2 * n + 3) (n + 1)) := heq
          _ = (j - i) + Fin.ofNat (2 * n + 3) (n + 1) := by abel
      exact absurd (add_left_cancel h') h1_ne_n1
    · change (6, j) = (6, i)
      have hsame' : (byzovPushkarevDigraph n).SameInNeighbor (6, i) (6, j) := hsame
      have hS : ∀ x k : Fin (2 * n + 3),
          ¬ (byzovPushkarevDigraph n).Adj (6, k) (6, x) ↔
            k ∈ ({x, x - Fin.ofNat (2 * n + 3) 2, x - Fin.ofNat (2 * n + 3) (n + 2),
              x - Fin.ofNat (2 * n + 3) (n + 3)} : Finset (Fin (2 * n + 3))) := fun x k ↦ by
        rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
        change ¬ ¬ (x - k = 0 ∨ x - k = Fin.ofNat (2 * n + 3) 2 ∨
          x - k = Fin.ofNat (2 * n + 3) (n + 2) ∨ x - k = Fin.ofNat (2 * n + 3) (n + 3)) ↔ _
        rw [not_not]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (h | h | h | h)
        · exact Or.inl (sub_eq_zero.mp h).symm
        · exact Or.inr (Or.inl (eq_sub_of_add_eq (by rw [← h]; abel)))
        · exact Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq (by rw [← h]; abel))))
        · exact Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq (by rw [← h]; abel))))
        · rw [h, sub_self]; exact Or.inl rfl
        · rw [h]; right; left; abel
        · rw [h]; right; right; left; abel
        · rw [h]; right; right; right; abel
      have hset : ({i, i - Fin.ofNat (2 * n + 3) 2, i - Fin.ofNat (2 * n + 3) (n + 2),
            i - Fin.ofNat (2 * n + 3) (n + 3)} : Finset (Fin (2 * n + 3))) =
          {j, j - Fin.ofNat (2 * n + 3) 2, j - Fin.ofNat (2 * n + 3) (n + 2),
            j - Fin.ofNat (2 * n + 3) (n + 3)} := by
        ext k; rw [← hS i k, ← hS j k, sameInNeighbor_iff.mp hsame' (6, k)]
      have hsum_eq : ∀ x : Fin (2 * n + 3),
          ∑ k ∈ ({x, x - Fin.ofNat (2 * n + 3) 2, x - Fin.ofNat (2 * n + 3) (n + 2),
            x - Fin.ofNat (2 * n + 3) (n + 3)} : Finset (Fin (2 * n + 3))), k =
          4 • x - (Fin.ofNat (2 * n + 3) 2 + Fin.ofNat (2 * n + 3) (n + 2) +
            Fin.ofNat (2 * n + 3) (n + 3)) := fun x ↦ by
        have hsub_ne : ∀ {a b : ℕ}, a < 2 * n + 3 → b < 2 * n + 3 → a ≠ b →
            x - Fin.ofNat (2 * n + 3) a ≠ x - Fin.ofNat (2 * n + 3) b :=
          fun ha hb hne h ↦ ofNat_ne_of_lt ha hb hne (sub_right_inj.mp h)
        have hself_ne : ∀ {a : ℕ}, a < 2 * n + 3 → 0 ≠ a →
            x ≠ x - Fin.ofNat (2 * n + 3) a := fun {a} ha hne h ↦ by
          have h' : x - Fin.ofNat (2 * n + 3) 0 = x - Fin.ofNat (2 * n + 3) a := by
            rwa [show Fin.ofNat (2 * n + 3) 0 = 0 from rfl, sub_zero]
          exact ofNat_ne_of_lt (by omega) ha hne (sub_right_inj.mp h')
        have hd1 : x ∉ ({x - Fin.ofNat (2 * n + 3) 2, x - Fin.ofNat (2 * n + 3) (n + 2),
            x - Fin.ofNat (2 * n + 3) (n + 3)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          · exact hself_ne (by omega) (by omega) h
          · exact hself_ne (by omega) (by omega) h
          · exact hself_ne (by omega) (by omega) h
        have hd2 : x - Fin.ofNat (2 * n + 3) 2 ∉ ({x - Fin.ofNat (2 * n + 3) (n + 2),
            x - Fin.ofNat (2 * n + 3) (n + 3)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact hsub_ne (by omega) (by omega) (by omega) h
          · exact hsub_ne (by omega) (by omega) (by omega) h
        have hd3 : x - Fin.ofNat (2 * n + 3) (n + 2) ∉
            ({x - Fin.ofNat (2 * n + 3) (n + 3)} : Finset _) := fun h ↦ by
          simp only [Finset.mem_singleton] at h
          exact hsub_ne (by omega) (by omega) (by omega) h
        rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
          Finset.sum_singleton, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul,
          add_nsmul, one_nsmul]
        abel
      have hsum := congrArg (Finset.sum · id) hset
      simp only [id] at hsum
      rw [hsum_eq i, hsum_eq j] at hsum
      have h4 : 4 • (j - i) = 0 := by rw [smul_sub, sub_eq_zero]; exact (sub_left_inj.mp hsum).symm
      rw [sub_eq_zero.mp (fin_mul_four_cancel (j - i) h4)]

/-- Every automorphism of `byzovPushkarevDigraph n` (`n ≥ 2`) preserves block `6` setwise. -/
theorem iso_six_fst_eq_six {n : ℕ} (hn : 2 ≤ n)
    (φ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) (i : Fin (2 * n + 3)) :
    (φ (6, i)).1 = 6 := by
  have hnc : ((byzovPushkarevDigraph n).outEquivClass (φ (6, i))).ncard ≤ 3 := by
    rw [← φ.image_outEquivClass (6, i), Set.ncard_image_of_injective _ φ.injective]
    exact ncard_outEquivClass_bot_le_three hn (by decide : ¬ ((6 : Fin 9) : ℕ) < 6) i
  have hbot : ¬ ((φ (6, i)).1 : ℕ) < 6 := fun hlt ↦ by
    have h6 := six_le_ncard_outEquivClass_top hn hlt (φ (6, i)).2
    rw [Prod.mk.eta] at h6
    omega
  rcases hmk : φ (6, i) with ⟨bc, j⟩
  dsimp only
  fin_cases bc
  · simp [hmk] at hbot
  · simp [hmk] at hbot
  · simp [hmk] at hbot
  · simp [hmk] at hbot
  · simp [hmk] at hbot
  · simp [hmk] at hbot
  · rfl
  · exfalso
    have hpre : (byzovPushkarevDigraph n).SameInNeighbor (6, i) (φ.symm (8, j - 1)) := by
      rw [← φ.sameInNeighbor_iff, φ.apply_symm_apply, hmk]
      exact sameInNeighbor_seven_eight hn j
    have h1 := congrArg φ (eq_of_sameInNeighbor_six hn i hpre)
    rw [φ.apply_symm_apply, hmk] at h1
    exact absurd (congrArg Prod.fst h1) (by decide : (8 : Fin 9) ≠ 7)
  · exfalso
    have hpre : (byzovPushkarevDigraph n).SameInNeighbor (6, i) (φ.symm (7, j + 1)) := by
      rw [← φ.sameInNeighbor_iff, φ.apply_symm_apply, hmk]
      simpa [add_sub_cancel_right] using (sameInNeighbor_seven_eight hn (j + 1)).symm
    have h1 := congrArg φ (eq_of_sameInNeighbor_six hn i hpre)
    rw [φ.apply_symm_apply, hmk] at h1
    exact absurd (congrArg Prod.fst h1) (by decide : (7 : Fin 9) ≠ 8)

private lemma iso_fix_six_step {n : ℕ} (hn : 2 ≤ n)
    (ψ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n))
    (hsix : ∀ k : Fin (2 * n + 3), (ψ (6, k)).1 = 6) {i : Fin (2 * n + 3)}
    (hi : ψ (6, i) = (6, i)) :
    ψ (6, i + Fin.ofNat (2 * n + 3) 2) = (6, i + Fin.ofNat (2 * n + 3) 2) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  let a : Fin 9 × Fin (2 * n + 3) := (6, i + Fin.ofNat (2 * n + 3) 2)
  let b : Fin 9 × Fin (2 * n + 3) := (6, i + Fin.ofNat (2 * n + 3) (n + 2))
  let c : Fin 9 × Fin (2 * n + 3) := (6, i + Fin.ofNat (2 * n + 3) (n + 3))
  let T : Finset (Fin 9 × Fin (2 * n + 3)) := {a, b, c}
  have hadd_ne : ∀ {s : ℕ}, s < 2 * n + 3 → s ≠ 0 →
      i + Fin.ofNat (2 * n + 3) s ≠ i := fun hs hne h ↦
    ofNat_ne_of_lt hs (by omega) hne
      (add_left_cancel (h.trans (add_zero i).symm) |>.trans (by rfl))
  have hT_iff : ∀ u : Fin 9 × Fin (2 * n + 3),
      u ∈ T ↔ u.1 = 6 ∧ u ≠ (6, i) ∧ ¬ (byzovPushkarevDigraph n).Adj (6, i) u := fun ⟨bu, k⟩ ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, a, b, c]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨rfl, fun ⟨_, hk0⟩ ↦ hadd_ne (by omega) (by omega) hk0, ?_⟩
        rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
        change ¬ ¬ (i + Fin.ofNat (2 * n + 3) 2 - i = 0 ∨
          i + Fin.ofNat (2 * n + 3) 2 - i = Fin.ofNat (2 * n + 3) 2 ∨
          i + Fin.ofNat (2 * n + 3) 2 - i = Fin.ofNat (2 * n + 3) (n + 2) ∨
          i + Fin.ofNat (2 * n + 3) 2 - i = Fin.ofNat (2 * n + 3) (n + 3))
        rw [not_not]; right; left; abel
      · refine ⟨rfl, fun ⟨_, hk0⟩ ↦ hadd_ne (by omega) (by omega) hk0, ?_⟩
        rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
        change ¬ ¬ (i + Fin.ofNat (2 * n + 3) (n + 2) - i = 0 ∨
          i + Fin.ofNat (2 * n + 3) (n + 2) - i = Fin.ofNat (2 * n + 3) 2 ∨
          i + Fin.ofNat (2 * n + 3) (n + 2) - i = Fin.ofNat (2 * n + 3) (n + 2) ∨
          i + Fin.ofNat (2 * n + 3) (n + 2) - i = Fin.ofNat (2 * n + 3) (n + 3))
        rw [not_not]; right; right; left; abel
      · refine ⟨rfl, fun ⟨_, hk0⟩ ↦ hadd_ne (by omega) (by omega) hk0, ?_⟩
        rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
        change ¬ ¬ (i + Fin.ofNat (2 * n + 3) (n + 3) - i = 0 ∨
          i + Fin.ofNat (2 * n + 3) (n + 3) - i = Fin.ofNat (2 * n + 3) 2 ∨
          i + Fin.ofNat (2 * n + 3) (n + 3) - i = Fin.ofNat (2 * n + 3) (n + 2) ∨
          i + Fin.ofNat (2 * n + 3) (n + 3) - i = Fin.ofNat (2 * n + 3) (n + 3))
        rw [not_not]; right; right; right; abel
    · rintro ⟨rfl, hne, hna⟩
      rw [byzovPushkarevDigraph_adj_bot_iff hn h6] at hna
      change ¬ ¬ (k - i = 0 ∨ k - i = Fin.ofNat (2 * n + 3) 2 ∨
        k - i = Fin.ofNat (2 * n + 3) (n + 2) ∨ k - i = Fin.ofNat (2 * n + 3) (n + 3)) at hna
      rw [not_not] at hna
      rcases hna with h0 | h2 | hn2 | hn3
      · exact absurd ⟨rfl, sub_eq_zero.mp h0⟩ hne
      · exact Or.inl ⟨rfl, eq_add_of_sub_eq (by rw [← h2]; abel)⟩
      · exact Or.inr (Or.inl ⟨rfl, eq_add_of_sub_eq (by rw [← hn2]; abel)⟩)
      · exact Or.inr (Or.inr ⟨rfl, eq_add_of_sub_eq (by rw [← hn3]; abel)⟩)
  have hsymm_six : ∀ k : Fin (2 * n + 3), (ψ.symm (6, k)).1 = 6 := fun k ↦ by
    have hginj : Function.Injective (fun t ↦ (ψ (6, t)).2) := fun t₁ t₂ ht ↦
      congrArg Prod.snd (ψ.injective (Prod.ext ((hsix t₁).trans (hsix t₂).symm) ht))
    obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.mp hginj k
    have hψt : ψ (6, t) = (6, k) := Prod.ext (hsix t) ht
    have hpre := congrArg ψ.symm hψt
    rw [ψ.symm_apply_apply] at hpre
    rw [← hpre]
  have hψ_T : ∀ u ∈ T, ψ u ∈ T := fun u hu ↦ by
    obtain ⟨hu6, hune, huna⟩ := (hT_iff u).mp hu
    have hu_eq : u = (6, u.2) := Prod.ext hu6 rfl
    refine (hT_iff (ψ u)).mpr ⟨by rw [hu_eq, hsix],
      fun h ↦ hune (ψ.injective (h.trans hi.symm)),
      fun hadj ↦ huna (ψ.map_rel_iff.mp (by rwa [hi]))⟩
  have hψsymm_T : ∀ u ∈ T, ψ.symm u ∈ T := fun u hu ↦ by
    obtain ⟨hu6, hune, huna⟩ := (hT_iff u).mp hu
    have hu_eq : u = (6, u.2) := Prod.ext hu6 rfl
    refine (hT_iff (ψ.symm u)).mpr ⟨by rw [hu_eq, hsymm_six],
      fun h ↦ hune (by have h' := congrArg ψ h; rwa [ψ.apply_symm_apply, hi] at h'),
      fun hadj ↦ huna (by have h' := ψ.map_rel_iff.mpr hadj; rwa [ψ.apply_symm_apply, hi] at h')⟩
  have h2n3 : Fin.ofNat (2 * n + 3) (2 * n + 3) = 0 := Fin.ext (Nat.mod_self _)
  have hadj_cb : (byzovPushkarevDigraph n).Adj c b := by
    refine adj_six_six_of_ne hn (by omega : 2 * n + 2 < 2 * n + 3) ?_
      (by omega) (by omega) (by omega) (by omega)
    rw [show b.2 - c.2 = Fin.ofNat (2 * n + 3) (n + 2) - Fin.ofNat (2 * n + 3) (n + 3) by
        dsimp only [b, c]; abel,
      ← add_zero (Fin.ofNat (2 * n + 3) (n + 2)), ← h2n3, ← fin_ofNat_add,
      ofNat_sub_ofNat (by omega), show n + 2 + (2 * n + 3) - (n + 3) = 2 * n + 2 by omega]
  have hadj_bc : (byzovPushkarevDigraph n).Adj b c := by
    refine adj_six_six_of_ne hn (by omega : 1 < 2 * n + 3) ?_
      (by omega) (by omega) (by omega) (by omega)
    rw [show n + 3 = (n + 2) + 1 by omega, fin_ofNat_add_one]; abel
  have hno_in_a : ∀ u ∈ T, ¬ (byzovPushkarevDigraph n).Adj u a := fun u hu hadj ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (isProperDSRGWith_byzovPushkarevDigraph hn).isDSRGWith.isLoopless.not_adj_self a hadj
    · rw [byzovPushkarevDigraph_adj_bot_iff hn h6] at hadj; apply hadj; right; right; right
      rw [show a.2 - b.2 = Fin.ofNat (2 * n + 3) 2 - Fin.ofNat (2 * n + 3) (n + 2) by
          dsimp only [a, b]; abel,
        ← add_zero (Fin.ofNat (2 * n + 3) 2), ← h2n3, ← fin_ofNat_add,
        ofNat_sub_ofNat (by omega), show 2 + (2 * n + 3) - (n + 2) = n + 3 by omega]
    · rw [byzovPushkarevDigraph_adj_bot_iff hn h6] at hadj; apply hadj; right; right; left
      rw [show a.2 - c.2 = Fin.ofNat (2 * n + 3) 2 - Fin.ofNat (2 * n + 3) (n + 3) by
          dsimp only [a, c]; abel,
        ← add_zero (Fin.ofNat (2 * n + 3) 2), ← h2n3, ← fin_ofNat_add,
        ofNat_sub_ofNat (by omega), show 2 + (2 * n + 3) - (n + 3) = n + 2 by omega]
  have hψa_mem := hψ_T a (by simp [T])
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hψa_mem
  rcases hψa_mem with h_aa | h_ab | h_ac
  · exact h_aa
  · exfalso
    have hadj' : (byzovPushkarevDigraph n).Adj (ψ.symm c) a := by
      rw [← ψ.map_rel_iff, ψ.apply_symm_apply, h_ab]; exact hadj_cb
    exact hno_in_a _ (hψsymm_T c (by simp [T])) hadj'
  · exfalso
    have hadj' : (byzovPushkarevDigraph n).Adj (ψ.symm b) a := by
      rw [← ψ.map_rel_iff, ψ.apply_symm_apply, h_ac]; exact hadj_bc
    exact hno_in_a _ (hψsymm_T b (by simp [T])) hadj'

/-- Any automorphism stabilizing block `6` and fixing `(6, 0)` fixes all vertices in block `6`
pointwise (`n ≥ 2`). -/
theorem iso_fix_six {n : ℕ} (hn : 2 ≤ n)
    (ψ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n))
    (hsix : ∀ k : Fin (2 * n + 3), (ψ (6, k)).1 = 6) (h0 : ψ (6, 0) = (6, 0)) :
    ∀ i : Fin (2 * n + 3), ψ (6, i) = (6, i) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have hstep : ∀ k : ℕ, ψ (6, Fin.ofNat (2 * n + 3) (2 * k)) =
      (6, Fin.ofNat (2 * n + 3) (2 * k)) := by
    intro k
    induction k with
    | zero => simpa [show (Fin.ofNat (2 * n + 3) 0 : Fin (2 * n + 3)) = 0 from rfl] using h0
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, fin_ofNat_add]
      exact iso_fix_six_step hn ψ hsix ih
  intro i
  have hgen : i = Fin.ofNat (2 * n + 3) (2 * ((n + 2) * (i : ℕ))) := by
    ext; simp only [Fin.val_ofNat]
    have hmul : 2 * ((n + 2) * (i : ℕ)) = (2 * n + 3) * (i : ℕ) + (i : ℕ) := by ring
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [hgen]; exact hstep ((n + 2) * (i : ℕ))

/-- Any automorphism fixing block `6` pointwise also fixes blocks `7` and `8` pointwise
(`n ≥ 2`). -/
theorem iso_fix_seven_eight {n : ℕ} (hn : 2 ≤ n)
    (ψ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n))
    (hsix : ∀ i : Fin (2 * n + 3), ψ (6, i) = (6, i)) (j : Fin (2 * n + 3)) :
    ψ (7, j) = (7, j) ∧ ψ (8, j) = (8, j) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have hmem : ∀ u, u ∈ (byzovPushkarevDigraph n).outEquivClass (6, j) →
      ψ u ∈ (byzovPushkarevDigraph n).outEquivClass (6, j) := fun u hu ↦ by
    rw [← hsix j, ← ψ.image_outEquivClass (6, j)]; exact ⟨u, hu, rfl⟩
  have hout : (byzovPushkarevDigraph n).outEquivClass (6, j) = {(6, j), (7, j), (8, j)} :=
    outEquivClass_bot_eq hn (by decide : ¬ ((6 : Fin 9) : ℕ) < 6) j
  have h7mem : ψ (7, j) ∈ ({(6, j), (7, j), (8, j)} : Set _) :=
    hout ▸ hmem (7, j) (by rw [hout]; simp)
  have h8mem : ψ (8, j) ∈ ({(6, j), (7, j), (8, j)} : Set _) :=
    hout ▸ hmem (8, j) (by rw [hout]; simp)
  have h7_ne6 : ψ (7, j) ≠ (6, j) := fun h ↦
    absurd (congrArg Prod.fst (ψ.injective (h.trans (hsix j).symm))) (by decide : (7 : Fin 9) ≠ 6)
  have h8_ne6 : ψ (8, j) ≠ (6, j) := fun h ↦
    absurd (congrArg Prod.fst (ψ.injective (h.trans (hsix j).symm))) (by decide : (8 : Fin 9) ≠ 6)
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  have hadj7 : (byzovPushkarevDigraph n).Adj (6, j - Fin.ofNat (2 * n + 3) 2) (7, j) := by
    rw [byzovPushkarevDigraph_adj_bot_iff hn h6]
    change j - (j - Fin.ofNat (2 * n + 3) 2) = Fin.ofNat (2 * n + 3) 2
    abel_nf
  have hnad8 : ¬ (byzovPushkarevDigraph n).Adj (6, j - Fin.ofNat (2 * n + 3) 2) (8, j) := by
    rw [byzovPushkarevDigraph_adj_bot_iff hn h6,
      show j - (j - Fin.ofNat (2 * n + 3) 2) = Fin.ofNat (2 * n + 3) 2 by abel]
    exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 2 ≠ 1)
  have h7eq : ψ (7, j) = (7, j) := by
    rcases h7mem with h6' | h7 | h8
    · exact absurd h6' h7_ne6
    · exact h7
    · exfalso
      have hadj' : (byzovPushkarevDigraph n).Adj (6, j - Fin.ofNat (2 * n + 3) 2) (8, j) := by
        rw [← h8, ← hsix (j - Fin.ofNat (2 * n + 3) 2)]
        exact ψ.map_rel_iff.mpr hadj7
      exact hnad8 hadj'
  have h8eq : ψ (8, j) = (8, j) := by
    rcases h8mem with h6' | h7 | h8
    · exact absurd h6' h8_ne6
    · exfalso
      exact absurd (congrArg Prod.fst (ψ.injective (h7.trans h7eq.symm)))
        (by decide : (8 : Fin 9) ≠ 7)
    · exact h8
  exact ⟨h7eq, h8eq⟩

end OrbitRigidity

end Papers.arxiv_2603_07707
