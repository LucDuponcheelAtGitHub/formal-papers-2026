module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.AutomorphismsOrbit

/-!
# Automorphism Group of the Infinite DSRG Sequence (`2 ≤ n`)

This module completes the unconditional proof of the automorphism-group conjecture at the end of
Section 4 of Viktor A. Byzov and Igor A. Pushkarev, *On an infinite
sequence of strongly regular digraphs with parameters
$(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`, for every integer `n ≥ 2`:

$$\mathrm{Aut}(D_n) \cong C_2 \times (C_2^{2n+2} \rtimes C_{2n+3}),$$

where $D_n = \mathrm{byzovPushkarevDigraph}\ n$ is the $9(2n+3)$-vertex strongly regular
digraph constructed in `\eqref{eq:seq_matrix}`.

1. **Surjectivity of `byzovPushkarevSemiDirectToAutHom`**:
   - Proves that an automorphism fixing blocks `6`, `7`, `8` pointwise fixes blocks `0`, `1`, `2`,
     `5` pointwise and restricts to swaps inside the twin pairs `{(3, j), (4, j - 1)}`
     (`surjective_byzovPushkarevSemiDirectToAutHom`).
2. **Full automorphism group classification (Section 4 Conjecture for `n ≥ 2`)**:
   - `byzovPushkarevAutEquiv` and `isomorphism_automorphismGroup_byzovPushkarevDigraph` construct
     the explicit group isomorphism `(byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n) ≃*
     Multiplicative (ZMod 2) × ((Fin (2 * n + 2) → Multiplicative (ZMod 2))
     ⋊[byzovPushkarevCycleAction n] Multiplicative (ZMod (2 * n + 3)))`.
   - `card_automorphismGroup_byzovPushkarevDigraph` and the Table 1 specializations for
     `n = 2, 3, 4, 5` establish `|Aut(D_n)| = (2n + 3) · 2^(2n + 3)`.

## Main declarations

- `Papers.arxiv_2603_07707.surjective_byzovPushkarevSemiDirectToAutHom`
- `Papers.arxiv_2603_07707.byzovPushkarevAutEquiv`,
  `Papers.arxiv_2603_07707.isomorphism_automorphismGroup_byzovPushkarevDigraph`,
  `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph`
- `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph_two`,
  `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph_three`,
  `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph_four`,
  `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph_five`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`, lines 392–396 and
  `\label{tab:dsrg_search}`, lines 253–256):
  - Section 4 Conjecture (`lines 394–396`): `byzovPushkarevAutEquiv`,
    `isomorphism_automorphismGroup_byzovPushkarevDigraph`,
    `card_automorphismGroup_byzovPushkarevDigraph`.
  - Table 1 (`n = 2..5`) automorphism groups:
    `card_automorphismGroup_byzovPushkarevDigraph_two`,
    `card_automorphismGroup_byzovPushkarevDigraph_three`,
    `card_automorphismGroup_byzovPushkarevDigraph_four`,
    `card_automorphismGroup_byzovPushkarevDigraph_five`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators

namespace Papers.arxiv_2603_07707

/-! ### 1. Top-Block Invariance and Surjectivity (`n ≥ 2`) -/

section Surjectivity

private lemma fin_ofNat_add_one {m : ℕ} [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext; simp [Fin.val_add, Nat.add_mod_mod]

private lemma fin_ofNat_add {m : ℕ} [NeZero m] (a b : ℕ) :
    Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b := by
  ext; simp [Fin.val_add]

private lemma ofNat_ne_of_lt {m a b : ℕ} [NeZero m] (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    Fin.ofNat m a ≠ Fin.ofNat m b := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hne hv

private lemma iso_top_shift_invariant {n : ℕ} (hn : 2 ≤ n)
    (ψ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n))
    (hsix : ∀ i : Fin (2 * n + 3), ψ (6, i) = (6, i))
    (hsev : ∀ i : Fin (2 * n + 3), ψ (7, i) = (7, i) ∧ ψ (8, i) = (8, i))
    {br : Fin 9} (hbr : (br : ℕ) < 6) (i : Fin (2 * n + 3)) :
    ((ψ (br, i)).1 : ℕ) < 6 ∧
      (ψ (br, i)).2 + Fin.ofNat (2 * n + 3) ((ψ (br, i)).1 : ℕ) =
        i + Fin.ofNat (2 * n + 3) (br : ℕ) ∧
      ((br = 0 → (ψ (br, i)).1 = 0 ∧ (ψ (br, i)).2 = i) ∧
        (br = 1 → (ψ (br, i)).1 = 1 ∧ (ψ (br, i)).2 = i) ∧
        (br = 2 → (ψ (br, i)).1 = 2 ∧ (ψ (br, i)).2 = i) ∧
        (br = 5 → (ψ (br, i)).1 = 5 ∧ (ψ (br, i)).2 = i) ∧
        ((br = 3 ∨ br = 4) → (ψ (br, i)).1 = 3 ∨ (ψ (br, i)).1 = 4)) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  rcases hmk : ψ (br, i) with ⟨bc, j⟩
  dsimp only
  have hbc : (bc : ℕ) < 6 := by
    by_contra hge
    have hfix : ψ (bc, j) = (bc, j) := by
      have hbc678 : bc = 6 ∨ bc = 7 ∨ bc = 8 := by fin_cases bc <;> simp_all
      rcases hbc678 with rfl | rfl | rfl
      · exact hsix j
      · exact (hsev j).1
      · exact (hsev j).2
    have hfst := congrArg Prod.fst (ψ.injective (hmk.trans hfix.symm))
    dsimp only at hfst
    omega
  have hadj6 : ∀ k : Fin (2 * n + 3), (byzovPushkarevDigraph n).Adj (br, i) (6, k) ↔
      (byzovPushkarevDigraph n).Adj (bc, j) (6, k) := fun k ↦ by
    conv_rhs => rw [← hmk, ← hsix k]
    exact ψ.map_rel_iff.symm
  have h6_iff : ∀ (b : Fin 9), (b : ℕ) < 6 → ∀ x k : Fin (2 * n + 3),
      (byzovPushkarevDigraph n).Adj (b, x) (6, k) ↔
        k = x + Fin.ofNat (2 * n + 3) (b : ℕ) + 1 ∨
          k = x + Fin.ofNat (2 * n + 3) (b : ℕ) + Fin.ofNat (2 * n + 3) (n + 1) := by
    intro b hb x k
    rw [byzovPushkarevDigraph_adj_top_iff hn hb, fin_ofNat_add (b : ℕ) 1,
      show (b : ℕ) + n + 1 = (b : ℕ) + (n + 1) by omega, fin_ofNat_add (b : ℕ) (n + 1),
      show Fin.ofNat (2 * n + 3) 1 = 1 from rfl]
    constructor <;> rintro (h | h)
    · exact Or.inl (by rw [eq_add_of_sub_eq h]; abel)
    · exact Or.inr (by rw [eq_add_of_sub_eq h]; abel)
    · left; rw [h]; abel
    · right; rw [h]; abel
  have hshift : j + Fin.ofNat (2 * n + 3) (bc : ℕ) = i + Fin.ofNat (2 * n + 3) (br : ℕ) := by
    set x₁ := i + Fin.ofNat (2 * n + 3) (br : ℕ)
    set x₂ := j + Fin.ofNat (2 * n + 3) (bc : ℕ)
    have h1 := (hadj6 (x₁ + 1)).mp ((h6_iff br hbr i _).mpr (Or.inl rfl))
    have hn1 := (hadj6 (x₁ + Fin.ofNat (2 * n + 3) (n + 1))).mp
      ((h6_iff br hbr i _).mpr (Or.inr rfl))
    rw [h6_iff bc hbc j _] at h1 hn1
    rcases h1 with h1a | h1b
    · exact (add_right_cancel h1a).symm
    · rcases hn1 with hn1a | hn1b
      · exfalso
        have h1b' : x₁ + 1 = x₂ + Fin.ofNat (2 * n + 3) (n + 1) := h1b
        have hn1a' : x₁ + Fin.ofNat (2 * n + 3) (n + 1) = x₂ + 1 := hn1a
        have d1 : x₁ - x₂ = Fin.ofNat (2 * n + 3) (n + 1) - 1 := by
          apply eq_sub_of_add_eq
          calc x₁ - x₂ + 1 = x₁ + 1 - x₂ := by abel
            _ = x₂ + Fin.ofNat (2 * n + 3) (n + 1) - x₂ := by rw [h1b']
            _ = Fin.ofNat (2 * n + 3) (n + 1) := by abel
        have d2 : x₁ - x₂ = 1 - Fin.ofNat (2 * n + 3) (n + 1) := by
          apply eq_sub_of_add_eq
          calc x₁ - x₂ + Fin.ofNat (2 * n + 3) (n + 1) =
                (x₁ + Fin.ofNat (2 * n + 3) (n + 1)) - x₂ := by abel
            _ = (x₂ + 1) - x₂ := by rw [hn1a']
            _ = 1 := by abel
        have heq : Fin.ofNat (2 * n + 3) (2 * n + 2) = Fin.ofNat (2 * n + 3) 2 := by
          calc Fin.ofNat (2 * n + 3) (2 * n + 2)
              = Fin.ofNat (2 * n + 3) (n + 1) + Fin.ofNat (2 * n + 3) (n + 1) := by
                rw [← fin_ofNat_add, show (n + 1) + (n + 1) = 2 * n + 2 by omega]
            _ = (Fin.ofNat (2 * n + 3) (n + 1) - 1) + 1 + Fin.ofNat (2 * n + 3) (n + 1) := by abel
            _ = (1 - Fin.ofNat (2 * n + 3) (n + 1)) + 1 + Fin.ofNat (2 * n + 3) (n + 1) := by
                rw [d1.symm.trans d2]
            _ = Fin.ofNat (2 * n + 3) 2 := by abel
        exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 2 * n + 2 ≠ 2) heq
      · exact (add_right_cancel hn1b).symm
  have hin6 : ∀ k : Fin (2 * n + 3), (byzovPushkarevDigraph n).Adj (6, k) (br, i) ↔
      (byzovPushkarevDigraph n).Adj (6, k) (bc, j) := fun k ↦ by
    conv_rhs => rw [← hmk, ← hsix k]
    exact ψ.map_rel_iff.symm
  have hb_top_cases : ∀ {b : Fin 9}, (b : ℕ) < 6 →
      b = 0 ∨ b = 5 ∨ b ∈ ({1, 2, 3, 4} : Set (Fin 9)) := fun {b} hb ↦ by
    fin_cases b <;> simp_all
  have h14_sub : ∀ {b : Fin 9}, b ∈ ({1, 2, 3, 4} : Set (Fin 9)) →
      b ∈ ({1, 2, 3, 4, 7, 8} : Set (Fin 9)) := fun hb ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb ⊢
    rcases hb with h | h | h | h <;> simp [h]
  have h0_eq : br = 0 ↔ bc = 0 := by
    have hall_top : ∀ {b : Fin 9} (x : Fin (2 * n + 3)), (b : ℕ) < 6 →
        ((∀ k, (byzovPushkarevDigraph n).Adj (6, k) (b, x)) ↔ b = 0) := fun {b} x hb ↦ by
      rcases hb_top_cases hb with rfl | rfl | hb14
      · exact ⟨fun _ ↦ rfl, fun _ k ↦ (byzovPushkarevDigraph_adj_bot_iff hn h6 k x).mpr trivial⟩
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide : (5 : Fin 9) ≠ 0)⟩
        exfalso
        have hbad := h (x - Fin.ofNat (2 * n + 3) (n - 1))
        rw [byzovPushkarevDigraph_adj_bot_iff hn h6] at hbad
        exact hbad (Or.inl (sub_sub_cancel _ _))
      · refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp at hb14⟩
        exfalso
        have ha := (adj_bot_unique_in_iff hn (h14_sub hb14) x 0).mp (h 0)
        have hb' := (adj_bot_unique_in_iff hn (h14_sub hb14) x 1).mp (h 1)
        have h01 : Fin.ofNat (2 * n + 3) 0 = Fin.ofNat (2 * n + 3) 1 := ha.trans hb'.symm
        exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 0 ≠ 1) h01
    rw [← hall_top i hbr, ← hall_top j hbc]
    exact forall_congr' fun k ↦ hin6 k
  have h5_eq : br = 5 ↔ bc = 5 := by
    have hex2 : ∀ {b : Fin 9} (x : Fin (2 * n + 3)), (b : ℕ) < 6 →
        ((∃ k₁ k₂, k₁ ≠ k₂ ∧ (byzovPushkarevDigraph n).Adj (6, k₁) (b, x) ∧
            (byzovPushkarevDigraph n).Adj (6, k₂) (b, x)) ∧
            (∃ k, ¬ (byzovPushkarevDigraph n).Adj (6, k) (b, x)) ↔ b = 5) := fun {b} x hb ↦ by
      rcases hb_top_cases hb with rfl | rfl | hb14
      · exact ⟨fun ⟨_, k, hk⟩ ↦ absurd ((byzovPushkarevDigraph_adj_bot_iff hn h6 k x).mpr trivial)
            hk, fun h ↦ absurd h (by decide : (0 : Fin 9) ≠ 5)⟩
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨x, x + 1, fun h ↦ ?_,
          adj_six_five_self_and_succ hn x⟩, x - Fin.ofNat (2 * n + 3) (n - 1), ?_⟩⟩
        · have h01 : Fin.ofNat (2 * n + 3) 0 = Fin.ofNat (2 * n + 3) 1 :=
            add_left_cancel ((add_zero x).trans h)
          exact ofNat_ne_of_lt (by omega) (by omega) (by omega : 0 ≠ 1) h01
        · rw [byzovPushkarevDigraph_adj_bot_iff hn h6, sub_sub_cancel]; exact fun h ↦ h (Or.inl rfl)
      · refine ⟨fun ⟨⟨k₁, k₂, hne, h1, h2⟩, _⟩ ↦ ?_, fun h ↦ by subst h; simp at hb14⟩
        rw [adj_bot_unique_in_iff hn (h14_sub hb14)] at h1 h2
        exact absurd (h1.trans h2.symm) hne
    rw [← hex2 i hbr, ← hex2 j hbc]
    simp_rw [hin6]
  let off (b : Fin 9) : ℕ :=
    if b = 1 then 0 else if b = 2 then 1 else if b = 3 then n - 1 else if b = 4 then n - 2 else 1
  have hoff_cls : ∀ {b : Fin 9}, b ∈ ({1, 2, 3, 4} : Set (Fin 9)) →
      (b = 1 ∧ (b : ℕ) + off b = 1) ∨ (b = 2 ∧ (b : ℕ) + off b = 3) ∨
        ((b = 3 ∨ b = 4) ∧ (b : ℕ) + off b = n + 2) := fun {b} hb ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by simp [off]⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp [off]⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, by simp [off]; omega⟩)
    · exact Or.inr (Or.inr ⟨Or.inr rfl, by simp [off]; omega⟩)
  have hbc_of_br14 : br ∈ ({1, 2, 3, 4} : Set (Fin 9)) →
      bc ∈ ({1, 2, 3, 4} : Set (Fin 9)) ∧ (br : ℕ) + off br = (bc : ℕ) + off bc := by
    intro hbr14
    have hne0 : bc ≠ 0 := fun h ↦ by
      have := h0_eq.mpr h; subst this; simp at hbr14
    have hne5 : bc ≠ 5 := fun h ↦ by
      have := h5_eq.mpr h; subst this; simp at hbr14
    have hbc14 : bc ∈ ({1, 2, 3, 4} : Set (Fin 9)) := by
      rcases hb_top_cases hbc with h | h | h
      · exact absurd h hne0
      · exact absurd h hne5
      · exact h
    have hoff_match : ∀ {b : Fin 9}, b ∈ ({1, 2, 3, 4} : Set (Fin 9)) →
        off b = match (b : ℕ) with
          | 1 => 0 | 2 => 1 | 3 => n - 1 | 4 => n - 2 | 7 => 2 | _ => 1 := fun {b} hb ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [off]
    have h1 : i - Fin.ofNat (2 * n + 3) (off br) = j - Fin.ofNat (2 * n + 3) (off bc) := by
      have h' := (adj_bot_unique_in_iff hn (h14_sub hbc14) j
          (i - Fin.ofNat (2 * n + 3) (off br))).mp
        ((hin6 _).mp ((adj_bot_unique_in_iff hn (h14_sub hbr14) i _).mpr
          (congrArg (fun k ↦ i - Fin.ofNat (2 * n + 3) k) (hoff_match hbr14))))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbc14
      rcases hbc14 with rfl | rfl | rfl | rfl <;> simpa [off] using h'
    have heq : Fin.ofNat (2 * n + 3) ((br : ℕ) + off br) =
        Fin.ofNat (2 * n + 3) ((bc : ℕ) + off bc) := by
      have hsub : i + Fin.ofNat (2 * n + 3) (br : ℕ) - Fin.ofNat (2 * n + 3) ((bc : ℕ) + off bc) =
          i + Fin.ofNat (2 * n + 3) (br : ℕ) - Fin.ofNat (2 * n + 3) ((br : ℕ) + off br) := by
        calc i + Fin.ofNat (2 * n + 3) (br : ℕ) - Fin.ofNat (2 * n + 3) ((bc : ℕ) + off bc)
            = (j + Fin.ofNat (2 * n + 3) (bc : ℕ)) -
                (Fin.ofNat (2 * n + 3) (bc : ℕ) + Fin.ofNat (2 * n + 3) (off bc)) := by
              rw [hshift, fin_ofNat_add]
          _ = j - Fin.ofNat (2 * n + 3) (off bc) := by abel
          _ = i - Fin.ofNat (2 * n + 3) (off br) := h1.symm
          _ = i + Fin.ofNat (2 * n + 3) (br : ℕ) - Fin.ofNat (2 * n + 3) ((br : ℕ) + off br) := by
              rw [fin_ofNat_add]; abel
      exact sub_right_inj.mp hsub.symm
    have hlt : ∀ {b : Fin 9}, b ∈ ({1, 2, 3, 4} : Set (Fin 9)) → (b : ℕ) + off b < 2 * n + 3 := by
      intro b hb
      rcases hoff_cls hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hv := congrArg Fin.val heq
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (hlt hbr14),
      Nat.mod_eq_of_lt (hlt hbc14)] at hv
    exact ⟨hbc14, hv⟩
  refine ⟨hbc, hshift, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; have := h0_eq.mp rfl; subst this; exact ⟨rfl, by simpa using hshift⟩
  · rintro rfl
    obtain ⟨hbc14, hv⟩ := hbc_of_br14 (by simp)
    have h1v : (1 : ℕ) + off 1 = 1 := by simp [off]
    have hbc1 : bc = 1 := by
      rcases hoff_cls hbc14 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · omega
      · omega
    subst hbc1; exact ⟨rfl, by simpa using add_right_cancel hshift⟩
  · rintro rfl
    obtain ⟨hbc14, hv⟩ := hbc_of_br14 (by simp)
    have h2v : (2 : ℕ) + off 2 = 3 := by simp [off]
    have hbc2 : bc = 2 := by
      rcases hoff_cls hbc14 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · exact h
      · omega
    subst hbc2; exact ⟨rfl, by simpa using add_right_cancel hshift⟩
  · rintro rfl; have := h5_eq.mp rfl; subst this
    exact ⟨rfl, by simpa using add_right_cancel hshift⟩
  · rintro (rfl | rfl)
    · obtain ⟨hbc14, hv⟩ := hbc_of_br14 (by simp)
      have h3v : (3 : ℕ) + off 3 = n + 2 := by simp [off]; omega
      rcases hoff_cls hbc14 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h34, _⟩
      · omega
      · omega
      · exact h34
    · obtain ⟨hbc14, hv⟩ := hbc_of_br14 (by simp)
      have h4v : (4 : ℕ) + off 4 = n + 2 := by simp [off]; omega
      rcases hoff_cls hbc14 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h34, _⟩
      · omega
      · omega
      · exact h34

/-- For every `n ≥ 2`, `byzovPushkarevSemiDirectToAutHom hn` is surjective onto the automorphism
group of `byzovPushkarevDigraph n`. -/
theorem surjective_byzovPushkarevSemiDirectToAutHom {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (byzovPushkarevSemiDirectToAutHom hn) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  intro φ
  let s : Multiplicative (ZMod (2 * n + 3)) := byzovPushkarevOfCycleFin n (φ (6, 0)).2
  let ψ : (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n) :=
    (byzovPushkarevShiftIso n s)⁻¹ * φ
  have hsix : ∀ k : Fin (2 * n + 3), (ψ (6, k)).1 = 6 := fun k ↦ by
    change ((byzovPushkarevShiftIso n s).symm (φ (6, k))).1 = 6
    rw [byzovPushkarevShiftIso_symm_apply]
    exact iso_six_fst_eq_six hn φ k
  have hψ0 : ψ (6, 0) = (6, 0) := by
    change (byzovPushkarevShiftIso n s).symm (φ (6, 0)) = (6, 0)
    rw [byzovPushkarevShiftIso_symm_apply]
    exact Prod.ext (iso_six_fst_eq_six hn φ 0) (by simp [s])
  have hfix6 : ∀ i : Fin (2 * n + 3), ψ (6, i) = (6, i) := iso_fix_six hn ψ hsix hψ0
  have hfix78 : ∀ i : Fin (2 * n + 3), ψ (7, i) = (7, i) ∧ ψ (8, i) = (8, i) :=
    iso_fix_seven_eight hn ψ hfix6
  let f : Fin (2 * n + 3) → Multiplicative (ZMod 2) :=
    fun j ↦ if (ψ (3, j)).1 = 4 then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have h1ne : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hψ_34 : ∀ (b : Fin 9) (hb : b = 3 ∨ b = 4) (k : Fin (2 * n + 3)),
      (b = 3 → ψ (3, k) = (3, k) ∨ ψ (3, k) = (4, k - 1)) ∧
        (b = 4 → ψ (4, k) = (3, k + 1) ∨ ψ (4, k) = (4, k)) := by
    intro b hb k
    have hblt : (b : ℕ) < 6 := by rcases hb with rfl | rfl <;> decide
    have ht := iso_top_shift_invariant hn ψ hfix6 hfix78 hblt k
    constructor <;> rintro rfl
    · rcases ht.2.2.2.2.2.2 (Or.inl rfl) with h3 | h4
      · left
        have : (ψ (3, k)).2 + Fin.ofNat (2 * n + 3) 3 = k + Fin.ofNat (2 * n + 3) 3 := by
          simpa [h3] using ht.2.1
        exact Prod.ext h3 (add_right_cancel this)
      · right
        have : (ψ (3, k)).2 + Fin.ofNat (2 * n + 3) 4 = k + Fin.ofNat (2 * n + 3) 3 := by
          simpa [h4] using ht.2.1
        rw [show Fin.ofNat (2 * n + 3) 4 = Fin.ofNat (2 * n + 3) 3 + 1 from
          fin_ofNat_add_one 3] at this
        exact Prod.ext h4 (eq_sub_of_add_eq (add_right_cancel (by rw [← this]; abel)))
    · rcases ht.2.2.2.2.2.2 (Or.inr rfl) with h3 | h4
      · left
        have : (ψ (4, k)).2 + Fin.ofNat (2 * n + 3) 3 = k + Fin.ofNat (2 * n + 3) 4 := by
          simpa [h3] using ht.2.1
        rw [show Fin.ofNat (2 * n + 3) 4 = Fin.ofNat (2 * n + 3) 3 + 1 from
          fin_ofNat_add_one 3] at this
        exact Prod.ext h3 (add_right_cancel (by rw [this]; dsimp only; ac_rfl))
      · right
        have : (ψ (4, k)).2 + Fin.ofNat (2 * n + 3) 4 = k + Fin.ofNat (2 * n + 3) 4 := by
          simpa [h4] using ht.2.1
        exact Prod.ext h4 (add_right_cancel this)
  have hψ_eq : ψ = byzovPushkarevFlipIso hn f := by
    apply RelIso.ext
    rintro ⟨b, i⟩
    rcases eq_or_ne b 3 with rfl | hb3
    · rw [byzovPushkarevFlipIso_apply_three]
      rcases (hψ_34 3 (Or.inl rfl) i).1 rfl with h3 | h4
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [f, h3] : f i = 1) h, h3]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [f, h4, h1ne] : f i ≠ 1), h4]
    · rcases eq_or_ne b 4 with rfl | hb4
      · rw [byzovPushkarevFlipIso_apply_four]
        rcases (hψ_34 3 (Or.inl rfl) (i + 1)).1 rfl with h3a | h3b <;>
          rcases (hψ_34 4 (Or.inr rfl) i).2 rfl with h4a | h4b
        · exact absurd (congrArg Prod.fst (ψ.injective (h3a.trans h4a.symm)))
            (by decide : (3 : Fin 9) ≠ 4)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [f, h3a] : f (i + 1) = 1) h, h4b]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [f, h3b, h1ne] : f (i + 1) ≠ 1),
            h4a]
        · exact absurd (congrArg Prod.fst (ψ.injective
            (h3b.trans ((congrArg (Prod.mk (4 : Fin 9)) (add_sub_cancel_right i 1)).trans
              h4b.symm))))
            (by decide : (3 : Fin 9) ≠ 4)
      · rw [byzovPushkarevFlipIso_apply_of_ne hn f hb3 hb4]
        fin_cases b
        · exact Prod.ext ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (0 : ℕ) < 6) i
            ).2.2.1 rfl).1 ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (0 : ℕ) < 6) i
            ).2.2.1 rfl).2
        · exact Prod.ext ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (1 : ℕ) < 6) i
            ).2.2.2.1 rfl).1 ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (1 : ℕ) < 6) i
            ).2.2.2.1 rfl).2
        · exact Prod.ext ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (2 : ℕ) < 6) i
            ).2.2.2.2.1 rfl).1 ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (2 : ℕ) < 6)
            i).2.2.2.2.1 rfl).2
        · exact absurd rfl hb3
        · exact absurd rfl hb4
        · exact Prod.ext ((iso_top_shift_invariant hn ψ hfix6 hfix78 (by decide : (5 : ℕ) < 6) i
            ).2.2.2.2.2.1 rfl).1 ((iso_top_shift_invariant hn ψ hfix6 hfix78
            (by decide : (5 : ℕ) < 6) i).2.2.2.2.2.1 rfl).2
        · exact hfix6 i
        · exact (hfix78 i).1
        · exact (hfix78 i).2
  obtain ⟨g, hg⟩ := exists_byzovPushkarevSemiDirectToAutHom_eq_shift_mul_flip hn s f
  refine ⟨g, hg.trans ?_⟩
  calc byzovPushkarevShiftIso n s * byzovPushkarevFlipIso hn f
      = byzovPushkarevShiftIso n s * ψ := by rw [hψ_eq]
    _ = byzovPushkarevShiftIso n s * ((byzovPushkarevShiftIso n s)⁻¹ * φ) := rfl
    _ = φ := by group

end Surjectivity

/-! ### 2. Main Automorphism Theorem (Section 4 Conjecture for `2 ≤ n`) and Table 1 Orders -/

section MainAutomorphismTheorem

/-- Explicit group isomorphism classifying the full automorphism group of
`byzovPushkarevDigraph n` for every `n ≥ 2`:
`Aut(D_n) ≃* C_2 × (C_2^{2n+2} ⋊[byzovPushkarevCycleAction n] C_{2n+3})`. -/
noncomputable def byzovPushkarevAutEquiv {n : ℕ} (hn : 2 ≤ n) :
    ((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) ≃*
      Multiplicative (ZMod 2) ×
        ((Fin (2 * n + 2) → Multiplicative (ZMod 2)) ⋊[byzovPushkarevCycleAction n]
          Multiplicative (ZMod (2 * n + 3))) :=
  (MulEquiv.ofBijective (byzovPushkarevSemiDirectToAutHom hn)
    ⟨injective_byzovPushkarevSemiDirectToAutHom hn,
      surjective_byzovPushkarevSemiDirectToAutHom hn⟩).symm.trans
    (byzovPushkarevSemiDirectSplitEquiv n)

/-- Unconditional resolution of the Section 4 Conjecture (`lines 394–396`) for all `n ≥ 2`:
the automorphism group of `byzovPushkarevDigraph n` is isomorphic to
`C_2 × (C_2^{2n+2} ⋊ C_{2n+3})`, with cyclic factors `IsCyclic (Multiplicative (ZMod 2))` and
`IsCyclic (Multiplicative (ZMod (2 * n + 3)))` and faithful semidirect action
`byzovPushkarevCycleAction n`. -/
theorem isomorphism_automorphismGroup_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) ≃*
      Multiplicative (ZMod 2) ×
        ((Fin (2 * n + 2) → Multiplicative (ZMod 2)) ⋊[byzovPushkarevCycleAction n]
          Multiplicative (ZMod (2 * n + 3)))) :=
  ⟨byzovPushkarevAutEquiv hn⟩

/-- Cardinality of the automorphism group of `byzovPushkarevDigraph n` for `n ≥ 2`:
`|Aut(D_n)| = (2n + 3) * 2 ^ (2n + 3)`. -/
theorem card_automorphismGroup_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card ((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) =
      (2 * n + 3) * 2 ^ (2 * n + 3) := by
  rw [Nat.card_congr (byzovPushkarevAutEquiv hn).toEquiv, Nat.card_prod,
    SemidirectProduct.card, Nat.card_fun,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2),
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (2 * n + 3)) ≃ ZMod (2 * n + 3)),
    Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

/-- Concrete Table 1 (`n = 2`) automorphism group cardinality `|C_2 × (C_2^6 ⋊ C_7)| = 896`. -/
theorem card_automorphismGroup_byzovPushkarevDigraph_two :
    Nat.card ((byzovPushkarevDigraph 2).Iso (byzovPushkarevDigraph 2)) = 896 := by
  simpa using card_automorphismGroup_byzovPushkarevDigraph (n := 2) (by decide)

/-- Concrete Table 1 (`n = 3`) automorphism group cardinality `|C_2 × (C_2^8 ⋊ C_9)| = 4608`. -/
theorem card_automorphismGroup_byzovPushkarevDigraph_three :
    Nat.card ((byzovPushkarevDigraph 3).Iso (byzovPushkarevDigraph 3)) = 4608 := by
  simpa using card_automorphismGroup_byzovPushkarevDigraph (n := 3) (by decide)

/-- Concrete Table 1 (`n = 4`) automorphism group cardinality
`|C_2 × (C_2^{10} ⋊ C_{11})| = 22528`. -/
theorem card_automorphismGroup_byzovPushkarevDigraph_four :
    Nat.card ((byzovPushkarevDigraph 4).Iso (byzovPushkarevDigraph 4)) = 22528 := by
  simpa using card_automorphismGroup_byzovPushkarevDigraph (n := 4) (by decide)

/-- Concrete Table 1 (`n = 5`) automorphism group cardinality
`|C_2 × (C_2^{12} ⋊ C_{13})| = 106496`. -/
theorem card_automorphismGroup_byzovPushkarevDigraph_five :
    Nat.card ((byzovPushkarevDigraph 5).Iso (byzovPushkarevDigraph 5)) = 106496 := by
  simpa using card_automorphismGroup_byzovPushkarevDigraph (n := 5) (by decide)

end MainAutomorphismTheorem

end Papers.arxiv_2603_07707
