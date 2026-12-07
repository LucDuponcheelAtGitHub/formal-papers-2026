module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Nurowski, "What if we decompose a
   simple tone? The Chinese remainder theorem and structured Levi graphs in music",
   arXiv:2605.25649v1, https://arxiv.org/abs/2605.25649v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25649.HarmonicSystem

import Mathlib.Tactic.LinearCombination

/-!
# 10-TET Decaphonic Harmonies, Note-Induced Isomorphisms, and *Decaphonic Miniature*

This module formalizes the 10-TET results from Sections 3.4 and 4.2 (`\label{sec:isomorphisms}`,
`\label{sec:musicians_guide}`) of Paweł Nurowski's *"What if we decompose a simple tone? The
Chinese remainder theorem and structured Levi graphs in music"* (`arXiv:2605.25649`):

- The four systems `sys65`, `sys85`, `sys25`, `sys45` in `ZMod 10`, all valid and
  non-degenerate.
- **Erratum #1 witness (`tenTET_leviGraph_four_regular`, `tenTET_tonnetzGraph_three_regular`):**
  Under Definition 1 & 3 (`|M_r ∩ m_j| = 2`), because `2 * 5 = 0` in `ZMod 10`, each chord
  shares two pitch classes with **four** opposite chords (`m_r`, `m_{r+t}`, `m_{r-s}`, and
  `m_{r+q}`), making `S.leviGraph` strictly `4`-regular (`40` edges, rather than `3`-regular).
  By contrast, the Section 1 / Section 4.2 Tonnetz relation `S.tonnetzGraph` (`M_r ↔ m_r, m_{r+t},
  m_{r-s}`) is `3`-regular (`30` edges) and matches all tables and diagrams in Section 4.2.
- **Theorem 3 (Linear Orientation-Preserving Maps):** For each unit `a ∈ {1, 3, 7, 9}` in
  `(ZMod 10)ˣ`, the pure linear bijection `f(x) = a * x` induces an orientation-preserving
  isomorphism from `sys65` to `(6,5)`, `(8,5)`, `(2,5)`, and `(4,5)` respectively (for both
  `leviGraph` and `tonnetzGraph`), sending `M_k ↦ M_{ak}` and `m_k ↦ m_{ak}`.
- **Erratum #3 witnesses (`theorem3_polarityReversing_counterexample`,
  `theorem3_self_polarityReversing_counterexample`):** Under Definition 4 (chords as unordered
  3-element subsets of `ZMod 10`), `f(x) = x` maps `M_k^(6,5) = {k, k+6, k+1}` to
  `m_{k+1}^(4,5) = {k+1, k+6, k}` and `m_k^(6,5)` to `M_{k+1}^(4,5)` (polarity-reversing),
  and `f(x) = 9x + 1` is a polarity-reversing self-isomorphism of `sys65`.
- Section 4.2 chord and Tonnetz progression tables, Figure 7--10 perimeter cycles, and the
  16-chord *Decaphonic Miniature* closed cycle (eq. (8), Figure 11) verified across all four
  systems `a ∈ {1, 3, 7, 9}`.

## Main declarations

- `Papers.«arxiv-2605.25649».sys65`, `sys85`, `sys25`, `sys45`, `quartet10`.
- `Papers.«arxiv-2605.25649».tenTET_leviGraph_four_regular`,
  `Papers.«arxiv-2605.25649».tenTET_tonnetzGraph_three_regular`: Erratum #1 verification.
- `Papers.«arxiv-2605.25649».theorem3_linear_preserving`: Theorem 3 positive result.
- `Papers.«arxiv-2605.25649».theorem3_polarityReversing_counterexample`,
  `Papers.«arxiv-2605.25649».theorem3_self_polarityReversing_counterexample`: Erratum #3.
- `Papers.«arxiv-2605.25649».quartet10_tonnetz_tables`,
  `Papers.«arxiv-2605.25649».quartet10_hamiltonian_cycles`,
  `Papers.«arxiv-2605.25649».decaphonicMiniature_cycle`: Section 4.2 & *Decaphonic Miniature*.

## Source correspondence

- `\label{sec:isomorphisms}` (Theorem 3, Conclusion 2) and `\label{sec:musicians_guide}`
  (Section 4.2, Conclusion 5, Figures 7--11, eq. (8)).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2605_25649

section Quartet10Defs

/-- Fundamental CRT anchor `(6, 5)` system in `ZMod 10`. -/
def sys65 : HarmonicSystem 10 := ⟨6, 5⟩

/-- First expansion `(8, 5)` system in `ZMod 10`. -/
def sys85 : HarmonicSystem 10 := ⟨8, 5⟩

/-- Second expansion `(2, 5)` system in `ZMod 10`. -/
def sys25 : HarmonicSystem 10 := ⟨2, 5⟩

/-- Mirror `(4, 5)` system in `ZMod 10`. -/
def sys45 : HarmonicSystem 10 := ⟨4, 5⟩

/-- The distinguished 10-TET quartet `{(6,5), (8,5), (2,5), (4,5)}`. -/
def quartet10 : List (HarmonicSystem 10) := [sys65, sys85, sys25, sys45]

/-- All four systems in `quartet10` are valid and non-degenerate. -/
theorem quartet10_valid_nondegenerate :
    ∀ S ∈ quartet10, S.IsValid ∧ S.IsNondegenerate := by
  decide

/-- **Erratum #1 (4-regularity of `leviGraph` on `quartet10`):** For every `S ∈ quartet10`, the
2-element intersection graph `S.leviGraph` (`|M_r ∩ m_j| = 2`) is strictly `4`-regular (since
`m_{r+q}` also shares two notes `{r+t, r+q}` or `{r, r+q}` with `M_r` when `2 * 5 = 0`),
specifically `M_r` is adjacent to `m_r, m_{r+t}, m_{r+5}, m_{r+q}`, so `leviGraph ≠ tonnetzGraph`
and `S.leviGraph` is not `3`-regular. -/
theorem tenTET_leviGraph_four_regular :
    ∀ S ∈ quartet10,
      S.leviGraph.IsRegularOfDegree 4 ∧ ¬ S.leviGraph.IsRegularOfDegree 3 ∧
        S.leviGraph ≠ S.tonnetzGraph := by
  intro S hS
  simp only [quartet10, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · refine ⟨by intro u; revert u; decide, ?_, ?_⟩
    · intro h3
      have h4 : sys65.leviGraph.degree (Sum.inl 0) = 4 := by decide
      have : (4 : ℕ) = 3 := h4.symm.trans (h3 (Sum.inl 0))
      contradiction
    · intro heq
      have hbad : sys65.leviGraph.Adj (Sum.inl 0) (Sum.inr 1) := by decide
      rw [heq] at hbad
      exact (by decide : ¬ sys65.tonnetzGraph.Adj (Sum.inl 0) (Sum.inr 1)) hbad
  · refine ⟨by intro u; revert u; decide, ?_, ?_⟩
    · intro h3
      have h4 : sys85.leviGraph.degree (Sum.inl 0) = 4 := by decide
      have : (4 : ℕ) = 3 := h4.symm.trans (h3 (Sum.inl 0))
      contradiction
    · intro heq
      have hbad : sys85.leviGraph.Adj (Sum.inl 0) (Sum.inr 3) := by decide
      rw [heq] at hbad
      exact (by decide : ¬ sys85.tonnetzGraph.Adj (Sum.inl 0) (Sum.inr 3)) hbad
  · refine ⟨by intro u; revert u; decide, ?_, ?_⟩
    · intro h3
      have h4 : sys25.leviGraph.degree (Sum.inl 0) = 4 := by decide
      have : (4 : ℕ) = 3 := h4.symm.trans (h3 (Sum.inl 0))
      contradiction
    · intro heq
      have hbad : sys25.leviGraph.Adj (Sum.inl 0) (Sum.inr 7) := by decide
      rw [heq] at hbad
      exact (by decide : ¬ sys25.tonnetzGraph.Adj (Sum.inl 0) (Sum.inr 7)) hbad
  · refine ⟨by intro u; revert u; decide, ?_, ?_⟩
    · intro h3
      have h4 : sys45.leviGraph.degree (Sum.inl 0) = 4 := by decide
      have : (4 : ℕ) = 3 := h4.symm.trans (h3 (Sum.inl 0))
      contradiction
    · intro heq
      have hbad : sys45.leviGraph.Adj (Sum.inl 0) (Sum.inr 9) := by decide
      rw [heq] at hbad
      exact (by decide : ¬ sys45.tonnetzGraph.Adj (Sum.inl 0) (Sum.inr 9)) hbad

/-- The Section 1 / Section 4.2 Tonnetz graph `S.tonnetzGraph` is `3`-regular on all four
systems in `quartet10`. -/
theorem tenTET_tonnetzGraph_three_regular :
    ∀ S ∈ quartet10, S.tonnetzGraph.IsRegularOfDegree 3 := by
  intro S hS
  simp only [quartet10, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl <;> intro u <;> revert u <;> decide

end Quartet10Defs

section Theorem3LinearMaps

/-- Unit `3` in `(ZMod 10)ˣ`. -/
def unit3_10 : (ZMod 10)ˣ := ⟨3, 7, by decide, by decide⟩

/-- Unit `7` in `(ZMod 10)ˣ`. -/
def unit7_10 : (ZMod 10)ˣ := ⟨7, 3, by decide, by decide⟩

/-- Unit `9` in `(ZMod 10)ˣ`. -/
def unit9_10 : (ZMod 10)ˣ := ⟨9, 9, by decide, by decide⟩

/-- Linear multiplication permutation `x ↦ u * x` on `ZMod 10`. -/
def mulPerm10 (u : (ZMod 10)ˣ) : Equiv.Perm (ZMod 10) where
  toFun := fun x ↦ (u : ZMod 10) * x
  invFun := fun y ↦ ((u⁻¹ : (ZMod 10)ˣ) : ZMod 10) * y
  left_inv x := by
    change ((u⁻¹ : (ZMod 10)ˣ) : ZMod 10) * ((u : ZMod 10) * x) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv y := by
    change (u : ZMod 10) * (((u⁻¹ : (ZMod 10)ˣ) : ZMod 10) * y) = y
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private def tonnetzIsoFromLinear (S : HarmonicSystem 10) (u : (ZMod 10)ˣ)
    (ht : (u : ZMod 10) * sys65.t = S.t) (hs : (u : ZMod 10) * sys65.s = S.s) :
    sys65.tonnetzGraph ≃g S.tonnetzGraph where
  toEquiv := presPerm (mulPerm10 u) (mulPerm10 u)
  map_rel_iff' {x y} := by
    have hinj : Function.Injective (fun z : ZMod 10 ↦ (u : ZMod 10) * z) := by
      intro a b hab
      have h := congrArg (((u⁻¹ : (ZMod 10)ˣ) : ZMod 10) * ·) hab
      simpa [← mul_assoc] using h
    cases x with
    | inl r =>
      cases y with
      | inl r₂ => simp
      | inr j =>
        change ((u : ZMod 10) * j = (u : ZMod 10) * r ∨
            (u : ZMod 10) * j = (u : ZMod 10) * r + S.t ∨
            (u : ZMod 10) * j = (u : ZMod 10) * r - S.s) ↔
          (j = r ∨ j = r + sys65.t ∨ j = r - sys65.s)
        rw [← ht, ← hs, ← mul_add, ← mul_sub]
        simp only [hinj.eq_iff]
    | inr j =>
      cases y with
      | inl r =>
        change ((u : ZMod 10) * j = (u : ZMod 10) * r ∨
            (u : ZMod 10) * j = (u : ZMod 10) * r + S.t ∨
            (u : ZMod 10) * j = (u : ZMod 10) * r - S.s) ↔
          (j = r ∨ j = r + sys65.t ∨ j = r - sys65.s)
        rw [← ht, ← hs, ← mul_add, ← mul_sub]
        simp only [hinj.eq_iff]
      | inr j₂ => simp

private lemma chord_eq_of_linear10 (S : HarmonicSystem 10) (u : (ZMod 10)ˣ)
    (ht : (u : ZMod 10) * sys65.t = S.t) (hs : (u : ZMod 10) * sys65.s = S.s) :
    IsChordMapInduced sys65 S ⟨u, 0⟩ (presPerm (mulPerm10 u) (mulPerm10 u)) := by
  have hq : (u : ZMod 10) * sys65.q = S.q := by
    simp only [HarmonicSystem.q_def, mul_add, ht, hs]
  intro v
  cases v with
  | inl r =>
    change Finset.image (fun x ↦ (u : ZMod 10) * x + 0) {r, r + sys65.t, r + sys65.q} =
      {(u : ZMod 10) * r, (u : ZMod 10) * r + S.t, (u : ZMod 10) * r + S.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add, ht, hq]
  | inr j =>
    change Finset.image (fun x ↦ (u : ZMod 10) * x + 0) {j, j + sys65.s, j + sys65.q} =
      {(u : ZMod 10) * j, (u : ZMod 10) * j + S.s, (u : ZMod 10) * j + S.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add, hs, hq]

/-- **Theorem 3 (Linear Note-Induced Isomorphisms in 10-TET):** The units in `(ZMod 10)ˣ` are
`{1, 3, 7, 9}`, and for each `a ∈ {1, 3, 7, 9}` the pure linear map `f(x) = ax` induces a
chord-preserving, side-preserving bijection from `sys65` to `sys65`, `sys85`, `sys25`, and
`sys45`, giving isomorphisms on both `tonnetzGraph` and `leviGraph`. -/
theorem theorem3_linear_preserving :
    (∀ u : (ZMod 10)ˣ, u = 1 ∨ u = unit3_10 ∨ u = unit7_10 ∨ u = unit9_10) ∧
    (IsChordMapInduced sys65 sys65 ⟨1, 0⟩ (presPerm (mulPerm10 1) (mulPerm10 1)) ∧
      IsSidePreserving (presPerm (mulPerm10 1) (mulPerm10 1))) ∧
    (IsChordMapInduced sys65 sys85 ⟨unit3_10, 0⟩
      (presPerm (mulPerm10 unit3_10) (mulPerm10 unit3_10)) ∧
      IsSidePreserving (presPerm (mulPerm10 unit3_10) (mulPerm10 unit3_10))) ∧
    (IsChordMapInduced sys65 sys25 ⟨unit7_10, 0⟩
      (presPerm (mulPerm10 unit7_10) (mulPerm10 unit7_10)) ∧
      IsSidePreserving (presPerm (mulPerm10 unit7_10) (mulPerm10 unit7_10))) ∧
    (IsChordMapInduced sys65 sys45 ⟨unit9_10, 0⟩
      (presPerm (mulPerm10 unit9_10) (mulPerm10 unit9_10)) ∧
      IsSidePreserving (presPerm (mulPerm10 unit9_10) (mulPerm10 unit9_10))) ∧
    Nonempty (sys65.tonnetzGraph ≃g sys85.tonnetzGraph) ∧
    Nonempty (sys65.tonnetzGraph ≃g sys25.tonnetzGraph) ∧
    Nonempty (sys65.tonnetzGraph ≃g sys45.tonnetzGraph) ∧
    Nonempty (sys65.leviGraph ≃g sys85.leviGraph) ∧
    Nonempty (sys65.leviGraph ≃g sys25.leviGraph) ∧
    Nonempty (sys65.leviGraph ≃g sys45.leviGraph) := by
  have hu : ∀ u : (ZMod 10)ˣ, u = 1 ∨ u = unit3_10 ∨ u = unit7_10 ∨ u = unit9_10 := by
    intro u
    have hv : u.val = 1 ∨ u.val = 3 ∨ u.val = 7 ∨ u.val = 9 := by
      have : ∀ x y : ZMod 10, x * y = 1 → x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9 := by decide
      exact this u.val u.inv u.val_inv
    rcases hv with h | h | h | h
    · left; exact Units.ext h
    · right; left; exact Units.ext h
    · right; right; left; exact Units.ext h
    · right; right; right; exact Units.ext h
  have hc1 := chord_eq_of_linear10 sys65 1 (by decide) (by decide)
  have hc3 := chord_eq_of_linear10 sys85 unit3_10 (by decide) (by decide)
  have hc7 := chord_eq_of_linear10 sys25 unit7_10 (by decide) (by decide)
  have hc9 := chord_eq_of_linear10 sys45 unit9_10 (by decide) (by decide)
  have hs3 : IsSidePreserving (presPerm (mulPerm10 unit3_10) (mulPerm10 unit3_10)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs7 : IsSidePreserving (presPerm (mulPerm10 unit7_10) (mulPerm10 unit7_10)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs9 : IsSidePreserving (presPerm (mulPerm10 unit9_10) (mulPerm10 unit9_10)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨hu, ⟨hc1, fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨hc3, hs3⟩, ⟨hc7, hs7⟩, ⟨hc9, hs9⟩,
    ⟨tonnetzIsoFromLinear sys85 unit3_10 (by decide) (by decide)⟩,
    ⟨tonnetzIsoFromLinear sys25 unit7_10 (by decide) (by decide)⟩,
    ⟨tonnetzIsoFromLinear sys45 unit9_10 (by decide) (by decide)⟩,
    ⟨leviGraphIsoOfChordMap hc3 (Or.inl hs3)⟩,
    ⟨leviGraphIsoOfChordMap hc7 (Or.inl hs7)⟩,
    ⟨leviGraphIsoOfChordMap hc9 (Or.inl hs9)⟩⟩

private lemma triad_eq_of_elems {α : Type*} [DecidableEq α] {a b c x y z : α}
    (h1 : a = x ∨ a = y ∨ a = z) (h2 : b = x ∨ b = y ∨ b = z) (h3 : c = x ∨ c = y ∨ c = z)
    (k1 : x = a ∨ x = b ∨ x = c) (k2 : y = a ∨ y = b ∨ y = c) (k3 : z = a ∨ z = b ∨ z = c) :
    ({a, b, c} : Finset α) = {x, y, z} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> assumption
  · rintro (rfl | rfl | rfl) <;> assumption

/-- **Erratum #3 (Polarity-reversing isomorphism between `sys65` and `sys45`):** Under
Definition 4 (chords as unordered 3-element subsets of `ZMod 10`), the identity map `f(x) = x`
maps `M_k^(6,5) = {k, k+6, k+1}` to `m_{k+1}^(4,5) = {k+1, k+6, k}` and `m_k^(6,5)` to
`M_{k+1}^(4,5)`, yielding a strictly orientation-reversing note-induced isomorphism
(`AreAffineReversingEquivalent sys65 sys45`). Similarly, `3x` and `7x` yield reversing
equivalences to `sys25` and `sys85` respectively. -/
theorem theorem3_polarityReversing_counterexample :
    AreAffineReversingEquivalent sys65 sys45 ∧
    AreAffineReversingEquivalent sys65 sys25 ∧
    AreAffineReversingEquivalent sys65 sys85 := by
  have h10 : (10 : ZMod 10) = 0 := by decide
  have h18_8 : (18 : ZMod 10) = 8 := by decide
  have h15_5 : (15 : ZMod 10) = 5 := by decide
  have h42_2 : (42 : ZMod 10) = 2 := by decide
  have h35_5 : (35 : ZMod 10) = 5 := by decide
  have h54_4 : (54 : ZMod 10) = 4 := by decide
  have h45_5 : (45 : ZMod 10) = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · let σ : Equiv.Perm (ZMod 10) := Equiv.addRight (1 : ZMod 10)
    let φ := revPerm σ σ
    have hc : IsChordMapInduced sys65 sys45 (NoteAffineMap.id 10) φ := by
      intro v; cases v with
      | inl r =>
        change ({r, r + sys65.t, r + sys65.q} : Finset (ZMod 10)).image (NoteAffineMap.id 10) =
          {r + 1, (r + 1) + sys45.s, (r + 1) + sys45.q}
        simp only [NoteAffineMap.id_apply, Finset.image_id']
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by change r = r + 1 + 9; linear_combination -h10)))
          (Or.inr (Or.inl (by change r + 6 = r + 1 + 5; ring)))
          (Or.inl (by change r + 1 = r + 1; rfl))
          (Or.inr (Or.inr (by change r + 1 = r + 1; rfl)))
          (Or.inr (Or.inl (by change r + 1 + 5 = r + 6; ring)))
          (Or.inl (by change r + 1 + 9 = r; linear_combination h10))
      | inr j =>
        change ({j, j + sys65.s, j + sys65.q} : Finset (ZMod 10)).image (NoteAffineMap.id 10) =
          {j + 1, (j + 1) + sys45.t, (j + 1) + sys45.q}
        simp only [NoteAffineMap.id_apply, Finset.image_id']
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by change j = j + 1 + 9; linear_combination -h10)))
          (Or.inr (Or.inl (by change j + 5 = j + 1 + 4; ring)))
          (Or.inl (by change j + 1 = j + 1; rfl))
          (Or.inr (Or.inr (by change j + 1 = j + 1; rfl)))
          (Or.inr (Or.inl (by change j + 1 + 4 = j + 5; ring)))
          (Or.inl (by change j + 1 + 9 = j; linear_combination h10))
    exact ⟨NoteAffineMap.id 10, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · let f : NoteAffineMap 10 := ⟨unit3_10, 0⟩
    let σ : Equiv.Perm (ZMod 10) := (NoteAffineMap.mk unit3_10 3).toPerm
    let φ := revPerm σ σ
    have hc : IsChordMapInduced sys65 sys25 f φ := by
      intro v; cases v with
      | inl r =>
        change ({r, r + sys65.t, r + sys65.q} : Finset (ZMod 10)).image f =
          {3 * r + 3, (3 * r + 3) + sys25.s, (3 * r + 3) + sys25.q}
        simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
        have hu : (unit3_10 : ZMod 10) = 3 := rfl
        change ({(unit3_10 : ZMod 10) * r, (unit3_10 : ZMod 10) * (r + 6),
          (unit3_10 : ZMod 10) * (r + 1)} : Finset (ZMod 10)) =
          {3 * r + 3, (3 * r + 3) + 5, (3 * r + 3) + 7}
        rw [hu]
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by linear_combination -h10)))
          (Or.inr (Or.inl (by linear_combination h18_8)))
          (Or.inl (by ring))
          (Or.inr (Or.inr (by ring)))
          (Or.inr (Or.inl (by linear_combination -h18_8)))
          (Or.inl (by linear_combination h10))
      | inr j =>
        change ({j, j + sys65.s, j + sys65.q} : Finset (ZMod 10)).image f =
          {3 * j + 3, (3 * j + 3) + sys25.t, (3 * j + 3) + sys25.q}
        simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
        have hu : (unit3_10 : ZMod 10) = 3 := rfl
        change ({(unit3_10 : ZMod 10) * j, (unit3_10 : ZMod 10) * (j + 5),
          (unit3_10 : ZMod 10) * (j + 1)} : Finset (ZMod 10)) =
          {3 * j + 3, (3 * j + 3) + 2, (3 * j + 3) + 7}
        rw [hu]
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by linear_combination -h10)))
          (Or.inr (Or.inl (by linear_combination h15_5)))
          (Or.inl (by ring))
          (Or.inr (Or.inr (by ring)))
          (Or.inr (Or.inl (by linear_combination -h15_5)))
          (Or.inl (by linear_combination h10))
    exact ⟨f, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · let f : NoteAffineMap 10 := ⟨unit7_10, 0⟩
    let σ : Equiv.Perm (ZMod 10) := (NoteAffineMap.mk unit7_10 7).toPerm
    let φ := revPerm σ σ
    have hc : IsChordMapInduced sys65 sys85 f φ := by
      intro v; cases v with
      | inl r =>
        change ({r, r + sys65.t, r + sys65.q} : Finset (ZMod 10)).image f =
          {7 * r + 7, (7 * r + 7) + sys85.s, (7 * r + 7) + sys85.q}
        simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
        have hu : (unit7_10 : ZMod 10) = 7 := rfl
        change ({(unit7_10 : ZMod 10) * r, (unit7_10 : ZMod 10) * (r + 6),
          (unit7_10 : ZMod 10) * (r + 1)} : Finset (ZMod 10)) =
          {7 * r + 7, (7 * r + 7) + 5, (7 * r + 7) + 3}
        rw [hu]
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by linear_combination -h10)))
          (Or.inr (Or.inl (by linear_combination h42_2 - h10)))
          (Or.inl (by ring))
          (Or.inr (Or.inr (by ring)))
          (Or.inr (Or.inl (by linear_combination h10 - h42_2)))
          (Or.inl (by linear_combination h10))
      | inr j =>
        change ({j, j + sys65.s, j + sys65.q} : Finset (ZMod 10)).image f =
          {7 * j + 7, (7 * j + 7) + sys85.t, (7 * j + 7) + sys85.q}
        simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
        have hu : (unit7_10 : ZMod 10) = 7 := rfl
        change ({(unit7_10 : ZMod 10) * j, (unit7_10 : ZMod 10) * (j + 5),
          (unit7_10 : ZMod 10) * (j + 1)} : Finset (ZMod 10)) =
          {7 * j + 7, (7 * j + 7) + 8, (7 * j + 7) + 3}
        rw [hu]
        exact triad_eq_of_elems
          (Or.inr (Or.inr (by linear_combination -h10)))
          (Or.inr (Or.inl (by linear_combination h35_5 - h10)))
          (Or.inl (by ring))
          (Or.inr (Or.inr (by ring)))
          (Or.inr (Or.inl (by linear_combination h10 - h35_5)))
          (Or.inl (by linear_combination h10))
    exact ⟨f, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Erratum #3 (Self polarity-reversing automorphism of `sys65`):** The affine map
`f(x) = 9x + 1` maps `M_k^(6,5)` to `m_{9k}^(6,5)` and `m_k^(6,5)` to `M_{9k}^(6,5)`,
inducing an orientation-reversing automorphism of `sys65`. -/
theorem theorem3_self_polarityReversing_counterexample :
    AreAffineReversingEquivalent sys65 sys65 := by
  have h10 : (10 : ZMod 10) = 0 := by decide
  have h54_4 : (54 : ZMod 10) = 4 := by decide
  have h45_5 : (45 : ZMod 10) = 5 := by decide
  let f : NoteAffineMap 10 := ⟨unit9_10, 1⟩
  let σ : Equiv.Perm (ZMod 10) := (NoteAffineMap.mk unit9_10 0).toPerm
  let φ := revPerm σ σ
  have hc : IsChordMapInduced sys65 sys65 f φ := by
    intro v; cases v with
    | inl r =>
      change ({r, r + sys65.t, r + sys65.q} : Finset (ZMod 10)).image f =
        {9 * r + 0, (9 * r + 0) + sys65.s, (9 * r + 0) + sys65.q}
      simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
      have hu : (unit9_10 : ZMod 10) = 9 := rfl
      change ({(unit9_10 : ZMod 10) * r + 1, (unit9_10 : ZMod 10) * (r + 6) + 1,
        (unit9_10 : ZMod 10) * (r + 1) + 1} : Finset (ZMod 10)) =
        {9 * r, 9 * r + 5, 9 * r + 1}
      rw [hu]
      exact triad_eq_of_elems
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by linear_combination h54_4)))
        (Or.inl (by linear_combination h10))
        (Or.inr (Or.inr (by linear_combination -h10)))
        (Or.inr (Or.inl (by linear_combination -h54_4)))
        (Or.inl (by ring))
    | inr j =>
      change ({j, j + sys65.s, j + sys65.q} : Finset (ZMod 10)).image f =
        {9 * j + 0, (9 * j + 0) + sys65.t, (9 * j + 0) + sys65.q}
      simp only [Finset.image_insert, Finset.image_singleton, f, add_zero]
      have hu : (unit9_10 : ZMod 10) = 9 := rfl
      change ({(unit9_10 : ZMod 10) * j + 1, (unit9_10 : ZMod 10) * (j + 5) + 1,
        (unit9_10 : ZMod 10) * (j + 1) + 1} : Finset (ZMod 10)) =
        {9 * j, 9 * j + 6, 9 * j + 1}
      rw [hu]
      exact triad_eq_of_elems
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by linear_combination h45_5)))
        (Or.inl (by linear_combination h10))
        (Or.inr (Or.inr (by linear_combination -h10)))
        (Or.inr (Or.inl (by linear_combination -h45_5)))
        (Or.inl (by ring))
  exact ⟨f, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Theorem3LinearMaps

section Section4_2TablesAndMiniature

private lemma tonnetz_adj_table_10 (S : HarmonicSystem 10) (t1 s1 t2 s2 : ZMod 10)
    (ht : S.t = t1) (htn : -S.t = t2) (hsn : S.s = s2) (hsneg : -S.s = s1) :
    ∀ r : ZMod 10,
      (∀ j : ZMod 10, S.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + t1 ∨ j = r + s1) ∧
      (∀ j : ZMod 10, S.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + t2 ∨ j = r + s2) := by
  intro r
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sub_eq_add_neg, ht, hsneg]
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl]
    constructor <;> rintro (h | h | h)
    · left; exact h.symm
    · right; left; calc j = r - S.t := by linear_combination -h
        _ = r + t2 := by rw [sub_eq_add_neg, htn]
    · right; right; calc j = r + S.s := by linear_combination -h
        _ = r + s2 := by rw [hsn]
    · left; exact h.symm
    · right; left; rw [h, ← htn]; ring
    · right; right; rw [h, ← hsn]; ring

/-- Explicit Section 4.2 chord and Tonnetz progression table verification for all four systems
in `quartet10`: `M_r` connects to `m_r, m_{r+t}, m_{r-s}` and `m_r` connects to
`M_r, M_{r-t}, M_{r+s}` in `tonnetzGraph`. -/
theorem quartet10_tonnetz_tables :
    (∀ r : ZMod 10,
      sys65.majorChord r = {r, r + 6, r + 1} ∧
      sys65.minorChord r = {r, r + 5, r + 1} ∧
      (∀ j : ZMod 10, sys65.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 6 ∨ j = r + 5) ∧
      (∀ j : ZMod 10, sys65.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 4 ∨ j = r + 5)) ∧
    (∀ r : ZMod 10,
      sys85.majorChord r = {r, r + 8, r + 3} ∧
      sys85.minorChord r = {r, r + 5, r + 3} ∧
      (∀ j : ZMod 10, sys85.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 8 ∨ j = r + 5) ∧
      (∀ j : ZMod 10, sys85.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 2 ∨ j = r + 5)) ∧
    (∀ r : ZMod 10,
      sys25.majorChord r = {r, r + 2, r + 7} ∧
      sys25.minorChord r = {r, r + 5, r + 7} ∧
      (∀ j : ZMod 10, sys25.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 2 ∨ j = r + 5) ∧
      (∀ j : ZMod 10, sys25.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 8 ∨ j = r + 5)) ∧
    (∀ r : ZMod 10,
      sys45.majorChord r = {r, r + 4, r + 9} ∧
      sys45.minorChord r = {r, r + 5, r + 9} ∧
      (∀ j : ZMod 10, sys45.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 4 ∨ j = r + 5) ∧
      (∀ j : ZMod 10, sys45.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 6 ∨ j = r + 5)) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_10 sys65 6 5 4 5 rfl rfl rfl (by decide) r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_10 sys85 8 5 2 5 rfl rfl rfl (by decide) r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_10 sys25 2 5 8 5 rfl rfl rfl (by decide) r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_10 sys45 4 5 6 5 rfl rfl rfl (by decide) r⟩

/-- Verification of the perimeter 20-vertex Hamiltonian cycles in Figures 7--10:
`(M_{a*s}, m_{a*(s+6)})_{s=0..9}` for `a = 1, 3, 7, 9` on `sys65, sys85, sys25, sys45`. -/
theorem quartet10_hamiltonian_cycles :
    (∀ s : ZMod 10,
      sys65.tonnetzGraph.Adj (Sum.inl s) (Sum.inr (s + 6)) ∧
      sys65.tonnetzGraph.Adj (Sum.inr (s + 6)) (Sum.inl (s + 1))) ∧
    (∀ s : ZMod 10,
      sys85.tonnetzGraph.Adj (Sum.inl (3 * s)) (Sum.inr (3 * (s + 6))) ∧
      sys85.tonnetzGraph.Adj (Sum.inr (3 * (s + 6))) (Sum.inl (3 * (s + 1)))) ∧
    (∀ s : ZMod 10,
      sys25.tonnetzGraph.Adj (Sum.inl (7 * s)) (Sum.inr (7 * (s + 6))) ∧
      sys25.tonnetzGraph.Adj (Sum.inr (7 * (s + 6))) (Sum.inl (7 * (s + 1)))) ∧
    (∀ s : ZMod 10,
      sys45.tonnetzGraph.Adj (Sum.inl (9 * s)) (Sum.inr (9 * (s + 6))) ∧
      sys45.tonnetzGraph.Adj (Sum.inr (9 * (s + 6))) (Sum.inl (9 * (s + 1)))) := by
  have h10 : (10 : ZMod 10) = 0 := by decide
  have h18 : (18 : ZMod 10) = 8 := by decide
  have h20 : (20 : ZMod 10) = 0 := by decide
  have h42 : (42 : ZMod 10) = 2 := by decide
  have h40 : (40 : ZMod 10) = 0 := by decide
  have h54 : (54 : ZMod 10) = 4 := by decide
  have h50 : (50 : ZMod 10) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro s <;> refine ⟨?_, ?_⟩
  · simp [sys65]
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys65]
    right; right; linear_combination h10
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys85]
    right; left; linear_combination h18
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys85]
    right; right; linear_combination h20
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys25]
    right; left; linear_combination h42
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys25]
    right; right; linear_combination h40
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys45]
    right; left; linear_combination h54
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys45]
    right; right; linear_combination h50

/-- The 16-chord *Decaphonic Miniature* closed cycle in `sys65` (eq. (8), Figure 11), mapped
by scalar multiplication `x ↦ a * x`:
`M_0 → m_0 → M_4 → m_9 → M_9 → m_5 → M_0 → m_6 → M_1 → m_7 → M_2 → m_2 → M_6 → m_1 → M_5 → m_0`.
Verified as an actual closed edge walk in `S.tonnetzGraph` for all four pairs `(sys65, 1)`,
`(sys85, 3)`, `(sys25, 7)`, and `(sys45, 9)`. -/
def decaphonicMiniatureNodes (a : ZMod 10) : List (ZMod 10 ⊕ ZMod 10) :=
  [ Sum.inl (a * 0), Sum.inr (a * 0), Sum.inl (a * 4), Sum.inr (a * 9),
    Sum.inl (a * 9), Sum.inr (a * 5), Sum.inl (a * 0), Sum.inr (a * 6),
    Sum.inl (a * 1), Sum.inr (a * 7), Sum.inl (a * 2), Sum.inr (a * 2),
    Sum.inl (a * 6), Sum.inr (a * 1), Sum.inl (a * 5), Sum.inr (a * 0),
    Sum.inl (a * 0) ]

/-- Every consecutive step of the *Decaphonic Miniature* cycle is a valid edge in the
corresponding `tonnetzGraph`, for `sys65`, `sys85`, `sys25`, and `sys45`. -/
theorem decaphonicMiniature_cycle :
    ((decaphonicMiniatureNodes 1).IsChain (fun u v ↦ sys65.tonnetzGraph.Adj u v)) ∧
    ((decaphonicMiniatureNodes 3).IsChain (fun u v ↦ sys85.tonnetzGraph.Adj u v)) ∧
    ((decaphonicMiniatureNodes 7).IsChain (fun u v ↦ sys25.tonnetzGraph.Adj u v)) ∧
    ((decaphonicMiniatureNodes 9).IsChain (fun u v ↦ sys45.tonnetzGraph.Adj u v)) ∧
    (decaphonicMiniatureNodes 1).length = 17 := by
  decide

end Section4_2TablesAndMiniature

end Papers.arxiv_2605_25649
