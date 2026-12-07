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
# 12-TET Structured Levi Graphs and Note-Induced Isomorphisms

This module formalizes the 12-TET results from Sections 3.3 and 4.1 (`\label{sec:isomorphisms}`,
`\label{sec:musicians_guide}`) of Paweł Nurowski's *"What if we decompose a simple tone? The
Chinese remainder theorem and structured Levi graphs in music"* (`arXiv:2605.25649`):

- The four systems `sys43`, `sys83`, `sys94`, `sys98` in `ZMod 12`, all valid, non-degenerate,
  and having coinciding 3-regular `leviGraph` and `tonnetzGraph`.
- The complete classification of all `24` automorphisms of `sys43.leviGraph` (and hence all
  graph isomorphisms between any two systems in `{sys43, sys83, sys94, sys98}`), proving that
  every abstract Levi graph isomorphism among these four systems is note-induced by a global
  affine bijection `NoteAffineMap 12`.
- Explicit affine maps from Theorem 2 (`5x` from `(4,3)` to `(8,3)`, `5x + 1` from `(4,3)` to
  `(9,4)`, `11x` from `(4,3)` to `(9,8)`, `7x` from `(8,3)` to `(9,8)`), plus the exact
  pitch-set identities `M^{(9,8)}_k = M^{(4,3)}_{k+5}` and `M^{(8,3)}_k = M^{(9,4)}_{k-1}`,
  the complete Section 4.1 chord and progression tables, and Figure 3--6 Hamiltonian layouts.
- Exact Erratum #2 witnesses for Theorem 2 item 2: because `M^{(9,8)}_k = M^{(4,3)}_{k+5}` and
  `m^{(9,8)}_k = m^{(4,3)}_{k+5}` as unordered pitch-class subsets (`sec4_chord_set_identities`),
  `x ↦ x` induces a polarity-preserving isomorphism `sys43 → sys98` (`M_k ↦ M_{k+7}`), `5x` maps
  `sys83, sys94 → sys98` polarity-preservingly, and `11x + 7` is a reversing self-map of `sys43`.

## Main declarations

- `Papers.«arxiv-2605.25649».sys43`, `sys83`, `sys94`, `sys98`: canonical 12-TET systems.
- `Papers.«arxiv-2605.25649».sys43_leviGraph_eq_tonnetzGraph` (and siblings): exact 3-regularity.
- `Papers.«arxiv-2605.25649».theorem2_part1_43_to_83`, `theorem2_part2_43_to_94`,
  `theorem2_part3_43_to_98`, `theorem2_part4_83_to_98`: explicit affine maps in Theorem 2.
- `Papers.«arxiv-2605.25649».eq_aut_sys43_note_induced`,
  `Papers.«arxiv-2605.25649».every_iso_quartet12_is_note_induced`: full characterization showing
  every abstract graph isomorphism among `{sys43, sys83, sys94, sys98}` is note-induced.
- `Papers.«arxiv-2605.25649».sec4_chord_set_identities`,
  `Papers.«arxiv-2605.25649».quartet12_tonnetz_tables`,
  `Papers.«arxiv-2605.25649».quartet12_hamiltonian_cycles`: Section 4.1 tables and Figures 3--6.
- `Papers.«arxiv-2605.25649».theorem2_item2_polarityPreserving_counterexample`,
  `Papers.«arxiv-2605.25649».theorem2_polarityReversing_self_43`: formal Erratum #2 witnesses.

## Source correspondence

- `\label{sec:isomorphisms}` (Theorem 2, Conclusion 1) and `\label{sec:musicians_guide}`
  (Section 4.1, Remark 1, Conclusion 3, Conclusion 4, Figures 3--6).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2605_25649

section Quartet12Defs

/-- Classical Western `(4, 3)` system in `ZMod 12`. -/
def sys43 : HarmonicSystem 12 := ⟨4, 3⟩

/-- Exotic `(8, 3)` system in `ZMod 12`. -/
def sys83 : HarmonicSystem 12 := ⟨8, 3⟩

/-- Fundamental CRT anchor `(9, 4)` system in `ZMod 12`. -/
def sys94 : HarmonicSystem 12 := ⟨9, 4⟩

/-- Chiral mirror `(9, 8)` system in `ZMod 12`. -/
def sys98 : HarmonicSystem 12 := ⟨9, 8⟩

/-- The distinguished 12-TET quartet `{(4,3), (8,3), (9,4), (9,8)}`. -/
def quartet12 : List (HarmonicSystem 12) := [sys43, sys83, sys94, sys98]

/-- All four systems in `quartet12` are valid and non-degenerate. -/
theorem quartet12_valid_nondegenerate :
    ∀ S ∈ quartet12, S.IsValid ∧ S.IsNondegenerate := by
  decide

private lemma levi_eq_tonnetz_of_pred12 (S : HarmonicSystem 12)
    (h : ∀ r j : ZMod 12,
      #(S.majorChord r ∩ S.minorChord j) = 2 ↔ j = r ∨ j = r + S.t ∨ j = r - S.s)
    (h1 : S.t ≠ 0) (h2 : -S.s ≠ 0) (h3 : S.t ≠ -S.s) :
    S.leviGraph = S.tonnetzGraph ∧ S.leviGraph.IsRegularOfDegree 3 := by
  have heq : S.leviGraph = S.tonnetzGraph := by
    ext u v
    cases u <;> cases v
    · simp
    · exact h _ _
    · exact h _ _
    · simp
  refine ⟨heq, ?_⟩
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfin : S.leviGraph.neighborFinset u =
      (match u with
        | Sum.inl r => ({Sum.inr r, Sum.inr (r + S.t), Sum.inr (r - S.s)} :
            Finset (ZMod 12 ⊕ ZMod 12))
        | Sum.inr j => ({Sum.inl j, Sum.inl (j - S.t), Sum.inl (j + S.s)} :
            Finset (ZMod 12 ⊕ ZMod 12))) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, heq]
    cases u with
    | inl r =>
      cases v with
      | inl _ => simp
      | inr j => simp
    | inr j =>
      cases v with
      | inl r =>
        simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl,
          Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
        constructor <;> rintro (h | h | h)
        · left; exact h.symm
        · right; left; linear_combination -h
        · right; right; linear_combination -h
        · left; exact h.symm
        · right; left; linear_combination -h
        · right; right; linear_combination -h
      | inr _ => simp
  rw [hfin]
  cases u with
  | inl r =>
    have ha : Sum.inr r ∉ ({Sum.inr (r + S.t), Sum.inr (r - S.s)} :
        Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, not_or]
      exact ⟨fun he ↦ h1 (by linear_combination -he),
        fun he ↦ h2 (by linear_combination -he)⟩
    have hb : Sum.inr (r + S.t) ∉ ({Sum.inr (r - S.s)} : Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_singleton, Sum.inr.injEq]
      intro he; exact h3 (by linear_combination he)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
  | inr j =>
    have ha : Sum.inl j ∉ ({Sum.inl (j - S.t), Sum.inl (j + S.s)} :
        Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, not_or]
      exact ⟨fun he ↦ h1 (by linear_combination he),
        fun he ↦ h2 (by linear_combination he)⟩
    have hb : Sum.inl (j - S.t) ∉ ({Sum.inl (j + S.s)} : Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_singleton, Sum.inl.injEq]
      intro he; exact h3 (by linear_combination -he)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

private lemma inter2_12_by_table (S : HarmonicSystem 12)
    (h0 : ∀ j : ZMod 12,
      #(S.majorChord 0 ∩ S.minorChord j) = 2 ↔ j = 0 ∨ j = S.t ∨ j = -S.s) :
    ∀ r j : ZMod 12,
      #(S.majorChord r ∩ S.minorChord j) = 2 ↔ j = r ∨ j = r + S.t ∨ j = r - S.s := by
  intro r j
  let g : ZMod 12 → ZMod 12 := fun x ↦ x - r
  have hg : Function.Injective g := fun x y h ↦ by dsimp [g] at h; linear_combination h
  have hshift : S.majorChord 0 ∩ S.minorChord (j - r) =
      (S.majorChord r ∩ S.minorChord j).image g := by
    rw [Finset.image_inter _ _ hg]
    congr 1
    · ext x
      simp only [HarmonicSystem.majorChord_def, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, g]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨r, Or.inl rfl, by ring⟩
        · exact ⟨r + S.t, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨r + S.q, Or.inr (Or.inr rfl), by ring⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · left; ring
        · right; left; ring
        · right; right; ring
    · ext x
      simp only [HarmonicSystem.minorChord_def, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, g]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨j, Or.inl rfl, by ring⟩
        · exact ⟨j + S.s, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨j + S.q, Or.inr (Or.inr rfl), by ring⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · left; ring
        · right; left; ring
        · right; right; ring
  have hcard : #(S.majorChord 0 ∩ S.minorChord (j - r)) =
      #(S.majorChord r ∩ S.minorChord j) := by
    rw [hshift, Finset.card_image_of_injective _ hg]
  rw [← hcard, h0 (j - r)]
  constructor <;> rintro (h | h | h)
  · left; linear_combination h
  · right; left; linear_combination h
  · right; right; linear_combination h
  · left; linear_combination h
  · right; left; linear_combination h
  · right; right; linear_combination h

/-- In `sys43`, `leviGraph` and `tonnetzGraph` coincide and are `3`-regular. -/
theorem sys43_leviGraph_eq_tonnetzGraph :
    sys43.leviGraph = sys43.tonnetzGraph ∧ sys43.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12 sys43
    (inter2_12_by_table sys43 (by decide)) (by decide) (by decide) (by decide)

/-- In `sys83`, `leviGraph` and `tonnetzGraph` coincide and are `3`-regular. -/
theorem sys83_leviGraph_eq_tonnetzGraph :
    sys83.leviGraph = sys83.tonnetzGraph ∧ sys83.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12 sys83
    (inter2_12_by_table sys83 (by decide)) (by decide) (by decide) (by decide)

/-- In `sys94`, `leviGraph` and `tonnetzGraph` coincide and are `3`-regular. -/
theorem sys94_leviGraph_eq_tonnetzGraph :
    sys94.leviGraph = sys94.tonnetzGraph ∧ sys94.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12 sys94
    (inter2_12_by_table sys94 (by decide)) (by decide) (by decide) (by decide)

/-- In `sys98`, `leviGraph` and `tonnetzGraph` coincide and are `3`-regular. -/
theorem sys98_leviGraph_eq_tonnetzGraph :
    sys98.leviGraph = sys98.tonnetzGraph ∧ sys98.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12 sys98
    (inter2_12_by_table sys98 (by decide)) (by decide) (by decide) (by decide)

end Quartet12Defs

section ExplicitAffineMaps12

/-- Unit `5` in `(ZMod 12)ˣ`. -/
def unit5_12 : (ZMod 12)ˣ := ⟨5, 5, by decide, by decide⟩

/-- Unit `7` in `(ZMod 12)ˣ`. -/
def unit7_12 : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩

/-- Unit `11` in `(ZMod 12)ˣ`. -/
def unit11_12 : (ZMod 12)ˣ := ⟨11, 11, by decide, by decide⟩

/-- Characterization of `(ZMod 12)ˣ`: the four units are `{1, 5, 7, 11}`. -/
theorem units_zmod12_eq (u : (ZMod 12)ˣ) :
    u = 1 ∨ u = unit5_12 ∨ u = unit7_12 ∨ u = unit11_12 := by
  have hv : u.val = 1 ∨ u.val = 5 ∨ u.val = 7 ∨ u.val = 11 := by
    have hdec : ∀ x y : ZMod 12, x * y = 1 → x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11 := by decide
    exact hdec u.val u.inv u.val_inv
  rcases hv with h | h | h | h
  · left; exact Units.ext h
  · right; left; exact Units.ext h
  · right; right; left; exact Units.ext h
  · right; right; right; exact Units.ext h

/-- Helper: build `AreAffinePreservingEquivalent`, `AreAffineEquivalent`, and `leviGraph ≃g` from
`isPresWitness`. -/
private lemma leviIso_of_presWitness12 {S₁ S₂ : HarmonicSystem 12} (u : (ZMod 12)ˣ)
    {cM cm : ZMod 12} (hw : isPresWitness S₁ S₂ (u : ZMod 12) cM cm = true) :
    AreAffinePreservingEquivalent S₁ S₂ ∧ AreAffineEquivalent S₁ S₂ ∧
      Nonempty (S₁.leviGraph ≃g S₂.leviGraph) := by
  obtain ⟨⟨f, φ, hc, hside⟩, _⟩ := equiv_of_presWitness u hw
  exact ⟨⟨f, φ, hc, hside⟩, ⟨f, φ, hc, Or.inl hside⟩, ⟨leviGraphIsoOfChordMap hc (Or.inl hside)⟩⟩

/-- Helper: build `AreAffineReversingEquivalent`, `AreAffineEquivalent`, and `leviGraph ≃g` from
`isRevWitness`. -/
private lemma leviIso_of_revWitness12 {S₁ S₂ : HarmonicSystem 12} (u : (ZMod 12)ˣ)
    {cM cm : ZMod 12} (hw : isRevWitness S₁ S₂ (u : ZMod 12) cM cm = true) :
    AreAffineReversingEquivalent S₁ S₂ ∧ AreAffineEquivalent S₁ S₂ ∧
      Nonempty (S₁.leviGraph ≃g S₂.leviGraph) := by
  obtain ⟨⟨f, φ, hc, hside⟩, _⟩ := equiv_of_revWitness u hw
  exact ⟨⟨f, φ, hc, hside⟩, ⟨f, φ, hc, Or.inr hside⟩, ⟨leviGraphIsoOfChordMap hc (Or.inr hside)⟩⟩

/-- Canonical polarity-preserving note-induced isomorphism `sys43 → sys83` via `f(x) = 5x`. -/
def iso43To83 : sys43.leviGraph ≃g sys83.leviGraph :=
  leviGraphIsoOfChordMap
    (chord_of_presWitness unit5_12 (by decide : isPresWitness sys43 sys83 5 0 0 = true))
    (Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- **Theorem 2, part 1 (`(4,3) → (8,3)`):** The pure linear map `f(x) = 5x` maps
`M_k^(4,3) ↦ M_{5k}^(8,3)` and `m_k^(4,3) ↦ m_{5k}^(8,3)`, inducing a polarity-preserving
isomorphism `sys43.leviGraph ≃g sys83.leviGraph`. -/
theorem theorem2_part1_43_to_83 :
    IsChordMapInduced sys43 sys83 ⟨unit5_12, 0⟩
      (presPerm (NoteAffineMap.mk unit5_12 0).toPerm (NoteAffineMap.mk unit5_12 0).toPerm) ∧
    AreAffinePreservingEquivalent sys43 sys83 ∧
    Nonempty (sys43.leviGraph ≃g sys83.leviGraph) :=
  ⟨chord_of_presWitness unit5_12 (by decide : isPresWitness sys43 sys83 5 0 0 = true),
    (leviIso_of_presWitness12 unit5_12 (by decide : isPresWitness sys43 sys83 5 0 0 = true)).1,
    ⟨iso43To83⟩⟩

private lemma triad_eq_of_elems12 {a b c x y z : ZMod 12}
    (h1 : a = x ∨ a = y ∨ a = z) (h2 : b = x ∨ b = y ∨ b = z) (h3 : c = x ∨ c = y ∨ c = z)
    (k1 : x = a ∨ x = b ∨ x = c) (k2 : y = a ∨ y = b ∨ y = c) (k3 : z = a ∨ z = b ∨ z = c) :
    ({a, b, c} : Finset (ZMod 12)) = {x, y, z} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> assumption
  · rintro (rfl | rfl | rfl) <;> assumption

/-- The affine map `f(x) = 5x + 1` sends `M_k^(4,3)` to `M_{5k}^(9,4)` and `m_k^(4,3)` to
`m_{5k}^(9,4)` as unordered pitch-class subsets of `ZMod 12`. -/
lemma chord_43_to_94 :
    IsChordMapInduced sys43 sys94 ⟨unit5_12, 1⟩
      (presPerm (NoteAffineMap.mk unit5_12 0).toPerm (NoteAffineMap.mk unit5_12 0).toPerm) := by
  have h21 : (21 : ZMod 12) = 9 := by decide
  have h16 : (16 : ZMod 12) = 4 := by decide
  have h36 : (36 : ZMod 12) = 0 := by decide
  have hq43 : sys43.q = 7 := by decide
  have hq94 : sys94.q = 1 := by decide
  intro v
  cases v with
  | inl r =>
    simp only [HarmonicSystem.chordMap_inl, HarmonicSystem.majorChord_def, presPerm_inl,
      NoteAffineMap.toPerm_apply, add_zero]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have ht43 : sys43.t = 4 := rfl
    have ht94 : sys94.t = 9 := rfl
    have hu : (unit5_12 : ZMod 12) = 5 := rfl
    change ({(unit5_12 : ZMod 12) * r + 1, (unit5_12 : ZMod 12) * (r + sys43.t) + 1,
      (unit5_12 : ZMod 12) * (r + sys43.q) + 1} : Finset (ZMod 12)) =
      {(unit5_12 : ZMod 12) * r, (unit5_12 : ZMod 12) * r + sys94.t,
        (unit5_12 : ZMod 12) * r + sys94.q}
    rw [hu, ht43, hq43, ht94, hq94]
    exact triad_eq_of_elems12
      (Or.inr (Or.inr (by ring)))
      (Or.inr (Or.inl (by linear_combination h21)))
      (Or.inl (by linear_combination h36))
      (Or.inr (Or.inr (by linear_combination -h36)))
      (Or.inr (Or.inl (by linear_combination -h21)))
      (Or.inl (by ring))
  | inr j =>
    simp only [HarmonicSystem.chordMap_inr, HarmonicSystem.minorChord_def, presPerm_inr,
      NoteAffineMap.toPerm_apply, add_zero]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hs43 : sys43.s = 3 := rfl
    have hs94 : sys94.s = 4 := rfl
    have hu : (unit5_12 : ZMod 12) = 5 := rfl
    change ({(unit5_12 : ZMod 12) * j + 1, (unit5_12 : ZMod 12) * (j + sys43.s) + 1,
      (unit5_12 : ZMod 12) * (j + sys43.q) + 1} : Finset (ZMod 12)) =
      {(unit5_12 : ZMod 12) * j, (unit5_12 : ZMod 12) * j + sys94.s,
        (unit5_12 : ZMod 12) * j + sys94.q}
    rw [hu, hs43, hq43, hs94, hq94]
    exact triad_eq_of_elems12
      (Or.inr (Or.inr (by ring)))
      (Or.inr (Or.inl (by linear_combination h16)))
      (Or.inl (by linear_combination h36))
      (Or.inr (Or.inr (by linear_combination -h36)))
      (Or.inr (Or.inl (by linear_combination -h16)))
      (Or.inl (by ring))

/-- Canonical polarity-preserving note-induced isomorphism `sys43 → sys94` via `f(x) = 5x + 1`. -/
def iso43To94 : sys43.leviGraph ≃g sys94.leviGraph :=
  leviGraphIsoOfChordMap chord_43_to_94 (Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- **Theorem 2, part 2 (`(4,3) → (9,4)`):** The affine map `f(x) = 5x + 1` maps
`M_k^(4,3) ↦ M_{5k}^(9,4)` and `m_k^(4,3) ↦ m_{5k}^(9,4)`, inducing a polarity-preserving
isomorphism `sys43.leviGraph ≃g sys94.leviGraph`. -/
theorem theorem2_part2_43_to_94 :
    IsChordMapInduced sys43 sys94 ⟨unit5_12, 1⟩
      (presPerm (NoteAffineMap.mk unit5_12 0).toPerm (NoteAffineMap.mk unit5_12 0).toPerm) ∧
    AreAffinePreservingEquivalent sys43 sys94 ∧
    Nonempty (sys43.leviGraph ≃g sys94.leviGraph) :=
  ⟨chord_43_to_94,
    ⟨⟨unit5_12, 1⟩, presPerm (NoteAffineMap.mk unit5_12 0).toPerm
      (NoteAffineMap.mk unit5_12 0).toPerm, chord_43_to_94, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    ⟨iso43To94⟩⟩

/-- Canonical polarity-reversing note-induced isomorphism `sys43 → sys98` via `f(x) = 11x`. -/
def iso43To98 : sys43.leviGraph ≃g sys98.leviGraph :=
  leviGraphIsoOfChordMap
    (chord_of_revWitness unit11_12 (by decide : isRevWitness sys43 sys98 11 0 0 = true))
    (Or.inr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- **Theorem 2, part 3 (`(4,3) → (9,8)`):** The pure linear map `f(x) = 11x` maps
`M_k^(4,3) ↦ m_{11k}^(9,8)` and `m_k^(4,3) ↦ M_{11k}^(9,8)`, inducing a polarity-reversing
isomorphism `sys43.leviGraph ≃g sys98.leviGraph`. -/
theorem theorem2_part3_43_to_98 :
    IsChordMapInduced sys43 sys98 ⟨unit11_12, 0⟩
      (revPerm (NoteAffineMap.mk unit11_12 0).toPerm (NoteAffineMap.mk unit11_12 0).toPerm) ∧
    AreAffineReversingEquivalent sys43 sys98 ∧
    Nonempty (sys43.leviGraph ≃g sys98.leviGraph) :=
  ⟨chord_of_revWitness unit11_12 (by decide : isRevWitness sys43 sys98 11 0 0 = true),
    (leviIso_of_revWitness12 unit11_12 (by decide : isRevWitness sys43 sys98 11 0 0 = true)).1,
    ⟨iso43To98⟩⟩

/-- Canonical polarity-reversing note-induced isomorphism `sys83 → sys98` via `f(x) = 7x`. -/
def iso83To98 : sys83.leviGraph ≃g sys98.leviGraph :=
  leviGraphIsoOfChordMap
    (chord_of_revWitness unit7_12 (by decide : isRevWitness sys83 sys98 7 0 0 = true))
    (Or.inr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- **Theorem 2, part 4 (`(8,3) → (9,8)`):** The pure linear map `f(x) = 7x` maps
`M_k^(8,3) ↦ m_{7k}^(9,8)` and `m_k^(8,3) ↦ M_{7k}^(9,8)`, inducing a polarity-reversing
isomorphism `sys83.leviGraph ≃g sys98.leviGraph`. -/
theorem theorem2_part4_83_to_98 :
    IsChordMapInduced sys83 sys98 ⟨unit7_12, 0⟩
      (revPerm (NoteAffineMap.mk unit7_12 0).toPerm (NoteAffineMap.mk unit7_12 0).toPerm) ∧
    AreAffineReversingEquivalent sys83 sys98 ∧
    Nonempty (sys83.leviGraph ≃g sys98.leviGraph) :=
  ⟨chord_of_revWitness unit7_12 (by decide : isRevWitness sys83 sys98 7 0 0 = true),
    (leviIso_of_revWitness12 unit7_12 (by decide : isRevWitness sys83 sys98 7 0 0 = true)).1,
    ⟨iso83To98⟩⟩

/-- **Erratum #2 (Polarity-preserving maps into `(9,8)`):** Because `M_k^(9,8) = M_{k+5}^(4,3)`
and `m_k^(9,8) = m_{k+5}^(4,3)` as unordered pitch-class subsets (Remark 1 / eq. (6)), the
identity map `f(x) = x` induces a polarity-preserving isomorphism `sys43 → sys98` (`M_k ↦ M_{k+7}`,
`m_k ↦ m_{k+7}`), while `f(x) = 5x` induces polarity-preserving isomorphisms from both `sys83`
and `sys94` to `sys98` (`sys83 → sys98` via `σ(k) = 5k + 7`; `sys94 → sys98` via `σ(k) = 5k`,
since `5 * {0, 9, 1} = {0, 9, 5}` in `ZMod 12`). Thus Theorem 2 item 2 is falsified as stated
under Definition 4. -/
theorem theorem2_item2_polarityPreserving_counterexample :
    AreAffinePreservingEquivalent sys43 sys98 ∧
    AreAffinePreservingEquivalent sys83 sys98 ∧
    AreAffinePreservingEquivalent sys94 sys98 :=
  ⟨(leviIso_of_presWitness12 1 (by decide : isPresWitness sys43 sys98 1 7 7 = true)).1,
    (leviIso_of_presWitness12 unit5_12 (by decide : isPresWitness sys83 sys98 5 7 7 = true)).1,
    (leviIso_of_presWitness12 unit5_12 (by decide : isPresWitness sys94 sys98 5 0 0 = true)).1⟩

/-- **Erratum #2 (Polarity-reversing self-isomorphism of `(4,3)`):** The affine inversion
`f(x) = 11x + 7` maps `M_r^(4,3) ↦ m_{-r}^(4,3)` and `m_r^(4,3) ↦ M_{-r}^(4,3)`, yielding an
orientation-reversing self-isomorphism of `sys43`. -/
theorem theorem2_polarityReversing_self_43 :
    IsChordMapInduced sys43 sys43 ⟨unit11_12, 7⟩
      (revPerm (Equiv.neg (ZMod 12)) (Equiv.neg (ZMod 12))) ∧
    AreAffineReversingEquivalent sys43 sys43 := by
  let f : NoteAffineMap 12 := ⟨unit11_12, 7⟩
  have hc : IsChordMapInduced sys43 sys43 f
      (revPerm (Equiv.neg (ZMod 12)) (Equiv.neg (ZMod 12))) := by
    intro v
    cases v with
    | inl r =>
      change ({r, r + sys43.t, r + sys43.q} : Finset (ZMod 12)).image f =
        {-r, -r + sys43.s, -r + sys43.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      change ({(unit11_12 : ZMod 12) * r + 7, (unit11_12 : ZMod 12) * (r + 4) + 7,
        (unit11_12 : ZMod 12) * (r + 7) + 7} : Finset (ZMod 12)) = {-r, -r + 3, -r + 7}
      have hu : (unit11_12 : ZMod 12) = -1 := by decide
      rw [hu]
      exact triad_eq_of_elems12
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by ring)))
        (Or.inl (by ring))
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by ring)))
        (Or.inl (by ring))
    | inr j =>
      change ({j, j + sys43.s, j + sys43.q} : Finset (ZMod 12)).image f =
        {-j, -j + sys43.t, -j + sys43.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      change ({(unit11_12 : ZMod 12) * j + 7, (unit11_12 : ZMod 12) * (j + 3) + 7,
        (unit11_12 : ZMod 12) * (j + 7) + 7} : Finset (ZMod 12)) = {-j, -j + 4, -j + 7}
      have hu : (unit11_12 : ZMod 12) = -1 := by decide
      rw [hu]
      exact triad_eq_of_elems12
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by ring)))
        (Or.inl (by ring))
        (Or.inr (Or.inr (by ring)))
        (Or.inr (Or.inl (by ring)))
        (Or.inl (by ring))
  exact ⟨hc, ⟨f, revPerm (Equiv.neg (ZMod 12)) (Equiv.neg (ZMod 12)), hc,
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

end ExplicitAffineMaps12

section AutomorphismClassification12

private lemma tonnetz_adj_fix_of_conj_fix_zero {S : HarmonicSystem 12}
    (hconj : ∀ β : S.tonnetzGraph ≃g S.tonnetzGraph, β (Sum.inl 0) = Sum.inl 0 →
      ∀ w, S.tonnetzGraph.Adj (Sum.inl 0) w → β w = w)
    (α : S.tonnetzGraph ≃g S.tonnetzGraph) (u : ZMod 12 ⊕ ZMod 12) (hu : α u = u)
    (v : ZMod 12 ⊕ ZMod 12) (huv : S.tonnetzGraph.Adj u v) : α v = v := by
  cases u with
  | inl r =>
    let τ : S.tonnetzGraph ≃g S.tonnetzGraph := shiftTonnetz S r
    let β : S.tonnetzGraph ≃g S.tonnetzGraph := (τ.trans α).trans τ.symm
    have hτ0 : τ (Sum.inl 0) = Sum.inl r := by simp [τ]
    have hτinv : τ.symm (Sum.inl r) = Sum.inl 0 := τ.symm_apply_eq.mpr hτ0.symm
    have h0 : β (Sum.inl 0) = Sum.inl 0 := by
      calc β (Sum.inl 0) = τ.symm (α (τ (Sum.inl 0))) := rfl
        _ = τ.symm (α (Sum.inl r)) := by rw [hτ0]
        _ = τ.symm (Sum.inl r) := by rw [hu]
        _ = Sum.inl 0 := hτinv
    have hadj0 : S.tonnetzGraph.Adj (Sum.inl 0) (τ.symm v) := by
      have := τ.symm.map_rel_iff.mpr huv
      simpa [hτinv] using this
    have hfix := hconj β h0 (τ.symm v) hadj0
    have hβ : β (τ.symm v) = τ.symm (α v) := by
      change τ.symm (α (τ (τ.symm v))) = τ.symm (α v)
      simp
    rw [hβ] at hfix
    exact τ.symm.injective hfix
  | inr j =>
    let flip := negFlipTonnetz S
    let τ := shiftTonnetz S (-j)
    let γ : S.tonnetzGraph ≃g S.tonnetzGraph := τ.trans flip
    let β : S.tonnetzGraph ≃g S.tonnetzGraph := (γ.trans α).trans γ.symm
    have hγ0 : γ (Sum.inl 0) = Sum.inr j := by
      simp [γ, τ, flip]
    have hγinv : γ.symm (Sum.inr j) = Sum.inl 0 := γ.symm_apply_eq.mpr hγ0.symm
    have h0 : β (Sum.inl 0) = Sum.inl 0 := by
      calc β (Sum.inl 0) = γ.symm (α (γ (Sum.inl 0))) := rfl
        _ = γ.symm (α (Sum.inr j)) := by rw [hγ0]
        _ = γ.symm (Sum.inr j) := by rw [hu]
        _ = Sum.inl 0 := hγinv
    have hadj0 : S.tonnetzGraph.Adj (Sum.inl 0) (γ.symm v) := by
      have := γ.symm.map_rel_iff.mpr huv
      simpa [hγinv] using this
    have hfix := hconj β h0 (γ.symm v) hadj0
    have hβ : β (γ.symm v) = γ.symm (α v) := by
      change γ.symm (α (γ (γ.symm v))) = γ.symm (α v)
      simp
    rw [hβ] at hfix
    exact γ.symm.injective hfix

private lemma aut_fix_inl0_eq_id43 (α : sys43.tonnetzGraph ≃g sys43.tonnetzGraph) :
    α (Sum.inl 0) = Sum.inl 0 → α = SimpleGraph.Iso.refl := by
  have h1 : sys43.t ≠ 0 := by decide
  have h2 : -sys43.s ≠ 0 := by decide
  have h3 : sys43.t ≠ -sys43.s := by decide
  have huniq : ∀ v : ZMod 12 ⊕ ZMod 12,
      (∀ k ≤ 4, walkCountList3 sys43 k (Sum.inl 0) v = 0) ↔ v = Sum.inr 10 := by
    decide
  have hvals :
      walkCountList3 sys43 4 (Sum.inr 10) (Sum.inr 0) = 3 ∧
      walkCountList3 sys43 4 (Sum.inr 10) (Sum.inr 4) = 2 ∧
      walkCountList3 sys43 4 (Sum.inr 10) (Sum.inr 9) = 4 := by
    decide
  have hstep : ∀ β : sys43.tonnetzGraph ≃g sys43.tonnetzGraph, β (Sum.inl 0) = Sum.inl 0 →
      ∀ w, sys43.tonnetzGraph.Adj (Sum.inl 0) w → β w = w := by
    intro β h0 w hadj
    have h10 : β (Sum.inr 10) = Sum.inr 10 := by
      rw [← huniq (β (Sum.inr 10))]
      intro k hk
      rw [← walkCountList3_eq_walkCountGraph sys43 h1 h2 h3, ← h0,
        walkCountGraph_iso β k (Sum.inl 0) (Sum.inr 10),
        walkCountList3_eq_walkCountGraph sys43 h1 h2 h3]
      exact (huniq (Sum.inr 10)).mpr rfl k hk
    have hm3 : (-3 : ZMod 12) = 9 := by decide
    have hw_mem : w = Sum.inr 0 ∨ w = Sum.inr 4 ∨ w = Sum.inr 9 := by
      cases w with
      | inl _ => simp at hadj
      | inr j =>
        have hj : j = 0 ∨ j = 4 ∨ j = 9 := by
          simpa [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys43, hm3] using hadj
        rcases hj with rfl | rfl | rfl <;> simp
    have hβ_mem : β w = Sum.inr 0 ∨ β w = Sum.inr 4 ∨ β w = Sum.inr 9 := by
      have hadj' : sys43.tonnetzGraph.Adj (Sum.inl 0) (β w) := by
        simpa [h0] using (β.map_rel_iff.mpr hadj)
      cases hbw : β w with
      | inl _ => simp [hbw] at hadj'
      | inr j =>
        rw [hbw] at hadj'
        have hj : j = 0 ∨ j = 4 ∨ j = 9 := by
          simpa [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys43, hm3] using hadj'
        rcases hj with rfl | rfl | rfl <;> simp
    have hwc : walkCountList3 sys43 4 (Sum.inr 10) (β w) =
        walkCountList3 sys43 4 (Sum.inr 10) w := by
      calc walkCountList3 sys43 4 (Sum.inr 10) (β w)
          = walkCountGraph sys43.tonnetzGraph 4 (Sum.inr 10) (β w) :=
            (walkCountList3_eq_walkCountGraph sys43 h1 h2 h3 _ _ _).symm
        _ = walkCountGraph sys43.tonnetzGraph 4 (β (Sum.inr 10)) (β w) := by rw [h10]
        _ = walkCountGraph sys43.tonnetzGraph 4 (Sum.inr 10) w :=
            walkCountGraph_iso β 4 (Sum.inr 10) w
        _ = walkCountList3 sys43 4 (Sum.inr 10) w :=
            walkCountList3_eq_walkCountGraph sys43 h1 h2 h3 _ _ _
    rcases hw_mem with rfl | rfl | rfl <;> rcases hβ_mem with h | h | h <;>
      simp_all [hvals.1, hvals.2.1, hvals.2.2]
  have hconn : ∀ v : ZMod 12 ⊕ ZMod 12,
      0 < Finset.sum (Finset.range 6) (fun k ↦ walkCountList3 sys43 k (Sum.inl 0) v) := by
    decide
  intro h0
  ext v
  have hpos := hconn v
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hpos
  obtain ⟨k, _, hkpos⟩ := hpos
  rw [← walkCountList3_eq_walkCountGraph sys43 h1 h2 h3,
    walkCountGraph_pos_iff_nonempty_walk] at hkpos
  obtain ⟨p, _⟩ := hkpos
  have hfix : ∀ {u v : ZMod 12 ⊕ ZMod 12} (q : sys43.tonnetzGraph.Walk u v),
      α u = u → α v = v := by
    intro u v q hu
    induction q with
    | nil => exact hu
    | cons hadj _ ih =>
      exact ih (tonnetz_adj_fix_of_conj_fix_zero hstep α _ hu _ hadj)
  exact hfix p h0

/-- The orientation-preserving affine shift `x ↦ x + k` on `sys43`. -/
lemma shift_chord43 (k : ZMod 12) :
    IsChordMapInduced sys43 sys43 ⟨1, k⟩
      (presPerm (Equiv.addRight k) (Equiv.addRight k)) := by
  let f : NoteAffineMap 12 := ⟨1, k⟩
  intro v
  cases v with
  | inl r =>
    change ({r, r + sys43.t, r + sys43.q} : Finset (ZMod 12)).image f =
      {r + k, (r + k) + sys43.t, (r + k) + sys43.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [f, Units.val_one, one_mul]
    rw [show r + sys43.t + k = r + k + sys43.t by ring,
      show r + sys43.q + k = r + k + sys43.q by ring]
  | inr j =>
    change ({j, j + sys43.s, j + sys43.q} : Finset (ZMod 12)).image f =
      {j + k, (j + k) + sys43.s, (j + k) + sys43.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [f, Units.val_one, one_mul]
    rw [show j + sys43.s + k = j + k + sys43.s by ring,
      show j + sys43.q + k = j + k + sys43.q by ring]

private lemma chord_map_comp {S₁ S₂ S₃ : HarmonicSystem 12}
    {f₁ f₂ : NoteAffineMap 12} {φ₁ φ₂ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)}
    (hc₁ : IsChordMapInduced S₁ S₂ f₁ φ₁) (hc₂ : IsChordMapInduced S₂ S₃ f₂ φ₂) :
    IsChordMapInduced S₁ S₃ (f₂.comp f₁) (φ₁.trans φ₂) := by
  intro v
  rw [Equiv.trans_apply, ← hc₂ (φ₁ v), ← hc₁ v, Finset.image_image]
  exact Finset.image_congr fun x _ ↦ by simp

private lemma chord_eq_of_iso_eq {S₁ S₂ : HarmonicSystem 12}
    {f : NoteAffineMap 12} {φ ψ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)}
    (hc : IsChordMapInduced S₁ S₂ f φ) (heq : ψ = φ) :
    IsChordMapInduced S₁ S₂ f ψ := by
  subst heq; exact hc

private lemma chord_flip_shift43 (k : ZMod 12) :
    IsChordMapInduced sys43 sys43 ((⟨1, k⟩ : NoteAffineMap 12).comp ⟨unit11_12, 7⟩)
      ((negFlipTonnetz sys43).toEquiv.trans (shiftTonnetz sys43 k).toEquiv) :=
  chord_map_comp theorem2_polarityReversing_self_43.1 (shift_chord43 k)

/-- **Full Automorphism Classification of `(4,3)`:** The automorphism group of `sys43.leviGraph`
has exact order `24` (dihedral `D_12`: `12` shifts `x + k` and `12` inversions `11x + 7 + k`), and
every graph automorphism `ψ : sys43.leviGraph ≃g sys43.leviGraph` is note-induced by an explicit
`NoteAffineMap 12` and is either orientation-preserving or orientation-reversing. -/
theorem eq_aut_sys43_note_induced (ψ : sys43.leviGraph ≃g sys43.leviGraph) :
    ∃ (f : NoteAffineMap 12) (φ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)),
      φ = ψ.toEquiv ∧ IsChordMapInduced sys43 sys43 f φ ∧
        (IsSidePreserving φ ∨ IsSideReversing φ) := by
  let heq := sys43_leviGraph_eq_tonnetzGraph.1
  let e : sys43.leviGraph ≃g sys43.tonnetzGraph :=
    ⟨Equiv.refl _, fun {u v} ↦ by rw [← heq]; rfl⟩
  let ψt : sys43.tonnetzGraph ≃g sys43.tonnetzGraph := (e.symm.trans ψ).trans e
  have hto : ψt.toEquiv = ψ.toEquiv := by ext x; rfl
  cases h0 : ψt (Sum.inl 0) with
  | inl k =>
    let τ := shiftTonnetz sys43 k
    let β := ψt.trans (shiftTonnetz sys43 (-k))
    have hfix0 : β (Sum.inl 0) = Sum.inl 0 := by
      simp [β, h0]
    have hid : β = SimpleGraph.Iso.refl := aut_fix_inl0_eq_id43 β hfix0
    have hψt : ψt.toEquiv = τ.toEquiv := by
      ext x
      have hx := congrArg (fun g ↦ shiftTonnetz sys43 k (g x)) hid
      change shiftTonnetz sys43 k (shiftTonnetz sys43 (-k) (ψt x)) =
        shiftTonnetz sys43 k x at hx
      have hback : shiftTonnetz sys43 k (shiftTonnetz sys43 (-k) (ψt x)) = ψt x := by
        cases ψt x <;> simp
      exact hback.symm.trans hx
    have hψeq : ψ.toEquiv = presPerm (Equiv.addRight k) (Equiv.addRight k) := by
      rw [← hto, hψt]; rfl
    refine ⟨⟨1, k⟩, ψ.toEquiv, rfl,
      chord_eq_of_iso_eq (shift_chord43 k) hψeq, Or.inl ⟨fun v ↦ ?_, fun w ↦ ?_⟩⟩
    · rw [hψeq]; rfl
    · rw [hψeq]; rfl
  | inr k =>
    let flip := negFlipTonnetz sys43
    let τ := shiftTonnetz sys43 k
    let β := (ψt.trans flip).trans (shiftTonnetz sys43 k)
    have hfix0 : β (Sum.inl 0) = Sum.inl 0 := by
      simp [β, h0, flip]
    have hid : β = SimpleGraph.Iso.refl := aut_fix_inl0_eq_id43 β hfix0
    have hψt : ψt.toEquiv = (flip.toEquiv.trans τ.toEquiv) := by
      ext x
      have hx := congrArg (fun g ↦ flip (shiftTonnetz sys43 (-k) (g x))) hid
      change flip (shiftTonnetz sys43 (-k) (shiftTonnetz sys43 k (flip (ψt x)))) =
        flip (shiftTonnetz sys43 (-k) x) at hx
      have hback : flip (shiftTonnetz sys43 (-k) (shiftTonnetz sys43 k (flip (ψt x)))) =
          ψt x := by
        cases hpx : ψt x <;> simp [flip]
      have hrhs : flip (shiftTonnetz sys43 (-k) x) = τ (flip x) := by
        cases x
        · change Sum.inr (-( _ + -k )) = Sum.inr (-( _ ) + k)
          congr 1; ring
        · change Sum.inl (-( _ + -k )) = Sum.inl (-( _ ) + k)
          congr 1; ring
      exact hback.symm.trans (hx.trans hrhs)
    have hψeq : ψ.toEquiv = flip.toEquiv.trans τ.toEquiv := by
      rw [← hto, hψt]
    refine ⟨((⟨1, k⟩ : NoteAffineMap 12).comp ⟨unit11_12, 7⟩), ψ.toEquiv, rfl,
      chord_eq_of_iso_eq (chord_flip_shift43 k) hψeq,
      Or.inr ⟨fun v ↦ ?_, fun w ↦ ?_⟩⟩
    · rw [hψeq]; rfl
    · rw [hψeq]; rfl

private def canIsoFrom43 (S : HarmonicSystem 12) (hS : S ∈ quartet12) :
    sys43.leviGraph ≃g S.leviGraph :=
  if h1 : S = sys43 then h1 ▸ SimpleGraph.Iso.refl
  else if h2 : S = sys83 then h2 ▸ iso43To83
  else if h3 : S = sys94 then h3 ▸ iso43To94
  else if h4 : S = sys98 then h4 ▸ iso43To98
  else False.elim (by
    simp only [quartet12, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> contradiction)

private lemma canIsoFrom43_chord (S : HarmonicSystem 12) (hS : S ∈ quartet12) :
    ∃ f : NoteAffineMap 12,
      IsChordMapInduced sys43 S f (canIsoFrom43 S hS).toEquiv ∧
      (IsSidePreserving (canIsoFrom43 S hS).toEquiv ∨
        IsSideReversing (canIsoFrom43 S hS).toEquiv) := by
  simp only [quartet12, List.mem_cons, List.not_mem_nil, or_false] at hS
  have he83 : sys83 ≠ sys43 := by decide
  have he94_1 : sys94 ≠ sys43 := by decide
  have he94_2 : sys94 ≠ sys83 := by decide
  have he98_1 : sys98 ≠ sys43 := by decide
  have he98_2 : sys98 ≠ sys83 := by decide
  have he98_3 : sys98 ≠ sys94 := by decide
  rcases hS with rfl | rfl | rfl | rfl
  · refine ⟨NoteAffineMap.id 12, ?_, Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    simp only [canIsoFrom43, ↓reduceDIte]
    intro v; simp
  · have heqc : (canIsoFrom43 sys83 (by decide)).toEquiv =
        presPerm (NoteAffineMap.mk unit5_12 0).toPerm (NoteAffineMap.mk unit5_12 0).toPerm := by
      simp only [canIsoFrom43, he83, ↓reduceDIte]
      rfl
    refine ⟨⟨unit5_12, 0⟩, chord_eq_of_iso_eq theorem2_part1_43_to_83.1 heqc, Or.inl ⟨?_, ?_⟩⟩
    · intro v; rw [heqc]; rfl
    · intro w; rw [heqc]; rfl
  · have heqc : (canIsoFrom43 sys94 (by decide)).toEquiv =
        presPerm (NoteAffineMap.mk unit5_12 0).toPerm (NoteAffineMap.mk unit5_12 0).toPerm := by
      simp only [canIsoFrom43, he94_1, he94_2, ↓reduceDIte]
      rfl
    refine ⟨⟨unit5_12, 1⟩, chord_eq_of_iso_eq theorem2_part2_43_to_94.1 heqc, Or.inl ⟨?_, ?_⟩⟩
    · intro v; rw [heqc]; rfl
    · intro w; rw [heqc]; rfl
  · have heqc : (canIsoFrom43 sys98 (by decide)).toEquiv =
        revPerm (NoteAffineMap.mk unit11_12 0).toPerm (NoteAffineMap.mk unit11_12 0).toPerm := by
      simp only [canIsoFrom43, he98_1, he98_2, he98_3, ↓reduceDIte]
      rfl
    refine ⟨⟨unit11_12, 0⟩, chord_eq_of_iso_eq theorem2_part3_43_to_98.1 heqc, Or.inr ⟨?_, ?_⟩⟩
    · intro v; rw [heqc]; rfl
    · intro w; rw [heqc]; rfl

private lemma chord_map_symm {S₁ S₂ : HarmonicSystem 12}
    {f : NoteAffineMap 12} {φ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)}
    (hc : IsChordMapInduced S₁ S₂ f φ)
    (hs : IsSidePreserving φ ∨ IsSideReversing φ) :
    IsChordMapInduced S₂ S₁ f.symm φ.symm ∧
      (IsSidePreserving φ.symm ∨ IsSideReversing φ.symm) := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hv := hc (φ.symm v)
    simp only [Equiv.apply_symm_apply] at hv
    rw [← hv, Finset.image_image]
    have hcongr : Finset.image (f.symm ∘ f) (S₁.chordMap (φ.symm v)) =
        Finset.image id (S₁.chordMap (φ.symm v)) :=
      Finset.image_congr fun x _ ↦ f.symm_apply_apply x
    simpa [Function.comp] using hcongr.trans Finset.image_id
  · rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · left
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · cases h : φ.symm (Sum.inl v) with
        | inl _ => rfl
        | inr w' =>
          have hw := hR w'
          have h1 : φ (Sum.inr w') = Sum.inl v := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hw
      · cases h : φ.symm (Sum.inr w) with
        | inl v' =>
          have hv := hL v'
          have h1 : φ (Sum.inl v') = Sum.inr w := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hv
        | inr _ => rfl
    · right
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · cases h : φ.symm (Sum.inl v) with
        | inl v' =>
          have hv := hL v'
          have h1 : φ (Sum.inl v') = Sum.inl v := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hv
        | inr _ => rfl
      · cases h : φ.symm (Sum.inr w) with
        | inl _ => rfl
        | inr w' =>
          have hw := hR w'
          have h1 : φ (Sum.inr w') = Sum.inr w := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hw

private lemma side_comp {φ₁ φ₂ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)}
    (hs₁ : IsSidePreserving φ₁ ∨ IsSideReversing φ₁)
    (hs₂ : IsSidePreserving φ₂ ∨ IsSideReversing φ₂) :
    IsSidePreserving (φ₁.trans φ₂) ∨ IsSideReversing (φ₁.trans φ₂) := by
  rw [Equiv.coe_trans]
  rcases hs₁ with hs₁ | hs₁ <;> rcases hs₂ with hs₂ | hs₂
  · exact Or.inl (isSidePreserving_comp hs₁ hs₂)
  · exact Or.inr (isSidePreserving_comp_reversing hs₁ hs₂)
  · exact Or.inr (isSideReversing_comp_preserving hs₁ hs₂)
  · exact Or.inl (isSideReversing_comp_reversing hs₁ hs₂)

/-- **Theorem 2 (Complete Graph-Isomorphism Rigidity on `quartet12`):** Every abstract graph
isomorphism `ψ : S₁.leviGraph ≃g S₂.leviGraph` between any two systems `S₁, S₂ ∈ quartet12` is
explicitly note-induced by a global affine bijection `f : NoteAffineMap 12`, and is either
side-preserving or side-reversing. -/
theorem every_iso_quartet12_is_note_induced {S₁ S₂ : HarmonicSystem 12}
    (h1 : S₁ ∈ quartet12) (h2 : S₂ ∈ quartet12) (ψ : S₁.leviGraph ≃g S₂.leviGraph) :
    ∃ (f : NoteAffineMap 12) (φ : Equiv.Perm (ZMod 12 ⊕ ZMod 12)),
      φ = ψ.toEquiv ∧ IsChordMapInduced S₁ S₂ f φ ∧
        (IsSidePreserving φ ∨ IsSideReversing φ) := by
  let c₁ := canIsoFrom43 S₁ h1
  let c₂ := canIsoFrom43 S₂ h2
  let α : sys43.leviGraph ≃g sys43.leviGraph := (c₁.trans ψ).trans c₂.symm
  obtain ⟨fα, φα, hφα, hcα, hsα⟩ := eq_aut_sys43_note_induced α
  obtain ⟨f₁, hc₁, hs₁⟩ := canIsoFrom43_chord S₁ h1
  obtain ⟨f₂, hc₂, hs₂⟩ := canIsoFrom43_chord S₂ h2
  obtain ⟨hc₁s, hs₁s⟩ := chord_map_symm hc₁ hs₁
  let f : NoteAffineMap 12 := f₂.comp (fα.comp f₁.symm)
  let φ' : Equiv.Perm (ZMod 12 ⊕ ZMod 12) := (c₁.symm.toEquiv.trans φα).trans c₂.toEquiv
  have hφeq : ψ.toEquiv = φ' := by
    ext x
    have hαx : α (c₁.symm x) = c₂.symm (ψ x) := by
      simp only [α, RelIso.trans_apply, c₁.apply_symm_apply]
    have hφαx : φα (c₁.symm x) = α (c₁.symm x) := congrArg (fun g ↦ g (c₁.symm x)) hφα
    have ha : φα (c₁.symm x) = c₂.symm (ψ x) := hφαx.trans hαx
    calc ψ x = c₂ (c₂.symm (ψ x)) := (c₂.apply_symm_apply _).symm
      _ = c₂ (φα (c₁.symm x)) := by rw [ha]
      _ = φ' x := rfl
  have hcα' : IsChordMapInduced sys43 sys43 fα α.toEquiv := chord_eq_of_iso_eq hcα hφα.symm
  have hcα'' : IsChordMapInduced sys43 sys43 fα φα := by
    simpa [hφα] using hcα'
  have hc' : IsChordMapInduced S₁ S₂ f φ' :=
    chord_map_comp (chord_map_comp hc₁s hcα'') hc₂
  have hs' : IsSidePreserving φ' ∨ IsSideReversing φ' :=
    side_comp (side_comp hs₁s (by simpa [hφα] using hsα)) hs₂
  exact ⟨f, ψ.toEquiv, rfl, chord_eq_of_iso_eq hc' hφeq,
    by simpa [hφeq] using hs'⟩

end AutomorphismClassification12

section Section4_1TablesAndLayouts

private lemma tonnetz_adj_table_12 (S : HarmonicSystem 12) (t1 s1 t2 s2 : ZMod 12)
    (ht : S.t = t1) (hsneg : -S.s = s1) (htn : -S.t = t2) (hsn : S.s = s2) :
    ∀ r : ZMod 12,
      (∀ j : ZMod 12, S.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + t1 ∨ j = r + s1) ∧
      (∀ j : ZMod 12, S.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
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

/-- Equations (6) and (7) from Section 4.1: `sys98` uses the exact same 24 unordered pitch-class
triads as `sys43` shifted by `+5`, and `sys83` uses the exact same 24 triads as `sys94` shifted
by `-1`. -/
theorem sec4_chord_set_identities :
    (∀ k : ZMod 12, sys98.majorChord k = sys43.majorChord (k + 5)) ∧
    (∀ k : ZMod 12, sys98.minorChord k = sys43.minorChord (k + 5)) ∧
    (∀ k : ZMod 12, sys83.majorChord k = sys94.majorChord (k - 1)) ∧
    (∀ k : ZMod 12, sys83.minorChord k = sys94.minorChord (k - 1)) := by
  have h12 : (12 : ZMod 12) = 0 := by decide
  have hq83 : sys83.q = 11 := by decide
  have hq94 : sys94.q = 1 := by decide
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact triad_eq_of_elems12
      (Or.inr (Or.inr (by change k = k + 5 + 7; linear_combination -h12)))
      (Or.inr (Or.inl (by change k + 9 = k + 5 + 4; ring)))
      (Or.inl (by change k + 5 = k + 5; rfl))
      (Or.inr (Or.inr (by change k + 5 = k + 5; rfl)))
      (Or.inr (Or.inl (by change k + 5 + 4 = k + 9; ring)))
      (Or.inl (by change k + 5 + 7 = k; linear_combination h12))
  · exact triad_eq_of_elems12
      (Or.inr (Or.inr (by change k = k + 5 + 7; linear_combination -h12)))
      (Or.inr (Or.inl (by change k + 8 = k + 5 + 3; ring)))
      (Or.inl (by change k + 5 = k + 5; rfl))
      (Or.inr (Or.inr (by change k + 5 = k + 5; rfl)))
      (Or.inr (Or.inl (by change k + 5 + 3 = k + 8; ring)))
      (Or.inl (by change k + 5 + 7 = k; linear_combination h12))
  · simp only [HarmonicSystem.majorChord_def, hq83, hq94]
    have ht83 : sys83.t = 8 := rfl
    have ht94 : sys94.t = 9 := rfl
    rw [ht83, ht94]
    exact triad_eq_of_elems12
      (Or.inr (Or.inr (by ring)))
      (Or.inr (Or.inl (by ring)))
      (Or.inl (by linear_combination h12))
      (Or.inr (Or.inr (by linear_combination -h12)))
      (Or.inr (Or.inl (by ring)))
      (Or.inl (by ring))
  · simp only [HarmonicSystem.minorChord_def, hq83, hq94]
    have hs83 : sys83.s = 3 := rfl
    have hs94 : sys94.s = 4 := rfl
    rw [hs83, hs94]
    exact triad_eq_of_elems12
      (Or.inr (Or.inr (by ring)))
      (Or.inr (Or.inl (by ring)))
      (Or.inl (by linear_combination h12))
      (Or.inr (Or.inr (by linear_combination -h12)))
      (Or.inr (Or.inl (by ring)))
      (Or.inl (by ring))

/-- Explicit Section 4.1 chord and Tonnetz progression table verification for all four 12-TET
systems in `quartet12`. -/
theorem quartet12_tonnetz_tables :
    (∀ r : ZMod 12,
      sys43.majorChord r = {r, r + 4, r + 7} ∧
      sys43.minorChord r = {r, r + 3, r + 7} ∧
      (∀ j : ZMod 12, sys43.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 4 ∨ j = r + 9) ∧
      (∀ j : ZMod 12, sys43.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 8 ∨ j = r + 3)) ∧
    (∀ r : ZMod 12,
      sys98.majorChord r = {r, r + 9, r + 5} ∧
      sys98.minorChord r = {r, r + 8, r + 5} ∧
      (∀ j : ZMod 12, sys98.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 9 ∨ j = r + 4) ∧
      (∀ j : ZMod 12, sys98.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 3 ∨ j = r + 8)) ∧
    (∀ r : ZMod 12,
      sys94.majorChord r = {r, r + 9, r + 1} ∧
      sys94.minorChord r = {r, r + 4, r + 1} ∧
      (∀ j : ZMod 12, sys94.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 9 ∨ j = r + 8) ∧
      (∀ j : ZMod 12, sys94.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 3 ∨ j = r + 4)) ∧
    (∀ r : ZMod 12,
      sys83.majorChord r = {r, r + 8, r + 11} ∧
      sys83.minorChord r = {r, r + 3, r + 11} ∧
      (∀ j : ZMod 12, sys83.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔
        j = r ∨ j = r + 8 ∨ j = r + 9) ∧
      (∀ j : ZMod 12, sys83.tonnetzGraph.Adj (Sum.inr r) (Sum.inl j) ↔
        j = r ∨ j = r + 4 ∨ j = r + 3)) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_12 sys43 4 9 8 3 rfl (by decide) (by decide) rfl r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_12 sys98 9 4 3 8 rfl (by decide) (by decide) rfl r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_12 sys94 9 8 3 4 rfl (by decide) (by decide) rfl r⟩
  · exact ⟨rfl, rfl, tonnetz_adj_table_12 sys83 8 9 4 3 rfl (by decide) (by decide) rfl r⟩

/-- Verification of the perimeter 24-vertex Hamiltonian cycles in Figures 3--6 for `sys43`,
`sys98`, `sys94`, and `sys83` (`s = 0..11`). -/
theorem quartet12_hamiltonian_cycles :
    (∀ s : ZMod 12,
      sys43.tonnetzGraph.Adj (Sum.inl (5 * s)) (Sum.inr (9 + 5 * s)) ∧
      sys43.tonnetzGraph.Adj (Sum.inr (9 + 5 * s)) (Sum.inl (5 * (s + 1)))) ∧
    (∀ s : ZMod 12,
      sys98.tonnetzGraph.Adj (Sum.inl (5 * s)) (Sum.inr (9 + 5 * s)) ∧
      sys98.tonnetzGraph.Adj (Sum.inr (9 + 5 * s)) (Sum.inl (5 * (s + 1)))) ∧
    (∀ s : ZMod 12,
      sys94.tonnetzGraph.Adj (Sum.inl (5 * (5 * s) + 1)) (Sum.inr (5 * (9 + 5 * s) + 1)) ∧
      sys94.tonnetzGraph.Adj (Sum.inr (5 * (9 + 5 * s) + 1))
        (Sum.inl (5 * (5 * (s + 1)) + 1))) ∧
    (∀ s : ZMod 12,
      sys83.tonnetzGraph.Adj (Sum.inl (5 * (5 * s))) (Sum.inr (5 * (9 + 5 * s))) ∧
      sys83.tonnetzGraph.Adj (Sum.inr (5 * (9 + 5 * s))) (Sum.inl (5 * (5 * (s + 1))))) := by
  have h12 : (12 : ZMod 12) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro s <;> refine ⟨?_, ?_⟩
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys43]
    right; right; linear_combination h12
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys43]
    right; left; ring
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys98]
    right; left; ring
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys98]
    right; right; linear_combination h12
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys94]
    right; left; linear_combination 3 * h12
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys94]
    right; right; linear_combination 2 * h12
  · simp only [HarmonicSystem.tonnetzGraph_adj_inl_inr, sys83]
    right; right; linear_combination 4 * h12
  · simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, sys83]
    right; left; linear_combination h12

end Section4_1TablesAndLayouts

end Papers.arxiv_2605_25649
