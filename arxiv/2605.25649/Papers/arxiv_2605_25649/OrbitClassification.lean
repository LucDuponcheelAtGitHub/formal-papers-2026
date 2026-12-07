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

public import Papers.arxiv_2605_25649.CRT
public import Papers.arxiv_2605_25649.TwelveTET
public import Papers.arxiv_2605_25649.TenTET

import Mathlib.Tactic.LinearCombination

/-!
# Orbit Classification and Theorem 4 (12-TET and 10-TET)

This module formalizes Theorem 4 (`\label{sec:isomorphisms}`, Theorem *"Topological and Musical
Equivalence"*) of Paweł Nurowski's *"What if we decompose a simple tone? The Chinese remainder
theorem and structured Levi graphs in music"* (`arXiv:2605.25649`) across all valid,
non-degenerate harmonic systems in `ZMod 12` and `ZMod 10`:

- Complete enumeration of all valid non-degenerate harmonic systems `(t, s)`:
  exactly `32` systems in `ZMod 12` and `24` systems in `ZMod 10`.
- Explicit affine note-induced equivalence (for both `leviGraph` and `tonnetzGraph`) partitioning:
  - the `32` systems in `ZMod 12` into **4 orbits** of `8` systems each (every system in
    `validSystems12` is `q`-non-degenerate, and each `8`-system `AreAffineEquivalent` orbit pairs
    two `4`-system families exchanged by `(t, s) ↔ (s, t)` Major/Minor polarity duality;
    specifically the `(4, 3)` orbit comprises `quartet12 = {(4,3), (8,3), (9,4), (9,8)}` (`t > s`)
    and its polarity-dual quartet `{(3,4), (3,8), (4,9), (8,9)}` (`t < s`)):
    1. `(4, 3)` orbit (`8` systems, containing CRT anchor `(9,4)`),
    2. `(1, 4)` orbit (`8` systems),
    3. `(2, 3)` orbit (`8` systems),
    4. `(1, 6)` orbit (`8` systems, `leviGraph` 4-regular / `tonnetzGraph` 3-regular);
  - the `24` systems in `ZMod 10` into **2 orbits**:
    1. `(6, 5)` orbit (`8` systems, containing CRT anchor `(6,5)`, `leviGraph` 4-regular /
       `tonnetzGraph` 3-regular),
    2. `(1, 2)` orbit (`16` systems).
- Graph-theoretic separation of all orbit representatives for both `S.leviGraph` and
  `S.tonnetzGraph`, proving that graph isomorphism (`Nonempty (S₁.leviGraph ≃g S₂.leviGraph)` and
  `Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph)`) is equivalent to affine note equivalence
  (`AreAffineEquivalent S₁ S₂`) across all valid non-degenerate systems in `n ∈ {10, 12}`.
- **Erratum #4 verification (`theorem4_extra_orbits_12`, `theorem4_extra_orbits_10`,
  `theorem4_sharp_anchor_orbit`):** While Theorem 4 accurately asserts that abstract graph
  isomorphism orbits equal affine note-equivalence orbits across `n ∈ {10, 12}`, the second
  paragraph overreaches in claiming that *every* non-degenerate orbit contains the CRT anchor
  `(9,4)` or `(6,5)`. We construct explicit valid non-degenerate counterexamples (`⟨1, 4⟩`, `⟨2, 3⟩`
  in `ZMod 12` and `⟨1, 2⟩` in `ZMod 10`) not isomorphic to the CRT anchors, and state the sharp
  anchor-orbit characterization.

## Main declarations

- `Papers.«arxiv-2605.25649».validSystems12`, `valid_nondegenerate_12_exhaust`: 32-system list.
- `Papers.«arxiv-2605.25649».validSystems10`, `valid_nondegenerate_10_exhaust`: 24-system list.
- `Papers.«arxiv-2605.25649».orbit_iff_leviGraphIso_12`, `orbit_iff_tonnetzGraphIso_12`: Theorem 4
  in 12-TET.
- `Papers.«arxiv-2605.25649».orbit_iff_leviGraphIso_10`, `orbit_iff_tonnetzGraphIso_10`: Theorem 4
  in 10-TET.
- `Papers.«arxiv-2605.25649».theorem4_extra_orbits_12`, `theorem4_extra_orbits_10`,
  `theorem4_sharp_anchor_orbit`: Erratum #4 counterexamples and sharp repair.

## Source correspondence

- `\label{sec:isomorphisms}` (Theorem 4: *"Topological and Musical Equivalence"*).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2605_25649

section ExhaustiveEnumeration

private lemma valid_ne_two_t_add_s {n : ℕ} (S : HarmonicSystem n) (hv : S.IsValid) :
    2 * S.t + S.s ≠ 0 := by
  intro h
  have hinj : S.chordMap (Sum.inl 0) = S.chordMap (Sum.inr S.t) := by
    have hqdef : S.q = S.t + S.s := rfl
    simp only [HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
      HarmonicSystem.majorChord_def, HarmonicSystem.minorChord_def, zero_add]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl)
    · right; right; rw [hqdef]; linear_combination -h
    · left; rfl
    · right; left; exact hqdef
    · right; left; rfl
    · right; right; exact hqdef
    · left; rw [hqdef]; linear_combination h
  have := hv.2.2.2 hinj
  simp at this

private lemma valid_ne_t_add_two_s {n : ℕ} (S : HarmonicSystem n) (hv : S.IsValid) :
    S.t + 2 * S.s ≠ 0 := by
  intro h
  have hinj : S.chordMap (Sum.inl S.s) = S.chordMap (Sum.inr 0) := by
    have hqdef : S.q = S.t + S.s := rfl
    simp only [HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
      HarmonicSystem.majorChord_def, HarmonicSystem.minorChord_def, zero_add]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl)
    · right; left; rfl
    · right; right; rw [hqdef]; ring
    · left; rw [hqdef]; linear_combination h
    · right; right; rw [hqdef]; linear_combination -h
    · left; rfl
    · right; left; rw [hqdef]; ring
  have := hv.2.2.2 hinj
  simp at this

private def isCand12 (S : HarmonicSystem 12) : Bool :=
  S.t != 0 && S.s != 0 &&
  (S.q == 1 || S.q == 5 || S.q == 7 || S.q == 11) &&
  (2 * S.t + S.s != 0) && (S.t + 2 * S.s != 0) &&
  S.t != S.s

private def isCand10 (S : HarmonicSystem 10) : Bool :=
  S.t != 0 && S.s != 0 &&
  (S.q == 1 || S.q == 3 || S.q == 7 || S.q == 9) &&
  (2 * S.t + S.s != 0) && (S.t + 2 * S.s != 0) &&
  S.t != S.s

/-- Exact list of all `32` valid non-degenerate harmonic systems in `ZMod 12`. -/
def validSystems12 : List (HarmonicSystem 12) :=
  [ ⟨1, 4⟩, ⟨1, 6⟩, ⟨2, 3⟩, ⟨2, 9⟩, ⟨3, 2⟩, ⟨3, 4⟩, ⟨3, 8⟩, ⟨3, 10⟩,
    ⟨4, 1⟩, ⟨4, 3⟩, ⟨4, 7⟩, ⟨4, 9⟩, ⟨5, 6⟩, ⟨5, 8⟩, ⟨6, 1⟩, ⟨6, 5⟩,
    ⟨6, 7⟩, ⟨6, 11⟩, ⟨7, 4⟩, ⟨7, 6⟩, ⟨8, 3⟩, ⟨8, 5⟩, ⟨8, 9⟩, ⟨8, 11⟩,
    ⟨9, 2⟩, ⟨9, 4⟩, ⟨9, 8⟩, ⟨9, 10⟩, ⟨10, 3⟩, ⟨10, 9⟩, ⟨11, 6⟩, ⟨11, 8⟩ ]

/-- Exact list of all `24` valid non-degenerate harmonic systems in `ZMod 10`. -/
def validSystems10 : List (HarmonicSystem 10) :=
  [ ⟨1, 2⟩, ⟨1, 6⟩, ⟨2, 1⟩, ⟨2, 5⟩, ⟨2, 7⟩, ⟨3, 6⟩, ⟨3, 8⟩, ⟨4, 5⟩,
    ⟨4, 7⟩, ⟨4, 9⟩, ⟨5, 2⟩, ⟨5, 4⟩, ⟨5, 6⟩, ⟨5, 8⟩, ⟨6, 1⟩, ⟨6, 3⟩,
    ⟨6, 5⟩, ⟨7, 2⟩, ⟨7, 4⟩, ⟨8, 3⟩, ⟨8, 5⟩, ⟨8, 9⟩, ⟨9, 4⟩, ⟨9, 8⟩ ]

private lemma zmod_isUnit_12 {q : ZMod 12} (hq : IsUnit q) :
    q = 1 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
  obtain ⟨u, rfl⟩ := hq
  rcases units_zmod12_eq u with rfl | rfl | rfl | rfl <;> decide

private lemma zmod_isUnit_10 {q : ZMod 10} (hq : IsUnit q) :
    q = 1 ∨ q = 3 ∨ q = 7 ∨ q = 9 := by
  obtain ⟨u, rfl⟩ := hq
  have h10 : ∀ u : (ZMod 10)ˣ, u = 1 ∨ u = unit3_10 ∨ u = unit7_10 ∨ u = unit9_10 :=
    theorem3_linear_preserving.1
  rcases h10 u with rfl | rfl | rfl | rfl <;> decide

private lemma valid_t_ne_s {n : ℕ} (S : HarmonicSystem n) (hv : S.IsValid) : S.t ≠ S.s := by
  intro hts
  have hc := hv.2.2.2 (show S.chordMap (Sum.inl 0) = S.chordMap (Sum.inr 0) by
    simp [HarmonicSystem.majorChord_def, HarmonicSystem.minorChord_def, hts])
  simp at hc

private lemma all_cand12_in_validSystems12 :
    ∀ t s : ZMod 12, isCand12 ⟨t, s⟩ = true → (⟨t, s⟩ : HarmonicSystem 12) ∈ validSystems12 := by
  decide

private lemma all_cand10_in_validSystems10 :
    ∀ t s : ZMod 10, isCand10 ⟨t, s⟩ = true → (⟨t, s⟩ : HarmonicSystem 10) ∈ validSystems10 := by
  decide

/-- A harmonic system in `ZMod 12` is valid and non-degenerate iff it belongs to `validSystems12`
(`32` systems total). -/
theorem valid_nondegenerate_12_exhaust (S : HarmonicSystem 12) :
    (S.IsValid ∧ S.IsNondegenerate) ↔ S ∈ validSystems12 := by
  constructor
  · rintro ⟨hv, hnd⟩
    have hc : isCand12 S = true := by
      simp only [isCand12, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨hv.1, hv.2.1⟩, ?_⟩, valid_ne_two_t_add_s S hv⟩, valid_ne_t_add_two_s S hv⟩,
        valid_t_ne_s S hv⟩
      rcases zmod_isUnit_12 hnd with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rcases S with ⟨t, s⟩
    exact all_cand12_in_validSystems12 t s hc
  · intro hmem
    have hall : ∀ X ∈ validSystems12, X.IsValid ∧ X.IsNondegenerate := by decide
    exact hall S hmem

/-- A harmonic system in `ZMod 10` is valid and non-degenerate iff it belongs to `validSystems10`
(`24` systems total). -/
theorem valid_nondegenerate_10_exhaust (S : HarmonicSystem 10) :
    (S.IsValid ∧ S.IsNondegenerate) ↔ S ∈ validSystems10 := by
  constructor
  · rintro ⟨hv, hnd⟩
    have hc : isCand10 S = true := by
      simp only [isCand10, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨hv.1, hv.2.1⟩, ?_⟩, valid_ne_two_t_add_s S hv⟩, valid_ne_t_add_two_s S hv⟩,
        valid_t_ne_s S hv⟩
      rcases zmod_isUnit_10 hnd with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rcases S with ⟨t, s⟩
    exact all_cand10_in_validSystems10 t s hc
  · intro hmem
    have hall : ∀ X ∈ validSystems10, X.IsValid ∧ X.IsNondegenerate := by decide
    exact hall S hmem

end ExhaustiveEnumeration

section OrbitRepresentativesAndWitnesses

/-- The second 12-TET orbit representative `(1, 4)` (disjoint from the `(4, 3)` orbit). -/
def sys14_12 : HarmonicSystem 12 := ⟨1, 4⟩

/-- The third 12-TET orbit representative `(2, 3)` (disjoint from `(4, 3)` and `(1, 4)`). -/
def sys23_12 : HarmonicSystem 12 := ⟨2, 3⟩

/-- The fourth 12-TET orbit representative `(1, 6)` (`4`-regular `leviGraph` / `3`-regular
`tonnetzGraph`). -/
def sys16_12 : HarmonicSystem 12 := ⟨1, 6⟩

/-- The second 10-TET orbit representative `(1, 2)` (`3`-regular `leviGraph = tonnetzGraph`,
disjoint from `(6, 5)`). -/
def sys12_10 : HarmonicSystem 10 := ⟨1, 2⟩

private inductive Witness12
  | pres (rep : HarmonicSystem 12) (a cM cm : ZMod 12)
  | rev (rep : HarmonicSystem 12) (a cM cm : ZMod 12)

private inductive Witness10
  | pres (rep : HarmonicSystem 10) (a cM cm : ZMod 10)
  | rev (rep : HarmonicSystem 10) (a cM cm : ZMod 10)

private def isUnitBool12 (a : ZMod 12) : Bool :=
  a == 1 || a == 5 || a == 7 || a == 11

private def isUnitBool10 (a : ZMod 10) : Bool :=
  a == 1 || a == 3 || a == 7 || a == 9

private def checkWitness12 (S : HarmonicSystem 12) : Witness12 → Bool
  | .pres rep a cM cm =>
    (rep == sys43 || rep == sys14_12 || rep == sys23_12 || rep == sys16_12) &&
    isUnitBool12 a && isPresWitness S rep a cM cm
  | .rev rep a cM cm =>
    (rep == sys43 || rep == sys14_12 || rep == sys23_12 || rep == sys16_12) &&
    isUnitBool12 a && isRevWitness S rep a cM cm

private def checkWitness10 (S : HarmonicSystem 10) : Witness10 → Bool
  | .pres rep a cM cm =>
    (rep == sys65 || rep == sys12_10) &&
    isUnitBool10 a && isPresWitness S rep a cM cm
  | .rev rep a cM cm =>
    (rep == sys65 || rep == sys12_10) &&
    isUnitBool10 a && isRevWitness S rep a cM cm

private def repOfW12 : Witness12 → HarmonicSystem 12
  | .pres rep _ _ _ => rep
  | .rev rep _ _ _ => rep

private def repOfW10 : Witness10 → HarmonicSystem 10
  | .pres rep _ _ _ => rep
  | .rev rep _ _ _ => rep

private def unitOf12 (a : ZMod 12) : (ZMod 12)ˣ :=
  if a = 1 then 1
  else if a = 5 then unit5_12
  else if a = 7 then unit7_12
  else if a = 11 then unit11_12
  else 1

private lemma unitOf12_val {a : ZMod 12} (ha : isUnitBool12 a = true) :
    (unitOf12 a : ZMod 12) = a := by
  have h : a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by
    simpa [isUnitBool12, Bool.or_eq_true, beq_iff_eq, or_assoc] using ha
  rcases h with rfl | rfl | rfl | rfl <;> decide

private def unitOf10 (a : ZMod 10) : (ZMod 10)ˣ :=
  if a = 1 then 1
  else if a = 3 then unit3_10
  else if a = 7 then unit7_10
  else if a = 9 then unit9_10
  else 1

private lemma unitOf10_val {a : ZMod 10} (ha : isUnitBool10 a = true) :
    (unitOf10 a : ZMod 10) = a := by
  have h : a = 1 ∨ a = 3 ∨ a = 7 ∨ a = 9 := by
    simpa [isUnitBool10, Bool.or_eq_true, beq_iff_eq, or_assoc] using ha
  rcases h with rfl | rfl | rfl | rfl <;> decide

private def witnessTable12 : List (HarmonicSystem 12 × Witness12) :=
  [ (⟨1, 4⟩, .pres sys14_12 1 0 0),
    (⟨1, 6⟩, .pres sys16_12 1 0 0),
    (⟨2, 3⟩, .pres sys23_12 1 0 0),
    (⟨2, 9⟩, .rev sys23_12 5 7 7),
    (⟨3, 2⟩, .rev sys23_12 1 0 0),
    (⟨3, 4⟩, .rev sys43 1 0 0),
    (⟨3, 8⟩, .rev sys43 5 0 0),
    (⟨3, 10⟩, .rev sys23_12 5 0 0),
    (⟨4, 1⟩, .rev sys14_12 1 0 0),
    (⟨4, 3⟩, .pres sys43 1 0 0),
    (⟨4, 7⟩, .pres sys14_12 1 11 7),
    (⟨4, 9⟩, .rev sys43 5 5 5),
    (⟨5, 6⟩, .rev sys16_12 1 5 11),
    (⟨5, 8⟩, .pres sys14_12 1 0 8),
    (⟨6, 1⟩, .rev sys16_12 1 0 0),
    (⟨6, 5⟩, .pres sys16_12 1 11 5),
    (⟨6, 7⟩, .rev sys16_12 1 6 0),
    (⟨6, 11⟩, .pres sys16_12 1 5 5),
    (⟨7, 4⟩, .rev sys14_12 1 7 11),
    (⟨7, 6⟩, .pres sys16_12 1 0 6),
    (⟨8, 3⟩, .pres sys43 5 0 0),
    (⟨8, 5⟩, .rev sys14_12 1 8 0),
    (⟨8, 9⟩, .rev sys43 1 5 5),
    (⟨8, 11⟩, .pres sys14_12 1 7 7),
    (⟨9, 2⟩, .pres sys23_12 5 7 7),
    (⟨9, 4⟩, .pres sys43 5 5 5),
    (⟨9, 8⟩, .pres sys43 1 5 5),
    (⟨9, 10⟩, .pres sys23_12 1 7 7),
    (⟨10, 3⟩, .pres sys23_12 5 0 0),
    (⟨10, 9⟩, .rev sys23_12 1 7 7),
    (⟨11, 6⟩, .rev sys16_12 1 5 5),
    (⟨11, 8⟩, .rev sys14_12 1 7 7) ]

private def witnessTable10 : List (HarmonicSystem 10 × Witness10) :=
  [ (⟨1, 2⟩, .pres sys12_10 1 0 0),
    (⟨1, 6⟩, .pres sys12_10 3 0 8),
    (⟨2, 1⟩, .rev sys12_10 1 0 0),
    (⟨2, 5⟩, .pres sys65 3 0 0),
    (⟨2, 7⟩, .pres sys12_10 1 9 7),
    (⟨3, 6⟩, .rev sys12_10 3 7 7),
    (⟨3, 8⟩, .pres sys12_10 1 0 8),
    (⟨4, 5⟩, .rev sys65 1 9 9),
    (⟨4, 7⟩, .rev sys12_10 3 0 0),
    (⟨4, 9⟩, .pres sys12_10 3 9 7),
    (⟨5, 2⟩, .rev sys65 3 0 0),
    (⟨5, 4⟩, .pres sys65 1 9 9),
    (⟨5, 6⟩, .rev sys65 1 0 0),
    (⟨5, 8⟩, .pres sys65 3 9 9),
    (⟨6, 1⟩, .rev sys12_10 3 8 0),
    (⟨6, 3⟩, .pres sys12_10 3 7 7),
    (⟨6, 5⟩, .pres sys65 1 0 0),
    (⟨7, 2⟩, .rev sys12_10 1 7 9),
    (⟨7, 4⟩, .pres sys12_10 3 0 0),
    (⟨8, 3⟩, .rev sys12_10 1 8 0),
    (⟨8, 5⟩, .rev sys65 3 9 9),
    (⟨8, 9⟩, .pres sys12_10 1 7 7),
    (⟨9, 4⟩, .rev sys12_10 3 7 9),
    (⟨9, 8⟩, .rev sys12_10 1 7 7) ]

private lemma witnessTable12_valid :
    witnessTable12.map Prod.fst = validSystems12 ∧
    witnessTable12.all (fun p ↦ checkWitness12 p.1 p.2) = true := by
  decide

private lemma witnessTable10_valid :
    witnessTable10.map Prod.fst = validSystems10 ∧
    witnessTable10.all (fun p ↦ checkWitness10 p.1 p.2) = true := by
  decide

private lemma checkWitness12_sound {S : HarmonicSystem 12} {w : Witness12}
    (hw : checkWitness12 S w = true) :
    (repOfW12 w = sys43 ∨ repOfW12 w = sys14_12 ∨ repOfW12 w = sys23_12 ∨
      repOfW12 w = sys16_12) ∧
    AreAffineEquivalent S (repOfW12 w) ∧
    Nonempty (S.tonnetzGraph ≃g (repOfW12 w).tonnetzGraph) := by
  cases w with
  | pres rep a cM cm =>
    simp only [checkWitness12, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hrep, ha⟩, hpres⟩
    have ha_val : (unitOf12 a : ZMod 12) = a := unitOf12_val ha
    have hpres' : isPresWitness S rep (unitOf12 a : ZMod 12) cM cm = true := by
      simpa [ha_val] using hpres
    obtain ⟨⟨f, φ, hc, hs⟩, hton⟩ := equiv_of_presWitness (unitOf12 a) hpres'
    refine ⟨?_, ⟨f, φ, hc, Or.inl hs⟩, hton⟩
    simpa [repOfW12, or_assoc] using hrep
  | rev rep a cM cm =>
    simp only [checkWitness12, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hrep, ha⟩, hrev⟩
    have ha_val : (unitOf12 a : ZMod 12) = a := unitOf12_val ha
    have hrev' : isRevWitness S rep (unitOf12 a : ZMod 12) cM cm = true := by
      simpa [ha_val] using hrev
    obtain ⟨⟨f, φ, hc, hs⟩, hton⟩ := equiv_of_revWitness (unitOf12 a) hrev'
    refine ⟨?_, ⟨f, φ, hc, Or.inr hs⟩, hton⟩
    simpa [repOfW12, or_assoc] using hrep

private lemma checkWitness10_sound {S : HarmonicSystem 10} {w : Witness10}
    (hw : checkWitness10 S w = true) :
    (repOfW10 w = sys65 ∨ repOfW10 w = sys12_10) ∧
    AreAffineEquivalent S (repOfW10 w) ∧
    Nonempty (S.tonnetzGraph ≃g (repOfW10 w).tonnetzGraph) := by
  cases w with
  | pres rep a cM cm =>
    simp only [checkWitness10, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hrep, ha⟩, hpres⟩
    have ha_val : (unitOf10 a : ZMod 10) = a := unitOf10_val ha
    have hpres' : isPresWitness S rep (unitOf10 a : ZMod 10) cM cm = true := by
      simpa [ha_val] using hpres
    obtain ⟨⟨f, φ, hc, hs⟩, hton⟩ := equiv_of_presWitness (unitOf10 a) hpres'
    exact ⟨hrep, ⟨f, φ, hc, Or.inl hs⟩, hton⟩
  | rev rep a cM cm =>
    simp only [checkWitness10, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hrep, ha⟩, hrev⟩
    have ha_val : (unitOf10 a : ZMod 10) = a := unitOf10_val ha
    have hrev' : isRevWitness S rep (unitOf10 a : ZMod 10) cM cm = true := by
      simpa [ha_val] using hrev
    obtain ⟨⟨f, φ, hc, hs⟩, hton⟩ := equiv_of_revWitness (unitOf10 a) hrev'
    exact ⟨hrep, ⟨f, φ, hc, Or.inr hs⟩, hton⟩

private lemma equiv_rep_of_mem12 {S : HarmonicSystem 12} (hS : S ∈ validSystems12) :
    ∃ rep, (rep = sys43 ∨ rep = sys14_12 ∨ rep = sys23_12 ∨ rep = sys16_12) ∧
      AreAffineEquivalent S rep ∧ Nonempty (S.tonnetzGraph ≃g rep.tonnetzGraph) := by
  rw [← witnessTable12_valid.1] at hS
  obtain ⟨⟨S', w⟩, hmem, rfl⟩ := List.mem_map.mp hS
  have hall := List.all_eq_true.mp witnessTable12_valid.2 ⟨S', w⟩ hmem
  obtain ⟨hrep, haff, hton⟩ := checkWitness12_sound hall
  exact ⟨repOfW12 w, hrep, haff, hton⟩

private lemma equiv_rep_of_mem10 {S : HarmonicSystem 10} (hS : S ∈ validSystems10) :
    ∃ rep, (rep = sys65 ∨ rep = sys12_10) ∧
      AreAffineEquivalent S rep ∧ Nonempty (S.tonnetzGraph ≃g rep.tonnetzGraph) := by
  rw [← witnessTable10_valid.1] at hS
  obtain ⟨⟨S', w⟩, hmem, rfl⟩ := List.mem_map.mp hS
  have hall := List.all_eq_true.mp witnessTable10_valid.2 ⟨S', w⟩ hmem
  obtain ⟨hrep, haff, hton⟩ := checkWitness10_sound hall
  exact ⟨repOfW10 w, hrep, haff, hton⟩

/-- Affine note equivalence implies `leviGraph` isomorphism for any `n`. -/
lemma leviGraphIso_of_areAffineEquivalent {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (h : AreAffineEquivalent S₁ S₂) : Nonempty (S₁.leviGraph ≃g S₂.leviGraph) := by
  obtain ⟨f, φ, hc, hs⟩ := h
  exact ⟨leviGraphIsoOfChordMap hc hs⟩

end OrbitRepresentativesAndWitnesses

section GraphInvariantSeparation

private lemma inter2_12_by_table' (S : HarmonicSystem 12)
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
    congr 1 <;> ext x <;>
      simp only [HarmonicSystem.majorChord_def, HarmonicSystem.minorChord_def, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, g]
    · constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨r, Or.inl rfl, by ring⟩
        · exact ⟨r + S.t, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨r + S.q, Or.inr (Or.inr rfl), by ring⟩
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · left; ring
        · right; left; ring
        · right; right; ring
    · constructor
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

private lemma levi_eq_tonnetz_of_pred12' (S : HarmonicSystem 12)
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
  have hfin : S.leviGraph.neighborFinset u = tonnetzNbrs S u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, heq, ← SimpleGraph.mem_neighborFinset,
      tonnetzNbrs_eq_neighborFinset]
  rw [hfin]
  cases u with
  | inl r =>
    have ha : Sum.inr r ∉ ({Sum.inr (r + S.t), Sum.inr (r - S.s)} :
        Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, not_or]
      exact ⟨fun he ↦ h1 (by linear_combination -he), fun he ↦ h2 (by linear_combination -he)⟩
    have hb : Sum.inr (r + S.t) ∉ ({Sum.inr (r - S.s)} : Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_singleton, Sum.inr.injEq]
      intro he; exact h3 (by linear_combination he)
    rw [tonnetzNbrs_inl, Finset.card_insert_of_notMem ha,
      Finset.card_insert_of_notMem hb, Finset.card_singleton]
  | inr j =>
    have ha : Sum.inl j ∉ ({Sum.inl (j - S.t), Sum.inl (j + S.s)} :
        Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, not_or]
      exact ⟨fun he ↦ h1 (by linear_combination he), fun he ↦ h2 (by linear_combination he)⟩
    have hb : Sum.inl (j - S.t) ∉ ({Sum.inl (j + S.s)} : Finset (ZMod 12 ⊕ ZMod 12)) := by
      simp only [Finset.mem_singleton, Sum.inl.injEq]
      intro he; exact h3 (by linear_combination -he)
    rw [tonnetzNbrs_inr, Finset.card_insert_of_notMem ha,
      Finset.card_insert_of_notMem hb, Finset.card_singleton]

private lemma sys14_12_leviGraph_eq_tonnetzGraph :
    sys14_12.leviGraph = sys14_12.tonnetzGraph ∧ sys14_12.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12' sys14_12
    (inter2_12_by_table' sys14_12 (by decide)) (by decide) (by decide) (by decide)

private lemma sys23_12_leviGraph_eq_tonnetzGraph :
    sys23_12.leviGraph = sys23_12.tonnetzGraph ∧ sys23_12.leviGraph.IsRegularOfDegree 3 :=
  levi_eq_tonnetz_of_pred12' sys23_12
    (inter2_12_by_table' sys23_12 (by decide)) (by decide) (by decide) (by decide)

private lemma sys16_12_leviGraph_four_regular :
    sys16_12.leviGraph.IsRegularOfDegree 4 := by
  intro u
  revert u
  decide

private lemma sys12_10_leviGraph_eq_tonnetzGraph :
    sys12_10.leviGraph = sys12_10.tonnetzGraph ∧ sys12_10.leviGraph.IsRegularOfDegree 3 := by
  have h : ∀ r j : ZMod 10,
      #(sys12_10.majorChord r ∩ sys12_10.minorChord j) = 2 ↔
        j = r ∨ j = r + sys12_10.t ∨ j = r - sys12_10.s := by
    intro r j
    revert r j
    decide
  have heq : sys12_10.leviGraph = sys12_10.tonnetzGraph := by
    ext u v
    cases u <;> cases v
    · simp
    · exact h _ _
    · exact h _ _
    · simp
  refine ⟨heq, ?_⟩
  intro u
  have hd : sys12_10.tonnetzGraph.degree u = 3 := by revert u; decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd ⊢
  rw [← hd]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, heq]

private lemma tonnetzIso_not_12 {S₁ S₂ : HarmonicSystem 12}
    (h1 : S₁.t ≠ 0) (h2 : -S₁.s ≠ 0) (h3 : S₁.t ≠ -S₁.s)
    (h1' : S₂.t ≠ 0) (h2' : -S₂.s ≠ 0) (h3' : S₂.t ≠ -S₂.s)
    (k : ℕ) (hne : walkCountList3 S₁ k (Sum.inl 0) (Sum.inl 0) ≠
      walkCountList3 S₂ k (Sum.inl 0) (Sum.inl 0)) :
    ¬ Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph) := by
  intro hneIso
  obtain ⟨ψ, h0⟩ := exists_tonnetzIso_map_zero hneIso
  have heq := walkCountGraph_iso ψ k (Sum.inl 0) (Sum.inl 0)
  rw [h0, walkCountList3_eq_walkCountGraph S₁ h1 h2 h3,
    walkCountList3_eq_walkCountGraph S₂ h1' h2' h3'] at heq
  exact hne heq.symm

private def hasDist5Walk9 (S : HarmonicSystem 12) (v : ZMod 12 ⊕ ZMod 12) : Bool :=
  (List.range 5).all (fun k ↦ walkCountList3 S k (Sum.inl 0) v == 0) &&
    (walkCountList3 S 5 (Sum.inl 0) v == 9)

private lemma hasDist5Walk9_iff (S : HarmonicSystem 12) (v : ZMod 12 ⊕ ZMod 12) :
    hasDist5Walk9 S v = true ↔
      (∀ k ≤ 4, walkCountList3 S k (Sum.inl 0) v = 0) ∧
        walkCountList3 S 5 (Sum.inl 0) v = 9 := by
  simp only [hasDist5Walk9, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, Nat.lt_succ_iff]

private lemma sys43_not_tonnetzIso_sys14 :
    ¬ Nonempty (sys43.tonnetzGraph ≃g sys14_12.tonnetzGraph) := by
  intro hneIso
  obtain ⟨ψ, h0⟩ := exists_tonnetzIso_map_zero hneIso
  have h43 : hasDist5Walk9 sys43 (Sum.inr 10) = true := by decide
  have h14 : ∀ w : ZMod 12 ⊕ ZMod 12, hasDist5Walk9 sys14_12 w = false := by decide
  have hpred : hasDist5Walk9 sys14_12 (ψ (Sum.inr 10)) = true := by
    rw [hasDist5Walk9_iff]
    have h43' := (hasDist5Walk9_iff sys43 (Sum.inr 10)).mp h43
    have heq : ∀ k, walkCountList3 sys14_12 k (Sum.inl 0) (ψ (Sum.inr 10)) =
        walkCountList3 sys43 k (Sum.inl 0) (Sum.inr 10) := by
      intro k
      calc walkCountList3 sys14_12 k (Sum.inl 0) (ψ (Sum.inr 10))
          = walkCountGraph sys14_12.tonnetzGraph k (Sum.inl 0) (ψ (Sum.inr 10)) :=
            (walkCountList3_eq_walkCountGraph sys14_12 (by decide) (by decide)
              (by decide) _ _ _).symm
        _ = walkCountGraph sys14_12.tonnetzGraph k (ψ (Sum.inl 0)) (ψ (Sum.inr 10)) := by
            rw [h0]
        _ = walkCountGraph sys43.tonnetzGraph k (Sum.inl 0) (Sum.inr 10) :=
            walkCountGraph_iso ψ k (Sum.inl 0) (Sum.inr 10)
        _ = walkCountList3 sys43 k (Sum.inl 0) (Sum.inr 10) :=
            walkCountList3_eq_walkCountGraph sys43 (by decide) (by decide) (by decide) _ _ _
    exact ⟨fun k hk ↦ (heq k).trans (h43'.1 k hk), (heq 5).trans h43'.2⟩
  have hbad := h14 (ψ (Sum.inr 10))
  rw [hpred] at hbad
  contradiction

private lemma reps12_tonnetz_not_iso {R₁ R₂ : HarmonicSystem 12}
    (h1 : R₁ = sys43 ∨ R₁ = sys14_12 ∨ R₁ = sys23_12 ∨ R₁ = sys16_12)
    (h2 : R₂ = sys43 ∨ R₂ = sys14_12 ∨ R₂ = sys23_12 ∨ R₂ = sys16_12)
    (hne : R₁ ≠ R₂) :
    ¬ Nonempty (R₁.tonnetzGraph ≃g R₂.tonnetzGraph) := by
  have n43_16 : ¬ Nonempty (sys43.tonnetzGraph ≃g sys16_12.tonnetzGraph) :=
    tonnetzIso_not_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4
      (by decide)
  have n14_16 : ¬ Nonempty (sys14_12.tonnetzGraph ≃g sys16_12.tonnetzGraph) :=
    tonnetzIso_not_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4
      (by decide)
  have n23_16 : ¬ Nonempty (sys23_12.tonnetzGraph ≃g sys16_12.tonnetzGraph) :=
    tonnetzIso_not_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4
      (by decide)
  have n43_23 : ¬ Nonempty (sys43.tonnetzGraph ≃g sys23_12.tonnetzGraph) :=
    tonnetzIso_not_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 6
      (by decide)
  have n14_23 : ¬ Nonempty (sys14_12.tonnetzGraph ≃g sys23_12.tonnetzGraph) :=
    tonnetzIso_not_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 6
      (by decide)
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  · contradiction
  · exact sys43_not_tonnetzIso_sys14
  · exact n43_23
  · exact n43_16
  · intro ⟨ψ⟩; exact sys43_not_tonnetzIso_sys14 ⟨ψ.symm⟩
  · contradiction
  · exact n14_23
  · exact n14_16
  · intro ⟨ψ⟩; exact n43_23 ⟨ψ.symm⟩
  · intro ⟨ψ⟩; exact n14_23 ⟨ψ.symm⟩
  · contradiction
  · exact n23_16
  · intro ⟨ψ⟩; exact n43_16 ⟨ψ.symm⟩
  · intro ⟨ψ⟩; exact n14_16 ⟨ψ.symm⟩
  · intro ⟨ψ⟩; exact n23_16 ⟨ψ.symm⟩
  · contradiction

private lemma reps12_levi_not_iso {R₁ R₂ : HarmonicSystem 12}
    (h1 : R₁ = sys43 ∨ R₁ = sys14_12 ∨ R₁ = sys23_12 ∨ R₁ = sys16_12)
    (h2 : R₂ = sys43 ∨ R₂ = sys14_12 ∨ R₂ = sys23_12 ∨ R₂ = sys16_12)
    (hne : R₁ ≠ R₂) :
    ¬ Nonempty (R₁.leviGraph ≃g R₂.leviGraph) := by
  intro ⟨ψ⟩
  have deg_not_iso : ∀ {A B : HarmonicSystem 12},
      A.leviGraph.IsRegularOfDegree 3 → B.leviGraph.IsRegularOfDegree 4 →
      (A.leviGraph ≃g B.leviGraph) → False := by
    intro A B h3 h4 φ
    have hd := φ.degree_eq (Sum.inl 0)
    rw [h3 (Sum.inl 0), h4 (φ (Sum.inl 0))] at hd
    omega
  have to_tonnetz : ∀ {A B : HarmonicSystem 12},
      A.leviGraph = A.tonnetzGraph → B.leviGraph = B.tonnetzGraph →
      (A.leviGraph ≃g B.leviGraph) → (A.tonnetzGraph ≃g B.tonnetzGraph) := by
    intro A B ha hb φ
    exact ⟨φ.toEquiv, fun {u v} ↦ by rw [← ha, ← hb]; exact φ.map_rel_iff⟩
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  · exact hne rfl
  · exact sys43_not_tonnetzIso_sys14 ⟨to_tonnetz sys43_leviGraph_eq_tonnetzGraph.1
      sys14_12_leviGraph_eq_tonnetzGraph.1 ψ⟩
  · exact reps12_tonnetz_not_iso (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
      ⟨to_tonnetz sys43_leviGraph_eq_tonnetzGraph.1 sys23_12_leviGraph_eq_tonnetzGraph.1 ψ⟩
  · exact deg_not_iso sys43_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ
  · exact sys43_not_tonnetzIso_sys14 ⟨(to_tonnetz sys14_12_leviGraph_eq_tonnetzGraph.1
      sys43_leviGraph_eq_tonnetzGraph.1 ψ).symm⟩
  · exact hne rfl
  · exact reps12_tonnetz_not_iso (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
      ⟨to_tonnetz sys14_12_leviGraph_eq_tonnetzGraph.1 sys23_12_leviGraph_eq_tonnetzGraph.1 ψ⟩
  · exact deg_not_iso sys14_12_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ
  · exact reps12_tonnetz_not_iso (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
      ⟨(to_tonnetz sys23_12_leviGraph_eq_tonnetzGraph.1
        sys43_leviGraph_eq_tonnetzGraph.1 ψ).symm⟩
  · exact reps12_tonnetz_not_iso (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
      ⟨(to_tonnetz sys23_12_leviGraph_eq_tonnetzGraph.1
        sys14_12_leviGraph_eq_tonnetzGraph.1 ψ).symm⟩
  · exact hne rfl
  · exact deg_not_iso sys23_12_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ
  · exact deg_not_iso sys43_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ.symm
  · exact deg_not_iso sys14_12_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ.symm
  · exact deg_not_iso sys23_12_leviGraph_eq_tonnetzGraph.2 sys16_12_leviGraph_four_regular ψ.symm
  · exact hne rfl

private lemma sys65_not_tonnetzIso_sys12_10 :
    ¬ Nonempty (sys65.tonnetzGraph ≃g sys12_10.tonnetzGraph) := by
  intro hneIso
  obtain ⟨ψ, h0⟩ := exists_tonnetzIso_map_zero hneIso
  have heq := walkCountGraph_iso ψ 4 (Sum.inl 0) (Sum.inl 0)
  rw [h0, walkCountList3_eq_walkCountGraph sys65 (by decide) (by decide) (by decide),
    walkCountList3_eq_walkCountGraph sys12_10 (by decide) (by decide) (by decide)] at heq
  have h65 : walkCountList3 sys65 4 (Sum.inl 0) (Sum.inl 0) = 17 := by decide
  have h12 : walkCountList3 sys12_10 4 (Sum.inl 0) (Sum.inl 0) = 15 := by decide
  omega

private lemma sys65_not_leviIso_sys12_10 :
    ¬ Nonempty (sys65.leviGraph ≃g sys12_10.leviGraph) := by
  intro ⟨ψ⟩
  have h4 := (tenTET_leviGraph_four_regular sys65 (by decide)).1
  have h3 := sys12_10_leviGraph_eq_tonnetzGraph.2
  have hd := ψ.degree_eq (Sum.inl 0)
  rw [h4 (Sum.inl 0), h3 (ψ (Sum.inl 0))] at hd
  omega

end GraphInvariantSeparation

section Theorem4OrbitCharacterization

/-- **Theorem 4 in 12-TET (`leviGraph` version):** Across all valid, non-degenerate harmonic
systems `S₁, S₂` in `ZMod 12`, abstract Levi graph isomorphism coincides with affine note-induced
equivalence `AreAffineEquivalent S₁ S₂`. -/
theorem orbit_iff_leviGraphIso_12 {S₁ S₂ : HarmonicSystem 12}
    (h1 : S₁.IsValid ∧ S₁.IsNondegenerate) (h2 : S₂.IsValid ∧ S₂.IsNondegenerate) :
    Nonempty (S₁.leviGraph ≃g S₂.leviGraph) ↔ AreAffineEquivalent S₁ S₂ := by
  rw [valid_nondegenerate_12_exhaust] at h1 h2
  obtain ⟨R₁, hR₁, haff₁, hton₁⟩ := equiv_rep_of_mem12 h1
  obtain ⟨R₂, hR₂, haff₂, hton₂⟩ := equiv_rep_of_mem12 h2
  constructor
  · intro ⟨ψ⟩
    obtain ⟨φ₁⟩ := leviGraphIso_of_areAffineEquivalent haff₁
    obtain ⟨φ₂⟩ := leviGraphIso_of_areAffineEquivalent haff₂
    have hRiso : Nonempty (R₁.leviGraph ≃g R₂.leviGraph) := ⟨(φ₁.symm.trans ψ).trans φ₂⟩
    have hReq : R₁ = R₂ := by
      by_contra hne
      exact reps12_levi_not_iso hR₁ hR₂ hne hRiso
    subst hReq
    exact areAffineEquivalent_trans haff₁ (areAffineEquivalent_symm haff₂)
  · exact leviGraphIso_of_areAffineEquivalent

/-- **Theorem 4 in 12-TET (`tonnetzGraph` version):** Across all valid, non-degenerate harmonic
systems `S₁, S₂` in `ZMod 12`, abstract Tonnetz graph isomorphism also coincides with affine
note-induced equivalence `AreAffineEquivalent S₁ S₂`. -/
theorem orbit_iff_tonnetzGraphIso_12 {S₁ S₂ : HarmonicSystem 12}
    (h1 : S₁.IsValid ∧ S₁.IsNondegenerate) (h2 : S₂.IsValid ∧ S₂.IsNondegenerate) :
    Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph) ↔ AreAffineEquivalent S₁ S₂ := by
  rw [valid_nondegenerate_12_exhaust] at h1 h2
  obtain ⟨R₁, hR₁, haff₁, ⟨φ₁⟩⟩ := equiv_rep_of_mem12 h1
  obtain ⟨R₂, hR₂, haff₂, ⟨φ₂⟩⟩ := equiv_rep_of_mem12 h2
  constructor
  · intro ⟨ψ⟩
    have hRiso : Nonempty (R₁.tonnetzGraph ≃g R₂.tonnetzGraph) := ⟨(φ₁.symm.trans ψ).trans φ₂⟩
    have hReq : R₁ = R₂ := by
      by_contra hne
      exact reps12_tonnetz_not_iso hR₁ hR₂ hne hRiso
    subst hReq
    exact areAffineEquivalent_trans haff₁ (areAffineEquivalent_symm haff₂)
  · intro haff
    obtain ⟨ψ⟩ := leviGraphIso_of_areAffineEquivalent haff
    obtain ⟨η₁⟩ := leviGraphIso_of_areAffineEquivalent haff₁
    obtain ⟨η₂⟩ := leviGraphIso_of_areAffineEquivalent haff₂
    have hRiso : Nonempty (R₁.leviGraph ≃g R₂.leviGraph) := ⟨(η₁.symm.trans ψ).trans η₂⟩
    have hReq : R₁ = R₂ := by
      by_contra hne
      exact reps12_levi_not_iso hR₁ hR₂ hne hRiso
    subst hReq
    exact ⟨φ₁.trans φ₂.symm⟩

/-- **Theorem 4 in 10-TET (`leviGraph` version):** Across all valid, non-degenerate harmonic
systems `S₁, S₂` in `ZMod 10`, abstract Levi graph isomorphism coincides with affine note-induced
equivalence `AreAffineEquivalent S₁ S₂`. -/
theorem orbit_iff_leviGraphIso_10 {S₁ S₂ : HarmonicSystem 10}
    (h1 : S₁.IsValid ∧ S₁.IsNondegenerate) (h2 : S₂.IsValid ∧ S₂.IsNondegenerate) :
    Nonempty (S₁.leviGraph ≃g S₂.leviGraph) ↔ AreAffineEquivalent S₁ S₂ := by
  rw [valid_nondegenerate_10_exhaust] at h1 h2
  obtain ⟨R₁, hR₁, haff₁, _⟩ := equiv_rep_of_mem10 h1
  obtain ⟨R₂, hR₂, haff₂, _⟩ := equiv_rep_of_mem10 h2
  constructor
  · intro ⟨ψ⟩
    obtain ⟨φ₁⟩ := leviGraphIso_of_areAffineEquivalent haff₁
    obtain ⟨φ₂⟩ := leviGraphIso_of_areAffineEquivalent haff₂
    have hRiso : Nonempty (R₁.leviGraph ≃g R₂.leviGraph) := ⟨(φ₁.symm.trans ψ).trans φ₂⟩
    have hReq : R₁ = R₂ := by
      rcases hR₁ with rfl | rfl <;> rcases hR₂ with rfl | rfl
      · rfl
      · exact False.elim (sys65_not_leviIso_sys12_10 hRiso)
      · exact False.elim (sys65_not_leviIso_sys12_10 ⟨hRiso.some.symm⟩)
      · rfl
    subst hReq
    exact areAffineEquivalent_trans haff₁ (areAffineEquivalent_symm haff₂)
  · exact leviGraphIso_of_areAffineEquivalent

/-- **Theorem 4 in 10-TET (`tonnetzGraph` version):** Across all valid, non-degenerate harmonic
systems `S₁, S₂` in `ZMod 10`, abstract Tonnetz graph isomorphism also coincides with affine
note-induced equivalence `AreAffineEquivalent S₁ S₂`. -/
theorem orbit_iff_tonnetzGraphIso_10 {S₁ S₂ : HarmonicSystem 10}
    (h1 : S₁.IsValid ∧ S₁.IsNondegenerate) (h2 : S₂.IsValid ∧ S₂.IsNondegenerate) :
    Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph) ↔ AreAffineEquivalent S₁ S₂ := by
  rw [valid_nondegenerate_10_exhaust] at h1 h2
  obtain ⟨R₁, hR₁, haff₁, ⟨φ₁⟩⟩ := equiv_rep_of_mem10 h1
  obtain ⟨R₂, hR₂, haff₂, ⟨φ₂⟩⟩ := equiv_rep_of_mem10 h2
  constructor
  · intro ⟨ψ⟩
    have hRiso : Nonempty (R₁.tonnetzGraph ≃g R₂.tonnetzGraph) := ⟨(φ₁.symm.trans ψ).trans φ₂⟩
    have hReq : R₁ = R₂ := by
      rcases hR₁ with rfl | rfl <;> rcases hR₂ with rfl | rfl
      · rfl
      · exact False.elim (sys65_not_tonnetzIso_sys12_10 hRiso)
      · exact False.elim (sys65_not_tonnetzIso_sys12_10 ⟨hRiso.some.symm⟩)
      · rfl
    subst hReq
    exact areAffineEquivalent_trans haff₁ (areAffineEquivalent_symm haff₂)
  · intro haff
    obtain ⟨ψ⟩ := leviGraphIso_of_areAffineEquivalent haff
    obtain ⟨η₁⟩ := leviGraphIso_of_areAffineEquivalent haff₁
    obtain ⟨η₂⟩ := leviGraphIso_of_areAffineEquivalent haff₂
    have hRiso : Nonempty (R₁.leviGraph ≃g R₂.leviGraph) := ⟨(η₁.symm.trans ψ).trans η₂⟩
    have hReq : R₁ = R₂ := by
      rcases hR₁ with rfl | rfl <;> rcases hR₂ with rfl | rfl
      · rfl
      · exact False.elim (sys65_not_leviIso_sys12_10 hRiso)
      · exact False.elim (sys65_not_leviIso_sys12_10 ⟨hRiso.some.symm⟩)
      · rfl
    subst hReq
    exact ⟨φ₁.trans φ₂.symm⟩

end Theorem4OrbitCharacterization

section Erratum4CounterexamplesAndRepair

/-- **Erratum #4 (Extra non-CRT orbits in 12-TET):** The valid, non-degenerate systems `(1, 4)`,
`(2, 3)`, and `(1, 6)` in `ZMod 12` are pairwise non-isomorphic and none of them is isomorphic (or
affine equivalent) to the CRT anchor `sys94` / `sys43`. Thus Theorem 4's second paragraph fails when
applied to arbitrary non-degenerate orbits rather than the anchor orbit. -/
theorem theorem4_extra_orbits_12 :
    (sys14_12.IsValid ∧ sys14_12.IsNondegenerate) ∧
    (sys23_12.IsValid ∧ sys23_12.IsNondegenerate) ∧
    (sys16_12.IsValid ∧ sys16_12.IsNondegenerate) ∧
    ¬ Nonempty (sys14_12.leviGraph ≃g sys94.leviGraph) ∧
    ¬ Nonempty (sys23_12.leviGraph ≃g sys94.leviGraph) ∧
    ¬ Nonempty (sys16_12.leviGraph ≃g sys94.leviGraph) ∧
    ¬ AreAffineEquivalent sys14_12 sys94 ∧
    ¬ AreAffineEquivalent sys23_12 sys94 ∧
    ¬ AreAffineEquivalent sys16_12 sys94 := by
  have v14 : sys14_12.IsValid ∧ sys14_12.IsNondegenerate :=
    (valid_nondegenerate_12_exhaust sys14_12).mpr (by decide)
  have v23 : sys23_12.IsValid ∧ sys23_12.IsNondegenerate :=
    (valid_nondegenerate_12_exhaust sys23_12).mpr (by decide)
  have v16 : sys16_12.IsValid ∧ sys16_12.IsNondegenerate :=
    (valid_nondegenerate_12_exhaust sys16_12).mpr (by decide)
  have v94 : sys94.IsValid ∧ sys94.IsNondegenerate :=
    (valid_nondegenerate_12_exhaust sys94).mpr (by decide)
  have h43_94 : Nonempty (sys43.leviGraph ≃g sys94.leviGraph) := theorem2_part2_43_to_94.2.2
  have ni14_43 : ¬ Nonempty (sys14_12.leviGraph ≃g sys43.leviGraph) :=
    reps12_levi_not_iso (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide)
  have ni23_43 : ¬ Nonempty (sys23_12.leviGraph ≃g sys43.leviGraph) :=
    reps12_levi_not_iso (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (by decide)
  have ni16_43 : ¬ Nonempty (sys16_12.leviGraph ≃g sys43.leviGraph) :=
    reps12_levi_not_iso (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (by decide)
  have ni14_94 : ¬ Nonempty (sys14_12.leviGraph ≃g sys94.leviGraph) := fun ⟨ψ⟩ ↦
    ni14_43 ⟨ψ.trans h43_94.some.symm⟩
  have ni23_94 : ¬ Nonempty (sys23_12.leviGraph ≃g sys94.leviGraph) := fun ⟨ψ⟩ ↦
    ni23_43 ⟨ψ.trans h43_94.some.symm⟩
  have ni16_94 : ¬ Nonempty (sys16_12.leviGraph ≃g sys94.leviGraph) := fun ⟨ψ⟩ ↦
    ni16_43 ⟨ψ.trans h43_94.some.symm⟩
  refine ⟨v14, v23, v16, ni14_94, ni23_94, ni16_94, ?_, ?_, ?_⟩
  · intro h; exact ni14_94 ((orbit_iff_leviGraphIso_12 v14 v94).mpr h)
  · intro h; exact ni23_94 ((orbit_iff_leviGraphIso_12 v23 v94).mpr h)
  · intro h; exact ni16_94 ((orbit_iff_leviGraphIso_12 v16 v94).mpr h)

/-- **Erratum #4 (Extra non-CRT orbit in 10-TET):** The valid, non-degenerate system `(1, 2)` in
`ZMod 10` is not isomorphic (or affine equivalent) to the CRT anchor `sys65`. -/
theorem theorem4_extra_orbits_10 :
    (sys12_10.IsValid ∧ sys12_10.IsNondegenerate) ∧
    ¬ Nonempty (sys12_10.leviGraph ≃g sys65.leviGraph) ∧
    ¬ Nonempty (sys12_10.tonnetzGraph ≃g sys65.tonnetzGraph) ∧
    ¬ AreAffineEquivalent sys12_10 sys65 := by
  have v12 : sys12_10.IsValid ∧ sys12_10.IsNondegenerate :=
    (valid_nondegenerate_10_exhaust sys12_10).mpr (by decide)
  have v65 : sys65.IsValid ∧ sys65.IsNondegenerate :=
    (valid_nondegenerate_10_exhaust sys65).mpr (by decide)
  have ni_levi : ¬ Nonempty (sys12_10.leviGraph ≃g sys65.leviGraph) := fun ⟨ψ⟩ ↦
    sys65_not_leviIso_sys12_10 ⟨ψ.symm⟩
  have ni_ton : ¬ Nonempty (sys12_10.tonnetzGraph ≃g sys65.tonnetzGraph) := fun ⟨ψ⟩ ↦
    sys65_not_tonnetzIso_sys12_10 ⟨ψ.symm⟩
  exact ⟨v12, ni_levi, ni_ton, fun h ↦ ni_levi ((orbit_iff_leviGraphIso_10 v12 v65).mpr h)⟩

/-- **Sharp Repair for Theorem 4:** In `ZMod 12`, a valid non-degenerate system lies in the
topological orbit of `sys43` iff it lies in the affine orbit of the CRT anchor `sys94` (`8`
systems: `quartet12` and its `(t, s) ↔ (s, t)` duals), and in `ZMod 10`, a valid non-degenerate
system lies in the topological orbit of `sys65` iff it lies in the `8`-element affine orbit of
`sys65` (with `quartet10` forming its `s = 5` / root-preserving `M_k ↦ M_{ak}` slice). -/
theorem theorem4_sharp_anchor_orbit :
    (∀ S : HarmonicSystem 12, (S.IsValid ∧ S.IsNondegenerate) →
      (Nonempty (S.leviGraph ≃g sys43.leviGraph) ↔ AreAffineEquivalent S sys94)) ∧
    (∀ S : HarmonicSystem 10, (S.IsValid ∧ S.IsNondegenerate) →
      (Nonempty (S.leviGraph ≃g sys65.leviGraph) ↔ AreAffineEquivalent S sys65)) := by
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · have h94 := orbit_iff_leviGraphIso_12 hS
      ((valid_nondegenerate_12_exhaust sys94).mpr (by decide))
    constructor
    · intro h
      exact h94.mp ⟨h.some.trans iso43To94⟩
    · intro h
      exact ⟨(h94.mpr h).some.trans iso43To94.symm⟩
  · exact orbit_iff_leviGraphIso_10 hS ((valid_nondegenerate_10_exhaust sys65).mpr (by decide))

end Erratum4CounterexamplesAndRepair

end Papers.arxiv_2605_25649
