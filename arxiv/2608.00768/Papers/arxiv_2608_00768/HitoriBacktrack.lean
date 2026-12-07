module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Zandomeneghi, Rainhard Dieter
   Findling, Marc Kurz, "Taming the Search Space: Solving and Generating Hitori and Binairo
   Puzzles", arXiv:2608.00768, https://arxiv.org/abs/2608.00768. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00768.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-!
# Backtracking-Based Hitori Solver, Constraint Propagation, and Connectivity Optimizations

This module formalizes the backtracking-based Hitori solver and every Hitori optimization and
heuristic described in Section 4.2 (`main.tex:209-255`) of Lukas Zandomeneghi, Rainhard Dieter
Findling, and Marc Kurz, *Taming the Search Space: Solving and Generating Hitori and Binairo
Puzzles* (`arXiv:2608.00768`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».HitoriPartial`, `Papers.«arxiv-2608.00768».HitoriExtends`,
  `Papers.«arxiv-2608.00768».HitoriRefines`: partial assignments ("gray / white / black";
  `main.tex:105, 211`).
- `Papers.«arxiv-2608.00768».HitoriDupCounts`: incremental row/column white-value occurrence table
  for `FastDup` (`main.tex:228-231`).
- `Papers.«arxiv-2608.00768».hitoriPropagate`: deterministic fixed-point constraint propagator
  for `Propagation` (`main.tex:223-226`).
- `Papers.«arxiv-2608.00768».HitoriSufficientConnected`: lightweight necessary connectivity
  invariant for `SufficientConnected` (`main.tex:248-251`).
- `Papers.«arxiv-2608.00768».HitoriVarHeuristic`, `Papers.«arxiv-2608.00768».HitoriValOrder`,
  `Papers.«arxiv-2608.00768».whiteFirstOrder`, `Papers.«arxiv-2608.00768».HitoriSoundPruner`,
  `Papers.«arxiv-2608.00768».hitoriBacktrack`: parameterized backtracking solver supporting
  arbitrary variable selection (`CellScore`), value ordering (`WhiteFirst`), and composable
  optimization subsets (`main.tex:233-241, 330`).

## Main results

- `Papers.«arxiv-2608.00768».hitoriPropAdj_sound`,
  `Papers.«arxiv-2608.00768».hitoriPropDup_sound`,
  `Papers.«arxiv-2608.00768».hitoriPropSandwich_sound`,
  `Papers.«arxiv-2608.00768».hitoriPropPairIsol_sound`,
  `Papers.«arxiv-2608.00768».hitoriPropagate_sound`: soundness of all Hitori propagation rules.
- `Papers.«arxiv-2608.00768».fastDup_canAssignWhite_iff`: exact equivalence of `FastDup`
  incremental counting with full-grid duplicate validation.
- `Papers.«arxiv-2608.00768».fastSufficientConnected_iff` and
  `Papers.«arxiv-2608.00768».skipConnected_ring_sound`: localized connectivity equivalence
  (`FastSufficientConnected`) and local non-cut-vertex sufficiency (`SkipConnected`).
- `Papers.«arxiv-2608.00768».sufficientConnected_necessary`: necessity of `SufficientConnected`.
- `Papers.«arxiv-2608.00768».hitoriBacktrack_sound`,
  `Papers.«arxiv-2608.00768».hitoriBacktrack_complete`,
  `Papers.«arxiv-2608.00768».hitoriBacktrack_pruned_nodes_le`: soundness, completeness across all
  heuristics/optimizations, and search-node reduction under sound pruning.
-/

public section

namespace Papers.arxiv_2608_00768

open SimpleGraph

/-! ### Partial Assignments and Basic Operations (`main.tex:105, 211`) -/

/-- Opposite Hitori cell color (`white ↔ black`). -/
@[expose] def HitoriColor.flip : HitoriColor → HitoriColor
  | .white => .black
  | .black => .white

@[simp] theorem HitoriColor.flip_white : HitoriColor.white.flip = .black := rfl

@[simp] theorem HitoriColor.flip_black : HitoriColor.black.flip = .white := rfl

@[simp] theorem HitoriColor.flip_flip (c : HitoriColor) : c.flip.flip = c := by
  cases c <;> rfl

/-- A partial Hitori assignment mapping each cell to `none` (gray / undecided) or
`some c` (`white` or `black`; `main.tex:105, 211`). -/
abbrev HitoriPartial (n : ℕ) : Type :=
  Fin n × Fin n → Option HitoriColor

/-- Empty initial partial assignment (all cells uncolored / gray). -/
@[expose] def hitoriEmptyPartial (n : ℕ) : HitoriPartial n :=
  fun _ ↦ none

/-- Update a partial Hitori assignment by assigning `col` to cell `u`. -/
@[expose] def hitoriAssign {n : ℕ} (p : HitoriPartial n) (u : Fin n × Fin n)
    (col : HitoriColor) : HitoriPartial n :=
  Function.update p u (some col)

/-- A total coloring `sol` extends partial assignment `p` if it agrees on all assigned cells. -/
def HitoriExtends {n : ℕ} (p : HitoriPartial n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  ∀ c v, p c = some v → sol c = v

/-- Characterization of `HitoriExtends`. -/
theorem hitoriExtends_iff {n : ℕ} {p : HitoriPartial n} {sol : Fin n × Fin n → HitoriColor} :
    HitoriExtends p sol ↔ ∀ c v, p c = some v → sol c = v :=
  Iff.rfl

/-- Partial assignment `p₂` refines `p₁` if every cell assigned in `p₁` keeps the same color in
`p₂`. -/
def HitoriRefines {n : ℕ} (p₁ p₂ : HitoriPartial n) : Prop :=
  ∀ c v, p₁ c = some v → p₂ c = some v

/-- Characterization of `HitoriRefines`. -/
theorem hitoriRefines_iff {n : ℕ} {p₁ p₂ : HitoriPartial n} :
    HitoriRefines p₁ p₂ ↔ ∀ c v, p₁ c = some v → p₂ c = some v :=
  Iff.rfl

/-- Number of currently unassigned (gray) cells in a partial Hitori assignment. -/
@[expose] def hitoriUnassignedCount {n : ℕ} (p : HitoriPartial n) : ℕ :=
  (Finset.univ.filter fun c : Fin n × Fin n ↦ p c = none).card

theorem hitoriExtends_empty {n : ℕ} (sol : Fin n × Fin n → HitoriColor) :
    HitoriExtends (hitoriEmptyPartial n) sol := by
  intro c v h
  simp [hitoriEmptyPartial] at h

theorem hitoriRefines_refl {n : ℕ} (p : HitoriPartial n) : HitoriRefines p p :=
  fun _ _ h ↦ h

theorem hitoriRefines_trans {n : ℕ} {p₁ p₂ p₃ : HitoriPartial n}
    (h12 : HitoriRefines p₁ p₂) (h23 : HitoriRefines p₂ p₃) : HitoriRefines p₁ p₃ :=
  fun c v h ↦ h23 c v (h12 c v h)

theorem hitoriExtends_of_refines {n : ℕ} {p₁ p₂ : HitoriPartial n}
    {sol : Fin n × Fin n → HitoriColor} (href : HitoriRefines p₁ p₂)
    (hext : HitoriExtends p₂ sol) : HitoriExtends p₁ sol :=
  fun c v h ↦ hext c v (href c v h)

theorem hitoriUnassignedCount_le_of_refines {n : ℕ} {p₁ p₂ : HitoriPartial n}
    (href : HitoriRefines p₁ p₂) : hitoriUnassignedCount p₂ ≤ hitoriUnassignedCount p₁ := by
  unfold hitoriUnassignedCount
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  cases h : p₁ c with
  | none => rfl
  | some v =>
    have h2 := href c v h
    rw [hc] at h2
    cases h2

theorem hitoriUnassignedCount_le_sq {n : ℕ} (p : HitoriPartial n) :
    hitoriUnassignedCount p ≤ n * n := by
  calc
    hitoriUnassignedCount p ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n * n := by simp

theorem hitoriUnassignedCount_assign_lt {n : ℕ} {p : HitoriPartial n} {u : Fin n × Fin n}
    (hu : p u = none) (col : HitoriColor) :
    hitoriUnassignedCount (hitoriAssign p u col) < hitoriUnassignedCount p := by
  unfold hitoriUnassignedCount
  refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_cases hcu : c = u
    · subst hcu; simp [hitoriAssign] at hc
    · simp only [hitoriAssign, Function.update_of_ne hcu] at hc
      exact hc
  · have hu_mem : u ∈ Finset.univ.filter fun c : Fin n × Fin n ↦ p c = none := by
      simp [hu]
    have hu' := hsub hu_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    simp [hitoriAssign] at hu'

theorem hitoriExtends_assign_iff {n : ℕ} {p : HitoriPartial n} {u : Fin n × Fin n}
    {col : HitoriColor} {sol : Fin n × Fin n → HitoriColor} (hu : p u = none) :
    HitoriExtends (hitoriAssign p u col) sol ↔ HitoriExtends p sol ∧ sol u = col := by
  rw [hitoriExtends_iff, hitoriExtends_iff]
  constructor
  · intro h
    refine ⟨fun c v hc ↦ ?_, h u col (by simp [hitoriAssign])⟩
    have hne : c ≠ u := fun heq ↦ by subst heq; rw [hu] at hc; cases hc
    exact h c v (by simp [hitoriAssign, hne, hc])
  · rintro ⟨hp, hsu⟩ c v hc
    by_cases hcu : c = u
    · subst hcu
      simp only [hitoriAssign, Function.update_self, Option.some.injEq] at hc
      exact hc ▸ hsu
    · simp only [hitoriAssign, Function.update_of_ne hcu] at hc
      exact hp c v hc

/-! ### Partial Consistency and `FastDup` Incremental Duplicate Counting (`main.tex:228-231`) -/

/-- Partial duplicate constraint: no two already-white cells in the same row or column share a
number. -/
def HitoriPartialNoDup {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) : Prop :=
  (∀ (r c₁ c₂ : Fin n), c₁ ≠ c₂ → p (r, c₁) = some .white → p (r, c₂) = some .white →
    P.grid (r, c₁) ≠ P.grid (r, c₂)) ∧
  (∀ (c r₁ r₂ : Fin n), r₁ ≠ r₂ → p (r₁, c) = some .white → p (r₂, c) = some .white →
    P.grid (r₁, c) ≠ P.grid (r₂, c))

/-- Partial non-adjacency constraint: no two orthogonally adjacent cells are both assigned black.
-/
def HitoriPartialNoAdjBlack {n : ℕ} (p : HitoriPartial n) : Prop :=
  ∀ u v : Fin n × Fin n, (gridGraph n).Adj u v → ¬(p u = some .black ∧ p v = some .black)

/-- Combined local partial consistency for Hitori. -/
def HitoriPartialConsistent {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) : Prop :=
  HitoriPartialNoDup P p ∧ HitoriPartialNoAdjBlack p

/-- Characterization of `HitoriPartialNoDup`. -/
theorem hitoriPartialNoDup_iff {n : ℕ} {P : HitoriPuzzle n} {p : HitoriPartial n} :
    HitoriPartialNoDup P p ↔
      (∀ (r c₁ c₂ : Fin n), c₁ ≠ c₂ → p (r, c₁) = some .white → p (r, c₂) = some .white →
        P.grid (r, c₁) ≠ P.grid (r, c₂)) ∧
      (∀ (c r₁ r₂ : Fin n), r₁ ≠ r₂ → p (r₁, c) = some .white → p (r₂, c) = some .white →
        P.grid (r₁, c) ≠ P.grid (r₂, c)) :=
  Iff.rfl

/-- Characterization of `HitoriPartialNoAdjBlack`. -/
theorem hitoriPartialNoAdjBlack_iff {n : ℕ} {p : HitoriPartial n} :
    HitoriPartialNoAdjBlack p ↔
      ∀ u v : Fin n × Fin n, (gridGraph n).Adj u v → ¬(p u = some .black ∧ p v = some .black) :=
  Iff.rfl

/-- Characterization of `HitoriPartialConsistent`. -/
theorem hitoriPartialConsistent_iff {n : ℕ} {P : HitoriPuzzle n} {p : HitoriPartial n} :
    HitoriPartialConsistent P p ↔ HitoriPartialNoDup P p ∧ HitoriPartialNoAdjBlack p :=
  Iff.rfl

instance instDecidableHitoriPartialNoDup {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) :
    Decidable (HitoriPartialNoDup P p) :=
  decidable_of_iff' _ hitoriPartialNoDup_iff

instance instDecidableHitoriPartialNoAdjBlack {n : ℕ} (p : HitoriPartial n) :
    Decidable (HitoriPartialNoAdjBlack p) :=
  decidable_of_iff' _ hitoriPartialNoAdjBlack_iff

instance instDecidableHitoriPartialConsistent {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) :
    Decidable (HitoriPartialConsistent P p) :=
  decidable_of_iff' _ hitoriPartialConsistent_iff

/-- Any partial assignment admitting a valid Hitori solution is partially consistent. -/
theorem hitoriPartialConsistent_of_extends {n : ℕ} {P : HitoriPuzzle n} {p : HitoriPartial n}
    {sol : Fin n × Fin n → HitoriColor} (hsol : IsHitoriSolution P sol)
    (hext : HitoriExtends p sol) : HitoriPartialConsistent P p := by
  rcases isHitoriSolution_iff.mp hsol with ⟨hpre, _⟩
  rcases isHitoriPreSolution_iff.mp hpre with ⟨hdup, hadj⟩
  rcases hitoriNoDup_iff.mp hdup with ⟨hrow, hcol⟩
  refine ⟨⟨fun r c₁ c₂ hne h₁ h₂ ↦
    hitoriNoRowDup_iff.mp hrow r c₁ c₂ hne (hext _ _ h₁) (hext _ _ h₂),
    fun c r₁ r₂ hne h₁ h₂ ↦
    hitoriNoColDup_iff.mp hcol c r₁ r₂ hne (hext _ _ h₁) (hext _ _ h₂)⟩,
    fun u v huv ⟨hu, hv⟩ ↦
    hitoriNoAdjBlack_iff.mp hadj u v huv ⟨hext _ _ hu, hext _ _ hv⟩⟩

/-- Incremental white-value occurrence count tables for `FastDup` (`main.tex:228-231`). -/
@[ext] structure HitoriDupCounts (n : ℕ) : Type where
  /-- Number of currently white cells in row `r` carrying label `v`. -/
  rowWhiteCount : Fin n → ℕ → ℕ
  /-- Number of currently white cells in column `c` carrying label `v`. -/
  colWhiteCount : Fin n → ℕ → ℕ

/-- Zero-initialized occurrence count table corresponding to `hitoriEmptyPartial n`. -/
@[expose] def HitoriDupCounts.empty (n : ℕ) : HitoriDupCounts n where
  rowWhiteCount _ _ := 0
  colWhiteCount _ _ := 0

/-- Incremental `O(1)` update of `HitoriDupCounts` upon coloring cell `u` white
(`main.tex:228-231`). -/
@[expose] def HitoriDupCounts.updateWhite {n : ℕ} (cnt : HitoriDupCounts n)
    (P : HitoriPuzzle n) (u : Fin n × Fin n) : HitoriDupCounts n where
  rowWhiteCount r v := if r = u.1 ∧ v = P.grid u then cnt.rowWhiteCount r v + 1
    else cnt.rowWhiteCount r v
  colWhiteCount c v := if c = u.2 ∧ v = P.grid u then cnt.colWhiteCount c v + 1
    else cnt.colWhiteCount c v

/-- Invariant asserting that `cnt` accurately matches white-cell value multiplicities of `p`. -/
def HitoriDupCounts.Matches {n : ℕ} (cnt : HitoriDupCounts n) (P : HitoriPuzzle n)
    (p : HitoriPartial n) : Prop :=
  (∀ (r : Fin n) (v : ℕ), cnt.rowWhiteCount r v =
    (Finset.univ.filter fun c : Fin n ↦ p (r, c) = some .white ∧ P.grid (r, c) = v).card) ∧
  (∀ (c : Fin n) (v : ℕ), cnt.colWhiteCount c v =
    (Finset.univ.filter fun r : Fin n ↦ p (r, c) = some .white ∧ P.grid (r, c) = v).card)

/-- Characterization of `HitoriDupCounts.Matches`. -/
theorem HitoriDupCounts.matches_iff {n : ℕ} {cnt : HitoriDupCounts n}
    {P : HitoriPuzzle n} {p : HitoriPartial n} :
    cnt.Matches P p ↔
      (∀ (r : Fin n) (v : ℕ), cnt.rowWhiteCount r v =
        (Finset.univ.filter fun c : Fin n ↦ p (r, c) = some .white ∧ P.grid (r, c) = v).card) ∧
      (∀ (c : Fin n) (v : ℕ), cnt.colWhiteCount c v =
        (Finset.univ.filter fun r : Fin n ↦ p (r, c) = some .white ∧ P.grid (r, c) = v).card) :=
  Iff.rfl

/-- `HitoriDupCounts.empty` matches `hitoriEmptyPartial`. -/
theorem HitoriDupCounts.empty_matches {n : ℕ} (P : HitoriPuzzle n) :
    (HitoriDupCounts.empty n).Matches P (hitoriEmptyPartial n) := by
  refine ⟨fun r v ↦ ?_, fun c v ↦ ?_⟩ <;> simp [HitoriDupCounts.empty, hitoriEmptyPartial]

/-- Incremental `updateWhite` maintains `Matches` when assigning an unassigned cell `u` to white
(`main.tex:228-231`). -/
theorem HitoriDupCounts.updateWhite_matches {n : ℕ} {cnt : HitoriDupCounts n}
    {P : HitoriPuzzle n} {p : HitoriPartial n} (hm : cnt.Matches P p)
    {u : Fin n × Fin n} (hu : p u = none) :
    (cnt.updateWhite P u).Matches P (hitoriAssign p u .white) := by
  rcases u with ⟨ru, cu⟩
  refine ⟨fun r v ↦ ?_, fun c v ↦ ?_⟩
  · simp only [HitoriDupCounts.updateWhite]
    by_cases hrv : r = ru ∧ v = P.grid (ru, cu)
    · rcases hrv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hm.1]
      have hset : (Finset.univ.filter fun c : Fin n ↦
          hitoriAssign p (r, cu) .white (r, c) = some .white ∧
            P.grid (r, c) = P.grid (r, cu)) =
          insert cu (Finset.univ.filter fun c : Fin n ↦
            p (r, c) = some .white ∧ P.grid (r, c) = P.grid (r, cu)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hcu : c = cu
        · subst hcu; simp [hitoriAssign]
        · simp [hitoriAssign, hcu]
      have hnotmem : cu ∉ Finset.univ.filter fun c : Fin n ↦
          p (r, c) = some .white ∧ P.grid (r, c) = P.grid (r, cu) := by
        simp [hu]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    · simp only [hrv, ↓reduceIte, hm.1]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hEq : (r, c) = (ru, cu)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hv : P.grid (r, c) ≠ v := fun h ↦ hrv ⟨rfl, h.symm⟩
        simp [hv]
      · simp [hitoriAssign, Function.update_of_ne hEq]
  · simp only [HitoriDupCounts.updateWhite]
    by_cases hcv : c = cu ∧ v = P.grid (ru, cu)
    · rcases hcv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hm.2]
      have hset : (Finset.univ.filter fun r : Fin n ↦
          hitoriAssign p (ru, c) .white (r, c) = some .white ∧
            P.grid (r, c) = P.grid (ru, c)) =
          insert ru (Finset.univ.filter fun r : Fin n ↦
            p (r, c) = some .white ∧ P.grid (r, c) = P.grid (ru, c)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hru : r = ru
        · subst hru; simp [hitoriAssign]
        · simp [hitoriAssign, hru]
      have hnotmem : ru ∉ Finset.univ.filter fun r : Fin n ↦
          p (r, c) = some .white ∧ P.grid (r, c) = P.grid (ru, c) := by
        simp [hu]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    · simp only [hcv, ↓reduceIte, hm.2]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hEq : (r, c) = (ru, cu)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hv : P.grid (r, c) ≠ v := fun h ↦ hcv ⟨rfl, h.symm⟩
        simp [hv]
      · simp [hitoriAssign, Function.update_of_ne hEq]

/-- **`FastDup` exactness (`main.tex:228-231`)**: assuming `HitoriPartialNoDup P p` and
`cnt.Matches P p`, coloring unassigned cell `u` white preserves `HitoriPartialNoDup` if and only
if both row and column occurrence counts for `P.grid u` are currently `0`. -/
theorem fastDup_canAssignWhite_iff {n : ℕ} {P : HitoriPuzzle n} {p : HitoriPartial n}
    {cnt : HitoriDupCounts n} (hnd : HitoriPartialNoDup P p) (hm : cnt.Matches P p)
    {u : Fin n × Fin n} (hu : p u = none) :
    HitoriPartialNoDup P (hitoriAssign p u .white) ↔
      cnt.rowWhiteCount u.1 (P.grid u) = 0 ∧ cnt.colWhiteCount u.2 (P.grid u) = 0 := by
  rcases u with ⟨ru, cu⟩
  rw [hm.1 ru (P.grid (ru, cu)), hm.2 cu (P.grid (ru, cu)), Finset.card_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_imp_iff, not_and]
  rw [hitoriPartialNoDup_iff] at hnd ⊢
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun c hc heq ↦ ?_, fun r hr heq ↦ ?_⟩
    · have hne : c ≠ cu := fun h ↦ by subst h; rw [hu] at hc; cases hc
      have h1 : hitoriAssign p (ru, cu) .white (ru, c) = some .white := by
        simp [hitoriAssign, Function.update_of_ne (fun h ↦ hne (Prod.mk.inj h).2), hc]
      have h2 : hitoriAssign p (ru, cu) .white (ru, cu) = some .white := by simp [hitoriAssign]
      exact hrow ru c cu hne h1 h2 heq
    · have hne : r ≠ ru := fun h ↦ by subst h; rw [hu] at hr; cases hr
      have h1 : hitoriAssign p (ru, cu) .white (r, cu) = some .white := by
        simp [hitoriAssign, Function.update_of_ne (fun h ↦ hne (Prod.mk.inj h).1), hr]
      have h2 : hitoriAssign p (ru, cu) .white (ru, cu) = some .white := by simp [hitoriAssign]
      exact hcol cu r ru hne h1 h2 heq
  · rintro ⟨hrc, hcc⟩
    refine ⟨fun r c₁ c₂ hne h₁ h₂ ↦ ?_, fun c r₁ r₂ hne h₁ h₂ ↦ ?_⟩
    · by_cases he1 : (r, c₁) = (ru, cu)
      · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
        have hne2 : (r, c₂) ≠ (r, c₁) := fun h ↦ hne (Prod.mk.inj h).2.symm
        simp only [hitoriAssign, Function.update_of_ne hne2] at h₂
        exact fun heq ↦ hrc h₂ heq.symm
      · simp only [hitoriAssign, Function.update_of_ne he1] at h₁
        by_cases he2 : (r, c₂) = (ru, cu)
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          exact hrc h₁
        · simp only [hitoriAssign, Function.update_of_ne he2] at h₂
          exact hnd.1 r c₁ c₂ hne h₁ h₂
    · by_cases he1 : (r₁, c) = (ru, cu)
      · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
        have hne2 : (r₂, c) ≠ (r₁, c) := fun h ↦ hne (Prod.mk.inj h).1.symm
        simp only [hitoriAssign, Function.update_of_ne hne2] at h₂
        exact fun heq ↦ hcc h₂ heq.symm
      · simp only [hitoriAssign, Function.update_of_ne he1] at h₁
        by_cases he2 : (r₂, c) = (ru, cu)
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          exact hcc h₁
        · simp only [hitoriAssign, Function.update_of_ne he2] at h₂
          exact hnd.2 c r₁ r₂ hne h₁ h₂

/-! ### Deterministic Hitori Constraint Propagation (`Propagation`, `main.tex:223-226`) -/

/-- **Rule H1 (Adjacency forcing)**: any orthogonal neighbor of a black cell must be white. -/
theorem hitoriPropAdj_sound {n : ℕ} {P : HitoriPuzzle n} {sol : Fin n × Fin n → HitoriColor}
    (hsol : IsHitoriSolution P sol) {u v : Fin n × Fin n} (hadj : (gridGraph n).Adj u v)
    (hu : sol u = .black) : sol v = .white := by
  have hno := (isHitoriPreSolution_iff.mp (isHitoriSolution_iff.mp hsol).1).2
  cases hv : sol v with
  | white => rfl
  | black => exact False.elim (hitoriNoAdjBlack_iff.mp hno u v hadj ⟨hu, hv⟩)

/-- **Rule H2 (Duplicate forcing)**: any other cell in the same row or column carrying the same
number as a white cell must be black. -/
theorem hitoriPropDup_sound {n : ℕ} {P : HitoriPuzzle n} {sol : Fin n × Fin n → HitoriColor}
    (hsol : IsHitoriSolution P sol) {u v : Fin n × Fin n} (hne : u ≠ v)
    (halign : u.1 = v.1 ∨ u.2 = v.2) (hval : P.grid u = P.grid v) (hu : sol u = .white) :
    sol v = .black := by
  rcases hitoriNoDup_iff.mp (isHitoriPreSolution_iff.mp (isHitoriSolution_iff.mp hsol).1).1 with
    ⟨hrow, hcol⟩
  cases hv : sol v with
  | black => rfl
  | white =>
    exfalso
    rcases u with ⟨ru, cu⟩
    rcases v with ⟨rv, cv⟩
    rcases halign with rfl | rfl
    · have hcn : cu ≠ cv := fun h ↦ hne (by subst h; rfl)
      exact hitoriNoRowDup_iff.mp hrow ru cu cv hcn hu hv hval
    · have hrn : ru ≠ rv := fun h ↦ hne (by subst h; rfl)
      exact hitoriNoColDup_iff.mp hcol cu ru rv hrn hu hv hval

/-- **Rule H3 (Sandwich / A-B-A forcing)**: if `u` and `w` are distinct cells in the same row or
column with `P.grid u = P.grid w`, and both are orthogonally adjacent to `v`, then `v` must be
white. -/
theorem hitoriPropSandwich_sound {n : ℕ} {P : HitoriPuzzle n} {sol : Fin n × Fin n → HitoriColor}
    (hsol : IsHitoriSolution P sol) {u v w : Fin n × Fin n}
    (huw : u ≠ w) (halign : u.1 = w.1 ∨ u.2 = w.2) (hval : P.grid u = P.grid w)
    (hvu : (gridGraph n).Adj v u) (hvw : (gridGraph n).Adj v w) : sol v = .white := by
  cases hv : sol v with
  | white => rfl
  | black =>
    exfalso
    have hsu : sol u = .white := hitoriPropAdj_sound hsol hvu hv
    have hsw : sol w = .white := hitoriPropAdj_sound hsol hvw hv
    have hbw : sol w = .black := hitoriPropDup_sound hsol huw halign hval hsu
    rw [hsw] at hbw
    cases hbw

/-- **Rule H4 (Adjacent-pair isolation)**: if two orthogonally adjacent cells `u, v` share a
number, then any third cell `w` aligned with both and carrying the same number must be black. -/
theorem hitoriPropPairIsol_sound {n : ℕ} {P : HitoriPuzzle n} {sol : Fin n × Fin n → HitoriColor}
    (hsol : IsHitoriSolution P sol) {u v w : Fin n × Fin n}
    (huv : (gridGraph n).Adj u v) (hval_uv : P.grid u = P.grid v)
    (huw : u ≠ w) (hvw : v ≠ w)
    (halign_u : u.1 = w.1 ∨ u.2 = w.2) (halign_v : v.1 = w.1 ∨ v.2 = w.2)
    (hval_uw : P.grid u = P.grid w) : sol w = .black := by
  cases hu : sol u with
  | white => exact hitoriPropDup_sound hsol huw halign_u hval_uw hu
  | black =>
    have hv : sol v = .white := hitoriPropAdj_sound hsol huv hu
    exact hitoriPropDup_sound hsol hvw halign_v (hval_uv.symm.trans hval_uw) hv

/-- One deterministic propagation pass checking whether any unassigned cell is forced white by a
black neighbor (Rule H1) or forced black by a same-row/column white duplicate (Rule H2). Returns
`none` on immediate contradiction, `some (p', changed)` otherwise. -/
@[expose] def hitoriPropagateOneStep {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) :
    Option (HitoriPartial n × Bool) :=
  if !decide (HitoriPartialConsistent P p) then none
  else
    let forced := (allCells n).findSome? fun u ↦
      match p u with
      | some _ => none
      | none =>
        let mustWhite := (gridNeighbors n u).any fun v ↦ p v == some .black
        let mustBlack :=
          (rowCells n u.1).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u) ||
          (colCells n u.2).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u)
        if mustWhite && mustBlack then some (u, none)
        else if mustWhite then some (u, some .white)
        else if mustBlack then some (u, some .black)
        else none
    match forced with
    | none => some (p, false)
    | some (_, none) => none
    | some (u, some col) => some (hitoriAssign p u col, true)

/-- Iterated fixed-point Hitori constraint propagation (`main.tex:223-226`). -/
@[expose] def hitoriPropagateAux {n : ℕ} (P : HitoriPuzzle n) :
    ℕ → HitoriPartial n → Option (HitoriPartial n)
  | 0, p => if decide (HitoriPartialConsistent P p) then some p else none
  | fuel + 1, p =>
    match hitoriPropagateOneStep P p with
    | none => none
    | some (p', false) => some p'
    | some (p', true) => hitoriPropagateAux P fuel p'

/-- Full deterministic Hitori constraint propagation (`Propagation`, `main.tex:223-226`). -/
@[expose] def hitoriPropagate {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) :
    Option (HitoriPartial n) :=
  hitoriPropagateAux P (n * n) p

private theorem hitoriPropagateOneStep_spec {n : ℕ} (P : HitoriPuzzle n) (p : HitoriPartial n) :
    (∀ p' b, hitoriPropagateOneStep P p = some (p', b) → HitoriRefines p p') ∧
    (∀ sol, IsHitoriSolution P sol → HitoriExtends p sol →
      ∃ p' b, hitoriPropagateOneStep P p = some (p', b) ∧ HitoriExtends p' sol) := by
  unfold hitoriPropagateOneStep
  by_cases hcons : HitoriPartialConsistent P p
  · simp only [hcons, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set f : Fin n × Fin n → Option ((Fin n × Fin n) × Option HitoriColor) := fun u ↦
      match p u with
      | some _ => none
      | none =>
        let mustWhite := (gridNeighbors n u).any fun v ↦ p v == some .black
        let mustBlack :=
          (rowCells n u.1).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u) ||
          (colCells n u.2).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u)
        if mustWhite && mustBlack then some (u, none)
        else if mustWhite then some (u, some .white)
        else if mustBlack then some (u, some .black)
        else none
    cases hfind : (allCells n).findSome? f with
    | none =>
      refine ⟨fun p' b h ↦ ?_, fun sol _ hext ↦ ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact hitoriRefines_refl p
      · exact ⟨p, false, rfl, hext⟩
    | some res =>
      obtain ⟨_, u, _, _, hfu, _⟩ := List.findSome?_eq_some_iff.mp hfind
      dsimp only [f] at hfu
      cases hpu : p u with
      | some _ => simp [hpu] at hfu
      | none =>
        set mustWhite := (gridNeighbors n u).any fun v ↦ p v == some .black
        set mustBlack :=
          (rowCells n u.1).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u) ||
          (colCells n u.2).any (fun v ↦ v != u && p v == some .white && P.grid v == P.grid u)
        have hmw_sound : ∀ sol, IsHitoriSolution P sol → HitoriExtends p sol →
            mustWhite = true → sol u = .white := by
          intro sol hsol hext hmw
          simp only [mustWhite, List.any_eq_true, mem_gridNeighbors_iff, beq_iff_eq] at hmw
          obtain ⟨v, hadj, hpv⟩ := hmw
          exact hitoriPropAdj_sound hsol hadj.symm (hext v .black hpv)
        have hmb_sound : ∀ sol, IsHitoriSolution P sol → HitoriExtends p sol →
            mustBlack = true → sol u = .black := by
          intro sol hsol hext hmb
          simp only [mustBlack, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
            beq_iff_eq, mem_rowCells_iff, mem_colCells_iff] at hmb
          rcases hmb with ⟨v, hrow, ⟨hne, hpv⟩, hgrid⟩ | ⟨v, hcol, ⟨hne, hpv⟩, hgrid⟩
          · exact hitoriPropDup_sound hsol hne (Or.inl hrow) hgrid (hext _ _ hpv)
          · exact hitoriPropDup_sound hsol hne (Or.inr hcol) hgrid (hext _ _ hpv)
        rcases res with ⟨u', colOpt⟩
        by_cases hboth : mustWhite = true ∧ mustBlack = true
        · have h1 : (mustWhite && mustBlack) = true := by simp [hboth.1, hboth.2]
          simp only [hpu, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfu
          rcases hfu with ⟨rfl, rfl⟩
          constructor
          · intro _ _ h; cases h
          · intro sol hsol hext
            have hw := hmw_sound sol hsol hext hboth.1
            have hb := hmb_sound sol hsol hext hboth.2
            rw [hw] at hb; cases hb
        · by_cases hmw : mustWhite = true
          · have hmb : mustBlack = false := by cases h : mustBlack <;> simp_all
            simp only [hpu, hmw, hmb, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hfu
            rcases hfu with ⟨rfl, rfl⟩
            refine ⟨fun p' b h ↦ ?_, fun sol hsol hext ↦ ?_⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]
              intro c v hc
              have hne : c ≠ u := fun heq ↦ by subst heq; rw [hpu] at hc; cases hc
              simp [hitoriAssign, Function.update_of_ne hne, hc]
            · exact ⟨hitoriAssign p u .white, true, rfl,
                (hitoriExtends_assign_iff hpu).mpr ⟨hext, hmw_sound sol hsol hext hmw⟩⟩
          · have hmw' : mustWhite = false := Bool.eq_false_iff.mpr hmw
            by_cases hmb : mustBlack = true
            · simp only [hpu, hmw', hmb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hfu
              rcases hfu with ⟨rfl, rfl⟩
              refine ⟨fun p' b h ↦ ?_, fun sol hsol hext ↦ ?_⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                intro c v hc
                have hne : c ≠ u := fun heq ↦ by subst heq; rw [hpu] at hc; cases hc
                simp [hitoriAssign, Function.update_of_ne hne, hc]
              · exact ⟨hitoriAssign p u .black, true, rfl,
                  (hitoriExtends_assign_iff hpu).mpr ⟨hext, hmb_sound sol hsol hext hmb⟩⟩
            · have hmb' : mustBlack = false := Bool.eq_false_iff.mpr hmb
              simp [hpu, hmw', hmb'] at hfu
  · simp only [hcons, decide_false, Bool.not_false, ↓reduceIte]
    constructor
    · intro _ _ h; cases h
    · intro sol hsol hext
      exact False.elim (hcons (hitoriPartialConsistent_of_extends hsol hext))

private theorem hitoriPropagateAux_spec {n : ℕ} (P : HitoriPuzzle n) (fuel : ℕ)
    (p : HitoriPartial n) :
    (∀ p', hitoriPropagateAux P fuel p = some p' → HitoriRefines p p') ∧
    (∀ sol, IsHitoriSolution P sol → HitoriExtends p sol →
      ∃ p', hitoriPropagateAux P fuel p = some p' ∧ HitoriRefines p p' ∧ HitoriExtends p' sol) := by
  induction fuel generalizing p with
  | zero =>
    unfold hitoriPropagateAux
    by_cases hcons : HitoriPartialConsistent P p
    · simp only [hcons, decide_true, ↓reduceIte]
      exact ⟨fun p' h ↦ Option.some.inj h ▸ hitoriRefines_refl p,
        fun sol _ hext ↦ ⟨p, rfl, hitoriRefines_refl p, hext⟩⟩
    · simp only [hcons, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _ h; cases h
      · intro sol hsol hext
        exact False.elim (hcons (hitoriPartialConsistent_of_extends hsol hext))
  | succ fuel ih =>
    unfold hitoriPropagateAux
    have ⟨href1, hsound1⟩ := hitoriPropagateOneStep_spec P p
    cases hstep : hitoriPropagateOneStep P p with
    | none =>
      constructor
      · intro _ h; cases h
      · intro sol hsol hext
        obtain ⟨p', b, h1, _⟩ := hsound1 sol hsol hext
        rw [hstep] at h1
        cases h1
    | some pb =>
      rcases pb with ⟨p₁, b⟩
      cases b with
      | false =>
        refine ⟨fun p' h ↦ Option.some.inj h ▸ href1 p₁ false hstep, fun sol hsol hext ↦ ?_⟩
        obtain ⟨p₁', b', h1, hext1⟩ := hsound1 sol hsol hext
        rw [hstep] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨p₁, rfl, href1 p₁ false hstep, hext1⟩
      | true =>
        have ⟨href2, hsound2⟩ := ih p₁
        refine ⟨fun p' h ↦ hitoriRefines_trans (href1 p₁ true hstep) (href2 p' h),
          fun sol hsol hext ↦ ?_⟩
        obtain ⟨p₁', b', h1, hext1⟩ := hsound1 sol hsol hext
        rw [hstep] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        obtain ⟨p', hp', href', hext'⟩ := hsound2 sol hsol hext1
        exact ⟨p', hp', hitoriRefines_trans (href1 p₁ true hstep) href', hext'⟩

/-- **Soundness of Hitori constraint propagation (`Propagation`, `main.tex:223-226`)**: every
valid Hitori solution extending `p` survives `hitoriPropagate P p` and extends the propagated
partial assignment. -/
theorem hitoriPropagate_sound {n : ℕ} (P : HitoriPuzzle n) {p : HitoriPartial n}
    {sol : Fin n × Fin n → HitoriColor} (hsol : IsHitoriSolution P sol)
    (hext : HitoriExtends p sol) :
    ∃ p', hitoriPropagate P p = some p' ∧ HitoriRefines p p' ∧ HitoriExtends p' sol :=
  (hitoriPropagateAux_spec P (n * n) p).2 sol hsol hext

/-- `hitoriPropagate` only refines partial assignments (never overwrites existing assignments). -/
theorem hitoriPropagate_refines {n : ℕ} (P : HitoriPuzzle n) {p p' : HitoriPartial n}
    (h : hitoriPropagate P p = some p') : HitoriRefines p p' :=
  (hitoriPropagateAux_spec P (n * n) p).1 p' h

/-- Contradiction detection in `hitoriPropagate` rules out all valid completions of `p`. -/
theorem hitoriPropagate_none_no_sol {n : ℕ} (P : HitoriPuzzle n) {p : HitoriPartial n}
    (h : hitoriPropagate P p = none) :
    ¬ ∃ sol, IsHitoriSolution P sol ∧ HitoriExtends p sol := by
  rintro ⟨sol, hsol, hext⟩
  obtain ⟨p', hp', _, _⟩ := hitoriPropagate_sound P hsol hext
  rw [h] at hp'
  cases hp'

/-! ### Connectivity Optimizations (`SkipConnected`, `SufficientConnected`,
`FastSufficientConnected`; `main.tex:243-255`) -/

private theorem reachable_induce_mono {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hsub : A ⊆ B) {a b : A} (hr : (G.induce A).Reachable a b) :
    (G.induce B).Reachable ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih =>
    exact (Adj.reachable (show (G.induce B).Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ from hxy)).trans ih

/-- Set of cells not yet blackened in partial assignment `p`. -/
@[expose] def nonBlackSet {n : ℕ} (p : HitoriPartial n) : Set (Fin n × Fin n) :=
  {v | p v ≠ some .black}

/-- Computable Boolean indicator of `nonBlackSet p`. -/
@[expose] def nonBlackBool {n : ℕ} (p : HitoriPartial n) (v : Fin n × Fin n) : Bool :=
  p v != some .black

/-- `SufficientConnected` (`main.tex:248-251`): all currently assigned white cells lie in the same
connected component of the non-black grid subgraph. -/
def HitoriSufficientConnected {n : ℕ} (p : HitoriPartial n) : Prop :=
  ∀ u v : Fin n × Fin n, ∀ (hu : p u = some .white) (hv : p v = some .white),
    ((gridGraph n).induce (nonBlackSet p)).Reachable
      ⟨u, by simp [nonBlackSet, hu]⟩ ⟨v, by simp [nonBlackSet, hv]⟩

/-- Characterization of `HitoriSufficientConnected`. -/
theorem hitoriSufficientConnected_iff {n : ℕ} {p : HitoriPartial n} :
    HitoriSufficientConnected p ↔
      ∀ u v : Fin n × Fin n, ∀ (hu : p u = some .white) (hv : p v = some .white),
        ((gridGraph n).induce (nonBlackSet p)).Reachable
          ⟨u, by simp [nonBlackSet, hu]⟩ ⟨v, by simp [nonBlackSet, hv]⟩ :=
  Iff.rfl

/-- Computable test for `HitoriSufficientConnected` (`main.tex:248-251`). -/
@[expose] def isSufficientConnectedBool {n : ℕ} (p : HitoriPartial n) : Bool :=
  match (allCells n).find? fun u ↦ p u == some .white with
  | none => true
  | some src =>
    let reach := reachableList n (nonBlackBool p) src
    (allCells n).all fun v ↦ !(p v == some .white) || reach.contains v

/-- Exact equivalence between `isSufficientConnectedBool` and `HitoriSufficientConnected`. -/
theorem isSufficientConnectedBool_eq_true_iff {n : ℕ} (p : HitoriPartial n) :
    isSufficientConnectedBool p = true ↔ HitoriSufficientConnected p := by
  have hsub₁ : {x : Fin n × Fin n | nonBlackBool p x = true} ⊆ nonBlackSet p := fun x hx ↦ by
    simpa [nonBlackBool, nonBlackSet] using hx
  have hsub₂ : nonBlackSet p ⊆ {x : Fin n × Fin n | nonBlackBool p x = true} := fun x hx ↦ by
    simpa [nonBlackBool, nonBlackSet] using hx
  unfold isSufficientConnectedBool
  cases hfind : (allCells n).find? fun u ↦ p u == some .white with
  | none =>
    simp only [true_iff]
    intro u _ hu _
    have hnone := List.find?_eq_none.mp hfind u (mem_allCells u)
    exact False.elim (hnone (by simp [hu]))
  | some src =>
    have hsrc_w : p src = some .white := by simpa using List.find?_some hfind
    have hsrc_nb : nonBlackBool p src = true := by simp [nonBlackBool, hsrc_w]
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      List.contains_iff_mem]
    constructor
    · intro hall u v hu hv
      have hru : u ∈ reachableList n (nonBlackBool p) src := by
        rcases hall u (mem_allCells u) with h | h
        · exact False.elim (h hu)
        · exact h
      have hrv : v ∈ reachableList n (nonBlackBool p) src := by
        rcases hall v (mem_allCells v) with h | h
        · exact False.elim (h hv)
        · exact h
      obtain ⟨_, hu'⟩ := (mem_reachableList_iff hsrc_nb).mp hru
      obtain ⟨_, hv'⟩ := (mem_reachableList_iff hsrc_nb).mp hrv
      exact reachable_induce_mono hsub₁ (hu'.symm.trans hv')
    · intro hsuff v _
      by_cases hvw : p v = some .white
      · right
        have hnbv : nonBlackBool p v = true := by simp [nonBlackBool, hvw]
        exact (mem_reachableList_iff hsrc_nb).mpr
          ⟨hnbv, reachable_induce_mono hsub₂ (hsuff src v hsrc_w hvw)⟩
      · exact Or.inl hvw

/-- **Necessity of `SufficientConnected` (`main.tex:248-251`)**: every partial assignment
admitting a valid Hitori completion satisfies `HitoriSufficientConnected`. -/
theorem sufficientConnected_necessary {n : ℕ} {P : HitoriPuzzle n} {p : HitoriPartial n}
    {sol : Fin n × Fin n → HitoriColor} (hsol : IsHitoriSolution P sol)
    (hext : HitoriExtends p sol) : HitoriSufficientConnected p := by
  intro u v hu hv
  have hsu : sol u = .white := hext u .white hu
  have hsv : sol v = .white := hext v .white hv
  have hconn := hitoriWhiteConnected_iff.mp (isHitoriSolution_iff.mp hsol).2
  have hsub : {x : Fin n × Fin n | sol x = .white} ⊆ nonBlackSet p := by
    intro x hx hblk
    have hsb := hext x .black hblk
    rw [hx] at hsb
    cases hsb
  exact reachable_induce_mono hsub (hconn.preconnected ⟨u, hsu⟩ ⟨v, hsv⟩)

/-- On a total assignment with at least one white cell, `HitoriSufficientConnected` coincides with
`HitoriWhiteConnected` (`main.tex:248-251`). -/
theorem sufficientConnected_complete_iff {n : ℕ} {sol : Fin n × Fin n → HitoriColor}
    (hw : ∃ u, sol u = .white) :
    HitoriSufficientConnected (fun x ↦ some (sol x)) ↔ HitoriWhiteConnected sol := by
  have hsub₁ : nonBlackSet (fun x ↦ some (sol x)) ⊆ {x | sol x = .white} := fun x hx ↦ by
    cases h : sol x
    · exact h
    · exact False.elim (hx (congrArg some h))
  have hsub₂ : {x | sol x = .white} ⊆ nonBlackSet (fun x ↦ some (sol x)) := fun x hx hblk ↦ by
    have hxw : sol x = .white := hx
    change some (sol x) = some .black at hblk
    rw [hxw] at hblk
    cases hblk
  rw [hitoriWhiteConnected_iff]
  constructor
  · intro hsuff
    obtain ⟨u₀, hu₀⟩ := hw
    have : Nonempty {x : Fin n × Fin n // sol x = .white} := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    exact reachable_induce_mono hsub₁ (hsuff u v (congrArg some hu) (congrArg some hv))
  · intro hconn u v hu hv
    have hu' : sol u = .white := Option.some.inj hu
    have hv' : sol v = .white := Option.some.inj hv
    exact reachable_induce_mono hsub₂ (hconn.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩)

/-- **`SkipConnected` (white assignment; `main.tex:243-246`)**: coloring an unassigned cell white
leaves `nonBlackSet` unchanged, so connectivity cannot be broken. -/
theorem skipConnected_white_preserves {n : ℕ} {p : HitoriPartial n} {u : Fin n × Fin n}
    (hu : p u = none) : nonBlackSet (hitoriAssign p u .white) = nonBlackSet p := by
  ext v
  simp only [nonBlackSet, Set.mem_ofPred_eq, hitoriAssign]
  by_cases hvu : v = u
  · subst hvu; simp [hu]
  · simp [Function.update_of_ne hvu]

private theorem walk_lift_avoiding {V : Type*} {G : SimpleGraph V} {S : Set V} {u : V}
    {a b : S} (w : (G.induce S).Walk a b) (havoid : ∀ x ∈ w.support, x.1 ≠ u) :
    (G.induce (S \ {u})).Reachable
      ⟨a.1, a.2, havoid a w.start_mem_support⟩
      ⟨b.1, b.2, havoid b w.end_mem_support⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hx : x.1 ≠ u := havoid x (by simp)
    have hy : y.1 ≠ u := havoid y (by simp)
    have ih' := ih (fun t ht ↦ havoid t (by simp [ht]))
    exact (Adj.reachable (show (G.induce (S \ {u})).Adj
      ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ from hxy)).trans ih'

private theorem path_last_before_target {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) (hnd : w.support.Nodup) :
    ∃ (c : V) (w' : G.Walk a c), G.Adj c b ∧ ∀ x ∈ w'.support, x ≠ b := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | @cons x y z hxy w' ih =>
    by_cases hyz : y = z
    · subst hyz
      refine ⟨x, Walk.nil, hxy, ?_⟩
      intro t ht
      simp only [Walk.support_nil, List.mem_singleton] at ht
      exact ht ▸ hne
    · have hnd' : w'.support.Nodup := (List.nodup_cons.mp hnd).2
      have hx_notmem : x ∉ w'.support := (List.nodup_cons.mp hnd).1
      obtain ⟨c, w'', hcz, havoid⟩ := ih hyz hnd'
      refine ⟨c, Walk.cons hxy w'', hcz, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact hne
      · exact havoid t ht'

/-- **`FastSufficientConnected` localized connectivity characterization (`main.tex:252-255`)**:
if `G[S]` is connected, `u ∈ S`, and `S \ {u}` is nonempty, then removing `u` leaves `G[S \ {u}]`
connected **if and only if** all orthogonal neighbors of `u` in `S \ {u}` remain mutually
reachable in `G[S \ {u}]`. -/
theorem fastSufficientConnected_iff {n : ℕ} {S : Set (Fin n × Fin n)} {u : Fin n × Fin n}
    (hconn : ((gridGraph n).induce S).Connected) (hu : u ∈ S)
    (hne : (S \ {u}).Nonempty) :
    ((gridGraph n).induce (S \ {u})).Connected ↔
      ∀ (a b : Fin n × Fin n) (ha : a ∈ S \ {u}) (hb : b ∈ S \ {u}),
        (gridGraph n).Adj u a → (gridGraph n).Adj u b →
        ((gridGraph n).induce (S \ {u})).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro hconn' a b ha hb _ _
    exact hconn'.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  · intro hloc
    obtain ⟨w₀, hw₀⟩ := hne
    have : Nonempty (S \ {u} : Set (Fin n × Fin n)) := ⟨⟨w₀, hw₀⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    rcases hconn.preconnected ⟨x, hx.1⟩ ⟨y, hy.1⟩ with ⟨w⟩
    let p := w.toPath
    by_cases hmem : (⟨u, hu⟩ : S) ∈ p.1.support
    · let p₁ := p.1.takeUntil ⟨u, hu⟩ hmem
      let p₂ := p.1.dropUntil ⟨u, hu⟩ hmem
      have hnd₁ : p₁.support.Nodup := p.2.takeUntil hmem |>.support_nodup
      have hnd₂ : p₂.support.Nodup := p.2.dropUntil hmem |>.support_nodup
      have hxu : (⟨x, hx.1⟩ : S) ≠ ⟨u, hu⟩ := fun h ↦ hx.2 (congrArg Subtype.val h)
      have hyu : (⟨y, hy.1⟩ : S) ≠ ⟨u, hu⟩ := fun h ↦ hy.2 (congrArg Subtype.val h)
      obtain ⟨a, pa, hau, havoid₁⟩ := path_last_before_target p₁ hxu hnd₁
      have hr₁ : ((gridGraph n).induce (S \ {u})).Reachable ⟨x, hx⟩
          ⟨a.1, a.2, fun h ↦ havoid₁ a pa.end_mem_support (Subtype.ext h)⟩ :=
        walk_lift_avoiding pa (fun t ht heq ↦ havoid₁ t ht (Subtype.ext heq))
      have hnd₂_rev : p₂.reverse.support.Nodup := by
        rw [Walk.support_reverse]
        exact List.nodup_reverse.mpr hnd₂
      obtain ⟨b, pb_rev, hbu, havoid₂⟩ := path_last_before_target p₂.reverse hyu hnd₂_rev
      have hr₂_rev : ((gridGraph n).induce (S \ {u})).Reachable ⟨y, hy⟩
          ⟨b.1, b.2, fun h ↦ havoid₂ b pb_rev.end_mem_support (Subtype.ext h)⟩ :=
        walk_lift_avoiding pb_rev (fun t ht heq ↦ havoid₂ t ht (Subtype.ext heq))
      have hbridge := hloc a.1 b.1
        ⟨a.2, fun h ↦ havoid₁ a pa.end_mem_support (Subtype.ext h)⟩
        ⟨b.2, fun h ↦ havoid₂ b pb_rev.end_mem_support (Subtype.ext h)⟩
        hau.symm hbu.symm
      exact (hr₁.trans hbridge).trans hr₂_rev.symm
    · exact walk_lift_avoiding p.1 (fun t ht heq ↦ hmem (by
        have ht' : t = ⟨u, hu⟩ := Subtype.ext heq
        exact ht' ▸ ht))

/-- Diagonal adjacency on the `n × n` grid (`|r₁ - r₂| = 1` and `|c₁ - c₂| = 1`). -/
@[expose] def IsDiagNeighbor {n : ℕ} (u v : Fin n × Fin n) : Prop :=
  (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧
  (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)

/-- Characterization of `IsDiagNeighbor`. -/
theorem isDiagNeighbor_iff {n : ℕ} {u v : Fin n × Fin n} :
    IsDiagNeighbor u v ↔
      (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧
      (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) :=
  Iff.rfl

/-- **`SkipConnected` local ring theorem (`main.tex:243-246`)**: on an `n × n` grid (`2 ≤ n`),
if `G[S]` is connected, `u ∈ S`, and all orthogonal and diagonal grid neighbors of `u` belong to
`S`, then removing `u` (blackening `u`) cannot disconnect `G[S]`. -/
theorem skipConnected_ring_sound {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n × Fin n)}
    {u : Fin n × Fin n} (hconn : ((gridGraph n).induce S).Connected) (hu : u ∈ S)
    (horth : ∀ v, (gridGraph n).Adj u v → v ∈ S)
    (hdiag : ∀ v, IsDiagNeighbor u v → v ∈ S) :
    ((gridGraph n).induce (S \ {u})).Connected := by
  rcases u with ⟨⟨ru, hru⟩, ⟨cu, hcu⟩⟩
  have hperp : ∀ (r' c' : Fin n),
      (r'.val + 1 = ru ∨ ru + 1 = r'.val) → (c'.val + 1 = cu ∨ cu + 1 = c'.val) →
      ∀ (ha : (r', ⟨cu, hcu⟩) ∈ S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)})
        (hb : (⟨ru, hru⟩, c') ∈ S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)}),
        ((gridGraph n).induce (S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)})).Reachable
          ⟨(r', ⟨cu, hcu⟩), ha⟩ ⟨(⟨ru, hru⟩, c'), hb⟩ := by
    intro r' c' hr hc ha hb
    have hd_diag : IsDiagNeighbor (⟨ru, hru⟩, ⟨cu, hcu⟩) (r', c') :=
      ⟨hr.symm, hc.symm⟩
    have hd_mem : (r', c') ∈ S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)} := by
      refine ⟨hdiag (r', c') hd_diag, fun heq ↦ ?_⟩
      have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      dsimp only at h1
      omega
    have hadj₁ : (gridGraph n).Adj (r', ⟨cu, hcu⟩) (r', c') := by
      rw [gridGraph_adj_iff]; right; exact ⟨hc.symm, rfl⟩
    have hadj₂ : (gridGraph n).Adj (r', c') (⟨ru, hru⟩, c') := by
      rw [gridGraph_adj_iff]; left; exact ⟨hr, rfl⟩
    exact (Adj.reachable (show ((gridGraph n).induce _).Adj
        ⟨(r', ⟨cu, hcu⟩), ha⟩ ⟨(r', c'), hd_mem⟩ from hadj₁)).trans
      (Adj.reachable (show ((gridGraph n).induce _).Adj
        ⟨(r', c'), hd_mem⟩ ⟨(⟨ru, hru⟩, c'), hb⟩ from hadj₂))
  have hex_row : ∃ r' : Fin n, r'.val + 1 = ru ∨ ru + 1 = r'.val := by
    by_cases h0 : ru = 0
    · exact ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega)⟩
    · exact ⟨⟨ru - 1, by omega⟩, Or.inl (by dsimp; omega)⟩
  have hex_col : ∃ c' : Fin n, c'.val + 1 = cu ∨ cu + 1 = c'.val := by
    by_cases h0 : cu = 0
    · exact ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega)⟩
    · exact ⟨⟨cu - 1, by omega⟩, Or.inl (by dsimp; omega)⟩
  have hne : (S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)}).Nonempty := by
    obtain ⟨r', hr'⟩ := hex_row
    have hadj : (gridGraph n).Adj (⟨ru, hru⟩, ⟨cu, hcu⟩) (r', ⟨cu, hcu⟩) := by
      rw [gridGraph_adj_iff]; left; exact ⟨hr'.symm, rfl⟩
    exact ⟨(r', ⟨cu, hcu⟩), horth _ hadj, hadj.ne'⟩
  rw [fastSufficientConnected_iff hconn hu hne]
  intro ⟨ra, ca⟩ ⟨rb, cb⟩ ha hb hua hub
  rw [gridGraph_adj_iff] at hua hub
  rcases hua with ⟨hra, hca⟩ | ⟨hca, hra⟩
  · dsimp only at hra hca
    subst hca
    rcases hub with ⟨hrb, hcb⟩ | ⟨hcb, hrb⟩
    · dsimp only at hrb hcb
      subst hcb
      obtain ⟨c', hc'⟩ := hex_col
      have hadj_m : (gridGraph n).Adj (⟨ru, hru⟩, ⟨cu, hcu⟩) (⟨ru, hru⟩, c') := by
        rw [gridGraph_adj_iff]; right; exact ⟨hc'.symm, rfl⟩
      have hm : (⟨ru, hru⟩, c') ∈ S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)} := ⟨horth _ hadj_m, hadj_m.ne'⟩
      exact (hperp ra c' hra.symm hc' ha hm).trans (hperp rb c' hrb.symm hc' hb hm).symm
    · dsimp only at hcb hrb
      subst hrb
      exact hperp ra cb hra.symm hcb.symm ha hb
  · dsimp only at hca hra
    subst hra
    rcases hub with ⟨hrb, hcb⟩ | ⟨hcb, hrb⟩
    · dsimp only at hrb hcb
      subst hcb
      exact (hperp rb ca hrb.symm hca.symm hb ha).symm
    · dsimp only at hcb hrb
      subst hrb
      obtain ⟨r', hr'⟩ := hex_row
      have hadj_m : (gridGraph n).Adj (⟨ru, hru⟩, ⟨cu, hcu⟩) (r', ⟨cu, hcu⟩) := by
        rw [gridGraph_adj_iff]; left; exact ⟨hr'.symm, rfl⟩
      have hm : (r', ⟨cu, hcu⟩) ∈ S \ {(⟨ru, hru⟩, ⟨cu, hcu⟩)} := ⟨horth _ hadj_m, hadj_m.ne'⟩
      exact (hperp r' ca hr' hca.symm hm ha).symm.trans (hperp r' cb hr' hcb.symm hm hb)

/-! ### Parameterized Backtracking Solver (`CellScore`, `WhiteFirst`, Pruning;
`main.tex:209-241`) -/

/-- Variable-selection heuristic for Hitori backtracking (modeling `CellScore` and baseline
ordering; `main.tex:233-236`). -/
structure HitoriVarHeuristic (n : ℕ) : Type where
  /-- Select the next unassigned cell, or `none` if all cells are assigned. -/
  select : HitoriPartial n → Option (Fin n × Fin n)
  /-- Any selected cell is currently unassigned. -/
  select_some_none : ∀ p u, select p = some u → p u = none
  /-- Returning `none` guarantees every cell is assigned. -/
  select_none_complete : ∀ p, select p = none → ∀ u, p u ≠ none

/-- Baseline row-major first-unassigned variable selector. -/
@[expose] def hitoriFirstUnassigned (n : ℕ) : HitoriVarHeuristic n where
  select p := (allCells n).find? fun u ↦ p u == none
  select_some_none p u h := by simpa using List.find?_some h
  select_none_complete p h u hpu :=
    List.find?_eq_none.mp h u (mem_allCells u) (by simp [hpu])

/-- Value-ordering heuristic for Hitori backtracking (modeling `WhiteFirst`; `main.tex:238-241`). -/
structure HitoriValOrder (n : ℕ) : Type where
  /-- Preferred first color to try for unassigned cell `u` under partial state `p`. -/
  first : HitoriPartial n → Fin n × Fin n → HitoriColor

/-- `WhiteFirst` value ordering: always branches on `.white` before `.black`
(`main.tex:238-241`). -/
@[expose] def whiteFirstOrder (n : ℕ) : HitoriValOrder n where
  first _ _ := .white

/-- Composable sound propagation / pruning operator for Hitori backtracking
(`main.tex:217-226, 330`). -/
structure HitoriSoundPruner {n : ℕ} (P : HitoriPuzzle n) : Type where
  /-- Refine `p` or prune the branch (`none`). -/
  step : HitoriPartial n → Option (HitoriPartial n)
  /-- `step` never alters already-assigned cells. -/
  refines : ∀ p p', step p = some p' → HitoriRefines p p'
  /-- Every valid Hitori solution extending `p` survives `step` and extends `p'`. -/
  sound : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol →
    ∃ p', step p = some p' ∧ HitoriExtends p' sol

/-- Identity pruner corresponding to plain backtracking (`main.tex:332`). -/
@[expose] def hitoriIdPruner {n : ℕ} (P : HitoriPuzzle n) : HitoriSoundPruner P where
  step p := some p
  refines p _ h := Option.some.inj h ▸ hitoriRefines_refl p
  sound p _ _ hext := ⟨p, rfl, hext⟩

/-- Sound pruner built from a pure necessary Boolean check (`FastDup` / `SufficientConnected` /
local consistency). -/
@[expose] def hitoriCheckPruner {n : ℕ} (P : HitoriPuzzle n) (check : HitoriPartial n → Bool)
    (hsound : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol → check p = true) :
    HitoriSoundPruner P where
  step p := if check p then some p else none
  refines p p' h := by
    by_cases hc : check p = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hitoriRefines_refl p
    · simp [hc] at h
  sound p sol hsol hext := ⟨p, by simp [hsound p sol hsol hext], hext⟩

/-- `Propagation` sound pruner (`main.tex:223-226`). -/
@[expose] def hitoriPropPruner {n : ℕ} (P : HitoriPuzzle n) : HitoriSoundPruner P where
  step p := hitoriPropagate P p
  refines _ _ h := hitoriPropagate_refines P h
  sound _ sol hsol hext := by
    obtain ⟨p', hp', _, hext'⟩ := hitoriPropagate_sound P hsol hext
    exact ⟨p', hp', hext'⟩

/-- `SufficientConnected` sound pruner (`main.tex:248-251`). -/
@[expose] def hitoriSuffConnPruner {n : ℕ} (P : HitoriPuzzle n) : HitoriSoundPruner P :=
  hitoriCheckPruner P isSufficientConnectedBool fun _ _ hsol hext ↦
    (isSufficientConnectedBool_eq_true_iff _).mpr (sufficientConnected_necessary hsol hext)

/-- Composition of two sound pruners (modeling power-set combinations of optimizations;
`main.tex:330`). -/
@[expose] def HitoriSoundPruner.compose {n : ℕ} {P : HitoriPuzzle n}
    (pr₁ pr₂ : HitoriSoundPruner P) : HitoriSoundPruner P where
  step p := (pr₁.step p).bind pr₂.step
  refines p p'' h := by
    cases h1 : pr₁.step p with
    | none => simp [h1] at h
    | some p' =>
      simp only [h1, Option.bind_some] at h
      exact hitoriRefines_trans (pr₁.refines p p' h1) (pr₂.refines p' p'' h)
  sound p sol hsol hext := by
    obtain ⟨p', h1, hext1⟩ := pr₁.sound p sol hsol hext
    obtain ⟨p'', h2, hext2⟩ := pr₂.sound p' sol hsol hext1
    exact ⟨p'', by simp [h1, h2], hext2⟩

/-- Core recursive Hitori backtracking engine returning `(solution?, exploredNodes)`
(`main.tex:211-213, 351`). -/
@[expose] def hitoriBacktrackAux {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    ℕ → HitoriPartial n → Option (Fin n × Fin n → HitoriColor) × ℕ
  | fuel, p =>
    match pruner.step p with
    | none => (none, 1)
    | some p' =>
      match varH.select p' with
      | none =>
        let sol : Fin n × Fin n → HitoriColor := fun c ↦ (p' c).getD .white
        if decide (IsHitoriSolution P sol) then (some sol, 1) else (none, 1)
      | some u =>
        match fuel with
        | 0 => (none, 1)
        | fuel' + 1 =>
          let c₁ := valO.first p' u
          let (r₁, n₁) := hitoriBacktrackAux P varH valO pruner fuel' (hitoriAssign p' u c₁)
          match r₁ with
          | some sol => (some sol, n₁ + 1)
          | none =>
            let (r₂, n₂) := hitoriBacktrackAux P varH valO pruner fuel' (hitoriAssign p' u c₁.flip)
            (r₂, n₁ + n₂ + 1)

/-- Top-level parameterized Hitori backtracking solver (`main.tex:209-241`). -/
@[expose] def hitoriBacktrack {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) : Option (Fin n × Fin n → HitoriColor) × ℕ :=
  hitoriBacktrackAux P varH valO pruner (n * n) (hitoriEmptyPartial n)

private theorem hitoriBacktrackAux_sound {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) (fuel : ℕ) (p : HitoriPartial n) :
    (∀ sol, (hitoriBacktrackAux P varH valO pruner fuel p).1 = some sol →
      IsHitoriSolution P sol ∧ HitoriExtends p sol) ∧
    1 ≤ (hitoriBacktrackAux P varH valO pruner fuel p).2 := by
  induction fuel generalizing p with
  | zero =>
    unfold hitoriBacktrackAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
    | some p' =>
      dsimp only
      cases hsel : varH.select p' with
      | none =>
        dsimp only
        by_cases hsol : IsHitoriSolution P (fun c ↦ (p' c).getD .white)
        · simp only [hsol, decide_true, ↓reduceIte]
          refine ⟨fun sol h ↦ ?_, le_rfl⟩
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hsol, fun c v hc ↦ ?_⟩
          have h' := pruner.refines p p' hstep c v hc
          simp [h']
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
      | some u =>
        dsimp only
        exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
  | succ fuel' ih =>
    unfold hitoriBacktrackAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
    | some p' =>
      dsimp only
      have href := pruner.refines p p' hstep
      cases hsel : varH.select p' with
      | none =>
        dsimp only
        by_cases hsol : IsHitoriSolution P (fun c ↦ (p' c).getD .white)
        · simp only [hsol, decide_true, ↓reduceIte]
          refine ⟨fun sol h ↦ ?_, le_rfl⟩
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hsol, fun c v hc ↦ ?_⟩
          have h' := href c v hc
          simp [h']
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
      | some u =>
        dsimp only
        have hpu : p' u = none := varH.select_some_none p' u hsel
        let c₁ := valO.first p' u
        have ⟨hs₁, hn₁⟩ := ih (hitoriAssign p' u c₁)
        have ⟨hs₂, hn₂⟩ := ih (hitoriAssign p' u c₁.flip)
        cases hr₁ : (hitoriBacktrackAux P varH valO pruner fuel' (hitoriAssign p' u c₁)).1 with
        | some sol =>
          simp only [c₁] at hr₁
          dsimp only
          refine ⟨fun sol' h ↦ ?_, by omega⟩
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hsol, hext⟩ := hs₁ sol hr₁
          exact ⟨hsol, hitoriExtends_of_refines href ((hitoriExtends_assign_iff hpu).mp hext).1⟩
        | none =>
          simp only [c₁] at hr₁
          dsimp only
          refine ⟨fun sol' h ↦ ?_, by omega⟩
          obtain ⟨hsol, hext⟩ := hs₂ sol' h
          exact ⟨hsol, hitoriExtends_of_refines href ((hitoriExtends_assign_iff hpu).mp hext).1⟩

private theorem hitoriBacktrackAux_complete {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) (fuel : ℕ) (p : HitoriPartial n)
    (hfuel : hitoriUnassignedCount p ≤ fuel)
    {sol : Fin n × Fin n → HitoriColor} (hsol : IsHitoriSolution P sol)
    (hext : HitoriExtends p sol) :
    ∃ sol', (hitoriBacktrackAux P varH valO pruner fuel p).1 = some sol' := by
  induction fuel generalizing p with
  | zero =>
    unfold hitoriBacktrackAux
    obtain ⟨p', hstep, hext'⟩ := pruner.sound p sol hsol hext
    rw [hstep]
    dsimp only
    have href := pruner.refines p p' hstep
    have hu0 : hitoriUnassignedCount p' = 0 :=
      Nat.eq_zero_of_le_zero ((hitoriUnassignedCount_le_of_refines href).trans hfuel)
    cases hsel : varH.select p' with
    | some u =>
      exfalso
      have hpu : p' u = none := varH.select_some_none p' u hsel
      have hpos : 0 < hitoriUnassignedCount p' :=
        Finset.card_pos.mpr ⟨u, by simp [hpu]⟩
      omega
    | none =>
      dsimp only
      have hcomp : (fun c ↦ (p' c).getD .white) = sol := by
        funext c
        cases hc : p' c with
        | none => exact False.elim (varH.select_none_complete p' hsel c hc)
        | some v => simpa using (hext' c v hc).symm
      rw [hcomp]
      simp [hsol]
  | succ fuel' ih =>
    unfold hitoriBacktrackAux
    obtain ⟨p', hstep, hext'⟩ := pruner.sound p sol hsol hext
    rw [hstep]
    dsimp only
    have href := pruner.refines p p' hstep
    cases hsel : varH.select p' with
    | none =>
      dsimp only
      have hcomp : (fun c ↦ (p' c).getD .white) = sol := by
        funext c
        cases hc : p' c with
        | none => exact False.elim (varH.select_none_complete p' hsel c hc)
        | some v => simpa using (hext' c v hc).symm
      rw [hcomp]
      simp [hsol]
    | some u =>
      dsimp only
      have hpu : p' u = none := varH.select_some_none p' u hsel
      let c₁ := valO.first p' u
      have hlt₁ : hitoriUnassignedCount (hitoriAssign p' u c₁) ≤ fuel' := by
        have h1 := hitoriUnassignedCount_assign_lt hpu c₁
        have h2 := hitoriUnassignedCount_le_of_refines href
        omega
      have hlt₂ : hitoriUnassignedCount (hitoriAssign p' u c₁.flip) ≤ fuel' := by
        have h1 := hitoriUnassignedCount_assign_lt hpu c₁.flip
        have h2 := hitoriUnassignedCount_le_of_refines href
        omega
      cases hr₁ : (hitoriBacktrackAux P varH valO pruner fuel' (hitoriAssign p' u c₁)).1 with
      | some sol' =>
        dsimp only
        exact ⟨sol', rfl⟩
      | none =>
        dsimp only
        by_cases hsu : sol u = c₁
        · exfalso
          obtain ⟨sol', hsome⟩ :=
            ih (hitoriAssign p' u c₁) hlt₁ ((hitoriExtends_assign_iff hpu).mpr ⟨hext', hsu⟩)
          rw [hr₁] at hsome
          cases hsome
        · have hsu2 : sol u = c₁.flip := by
            cases h1 : sol u <;> cases h2 : c₁ <;> simp_all
          exact ih (hitoriAssign p' u c₁.flip) hlt₂
            ((hitoriExtends_assign_iff hpu).mpr ⟨hext', hsu2⟩)

/-- **Soundness of parameterized Hitori backtracking (`main.tex:209-241`)**: for any variable
heuristic (`CellScore`), value ordering (`WhiteFirst`), and sound optimization combination, every
returned assignment is a valid Hitori solution. -/
theorem hitoriBacktrack_sound {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) {sol : Fin n × Fin n → HitoriColor}
    (h : (hitoriBacktrack P varH valO pruner).1 = some sol) : IsHitoriSolution P sol :=
  ((hitoriBacktrackAux_sound P varH valO pruner (n * n) (hitoriEmptyPartial n)).1 sol h).1

/-- **Completeness and heuristic-invariance of Hitori backtracking (`main.tex:209-241, 330`)**:
regardless of variable selection, value ordering, or sound optimization subset, `hitoriBacktrack`
finds a solution if and only if `P` is solvable. -/
theorem hitoriBacktrack_complete {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    (∃ sol, (hitoriBacktrack P varH valO pruner).1 = some sol) ↔
      ∃ sol, IsHitoriSolution P sol := by
  constructor
  · rintro ⟨sol, h⟩
    exact ⟨sol, hitoriBacktrack_sound P varH valO pruner h⟩
  · rintro ⟨sol, hsol⟩
    exact hitoriBacktrackAux_complete P varH valO pruner (n * n) (hitoriEmptyPartial n)
      (hitoriUnassignedCount_le_sq _) hsol (hitoriExtends_empty sol)

private theorem hitoriBacktrackAux_pruned_nodes_le {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (check₁ check₂ : HitoriPartial n → Bool)
    (hs₁ : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol → check₁ p = true)
    (hs₂ : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol → check₂ p = true)
    (himp : ∀ p, check₁ p = true → check₂ p = true) (fuel : ℕ) (p : HitoriPartial n) :
    (hitoriBacktrackAux P varH valO (hitoriCheckPruner P check₁ hs₁) fuel p).1 =
      (hitoriBacktrackAux P varH valO (hitoriCheckPruner P check₂ hs₂) fuel p).1 ∧
    (hitoriBacktrackAux P varH valO (hitoriCheckPruner P check₁ hs₁) fuel p).2 ≤
      (hitoriBacktrackAux P varH valO (hitoriCheckPruner P check₂ hs₂) fuel p).2 := by
  set pr₁ := hitoriCheckPruner P check₁ hs₁
  set pr₂ := hitoriCheckPruner P check₂ hs₂
  induction fuel generalizing p with
  | zero =>
    by_cases hc₁ : check₁ p = true
    · have hc₂ := himp p hc₁
      have hs1 : pr₁.step p = some p := by simp [pr₁, hitoriCheckPruner, hc₁]
      have hs2 : pr₂.step p = some p := by simp [pr₂, hitoriCheckPruner, hc₂]
      unfold hitoriBacktrackAux
      rw [hs1, hs2]
      exact ⟨rfl, le_rfl⟩
    · have hs1 : pr₁.step p = none := by simp [pr₁, hitoriCheckPruner, hc₁]
      have h1 : hitoriBacktrackAux P varH valO pr₁ 0 p = (none, 1) := by
        unfold hitoriBacktrackAux; rw [hs1]
      have hno2 : (hitoriBacktrackAux P varH valO pr₂ 0 p).1 = none := by
        cases h2 : (hitoriBacktrackAux P varH valO pr₂ 0 p).1 with
        | none => rfl
        | some sol =>
          exfalso
          obtain ⟨hsol, hext⟩ := (hitoriBacktrackAux_sound P varH valO pr₂ 0 p).1 sol h2
          exact hc₁ (hs₁ p sol hsol hext)
      have hge := (hitoriBacktrackAux_sound P varH valO pr₂ 0 p).2
      rw [h1]
      exact ⟨hno2.symm, hge⟩
  | succ fuel' ih =>
    by_cases hc₁ : check₁ p = true
    · have hc₂ := himp p hc₁
      have hs1 : pr₁.step p = some p := by simp [pr₁, hitoriCheckPruner, hc₁]
      have hs2 : pr₂.step p = some p := by simp [pr₂, hitoriCheckPruner, hc₂]
      unfold hitoriBacktrackAux
      rw [hs1, hs2]
      dsimp only
      cases hsel : varH.select p with
      | none =>
        dsimp only
        exact ⟨rfl, le_rfl⟩
      | some u =>
        dsimp only
        let c₁ := valO.first p u
        have ⟨heq₁, hle₁⟩ := ih (hitoriAssign p u c₁)
        have ⟨heq₂, hle₂⟩ := ih (hitoriAssign p u c₁.flip)
        rw [heq₁]
        cases (hitoriBacktrackAux P varH valO pr₂ fuel' (hitoriAssign p u c₁)).1 with
        | some sol => dsimp only; exact ⟨rfl, Nat.add_le_add_right hle₁ 1⟩
        | none => dsimp only; exact ⟨heq₂, Nat.add_le_add_right (Nat.add_le_add hle₁ hle₂) 1⟩
    · have hs1 : pr₁.step p = none := by simp [pr₁, hitoriCheckPruner, hc₁]
      have h1 : hitoriBacktrackAux P varH valO pr₁ (fuel' + 1) p = (none, 1) := by
        unfold hitoriBacktrackAux; rw [hs1]
      have hno2 : (hitoriBacktrackAux P varH valO pr₂ (fuel' + 1) p).1 = none := by
        cases h2 : (hitoriBacktrackAux P varH valO pr₂ (fuel' + 1) p).1 with
        | none => rfl
        | some sol =>
          exfalso
          obtain ⟨hsol, hext⟩ := (hitoriBacktrackAux_sound P varH valO pr₂ (fuel' + 1) p).1 sol h2
          exact hc₁ (hs₁ p sol hsol hext)
      have hge := (hitoriBacktrackAux_sound P varH valO pr₂ (fuel' + 1) p).2
      rw [h1]
      exact ⟨hno2.symm, hge⟩

/-- **Search-tree node reduction under sound pruning (`main.tex:64, 217, 452`)**: under any fixed
variable heuristic and value ordering, adding a stricter sound pruning check returns the identical
solution outcome while exploring no more search nodes (`nodes₁ ≤ nodes₂`). -/
theorem hitoriBacktrack_pruned_nodes_le {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (check₁ check₂ : HitoriPartial n → Bool)
    (hs₁ : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol → check₁ p = true)
    (hs₂ : ∀ p sol, IsHitoriSolution P sol → HitoriExtends p sol → check₂ p = true)
    (himp : ∀ p, check₁ p = true → check₂ p = true) :
    (hitoriBacktrack P varH valO (hitoriCheckPruner P check₁ hs₁)).1 =
      (hitoriBacktrack P varH valO (hitoriCheckPruner P check₂ hs₂)).1 ∧
    (hitoriBacktrack P varH valO (hitoriCheckPruner P check₁ hs₁)).2 ≤
      (hitoriBacktrack P varH valO (hitoriCheckPruner P check₂ hs₂)).2 :=
  hitoriBacktrackAux_pruned_nodes_le P varH valO check₁ check₂ hs₁ hs₂ himp (n * n)
    (hitoriEmptyPartial n)

end Papers.arxiv_2608_00768
