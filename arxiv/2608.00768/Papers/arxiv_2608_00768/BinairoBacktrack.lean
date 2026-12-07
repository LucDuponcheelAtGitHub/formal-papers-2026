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
# Backtracking-Based Binairo Solver, Constraint Propagation, and Incremental Checking

This module formalizes the backtracking-based Binairo solver and every Binairo optimization and
heuristic described in Section 4.2 (`main.tex:209-226, 233-236, 256-268`) of Lukas Zandomeneghi,
Rainhard Dieter Findling, and Marc Kurz, *Taming the Search Space: Solving and Generating Hitori
and Binairo Puzzles* (`arXiv:2608.00768`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».BinairoPartial`, `Papers.«arxiv-2608.00768».BinairoExtends`,
  `Papers.«arxiv-2608.00768».BinairoRefines`: partial binary assignments (`main.tex:211`).
- `Papers.«arxiv-2608.00768».BinairoPartialValid`, `Papers.«arxiv-2608.00768».BinairoLocalRowValid`,
  `Papers.«arxiv-2608.00768».BinairoLocalColValid`: global and incremental local partial
  consistency checks (`IncrementalCheck`, `main.tex:256-259`).
- `Papers.«arxiv-2608.00768».binairoPropagate` and
  `Papers.«arxiv-2608.00768».binairoEfficientPropagate`: full and region-restricted deterministic
  constraint propagators (`Propagation` and `EfficientPropagation`, `main.tex:220, 223-226,
  265-267`).
- `Papers.«arxiv-2608.00768».BinairoVarHeuristic`, `Papers.«arxiv-2608.00768».BinairoValOrder`,
  `Papers.«arxiv-2608.00768».balancedValueOrder`, `Papers.«arxiv-2608.00768».BinairoSoundPruner`,
  `Papers.«arxiv-2608.00768».binairoBacktrack`: parameterized backtracking solver supporting
  arbitrary variable selection (`CellScore`), `BalancedValueOrder`, and composable optimizations
  (`main.tex:233-236, 261-263, 330`).

## Main results

- `Papers.«arxiv-2608.00768».binairoIncrementalCheck_iff`: exact equivalence of
  `IncrementalCheck` (checking only row `r` and column `c`) with full-grid partial validation.
- `Papers.«arxiv-2608.00768».binairoPropPair_sound`,
  `Papers.«arxiv-2608.00768».binairoPropGap_sound`,
  `Papers.«arxiv-2608.00768».binairoPropQuota_sound`,
  `Papers.«arxiv-2608.00768».binairoPropUnique_sound`,
  `Papers.«arxiv-2608.00768».binairoPropagate_sound`,
  `Papers.«arxiv-2608.00768».binairoEfficientPropagate_sound`: soundness of all Binairo
  propagation rules and both full and efficient propagators.
- `Papers.«arxiv-2608.00768».binairoBacktrack_sound`,
  `Papers.«arxiv-2608.00768».binairoBacktrack_complete`,
  `Papers.«arxiv-2608.00768».binairoBacktrack_pruned_nodes_le`: soundness, completeness across all
  heuristics/optimizations, and search-node reduction under sound pruning.
-/

public section

namespace Papers.arxiv_2608_00768

/-! ### Partial Assignments and Basic Operations (`main.tex:211`) -/

/-- A partial Binairo assignment mapping each cell to `none` (empty) or `some b` (`0` or `1`). -/
abbrev BinairoPartial (n : ℕ) : Type :=
  Fin n × Fin n → Option Bool

/-- Update a partial Binairo assignment at cell `u` with value `b`. -/
@[expose] def binairoAssign {n : ℕ} (p : BinairoPartial n) (u : Fin n × Fin n) (b : Bool) :
    BinairoPartial n :=
  Function.update p u (some b)

/-- A total binary grid `sol` extends partial assignment `p` if it agrees on all assigned cells. -/
def BinairoExtends {n : ℕ} (p : BinairoPartial n) (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ c b, p c = some b → sol c = b

/-- Characterization of `BinairoExtends`. -/
theorem binairoExtends_iff {n : ℕ} {p : BinairoPartial n} {sol : Fin n × Fin n → Bool} :
    BinairoExtends p sol ↔ ∀ c b, p c = some b → sol c = b :=
  Iff.rfl

/-- Partial assignment `p₂` refines `p₁` if every cell assigned in `p₁` keeps the same value in
`p₂`. -/
def BinairoRefines {n : ℕ} (p₁ p₂ : BinairoPartial n) : Prop :=
  ∀ c b, p₁ c = some b → p₂ c = some b

/-- Characterization of `BinairoRefines`. -/
theorem binairoRefines_iff {n : ℕ} {p₁ p₂ : BinairoPartial n} :
    BinairoRefines p₁ p₂ ↔ ∀ c b, p₁ c = some b → p₂ c = some b :=
  Iff.rfl

/-- Number of currently unassigned cells in a partial Binairo assignment. -/
@[expose] def binairoUnassignedCount {n : ℕ} (p : BinairoPartial n) : ℕ :=
  (Finset.univ.filter fun c : Fin n × Fin n ↦ p c = none).card

theorem binairoRefines_refl {n : ℕ} (p : BinairoPartial n) : BinairoRefines p p :=
  fun _ _ h ↦ h

theorem binairoRefines_trans {n : ℕ} {p₁ p₂ p₃ : BinairoPartial n}
    (h12 : BinairoRefines p₁ p₂) (h23 : BinairoRefines p₂ p₃) : BinairoRefines p₁ p₃ :=
  fun c b h ↦ h23 c b (h12 c b h)

theorem binairoExtends_of_refines {n : ℕ} {p₁ p₂ : BinairoPartial n}
    {sol : Fin n × Fin n → Bool} (href : BinairoRefines p₁ p₂)
    (hext : BinairoExtends p₂ sol) : BinairoExtends p₁ sol :=
  fun c b h ↦ hext c b (href c b h)

theorem binairoUnassignedCount_le_of_refines {n : ℕ} {p₁ p₂ : BinairoPartial n}
    (href : BinairoRefines p₁ p₂) : binairoUnassignedCount p₂ ≤ binairoUnassignedCount p₁ := by
  unfold binairoUnassignedCount
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  cases h : p₁ c with
  | none => rfl
  | some b =>
    have h2 := href c b h
    rw [hc] at h2
    cases h2

theorem binairoUnassignedCount_le_sq {n : ℕ} (p : BinairoPartial n) :
    binairoUnassignedCount p ≤ n * n := by
  calc
    binairoUnassignedCount p ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n * n := by simp

theorem binairoUnassignedCount_assign_lt {n : ℕ} {p : BinairoPartial n} {u : Fin n × Fin n}
    (hu : p u = none) (b : Bool) :
    binairoUnassignedCount (binairoAssign p u b) < binairoUnassignedCount p := by
  unfold binairoUnassignedCount
  refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_cases hcu : c = u
    · subst hcu; simp [binairoAssign] at hc
    · simp only [binairoAssign, Function.update_of_ne hcu] at hc
      exact hc
  · have hu_mem : u ∈ Finset.univ.filter fun c : Fin n × Fin n ↦ p c = none := by
      simp [hu]
    have hu' := hsub hu_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    simp [binairoAssign] at hu'

theorem binairoExtends_assign_iff {n : ℕ} {p : BinairoPartial n} {u : Fin n × Fin n}
    {b : Bool} {sol : Fin n × Fin n → Bool} (hu : p u = none) :
    BinairoExtends (binairoAssign p u b) sol ↔ BinairoExtends p sol ∧ sol u = b := by
  rw [binairoExtends_iff, binairoExtends_iff]
  constructor
  · intro h
    refine ⟨fun c v hc ↦ ?_, h u b (by simp [binairoAssign])⟩
    have hne : c ≠ u := fun heq ↦ by subst heq; rw [hu] at hc; cases hc
    exact h c v (by simp [binairoAssign, hne, hc])
  · rintro ⟨hp, hsu⟩ c v hc
    by_cases hcu : c = u
    · subst hcu
      simp only [binairoAssign, Function.update_self, Option.some.injEq] at hc
      exact hc ▸ hsu
    · simp only [binairoAssign, Function.update_of_ne hcu] at hc
      exact hp c v hc

theorem binairoRespectsClues_iff_extends {n : ℕ} {P : BinairoPuzzle n}
    {sol : Fin n × Fin n → Bool} :
    BinairoRespectsClues P sol ↔ BinairoExtends P.clues sol := by
  rw [binairoRespectsClues_iff, binairoExtends_iff]

/-! ### Partial Validation and `IncrementalCheck` (`main.tex:256-259`) -/

/-- Number of cells in row `r` assigned value `b` under partial assignment `p`. -/
@[expose] def rowAssignedCount {n : ℕ} (p : BinairoPartial n) (r : Fin n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun c : Fin n ↦ p (r, c) = some b).card

/-- Number of cells in column `c` assigned value `b` under partial assignment `p`. -/
@[expose] def colAssignedCount {n : ℕ} (p : BinairoPartial n) (c : Fin n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ p (r, c) = some b).card

/-- Whether row `r` is completely assigned in partial assignment `p`. -/
def RowComplete {n : ℕ} (p : BinairoPartial n) (r : Fin n) : Prop :=
  ∀ c : Fin n, p (r, c) ≠ none

/-- Whether column `c` is completely assigned in partial assignment `p`. -/
def ColComplete {n : ℕ} (p : BinairoPartial n) (c : Fin n) : Prop :=
  ∀ r : Fin n, p (r, c) ≠ none

/-- Local partial validity constraints touching row `r`: balance quota (`≤ n / 2`), no assigned
triple in row `r`, and distinctness of row `r` from any other completed row (`main.tex:256-259`).
-/
def BinairoLocalRowValid {n : ℕ} (p : BinairoPartial n) (r : Fin n) : Prop :=
  (∀ b : Bool, rowAssignedCount p r b ≤ n / 2) ∧
  (∀ (c : Fin n), if hc : c.val + 2 < n then
    ∀ b : Bool, ¬(p (r, c) = some b ∧ p (r, ⟨c.val + 1, by omega⟩) = some b ∧
      p (r, ⟨c.val + 2, by omega⟩) = some b) else True) ∧
  (RowComplete p r → ∀ r' : Fin n, r' ≠ r → RowComplete p r' → ∃ c : Fin n, p (r, c) ≠ p (r', c))

/-- Local partial validity constraints touching column `c`: balance quota (`≤ n / 2`), no assigned
triple in column `c`, and distinctness of column `c` from any other completed column
(`main.tex:256-259`). -/
def BinairoLocalColValid {n : ℕ} (p : BinairoPartial n) (c : Fin n) : Prop :=
  (∀ b : Bool, colAssignedCount p c b ≤ n / 2) ∧
  (∀ (r : Fin n), if hr : r.val + 2 < n then
    ∀ b : Bool, ¬(p (r, c) = some b ∧ p (⟨r.val + 1, by omega⟩, c) = some b ∧
      p (⟨r.val + 2, by omega⟩, c) = some b) else True) ∧
  (ColComplete p c → ∀ c' : Fin n, c' ≠ c → ColComplete p c' → ∃ r : Fin n, p (r, c) ≠ p (r, c'))

/-- Full partial validity across all rows and columns of a partial Binairo assignment. -/
def BinairoPartialValid {n : ℕ} (p : BinairoPartial n) : Prop :=
  (∀ r : Fin n, BinairoLocalRowValid p r) ∧ (∀ c : Fin n, BinairoLocalColValid p c)

/-- Characterization of `BinairoLocalRowValid`. -/
theorem binairoLocalRowValid_iff {n : ℕ} {p : BinairoPartial n} {r : Fin n} :
    BinairoLocalRowValid p r ↔
      (∀ b : Bool, rowAssignedCount p r b ≤ n / 2) ∧
      (∀ (c : Fin n), if hc : c.val + 2 < n then
        ∀ b : Bool, ¬(p (r, c) = some b ∧ p (r, ⟨c.val + 1, by omega⟩) = some b ∧
          p (r, ⟨c.val + 2, by omega⟩) = some b) else True) ∧
      (RowComplete p r → ∀ r' : Fin n, r' ≠ r → RowComplete p r' →
        ∃ c : Fin n, p (r, c) ≠ p (r', c)) :=
  Iff.rfl

/-- Characterization of `BinairoLocalColValid`. -/
theorem binairoLocalColValid_iff {n : ℕ} {p : BinairoPartial n} {c : Fin n} :
    BinairoLocalColValid p c ↔
      (∀ b : Bool, colAssignedCount p c b ≤ n / 2) ∧
      (∀ (r : Fin n), if hr : r.val + 2 < n then
        ∀ b : Bool, ¬(p (r, c) = some b ∧ p (⟨r.val + 1, by omega⟩, c) = some b ∧
          p (⟨r.val + 2, by omega⟩, c) = some b) else True) ∧
      (ColComplete p c → ∀ c' : Fin n, c' ≠ c → ColComplete p c' →
        ∃ r : Fin n, p (r, c) ≠ p (r, c')) :=
  Iff.rfl

/-- Characterization of `BinairoPartialValid`. -/
theorem binairoPartialValid_iff {n : ℕ} {p : BinairoPartial n} :
    BinairoPartialValid p ↔
      (∀ r : Fin n, BinairoLocalRowValid p r) ∧ (∀ c : Fin n, BinairoLocalColValid p c) :=
  Iff.rfl

/-- Characterization of `RowComplete`. -/
theorem rowComplete_iff {n : ℕ} {p : BinairoPartial n} {r : Fin n} :
    RowComplete p r ↔ ∀ c : Fin n, p (r, c) ≠ none :=
  Iff.rfl

/-- Characterization of `ColComplete`. -/
theorem colComplete_iff {n : ℕ} {p : BinairoPartial n} {c : Fin n} :
    ColComplete p c ↔ ∀ r : Fin n, p (r, c) ≠ none :=
  Iff.rfl

instance instDecidableRowComplete {n : ℕ} (p : BinairoPartial n) (r : Fin n) :
    Decidable (RowComplete p r) :=
  decidable_of_iff' _ rowComplete_iff

instance instDecidableColComplete {n : ℕ} (p : BinairoPartial n) (c : Fin n) :
    Decidable (ColComplete p c) :=
  decidable_of_iff' _ colComplete_iff

instance instDecidableBinairoLocalRowValid {n : ℕ} (p : BinairoPartial n) (r : Fin n) :
    Decidable (BinairoLocalRowValid p r) :=
  decidable_of_iff' _ binairoLocalRowValid_iff

instance instDecidableBinairoLocalColValid {n : ℕ} (p : BinairoPartial n) (c : Fin n) :
    Decidable (BinairoLocalColValid p c) :=
  decidable_of_iff' _ binairoLocalColValid_iff

instance instDecidableBinairoPartialValid {n : ℕ} (p : BinairoPartial n) :
    Decidable (BinairoPartialValid p) :=
  decidable_of_iff' _ binairoPartialValid_iff

/-- Every partial assignment admitting a valid Binairo completion satisfies `BinairoPartialValid`.
-/
theorem binairoPartialValid_of_extends {n : ℕ} {P : BinairoPuzzle n} {p : BinairoPartial n}
    {sol : Fin n × Fin n → Bool} (hsol : IsBinairoSolution P sol) (hext : BinairoExtends p sol) :
    BinairoPartialValid p := by
  rcases isBinairoSolution_iff.mp hsol with ⟨_, hbal, htrip, hdist⟩
  have heven : Even n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, rfl⟩
    · exact even_of_binairoRowBalanced hpos (binairoBalanced_iff.mp hbal).1
  refine ⟨fun r ↦ ⟨?_, ?_, ?_⟩, fun c ↦ ⟨?_, ?_, ?_⟩⟩
  · intro b
    have hcard : (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = b).card = n / 2 := by
      have htrue := (binairoRowBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).1 r
      cases b with
      | true => exact htrue
      | false =>
        have hsum := card_false_add_card_true (fun c ↦ sol (r, c))
        rcases heven with ⟨m, rfl⟩
        omega
    rw [← hcard]
    exact Finset.card_le_card fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hext (r, c) b hc
  · intro c
    split_ifs with hc
    intro b ⟨h0, h1, h2⟩
    have hrt := binairoNoTripleRow_iff.mp (binairoNoTriple_iff.mp htrip).1 r c
    simp only [hc, ↓reduceDIte] at hrt
    exact hrt ⟨(hext _ _ h0).trans (hext _ _ h1).symm, (hext _ _ h1).trans (hext _ _ h2).symm⟩
  · intro hcr r' hne hcr'
    obtain ⟨c, hc⟩ := binairoRowsDistinct_iff.mp (binairoDistinct_iff.mp hdist).1 r r' hne.symm
    refine ⟨c, fun heq ↦ ?_⟩
    cases h1 : p (r, c) with
    | none => exact hcr c h1
    | some b =>
      have h2 : p (r', c) = some b := heq.symm.trans h1
      exact hc ((hext _ _ h1).trans (hext _ _ h2).symm)
  · intro b
    have hcard : (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = b).card = n / 2 := by
      have htrue := (binairoColBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).2 c
      cases b with
      | true => exact htrue
      | false =>
        have hsum := card_false_add_card_true (fun r ↦ sol (r, c))
        rcases heven with ⟨m, rfl⟩
        omega
    rw [← hcard]
    exact Finset.card_le_card fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hext (r, c) b hr
  · intro r
    split_ifs with hr
    intro b ⟨h0, h1, h2⟩
    have hct := binairoNoTripleCol_iff.mp (binairoNoTriple_iff.mp htrip).2 c r
    simp only [hr, ↓reduceDIte] at hct
    exact hct ⟨(hext _ _ h0).trans (hext _ _ h1).symm, (hext _ _ h1).trans (hext _ _ h2).symm⟩
  · intro hcc c' hne hcc'
    obtain ⟨r, hr⟩ := binairoColsDistinct_iff.mp (binairoDistinct_iff.mp hdist).2 c c' hne.symm
    refine ⟨r, fun heq ↦ ?_⟩
    cases h1 : p (r, c) with
    | none => exact hcc r h1
    | some b =>
      have h2 : p (r, c') = some b := heq.symm.trans h1
      exact hr ((hext _ _ h1).trans (hext _ _ h2).symm)

/-- **`IncrementalCheck` exact equivalence (`main.tex:256-259`)**: given a partially valid
assignment `p` and an unassigned cell `(r, c)`, assigning `(r, c) := b` preserves global
`BinairoPartialValid` **if and only if** the local constraints for row `r` and column `c` hold. -/
theorem binairoIncrementalCheck_iff {n : ℕ} {p : BinairoPartial n}
    (hvalid : BinairoPartialValid p) {r c : Fin n} (b : Bool) :
    BinairoPartialValid (binairoAssign p (r, c) b) ↔
      BinairoLocalRowValid (binairoAssign p (r, c) b) r ∧
        BinairoLocalColValid (binairoAssign p (r, c) b) c := by
  set p' := binairoAssign p (r, c) b
  have hrow_unchanged : ∀ r' : Fin n, r' ≠ r → ∀ c' : Fin n, p' (r', c') = p (r', c') := by
    intro r' hr' c'
    have hne : (r', c') ≠ (r, c) := fun h ↦ hr' (Prod.mk.inj h).1
    exact Function.update_of_ne hne _ _
  have hcol_unchanged : ∀ c' : Fin n, c' ≠ c → ∀ r' : Fin n, p' (r', c') = p (r', c') := by
    intro c' hc' r'
    have hne : (r', c') ≠ (r, c) := fun h ↦ hc' (Prod.mk.inj h).2
    exact Function.update_of_ne hne _ _
  constructor
  · intro hv
    exact ⟨hv.1 r, hv.2 c⟩
  · rintro ⟨hrv, hcv⟩
    refine ⟨fun r' ↦ ?_, fun c' ↦ ?_⟩
    · by_cases heq : r' = r
      · exact heq ▸ hrv
      · have hv_old := hvalid.1 r'
        refine ⟨?_, ?_, ?_⟩
        · intro val
          have hcnt : rowAssignedCount p' r' val = rowAssignedCount p r' val := by
            unfold rowAssignedCount
            congr 1; ext j; simp [hrow_unchanged r' heq j]
          rw [hcnt]; exact hv_old.1 val
        · intro j
          split_ifs with hj
          intro val
          simp only [hrow_unchanged r' heq]
          have hold := hv_old.2.1 j
          simp only [hj, ↓reduceDIte] at hold
          exact hold val
        · intro hcr' r'' hne hcr''
          by_cases hr'' : r'' = r
          · subst hr''
            obtain ⟨j, hj⟩ := hrv.2.2 hcr'' r' (Ne.symm hne) hcr'
            exact ⟨j, hj.symm⟩
          · have hcr'_old : RowComplete p r' := fun j ↦ by
              rw [← hrow_unchanged r' heq j]; exact hcr' j
            have hcr''_old : RowComplete p r'' := fun j ↦ by
              rw [← hrow_unchanged r'' hr'' j]; exact hcr'' j
            obtain ⟨j, hj⟩ := hv_old.2.2 hcr'_old r'' hne hcr''_old
            exact ⟨j, by rwa [hrow_unchanged r' heq j, hrow_unchanged r'' hr'' j]⟩
    · by_cases heq : c' = c
      · exact heq ▸ hcv
      · have hv_old := hvalid.2 c'
        refine ⟨?_, ?_, ?_⟩
        · intro val
          have hcnt : colAssignedCount p' c' val = colAssignedCount p c' val := by
            unfold colAssignedCount
            congr 1; ext i; simp [hcol_unchanged c' heq i]
          rw [hcnt]; exact hv_old.1 val
        · intro i
          split_ifs with hi
          intro val
          simp only [hcol_unchanged c' heq]
          have hold := hv_old.2.1 i
          simp only [hi, ↓reduceDIte] at hold
          exact hold val
        · intro hcc' c'' hne hcc''
          by_cases hc'' : c'' = c
          · subst hc''
            obtain ⟨i, hi⟩ := hcv.2.2 hcc'' c' (Ne.symm hne) hcc'
            exact ⟨i, hi.symm⟩
          · have hcc'_old : ColComplete p c' := fun i ↦ by
              rw [← hcol_unchanged c' heq i]; exact hcc' i
            have hcc''_old : ColComplete p c'' := fun i ↦ by
              rw [← hcol_unchanged c'' hc'' i]; exact hcc'' i
            obtain ⟨i, hi⟩ := hv_old.2.2 hcc'_old c'' hne hcc''_old
            exact ⟨i, by rwa [hcol_unchanged c' heq i, hcol_unchanged c'' hc'' i]⟩

/-! ### Deterministic Binairo Constraint Propagation Rules (`Propagation` & `EfficientPropagation`)
(`main.tex:220, 223-226, 265-267`) -/

/-- **Rule B1 (Adjacent-pair forcing `XX_` / `_XX`)**: if two consecutive cells in a row have the
same value `b`, the adjacent third cell must take `!b`. -/
theorem binairoPropPair_row_sound {n : ℕ} {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) (r : Fin n) (c : ℕ) (hc : c + 2 < n) (b : Bool) :
    (sol (r, ⟨c, by omega⟩) = b → sol (r, ⟨c + 1, by omega⟩) = b →
      sol (r, ⟨c + 2, by omega⟩) = !b) ∧
    (sol (r, ⟨c + 1, by omega⟩) = b → sol (r, ⟨c + 2, by omega⟩) = b →
      sol (r, ⟨c, by omega⟩) = !b) := by
  have hrt := (binairoNoTriple_iff.mp (isBinairoSolution_iff.mp hsol).2.2.1).1
  have hno := binairoNoTripleRow_iff.mp hrt r ⟨c, by omega⟩
  simp only [hc, ↓reduceDIte] at hno
  constructor
  · intro h0 h1
    cases h2 : sol (r, ⟨c + 2, by omega⟩) <;> cases b <;> simp_all
  · intro h1 h2
    cases h0 : sol (r, ⟨c, by omega⟩) <;> cases b <;> simp_all

/-- **Rule B1 (Column adjacent-pair forcing `XX_` / `_XX`)**: column analogue of
`binairoPropPair_row_sound`. -/
theorem binairoPropPair_col_sound {n : ℕ} {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) (c : Fin n) (r : ℕ) (hr : r + 2 < n) (b : Bool) :
    (sol (⟨r, by omega⟩, c) = b → sol (⟨r + 1, by omega⟩, c) = b →
      sol (⟨r + 2, by omega⟩, c) = !b) ∧
    (sol (⟨r + 1, by omega⟩, c) = b → sol (⟨r + 2, by omega⟩, c) = b →
      sol (⟨r, by omega⟩, c) = !b) := by
  have hct := (binairoNoTriple_iff.mp (isBinairoSolution_iff.mp hsol).2.2.1).2
  have hno := binairoNoTripleCol_iff.mp hct c ⟨r, by omega⟩
  simp only [hr, ↓reduceDIte] at hno
  constructor
  · intro h0 h1
    cases h2 : sol (⟨r + 2, by omega⟩, c) <;> cases b <;> simp_all
  · intro h1 h2
    cases h0 : sol (⟨r, by omega⟩, c) <;> cases b <;> simp_all

/-- **Rule B2 (Gap forcing `X_X`)**: if cells at `k` and `k + 2` in a row or column carry the same
value `b`, then the middle cell `k + 1` must carry `!b`. -/
theorem binairoPropGap_sound {n : ℕ} {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) :
    (∀ (r : Fin n) (c : ℕ) (hc : c + 2 < n) (b : Bool),
      sol (r, ⟨c, by omega⟩) = b → sol (r, ⟨c + 2, by omega⟩) = b →
      sol (r, ⟨c + 1, by omega⟩) = !b) ∧
    (∀ (c : Fin n) (r : ℕ) (hr : r + 2 < n) (b : Bool),
      sol (⟨r, by omega⟩, c) = b → sol (⟨r + 2, by omega⟩, c) = b →
      sol (⟨r + 1, by omega⟩, c) = !b) := by
  rcases binairoNoTriple_iff.mp (isBinairoSolution_iff.mp hsol).2.2.1 with ⟨hrt, hct⟩
  refine ⟨fun r c hc b h0 h2 ↦ ?_, fun c r hr b h0 h2 ↦ ?_⟩
  · have hno := binairoNoTripleRow_iff.mp hrt r ⟨c, by omega⟩
    simp only [hc, ↓reduceDIte] at hno
    cases h1 : sol (r, ⟨c + 1, by omega⟩) <;> cases b <;> simp_all
  · have hno := binairoNoTripleCol_iff.mp hct c ⟨r, by omega⟩
    simp only [hr, ↓reduceDIte] at hno
    cases h1 : sol (⟨r + 1, by omega⟩, c) <;> cases b <;> simp_all

/-- **Rule B3 (Balance quota forcing)**: if row `r` (or column `c`) already has `n / 2` cells
assigned `b` in partial assignment `p`, then every unassigned cell in that row (or column) must
take `!b` in any valid completion. -/
theorem binairoPropQuota_sound {n : ℕ} {P : BinairoPuzzle n} {p : BinairoPartial n}
    {sol : Fin n × Fin n → Bool} (hsol : IsBinairoSolution P sol) (hext : BinairoExtends p sol) :
    (∀ (r c : Fin n) (b : Bool), p (r, c) = none → rowAssignedCount p r b = n / 2 →
      sol (r, c) = !b) ∧
    (∀ (r c : Fin n) (b : Bool), p (r, c) = none → colAssignedCount p c b = n / 2 →
      sol (r, c) = !b) := by
  have hbal := (isBinairoSolution_iff.mp hsol).2.1
  have heven : Even n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, rfl⟩
    · exact even_of_binairoRowBalanced hpos (binairoBalanced_iff.mp hbal).1
  refine ⟨fun r c b hpc hcnt ↦ ?_, fun r c b hpc hcnt ↦ ?_⟩
  · by_contra hne
    have hsb : sol (r, c) = b := by cases h : sol (r, c) <;> cases b <;> simp_all
    let S := Finset.univ.filter fun j : Fin n ↦ p (r, j) = some b
    let T := Finset.univ.filter fun j : Fin n ↦ sol (r, j) = b
    have hsub : insert c S ⊆ T := by
      intro j hj
      simp only [Finset.mem_insert, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact hsb
      · exact hext (r, j) b hj
    have hnotmem : c ∉ S := by simp [S, hpc]
    have hcard_le : S.card + 1 ≤ T.card := by
      rw [← Finset.card_insert_of_notMem hnotmem]
      exact Finset.card_le_card hsub
    have hT : T.card = n / 2 := by
      have htrue := (binairoRowBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).1 r
      cases b with
      | true => exact htrue
      | false =>
        have hsum := card_false_add_card_true (fun j ↦ sol (r, j))
        rcases heven with ⟨m, rfl⟩
        dsimp only [T]
        omega
    change S.card = n / 2 at hcnt
    omega
  · by_contra hne
    have hsb : sol (r, c) = b := by cases h : sol (r, c) <;> cases b <;> simp_all
    let S := Finset.univ.filter fun i : Fin n ↦ p (i, c) = some b
    let T := Finset.univ.filter fun i : Fin n ↦ sol (i, c) = b
    have hsub : insert r S ⊆ T := by
      intro i hi
      simp only [Finset.mem_insert, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi
      · exact hsb
      · exact hext (i, c) b hi
    have hnotmem : r ∉ S := by simp [S, hpc]
    have hcard_le : S.card + 1 ≤ T.card := by
      rw [← Finset.card_insert_of_notMem hnotmem]
      exact Finset.card_le_card hsub
    have hT : T.card = n / 2 := by
      have htrue := (binairoColBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).2 c
      cases b with
      | true => exact htrue
      | false =>
        have hsum := card_false_add_card_true (fun i ↦ sol (i, c))
        rcases heven with ⟨m, rfl⟩
        dsimp only [T]
        omega
    change S.card = n / 2 at hcnt
    omega

/-- **Rule B4 (Two-slot row uniqueness forcing)**: if distinct rows `r₁ ≠ r₂` agree outside two
columns `c₁ ≠ c₂` where row `r₁` has opposite values, then row `r₂` must take the flipped values
at `c₁` and `c₂`. -/
theorem binairoPropUnique_row_sound {n : ℕ} {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) {r₁ r₂ c₁ c₂ : Fin n} (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂)
    (hagree : ∀ c : Fin n, c ≠ c₁ → c ≠ c₂ → sol (r₂, c) = sol (r₁, c))
    (hopp : sol (r₁, c₁) ≠ sol (r₁, c₂)) :
    sol (r₂, c₁) = !sol (r₁, c₁) ∧ sol (r₂, c₂) = !sol (r₁, c₂) := by
  have hbal := (isBinairoSolution_iff.mp hsol).2.1
  have hdist := (binairoDistinct_iff.mp (isBinairoSolution_iff.mp hsol).2.2.2).1
  have heven : Even n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, rfl⟩
    · exact even_of_binairoRowBalanced hpos (binairoBalanced_iff.mp hbal).1
  have hcard1 := (binairoRowBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).1 r₁
  have hcard2 := (binairoRowBalanced_iff_card_true heven).mp (binairoBalanced_iff.mp hbal).1 r₂
  have hsplit : ∀ r : Fin n,
      (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = true).card =
        (if sol (r, c₁) = true then 1 else 0) + (if sol (r, c₂) = true then 1 else 0) +
        ((Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂).filter
          fun c : Fin n ↦ sol (r, c) = true).card := by
    intro r
    have hdisj1 : Disjoint ({c₁, c₂} : Finset (Fin n))
        (Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂) := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      rcases hx with rfl | rfl <;> intro h1 h2 <;> simp_all
    have hunion : ({c₁, c₂} : Finset (Fin n)) ∪
        (Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      tauto
    have hflt : (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = true) =
        (({c₁, c₂} : Finset (Fin n)).filter fun c ↦ sol (r, c) = true) ∪
        ((Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂).filter
          fun c ↦ sol (r, c) = true) := by
      rw [← Finset.filter_union, hunion]
    have hdisj2 : Disjoint (({c₁, c₂} : Finset (Fin n)).filter fun c ↦ sol (r, c) = true)
        ((Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂).filter
          fun c ↦ sol (r, c) = true) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj1
    rw [hflt, Finset.card_union_of_disjoint hdisj2]
    have hpair : (({c₁, c₂} : Finset (Fin n)).filter fun c ↦ sol (r, c) = true).card =
        (if sol (r, c₁) = true then 1 else 0) + (if sol (r, c₂) = true then 1 else 0) := by
      have hne_mem : c₁ ∉ ({c₂} : Finset (Fin n)) := by simp [hc]
      rw [Finset.filter_insert, Finset.filter_singleton]
      split_ifs with h1 h2
      · rw [Finset.card_insert_of_notMem (by simp [hc]), Finset.card_singleton]
      · simp
      · simp
      · simp
    rw [hpair]
  have hrest : ((Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂).filter
        fun c : Fin n ↦ sol (r₂, c) = true).card =
      ((Finset.univ.filter fun c : Fin n ↦ c ≠ c₁ ∧ c ≠ c₂).filter
        fun c : Fin n ↦ sol (r₁, c) = true).card := by
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨h1, h2⟩, (hagree c h1 h2).symm.trans hs⟩
    · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨h1, h2⟩, (hagree c h1 h2).trans hs⟩
  have hs1 := hsplit r₁
  have hs2 := hsplit r₂
  have hsum_eq : (if sol (r₂, c₁) = true then 1 else 0) +
      (if sol (r₂, c₂) = true then 1 else 0) =
      (if sol (r₁, c₁) = true then 1 else 0) +
      (if sol (r₁, c₂) = true then 1 else 0) := by omega
  have hdiff : ∃ c : Fin n, sol (r₁, c) ≠ sol (r₂, c) :=
    binairoRowsDistinct_iff.mp hdist r₁ r₂ hr
  have hnotboth : ¬(sol (r₂, c₁) = sol (r₁, c₁) ∧ sol (r₂, c₂) = sol (r₁, c₂)) := by
    rintro ⟨he1, he2⟩
    obtain ⟨c, hne⟩ := hdiff
    by_cases hc1 : c = c₁
    · subst hc1; exact hne he1.symm
    · by_cases hc2 : c = c₂
      · subst hc2; exact hne he2.symm
      · exact hne (hagree c hc1 hc2).symm
  cases h11 : sol (r₁, c₁) <;> cases h12 : sol (r₁, c₂) <;>
    cases h21 : sol (r₂, c₁) <;> cases h22 : sol (r₂, c₂) <;> simp_all

/-- Compute a forced Boolean value (if any) for an unassigned cell `(r, c)` by checking Rules B1
(`XX_`/`_XX`), B2 (`X_X`), and B3 (row/column balance quota) on row `r` and column `c`. Returns
`some none` on immediate contradiction (both `false` and `true` forced), `some (some b)` if `b` is
uniquely forced, and `none` if unconstrained. -/
@[expose] def binairoForcedAt {n : ℕ} (p : BinairoPartial n) (u : Fin n × Fin n) :
    Option (Option Bool) :=
  match p u with
  | some _ => none
  | none =>
    let r := u.1
    let c := u.2
    let rowForce (b : Bool) : Bool :=
      (if h : 2 ≤ c.val then
        p (r, ⟨c.val - 2, by omega⟩) == some (!b) &&
        p (r, ⟨c.val - 1, by omega⟩) == some (!b) else false) ||
      (if h : 1 ≤ c.val ∧ c.val + 1 < n then
        p (r, ⟨c.val - 1, by omega⟩) == some (!b) &&
        p (r, ⟨c.val + 1, by omega⟩) == some (!b) else false) ||
      (if h : c.val + 2 < n then
        p (r, ⟨c.val + 1, by omega⟩) == some (!b) &&
        p (r, ⟨c.val + 2, by omega⟩) == some (!b) else false) ||
      (rowAssignedCount p r (!b) == n / 2)
    let colForce (b : Bool) : Bool :=
      (if h : 2 ≤ r.val then
        p (⟨r.val - 2, by omega⟩, c) == some (!b) &&
        p (⟨r.val - 1, by omega⟩, c) == some (!b) else false) ||
      (if h : 1 ≤ r.val ∧ r.val + 1 < n then
        p (⟨r.val - 1, by omega⟩, c) == some (!b) &&
        p (⟨r.val + 1, by omega⟩, c) == some (!b) else false) ||
      (if h : r.val + 2 < n then
        p (⟨r.val + 1, by omega⟩, c) == some (!b) &&
        p (⟨r.val + 2, by omega⟩, c) == some (!b) else false) ||
      (colAssignedCount p c (!b) == n / 2)
    let mustFalse := rowForce false || colForce false
    let mustTrue := rowForce true || colForce true
    if mustFalse && mustTrue then some none
    else if mustFalse then some (some false)
    else if mustTrue then some (some true)
    else none

private theorem binairoForcedAt_sound {n : ℕ} {P : BinairoPuzzle n} {p : BinairoPartial n}
    {sol : Fin n × Fin n → Bool} (hsol : IsBinairoSolution P sol) (hext : BinairoExtends p sol)
    {u : Fin n × Fin n} :
    (binairoForcedAt p u ≠ some none) ∧
    (∀ b, binairoForcedAt p u = some (some b) → p u = none ∧ sol u = b) := by
  unfold binairoForcedAt
  cases hpu : p u with
  | some _ => simp
  | none =>
    rcases u with ⟨r, c⟩
    have hforce_sound : ∀ b : Bool,
        (((if h : 2 ≤ c.val then
            p (r, ⟨c.val - 2, by omega⟩) == some (!b) &&
            p (r, ⟨c.val - 1, by omega⟩) == some (!b) else false) ||
          (if h : 1 ≤ c.val ∧ c.val + 1 < n then
            p (r, ⟨c.val - 1, by omega⟩) == some (!b) &&
            p (r, ⟨c.val + 1, by omega⟩) == some (!b) else false) ||
          (if h : c.val + 2 < n then
            p (r, ⟨c.val + 1, by omega⟩) == some (!b) &&
            p (r, ⟨c.val + 2, by omega⟩) == some (!b) else false) ||
          (rowAssignedCount p r (!b) == n / 2)) ||
         ((if h : 2 ≤ r.val then
            p (⟨r.val - 2, by omega⟩, c) == some (!b) &&
            p (⟨r.val - 1, by omega⟩, c) == some (!b) else false) ||
          (if h : 1 ≤ r.val ∧ r.val + 1 < n then
            p (⟨r.val - 1, by omega⟩, c) == some (!b) &&
            p (⟨r.val + 1, by omega⟩, c) == some (!b) else false) ||
          (if h : r.val + 2 < n then
            p (⟨r.val + 1, by omega⟩, c) == some (!b) &&
            p (⟨r.val + 2, by omega⟩, c) == some (!b) else false) ||
          (colAssignedCount p c (!b) == n / 2))) = true → sol (r, c) = b := by
      intro b h
      simp only [Bool.or_eq_true] at h
      rcases h with (((h1 | h2) | h3) | h4) | (((h5 | h6) | h7) | h8)
      · by_cases hc : 2 ≤ c.val
        · simp only [hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h1
          have hpair := (binairoPropPair_row_sound hsol r (c.val - 2) (by omega) (!b)).1
            (hext _ _ h1.1)
            (by convert hext _ _ h1.2 using 2; exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
          have heq : (⟨c.val - 2 + 2, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
          rw [heq, Bool.not_not] at hpair
          exact hpair
        · simp [hc] at h1
      · by_cases hc : 1 ≤ c.val ∧ c.val + 1 < n
        · simp only [hc, and_self, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
          have hgap := (binairoPropGap_sound hsol).1 r (c.val - 1) (by omega) (!b)
            (hext _ _ h2.1)
            (by convert hext _ _ h2.2 using 2; exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
          have heq : (⟨c.val - 1 + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
          rw [heq, Bool.not_not] at hgap
          exact hgap
        · simp [hc] at h2
      · by_cases hc : c.val + 2 < n
        · simp only [hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h3
          have hpair := (binairoPropPair_row_sound hsol r c.val hc (!b)).2
            (hext _ _ h3.1) (hext _ _ h3.2)
          simpa using hpair
        · simp [hc] at h3
      · simp only [beq_iff_eq] at h4
        simpa using (binairoPropQuota_sound hsol hext).1 r c (!b) hpu h4
      · by_cases hr : 2 ≤ r.val
        · simp only [hr, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h5
          have hpair := (binairoPropPair_col_sound hsol c (r.val - 2) (by omega) (!b)).1
            (hext _ _ h5.1)
            (by convert hext _ _ h5.2 using 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl)
          have heq : (⟨r.val - 2 + 2, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
          rw [heq, Bool.not_not] at hpair
          exact hpair
        · simp [hr] at h5
      · by_cases hr : 1 ≤ r.val ∧ r.val + 1 < n
        · simp only [hr, and_self, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h6
          have hgap := (binairoPropGap_sound hsol).2 c (r.val - 1) (by omega) (!b)
            (hext _ _ h6.1)
            (by convert hext _ _ h6.2 using 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl)
          have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
          rw [heq, Bool.not_not] at hgap
          exact hgap
        · simp [hr] at h6
      · by_cases hr : r.val + 2 < n
        · simp only [hr, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h7
          have hpair := (binairoPropPair_col_sound hsol c r.val hr (!b)).2
            (hext _ _ h7.1) (hext _ _ h7.2)
          simpa using hpair
        · simp [hr] at h7
      · simp only [beq_iff_eq] at h8
        simpa using (binairoPropQuota_sound hsol hext).2 r c (!b) hpu h8
    have aux : ∀ (mf mt : Bool), (mf = true → sol (r, c) = false) →
        (mt = true → sol (r, c) = true) →
        ((if mf && mt then some none
          else if mf then some (some false)
          else if mt then some (some true)
          else none) ≠ some none) ∧
        (∀ b, (if mf && mt then some none
          else if mf then some (some false)
          else if mt then some (some true)
          else none) = some (some b) → (none : Option Bool) = none ∧ sol (r, c) = b) := by
      intro mf mt hf ht
      cases mf <;> cases mt
      · exact ⟨(fun h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
      · refine ⟨(fun h ↦ nomatch h), fun b hb ↦ ?_⟩
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨rfl, ht rfl⟩
      · refine ⟨(fun h ↦ nomatch h), fun b hb ↦ ?_⟩
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨rfl, hf rfl⟩
      · exfalso
        have h1 := hf rfl
        have h2 := ht rfl
        rw [h1] at h2
        cases h2
    dsimp only
    exact aux _ _ (hforce_sound false) (hforce_sound true)

/-- One propagation step over a specified candidate cell list `scope` (scanning `allCells n` for
full `Propagation`, or `rowCells n r ++ colCells n c` for `EfficientPropagation`;
`main.tex:223-226, 265-267`). -/
@[expose] def binairoPropagateInScope {n : ℕ} (scope : List (Fin n × Fin n))
    (p : BinairoPartial n) : Option (BinairoPartial n × Bool) :=
  if !decide (BinairoPartialValid p) then none
  else
    match scope.findSome? fun u ↦ (binairoForcedAt p u).map fun res ↦ (u, res) with
    | none => some (p, false)
    | some (_, none) => none
    | some (u, some b) => some (binairoAssign p u b, true)

/-- Iterated propagation over a cell scope. -/
@[expose] def binairoPropagateScopeAux {n : ℕ} (scope : List (Fin n × Fin n)) :
    ℕ → BinairoPartial n → Option (BinairoPartial n)
  | 0, p => if decide (BinairoPartialValid p) then some p else none
  | fuel + 1, p =>
    match binairoPropagateInScope scope p with
    | none => none
    | some (p', false) => some p'
    | some (p', true) => binairoPropagateScopeAux scope fuel p'

/-- Full Binairo constraint propagation across all grid cells (`Propagation`,
`main.tex:223-226`). -/
@[expose] def binairoPropagate {n : ℕ} (p : BinairoPartial n) : Option (BinairoPartial n) :=
  binairoPropagateScopeAux (allCells n) (n * n) p

/-- Region-restricted Binairo constraint propagation limited to row `u.1` and column `u.2`
directly affected by the most recent assignment at `u` (`EfficientPropagation`,
`main.tex:265-267`). -/
@[expose] def binairoEfficientPropagate {n : ℕ} (u : Fin n × Fin n) (p : BinairoPartial n) :
    Option (BinairoPartial n) :=
  binairoPropagateScopeAux (rowCells n u.1 ++ colCells n u.2) (2 * n) p

private theorem binairoPropagateInScope_spec {n : ℕ} (scope : List (Fin n × Fin n))
    (p : BinairoPartial n) :
    (∀ p' ch, binairoPropagateInScope scope p = some (p', ch) → BinairoRefines p p') ∧
    (∀ (P : BinairoPuzzle n) (sol : Fin n × Fin n → Bool),
      IsBinairoSolution P sol → BinairoExtends p sol →
      ∃ p' ch, binairoPropagateInScope scope p = some (p', ch) ∧ BinairoExtends p' sol) := by
  unfold binairoPropagateInScope
  by_cases hv : BinairoPartialValid p
  · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfind : scope.findSome? fun u ↦ (binairoForcedAt p u).map fun res ↦ (u, res) with
    | none =>
      exact ⟨fun p' ch h ↦ (Prod.mk.inj (Option.some.inj h)).1 ▸ binairoRefines_refl p,
        fun _ _ _ hext ↦ ⟨p, false, rfl, hext⟩⟩
    | some res =>
      obtain ⟨_, u, _, _, hfu, _⟩ := List.findSome?_eq_some_iff.mp hfind
      cases hfa : binairoForcedAt p u with
      | none => simp [hfa] at hfu
      | some opt =>
        simp only [hfa, Option.map_some, Option.some.injEq] at hfu
        subst hfu
        cases opt with
        | none =>
          constructor
          · intro _ _ h; cases h
          · intro P sol hsol hext
            exact False.elim ((binairoForcedAt_sound hsol hext).1 hfa)
        | some b =>
          have hpu : p u = none := by
            unfold binairoForcedAt at hfa
            cases h : p u with
            | none => rfl
            | some _ => simp [h] at hfa
          refine ⟨fun p' ch h ↦ ?_, fun P sol hsol hext ↦ ?_⟩
          · have hp' := (Prod.mk.inj (Option.some.inj h)).1
            rw [← hp']
            intro x v hx
            have hne : x ≠ u := fun heq ↦ by subst heq; rw [hpu] at hx; cases hx
            simp [binairoAssign, Function.update_of_ne hne, hx]
          · have hsb := ((binairoForcedAt_sound hsol hext).2 b hfa).2
            exact ⟨binairoAssign p u b, true, rfl, (binairoExtends_assign_iff hpu).mpr ⟨hext, hsb⟩⟩
  · simp only [hv, decide_false, Bool.not_false, ↓reduceIte]
    constructor
    · intro _ _ h; cases h
    · intro P sol hsol hext
      exact False.elim (hv (binairoPartialValid_of_extends hsol hext))

private theorem binairoPropagateScopeAux_spec {n : ℕ} (scope : List (Fin n × Fin n)) (fuel : ℕ)
    (p : BinairoPartial n) :
    (∀ p', binairoPropagateScopeAux scope fuel p = some p' → BinairoRefines p p') ∧
    (∀ (P : BinairoPuzzle n) (sol : Fin n × Fin n → Bool),
      IsBinairoSolution P sol → BinairoExtends p sol →
      ∃ p', binairoPropagateScopeAux scope fuel p = some p' ∧
        BinairoRefines p p' ∧ BinairoExtends p' sol) := by
  induction fuel generalizing p with
  | zero =>
    unfold binairoPropagateScopeAux
    by_cases hv : BinairoPartialValid p
    · simp only [hv, decide_true, ↓reduceIte]
      exact ⟨fun p' h ↦ Option.some.inj h ▸ binairoRefines_refl p,
        fun _ _ _ hext ↦ ⟨p, rfl, binairoRefines_refl p, hext⟩⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _ h; cases h
      · intro P sol hsol hext
        exact False.elim (hv (binairoPartialValid_of_extends hsol hext))
  | succ fuel ih =>
    unfold binairoPropagateScopeAux
    have ⟨href1, hsound1⟩ := binairoPropagateInScope_spec scope p
    cases hstep : binairoPropagateInScope scope p with
    | none =>
      constructor
      · intro _ h; cases h
      · intro P sol hsol hext
        obtain ⟨p', ch, h1, _⟩ := hsound1 P sol hsol hext
        rw [hstep] at h1; cases h1
    | some pb =>
      rcases pb with ⟨p₁, ch⟩
      cases ch with
      | false =>
        refine ⟨fun p' h ↦ Option.some.inj h ▸ href1 p₁ false hstep, fun P sol hsol hext ↦ ?_⟩
        obtain ⟨p₁', ch', h1, hext1⟩ := hsound1 P sol hsol hext
        rw [hstep] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨p₁, rfl, href1 p₁ false hstep, hext1⟩
      | true =>
        have ⟨href2, hsound2⟩ := ih p₁
        refine ⟨fun p' h ↦ binairoRefines_trans (href1 p₁ true hstep) (href2 p' h),
          fun P sol hsol hext ↦ ?_⟩
        obtain ⟨p₁', ch', h1, hext1⟩ := hsound1 P sol hsol hext
        rw [hstep] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        obtain ⟨p', hp', href', hext'⟩ := hsound2 P sol hsol hext1
        exact ⟨p', hp', binairoRefines_trans (href1 p₁ true hstep) href', hext'⟩

/-- **Soundness of full Binairo propagation (`Propagation`, `main.tex:223-226`)**. -/
theorem binairoPropagate_sound {n : ℕ} {P : BinairoPuzzle n} {p : BinairoPartial n}
    {sol : Fin n × Fin n → Bool} (hsol : IsBinairoSolution P sol) (hext : BinairoExtends p sol) :
    ∃ p', binairoPropagate p = some p' ∧ BinairoRefines p p' ∧ BinairoExtends p' sol :=
  (binairoPropagateScopeAux_spec (allCells n) (n * n) p).2 P sol hsol hext

/-- `binairoPropagate` only refines partial assignments. -/
theorem binairoPropagate_refines {n : ℕ} {p p' : BinairoPartial n}
    (h : binairoPropagate p = some p') : BinairoRefines p p' :=
  (binairoPropagateScopeAux_spec (allCells n) (n * n) p).1 p' h

/-- **Soundness of region-restricted `EfficientPropagation` (`main.tex:265-267`)**. -/
theorem binairoEfficientPropagate_sound {n : ℕ} {P : BinairoPuzzle n} (u : Fin n × Fin n)
    {p : BinairoPartial n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) (hext : BinairoExtends p sol) :
    ∃ p', binairoEfficientPropagate u p = some p' ∧ BinairoRefines p p' ∧ BinairoExtends p' sol :=
  (binairoPropagateScopeAux_spec (rowCells n u.1 ++ colCells n u.2) (2 * n) p).2 P sol hsol hext

/-- `binairoEfficientPropagate` only refines partial assignments. -/
theorem binairoEfficientPropagate_refines {n : ℕ} (u : Fin n × Fin n) {p p' : BinairoPartial n}
    (h : binairoEfficientPropagate u p = some p') : BinairoRefines p p' :=
  (binairoPropagateScopeAux_spec (rowCells n u.1 ++ colCells n u.2) (2 * n) p).1 p' h

/-! ### Parameterized Binairo Backtracking Solver (`CellScore`, `BalancedValueOrder`, Pruning)
(`main.tex:209-226, 233-236, 261-263, 330`) -/

/-- Variable-selection heuristic for Binairo backtracking (`CellScore`; `main.tex:233-236`). -/
structure BinairoVarHeuristic (n : ℕ) : Type where
  /-- Select the next unassigned cell, or `none` if all cells are assigned. -/
  select : BinairoPartial n → Option (Fin n × Fin n)
  /-- Any selected cell is currently unassigned. -/
  select_some_none : ∀ p u, select p = some u → p u = none
  /-- Returning `none` guarantees every cell is assigned. -/
  select_none_complete : ∀ p, select p = none → ∀ u, p u ≠ none

/-- Baseline row-major first-unassigned variable selector for Binairo. -/
@[expose] def binairoFirstUnassigned (n : ℕ) : BinairoVarHeuristic n where
  select p := (allCells n).find? fun u ↦ p u == none
  select_some_none p u h := by simpa using List.find?_some h
  select_none_complete p h u hpu :=
    List.find?_eq_none.mp h u (mem_allCells u) (by simp [hpu])

/-- Value-ordering heuristic for Binairo backtracking (`BalancedValueOrder`;
`main.tex:261-263`). -/
structure BinairoValOrder (n : ℕ) : Type where
  /-- Preferred first Boolean value to try at cell `u` under partial state `p`. -/
  first : BinairoPartial n → Fin n × Fin n → Bool

/-- `BalancedValueOrder` (`main.tex:261-263`): prefers the less frequent value in the cell's row
and column to maintain balance between `0`s and `1`s. -/
@[expose] def balancedValueOrder (n : ℕ) : BinairoValOrder n where
  first p u :=
    let zeros := rowAssignedCount p u.1 false + colAssignedCount p u.2 false
    let ones := rowAssignedCount p u.1 true + colAssignedCount p u.2 true
    decide (ones < zeros)

/-- Composable sound propagation / pruning operator for Binairo backtracking
(`main.tex:217-226, 330`). -/
structure BinairoSoundPruner {n : ℕ} (P : BinairoPuzzle n) : Type where
  /-- Refine `p` or prune the branch (`none`). -/
  step : BinairoPartial n → Option (BinairoPartial n)
  /-- `step` never overwrites already-assigned cells. -/
  refines : ∀ p p', step p = some p' → BinairoRefines p p'
  /-- Every valid Binairo solution extending `p` survives `step` and extends `p'`. -/
  sound : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol →
    ∃ p', step p = some p' ∧ BinairoExtends p' sol

/-- Identity pruner corresponding to plain Binairo backtracking (`main.tex:332`). -/
@[expose] def binairoIdPruner {n : ℕ} (P : BinairoPuzzle n) : BinairoSoundPruner P where
  step p := some p
  refines p _ h := Option.some.inj h ▸ binairoRefines_refl p
  sound p _ _ hext := ⟨p, rfl, hext⟩

/-- Sound pruner built from a pure necessary Boolean check. -/
@[expose] def binairoCheckPruner {n : ℕ} (P : BinairoPuzzle n) (check : BinairoPartial n → Bool)
    (hsound : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol → check p = true) :
    BinairoSoundPruner P where
  step p := if check p then some p else none
  refines p p' h := by
    by_cases hc : check p = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ binairoRefines_refl p
    · simp [hc] at h
  sound p sol hsol hext := ⟨p, by simp [hsound p sol hsol hext], hext⟩

/-- `Propagation` sound pruner for Binairo (`main.tex:223-226`). -/
@[expose] def binairoPropPruner {n : ℕ} (P : BinairoPuzzle n) : BinairoSoundPruner P where
  step p := binairoPropagate p
  refines _ _ h := binairoPropagate_refines h
  sound _ sol hsol hext := by
    obtain ⟨p', hp', _, hext'⟩ := binairoPropagate_sound hsol hext
    exact ⟨p', hp', hext'⟩

/-- Partial-validity check pruner for Binairo. -/
@[expose] def binairoValidPruner {n : ℕ} (P : BinairoPuzzle n) : BinairoSoundPruner P :=
  binairoCheckPruner P (fun p ↦ decide (BinairoPartialValid p)) fun _ _ hsol hext ↦
    decide_eq_true (binairoPartialValid_of_extends hsol hext)

/-- Composition of two sound Binairo pruners (`main.tex:330`). -/
@[expose] def BinairoSoundPruner.compose {n : ℕ} {P : BinairoPuzzle n}
    (pr₁ pr₂ : BinairoSoundPruner P) : BinairoSoundPruner P where
  step p := (pr₁.step p).bind pr₂.step
  refines p p'' h := by
    cases h1 : pr₁.step p with
    | none => simp [h1] at h
    | some p' =>
      simp only [h1, Option.bind_some] at h
      exact binairoRefines_trans (pr₁.refines p p' h1) (pr₂.refines p' p'' h)
  sound p sol hsol hext := by
    obtain ⟨p', h1, hext1⟩ := pr₁.sound p sol hsol hext
    obtain ⟨p'', h2, hext2⟩ := pr₂.sound p' sol hsol hext1
    exact ⟨p'', by simp [h1, h2], hext2⟩

/-- Core recursive Binairo backtracking engine returning `(solution?, exploredNodes)`
(`main.tex:211-213, 351`). -/
@[expose] def binairoBacktrackAux {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    ℕ → BinairoPartial n → Option (Fin n × Fin n → Bool) × ℕ
  | fuel, p =>
    match pruner.step p with
    | none => (none, 1)
    | some p' =>
      match varH.select p' with
      | none =>
        let sol : Fin n × Fin n → Bool := fun c ↦ (p' c).getD false
        if decide (IsBinairoSolution P sol) then (some sol, 1) else (none, 1)
      | some u =>
        match fuel with
        | 0 => (none, 1)
        | fuel' + 1 =>
          let b₁ := valO.first p' u
          let (r₁, n₁) := binairoBacktrackAux P varH valO pruner fuel' (binairoAssign p' u b₁)
          match r₁ with
          | some sol => (some sol, n₁ + 1)
          | none =>
            let (r₂, n₂) := binairoBacktrackAux P varH valO pruner fuel' (binairoAssign p' u !b₁)
            (r₂, n₁ + n₂ + 1)

/-- Top-level parameterized Binairo backtracking solver starting from `P.clues`
(`main.tex:209-226, 256-268`). -/
@[expose] def binairoBacktrack {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) : Option (Fin n × Fin n → Bool) × ℕ :=
  binairoBacktrackAux P varH valO pruner (n * n) P.clues

private theorem binairoBacktrackAux_sound {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) (fuel : ℕ) (p : BinairoPartial n) :
    (∀ sol, (binairoBacktrackAux P varH valO pruner fuel p).1 = some sol →
      IsBinairoSolution P sol ∧ BinairoExtends p sol) ∧
    1 ≤ (binairoBacktrackAux P varH valO pruner fuel p).2 := by
  induction fuel generalizing p with
  | zero =>
    unfold binairoBacktrackAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
    | some p' =>
      dsimp only
      cases hsel : varH.select p' with
      | none =>
        dsimp only
        by_cases hsol : IsBinairoSolution P (fun c ↦ (p' c).getD false)
        · simp only [hsol, decide_true, ↓reduceIte]
          refine ⟨fun sol h ↦ ?_, le_rfl⟩
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hsol, fun c b hc ↦ ?_⟩
          have h' := pruner.refines p p' hstep c b hc
          simp [h']
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
      | some u =>
        dsimp only
        exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
  | succ fuel' ih =>
    unfold binairoBacktrackAux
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
        by_cases hsol : IsBinairoSolution P (fun c ↦ (p' c).getD false)
        · simp only [hsol, decide_true, ↓reduceIte]
          refine ⟨fun sol h ↦ ?_, le_rfl⟩
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hsol, fun c b hc ↦ ?_⟩
          have h' := href c b hc
          simp [h']
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun _ h ↦ nomatch h), le_rfl⟩
      | some u =>
        dsimp only
        have hpu : p' u = none := varH.select_some_none p' u hsel
        let b₁ := valO.first p' u
        have ⟨hs₁, hn₁⟩ := ih (binairoAssign p' u b₁)
        have ⟨hs₂, hn₂⟩ := ih (binairoAssign p' u !b₁)
        cases hr₁ : (binairoBacktrackAux P varH valO pruner fuel' (binairoAssign p' u b₁)).1 with
        | some sol =>
          simp only [b₁] at hr₁
          dsimp only
          refine ⟨fun sol' h ↦ ?_, by omega⟩
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hsol, hext⟩ := hs₁ sol hr₁
          exact ⟨hsol, binairoExtends_of_refines href ((binairoExtends_assign_iff hpu).mp hext).1⟩
        | none =>
          simp only [b₁] at hr₁
          dsimp only
          refine ⟨fun sol' h ↦ ?_, by omega⟩
          obtain ⟨hsol, hext⟩ := hs₂ sol' h
          exact ⟨hsol, binairoExtends_of_refines href ((binairoExtends_assign_iff hpu).mp hext).1⟩

private theorem binairoBacktrackAux_complete {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) (fuel : ℕ) (p : BinairoPartial n)
    (hfuel : binairoUnassignedCount p ≤ fuel)
    {sol : Fin n × Fin n → Bool} (hsol : IsBinairoSolution P sol)
    (hext : BinairoExtends p sol) :
    ∃ sol', (binairoBacktrackAux P varH valO pruner fuel p).1 = some sol' := by
  induction fuel generalizing p with
  | zero =>
    unfold binairoBacktrackAux
    obtain ⟨p', hstep, hext'⟩ := pruner.sound p sol hsol hext
    rw [hstep]
    dsimp only
    have href := pruner.refines p p' hstep
    have hu0 : binairoUnassignedCount p' = 0 :=
      Nat.eq_zero_of_le_zero ((binairoUnassignedCount_le_of_refines href).trans hfuel)
    cases hsel : varH.select p' with
    | some u =>
      exfalso
      have hpu : p' u = none := varH.select_some_none p' u hsel
      have hpos : 0 < binairoUnassignedCount p' :=
        Finset.card_pos.mpr ⟨u, by simp [hpu]⟩
      omega
    | none =>
      dsimp only
      have hcomp : (fun c ↦ (p' c).getD false) = sol := by
        funext c
        cases hc : p' c with
        | none => exact False.elim (varH.select_none_complete p' hsel c hc)
        | some b => simpa using (hext' c b hc).symm
      rw [hcomp]
      simp [hsol]
  | succ fuel' ih =>
    unfold binairoBacktrackAux
    obtain ⟨p', hstep, hext'⟩ := pruner.sound p sol hsol hext
    rw [hstep]
    dsimp only
    have href := pruner.refines p p' hstep
    cases hsel : varH.select p' with
    | none =>
      dsimp only
      have hcomp : (fun c ↦ (p' c).getD false) = sol := by
        funext c
        cases hc : p' c with
        | none => exact False.elim (varH.select_none_complete p' hsel c hc)
        | some b => simpa using (hext' c b hc).symm
      rw [hcomp]
      simp [hsol]
    | some u =>
      dsimp only
      have hpu : p' u = none := varH.select_some_none p' u hsel
      let b₁ := valO.first p' u
      have hlt₁ : binairoUnassignedCount (binairoAssign p' u b₁) ≤ fuel' := by
        have h1 := binairoUnassignedCount_assign_lt hpu b₁
        have h2 := binairoUnassignedCount_le_of_refines href
        omega
      have hlt₂ : binairoUnassignedCount (binairoAssign p' u !b₁) ≤ fuel' := by
        have h1 := binairoUnassignedCount_assign_lt hpu !b₁
        have h2 := binairoUnassignedCount_le_of_refines href
        omega
      cases hr₁ : (binairoBacktrackAux P varH valO pruner fuel' (binairoAssign p' u b₁)).1 with
      | some sol' =>
        dsimp only
        exact ⟨sol', rfl⟩
      | none =>
        dsimp only
        by_cases hsu : sol u = b₁
        · exfalso
          obtain ⟨sol', hsome⟩ :=
            ih (binairoAssign p' u b₁) hlt₁ ((binairoExtends_assign_iff hpu).mpr ⟨hext', hsu⟩)
          rw [hr₁] at hsome
          cases hsome
        · have hsu2 : sol u = !b₁ := by
            cases h1 : sol u <;> cases h2 : b₁ <;> simp_all
          exact ih (binairoAssign p' u !b₁) hlt₂
            ((binairoExtends_assign_iff hpu).mpr ⟨hext', hsu2⟩)

/-- **Soundness of parameterized Binairo backtracking (`main.tex:209-226, 256-268`)**: for any
variable heuristic (`CellScore`), value ordering (`BalancedValueOrder`), and sound optimization
subset, every returned grid is a valid Binairo solution. -/
theorem binairoBacktrack_sound {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) {sol : Fin n × Fin n → Bool}
    (h : (binairoBacktrack P varH valO pruner).1 = some sol) : IsBinairoSolution P sol :=
  ((binairoBacktrackAux_sound P varH valO pruner (n * n) P.clues).1 sol h).1

/-- **Completeness and heuristic-invariance of Binairo backtracking (`main.tex:209-226, 330`)**:
regardless of variable selection, value ordering, or sound optimization subset,
`binairoBacktrack` succeeds if and only if `P` is solvable. -/
theorem binairoBacktrack_complete {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    (∃ sol, (binairoBacktrack P varH valO pruner).1 = some sol) ↔
      ∃ sol, IsBinairoSolution P sol := by
  constructor
  · rintro ⟨sol, h⟩
    exact ⟨sol, binairoBacktrack_sound P varH valO pruner h⟩
  · rintro ⟨sol, hsol⟩
    exact binairoBacktrackAux_complete P varH valO pruner (n * n) P.clues
      (binairoUnassignedCount_le_sq _) hsol
      (binairoRespectsClues_iff_extends.mp (isBinairoSolution_iff.mp hsol).1)

private theorem binairoBacktrackAux_pruned_nodes_le {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (check₁ check₂ : BinairoPartial n → Bool)
    (hs₁ : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol → check₁ p = true)
    (hs₂ : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol → check₂ p = true)
    (himp : ∀ p, check₁ p = true → check₂ p = true) (fuel : ℕ) (p : BinairoPartial n) :
    (binairoBacktrackAux P varH valO (binairoCheckPruner P check₁ hs₁) fuel p).1 =
      (binairoBacktrackAux P varH valO (binairoCheckPruner P check₂ hs₂) fuel p).1 ∧
    (binairoBacktrackAux P varH valO (binairoCheckPruner P check₁ hs₁) fuel p).2 ≤
      (binairoBacktrackAux P varH valO (binairoCheckPruner P check₂ hs₂) fuel p).2 := by
  set pr₁ := binairoCheckPruner P check₁ hs₁
  set pr₂ := binairoCheckPruner P check₂ hs₂
  induction fuel generalizing p with
  | zero =>
    by_cases hc₁ : check₁ p = true
    · have hc₂ := himp p hc₁
      have hs1 : pr₁.step p = some p := by simp [pr₁, binairoCheckPruner, hc₁]
      have hs2 : pr₂.step p = some p := by simp [pr₂, binairoCheckPruner, hc₂]
      unfold binairoBacktrackAux
      rw [hs1, hs2]
      exact ⟨rfl, le_rfl⟩
    · have hs1 : pr₁.step p = none := by simp [pr₁, binairoCheckPruner, hc₁]
      have h1 : binairoBacktrackAux P varH valO pr₁ 0 p = (none, 1) := by
        unfold binairoBacktrackAux; rw [hs1]
      have hno2 : (binairoBacktrackAux P varH valO pr₂ 0 p).1 = none := by
        cases h2 : (binairoBacktrackAux P varH valO pr₂ 0 p).1 with
        | none => rfl
        | some sol =>
          exfalso
          obtain ⟨hsol, hext⟩ := (binairoBacktrackAux_sound P varH valO pr₂ 0 p).1 sol h2
          exact hc₁ (hs₁ p sol hsol hext)
      have hge := (binairoBacktrackAux_sound P varH valO pr₂ 0 p).2
      rw [h1]
      exact ⟨hno2.symm, hge⟩
  | succ fuel' ih =>
    by_cases hc₁ : check₁ p = true
    · have hc₂ := himp p hc₁
      have hs1 : pr₁.step p = some p := by simp [pr₁, binairoCheckPruner, hc₁]
      have hs2 : pr₂.step p = some p := by simp [pr₂, binairoCheckPruner, hc₂]
      unfold binairoBacktrackAux
      rw [hs1, hs2]
      dsimp only
      cases hsel : varH.select p with
      | none =>
        dsimp only
        exact ⟨rfl, le_rfl⟩
      | some u =>
        dsimp only
        let b₁ := valO.first p u
        have ⟨heq₁, hle₁⟩ := ih (binairoAssign p u b₁)
        have ⟨heq₂, hle₂⟩ := ih (binairoAssign p u !b₁)
        rw [heq₁]
        cases (binairoBacktrackAux P varH valO pr₂ fuel' (binairoAssign p u b₁)).1 with
        | some sol => dsimp only; exact ⟨rfl, Nat.add_le_add_right hle₁ 1⟩
        | none => dsimp only; exact ⟨heq₂, Nat.add_le_add_right (Nat.add_le_add hle₁ hle₂) 1⟩
    · have hs1 : pr₁.step p = none := by simp [pr₁, binairoCheckPruner, hc₁]
      have h1 : binairoBacktrackAux P varH valO pr₁ (fuel' + 1) p = (none, 1) := by
        unfold binairoBacktrackAux; rw [hs1]
      have hno2 : (binairoBacktrackAux P varH valO pr₂ (fuel' + 1) p).1 = none := by
        cases h2 : (binairoBacktrackAux P varH valO pr₂ (fuel' + 1) p).1 with
        | none => rfl
        | some sol =>
          exfalso
          obtain ⟨hsol, hext⟩ := (binairoBacktrackAux_sound P varH valO pr₂ (fuel' + 1) p).1 sol h2
          exact hc₁ (hs₁ p sol hsol hext)
      have hge := (binairoBacktrackAux_sound P varH valO pr₂ (fuel' + 1) p).2
      rw [h1]
      exact ⟨hno2.symm, hge⟩

/-- **Search-tree node reduction under sound pruning (`main.tex:64, 217, 417`)**: under any fixed
variable heuristic and value ordering, adding a stricter sound pruning check returns the identical
solution outcome while exploring no more search nodes (`nodes₁ ≤ nodes₂`). -/
theorem binairoBacktrack_pruned_nodes_le {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (check₁ check₂ : BinairoPartial n → Bool)
    (hs₁ : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol → check₁ p = true)
    (hs₂ : ∀ p sol, IsBinairoSolution P sol → BinairoExtends p sol → check₂ p = true)
    (himp : ∀ p, check₁ p = true → check₂ p = true) :
    (binairoBacktrack P varH valO (binairoCheckPruner P check₁ hs₁)).1 =
      (binairoBacktrack P varH valO (binairoCheckPruner P check₂ hs₂)).1 ∧
    (binairoBacktrack P varH valO (binairoCheckPruner P check₁ hs₁)).2 ≤
      (binairoBacktrack P varH valO (binairoCheckPruner P check₂ hs₂)).2 :=
  binairoBacktrackAux_pruned_nodes_le P varH valO check₁ check₂ hs₁ hs₂ himp (n * n) P.clues

end Papers.arxiv_2608_00768
