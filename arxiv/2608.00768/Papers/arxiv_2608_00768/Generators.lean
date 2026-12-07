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

public import Papers.arxiv_2608_00768.BinairoBacktrack
public import Papers.arxiv_2608_00768.BinairoSAT
public import Papers.arxiv_2608_00768.Defs
public import Papers.arxiv_2608_00768.HitoriBacktrack

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Puzzle Generation Approaches and Up-to-Two Solution Enumeration

Formalizes Section 5 (`main.tex:271-322`) of *Taming the Search Space: Solving and Generating
Hitori and Binairo Puzzles* (`arXiv:2608.00768`):

## Main definitions

* `SolCountResult`, `SolCountResult.merge`, `SolCountSpec`: outcome type and exact specification
  for modified backtracking solvers that stop as soon as two distinct solutions are found
  (`main.tex:286, 311`).
* `hitoriEnumTwo`, `binairoEnumTwo`: executable up-to-two solution enumerators built over arbitrary
  variable heuristics, value orderings, and sound pruners.
* `hitoriBuildPattern`, `hitoriGridFromPattern`, `IsFlipPair`, `hitoriForceDuplicate`: Hitori
  pattern construction, Latin-square numbering with row/column duplicates on black cells, and
  duplicate-insertion ambiguity resolution (`main.tex:279-294`).
* `BinairoPuzzle.empty`, `binairoPuzzleOfSolution`, `binairoEraseClue`, `binairoDig`: Binairo
  SAT-completed full-grid initialization and uniqueness-preserving iterative clue removal
  (`main.tex:302-315`).

## Main results

* `hitoriEnumTwo_spec`, `hitoriEnumTwo_isUnique_iff`, `hitoriEnumTwo_multiple_iff`: exact
  soundness and completeness of Hitori up-to-two enumeration.
* `binairoEnumTwo_spec`, `binairoEnumTwo_isUnique_iff`, `binairoEnumTwo_multiple_iff`: exact
  soundness and completeness of Binairo up-to-two enumeration.
* `hitoriBuildPattern_valid`, `hitoriGridFromPattern_solution`,
  `hitoriGridFromPattern_black_has_dup`: validity of the constructed Hitori pattern and grid.
* `hitoriForceDuplicate_eliminates_and_preserves`, `hitoriForceDuplicate_card_lt`,
  `hitoriThreeCell_reduces_to_two`: flip-pair and three-cell ambiguity elimination and strict
  solution-count decrease.
* `binairoDig_preserves_unique_solution`, `binairoGenerate_from_seed_valid`: uniqueness,
  exact-solution, and clue-monotonicity preservation of the Binairo generator pipeline.
-/

namespace Papers.arxiv_2608_00768

public section

/-! ### Up-to-Two Solution Enumeration (`main.tex:286, 311`) -/

/-- Result of a modified backtracking solver checking whether a puzzle has `0`, `1`, or `≥ 2`
solutions (`main.tex:286, 311`). -/
inductive SolCountResult (α : Type*) : Type _
  /-- No valid solution exists. -/
  | none
  /-- A unique valid solution exists. -/
  | unique (sol : α)
  /-- At least two distinct valid solutions exist. -/
  | multiple (sol₁ sol₂ : α)

/-- Boolean test checking whether a `SolCountResult` certifies a unique solution. -/
@[expose] def SolCountResult.isUnique {α : Type*} : SolCountResult α → Bool
  | .unique _ => true
  | _ => false

/-- Merge two `SolCountResult` outcomes coming from disjoint solution subspaces. -/
@[expose] def SolCountResult.merge {α : Type*} :
    SolCountResult α → SolCountResult α → SolCountResult α
  | .none, r₂ => r₂
  | r₁, .none => r₁
  | .unique s₁, .unique s₂ => .multiple s₁ s₂
  | .unique s₁, .multiple s₂ _ => .multiple s₁ s₂
  | .multiple s₁ s₂, _ => .multiple s₁ s₂

/-- Exact specification relating a `SolCountResult` to a solution predicate `S`. -/
def SolCountSpec {α : Type*} (S : α → Prop) : SolCountResult α → Prop
  | .none => ∀ x, ¬ S x
  | .unique x => S x ∧ ∀ y, S y → y = x
  | .multiple x y => S x ∧ S y ∧ x ≠ y

/-- Characterization of `SolCountSpec` on `.none`. -/
theorem solCountSpec_none_iff {α : Type*} {S : α → Prop} :
    SolCountSpec S .none ↔ ∀ x, ¬ S x := Iff.rfl

/-- Characterization of `SolCountSpec` on `.unique`. -/
theorem solCountSpec_unique_iff {α : Type*} {S : α → Prop} {x : α} :
    SolCountSpec S (.unique x) ↔ S x ∧ ∀ y, S y → y = x := Iff.rfl

/-- Characterization of `SolCountSpec` on `.multiple`. -/
theorem solCountSpec_multiple_iff {α : Type*} {S : α → Prop} {x y : α} :
    SolCountSpec S (.multiple x y) ↔ S x ∧ S y ∧ x ≠ y := Iff.rfl

/-- `SolCountSpec` is preserved under pointwise equivalence of solution predicates. -/
theorem SolCountSpec.congr {α : Type*} {S T : α → Prop} {r : SolCountResult α}
    (h : ∀ x, S x ↔ T x) (hr : SolCountSpec S r) : SolCountSpec T r := by
  cases r with
  | none =>
    intro x hx
    exact hr x ((h x).mpr hx)
  | unique x =>
    exact ⟨(h x).mp hr.1, fun y hy ↦ hr.2 y ((h y).mpr hy)⟩
  | multiple x y =>
    exact ⟨(h x).mp hr.1, (h y).mp hr.2.1, hr.2.2⟩

/-- Merging outcomes from two disjoint subspaces that partition `S` preserves `SolCountSpec`. -/
theorem SolCountSpec.merge {α : Type*} {S S₁ S₂ : α → Prop} {r₁ r₂ : SolCountResult α}
    (hcov : ∀ x, S x ↔ S₁ x ∨ S₂ x) (hdisj : ∀ x, S₁ x → ¬ S₂ x)
    (h₁ : SolCountSpec S₁ r₁) (h₂ : SolCountSpec S₂ r₂) :
    SolCountSpec S (r₁.merge r₂) := by
  cases r₁ with
  | none =>
    change SolCountSpec S r₂
    exact h₂.congr fun x ↦ ⟨fun h2 ↦ (hcov x).mpr (Or.inr h2), fun hs ↦
      ((hcov x).mp hs).resolve_left (h₁ x)⟩
  | unique s₁ =>
    cases r₂ with
    | none =>
      change SolCountSpec S (.unique s₁)
      refine ⟨(hcov s₁).mpr (Or.inl h₁.1), fun y hy ↦ ?_⟩
      exact h₁.2 y (((hcov y).mp hy).resolve_right (h₂ y))
    | unique s₂ =>
      change SolCountSpec S (.multiple s₁ s₂)
      refine ⟨(hcov s₁).mpr (Or.inl h₁.1), (hcov s₂).mpr (Or.inr h₂.1), fun heq ↦ ?_⟩
      exact hdisj s₁ h₁.1 (heq ▸ h₂.1)
    | multiple s₂ s₃ =>
      change SolCountSpec S (.multiple s₁ s₂)
      refine ⟨(hcov s₁).mpr (Or.inl h₁.1), (hcov s₂).mpr (Or.inr h₂.1), fun heq ↦ ?_⟩
      exact hdisj s₁ h₁.1 (heq ▸ h₂.1)
  | multiple s₁ s₂ =>
    have hm : (SolCountResult.multiple s₁ s₂).merge r₂ = .multiple s₁ s₂ := by
      cases r₂ <;> rfl
    rw [hm]
    exact ⟨(hcov s₁).mpr (Or.inl h₁.1), (hcov s₂).mpr (Or.inl h₁.2.1), h₁.2.2⟩

/-- Under `SolCountSpec S r`, `r.isUnique = true` holds iff `S` has a unique inhabitant. -/
theorem solCountSpec_isUnique_iff {α : Type*} {S : α → Prop} {r : SolCountResult α}
    (h : SolCountSpec S r) : r.isUnique = true ↔ ∃! x, S x := by
  cases r with
  | none =>
    constructor
    · intro hr; cases hr
    · rintro ⟨x, hx, _⟩; exact False.elim (h x hx)
  | unique x =>
    exact ⟨fun _ ↦ ⟨x, h.1, h.2⟩, fun _ ↦ rfl⟩
  | multiple x y =>
    constructor
    · intro hr; cases hr
    · rintro ⟨z, _, hz⟩
      exact False.elim (h.2.2 ((hz x h.1).trans (hz y h.2.1).symm))

/-! ### Hitori Up-to-Two Solution Enumerator (`main.tex:286`) -/

/-- Recursive modified Hitori backtracking solver enumerating up to two solutions with early
short-circuiting upon finding a second solution (`main.tex:286`). -/
@[expose] def hitoriEnumTwoAux {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    ℕ → HitoriPartial n → SolCountResult (Fin n × Fin n → HitoriColor)
  | fuel, p =>
    match pruner.step p with
    | none => .none
    | some p' =>
      match varH.select p' with
      | none =>
        let sol : Fin n × Fin n → HitoriColor := fun c ↦ (p' c).getD .white
        if decide (IsHitoriSolution P sol) then .unique sol else .none
      | some u =>
        match fuel with
        | 0 => .none
        | fuel' + 1 =>
          let c₁ := valO.first p' u
          let r₁ := hitoriEnumTwoAux P varH valO pruner fuel' (hitoriAssign p' u c₁)
          match r₁ with
          | .multiple s₁ s₂ => .multiple s₁ s₂
          | _ =>
            let r₂ := hitoriEnumTwoAux P varH valO pruner fuel' (hitoriAssign p' u c₁.flip)
            r₁.merge r₂

/-- Top-level Hitori up-to-two solution enumerator (`main.tex:286`). -/
@[expose] def hitoriEnumTwo {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) : SolCountResult (Fin n × Fin n → HitoriColor) :=
  hitoriEnumTwoAux P varH valO pruner (n * n) (hitoriEmptyPartial n)

private theorem hitoriEnumTwoAux_spec {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) (fuel : ℕ) (p : HitoriPartial n)
    (hfuel : hitoriUnassignedCount p ≤ fuel) :
    SolCountSpec (fun sol ↦ IsHitoriSolution P sol ∧ HitoriExtends p sol)
      (hitoriEnumTwoAux P varH valO pruner fuel p) := by
  induction fuel generalizing p with
  | zero =>
    unfold hitoriEnumTwoAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      rintro sol ⟨hsol, hext⟩
      obtain ⟨p', hp', _⟩ := pruner.sound p sol hsol hext
      rw [hstep] at hp'; cases hp'
    | some p' =>
      dsimp only
      have href := pruner.refines p p' hstep
      have hiff : ∀ sol, (IsHitoriSolution P sol ∧ HitoriExtends p' sol) ↔
          (IsHitoriSolution P sol ∧ HitoriExtends p sol) := fun sol ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hitoriExtends_of_refines href h2⟩, fun ⟨h1, h2⟩ ↦ by
          obtain ⟨p'', hp'', hext''⟩ := pruner.sound p sol h1 h2
          rw [hstep] at hp''
          exact ⟨h1, Option.some.inj hp'' ▸ hext''⟩⟩
      cases hsel : varH.select p' with
      | some u =>
        exfalso
        have hpu : p' u = none := varH.select_some_none p' u hsel
        have hpos : 0 < hitoriUnassignedCount p' := Finset.card_pos.mpr ⟨u, by simp [hpu]⟩
        have hle := hitoriUnassignedCount_le_of_refines href
        omega
      | none =>
        dsimp only
        have huniq : ∀ sol, HitoriExtends p' sol → sol = fun c ↦ (p' c).getD .white := by
          intro sol hext
          funext c
          cases hc : p' c with
          | none => exact False.elim (varH.select_none_complete p' hsel c hc)
          | some v => simpa using hitoriExtends_iff.mp hext c v hc
        have hext_comp : HitoriExtends p' (fun c ↦ (p' c).getD .white) :=
          hitoriExtends_iff.mpr fun c v hc ↦ by simp [hc]
        by_cases hsol : IsHitoriSolution P (fun c ↦ (p' c).getD .white)
        · simp only [hsol, decide_true, ↓reduceIte]
          refine (SolCountSpec.congr hiff ?_)
          exact ⟨⟨hsol, hext_comp⟩, fun y hy ↦ huniq y hy.2⟩
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine (SolCountSpec.congr hiff ?_)
          rintro y ⟨hysol, hyext⟩
          exact hsol (huniq y hyext ▸ hysol)
  | succ fuel' ih =>
    unfold hitoriEnumTwoAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      rintro sol ⟨hsol, hext⟩
      obtain ⟨p', hp', _⟩ := pruner.sound p sol hsol hext
      rw [hstep] at hp'; cases hp'
    | some p' =>
      dsimp only
      have href := pruner.refines p p' hstep
      have hiff : ∀ sol, (IsHitoriSolution P sol ∧ HitoriExtends p' sol) ↔
          (IsHitoriSolution P sol ∧ HitoriExtends p sol) := fun sol ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hitoriExtends_of_refines href h2⟩, fun ⟨h1, h2⟩ ↦ by
          obtain ⟨p'', hp'', hext''⟩ := pruner.sound p sol h1 h2
          rw [hstep] at hp''
          exact ⟨h1, Option.some.inj hp'' ▸ hext''⟩⟩
      cases hsel : varH.select p' with
      | none =>
        dsimp only
        have huniq : ∀ sol, HitoriExtends p' sol → sol = fun c ↦ (p' c).getD .white := by
          intro sol hext
          funext c
          cases hc : p' c with
          | none => exact False.elim (varH.select_none_complete p' hsel c hc)
          | some v => simpa using hitoriExtends_iff.mp hext c v hc
        have hext_comp : HitoriExtends p' (fun c ↦ (p' c).getD .white) :=
          hitoriExtends_iff.mpr fun c v hc ↦ by simp [hc]
        by_cases hsol : IsHitoriSolution P (fun c ↦ (p' c).getD .white)
        · simp only [hsol, decide_true, ↓reduceIte]
          exact (SolCountSpec.congr hiff ⟨⟨hsol, hext_comp⟩, fun y hy ↦ huniq y hy.2⟩)
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine (SolCountSpec.congr hiff ?_)
          rintro y ⟨hysol, hyext⟩
          exact hsol (huniq y hyext ▸ hysol)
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
        have hspec₁ := ih (hitoriAssign p' u c₁) hlt₁
        have hspec₂ := ih (hitoriAssign p' u c₁.flip) hlt₂
        have hcov : ∀ sol, (IsHitoriSolution P sol ∧ HitoriExtends p' sol) ↔
            (IsHitoriSolution P sol ∧ HitoriExtends (hitoriAssign p' u c₁) sol) ∨
            (IsHitoriSolution P sol ∧ HitoriExtends (hitoriAssign p' u c₁.flip) sol) := by
          intro sol
          rw [hitoriExtends_assign_iff hpu, hitoriExtends_assign_iff hpu]
          constructor
          · rintro ⟨hsol, hext⟩
            by_cases hsu : sol u = c₁
            · exact Or.inl ⟨hsol, hext, hsu⟩
            · refine Or.inr ⟨hsol, hext, ?_⟩
              cases h1 : sol u <;> cases h2 : c₁ <;> simp_all
          · rintro (⟨hsol, hext, _⟩ | ⟨hsol, hext, _⟩) <;> exact ⟨hsol, hext⟩
        have hdisj : ∀ sol,
            (IsHitoriSolution P sol ∧ HitoriExtends (hitoriAssign p' u c₁) sol) →
            ¬ (IsHitoriSolution P sol ∧ HitoriExtends (hitoriAssign p' u c₁.flip) sol) := by
          intro sol h1 h2
          have e1 := ((hitoriExtends_assign_iff hpu).mp h1.2).2
          have e2 := ((hitoriExtends_assign_iff hpu).mp h2.2).2
          rw [e1] at e2
          cases hc1 : c₁ <;> rw [hc1] at e2 <;> cases e2
        have hmerged := SolCountSpec.merge hcov hdisj hspec₁ hspec₂
        cases hr₁ : hitoriEnumTwoAux P varH valO pruner fuel' (hitoriAssign p' u c₁) with
        | none =>
          simp only [c₁] at hr₁
          dsimp only
          rw [hr₁] at hmerged
          exact hmerged.congr hiff
        | unique s₁ =>
          simp only [c₁] at hr₁
          dsimp only
          rw [hr₁] at hmerged
          exact hmerged.congr hiff
        | multiple s₁ s₂ =>
          simp only [c₁] at hr₁
          dsimp only
          rw [hr₁] at hspec₁
          exact ⟨(hiff s₁).mp ⟨hspec₁.1.1, ((hitoriExtends_assign_iff hpu).mp hspec₁.1.2).1⟩,
            (hiff s₂).mp ⟨hspec₁.2.1.1, ((hitoriExtends_assign_iff hpu).mp hspec₁.2.1.2).1⟩,
            hspec₁.2.2⟩

/-- **Exact specification of the Hitori up-to-two enumerator (`main.tex:286`)**. -/
theorem hitoriEnumTwo_spec {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    SolCountSpec (IsHitoriSolution P) (hitoriEnumTwo P varH valO pruner) :=
  (hitoriEnumTwoAux_spec P varH valO pruner (n * n) (hitoriEmptyPartial n)
    (hitoriUnassignedCount_le_sq _)).congr fun sol ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hitoriExtends_empty sol⟩⟩

/-- **Uniqueness-check soundness and completeness for Hitori (`main.tex:286`)**: `hitoriEnumTwo`
reports `.unique` iff `P` is a valid Hitori puzzle with a unique solution. -/
theorem hitoriEnumTwo_isUnique_iff {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    (hitoriEnumTwo P varH valO pruner).isUnique = true ↔ IsValidHitoriPuzzle P := by
  rw [solCountSpec_isUnique_iff (hitoriEnumTwo_spec P varH valO pruner), isValidHitoriPuzzle_iff]

/-- `hitoriEnumTwo` returns `.multiple` iff `P` admits at least two distinct solutions. -/
theorem hitoriEnumTwo_multiple_iff {n : ℕ} (P : HitoriPuzzle n)
    (varH : HitoriVarHeuristic n) (valO : HitoriValOrder n)
    (pruner : HitoriSoundPruner P) :
    (∃ s₁ s₂, hitoriEnumTwo P varH valO pruner = .multiple s₁ s₂) ↔
      ∃ s₁ s₂, IsHitoriSolution P s₁ ∧ IsHitoriSolution P s₂ ∧ s₁ ≠ s₂ := by
  have hspec := hitoriEnumTwo_spec P varH valO pruner
  cases h : hitoriEnumTwo P varH valO pruner with
  | none =>
    rw [h] at hspec
    constructor
    · rintro ⟨_, _, hc⟩; cases hc
    · rintro ⟨s₁, _, hs₁, _, _⟩; exact False.elim (hspec s₁ hs₁)
  | unique s =>
    rw [h] at hspec
    constructor
    · rintro ⟨_, _, hc⟩; cases hc
    · rintro ⟨s₁, s₂, hs₁, hs₂, hne⟩
      exact False.elim (hne ((hspec.2 s₁ hs₁).trans (hspec.2 s₂ hs₂).symm))
  | multiple s₁ s₂ =>
    rw [h] at hspec
    exact ⟨fun _ ↦ ⟨s₁, s₂, hspec⟩, fun _ ↦ ⟨s₁, s₂, rfl⟩⟩

/-! ### Binairo Up-to-Two Solution Enumerator (`main.tex:311`) -/

/-- Recursive modified Binairo backtracking solver enumerating up to two solutions with early
short-circuiting upon finding a second solution (`main.tex:311`). -/
@[expose] def binairoEnumTwoAux {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    ℕ → BinairoPartial n → SolCountResult (Fin n × Fin n → Bool)
  | fuel, p =>
    match pruner.step p with
    | none => .none
    | some p' =>
      match varH.select p' with
      | none =>
        let sol : Fin n × Fin n → Bool := fun c ↦ (p' c).getD false
        if decide (IsBinairoSolution P sol) then .unique sol else .none
      | some u =>
        match fuel with
        | 0 => .none
        | fuel' + 1 =>
          let b₁ := valO.first p' u
          let r₁ := binairoEnumTwoAux P varH valO pruner fuel' (binairoAssign p' u b₁)
          match r₁ with
          | .multiple s₁ s₂ => .multiple s₁ s₂
          | _ =>
            let r₂ := binairoEnumTwoAux P varH valO pruner fuel' (binairoAssign p' u !b₁)
            r₁.merge r₂

/-- Top-level Binairo up-to-two solution enumerator (`main.tex:311`). -/
@[expose] def binairoEnumTwo {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) : SolCountResult (Fin n × Fin n → Bool) :=
  binairoEnumTwoAux P varH valO pruner (n * n) P.clues

private theorem binairoEnumTwoAux_spec {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) (fuel : ℕ) (p : BinairoPartial n)
    (hfuel : binairoUnassignedCount p ≤ fuel) :
    SolCountSpec (fun sol ↦ IsBinairoSolution P sol ∧ BinairoExtends p sol)
      (binairoEnumTwoAux P varH valO pruner fuel p) := by
  induction fuel generalizing p with
  | zero =>
    unfold binairoEnumTwoAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      rintro sol ⟨hsol, hext⟩
      obtain ⟨p', hp', _⟩ := pruner.sound p sol hsol hext
      rw [hstep] at hp'; cases hp'
    | some p' =>
      dsimp only
      have href := pruner.refines p p' hstep
      have hiff : ∀ sol, (IsBinairoSolution P sol ∧ BinairoExtends p' sol) ↔
          (IsBinairoSolution P sol ∧ BinairoExtends p sol) := fun sol ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, binairoExtends_of_refines href h2⟩, fun ⟨h1, h2⟩ ↦ by
          obtain ⟨p'', hp'', hext''⟩ := pruner.sound p sol h1 h2
          rw [hstep] at hp''
          exact ⟨h1, Option.some.inj hp'' ▸ hext''⟩⟩
      cases hsel : varH.select p' with
      | some u =>
        exfalso
        have hpu : p' u = none := varH.select_some_none p' u hsel
        have hpos : 0 < binairoUnassignedCount p' := Finset.card_pos.mpr ⟨u, by simp [hpu]⟩
        have hle := binairoUnassignedCount_le_of_refines href
        omega
      | none =>
        dsimp only
        have huniq : ∀ sol, BinairoExtends p' sol → sol = fun c ↦ (p' c).getD false := by
          intro sol hext
          funext c
          cases hc : p' c with
          | none => exact False.elim (varH.select_none_complete p' hsel c hc)
          | some b => simpa using binairoExtends_iff.mp hext c b hc
        have hext_comp : BinairoExtends p' (fun c ↦ (p' c).getD false) :=
          binairoExtends_iff.mpr fun c b hc ↦ by simp [hc]
        by_cases hsol : IsBinairoSolution P (fun c ↦ (p' c).getD false)
        · simp only [hsol, decide_true, ↓reduceIte]
          exact (SolCountSpec.congr hiff ⟨⟨hsol, hext_comp⟩, fun y hy ↦ huniq y hy.2⟩)
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine (SolCountSpec.congr hiff ?_)
          rintro y ⟨hysol, hyext⟩
          exact hsol (huniq y hyext ▸ hysol)
  | succ fuel' ih =>
    unfold binairoEnumTwoAux
    cases hstep : pruner.step p with
    | none =>
      dsimp only
      rintro sol ⟨hsol, hext⟩
      obtain ⟨p', hp', _⟩ := pruner.sound p sol hsol hext
      rw [hstep] at hp'; cases hp'
    | some p' =>
      dsimp only
      have href := pruner.refines p p' hstep
      have hiff : ∀ sol, (IsBinairoSolution P sol ∧ BinairoExtends p' sol) ↔
          (IsBinairoSolution P sol ∧ BinairoExtends p sol) := fun sol ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, binairoExtends_of_refines href h2⟩, fun ⟨h1, h2⟩ ↦ by
          obtain ⟨p'', hp'', hext''⟩ := pruner.sound p sol h1 h2
          rw [hstep] at hp''
          exact ⟨h1, Option.some.inj hp'' ▸ hext''⟩⟩
      cases hsel : varH.select p' with
      | none =>
        dsimp only
        have huniq : ∀ sol, BinairoExtends p' sol → sol = fun c ↦ (p' c).getD false := by
          intro sol hext
          funext c
          cases hc : p' c with
          | none => exact False.elim (varH.select_none_complete p' hsel c hc)
          | some b => simpa using binairoExtends_iff.mp hext c b hc
        have hext_comp : BinairoExtends p' (fun c ↦ (p' c).getD false) :=
          binairoExtends_iff.mpr fun c b hc ↦ by simp [hc]
        by_cases hsol : IsBinairoSolution P (fun c ↦ (p' c).getD false)
        · simp only [hsol, decide_true, ↓reduceIte]
          exact (SolCountSpec.congr hiff ⟨⟨hsol, hext_comp⟩, fun y hy ↦ huniq y hy.2⟩)
        · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine (SolCountSpec.congr hiff ?_)
          rintro y ⟨hysol, hyext⟩
          exact hsol (huniq y hyext ▸ hysol)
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
        have hspec₁ := ih (binairoAssign p' u b₁) hlt₁
        have hspec₂ := ih (binairoAssign p' u !b₁) hlt₂
        have hcov : ∀ sol, (IsBinairoSolution P sol ∧ BinairoExtends p' sol) ↔
            (IsBinairoSolution P sol ∧ BinairoExtends (binairoAssign p' u b₁) sol) ∨
            (IsBinairoSolution P sol ∧ BinairoExtends (binairoAssign p' u !b₁) sol) := by
          intro sol
          rw [binairoExtends_assign_iff hpu, binairoExtends_assign_iff hpu]
          constructor
          · rintro ⟨hsol, hext⟩
            by_cases hsu : sol u = b₁
            · exact Or.inl ⟨hsol, hext, hsu⟩
            · refine Or.inr ⟨hsol, hext, ?_⟩
              cases h1 : sol u <;> cases h2 : b₁ <;> simp_all
          · rintro (⟨hsol, hext, _⟩ | ⟨hsol, hext, _⟩) <;> exact ⟨hsol, hext⟩
        have hdisj : ∀ sol,
            (IsBinairoSolution P sol ∧ BinairoExtends (binairoAssign p' u b₁) sol) →
            ¬ (IsBinairoSolution P sol ∧ BinairoExtends (binairoAssign p' u !b₁) sol) := by
          intro sol h1 h2
          have e1 := ((binairoExtends_assign_iff hpu).mp h1.2).2
          have e2 := ((binairoExtends_assign_iff hpu).mp h2.2).2
          rw [e1] at e2
          cases hb1 : b₁ <;> rw [hb1] at e2 <;> cases e2
        have hmerged := SolCountSpec.merge hcov hdisj hspec₁ hspec₂
        cases hr₁ : binairoEnumTwoAux P varH valO pruner fuel' (binairoAssign p' u b₁) with
        | none =>
          simp only [b₁] at hr₁
          dsimp only
          rw [hr₁] at hmerged
          exact hmerged.congr hiff
        | unique s₁ =>
          simp only [b₁] at hr₁
          dsimp only
          rw [hr₁] at hmerged
          exact hmerged.congr hiff
        | multiple s₁ s₂ =>
          simp only [b₁] at hr₁
          dsimp only
          rw [hr₁] at hspec₁
          exact ⟨(hiff s₁).mp ⟨hspec₁.1.1, ((binairoExtends_assign_iff hpu).mp hspec₁.1.2).1⟩,
            (hiff s₂).mp ⟨hspec₁.2.1.1, ((binairoExtends_assign_iff hpu).mp hspec₁.2.1.2).1⟩,
            hspec₁.2.2⟩

/-- **Exact specification of the Binairo up-to-two enumerator (`main.tex:311`)**. -/
theorem binairoEnumTwo_spec {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    SolCountSpec (IsBinairoSolution P) (binairoEnumTwo P varH valO pruner) :=
  (binairoEnumTwoAux_spec P varH valO pruner (n * n) P.clues
    (binairoUnassignedCount_le_sq _)).congr fun _ ↦
      ⟨fun h ↦ h.1, fun h ↦
        ⟨h, binairoRespectsClues_iff_extends.mp (isBinairoSolution_iff.mp h).1⟩⟩

/-- **Uniqueness-check soundness and completeness for Binairo (`main.tex:311`)**: `binairoEnumTwo`
reports `.unique` iff `P` is a valid Binairo puzzle with a unique solution. -/
theorem binairoEnumTwo_isUnique_iff {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    (binairoEnumTwo P varH valO pruner).isUnique = true ↔ IsValidBinairoPuzzle P := by
  rw [solCountSpec_isUnique_iff (binairoEnumTwo_spec P varH valO pruner), isValidBinairoPuzzle_iff]

/-- `binairoEnumTwo` returns `.multiple` iff `P` admits at least two distinct solutions. -/
theorem binairoEnumTwo_multiple_iff {n : ℕ} (P : BinairoPuzzle n)
    (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (pruner : BinairoSoundPruner P) :
    (∃ s₁ s₂, binairoEnumTwo P varH valO pruner = .multiple s₁ s₂) ↔
      ∃ s₁ s₂, IsBinairoSolution P s₁ ∧ IsBinairoSolution P s₂ ∧ s₁ ≠ s₂ := by
  have hspec := binairoEnumTwo_spec P varH valO pruner
  cases h : binairoEnumTwo P varH valO pruner with
  | none =>
    rw [h] at hspec
    constructor
    · rintro ⟨_, _, hc⟩; cases hc
    · rintro ⟨s₁, _, hs₁, _, _⟩; exact False.elim (hspec s₁ hs₁)
  | unique s =>
    rw [h] at hspec
    constructor
    · rintro ⟨_, _, hc⟩; cases hc
    · rintro ⟨s₁, s₂, hs₁, hs₂, hne⟩
      exact False.elim (hne ((hspec.2 s₁ hs₁).trans (hspec.2 s₂ hs₂).symm))
  | multiple s₁ s₂ =>
    rw [h] at hspec
    exact ⟨fun _ ↦ ⟨s₁, s₂, hspec⟩, fun _ ↦ ⟨s₁, s₂, rfl⟩⟩

/-! ### Hitori Generator (`main.tex:279-294`) -/

/-- A valid Hitori black/white pattern satisfies both no-adjacent-blacks and white connectivity
(`main.tex:281`). -/
def IsValidHitoriPattern {n : ℕ} (pat : Fin n × Fin n → HitoriColor) : Prop :=
  HitoriNoAdjBlack pat ∧ HitoriWhiteConnected pat

/-- Characterization of `IsValidHitoriPattern`. -/
theorem isValidHitoriPattern_iff {n : ℕ} {pat : Fin n × Fin n → HitoriColor} :
    IsValidHitoriPattern pat ↔ HitoriNoAdjBlack pat ∧ HitoriWhiteConnected pat := Iff.rfl

/-- The all-white pattern on any nonempty `n × n` grid is a valid Hitori pattern. -/
theorem isValidHitoriPattern_allWhite {n : ℕ} (hn : 0 < n) :
    IsValidHitoriPattern (fun _ : Fin n × Fin n ↦ HitoriColor.white) := by
  refine ⟨?_, ?_⟩
  · rw [hitoriNoAdjBlack_iff]
    intro _ _ _ h; cases h.1
  · rw [hitoriWhiteConnected_iff]
    have hconn := gridGraph_connected hn
    have : Nonempty {c : Fin n × Fin n // HitoriColor.white = HitoriColor.white} :=
      ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), rfl⟩⟩
    let emb : gridGraph n →g
        SimpleGraph.induce {v : Fin n × Fin n | HitoriColor.white = HitoriColor.white}
          (gridGraph n) :=
      ⟨fun x ↦ ⟨x, rfl⟩, fun h ↦ h⟩
    refine ⟨fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected u v
    exact ⟨w.map emb⟩

/-- Iteratively blacken candidate cells while preserving `HitoriNoAdjBlack` and
`HitoriWhiteConnected` (`main.tex:281`). -/
@[expose] def hitoriBuildPattern {n : ℕ} :
    List (Fin n × Fin n) → (Fin n × Fin n → HitoriColor) → (Fin n × Fin n → HitoriColor)
  | [], pat => pat
  | u :: rest, pat =>
    let pat' := Function.update pat u .black
    let next := if decide (HitoriNoAdjBlack pat' ∧ HitoriWhiteConnected pat') then pat' else pat
    hitoriBuildPattern rest next

/-- **Pattern-construction invariant (`main.tex:281`)**: starting from any valid pattern (such as
all-white for `0 < n`), `hitoriBuildPattern` always terminates with a valid Hitori pattern. -/
theorem hitoriBuildPattern_valid {n : ℕ} (cands : List (Fin n × Fin n))
    {pat : Fin n × Fin n → HitoriColor} (hpat : IsValidHitoriPattern pat) :
    IsValidHitoriPattern (hitoriBuildPattern cands pat) := by
  induction cands generalizing pat with
  | nil => exact hpat
  | cons u rest ih =>
    unfold hitoriBuildPattern
    by_cases h : HitoriNoAdjBlack (Function.update pat u .black) ∧
        HitoriWhiteConnected (Function.update pat u .black)
    · simp only [h.1, h.2, and_self, decide_true, ↓reduceIte]
      exact ih h
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hpat

/-- Canonical cyclic Latin square numbering `(r + c) % n` used to populate white cells without
row or column duplicates (`main.tex:282`). -/
@[expose] def cyclicLatin (n : ℕ) (u : Fin n × Fin n) : ℕ :=
  (u.1.val + u.2.val) % n

/-- Distinct columns in the same row receive distinct `cyclicLatin` values. -/
theorem cyclicLatin_row_injective {n : ℕ} (r : Fin n) {c₁ c₂ : Fin n}
    (h : cyclicLatin n (r, c₁) = cyclicLatin n (r, c₂)) : c₁ = c₂ := by
  unfold cyclicLatin at h
  have h1 := r.isLt; have h2 := c₁.isLt; have h3 := c₂.isLt
  have hmod : ∀ a b : ℕ, a < n → b < n →
      (a + b) % n = if a + b < n then a + b else a + b - n := by
    intro a b ha hb
    by_cases hab : a + b < n
    · simp only [hab, ↓reduceIte, Nat.mod_eq_of_lt hab]
    · simp only [hab, ↓reduceIte]
      have hge : n ≤ a + b := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  rw [hmod r.val c₁.val h1 h2, hmod r.val c₂.val h1 h3] at h
  split_ifs at h <;> exact Fin.ext (by omega)

/-- Distinct rows in the same column receive distinct `cyclicLatin` values. -/
theorem cyclicLatin_col_injective {n : ℕ} (c : Fin n) {r₁ r₂ : Fin n}
    (h : cyclicLatin n (r₁, c) = cyclicLatin n (r₂, c)) : r₁ = r₂ := by
  have h' : cyclicLatin n (c, r₁) = cyclicLatin n (c, r₂) := by
    unfold cyclicLatin at h ⊢
    rwa [Nat.add_comm c.val r₁.val, Nat.add_comm c.val r₂.val]
  exact cyclicLatin_row_injective c h'

/-- Given any valid pattern `pat`, construct a Hitori grid by assigning white cells `cyclicLatin`
numbers (no duplicates in rows/columns) and black cells the number of an orthogonally adjacent
cell in the same row (`main.tex:282-283`). -/
@[expose] def hitoriGridFromPattern {n : ℕ} (pat : Fin n × Fin n → HitoriColor) :
    HitoriPuzzle n where
  grid u :=
    match pat u with
    | .white => cyclicLatin n u
    | .black =>
      if h : u.2.val + 1 < n then cyclicLatin n (u.1, ⟨u.2.val + 1, h⟩)
      else if h0 : 0 < u.2.val then cyclicLatin n (u.1, ⟨u.2.val - 1, by omega⟩)
      else cyclicLatin n u

/-- **General pattern-to-grid soundness (`main.tex:282-283`)**: any grid agreeing on white cells
with a Latin numbering (injective on every row and column) admits any valid pattern as a
Hitori solution. -/
theorem hitoriGridFromLatin_solution {n : ℕ} {pat : Fin n × Fin n → HitoriColor}
    (hpat : IsValidHitoriPattern pat) (P : HitoriPuzzle n)
    (hrow : ∀ r c₁ c₂, pat (r, c₁) = .white → pat (r, c₂) = .white →
      P.grid (r, c₁) = P.grid (r, c₂) → c₁ = c₂)
    (hcol : ∀ c r₁ r₂, pat (r₁, c) = .white → pat (r₂, c) = .white →
      P.grid (r₁, c) = P.grid (r₂, c) → r₁ = r₂) :
    IsHitoriSolution P pat := by
  rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
    hitoriNoRowDup_iff, hitoriNoColDup_iff]
  refine ⟨⟨⟨?_, ?_⟩, hpat.1⟩, hpat.2⟩
  · intro r c₁ c₂ hne hc₁ hc₂ hval
    exact hne (hrow r c₁ c₂ hc₁ hc₂ hval)
  · intro c r₁ r₂ hne hr₁ hr₂ hval
    exact hne (hcol c r₁ r₂ hr₁ hr₂ hval)

/-- **Soundness of `hitoriGridFromPattern` (`main.tex:282-283`)**: for every valid pattern `pat`,
`pat` is a valid Hitori solution of `hitoriGridFromPattern pat`. -/
theorem hitoriGridFromPattern_solution {n : ℕ} {pat : Fin n × Fin n → HitoriColor}
    (hpat : IsValidHitoriPattern pat) :
    IsHitoriSolution (hitoriGridFromPattern pat) pat := by
  refine hitoriGridFromLatin_solution hpat (hitoriGridFromPattern pat) ?_ ?_
  · intro r c₁ c₂ hc₁ hc₂ hval
    simp only [hitoriGridFromPattern, hc₁, hc₂] at hval
    exact cyclicLatin_row_injective r hval
  · intro c r₁ r₂ hr₁ hr₂ hval
    simp only [hitoriGridFromPattern, hr₁, hr₂] at hval
    exact cyclicLatin_col_injective c hval

/-- **Duplicate guarantee on black cells (`main.tex:283`)**: on any `n ≥ 2` grid, every black
cell in `hitoriGridFromPattern pat` receives the same number as an adjacent white cell in its row,
guaranteeing that every black cell participates in a row duplicate. -/
theorem hitoriGridFromPattern_black_has_dup {n : ℕ} (hn : 2 ≤ n)
    {pat : Fin n × Fin n → HitoriColor} (hpat : IsValidHitoriPattern pat)
    {r c : Fin n} (hblk : pat (r, c) = .black) :
    ∃ c' : Fin n, c' ≠ c ∧ pat (r, c') = .white ∧
      (hitoriGridFromPattern pat).grid (r, c') = (hitoriGridFromPattern pat).grid (r, c) := by
  have hnadj := hitoriNoAdjBlack_iff.mp hpat.1
  by_cases hlt : c.val + 1 < n
  · have hadj : (gridGraph n).Adj (r, c) (r, ⟨c.val + 1, hlt⟩) := by
      rw [gridGraph_adj_iff]; right; exact ⟨Or.inl rfl, rfl⟩
    have hw : pat (r, ⟨c.val + 1, hlt⟩) = .white := by
      cases hc' : pat (r, ⟨c.val + 1, hlt⟩) with
      | white => rfl
      | black => exact False.elim (hnadj (r, c) (r, ⟨c.val + 1, hlt⟩) hadj ⟨hblk, hc'⟩)
    refine ⟨⟨c.val + 1, hlt⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, hw, ?_⟩
    simp [hitoriGridFromPattern, hblk, hlt, hw]
  · have h0 : 0 < c.val := by omega
    have hadj : (gridGraph n).Adj (r, c) (r, ⟨c.val - 1, by omega⟩) := by
      rw [gridGraph_adj_iff]; right; refine ⟨Or.inr ?_, rfl⟩; dsimp; omega
    have hw : pat (r, ⟨c.val - 1, by omega⟩) = .white := by
      cases hc' : pat (r, ⟨c.val - 1, by omega⟩) with
      | white => rfl
      | black => exact False.elim (hnadj (r, c) (r, ⟨c.val - 1, by omega⟩) hadj ⟨hblk, hc'⟩)
    refine ⟨⟨c.val - 1, by omega⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, hw, ?_⟩
    simp [hitoriGridFromPattern, hblk, hlt, h0, hw]

/-- Set of cells where two Hitori colorings disagree (`main.tex:287-291`). -/
@[expose] def hitoriDiffSet {n : ℕ} (sol₁ sol₂ : Fin n × Fin n → HitoriColor) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun c ↦ sol₁ c ≠ sol₂ c

/-- A **flip pair** (`main.tex:289`): two solutions differing in exactly two cells `u ≠ v` whose
white/black colors are swapped. -/
def IsFlipPair {n : ℕ} (sol₁ sol₂ : Fin n × Fin n → HitoriColor)
    (u v : Fin n × Fin n) : Prop :=
  u ≠ v ∧ (∀ c, c ≠ u → c ≠ v → sol₁ c = sol₂ c) ∧
    sol₁ u = .white ∧ sol₂ u = .black ∧ sol₁ v = .black ∧ sol₂ v = .white

/-- Characterization of `IsFlipPair`. -/
theorem isFlipPair_iff {n : ℕ} {sol₁ sol₂ : Fin n × Fin n → HitoriColor}
    {u v : Fin n × Fin n} :
    IsFlipPair sol₁ sol₂ u v ↔
      u ≠ v ∧ (∀ c, c ≠ u → c ≠ v → sol₁ c = sol₂ c) ∧
        sol₁ u = .white ∧ sol₂ u = .black ∧ sol₁ v = .black ∧ sol₂ v = .white := Iff.rfl

/-- A flip pair has differing set equal to `{u, v}` of cardinality `2` (`main.tex:289`). -/
theorem hitoriDiffSet_of_flipPair {n : ℕ} {sol₁ sol₂ : Fin n × Fin n → HitoriColor}
    {u v : Fin n × Fin n} (hfp : IsFlipPair sol₁ sol₂ u v) :
    hitoriDiffSet sol₁ sol₂ = {u, v} ∧ (hitoriDiffSet sol₁ sol₂).card = 2 := by
  have heq : hitoriDiffSet sol₁ sol₂ = {u, v} := by
    ext c
    simp only [hitoriDiffSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases h1 : c = u
      · exact Or.inl h1
      · by_cases h2 : c = v
        · exact Or.inr h2
        · exact False.elim (hne (hfp.2.1 c h1 h2))
    · rintro (rfl | rfl)
      · rw [hfp.2.2.1, hfp.2.2.2.1]; decide
      · rw [hfp.2.2.2.2.1, hfp.2.2.2.2.2]; decide
  exact ⟨heq, by rw [heq, Finset.card_pair hfp.1]⟩

/-- Modify cell `u`'s grid number to duplicate another cell `w` (typically in the same row or
column) to break a local ambiguity (`main.tex:290`). -/
@[expose] def hitoriForceDuplicate {n : ℕ} (P : HitoriPuzzle n)
    (u w : Fin n × Fin n) : HitoriPuzzle n :=
  ⟨Function.update P.grid u (P.grid w)⟩

/-- Pointwise grid lookup after `hitoriForceDuplicate`. -/
theorem hitoriForceDuplicate_grid_apply {n : ℕ} (P : HitoriPuzzle n) (u w x : Fin n × Fin n) :
    (hitoriForceDuplicate P u w).grid x = if x = u then P.grid w else P.grid x := by
  by_cases h : x = u
  · subst h; simp [hitoriForceDuplicate]
  · simp [hitoriForceDuplicate, h]

/-- **Flip-pair / local ambiguity elimination (`main.tex:289-290`)**: copying the value of a
same-row or same-column cell `w ≠ u` (white in `sol₁`) onto `u` (white in `sol₁`, black in `sol₂`)
eliminates `sol₁` while preserving `sol₂` as a valid Hitori solution. -/
theorem hitoriForceDuplicate_eliminates_and_preserves {n : ℕ} {P : HitoriPuzzle n}
    {sol₁ sol₂ : Fin n × Fin n → HitoriColor} {u w : Fin n × Fin n}
    (hs₂ : IsHitoriSolution P sol₂)
    (hu₁ : sol₁ u = .white) (hu₂ : sol₂ u = .black) (hw₁ : sol₁ w = .white)
    (hne : w ≠ u) (hrc : u.1 = w.1 ∨ u.2 = w.2) :
    ¬ IsHitoriSolution (hitoriForceDuplicate P u w) sol₁ ∧
    IsHitoriSolution (hitoriForceDuplicate P u w) sol₂ := by
  constructor
  · intro hsol₁
    have hnd := (isHitoriPreSolution_iff.mp (isHitoriSolution_iff.mp hsol₁).1).1
    rcases hrc with hr | hc
    · have hrow := hitoriNoRowDup_iff.mp (hitoriNoDup_iff.mp hnd).1
      have hcne : u.2 ≠ w.2 := fun h ↦ hne (Prod.ext hr.symm h.symm)
      have hw' : sol₁ (u.1, w.2) = .white := by
        have : (u.1, w.2) = w := Prod.ext hr rfl
        rwa [this]
      have hgrid : (hitoriForceDuplicate P u w).grid (u.1, u.2) =
          (hitoriForceDuplicate P u w).grid (u.1, w.2) := by
        have heqw : (u.1, w.2) = w := Prod.ext hr rfl
        have hequ : (u.1, u.2) = u := Prod.eta u
        simp only [hitoriForceDuplicate, hequ, heqw, Function.update_self,
          Function.update_of_ne hne]
      exact hrow u.1 u.2 w.2 hcne hu₁ hw' hgrid
    · have hcol := hitoriNoColDup_iff.mp (hitoriNoDup_iff.mp hnd).2
      have hrne : u.1 ≠ w.1 := fun h ↦ hne (Prod.ext h.symm hc.symm)
      have hw' : sol₁ (w.1, u.2) = .white := by
        have : (w.1, u.2) = w := Prod.ext rfl hc
        rwa [this]
      have hgrid : (hitoriForceDuplicate P u w).grid (u.1, u.2) =
          (hitoriForceDuplicate P u w).grid (w.1, u.2) := by
        have heqw : (w.1, u.2) = w := Prod.ext rfl hc
        have hequ : (u.1, u.2) = u := Prod.eta u
        simp only [hitoriForceDuplicate, hequ, heqw, Function.update_self,
          Function.update_of_ne hne]
      exact hcol u.2 u.1 w.1 hrne hu₁ hw' hgrid
  · rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
      hitoriNoRowDup_iff, hitoriNoColDup_iff]
    have h2 := isHitoriSolution_iff.mp hs₂
    have h2pre := isHitoriPreSolution_iff.mp h2.1
    have h2nd := hitoriNoDup_iff.mp h2pre.1
    refine ⟨⟨⟨?_, ?_⟩, h2pre.2⟩, h2.2⟩
    · intro r c₁ c₂ hcne hc₁ hc₂ hval
      have hne1 : (r, c₁) ≠ u := fun h ↦ by rw [h, hu₂] at hc₁; cases hc₁
      have hne2 : (r, c₂) ≠ u := fun h ↦ by rw [h, hu₂] at hc₂; cases hc₂
      simp only [hitoriForceDuplicate, Function.update_of_ne hne1,
        Function.update_of_ne hne2] at hval
      exact hitoriNoRowDup_iff.mp h2nd.1 r c₁ c₂ hcne hc₁ hc₂ hval
    · intro c r₁ r₂ hrne hr₁ hr₂ hval
      have hne1 : (r₁, c) ≠ u := fun h ↦ by rw [h, hu₂] at hr₁; cases hr₁
      have hne2 : (r₂, c) ≠ u := fun h ↦ by rw [h, hu₂] at hr₂; cases hr₂
      simp only [hitoriForceDuplicate, Function.update_of_ne hne1,
        Function.update_of_ne hne2] at hval
      exact hitoriNoColDup_iff.mp h2nd.2 c r₁ r₂ hrne hr₁ hr₂ hval

/-- **Strict solution-set shrinkage (`main.tex:290`)**: if `u`'s previous grid entry had no
duplicates in its row or column, then introducing a duplicate at `u` matching a white cell `w`
in `sol₁` strictly reduces the total number of valid Hitori solutions while preserving `sol₂`. -/
theorem hitoriForceDuplicate_card_lt {n : ℕ} {P : HitoriPuzzle n}
    {sol₁ sol₂ : Fin n × Fin n → HitoriColor} {u w : Fin n × Fin n}
    (hs₁ : IsHitoriSolution P sol₁) (hs₂ : IsHitoriSolution P sol₂)
    (hu₁ : sol₁ u = .white) (hu₂ : sol₂ u = .black) (hw₁ : sol₁ w = .white)
    (hne : w ≠ u) (hrc : u.1 = w.1 ∨ u.2 = w.2)
    (hfresh : ∀ x, x ≠ u → (x.1 = u.1 ∨ x.2 = u.2) → P.grid x ≠ P.grid u) :
    (Finset.univ.filter (IsHitoriSolution (hitoriForceDuplicate P u w))).card <
      (Finset.univ.filter (IsHitoriSolution P)).card := by
  have ⟨helim, _⟩ := hitoriForceDuplicate_eliminates_and_preserves hs₂ hu₁ hu₂ hw₁ hne hrc
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff,
      hitoriNoRowDup_iff, hitoriNoColDup_iff]
    have hsp := isHitoriSolution_iff.mp hs
    have hpre := isHitoriPreSolution_iff.mp hsp.1
    have hnd := hitoriNoDup_iff.mp hpre.1
    refine ⟨⟨⟨?_, ?_⟩, hpre.2⟩, hsp.2⟩
    · intro r c₁ c₂ hcne hc₁ hc₂ hval
      by_cases h1 : (r, c₁) = u
      · have hne2 : (r, c₂) ≠ u := fun h2 ↦ hcne (Prod.mk.inj (h1.trans h2.symm)).2
        have hrc2 : (r, c₂).1 = u.1 ∨ (r, c₂).2 = u.2 :=
          Or.inl (show r = u.1 from congrArg Prod.fst h1)
        exact hfresh (r, c₂) hne2 hrc2 (hval.symm.trans (congrArg P.grid h1))
      · by_cases h2 : (r, c₂) = u
        · have hrc1 : (r, c₁).1 = u.1 ∨ (r, c₁).2 = u.2 :=
            Or.inl (show r = u.1 from congrArg Prod.fst h2)
          exact hfresh (r, c₁) h1 hrc1 (hval.trans (congrArg P.grid h2))
        · have hval' : (hitoriForceDuplicate P u w).grid (r, c₁) =
              (hitoriForceDuplicate P u w).grid (r, c₂) := by
            simp only [hitoriForceDuplicate, Function.update_of_ne h1, Function.update_of_ne h2]
            exact hval
          exact hitoriNoRowDup_iff.mp hnd.1 r c₁ c₂ hcne hc₁ hc₂ hval'
    · intro c r₁ r₂ hrne hr₁ hr₂ hval
      by_cases h1 : (r₁, c) = u
      · have hne2 : (r₂, c) ≠ u := fun h2 ↦ hrne (Prod.mk.inj (h1.trans h2.symm)).1
        have hrc2 : (r₂, c).1 = u.1 ∨ (r₂, c).2 = u.2 :=
          Or.inr (show c = u.2 from congrArg Prod.snd h1)
        exact hfresh (r₂, c) hne2 hrc2 (hval.symm.trans (congrArg P.grid h1))
      · by_cases h2 : (r₂, c) = u
        · have hrc1 : (r₁, c).1 = u.1 ∨ (r₁, c).2 = u.2 :=
            Or.inr (show c = u.2 from congrArg Prod.snd h2)
          exact hfresh (r₁, c) h1 hrc1 (hval.trans (congrArg P.grid h2))
        · have hval' : (hitoriForceDuplicate P u w).grid (r₁, c) =
              (hitoriForceDuplicate P u w).grid (r₂, c) := by
            simp only [hitoriForceDuplicate, Function.update_of_ne h1, Function.update_of_ne h2]
            exact hval
          exact hitoriNoColDup_iff.mp hnd.2 c r₁ r₂ hrne hr₁ hr₂ hval'
  · have hmem : sol₁ ∈ Finset.univ.filter (IsHitoriSolution P) := by simp [hs₁]
    have hmem' := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
    exact helim hmem'

/-- **Three-cell ambiguity reduction (`main.tex:291`)**: if two Hitori solutions disagree on at
most three cells `{u, v₁, v₂}` and fixing `u` to match (e.g. via a forced duplicate) leaves `sol₁'`
and `sol₂'` agreeing at `u` and outside `{u, v₁, v₂}`, then their differing set has cardinality
at most `2` (reducing the 3-cell case to a ≤ 2-cell / flip-pair ambiguity). -/
theorem hitoriThreeCell_reduces_to_two {n : ℕ}
    {sol₁ sol₂ : Fin n × Fin n → HitoriColor} {u v₁ v₂ : Fin n × Fin n}
    (hsub : hitoriDiffSet sol₁ sol₂ ⊆ {u, v₁, v₂}) (hagree : sol₁ u = sol₂ u) :
    (hitoriDiffSet sol₁ sol₂).card ≤ 2 := by
  have hsub2 : hitoriDiffSet sol₁ sol₂ ⊆ {v₁, v₂} := by
    intro c hc
    have hm := hsub hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | h1 | h2
    · simp only [hitoriDiffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact False.elim (hc hagree)
    · exact Or.inl h1
    · exact Or.inr h2
  calc
    (hitoriDiffSet sol₁ sol₂).card ≤ ({v₁, v₂} : Finset (Fin n × Fin n)).card :=
      Finset.card_le_card hsub2
    _ ≤ 2 := Finset.card_le_two

/-! ### Binairo Generator (`main.tex:302-315`) -/

/-- The empty Binairo puzzle with no given clues (`main.tex:304`). -/
@[expose] def BinairoPuzzle.empty (n : ℕ) : BinairoPuzzle n :=
  ⟨fun _ ↦ none⟩

/-- Wrap a complete Binairo grid as a fully-clued Binairo puzzle (`main.tex:307-310`). -/
@[expose] def binairoPuzzleOfSolution {n : ℕ} (sol : Fin n × Fin n → Bool) : BinairoPuzzle n :=
  ⟨fun u ↦ some (sol u)⟩

/-- Number of given clues in a Binairo puzzle (`main.tex:312`). -/
@[expose] def binairoClueCount {n : ℕ} (P : BinairoPuzzle n) : ℕ :=
  (Finset.univ.filter fun u : Fin n × Fin n ↦ (P.clues u).isSome).card

/-- Computing `binairoClueCount` from an explicit Finset of clued cells. -/
theorem binairoClueCount_eq_card_of_eq {n : ℕ} {P : BinairoPuzzle n}
    {S : Finset (Fin n × Fin n)}
    (h : (Finset.univ.filter fun u : Fin n × Fin n ↦ (P.clues u).isSome) = S) :
    binairoClueCount P = S.card := by
  unfold binairoClueCount
  rw [h]

/-- Erase the clue at cell `u` from a Binairo puzzle (`main.tex:310`). -/
@[expose] def binairoEraseClue {n : ℕ} (P : BinairoPuzzle n) (u : Fin n × Fin n) :
    BinairoPuzzle n :=
  ⟨Function.update P.clues u none⟩

/-- A fully-clued puzzle formed from any valid Binairo solution has that exact grid as its
unique solution (`main.tex:307-310`). -/
theorem isValidBinairoPuzzle_ofSolution {n : ℕ} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution (BinairoPuzzle.empty n) sol) :
    IsBinairoSolution (binairoPuzzleOfSolution sol) sol ∧
    IsValidBinairoPuzzle (binairoPuzzleOfSolution sol) := by
  have hbase := isBinairoSolution_iff.mp hsol
  have hself : IsBinairoSolution (binairoPuzzleOfSolution sol) sol := by
    rw [isBinairoSolution_iff]
    refine ⟨?_, hbase.2⟩
    rw [binairoRespectsClues_iff]
    intro u b hb
    exact Option.some.inj hb
  refine ⟨hself, ?_⟩
  rw [isValidBinairoPuzzle_iff]
  refine ⟨sol, hself, fun s hs ↦ ?_⟩
  have hcl := binairoRespectsClues_iff.mp (isBinairoSolution_iff.mp hs).1
  funext u
  exact hcl u (sol u) rfl

/-- **SAT completion step of the Binairo generator (`main.tex:304-308`)**: whenever
`binairoSatSolve` completes a sparse initial seed `P₀` to a full grid `sol`, `sol` satisfies `P₀`
and `binairoPuzzleOfSolution sol` is a valid Binairo puzzle with unique solution `sol`. -/
theorem binairoSatComplete_produces_valid {n : ℕ} {P₀ : BinairoPuzzle n}
    {sol : Fin n × Fin n → Bool} (hsat : binairoSatSolve P₀ = some sol) :
    IsBinairoSolution P₀ sol ∧
    IsBinairoSolution (binairoPuzzleOfSolution sol) sol ∧
    IsValidBinairoPuzzle (binairoPuzzleOfSolution sol) := by
  have hsol : IsBinairoSolution P₀ sol := binairoSatSolve_sound P₀ hsat
  have hempty : IsBinairoSolution (BinairoPuzzle.empty n) sol := by
    rw [isBinairoSolution_iff]
    refine ⟨?_, (isBinairoSolution_iff.mp hsol).2⟩
    rw [binairoRespectsClues_iff]
    intro _ _ h; cases h
  exact ⟨hsol, isValidBinairoPuzzle_ofSolution hempty⟩

/-- **Clue-removal solution monotonicity (`main.tex:310-312`)**: erasing any clue preserves every
existing Binairo solution (so the solution set can only grow). -/
theorem isBinairoSolution_of_eraseClue {n : ℕ} {P : BinairoPuzzle n}
    {sol : Fin n × Fin n → Bool} (u : Fin n × Fin n) (hsol : IsBinairoSolution P sol) :
    IsBinairoSolution (binairoEraseClue P u) sol := by
  have h := isBinairoSolution_iff.mp hsol
  rw [isBinairoSolution_iff]
  refine ⟨?_, h.2⟩
  rw [binairoRespectsClues_iff]
  intro c b hc
  by_cases hcu : c = u
  · subst hcu; simp [binairoEraseClue] at hc
  · simp only [binairoEraseClue, Function.update_of_ne hcu] at hc
    exact binairoRespectsClues_iff.mp h.1 c b hc

/-- Erasing a clue never increases `binairoClueCount`. -/
theorem binairoClueCount_eraseClue_le {n : ℕ} (P : BinairoPuzzle n) (u : Fin n × Fin n) :
    binairoClueCount (binairoEraseClue P u) ≤ binairoClueCount P := by
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  by_cases hcu : c = u
  · subst hcu; simp [binairoEraseClue] at hc
  · simpa [binairoEraseClue, Function.update_of_ne hcu] using hc

/-- Erasing an existing clue strictly decreases `binairoClueCount`. -/
theorem binairoClueCount_eraseClue_lt {n : ℕ} {P : BinairoPuzzle n} {u : Fin n × Fin n}
    (hu : (P.clues u).isSome = true) :
    binairoClueCount (binairoEraseClue P u) < binairoClueCount P := by
  refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_cases hcu : c = u
    · subst hcu; simp [binairoEraseClue] at hc
    · simpa [binairoEraseClue, Function.update_of_ne hcu] using hc
  · have hmem : u ∈ Finset.univ.filter fun c : Fin n × Fin n ↦ (P.clues c).isSome := by
      simp [hu]
    have hmem' := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
    simp [binairoEraseClue] at hmem'

/-- Single clue-removal attempt in the Binairo generator: erase `u` and keep the removal iff
`binairoEnumTwo` certifies that uniqueness is preserved (`main.tex:310-312`). -/
@[expose] def binairoDigStep {n : ℕ} (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (prunerOf : ∀ Q : BinairoPuzzle n, BinairoSoundPruner Q)
    (P : BinairoPuzzle n) (u : Fin n × Fin n) : BinairoPuzzle n :=
  let P' := binairoEraseClue P u
  if (binairoEnumTwo P' varH valO (prunerOf P')).isUnique then P' else P

/-- Iterative clue-removal ("digging") loop of the Binairo generator (`main.tex:310-314`): scans
candidate cells `order` and keeps each removal that preserves uniqueness until `targetClues`
is reached or `order` is exhausted. -/
@[expose] def binairoDig {n : ℕ} (varH : BinairoVarHeuristic n) (valO : BinairoValOrder n)
    (prunerOf : ∀ Q : BinairoPuzzle n, BinairoSoundPruner Q) :
    BinairoPuzzle n → List (Fin n × Fin n) → ℕ → BinairoPuzzle n
  | P, [], _ => P
  | P, u :: rest, targetClues =>
    if binairoClueCount P ≤ targetClues then P
    else binairoDig varH valO prunerOf (binairoDigStep varH valO prunerOf P u) rest targetClues

private theorem binairoDigStep_invariant {n : ℕ} (varH : BinairoVarHeuristic n)
    (valO : BinairoValOrder n) (prunerOf : ∀ Q : BinairoPuzzle n, BinairoSoundPruner Q)
    {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) (hval : IsValidBinairoPuzzle P) (u : Fin n × Fin n) :
    let Q := binairoDigStep varH valO prunerOf P u
    IsBinairoSolution Q sol ∧ IsValidBinairoPuzzle Q ∧
    binairoClueCount Q ≤ binairoClueCount P ∧ BinairoRefines Q.clues P.clues := by
  dsimp only [binairoDigStep]
  by_cases huniq : (binairoEnumTwo (binairoEraseClue P u) varH valO
      (prunerOf (binairoEraseClue P u))).isUnique = true
  · simp only [huniq, ↓reduceIte]
    refine ⟨isBinairoSolution_of_eraseClue u hsol,
      (binairoEnumTwo_isUnique_iff _ varH valO _).mp huniq,
      binairoClueCount_eraseClue_le P u, ?_⟩
    rw [binairoRefines_iff]
    intro c b hc
    by_cases hcu : c = u
    · subst hcu; simp [binairoEraseClue] at hc
    · simpa [binairoEraseClue, Function.update_of_ne hcu] using hc
  · have hf : (binairoEnumTwo (binairoEraseClue P u) varH valO
        (prunerOf (binairoEraseClue P u))).isUnique = false := Bool.eq_false_iff.mpr huniq
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsol, hval, le_rfl, binairoRefines_refl P.clues⟩

/-- **Binairo digging-loop invariant (`main.tex:310-314`)**: starting from any valid Binairo
puzzle `P` with unique solution `sol`, iterative clue removal in any cell order and with any target
fill count preserves `IsValidBinairoPuzzle`, preserves the exact unique solution `sol`, never
increases the clue count, and only deletes clues from `P`. -/
theorem binairoDig_preserves_unique_solution {n : ℕ} (varH : BinairoVarHeuristic n)
    (valO : BinairoValOrder n) (prunerOf : ∀ Q : BinairoPuzzle n, BinairoSoundPruner Q)
    {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsol : IsBinairoSolution P sol) (hval : IsValidBinairoPuzzle P)
    (order : List (Fin n × Fin n)) (targetClues : ℕ) :
    let Q := binairoDig varH valO prunerOf P order targetClues
    IsValidBinairoPuzzle Q ∧ IsBinairoSolution Q sol ∧
    (∀ s, IsBinairoSolution Q s → s = sol) ∧
    binairoClueCount Q ≤ binairoClueCount P ∧
    BinairoRefines Q.clues P.clues := by
  induction order generalizing P with
  | nil =>
    have huniq : ∀ s, IsBinairoSolution P s → s = sol := by
      obtain ⟨s₀, _, hs₀⟩ := isValidBinairoPuzzle_iff.mp hval
      intro s hs
      exact (hs₀ s hs).trans (hs₀ sol hsol).symm
    exact ⟨hval, hsol, huniq, le_rfl, binairoRefines_refl P.clues⟩
  | cons u rest ih =>
    unfold binairoDig
    by_cases hle : binairoClueCount P ≤ targetClues
    · simp only [hle, ↓reduceIte]
      have huniq : ∀ s, IsBinairoSolution P s → s = sol := by
        obtain ⟨s₀, _, hs₀⟩ := isValidBinairoPuzzle_iff.mp hval
        intro s hs
        exact (hs₀ s hs).trans (hs₀ sol hsol).symm
      exact ⟨hval, hsol, huniq, le_rfl, binairoRefines_refl P.clues⟩
    · simp only [hle, ↓reduceIte]
      have ⟨hs', hv', hc', href'⟩ := binairoDigStep_invariant varH valO prunerOf hsol hval u
      have ⟨hv'', hs'', hu'', hc'', href''⟩ := ih hs' hv'
      exact ⟨hv'', hs'', hu'', hc''.trans hc', binairoRefines_trans href'' href'⟩

/-- **End-to-end Binairo generator correctness (`main.tex:304-314`)**: completing any solvable
initial seed `P₀` via `binairoSatSolve` and digging clues in any removal order produces a valid
Binairo puzzle whose unique solution is the SAT-completed grid `sol` (which also satisfies `P₀`). -/
theorem binairoGenerate_from_seed_valid {n : ℕ} (varH : BinairoVarHeuristic n)
    (valO : BinairoValOrder n) (prunerOf : ∀ Q : BinairoPuzzle n, BinairoSoundPruner Q)
    {P₀ : BinairoPuzzle n} {sol : Fin n × Fin n → Bool}
    (hsat : binairoSatSolve P₀ = some sol)
    (order : List (Fin n × Fin n)) (targetClues : ℕ) :
    let Q := binairoDig varH valO prunerOf (binairoPuzzleOfSolution sol) order targetClues
    IsBinairoSolution P₀ sol ∧ IsValidBinairoPuzzle Q ∧
    IsBinairoSolution Q sol ∧ (∀ s, IsBinairoSolution Q s → s = sol) := by
  have ⟨hP₀, hsol, hval⟩ := binairoSatComplete_produces_valid hsat
  have ⟨hvQ, hsQ, huQ, _, _⟩ :=
    binairoDig_preserves_unique_solution varH valO prunerOf hsol hval order targetClues
  exact ⟨hP₀, hvQ, hsQ, huQ⟩

end

end Papers.arxiv_2608_00768
