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

public import CslibFrontier.Logics.Propositional.CSP
public import Papers.arxiv_2608_00768.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Constraint Satisfaction Problem (CSP) Formulations of Hitori and Binairo

This module formalizes the CSP modeling of Hitori and Binairo in Section 2
(`sec:background`, `main.tex:153-157`) of Lukas Zandomeneghi, Rainhard Dieter Findling, and
Marc Kurz, *Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles*
(`arXiv:2608.00768`), directly on the canonical upstream carrier `Cslib.Logic.PL.CSP`,
under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».HitoriCSPRel`, `Papers.«arxiv-2608.00768».hitoriCSPSem`,
  `Papers.«arxiv-2608.00768».hitoriCSP`: Hitori encoded over `Cslib.Logic.PL.CSP`.
- `Papers.«arxiv-2608.00768».BinairoCSPRel`, `Papers.«arxiv-2608.00768».binairoCSPSem`,
  `Papers.«arxiv-2608.00768».binairoCSP`: Binairo encoded over `Cslib.Logic.PL.CSP`.

## Main results

- `Papers.«arxiv-2608.00768».hitoriCSP_eval_eq_true_iff`,
  `Papers.«arxiv-2608.00768».hitoriCSP_satisfiable_iff`,
  `Papers.«arxiv-2608.00768».hitoriCSP_modelCountOn_eq_one_iff`: exact CSP semantics,
  satisfiability, and unique-solution model-count equivalence for Hitori.
- `Papers.«arxiv-2608.00768».binairoCSP_eval_eq_true_iff`,
  `Papers.«arxiv-2608.00768».binairoCSP_satisfiable_iff`,
  `Papers.«arxiv-2608.00768».binairoCSP_modelCountOn_eq_one_iff`: exact CSP semantics,
  satisfiability, and unique-solution model-count equivalence for Binairo.
-/

public section

namespace Papers.arxiv_2608_00768

open Cslib.Logic.PL

/-! ### Hitori CSP Formulation (`main.tex:153-157`) -/

/-- Relation alphabet for the Hitori CSP formulation (`main.tex:153-157`). -/
inductive HitoriCSPRel : Type
  | notBothWhite : HitoriCSPRel
  | notBothBlack : HitoriCSPRel
  | allWhiteConnected : HitoriCSPRel
  deriving DecidableEq, Repr

/-- Semantics of Hitori CSP relations on lists of cell colors (`main.tex:153-157`). -/
@[expose] def hitoriCSPSem (n : ℕ) : HitoriCSPRel → List HitoriColor → Bool
  | .notBothWhite, [c₁, c₂] => !(c₁ == .white && c₂ == .white)
  | .notBothBlack, [c₁, c₂] => !(c₁ == .black && c₂ == .black)
  | .allWhiteConnected, xs =>
    isSubgraphConnectedBool n fun p ↦ xs.getD (cellIndex n p) .black == .white
  | _, _ => false

/-- Row-duplicate binary constraints of `hitoriCSP`. -/
@[expose] def hitoriCSPRowDup {n : ℕ} (P : HitoriPuzzle n) :
    CSP HitoriCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r ↦
    (List.finRange n).flatMap fun c₁ ↦
      (List.finRange n).filterMap fun c₂ ↦
        if c₁.val < c₂.val && P.grid (r, c₁) == P.grid (r, c₂) then
          some ⟨.notBothWhite, [(r, c₁), (r, c₂)]⟩
        else none

/-- Column-duplicate binary constraints of `hitoriCSP`. -/
@[expose] def hitoriCSPColDup {n : ℕ} (P : HitoriPuzzle n) :
    CSP HitoriCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun c ↦
    (List.finRange n).flatMap fun r₁ ↦
      (List.finRange n).filterMap fun r₂ ↦
        if r₁.val < r₂.val && P.grid (r₁, c) == P.grid (r₂, c) then
          some ⟨.notBothWhite, [(r₁, c), (r₂, c)]⟩
        else none

/-- Orthogonal non-adjacency binary constraints of `hitoriCSP`. -/
@[expose] def hitoriCSPAdjBlack (n : ℕ) : CSP HitoriCSPRel (Fin n × Fin n) :=
  (allCells n).flatMap fun u ↦
    (gridNeighbors n u).map fun v ↦ ⟨.notBothBlack, [u, v]⟩

/-- Hitori puzzle encoded as a `Cslib.Logic.PL.CSP` instance over variables `Fin n × Fin n` and
domain `HitoriColor` (`main.tex:153-157`). -/
@[expose] def hitoriCSP {n : ℕ} (P : HitoriPuzzle n) :
    CSP HitoriCSPRel (Fin n × Fin n) :=
  hitoriCSPRowDup P ++ hitoriCSPColDup P ++ hitoriCSPAdjBlack n ++
    [⟨.allWhiteConnected, allCells n⟩]

/-- Exact equivalence between `hitoriCSP` evaluation and `IsHitoriSolution`
(`main.tex:153-157`). -/
theorem hitoriCSP_eval_eq_true_iff {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) :
    (hitoriCSP P).eval (hitoriCSPSem n) sol = true ↔ IsHitoriSolution P sol := by
  have hrow :
      (hitoriCSPRowDup P).eval (hitoriCSPSem n) sol = true ↔ HitoriNoRowDup P sol := by
    rw [hitoriNoRowDup_iff]
    simp only [hitoriCSPRowDup, CSP.eval, List.all_eq_true, List.mem_flatMap, List.mem_filterMap,
      List.mem_finRange, true_and]
    constructor
    · intro h r c₁ c₂ hne h₁ h₂ heq
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h ⟨.notBothWhite, [(r, c₁), (r, c₂)]⟩ ⟨r, c₁, c₂, by simp [hlt, heq]⟩
        simp [Constraint.eval, hitoriCSPSem, h₁, h₂] at hc
      · have hc := h ⟨.notBothWhite, [(r, c₂), (r, c₁)]⟩ ⟨r, c₂, c₁, by simp [hgt, heq.symm]⟩
        simp [Constraint.eval, hitoriCSPSem, h₁, h₂] at hc
    · rintro h _ ⟨r, c₁, c₂, hif⟩
      by_cases hcond : c₁.val < c₂.val ∧ P.grid (r, c₁) = P.grid (r, c₂)
      · have hcond' : (decide (c₁.val < c₂.val) && (P.grid (r, c₁) == P.grid (r, c₂))) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcond', ↓reduceIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, List.map_cons, List.map_nil, hitoriCSPSem, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hboth
        push Not at hboth
        exact h r c₁ c₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hcond.1)) hboth.1 hboth.2 hcond.2
      · have hcond' : ¬((decide (c₁.val < c₂.val) &&
            (P.grid (r, c₁) == P.grid (r, c₂))) = true) := by
          simpa using hcond
        simp only [hcond'] at hif
        cases hif
  have hcol :
      (hitoriCSPColDup P).eval (hitoriCSPSem n) sol = true ↔ HitoriNoColDup P sol := by
    rw [hitoriNoColDup_iff]
    simp only [hitoriCSPColDup, CSP.eval, List.all_eq_true, List.mem_flatMap, List.mem_filterMap,
      List.mem_finRange, true_and]
    constructor
    · intro h c r₁ r₂ hne h₁ h₂ heq
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h ⟨.notBothWhite, [(r₁, c), (r₂, c)]⟩ ⟨c, r₁, r₂, by simp [hlt, heq]⟩
        simp [Constraint.eval, hitoriCSPSem, h₁, h₂] at hc
      · have hc := h ⟨.notBothWhite, [(r₂, c), (r₁, c)]⟩ ⟨c, r₂, r₁, by simp [hgt, heq.symm]⟩
        simp [Constraint.eval, hitoriCSPSem, h₁, h₂] at hc
    · rintro h _ ⟨c, r₁, r₂, hif⟩
      by_cases hcond : r₁.val < r₂.val ∧ P.grid (r₁, c) = P.grid (r₂, c)
      · have hcond' : (decide (r₁.val < r₂.val) && (P.grid (r₁, c) == P.grid (r₂, c))) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcond', ↓reduceIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, List.map_cons, List.map_nil, hitoriCSPSem, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hboth
        push Not at hboth
        exact h c r₁ r₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hcond.1)) hboth.1 hboth.2 hcond.2
      · have hcond' : ¬((decide (r₁.val < r₂.val) &&
            (P.grid (r₁, c) == P.grid (r₂, c))) = true) := by
          simpa using hcond
        simp only [hcond'] at hif
        cases hif
  have hadj :
      (hitoriCSPAdjBlack n).eval (hitoriCSPSem n) sol = true ↔ HitoriNoAdjBlack sol := by
    rw [hitoriNoAdjBlack_iff]
    simp only [hitoriCSPAdjBlack, CSP.eval, List.all_eq_true, List.mem_flatMap, List.mem_map,
      mem_allCells, true_and, mem_gridNeighbors_iff]
    constructor
    · intro h u v huv ⟨hu, hv⟩
      have hc := h ⟨.notBothBlack, [u, v]⟩ ⟨u, v, huv, rfl⟩
      simp [Constraint.eval, hitoriCSPSem, hu, hv] at hc
    · rintro h _ ⟨u, v, huv, rfl⟩
      simp only [Constraint.eval, List.map_cons, List.map_nil, hitoriCSPSem, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hboth
      push Not at hboth
      exact h u v huv hboth
  have hconn :
      Constraint.eval (hitoriCSPSem n) sol ⟨.allWhiteConnected, allCells n⟩ = true ↔
      HitoriWhiteConnected sol := by
    simp only [Constraint.eval, hitoriCSPSem]
    have hfun : (fun p ↦ ((allCells n).map sol).getD (cellIndex n p) .black == .white) =
        (fun p ↦ sol p == .white) := by
      funext p
      rw [getD_map_allCells_cellIndex]
    rw [hfun]
    exact isHitoriWhiteConnectedBool_eq_true_iff sol
  simp only [hitoriCSP, CSP.eval, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
    and_true]
  change (((hitoriCSPRowDup P).eval (hitoriCSPSem n) sol = true ∧
      (hitoriCSPColDup P).eval (hitoriCSPSem n) sol = true) ∧
      (hitoriCSPAdjBlack n).eval (hitoriCSPSem n) sol = true) ∧
      Constraint.eval (hitoriCSPSem n) sol ⟨.allWhiteConnected, allCells n⟩ = true ↔
      IsHitoriSolution P sol
  rw [hrow, hcol, hadj, hconn]
  simp only [isHitoriSolution_iff, isHitoriPreSolution_iff, hitoriNoDup_iff, and_assoc]

/-- Satisfiability of `hitoriCSP P` coincides with existence of a Hitori solution. -/
theorem hitoriCSP_satisfiable_iff {n : ℕ} (P : HitoriPuzzle n) :
    (hitoriCSP P).Satisfiable (hitoriCSPSem n) ↔ ∃ sol, IsHitoriSolution P sol :=
  exists_congr fun sol ↦ hitoriCSP_eval_eq_true_iff P sol

/-- The declared-variable CSP model count equals `1` if and only if the Hitori puzzle is valid
(uniquely solvable; `main.tex:114, 153-157`). -/
theorem hitoriCSP_modelCountOn_eq_one_iff {n : ℕ} (P : HitoriPuzzle n) :
    (hitoriCSP P).modelCountOn (hitoriCSPSem n) Finset.univ = 1 ↔ IsValidHitoriPuzzle P := by
  rw [isValidHitoriPuzzle_iff, CSP.modelCountOn, Finset.card_eq_one]
  let U : Finset (Fin n × Fin n) := Finset.univ
  let e : (U → HitoriColor) ≃ (Fin n × Fin n → HitoriColor) :=
    { toFun := fun f p ↦ f ⟨p, Finset.mem_univ p⟩
      invFun := fun g p ↦ g p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmem : ∀ f : U → HitoriColor,
      f ∈ Finset.univ.filter (fun σ : U → HitoriColor ↦
        (hitoriCSP P).eval (hitoriCSPSem n)
          (fun v ↦ if h : v ∈ U then σ ⟨v, h⟩ else default) = true) ↔
        IsHitoriSolution P (e f) := by
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, dite_true]
    exact hitoriCSP_eval_eq_true_iff P (e f)
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e f, (hmem f).mp (by rw [hf]; simp), fun sol hsol ↦ ?_⟩
    have hmem' : e.symm sol ∈ ({f} : Finset _) := by
      rw [← hf]
      exact (hmem (e.symm sol)).mpr (by simpa using hsol)
    have heq : e.symm sol = f := Finset.mem_singleton.mp hmem'
    simpa using congrArg e heq
  · rintro ⟨sol, hsol, huniq⟩
    refine ⟨e.symm sol, ?_⟩
    ext f
    rw [hmem, Finset.mem_singleton]
    constructor
    · intro hf
      have heq : e f = sol := huniq (e f) hf
      exact e.injective (by simpa using heq)
    · rintro rfl
      simpa using hsol

/-! ### Binairo CSP Formulation (`main.tex:153-157`) -/

/-- Relation alphabet for the Binairo CSP formulation (`main.tex:153-157`). -/
inductive BinairoCSPRel : Type
  | fixVal (b : Bool) : BinairoCSPRel
  | balanced : BinairoCSPRel
  | notAllEqual : BinairoCSPRel
  | halvesDiffer (len : ℕ) : BinairoCSPRel
  deriving DecidableEq, Repr

/-- Semantics of Binairo CSP relations on lists of Boolean cell values (`main.tex:153-157`). -/
@[expose] def binairoCSPSem : BinairoCSPRel → List Bool → Bool
  | .fixVal b, [x] => x == b
  | .balanced, xs => xs.count false == xs.count true
  | .notAllEqual, [a, b, c] => !(a == b && b == c)
  | .halvesDiffer len, xs => xs.take len != xs.drop len
  | _, _ => false

/-- Clue-fixing constraints of `binairoCSP`. -/
@[expose] def binairoCSPClues {n : ℕ} (P : BinairoPuzzle n) :
    CSP BinairoCSPRel (Fin n × Fin n) :=
  (allCells n).filterMap fun p ↦
    match P.clues p with
    | none => none
    | some b => some ⟨.fixVal b, [p]⟩

/-- Row-balance constraints of `binairoCSP`. -/
@[expose] def binairoCSPRowBal (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).map fun r ↦ ⟨.balanced, rowCells n r⟩

/-- Column-balance constraints of `binairoCSP`. -/
@[expose] def binairoCSPColBal (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).map fun c ↦ ⟨.balanced, colCells n c⟩

/-- Row no-triple constraints of `binairoCSP`. -/
@[expose] def binairoCSPRowTriple (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r ↦
    (List.finRange n).filterMap fun c ↦
      if hc : c.val + 2 < n then
        some ⟨.notAllEqual, [(r, c), (r, ⟨c.val + 1, by omega⟩), (r, ⟨c.val + 2, by omega⟩)]⟩
      else none

/-- Column no-triple constraints of `binairoCSP`. -/
@[expose] def binairoCSPColTriple (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun c ↦
    (List.finRange n).filterMap fun r ↦
      if hr : r.val + 2 < n then
        some ⟨.notAllEqual, [(r, c), (⟨r.val + 1, by omega⟩, c), (⟨r.val + 2, by omega⟩, c)]⟩
      else none

/-- Pairwise row-distinctness constraints of `binairoCSP`. -/
@[expose] def binairoCSPRowDist (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r₁ ↦
    (List.finRange n).filterMap fun r₂ ↦
      if r₁.val < r₂.val then
        some ⟨.halvesDiffer n, rowCells n r₁ ++ rowCells n r₂⟩
      else none

/-- Pairwise column-distinctness constraints of `binairoCSP`. -/
@[expose] def binairoCSPColDist (n : ℕ) : CSP BinairoCSPRel (Fin n × Fin n) :=
  (List.finRange n).flatMap fun c₁ ↦
    (List.finRange n).filterMap fun c₂ ↦
      if c₁.val < c₂.val then
        some ⟨.halvesDiffer n, colCells n c₁ ++ colCells n c₂⟩
      else none

/-- Binairo puzzle encoded as a `Cslib.Logic.PL.CSP` instance over variables `Fin n × Fin n` and
domain `Bool` (`main.tex:153-157`). -/
@[expose] def binairoCSP {n : ℕ} (P : BinairoPuzzle n) :
    CSP BinairoCSPRel (Fin n × Fin n) :=
  binairoCSPClues P ++ binairoCSPRowBal n ++ binairoCSPColBal n ++
    binairoCSPRowTriple n ++ binairoCSPColTriple n ++
    binairoCSPRowDist n ++ binairoCSPColDist n

private theorem count_map_finRange_eq_card_filter {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    ((List.finRange n).map f).count b = (Finset.univ.filter fun i : Fin n ↦ f i = b).card := by
  rw [List.count_eq_countP, List.countP_map]
  have hlen : (List.finRange n).countP (fun i ↦ f i == b) =
      ((List.finRange n).filter fun i ↦ f i == b).length :=
    List.countP_eq_length_filter
  rw [show (fun x ↦ (x == b)) ∘ f = (fun i ↦ f i == b) by rfl, hlen]
  have hnodup : ((List.finRange n).filter fun i ↦ f i == b).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- Exact equivalence between `binairoCSP` evaluation and `IsBinairoSolution`
(`main.tex:153-157`). -/
theorem binairoCSP_eval_eq_true_iff {n : ℕ} (P : BinairoPuzzle n)
    (sol : Fin n × Fin n → Bool) :
    (binairoCSP P).eval binairoCSPSem sol = true ↔ IsBinairoSolution P sol := by
  have hclue :
      (binairoCSPClues P).eval binairoCSPSem sol = true ↔ BinairoRespectsClues P sol := by
    rw [binairoRespectsClues_iff]
    simp only [binairoCSPClues, CSP.eval, List.all_eq_true, List.mem_filterMap, mem_allCells,
      true_and]
    constructor
    · intro h p b hpb
      have hc := h ⟨.fixVal b, [p]⟩ ⟨p, by simp [hpb]⟩
      simpa [Constraint.eval, binairoCSPSem] using hc
    · rintro h _ ⟨p, hp⟩
      cases hcl : P.clues p with
      | none => simp [hcl] at hp
      | some b =>
        simp only [hcl, Option.some.injEq] at hp
        subst hp
        simpa [Constraint.eval, binairoCSPSem] using h p b hcl
  have hrbal :
      (binairoCSPRowBal n).eval binairoCSPSem sol = true ↔ BinairoRowBalanced sol := by
    rw [binairoRowBalanced_iff]
    simp only [binairoCSPRowBal, CSP.eval, List.all_eq_true, List.mem_map, List.mem_finRange,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, Constraint.eval, map_rowCells,
      binairoCSPSem, beq_iff_eq]
    refine forall_congr' fun r ↦ ?_
    rw [count_map_finRange_eq_card_filter (fun c ↦ sol (r, c)) false,
      count_map_finRange_eq_card_filter (fun c ↦ sol (r, c)) true]
  have hcbal :
      (binairoCSPColBal n).eval binairoCSPSem sol = true ↔ BinairoColBalanced sol := by
    rw [binairoColBalanced_iff]
    simp only [binairoCSPColBal, CSP.eval, List.all_eq_true, List.mem_map, List.mem_finRange,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, Constraint.eval, map_colCells,
      binairoCSPSem, beq_iff_eq]
    refine forall_congr' fun c ↦ ?_
    rw [count_map_finRange_eq_card_filter (fun r ↦ sol (r, c)) false,
      count_map_finRange_eq_card_filter (fun r ↦ sol (r, c)) true]
  have hrtrip :
      (binairoCSPRowTriple n).eval binairoCSPSem sol = true ↔ BinairoNoTripleRow sol := by
    rw [binairoNoTripleRow_iff]
    simp only [binairoCSPRowTriple, CSP.eval, List.all_eq_true, List.mem_flatMap,
      List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h r c
      split_ifs with hc
      have hmem := h ⟨.notAllEqual,
        [(r, c), (r, ⟨c.val + 1, by omega⟩), (r, ⟨c.val + 2, by omega⟩)]⟩
        ⟨r, c, by simp [hc]⟩
      simp only [Constraint.eval, List.map_cons, List.map_nil, binairoCSPSem, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hmem
      rintro ⟨h1, h2⟩
      rcases hmem with hmem | hmem
      · exact hmem h1
      · exact hmem h2
    · rintro h _ ⟨r, c, hif⟩
      by_cases hc : c.val + 2 < n
      · simp only [hc, ↓reduceDIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, List.map_cons, List.map_nil, binairoCSPSem, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hboth
        push Not at hboth
        have hrc := h r c
        simp only [hc, ↓reduceDIte] at hrc
        exact hrc hboth
      · simp only [hc, ↓reduceDIte] at hif
        cases hif
  have hctrip :
      (binairoCSPColTriple n).eval binairoCSPSem sol = true ↔ BinairoNoTripleCol sol := by
    rw [binairoNoTripleCol_iff]
    simp only [binairoCSPColTriple, CSP.eval, List.all_eq_true, List.mem_flatMap,
      List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h c r
      split_ifs with hr
      have hmem := h ⟨.notAllEqual,
        [(r, c), (⟨r.val + 1, by omega⟩, c), (⟨r.val + 2, by omega⟩, c)]⟩
        ⟨c, r, by simp [hr]⟩
      simp only [Constraint.eval, List.map_cons, List.map_nil, binairoCSPSem, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hmem
      rintro ⟨h1, h2⟩
      rcases hmem with hmem | hmem
      · exact hmem h1
      · exact hmem h2
    · rintro h _ ⟨c, r, hif⟩
      by_cases hr : r.val + 2 < n
      · simp only [hr, ↓reduceDIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, List.map_cons, List.map_nil, binairoCSPSem, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hboth
        push Not at hboth
        have hcr := h c r
        simp only [hr, ↓reduceDIte] at hcr
        exact hcr hboth
      · simp only [hr, ↓reduceDIte] at hif
        cases hif
  have hrdist :
      (binairoCSPRowDist n).eval binairoCSPSem sol = true ↔ BinairoRowsDistinct sol := by
    rw [binairoRowsDistinct_iff]
    simp only [binairoCSPRowDist, CSP.eval, List.all_eq_true, List.mem_flatMap, List.mem_filterMap,
      List.mem_finRange, true_and]
    have htake : ∀ r₁ r₂ : Fin n,
        ((rowCells n r₁ ++ rowCells n r₂).map sol).take n =
          (List.finRange n).map fun c ↦ sol (r₁, c) := by
      intro r₁ r₂
      rw [List.map_append, List.take_left' (by simp [rowCells_length]), map_rowCells]
    have hdrop : ∀ r₁ r₂ : Fin n,
        ((rowCells n r₁ ++ rowCells n r₂).map sol).drop n =
          (List.finRange n).map fun c ↦ sol (r₂, c) := by
      intro r₁ r₂
      rw [List.map_append, List.drop_left' (by simp [rowCells_length]), map_rowCells]
    constructor
    · intro h r₁ r₂ hne
      by_contra hall
      push Not at hall
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h ⟨.halvesDiffer n, rowCells n r₁ ++ rowCells n r₂⟩ ⟨r₁, r₂, by simp [hlt]⟩
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq] at hc
        exact hc (List.map_congr_left fun c _ ↦ hall c)
      · have hc := h ⟨.halvesDiffer n, rowCells n r₂ ++ rowCells n r₁⟩ ⟨r₂, r₁, by simp [hgt]⟩
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq] at hc
        exact hc (List.map_congr_left fun c _ ↦ (hall c).symm)
    · rintro h _ ⟨r₁, r₂, hif⟩
      by_cases hlt : r₁.val < r₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq]
        intro heq
        obtain ⟨c, hc⟩ := h r₁ r₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hlt))
        have hget : ((List.finRange n).map fun c' ↦ sol (r₁, c'))[c.val]'(by simp) =
            ((List.finRange n).map fun c' ↦ sol (r₂, c'))[c.val]'(by simp) := by
          simp only [heq]
        simp only [List.getElem_map, List.getElem_finRange] at hget
        exact hc hget
      · simp only [hlt, ↓reduceIte] at hif
        cases hif
  have hcdist :
      (binairoCSPColDist n).eval binairoCSPSem sol = true ↔ BinairoColsDistinct sol := by
    rw [binairoColsDistinct_iff]
    simp only [binairoCSPColDist, CSP.eval, List.all_eq_true, List.mem_flatMap, List.mem_filterMap,
      List.mem_finRange, true_and]
    have htake : ∀ c₁ c₂ : Fin n,
        ((colCells n c₁ ++ colCells n c₂).map sol).take n =
          (List.finRange n).map fun r ↦ sol (r, c₁) := by
      intro c₁ c₂
      rw [List.map_append, List.take_left' (by simp [colCells_length]), map_colCells]
    have hdrop : ∀ c₁ c₂ : Fin n,
        ((colCells n c₁ ++ colCells n c₂).map sol).drop n =
          (List.finRange n).map fun r ↦ sol (r, c₂) := by
      intro c₁ c₂
      rw [List.map_append, List.drop_left' (by simp [colCells_length]), map_colCells]
    constructor
    · intro h c₁ c₂ hne
      by_contra hall
      push Not at hall
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h ⟨.halvesDiffer n, colCells n c₁ ++ colCells n c₂⟩ ⟨c₁, c₂, by simp [hlt]⟩
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq] at hc
        exact hc (List.map_congr_left fun r _ ↦ hall r)
      · have hc := h ⟨.halvesDiffer n, colCells n c₂ ++ colCells n c₁⟩ ⟨c₂, c₁, by simp [hgt]⟩
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq] at hc
        exact hc (List.map_congr_left fun r _ ↦ (hall r).symm)
    · rintro h _ ⟨c₁, c₂, hif⟩
      by_cases hlt : c₁.val < c₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hif
        subst hif
        simp only [Constraint.eval, binairoCSPSem, htake, hdrop, bne_iff_ne, ne_eq]
        intro heq
        obtain ⟨r, hr⟩ := h c₁ c₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hlt))
        have hget : ((List.finRange n).map fun r' ↦ sol (r', c₁))[r.val]'(by simp) =
            ((List.finRange n).map fun r' ↦ sol (r', c₂))[r.val]'(by simp) := by
          simp only [heq]
        simp only [List.getElem_map, List.getElem_finRange] at hget
        exact hr hget
      · simp only [hlt, ↓reduceIte] at hif
        cases hif
  simp only [binairoCSP, CSP.eval, List.all_append, Bool.and_eq_true]
  change ((((((binairoCSPClues P).eval binairoCSPSem sol = true ∧
      (binairoCSPRowBal n).eval binairoCSPSem sol = true) ∧
      (binairoCSPColBal n).eval binairoCSPSem sol = true) ∧
      (binairoCSPRowTriple n).eval binairoCSPSem sol = true) ∧
      (binairoCSPColTriple n).eval binairoCSPSem sol = true) ∧
      (binairoCSPRowDist n).eval binairoCSPSem sol = true) ∧
      (binairoCSPColDist n).eval binairoCSPSem sol = true ↔ IsBinairoSolution P sol
  rw [hclue, hrbal, hcbal, hrtrip, hctrip, hrdist, hcdist]
  simp only [isBinairoSolution_iff, binairoBalanced_iff, binairoNoTriple_iff, binairoDistinct_iff,
    and_assoc]

/-- Satisfiability of `binairoCSP P` coincides with existence of a Binairo solution. -/
theorem binairoCSP_satisfiable_iff {n : ℕ} (P : BinairoPuzzle n) :
    (binairoCSP P).Satisfiable binairoCSPSem ↔ ∃ sol, IsBinairoSolution P sol :=
  exists_congr fun sol ↦ binairoCSP_eval_eq_true_iff P sol

/-- The declared-variable CSP model count equals `1` if and only if the Binairo puzzle is valid
(uniquely solvable; `main.tex:123, 153-157`). -/
theorem binairoCSP_modelCountOn_eq_one_iff {n : ℕ} (P : BinairoPuzzle n) :
    (binairoCSP P).modelCountOn binairoCSPSem Finset.univ = 1 ↔ IsValidBinairoPuzzle P := by
  rw [isValidBinairoPuzzle_iff, CSP.modelCountOn, Finset.card_eq_one]
  let U : Finset (Fin n × Fin n) := Finset.univ
  let e : (U → Bool) ≃ (Fin n × Fin n → Bool) :=
    { toFun := fun f p ↦ f ⟨p, Finset.mem_univ p⟩
      invFun := fun g p ↦ g p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmem : ∀ f : U → Bool,
      f ∈ Finset.univ.filter (fun σ : U → Bool ↦
        (binairoCSP P).eval binairoCSPSem
          (fun v ↦ if h : v ∈ U then σ ⟨v, h⟩ else default) = true) ↔
        IsBinairoSolution P (e f) := by
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, dite_true]
    exact binairoCSP_eval_eq_true_iff P (e f)
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e f, (hmem f).mp (by rw [hf]; simp), fun sol hsol ↦ ?_⟩
    have hmem' : e.symm sol ∈ ({f} : Finset _) := by
      rw [← hf]
      exact (hmem (e.symm sol)).mpr (by simpa using hsol)
    have heq : e.symm sol = f := Finset.mem_singleton.mp hmem'
    simpa using congrArg e heq
  · rintro ⟨sol, hsol, huniq⟩
    refine ⟨e.symm sol, ?_⟩
    ext f
    rw [hmem, Finset.mem_singleton]
    constructor
    · intro hf
      have heq : e f = sol := huniq (e f) hf
      exact e.injective (by simpa using heq)
    · rintro rfl
      simpa using hsol

end Papers.arxiv_2608_00768
