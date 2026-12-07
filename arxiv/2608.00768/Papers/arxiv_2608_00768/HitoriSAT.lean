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

public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2608_00768.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# SAT-Based Hitori Solver and Iterative Connectivity Refinement

This module formalizes the SAT-based Hitori solver in Section 4.1 (`main.tex:199-203`) and its
iterative connectivity refinement loop analyzed in Section 7.2 (`main.tex:474-489`) of
Lukas Zandomeneghi, Rainhard Dieter Findling, and Marc Kurz,
*Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles*
(`arXiv:2608.00768`), built on `Cslib.Logic.PL.CNF` and the verified upstream DPLL solver
`Cslib.Algorithms.Lean.DPLL.solve`, under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».hitoriBaseCNF`: base CNF encoding of Hitori duplicate and
  non-adjacent-black constraints (`main.tex:200-202`).
- `Papers.«arxiv-2608.00768».blockingClause`: full-assignment blocking clause excluding a
  disconnected candidate model (`main.tex:203, 478`).
- `Papers.«arxiv-2608.00768».cutBlockingClause`: component-boundary cut blocking clause.
- `Papers.«arxiv-2608.00768».hitoriSatSolve`: verified executable iterative SAT-modulo-connectivity
  solver invoking `Cslib.Algorithms.Lean.DPLL.solve` and recording the number of SAT solver calls.

## Main results

- `Papers.«arxiv-2608.00768».hitoriBaseCNF_eval_iff`: exact equivalence between `hitoriBaseCNF`
  models and Hitori pre-solutions (`IsHitoriPreSolution`).
- `Papers.«arxiv-2608.00768».eval_blockingClause_iff`: `blockingClause σ` excludes exactly `σ`.
- `Papers.«arxiv-2608.00768».eval_cutBlockingClause_self_false` and
  `Papers.«arxiv-2608.00768».eval_cutBlockingClause_of_whiteConnected`: the component-cut clause
  falsifies the disconnected candidate while preserving every connected Hitori coloring.
- `Papers.«arxiv-2608.00768».hitoriSatSolve_sound`,
  `Papers.«arxiv-2608.00768».hitoriSatSolve_complete`, and
  `Papers.«arxiv-2608.00768».hitoriSatSolve_calls_le`: soundness, completeness, and sharp
  refinement-call upper bound `satCalls ≤ #{disconnected pre-solutions} + 1`.
-/

public section

namespace Papers.arxiv_2608_00768

open SimpleGraph
open Cslib.Logic.PL
open Cslib.Algorithms.Lean

/-! ### Base CNF Encoding for Hitori (`main.tex:200-202`) -/

/-- Row-duplicate 2-clauses: for every row `r` and `c₁ < c₂` sharing a number, at least one cell
must be black (`true`). -/
@[expose] def hitoriRowDupCNF {n : ℕ} (P : HitoriPuzzle n) : CNF (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r ↦
    (List.finRange n).flatMap fun c₁ ↦
      (List.finRange n).filterMap fun c₂ ↦
        if c₁.val < c₂.val && P.grid (r, c₁) == P.grid (r, c₂) then
          some [((r, c₁), true), ((r, c₂), true)]
        else none

/-- Column-duplicate 2-clauses: for every column `c` and `r₁ < r₂` sharing a number, at least one
cell must be black (`true`). -/
@[expose] def hitoriColDupCNF {n : ℕ} (P : HitoriPuzzle n) : CNF (Fin n × Fin n) :=
  (List.finRange n).flatMap fun c ↦
    (List.finRange n).flatMap fun r₁ ↦
      (List.finRange n).filterMap fun r₂ ↦
        if r₁.val < r₂.val && P.grid (r₁, c) == P.grid (r₂, c) then
          some [((r₁, c), true), ((r₂, c), true)]
        else none

/-- Orthogonal non-adjacency 2-clauses: for adjacent cells `u, v`, at least one must be white
(`false`). -/
@[expose] def hitoriAdjBlackCNF (n : ℕ) : CNF (Fin n × Fin n) :=
  (allCells n).flatMap fun u ↦
    (gridNeighbors n u).map fun v ↦ [(u, false), (v, false)]

/-- Base Hitori CNF formula encoding row/column duplicate rules and non-adjacent black cells
(`main.tex:200-202`). White-cell connectivity is enforced iteratively via blocking clauses. -/
@[expose] def hitoriBaseCNF {n : ℕ} (P : HitoriPuzzle n) : CNF (Fin n × Fin n) :=
  hitoriRowDupCNF P ++ hitoriColDupCNF P ++ hitoriAdjBlackCNF n

/-- Exact semantic equivalence between `hitoriBaseCNF P` and `IsHitoriPreSolution P`
(`main.tex:200-202`). -/
theorem hitoriBaseCNF_eval_iff {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) :
    (hitoriBaseCNF P).eval (fun p ↦ (sol p).toBool) = true ↔ IsHitoriPreSolution P sol := by
  let σ : Fin n × Fin n → Bool := fun p ↦ (sol p).toBool
  have hrow : (hitoriRowDupCNF P).eval σ = true ↔ HitoriNoRowDup P sol := by
    rw [hitoriNoRowDup_iff, CNF.eval_eq_true_iff]
    simp only [hitoriRowDupCNF, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h r c₁ c₂ hne h₁ h₂ heq
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h [((r, c₁), true), ((r, c₂), true)] ⟨r, c₁, c₂, by simp [hlt, heq]⟩
        simp [σ, Clause.eval, Literal.eval, h₁, h₂] at hc
      · have hc := h [((r, c₂), true), ((r, c₁), true)] ⟨r, c₂, c₁, by simp [hgt, heq.symm]⟩
        simp [σ, Clause.eval, Literal.eval, h₁, h₂] at hc
    · rintro h _ ⟨r, c₁, c₂, hif⟩
      by_cases hcond : c₁.val < c₂.val ∧ P.grid (r, c₁) = P.grid (r, c₂)
      · have hcond' : (decide (c₁.val < c₂.val) && (P.grid (r, c₁) == P.grid (r, c₂))) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcond', ↓reduceIte, Option.some.injEq] at hif
        subst hif
        rw [Clause.eval_eq_true_iff]
        cases hc₁ : sol (r, c₁) with
        | black => exact ⟨((r, c₁), true), by simp, by simp [σ, hc₁]⟩
        | white =>
          cases hc₂ : sol (r, c₂) with
          | black => exact ⟨((r, c₂), true), by simp, by simp [σ, hc₂]⟩
          | white =>
            exact False.elim (h r c₁ c₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hcond.1)) hc₁ hc₂ hcond.2)
      · have hcond' : ¬((decide (c₁.val < c₂.val) &&
            (P.grid (r, c₁) == P.grid (r, c₂))) = true) := by
          simpa using hcond
        simp only [hcond'] at hif
        cases hif
  have hcol : (hitoriColDupCNF P).eval σ = true ↔ HitoriNoColDup P sol := by
    rw [hitoriNoColDup_iff, CNF.eval_eq_true_iff]
    simp only [hitoriColDupCNF, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h c r₁ r₂ hne h₁ h₂ heq
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hc := h [((r₁, c), true), ((r₂, c), true)] ⟨c, r₁, r₂, by simp [hlt, heq]⟩
        simp [σ, Clause.eval, Literal.eval, h₁, h₂] at hc
      · have hc := h [((r₂, c), true), ((r₁, c), true)] ⟨c, r₂, r₁, by simp [hgt, heq.symm]⟩
        simp [σ, Clause.eval, Literal.eval, h₁, h₂] at hc
    · rintro h _ ⟨c, r₁, r₂, hif⟩
      by_cases hcond : r₁.val < r₂.val ∧ P.grid (r₁, c) = P.grid (r₂, c)
      · have hcond' : (decide (r₁.val < r₂.val) && (P.grid (r₁, c) == P.grid (r₂, c))) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcond', ↓reduceIte, Option.some.injEq] at hif
        subst hif
        rw [Clause.eval_eq_true_iff]
        cases hr₁ : sol (r₁, c) with
        | black => exact ⟨((r₁, c), true), by simp, by simp [σ, hr₁]⟩
        | white =>
          cases hr₂ : sol (r₂, c) with
          | black => exact ⟨((r₂, c), true), by simp, by simp [σ, hr₂]⟩
          | white =>
            exact False.elim (h c r₁ r₂ (Fin.ne_of_val_ne (Nat.ne_of_lt hcond.1)) hr₁ hr₂ hcond.2)
      · have hcond' : ¬((decide (r₁.val < r₂.val) &&
            (P.grid (r₁, c) == P.grid (r₂, c))) = true) := by
          simpa using hcond
        simp only [hcond'] at hif
        cases hif
  have hadj : (hitoriAdjBlackCNF n).eval σ = true ↔ HitoriNoAdjBlack sol := by
    rw [hitoriNoAdjBlack_iff, CNF.eval_eq_true_iff]
    simp only [hitoriAdjBlackCNF, List.mem_flatMap, List.mem_map, mem_allCells, true_and,
      mem_gridNeighbors_iff]
    constructor
    · intro h u v huv ⟨hu, hv⟩
      have hc := h [(u, false), (v, false)] ⟨u, v, huv, rfl⟩
      simp [σ, Clause.eval, Literal.eval, hu, hv] at hc
    · rintro h _ ⟨u, v, huv, rfl⟩
      rw [Clause.eval_eq_true_iff]
      cases hu : sol u with
      | white => exact ⟨(u, false), by simp, by simp [σ, hu]⟩
      | black =>
        cases hv : sol v with
        | white => exact ⟨(v, false), by simp, by simp [σ, hv]⟩
        | black => exact False.elim (h u v huv ⟨hu, hv⟩)
  change ((hitoriRowDupCNF P ++ hitoriColDupCNF P ++ hitoriAdjBlackCNF n).eval σ = true) ↔ _
  simp only [CNF.eval_append, Bool.and_eq_true]
  rw [hrow, hcol, hadj, isHitoriPreSolution_iff, hitoriNoDup_iff]

/-- Boolean-assignment form of `hitoriBaseCNF_eval_iff`. -/
theorem hitoriBaseCNF_eval_bool_iff {n : ℕ} (P : HitoriPuzzle n) (σ : Fin n × Fin n → Bool) :
    (hitoriBaseCNF P).eval σ = true ↔
      IsHitoriPreSolution P (fun p ↦ HitoriColor.ofBool (σ p)) := by
  have hfun : σ = (fun p ↦ (HitoriColor.ofBool (σ p)).toBool) := by
    funext p; simp
  conv_lhs => rw [hfun]
  exact hitoriBaseCNF_eval_iff P (fun p ↦ HitoriColor.ofBool (σ p))

private theorem length_gridNeighbors_le (n : ℕ) (u : Fin n × Fin n) :
    (gridNeighbors n u).length ≤ 4 :=
  gridNeighbors_length_le n u

private theorem length_filterMap_le {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> omega

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hf a List.mem_cons_self
    have hl := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    omega

/-- Polynomial clause-count bound for `hitoriBaseCNF`: at most `2 * n ^ 3 + 4 * n ^ 2` binary
clauses. -/
theorem hitoriBaseCNF_length_le {n : ℕ} (P : HitoriPuzzle n) :
    (hitoriBaseCNF P).length ≤ 2 * n ^ 3 + 4 * n ^ 2 := by
  have hrow : (hitoriRowDupCNF P).length ≤ n ^ 3 := by
    unfold hitoriRowDupCNF
    have h1 := length_flatMap_le (List.finRange n)
      (fun r ↦ (List.finRange n).flatMap fun c₁ ↦ (List.finRange n).filterMap fun c₂ ↦
        if c₁.val < c₂.val && P.grid (r, c₁) == P.grid (r, c₂) then
          some [((r, c₁), true), ((r, c₂), true)]
        else none) (n * n) fun r _ ↦ by
      have h2 := length_flatMap_le (List.finRange n)
        (fun c₁ ↦ (List.finRange n).filterMap fun c₂ ↦
          if c₁.val < c₂.val && P.grid (r, c₁) == P.grid (r, c₂) then
            some [((r, c₁), true), ((r, c₂), true)]
          else none) n fun c₁ _ ↦ by
        exact (length_filterMap_le _ _).trans (by simp)
      simpa [List.length_finRange] using h2
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * n) := h1
      _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
  have hcol : (hitoriColDupCNF P).length ≤ n ^ 3 := by
    unfold hitoriColDupCNF
    have h1 := length_flatMap_le (List.finRange n)
      (fun c ↦ (List.finRange n).flatMap fun r₁ ↦ (List.finRange n).filterMap fun r₂ ↦
        if r₁.val < r₂.val && P.grid (r₁, c) == P.grid (r₂, c) then
          some [((r₁, c), true), ((r₂, c), true)]
        else none) (n * n) fun c _ ↦ by
      have h2 := length_flatMap_le (List.finRange n)
        (fun r₁ ↦ (List.finRange n).filterMap fun r₂ ↦
          if r₁.val < r₂.val && P.grid (r₁, c) == P.grid (r₂, c) then
            some [((r₁, c), true), ((r₂, c), true)]
          else none) n fun r₁ _ ↦ by
        exact (length_filterMap_le _ _).trans (by simp)
      simpa [List.length_finRange] using h2
    simp only [List.length_finRange] at h1
    calc
      _ ≤ n * (n * n) := h1
      _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
  have hadj : (hitoriAdjBlackCNF n).length ≤ 4 * n ^ 2 := by
    unfold hitoriAdjBlackCNF
    have h1 := length_flatMap_le (allCells n)
      (fun u ↦ (gridNeighbors n u).map fun v ↦ [(u, false), (v, false)]) 4
      fun u _ ↦ by simpa [List.length_map] using length_gridNeighbors_le n u
    rw [allCells_length] at h1
    calc
      _ ≤ n * n * 4 := h1
      _ = 4 * n ^ 2 := by rw [pow_two, Nat.mul_comm]
  simp only [hitoriBaseCNF, List.length_append]
  omega

/-! ### Blocking Clauses for Iterative Connectivity Refinement (`main.tex:203, 478`) -/

/-- Full-assignment blocking clause excluding the exact candidate model `σ`
(`main.tex:203, 478`). -/
@[expose] def blockingClause {n : ℕ} (σ : Fin n × Fin n → Bool) : Clause (Fin n × Fin n) :=
  (allCells n).map fun p ↦ (p, !σ p)

/-- `blockingClause σ` evaluates to `true` under `τ` if and only if `τ ≠ σ`. -/
theorem eval_blockingClause_iff {n : ℕ} (σ τ : Fin n × Fin n → Bool) :
    (blockingClause σ).eval τ = true ↔ τ ≠ σ := by
  rw [blockingClause, Clause.eval_eq_true_iff]
  simp only [List.mem_map, mem_allCells, true_and]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hp⟩ heq
    subst heq
    cases h : τ p <;> simp [h] at hp
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    funext p
    have hp := hall (p, !σ p) ⟨p, rfl⟩
    cases h1 : τ p <;> cases h2 : σ p <;> simp_all

/-- Black boundary of the white connected component of `u` under assignment `σ`. -/
@[expose] def cutBoundary (n : ℕ) (σ : Fin n × Fin n → Bool) (u : Fin n × Fin n) :
    List (Fin n × Fin n) :=
  let reach := reachableList n (fun p ↦ !σ p) u
  (allCells n).filter fun b ↦ σ b && (gridNeighbors n b).any fun w ↦ reach.contains w

/-- Stronger component-cut blocking clause: if `u` and `v` are white in `σ` (`σ u = false`,
`σ v = false`) and lie in different white connected components, then any connected Hitori
solution must either blacken `u`, blacken `v`, or whiten some black boundary cell separating `u`'s
component from `v`. -/
@[expose] def cutBlockingClause (n : ℕ) (σ : Fin n × Fin n → Bool) (u v : Fin n × Fin n) :
    Clause (Fin n × Fin n) :=
  (u, true) :: (v, true) :: (cutBoundary n σ u).map fun b ↦ (b, false)

/-- The disconnected candidate `σ` falsifies `cutBlockingClause n σ u v`. -/
theorem eval_cutBlockingClause_self_false {n : ℕ} {σ : Fin n × Fin n → Bool}
    {u v : Fin n × Fin n} (hu : σ u = false) (hv : σ v = false) :
    (cutBlockingClause n σ u v).eval σ = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  rw [cutBlockingClause, Clause.eval_eq_true_iff] at htrue
  simp only [List.mem_cons, List.mem_map, cutBoundary, List.mem_filter, mem_allCells, true_and,
    Bool.and_eq_true] at htrue
  rcases htrue with ⟨_, rfl | rfl | ⟨b, ⟨hb, _⟩, rfl⟩, hsat⟩
  · simp [hu] at hsat
  · simp [hv] at hsat
  · simp [hb] at hsat

private theorem walk_exists_boundary_step {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : V} (w : G.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y : V, G.Adj x y ∧ P x ∧ ¬ P y := by
  induction w with
  | nil => exact False.elim (hb ha)
  | @cons u v z huv w' ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, huv, ha, hv⟩

/-- Every connected Hitori coloring satisfies `cutBlockingClause n σ u v` whenever `u` is white
in `σ` and `v` is not reachable from `u` through `σ`-white cells. -/
theorem eval_cutBlockingClause_of_whiteConnected {n : ℕ} {σ : Fin n × Fin n → Bool}
    {u v : Fin n × Fin n} (hu : σ u = false)
    (hsep : v ∉ reachableList n (fun p ↦ !σ p) u)
    {sol : Fin n × Fin n → HitoriColor} (hconn : HitoriWhiteConnected sol) :
    (cutBlockingClause n σ u v).eval (fun p ↦ (sol p).toBool) = true := by
  rw [cutBlockingClause, Clause.eval_eq_true_iff]
  cases hsu : sol u with
  | black =>
    exact ⟨(u, true), List.mem_cons_self, by simp [hsu]⟩
  | white =>
    cases hsv : sol v with
    | black =>
      exact ⟨(v, true), List.mem_cons_of_mem _ List.mem_cons_self, by simp [hsv]⟩
    | white =>
      have hreach : ((gridGraph n).induce {x | sol x = .white}).Reachable
          ⟨u, hsu⟩ ⟨v, hsv⟩ := (hitoriWhiteConnected_iff.mp hconn).preconnected ⟨u, hsu⟩ ⟨v, hsv⟩
      rcases hreach with ⟨w⟩
      have hu_mem : u ∈ reachableList n (fun p ↦ !σ p) u :=
        (mem_reachableList_iff (by simp [hu])).mpr ⟨by simp [hu], Reachable.refl _⟩
      obtain ⟨x, y, hxy, hx_mem, hy_nmem⟩ :=
        walk_exists_boundary_step
          (P := fun z : {p : Fin n × Fin n // sol p = .white} ↦
            z.1 ∈ reachableList n (fun p ↦ !σ p) u) w hu_mem hsep
      have hσy : σ y.1 = true := by
        cases hby : σ y.1 with
        | true => rfl
        | false =>
          exfalso
          apply hy_nmem
          obtain ⟨hx_w, hrx⟩ := (mem_reachableList_iff (by simp [hu])).mp hx_mem
          have hy_w : (!σ y.1) = true := by simp [hby]
          exact (mem_reachableList_iff (by simp [hu])).mpr
            ⟨hy_w, hrx.trans (Adj.reachable hxy)⟩
      have hb_mem : y.1 ∈ cutBoundary n σ u := by
        simp only [cutBoundary, List.mem_filter, mem_allCells, true_and, Bool.and_eq_true,
          List.any_eq_true, mem_gridNeighbors_iff, List.contains_iff_mem]
        exact ⟨hσy, x.1, hxy.symm, hx_mem⟩
      refine ⟨(y.1, false), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), ?_⟩
      · exact List.mem_map.mpr ⟨y.1, hb_mem, rfl⟩
      · simp [y.2]

/-! ### Executable Iterative SAT-Modulo-Connectivity Solver (`main.tex:202-203, 474-489`) -/

/-- Outcome of the iterative SAT-modulo-connectivity Hitori solver, tracking total SAT backend
calls (`main.tex:480-489`). -/
inductive HitoriSatOutcome (n : ℕ) : Type
  | solved (sol : Fin n × Fin n → HitoriColor) (satCalls : ℕ) : HitoriSatOutcome n
  | unsat (satCalls : ℕ) : HitoriSatOutcome n

/-- Number of SAT solver calls made during Hitori refinement (`main.tex:480-489`). -/
@[expose] def HitoriSatOutcome.satCalls {n : ℕ} : HitoriSatOutcome n → ℕ
  | .solved _ k => k
  | .unsat k => k

/-- Iterative SAT-refinement loop: invokes `Cslib.Algorithms.Lean.DPLL.solve`, checks white-cell
connectivity outside the SAT solver, and appends `blockingClause` on disconnected models
(`main.tex:202-203, 474-478`). -/
@[expose] def hitoriSatLoop {n : ℕ} (P : HitoriPuzzle n) :
    ℕ → List (Fin n × Fin n → Bool) → ℕ → HitoriSatOutcome n
  | fuel, blocked, calls =>
    let φ : CNF ℕ := (hitoriBaseCNF P ++ blocked.map blockingClause).relabel (cellIndex n)
    match DPLL.solve φ with
    | .unsat _ => .unsat (calls + 1)
    | .sat τ =>
      let σ : Fin n × Fin n → Bool := fun p ↦ τ (cellIndex n p)
      let sol : Fin n × Fin n → HitoriColor := fun p ↦ HitoriColor.ofBool (σ p)
      if isHitoriWhiteConnectedBool sol then
        .solved sol (calls + 1)
      else
        match fuel with
        | 0 => .unsat (calls + 1)
        | fuel' + 1 => hitoriSatLoop P fuel' (σ :: blocked) (calls + 1)

/-- Verified executable SAT-based Hitori solver with iterative blocking-clause connectivity
refinement (`main.tex:200-203, 474-489`). -/
@[expose] def hitoriSatSolve {n : ℕ} (P : HitoriPuzzle n) : HitoriSatOutcome n :=
  hitoriSatLoop P (2 ^ (n * n)) [] 0

/-- The finite set of disconnected Hitori pre-solutions (models of `hitoriBaseCNF P` that fail
white-cell connectivity; `main.tex:488-489`). -/
@[expose] def hitoriDisconnectedPreSolutions {n : ℕ} (P : HitoriPuzzle n) :
    Finset (Fin n × Fin n → Bool) :=
  Finset.univ.filter fun σ ↦
    IsHitoriPreSolution P (fun p ↦ HitoriColor.ofBool (σ p)) ∧
      ¬ HitoriWhiteConnected (fun p ↦ HitoriColor.ofBool (σ p))

/-- Membership characterization of `hitoriDisconnectedPreSolutions`. -/
theorem mem_hitoriDisconnectedPreSolutions_iff {n : ℕ} {P : HitoriPuzzle n}
    {σ : Fin n × Fin n → Bool} :
    σ ∈ hitoriDisconnectedPreSolutions P ↔
      IsHitoriPreSolution P (fun p ↦ HitoriColor.ofBool (σ p)) ∧
        ¬ HitoriWhiteConnected (fun p ↦ HitoriColor.ofBool (σ p)) := by
  simp [hitoriDisconnectedPreSolutions]

private theorem hitoriSatLoop_spec {n : ℕ} (P : HitoriPuzzle n) (fuel : ℕ)
    (blocked : List (Fin n × Fin n → Bool)) (calls : ℕ)
    (hnodup : blocked.Nodup)
    (hsub : ∀ σ ∈ blocked, σ ∈ hitoriDisconnectedPreSolutions P)
    (hfuel : (hitoriDisconnectedPreSolutions P).card ≤ blocked.length + fuel)
    (hcalls : calls = blocked.length) :
    match hitoriSatLoop P fuel blocked calls with
    | .solved sol k =>
      IsHitoriSolution P sol ∧ 1 ≤ k ∧ k ≤ (hitoriDisconnectedPreSolutions P).card + 1
    | .unsat k =>
      (¬ ∃ sol, IsHitoriSolution P sol) ∧ 1 ≤ k ∧
        k ≤ (hitoriDisconnectedPreSolutions P).card + 1 := by
  induction fuel generalizing blocked calls with
  | zero =>
    unfold hitoriSatLoop
    have hcard_le : (hitoriDisconnectedPreSolutions P).card ≤ blocked.length := by omega
    have hfin_sub : blocked.toFinset ⊆ hitoriDisconnectedPreSolutions P := by
      intro x hx
      exact hsub x (List.mem_toFinset.mp hx)
    have hcard_eq : (hitoriDisconnectedPreSolutions P).card ≤ blocked.toFinset.card := by
      rwa [List.toFinset_card_of_nodup hnodup]
    have hall_blocked : blocked.toFinset = hitoriDisconnectedPreSolutions P :=
      Finset.eq_of_subset_of_card_le hfin_sub hcard_eq
    have hbl_le : blocked.length ≤ (hitoriDisconnectedPreSolutions P).card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_card hfin_sub
    let φ : CNF ℕ := (hitoriBaseCNF P ++ blocked.map blockingClause).relabel (cellIndex n)
    change match (match DPLL.solve φ with
      | .unsat _ => HitoriSatOutcome.unsat (calls + 1)
      | .sat τ =>
        let σ : Fin n × Fin n → Bool := fun p ↦ τ (cellIndex n p)
        let sol : Fin n × Fin n → HitoriColor := fun p ↦ HitoriColor.ofBool (σ p)
        if isHitoriWhiteConnectedBool sol then HitoriSatOutcome.solved sol (calls + 1)
        else HitoriSatOutcome.unsat (calls + 1)) with
      | .solved sol k =>
        IsHitoriSolution P sol ∧ 1 ≤ k ∧ k ≤ (hitoriDisconnectedPreSolutions P).card + 1
      | .unsat k =>
        (¬ ∃ sol, IsHitoriSolution P sol) ∧ 1 ≤ k ∧
          k ≤ (hitoriDisconnectedPreSolutions P).card + 1
    cases hsolve : DPLL.solve φ with
    | unsat cert =>
      dsimp only
      refine ⟨?_, by omega, by omega⟩
      rintro ⟨sol, hsol⟩
      have hunsat : ¬ φ.Satisfiable := by
        intro hsat
        have htrue := (DPLL.isSat_solve_iff φ).mpr hsat
        simp [hsolve, DPLL.Result.isSat] at htrue
      apply hunsat
      rw [CNF.satisfiable_relabel (cellIndex_injective n)]
      refine ⟨fun p ↦ (sol p).toBool, ?_⟩
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨(hitoriBaseCNF_eval_iff P sol).mpr (isHitoriSolution_iff.mp hsol).1, ?_⟩
      rw [CNF.eval_map_eq_true_iff]
      intro σ hσ
      rw [eval_blockingClause_iff]
      intro heq
      have hdisc := hsub σ hσ
      simp only [hitoriDisconnectedPreSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and] at hdisc
      have hfun : (fun p ↦ HitoriColor.ofBool (σ p)) = sol := by
        funext p
        rw [← congrFun heq p]
        exact HitoriColor.ofBool_toBool (sol p)
      exact hdisc.2 (hfun ▸ (isHitoriSolution_iff.mp hsol).2)
    | sat τ =>
      dsimp only
      have heval : φ.eval τ = true := DPLL.solve_sat hsolve
      rw [CNF.eval_relabel, CNF.eval_append, Bool.and_eq_true] at heval
      let σ : Fin n × Fin n → Bool := fun p ↦ τ (cellIndex n p)
      let sol : Fin n × Fin n → HitoriColor := fun p ↦ HitoriColor.ofBool (σ p)
      have hpre : IsHitoriPreSolution P sol := (hitoriBaseCNF_eval_bool_iff P σ).mp heval.1
      have hnotmem : σ ∉ blocked := by
        intro hmem
        have hb := (CNF.eval_map_eq_true_iff σ blocked blockingClause).mp heval.2 σ hmem
        exact (eval_blockingClause_iff σ σ).mp hb rfl
      by_cases hconn : isHitoriWhiteConnectedBool sol = true
      · change match (if isHitoriWhiteConnectedBool sol = true then
            HitoriSatOutcome.solved sol (calls + 1)
          else HitoriSatOutcome.unsat (calls + 1)) with
          | .solved sol k =>
            IsHitoriSolution P sol ∧ 1 ≤ k ∧ k ≤ (hitoriDisconnectedPreSolutions P).card + 1
          | .unsat k =>
            (¬ ∃ sol, IsHitoriSolution P sol) ∧ 1 ≤ k ∧
              k ≤ (hitoriDisconnectedPreSolutions P).card + 1
        simp only [hconn, ↓reduceIte]
        refine ⟨isHitoriSolution_iff.mpr
            ⟨hpre, (isHitoriWhiteConnectedBool_eq_true_iff sol).mp hconn⟩,
          by omega, by omega⟩
      · exfalso
        have hdisc : σ ∈ hitoriDisconnectedPreSolutions P := by
          simp only [hitoriDisconnectedPreSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpre, fun hc ↦ hconn ((isHitoriWhiteConnectedBool_eq_true_iff sol).mpr hc)⟩
        rw [← hall_blocked, List.mem_toFinset] at hdisc
        exact hnotmem hdisc
  | succ fuel' ih =>
    unfold hitoriSatLoop
    have hfin_sub : blocked.toFinset ⊆ hitoriDisconnectedPreSolutions P := by
      intro x hx
      exact hsub x (List.mem_toFinset.mp hx)
    have hbl_le : blocked.length ≤ (hitoriDisconnectedPreSolutions P).card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_card hfin_sub
    let φ : CNF ℕ := (hitoriBaseCNF P ++ blocked.map blockingClause).relabel (cellIndex n)
    change match (match DPLL.solve φ with
      | .unsat _ => HitoriSatOutcome.unsat (calls + 1)
      | .sat τ =>
        let σ : Fin n × Fin n → Bool := fun p ↦ τ (cellIndex n p)
        let sol : Fin n × Fin n → HitoriColor := fun p ↦ HitoriColor.ofBool (σ p)
        if isHitoriWhiteConnectedBool sol then HitoriSatOutcome.solved sol (calls + 1)
        else hitoriSatLoop P fuel' (σ :: blocked) (calls + 1)) with
      | .solved sol k =>
        IsHitoriSolution P sol ∧ 1 ≤ k ∧ k ≤ (hitoriDisconnectedPreSolutions P).card + 1
      | .unsat k =>
        (¬ ∃ sol, IsHitoriSolution P sol) ∧ 1 ≤ k ∧
          k ≤ (hitoriDisconnectedPreSolutions P).card + 1
    cases hsolve : DPLL.solve φ with
    | unsat cert =>
      dsimp only
      refine ⟨?_, by omega, by omega⟩
      rintro ⟨sol, hsol⟩
      have hunsat : ¬ φ.Satisfiable := by
        intro hsat
        have htrue := (DPLL.isSat_solve_iff φ).mpr hsat
        simp [hsolve, DPLL.Result.isSat] at htrue
      apply hunsat
      rw [CNF.satisfiable_relabel (cellIndex_injective n)]
      refine ⟨fun p ↦ (sol p).toBool, ?_⟩
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨(hitoriBaseCNF_eval_iff P sol).mpr (isHitoriSolution_iff.mp hsol).1, ?_⟩
      rw [CNF.eval_map_eq_true_iff]
      intro σ hσ
      rw [eval_blockingClause_iff]
      intro heq
      have hdisc := hsub σ hσ
      simp only [hitoriDisconnectedPreSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and] at hdisc
      have hfun : (fun p ↦ HitoriColor.ofBool (σ p)) = sol := by
        funext p
        rw [← congrFun heq p]
        exact HitoriColor.ofBool_toBool (sol p)
      exact hdisc.2 (hfun ▸ (isHitoriSolution_iff.mp hsol).2)
    | sat τ =>
      dsimp only
      have heval : φ.eval τ = true := DPLL.solve_sat hsolve
      rw [CNF.eval_relabel, CNF.eval_append, Bool.and_eq_true] at heval
      let σ : Fin n × Fin n → Bool := fun p ↦ τ (cellIndex n p)
      let sol : Fin n × Fin n → HitoriColor := fun p ↦ HitoriColor.ofBool (σ p)
      have hpre : IsHitoriPreSolution P sol := (hitoriBaseCNF_eval_bool_iff P σ).mp heval.1
      have hnotmem : σ ∉ blocked := by
        intro hmem
        have hb := (CNF.eval_map_eq_true_iff σ blocked blockingClause).mp heval.2 σ hmem
        exact (eval_blockingClause_iff σ σ).mp hb rfl
      change match (if isHitoriWhiteConnectedBool sol = true then
          HitoriSatOutcome.solved sol (calls + 1)
        else hitoriSatLoop P fuel' (σ :: blocked) (calls + 1)) with
        | .solved sol k =>
          IsHitoriSolution P sol ∧ 1 ≤ k ∧ k ≤ (hitoriDisconnectedPreSolutions P).card + 1
        | .unsat k =>
          (¬ ∃ sol, IsHitoriSolution P sol) ∧ 1 ≤ k ∧
            k ≤ (hitoriDisconnectedPreSolutions P).card + 1
      by_cases hconn : isHitoriWhiteConnectedBool sol = true
      · simp only [hconn, ↓reduceIte]
        refine ⟨isHitoriSolution_iff.mpr
            ⟨hpre, (isHitoriWhiteConnectedBool_eq_true_iff sol).mp hconn⟩,
          by omega, by omega⟩
      · simp only [hconn]
        have hdisc : σ ∈ hitoriDisconnectedPreSolutions P := by
          simp only [hitoriDisconnectedPreSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpre, fun hc ↦ hconn ((isHitoriWhiteConnectedBool_eq_true_iff sol).mpr hc)⟩
        exact ih (σ :: blocked) (calls + 1) (List.nodup_cons.mpr ⟨hnotmem, hnodup⟩)
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hdisc
            · exact hsub x hx')
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)

private theorem card_hitoriDisconnectedPreSolutions_le {n : ℕ} (P : HitoriPuzzle n) :
    (hitoriDisconnectedPreSolutions P).card ≤ 2 ^ (n * n) := by
  calc
    (hitoriDisconnectedPreSolutions P).card ≤ (Finset.univ : Finset (Fin n × Fin n → Bool)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card (Fin n × Fin n → Bool) := Finset.card_univ
    _ = 2 ^ (n * n) := by simp

/-- **Soundness of the SAT-based Hitori solver (`main.tex:200-203`)**: any solution returned by
`hitoriSatSolve P` is a valid Hitori solution. -/
theorem hitoriSatSolve_sound {n : ℕ} (P : HitoriPuzzle n) {sol : Fin n × Fin n → HitoriColor}
    {k : ℕ} (h : hitoriSatSolve P = .solved sol k) : IsHitoriSolution P sol := by
  have hspec := hitoriSatLoop_spec P (2 ^ (n * n)) [] 0 List.nodup_nil (by simp)
    (by simpa using card_hitoriDisconnectedPreSolutions_le P) rfl
  rw [hitoriSatSolve] at h
  rw [h] at hspec
  exact hspec.1

/-- **Completeness of the SAT-based Hitori solver (`main.tex:200-203`)**: `hitoriSatSolve P`
returns `.solved` if and only if `P` has a valid Hitori solution. -/
theorem hitoriSatSolve_complete {n : ℕ} (P : HitoriPuzzle n) :
    (∃ sol k, hitoriSatSolve P = .solved sol k) ↔ ∃ sol, IsHitoriSolution P sol := by
  have hspec := hitoriSatLoop_spec P (2 ^ (n * n)) [] 0 List.nodup_nil (by simp)
    (by simpa using card_hitoriDisconnectedPreSolutions_le P) rfl
  rw [← hitoriSatSolve] at hspec
  cases h : hitoriSatSolve P with
  | solved sol k =>
    rw [h] at hspec
    exact ⟨fun _ ↦ ⟨sol, hspec.1⟩, fun _ ↦ ⟨sol, k, rfl⟩⟩
  | unsat k =>
    rw [h] at hspec
    constructor
    · rintro ⟨_, _, hcon⟩; cases hcon
    · exact fun hsol ↦ False.elim (hspec.1 hsol)

/-- **Unsatisfiability soundness**: `hitoriSatSolve P` returns `.unsat` if and only if `P` has no
valid Hitori solution. -/
theorem hitoriSatSolve_unsat_iff {n : ℕ} (P : HitoriPuzzle n) :
    (∃ k, hitoriSatSolve P = .unsat k) ↔ ¬ ∃ sol, IsHitoriSolution P sol := by
  rw [← hitoriSatSolve_complete P]
  cases hitoriSatSolve P with
  | solved sol k =>
    constructor
    · rintro ⟨_, h⟩; cases h
    · intro h; exact False.elim (h ⟨sol, k, rfl⟩)
  | unsat k =>
    constructor
    · rintro _ ⟨_, _, h⟩; cases h
    · exact fun _ ↦ ⟨k, rfl⟩

/-- **Refinement-call complexity bound (`main.tex:480-489`)**: the iterative SAT-based Hitori
solver terminates after at least `1` and at most `#{disconnected pre-solutions} + 1` SAT backend
invocations. -/
theorem hitoriSatSolve_calls_bounds {n : ℕ} (P : HitoriPuzzle n) :
    1 ≤ (hitoriSatSolve P).satCalls ∧
      (hitoriSatSolve P).satCalls ≤ (hitoriDisconnectedPreSolutions P).card + 1 := by
  have hspec := hitoriSatLoop_spec P (2 ^ (n * n)) [] 0 List.nodup_nil (by simp)
    (by simpa using card_hitoriDisconnectedPreSolutions_le P) rfl
  rw [← hitoriSatSolve] at hspec
  cases h : hitoriSatSolve P with
  | solved sol k =>
    rw [h] at hspec
    exact hspec.2
  | unsat k =>
    rw [h] at hspec
    exact hspec.2

end Papers.arxiv_2608_00768
