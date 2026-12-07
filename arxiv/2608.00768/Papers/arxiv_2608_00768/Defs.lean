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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-!
# Core Definitions for Hitori and Binairo Puzzles

This module formalizes the puzzle rules and grid-graph foundations in Section 2
(`sec:background`, `main.tex:101-124`) of Lukas Zandomeneghi, Rainhard Dieter Findling, and
Marc Kurz, *Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles*
(`arXiv:2608.00768`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2608.00768».gridGraph`: orthogonal `n × n` grid graph realized as the Mathlib
  box product `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`.
- `Papers.«arxiv-2608.00768».isSubgraphConnectedBool`: computable reachability-based
  connectivity test for Boolean-selected induced subgraphs of `gridGraph n`.
- `Papers.«arxiv-2608.00768».HitoriColor`, `Papers.«arxiv-2608.00768».HitoriPuzzle`,
  `Papers.«arxiv-2608.00768».IsHitoriPreSolution`, `Papers.«arxiv-2608.00768».IsHitoriSolution`,
  `Papers.«arxiv-2608.00768».IsValidHitoriPuzzle`: Hitori rules and unique-solvability
  (`main.tex:104-114`).
- `Papers.«arxiv-2608.00768».BinairoPuzzle`, `Papers.«arxiv-2608.00768».IsBinairoSolution`,
  `Papers.«arxiv-2608.00768».IsValidBinairoPuzzle`: Binairo (Takuzu) rules and unique-solvability
  (`main.tex:116-123`).

## Main results

- `Papers.«arxiv-2608.00768».gridGraph_connected`: the `n × n` grid graph is connected for `0 < n`.
- `Papers.«arxiv-2608.00768».isSubgraphConnectedBool_eq_true_iff`: exact equivalence between
  `isSubgraphConnectedBool` and `SimpleGraph.Connected` on the induced grid subgraph.
- `Papers.«arxiv-2608.00768».exists_white_of_noAdjBlack`: every non-adjacent-black coloring on
  `n ≥ 2` contains at least one white cell.
- `Papers.«arxiv-2608.00768».even_of_binairoRowBalanced`: every non-empty row-balanced Binairo
  assignment requires an even grid size `n`.
-/

public section

namespace Papers.arxiv_2608_00768

open SimpleGraph

/-! ### Orthogonal Grid Graph and Enumeration Helpers -/

/-- The `n × n` orthogonal grid graph, defined as the box product of two path graphs
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`. -/
@[expose] def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n

/-- Orthogonal adjacency on the `n × n` grid holds when cells share a row and have adjacent
columns, or share a column and have adjacent rows. -/
theorem gridGraph_adj_iff {n : ℕ} {u v : Fin n × Fin n} :
    (gridGraph n).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  simp only [gridGraph, boxProd_adj, pathGraph_adj]

/-- Computable decidability of orthogonal adjacency on `gridGraph n`. -/
instance instDecidableRelGridGraphAdj (n : ℕ) : DecidableRel (gridGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ gridGraph_adj_iff

/-- Row-major enumeration of all `n * n` cells of the `n × n` grid. -/
@[expose] def allCells (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r ↦ (List.finRange n).map fun c ↦ (r, c)

/-- Enumeration of all cells in row `r` from left to right. -/
@[expose] def rowCells (n : ℕ) (r : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).map fun c ↦ (r, c)

/-- Enumeration of all cells in column `c` from top to bottom. -/
@[expose] def colCells (n : ℕ) (c : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).map fun r ↦ (r, c)

/-- `rowCells n r` has length `n`. -/
@[simp] theorem rowCells_length (n : ℕ) (r : Fin n) : (rowCells n r).length = n := by
  simp [rowCells]

/-- `colCells n c` has length `n`. -/
@[simp] theorem colCells_length (n : ℕ) (c : Fin n) : (colCells n c).length = n := by
  simp [colCells]

/-- Membership in `rowCells n r` holds iff the cell lies in row `r`. -/
theorem mem_rowCells_iff {n : ℕ} {r : Fin n} {u : Fin n × Fin n} :
    u ∈ rowCells n r ↔ u.1 = r := by
  rcases u with ⟨ru, cu⟩
  simp only [rowCells, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _⟩ ↦ h1.symm, fun h ↦ ⟨cu, h.symm, rfl⟩⟩

/-- Membership in `colCells n c` holds iff the cell lies in column `c`. -/
theorem mem_colCells_iff {n : ℕ} {c : Fin n} {u : Fin n × Fin n} :
    u ∈ colCells n c ↔ u.2 = c := by
  rcases u with ⟨ru, cu⟩
  simp only [colCells, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, h2⟩ ↦ h2.symm, fun h ↦ ⟨ru, rfl, h.symm⟩⟩

/-- Mapping over `rowCells n r` maps over columns `c : Fin n` at fixed row `r`. -/
theorem map_rowCells {α : Type*} {n : ℕ} (r : Fin n) (f : Fin n × Fin n → α) :
    (rowCells n r).map f = (List.finRange n).map fun c ↦ f (r, c) := by
  simp [rowCells, Function.comp_def]

/-- Mapping over `colCells n c` maps over rows `r : Fin n` at fixed column `c`. -/
theorem map_colCells {α : Type*} {n : ℕ} (c : Fin n) (f : Fin n × Fin n → α) :
    (colCells n c).map f = (List.finRange n).map fun r ↦ f (r, c) := by
  simp [colCells, Function.comp_def]

/-- Linear row-major index of cell `(r, c)` in `0, …, n * n - 1`. -/
@[expose] def cellIndex (n : ℕ) (p : Fin n × Fin n) : ℕ :=
  p.1.val * n + p.2.val

/-- Every cell of `Fin n × Fin n` appears in `allCells n`. -/
@[simp] theorem mem_allCells {n : ℕ} (p : Fin n × Fin n) : p ∈ allCells n := by
  rcases p with ⟨r, c⟩
  simp only [allCells, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨r, c, rfl⟩

/-- `allCells n` has no duplicate cells. -/
theorem allCells_nodup (n : ℕ) : (allCells n).Nodup := by
  rw [allCells, List.nodup_flatMap]
  refine ⟨fun r _ ↦ (List.nodup_finRange n).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  exact (List.nodup_finRange n).imp fun {r₁ r₂} hne p hp₁ hp₂ ↦ by
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- `allCells n` contains `n * n` cells. -/
@[simp] theorem allCells_length (n : ℕ) : (allCells n).length = n * n := by
  simp only [allCells, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- The linear row-major index of a cell in an `n × n` grid is strictly less than `n * n`. -/
theorem cellIndex_lt {n : ℕ} (p : Fin n × Fin n) : cellIndex n p < n * n := by
  rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  simp only [cellIndex]
  have h1 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The linear row-major index map `cellIndex n` is injective on `Fin n × Fin n`. -/
theorem cellIndex_injective (n : ℕ) : Function.Injective (cellIndex n) := by
  intro ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ h
  simp only [cellIndex] at h
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (r₁ + 1) * n ≤ r₂ * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · have hle : (r₂ + 1) * n ≤ r₁ * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
  subst hr
  have hc : c₁ = c₂ := by omega
  subst hc
  rfl

/-- Indexing `allCells n` at `cellIndex n p` recovers `p`. -/
theorem getElem_allCells_cellIndex {n : ℕ} (p : Fin n × Fin n)
    (h : cellIndex n p < (allCells n).length) :
    (allCells n)[cellIndex n p]'h = p := by
  rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  have hlen : ∀ (L : List (Fin n)),
      (L.flatMap fun r' ↦ (List.finRange n).map fun c' ↦ (r', c')).length = L.length * n := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hget : ∀ (L : List (Fin n)) (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < n)
      (hlt : i * n + j < (L.flatMap fun r' ↦ (List.finRange n).map fun c' ↦ (r', c')).length),
      (L.flatMap fun r' ↦ (List.finRange n).map fun c' ↦ (r', c'))[i * n + j]'hlt =
        (L[i]'hi, ⟨j, hj⟩) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi j hj hlt
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [hj])]
        simp
      | succ i' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hidx : (i' + 1) * n + j = n + (i' * n + j) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hge : ((List.finRange n).map fun c' ↦ (x, c')).length ≤ (i' + 1) * n + j := by
          simp only [List.length_map, List.length_finRange]
          omega
        rw [List.getElem_append_right hge]
        have hsub : (i' + 1) * n + j -
            ((List.finRange n).map fun c' ↦ (x, c')).length = i' * n + j := by
          simp only [List.length_map, List.length_finRange]
          omega
        have hlt' : i' * n + j <
            (xs.flatMap fun r' ↦ (List.finRange n).map fun c' ↦ (r', c')).length := by
          rw [hlen]
          have hi' : i' < xs.length := by simpa using hi
          have h1 : (i' + 1) * n ≤ xs.length * n := Nat.mul_le_mul_right n hi'
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hih := ih i' (by simpa using hi) j hj hlt'
        convert hih using 2
  have hres := hget (List.finRange n) r (by simp [hr]) c hc h
  simp only [List.getElem_finRange, Fin.cast_mk] at hres
  exact hres

/-- Reading `xs.getD (cellIndex n p) d` on `(allCells n).map f` recovers `f p`. -/
theorem getD_map_allCells_cellIndex {α : Type*} {n : ℕ} (f : Fin n × Fin n → α)
    (p : Fin n × Fin n) (d : α) :
    ((allCells n).map f).getD (cellIndex n p) d = f p := by
  have hlt : cellIndex n p < ((allCells n).map f).length := by
    rw [List.length_map, allCells_length]
    exact cellIndex_lt p
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map]
  exact congrArg f (getElem_allCells_cellIndex p (by rw [allCells_length]; exact cellIndex_lt p))

/-- Computable list of up to four orthogonal neighbors of `u` in `gridGraph n`. -/
@[expose] def gridNeighbors (n : ℕ) (u : Fin n × Fin n) : List (Fin n × Fin n) :=
  (if h : 0 < u.1.val then [(⟨u.1.val - 1, by omega⟩, u.2)] else []) ++
  (if h : u.1.val + 1 < n then [(⟨u.1.val + 1, h⟩, u.2)] else []) ++
  (if h : 0 < u.2.val then [(u.1, ⟨u.2.val - 1, by omega⟩)] else []) ++
  (if h : u.2.val + 1 < n then [(u.1, ⟨u.2.val + 1, h⟩)] else [])

/-- Every cell of `gridGraph n` has at most `4` orthogonal neighbors. -/
theorem gridNeighbors_length_le (n : ℕ) (u : Fin n × Fin n) :
    (gridNeighbors n u).length ≤ 4 := by
  unfold gridNeighbors
  simp only [List.length_append]
  split_ifs <;> simp

/-- Membership in `gridNeighbors n u` coincides with orthogonal adjacency in `gridGraph n`. -/
theorem mem_gridNeighbors_iff {n : ℕ} {u v : Fin n × Fin n} :
    v ∈ gridNeighbors n u ↔ (gridGraph n).Adj u v := by
  rcases u with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases v with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  rw [gridNeighbors, gridGraph_adj_iff]
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · split_ifs at h with hpos
      · simp only [List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at h
        left; exact ⟨Or.inr (by omega), Fin.ext h.2.symm⟩
      · simp at h
    · split_ifs at h with hlt
      · simp only [List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at h
        left; exact ⟨Or.inl (by omega), Fin.ext h.2.symm⟩
      · simp at h
    · split_ifs at h with hpos
      · simp only [List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at h
        right; exact ⟨Or.inr (by omega), Fin.ext h.1.symm⟩
      · simp at h
    · split_ifs at h with hlt
      · simp only [List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at h
        right; exact ⟨Or.inl (by omega), Fin.ext h.1.symm⟩
      · simp at h
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · left; left; right
      have hlt : r₁ + 1 < n := by omega
      simp only [hlt, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨h1.symm, (Fin.mk.inj h2).symm⟩
    · left; left; left
      have hpos : 0 < r₁ := by omega
      simp only [hpos, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨by omega, (Fin.mk.inj h2).symm⟩
    · right
      have hlt : c₁ + 1 < n := by omega
      simp only [hlt, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨(Fin.mk.inj h2).symm, h1.symm⟩
    · left; right
      have hpos : 0 < c₁ := by omega
      simp only [hpos, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
      exact ⟨(Fin.mk.inj h2).symm, by omega⟩

/-- The `n × n` grid graph is connected whenever `0 < n`. -/
theorem gridGraph_connected {n : ℕ} (hn : 0 < n) : (gridGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have h1 : (SimpleGraph.pathGraph n).Reachable u.1 v.1 :=
    SimpleGraph.preconnected_pathGraph n u.1 v.1
  have h2 : (SimpleGraph.pathGraph n).Reachable u.2 v.2 :=
    SimpleGraph.preconnected_pathGraph n u.2 v.2
  rcases h1 with ⟨w1⟩
  rcases h2 with ⟨w2⟩
  exact ⟨(w1.boxProdLeft (H := SimpleGraph.pathGraph n) u.2).append
    (w2.boxProdRight (G := SimpleGraph.pathGraph n) v.1)⟩

/-! ### Computable Reachability and Connectivity on Induced Grid Subgraphs -/

/-- One breadth-first expansion step over cells in `S` from `visited`. -/
@[expose] def expandStepList (n : ℕ) (S : Fin n × Fin n → Bool)
    (visited : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  (allCells n).filter fun v ↦
    visited.contains v || (S v && (gridNeighbors n v).any fun u ↦ visited.contains u)

/-- Membership characterization of `expandStepList`. -/
theorem mem_expandStepList_iff {n : ℕ} {S : Fin n × Fin n → Bool}
    {visited : List (Fin n × Fin n)} {v : Fin n × Fin n} :
    v ∈ expandStepList n S visited ↔
      v ∈ visited ∨ (S v = true ∧ ∃ u ∈ visited, (gridGraph n).Adj u v) := by
  simp only [expandStepList, List.mem_filter, mem_allCells, true_and, Bool.or_eq_true,
    List.contains_iff_mem, Bool.and_eq_true, List.any_eq_true, mem_gridNeighbors_iff]
  constructor
  · rintro (hv | ⟨hS, u, hadj, hu⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hS, u, hu, hadj.symm⟩
  · rintro (hv | ⟨hS, u, hu, hadj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hS, u, hadj.symm, hu⟩

/-- `expandStepList` always produces a duplicate-free list. -/
theorem expandStepList_nodup (n : ℕ) (S : Fin n × Fin n → Bool)
    (visited : List (Fin n × Fin n)) : (expandStepList n S visited).Nodup :=
  (allCells_nodup n).filter _

/-- `expandStepList` is monotonic in membership. -/
theorem subset_expandStepList (n : ℕ) (S : Fin n × Fin n → Bool)
    (visited : List (Fin n × Fin n)) : visited ⊆ expandStepList n S visited :=
  fun _ hv ↦ mem_expandStepList_iff.mpr (Or.inl hv)

/-- Iterated BFS reachability with early fixed-point termination. -/
@[expose] def reachAux (n : ℕ) (S : Fin n × Fin n → Bool) :
    ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0, vis => vis
  | fuel + 1, vis =>
    let next := expandStepList n S vis
    if next.length == vis.length then vis else reachAux n S fuel next

/-- All cells reachable from `src` in the induced subgraph of `gridGraph n` on `{x | S x = true}`.
-/
@[expose] def reachableList (n : ℕ) (S : Fin n × Fin n → Bool)
    (src : Fin n × Fin n) : List (Fin n × Fin n) :=
  reachAux n S (n * n) [src]

private theorem mem_reachAux_sound {n : ℕ} {S : Fin n × Fin n → Bool} {src : Fin n × Fin n}
    (hsrc : S src = true) (fuel : ℕ) (vis : List (Fin n × Fin n))
    (hvis : ∀ v ∈ vis, ∃ hv : S v = true,
      ((gridGraph n).induce {x | S x = true}).Reachable ⟨src, hsrc⟩ ⟨v, hv⟩) :
    ∀ v ∈ reachAux n S fuel vis, ∃ hv : S v = true,
      ((gridGraph n).induce {x | S x = true}).Reachable ⟨src, hsrc⟩ ⟨v, hv⟩ := by
  induction fuel generalizing vis with
  | zero => exact hvis
  | succ fuel ih =>
    simp only [reachAux]
    split_ifs
    · exact hvis
    · apply ih
      intro v hv
      rcases mem_expandStepList_iff.mp hv with hv' | ⟨hSv, u, hu, hadj⟩
      · exact hvis v hv'
      · rcases hvis u hu with ⟨hSu, hreach⟩
        exact ⟨hSv, hreach.trans (Adj.reachable hadj)⟩

private theorem mem_of_fixed_expandStepList {n : ℕ} {S : Fin n × Fin n → Bool}
    {vis : List (Fin n × Fin n)} (hnodup : vis.Nodup)
    (heq : (expandStepList n S vis).length = vis.length)
    {u v : Fin n × Fin n} (hu : u ∈ vis) (hSv : S v = true) (hadj : (gridGraph n).Adj u v) :
    v ∈ vis := by
  have hsub : vis.toFinset ⊆ (expandStepList n S vis).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (subset_expandStepList n S vis (List.mem_toFinset.mp hx))
  have hcard : (expandStepList n S vis).toFinset.card ≤ vis.toFinset.card := by
    rw [List.toFinset_card_of_nodup (expandStepList_nodup n S vis),
      List.toFinset_card_of_nodup hnodup, heq]
  have hfin : vis.toFinset = (expandStepList n S vis).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hv_next : v ∈ expandStepList n S vis :=
    mem_expandStepList_iff.mpr (Or.inr ⟨hSv, u, hu, hadj⟩)
  exact List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr hv_next)

private theorem mem_reachAux_of_walk {n : ℕ} {S : Fin n × Fin n → Bool}
    (fuel : ℕ) (vis : List (Fin n × Fin n)) (hnodup : vis.Nodup)
    {u v : {x : Fin n × Fin n // S x = true}}
    (w : ((gridGraph n).induce {x | S x = true}).Walk u v)
    (hu : u.1 ∈ vis) (hlen : w.length ≤ fuel) :
    v.1 ∈ reachAux n S fuel vis := by
  induction fuel generalizing vis u with
  | zero =>
    have h0 : w.length = 0 := Nat.eq_zero_of_le_zero hlen
    cases w with
    | nil => exact hu
    | cons _ _ => simp at h0
  | succ fuel ih =>
    simp only [reachAux]
    split_ifs with hstop
    · have heq : (expandStepList n S vis).length = vis.length := by simpa using hstop
      clear hstop ih hlen
      induction w with
      | nil => exact hu
      | @cons a b c hab w' ihw =>
        exact ihw (mem_of_fixed_expandStepList hnodup heq hu b.2 hab)
    · cases w with
      | nil =>
        have hstep : v.1 ∈ expandStepList n S vis := subset_expandStepList n S vis hu
        exact ih (expandStepList n S vis) (expandStepList_nodup n S vis) Walk.nil hstep
          (Nat.zero_le _)
      | cons hab w' =>
        rename_i b
        have hb : b.1 ∈ expandStepList n S vis :=
          mem_expandStepList_iff.mpr (Or.inr ⟨b.2, u.1, hu, hab⟩)
        have hlen' : w'.length ≤ fuel := by
          simp only [Walk.length_cons] at hlen
          omega
        exact ih (expandStepList n S vis) (expandStepList_nodup n S vis) w' hb hlen'

/-- A cell `v` lies in `reachableList n S src` (for `S src = true`) if and only if `S v = true`
and `v` is reachable from `src` in the induced grid subgraph on `{x | S x = true}`. -/
theorem mem_reachableList_iff {n : ℕ} {S : Fin n × Fin n → Bool} {src v : Fin n × Fin n}
    (hsrc : S src = true) :
    v ∈ reachableList n S src ↔
      ∃ hv : S v = true,
        ((gridGraph n).induce {x | S x = true}).Reachable ⟨src, hsrc⟩ ⟨v, hv⟩ := by
  constructor
  · intro hv
    exact mem_reachAux_sound hsrc (n * n) [src] (by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨hsrc, Reachable.refl _⟩) v hv
  · rintro ⟨hv, hreach⟩
    rcases hreach with ⟨w⟩
    let p := w.toPath
    have hcard : p.1.support.length ≤ n * n := by
      have h1 : p.1.support.length ≤ Fintype.card {x : Fin n × Fin n // S x = true} :=
        p.2.support_nodup.length_le_card
      have h2 : Fintype.card {x : Fin n × Fin n // S x = true} ≤ Fintype.card (Fin n × Fin n) :=
        Fintype.card_subtype_le _
      have h3 : Fintype.card (Fin n × Fin n) = n * n := by simp
      omega
    have hlen : p.1.length ≤ n * n := by
      have hs : p.1.support.length = p.1.length + 1 := Walk.length_support p.1
      omega
    exact mem_reachAux_of_walk (n * n) [src] (List.nodup_singleton src) p.1
      (List.mem_singleton.mpr rfl) hlen

/-- Computable connectivity check for the induced subgraph of `gridGraph n` on `{x | S x = true}`.
Returns `true` iff the selected set is nonempty and forms a single connected component. -/
@[expose] def isSubgraphConnectedBool (n : ℕ) (S : Fin n × Fin n → Bool) : Bool :=
  match (allCells n).find? S with
  | none => false
  | some src =>
    let reach := reachableList n S src
    (allCells n).all fun v ↦ !S v || reach.contains v

/-- Exact equivalence between the computable BFS test `isSubgraphConnectedBool` and
`SimpleGraph.Connected` on the induced subgraph of `gridGraph n`. -/
theorem isSubgraphConnectedBool_eq_true_iff {n : ℕ} (S : Fin n × Fin n → Bool) :
    isSubgraphConnectedBool n S = true ↔
      ((gridGraph n).induce {x | S x = true}).Connected := by
  unfold isSubgraphConnectedBool
  cases hfind : (allCells n).find? S with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro hconn
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    have hnone := List.find?_eq_none.mp hfind v (mem_allCells v)
    exact hnone hv
  | some src =>
    have hsrc : S src = true := List.find?_some hfind
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    constructor
    · intro hall
      have : Nonempty {x : Fin n × Fin n // S x = true} := ⟨⟨src, hsrc⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
      have hru : u ∈ reachableList n S src := by
        rcases hall u (mem_allCells u) with h | h
        · rw [hu] at h; cases h
        · exact h
      have hrv : v ∈ reachableList n S src := by
        rcases hall v (mem_allCells v) with h | h
        · rw [hv] at h; cases h
        · exact h
      obtain ⟨_, hu'⟩ := (mem_reachableList_iff hsrc).mp hru
      obtain ⟨_, hv'⟩ := (mem_reachableList_iff hsrc).mp hrv
      exact hu'.symm.trans hv'
    · intro hconn v _
      by_cases hSv : S v = true
      · right
        exact (mem_reachableList_iff hsrc).mpr ⟨hSv, hconn.preconnected ⟨src, hsrc⟩ ⟨v, hSv⟩⟩
      · left
        exact Bool.eq_false_iff.mpr hSv

/-! ### Hitori Definitions (`main.tex:104-114`) -/

/-- Cell coloring domain `{white, black}` for Hitori (`main.tex:154`). -/
inductive HitoriColor : Type
  | white : HitoriColor
  | black : HitoriColor
  deriving DecidableEq, Repr, Inhabited

/-- `Fintype` instance for `HitoriColor`. -/
instance instFintypeHitoriColor : Fintype HitoriColor where
  elems := {.white, .black}
  complete c := by cases c <;> simp

/-- Boolean encoding of `HitoriColor` (`false` = white, `true` = black; `main.tex:200`). -/
@[expose] def HitoriColor.toBool : HitoriColor → Bool
  | .white => false
  | .black => true

/-- Inverse decoding from `Bool` to `HitoriColor`. -/
@[expose] def HitoriColor.ofBool : Bool → HitoriColor
  | false => .white
  | true => .black

@[simp] theorem HitoriColor.toBool_white : HitoriColor.white.toBool = false := rfl

@[simp] theorem HitoriColor.toBool_black : HitoriColor.black.toBool = true := rfl

@[simp] theorem HitoriColor.ofBool_false : HitoriColor.ofBool false = .white := rfl

@[simp] theorem HitoriColor.ofBool_true : HitoriColor.ofBool true = .black := rfl

@[simp] theorem HitoriColor.ofBool_toBool (c : HitoriColor) :
    HitoriColor.ofBool c.toBool = c := by
  cases c <;> rfl

@[simp] theorem HitoriColor.toBool_ofBool (b : Bool) :
    (HitoriColor.ofBool b).toBool = b := by
  cases b <;> rfl

/-- Equivalence between `HitoriColor` and `Bool`. -/
@[expose, simps] def HitoriColor.equivBool : HitoriColor ≃ Bool where
  toFun := HitoriColor.toBool
  invFun := HitoriColor.ofBool
  left_inv := HitoriColor.ofBool_toBool
  right_inv := HitoriColor.toBool_ofBool

/-- A Hitori puzzle on an `n × n` grid assigning a natural number to every cell
(`main.tex:104`). -/
@[ext] structure HitoriPuzzle (n : ℕ) : Type where
  /-- Initial natural-number label in each cell `(r, c)`. -/
  grid : Fin n × Fin n → ℕ

/-- Hitori row-uniqueness constraint: no number appears twice among white cells in any row
(`main.tex:110`). -/
def HitoriNoRowDup {n : ℕ} (P : HitoriPuzzle n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  ∀ (r c₁ c₂ : Fin n), c₁ ≠ c₂ → sol (r, c₁) = .white → sol (r, c₂) = .white →
    P.grid (r, c₁) ≠ P.grid (r, c₂)

/-- Characterization of `HitoriNoRowDup`. -/
theorem hitoriNoRowDup_iff {n : ℕ} {P : HitoriPuzzle n}
    {sol : Fin n × Fin n → HitoriColor} :
    HitoriNoRowDup P sol ↔
      ∀ (r c₁ c₂ : Fin n), c₁ ≠ c₂ → sol (r, c₁) = .white → sol (r, c₂) = .white →
        P.grid (r, c₁) ≠ P.grid (r, c₂) :=
  Iff.rfl

/-- Hitori column-uniqueness constraint: no number appears twice among white cells in any column
(`main.tex:110`). -/
def HitoriNoColDup {n : ℕ} (P : HitoriPuzzle n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  ∀ (c r₁ r₂ : Fin n), r₁ ≠ r₂ → sol (r₁, c) = .white → sol (r₂, c) = .white →
    P.grid (r₁, c) ≠ P.grid (r₂, c)

/-- Characterization of `HitoriNoColDup`. -/
theorem hitoriNoColDup_iff {n : ℕ} {P : HitoriPuzzle n}
    {sol : Fin n × Fin n → HitoriColor} :
    HitoriNoColDup P sol ↔
      ∀ (c r₁ r₂ : Fin n), r₁ ≠ r₂ → sol (r₁, c) = .white → sol (r₂, c) = .white →
        P.grid (r₁, c) ≠ P.grid (r₂, c) :=
  Iff.rfl

/-- Combined row and column white-cell uniqueness constraint for Hitori (`main.tex:110`). -/
def HitoriNoDup {n : ℕ} (P : HitoriPuzzle n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  HitoriNoRowDup P sol ∧ HitoriNoColDup P sol

/-- Characterization of `HitoriNoDup`. -/
theorem hitoriNoDup_iff {n : ℕ} {P : HitoriPuzzle n}
    {sol : Fin n × Fin n → HitoriColor} :
    HitoriNoDup P sol ↔ HitoriNoRowDup P sol ∧ HitoriNoColDup P sol :=
  Iff.rfl

/-- Hitori non-adjacency constraint: no two black cells are orthogonally adjacent
(`main.tex:111`), expressed as an independent set in `gridGraph n`. -/
def HitoriNoAdjBlack {n : ℕ} (sol : Fin n × Fin n → HitoriColor) : Prop :=
  (gridGraph n).IsIndepSet {v | sol v = .black}

/-- Pointwise characterization of `HitoriNoAdjBlack`. -/
theorem hitoriNoAdjBlack_iff {n : ℕ} {sol : Fin n × Fin n → HitoriColor} :
    HitoriNoAdjBlack sol ↔
      ∀ u v : Fin n × Fin n, (gridGraph n).Adj u v → ¬(sol u = .black ∧ sol v = .black) := by
  constructor
  · intro h u v hadj ⟨hu, hv⟩
    exact h hu hv hadj.ne hadj
  · intro h u hu v hv _ hadj
    exact h u v hadj ⟨hu, hv⟩

/-- Hitori global connectivity constraint: all white cells form a single orthogonally connected
component in `gridGraph n` (`main.tex:112`). -/
def HitoriWhiteConnected {n : ℕ} (sol : Fin n × Fin n → HitoriColor) : Prop :=
  ((gridGraph n).induce {v | sol v = .white}).Connected

/-- Characterization of `HitoriWhiteConnected`. -/
theorem hitoriWhiteConnected_iff {n : ℕ} {sol : Fin n × Fin n → HitoriColor} :
    HitoriWhiteConnected sol ↔ ((gridGraph n).induce {v | sol v = .white}).Connected :=
  Iff.rfl

/-- A Hitori pre-solution satisfies the duplicate and non-adjacent-black rules (the two rules
encoded directly in the base SAT CNF of Section 4.1, `main.tex:201-202`). -/
def IsHitoriPreSolution {n : ℕ} (P : HitoriPuzzle n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  HitoriNoDup P sol ∧ HitoriNoAdjBlack sol

/-- Characterization of `IsHitoriPreSolution`. -/
theorem isHitoriPreSolution_iff {n : ℕ} {P : HitoriPuzzle n}
    {sol : Fin n × Fin n → HitoriColor} :
    IsHitoriPreSolution P sol ↔ HitoriNoDup P sol ∧ HitoriNoAdjBlack sol :=
  Iff.rfl

/-- A valid solution to a Hitori puzzle satisfies all three Hitori constraints
(`main.tex:110-113`). -/
def IsHitoriSolution {n : ℕ} (P : HitoriPuzzle n) (sol : Fin n × Fin n → HitoriColor) : Prop :=
  IsHitoriPreSolution P sol ∧ HitoriWhiteConnected sol

/-- Characterization of `IsHitoriSolution`. -/
theorem isHitoriSolution_iff {n : ℕ} {P : HitoriPuzzle n}
    {sol : Fin n × Fin n → HitoriColor} :
    IsHitoriSolution P sol ↔ IsHitoriPreSolution P sol ∧ HitoriWhiteConnected sol :=
  Iff.rfl

/-- A valid Hitori puzzle has exactly one valid solution (`main.tex:114`). -/
def IsValidHitoriPuzzle {n : ℕ} (P : HitoriPuzzle n) : Prop :=
  ∃! sol, IsHitoriSolution P sol

/-- Characterization of `IsValidHitoriPuzzle`. -/
theorem isValidHitoriPuzzle_iff {n : ℕ} {P : HitoriPuzzle n} :
    IsValidHitoriPuzzle P ↔ ∃! sol, IsHitoriSolution P sol :=
  Iff.rfl

/-- For `2 ≤ n`, any coloring with no two adjacent black cells must have at least one white cell.
-/
theorem exists_white_of_noAdjBlack {n : ℕ} (hn : 2 ≤ n) {sol : Fin n × Fin n → HitoriColor}
    (h : HitoriNoAdjBlack sol) : ∃ v : Fin n × Fin n, sol v = .white := by
  let u : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hadj : (gridGraph n).Adj u v := by
    rw [gridGraph_adj_iff]
    right
    exact ⟨Or.inl rfl, rfl⟩
  cases hu : sol u with
  | white => exact ⟨u, hu⟩
  | black =>
    cases hv : sol v with
    | white => exact ⟨v, hv⟩
    | black => exact False.elim ((hitoriNoAdjBlack_iff.mp h u v hadj) ⟨hu, hv⟩)

/-- Computable white-cell connectivity test matching `HitoriWhiteConnected`. -/
@[expose] def isHitoriWhiteConnectedBool {n : ℕ} (sol : Fin n × Fin n → HitoriColor) : Bool :=
  isSubgraphConnectedBool n fun v ↦ sol v == .white

/-- Exact equivalence between `isHitoriWhiteConnectedBool` and `HitoriWhiteConnected`. -/
theorem isHitoriWhiteConnectedBool_eq_true_iff {n : ℕ} (sol : Fin n × Fin n → HitoriColor) :
    isHitoriWhiteConnectedBool sol = true ↔ HitoriWhiteConnected sol := by
  have hset : {x : Fin n × Fin n | (sol x == .white) = true} = {v | sol v = .white} := by
    ext x
    simp
  rw [isHitoriWhiteConnectedBool, isSubgraphConnectedBool_eq_true_iff, hset,
    hitoriWhiteConnected_iff]

/-- Computable `Decidable` instance for `HitoriNoRowDup`. -/
instance instDecidableHitoriNoRowDup {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) : Decidable (HitoriNoRowDup P sol) :=
  decidable_of_iff' _ hitoriNoRowDup_iff

/-- Computable `Decidable` instance for `HitoriNoColDup`. -/
instance instDecidableHitoriNoColDup {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) : Decidable (HitoriNoColDup P sol) :=
  decidable_of_iff' _ hitoriNoColDup_iff

/-- Computable `Decidable` instance for `HitoriNoDup`. -/
instance instDecidableHitoriNoDup {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) : Decidable (HitoriNoDup P sol) :=
  decidable_of_iff' _ hitoriNoDup_iff

/-- Computable `Decidable` instance for `HitoriNoAdjBlack`. -/
instance instDecidableHitoriNoAdjBlack {n : ℕ} (sol : Fin n × Fin n → HitoriColor) :
    Decidable (HitoriNoAdjBlack sol) :=
  decidable_of_iff' _ hitoriNoAdjBlack_iff

/-- Computable `Decidable` instance for `HitoriWhiteConnected`. -/
instance instDecidableHitoriWhiteConnected {n : ℕ} (sol : Fin n × Fin n → HitoriColor) :
    Decidable (HitoriWhiteConnected sol) :=
  decidable_of_iff _ (isHitoriWhiteConnectedBool_eq_true_iff sol)

/-- Computable `Decidable` instance for `IsHitoriPreSolution`. -/
instance instDecidableIsHitoriPreSolution {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) : Decidable (IsHitoriPreSolution P sol) :=
  decidable_of_iff' _ isHitoriPreSolution_iff

/-- Computable `Decidable` instance for `IsHitoriSolution`. -/
instance instDecidableIsHitoriSolution {n : ℕ} (P : HitoriPuzzle n)
    (sol : Fin n × Fin n → HitoriColor) : Decidable (IsHitoriSolution P sol) :=
  decidable_of_iff' _ isHitoriSolution_iff

/-! ### Binairo (Takuzu) Definitions (`main.tex:116-123`) -/

/-- A Binairo (Takuzu) puzzle on an `n × n` grid with optional initial binary clues
(`none` = empty, `some false` = `0`, `some true` = `1`; `main.tex:116-117`). -/
@[ext] structure BinairoPuzzle (n : ℕ) : Type where
  /-- Optional initial clue in each cell `(r, c)`. -/
  clues : Fin n × Fin n → Option Bool

/-- A candidate Binairo assignment agrees with all initially filled clues (`main.tex:117-118`). -/
def BinairoRespectsClues {n : ℕ} (P : BinairoPuzzle n) (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ (p : Fin n × Fin n) (b : Bool), P.clues p = some b → sol p = b

/-- Characterization of `BinairoRespectsClues`. -/
theorem binairoRespectsClues_iff {n : ℕ} {P : BinairoPuzzle n}
    {sol : Fin n × Fin n → Bool} :
    BinairoRespectsClues P sol ↔
      ∀ (p : Fin n × Fin n) (b : Bool), P.clues p = some b → sol p = b :=
  Iff.rfl

/-- Binairo row-balance rule: every row contains equal numbers of `0`s and `1`s
(`main.tex:119`). -/
def BinairoRowBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ r : Fin n,
    (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = false).card =
      (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = true).card

/-- Characterization of `BinairoRowBalanced`. -/
theorem binairoRowBalanced_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoRowBalanced sol ↔
      ∀ r : Fin n,
        (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = false).card =
          (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = true).card :=
  Iff.rfl

/-- Binairo column-balance rule: every column contains equal numbers of `0`s and `1`s
(`main.tex:119`). -/
def BinairoColBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ c : Fin n,
    (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = false).card =
      (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = true).card

/-- Characterization of `BinairoColBalanced`. -/
theorem binairoColBalanced_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoColBalanced sol ↔
      ∀ c : Fin n,
        (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = false).card =
          (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = true).card :=
  Iff.rfl

/-- Combined row and column balance rule for Binairo (`main.tex:119`). -/
def BinairoBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  BinairoRowBalanced sol ∧ BinairoColBalanced sol

/-- Characterization of `BinairoBalanced`. -/
theorem binairoBalanced_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoBalanced sol ↔ BinairoRowBalanced sol ∧ BinairoColBalanced sol :=
  Iff.rfl

/-- Binairo row no-triple rule: no row contains three consecutive equal values
(`main.tex:120`). -/
def BinairoNoTripleRow {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ (r : Fin n) (c : ℕ) (hc : c + 2 < n),
    ¬(sol (r, ⟨c, by omega⟩) = sol (r, ⟨c + 1, by omega⟩) ∧
      sol (r, ⟨c + 1, by omega⟩) = sol (r, ⟨c + 2, by omega⟩))

/-- Characterization of `BinairoNoTripleRow` indexed by `Fin n`. -/
theorem binairoNoTripleRow_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoNoTripleRow sol ↔
      ∀ (r : Fin n) (c : Fin n),
        if hc : c.val + 2 < n then
          ¬(sol (r, c) = sol (r, ⟨c.val + 1, by omega⟩) ∧
            sol (r, ⟨c.val + 1, by omega⟩) = sol (r, ⟨c.val + 2, by omega⟩))
        else True := by
  constructor
  · intro h r ⟨c, _⟩
    split_ifs with hc
    exact h r c hc
  · intro h r c hc
    have h' := h r ⟨c, by omega⟩
    simpa [hc] using h'

/-- Binairo column no-triple rule: no column contains three consecutive equal values
(`main.tex:120`). -/
def BinairoNoTripleCol {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ (c : Fin n) (r : ℕ) (hr : r + 2 < n),
    ¬(sol (⟨r, by omega⟩, c) = sol (⟨r + 1, by omega⟩, c) ∧
      sol (⟨r + 1, by omega⟩, c) = sol (⟨r + 2, by omega⟩, c))

/-- Characterization of `BinairoNoTripleCol` indexed by `Fin n`. -/
theorem binairoNoTripleCol_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoNoTripleCol sol ↔
      ∀ (c : Fin n) (r : Fin n),
        if hr : r.val + 2 < n then
          ¬(sol (r, c) = sol (⟨r.val + 1, by omega⟩, c) ∧
            sol (⟨r.val + 1, by omega⟩, c) = sol (⟨r.val + 2, by omega⟩, c))
        else True := by
  constructor
  · intro h c ⟨r, _⟩
    split_ifs with hr
    exact h c r hr
  · intro h c r hr
    have h' := h c ⟨r, by omega⟩
    simpa [hr] using h'

/-- Combined row and column no-triple rule for Binairo (`main.tex:120`). -/
def BinairoNoTriple {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  BinairoNoTripleRow sol ∧ BinairoNoTripleCol sol

/-- Characterization of `BinairoNoTriple`. -/
theorem binairoNoTriple_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoNoTriple sol ↔ BinairoNoTripleRow sol ∧ BinairoNoTripleCol sol :=
  Iff.rfl

/-- Binairo row-uniqueness rule: all rows are pairwise distinct (`main.tex:121`). -/
def BinairoRowsDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → ∃ c : Fin n, sol (r₁, c) ≠ sol (r₂, c)

/-- Characterization of `BinairoRowsDistinct`. -/
theorem binairoRowsDistinct_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoRowsDistinct sol ↔
      ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → ∃ c : Fin n, sol (r₁, c) ≠ sol (r₂, c) :=
  Iff.rfl

/-- Binairo column-uniqueness rule: all columns are pairwise distinct (`main.tex:121`). -/
def BinairoColsDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → ∃ r : Fin n, sol (r, c₁) ≠ sol (r, c₂)

/-- Characterization of `BinairoColsDistinct`. -/
theorem binairoColsDistinct_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoColsDistinct sol ↔
      ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → ∃ r : Fin n, sol (r, c₁) ≠ sol (r, c₂) :=
  Iff.rfl

/-- Combined row and column distinctness rule for Binairo (`main.tex:121`). -/
def BinairoDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) : Prop :=
  BinairoRowsDistinct sol ∧ BinairoColsDistinct sol

/-- Characterization of `BinairoDistinct`. -/
theorem binairoDistinct_iff {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoDistinct sol ↔ BinairoRowsDistinct sol ∧ BinairoColsDistinct sol :=
  Iff.rfl

/-- A valid solution to a Binairo puzzle respects all clues and satisfies balance,
no-three-consecutive, and row/column distinctness (`main.tex:118-122`). -/
def IsBinairoSolution {n : ℕ} (P : BinairoPuzzle n) (sol : Fin n × Fin n → Bool) : Prop :=
  BinairoRespectsClues P sol ∧ BinairoBalanced sol ∧ BinairoNoTriple sol ∧ BinairoDistinct sol

/-- Characterization of `IsBinairoSolution`. -/
theorem isBinairoSolution_iff {n : ℕ} {P : BinairoPuzzle n} {sol : Fin n × Fin n → Bool} :
    IsBinairoSolution P sol ↔
      BinairoRespectsClues P sol ∧ BinairoBalanced sol ∧ BinairoNoTriple sol ∧
        BinairoDistinct sol :=
  Iff.rfl

/-- A valid Binairo puzzle has exactly one valid solution (`main.tex:123`). -/
def IsValidBinairoPuzzle {n : ℕ} (P : BinairoPuzzle n) : Prop :=
  ∃! sol, IsBinairoSolution P sol

/-- Characterization of `IsValidBinairoPuzzle`. -/
theorem isValidBinairoPuzzle_iff {n : ℕ} {P : BinairoPuzzle n} :
    IsValidBinairoPuzzle P ↔ ∃! sol, IsBinairoSolution P sol :=
  Iff.rfl

/-- Sum of `false`-count and `true`-count over `Fin n` equals `n`. -/
theorem card_false_add_card_true {n : ℕ} (f : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ f i = false).card +
      (Finset.univ.filter fun i : Fin n ↦ f i = true).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ f i = false)
      (Finset.univ.filter fun i : Fin n ↦ f i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1] at h2
  have hunion : (Finset.univ.filter fun i : Fin n ↦ f i = false) ∪
      (Finset.univ.filter fun i : Fin n ↦ f i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- Any non-empty row-balanced Binairo assignment forces `n` to be even (`main.tex:116, 119`). -/
theorem even_of_binairoRowBalanced {n : ℕ} (hn : 0 < n) {sol : Fin n × Fin n → Bool}
    (hbal : BinairoRowBalanced sol) : Even n := by
  let r₀ : Fin n := ⟨0, hn⟩
  have hsum := card_false_add_card_true (fun c ↦ sol (r₀, c))
  have heq := hbal r₀
  refine ⟨(Finset.univ.filter fun c : Fin n ↦ sol (r₀, c) = true).card, ?_⟩
  omega

/-- Row balance holds iff every row has `n / 2` ones (for even `n`). -/
theorem binairoRowBalanced_iff_card_true {n : ℕ} (heven : Even n)
    {sol : Fin n × Fin n → Bool} :
    BinairoRowBalanced sol ↔
      ∀ r : Fin n, (Finset.univ.filter fun c : Fin n ↦ sol (r, c) = true).card = n / 2 := by
  rcases heven with ⟨m, rfl⟩
  constructor
  · intro h r
    have hsum := card_false_add_card_true (fun c ↦ sol (r, c))
    have heq := h r
    omega
  · intro h r
    have hsum := card_false_add_card_true (fun c ↦ sol (r, c))
    have ht := h r
    omega

/-- Column balance holds iff every column has `n / 2` ones (for even `n`). -/
theorem binairoColBalanced_iff_card_true {n : ℕ} (heven : Even n)
    {sol : Fin n × Fin n → Bool} :
    BinairoColBalanced sol ↔
      ∀ c : Fin n, (Finset.univ.filter fun r : Fin n ↦ sol (r, c) = true).card = n / 2 := by
  rcases heven with ⟨m, rfl⟩
  constructor
  · intro h c
    have hsum := card_false_add_card_true (fun r ↦ sol (r, c))
    have heq := h c
    omega
  · intro h c
    have hsum := card_false_add_card_true (fun r ↦ sol (r, c))
    have ht := h c
    omega

/-- Row distinctness is equivalent to injectivity of the row-vector map. -/
theorem binairoRowsDistinct_iff_injective {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoRowsDistinct sol ↔ Function.Injective (fun (r : Fin n) (c : Fin n) ↦ sol (r, c)) := by
  constructor
  · intro h r₁ r₂ heq
    by_contra hne
    obtain ⟨c, hc⟩ := h r₁ r₂ hne
    exact hc (congrFun heq c)
  · intro hinj r₁ r₂ hne
    by_contra hall
    push Not at hall
    exact hne (hinj (funext hall))

/-- Column distinctness is equivalent to injectivity of the column-vector map. -/
theorem binairoColsDistinct_iff_injective {n : ℕ} {sol : Fin n × Fin n → Bool} :
    BinairoColsDistinct sol ↔ Function.Injective (fun (c : Fin n) (r : Fin n) ↦ sol (r, c)) := by
  constructor
  · intro h c₁ c₂ heq
    by_contra hne
    obtain ⟨r, hr⟩ := h c₁ c₂ hne
    exact hr (congrFun heq r)
  · intro hinj c₁ c₂ hne
    by_contra hall
    push Not at hall
    exact hne (hinj (funext hall))

/-- Computable `Decidable` instance for `BinairoRespectsClues`. -/
instance instDecidableBinairoRespectsClues {n : ℕ} (P : BinairoPuzzle n)
    (sol : Fin n × Fin n → Bool) : Decidable (BinairoRespectsClues P sol) :=
  decidable_of_iff' _ binairoRespectsClues_iff

/-- Computable `Decidable` instance for `BinairoRowBalanced`. -/
instance instDecidableBinairoRowBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoRowBalanced sol) :=
  decidable_of_iff' _ binairoRowBalanced_iff

/-- Computable `Decidable` instance for `BinairoColBalanced`. -/
instance instDecidableBinairoColBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoColBalanced sol) :=
  decidable_of_iff' _ binairoColBalanced_iff

/-- Computable `Decidable` instance for `BinairoBalanced`. -/
instance instDecidableBinairoBalanced {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoBalanced sol) :=
  decidable_of_iff' _ binairoBalanced_iff

/-- Computable `Decidable` instance for `BinairoNoTripleRow`. -/
instance instDecidableBinairoNoTripleRow {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoNoTripleRow sol) :=
  decidable_of_iff' _ binairoNoTripleRow_iff

/-- Computable `Decidable` instance for `BinairoNoTripleCol`. -/
instance instDecidableBinairoNoTripleCol {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoNoTripleCol sol) :=
  decidable_of_iff' _ binairoNoTripleCol_iff

/-- Computable `Decidable` instance for `BinairoNoTriple`. -/
instance instDecidableBinairoNoTriple {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoNoTriple sol) :=
  decidable_of_iff' _ binairoNoTriple_iff

/-- Computable `Decidable` instance for `BinairoRowsDistinct`. -/
instance instDecidableBinairoRowsDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoRowsDistinct sol) :=
  decidable_of_iff' _ binairoRowsDistinct_iff

/-- Computable `Decidable` instance for `BinairoColsDistinct`. -/
instance instDecidableBinairoColsDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoColsDistinct sol) :=
  decidable_of_iff' _ binairoColsDistinct_iff

/-- Computable `Decidable` instance for `BinairoDistinct`. -/
instance instDecidableBinairoDistinct {n : ℕ} (sol : Fin n × Fin n → Bool) :
    Decidable (BinairoDistinct sol) :=
  decidable_of_iff' _ binairoDistinct_iff

/-- Computable `Decidable` instance for `IsBinairoSolution`. -/
instance instDecidableIsBinairoSolution {n : ℕ} (P : BinairoPuzzle n)
    (sol : Fin n × Fin n → Bool) : Decidable (IsBinairoSolution P sol) :=
  decidable_of_iff' _ isBinairoSolution_iff

end Papers.arxiv_2608_00768
