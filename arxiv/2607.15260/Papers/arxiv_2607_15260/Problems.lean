module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2607_15260.Defs
import Batteries.Tactic.Lint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_15260.SublinearModels

/-!
# Classical Digraph Problems and Polynomial-Time Algorithms

This module defines all nine classical digraph problems from Section 2.3 (`sec:probs`) of
Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`), establishes their
polynomial-time classical algorithms via `Cslib.Algorithms.Lean.DFS` (Kosaraju SCC and DFS
topological sort), `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` (global and `s,t`-minimum
cut), and indegree sorting (tournament cutwidth and optimal linear arrangement), and proves the
zero/positivity characterizations used in the lower-bound reductions.

## Main definitions

* Connectivity: `stReachable`, `stReachableAlg`, `IsStronglyConnected`, `isStronglyConnectedAlg`,
  `sccRel`, `sccClass`, `sccPartition`, `sccDecompAlg`.
* DAG: `IsAcyclic`, `IsTopologicalOrdering`, `topologicalSortAlg`, `isAcyclicAlg`.
* Cuts: `stMinCut`, `globalMinCut`, `unitFlowNetwork`, `stMinCutAlg`, `globalMinCutAlg`.
* Vertex orderings: `prefixSet`, `orderingWidth`, `cutwidth`, `IsOptimalCutwidthOrdering`,
  `linearArrangementCost`, `olaValue`, `IsOLA`, `sortByInDeg`.

## Main results

* `sccDecompAlg_toFinset_eq`, `topologicalSortAlg_spec`, `stMinCutAlg_eq`, `globalMinCutAlg_eq`:
  exactness of polynomial-time classical algorithms.
* `cutwidth_eq_zero_iff`, `olaValue_eq_zero_iff`, `globalMinCut_pos_iff`, `stMinCut_pos_iff`:
  reduction equivalences between cut/ordering and connectivity/DAG problems.
* `sortByInDeg_isOptimalCutwidthOrdering`, `sortByInDeg_isOLA`: indegree sorting simultaneously
  achieves optimal cutwidth and optimal linear arrangement on every tournament.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open scoped List
open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.Lean.MaxFlow

section AdjacencyBridge

/-- Executable adjacency list of a finite decidable digraph `G` on `Fin n`. -/
def adjList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (G.Adj u v)

theorem edge_adjList_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    Edge (adjList G) u v ↔ G.Adj u v := by
  simp [Edge, adjList]

theorem reflTransGen_edge_adjList_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Relation.ReflTransGen (Edge (adjList G)) u v ↔ Relation.ReflTransGen G.Adj u v := by
  constructor <;> intro h
  · induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((edge_adjList_iff G _ _).mp hbc)
  · induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((edge_adjList_iff G _ _).mpr hbc)

theorem transGen_edge_adjList_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Relation.TransGen (Edge (adjList G)) u v ↔ Relation.TransGen G.Adj u v := by
  constructor <;> intro h
  · induction h with
    | single hab => exact .single ((edge_adjList_iff G _ _).mp hab)
    | tail _ hbc ih => exact ih.tail ((edge_adjList_iff G _ _).mp hbc)
  · induction h with
    | single hab => exact .single ((edge_adjList_iff G _ _).mpr hab)
    | tail _ hbc ih => exact ih.tail ((edge_adjList_iff G _ _).mpr hbc)

end AdjacencyBridge

section ConnectivityAndDAGDefs

variable {n : ℕ}

/-- `s,t`-reachability: there is a directed path from `s` to `t` in `G`. -/
def stReachable (G : Digraph (Fin n)) (s t : Fin n) : Prop :=
  Relation.ReflTransGen G.Adj s t

theorem stReachable_iff {G : Digraph (Fin n)} {s t : Fin n} :
    stReachable G s t ↔ Relation.ReflTransGen G.Adj s t :=
  Iff.rfl

/-- Executable DFS decision procedure for `s,t`-reachability. -/
def stReachableAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) : Bool :=
  decide (t ∈ (dfs (adjList G) n [s]).visited)

theorem stReachableAlg_eq_true_iff (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) :
    stReachableAlg G s t = true ↔ stReachable G s t := by
  simp only [stReachableAlg, decide_eq_true_eq, stReachable]
  rw [mem_dfs_visited_iff (by simp : Fintype.card (Fin n) ≤ n)]
  simp [reflTransGen_edge_adjList_iff]

/-- Strong connectivity: every vertex has a directed path to every other vertex. -/
def IsStronglyConnected (G : Digraph (Fin n)) : Prop :=
  ∀ u v : Fin n, stReachable G u v

theorem isStronglyConnected_iff {G : Digraph (Fin n)} :
    IsStronglyConnected G ↔ ∀ u v : Fin n, stReachable G u v :=
  Iff.rfl

/-- Executable decision procedure for strong connectivity (checking `stReachableAlg` from and to
vertex `0`, or vacuously true when `n = 0`). -/
def isStronglyConnectedAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v => stReachableAlg G u v

theorem isStronglyConnectedAlg_eq_true_iff (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    isStronglyConnectedAlg G = true ↔ IsStronglyConnected G := by
  simp [isStronglyConnectedAlg, stReachableAlg_eq_true_iff, IsStronglyConnected]

/-- Mutual reachability relation defining strongly connected components. -/
def sccRel (G : Digraph (Fin n)) (u v : Fin n) : Prop :=
  stReachable G u v ∧ stReachable G v u

theorem sccRel_iff {G : Digraph (Fin n)} {u v : Fin n} :
    sccRel G u v ↔ stReachable G u v ∧ stReachable G v u :=
  Iff.rfl

/-- Strongly connected component containing vertex `v`. -/
noncomputable def sccClass (G : Digraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  let _ := Classical.decPred (sccRel G v)
  univ.filter (sccRel G v)

/-- Canonical SCC partition of `Fin n` into strongly connected components. -/
noncomputable def sccPartition (G : Digraph (Fin n)) : Finset (Finset (Fin n)) :=
  univ.image (sccClass G)

theorem sccPartition_congr {G₁ G₂ : Digraph (Fin n)} (h : sccRel G₁ = sccRel G₂) :
    sccPartition G₁ = sccPartition G₂ := by
  simp only [sccPartition]
  congr 1
  funext v
  ext u
  simp [sccClass, h]

theorem sccPartition_eq_singleton_univ_iff (G : Digraph (Fin n)) (hn : 1 ≤ n) :
    sccPartition G = {univ} ↔ IsStronglyConnected G := by
  constructor
  · intro hpart u v
    have hmem : sccClass G u ∈ sccPartition G := by
      simp [sccPartition]
    rw [hpart, mem_singleton] at hmem
    have hv : v ∈ sccClass G u := hmem ▸ mem_univ v
    classical
    have hrel : sccRel G u v := by simpa [sccClass] using hv
    exact hrel.1
  · intro h
    ext S
    simp only [sccPartition, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      ext v
      classical
      simp [sccClass, sccRel, h u v, h v u]
    · rintro rfl
      refine ⟨⟨0, by omega⟩, ?_⟩
      ext v
      classical
      simp [sccClass, sccRel, h ⟨0, by omega⟩ v, h v ⟨0, by omega⟩]

/-- Executable Kosaraju SCC decomposition returning the list of SCCs in condensation topological
order via `Cslib.Algorithms.Lean.DFS.sccs`. -/
def sccDecompAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : List (List (Fin n)) :=
  sccs (adjList G) (List.finRange n)

theorem sccDecompAlg_isSCCCondensation (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    IsSCCCondensation (adjList G) (sccDecompAlg G) :=
  isSCCCondensation_sccs List.mem_finRange

theorem sccDecompAlg_toFinset_eq (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ((sccDecompAlg G).map List.toFinset).toFinset = sccPartition G := by
  have hcond := sccDecompAlg_isSCCCondensation G
  have hsame : ∀ u v : Fin n, (∃ c ∈ sccDecompAlg G, u ∈ c ∧ v ∈ c) ↔ sccRel G u v := by
    intro u v
    rw [hcond.same_comp_iff u v]
    simp [StronglyConnected, sccRel, stReachable, reflTransGen_edge_adjList_iff]
  have huniq : ∀ c ∈ sccDecompAlg G, ∀ c' ∈ sccDecompAlg G, ∀ v : Fin n,
      v ∈ c → v ∈ c' → c = c' := by
    intro c hc c' hc' v hv hv'
    by_contra hne_c
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hcond.nodup_flatten).2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    have hij : i ≠ j := fun h => hne_c (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpw i j hi hj hlt hv hv'
    · exact hpw j i hj hi hgt hv' hv
  ext S
  simp only [List.mem_toFinset, List.mem_map, sccPartition, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc_mem, rfl⟩
    have hne : c ≠ [] := hcond.ne_nil c hc_mem
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c hne
    refine ⟨v, ?_⟩
    ext u
    classical
    simp only [sccClass, mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hrel
      obtain ⟨c', hc'_mem, hv', hu'⟩ := (hsame v u).mpr hrel
      rwa [← huniq c' hc'_mem c hc_mem v hv' hv]
    · intro hu
      exact (hsame v u).mp ⟨c, hc_mem, hv, hu⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨c, hc_mem, hv⟩ := List.mem_flatten.mp (hcond.mem_flatten v)
    refine ⟨c, hc_mem, ?_⟩
    ext u
    classical
    simp only [List.mem_toFinset, sccClass, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      exact (hsame v u).mp ⟨c, hc_mem, hv, hu⟩
    · intro hrel
      obtain ⟨c', hc'_mem, hv', hu'⟩ := (hsame v u).mpr hrel
      rwa [← huniq c' hc'_mem c hc_mem v hv' hv]

/-- The SCC condensation graph (SCC-graph) induced by an ordered SCC list `L` on `Fin L.length`:
distinct components `i ≠ j` have an arc `i → j` iff `G` has an arc from `L[i]` to `L[j]`. -/
def sccCondensationGraph (G : Digraph (Fin n)) (L : List (List (Fin n))) :
    Digraph (Fin L.length) where
  Adj i j := i ≠ j ∧ ∃ u ∈ L[i.1]'i.2, ∃ v ∈ L[j.1]'j.2, G.Adj u v

theorem sccCondensationGraph_adj_iff (G : Digraph (Fin n)) (L : List (List (Fin n)))
    (i j : Fin L.length) :
    (sccCondensationGraph G L).Adj i j ↔
      i ≠ j ∧ ∃ u ∈ L[i.1]'i.2, ∃ v ∈ L[j.1]'j.2, G.Adj u v :=
  Iff.rfl

/-- For any tournament `T` and any SCC condensation list `L` of `T`, the SCC-graph is the
strict total linear order `i < j`. -/
theorem sccCondensationGraph_eq_lt_of_tournament (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) {L : List (List (Fin n))} (hL : IsSCCCondensation (adjList T) L)
    (i j : Fin L.length) :
    (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1 := by
  constructor
  · rintro ⟨hne, u, hu, v, hv, huv⟩
    have hle := hL.condensation_le i.2 j.2 hu hv ((edge_adjList_iff T u v).mpr huv)
    have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  · intro hij
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
    have hne_i : L[i.1]'i.2 ≠ [] := hL.ne_nil _ (List.getElem_mem i.2)
    have hne_j : L[j.1]'j.2 ≠ [] := hL.ne_nil _ (List.getElem_mem j.2)
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne_i
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne_j
    have huv_ne : u ≠ v := by
      intro hEq
      subst hEq
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL.nodup_flatten).2
      exact hpw i.1 j.1 i.2 j.2 hij hu hv
    refine ⟨hne, u, hu, v, hv, ?_⟩
    by_contra hnot
    have hvu : T.Adj v u := ((hT.complete u v huv_ne).not_left.mp hnot)
    have hle := hL.condensation_le j.2 i.2 hv hu ((edge_adjList_iff T v u).mpr hvu)
    omega

/-- Acyclicity: `G` has no directed cycles (`Relation.Acyclic G.Adj`). -/
def IsAcyclic (G : Digraph (Fin n)) : Prop :=
  Relation.Acyclic G.Adj

theorem isAcyclic_iff {G : Digraph (Fin n)} :
    IsAcyclic G ↔ ∀ v : Fin n, ¬ Relation.TransGen G.Adj v v :=
  ⟨fun h => h.irrefl, fun h => ⟨h⟩⟩

/-- A permutation `σ : Equiv.Perm (Fin n)` (listing vertex `σ i` at position `i`) is a topological
ordering of `G` if every arc `(u, v)` satisfies `σ.symm u < σ.symm v`. -/
def IsTopologicalOrdering (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → σ.symm u < σ.symm v

theorem isTopologicalOrdering_iff {G : Digraph (Fin n)} {σ : Equiv.Perm (Fin n)} :
    IsTopologicalOrdering G σ ↔ ∀ u v : Fin n, G.Adj u v → σ.symm u < σ.symm v :=
  Iff.rfl

/-- Executable DFS topological sort returning `some l` (a topological order list) when `G` is
acyclic and `none` otherwise. -/
def topologicalSortListAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : Option (List (Fin n)) :=
  let ord := topologicalSort (adjList G) (List.finRange n)
  if (List.finRange n).all fun u =>
      (adjList G u).all fun v => decide (ord.idxOf u < ord.idxOf v) then
    some ord
  else
    none

/-- Convert a duplicate-free list covering `Fin n` into a computable `Equiv.Perm (Fin n)`. -/
def permOfNodupList {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) (hmem : ∀ v, v ∈ l) :
    Equiv.Perm (Fin n) :=
  have hlen : l.length = n := by
    have huniv : l.toFinset = univ := by ext v; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnd, huniv]
    simp
  { toFun := fun i => l[i.1]'(by omega)
    invFun := fun v => ⟨l.idxOf v, by have := List.idxOf_lt_length_iff.mpr (hmem v); omega⟩
    left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.1 (by omega))
    right_inv := fun v => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem v)) }

theorem permOfNodupList_apply {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) (hmem : ∀ v, v ∈ l)
    (i : Fin n) :
    permOfNodupList l hnd hmem i = l[i.1]'(by
      have huniv : l.toFinset = univ := by ext v; simp [hmem]
      have hlen : l.length = n := by rw [← List.toFinset_card_of_nodup hnd, huniv]; simp
      omega) := by
  rfl

theorem permOfNodupList_symm_val {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) (hmem : ∀ v, v ∈ l)
    (v : Fin n) :
    ((permOfNodupList l hnd hmem).symm v).1 = l.idxOf v := by
  rfl

/-- Executable topological sort returning `some σ : Option (Equiv.Perm (Fin n))` iff `G` is
acyclic, and `none` otherwise. -/
def topologicalSortAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : Option (Equiv.Perm (Fin n)) :=
  let ord := topologicalSort (adjList G) (List.finRange n)
  if (List.finRange n).all fun u =>
      (adjList G u).all fun v => decide (ord.idxOf u < ord.idxOf v) then
    some (permOfNodupList ord (nodup_topologicalSort List.mem_finRange)
      (mem_topologicalSort List.mem_finRange))
  else
    none

theorem topologicalSortAlg_spec (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (∀ σ, topologicalSortAlg G = some σ → IsAcyclic G ∧ IsTopologicalOrdering G σ) ∧
    ((topologicalSortAlg G).isSome ↔ IsAcyclic G) := by
  let ord := topologicalSort (adjList G) (List.finRange n)
  have hnd : ord.Nodup := nodup_topologicalSort List.mem_finRange
  have hmem : ∀ v, v ∈ ord := mem_topologicalSort List.mem_finRange
  have hcheck_iff :
      ((List.finRange n).all fun u =>
        (adjList G u).all fun v => decide (ord.idxOf u < ord.idxOf v)) = true ↔
      IsAcyclic G := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    constructor
    · intro hord
      rw [isAcyclic_iff]
      intro v hcyc
      have hinc : ∀ a b, Relation.TransGen G.Adj a b → ord.idxOf a < ord.idxOf b := by
        intro a b hab
        induction hab with
        | single h => exact hord _ _ ((edge_adjList_iff G _ _).mpr h)
        | tail _ hbc ih => exact ih.trans (hord _ _ ((edge_adjList_iff G _ _).mpr hbc))
      exact lt_irrefl _ (hinc v v hcyc)
    · intro hacyc u v huv
      have hacyc_adj : Relation.Acyclic (Edge (adjList G)) :=
        ⟨fun w hw => (isAcyclic_iff.mp hacyc) w ((transGen_edge_adjList_iff G w w).mp hw)⟩
      have htopo : IsTopologicalOrder (adjList G) ord :=
        (isTopologicalOrder_topologicalSort_iff List.mem_finRange).mpr hacyc_adj
      have hsub := htopo.sublist u v huv
      -- `[u, v] <+ ord` with `ord.Nodup` implies `ord.idxOf u < ord.idxOf v`.
      have haux : ∀ {l : List (Fin n)} {a b : Fin n}, l.Nodup → [a, b] <+ l →
          l.idxOf a < l.idxOf b := by
        intro l
        induction l with
        | nil => intro _ _ _ h; simp at h
        | cons x xs ih =>
          intro a b hl h
          rw [List.nodup_cons] at hl
          rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, hrl⟩
          · have ha : x ≠ a := fun hxa => hl.1 (hxa ▸ h.subset List.mem_cons_self)
            have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ h.subset (by simp))
            rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
            exact Nat.succ_lt_succ (ih hl.2 h)
          · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
            subst hxa
            have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ List.singleton_sublist.mp hrl)
            rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
            exact Nat.succ_pos _
      exact haux hnd hsub
  constructor
  · intro σ hsome
    simp only [topologicalSortAlg] at hsome
    by_cases hc : ((List.finRange n).all fun u =>
        (adjList G u).all fun v => decide (ord.idxOf u < ord.idxOf v)) = true
    · have hacyc : IsAcyclic G := hcheck_iff.mp hc
      simp only [ord] at hc
      simp only [hc, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      refine ⟨hacyc, fun u v huv => ?_⟩
      change ((permOfNodupList ord hnd hmem).symm u).1 < ((permOfNodupList ord hnd hmem).symm v).1
      rw [permOfNodupList_symm_val, permOfNodupList_symm_val]
      simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hc
      exact hc u v ((edge_adjList_iff G u v).mpr huv)
    · simp only [ord] at hc
      simp [hc] at hsome
  · simp only [topologicalSortAlg]
    by_cases hc : ((List.finRange n).all fun u =>
        (adjList G u).all fun v => decide (ord.idxOf u < ord.idxOf v)) = true
    · have hacyc : IsAcyclic G := hcheck_iff.mp hc
      simp only [ord] at hc
      simp [hc, hacyc]
    · have hnot : ¬ IsAcyclic G := fun ha => hc (hcheck_iff.mpr ha)
      simp only [ord] at hc
      simp [hc, hnot]

/-- Executable acyclicity test using `topologicalSortAlg`. -/
def isAcyclicAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  (topologicalSortAlg G).isSome

theorem isAcyclicAlg_eq_true_iff (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    isAcyclicAlg G = true ↔ IsAcyclic G :=
  (topologicalSortAlg_spec G).2

end ConnectivityAndDAGDefs

section CutAndOrderingDefs

variable {n : ℕ}

/-- Minimum `s,t`-cut value `min { inCut G U | s ∈ U ∧ t ∉ U }` (`0` when `s = t`).
Matches Section 2.3 (`sec:probs`): removal of these arcs makes `s` unreachable from `t`. -/
noncomputable def stMinCut (G : Digraph (Fin n)) (s t : Fin n) : ℕ := by
  classical
  let cuts : Finset (Finset (Fin n)) := univ.filter fun U => s ∈ U ∧ t ∉ U
  exact if h : cuts.Nonempty then cuts.inf' h (inCut G) else 0

theorem stMinCut_congr {G₁ G₂ : Digraph (Fin n)}
    (h : @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
      @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj)) (s t : Fin n) :
    stMinCut G₁ s t = stMinCut G₂ s t := by
  simp only [stMinCut, h]

theorem stMinCut_le {G : Digraph (Fin n)} [DecidableRel G.Adj] {s t : Fin n}
    {U : Finset (Fin n)} (hs : s ∈ U) (ht : t ∉ U) :
    stMinCut G s t ≤ inCut G U := by
  classical
  simp only [stMinCut]
  let cuts : Finset (Finset (Fin n)) := univ.filter fun W => s ∈ W ∧ t ∉ W
  have hmem : U ∈ cuts := by simp [cuts, hs, ht]
  have hne : cuts.Nonempty := ⟨U, hmem⟩
  rw [dite_eq_left hne]
  have hle := inf'_le (f := @inCut (Fin n) _ _ G (Classical.decRel G.Adj)) hmem
  convert hle

theorem exists_stMinCut_eq {G : Digraph (Fin n)} [DecidableRel G.Adj] {s t : Fin n} (hst : s ≠ t) :
    ∃ U : Finset (Fin n), s ∈ U ∧ t ∉ U ∧ inCut G U = stMinCut G s t := by
  classical
  simp only [stMinCut]
  let cuts : Finset (Finset (Fin n)) := univ.filter fun W => s ∈ W ∧ t ∉ W
  have hne : cuts.Nonempty := ⟨{s}, by simp [cuts, Ne.symm hst]⟩
  rw [dite_eq_left hne]
  obtain ⟨U, hUmem, hUeq⟩ :=
    exists_mem_eq_inf' hne (@inCut (Fin n) _ _ G (Classical.decRel G.Adj))
  simp only [cuts, mem_filter, mem_univ, true_and] at hUmem
  refine ⟨U, hUmem.1, hUmem.2, ?_⟩
  convert hUeq.symm

/-- Global directed minimum cut value `min { inCut G U | U.Nonempty ∧ U ≠ univ }`
(`0` when `n ≤ 1`). -/
noncomputable def globalMinCut (G : Digraph (Fin n)) : ℕ := by
  classical
  let cuts : Finset (Finset (Fin n)) := univ.filter fun U => U.Nonempty ∧ U ≠ univ
  exact if h : cuts.Nonempty then cuts.inf' h (inCut G) else 0

theorem globalMinCut_congr {G₁ G₂ : Digraph (Fin n)}
    (h : @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
      @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj)) :
    globalMinCut G₁ = globalMinCut G₂ := by
  simp only [globalMinCut, h]

theorem globalMinCut_le {G : Digraph (Fin n)} [DecidableRel G.Adj] {U : Finset (Fin n)}
    (hne : U.Nonempty) (hproper : U ≠ univ) :
    globalMinCut G ≤ inCut G U := by
  classical
  simp only [globalMinCut]
  let cuts : Finset (Finset (Fin n)) := univ.filter fun W => W.Nonempty ∧ W ≠ univ
  have hmem : U ∈ cuts := by simp [cuts, hne, hproper]
  have hcne : cuts.Nonempty := ⟨U, hmem⟩
  rw [dite_eq_left hcne]
  have hle := inf'_le (f := @inCut (Fin n) _ _ G (Classical.decRel G.Adj)) hmem
  convert hle

theorem exists_globalMinCut_eq {G : Digraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ U ≠ univ ∧ inCut G U = globalMinCut G := by
  classical
  simp only [globalMinCut]
  let cuts : Finset (Finset (Fin n)) := univ.filter fun W => W.Nonempty ∧ W ≠ univ
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hne01 : v1 ≠ v0 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hsing_ne : ({v0} : Finset (Fin n)) ≠ univ := by
    intro h
    have hv1 : v1 ∈ ({v0} : Finset (Fin n)) := h ▸ mem_univ v1
    exact hne01 (mem_singleton.mp hv1)
  have hcne : cuts.Nonempty := ⟨{v0}, by simp [cuts, hsing_ne]⟩
  rw [dite_eq_left hcne]
  obtain ⟨U, hUmem, hUeq⟩ :=
    exists_mem_eq_inf' hcne (@inCut (Fin n) _ _ G (Classical.decRel G.Adj))
  simp only [cuts, mem_filter, mem_univ, true_and] at hUmem
  refine ⟨U, hUmem.1, hUmem.2, ?_⟩
  convert hUeq.symm

/-- Unit-capacity flow network on `Fin n` with source `src` and sink `snk` for `G`. -/
def unitFlowNetwork (G : Digraph (Fin n)) [DecidableRel G.Adj] (src snk : Fin n) :
    Network (Fin n) where
  cap u v := if G.Adj u v then 1 else 0
  s := src
  t := snk

private theorem unitFlowNetwork_cutCapacity (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (src snk : Fin n) (C : Finset (Fin n)) :
    (unitFlowNetwork G src snk).cutCapacity C = inCut G Cᶜ := by
  rw [Network.cutCapacity, inCut_eq_sum]
  have hcc : Cᶜᶜ = C := compl_compl C
  rw [hcc]
  refine sum_congr rfl fun u _ => ?_
  have hsdiff : univ \ C = Cᶜ := by ext v; simp
  rw [hsdiff]
  rfl

/-- Executable polynomial-time `s,t`-min-cut solver using `edmondsKarpDense` on
`unitFlowNetwork G t s`. -/
def stMinCutAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) : ℕ :=
  if s = t then 0
  else (unitFlowNetwork G t s).cutCapacity (edmondsKarpDense (unitFlowNetwork G t s)).cut

theorem stMinCutAlg_eq (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) :
    stMinCutAlg G s t = stMinCut G s t := by
  by_cases hst : s = t
  · subst hst
    simp [stMinCutAlg, stMinCut]
  · simp only [stMinCutAlg, hst, ↓reduceIte]
    have hts : (unitFlowNetwork G t s).s ≠ (unitFlowNetwork G t s).t := Ne.symm hst
    have hmin := (edmondsKarpDense_correct (N := unitFlowNetwork G t s) hts).2.1
    set C := (edmondsKarpDense (unitFlowNetwork G t s)).cut
    have hC_cut : t ∈ C ∧ s ∉ C := hmin.1
    have hle1 : stMinCut G s t ≤ (unitFlowNetwork G t s).cutCapacity C := by
      rw [unitFlowNetwork_cutCapacity]
      exact stMinCut_le (by simp [hC_cut.2]) (by simp [hC_cut.1])
    obtain ⟨U, hsU, htU, hUeq⟩ := exists_stMinCut_eq (G := G) hst
    have hle2 : (unitFlowNetwork G t s).cutCapacity C ≤ stMinCut G s t := by
      rw [← hUeq]
      have hUc : (unitFlowNetwork G t s).IsCut Uᶜ :=
        ⟨by simpa [unitFlowNetwork] using htU, by simpa [unitFlowNetwork] using hsU⟩
      have hle := hmin.2 Uᶜ hUc
      rw [unitFlowNetwork_cutCapacity G t s Uᶜ, compl_compl] at hle
      exact hle
    exact le_antisymm hle2 hle1

/-- Polynomial augmentation bound for `stMinCutAlg`: at most `n * edgeCount G` (and hence at most
`n³`) Edmonds–Karp shortest-path augmentations. -/
theorem stMinCutAlg_augmentations_le (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) :
    (edmondsKarpDense (unitFlowNetwork G t s)).augmentations ≤ n * edgeCount G := by
  by_cases hst : s = t
  · subst hst
    simp [edmondsKarpDense, edmondsKarp, unitFlowNetwork]
  · have hts : (unitFlowNetwork G t s).s ≠ (unitFlowNetwork G t s).t := Ne.symm hst
    have h1 := (edmondsKarpDense_correct (N := unitFlowNetwork G t s) hts).2.2.2.2.2
    have hpos : (unitFlowNetwork G t s).posArcs ⊆ arcFinset G := by
      intro e he
      rw [mem_arcFinset]
      have hcap : 0 < (unitFlowNetwork G t s).cap e.1 e.2 :=
        (Finset.mem_filter.mp (he : e ∈ Finset.univ.filter _)).2.2
      simp only [unitFlowNetwork] at hcap
      split_ifs at hcap with hadj
      · exact hadj
      · omega
    have h2 : (unitFlowNetwork G t s).posArcs.card ≤ edgeCount G :=
      (card_le_card hpos).trans_eq (card_arcFinset G)
    exact h1.trans (Nat.mul_le_mul_left n h2)

/-- Executable polynomial-time global directed minimum cut solver using `2 * (n - 1)` calls to
`edmondsKarpDense` (`stMinCutAlg`). -/
def globalMinCutAlg (G : Digraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  if hn : 2 ≤ n then
    let v0 : Fin n := ⟨0, by omega⟩
    let others := (List.finRange n).filter fun u => decide (u ≠ v0)
    others.foldl (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) (n * n)
  else 0

theorem globalMinCutAlg_eq (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    globalMinCutAlg G = globalMinCut G := by
  by_cases hn : 2 ≤ n
  · simp only [globalMinCutAlg, hn, ↓reduceDIte]
    let v0 : Fin n := ⟨0, by omega⟩
    let others := (List.finRange n).filter fun u => decide (u ≠ v0)
    have hfold : ∀ (l : List (Fin n)) (init : ℕ),
        (l.foldl (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) init) ≤
          init ∧
        (∀ u ∈ l,
          l.foldl (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) init ≤
            min (stMinCutAlg G v0 u) (stMinCutAlg G u v0)) ∧
        (l.foldl (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) init =
            init ∨
          ∃ u ∈ l,
            l.foldl (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) init =
              min (stMinCutAlg G v0 u) (stMinCutAlg G u v0)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons]
        have hrec := ih (min init (min (stMinCutAlg G v0 a) (stMinCutAlg G a v0)))
        refine ⟨hrec.1.trans (Nat.min_le_left _ _), fun u hu => ?_, ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hmem
          · exact hrec.1.trans (Nat.min_le_right _ _)
          · exact hrec.2.1 u hmem
        · rcases hrec.2.2 with heq | ⟨u, hu, heq⟩
          · rcases min_choice init (min (stMinCutAlg G v0 a) (stMinCutAlg G a v0)) with hm | hm
            · left; rw [heq, hm]
            · right; exact ⟨a, List.mem_cons_self, by rw [heq, hm]⟩
          · right; exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
    have hf := hfold others (n * n)
    set val := others.foldl
      (fun acc u => min acc (min (stMinCutAlg G v0 u) (stMinCutAlg G u v0))) (n * n)
    have hle1 : val ≤ globalMinCut G := by
      obtain ⟨U, hUne, hUprop, hUeq⟩ := exists_globalMinCut_eq (G := G) hn
      rw [← hUeq]
      by_cases hv0 : v0 ∈ U
      · have hex : ∃ u : Fin n, u ∉ U := by
          by_contra hall; push Not at hall
          exact hUprop (eq_univ_iff_forall.mpr hall)
        rcases hex with ⟨u, hu⟩
        have hne : u ≠ v0 := fun h => hu (h ▸ hv0)
        have hmem : u ∈ others := by simp [others, hne]
        have h1 := (hf.2.1 u hmem).trans (Nat.min_le_left _ _)
        rw [stMinCutAlg_eq] at h1
        exact h1.trans (stMinCut_le hv0 hu)
      · obtain ⟨u, hu⟩ := hUne
        have hne : u ≠ v0 := fun h => hv0 (h ▸ hu)
        have hmem : u ∈ others := by simp [others, hne]
        have h1 := (hf.2.1 u hmem).trans (Nat.min_le_right _ _)
        rw [stMinCutAlg_eq] at h1
        exact h1.trans (stMinCut_le hu hv0)
    have hle2 : globalMinCut G ≤ val := by
      have hv1_mem : (⟨1, by omega⟩ : Fin n) ∈ others := by
        simp only [others, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        intro h; have := congrArg Fin.val h; simp [v0] at this
      have hval_le_st : ∀ u ∈ others,
          globalMinCut G ≤ min (stMinCutAlg G v0 u) (stMinCutAlg G u v0) := by
        intro u hu
        have hne : u ≠ v0 := by simpa [others] using hu
        rw [stMinCutAlg_eq, stMinCutAlg_eq]
        refine le_min ?_ ?_
        · obtain ⟨U, hv0U, huU, hEq⟩ := exists_stMinCut_eq (G := G) (Ne.symm hne)
          rw [← hEq]
          exact globalMinCut_le ⟨v0, hv0U⟩ fun h => huU (h ▸ mem_univ u)
        · obtain ⟨U, huU, hv0U, hEq⟩ := exists_stMinCut_eq (G := G) hne
          rw [← hEq]
          exact globalMinCut_le ⟨u, huU⟩ fun h => hv0U (h ▸ mem_univ v0)
      rcases hf.2.2 with heq | ⟨u, hu, heq⟩
      · rw [heq]
        have hsing_ne : ({v0} : Finset (Fin n)) ≠ univ := by
          intro h
          have hv1 : (⟨1, by omega⟩ : Fin n) ∈ ({v0} : Finset (Fin n)) := h ▸ mem_univ _
          have := congrArg Fin.val (mem_singleton.mp hv1)
          simp [v0] at this
        exact (globalMinCut_le (G := G) (singleton_nonempty v0) hsing_ne).trans
          (inCut_le_sq G {v0})
      · rw [heq]; exact hval_le_st u hu
    exact le_antisymm hle1 hle2
  · simp only [globalMinCutAlg, hn, ↓reduceDIte, globalMinCut]
    have hempty : (univ.filter fun U : Finset (Fin n) => U.Nonempty ∧ U ≠ univ) = ∅ := by
      ext U
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hne hprop
      obtain ⟨u, hu⟩ := hne
      apply hprop
      ext v
      simp only [mem_univ, iff_true]
      have : v = u := Fin.ext (by omega)
      rwa [this]
    simp [hempty]

/-- Prefix of length `k` under a vertex ordering `σ : Equiv.Perm (Fin n)`:
`{ σ i | i.1 < k }`. -/
def prefixSet (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun v => (σ.symm v).1 < k

theorem prefixSet_card (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (prefixSet σ k).card = k := by
  have hbij : (prefixSet σ k).card = (univ.filter fun i : Fin n => i.1 < k).card := by
    refine card_bij (fun v _ => σ.symm v) ?_ ?_ ?_
    · intro v hv; simpa [prefixSet] using hv
    · intro v₁ _ v₂ _ h; exact σ.symm.injective h
    · intro i hi; exact ⟨σ i, by simpa [prefixSet] using hi, by simp⟩
  rw [hbij]
  have hbij2 : (univ.filter fun i : Fin n => i.1 < k).card = (range k).card := by
    refine card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simpa [mem_range] using hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hj' : j < k := mem_range.mp hj
      exact ⟨⟨j, by omega⟩, by simp [hj'], rfl⟩
  rw [hbij2, card_range]

/-- Width of a vertex ordering `σ` in `G`: maximum of `inCut G (prefixSet σ k)` over all
prefixes `k ≤ n`. -/
def orderingWidth (G : Digraph (Fin n)) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ : Finset (Fin (n + 1))).sup fun k => inCut G (prefixSet σ k.1)

/-- Cutwidth of `G`: minimum ordering width over all permutations `σ : Equiv.Perm (Fin n)`. -/
noncomputable def cutwidth (G : Digraph (Fin n)) : ℕ := by
  classical
  exact (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty
    fun σ => orderingWidth G σ

theorem cutwidth_congr {G₁ G₂ : Digraph (Fin n)}
    (h : @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
      @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj)) :
    cutwidth G₁ = cutwidth G₂ := by
  simp only [cutwidth, orderingWidth, h]

/-- `σ` is an optimal cutwidth ordering of `G` if `orderingWidth G σ = cutwidth G`. -/
def IsOptimalCutwidthOrdering (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : Prop :=
  orderingWidth G σ = cutwidth G

theorem isOptimalCutwidthOrdering_iff {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {σ : Equiv.Perm (Fin n)} :
    IsOptimalCutwidthOrdering G σ ↔ orderingWidth G σ = cutwidth G :=
  Iff.rfl

/-- Linear arrangement cost of a vertex ordering `σ` in `G`: sum of `inCut G (prefixSet σ k)` over
all prefixes `k ≤ n`. -/
def linearArrangementCost (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ k : Fin (n + 1), inCut G (prefixSet σ k.1)

/-- Optimal Linear Arrangement (OLA) value of `G`: minimum `linearArrangementCost` over all
permutations `σ : Equiv.Perm (Fin n)`. -/
noncomputable def olaValue (G : Digraph (Fin n)) : ℕ := by
  classical
  exact (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty
    fun σ => linearArrangementCost G σ

theorem olaValue_congr {G₁ G₂ : Digraph (Fin n)}
    (h : @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
      @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj)) :
    olaValue G₁ = olaValue G₂ := by
  simp only [olaValue, linearArrangementCost, h]

/-- `σ` is an Optimal Linear Arrangement (OLA) of `G` if
`linearArrangementCost G σ = olaValue G`. -/
def IsOLA (G : Digraph (Fin n)) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) : Prop :=
  linearArrangementCost G σ = olaValue G

theorem isOLA_iff {G : Digraph (Fin n)} [DecidableRel G.Adj] {σ : Equiv.Perm (Fin n)} :
    IsOLA G σ ↔ linearArrangementCost G σ = olaValue G :=
  Iff.rfl

theorem cutwidth_le_orderingWidth (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : cutwidth G ≤ orderingWidth G σ := by
  classical
  simp only [cutwidth]
  have h := inf'_le (f := fun τ => @orderingWidth n G (Classical.decRel G.Adj) τ) (mem_univ σ)
  convert h

theorem exists_isOptimalCutwidthOrdering (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ∃ σ : Equiv.Perm (Fin n), IsOptimalCutwidthOrdering G σ := by
  classical
  obtain ⟨σ, _, hσ⟩ := exists_mem_eq_inf' (univ_nonempty (α := Equiv.Perm (Fin n)))
    (fun τ => @orderingWidth n G (Classical.decRel G.Adj) τ)
  refine ⟨σ, ?_⟩
  simp only [IsOptimalCutwidthOrdering, cutwidth]
  convert hσ.symm

theorem olaValue_le_linearArrangementCost (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : olaValue G ≤ linearArrangementCost G σ := by
  classical
  simp only [olaValue]
  have h := inf'_le (f := fun τ => @linearArrangementCost n G (Classical.decRel G.Adj) τ)
    (mem_univ σ)
  convert h

theorem exists_isOLA (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ∃ σ : Equiv.Perm (Fin n), IsOLA G σ := by
  classical
  obtain ⟨σ, _, hσ⟩ := exists_mem_eq_inf' (univ_nonempty (α := Equiv.Perm (Fin n)))
    (fun τ => @linearArrangementCost n G (Classical.decRel G.Adj) τ)
  refine ⟨σ, ?_⟩
  simp only [IsOLA, olaValue]
  convert hσ.symm

private theorem fin_sup_eq_zero_iff {m : ℕ} (f : Fin m → ℕ) :
    (univ : Finset (Fin m)).sup f = 0 ↔ ∀ k, f k = 0 := by
  constructor
  · intro h k
    exact Nat.le_zero.mp (h ▸ Finset.le_sup (f := f) (mem_univ k))
  · intro h
    exact Nat.le_zero.mp (Finset.sup_le fun k _ => by rw [h k])

/-- For any loopless digraph `G`, `orderingWidth G σ = 0 ↔ IsTopologicalOrdering G σ`. -/
theorem orderingWidth_eq_zero_iff (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (σ : Equiv.Perm (Fin n)) :
    orderingWidth G σ = 0 ↔ IsTopologicalOrdering G σ := by
  rw [orderingWidth, fin_sup_eq_zero_iff]
  constructor
  · intro h0 u v huv
    have hk : (σ.symm v).1 + 1 < n + 1 := by omega
    have hcut := h0 ⟨(σ.symm v).1 + 1, hk⟩
    rw [inCut_eq_sum] at hcut
    by_contra hnot
    push Not at hnot
    have hne : u ≠ v := fun h => by subst h; exact hG.irrefl u huv
    have hgt : (σ.symm v).1 < (σ.symm u).1 :=
      lt_of_le_of_ne hnot (fun h => hne (σ.symm.injective (Fin.ext h.symm)))
    have hu_out : u ∈ (prefixSet σ ((σ.symm v).1 + 1))ᶜ := by
      simp only [mem_compl, prefixSet, mem_filter, mem_univ, true_and, not_lt]
      omega
    have hv_in : v ∈ prefixSet σ ((σ.symm v).1 + 1) := by
      simp only [prefixSet, mem_filter, mem_univ, true_and]
      omega
    have hpos : 1 ≤ ∑ a ∈ (prefixSet σ ((σ.symm v).1 + 1))ᶜ,
        ∑ b ∈ prefixSet σ ((σ.symm v).1 + 1), if G.Adj a b then (1 : ℕ) else 0 := by
      have h1 : (1 : ℕ) ≤ ∑ b ∈ prefixSet σ ((σ.symm v).1 + 1), if G.Adj u b then 1 else 0 := by
        have := single_le_sum (f := fun b => if G.Adj u b then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hv_in
        simpa [huv] using this
      have h2 := single_le_sum
        (f := fun a => ∑ b ∈ prefixSet σ ((σ.symm v).1 + 1), if G.Adj a b then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hu_out
      exact h1.trans h2
    dsimp only at hcut
    omega
  · intro htopo k
    rw [inCut_eq_sum]
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    simp only [mem_compl, prefixSet, mem_filter, mem_univ, true_and, not_lt] at hu hv
    by_cases hadj : G.Adj u v
    · have hlt := htopo u v hadj
      change (σ.symm u).1 < (σ.symm v).1 at hlt
      omega
    · simp [hadj]

/-- For any loopless digraph `G`, `linearArrangementCost G σ = 0 ↔ IsTopologicalOrdering G σ`. -/
theorem linearArrangementCost_eq_zero_iff (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (σ : Equiv.Perm (Fin n)) :
    linearArrangementCost G σ = 0 ↔ IsTopologicalOrdering G σ := by
  rw [← orderingWidth_eq_zero_iff G hG σ, linearArrangementCost, orderingWidth, fin_sup_eq_zero_iff]
  simp only [sum_eq_zero_iff, mem_univ, true_implies]

/-- For any loopless digraph `G`, `cutwidth G = 0 ↔ IsAcyclic G`. -/
theorem cutwidth_eq_zero_iff (G : Digraph (Fin n)) (hG : IsLoopless G) :
    cutwidth G = 0 ↔ IsAcyclic G := by
  classical
  constructor
  · intro h0
    obtain ⟨σ, hσ⟩ := exists_isOptimalCutwidthOrdering G
    have htopo : IsTopologicalOrdering G σ :=
      (orderingWidth_eq_zero_iff G hG σ).mp (hσ.trans h0)
    rw [isAcyclic_iff]
    intro v hcyc
    have hinc : ∀ a b, Relation.TransGen G.Adj a b → σ.symm a < σ.symm b := by
      intro a b hab
      induction hab with
      | single h => exact htopo _ _ h
      | tail _ hbc ih => exact ih.trans (htopo _ _ hbc)
    exact lt_irrefl _ (hinc v v hcyc)
  · intro hacyc
    have hsome := (topologicalSortAlg_spec G).2.mpr hacyc
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
    have htopo := ((topologicalSortAlg_spec G).1 σ hσ).2
    have hw0 : orderingWidth G σ = 0 := (orderingWidth_eq_zero_iff G hG σ).mpr htopo
    have hle := cutwidth_le_orderingWidth G σ
    omega

/-- For any loopless digraph `G`, `olaValue G = 0 ↔ IsAcyclic G`. -/
theorem olaValue_eq_zero_iff (G : Digraph (Fin n)) (hG : IsLoopless G) :
    olaValue G = 0 ↔ IsAcyclic G := by
  classical
  constructor
  · intro h0
    obtain ⟨σ, hσ⟩ := exists_isOLA G
    have htopo : IsTopologicalOrdering G σ :=
      (linearArrangementCost_eq_zero_iff G hG σ).mp (hσ.trans h0)
    rw [isAcyclic_iff]
    intro v hcyc
    have hinc : ∀ a b, Relation.TransGen G.Adj a b → σ.symm a < σ.symm b := by
      intro a b hab
      induction hab with
      | single h => exact htopo _ _ h
      | tail _ hbc ih => exact ih.trans (htopo _ _ hbc)
    exact lt_irrefl _ (hinc v v hcyc)
  · intro hacyc
    have hsome := (topologicalSortAlg_spec G).2.mpr hacyc
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
    have htopo := ((topologicalSortAlg_spec G).1 σ hσ).2
    have hc0 : linearArrangementCost G σ = 0 :=
      (linearArrangementCost_eq_zero_iff G hG σ).mpr htopo
    have hle := olaValue_le_linearArrangementCost G σ
    omega

/-- For any digraph `G` with `2 ≤ n`, `0 < globalMinCut G ↔ IsStronglyConnected G`. -/
theorem globalMinCut_pos_iff (G : Digraph (Fin n)) (hn : 2 ≤ n) :
    0 < globalMinCut G ↔ IsStronglyConnected G := by
  classical
  constructor
  · intro hpos u v
    by_contra hnot
    let R : Finset (Fin n) := univ.filter fun w => stReachableAlg G u w = true
    have huR : u ∈ R := by
      simp [R, stReachableAlg_eq_true_iff, stReachable, Relation.ReflTransGen.refl]
    have hvR : v ∉ R := by
      simp [R, stReachableAlg_eq_true_iff, hnot]
    have hne : Rᶜ.Nonempty := ⟨v, by simp [hvR]⟩
    have hprop : Rᶜ ≠ univ := by intro h; exact (by simp [huR] : u ∉ Rᶜ) (h ▸ mem_univ u)
    have hcut0 : inCut G Rᶜ = 0 := by
      rw [inCut_eq_sum]
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      simp only [compl_compl, mem_compl] at ha hb
      by_cases hab : G.Adj a b
      · exfalso
        apply hb
        simp only [R, mem_filter, mem_univ, true_and, stReachableAlg_eq_true_iff] at ha ⊢
        exact ha.tail hab
      · simp [hab]
    have hle := globalMinCut_le (G := G) hne hprop
    omega
  · intro hsc
    obtain ⟨U, hUne, hUprop, hUeq⟩ := exists_globalMinCut_eq (G := G) hn
    rw [← hUeq]
    obtain ⟨v, hvU⟩ := hUne
    have hex : ∃ u : Fin n, u ∉ U := by
      by_contra hall; push Not at hall
      exact hUprop (eq_univ_iff_forall.mpr hall)
    obtain ⟨u, huU⟩ := hex
    have hreach : Relation.ReflTransGen G.Adj u v := hsc u v
    have hcross : ∀ a b, Relation.ReflTransGen G.Adj a b → a ∉ U → b ∈ U →
        ∃ x y : Fin n, x ∉ U ∧ y ∈ U ∧ G.Adj x y := by
      intro a b hab
      induction hab with
      | refl => intro h1 h2; exact absurd h2 h1
      | @tail c d _ hcd ih =>
        intro ha hd
        by_cases hc : c ∈ U
        · exact ih ha hc
        · exact ⟨c, d, hc, hd, hcd⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hcross u v hreach huU hvU
    rw [inCut_eq_sum]
    have h1 : (1 : ℕ) ≤ ∑ b ∈ U, if G.Adj x b then 1 else 0 := by
      have := single_le_sum (f := fun b => if G.Adj x b then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hy
      simpa [hxy] using this
    have h2 := single_le_sum
      (f := fun a => ∑ b ∈ U, if G.Adj a b then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx)
    exact lt_of_lt_of_le (by omega) (h1.trans h2)

/-- For any digraph `G` and `s ≠ t`, `0 < stMinCut G s t ↔ stReachable G t s`. -/
theorem stMinCut_pos_iff (G : Digraph (Fin n)) {s t : Fin n} (hst : s ≠ t) :
    0 < stMinCut G s t ↔ stReachable G t s := by
  classical
  constructor
  · intro hpos
    by_contra hnot
    let R : Finset (Fin n) := univ.filter fun w => stReachableAlg G t w = true
    have htR : t ∈ R := by
      simp [R, stReachableAlg_eq_true_iff, stReachable, Relation.ReflTransGen.refl]
    have hsR : s ∉ R := by simp [R, stReachableAlg_eq_true_iff, hnot]
    have hcut0 : inCut G Rᶜ = 0 := by
      rw [inCut_eq_sum]
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      simp only [compl_compl, mem_compl] at ha hb
      by_cases hab : G.Adj a b
      · exfalso
        apply hb
        simp only [R, mem_filter, mem_univ, true_and, stReachableAlg_eq_true_iff] at ha ⊢
        exact ha.tail hab
      · simp [hab]
    have hle := stMinCut_le (G := G) (s := s) (t := t) (U := Rᶜ) (by simp [hsR]) (by simp [htR])
    omega
  · intro hreach
    obtain ⟨U, hsU, htU, hUeq⟩ := exists_stMinCut_eq (G := G) hst
    rw [← hUeq]
    have hcross : ∀ a b, Relation.ReflTransGen G.Adj a b → a ∉ U → b ∈ U →
        ∃ x y : Fin n, x ∉ U ∧ y ∈ U ∧ G.Adj x y := by
      intro a b hab
      induction hab with
      | refl => intro h1 h2; exact absurd h2 h1
      | @tail c d _ hcd ih =>
        intro ha hd
        by_cases hc : c ∈ U
        · exact ih ha hc
        · exact ⟨c, d, hc, hd, hcd⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hcross t s hreach htU hsU
    rw [inCut_eq_sum]
    have h1 : (1 : ℕ) ≤ ∑ b ∈ U, if G.Adj x b then 1 else 0 := by
      have := single_le_sum (f := fun b => if G.Adj x b then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hy
      simpa [hxy] using this
    have h2 := single_le_sum
      (f := fun a => ∑ b ∈ U, if G.Adj a b then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx)
    exact lt_of_lt_of_le (by omega) (h1.trans h2)

end CutAndOrderingDefs

section TournamentIndegreeSorting

variable {n : ℕ}

/-- Sort `Fin n` in non-decreasing order of `d : Fin n → ℕ` (breaking ties by vertex index). -/
def sortListByScore (d : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).mergeSort fun u v => decide (d u < d v ∨ (d u = d v ∧ u.1 ≤ v.1))

private theorem sortListByScore_perm (d : Fin n → ℕ) :
    (sortListByScore d).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

private theorem sortListByScore_nodup (d : Fin n → ℕ) : (sortListByScore d).Nodup :=
  (sortListByScore_perm d).nodup_iff.mpr (List.nodup_finRange n)

private theorem sortListByScore_mem (d : Fin n → ℕ) (v : Fin n) : v ∈ sortListByScore d :=
  (sortListByScore_perm d).mem_iff.mpr (List.mem_finRange v)

private theorem sortListByScore_pairwise (d : Fin n → ℕ) :
    (sortListByScore d).Pairwise fun u v => d u ≤ d v := by
  have hp := List.pairwise_mergeSort
    (le := fun u v : Fin n => decide (d u < d v ∨ (d u = d v ∧ u.1 ≤ v.1)))
    (l := List.finRange n)
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
  exact hp.imp fun h => by
    have h' := of_decide_eq_true h
    omega

/-- Permutation sorting vertices in non-decreasing order of `inDeg T` (computable in `O(n log n)`
comparisons once `inDeg T` is known). -/
def sortByInDeg (T : Digraph (Fin n)) [DecidableRel T.Adj] : Equiv.Perm (Fin n) :=
  permOfNodupList (sortListByScore (inDeg T))
    (sortListByScore_nodup (inDeg T)) (sortListByScore_mem (inDeg T))

theorem sortByInDeg_congr {T₁ T₂ : Digraph (Fin n)} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h : inDeg T₁ = inDeg T₂) : sortByInDeg T₁ = sortByInDeg T₂ := by
  simp only [sortByInDeg, h]

theorem sortByInDeg_mono (T : Digraph (Fin n)) [DecidableRel T.Adj] {i j : Fin n} (hij : i ≤ j) :
    inDeg T (sortByInDeg T i) ≤ inDeg T (sortByInDeg T j) := by
  by_cases hEq : i = j
  · subst hEq; exact le_rfl
  · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h => hEq (Fin.ext h))
    have hpw := List.pairwise_iff_getElem.mp (sortListByScore_pairwise (inDeg T))
    have hlen : (sortListByScore (inDeg T)).length = n := by
      rw [(sortListByScore_perm (inDeg T)).length_eq, List.length_finRange]
    exact hpw i.1 j.1 (by omega) (by omega) hlt

private theorem sum_prefixSet_sortByInDeg_le (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (k : ℕ) (U : Finset (Fin n)) (hcard : U.card = (prefixSet (sortByInDeg T) k).card) :
    ∑ v ∈ prefixSet (sortByInDeg T) k, inDeg T v ≤ ∑ v ∈ U, inDeg T v := by
  let P := prefixSet (sortByInDeg T) k
  have hcardP : U.card = P.card := hcard
  have hcard_diff : (P \ U).card = (U \ P).card := by
    have h1 := card_sdiff_add_card_inter P U
    have h2 := card_sdiff_add_card_inter U P
    rw [inter_comm] at h2
    omega
  have hle_cross : ∀ a ∈ P \ U, ∀ b ∈ U \ P, inDeg T a ≤ inDeg T b := by
    intro a ha b hb
    have haP : a ∈ P := (mem_sdiff.mp ha).1
    have hbP : b ∉ P := (mem_sdiff.mp hb).2
    simp only [P, prefixSet, mem_filter, mem_univ, true_and, not_lt] at haP hbP
    have hle : (sortByInDeg T).symm a ≤ (sortByInDeg T).symm b := by
      change ((sortByInDeg T).symm a).1 ≤ ((sortByInDeg T).symm b).1
      omega
    have hm := sortByInDeg_mono T hle
    simpa using hm
  have hsdiff_le : ∑ a ∈ P \ U, inDeg T a ≤ ∑ b ∈ U \ P, inDeg T b := by
    by_cases hempty : (P \ U).Nonempty
    · obtain ⟨a_max, ha_mem, ha_max⟩ := exists_max_image (P \ U) (inDeg T) hempty
      have h1 : ∑ a ∈ P \ U, inDeg T a ≤ (P \ U).card * inDeg T a_max := by
        calc ∑ a ∈ P \ U, inDeg T a
            ≤ ∑ _a ∈ P \ U, inDeg T a_max := sum_le_sum fun a ha => ha_max a ha
          _ = (P \ U).card * inDeg T a_max := by simp
      have h2 : (U \ P).card * inDeg T a_max ≤ ∑ b ∈ U \ P, inDeg T b := by
        calc (U \ P).card * inDeg T a_max
            = ∑ _b ∈ U \ P, inDeg T a_max := by simp
          _ ≤ ∑ b ∈ U \ P, inDeg T b := sum_le_sum fun b hb => hle_cross a_max ha_mem b hb
      rw [hcard_diff] at h1
      exact h1.trans h2
    · rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty]
      exact Nat.zero_le _
  have hP_split : ∑ v ∈ P, inDeg T v =
      (∑ v ∈ P \ U, inDeg T v) + ∑ v ∈ P ∩ U, inDeg T v := by
    rw [← sum_union (disjoint_sdiff_inter P U), sdiff_union_inter]
  have hU_split : ∑ v ∈ U, inDeg T v =
      (∑ v ∈ U \ P, inDeg T v) + ∑ v ∈ U ∩ P, inDeg T v := by
    rw [← sum_union (disjoint_sdiff_inter U P), sdiff_union_inter]
  rw [hP_split, hU_split, inter_comm U P]
  omega

/-- Pointwise prefix-cut optimality on tournaments: sorting by non-decreasing indegree minimizes
`inCut T (prefixSet σ k)` simultaneously for *every* `k ≤ n`. -/
theorem inCut_prefixSet_sortByInDeg_le (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    inCut T (prefixSet (sortByInDeg T) k) ≤ inCut T (prefixSet σ k) := by
  have h1 := tournament_two_mul_inCut_add T hT (prefixSet (sortByInDeg T) k)
  have h2 := tournament_two_mul_inCut_add T hT (prefixSet σ k)
  have hc1 := prefixSet_card (sortByInDeg T) hk
  have hc2 := prefixSet_card σ hk
  have hsum := sum_prefixSet_sortByInDeg_le T k (prefixSet σ k) (hc2.trans hc1.symm)
  rw [hc1] at h1
  rw [hc2] at h2
  omega

/-- On every tournament `T`, sorting by non-decreasing indegree yields an optimal cutwidth
ordering (Fradkin 2011; cited in Section 1 of `arXiv:2607.15260v1`). -/
theorem sortByInDeg_isOptimalCutwidthOrdering (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) : IsOptimalCutwidthOrdering T (sortByInDeg T) := by
  rw [IsOptimalCutwidthOrdering]
  refine le_antisymm ?_ (cutwidth_le_orderingWidth T (sortByInDeg T))
  obtain ⟨σ, hσ⟩ := exists_isOptimalCutwidthOrdering T
  rw [← hσ, orderingWidth, orderingWidth]
  refine Finset.sup_le fun k _ => ?_
  have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
  exact (inCut_prefixSet_sortByInDeg_le T hT σ hk).trans
    (Finset.le_sup (f := fun j : Fin (n + 1) => inCut T (prefixSet σ j.1)) (mem_univ k))

/-- On every tournament `T`, sorting by non-decreasing indegree yields an Optimal Linear
Arrangement (Barbero–Paul–Pilipczuk, ICALP'17; cited in Section 1 of `arXiv:2607.15260v1`). -/
theorem sortByInDeg_isOLA (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) : IsOLA T (sortByInDeg T) := by
  rw [IsOLA]
  refine le_antisymm ?_ (olaValue_le_linearArrangementCost T (sortByInDeg T))
  obtain ⟨σ, hσ⟩ := exists_isOLA T
  rw [← hσ, linearArrangementCost, linearArrangementCost]
  exact sum_le_sum fun k _ => inCut_prefixSet_sortByInDeg_le T hT σ (Nat.le_of_lt_succ k.2)

end TournamentIndegreeSorting

section WordRAMComplexity

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp

/-- CSR graph representation of a finite decidable digraph `G` on `Fin n`. -/
def toCSRGraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Cslib.Algorithms.WordRAM.DFS.Graph :=
  ⟨n, adjList G⟩

theorem toCSRGraph_m_eq_edgeCount {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (toCSRGraph G).m = edgeCount G := by
  rw [Cslib.Algorithms.WordRAM.DFS.Graph.m, toCSRGraph, csrOffset_eq_outDegreeSum,
    outDegreeSum, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange,
    ← sum_outDeg_eq_edgeCount G]
  refine sum_congr rfl fun u _ => ?_
  dsimp only [adjList]
  rw [outDeg_eq_card_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp

/-- **Linear-time topological sort on the Word-RAM**: `topoProgram` computes
`topoWords (toCSRGraph G)` (reverse DFS finishing order, matching `topologicalSortAlg` iff `G`
is acyclic) in at most `128 * (n + edgeCount G + 1)` instructions at every fitting word width. -/
theorem topoSort_wordRAM_lineartime {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {w : ℕ} (hfit : Fits w (toCSRGraph G).wordBound) :
    ∃ steps, ExecutesList w topoProgram (.init (toCSRGraph G).encodeCSR)
      (topoWords (toCSRGraph G)) steps ∧ steps ≤ 128 * (n + edgeCount G + 1) := by
  have hspec := computesListInTime_topoProgram (toCSRGraph G) w hfit
    ((toCSRGraph G).inputFits_encodeCSR hfit)
  dsimp only at hspec
  rwa [toCSRGraph_m_eq_edgeCount G] at hspec

/-- **Linear-time Kosaraju SCC decomposition on the Word-RAM**: `sccProgram` computes
`sccWords (toCSRGraph G)` (the condensation component indices of `sccDecompAlg G`) in at most
`256 * (n + edgeCount G + 1)` instructions at every fitting word width. -/
theorem scc_wordRAM_lineartime {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {w : ℕ} (hfit : Fits w (toCSRGraph G).wordBound) :
    ∃ steps, ExecutesList w sccProgram (.init (toCSRGraph G).encodeCSR)
      (sccWords (toCSRGraph G)) steps ∧ steps ≤ 256 * (n + edgeCount G + 1) := by
  have hspec := computesListInTime_sccProgram (toCSRGraph G) w hfit
    ((toCSRGraph G).inputFits_encodeCSR hfit)
  dsimp only at hspec
  rwa [toCSRGraph_m_eq_edgeCount G] at hspec

/-- **Polynomial-time `s,t`-minimum cut on the Word-RAM**: one uniform flat `Basis.exact`
Word-RAM program computes `stMinCut G s t` (for `s ≠ t`) in at most `C * (n + 1) ^ 5` steps at
every fitting word width. -/
theorem stMinCut_wordRAM_polytime :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        s ≠ t → Fits w (ekWorkspace n) → Fits w (ekBound n 1) →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeFlowInput (unitFlowNetwork G t s))) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          res = stMinCut G s t := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_edmondsKarp_program
  refine ⟨R, C, pc, hC, prog, fun {n} G _ s t w hst hw1 hw2 => ?_⟩
  have hts : (unitFlowNetwork G t s).s ≠ (unitFlowNetwork G t s).t := Ne.symm hst
  have hcap : ∀ u v : Fin n, (unitFlowNetwork G t s).cap u v ≤ 1 := fun u v => by
    simp [unitFlowNetwork]; split_ifs <;> omega
  obtain ⟨y, steps, res, f, hruns, hhalt, hsteps, _, _, hmin, _, _, hres⟩ :=
    hprog (unitFlowNetwork G t s) 1 w hts hcap hw1 hw2
  refine ⟨y, steps, res, hruns, hhalt, hsteps, ?_⟩
  rw [hres]
  set C_cut : Finset (Fin n) := univ.filter fun x => y.mem (ekCutAddr n x.1) < n
  have hC_cut : t ∈ C_cut ∧ s ∉ C_cut := hmin.1
  have hle1 : stMinCut G s t ≤ (unitFlowNetwork G t s).cutCapacity C_cut := by
    rw [unitFlowNetwork_cutCapacity]
    exact stMinCut_le (by simp [hC_cut.2]) (by simp [hC_cut.1])
  obtain ⟨U, hsU, htU, hUeq⟩ := exists_stMinCut_eq (G := G) hst
  have hle2 : (unitFlowNetwork G t s).cutCapacity C_cut ≤ stMinCut G s t := by
    rw [← hUeq]
    have hUc : (unitFlowNetwork G t s).IsCut Uᶜ :=
      ⟨by simpa [unitFlowNetwork] using htU, by simpa [unitFlowNetwork] using hsU⟩
    have hle := hmin.2 Uᶜ hUc
    rw [unitFlowNetwork_cutCapacity G t s Uᶜ, compl_compl] at hle
    exact hle
  exact le_antisymm hle2 hle1

end WordRAMComplexity

attribute [nolint defsWithUnderscore] IsAcyclic IsOLA IsOptimalCutwidthOrdering IsStronglyConnected
  IsTopologicalOrdering adjList cutwidth globalMinCut globalMinCutAlg isAcyclicAlg
  isStronglyConnectedAlg linearArrangementCost olaValue orderingWidth permOfNodupList prefixSet
  sccClass sccCondensationGraph sccDecompAlg sccPartition sccRel sortByInDeg sortListByScore
  stMinCut stMinCutAlg stReachable stReachableAlg toCSRGraph topologicalSortAlg
  topologicalSortListAlg unitFlowNetwork

end Papers.arxiv_2607_15260
