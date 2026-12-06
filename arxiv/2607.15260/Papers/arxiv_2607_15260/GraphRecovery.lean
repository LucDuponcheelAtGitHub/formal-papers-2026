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

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_15260.Defs
import Batteries.Tactic.Lint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Cut-Query Graph and Digraph-Skeleton Recovery

This module proves **Fact 2.2** (`fact:graph-req-cq`) from Section 2.2 (`sec:tools`) and the
directed cut-query skeleton recovery primitives used in Corollaries 1.5 and 1.6 of
Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`), completely
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_15260.simpleUndirCut`, `simpleEdgeCount`, `crossEdges`: undirected cut
  value, edge count, and cross-cut count for `SimpleGraph (Fin n)`.
* `Papers.arxiv_2607_15260.recoverSimpleGraphDense`, `recoverSimpleGraph`: deterministic
  cut-query algorithms (`Cslib.FreeM (ValueQuery (Fin n) ℕ)`) recovering any simple undirected
  graph on `Fin n` with `m` edges in `O(min ((m + 1) * log n, n²))` cut queries.
* `Papers.arxiv_2607_15260.recoverSkeletonAndInDeg`: deterministic directed cut-query algorithm
  recovering both `skeleton G` and `inDeg G` for any loopless digraph `G` in `O(n²)` queries.
* `Papers.arxiv_2607_15260.missingEdgesGraph`, `simComplementCut`: simulation of undirected
  cut queries on the missing-edge graph of a `k`-close-to-tournament digraph using `2` directed
  cut queries per simulated query.

## Main results

* `Papers.arxiv_2607_15260.undirected_graph_recovery_fact`: **Fact 2.2** (`fact:graph-req-cq`),
  proving deterministic `O(min ((m + 1) * log n, n²))`-query undirected graph recovery via cut
  queries.
* `Papers.arxiv_2607_15260.undirected_graph_recovery_sparse_bound`,
  `undirected_graph_recovery_dense_bound`: clean sparse and dense query-complexity bounds.
* `Papers.arxiv_2607_15260.recoverSkeletonAndInDeg_spec`: exact recovery of
  `(skeleton G, inDeg G)` in at most `2 * n + 2 * n²` directed cut queries.
* `Papers.arxiv_2607_15260.simComplementCut_spec`: exact simulation of any undirected cut-query
  algorithm on `missingEdgesGraph G` via directed cut queries on `G` with `2×` query overhead.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open Cslib Cslib.Query


section UndirectedGraphRecovery

/-- Undirected cut size of `U` in a simple graph `H : SimpleGraph (Fin n)`. -/
def simpleUndirCut {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) : ℕ :=
  (skeletonOfSimpleGraph H).undirCut U

/-- Number of edges in `H` crossing between disjoint vertex sets `A` and `B`. -/
def crossEdges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, if H.Adj u v then 1 else 0

/-- Number of undirected edges of `H : SimpleGraph (Fin n)`. -/
def simpleEdgeCount {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : ℕ :=
  (skeletonOfSimpleGraph H).edgeCount

theorem simpleEdgeCount_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    simpleEdgeCount H = (skeletonOfSimpleGraph H).edgeCount := by rfl

theorem simpleUndirCut_add_sub {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    simpleUndirCut H A + simpleUndirCut H B =
      simpleUndirCut H (A ∪ B) + 2 * crossEdges H A B := by
  simp only [simpleUndirCut, Skeleton.undirCut_eq_sum, skeletonOfSimpleGraph_mult, crossEdges]
  have hAc : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext x
    simp only [mem_compl, mem_union]
    constructor
    · intro hA
      by_cases hB : x ∈ B
      · exact .inl hB
      · exact .inr (by tauto)
    · rintro (hB | hAB')
      · exact disjoint_right.mp hAB hB
      · tauto
  have hBc : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext x
    simp only [mem_compl, mem_union]
    constructor
    · intro hB
      by_cases hA : x ∈ A
      · exact .inl hA
      · exact .inr (by tauto)
    · rintro (hA | hAB')
      · exact disjoint_left.mp hAB hA
      · tauto
  have hdisj1 : Disjoint B (A ∪ B)ᶜ := by
    rw [disjoint_left]; intro x hx; simp [hx]
  have hdisj2 : Disjoint A (A ∪ B)ᶜ := by
    rw [disjoint_left]; intro x hx; simp [hx]
  have hA_split :
      (∑ u ∈ A, ∑ v ∈ Aᶜ, if H.Adj u v then (1 : ℕ) else 0) =
        (∑ u ∈ A, ∑ v ∈ B, if H.Adj u v then 1 else 0) +
        (∑ u ∈ A, ∑ v ∈ (A ∪ B)ᶜ, if H.Adj u v then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [hAc, sum_union hdisj1]
  have hB_split :
      (∑ u ∈ B, ∑ v ∈ Bᶜ, if H.Adj u v then (1 : ℕ) else 0) =
        (∑ u ∈ B, ∑ v ∈ A, if H.Adj u v then 1 else 0) +
        (∑ u ∈ B, ∑ v ∈ (A ∪ B)ᶜ, if H.Adj u v then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [hBc, sum_union hdisj2]
  have hsym :
      (∑ u ∈ B, ∑ v ∈ A, if H.Adj u v then (1 : ℕ) else 0) =
        ∑ u ∈ A, ∑ v ∈ B, if H.Adj u v then 1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp [H.adj_comm]
  rw [hA_split, hB_split, hsym, sum_union hAB]
  omega

/-- Query the number of undirected edges crossing between disjoint subsets `A` and `B` using
`3` cut queries. -/
def askCross (n : ℕ) (A B : Finset (Fin n)) : FreeM (ValueQuery (Fin n) ℕ) ℕ := do
  let cA ← ValueQuery.ask A
  let cB ← ValueQuery.ask B
  let cAB ← ValueQuery.ask (A ∪ B)
  pure ((cA + cB - cAB) / 2)

theorem eval_askCross {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (askCross n A B).eval (ValueQuery.oracleOf (simpleUndirCut H)) = crossEdges H A B := by
  simp only [askCross, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
    ValueQuery.oracleOf_value]
  have h := simpleUndirCut_add_sub H hAB
  omega

theorem countQueries_askCross {n : ℕ} (oracle : {ι : Type} → ValueQuery (Fin n) ℕ ι → ι)
    (A B : Finset (Fin n)) :
    (askCross n A B).countQueries oracle = 3 := by
  simp [askCross, FreeM.countQueries_bind]

/-- Build a `SimpleGraph (Fin n)` from a finite set of unordered-pair arcs `F` (symmetricized). -/
@[expose] def graphOfEdges {n : ℕ} (F : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelGraphOfEdges {n : ℕ} (F : Finset (Fin n × Fin n)) :
    DecidableRel (graphOfEdges F).Adj := by
  intro u v
  simp only [graphOfEdges]
  infer_instance

/-- Binary search for one undiscovered edge crossing between disjoint lists `xs` and `ys`,
given already-discovered edges `F`. -/
def findCrossEdge (n : ℕ) (F : Finset (Fin n × Fin n)) :
    ℕ → List (Fin n) → List (Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Option (Fin n × Fin n))
  | 0, _, _ => pure none
  | fuel + 1, xs, ys =>
    match xs, ys with
    | [a], [b] => pure (some (a, b))
    | _, _ =>
      if xs.length ≥ ys.length then
        let k := xs.length / 2
        let xs₁ := xs.take k
        let xs₂ := xs.drop k
        do
          let total ← askCross n xs₁.toFinset ys.toFinset
          let known := crossEdges (graphOfEdges F) xs₁.toFinset ys.toFinset
          if known < total then
            findCrossEdge n F fuel xs₁ ys
          else
            findCrossEdge n F fuel xs₂ ys
      else
        let k := ys.length / 2
        let ys₁ := ys.take k
        let ys₂ := ys.drop k
        do
          let total ← askCross n xs.toFinset ys₁.toFinset
          let known := crossEdges (graphOfEdges F) xs.toFinset ys₁.toFinset
          if known < total then
            findCrossEdge n F fuel xs ys₁
          else
            findCrossEdge n F fuel xs ys₂

/-- Bit-slice `B_j = {v : Fin n | Nat.testBit v.1 j}`. -/
def bitSlice (n j : ℕ) : Finset (Fin n) :=
  univ.filter fun v : Fin n => v.1.testBit j

/-- Query all `B = Nat.clog 2 n` bit-slices once and store their cut values in a list. -/
def queryBitSlices (n : ℕ) : ℕ → FreeM (ValueQuery (Fin n) ℕ) (List ℕ)
  | 0 => pure []
  | j + 1 => do
    let rest ← queryBitSlices n j
    let c ← ValueQuery.ask (bitSlice n j)
    pure (rest ++ [c])

/-- Peeling loop: repeatedly find an active bit-slice `j < B` where `knownCut < totalCut` and
discover one new edge via `findCrossEdge`, up to `budget` edges. -/
def peelEdgesLoop (n B : ℕ) (sliceCuts : List ℕ) :
    ℕ → Finset (Fin n × Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Finset (Fin n × Fin n) × Bool)
  | 0, F =>
    let active := (List.range B).find? fun j =>
      simpleUndirCut (graphOfEdges F) (bitSlice n j) < sliceCuts.getD j 0
    pure (F, active.isNone)
  | budget + 1, F =>
    match (List.range B).find? fun j =>
        simpleUndirCut (graphOfEdges F) (bitSlice n j) < sliceCuts.getD j 0 with
    | none => pure (F, true)
    | some j => do
      let xs := (List.finRange n).filter fun v => v.1.testBit j
      let ys := (List.finRange n).filter fun v => !v.1.testBit j
      let oe ← findCrossEdge n F (2 * B + 2) xs ys
      match oe with
      | none => pure (F, false)
      | some e => peelEdgesLoop n B sliceCuts budget (insert e F)

/-- Dense deterministic recovery of a simple graph on `Fin n` using `n + n.choose 2` cut queries. -/
def querySingletons (n : ℕ) : List (Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Fin n → ℕ)
  | [] => pure (fun _ => 0)
  | v :: vs => do
    let deg ← querySingletons n vs
    let cv ← ValueQuery.ask {v}
    pure (Function.update deg v cv)

/-- Query all unordered pairs `{u, v}` with `u < v` in a list. -/
def queryPairs (n : ℕ) (deg : Fin n → ℕ) :
    List (Fin n × Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Finset (Fin n × Fin n))
  | [] => pure ∅
  | (u, v) :: rest => do
    let F ← queryPairs n deg rest
    let cuv ← ValueQuery.ask {u, v}
    if cuv < deg u + deg v then pure (insert (u, v) F) else pure F

/-- List of all strictly ordered pairs `(u, v)` with `u < v` in `Fin n`. -/
def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).filter
    fun e => decide (e.1 < e.2)

/-- Dense simple-graph recovery in at most `n + n * (n - 1) / 2` cut queries. -/
def recoverSimpleGraphDense (n : ℕ) : FreeM (ValueQuery (Fin n) ℕ) (SimpleGraph (Fin n)) := do
  let deg ← querySingletons n (List.finRange n)
  let F ← queryPairs n deg (orderedPairs n)
  pure (graphOfEdges F)

/-- Hybrid sparse-then-dense simple-graph recovery algorithm for **Fact 2.2** (`fact:graph-req-cq`):
runs bit-slice peeling up to `budget = n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1` edges, and
falls back to dense recovery if more edges remain. -/
def recoverSimpleGraph (n : ℕ) : FreeM (ValueQuery (Fin n) ℕ) (SimpleGraph (Fin n)) := do
  let B := Nat.clog 2 n
  let sliceCuts ← queryBitSlices n B
  let budget := n * n / (6 * (B + 1) + 1) + 1
  let (F, done) ← peelEdgesLoop n B sliceCuts budget ∅
  if done then
    pure (graphOfEdges F)
  else
    recoverSimpleGraphDense n

private theorem orderedPairs_mem {n : ℕ} {u v : Fin n} :
    (u, v) ∈ orderedPairs n ↔ u < v := by
  simp [orderedPairs]

private theorem orderedPairs_length_le (n : ℕ) :
    (orderedPairs n).length ≤ n * n := by
  calc (orderedPairs n).length
      ≤ ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).length :=
        List.length_filter_le _ _
    _ = n * n := by
        rw [List.length_flatMap]
        simp

private theorem querySingletons_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (vs : List (Fin n)) :
    (∀ v ∈ vs, (querySingletons n vs).eval (ValueQuery.oracleOf (simpleUndirCut H)) v =
      (skeletonOfSimpleGraph H).deg v) ∧
    (querySingletons n vs).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) = vs.length := by
  induction vs with
  | nil => simp [querySingletons, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons v rest ih =>
    simp only [querySingletons, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
      ValueQuery.oracleOf_value, FreeM.countQueries_bind, FreeM.countQueries_pure,
      ValueQuery.countQueries_ask, List.length_cons]
    refine ⟨fun w hw => ?_, by omega⟩
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp only [Function.update_self, simpleUndirCut, Skeleton.undirCut_singleton]
    · by_cases hEq : w = v
      · subst hEq
        simp only [Function.update_self, simpleUndirCut, Skeleton.undirCut_singleton]
      · rw [Function.update_of_ne hEq]
        exact ih.1 w hmem

private theorem queryPairs_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ps : List (Fin n × Fin n)) (hps : ∀ e ∈ ps, e.1 ≠ e.2) :
    (∀ e, e ∈ (queryPairs n (skeletonOfSimpleGraph H).deg ps).eval
        (ValueQuery.oracleOf (simpleUndirCut H)) ↔ e ∈ ps ∧ H.Adj e.1 e.2) ∧
    (queryPairs n (skeletonOfSimpleGraph H).deg ps).countQueries
        (ValueQuery.oracleOf (simpleUndirCut H)) = ps.length := by
  induction ps with
  | nil => simp [queryPairs, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    have huv : u ≠ v := hps (u, v) List.mem_cons_self
    have ih' := ih fun e he => hps e (List.mem_cons_of_mem _ he)
    have hpair := (skeletonOfSimpleGraph H).undirCut_pair huv
    have hlt_iff : simpleUndirCut H {u, v} < (skeletonOfSimpleGraph H).deg u +
        (skeletonOfSimpleGraph H).deg v ↔ H.Adj u v := by
      simp only [simpleUndirCut]
      simp only [skeletonOfSimpleGraph_mult] at hpair
      by_cases h : H.Adj u v
      · simp only [h, ↓reduceIte, iff_true] at hpair ⊢; omega
      · simp only [h, ↓reduceIte, iff_false] at hpair ⊢; omega
    simp only [queryPairs, FreeM.eval_bind, ValueQuery.eval_ask, ValueQuery.oracleOf_value,
      FreeM.countQueries_bind, ValueQuery.countQueries_ask, List.length_cons]
    constructor
    · intro e
      by_cases h : H.Adj u v
      · have hcond : simpleUndirCut H {u, v} <
            (skeletonOfSimpleGraph H).deg u + (skeletonOfSimpleGraph H).deg v := hlt_iff.mpr h
        simp only [hcond, ↓reduceIte, FreeM.eval_pure, mem_insert, List.mem_cons, ih'.1]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨.inl rfl, h⟩
          · exact ⟨.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact .inl rfl
          · exact .inr ⟨h1, h2⟩
      · have hcond : ¬ simpleUndirCut H {u, v} <
            (skeletonOfSimpleGraph H).deg u + (skeletonOfSimpleGraph H).deg v :=
          fun hc => h (hlt_iff.mp hc)
        simp only [hcond, ↓reduceIte, FreeM.eval_pure, List.mem_cons, ih'.1]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd h2 h
          · exact ⟨h1, h2⟩
    · by_cases hcond : simpleUndirCut H {u, v} <
          (skeletonOfSimpleGraph H).deg u + (skeletonOfSimpleGraph H).deg v <;>
        simp only [hcond, ↓reduceIte, FreeM.countQueries_pure, add_zero, ih'.2]

/-- Correctness and `O(n²)` query complexity of `recoverSimpleGraphDense`. -/
theorem recoverSimpleGraphDense_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (recoverSimpleGraphDense n).eval (ValueQuery.oracleOf (simpleUndirCut H)) = H ∧
    (recoverSimpleGraphDense n).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      n + n * n := by
  have hsing := querySingletons_spec H (List.finRange n)
  have hdeg_eq : (querySingletons n (List.finRange n)).eval
      (ValueQuery.oracleOf (simpleUndirCut H)) = (skeletonOfSimpleGraph H).deg := by
    funext v
    exact hsing.1 v (List.mem_finRange v)
  have hne : ∀ e ∈ orderedPairs n, e.1 ≠ e.2 := by
    intro ⟨u, v⟩ h
    exact ne_of_lt (orderedPairs_mem.mp h)
  have hpairs := queryPairs_spec H (orderedPairs n) hne
  simp only [recoverSimpleGraphDense, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, hdeg_eq, hsing.2, hpairs.2, List.length_finRange, add_zero]
  refine ⟨?_, Nat.add_le_add_left (orderedPairs_length_le n) n⟩
  ext u v
  simp only [graphOfEdges, hpairs.1, orderedPairs_mem]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact (H.adj_comm _ _).mp h
  · intro h
    have hne_uv : u ≠ v := H.ne_of_adj h
    rcases lt_or_gt_of_ne hne_uv with hlt | hgt
    · exact ⟨hne_uv, .inl ⟨hlt, h⟩⟩
    · exact ⟨hne_uv, .inr ⟨hgt, (H.adj_comm _ _).mp h⟩⟩

private theorem crossEdges_union_left {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A₁ A₂ B : Finset (Fin n)} (hA : Disjoint A₁ A₂) :
    crossEdges H (A₁ ∪ A₂) B = crossEdges H A₁ B + crossEdges H A₂ B := by
  simp [crossEdges, sum_union hA]

private theorem crossEdges_union_right {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A B₁ B₂ : Finset (Fin n)} (hB : Disjoint B₁ B₂) :
    crossEdges H A (B₁ ∪ B₂) = crossEdges H A B₁ + crossEdges H A B₂ := by
  simp only [crossEdges, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_union hB

private theorem crossEdges_mono_graph {n : ℕ} {F : Finset (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hsub : ∀ e ∈ F, H.Adj e.1 e.2) (A B : Finset (Fin n)) :
    crossEdges (graphOfEdges F) A B ≤ crossEdges H A B := by
  simp only [crossEdges]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h1 : (graphOfEdges F).Adj u v
  · have h2 : H.Adj u v := by
      rcases h1 with ⟨_, h | h⟩
      · exact hsub _ h
      · exact (H.adj_comm _ _).mp (hsub _ h)
    simp [h1, h2]
  · simp [h1]

private theorem list_take_drop_disjoint {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (k : ℕ) :
    Disjoint (l.take k).toFinset (l.drop k).toFinset := by
  rw [disjoint_left]
  intro x hx1 hx2
  rw [List.mem_toFinset] at hx1 hx2
  have hnd' : (l.take k ++ l.drop k).Nodup := by rwa [List.take_append_drop]
  exact (List.nodup_append.mp hnd').2.2 x hx1 x hx2 rfl

private theorem list_take_drop_union {α : Type*} [DecidableEq α] (l : List α) (k : ℕ) :
    (l.take k).toFinset ∪ (l.drop k).toFinset = l.toFinset := by
  rw [← List.toFinset_append, List.take_append_drop]

private theorem clog_half_lt {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 (k / 2) < Nat.clog 2 k ∧ Nat.clog 2 (k - k / 2) < Nat.clog 2 k := by
  have h1 : k / 2 ≤ (k + 1) / 2 := by omega
  have h2 : k - k / 2 = (k + 1) / 2 := by omega
  have hstep : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 :=
    Nat.clog_of_one_lt (by decide) (by omega)
  constructor
  · have := Nat.clog_mono_right 2 h1; omega
  · rw [h2]; omega

private theorem findCrossEdge_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {F : Finset (Fin n × Fin n)} (hF : ∀ e ∈ F, H.Adj e.1 e.2) :
    ∀ (fuel : ℕ) (xs ys : List (Fin n)),
      xs.Nodup → ys.Nodup → Disjoint xs.toFinset ys.toFinset →
      Nat.clog 2 xs.length + Nat.clog 2 ys.length + 1 ≤ fuel →
      crossEdges (graphOfEdges F) xs.toFinset ys.toFinset < crossEdges H xs.toFinset ys.toFinset →
      (∃ e, (findCrossEdge n F fuel xs ys).eval (ValueQuery.oracleOf (simpleUndirCut H)) = some e ∧
        H.Adj e.1 e.2 ∧ ¬ (graphOfEdges F).Adj e.1 e.2) ∧
      (findCrossEdge n F fuel xs ys).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
        3 * (Nat.clog 2 xs.length + Nat.clog 2 ys.length)
  | 0, _, _, _, _, _, hfuel, _ => by omega
  | fuel + 1, xs, ys, hxs_nd, hys_nd, hdisj, hfuel, hlt => by
    have hxs_ne : xs ≠ [] := by
      intro h; subst h; simp [crossEdges] at hlt
    have hys_ne : ys ≠ [] := by
      intro h; subst h; simp [crossEdges] at hlt
    have hxs_pos : 1 ≤ xs.length := List.length_pos_of_ne_nil hxs_ne
    have hys_pos : 1 ≤ ys.length := List.length_pos_of_ne_nil hys_ne
    cases xs with
    | nil => exact absurd rfl hxs_ne
    | cons a xs' =>
      cases ys with
      | nil => exact absurd rfl hys_ne
      | cons b ys' =>
        by_cases hsing : xs' = [] ∧ ys' = []
        · rcases hsing with ⟨rfl, rfl⟩
          simp only [findCrossEdge, FreeM.eval_pure, FreeM.countQueries_pure, Nat.zero_le, and_true]
          refine ⟨(a, b), rfl, ?_⟩
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, crossEdges,
            sum_singleton] at hlt
          by_cases h1 : H.Adj a b <;> by_cases h2 : (graphOfEdges F).Adj a b <;>
            simp [h1, h2] at hlt ⊢
        · have hmatch :
              findCrossEdge n F (fuel + 1) (a :: xs') (b :: ys') =
                (if (a :: xs').length ≥ (b :: ys').length then
                  let k := (a :: xs').length / 2
                  let xs₁ := (a :: xs').take k
                  let xs₂ := (a :: xs').drop k
                  do
                    let total ← askCross n xs₁.toFinset (b :: ys').toFinset
                    let known := crossEdges (graphOfEdges F) xs₁.toFinset (b :: ys').toFinset
                    if known < total then
                      findCrossEdge n F fuel xs₁ (b :: ys')
                    else
                      findCrossEdge n F fuel xs₂ (b :: ys')
                else
                  let k := (b :: ys').length / 2
                  let ys₁ := (b :: ys').take k
                  let ys₂ := (b :: ys').drop k
                  do
                    let total ← askCross n (a :: xs').toFinset ys₁.toFinset
                    let known := crossEdges (graphOfEdges F) (a :: xs').toFinset ys₁.toFinset
                    if known < total then
                      findCrossEdge n F fuel (a :: xs') ys₁
                    else
                      findCrossEdge n F fuel (a :: xs') ys₂) := by
            cases xs' <;> cases ys' <;> first | exact absurd ⟨rfl, rfl⟩ hsing | rfl
          rw [hmatch]
          let X := a :: xs'
          let Y := b :: ys'
          have hge2 : 2 ≤ X.length ∨ 2 ≤ Y.length := by
            cases xs' <;> cases ys'
            · exact absurd ⟨rfl, rfl⟩ hsing
            · right; simp [Y]
            · left; simp [X]
            · left; simp [X]
          by_cases hcmp : X.length ≥ Y.length
          · have hX2 : 2 ≤ X.length := by omega
            have hhalf := clog_half_lt hX2
            let k := X.length / 2
            let xs₁ := X.take k
            let xs₂ := X.drop k
            have hlen1 : xs₁.length = k := by simp [xs₁, k]; omega
            have hlen2 : xs₂.length = X.length - k := by simp [xs₂, k]
            have htd_disj : Disjoint xs₁.toFinset xs₂.toFinset :=
              list_take_drop_disjoint hxs_nd k
            have htd_union : xs₁.toFinset ∪ xs₂.toFinset = X.toFinset :=
              list_take_drop_union X k
            have hdisj1 : Disjoint xs₁.toFinset Y.toFinset :=
              hdisj.mono_left (by rw [← htd_union]; exact subset_union_left)
            have hdisj2 : Disjoint xs₂.toFinset Y.toFinset :=
              hdisj.mono_left (by rw [← htd_union]; exact subset_union_right)
            dsimp only [X, Y, xs₁, xs₂, k] at *
            simp only [hcmp, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind,
              eval_askCross H hdisj1, countQueries_askCross]
            by_cases hleft :
                crossEdges (graphOfEdges F) ((a :: xs').take ((a :: xs').length / 2)).toFinset
                    (b :: ys').toFinset <
                  crossEdges H ((a :: xs').take ((a :: xs').length / 2)).toFinset
                    (b :: ys').toFinset
            · simp only [hleft, ↓reduceIte]
              have ih := findCrossEdge_spec H hF fuel ((a :: xs').take ((a :: xs').length / 2))
                (b :: ys') (hxs_nd.take) hys_nd hdisj1 (by rw [hlen1]; omega) hleft
              exact ⟨ih.1, by rw [hlen1] at ih; omega⟩
            · simp only [hleft, ↓reduceIte]
              have hle1 : crossEdges (graphOfEdges F)
                    ((a :: xs').take ((a :: xs').length / 2)).toFinset (b :: ys').toFinset ≤
                  crossEdges H ((a :: xs').take ((a :: xs').length / 2)).toFinset
                    (b :: ys').toFinset := crossEdges_mono_graph hF _ _
              have hright :
                  crossEdges (graphOfEdges F) ((a :: xs').drop ((a :: xs').length / 2)).toFinset
                      (b :: ys').toFinset <
                    crossEdges H ((a :: xs').drop ((a :: xs').length / 2)).toFinset
                      (b :: ys').toFinset := by
                rw [← htd_union, crossEdges_union_left H htd_disj,
                  crossEdges_union_left (graphOfEdges F) htd_disj] at hlt
                omega
              have ih := findCrossEdge_spec H hF fuel ((a :: xs').drop ((a :: xs').length / 2))
                (b :: ys') (hxs_nd.drop) hys_nd hdisj2 (by rw [hlen2]; omega) hright
              exact ⟨ih.1, by rw [hlen2] at ih; omega⟩
          · have hY2 : 2 ≤ Y.length := by omega
            have hhalf := clog_half_lt hY2
            let k := Y.length / 2
            let ys₁ := Y.take k
            let ys₂ := Y.drop k
            have hlen1 : ys₁.length = k := by simp [ys₁, k]; omega
            have hlen2 : ys₂.length = Y.length - k := by simp [ys₂, k]
            have htd_disj : Disjoint ys₁.toFinset ys₂.toFinset :=
              list_take_drop_disjoint hys_nd k
            have htd_union : ys₁.toFinset ∪ ys₂.toFinset = Y.toFinset :=
              list_take_drop_union Y k
            have hdisj1 : Disjoint X.toFinset ys₁.toFinset :=
              hdisj.mono_right (by rw [← htd_union]; exact subset_union_left)
            have hdisj2 : Disjoint X.toFinset ys₂.toFinset :=
              hdisj.mono_right (by rw [← htd_union]; exact subset_union_right)
            dsimp only [X, Y, ys₁, ys₂, k] at *
            simp only [hcmp, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind,
              eval_askCross H hdisj1, countQueries_askCross]
            by_cases hleft :
                crossEdges (graphOfEdges F) (a :: xs').toFinset
                    ((b :: ys').take ((b :: ys').length / 2)).toFinset <
                  crossEdges H (a :: xs').toFinset
                    ((b :: ys').take ((b :: ys').length / 2)).toFinset
            · simp only [hleft, ↓reduceIte]
              have ih := findCrossEdge_spec H hF fuel (a :: xs')
                ((b :: ys').take ((b :: ys').length / 2)) hxs_nd (hys_nd.take) hdisj1
                (by rw [hlen1]; omega) hleft
              exact ⟨ih.1, by rw [hlen1] at ih; omega⟩
            · simp only [hleft, ↓reduceIte]
              have hle1 : crossEdges (graphOfEdges F) (a :: xs').toFinset
                    ((b :: ys').take ((b :: ys').length / 2)).toFinset ≤
                  crossEdges H (a :: xs').toFinset
                    ((b :: ys').take ((b :: ys').length / 2)).toFinset :=
                crossEdges_mono_graph hF _ _
              have hright :
                  crossEdges (graphOfEdges F) (a :: xs').toFinset
                      ((b :: ys').drop ((b :: ys').length / 2)).toFinset <
                    crossEdges H (a :: xs').toFinset
                      ((b :: ys').drop ((b :: ys').length / 2)).toFinset := by
                rw [← htd_union, crossEdges_union_right H htd_disj,
                  crossEdges_union_right (graphOfEdges F) htd_disj] at hlt
                omega
              have ih := findCrossEdge_spec H hF fuel (a :: xs')
                ((b :: ys').drop ((b :: ys').length / 2)) hxs_nd (hys_nd.drop) hdisj2
                (by rw [hlen2]; omega) hright
              exact ⟨ih.1, by rw [hlen2] at ih; omega⟩

private theorem queryBitSlices_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∀ k : ℕ,
      let res := (queryBitSlices n k).eval (ValueQuery.oracleOf (simpleUndirCut H))
      res.length = k ∧
      (∀ j < k, res.getD j 0 = simpleUndirCut H (bitSlice n j)) ∧
      (queryBitSlices n k).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) = k
  | 0 => by simp [queryBitSlices, FreeM.eval_pure, FreeM.countQueries_pure]
  | k + 1 => by
    have ih := queryBitSlices_spec H k
    simp only [queryBitSlices, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
      ValueQuery.oracleOf_value, FreeM.countQueries_bind, FreeM.countQueries_pure,
      ValueQuery.countQueries_ask, List.length_append, List.length_singleton, ih.1, ih.2.2,
      add_zero]
    refine ⟨trivial, fun j hj => ?_, trivial⟩
    by_cases hjk : j < k
    · have hget : ((queryBitSlices n k).eval (ValueQuery.oracleOf (simpleUndirCut H)) ++
          [simpleUndirCut H (bitSlice n k)]).getD j 0 =
        ((queryBitSlices n k).eval (ValueQuery.oracleOf (simpleUndirCut H))).getD j 0 := by
        have hjlen : j < ((queryBitSlices n k).eval
            (ValueQuery.oracleOf (simpleUndirCut H))).length := by
          rw [ih.1]; exact hjk
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hjlen]
      rw [hget]
      exact ih.2.1 j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      simp [List.getD_eq_getElem?_getD, ih.1]

private theorem exists_bitSlice_sep {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ∃ j < Nat.clog 2 n, u.1.testBit j ≠ v.1.testBit j := by
  have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  have hex : ∃ j, u.1.testBit j ≠ v.1.testBit j := by
    by_contra hall
    push Not at hall
    exact hne (Nat.eq_of_testBit_eq hall)
  rcases hex with ⟨j, hj⟩
  refine ⟨j, ?_, hj⟩
  by_contra hge
  push Not at hge
  have hlt1 : u.1 < 2 ^ j := lt_of_lt_of_le u.2
    ((Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) hge))
  have hlt2 : v.1 < 2 ^ j := lt_of_lt_of_le v.2
    ((Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) hge))
  rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2] at hj
  exact hj rfl

private theorem simpleEdgeCount_insert_new {n : ℕ} {F : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    (hne : e.1 ≠ e.2) (hnot : ¬ (graphOfEdges F).Adj e.1 e.2) :
    simpleEdgeCount (graphOfEdges (insert e F)) = simpleEdgeCount (graphOfEdges F) + 1 := by
  rcases e with ⟨e1, e2⟩
  dsimp only at hne hnot
  have h1 := (skeletonOfSimpleGraph (graphOfEdges (insert (e1, e2) F))).two_mul_edgeCount
  have h2 := (skeletonOfSimpleGraph (graphOfEdges F)).two_mul_edgeCount
  have hsum :
      ∑ u : Fin n, (skeletonOfSimpleGraph (graphOfEdges (insert (e1, e2) F))).deg u =
        (∑ u : Fin n, (skeletonOfSimpleGraph (graphOfEdges F)).deg u) + 2 := by
    simp only [Skeleton.deg_eq_sum, skeletonOfSimpleGraph_mult]
    have hpt : ∀ u v : Fin n,
        (if (graphOfEdges (insert (e1, e2) F)).Adj u v then (1 : ℕ) else 0) =
        (if (graphOfEdges F).Adj u v then 1 else 0) +
          if (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1) then 1 else 0 := by
      intro u v
      by_cases huv : (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hnew : (graphOfEdges (insert (u, v) F)).Adj u v :=
            ⟨hne, .inl (mem_insert_self _ _)⟩
          simp [hnew, hnot]
        · have hnew : (graphOfEdges (insert (v, u) F)).Adj u v :=
            ⟨hne.symm, .inr (mem_insert_self _ _)⟩
          have hnot' : ¬ (graphOfEdges F).Adj u v :=
            fun h => hnot (((graphOfEdges F).adj_comm _ _).mp h)
          simp [hnew, hnot']
      · have hiff : (graphOfEdges (insert (e1, e2) F)).Adj u v ↔ (graphOfEdges F).Adj u v := by
          simp only [graphOfEdges, mem_insert, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, (h2 | h2) | (h2 | h2)⟩
            · exact absurd (.inl h2) huv
            · exact ⟨h1, .inl h2⟩
            · exact absurd (.inr ⟨h2.2, h2.1⟩) huv
            · exact ⟨h1, .inr h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact ⟨h1, .inl (.inr h2)⟩
            · exact ⟨h1, .inr (.inr h2)⟩
        simp [huv, hiff]
    have hdouble :
        ∑ u : Fin n, ∑ v : Fin n,
          (if (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1) then (1 : ℕ) else 0) = 2 := by
      have : ∀ u : Fin n,
          (∑ v : Fin n, if (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1) then (1 : ℕ) else 0) =
            (if u = e1 then 1 else 0) + (if u = e2 then 1 else 0) := by
        intro u
        by_cases hu1 : u = e1
        · subst hu1
          simp [hne]
        · by_cases hu2 : u = e2
          · subst hu2
            simp [Ne.symm hne]
          · simp [hu1, hu2]
      simp [this, sum_add_distrib]
    calc ∑ u : Fin n, ∑ v : Fin n,
            (if (graphOfEdges (insert (e1, e2) F)).Adj u v then (1 : ℕ) else 0)
        = ∑ u : Fin n, ∑ v : Fin n,
            ((if (graphOfEdges F).Adj u v then (1 : ℕ) else 0) +
              if (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1) then 1 else 0) :=
          sum_congr rfl fun u _ => sum_congr rfl fun v _ => hpt u v
      _ = (∑ u : Fin n, ∑ v : Fin n, if (graphOfEdges F).Adj u v then (1 : ℕ) else 0) +
          (∑ u : Fin n, ∑ v : Fin n,
            if (u = e1 ∧ v = e2) ∨ (u = e2 ∧ v = e1) then (1 : ℕ) else 0) := by
          simp only [sum_add_distrib]
      _ = _ := by rw [hdouble]
  simp only [simpleEdgeCount] at h1 h2 ⊢
  omega

private theorem simpleEdgeCount_le_of_sub {n : ℕ} {F : Finset (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hF : ∀ e ∈ F, H.Adj e.1 e.2) :
    simpleEdgeCount (graphOfEdges F) ≤ simpleEdgeCount H := by
  have h1 := (skeletonOfSimpleGraph (graphOfEdges F)).two_mul_edgeCount
  have h2 := (skeletonOfSimpleGraph H).two_mul_edgeCount
  have hle : ∑ u : Fin n, (skeletonOfSimpleGraph (graphOfEdges F)).deg u ≤
      ∑ u : Fin n, (skeletonOfSimpleGraph H).deg u := by
    simp only [Skeleton.deg_eq_sum, skeletonOfSimpleGraph_mult]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases h : (graphOfEdges F).Adj u v
    · have hh : H.Adj u v := by
        rcases h with ⟨_, h' | h'⟩
        · exact hF _ h'
        · exact (H.adj_comm _ _).mp (hF _ h')
      simp [h, hh]
    · simp [h]
  simp only [simpleEdgeCount] at h1 h2 ⊢
  omega

private theorem graphOfEdges_eq_of_all_slices_ge {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {F : Finset (Fin n × Fin n)} (hF : ∀ e ∈ F, H.Adj e.1 e.2)
    (hge : ∀ j < Nat.clog 2 n,
      ¬ simpleUndirCut (graphOfEdges F) (bitSlice n j) < simpleUndirCut H (bitSlice n j)) :
    graphOfEdges F = H := by
  ext u v
  constructor
  · rintro ⟨_, h | h⟩
    · exact hF _ h
    · exact (H.adj_comm _ _).mp (hF _ h)
  · intro huv
    by_contra hnot
    obtain ⟨j, hj, hbit⟩ := exists_bitSlice_sep (H.ne_of_adj huv)
    have hle_sum : simpleUndirCut (graphOfEdges F) (bitSlice n j) <
        simpleUndirCut H (bitSlice n j) := by
      simp only [simpleUndirCut, Skeleton.undirCut_eq_sum, skeletonOfSimpleGraph_mult]
      have hle_each : ∀ a ∈ bitSlice n j, ∀ b ∈ (bitSlice n j)ᶜ,
          (if (graphOfEdges F).Adj a b then (1 : ℕ) else 0) ≤ if H.Adj a b then 1 else 0 := by
        intro a _ b _
        by_cases h1 : (graphOfEdges F).Adj a b
        · have h2 : H.Adj a b := by
            rcases h1 with ⟨_, h' | h'⟩
            · exact hF _ h'
            · exact (H.adj_comm _ _).mp (hF _ h')
          simp [h1, h2]
        · simp [h1]
      by_cases hu : u.1.testBit j = true
      · have hv : v.1.testBit j = false := by cases hvb : v.1.testBit j <;> simp_all
        refine sum_lt_sum (fun a ha => sum_le_sum fun b hb => hle_each a ha b hb) ?_
        refine ⟨u, by simp [bitSlice, hu],
          sum_lt_sum (fun b hb => hle_each u (by simp [bitSlice, hu]) b hb) ?_⟩
        exact ⟨v, by simp [bitSlice, hv], by simp [huv, hnot]⟩
      · have hu' : u.1.testBit j = false := by cases hub : u.1.testBit j <;> simp_all
        have hv : v.1.testBit j = true := by cases hvb : v.1.testBit j <;> simp_all
        have hvu : H.Adj v u := (H.adj_comm _ _).mp huv
        have hnot' : ¬ (graphOfEdges F).Adj v u :=
          fun h => hnot (((graphOfEdges F).adj_comm _ _).mp h)
        refine sum_lt_sum (fun a ha => sum_le_sum fun b hb => hle_each a ha b hb) ?_
        refine ⟨v, by simp [bitSlice, hv],
          sum_lt_sum (fun b hb => hle_each v (by simp [bitSlice, hv]) b hb) ?_⟩
        exact ⟨u, by simp [bitSlice, hu'], by simp [hvu, hnot']⟩
    exact hge j hj hle_sum

private theorem peelEdgesLoop_spec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (sliceCuts : List ℕ)
    (hslices : ∀ j < Nat.clog 2 n, sliceCuts.getD j 0 = simpleUndirCut H (bitSlice n j)) :
    ∀ (budget : ℕ) (F : Finset (Fin n × Fin n)),
      (∀ e ∈ F, H.Adj e.1 e.2) →
      let res := (peelEdgesLoop n (Nat.clog 2 n) sliceCuts budget F).eval
        (ValueQuery.oracleOf (simpleUndirCut H))
      (res.2 = true → graphOfEdges res.1 = H) ∧
      (res.2 = false → simpleEdgeCount (graphOfEdges F) + budget ≤ simpleEdgeCount H) ∧
      (peelEdgesLoop n (Nat.clog 2 n) sliceCuts budget F).countQueries
        (ValueQuery.oracleOf (simpleUndirCut H)) ≤
        min budget (simpleEdgeCount H - simpleEdgeCount (graphOfEdges F)) * (6 * Nat.clog 2 n)
  | 0, F, hF => by
    simp only [peelEdgesLoop, FreeM.eval_pure, FreeM.countQueries_pure, Nat.zero_min, zero_mul,
      le_refl, and_true, add_zero]
    refine ⟨fun hdone => ?_, fun _ => simpleEdgeCount_le_of_sub hF⟩
    refine graphOfEdges_eq_of_all_slices_ge H hF fun j hj => ?_
    have hnone : ((List.range (Nat.clog 2 n)).find? fun i =>
        simpleUndirCut (graphOfEdges F) (bitSlice n i) < sliceCuts.getD i 0) = none :=
      Option.isNone_iff_eq_none.mp hdone
    have hge := List.find?_eq_none.mp hnone j (List.mem_range.mpr hj)
    rw [hslices j hj] at hge
    simpa using hge
  | budget + 1, F, hF => by
    simp only [peelEdgesLoop]
    rcases hfind : (List.range (Nat.clog 2 n)).find? (fun j =>
        decide (simpleUndirCut (graphOfEdges F) (bitSlice n j) < sliceCuts.getD j 0)) with _ | j
    · simp only [FreeM.eval_pure, FreeM.countQueries_pure, Nat.zero_le, and_true]
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      refine graphOfEdges_eq_of_all_slices_ge H hF fun j hj => ?_
      have hge := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      rw [hslices j hj] at hge
      simpa using hge
    · have hj_mem : j < Nat.clog 2 n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hj_lt : simpleUndirCut (graphOfEdges F) (bitSlice n j) <
          simpleUndirCut H (bitSlice n j) := by
        have h := List.find?_some hfind
        rw [hslices j hj_mem] at h
        simpa using h
      let xs := (List.finRange n).filter fun v => v.1.testBit j
      let ys := (List.finRange n).filter fun v => !v.1.testBit j
      have hxs_nd : xs.Nodup := (List.nodup_finRange n).filter _
      have hys_nd : ys.Nodup := (List.nodup_finRange n).filter _
      have hxs_fin : xs.toFinset = bitSlice n j := by
        ext v; simp [xs, bitSlice]
      have hys_fin : ys.toFinset = (bitSlice n j)ᶜ := by
        ext v; simp [ys, bitSlice]
      have hdisj : Disjoint xs.toFinset ys.toFinset := by
        rw [hxs_fin, hys_fin]; exact disjoint_compl_right
      have hxs_len : xs.length ≤ n := (List.length_filter_le _ _).trans (by simp)
      have hys_len : ys.length ≤ n := (List.length_filter_le _ _).trans (by simp)
      have hclog_le : Nat.clog 2 xs.length + Nat.clog 2 ys.length ≤ 2 * Nat.clog 2 n := by
        have h1 := Nat.clog_mono_right 2 hxs_len
        have h2 := Nat.clog_mono_right 2 hys_len
        omega
      have hcross_lt : crossEdges (graphOfEdges F) xs.toFinset ys.toFinset <
          crossEdges H xs.toFinset ys.toFinset := by
        rw [hxs_fin, hys_fin]
        simpa only [simpleUndirCut, Skeleton.undirCut_eq_sum, skeletonOfSimpleGraph_mult,
          crossEdges] using hj_lt
      have hfc := findCrossEdge_spec H hF (2 * Nat.clog 2 n + 2) xs ys hxs_nd hys_nd hdisj
        (by omega) hcross_lt
      rcases hfc.1 with ⟨e, he_eval, he_adj, he_not⟩
      have hF' : ∀ x ∈ insert e F, H.Adj x.1 x.2 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hmem
        · exact he_adj
        · exact hF x hmem
      have hcnt : simpleEdgeCount (graphOfEdges (insert e F)) =
          simpleEdgeCount (graphOfEdges F) + 1 :=
        simpleEdgeCount_insert_new (H.ne_of_adj he_adj) he_not
      have hle_H : simpleEdgeCount (graphOfEdges (insert e F)) ≤ simpleEdgeCount H :=
        simpleEdgeCount_le_of_sub hF'
      have ih := peelEdgesLoop_spec H sliceCuts hslices budget (insert e F) hF'
      dsimp only [xs, ys] at he_eval
      simp only [FreeM.eval_bind, FreeM.countQueries_bind, he_eval]
      refine ⟨ih.1, fun hfalse => ?_, ?_⟩
      · have := ih.2.1 hfalse
        omega
      · have hq1 : (findCrossEdge n F (2 * Nat.clog 2 n + 2) xs ys).countQueries
            (ValueQuery.oracleOf (simpleUndirCut H)) ≤ 6 * Nat.clog 2 n := by
          have := hfc.2; omega
        have hq2 := ih.2.2
        have hmin :
            min budget (simpleEdgeCount H - simpleEdgeCount (graphOfEdges (insert e F))) + 1 =
              min (budget + 1) (simpleEdgeCount H - simpleEdgeCount (graphOfEdges F)) := by
          omega
        change (findCrossEdge n F (2 * Nat.clog 2 n + 2) xs ys).countQueries
            (ValueQuery.oracleOf (simpleUndirCut H)) +
          (peelEdgesLoop n (Nat.clog 2 n) sliceCuts budget (insert e F)).countQueries
            (ValueQuery.oracleOf (simpleUndirCut H)) ≤ _
        calc (findCrossEdge n F (2 * Nat.clog 2 n + 2) xs ys).countQueries
              (ValueQuery.oracleOf (simpleUndirCut H)) +
            (peelEdgesLoop n (Nat.clog 2 n) sliceCuts budget (insert e F)).countQueries
              (ValueQuery.oracleOf (simpleUndirCut H))
            ≤ 6 * Nat.clog 2 n +
                min budget (simpleEdgeCount H - simpleEdgeCount (graphOfEdges (insert e F))) *
                  (6 * Nat.clog 2 n) := Nat.add_le_add hq1 hq2
          _ = (min budget (simpleEdgeCount H - simpleEdgeCount (graphOfEdges (insert e F))) + 1) *
                (6 * Nat.clog 2 n) := by ring
          _ = min (budget + 1) (simpleEdgeCount H - simpleEdgeCount (graphOfEdges F)) *
                (6 * Nat.clog 2 n) := by rw [hmin]

/-- **Fact 2.2** (`fact:graph-req-cq`, Undirected Graph Recovery via Cut Queries):
`recoverSimpleGraph n` deterministically recovers any simple undirected graph `H` on `Fin n`
with `m = simpleEdgeCount H` edges, using at most `Nat.clog 2 n + 6 * m * Nat.clog 2 n` queries
and also at most `3 * n * n + 8 * Nat.clog 2 n + 7` queries (i.e., `O(min ((m + 1) * log n, n²))`
queries, and `O(min (m * log n, n²))` for `m ≥ 1, n ≥ 2`). -/
theorem undirected_graph_recovery_fact {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (recoverSimpleGraph n).eval (ValueQuery.oracleOf (simpleUndirCut H)) = H ∧
    (recoverSimpleGraph n).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      min (Nat.clog 2 n + 6 * simpleEdgeCount H * Nat.clog 2 n +
          if simpleEdgeCount H < n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1 then 0 else n + n * n)
        (2 * n * n + n + 7 * Nat.clog 2 n + 6) := by
  let B := Nat.clog 2 n
  let budget := n * n / (6 * (B + 1) + 1) + 1
  have hbs := queryBitSlices_spec H B
  have hpeel := peelEdgesLoop_spec H
    ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H))) hbs.2.1 budget ∅
    (by simp)
  have hdense := recoverSimpleGraphDense_spec H
  have hempty_cnt : simpleEdgeCount (graphOfEdges (∅ : Finset (Fin n × Fin n))) = 0 := by
    have h2 := (skeletonOfSimpleGraph (graphOfEdges (∅ : Finset (Fin n × Fin n)))).two_mul_edgeCount
    have h0 : ∑ u : Fin n,
        (skeletonOfSimpleGraph (graphOfEdges (∅ : Finset (Fin n × Fin n)))).deg u = 0 := by
      simp only [Skeleton.deg_eq_sum, skeletonOfSimpleGraph_mult]
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      simp [graphOfEdges]
    simp only [simpleEdgeCount] at h2 ⊢
    omega
  have hbud_mul : budget * (6 * B) ≤ n * n + 6 * B := by
    have h1 : (n * n / (6 * (B + 1) + 1)) * (6 * (B + 1) + 1) ≤ n * n :=
      Nat.div_mul_le_self _ _
    have h2 : (n * n / (6 * (B + 1) + 1)) * (6 * B) ≤
        (n * n / (6 * (B + 1) + 1)) * (6 * (B + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [budget]
    rw [Nat.add_mul, one_mul]
    omega
  have hq_bs : (queryBitSlices n B).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) = B :=
    hbs.2.2
  have hq_peel : (peelEdgesLoop n B
      ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H)))
      budget ∅).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      min budget (simpleEdgeCount H) * (6 * B) := by
    simpa [hempty_cnt] using hpeel.2.2
  have h2nn : 2 * (n * n) = 2 * n * n := by ring
  change (recoverSimpleGraph n).eval (ValueQuery.oracleOf (simpleUndirCut H)) = H ∧
    (recoverSimpleGraph n).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      min (B + 6 * simpleEdgeCount H * B +
          if simpleEdgeCount H < budget then 0 else n + n * n)
        (2 * n * n + n + 7 * B + 6)
  simp only [recoverSimpleGraph, FreeM.eval_bind, FreeM.countQueries_bind]
  change (let res := (peelEdgesLoop n B
        ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H)))
        budget ∅).eval (ValueQuery.oracleOf (simpleUndirCut H))
      (if res.2 then pure (graphOfEdges res.1) else recoverSimpleGraphDense n).eval
        (ValueQuery.oracleOf (simpleUndirCut H)) = H) ∧
    (queryBitSlices n B).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) +
      ((peelEdgesLoop n B
        ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H)))
        budget ∅).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) +
      (let res := (peelEdgesLoop n B
        ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H)))
        budget ∅).eval (ValueQuery.oracleOf (simpleUndirCut H))
      (if res.2 then pure (graphOfEdges res.1) else recoverSimpleGraphDense n).countQueries
        (ValueQuery.oracleOf (simpleUndirCut H)))) ≤ _
  generalize hres_eq :
      (peelEdgesLoop n B ((queryBitSlices n B).eval (ValueQuery.oracleOf (simpleUndirCut H)))
        budget ∅).eval (ValueQuery.oracleOf (simpleUndirCut H)) = res at hpeel ⊢
  rcases res with ⟨F, done⟩
  cases done
  · -- `done = false`: falls back to `recoverSimpleGraphDense`, and `budget ≤ simpleEdgeCount H`.
    have hge : budget ≤ simpleEdgeCount H := by
      have := hpeel.2.1 rfl; omega
    have hnotlt : ¬ simpleEdgeCount H < budget := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hdense.1, true_and, hnotlt]
    have hq_dense := hdense.2
    refine le_min ?_ ?_
    · have : min budget (simpleEdgeCount H) * (6 * B) ≤ simpleEdgeCount H * (6 * B) :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      have : B + simpleEdgeCount H * (6 * B) = B + 6 * simpleEdgeCount H * B := by ring
      omega
    · have : min budget (simpleEdgeCount H) * (6 * B) ≤ budget * (6 * B) :=
        Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      omega
  · -- `done = true`: exact recovery in sparse phase alone!
    simp only [↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, hpeel.1 rfl,
      true_and]
    refine le_min ?_ ?_
    · have : min budget (simpleEdgeCount H) * (6 * B) ≤ simpleEdgeCount H * (6 * B) :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      have : B + simpleEdgeCount H * (6 * B) = B + 6 * simpleEdgeCount H * B := by ring
      split_ifs <;> omega
    · have : min budget (simpleEdgeCount H) * (6 * B) ≤ budget * (6 * B) :=
        Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      omega

/-- Clean `O((m + 1) * log n + n)` sparse bound for `recoverSimpleGraph n`. -/
theorem undirected_graph_recovery_sparse_bound {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (recoverSimpleGraph n).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      Nat.clog 2 n + 20 * simpleEdgeCount H * (Nat.clog 2 n + 1) + n := by
  have h := (undirected_graph_recovery_fact H).2
  by_cases hlt : simpleEdgeCount H < n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1
  · have h1 := h.trans (Nat.min_le_left _ _)
    simp only [hlt, ↓reduceIte, add_zero] at h1
    have : 6 * simpleEdgeCount H * Nat.clog 2 n ≤ 20 * simpleEdgeCount H * (Nat.clog 2 n + 1) := by
      nlinarith
    omega
  · have h2 := h.trans (Nat.min_le_right _ _)
    have hge : n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1 ≤ simpleEdgeCount H := by omega
    have hdiv : n * n ≤ (6 * (Nat.clog 2 n + 1) + 1) * simpleEdgeCount H := by
      have hrem := Nat.lt_mul_div_succ (n * n) (show 0 < 6 * (Nat.clog 2 n + 1) + 1 by omega)
      have hmul : (6 * (Nat.clog 2 n + 1) + 1) * (n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1) ≤
          (6 * (Nat.clog 2 n + 1) + 1) * simpleEdgeCount H :=
        Nat.mul_le_mul_left _ hge
      have hcomm : (n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1) * (6 * (Nat.clog 2 n + 1) + 1) =
          (6 * (Nat.clog 2 n + 1) + 1) * (n * n / (6 * (Nat.clog 2 n + 1) + 1) + 1) :=
        mul_comm _ _
      omega
    have hm1 : 1 ≤ simpleEdgeCount H := Nat.le_trans (Nat.le_add_left 1 _) hge
    have h2nn : 2 * n * n = 2 * (n * n) := by ring
    nlinarith

/-- Clean `O(n²)` bound for `recoverSimpleGraph n` on every simple graph. -/
theorem undirected_graph_recovery_dense_bound {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    (recoverSimpleGraph n).countQueries (ValueQuery.oracleOf (simpleUndirCut H)) ≤
      2 * n * n + n + 7 * Nat.clog 2 n + 6 :=
  (undirected_graph_recovery_fact H).2.trans (Nat.min_le_right _ _)

end UndirectedGraphRecovery

section DirectedSkeletonRecovery

/-- Simulate an undirected skeleton cut query `(skeleton G).undirCut U` using `2` directed cut
queries `inCut G U` and `inCut G Uᶜ`. -/
def askSkeletonCut (n : ℕ) (U : Finset (Fin n)) : FreeM (ValueQuery (Fin n) ℕ) ℕ := do
  let cIn ← ValueQuery.ask U
  let cOut ← ValueQuery.ask Uᶜ
  pure (cIn + cOut)

theorem eval_askSkeletonCut {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (U : Finset (Fin n)) :
    (askSkeletonCut n U).eval (ValueQuery.oracleOf (inCut G)) = (skeleton G).undirCut U := by
  simp only [askSkeletonCut, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
    ValueQuery.oracleOf_value, ← outCut_eq_inCut_compl]
  rw [add_comm]
  exact outCut_add_inCut G hG U

theorem countQueries_askSkeletonCut {n : ℕ} (oracle : {ι : Type} → ValueQuery (Fin n) ℕ ι → ι)
    (U : Finset (Fin n)) :
    (askSkeletonCut n U).countQueries oracle = 2 := by
  simp [askSkeletonCut, FreeM.countQueries_bind]

/-- Query `inCut G {v}` and `inCut G {v}ᶜ` for all vertices in `vs`, recovering both `inDeg G`
and `(skeleton G).deg`. -/
def queryVertexDegrees (n : ℕ) :
    List (Fin n) → FreeM (ValueQuery (Fin n) ℕ) ((Fin n → ℕ) × (Fin n → ℕ))
  | [] => pure (fun _ => 0, fun _ => 0)
  | v :: vs => do
    let (ind, deg) ← queryVertexDegrees n vs
    let cIn ← ValueQuery.ask {v}
    let cOut ← ValueQuery.ask ({v} : Finset (Fin n))ᶜ
    pure (Function.update ind v cIn, Function.update deg v (cIn + cOut))

/-- Query all pairs `{u, v}` (`u < v`) to recover `mult u v ∈ {0, 1, 2}` for a general digraph
skeleton. -/
def querySkeletonPairs (n : ℕ) (deg : Fin n → ℕ) :
    List (Fin n × Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Fin n → Fin n → ℕ)
  | [] => pure (fun _ _ => 0)
  | (u, v) :: rest => do
    let m ← querySkeletonPairs n deg rest
    let cuv ← askSkeletonCut n {u, v}
    let w := (deg u + deg v - cuv) / 2
    pure (fun a b => if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then w else m a b)

/-- Recover both `(skeleton G)` and `inDeg G` for any loopless digraph `G` on `Fin n` using
at most `2 * n + 2 * n²` directed cut queries (`O(n²)`). -/
def recoverSkeletonAndInDeg (n : ℕ) :
    FreeM (ValueQuery (Fin n) ℕ) (Skeleton (Fin n) × (Fin n → ℕ)) := do
  let (ind, deg) ← queryVertexDegrees n (List.finRange n)
  let rawMult ← querySkeletonPairs n deg (orderedPairs n)
  let S : Skeleton (Fin n) :=
    { mult := fun u v =>
        if u = v then 0 else if u < v then min 2 (rawMult u v) else min 2 (rawMult v u)
      symm := fun u v => by
        by_cases huv : u = v
        · subst huv; simp
        · rcases lt_or_gt_of_ne huv with hlt | hgt
          · have hnot : ¬ v < u := not_lt_of_gt hlt
            simp [huv, Ne.symm huv, hlt, hnot]
          · have hnot : ¬ u < v := not_lt_of_gt hgt
            simp [huv, Ne.symm huv, hgt, hnot]
      loopless := fun v => by simp
      le_two := fun u v => by split_ifs <;> omega }
  pure (S, ind)

private theorem queryVertexDegrees_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (vs : List (Fin n)) :
    let res := (queryVertexDegrees n vs).eval (ValueQuery.oracleOf (inCut G))
    (∀ v ∈ vs, res.1 v = inDeg G v ∧ res.2 v = (skeleton G).deg v) ∧
    (queryVertexDegrees n vs).countQueries (ValueQuery.oracleOf (inCut G)) = 2 * vs.length := by
  induction vs with
  | nil => simp [queryVertexDegrees, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons v rest ih =>
    simp only [queryVertexDegrees, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
      ValueQuery.oracleOf_value, FreeM.countQueries_bind, FreeM.countQueries_pure,
      ValueQuery.countQueries_ask, List.length_cons]
    refine ⟨fun w hw => ?_, by omega⟩
    have hv_in : inCut G {v} = inDeg G v := inCut_singleton G hG v
    have hv_out : inCut G ({v} : Finset (Fin n))ᶜ = outDeg G v := by
      rw [← outCut_eq_inCut_compl, outCut_singleton G hG v]
    have hv_deg : inCut G {v} + inCut G ({v} : Finset (Fin n))ᶜ = (skeleton G).deg v := by
      rw [hv_in, hv_out, inDeg_add_outDeg_eq_skeleton_deg G hG v]
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp only [Function.update_self, hv_in, hv_out, inDeg_add_outDeg_eq_skeleton_deg G hG,
        and_self]
    · by_cases hEq : w = v
      · subst hEq
        simp only [Function.update_self, hv_in, hv_out, inDeg_add_outDeg_eq_skeleton_deg G hG,
          and_self]
      · simp only [Function.update_of_ne hEq]
        exact ih.1 w hmem

private theorem querySkeletonPairs_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (ps : List (Fin n × Fin n)) (hps : ∀ e ∈ ps, e.1 < e.2) :
    (∀ u v, u < v → (u, v) ∈ ps →
      (querySkeletonPairs n (skeleton G).deg ps).eval (ValueQuery.oracleOf (inCut G)) u v =
        (skeleton G).mult u v) ∧
    (querySkeletonPairs n (skeleton G).deg ps).countQueries (ValueQuery.oracleOf (inCut G)) =
      2 * ps.length := by
  induction ps with
  | nil => simp [querySkeletonPairs, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab : a < b := hps (a, b) List.mem_cons_self
    have ih' := ih fun e he => hps e (List.mem_cons_of_mem _ he)
    have hpair := (skeleton G).undirCut_pair (ne_of_lt hab)
    have hw : ((skeleton G).deg a + (skeleton G).deg b - (skeleton G).undirCut {a, b}) / 2 =
        (skeleton G).mult a b := by omega
    simp only [querySkeletonPairs, FreeM.eval_bind, FreeM.eval_pure, eval_askSkeletonCut G hG,
      FreeM.countQueries_bind, FreeM.countQueries_pure, countQueries_askSkeletonCut,
      List.length_cons, hw]
    refine ⟨fun u v huv hmem => ?_, by omega⟩
    rcases List.mem_cons.mp hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · by_cases hcond : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · exact absurd (lt_trans huv hab) (lt_irrefl _)
      · simp only [hcond, ↓reduceIte]
        exact ih'.1 u v huv hrest

/-- Exact recovery of `(skeleton G, inDeg G)` for any loopless digraph `G` on `Fin n` in at most
`2 * n + 2 * n²` directed cut queries (`O(n²)`). -/
theorem recoverSkeletonAndInDeg_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) :
    (recoverSkeletonAndInDeg n).eval (ValueQuery.oracleOf (inCut G)) = (skeleton G, inDeg G) ∧
    (recoverSkeletonAndInDeg n).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n := by
  have hdeg := queryVertexDegrees_spec G hG (List.finRange n)
  have hres1 : ((queryVertexDegrees n (List.finRange n)).eval (ValueQuery.oracleOf (inCut G))).1 =
      inDeg G := by
    funext v; exact (hdeg.1 v (List.mem_finRange v)).1
  have hres2 : ((queryVertexDegrees n (List.finRange n)).eval (ValueQuery.oracleOf (inCut G))).2 =
      (skeleton G).deg := by
    funext v; exact (hdeg.1 v (List.mem_finRange v)).2
  have hlt : ∀ e ∈ orderedPairs n, e.1 < e.2 := fun ⟨_, _⟩ h => orderedPairs_mem.mp h
  have hpairs := querySkeletonPairs_spec G hG (orderedPairs n) hlt
  simp only [recoverSkeletonAndInDeg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, hres1, hres2, hdeg.2, hpairs.2, List.length_finRange, add_zero]
  refine ⟨Prod.ext ?_ rfl, ?_⟩
  · ext u v
    by_cases huv : u = v
    · subst huv; simp [(skeleton G).loopless]
    · rcases lt_or_gt_of_ne huv with h1 | h2
      · have hm := hpairs.1 u v h1 (orderedPairs_mem.mpr h1)
        simp only [huv, h1, ↓reduceIte, hm]
        exact Nat.min_eq_right ((skeleton G).le_two u v)
      · have hnot : ¬ u < v := not_lt_of_gt h2
        have hm := hpairs.1 v u h2 (orderedPairs_mem.mpr h2)
        simp only [huv, hnot, ↓reduceIte, hm, (skeleton G).symm v u]
        exact Nat.min_eq_right ((skeleton G).le_two u v)
  · have hlen := orderedPairs_length_le n
    have h2nn : 2 * (n * n) = 2 * n * n := by ring
    omega

/-- The simple graph of missing undirected edges of a digraph `G` (pairs with neither `u → v`
nor `v → u`). -/
@[expose] def missingEdgesGraph {n : ℕ} (G : Digraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelMissingEdgesGraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (missingEdgesGraph G).Adj := by
  intro u v
  simp only [missingEdgesGraph]
  infer_instance

theorem simpleUndirCut_missingEdgesGraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (hno2 : ∀ u v, ¬ (G.Adj u v ∧ G.Adj v u)) (U : Finset (Fin n)) :
    simpleUndirCut (missingEdgesGraph G) U = U.card * Uᶜ.card - inCut G U - inCut G Uᶜ := by
  have hsum : simpleUndirCut (missingEdgesGraph G) U + (skeleton G).undirCut U =
      U.card * Uᶜ.card := by
    simp only [simpleUndirCut, Skeleton.undirCut_eq_sum, skeletonOfSimpleGraph_mult,
      skeleton_mult_of_isLoopless G hG]
    rw [← sum_add_distrib]
    have hpt : ∀ u ∈ U, ∑ v ∈ Uᶜ,
        ((if (missingEdgesGraph G).Adj u v then (1 : ℕ) else 0) +
          ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0))) = Uᶜ.card := by
      intro u hu
      have : ∀ v ∈ Uᶜ,
          (if (missingEdgesGraph G).Adj u v then (1 : ℕ) else 0) +
            ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0)) = 1 := by
        intro v hv
        have huv : u ≠ v := fun h => by subst h; exact (mem_compl.mp hv) hu
        have h2 := hno2 u v
        simp only [missingEdgesGraph]
        by_cases h1 : G.Adj u v <;> by_cases h2' : G.Adj v u <;> simp_all
      calc ∑ v ∈ Uᶜ, _ = ∑ _v ∈ Uᶜ, (1 : ℕ) := sum_congr rfl this
        _ = Uᶜ.card := by simp
    calc ∑ u ∈ U, ((∑ v ∈ Uᶜ, if (missingEdgesGraph G).Adj u v then (1 : ℕ) else 0) +
            ∑ v ∈ Uᶜ, ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0)))
        = ∑ u ∈ U, ∑ v ∈ Uᶜ,
            ((if (missingEdgesGraph G).Adj u v then (1 : ℕ) else 0) +
              ((if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0))) :=
          sum_congr rfl fun u _ => (sum_add_distrib).symm
      _ = ∑ _u ∈ U, Uᶜ.card := sum_congr rfl hpt
      _ = U.card * Uᶜ.card := by simp
  have hcut : (skeleton G).undirCut U = inCut G Uᶜ + inCut G U := by
    rw [← outCut_eq_inCut_compl]
    exact (outCut_add_inCut G hG U).symm
  omega

theorem isKCloseToTournament_no_two_cycle {n k : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsKCloseToTournament k G) (u v : Fin n) : ¬ (G.Adj u v ∧ G.Adj v u) := by
  rcases isKCloseToTournament_iff.mp hG with ⟨T, _, hT, hle, _⟩
  rintro ⟨h1, h2⟩
  exact hT.asymm (hle h1) (hle h2)

theorem simpleEdgeCount_missingEdgesGraph_le {n k : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsKCloseToTournament k G) :
    simpleEdgeCount (missingEdgesGraph G) ≤ k := by
  have hno2 := isKCloseToTournament_no_two_cycle hG
  have hL := isKCloseToTournament_isLoopless hG
  rcases isKCloseToTournament_iff.mp hG with ⟨T, dT, hT, hle, hdiff⟩
  have hT_deg : ∑ v : Fin n, (skeleton T).deg v = 2 * edgeCount T := by
    have h1 := sum_inDeg_eq_edgeCount T
    have h2 := sum_outDeg_eq_edgeCount T
    have h3 : ∑ v : Fin n, (inDeg T v + outDeg T v) = ∑ v : Fin n, (skeleton T).deg v :=
      sum_congr rfl fun v _ => inDeg_add_outDeg_eq_skeleton_deg T hT.loopless v
    rw [sum_add_distrib, h1, h2] at h3
    omega
  have hG_deg : ∑ v : Fin n, (skeleton G).deg v = 2 * edgeCount G := by
    have h1 := sum_inDeg_eq_edgeCount G
    have h2 := sum_outDeg_eq_edgeCount G
    have h3 : ∑ v : Fin n, (inDeg G v + outDeg G v) = ∑ v : Fin n, (skeleton G).deg v :=
      sum_congr rfl fun v _ => inDeg_add_outDeg_eq_skeleton_deg G hL v
    rw [sum_add_distrib, h1, h2] at h3
    omega
  have hM_deg : ∑ v : Fin n, (skeletonOfSimpleGraph (missingEdgesGraph G)).deg v =
      2 * simpleEdgeCount (missingEdgesGraph G) :=
    ((skeletonOfSimpleGraph (missingEdgesGraph G)).two_mul_edgeCount).symm
  have hsum_deg :
      ∑ v : Fin n, (skeletonOfSimpleGraph (missingEdgesGraph G)).deg v +
        ∑ v : Fin n, (skeleton G).deg v = ∑ v : Fin n, (skeleton T).deg v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [Skeleton.deg_eq_sum, ← sum_add_distrib, skeletonOfSimpleGraph_mult,
      skeleton_mult_of_isLoopless G hL, skeleton_mult_of_isLoopless T hT.loopless]
    refine sum_congr rfl fun v _ => ?_
    simp only [missingEdgesGraph]
    by_cases huv : u = v
    · subst huv
      have h1 : ¬ G.Adj u u := hL.irrefl u
      have h2 : ¬ T.Adj u u := hT.loopless.irrefl u
      simp [h1, h2]
    · have hT_tot := hT.complete u v huv
      have h2 := hno2 u v
      have hle1 : G.Adj u v → T.Adj u v := fun h => hle h
      have hle2 : G.Adj v u → T.Adj v u := fun h => hle h
      by_cases hg1 : G.Adj u v <;> by_cases hg2 : G.Adj v u <;>
        by_cases ht1 : T.Adj u v <;> by_cases ht2 : T.Adj v u <;> simp_all
  omega

/-- Simulate a single undirected cut query on `missingEdgesGraph G` using `2` directed cut
queries on `G`. -/
def askComplementCut (n : ℕ) (U : Finset (Fin n)) : FreeM (ValueQuery (Fin n) ℕ) ℕ := do
  let cIn ← ValueQuery.ask U
  let cOut ← ValueQuery.ask Uᶜ
  pure (U.card * Uᶜ.card - cIn - cOut)

/-- Translate any undirected cut-query algorithm `p` into a directed cut-query algorithm running
`p` on `missingEdgesGraph G` with exactly `2×` query overhead. -/
def simComplementCut {n : ℕ} {α : Type} (p : FreeM (ValueQuery (Fin n) ℕ) α) :
    FreeM (ValueQuery (Fin n) ℕ) α :=
  p.liftM fun
    | .value U => askComplementCut n U

theorem simComplementCut_spec {n : ℕ} {α : Type} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (hno2 : ∀ u v, ¬ (G.Adj u v ∧ G.Adj v u))
    (p : FreeM (ValueQuery (Fin n) ℕ) α) :
    (simComplementCut p).eval (ValueQuery.oracleOf (inCut G)) =
      p.eval (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) ∧
    (simComplementCut p).countQueries (ValueQuery.oracleOf (inCut G)) =
      2 * p.countQueries (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) := by
  induction p with
  | pure a =>
    simp [simComplementCut, FreeM.liftM_pure, FreeM.eval_pure, FreeM.countQueries_pure]
  | lift_bind op cont ih =>
    cases op with
    | value U =>
      have heval_step : (askComplementCut n U).eval (ValueQuery.oracleOf (inCut G)) =
          simpleUndirCut (missingEdgesGraph G) U := by
        simp only [askComplementCut, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
          ValueQuery.oracleOf_value]
        exact (simpleUndirCut_missingEdgesGraph G hG hno2 U).symm
      have hcnt_step : (askComplementCut n U).countQueries (ValueQuery.oracleOf (inCut G)) = 2 := by
        simp [askComplementCut, FreeM.countQueries_bind]
      have hih := ih (simpleUndirCut (missingEdgesGraph G) U)
      have hlift : simComplementCut ((FreeM.lift (ValueQuery.value U)).bind cont) =
          askComplementCut n U >>= fun r => simComplementCut (cont r) := rfl
      rw [hlift, FreeM.eval_bind, FreeM.countQueries_bind, heval_step, hcnt_step]
      have hbase_eval :
          ((FreeM.lift (ValueQuery.value U)).bind cont).eval
            (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) =
          (cont (simpleUndirCut (missingEdgesGraph G) U)).eval
            (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) := rfl
      have hbase_cnt :
          ((FreeM.lift (ValueQuery.value U)).bind cont).countQueries
            (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) =
          1 + (cont (simpleUndirCut (missingEdgesGraph G) U)).countQueries
            (ValueQuery.oracleOf (simpleUndirCut (missingEdgesGraph G))) := by
        change (FreeM.lift (ValueQuery.value U) >>= cont).countQueries _ = _
        rw [FreeM.countQueries_liftBind]
        rfl
      rw [hbase_eval, hbase_cnt]
      exact ⟨hih.1, by have := hih.2; omega⟩

/-- Skeleton reconstructed from the missing-edge simple graph `M` of a `k`-close-to-tournament
digraph (every unordered pair `{u, v}` absent from `M` has multiplicity `1`). -/
def skeletonOfComplement {n : ℕ} (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] :
    Skeleton (Fin n) where
  mult u v := if u = v ∨ M.Adj u v then 0 else 1
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, M.adj_comm]
  loopless v := by simp
  le_two u v := by split_ifs <;> omega

theorem skeletonOfComplement_missingEdgesGraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (hno2 : ∀ u v, ¬ (G.Adj u v ∧ G.Adj v u)) :
    skeletonOfComplement (missingEdgesGraph G) = skeleton G := by
  ext u v
  simp only [skeletonOfComplement, missingEdgesGraph, skeleton_mult_of_isLoopless G hG]
  by_cases huv : u = v
  · subst huv; simp [hG.irrefl u]
  · have h2 := hno2 u v
    by_cases h1 : G.Adj u v <;> by_cases h2' : G.Adj v u <;> simp_all

end DirectedSkeletonRecovery

attribute [nolint defsWithUnderscore] askComplementCut askCross askSkeletonCut bitSlice crossEdges
  findCrossEdge graphOfEdges instDecidableRelGraphOfEdges instDecidableRelMissingEdgesGraph
  missingEdgesGraph orderedPairs peelEdgesLoop queryBitSlices queryPairs querySingletons
  querySkeletonPairs queryVertexDegrees recoverSimpleGraph recoverSimpleGraphDense
  recoverSkeletonAndInDeg simComplementCut simpleEdgeCount simpleUndirCut skeletonOfComplement

end Papers.arxiv_2607_15260
