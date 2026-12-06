module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_19189.Convexity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Adjacency-List Graph, RAM Primitives, and Connected Components

This module defines a computable adjacency-list graph carrier `AdjGraph n`, honest `TimeM ℕ`
RAM-operation primitives, and a timed DFS connected-components subroutine `tComponents` running
in `O(n + m)` operations.

## Main declarations

- `Papers.arxiv_2602_19189.AdjGraph`, `Papers.arxiv_2602_19189.AdjGraph.toSimpleGraph`,
  `Papers.arxiv_2602_19189.toAdjGraph`, `Papers.arxiv_2602_19189.AdjGraph.numEdges`
- `Papers.arxiv_2602_19189.tTick`, `Papers.arxiv_2602_19189.tArrReplicate`,
  `Papers.arxiv_2602_19189.tArrGet`, `Papers.arxiv_2602_19189.tArrSet`,
  `Papers.arxiv_2602_19189.tFoldl`, `Papers.arxiv_2602_19189.tMarkList`,
  `Papers.arxiv_2602_19189.tFinList`
- `Papers.arxiv_2602_19189.tComponents`, `Papers.arxiv_2602_19189.tComponents_time_le`,
  `Papers.arxiv_2602_19189.tComponents_spec`
-/

public section

namespace Papers.arxiv_2602_19189

open Cslib.Algorithms.Lean
open SimpleGraph

/-! ### 1. Computable Adjacency-List Graph Carrier -/

section AdjGraphSection

/-- A computable undirected simple graph on `Fin n` represented by duplicate-free adjacency
lists. -/
structure AdjGraph (n : ℕ) where
  /-- Adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Symmetry of adjacency lists. -/
  symm : ∀ u v : Fin n, v ∈ adj u → u ∈ adj v
  /-- Absence of self-loops. -/
  loopless : ∀ u : Fin n, u ∉ adj u
  /-- Absence of duplicate neighbors in each adjacency list. -/
  nodup : ∀ u : Fin n, (adj u).Nodup

attribute [nolint defsWithUnderscore] AdjGraph.adj

/-- Convert an adjacency-list graph `G : AdjGraph n` to a `SimpleGraph (Fin n)`. -/
@[expose, nolint defsWithUnderscore] def AdjGraph.toSimpleGraph {n : ℕ} (G : AdjGraph n) :
    SimpleGraph (Fin n) where
  Adj u v := v ∈ G.adj u
  symm := ⟨G.symm⟩
  loopless := ⟨G.loopless⟩

@[simp]
theorem AdjGraph.toSimpleGraph_adj {n : ℕ} (G : AdjGraph n) (u v : Fin n) :
    G.toSimpleGraph.Adj u v ↔ v ∈ G.adj u := by rfl

/-- Computably convert any decidable `SimpleGraph (Fin n)` into an `AdjGraph n`. -/
@[expose, nolint defsWithUnderscore] def toAdjGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    AdjGraph n where
  adj u := (List.finRange n).filter (fun v ↦ decide (G.Adj u v))
  symm u v h := by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h ⊢
    exact G.symm.symm _ _ h
  loopless u h := by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
    exact G.loopless.irrefl u h
  nodup u := (List.nodup_finRange n).filter _

@[simp]
theorem toAdjGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (toAdjGraph G).adj u = (List.finRange n).filter (fun v ↦ decide (G.Adj u v)) := rfl

@[simp]
theorem toAdjGraph_toSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (toAdjGraph G).toSimpleGraph = G := by
  ext u v
  simp only [AdjGraph.toSimpleGraph_adj, toAdjGraph_adj, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

/-- Twice the number of edges, computed as the sum of adjacency-list lengths. -/
@[expose, nolint defsWithUnderscore] def AdjGraph.sumDeg {n : ℕ} (G : AdjGraph n) : ℕ :=
  ((List.finRange n).map fun u ↦ (G.adj u).length).sum

theorem AdjGraph.sumDeg_def {n : ℕ} (G : AdjGraph n) :
    G.sumDeg = ((List.finRange n).map fun u ↦ (G.adj u).length).sum := rfl

/-- Number of undirected edges of `G : AdjGraph n`. -/
@[expose, nolint defsWithUnderscore] def AdjGraph.numEdges {n : ℕ} (G : AdjGraph n) : ℕ :=
  G.sumDeg / 2

theorem AdjGraph.adj_length_eq_degree {n : ℕ} (G : AdjGraph n) (u : Fin n)
    [DecidableRel G.toSimpleGraph.Adj] :
    (G.adj u).length = G.toSimpleGraph.degree u := by
  rw [← List.toFinset_card_of_nodup (G.nodup u)]
  change (G.adj u).toFinset.card = (G.toSimpleGraph.neighborFinset u).card
  congr 1
  ext v
  simp only [List.mem_toFinset, SimpleGraph.mem_neighborFinset, AdjGraph.toSimpleGraph_adj]

theorem AdjGraph.sumDeg_eq_two_mul_edgeSet_ncard {n : ℕ} (G : AdjGraph n) :
    G.sumDeg = 2 * G.toSimpleGraph.edgeSet.ncard := by
  classical
  have h1 : G.sumDeg = ∑ u : Fin n, G.toSimpleGraph.degree u := by
    rw [AdjGraph.sumDeg, ← List.sum_toFinset _ (List.nodup_finRange n)]
    simp only [List.toFinset_finRange]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact G.adj_length_eq_degree u
  rw [h1, G.toSimpleGraph.sum_degrees_eq_twice_card_edges,
    Set.ncard_eq_toFinset_card' G.toSimpleGraph.edgeSet, SimpleGraph.edgeFinset]

theorem AdjGraph.numEdges_eq_edgeSet_ncard {n : ℕ} (G : AdjGraph n) :
    G.numEdges = G.toSimpleGraph.edgeSet.ncard := by
  rw [AdjGraph.numEdges, G.sumDeg_eq_two_mul_edgeSet_ncard, Nat.mul_div_right _ (by decide)]

theorem AdjGraph.sumDeg_eq_two_mul_numEdges {n : ℕ} (G : AdjGraph n) :
    G.sumDeg = 2 * G.numEdges := by
  rw [G.sumDeg_eq_two_mul_edgeSet_ncard, G.numEdges_eq_edgeSet_ncard]

theorem AdjGraph.sum_adj_length_le_of_nodup {n : ℕ} (G : AdjGraph n) {l : List (Fin n)}
    (hl : l.Nodup) :
    (l.map fun u ↦ (G.adj u).length).sum ≤ 2 * G.numEdges := by
  rw [← G.sumDeg_eq_two_mul_numEdges, AdjGraph.sumDeg]
  have hsub : l.toFinset ⊆ (List.finRange n).toFinset := by
    intro x _; simp
  calc
    (l.map fun u ↦ (G.adj u).length).sum
      = ∑ u ∈ l.toFinset, (G.adj u).length := by
        rw [← List.sum_toFinset _ hl]
    _ ≤ ∑ u ∈ (List.finRange n).toFinset, (G.adj u).length :=
        Finset.sum_le_sum_of_subset hsub
    _ = ((List.finRange n).map fun u ↦ (G.adj u).length).sum :=
        List.sum_toFinset _ (List.nodup_finRange n)

end AdjGraphSection

/-! ### 2. Honest `TimeM ℕ` RAM-Operation Primitives -/

section RAMPrimitives

/-- Pure value returned after `1` tick. -/
@[expose, nolint defsWithUnderscore] def tTick {α : Type*} (a : α) : TimeM ℕ α := ⟨a, 1⟩

@[simp] theorem tTick_ret {α : Type*} (a : α) : (tTick a).ret = a := rfl
@[simp] theorem tTick_time {α : Type*} (a : α) : (tTick a).time = 1 := rfl

/-- Allocate an array of length `n` initialized with `v`, charging `n + 1` ticks. -/
@[expose, nolint defsWithUnderscore] def tArrReplicate {α : Type*} (n : ℕ) (v : α) :
    TimeM ℕ (Array α) :=
  ⟨Array.replicate n v, n + 1⟩

@[simp] theorem tArrReplicate_ret {α : Type*} (n : ℕ) (v : α) :
    (tArrReplicate n v).ret = Array.replicate n v := rfl
@[simp] theorem tArrReplicate_time {α : Type*} (n : ℕ) (v : α) :
    (tArrReplicate n v).time = n + 1 := rfl

/-- Read index `i : Fin n` of array `a`, charging `1` tick. -/
@[expose, nolint defsWithUnderscore] def tArrGet {α : Type*} [Inhabited α] {n : ℕ}
    (a : Array α) (i : Fin n) :
    TimeM ℕ α :=
  ⟨a.getD i.1 default, 1⟩

@[simp] theorem tArrGet_ret {α : Type*} [Inhabited α] {n : ℕ} (a : Array α) (i : Fin n) :
    (tArrGet a i).ret = a.getD i.1 default := rfl
@[simp] theorem tArrGet_time {α : Type*} [Inhabited α] {n : ℕ} (a : Array α) (i : Fin n) :
    (tArrGet a i).time = 1 := rfl

/-- Write `v` at index `i : Fin n` of array `a`, charging `1` tick. -/
@[expose, nolint defsWithUnderscore] def tArrSet {α : Type*} {n : ℕ} (a : Array α) (i : Fin n)
    (v : α) :
    TimeM ℕ (Array α) :=
  ⟨a.setIfInBounds i.1 v, 1⟩

@[simp] theorem tArrSet_ret {α : Type*} {n : ℕ} (a : Array α) (i : Fin n) (v : α) :
    (tArrSet a i v).ret = a.setIfInBounds i.1 v := rfl
@[simp] theorem tArrSet_time {α : Type*} {n : ℕ} (a : Array α) (i : Fin n) (v : α) :
    (tArrSet a i v).time = 1 := rfl

theorem arrGetD_setIfInBounds {α : Type*} [Inhabited α] {n : ℕ} {a : Array α}
    (ha : a.size = n) (i j : Fin n) (v : α) :
    (a.setIfInBounds i.1 v).getD j.1 default =
      if i = j then v else a.getD j.1 default := by
  have hj : j.1 < a.size := ha ▸ j.2
  have hj' : j.1 < (a.setIfInBounds i.1 v).size := by simpa [Array.size_setIfInBounds] using hj
  simp only [Array.getD, hj, hj', ↓reduceDIte]
  change (a.setIfInBounds i.1 v)[j.1] = if i = j then v else a[j.1]
  rw [Array.getElem_setIfInBounds hj]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

theorem arrGetD_replicate {α : Type*} [Inhabited α] {n : ℕ} (v : α) (j : Fin n) :
    (Array.replicate n v).getD j.1 default = v := by
  have hj : j.1 < (Array.replicate n v).size := by simp [j.2]
  simp only [Array.getD, hj, ↓reduceDIte]
  change (Array.replicate n v)[j.1] = v
  simp

theorem arrGetD_setIfInBounds_bool {n : ℕ} {a : Array Bool}
    (ha : a.size = n) (i j : Fin n) (v : Bool) :
    (a.setIfInBounds i.1 v).getD j.1 false =
      if i = j then v else a.getD j.1 false :=
  arrGetD_setIfInBounds ha i j v

theorem arrGetD_replicate_bool {n : ℕ} (v : Bool) (j : Fin n) :
    (Array.replicate n v).getD j.1 false = v :=
  arrGetD_replicate v j

theorem arrGetD_setIfInBounds_gen {α : Type*} {n : ℕ} {a : Array α}
    (ha : a.size = n) (i j : Fin n) (v d1 d2 : α) :
    (a.setIfInBounds i.1 v).getD j.1 d1 =
      if i = j then v else a.getD j.1 d2 := by
  have hj : j.1 < a.size := ha ▸ j.2
  have hj' : j.1 < (a.setIfInBounds i.1 v).size := by simpa [Array.size_setIfInBounds] using hj
  simp only [Array.getD, hj, hj', ↓reduceDIte]
  change (a.setIfInBounds i.1 v)[j.1] = if i = j then v else a[j.1]
  rw [Array.getElem_setIfInBounds hj]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

theorem arrGetD_congr_default {α : Type*} {n : ℕ} {a : Array α}
    (ha : a.size = n) (j : Fin n) (d1 d2 : α) :
    a.getD j.1 d1 = a.getD j.1 d2 := by
  have hj : j.1 < a.size := ha ▸ j.2
  simp only [Array.getD, hj, ↓reduceDIte]

/-- Timed left fold over a list, charging `1` tick per step plus the step body time. -/
@[expose, nolint defsWithUnderscore]
def tFoldl {α β : Type*} : List α → β → (β → α → TimeM ℕ β) → TimeM ℕ β
  | [], acc, _ => tTick acc
  | x :: xs, acc, f => do
    ✓
    let acc' ← f acc x
    tFoldl xs acc' f

@[simp] theorem tFoldl_nil {α β : Type*} (acc : β) (f : β → α → TimeM ℕ β) :
    tFoldl [] acc f = tTick acc := rfl

@[simp] theorem tFoldl_cons {α β : Type*} (x : α) (xs : List α) (acc : β)
    (f : β → α → TimeM ℕ β) :
    tFoldl (x :: xs) acc f = (do
      ✓
      let acc' ← f acc x
      tFoldl xs acc' f) := rfl

@[simp]
theorem tFoldl_ret {α β : Type*} (xs : List α) (acc : β) (f : β → α → TimeM ℕ β) :
    (tFoldl xs acc f).ret = xs.foldl (fun b a ↦ (f b a).ret) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [tFoldl, List.foldl_cons, TimeM.ret_bind]
    exact ih (f acc x).ret

theorem tFoldl_time_le {α β : Type*} (xs : List α) (acc : β) (f : β → α → TimeM ℕ β)
    (c : ℕ) (hf : ∀ b, ∀ a ∈ xs, (f b a).time ≤ c) :
    (tFoldl xs acc f).time ≤ (c + 1) * xs.length + 1 := by
  induction xs generalizing acc with
  | nil => simp [tFoldl]
  | cons x xs ih =>
    have hx : (f acc x).time ≤ c := hf acc x (by simp)
    have hxs : (tFoldl xs (f acc x).ret f).time ≤ (c + 1) * xs.length + 1 :=
      ih (f acc x).ret fun b a ha ↦ hf b a (by simp [ha])
    simp only [tFoldl, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    linarith

theorem tFoldl_time_le_sum {α β : Type*} (xs : List α) (acc : β) (f : β → α → TimeM ℕ β)
    (w : α → ℕ) (hf : ∀ b, ∀ a ∈ xs, (f b a).time ≤ w a) :
    (tFoldl xs acc f).time ≤ (xs.map w).sum + xs.length + 1 := by
  induction xs generalizing acc with
  | nil => simp [tFoldl]
  | cons x xs ih =>
    have hx : (f acc x).time ≤ w x := hf acc x (by simp)
    have hxs : (tFoldl xs (f acc x).ret f).time ≤ (xs.map w).sum + xs.length + 1 :=
      ih (f acc x).ret fun b a ha ↦ hf b a (by simp [ha])
    simp only [tFoldl, TimeM.time_bind, TimeM.time_tick, List.map_cons, List.sum_cons,
      List.length_cons]
    linarith

/-- Build `List.finRange n` with explicit `n + 1` time cost. -/
@[expose, nolint defsWithUnderscore] def tFinList (n : ℕ) : TimeM ℕ (List (Fin n)) :=
  ⟨List.finRange n, n + 1⟩

@[simp] theorem tFinList_ret (n : ℕ) : (tFinList n).ret = List.finRange n := rfl
@[simp] theorem tFinList_time (n : ℕ) : (tFinList n).time = n + 1 := rfl

/-- Allocate a `Bool` array of length `n` and mark all elements of `xs` as `true`. -/
@[expose, nolint defsWithUnderscore] def tMarkList (n : ℕ) (xs : List (Fin n)) :
    TimeM ℕ (Array Bool) := do
  let arr ← tArrReplicate n false
  tFoldl xs arr fun a x ↦ tArrSet a x true

theorem tMarkList_size (n : ℕ) (xs : List (Fin n)) :
    (tMarkList n xs).ret.size = n := by
  simp only [tMarkList, TimeM.ret_bind, tArrReplicate_ret, tFoldl_ret]
  have h : ∀ (l : List (Fin n)) (a : Array Bool), a.size = n →
      (l.foldl (fun b x ↦ b.setIfInBounds x.1 true) a).size = n := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a ha; exact ih _ (by simpa [Array.size_setIfInBounds] using ha)
  exact h xs _ (Array.size_replicate)

theorem tMarkList_getD (n : ℕ) (xs : List (Fin n)) (j : Fin n) :
    (tMarkList n xs).ret.getD j.1 false = decide (j ∈ xs) := by
  have h : ∀ (l : List (Fin n)) (a : Array Bool), a.size = n →
      (l.foldl (fun b x ↦ b.setIfInBounds x.1 true) a).getD j.1 false =
        (a.getD j.1 false || decide (j ∈ l)) := by
    intro l
    induction l with
    | nil => intro a _; simp
    | cons x l ih =>
      intro a ha
      rw [List.foldl_cons, ih _ (by simpa [Array.size_setIfInBounds] using ha)]
      have hg : (a.setIfInBounds x.1 true).getD j.1 false =
          if x = j then true else a.getD j.1 false :=
        arrGetD_setIfInBounds ha x j true
      change ((a.setIfInBounds x.1 true).getD j.1 false || decide (j ∈ l)) = _
      rw [hg]
      by_cases hxj : x = j
      · subst hxj; simp
      · have hjx : j ≠ x := fun h ↦ hxj h.symm
        simp [hxj, hjx]
  have hr := h xs (Array.replicate n false) Array.size_replicate
  have hrep : (Array.replicate n false).getD j.1 false = false := arrGetD_replicate false j
  rw [hrep, Bool.false_or] at hr
  simpa [tMarkList, TimeM.ret_bind, tArrReplicate_ret, tFoldl_ret] using hr

theorem tMarkList_time_le (n : ℕ) (xs : List (Fin n)) :
    (tMarkList n xs).time ≤ n + 2 * xs.length + 2 := by
  simp only [tMarkList, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret]
  have h := tFoldl_time_le xs (Array.replicate n false) (fun a x ↦ tArrSet a x true) 1
    fun _ _ _ ↦ by simp
  linarith

end RAMPrimitives

/-! ### 3. Timed DFS Connected Components (`O(n + m)`) -/

section ConnectedComponents

private def unvisCount (n : ℕ) (vis : Array Bool) : ℕ :=
  ((List.finRange n).filter fun z ↦ !vis.getD z.1 false).length

private lemma unvisCount_set_lt {n : ℕ} {vis : Array Bool} (hvis : vis.size = n)
    (y : Fin n) (hy : vis.getD y.1 false = false) :
    unvisCount n (vis.setIfInBounds y.1 true) + 1 ≤ unvisCount n vis := by
  have h1 : ∀ l : List (Fin n),
      (l.filter fun z ↦ !(vis.setIfInBounds y.1 true).getD z.1 false).length +
        (if y ∈ l then 1 else 0) ≤
      (l.filter fun z ↦ !vis.getD z.1 false).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.mem_cons]
      by_cases hay : y = a
      · subst hay
        have hget : (vis.setIfInBounds y.1 true).getD y.1 false = true := by
          rw [arrGetD_setIfInBounds_bool hvis y y true]; simp
        rw [hget, hy]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          List.length_cons, true_or]
        split_ifs at ih ⊢ <;> omega
      · have hget : (vis.setIfInBounds y.1 true).getD a.1 false = vis.getD a.1 false := by
          rw [arrGetD_setIfInBounds_bool hvis y a true, ite_eq_right_iff]
          exact fun h ↦ (hay h).elim
        rw [hget]
        by_cases hva : (!vis.getD a.1 false) = true
        · simp only [hva, ↓reduceIte, List.length_cons, hay, false_or]
          omega
        · simp only [hva, hay, false_or]
          exact ih
  have hy_mem : y ∈ List.finRange n := List.mem_finRange y
  simpa [unvisCount, hy_mem] using h1 (List.finRange n)

private lemma filter_length_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx ↦ h x (by simp [hx])
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · have hq : q a = true := h a (by simp) hp
      simp [hp, hq]; omega
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

private lemma unvisCount_set_le {n : ℕ} {vis : Array Bool} (hvis : vis.size = n)
    (y : Fin n) :
    unvisCount n (vis.setIfInBounds y.1 true) ≤ unvisCount n vis := by
  refine filter_length_le_of_imp _ _ _ fun z _ hz ↦ ?_
  rw [arrGetD_setIfInBounds_bool hvis y z true] at hz
  by_cases hyz : y = z
  · subst hyz; simp at hz
  · simpa [hyz] using hz

private def tExploreItem {n : ℕ} (active : Array Bool)
    (p : Array Bool × List (Fin n)) (y : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if active.getD y.1 false && !p.1.getD y.1 false then
    ⟨(p.1.setIfInBounds y.1 true, y :: p.2), 3⟩
  else
    ⟨p, 3⟩

/-- One inner neighbor-scan step of DFS starting from vertex `x`. -/
@[nolint defsWithUnderscore]
def tExploreStep {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (x : Fin n) (stack : List (Fin n)) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  tFoldl (G.adj x) (vis, stack) (tExploreItem active)

private lemma tExploreStep_size {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (stack : List (Fin n)) :
    (tExploreStep G active vis x stack).ret.1.size = n := by
  simp only [tExploreStep, tFoldl_ret]
  have h : ∀ (l : List (Fin n)) (p : Array Bool × List (Fin n)), p.1.size = n →
      (l.foldl (fun q y ↦ (tExploreItem active q y).ret) p).1.size = n := by
    intro l; induction l with
    | nil => intro p hp; exact hp
    | cons y l ih =>
      intro p hp
      rw [List.foldl_cons]
      refine ih _ ?_
      dsimp only [tExploreItem]
      by_cases hc : (active.getD y.1 false && !p.1.getD y.1 false) = true
      · simp only [hc, ↓reduceIte, Array.size_setIfInBounds, hp]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hp]
  exact h (G.adj x) (vis, stack) hvis

private lemma tExploreStep_measure_le {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (rest : List (Fin n)) :
    2 * unvisCount n (tExploreStep G active vis x rest).ret.1 +
        (tExploreStep G active vis x rest).ret.2.length ≤
      2 * unvisCount n vis + rest.length := by
  simp only [tExploreStep, tFoldl_ret]
  have h : ∀ (l : List (Fin n)) (p : Array Bool × List (Fin n)), p.1.size = n →
      let r := l.foldl (fun q y ↦ (tExploreItem active q y).ret) p
      2 * unvisCount n r.1 + r.2.length ≤ 2 * unvisCount n p.1 + p.2.length := by
    intro l; induction l with
    | nil => intro p _; simp
    | cons y l ih =>
      intro p hp
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      by_cases hc : (active.getD y.1 false && !p.1.getD y.1 false) = true
      · have hyf : p.1.getD y.1 false = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact hc.2
        have hstep := ih (p.1.setIfInBounds y.1 true, y :: p.2)
          (by simpa [Array.size_setIfInBounds] using hp)
        have hdrop := unvisCount_set_lt hp y hyf
        dsimp only [tExploreItem] at hstep ⊢
        simp only [hc, ↓reduceIte, List.length_cons] at hstep ⊢
        omega
      · have hstep := ih p hp
        dsimp only [tExploreItem] at hstep ⊢
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact hstep
  exact h (G.adj x) (vis, rest) hvis

private lemma tExploreStep_time_le {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (x : Fin n) (rest : List (Fin n)) :
    (tExploreStep G active vis x rest).time ≤ 4 * (G.adj x).length + 1 := by
  simp only [tExploreStep]
  have h := tFoldl_time_le (G.adj x) (vis, rest) (tExploreItem active) 3 (fun b y _ ↦ by
    dsimp only [tExploreItem]
    split_ifs <;> simp)
  linarith

private def visPot {n : ℕ} (G : AdjGraph n) (vis : Array Bool) : ℕ :=
  ((List.finRange n).map fun z ↦
    if !vis.getD z.1 false then 4 * (G.adj z).length + 3 else 0).sum

private def listPot {n : ℕ} (G : AdjGraph n) (l : List (Fin n)) : ℕ :=
  (l.map fun z ↦ 4 * (G.adj z).length + 3).sum

private lemma visPot_set_of_false {n : ℕ} (G : AdjGraph n) {vis : Array Bool}
    (hvis : vis.size = n) (y : Fin n) (hy : vis.getD y.1 false = false) :
    visPot G (vis.setIfInBounds y.1 true) + (4 * (G.adj y).length + 3) = visPot G vis := by
  have hgen : ∀ l : List (Fin n), l.Nodup → y ∈ l →
      (l.map fun z ↦ if !(vis.setIfInBounds y.1 true).getD z.1 false then
        4 * (G.adj z).length + 3 else 0).sum + (4 * (G.adj y).length + 3) =
      (l.map fun z ↦ if !vis.getD z.1 false then 4 * (G.adj z).length + 3 else 0).sum := by
    intro l
    induction l with
    | nil => intro _ hmem; simp at hmem
    | cons a l ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rw [arrGetD_setIfInBounds_bool hvis y a true]
      rcases List.mem_cons.mp hmem with rfl | hyl
      · have hrest : (l.map fun z ↦ if !(vis.setIfInBounds y.1 true).getD z.1 false then
            4 * (G.adj z).length + 3 else 0).sum =
            (l.map fun z ↦ if !vis.getD z.1 false then
            4 * (G.adj z).length + 3 else 0).sum := by
          congr 1
          refine List.map_congr_left fun z hz ↦ ?_
          have hyz : y ≠ z := fun h ↦ hnd.1 (h ▸ hz)
          rw [arrGetD_setIfInBounds_bool hvis y z true,
            ite_eq_right_iff.mpr fun h ↦ (hyz h).elim]
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hy, Bool.not_false]
        omega
      · have hya : y ≠ a := fun h ↦ hnd.1 (h ▸ hyl)
        have ih' := ih hnd.2 hyl
        simp only [ite_eq_right_iff.mpr fun h ↦ (hya h).elim]
        omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange y)

private lemma tExploreStep_pot {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (rest : List (Fin n)) :
    visPot G (tExploreStep G active vis x rest).ret.1 +
        listPot G (tExploreStep G active vis x rest).ret.2 =
      visPot G vis + listPot G rest := by
  simp only [tExploreStep, tFoldl_ret]
  have hgen : ∀ (l : List (Fin n)) (p : Array Bool × List (Fin n)), p.1.size = n →
      let r := l.foldl (fun q y ↦ (tExploreItem active q y).ret) p
      visPot G r.1 + listPot G r.2 = visPot G p.1 + listPot G p.2 := by
    intro l; induction l with
    | nil => intro p _; simp
    | cons y l ih =>
      intro p hp
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      by_cases hc : (active.getD y.1 false && !p.1.getD y.1 false) = true
      · have hyf : p.1.getD y.1 false = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
        have ih' := ih (p.1.setIfInBounds y.1 true, y :: p.2)
          (by simpa [Array.size_setIfInBounds] using hp)
        have hdrop := visPot_set_of_false G hp y hyf
        dsimp only [tExploreItem] at ih' ⊢
        simp only [hc, ↓reduceIte, listPot, List.map_cons, List.sum_cons] at ih' ⊢
        omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih p hp
  exact hgen (G.adj x) (vis, rest) hvis

private lemma tExploreStep_mono {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (rest : List (Fin n)) :
    ∀ z : Fin n, vis.getD z.1 false = true →
      (tExploreStep G active vis x rest).ret.1.getD z.1 false = true := by
  simp only [tExploreStep, tFoldl_ret]
  have hgen : ∀ (l : List (Fin n)) (p : Array Bool × List (Fin n)), p.1.size = n →
      ∀ z : Fin n, p.1.getD z.1 false = true →
      (l.foldl (fun q y ↦ (tExploreItem active q y).ret) p).1.getD z.1 false = true := by
    intro l; induction l with
    | nil => intro p _ z hz; exact hz
    | cons y l ih =>
      intro p hp z hz
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      by_cases hc : (active.getD y.1 false && !p.1.getD y.1 false) = true
      · simp only [hc, ↓reduceIte]
        refine ih _ (by simpa [Array.size_setIfInBounds] using hp) z ?_
        rw [arrGetD_setIfInBounds_bool hp y z true]
        by_cases hyz : y = z <;> simp [hyz, hz]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih p hp z hz
  exact hgen (G.adj x) (vis, rest) hvis

private lemma tExploreStep_adj_vis {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (rest : List (Fin n)) :
    ∀ y ∈ G.adj x, active.getD y.1 false = true →
      (tExploreStep G active vis x rest).ret.1.getD y.1 false = true := by
  simp only [tExploreStep, tFoldl_ret]
  have hmono : ∀ (l' : List (Fin n)) (q : Array Bool × List (Fin n)) (y : Fin n),
      q.1.size = n → q.1.getD y.1 false = true →
      (l'.foldl (fun q w ↦ (tExploreItem active q w).ret) q).1.getD y.1 false = true := by
    intro l'; induction l' with
    | nil => intro q _ _ hq; exact hq
    | cons a l' ih' =>
      intro q y hqs hq
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      by_cases hca : (active.getD a.1 false && !q.1.getD a.1 false) = true
      · simp only [hca, ↓reduceIte]
        refine ih' _ y (by simpa [Array.size_setIfInBounds] using hqs) ?_
        rw [arrGetD_setIfInBounds_bool hqs a y true]
        by_cases hay : a = y <;> simp [hay, hq]
      · simp only [hca, Bool.false_eq_true, ↓reduceIte]
        exact ih' q y hqs hq
  have hgen : ∀ (l : List (Fin n)) (p : Array Bool × List (Fin n)), p.1.size = n →
      ∀ y ∈ l, active.getD y.1 false = true →
      (l.foldl (fun q w ↦ (tExploreItem active q w).ret) p).1.getD y.1 false = true := by
    intro l; induction l with
    | nil => intro _ _ _ hy; simp at hy
    | cons w l ih =>
      intro p hp y hy hact
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      rcases List.mem_cons.mp hy with rfl | hyl
      · by_cases hc : (active.getD y.1 false && !p.1.getD y.1 false) = true
        · have hset : (p.1.setIfInBounds y.1 true).getD y.1 false = true := by
            rw [arrGetD_setIfInBounds_bool hp y y true]; simp
          simp only [hc, ↓reduceIte]
          exact hmono l (p.1.setIfInBounds y.1 true, y :: p.2) y
            (by simpa [Array.size_setIfInBounds] using hp) hset
        · have hyvis : p.1.getD y.1 false = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hc
            cases hgv : p.1.getD y.1 false
            · exact (hc hact hgv).elim
            · rfl
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact hmono l p y hp hyvis
      · by_cases hc : (active.getD w.1 false && !p.1.getD w.1 false) = true
        · simp only [hc, ↓reduceIte]
          exact ih _ (by simpa [Array.size_setIfInBounds] using hp) y hyl hact
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact ih p hp y hyl hact
  exact hgen (G.adj x) (vis, rest) hvis

private lemma tExploreStep_spec {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (x : Fin n) (rest : List (Fin n))
    (hrest_vis : ∀ z ∈ rest, vis.getD z.1 false = true) :
    let res := (tExploreStep G active vis x rest).ret
    (∀ z : Fin n, res.1.getD z.1 false = true →
      vis.getD z.1 false = true ∨ (z ∈ res.2 ∧ z ∉ rest)) ∧
    (∀ z ∈ res.2, z ∈ rest ∨
      (z ∈ G.adj x ∧ active.getD z.1 false = true ∧ vis.getD z.1 false = false ∧
        res.1.getD z.1 false = true)) ∧
    (∀ z ∈ rest, z ∈ res.2) ∧
    (∀ z ∈ res.2, res.1.getD z.1 false = true) ∧
    (rest.Nodup → res.2.Nodup) := by
  simp only [tExploreStep, tFoldl_ret]
  have hgen : ∀ (l : List (Fin n)) (a : Array Bool) (st : List (Fin n)), a.size = n →
      (∀ z ∈ st, a.getD z.1 false = true) →
      let res := l.foldl (fun q y ↦ (tExploreItem active q y).ret) (a, st)
      (∀ z : Fin n, res.1.getD z.1 false = true →
        a.getD z.1 false = true ∨ (z ∈ res.2 ∧ z ∉ st)) ∧
      (∀ z ∈ res.2, z ∈ st ∨
        (z ∈ l ∧ active.getD z.1 false = true ∧ a.getD z.1 false = false ∧
          res.1.getD z.1 false = true)) ∧
      (∀ z ∈ st, z ∈ res.2) ∧
      (∀ z ∈ res.2, res.1.getD z.1 false = true) ∧
      (st.Nodup → res.2.Nodup) := by
    intro l; induction l with
    | nil =>
      intro a st _ hst
      exact ⟨fun _ hz ↦ Or.inl hz, fun _ hz ↦ Or.inl hz, fun _ hz ↦ hz, hst, fun h ↦ h⟩
    | cons y l ih =>
      intro a st ha hst
      rw [List.foldl_cons]
      dsimp only [tExploreItem]
      by_cases hc : (active.getD y.1 false && !a.getD y.1 false) = true
      · simp only [hc, ↓reduceIte]
        have hy_act : active.getD y.1 false = true := (Bool.and_eq_true _ _ |>.mp hc).1
        have hy_vis : a.getD y.1 false = false := by
          simpa using (Bool.and_eq_true _ _ |>.mp hc).2
        have hy_not_st : y ∉ st := fun hmem ↦ by
          have := hst y hmem; rw [hy_vis] at this; exact Bool.noConfusion this
        have hst' : ∀ z ∈ (y :: st), (a.setIfInBounds y.1 true).getD z.1 false = true := by
          intro z hz
          rw [arrGetD_setIfInBounds_bool ha y z true]
          rcases List.mem_cons.mp hz with hyz | hzp
          · rw [hyz]; simp
          · by_cases hyz : y = z <;> simp [hyz, hst z hzp]
        have hstep := ih (a.setIfInBounds y.1 true) (y :: st)
          (by simpa [Array.size_setIfInBounds] using ha) hst'
        refine ⟨?_, ?_, ?_, hstep.2.2.2.1,
          fun hnd ↦ hstep.2.2.2.2 (List.nodup_cons.mpr ⟨hy_not_st, hnd⟩)⟩
        · intro z hz
          rcases hstep.1 z hz with hz1 | ⟨hz2, hz3⟩
          · rw [arrGetD_setIfInBounds_bool ha y z true] at hz1
            by_cases hyz : y = z
            · rw [← hyz]; exact Or.inr ⟨hstep.2.2.1 y (by simp), hy_not_st⟩
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)] at hz1
              exact Or.inl hz1
          · exact Or.inr ⟨hz2, fun hmem ↦ hz3 (by simp [hmem])⟩
        · intro z hz
          rcases hstep.2.1 z hz with hz1 | ⟨hzl, hza, hzv, hzres⟩
          · rcases List.mem_cons.mp hz1 with hzy | hzp
            · rw [hzy]; exact Or.inr ⟨by simp, hy_act, hy_vis, hzy ▸ hstep.2.2.2.1 z hz⟩
            · exact Or.inl hzp
          · have hyz : y ≠ z := by
              intro heq; rw [heq] at hzv
              rw [arrGetD_setIfInBounds_bool ha z z true] at hzv
              simp at hzv
            rw [arrGetD_setIfInBounds_bool ha y z true,
              ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)] at hzv
            exact Or.inr ⟨by simp [hzl], hza, hzv, hzres⟩
        · intro z hz; exact hstep.2.2.1 z (by simp [hz])
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hstep := ih a st ha hst
        refine ⟨hstep.1, ?_, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
        intro z hz
        rcases hstep.2.1 z hz with hz1 | ⟨hzl, hza, hzv, hzres⟩
        · exact Or.inl hz1
        · exact Or.inr ⟨by simp [hzl], hza, hzv, hzres⟩
  exact hgen (G.adj x) vis rest hvis hrest_vis

/-- Timed DFS traversal starting from `stack` to discover one connected component of `active`. -/
@[nolint defsWithUnderscore]
def tExplore {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (stack comp : List (Fin n)) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  match stack with
  | [] => tTick (vis, comp)
  | x :: rest =>
    let step := tExploreStep G active vis x rest
    let sub := tExplore G active step.ret.1 (tExploreStep_size G active vis hvis x rest)
      step.ret.2 (x :: comp)
    ⟨sub.ret, 1 + step.time + sub.time⟩
termination_by 2 * unvisCount n vis + stack.length
decreasing_by
  have hle := tExploreStep_measure_le G active vis hvis x rest
  simp only [List.length_cons]
  omega

private lemma tExplore_size {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (stack comp : List (Fin n)) :
    (tExplore G active vis hvis stack comp).ret.1.size = n := by
  fun_induction tExplore G active vis hvis stack comp with
  | case1 vis hvis comp => simpa [tTick] using hvis
  | case2 vis hvis comp x rest step sub ih => exact ih

private lemma tExplore_pot {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (stack comp : List (Fin n)) :
    visPot G (tExplore G active vis hvis stack comp).ret.1 +
        (tExplore G active vis hvis stack comp).time ≤
      visPot G vis + listPot G stack + 1 := by
  fun_induction tExplore G active vis hvis stack comp with
  | case1 vis hvis comp => simp [tTick, listPot]
  | case2 vis hvis comp x rest step sub ih =>
    have hstep := tExploreStep_time_le G active vis x rest
    have hpot := tExploreStep_pot G active vis hvis x rest
    change visPot G sub.ret.1 + (1 + step.time + sub.time) ≤
      visPot G vis + listPot G (x :: rest) + 1
    dsimp only [step, sub] at ih ⊢
    simp only [listPot, List.map_cons, List.sum_cons] at hpot ih ⊢
    omega

private lemma tExplore_mono {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (vis : Array Bool) (hvis : vis.size = n) (stack comp : List (Fin n)) :
    ∀ z : Fin n, vis.getD z.1 false = true →
      (tExplore G active vis hvis stack comp).ret.1.getD z.1 false = true := by
  fun_induction tExplore G active vis hvis stack comp with
  | case1 vis hvis comp => intro z hz; exact hz
  | case2 vis hvis comp x rest step sub ih =>
    intro z hz
    exact ih z (tExploreStep_mono G active vis hvis x rest z hz)

private lemma tExplore_spec {n : ℕ} (G : AdjGraph n) (active vis0 : Array Bool)
    (hclosed0 : ∀ a b : Fin n, vis0.getD a.1 false = true → active.getD b.1 false = true →
      G.toSimpleGraph.Adj a b → vis0.getD b.1 false = true)
    (r : Fin n) (vis : Array Bool) (hvis : vis.size = n) (stack comp : List (Fin n))
    (hr_in : r ∈ stack ∨ r ∈ comp)
    (hmono0 : ∀ z : Fin n, vis0.getD z.1 false = true → vis.getD z.1 false = true)
    (hpart : ∀ z : Fin n,
      (vis.getD z.1 false = true ∧ vis0.getD z.1 false = false) ↔ (z ∈ stack ∨ z ∈ comp))
    (hact_st : ∀ z ∈ stack, active.getD z.1 false = true)
    (hact_cp : ∀ z ∈ comp, active.getD z.1 false = true)
    (hnd_st : stack.Nodup) (hnd_cp : comp.Nodup)
    (hdisj : ∀ z ∈ comp, z ∉ stack)
    (hclosed_cp : ∀ x ∈ comp, ∀ y ∈ G.adj x, active.getD y.1 false = true →
      vis.getD y.1 false = true)
    (hreach : ∀ z, z ∈ stack ∨ z ∈ comp →
      ∃ p : G.toSimpleGraph.Walk r z, ∀ w ∈ p.support, w ∈ stack ∨ w ∈ comp) :
    let out := (tExplore G active vis hvis stack comp).ret
    out.1.size = n ∧
    (∀ z : Fin n, vis0.getD z.1 false = true → out.1.getD z.1 false = true) ∧
    (∀ z : Fin n,
      (out.1.getD z.1 false = true ∧ vis0.getD z.1 false = false) ↔ z ∈ out.2) ∧
    out.2.Nodup ∧ r ∈ out.2 ∧
    (∀ z ∈ out.2, active.getD z.1 false = true) ∧
    (∀ x ∈ out.2, ∀ y ∈ G.adj x, active.getD y.1 false = true → y ∈ out.2) ∧
    (∀ a b : Fin n, out.1.getD a.1 false = true → active.getD b.1 false = true →
      G.toSimpleGraph.Adj a b → out.1.getD b.1 false = true) ∧
    (G.toSimpleGraph.induce {z | z ∈ out.2}).Connected := by
  fun_induction tExplore G active vis hvis stack comp with
  | case1 vis hvis comp =>
    intro out
    dsimp only [out, tTick_ret]
    have hcomp_iff : ∀ z : Fin n,
        (vis.getD z.1 false = true ∧ vis0.getD z.1 false = false) ↔ z ∈ comp := by
      intro z; simpa using hpart z
    have hr_cp : r ∈ comp := by rcases hr_in with h | h <;> [simp at h; exact h]
    have hcl : ∀ x ∈ comp, ∀ y ∈ G.adj x, active.getD y.1 false = true → y ∈ comp := by
      intro x hx y hy hact
      have hy_vis := hclosed_cp x hx y hy hact
      refine (hcomp_iff y).mp ⟨hy_vis, ?_⟩
      cases hy0 : vis0.getD y.1 false
      · rfl
      · exfalso
        have hx_vis0 : vis0.getD x.1 false = false := ((hcomp_iff x).mpr hx).2
        have hx_act : active.getD x.1 false = true := hact_cp x hx
        have hbad := hclosed0 y x hy0 hx_act (G.symm x y hy)
        rw [hx_vis0] at hbad; exact Bool.noConfusion hbad
    have hcl_vis : ∀ a b : Fin n, vis.getD a.1 false = true → active.getD b.1 false = true →
        G.toSimpleGraph.Adj a b → vis.getD b.1 false = true := by
      intro a b ha hb hadj
      cases ha0 : vis0.getD a.1 false
      · have ha_cp : a ∈ comp := (hcomp_iff a).mp ⟨ha, ha0⟩
        exact hclosed_cp a ha_cp b hadj hb
      · exact hmono0 b (hclosed0 a b ha0 hb hadj)
    have hconn : (G.toSimpleGraph.induce {z | z ∈ comp}).Connected := by
      refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨r, hr_cp⟩⟩ }
      obtain ⟨pa, hpa⟩ := hreach a (Or.inr ha)
      obtain ⟨pb, hpb⟩ := hreach b (Or.inr hb)
      have ha' : (G.toSimpleGraph.induce {z | z ∈ comp}).Reachable ⟨r, hr_cp⟩ ⟨a, ha⟩ :=
        ⟨pa.induce {z | z ∈ comp} fun w hw ↦ by
          rcases hpa w hw with h | h <;> [simp at h; exact h]⟩
      have hb' : (G.toSimpleGraph.induce {z | z ∈ comp}).Reachable ⟨r, hr_cp⟩ ⟨b, hb⟩ :=
        ⟨pb.induce {z | z ∈ comp} fun w hw ↦ by
          rcases hpb w hw with h | h <;> [simp at h; exact h]⟩
      exact ha'.symm.trans hb'
    exact ⟨hvis, hmono0, hcomp_iff, hnd_cp, hr_cp, hact_cp, hcl, hcl_vis, hconn⟩
  | case2 vis hvis comp x rest step sub ih =>
    have hrest_vis : ∀ z ∈ rest, vis.getD z.1 false = true := fun z hz ↦
      ((hpart z).mpr (Or.inl (by simp [hz]))).1
    have hstep := tExploreStep_spec G active vis hvis x rest hrest_vis
    let res := step.ret
    have hx_vis : vis.getD x.1 false = true := ((hpart x).mpr (Or.inl (by simp))).1
    have hx_v0 : vis0.getD x.1 false = false := ((hpart x).mpr (Or.inl (by simp))).2
    have hx_act : active.getD x.1 false = true := hact_st x (by simp)
    have hnd_xr := List.nodup_cons.mp hnd_st
    have hmono1 : ∀ z : Fin n, vis0.getD z.1 false = true → res.1.getD z.1 false = true :=
      fun z hz ↦ tExploreStep_mono G active vis hvis x rest z (hmono0 z hz)
    have hpart1 : ∀ z : Fin n,
        (res.1.getD z.1 false = true ∧ vis0.getD z.1 false = false) ↔
          (z ∈ res.2 ∨ z ∈ x :: comp) := by
      intro z; constructor
      · rintro ⟨hz1, hz0⟩
        rcases hstep.1 z hz1 with hzv | ⟨hzr, _⟩
        · rcases (hpart z).mp ⟨hzv, hz0⟩ with hz_st | hz_cp
          · rcases List.mem_cons.mp hz_st with hzx | hz_rest
            · exact Or.inr (by simp [hzx])
            · exact Or.inl (hstep.2.2.1 z hz_rest)
          · exact Or.inr (by simp [hz_cp])
        · exact Or.inl hzr
      · intro hz
        rcases hz with hz2 | hzc
        · refine ⟨hstep.2.2.2.1 z hz2, ?_⟩
          rcases hstep.2.1 z hz2 with hz_rest | ⟨_, _, hz_vf, _⟩
          · exact ((hpart z).mpr (Or.inl (by simp [hz_rest]))).2
          · cases hz0 : vis0.getD z.1 false
            · rfl
            · exfalso; have := hmono0 z hz0; rw [hz_vf] at this; exact Bool.noConfusion this
        · rcases List.mem_cons.mp hzc with hzx | hz_cp
          · rw [hzx]; exact ⟨tExploreStep_mono G active vis hvis x rest x hx_vis, hx_v0⟩
          · have h1 := (hpart z).mpr (Or.inr hz_cp)
            exact ⟨tExploreStep_mono G active vis hvis x rest z h1.1, h1.2⟩
    have hact_st1 : ∀ z ∈ res.2, active.getD z.1 false = true := by
      intro z hz
      rcases hstep.2.1 z hz with hz_rest | ⟨_, hza, _, _⟩
      · exact hact_st z (by simp [hz_rest])
      · exact hza
    have hact_cp1 : ∀ z ∈ x :: comp, active.getD z.1 false = true := by
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hz_cp
      · rw [hzx]; exact hx_act
      · exact hact_cp z hz_cp
    have hdisj1 : ∀ z ∈ x :: comp, z ∉ res.2 := by
      intro z hz hzr
      rcases List.mem_cons.mp hz with hzx | hz_cp
      · rw [hzx] at hzr
        rcases hstep.2.1 x hzr with hx_rest | ⟨_, _, hx_vf, _⟩
        · exact hnd_xr.1 hx_rest
        · rw [hx_vis] at hx_vf; exact Bool.noConfusion hx_vf
      · rcases hstep.2.1 z hzr with hz_rest | ⟨_, _, hz_vf, _⟩
        · exact hdisj z hz_cp (by simp [hz_rest])
        · have hz_vis : vis.getD z.1 false = true := ((hpart z).mpr (Or.inr hz_cp)).1
          rw [hz_vis] at hz_vf; exact Bool.noConfusion hz_vf
    have hclosed_cp1 : ∀ a ∈ x :: comp, ∀ y ∈ G.adj a, active.getD y.1 false = true →
        res.1.getD y.1 false = true := by
      intro a ha y hy hact
      rcases List.mem_cons.mp ha with hax | ha_cp
      · rw [hax] at hy
        exact tExploreStep_adj_vis G active vis hvis x rest y hy hact
      · exact tExploreStep_mono G active vis hvis x rest y (hclosed_cp a ha_cp y hy hact)
    have hsub_supp : ∀ w, w ∈ x :: rest ∨ w ∈ comp → w ∈ res.2 ∨ w ∈ x :: comp := by
      intro w hw
      rcases hw with hw1 | hw2
      · rcases List.mem_cons.mp hw1 with hwx | hwr
        · exact Or.inr (by simp [hwx])
        · exact Or.inl (hstep.2.2.1 w hwr)
      · exact Or.inr (by simp [hw2])
    have hr_in1 : r ∈ res.2 ∨ r ∈ x :: comp := hsub_supp r hr_in
    have hreach1 : ∀ z, z ∈ res.2 ∨ z ∈ x :: comp →
        ∃ p : G.toSimpleGraph.Walk r z, ∀ w ∈ p.support, w ∈ res.2 ∨ w ∈ x :: comp := by
      intro z hz
      rcases hz with hz2 | hzc
      · rcases hstep.2.1 z hz2 with hz_rest | ⟨hz_adj, _, _, _⟩
        · obtain ⟨p, hp⟩ := hreach z (Or.inl (by simp [hz_rest]))
          exact ⟨p, fun w hw ↦ hsub_supp w (hp w hw)⟩
        · obtain ⟨p, hp⟩ := hreach x (Or.inl (by simp))
          have hadj : G.toSimpleGraph.Adj x z := hz_adj
          refine ⟨p.concat hadj, fun w hw ↦ ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hwp | hwz
          · exact hsub_supp w (hp w hwp)
          · rw [hwz]; exact Or.inl hz2
      · rcases List.mem_cons.mp hzc with hzx | hz_cp
        · obtain ⟨p, hp⟩ := hreach x (Or.inl (by simp))
          rw [hzx]
          exact ⟨p, fun w hw ↦ hsub_supp w (hp w hw)⟩
        · obtain ⟨p, hp⟩ := hreach z (Or.inr hz_cp)
          exact ⟨p, fun w hw ↦ hsub_supp w (hp w hw)⟩
    have hx_not_cp : x ∉ comp := fun hmem ↦ hdisj x hmem (by simp)
    exact ih hr_in1 hmono1 hpart1 hact_st1 hact_cp1 (hstep.2.2.2.2 hnd_xr.2)
      (List.nodup_cons.mpr ⟨hx_not_cp, hnd_cp⟩) hdisj1 hclosed_cp1 hreach1

private structure CompState (n : ℕ) where
  vis : Array Bool
  comps : List (List (Fin n))
  hvis : vis.size = n

private def compStep {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (st : CompState n) (r : Fin n) : TimeM ℕ (CompState n) :=
  if active.getD r.1 false && !st.vis.getD r.1 false then
    let vis1 := st.vis.setIfInBounds r.1 true
    let hvis1 : vis1.size = n := by simpa [vis1, Array.size_setIfInBounds] using st.hvis
    let out := tExplore G active vis1 hvis1 [r] []
    ⟨⟨out.ret.1, out.ret.2 :: st.comps, tExplore_size G active vis1 hvis1 [r] []⟩, 3 + out.time⟩
  else
    ⟨st, 3⟩

/-- Compute all connected components of `G` restricted to `active` (scanning roots in `U`). -/
@[nolint defsWithUnderscore]
def tComponents {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (U : List (Fin n)) : TimeM ℕ (List (List (Fin n))) :=
  let res := tFoldl U ⟨Array.replicate n false, [], Array.size_replicate⟩ (compStep G active)
  ⟨res.ret.comps, (n + 1) + res.time⟩

theorem tComponents_time_le {n : ℕ} (G : AdjGraph n) (active : Array Bool)
    (U : List (Fin n)) :
    (tComponents G active U).time ≤ 9 * n + 8 * G.numEdges + 5 * U.length + 5 := by
  have hfold : ∀ (l : List (Fin n)) (st : CompState n),
      visPot G (tFoldl l st (compStep G active)).ret.vis +
          (tFoldl l st (compStep G active)).time ≤
        visPot G st.vis + 5 * l.length + 1 := by
    intro l; induction l with
    | nil => intro st; simp [tFoldl, tTick]
    | cons r l ih =>
      intro st
      simp only [tFoldl, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
      have hih := ih (compStep G active st r).ret
      have hstep : visPot G (compStep G active st r).ret.vis +
          (compStep G active st r).time ≤ visPot G st.vis + 4 := by
        dsimp only [compStep]
        by_cases hc : (active.getD r.1 false && !st.vis.getD r.1 false) = true
        · have hr_vf : st.vis.getD r.1 false = false := by
            simpa using (Bool.and_eq_true _ _ |>.mp hc).2
          have hexp := tExplore_pot G active (st.vis.setIfInBounds r.1 true)
            (by simpa [Array.size_setIfInBounds] using st.hvis) [r] []
          have hdrop := visPot_set_of_false G st.hvis r hr_vf
          simp only [hc, ↓reduceIte, listPot, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hexp ⊢
          omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          omega
      omega
  have h0 := hfold U ⟨Array.replicate n false, [], Array.size_replicate⟩
  dsimp only at h0
  have hsum : visPot G (Array.replicate n false) =
      ((List.finRange n).map fun z ↦ 4 * (G.adj z).length + 3).sum := by
    simp only [visPot]
    congr 1
    refine List.map_congr_left fun z _ ↦ ?_
    rw [arrGetD_replicate_bool false z]; rfl
  have hlin : ∀ l : List (Fin n),
      (l.map fun z ↦ 4 * (G.adj z).length + 3).sum =
        4 * (l.map fun z ↦ (G.adj z).length).sum + 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have hdeg := G.sumDeg_eq_two_mul_numEdges
  rw [AdjGraph.sumDeg] at hdeg
  have hvis0 : visPot G (Array.replicate n false) ≤ 8 * G.numEdges + 3 * n := by
    rw [hsum, hlin (List.finRange n), List.length_finRange]
    omega
  dsimp only [tComponents]
  omega

/-- A list of vertices `M` is a computable connected component of `G` restricted to `active`. -/
@[expose, nolint defsWithUnderscore]
def IsCompList {n : ℕ} (G : AdjGraph n) (active : Array Bool) (M : List (Fin n)) : Prop :=
  M ≠ [] ∧ M.Nodup ∧ (∀ z ∈ M, active.getD z.1 false = true) ∧
    (G.toSimpleGraph.induce {z | z ∈ M}).Connected ∧
    (∀ x ∈ M, ∀ y ∈ G.adj x, active.getD y.1 false = true → y ∈ M)

theorem isCompList_iff {n : ℕ} (G : AdjGraph n) (active : Array Bool) (M : List (Fin n)) :
    IsCompList G active M ↔
      M ≠ [] ∧ M.Nodup ∧ (∀ z ∈ M, active.getD z.1 false = true) ∧
        (G.toSimpleGraph.induce {z | z ∈ M}).Connected ∧
        (∀ x ∈ M, ∀ y ∈ G.adj x, active.getD y.1 false = true → y ∈ M) := by rfl

theorem tComponents_spec {n : ℕ} (G : AdjGraph n) (active : Array Bool) (U : List (Fin n)) :
    let Ms := (tComponents G active U).ret
    (∀ M ∈ Ms, IsCompList G active M) ∧
    Ms.Pairwise (fun A B ↦ ∀ z ∈ A, z ∉ B) ∧
    (∀ r ∈ U, active.getD r.1 false = true → ∃ M ∈ Ms, r ∈ M) := by
  have hfold : ∀ (l : List (Fin n)) (st : CompState n),
      (∀ M ∈ st.comps, IsCompList G active M) →
      st.comps.Pairwise (fun A B ↦ ∀ z ∈ A, z ∉ B) →
      (∀ a b : Fin n, st.vis.getD a.1 false = true → active.getD b.1 false = true →
        G.toSimpleGraph.Adj a b → st.vis.getD b.1 false = true) →
      (∀ z : Fin n, st.vis.getD z.1 false = true ↔ ∃ M ∈ st.comps, z ∈ M) →
      let fin := (tFoldl l st (compStep G active)).ret
      (∀ M ∈ fin.comps, IsCompList G active M) ∧
      fin.comps.Pairwise (fun A B ↦ ∀ z ∈ A, z ∉ B) ∧
      (∀ z : Fin n, fin.vis.getD z.1 false = true ↔ ∃ M ∈ fin.comps, z ∈ M) ∧
      (∀ r ∈ l, active.getD r.1 false = true → fin.vis.getD r.1 false = true) := by
    intro l; induction l with
    | nil =>
      intro st hMs hpw hcl hcov
      exact ⟨hMs, hpw, hcov, fun _ hr ↦ by simp at hr⟩
    | cons r l ih =>
      intro st hMs hpw hcl hcov
      simp only [tFoldl, TimeM.ret_bind]
      let st' := (compStep G active st r).ret
      have hst' :
          (∀ M ∈ st'.comps, IsCompList G active M) ∧
          st'.comps.Pairwise (fun A B ↦ ∀ z ∈ A, z ∉ B) ∧
          (∀ a b : Fin n, st'.vis.getD a.1 false = true → active.getD b.1 false = true →
            G.toSimpleGraph.Adj a b → st'.vis.getD b.1 false = true) ∧
          (∀ z : Fin n, st'.vis.getD z.1 false = true ↔ ∃ M ∈ st'.comps, z ∈ M) ∧
          (active.getD r.1 false = true → st'.vis.getD r.1 false = true) := by
        dsimp only [st', compStep]
        by_cases hc : (active.getD r.1 false && !st.vis.getD r.1 false) = true
        · have hr_act : active.getD r.1 false = true := (Bool.and_eq_true _ _ |>.mp hc).1
          have hr_vf : st.vis.getD r.1 false = false := by
            simpa using (Bool.and_eq_true _ _ |>.mp hc).2
          let vis1 := st.vis.setIfInBounds r.1 true
          have hvis1 : vis1.size = n := by simpa [vis1, Array.size_setIfInBounds] using st.hvis
          have hmono0 : ∀ z : Fin n, st.vis.getD z.1 false = true → vis1.getD z.1 false = true := by
            intro z hz
            dsimp only [vis1]
            rw [arrGetD_setIfInBounds_bool st.hvis r z true]
            by_cases hrz : r = z <;> simp [hrz, hz]
          have hpart0 : ∀ z : Fin n,
              (vis1.getD z.1 false = true ∧ st.vis.getD z.1 false = false) ↔
                (z ∈ [r] ∨ z ∈ ([] : List (Fin n))) := by
            intro z
            dsimp only [vis1]
            rw [arrGetD_setIfInBounds_bool st.hvis r z true]
            by_cases hrz : r = z
            · subst hrz; simp [hr_vf]
            · simp [hrz, Ne.symm hrz]
          have hout := tExplore_spec G active st.vis hcl r vis1 hvis1 [r] []
            (Or.inl (by simp)) hmono0 hpart0
            (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rw [hz]; exact hr_act)
            (fun _ hz ↦ by simp at hz) (List.nodup_singleton r) List.nodup_nil
            (fun _ hz ↦ by simp at hz) (fun _ hx ↦ by simp at hx)
            (fun z hz ↦ by
              rcases hz with h1 | h2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rw [h1]
                exact ⟨SimpleGraph.Walk.nil, fun w hw ↦ by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
                    or_false] at hw
                  rw [hw]; exact Or.inl (by simp)⟩
              · simp at h2)
          simp only [hc, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro M hM
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact ⟨List.ne_nil_of_mem hout.2.2.2.2.1, hout.2.2.2.1, hout.2.2.2.2.2.1,
                hout.2.2.2.2.2.2.2.2, hout.2.2.2.2.2.2.1⟩
            · exact hMs M hM'
          · refine List.pairwise_cons.mpr ⟨fun B hB z hzM hzB ↦ ?_, hpw⟩
            have hz0 : st.vis.getD z.1 false = true := (hcov z).mpr ⟨B, hB, hzB⟩
            have hzf := (hout.2.2.1 z).mpr hzM
            rw [hz0] at hzf; exact Bool.noConfusion hzf.2
          · exact hout.2.2.2.2.2.2.2.1
          · intro z; constructor
            · intro hz
              cases hz0 : st.vis.getD z.1 false
              · exact ⟨_, List.mem_cons_self, (hout.2.2.1 z).mp ⟨hz, hz0⟩⟩
              · obtain ⟨M, hM, hzM⟩ := (hcov z).mp hz0
                exact ⟨M, List.mem_cons_of_mem _ hM, hzM⟩
            · rintro ⟨M, hM, hzM⟩
              rcases List.mem_cons.mp hM with rfl | hM'
              · exact ((hout.2.2.1 z).mpr hzM).1
              · exact hout.2.1 z ((hcov z).mpr ⟨M, hM', hzM⟩)
          · intro _; exact ((hout.2.2.1 r).mpr hout.2.2.2.2.1).1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hMs, hpw, hcl, hcov, fun hr_act ↦ ?_⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hc
          cases hrv : st.vis.getD r.1 false
          · exact (hc hr_act hrv).elim
          · rfl
      have hrec := ih st' hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun x hx hxact ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxl
      · have hmono_fin : ∀ (l' : List (Fin n)) (p : CompState n),
            (∀ a : Fin n, p.vis.getD a.1 false = true →
              (tFoldl l' p (compStep G active)).ret.vis.getD a.1 false = true) := by
          intro l'; induction l' with
          | nil => intro p a ha; exact ha
          | cons y l' ih' =>
            intro p a ha
            simp only [tFoldl, TimeM.ret_bind]
            refine ih' (compStep G active p y).ret a ?_
            dsimp only [compStep]
            by_cases hcy : (active.getD y.1 false && !p.vis.getD y.1 false) = true
            · simp only [hcy, ↓reduceIte]
              refine tExplore_mono G active _ _ [y] [] a ?_
              rw [arrGetD_setIfInBounds_bool p.hvis y a true]
              by_cases hya : y = a <;> simp [hya, ha]
            · simp only [hcy, Bool.false_eq_true, ↓reduceIte]
              exact ha
        exact hmono_fin l st' x (hst'.2.2.2.2 hxact)
      · exact hrec.2.2.2 x hxl hxact
  have hinit := hfold U ⟨Array.replicate n false, [], Array.size_replicate⟩
    (fun _ hM ↦ by simp at hM) List.Pairwise.nil
    (fun a _ ha ↦ by
      dsimp only at ha
      rw [arrGetD_replicate_bool false a] at ha
      exact Bool.noConfusion ha)
    (fun z ↦ by
      dsimp only
      rw [arrGetD_replicate_bool false z]; simp)
  simpa only [tComponents, TimeM.ret_bind, tArrReplicate_ret, TimeM.ret_pure] using
    ⟨hinit.1, hinit.2.1, fun r hr hract ↦ (hinit.2.2.1 r).mp (hinit.2.2.2 r hr hract)⟩

end ConnectedComponents

end Papers.arxiv_2602_19189
