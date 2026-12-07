module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_26538.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Computing All Vertex-Paths and Exact Worst-Case Complexity

This module formalizes Appendix A (`sec:computingpaths`, Algorithm 5 `alg:computeallvpaths`,
Equation (3) `eq:bigcomplex`, `main.tex:1069-1114`) of Ulrich Vogl and Markus Siegle,
*Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`).

It builds directly on `Cslib.Algorithms.Lean.TimeM` for operation-counted execution and
`CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` for topological sorting of finite DAGs.

## Main definitions

* `Papers.arxiv_2603_26538.vertexPathInnerSum`: the inner sum
  `∑_{j=1}^k C(k - 1, j - 1) · j` (`main.tex:1106`).
* `Papers.arxiv_2603_26538.vertexPathWorstCaseOps`: Equation (3) (`eq:bigcomplex`),
  `∑_{k=1}^{n-1} (n - k) ∑_{j=1}^k C(k - 1, j - 1) · j` (`main.tex:1109`).
* `Papers.arxiv_2603_26538.computeAllVertexPathsTimed`: executable Algorithm 5
  (`ComputeAllVertexPaths`, `main.tex:1073-1096`) instrumented in `TimeM ℕ`.
* `Papers.arxiv_2603_26538.allVertexPaths`, `allNontrivialVertexPaths`: lists of all
  directed vertex-paths (of length `≥ 0` and edge-length `≥ 1`).

## Main results

* `Papers.arxiv_2603_26538.vertexPathInnerSum_eq`: closed form `(k + 1) · 2^(k - 2)` for `k ≥ 2`.
* `Papers.arxiv_2603_26538.eq_bigcomplex_identity`: exact closed form of Equation (3),
  `vertexPathWorstCaseOps n = (2 * n - 4) * 2 ^ (n - 2) + 1` for `n ≥ 2`.
* `Papers.arxiv_2603_26538.mem_computeAllVertexPaths_iff`: soundness and completeness of
  Algorithm 5 (`ComputeAllVertexPaths`).
* `Papers.arxiv_2603_26538.length_allNontrivialVertexPaths_le`: every acyclic digraph on `N`
  vertices has at most `2^N - (N + 1)` vertex-paths of edge-length `≥ 1`.
* `Papers.arxiv_2603_26538.computeAllVertexPathsTimed_time_le`: for every finite acyclic
  digraph on `N` vertices, `(computeAllVertexPathsTimed D).time ≤ N + vertexPathWorstCaseOps N`
  and `≤ 2 * N * 2^N` (`O(N · 2^N)`).
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DFS
open scoped List

/-! ### Exact combinatorial identities (Appendix A, Equation (3), `main.tex:1106-1112`) -/

/-- The inner binomial sum `∑_{j=1}^k C(k - 1, j - 1) · j` (`main.tex:1106`). -/
def vertexPathInnerSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, Nat.choose (k - 1) (j - 1) * j

/-- Equation (3) (`eq:bigcomplex`, `main.tex:1109`):
`∑_{k=1}^{n-1} (n - k) · ∑_{j=1}^k C(k - 1, j - 1) · j`. -/
def vertexPathWorstCaseOps (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (n - 1), (n - k) * vertexPathInnerSum k

/-- Helper: `2 * ∑_{i=0}^m C(m, i) * (i + 1) = (m + 2) * 2^m`. -/
private theorem two_mul_sum_choose_mul_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range (m + 1), Nat.choose m i * (i + 1) = (m + 2) * 2 ^ m := by
  have h1 : ∑ i ∈ Finset.range (m + 1), Nat.choose m i * (i + 1) =
      (∑ i ∈ Finset.range (m + 1), Nat.choose m i * i) +
      (∑ i ∈ Finset.range (m + 1), Nat.choose m i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum : ∑ i ∈ Finset.range (m + 1), Nat.choose m i = 2 ^ m := Nat.sum_range_choose m
  have hmul : 2 * ∑ i ∈ Finset.range (m + 1), Nat.choose m i * i = m * 2 ^ m := by
    have hrev : ∑ i ∈ Finset.range (m + 1), Nat.choose m i * i =
        ∑ i ∈ Finset.range (m + 1), Nat.choose m i * (m - i) := by
      rw [← Finset.sum_range_reflect (fun i ↦ Nat.choose m i * i) (m + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have heq : m + 1 - 1 - i = m - i := by omega
      rw [heq, Nat.choose_symm him]
    have hadd : (∑ i ∈ Finset.range (m + 1), Nat.choose m i * i) +
        (∑ i ∈ Finset.range (m + 1), Nat.choose m i * (m - i)) = m * 2 ^ m := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ Finset.range (m + 1), (Nat.choose m i * i + Nat.choose m i * (m - i))
          = ∑ i ∈ Finset.range (m + 1), Nat.choose m i * m := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            rw [← Nat.mul_add, Nat.add_sub_of_le him]
        _ = (∑ i ∈ Finset.range (m + 1), Nat.choose m i) * m := by
            rw [Finset.sum_mul]
        _ = 2 ^ m * m := by rw [hsum]
        _ = m * 2 ^ m := Nat.mul_comm _ _
    omega
  rw [h1, Nat.mul_add, hmul, hsum]
  ring

/-- Doubled closed form of the inner sum for all `k ≥ 1`:
`2 * vertexPathInnerSum k = (k + 1) * 2 ^ (k - 1)`. -/
theorem two_mul_vertexPathInnerSum {k : ℕ} (hk : 1 ≤ k) :
    2 * vertexPathInnerSum k = (k + 1) * 2 ^ (k - 1) := by
  have hshift : vertexPathInnerSum k =
      ∑ i ∈ Finset.range k, Nat.choose (k - 1) i * (i + 1) := by
    unfold vertexPathInnerSum
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩
      exact Finset.mem_range.2 (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      rcases Finset.mem_Icc.1 hj₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.1 hj₂ with ⟨h2, _⟩
      omega
    · intro i hi
      have hik : i < k := Finset.mem_range.1 hi
      exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.1 hj with ⟨h1, _⟩
      have : j - 1 + 1 = j := by omega
      rw [this]
  rw [hshift]
  have hk' : k = (k - 1) + 1 := by omega
  have h := two_mul_sum_choose_mul_succ (k - 1)
  rw [← hk'] at h
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h2] at h
  exact h

/-- Closed form of the inner sum (`main.tex:1112`):
`vertexPathInnerSum k = (k + 1) * 2 ^ (k - 2)` for `k ≥ 2`. -/
theorem vertexPathInnerSum_eq {k : ℕ} (hk : 2 ≤ k) :
    vertexPathInnerSum k = (k + 1) * 2 ^ (k - 2) := by
  have h := two_mul_vertexPathInnerSum (by omega : 1 ≤ k)
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.mul_left_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h

/-- Partial sum of `vertexPathInnerSum`: `∑_{k=1}^n vertexPathInnerSum k = n * 2^(n - 1)`
for all `n ≥ 1`. -/
theorem sum_vertexPathInnerSum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, vertexPathInnerSum k = n * 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [vertexPathInnerSum]
    | succ r =>
      have hsplit : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
      have hlast : vertexPathInnerSum (r + 2) = (r + 3) * 2 ^ r := by
        simpa using vertexPathInnerSum_eq (k := r + 2) (by omega)
      rw [hlast]
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, Nat.mul_comm]
      calc (r + 3) * 2 ^ r + (r + 1) * 2 ^ (r + 1 - 1)
          = (r + 3) * 2 ^ r + (r + 1) * 2 ^ r := by simp
        _ = (r + 2) * (2 * 2 ^ r) := by ring
        _ = (r + 2) * 2 ^ (r + 2 - 1) := by rw [← hpow]; simp

/-- **Appendix A, Equation (3) (`eq:bigcomplex`, `main.tex:1109-1112`)**:
For every `n ≥ 2`,
`∑_{k=1}^{n-1} (n - k) ∑_{j=1}^k C(k - 1, j - 1) · j = (2n - 4) · 2^(n - 2) + 1`. -/
theorem eq_bigcomplex_identity {n : ℕ} (hn : 2 ≤ n) :
    vertexPathWorstCaseOps n = (2 * n - 4) * 2 ^ (n - 2) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp [vertexPathWorstCaseOps, vertexPathInnerSum]
      | succ q =>
        have hstep : vertexPathWorstCaseOps (q + 3) =
            vertexPathWorstCaseOps (q + 2) + ∑ k ∈ Finset.Icc 1 (q + 2), vertexPathInnerSum k := by
          unfold vertexPathWorstCaseOps
          have h1 : q + 3 - 1 = q + 2 := by omega
          have h2 : q + 2 - 1 = q + 1 := by omega
          rw [h1, h2]
          have hsplit : Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hcongr : ∑ k ∈ Finset.Icc 1 (q + 1), (q + 3 - k) * vertexPathInnerSum k =
              (∑ k ∈ Finset.Icc 1 (q + 1), (q + 2 - k) * vertexPathInnerSum k) +
              (∑ k ∈ Finset.Icc 1 (q + 1), vertexPathInnerSum k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rcases Finset.mem_Icc.1 hk with ⟨_, hle⟩
            have hsub : q + 3 - k = (q + 2 - k) + 1 := by omega
            rw [hsub, Nat.add_mul, one_mul]
          rw [hcongr]
          have hlast : (q + 3 - (q + 2)) * vertexPathInnerSum (q + 2) =
              vertexPathInnerSum (q + 2) := by simp
          rw [hlast]
          linarith
        have hih : vertexPathWorstCaseOps (q + 2) =
            (2 * (q + 2) - 4) * 2 ^ (q + 2 - 2) + 1 := ih (by omega)
        rw [hstep, hih, sum_vertexPathInnerSum (by omega)]
        have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ, Nat.mul_comm]
        have heq1 : q + 3 - 2 = q + 1 := by omega
        have heq2 : q + 2 - 2 = q := by omega
        have heq3 : q + 2 - 1 = q + 1 := by omega
        have heq4 : 2 * (q + 3) - 4 = 2 * q + 2 := by omega
        have heq5 : 2 * (q + 2) - 4 = 2 * q := by omega
        rw [heq1, heq2, heq3, heq4, heq5, hpow]
        ring

/-- Elementary upper bound: `vertexPathWorstCaseOps n ≤ n * 2^n` for all `n`. -/
theorem vertexPathWorstCaseOps_le (n : ℕ) : vertexPathWorstCaseOps n ≤ n * 2 ^ n := by
  by_cases h2 : 2 ≤ n
  · rw [eq_bigcomplex_identity h2]
    have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have hsub : n = (n - 2) + 2 := by omega
      conv_lhs => rw [hsub]
      rw [pow_add]
      ring
    rw [hpow]
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    have hsub1 : 2 * n - 4 + 1 ≤ 4 * n := by omega
    calc (2 * n - 4) * 2 ^ (n - 2) + 1
        ≤ (2 * n - 4) * 2 ^ (n - 2) + 1 * 2 ^ (n - 2) := by omega
      _ = (2 * n - 4 + 1) * 2 ^ (n - 2) := by ring
      _ ≤ (4 * n) * 2 ^ (n - 2) := Nat.mul_le_mul_right _ hsub1
      _ = n * (4 * 2 ^ (n - 2)) := by ring
  · have hsub : n - 1 = 0 := by omega
    simp [vertexPathWorstCaseOps, hsub]

/-! ### Bridging `Digraph` to `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` -/

section TopoBridge

/-- Adjacency list representation of a finite decidable `Digraph W`. -/
noncomputable def digraphAdjList {W : Type*} [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
    (u : W) : List W :=
  (Finset.univ.filter (fun v : W ↦ D.Adj u v)).toList

/-- Edges of `digraphAdjList D` coincide exactly with `D.Adj`. -/
theorem edge_digraphAdjList_iff {W : Type*} [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
    (u v : W) : Edge (digraphAdjList D) u v ↔ D.Adj u v := by
  simp [Edge, digraphAdjList]

/-- `digraphAdjList D u` is duplicate-free. -/
theorem nodup_digraphAdjList {W : Type*} [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
    (u : W) : (digraphAdjList D u).Nodup :=
  Finset.nodup_toList _

/-- Topological ordering of `D` computed via `Cslib.Algorithms.Lean.DFS.topologicalSort`. -/
noncomputable def dagTopoOrder {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W)
    [DecidableRel D.Adj] : List W :=
  topologicalSort (digraphAdjList D) Finset.univ.toList

/-- For any finite acyclic digraph `D`, `dagTopoOrder D` is a valid topological order. -/
theorem isTopologicalOrder_dagTopoOrder {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W)
    [DecidableRel D.Adj] (hacyc : Relation.Acyclic D.Adj) :
    IsTopologicalOrder (digraphAdjList D) (dagTopoOrder D) := by
  rw [dagTopoOrder, isTopologicalOrder_topologicalSort_iff
    (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v))]
  refine ⟨fun v hv ↦ hacyc.irrefl v ?_⟩
  have hlift : ∀ {a b : W}, Relation.TransGen (Edge (digraphAdjList D)) a b →
      Relation.TransGen D.Adj a b := by
    intro a b hab
    induction hab with
    | single h => exact .single ((edge_digraphAdjList_iff D _ _).1 h)
    | tail _ h ih => exact .tail ih ((edge_digraphAdjList_iff D _ _).1 h)
  exact hlift hv

/-- Length of a topological order equals `Fintype.card W`. -/
theorem length_eq_card_of_isTopologicalOrder {W : Type*} [Fintype W] {adj : W → List W}
    {l : List W} (hl : IsTopologicalOrder adj l) : l.length = Fintype.card W := by
  classical
  have huniv : l.toFinset = Finset.univ := by
    ext v
    simp [hl.mem v]
  rw [← List.toFinset_card_of_nodup hl.nodup, huniv, Finset.card_univ]

/-- Positions in a topological order strictly increase along every edge. -/
theorem idxOf_lt_of_adj {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] {l : List W} (hl : IsTopologicalOrder (digraphAdjList D) l)
    {u v : W} (huv : D.Adj u v) : l.idxOf u < l.idxOf v := by
  have hsub : [u, v] <+ l := hl.sublist u v ((edge_digraphAdjList_iff D u v).2 huv)
  have haux : ∀ {xs : List W} {a b : W}, xs.Nodup → [a, b] <+ xs → xs.idxOf a < xs.idxOf b := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; simp at h
    | cons x rest ih =>
      intro a b hnd h
      rw [List.nodup_cons] at hnd
      rcases List.sublist_cons_iff.1 h with h' | ⟨r, hr, hrl⟩
      · have ha : x ≠ a := fun hxa ↦ hnd.1 (hxa ▸ h'.subset List.mem_cons_self)
        have hb : x ≠ b := fun hxb ↦ hnd.1 (hxb ▸ h'.subset (by simp))
        rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
        exact Nat.succ_lt_succ (ih hnd.2 h')
      · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
        subst hxa
        have hb : x ≠ b := fun hxb ↦ hnd.1 (hxb ▸ List.singleton_sublist.1 hrl)
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
        exact Nat.succ_pos _
  exact haux hl.nodup hsub

/-- Positions in a topological order are injective on `W`. -/
theorem idxOf_injective_of_isTopologicalOrder {W : Type*} [DecidableEq W] {adj : W → List W}
    {l : List W} (hl : IsTopologicalOrder adj l) :
    Function.Injective (fun w : W ↦ l.idxOf w) := by
  intro a b hab
  have ha : l.idxOf a < l.length := List.idxOf_lt_length_iff.2 (hl.mem a)
  have hb : l.idxOf b < l.length := List.idxOf_lt_length_iff.2 (hl.mem b)
  have hga : l[l.idxOf a]'ha = a := List.getElem_idxOf ha
  have hgb : l[l.idxOf b]'hb = b := List.getElem_idxOf hb
  rw [← hga, ← hgb]
  congr 1

/-- Every directed vertex-path in a DAG is strictly increasing in topological rank. -/
theorem isChain_idxOf_lt_of_isVertexPath {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] {l : List W} (hl : IsTopologicalOrder (digraphAdjList D) l)
    {p : List W} (hp : StDAG.IsVertexPath D p) :
    p.IsChain (fun a b ↦ l.idxOf a < l.idxOf b) :=
  List.IsChain.imp (fun _ _ h ↦ idxOf_lt_of_adj hl h) hp.isChain

/-- Any two directed vertex-paths with the same vertex set are equal. -/
theorem eq_of_toFinset_eq_of_isVertexPath {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] {l : List W} (hl : IsTopologicalOrder (digraphAdjList D) l)
    {p q : List W} (hp : StDAG.IsVertexPath D p) (hq : StDAG.IsVertexPath D q)
    (heq : p.toFinset = q.toFinset) : p = q := by
  have hp_pw : p.Pairwise (fun a b ↦ l.idxOf a < l.idxOf b) :=
    List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath hl hp)
  have hq_pw : q.Pairwise (fun a b ↦ l.idxOf a < l.idxOf b) :=
    List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath hl hq)
  have haux : ∀ {xs ys : List W},
      xs.Pairwise (fun a b ↦ l.idxOf a < l.idxOf b) →
      ys.Pairwise (fun a b ↦ l.idxOf a < l.idxOf b) →
      (∀ w, w ∈ xs ↔ w ∈ ys) → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ _ hmem
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hmem y).2 List.mem_cons_self) (by simp)
    | cons x xt ih =>
      intro ys hxp hyp hmem
      cases ys with
      | nil => exact absurd ((hmem x).1 List.mem_cons_self) (by simp)
      | cons y yt =>
        rw [List.pairwise_cons] at hxp hyp
        have hxy : x = y := by
          by_contra hne
          have hx_yt : x ∈ yt := (List.mem_cons.1 ((hmem x).1 List.mem_cons_self)).resolve_left hne
          have hy_xt : y ∈ xt :=
            (List.mem_cons.1 ((hmem y).2 List.mem_cons_self)).resolve_left (Ne.symm hne)
          have h1 : l.idxOf y < l.idxOf x := hyp.1 x hx_yt
          have h2 : l.idxOf x < l.idxOf y := hxp.1 y hy_xt
          omega
        subst hxy
        congr 1
        refine ih hxp.2 hyp.2 fun w ↦ ?_
        have hwx : w ∈ xt → w ≠ x := fun hw heq' ↦ by
          subst heq'; exact lt_irrefl _ (hxp.1 w hw)
        have hwy : w ∈ yt → w ≠ x := fun hw heq' ↦ by
          subst heq'; exact lt_irrefl _ (hyp.1 w hw)
        constructor
        · intro hw
          exact (List.mem_cons.1 ((hmem w).1 (List.mem_cons_of_mem x hw))).resolve_left (hwx hw)
        · intro hw
          exact (List.mem_cons.1 ((hmem w).2 (List.mem_cons_of_mem x hw))).resolve_left (hwy hw)
  refine haux hp_pw hq_pw fun w ↦ ?_
  have := Finset.ext_iff.1 heq w
  simpa only [List.mem_toFinset] using this

/-- Every directed vertex-path in a DAG is duplicate-free (`Nodup`). -/
theorem nodup_of_isVertexPath {W : Type*} [Fintype W] {D : Digraph W} [DecidableRel D.Adj]
    {l : List W} (hl : IsTopologicalOrder (digraphAdjList D) l) {p : List W}
    (hp : StDAG.IsVertexPath D p) : p.Nodup := by
  classical
  have hpw := List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath hl hp)
  exact hpw.imp fun {a b} h (heq : a = b) ↦ lt_irrefl _ (heq ▸ h)

end TopoBridge

/-! ### Executable Algorithm 5 (`ComputeAllVertexPaths`, `main.tex:1073-1096`) in `TimeM ℕ` -/

section VertexPathsStep

variable {W : Type*} [DecidableEq W]

/-- Inner extension step along edge `(u, v)` (lines 9–11 of Algorithm 5):
appends `v` to each path `p ∈ paths u`, charging `p.length` operations per path
(matching `main.tex:1104-1106`). -/
def extendAlongEdge (u v : W) (paths : W → List (List W)) : TimeM ℕ (W → List (List W)) :=
  let added := (paths u).map (fun p ↦ p ++ [v])
  let ops := ((paths u).map List.length).sum
  ⟨fun w ↦ if w = v then paths v ++ added else paths w, ops⟩

/-- Process all outgoing edges of vertex `u` across a successor list `succs`. -/
def processSuccessors (u : W) : List W → (W → List (List W)) → TimeM ℕ (W → List (List W))
  | [], paths => pure paths
  | v :: vs, paths => do
    let paths' ← extendAlongEdge u v paths
    processSuccessors u vs paths'

/-- Clean characterization of `processSuccessors` when `u ∉ succs`. -/
private theorem processSuccessors_ret_eq_of_notMem (u : W) (succs : List W)
    (hnd : succs.Nodup) (hu : u ∉ succs) (paths : W → List (List W)) (w : W) :
    (processSuccessors u succs paths).ret w =
      if w ∈ succs then paths w ++ (paths u).map (fun p ↦ p ++ [w]) else paths w := by
  induction succs generalizing paths with
  | nil => simp [processSuccessors]
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    have huv : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
    have huvs : u ∉ vs := fun h ↦ hu (List.mem_cons_of_mem v h)
    simp only [processSuccessors, TimeM.ret_bind]
    rw [ih hnd.2 huvs]
    have hpu : (extendAlongEdge u v paths).ret u = paths u := by
      simp [extendAlongEdge, huv]
    rw [hpu]
    by_cases hwv : w = v
    · subst hwv
      simp [hnd.1, extendAlongEdge]
    · simp [hwv, extendAlongEdge]

/-- Exact time of `processSuccessors` when `u ∉ succs`:
`succs.length * ((paths u).map List.length).sum`. -/
private theorem processSuccessors_time_eq_of_notMem (u : W) (succs : List W)
    (hu : u ∉ succs) (paths : W → List (List W)) :
    (processSuccessors u succs paths).time =
      succs.length * ((paths u).map List.length).sum := by
  induction succs generalizing paths with
  | nil => simp [processSuccessors]
  | cons v vs ih =>
    have huv : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
    have huvs : u ∉ vs := fun h ↦ hu (List.mem_cons_of_mem v h)
    simp only [processSuccessors, TimeM.time_bind]
    rw [ih huvs]
    have hpu : (extendAlongEdge u v paths).ret u = paths u := by
      simp [extendAlongEdge, huv]
    rw [hpu]
    simp only [extendAlongEdge, List.length_cons]
    ring

/-- Initialize `PathsTo[v] := [[v]]` for each vertex in `vs` (lines 2–5 of Algorithm 5). -/
def initPathsLoop :
    List W → (W → List (List W)) → TimeM ℕ (W → List (List W))
  | [], paths => pure paths
  | v :: vs, paths => do
    TimeM.tick 1
    initPathsLoop vs (fun w ↦ if w = v then [[v]] else paths w)

private theorem initPathsLoop_ret
    (vs : List W) (paths : W → List (List W)) (w : W) :
    (initPathsLoop vs paths).ret w = if w ∈ vs then [[w]] else paths w := by
  induction vs generalizing paths with
  | nil => simp [initPathsLoop]
  | cons v vs ih =>
    simp only [initPathsLoop, TimeM.ret_bind, List.mem_cons]
    rw [ih]
    by_cases hmem : w ∈ vs
    · simp [hmem]
    · by_cases hwv : w = v
      · subst hwv; simp [hmem]
      · simp [hmem, hwv]

private theorem initPathsLoop_time
    (vs : List W) (paths : W → List (List W)) :
    (initPathsLoop vs paths).time = vs.length := by
  induction vs generalizing paths with
  | nil => simp [initPathsLoop]
  | cons v vs ih =>
    simp only [initPathsLoop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    ring

end VertexPathsStep

section VertexPathsAlg

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Process a list of vertices in topological order (lines 7–13 of Algorithm 5). -/
noncomputable def processTopoOrder (D : Digraph W) [DecidableRel D.Adj] :
    List W → (W → List (List W)) → TimeM ℕ (W → List (List W))
  | [], paths => pure paths
  | u :: us, paths => do
    let paths' ← processSuccessors u (digraphAdjList D u) paths
    processTopoOrder D us paths'

private theorem initPathsLoop_univ_ret :
    (initPathsLoop (Finset.univ : Finset W).toList (fun _ ↦ [])).ret = fun w ↦ [[w]] := by
  funext w
  rw [initPathsLoop_ret]
  simp

private theorem initPathsLoop_univ_time :
    (initPathsLoop (Finset.univ : Finset W).toList (fun _ ↦ [])).time = Fintype.card W := by
  rw [initPathsLoop_time, Finset.length_toList, Finset.card_univ]

/-- **Algorithm 5 (`ComputeAllVertexPaths`, `main.tex:1073-1096`)** in `TimeM ℕ`:
initializes `PathsTo[v] := [[v]]` for all `v ∈ V` and sweeps `dagTopoOrder D` appending each
successor `v` to every path in `PathsTo[u]`. -/
noncomputable def computeAllVertexPathsTimed (D : Digraph W) [DecidableRel D.Adj] :
    TimeM ℕ (W → List (List W)) := do
  let initPaths ← initPathsLoop Finset.univ.toList (fun _ ↦ [])
  processTopoOrder D (dagTopoOrder D) initPaths

/-- Directed vertex-path ending at `v` whose non-final vertices all lie in `pref`. -/
private def IsVertexPathInPrefix (D : Digraph W) (pref : List W) (v : W) (p : List W) : Prop :=
  StDAG.IsVertexPath D p ∧ p.getLast? = some v ∧ ∀ x ∈ p.dropLast, x ∈ pref

/-- Helper: stepping one vertex `u` in `processTopoOrder` preserves the prefix invariant and
already holds all directed vertex-paths ending at `u`. -/
private theorem processTopoOrder_step_invariant (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj)
    {pref us : List W} {u : W}
    (htopo : IsTopologicalOrder (digraphAdjList D) (pref ++ u :: us))
    (paths : W → List (List W))
    (hinv : ∀ v : W, (paths v).Nodup ∧
      ∀ p : List W, p ∈ paths v ↔ IsVertexPathInPrefix D pref v p) :
    (∀ p : List W, p ∈ paths u ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some u) ∧
    (∀ v : W, ((processSuccessors u (digraphAdjList D u) paths).ret v).Nodup ∧
      ∀ p : List W, p ∈ (processSuccessors u (digraphAdjList D u) paths).ret v ↔
        IsVertexPathInPrefix D (pref ++ [u]) v p) := by
  have hnd_all : (pref ++ u :: us).Nodup := htopo.nodup
  have hu_not_pref : u ∉ pref := by
    have hdisj := List.nodup_append.1 hnd_all
    exact fun hu ↦ hdisj.2.2 u hu u List.mem_cons_self rfl
  have hu_not_adj : u ∉ digraphAdjList D u := fun hmem ↦
    hacyc.irrefl u (.single ((edge_digraphAdjList_iff D u u).1 hmem))
  have hpaths_u_full :
      ∀ p : List W, p ∈ paths u ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some u := by
    intro p
    rw [(hinv u).2 p]
    constructor
    · exact fun h ↦ ⟨h.1, h.2.1⟩
    · rintro ⟨hp, hlast⟩
      refine ⟨hp, hlast, fun x hx ↦ ?_⟩
      have hlt_xu : (pref ++ u :: us).idxOf x < (pref ++ u :: us).idxOf u := by
        have hp_pw : p.Pairwise
            (fun a b ↦ (pref ++ u :: us).idxOf a < (pref ++ u :: us).idxOf b) :=
          List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hp)
        have hne : p ≠ [] := hp.ne_nil
        have hl : p.getLast hne = u := by
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
          exact hlast
        have hpsplit : p = p.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hl]
        rw [hpsplit, List.pairwise_append] at hp_pw
        exact hp_pw.2.2 x hx u List.mem_cons_self
      have hx_mem : x ∈ pref ++ u :: us := htopo.mem x
      rcases List.mem_append.1 hx_mem with hxp | hxus
      · exact hxp
      · exfalso
        have h1 : (pref ++ u :: us).idxOf u = pref.length := by
          rw [List.idxOf_append_of_notMem hu_not_pref, List.idxOf_cons_self]
          omega
        have hx_not_pref : x ∉ pref := by
          intro hxp'
          have hdisj := List.nodup_append.1 hnd_all
          exact hdisj.2.2 x hxp' x hxus rfl
        have h2 : pref.length ≤ (pref ++ u :: us).idxOf x := by
          rw [List.idxOf_append_of_notMem hx_not_pref]
          omega
        omega
  refine ⟨hpaths_u_full, fun v ↦ ?_⟩
  rw [processSuccessors_ret_eq_of_notMem u (digraphAdjList D u)
    (nodup_digraphAdjList D u) hu_not_adj paths v]
  by_cases huv : v ∈ digraphAdjList D u
  · simp only [huv, ↓reduceIte]
    have hadj_uv : D.Adj u v := (edge_digraphAdjList_iff D u v).1 huv
    have hmap_nd : ((paths u).map (fun p ↦ p ++ [v])).Nodup :=
      (hinv u).1.map fun p₁ p₂ heq ↦ List.append_inj_left' heq rfl
    have hdisj_pv : ∀ p ∈ paths v, p ∉ (paths u).map (fun q ↦ q ++ [v]) := by
      intro p hpv hpmap
      rcases List.mem_map.1 hpmap with ⟨q, hqu, rfl⟩
      have hq_ne : q ≠ [] := ((hpaths_u_full q).1 hqu).1.ne_nil
      have hq_last : q.getLast hq_ne = u := by
        have := ((hpaths_u_full q).1 hqu).2
        rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at this
        exact this
      have hu_in_dl : u ∈ (q ++ [v]).dropLast := by
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.dropLast_singleton, List.append_nil]
        rw [← hq_last]
        exact List.getLast_mem hq_ne
      exact hu_not_pref (((hinv v).2 (q ++ [v])).1 hpv |>.2.2 u hu_in_dl)
    refine ⟨List.nodup_append.2 ⟨(hinv v).1, hmap_nd, fun a ha b hb heq ↦
        hdisj_pv a ha (heq ▸ hb)⟩, fun p ↦ ?_⟩
    rw [List.mem_append, (hinv v).2 p, List.mem_map]
    constructor
    · rintro (hpv | ⟨q, hqu, rfl⟩)
      · refine ⟨hpv.1, hpv.2.1, fun x hx ↦ List.mem_append_left [u] (hpv.2.2 x hx)⟩
      · rcases (hpaths_u_full q).1 hqu with ⟨hq, hqlast⟩
        have hqv_ch : (q ++ [v]).IsChain D.Adj := by
          rw [List.isChain_append]
          refine ⟨hq.isChain, List.isChain_singleton v, fun a ha b hb ↦ ?_⟩
          rw [hqlast, Option.mem_def, Option.some.injEq] at ha
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          rw [← ha, ← hb]
          exact hadj_uv
        refine ⟨⟨List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil _ _), hqv_ch⟩,
          by simp, fun x hx ↦ ?_⟩
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hx
        simp only [List.dropLast_singleton, List.append_nil] at hx
        have hq_inv := ((hinv u).2 q).1 hqu
        have hq_ne : q ≠ [] := hq.ne_nil
        have hq_split : q = q.dropLast ++ [u] := by
          have hl : q.getLast hq_ne = u := by
            rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at hqlast
            exact hqlast
          conv_lhs => rw [← List.dropLast_append_getLast hq_ne]
          rw [hl]
        rw [hq_split, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxdl | rfl
        · exact List.mem_append_left [u] (hq_inv.2.2 x hxdl)
        · exact List.mem_append_right pref List.mem_cons_self
    · rintro ⟨hp, hplast, hpdl⟩
      by_cases hu_mem : u ∈ p.dropLast
      · right
        have hne : p ≠ [] := hp.ne_nil
        have hdl_ne : p.dropLast ≠ [] := fun heq ↦ by simp [heq] at hu_mem
        have hp_split : p = p.dropLast ++ [v] := by
          have hl : p.getLast hne = v := by
            rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hplast
            exact hplast
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hl]
        have hdl_ch : p.dropLast.IsChain D.Adj := by
          have := hp.isChain
          rw [hp_split, List.isChain_append] at this
          exact this.1
        have hdl_vp : StDAG.IsVertexPath D p.dropLast := ⟨hdl_ne, hdl_ch⟩
        have hdl_last_eq : p.dropLast.getLast hdl_ne = u := by
          set w := p.dropLast.getLast hdl_ne
          by_contra hwu
          have hpw : p.dropLast.Pairwise
              (fun a b ↦ (pref ++ u :: us).idxOf a < (pref ++ u :: us).idxOf b) :=
            List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hdl_vp)
          have hdl_split : p.dropLast = p.dropLast.dropLast ++ [w] :=
            (List.dropLast_append_getLast hdl_ne).symm
          have hu_prev : u ∈ p.dropLast.dropLast := by
            have := hu_mem
            rw [hdl_split, List.mem_append, List.mem_singleton] at this
            exact this.resolve_right (Ne.symm hwu)
          rw [hdl_split, List.pairwise_append] at hpw
          have hlt : (pref ++ u :: us).idxOf u < (pref ++ u :: us).idxOf w :=
            hpw.2.2 u hu_prev w List.mem_cons_self
          have hw_in : w ∈ pref := by
            have := hpdl w (List.getLast_mem hdl_ne)
            rw [List.mem_append, List.mem_singleton] at this
            exact this.resolve_right hwu
          have h1 : (pref ++ u :: us).idxOf u = pref.length := by
            rw [List.idxOf_append_of_notMem hu_not_pref, List.idxOf_cons_self]
            omega
          have h2 : (pref ++ u :: us).idxOf w < pref.length := by
            rw [List.idxOf_append_of_mem hw_in]
            exact List.idxOf_lt_length_iff.2 hw_in
          omega
        refine ⟨p.dropLast, (hpaths_u_full p.dropLast).2 ⟨hdl_vp, ?_⟩, hp_split.symm⟩
        rw [List.getLast?_eq_some_getLast hdl_ne, hdl_last_eq]
      · left
        refine ⟨hp, hplast, fun x hx ↦ ?_⟩
        have := hpdl x hx
        rw [List.mem_append, List.mem_singleton] at this
        exact this.resolve_right (fun hxu ↦ hu_mem (hxu ▸ hx))
  · simp only [huv, ↓reduceIte]
    refine ⟨(hinv v).1, fun p ↦ ?_⟩
    rw [(hinv v).2 p]
    constructor
    · exact fun hpv ↦ ⟨hpv.1, hpv.2.1, fun x hx ↦ List.mem_append_left [u] (hpv.2.2 x hx)⟩
    · rintro ⟨hp, hplast, hpdl⟩
      refine ⟨hp, hplast, fun x hx ↦ ?_⟩
      have hmem := hpdl x hx
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hxp | hxu
      · exact hxp
      · exfalso
        have hu_dl : u ∈ p.dropLast := hxu ▸ hx
        have hne : p ≠ [] := hp.ne_nil
        have hdl_ne : p.dropLast ≠ [] := fun heq ↦ by simp [heq] at hu_dl
        have hp_split : p = p.dropLast ++ [v] := by
          have hl : p.getLast hne = v := by
            rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hplast
            exact hplast
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hl]
        have hch_split := List.isChain_append.1 (hp_split ▸ hp.isChain)
        have hdl_vp : StDAG.IsVertexPath D p.dropLast := ⟨hdl_ne, hch_split.1⟩
        set w := p.dropLast.getLast hdl_ne
        have hwv : D.Adj w v :=
          hch_split.2.2 w (by rw [List.getLast?_eq_some_getLast hdl_ne]; rfl) v (by simp)
        have hwu : w = u := by
          by_contra hne'
          have hpw := List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hdl_vp)
          have hdl_split : p.dropLast = p.dropLast.dropLast ++ [w] :=
            (List.dropLast_append_getLast hdl_ne).symm
          have hu_prev : u ∈ p.dropLast.dropLast := by
            have := hu_dl
            rw [hdl_split, List.mem_append, List.mem_singleton] at this
            exact this.resolve_right (Ne.symm hne')
          rw [hdl_split, List.pairwise_append] at hpw
          have hlt := hpw.2.2 u hu_prev w List.mem_cons_self
          have hw_in : w ∈ pref := by
            have := hpdl w (List.getLast_mem hdl_ne)
            rw [List.mem_append, List.mem_singleton] at this
            exact this.resolve_right hne'
          have h1 : (pref ++ u :: us).idxOf u = pref.length := by
            rw [List.idxOf_append_of_notMem hu_not_pref, List.idxOf_cons_self]
            omega
          have h2 : (pref ++ u :: us).idxOf w < pref.length := by
            rw [List.idxOf_append_of_mem hw_in]
            exact List.idxOf_lt_length_iff.2 hw_in
          omega
        exact huv ((edge_digraphAdjList_iff D u v).2 (hwu ▸ hwv))

/-- Invariant of `processTopoOrder` along a split `topo = pref ++ suf`. -/
private theorem processTopoOrder_invariant (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj)
    {pref suf : List W}
    (htopo : IsTopologicalOrder (digraphAdjList D) (pref ++ suf))
    (paths : W → List (List W))
    (hinv : ∀ v : W, (paths v).Nodup ∧
      ∀ p : List W, p ∈ paths v ↔ IsVertexPathInPrefix D pref v p) :
    ∀ v : W,
      ((processTopoOrder D suf paths).ret v).Nodup ∧
      ∀ p : List W, p ∈ (processTopoOrder D suf paths).ret v ↔
        IsVertexPathInPrefix D (pref ++ suf) v p := by
  induction suf generalizing pref paths with
  | nil =>
    intro v
    simpa [processTopoOrder] using hinv v
  | cons u us ih =>
    have hstep := processTopoOrder_step_invariant D hacyc htopo paths hinv
    have htopo' : IsTopologicalOrder (digraphAdjList D) ((pref ++ [u]) ++ us) := by
      simpa [List.append_assoc] using htopo
    have hres := ih htopo' _ hstep.2
    intro v
    simpa [processTopoOrder, List.append_assoc] using hres v

/-- **Correctness of Algorithm 5 (`ComputeAllVertexPaths`, `main.tex:1073-1096`)**:
For every finite acyclic digraph `D` and every vertex `v`, `(computeAllVertexPathsTimed D).ret v`
is duplicate-free and contains every directed vertex-path of `D` ending at `v`. -/
theorem mem_computeAllVertexPaths_iff (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) (v : W) :
    ((computeAllVertexPathsTimed D).ret v).Nodup ∧
    ∀ p : List W, p ∈ (computeAllVertexPathsTimed D).ret v ↔
      StDAG.IsVertexPath D p ∧ p.getLast? = some v := by
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hinit : ∀ w : W, ([[w]] : List (List W)).Nodup ∧
      ∀ p : List W, p ∈ ([[w]] : List (List W)) ↔ IsVertexPathInPrefix D [] w p := by
    intro w
    refine ⟨List.nodup_singleton [w], fun p ↦ ?_⟩
    simp only [List.mem_singleton, IsVertexPathInPrefix]
    constructor
    · rintro rfl
      exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton w⟩, rfl, fun _ h ↦ by simp at h⟩
    · rintro ⟨hp, hlast, hdl⟩
      cases p with
      | nil => exact absurd rfl hp.ne_nil
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          rw [hlast]
        | cons b tl =>
          have : a ∈ (a :: b :: tl).dropLast := by simp
          exact absurd (hdl a this) (by simp)
  have hfull := processTopoOrder_invariant D hacyc (pref := []) (suf := dagTopoOrder D)
    htopo (fun w ↦ [[w]]) hinit v
  have hret : (computeAllVertexPathsTimed D).ret v =
      (processTopoOrder D (dagTopoOrder D) (fun w ↦ [[w]])).ret v := by
    simp [computeAllVertexPathsTimed, initPathsLoop_univ_ret]
  rw [hret]
  refine ⟨hfull.1, fun p ↦ ?_⟩
  rw [hfull.2 p]
  simp only [List.nil_append, IsVertexPathInPrefix]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp, hl⟩ ↦ ⟨hp, hl, fun x _ ↦ htopo.mem x⟩⟩

/-- Flat list of all directed vertex-paths (of any length `≥ 0`) of `D`. -/
noncomputable def allVertexPaths (D : Digraph W) [DecidableRel D.Adj] : List (List W) :=
  Finset.univ.toList.flatMap (fun v ↦ (computeAllVertexPathsTimed D).ret v)

/-- Flat list of all directed vertex-paths of edge-length `≥ 1` (`length ≥ 2`) of `D`. -/
noncomputable def allNontrivialVertexPaths (D : Digraph W) [DecidableRel D.Adj] : List (List W) :=
  (allVertexPaths D).filter (fun p ↦ 2 ≤ p.length)

/-- Equation lemma for `allVertexPaths`. -/
theorem allVertexPaths_eq (D : Digraph W) [DecidableRel D.Adj] :
    allVertexPaths D =
      Finset.univ.toList.flatMap (fun v ↦ (computeAllVertexPathsTimed D).ret v) := by
  rw [allVertexPaths]

/-- Equation lemma for `allNontrivialVertexPaths`. -/
theorem allNontrivialVertexPaths_eq (D : Digraph W) [DecidableRel D.Adj] :
    allNontrivialVertexPaths D = (allVertexPaths D).filter (fun p ↦ 2 ≤ p.length) := by
  rw [allNontrivialVertexPaths]

/-- `allVertexPaths D` is duplicate-free and contains every directed vertex-path of `D`. -/
theorem allVertexPaths_nodup_and_mem (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (allVertexPaths D).Nodup ∧
    ∀ p : List W, p ∈ allVertexPaths D ↔ StDAG.IsVertexPath D p := by
  have hnd : (allVertexPaths D).Nodup := by
    rw [allVertexPaths, List.nodup_flatMap]
    refine ⟨fun v _ ↦ (mem_computeAllVertexPaths_iff D hacyc v).1, ?_⟩
    refine (Finset.nodup_toList Finset.univ).imp_of_mem fun {v₁ v₂} _ _ hne p hp₁ hp₂ ↦ ?_
    have h1 := ((mem_computeAllVertexPaths_iff D hacyc v₁).2 p).1 hp₁ |>.2
    have h2 := ((mem_computeAllVertexPaths_iff D hacyc v₂).2 p).1 hp₂ |>.2
    rw [h1, Option.some.injEq] at h2
    exact hne h2
  refine ⟨hnd, fun p ↦ ?_⟩
  simp only [allVertexPaths, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    exact ((mem_computeAllVertexPaths_iff D hacyc v).2 p).1 hv |>.1
  · intro hp
    refine ⟨p.getLast hp.ne_nil, ((mem_computeAllVertexPaths_iff D hacyc _).2 p).2 ⟨hp, ?_⟩⟩
    exact List.getLast?_eq_some_getLast hp.ne_nil

/-- Membership in `allNontrivialVertexPaths D`: directed vertex-paths of length `≥ 2`. -/
theorem mem_allNontrivialVertexPaths_iff (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) (p : List W) :
    p ∈ allNontrivialVertexPaths D ↔ StDAG.IsVertexPath D p ∧ 2 ≤ p.length := by
  simp [allNontrivialVertexPaths, (allVertexPaths_nodup_and_mem D hacyc).2 p]

/-- **Appendix A path count bound (`main.tex:1112`)**:
Every finite acyclic digraph on `N` vertices has at most `2^N - 1` directed vertex-paths
of length `≥ 0`. -/
theorem length_allVertexPaths_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (allVertexPaths D).length ≤ 2 ^ Fintype.card W - 1 := by
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hspec := allVertexPaths_nodup_and_mem D hacyc
  let S : Finset (List W) := (allVertexPaths D).toFinset
  have hcardS : S.card = (allVertexPaths D).length := List.toFinset_card_of_nodup hspec.1
  have hinj : Set.InjOn List.toFinset (S : Set (List W)) := by
    intro p hp q hq heq
    have hp' : StDAG.IsVertexPath D p := (hspec.2 p).1 (List.mem_toFinset.1 hp)
    have hq' : StDAG.IsVertexPath D q := (hspec.2 q).1 (List.mem_toFinset.1 hq)
    exact eq_of_toFinset_eq_of_isVertexPath htopo hp' hq' heq
  have himg_sub : S.image List.toFinset ⊆ (Finset.univ : Finset W).powerset.erase ∅ := by
    intro A hA
    rcases Finset.mem_image.1 hA with ⟨p, hp, rfl⟩
    have hp' : StDAG.IsVertexPath D p := (hspec.2 p).1 (List.mem_toFinset.1 hp)
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    intro hemp
    exact hp'.ne_nil ((List.toFinset_eq_empty_iff p).1 hemp)
  rw [← hcardS, ← Finset.card_image_of_injOn hinj]
  calc (S.image List.toFinset).card
      ≤ ((Finset.univ : Finset W).powerset.erase ∅).card := Finset.card_le_card himg_sub
    _ = 2 ^ Fintype.card W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
          Finset.card_powerset, Finset.card_univ]

/-- **Appendix A nontrivial path count bound (`main.tex:1112`)**:
Every finite acyclic digraph on `N` vertices has at most `2^N - (N + 1)` directed vertex-paths
of edge-length `≥ 1` (`length ≥ 2`). -/
theorem length_allNontrivialVertexPaths_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (allNontrivialVertexPaths D).length ≤ 2 ^ Fintype.card W - (Fintype.card W + 1) := by
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hspec := allVertexPaths_nodup_and_mem D hacyc
  have hnd : (allNontrivialVertexPaths D).Nodup := hspec.1.filter _
  let S : Finset (List W) := (allNontrivialVertexPaths D).toFinset
  have hcardS : S.card = (allNontrivialVertexPaths D).length := List.toFinset_card_of_nodup hnd
  have hinj : Set.InjOn List.toFinset (S : Set (List W)) := by
    intro p hp q hq heq
    have hp_mem := List.mem_filter.1 (List.mem_toFinset.1 hp)
    have hq_mem := List.mem_filter.1 (List.mem_toFinset.1 hq)
    exact eq_of_toFinset_eq_of_isVertexPath htopo
      ((hspec.2 p).1 hp_mem.1) ((hspec.2 q).1 hq_mem.1) heq
  let small : Finset (Finset W) := insert ∅ (Finset.univ.image (fun w : W ↦ ({w} : Finset W)))
  have hsmall_sub : small ⊆ (Finset.univ : Finset W).powerset := by
    intro A _; exact Finset.mem_powerset.2 (Finset.subset_univ A)
  have hsmall_card : small.card = Fintype.card W + 1 := by
    have hnot : (∅ : Finset W) ∉ Finset.univ.image (fun w : W ↦ ({w} : Finset W)) := by
      simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have himg_sub : S.image List.toFinset ⊆ (Finset.univ : Finset W).powerset \ small := by
    intro A hA
    rcases Finset.mem_image.1 hA with ⟨p, hp, rfl⟩
    have hp_mem := List.mem_filter.1 (List.mem_toFinset.1 hp)
    have hp_vp : StDAG.IsVertexPath D p := (hspec.2 p).1 hp_mem.1
    have hp_len : 2 ≤ p.length := by simpa using hp_mem.2
    have hcard_p : p.toFinset.card = p.length :=
      List.toFinset_card_of_nodup (nodup_of_isVertexPath htopo hp_vp)
    refine Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    intro hsm
    rcases Finset.mem_insert.1 hsm with hemp | hsing
    · rw [hemp] at hcard_p; simp at hcard_p; omega
    · rcases Finset.mem_image.1 hsing with ⟨w, _, hw⟩
      rw [← hw] at hcard_p; simp at hcard_p; omega
  rw [← hcardS, ← Finset.card_image_of_injOn hinj]
  calc (S.image List.toFinset).card
      ≤ ((Finset.univ : Finset W).powerset \ small).card := Finset.card_le_card himg_sub
    _ = 2 ^ Fintype.card W - (Fintype.card W + 1) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsmall_sub,
          Finset.card_powerset, Finset.card_univ, hsmall_card]

/-! ### Worst-case operation-count bound for Algorithm 5 (`main.tex:1103-1112`) -/

/-- Sum of lengths of all directed vertex-paths ending at `u` is bounded by
`vertexPathInnerSum (topo.idxOf u + 1)`. -/
private theorem sum_length_paths_le_innerSum (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) (u : W) :
    (((computeAllVertexPathsTimed D).ret u).map List.length).sum ≤
      vertexPathInnerSum ((dagTopoOrder D).idxOf u + 1) := by
  set topo := dagTopoOrder D
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hspec := mem_computeAllVertexPaths_iff D hacyc u
  set P : Finset (List W) := ((computeAllVertexPathsTimed D).ret u).toFinset
  have hsum_eq : (((computeAllVertexPathsTimed D).ret u).map List.length).sum =
      ∑ p ∈ P, p.length := by
    rw [← List.sum_toFinset _ hspec.1]
  rw [hsum_eq]
  set r := topo.idxOf u
  have hlen_range : ∀ p ∈ P, p.length ∈ Finset.Icc 1 (r + 1) := by
    intro p hp
    have hp_spec := (hspec.2 p).1 (List.mem_toFinset.1 hp)
    have hnd_p := nodup_of_isVertexPath htopo hp_spec.1
    have hcard_p : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnd_p
    have hsub_r : p.toFinset ⊆ Finset.univ.filter (fun w : W ↦ topo.idxOf w ≤ r) := by
      intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩
      by_cases hwu : w = u
      · rw [hwu]
      · have hpw := List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hp_spec.1)
        have hne : p ≠ [] := hp_spec.1.ne_nil
        have hl : p.getLast hne = u := by
          have := hp_spec.2
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at this
          exact this
        have hpsplit : p = p.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hl]
        have hw_dl : w ∈ p.dropLast := by
          have := List.mem_toFinset.1 hw
          rw [hpsplit, List.mem_append, List.mem_singleton] at this
          exact this.resolve_right hwu
        rw [hpsplit, List.pairwise_append] at hpw
        exact le_of_lt (hpw.2.2 w hw_dl u List.mem_cons_self)
    have hfilter_card : (Finset.univ.filter (fun w : W ↦ topo.idxOf w ≤ r)).card ≤ r + 1 := by
      have hinj := idxOf_injective_of_isTopologicalOrder htopo
      have himg : (Finset.univ.filter (fun w : W ↦ topo.idxOf w ≤ r)).image
          (fun w ↦ topo.idxOf w) ⊆ Finset.range (r + 1) := by
        intro idx hidx
        rcases Finset.mem_image.1 hidx with ⟨w, hw, rfl⟩
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hw).2)
      rw [← Finset.card_image_of_injective _ hinj]
      exact le_trans (Finset.card_le_card himg) (by simp)
    have hpos : 1 ≤ p.length := List.length_pos_iff.2 hp_spec.1.ne_nil
    exact Finset.mem_Icc.2
      ⟨hpos, by rw [← hcard_p]; exact le_trans (Finset.card_le_card hsub_r) hfilter_card⟩
  rw [← Finset.sum_fiberwise_of_maps_to hlen_range]
  unfold vertexPathInnerSum
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hconst : ∑ p ∈ P.filter (fun p ↦ p.length = j), p.length =
      (P.filter (fun p ↦ p.length = j)).card * j := by
    calc ∑ p ∈ P.filter (fun p ↦ p.length = j), p.length
        = ∑ _p ∈ P.filter (fun p ↦ p.length = j), j :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.1 hp).2
      _ = (P.filter (fun p ↦ p.length = j)).card * j := by simp
  rw [hconst]
  have hsub_eq : r + 1 - 1 = r := by omega
  rw [hsub_eq]
  refine Nat.mul_le_mul_right j ?_
  let prevVerts : Finset W := Finset.univ.filter (fun w : W ↦ topo.idxOf w < r)
  have hprev_card : prevVerts.card ≤ r := by
    have hinj := idxOf_injective_of_isTopologicalOrder htopo
    have himg : prevVerts.image (fun w ↦ topo.idxOf w) ⊆ Finset.range r := by
      intro idx hidx
      rcases Finset.mem_image.1 hidx with ⟨w, hw, rfl⟩
      exact Finset.mem_range.2 (Finset.mem_filter.1 hw).2
    rw [← Finset.card_image_of_injective _ hinj]
    exact le_trans (Finset.card_le_card himg) (by simp)
  let f : List W → Finset W := fun p ↦ p.toFinset.erase u
  have hfinj : Set.InjOn f ((P.filter (fun p ↦ p.length = j)) : Set (List W)) := by
    intro p hp q hq heq
    have hp_spec := (hspec.2 p).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hp).1)
    have hq_spec := (hspec.2 q).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hq).1)
    have hu_p : u ∈ p.toFinset := by
      rw [List.mem_toFinset]
      have hl : p.getLast hp_spec.1.ne_nil = u := by
        have := hp_spec.2
        rw [List.getLast?_eq_some_getLast hp_spec.1.ne_nil, Option.some.injEq] at this
        exact this
      rw [← hl]
      exact List.getLast_mem hp_spec.1.ne_nil
    have hu_q : u ∈ q.toFinset := by
      rw [List.mem_toFinset]
      have hl : q.getLast hq_spec.1.ne_nil = u := by
        have := hq_spec.2
        rw [List.getLast?_eq_some_getLast hq_spec.1.ne_nil, Option.some.injEq] at this
        exact this
      rw [← hl]
      exact List.getLast_mem hq_spec.1.ne_nil
    have heq' : p.toFinset.erase u = q.toFinset.erase u := heq
    have htf : p.toFinset = q.toFinset := by
      rw [← Finset.insert_erase hu_p, ← Finset.insert_erase hu_q, heq']
    exact eq_of_toFinset_eq_of_isVertexPath htopo hp_spec.1 hq_spec.1 htf
  have hfmaps : (P.filter (fun p ↦ p.length = j)).image f ⊆ prevVerts.powersetCard (j - 1) := by
    intro A hA
    rcases Finset.mem_image.1 hA with ⟨p, hp, rfl⟩
    have hp_m := Finset.mem_filter.1 hp
    have hp_spec := (hspec.2 p).1 (List.mem_toFinset.1 hp_m.1)
    have hu_p : u ∈ p.toFinset := by
      rw [List.mem_toFinset]
      have hl : p.getLast hp_spec.1.ne_nil = u := by
        have := hp_spec.2
        rw [List.getLast?_eq_some_getLast hp_spec.1.ne_nil, Option.some.injEq] at this
        exact this
      rw [← hl]
      exact List.getLast_mem hp_spec.1.ne_nil
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · intro w hw
      rcases Finset.mem_erase.1 hw with ⟨hwu, hwp⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩
      have hpw := List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hp_spec.1)
      have hne : p ≠ [] := hp_spec.1.ne_nil
      have hl : p.getLast hne = u := by
        have := hp_spec.2
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at this
        exact this
      have hpsplit : p = p.dropLast ++ [u] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        rw [hl]
      have hw_dl : w ∈ p.dropLast := by
        have := List.mem_toFinset.1 hwp
        rw [hpsplit, List.mem_append, List.mem_singleton] at this
        exact this.resolve_right hwu
      rw [hpsplit, List.pairwise_append] at hpw
      exact hpw.2.2 w hw_dl u List.mem_cons_self
    · rw [Finset.card_erase_of_mem hu_p,
        List.toFinset_card_of_nodup (nodup_of_isVertexPath htopo hp_spec.1), hp_m.2]
  rw [← Finset.card_image_of_injOn hfinj]
  calc ((P.filter (fun p ↦ p.length = j)).image f).card
      ≤ (prevVerts.powersetCard (j - 1)).card := Finset.card_le_card hfmaps
    _ = Nat.choose prevVerts.card (j - 1) := Finset.card_powersetCard _ _
    _ ≤ Nat.choose r (j - 1) := Nat.choose_le_choose (j - 1) hprev_card

/-- Exact operation-count decomposition of `processTopoOrder`. -/
private theorem processTopoOrder_time_eq (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj)
    {pref suf : List W}
    (htopo : IsTopologicalOrder (digraphAdjList D) (pref ++ suf))
    (paths : W → List (List W))
    (hinv : ∀ v : W, (paths v).Nodup ∧
      ∀ p : List W, p ∈ paths v ↔ IsVertexPathInPrefix D pref v p) :
    (processTopoOrder D suf paths).time =
      (suf.map (fun u ↦ (digraphAdjList D u).length *
        (((computeAllVertexPathsTimed D).ret u).map List.length).sum)).sum := by
  induction suf generalizing pref paths with
  | nil => simp [processTopoOrder]
  | cons u us ih =>
    have hstep := processTopoOrder_step_invariant D hacyc htopo paths hinv
    have hu_not_adj : u ∉ digraphAdjList D u := fun hmem ↦
      hacyc.irrefl u (.single ((edge_digraphAdjList_iff D u u).1 hmem))
    have hspec_u := mem_computeAllVertexPaths_iff D hacyc u
    have htf_eq : (paths u).toFinset = ((computeAllVertexPathsTimed D).ret u).toFinset := by
      ext p
      simp only [List.mem_toFinset, hstep.1 p, hspec_u.2 p]
    have hsum_u : ((paths u).map List.length).sum =
        (((computeAllVertexPathsTimed D).ret u).map List.length).sum := by
      rw [← List.sum_toFinset _ (hinv u).1, ← List.sum_toFinset _ hspec_u.1, htf_eq]
    have htopo' : IsTopologicalOrder (digraphAdjList D) ((pref ++ [u]) ++ us) := by
      simpa [List.append_assoc] using htopo
    simp only [processTopoOrder, TimeM.time_bind, List.map_cons, List.sum_cons]
    rw [processSuccessors_time_eq_of_notMem u (digraphAdjList D u) hu_not_adj paths,
      hsum_u, ih htopo' _ hstep.2]

/-- Exact Appendix A inner-loop sum bound (`main.tex:1103-1112`). -/
theorem sum_length_computeAllVertexPaths_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    ∑ u : W, (digraphAdjList D u).length *
      (((computeAllVertexPathsTimed D).ret u).map List.length).sum ≤
      vertexPathWorstCaseOps (Fintype.card W) := by
  set topo := dagTopoOrder D
  set N := Fintype.card W
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hdeg_le : ∀ u : W, (digraphAdjList D u).length ≤ N - (topo.idxOf u + 1) := by
    intro u
    have hlen_topo : topo.length = N := length_eq_card_of_isTopologicalOrder htopo
    have hinj := idxOf_injective_of_isTopologicalOrder htopo
    have hnd := nodup_digraphAdjList D u
    have himg : (digraphAdjList D u).toFinset.image (fun v ↦ topo.idxOf v) ⊆
        Finset.Ico (topo.idxOf u + 1) N := by
      intro idx hidx
      rcases Finset.mem_image.1 hidx with ⟨v, hv, rfl⟩
      have hadj : D.Adj u v := (edge_digraphAdjList_iff D u v).1 (List.mem_toFinset.1 hv)
      have hlt1 : topo.idxOf u < topo.idxOf v := idxOf_lt_of_adj htopo hadj
      have hlt2 : topo.idxOf v < N := hlen_topo ▸ List.idxOf_lt_length_iff.2 (htopo.mem v)
      exact Finset.mem_Ico.2 ⟨by omega, hlt2⟩
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ hinj]
    exact le_trans (Finset.card_le_card himg) (by simp)
  calc ∑ u : W, (digraphAdjList D u).length *
        (((computeAllVertexPathsTimed D).ret u).map List.length).sum
      ≤ ∑ u : W, (N - (topo.idxOf u + 1)) * vertexPathInnerSum (topo.idxOf u + 1) :=
        Finset.sum_le_sum fun u _ ↦
          Nat.mul_le_mul (hdeg_le u) (sum_length_paths_le_innerSum D hacyc u)
    _ = ∑ k ∈ Finset.Icc 1 N, (N - k) * vertexPathInnerSum k := by
        have hlen_topo : topo.length = N := length_eq_card_of_isTopologicalOrder htopo
        refine Finset.sum_bij (fun u _ ↦ topo.idxOf u + 1) ?_ ?_ ?_ ?_
        · intro u _
          have hlt : topo.idxOf u < N := hlen_topo ▸ List.idxOf_lt_length_iff.2 (htopo.mem u)
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro u₁ _ u₂ _ heq
          have heq' : (dagTopoOrder D).idxOf u₁ = (dagTopoOrder D).idxOf u₂ := by
            change topo.idxOf u₁ = topo.idxOf u₂
            omega
          exact idxOf_injective_of_isTopologicalOrder htopo heq'
        · intro k hk
          rcases Finset.mem_Icc.1 hk with ⟨hk1, hkN⟩
          have hidx : k - 1 < topo.length := by omega
          refine ⟨topo[k - 1]'hidx, Finset.mem_univ _, ?_⟩
          have hidx_eq : topo.idxOf (topo[k - 1]'hidx) = k - 1 := by
            have hlt' : topo.idxOf (topo[k - 1]'hidx) < topo.length :=
              List.idxOf_lt_length_iff.2 (List.getElem_mem hidx)
            have hget : topo[topo.idxOf (topo[k - 1]'hidx)]'hlt' = topo[k - 1]'hidx :=
              List.getElem_idxOf hlt'
            exact (List.Nodup.getElem_inj_iff htopo.nodup).1 hget
          omega
        · intro _ _; rfl
    _ = vertexPathWorstCaseOps N := by
        unfold vertexPathWorstCaseOps
        by_cases hN0 : N = 0
        · rw [hN0]
        · have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          simp

/-- **Appendix A exact worst-case operation bound (`main.tex:1109-1112`)**:
For every finite acyclic digraph `D` on `N` vertices, the operation count of Algorithm 5
(`ComputeAllVertexPaths`) satisfies
`(computeAllVertexPathsTimed D).time ≤ N + vertexPathWorstCaseOps N`. -/
theorem computeAllVertexPathsTimed_time_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (computeAllVertexPathsTimed D).time ≤
      Fintype.card W + vertexPathWorstCaseOps (Fintype.card W) := by
  set topo := dagTopoOrder D
  set N := Fintype.card W
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hinit : ∀ w : W, ([[w]] : List (List W)).Nodup ∧
      ∀ p : List W, p ∈ ([[w]] : List (List W)) ↔ IsVertexPathInPrefix D [] w p := by
    intro w
    refine ⟨List.nodup_singleton [w], fun p ↦ ?_⟩
    simp only [List.mem_singleton, IsVertexPathInPrefix]
    constructor
    · rintro rfl
      exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton w⟩, rfl, fun _ h ↦ by simp at h⟩
    · rintro ⟨hp, hlast, hdl⟩
      cases p with
      | nil => exact absurd rfl hp.ne_nil
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          rw [hlast]
        | cons b tl =>
          have : a ∈ (a :: b :: tl).dropLast := by simp
          exact absurd (hdl a this) (by simp)
  have htime : (computeAllVertexPathsTimed D).time =
      N + ∑ u : W, (digraphAdjList D u).length *
        (((computeAllVertexPathsTimed D).ret u).map List.length).sum := by
    have hstep_time : (computeAllVertexPathsTimed D).time =
        N + (processTopoOrder D topo (fun v ↦ [[v]])).time := by
      simp only [computeAllVertexPathsTimed, TimeM.time_bind, initPathsLoop_univ_ret,
        initPathsLoop_univ_time, N, topo]
    rw [hstep_time, processTopoOrder_time_eq D hacyc (pref := []) (suf := topo) htopo _ hinit]
    have huniv : topo.toFinset = Finset.univ := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact htopo.mem v
    rw [← List.sum_toFinset _ htopo.nodup, huniv]
  rw [htime]
  exact Nat.add_le_add_left (sum_length_computeAllVertexPaths_le D hacyc) N

/-- **Appendix A `O(N · 2^N)` complexity bound (`main.tex:690, 1112`)**:
For every finite acyclic digraph `D` on `N` vertices,
`(computeAllVertexPathsTimed D).time ≤ 2 * N * 2^N`. -/
theorem computeAllVertexPathsTimed_time_le_two_mul (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (computeAllVertexPathsTimed D).time ≤ 2 * Fintype.card W * 2 ^ Fintype.card W := by
  have h1 := computeAllVertexPathsTimed_time_le D hacyc
  have h2 := vertexPathWorstCaseOps_le (Fintype.card W)
  have hpow : 1 ≤ 2 ^ Fintype.card W := Nat.one_le_pow _ _ (by omega)
  have hN : Fintype.card W ≤ Fintype.card W * 2 ^ Fintype.card W :=
    Nat.le_mul_of_pos_right _ (by omega)
  calc (computeAllVertexPathsTimed D).time
      ≤ Fintype.card W + vertexPathWorstCaseOps (Fintype.card W) := h1
    _ ≤ Fintype.card W * 2 ^ Fintype.card W + Fintype.card W * 2 ^ Fintype.card W :=
        Nat.add_le_add hN h2
    _ = 2 * Fintype.card W * 2 ^ Fintype.card W := by ring

end VertexPathsAlg

end Papers.arxiv_2603_26538
