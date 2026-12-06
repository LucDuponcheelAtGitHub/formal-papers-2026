module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Papers.arxiv_2604_20457.Defs
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Cluster Vertex Deletion on Interval Graphs (Section 2)

This module formalizes Section 2 of Cao and Li, *Cluster Vertex Deletion on Chordal Graphs*
(`arXiv:2604.20457`), including clique paths, Proposition 2.1 (`lem:clusters`), and the dynamic
programming recurrence Equation (1) (`eq:dp-cvd-interval`) for weighted interval graphs.

## Main definitions

* `IsCliquePath`: `(l, bag)` is a clique path of `G` when `(pathGraph l, bag)` is a junction tree
  of `G`.
* `cliquePathBag`: 1-indexed clique bags `K₁, …, K_l` padded with dummy empty bags `K₀ = ∅` and
  `K_{l+1} = ∅`.
* `intervalSubVerts`: subproblem vertex sets `V(G_p) = (⋃_{i=1}^p K_i) \ K_{p+1}`.

## Main results

* `IsCliquePath.mem_bag_of_le_of_le`: linear running-intersection property on a clique path.
* `prop_interval_clusters`: Proposition 2.1 (`lem:clusters`) — every cluster `C` of a solution of
  `G_p` satisfies `C ⊆ K_j \ K_{p+1}` for some `1 ≤ j ≤ p`.
* `interval_dp_recurrence`: Equation (1) (`eq:dp-cvd-interval`) — exact dynamic programming
  recurrence for `ψ(G_p)`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section CliquePath

variable {V : Type*}

/-- `(l, bag)` is a *clique path* of `G` if `(pathGraph l, bag)` is a junction tree of `G`. -/
def IsCliquePath (G : SimpleGraph V) (l : ℕ) (bag : Fin l → Set V) : Prop :=
  G.IsJunctionTree (pathGraph l) bag

theorem isCliquePath_iff {G : SimpleGraph V} {l : ℕ} {bag : Fin l → Set V} :
    IsCliquePath G l bag ↔ G.IsJunctionTree (pathGraph l) bag :=
  Iff.rfl

private lemma exists_isPath_pathGraph_of_le {l : ℕ} {i k : Fin l} (hik : i ≤ k) :
    ∃ p : (pathGraph l).Walk i k,
      p.IsPath ∧ (∀ x ∈ p.support, i ≤ x ∧ x ≤ k) ∧
        ∀ j : Fin l, i ≤ j → j ≤ k → j ∈ p.support := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hik
  induction d generalizing i with
  | zero =>
    have hki : k = i := Fin.ext (by omega)
    clear hd hik; subst hki
    refine ⟨.nil, Walk.IsPath.nil, fun x hx ↦ ?_, fun j hij hjk ↦ ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨hx ▸ le_rfl, hx ▸ le_rfl⟩
    · exact (le_antisymm hjk hij) ▸ Walk.start_mem_support _
  | succ d ih =>
    have hi1_lt : i.1 + 1 < l := by omega
    let i' : Fin l := ⟨i.1 + 1, hi1_lt⟩
    have hii' : i < i' := Fin.lt_def.mpr (by dsimp [i']; omega)
    have hadj : (pathGraph l).Adj i i' := pathGraph_adj.mpr (.inl rfl)
    obtain ⟨p, hp_path, hp_bnd, hp_mem⟩ :=
      ih (i := i') (Fin.le_def.mpr (by dsimp [i']; omega)) (by dsimp [i']; omega)
    have hi_not : i ∉ p.support := fun hmem ↦ (not_lt_of_ge (hp_bnd i hmem).1) hii'
    refine ⟨.cons hadj p, (Walk.cons_isPath_iff hadj p).mpr ⟨hp_path, hi_not⟩, fun x hx ↦ ?_,
      fun j hij hjk ↦ ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨le_rfl, hik⟩
      · exact ⟨le_trans hii'.le (hp_bnd x hx).1, (hp_bnd x hx).2⟩
    · rw [Walk.support_cons, List.mem_cons]
      rcases eq_or_lt_of_le hij with rfl | _
      · exact .inl rfl
      · exact .inr (hp_mem j (Fin.le_def.mpr (by dsimp [i']; omega)) hjk)

/-- Linear running-intersection property: if `i ≤ j ≤ k` and `v ∈ bag i ∩ bag k`, then
`v ∈ bag j`. -/
theorem IsCliquePath.mem_bag_of_le_of_le {G : SimpleGraph V} {l : ℕ} {bag : Fin l → Set V}
    (h : IsCliquePath G l bag) {v : V} {i j k : Fin l} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : v ∈ bag i) (hk : v ∈ bag k) : v ∈ bag j := by
  obtain ⟨q, hq_path, -, hq_mem⟩ := exists_isPath_pathGraph_of_le (hij.trans hjk)
  exact h.isTreeDecomposition.inter_subset_of_mem_path hq_path (hq_mem j hij hjk) ⟨hi, hk⟩

/-- 1-indexed bags `K₁, …, K_l` padded with dummy empty sets `K₀ = ∅` and `K_k = ∅` for `k > l`. -/
noncomputable def cliquePathBag [Fintype V] {l : ℕ} (bag : Fin l → Set V) (k : ℕ) : Finset V := by
  classical
  exact if h : 1 ≤ k ∧ k ≤ l then (Set.toFinite (bag ⟨k - 1, by omega⟩)).toFinset else ∅

theorem mem_cliquePathBag_iff [Fintype V] {l : ℕ} {bag : Fin l → Set V} {k : ℕ} {v : V} :
    v ∈ cliquePathBag bag k ↔ ∃ h : 1 ≤ k ∧ k ≤ l, v ∈ bag ⟨k - 1, by omega⟩ := by
  classical
  by_cases h : 1 ≤ k ∧ k ≤ l
  · simp [cliquePathBag, h]
  · simp [cliquePathBag, h]

@[simp]
theorem cliquePathBag_zero [Fintype V] {l : ℕ} (bag : Fin l → Set V) :
    cliquePathBag bag 0 = ∅ := by
  ext v; simp [mem_cliquePathBag_iff]

theorem cliquePathBag_gt [Fintype V] {l : ℕ} (bag : Fin l → Set V) {k : ℕ} (hk : l < k) :
    cliquePathBag bag k = ∅ := by
  ext v; simp only [mem_cliquePathBag_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hle⟩, _⟩; omega

theorem cliquePathBag_isClique [Fintype V] {G : SimpleGraph V} {l : ℕ} {bag : Fin l → Set V}
    (h : IsCliquePath G l bag) (k : ℕ) : G.IsClique ((cliquePathBag bag k : Finset V) : Set V) := by
  intro u hu v hv hne
  obtain ⟨h1, hu'⟩ := mem_cliquePathBag_iff.mp (Finset.mem_coe.mp hu)
  obtain ⟨_, hv'⟩ := mem_cliquePathBag_iff.mp (Finset.mem_coe.mp hv)
  exact (h.bag_isClique ⟨k - 1, by omega⟩) hu' hv' hne

theorem cliquePathBag_consecutive [Fintype V] {G : SimpleGraph V} {l : ℕ} {bag : Fin l → Set V}
    (h : IsCliquePath G l bag) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    {v : V} (hi : v ∈ cliquePathBag bag i) (hk : v ∈ cliquePathBag bag k) :
    v ∈ cliquePathBag bag j := by
  obtain ⟨hi_b, hvi⟩ := mem_cliquePathBag_iff.mp hi
  obtain ⟨hk_b, hvk⟩ := mem_cliquePathBag_iff.mp hk
  refine mem_cliquePathBag_iff.mpr ⟨⟨by omega, by omega⟩, ?_⟩
  exact h.mem_bag_of_le_of_le (i := ⟨i - 1, by omega⟩) (j := ⟨j - 1, by omega⟩)
    (k := ⟨k - 1, by omega⟩) (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
    hvi hvk

/-- Vertex set of subproblem `G_p = G[(⋃_{i=1}^p K_i) \ K_{p+1}]` for `0 ≤ p ≤ l`. -/
noncomputable def intervalSubVerts [Fintype V] [DecidableEq V] {l : ℕ} (bag : Fin l → Set V)
    (p : ℕ) : Finset V :=
  ((Finset.Icc 1 p).biUnion (cliquePathBag bag)) \ cliquePathBag bag (p + 1)

@[simp]
theorem intervalSubVerts_zero [Fintype V] [DecidableEq V] {l : ℕ} (bag : Fin l → Set V) :
    intervalSubVerts bag 0 = ∅ := by
  simp [intervalSubVerts]

theorem intervalSubVerts_full [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    {bag : Fin l → Set V} (h : IsCliquePath G l bag) :
    intervalSubVerts bag l = Finset.univ := by
  ext v
  simp only [intervalSubVerts, cliquePathBag_gt bag (Nat.lt_succ_self l), Finset.sdiff_empty,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := h.isTreeDecomposition.exists_mem_of_vertex v
  refine ⟨i.1 + 1, ⟨by omega, by omega⟩, mem_cliquePathBag_iff.mpr ⟨⟨by omega, by omega⟩, ?_⟩⟩
  simpa using hi

/-- Every clique `C` contained in `V(G_p)` lies inside `K_j \ K_{p+1}` for some `1 ≤ j ≤ p`. -/
theorem exists_cliquePathBag_containing_clique [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {l : ℕ} {bag : Fin l → Set V} (h : IsCliquePath G l bag) {p : ℕ} (hp1 : 1 ≤ p)
    {C : Finset V} (hC_sub : C ⊆ intervalSubVerts bag p) (hC_cl : G.IsClique (C : Set V)) :
    ∃ j ∈ Finset.Icc 1 p, C ⊆ cliquePathBag bag j \ cliquePathBag bag (p + 1) := by
  obtain ⟨M, hMmax, hCM⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hC_cl
  obtain ⟨r, hr⟩ := h.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hMmax)
  have hC_r : C ⊆ cliquePathBag bag (r.1 + 1) := by
    intro v hv
    refine mem_cliquePathBag_iff.mpr ⟨⟨by omega, by omega⟩, ?_⟩
    have hvr : v ∈ bag r := hr.symm ▸ Finset.mem_coe.mpr (hCM hv)
    simpa using hvr
  have hC_not_p1 : ∀ v ∈ C, v ∉ cliquePathBag bag (p + 1) :=
    fun v hv ↦ (Finset.mem_sdiff.mp (hC_sub hv)).2
  by_cases hrp : r.1 + 1 ≤ p
  · refine ⟨r.1 + 1, Finset.mem_Icc.mpr ⟨by omega, hrp⟩, fun v hv ↦ ?_⟩
    exact Finset.mem_sdiff.mpr ⟨hC_r hv, hC_not_p1 v hv⟩
  · refine ⟨p, Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hC_sub hv)).1
    have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
    have hvp : v ∈ cliquePathBag bag p :=
      cliquePathBag_consecutive h hkp (by omega) hvk (hC_r hv)
    exact Finset.mem_sdiff.mpr ⟨hvp, hC_not_p1 v hv⟩

/-- **Proposition 2.1 (`lem:clusters`)**: for every cluster `C` of a solution `S_p` of `G_p`,
there exists an index `j ∈ {1, …, p}` such that `C ⊆ K_j \ K_{p+1}`. -/
theorem prop_interval_clusters [Fintype V] [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    {bag : Fin l → Set V} (h : IsCliquePath G l bag) {p : ℕ} (hp1 : 1 ≤ p)
    {S C : Finset V} (hS : S ⊆ intervalSubVerts bag p) (hC : IsClusterOf G S C) :
    ∃ j ∈ Finset.Icc 1 p, C ⊆ cliquePathBag bag j \ cliquePathBag bag (p + 1) :=
  exists_cliquePathBag_containing_clique h hp1 (hC.subset.trans hS) hC.isClique

/-- Vertices in `V(G_i)` have no edges to vertices in `K_j \ (K_i ∪ K_{p+1})` when `i < j ≤ p`. -/
private lemma no_edge_intervalSubVerts_sdiff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {l : ℕ} {bag : Fin l → Set V} (h : IsCliquePath G l bag) {i j p : ℕ}
    (hij : i < j)
    {u v : V} (hu : u ∈ intervalSubVerts bag i)
    (hv : v ∈ cliquePathBag bag j \ (cliquePathBag bag i ∪ cliquePathBag bag (p + 1))) :
    u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨hu_u, hu_not⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu_u
  have ha_le : a ≤ i := (Finset.mem_Icc.mp ha).2
  obtain ⟨hvj, hv_not⟩ := Finset.mem_sdiff.mp hv
  have hv_not_i : v ∉ cliquePathBag bag i := fun hvi ↦ hv_not (Finset.mem_union_left _ hvi)
  have hne : u ≠ v := by
    rintro rfl
    have h1 : 1 ≤ i := by have := (Finset.mem_Icc.mp ha).1; omega
    exact hv_not_i (cliquePathBag_consecutive h ha_le hij.le hua hvj)
  refine ⟨hne, fun hadj ↦ ?_⟩
  obtain ⟨m, hum, hvm⟩ := h.isTreeDecomposition.exists_bag_of_adj hadj
  have hum' : u ∈ cliquePathBag bag (m.1 + 1) :=
    mem_cliquePathBag_iff.mpr ⟨⟨by omega, by omega⟩, by simpa using hum⟩
  have hvm' : v ∈ cliquePathBag bag (m.1 + 1) :=
    mem_cliquePathBag_iff.mpr ⟨⟨by omega, by omega⟩, by simpa using hvm⟩
  by_cases hm : m.1 + 1 ≤ i
  · exact hv_not_i (cliquePathBag_consecutive h hm hij.le hvm' hvj)
  · exact hu_not (cliquePathBag_consecutive h (show a ≤ i + 1 by omega) (by omega) hua hum')

/-- **Equation (1) (`eq:dp-cvd-interval`, Section 2)**: exact dynamic programming recurrence for
maximum-weight induced cluster subgraphs on interval graphs. -/
theorem interval_dp_recurrence [Fintype V] [DecidableEq V] {G : SimpleGraph V} (w : V → ℚ)
    {l : ℕ} {bag : Fin l → Set V} (h : IsCliquePath G l bag) {p : ℕ} (hp1 : 1 ≤ p) :
    let inner (i : ℕ) (hi : i < p) : ℚ :=
      ((Finset.Icc (i + 1) p).image fun j ↦
        maxCliqueWeightOn G w (cliquePathBag bag j \
          (cliquePathBag bag i ∪ cliquePathBag bag (p + 1)))).max'
        ((Finset.nonempty_Icc.mpr (by omega)).image _)
    let outerSet : Finset ℚ := (Finset.range p).attach.image fun i ↦
      maxClusterWeightOn G w (intervalSubVerts bag i.1) + inner i.1 (Finset.mem_range.mp i.2)
    have houter : outerSet.Nonempty :=
      ((Finset.nonempty_range_iff.mpr (by omega)).attach).image _
    maxClusterWeightOn G w (intervalSubVerts bag p) = outerSet.max' houter := by
  intro inner outerSet houter
  -- Upper bound on RHS: every pair `(i, j)` with `i < j ≤ p` produces a valid solution of `G_p`.
  have hRHS_le : outerSet.max' houter ≤
      maxClusterWeightOn G w (intervalSubVerts bag p) := by
    refine Finset.max'_le _ _ _ fun q hq ↦ ?_
    obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hq
    have hip : i < p := Finset.mem_range.mp hi
    have hinner_mem := Finset.max'_mem
      ((Finset.Icc (i + 1) p).image fun j ↦
        maxCliqueWeightOn G w (cliquePathBag bag j \
          (cliquePathBag bag i ∪ cliquePathBag bag (p + 1))))
      ((Finset.nonempty_Icc.mpr (by omega)).image _)
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hinner_mem
    obtain ⟨hij, hjp⟩ := Finset.mem_Icc.mp hj
    dsimp only [inner]
    rw [← hj_eq]
    obtain ⟨S_i, hS_i_sub, hS_i_sol, hS_i_wt⟩ :=
      exists_optimal_clusterSolutionOn G w (intervalSubVerts bag i)
    obtain ⟨C, hC_sub, hC_cl, hC_wt⟩ :=
      exists_optimal_cliqueOn G w
        (cliquePathBag bag j \ (cliquePathBag bag i ∪ cliquePathBag bag (p + 1)))
    have hdisj : Disjoint S_i C := Finset.disjoint_left.mpr fun u huS huC ↦
      (no_edge_intervalSubVerts_sdiff h (by omega) (hS_i_sub huS) (hC_sub huC)).1 rfl
    have hno : ∀ u ∈ S_i, ∀ v ∈ C, ¬ G.Adj u v := fun u huS v hvC ↦
      (no_edge_intervalSubVerts_sdiff h (by omega) (hS_i_sub huS) (hC_sub hvC)).2
    have hSC_sol : IsClusterSolution G (S_i ∪ C) :=
      hS_i_sol.union_of_no_edges (IsClusterSolution.of_isClique hC_cl) hno
    have hSC_sub : S_i ∪ C ⊆ intervalSubVerts bag p := by
      refine Finset.union_subset ?_ ?_
      · intro u hu
        obtain ⟨hu_u, hu_not⟩ := Finset.mem_sdiff.mp (hS_i_sub hu)
        obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu_u
        obtain ⟨ha1, hai⟩ := Finset.mem_Icc.mp ha
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, hua⟩, fun hup1 ↦ ?_⟩
        exact hu_not (cliquePathBag_consecutive h (by omega) (by omega) hua hup1)
      · intro v hv
        obtain ⟨hvj, hv_not⟩ := Finset.mem_sdiff.mp (hC_sub hv)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjp⟩, hvj⟩,
          fun hvp1 ↦ hv_not (Finset.mem_union_right _ hvp1)⟩
    have hwt : setWeight w (S_i ∪ C) = setWeight w S_i + setWeight w C :=
      setWeight_union_of_disjoint w hdisj
    linarith [setWeight_le_maxClusterWeightOn (w := w) hSC_sub hSC_sol]
  -- Lower bound on RHS: decompose an optimal solution `S_p` by its rightmost cluster.
  have hLHS_le : maxClusterWeightOn G w (intervalSubVerts bag p) ≤ outerSet.max' houter := by
    obtain ⟨S, hS_sub, hS_sol, hS_wt⟩ :=
      exists_optimal_clusterSolutionOn G w (intervalSubVerts bag p)
    by_cases hS_empty : S = ∅
    · subst hS_empty
      rw [← hS_wt, setWeight_empty]
      have h0mem : (⟨0, Finset.mem_range.mpr (by omega)⟩ : {x // x ∈ Finset.range p}) ∈
          (Finset.range p).attach := Finset.mem_attach _ _
      have hle_outer := Finset.le_max' outerSet _ (Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr
        (by omega)⟩, h0mem, rfl⟩)
      have h1mem : 1 ∈ Finset.Icc (0 + 1) p := Finset.mem_Icc.mpr ⟨le_rfl, hp1⟩
      have hle_inner : maxCliqueWeightOn G w
          (cliquePathBag bag 1 \ (cliquePathBag bag 0 ∪ cliquePathBag bag (p + 1))) ≤
          inner 0 (by omega) :=
        Finset.le_max' ((Finset.Icc (0 + 1) p).image fun j ↦
          maxCliqueWeightOn G w (cliquePathBag bag j \
            (cliquePathBag bag 0 ∪ cliquePathBag bag (p + 1)))) _
          (Finset.mem_image.mpr ⟨1, h1mem, rfl⟩)
      have hnonneg : 0 ≤ maxCliqueWeightOn G w
          (cliquePathBag bag 1 \ (cliquePathBag bag 0 ∪ cliquePathBag bag (p + 1))) := by
        simpa [setWeight_empty] using setWeight_le_maxCliqueWeightOn (G := G) (w := w)
          (Finset.empty_subset _) (by simp)
      have h0val : maxClusterWeightOn G w (intervalSubVerts bag 0) = 0 := by simp
      linarith
    · have hcl_ne : (clustersOf G S).Nonempty := by
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
        exact ⟨clusterContaining G S v, (mem_clustersOf_iff hS_sol).mpr
          (isClusterOf_clusterContaining hS_sol hv)⟩
      -- For each cluster `C`, define `minIdx C = min {k ∈ [1, p] | (C ∩ K_k).Nonempty}`.
      have hC_idx_ne : ∀ C ∈ clustersOf G S,
          ((Finset.Icc 1 p).filter fun k ↦ (C ∩ cliquePathBag bag k).Nonempty).Nonempty := by
        intro C hC
        have hCcl := (mem_clustersOf_iff hS_sol).mp hC
        obtain ⟨j, hj, hCj⟩ := prop_interval_clusters h hp1 hS_sub hCcl
        obtain ⟨v, hv⟩ := hCcl.nonempty
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨v, Finset.mem_inter.mpr
          ⟨hv, (Finset.mem_sdiff.mp (hCj hv)).1⟩⟩⟩⟩
      let minIdx (C : Finset V) : ℕ :=
        if hne : ((Finset.Icc 1 p).filter fun k ↦ (C ∩ cliquePathBag bag k).Nonempty).Nonempty
        then ((Finset.Icc 1 p).filter fun k ↦ (C ∩ cliquePathBag bag k).Nonempty).min' hne
        else 0
      -- Pick a rightmost cluster `C_t` maximizing `minIdx`.
      obtain ⟨Ct, hCt_mem, hCt_max⟩ := Finset.exists_max_image (clustersOf G S) minIdx hcl_ne
      have hCt := (mem_clustersOf_iff hS_sol).mp hCt_mem
      have hCt_ne := hC_idx_ne Ct hCt_mem
      set j₀ := minIdx Ct
      have hj₀_eq : j₀ = ((Finset.Icc 1 p).filter fun k ↦
          (Ct ∩ cliquePathBag bag k).Nonempty).min' hCt_ne := by
        simp only [j₀, minIdx, hCt_ne, ↓reduceDIte]
      have hj₀_mem : j₀ ∈ (Finset.Icc 1 p).filter fun k ↦ (Ct ∩ cliquePathBag bag k).Nonempty :=
        hj₀_eq ▸ Finset.min'_mem _ hCt_ne
      have hj₀_Icc : 1 ≤ j₀ ∧ j₀ ≤ p := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_hit : (Ct ∩ cliquePathBag bag j₀).Nonempty := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_min : ∀ k ∈ Finset.Icc 1 p, (Ct ∩ cliquePathBag bag k).Nonempty → j₀ ≤ k :=
        fun k hk hhit ↦ hj₀_eq ▸ Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hhit⟩)
      -- By Proposition 2.1, `Ct ⊆ K_r \ K_{p+1}` for some `1 ≤ r ≤ p`; necessarily `j₀ ≤ r`.
      obtain ⟨r, hr_Icc, hCt_r⟩ := prop_interval_clusters h hp1 hS_sub hCt
      obtain ⟨v₀, hv₀⟩ := hCt.nonempty
      have hj₀_le_r : j₀ ≤ r := hj₀_min r hr_Icc
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀, (Finset.mem_sdiff.mp (hCt_r hv₀)).1⟩⟩
      let i := j₀ - 1
      have hi_lt : i < p := by omega
      have hCt_not_i : Disjoint Ct (cliquePathBag bag i) := by
        rw [Finset.disjoint_left]
        intro v hvCt hvi
        by_cases hj1 : j₀ = 1
        · have : i = 0 := by omega
          rw [this, cliquePathBag_zero] at hvi
          exact Finset.notMem_empty v hvi
        · have hi_Icc : i ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle := hj₀_min i hi_Icc ⟨v, Finset.mem_inter.mpr ⟨hvCt, hvi⟩⟩
          omega
      have hCt_in :
          Ct ⊆ cliquePathBag bag r \ (cliquePathBag bag i ∪ cliquePathBag bag (p + 1)) := by
        intro v hv
        obtain ⟨hvr, hvp1⟩ := Finset.mem_sdiff.mp (hCt_r hv)
        refine Finset.mem_sdiff.mpr ⟨hvr, fun hu ↦ ?_⟩
        rcases Finset.mem_union.mp hu with hvi | hvp1'
        · exact Finset.disjoint_left.mp hCt_not_i hv hvi
        · exact hvp1 hvp1'
      -- Every vertex in `S \ Ct` lies in `intervalSubVerts bag i`.
      have hrest_sub : S \ Ct ⊆ intervalSubVerts bag i := by
        intro v hv
        obtain ⟨hvS, hvCt⟩ := Finset.mem_sdiff.mp hv
        let Cv := clusterContaining G S v
        have hCv_cl : IsClusterOf G S Cv := isClusterOf_clusterContaining hS_sol hvS
        have hCv_mem : Cv ∈ clustersOf G S := (mem_clustersOf_iff hS_sol).mpr hCv_cl
        have hCv_ne_Ct : Cv ≠ Ct := fun heq ↦
          hvCt (heq ▸ mem_clusterContaining.mpr ⟨hvS, .inl rfl⟩)
        -- `Cv` and `Ct` cannot share any clique `K_k`.
        have hCv_no_share : ∀ k, (Cv ∩ cliquePathBag bag k).Nonempty →
            (Ct ∩ cliquePathBag bag k).Nonempty → False := by
          rintro k ⟨a, ha⟩ ⟨b, hb⟩
          have haCv := (Finset.mem_inter.mp ha).1
          have haK := (Finset.mem_inter.mp ha).2
          have hbCt := (Finset.mem_inter.mp hb).1
          have hbK := (Finset.mem_inter.mp hb).2
          have hab : a ≠ b := fun heq ↦
            Finset.disjoint_left.mp (hCv_cl.disjoint_of_ne hCt hCv_ne_Ct) haCv (heq ▸ hbCt)
          exact hCv_cl.no_adj_of_ne hCt hCv_ne_Ct haCv hbCt
            (cliquePathBag_isClique h k haK hbK hab)
        have hCv_not_j₀ : v ∉ cliquePathBag bag j₀ := fun hvj₀ ↦
          hCv_no_share j₀ ⟨v, Finset.mem_inter.mpr
            ⟨mem_clusterContaining.mpr ⟨hvS, .inl rfl⟩, hvj₀⟩⟩ hj₀_hit
        -- `Cv` hits some `K_k` with `k ≤ minIdx Cv ≤ j₀` and `k ≠ j₀`, so `k < j₀`.
        have hCv_ne := hC_idx_ne Cv hCv_mem
        have hmin_le : minIdx Cv ≤ j₀ := hCt_max Cv hCv_mem
        have hmCv_eq : minIdx Cv = ((Finset.Icc 1 p).filter fun k ↦
            (Cv ∩ cliquePathBag bag k).Nonempty).min' hCv_ne := by
          simp only [minIdx, hCv_ne, ↓reduceDIte]
        have hmCv_mem := hmCv_eq ▸ Finset.min'_mem _ hCv_ne
        have hmCv_hit := (Finset.mem_filter.mp hmCv_mem).2
        have hmCv_lt : minIdx Cv < j₀ := by
          rcases lt_or_eq_of_le hmin_le with hlt | heq
          · exact hlt
          · exact (hCv_no_share j₀ (heq ▸ hmCv_hit) hj₀_hit).elim
        -- By Prop 2.1, `Cv ⊆ K_q` for some `q ∈ [1, p]`; we must have `q < j₀`!
        obtain ⟨q, hq_Icc, hCv_q⟩ := prop_interval_clusters h hp1 hS_sub hCv_cl
        have hq_lt : q < j₀ := by
          by_contra hge
          push Not at hge
          obtain ⟨u, hu⟩ := hmCv_hit
          have huCv := (Finset.mem_inter.mp hu).1
          have hu_min := (Finset.mem_inter.mp hu).2
          have hu_q := (Finset.mem_sdiff.mp (hCv_q huCv)).1
          have hu_j₀ : u ∈ cliquePathBag bag j₀ :=
            cliquePathBag_consecutive h hmCv_lt.le hge hu_min hu_q
          exact hCv_no_share j₀ ⟨u, Finset.mem_inter.mpr ⟨huCv, hu_j₀⟩⟩ hj₀_hit
        have hvq : v ∈ cliquePathBag bag q :=
          (Finset.mem_sdiff.mp (hCv_q (mem_clusterContaining.mpr ⟨hvS, .inl rfl⟩))).1
        have hi1_eq : i + 1 = j₀ := by omega
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨q, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq_Icc).1, by omega⟩, hvq⟩,
          hi1_eq ▸ hCv_not_j₀⟩
      have hrest_sol : IsClusterSolution G (S \ Ct) := hS_sol.subset Finset.sdiff_subset
      have hwt_split : setWeight w S = setWeight w (S \ Ct) + setWeight w Ct := by
        have := setWeight_sdiff_add_inter w S Ct
        rw [Finset.inter_eq_right.mpr hCt.subset] at this
        linarith
      have hle_rest := setWeight_le_maxClusterWeightOn (w := w) hrest_sub hrest_sol
      have hle_Ct := setWeight_le_maxCliqueWeightOn (w := w) hCt_in hCt.isClique
      have hle_inner : maxCliqueWeightOn G w
          (cliquePathBag bag r \ (cliquePathBag bag i ∪ cliquePathBag bag (p + 1))) ≤
          inner i hi_lt :=
        Finset.le_max' ((Finset.Icc (i + 1) p).image fun j ↦
          maxCliqueWeightOn G w (cliquePathBag bag j \
            (cliquePathBag bag i ∪ cliquePathBag bag (p + 1)))) _
          (Finset.mem_image.mpr
            ⟨r, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr_Icc).2⟩, rfl⟩)
      have hle_outer := Finset.le_max' outerSet _ (Finset.mem_image.mpr
        ⟨⟨i, Finset.mem_range.mpr hi_lt⟩, Finset.mem_attach _ _, rfl⟩)
      linarith
  exact le_antisymm hLHS_le hRHS_le

end CliquePath

end Papers.arxiv_2604_20457
