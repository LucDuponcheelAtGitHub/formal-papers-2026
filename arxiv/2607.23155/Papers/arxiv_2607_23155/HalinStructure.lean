module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of Halin Graphs

This module establishes the foundational combinatorial and planar-embedding properties of
`HalinGraph` used across Sections 2, 4, and 5 of Babu, Ghosal, and Simoes,
*Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`):

* **Leaf/internal partition and handshaking bounds**: `HalinGraph.card_internalFinset_add_cycleLen`,
  `HalinGraph.card_internalFinset_le_cycleLen_sub_two` (`1 ≤ |int(T)| ≤ l - 2`),
  `HalinGraph.two_mul_cycleLen_ge_card_add_two` (`2l ≥ n + 2`), and the degree-`≥ 4` inequality
  `HalinGraph.three_mul_cycleLen_ge_two_mul_card_add_two` (`3l ≥ 2n + 2`).
* **Planar-rotation face-boundary lemmas**: `HalinGraph.cycle_succ_of_rot_leaf` (two consecutive
  leaf darts around an internal vertex correspond to consecutive cycle vertices `cᵢ, c_{i+1}`)
  and `HalinGraph.card_leaf_right_boundary_le_internal_deg` (the leaves of any internal vertex `u`
  have at most `d_I(u)` right endpoints on the outer cycle).
* **Fan structure**: `HalinGraph.exists_two_fanCenters` (Section 2, every Halin graph with
  `|int(T)| ≥ 2` has at least two distinct fan centers) and
  `HalinGraph.fanCenter_exists_two_consec_leaves`.
* **Vertex cover lower bounds**: `HalinGraph.two_mul_indep_le_card_sub_one` (`2α(G) ≤ n - 1`),
  yielding both the strengthened lower bound `HalinGraph.card_add_one_le_two_mul_mvc`
  (`⌊n/2⌋ + 1 ≤ mvc(G)`) and Observation `obs:mvchalin` (`⌈n/2⌉ ≤ mvc(G)`).
* **No-three-consecutive minimum vertex cover** (Section 5, Observation at `main.tex:868`):
  `HalinGraph.exists_minVertexCover_no_three_consec`.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

section HalinBasic

variable {V : Type*}

/-- Every vertex of a Halin graph is either a leaf or an internal vertex of its underlying tree. -/
theorem HalinGraph.isTreeLeaf_or_isTreeInternal (H : HalinGraph V) (v : V) :
    IsTreeLeaf H.tree v ∨ IsTreeInternal H.tree v := by
  obtain ⟨u, hu⟩ := H.exists_internal
  by_cases hvu : v = u
  · subst hvu; exact Or.inr hu
  · obtain ⟨p⟩ := H.isTree.connected v u
    cases p with
    | nil => exact absurd rfl hvu
    | cons hadj _ => exact isTreeLeaf_or_isTreeInternal_of_adj hadj

/-- A vertex of a Halin graph is internal iff it is not a leaf of the underlying tree. -/
theorem HalinGraph.isTreeInternal_iff_not_isTreeLeaf (H : HalinGraph V) (v : V) :
    IsTreeInternal H.tree v ↔ ¬ IsTreeLeaf H.tree v := by
  constructor
  · intro hi hl; exact not_isTreeInternal_of_isTreeLeaf hl hi
  · intro hnl
    rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
    · exact absurd hl hnl
    · exact hi

/-- Every cycle vertex `H.cycle i` is a leaf of `H.tree`. -/
theorem HalinGraph.isTreeLeaf_cycle (H : HalinGraph V) (i : ZMod H.cycleLen) :
    IsTreeLeaf H.tree (H.cycle i) :=
  (H.isTreeLeaf_iff_mem_range (H.cycle i)).mpr ⟨i, rfl⟩

/-- No two leaves of `H.tree` are adjacent in `H.tree`. -/
theorem HalinGraph.not_tree_adj_of_isTreeLeaf (H : HalinGraph V) {u v : V}
    (hu : IsTreeLeaf H.tree u) (hv : IsTreeLeaf H.tree v) : ¬ H.tree.Adj u v := by
  intro huv
  obtain ⟨w, hw⟩ := H.exists_internal
  have hwu : w ≠ u := fun h ↦ not_isTreeInternal_of_isTreeLeaf hu (h ▸ hw)
  have hwv : w ≠ v := fun h ↦ not_isTreeInternal_of_isTreeLeaf hv (h ▸ hw)
  obtain ⟨p⟩ := H.isTree.connected u w
  have hp : ∀ {x y : V} (q : H.tree.Walk x y), (x = u ∨ x = v) → y ≠ u → y ≠ v → False := by
    intro x y q
    induction q with
    | nil =>
      rintro (rfl | rfl) h1 h2
      · exact h1 rfl
      · exact h2 rfl
    | @cons a b c hab q ih =>
      rintro (rfl | rfl) h1 h2
      · exact ih (Or.inr (hu.unique hab huv)) h1 h2
      · exact ih (Or.inl (hv.unique hab huv.symm)) h1 h2
  exact hp p (Or.inl rfl) hwu hwv

/-- Every tree neighbor of a cycle vertex is an internal vertex of `H.tree`. -/
theorem HalinGraph.isTreeInternal_of_tree_adj_cycle (H : HalinGraph V)
    {u : V} {i : ZMod H.cycleLen} (hadj : H.tree.Adj u (H.cycle i)) :
    IsTreeInternal H.tree u := by
  rw [H.isTreeInternal_iff_not_isTreeLeaf]
  intro hl
  exact H.not_tree_adj_of_isTreeLeaf hl (H.isTreeLeaf_cycle i) hadj

/-- The unique tree neighbor of a cycle vertex `H.cycle i`. -/
noncomputable def HalinGraph.cycleNeighbor (H : HalinGraph V) (i : ZMod H.cycleLen) : V :=
  (isTreeLeaf_iff.mp (H.isTreeLeaf_cycle i)).choose

/-- `H.cycleNeighbor i` is adjacent in `H.tree` to `H.cycle i`. -/
theorem HalinGraph.tree_adj_cycleNeighbor (H : HalinGraph V) (i : ZMod H.cycleLen) :
    H.tree.Adj (H.cycle i) (H.cycleNeighbor i) :=
  (isTreeLeaf_iff.mp (H.isTreeLeaf_cycle i)).choose_spec.1

/-- `H.cycleNeighbor i` is the unique neighbor of `H.cycle i` in `H.tree`. -/
theorem HalinGraph.eq_cycleNeighbor_of_tree_adj (H : HalinGraph V)
    {i : ZMod H.cycleLen} {u : V} (hadj : H.tree.Adj (H.cycle i) u) :
    u = H.cycleNeighbor i :=
  (isTreeLeaf_iff.mp (H.isTreeLeaf_cycle i)).choose_spec.2 u hadj

/-- `H.cycleNeighbor i` is an internal vertex of `H.tree`. -/
theorem HalinGraph.isTreeInternal_cycleNeighbor (H : HalinGraph V) (i : ZMod H.cycleLen) :
    IsTreeInternal H.tree (H.cycleNeighbor i) :=
  H.isTreeInternal_of_tree_adj_cycle (H.tree_adj_cycleNeighbor i).symm

/-- Any graph edge incident to an internal vertex is a tree edge. -/
theorem HalinGraph.tree_adj_of_graph_adj_internal (H : HalinGraph V) {u v : V}
    (hu : IsTreeInternal H.tree u) (hadj : H.graph.Adj u v) : H.tree.Adj u v := by
  rcases H.graph_adj.mp hadj with ht | hc
  · exact ht
  · rcases cycleAdj_iff.mp hc with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact absurd (H.isTreeLeaf_cycle i) (not_isTreeInternal_of_isTreeLeaf · hu)
    · exact absurd (H.isTreeLeaf_cycle (i + 1)) (not_isTreeInternal_of_isTreeLeaf · hu)

/-- Consecutive cycle vertices `H.cycle i` and `H.cycle (i + 1)` are adjacent in `H.graph`. -/
theorem HalinGraph.graph_adj_cycle_succ (H : HalinGraph V) (i : ZMod H.cycleLen) :
    H.graph.Adj (H.cycle i) (H.cycle (i + 1)) :=
  H.graph_adj_of_cycle (cycleAdj_iff.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)

/-- Every graph edge incident to `H.cycle i` goes either to `H.cycleNeighbor i`,
`H.cycle (i - 1)`, or `H.cycle (i + 1)`. -/
theorem HalinGraph.graph_adj_cycle_iff (H : HalinGraph V) (i : ZMod H.cycleLen) (w : V) :
    H.graph.Adj (H.cycle i) w ↔
      w = H.cycleNeighbor i ∨ w = H.cycle (i - 1) ∨ w = H.cycle (i + 1) := by
  constructor
  · intro hadj
    rcases H.graph_adj.mp hadj with ht | hc
    · exact Or.inl (H.eq_cycleNeighbor_of_tree_adj ht)
    · rcases cycleAdj_iff.mp hc with ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hij : i = j := H.cycle_injective h1
        subst hij
        exact Or.inr (Or.inr h2)
      · have hij : i = j + 1 := H.cycle_injective h1
        have hj : j = i - 1 := by rw [hij]; ring
        subst hj
        exact Or.inr (Or.inl h2)
  · rintro (rfl | rfl | rfl)
    · exact H.graph_adj_of_tree (H.tree_adj_cycleNeighbor i)
    · have h := (H.graph_adj_cycle_succ (i - 1)).symm
      simpa using h
    · exact H.graph_adj_cycle_succ i

/-- The tree is a subgraph of the Halin graph. -/
theorem HalinGraph.tree_le_graph (H : HalinGraph V) : H.tree ≤ H.graph :=
  fun _ _ h ↦ H.graph_adj_of_tree h

/-- In a Halin graph, the leaf vertex set as a `Finset`. -/
noncomputable def HalinGraph.leafFinset (H : HalinGraph V) : Finset V := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  exact Finset.univ.image H.cycle

/-- Membership in `H.leafFinset` is equivalent to `IsTreeLeaf H.tree`. -/
theorem HalinGraph.mem_leafFinset_iff (H : HalinGraph V) (v : V) :
    v ∈ H.leafFinset ↔ IsTreeLeaf H.tree v := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  simp only [HalinGraph.leafFinset, Finset.mem_image, Finset.mem_univ, true_and,
    H.isTreeLeaf_iff_mem_range, Set.mem_range]

/-- The cardinality of `H.leafFinset` is `H.cycleLen`. -/
theorem HalinGraph.card_leafFinset (H : HalinGraph V) :
    H.leafFinset.card = H.cycleLen := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  rw [HalinGraph.leafFinset, Finset.card_image_of_injective _ H.cycle_injective,
    Finset.card_univ, ZMod.card]

/-- The internal vertex set `int(T)` as a `Finset`. -/
noncomputable def HalinGraph.internalFinset [Fintype V] (H : HalinGraph V) : Finset V := by
  classical
  exact Finset.univ \ H.leafFinset

/-- Membership in `H.internalFinset` is equivalent to `IsTreeInternal H.tree`. -/
theorem HalinGraph.mem_internalFinset_iff [Fintype V] (H : HalinGraph V) (v : V) :
    v ∈ H.internalFinset ↔ IsTreeInternal H.tree v := by
  classical
  simp only [HalinGraph.internalFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
    H.mem_leafFinset_iff, H.isTreeInternal_iff_not_isTreeLeaf]

/-- `|int(T)| + l = n`. -/
theorem HalinGraph.card_internalFinset_add_cycleLen [Fintype V] (H : HalinGraph V) :
    H.internalFinset.card + H.cycleLen = Fintype.card V := by
  classical
  rw [← H.card_leafFinset, HalinGraph.internalFinset, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ]
  exact Nat.sub_add_cancel (Finset.card_le_univ H.leafFinset)

/-- `1 ≤ |int(T)|`. -/
theorem HalinGraph.one_le_card_internalFinset [Fintype V] (H : HalinGraph V) :
    1 ≤ H.internalFinset.card := by
  obtain ⟨v, hv⟩ := H.exists_internal
  exact Finset.card_pos.mpr ⟨v, (H.mem_internalFinset_iff v).mpr hv⟩

/-- `4 ≤ |V|` for any Halin graph. -/
theorem HalinGraph.four_le_card [Fintype V] (H : HalinGraph V) : 4 ≤ Fintype.card V := by
  have h1 := H.card_internalFinset_add_cycleLen
  have h2 := H.one_le_card_internalFinset
  have h3 := H.three_le_cycleLen
  omega

/-- Every leaf of `H.tree` has tree-degree `1`. -/
theorem HalinGraph.tree_degree_of_isTreeLeaf [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj] {v : V} (hv : IsTreeLeaf H.tree v) : H.tree.degree v = 1 := by
  obtain ⟨w, hw, huniq⟩ := isTreeLeaf_iff.mp hv
  have hnf : H.tree.neighborFinset v = {w} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨huniq x, fun h ↦ h ▸ hw⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- Every internal vertex of `H.tree` has tree-degree at least `3`. -/
theorem HalinGraph.three_le_tree_degree_of_isTreeInternal [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj] {v : V} (hv : IsTreeInternal H.tree v) : 3 ≤ H.tree.degree v := by
  classical
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, ha1, ha2, ha3⟩ := H.no_deg_two v hv
  have hsub : ({w₁, w₂, w₃} : Finset V) ⊆ H.tree.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({w₁, w₂, w₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact hcard ▸ Finset.card_le_card hsub

/-- General handshaking bound: if every internal vertex of `H.tree` has degree at least `d`,
then `d * |int(T)| + l ≤ 2 * (n - 1)`. -/
theorem HalinGraph.handshaking_internal_bound [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj] (d : ℕ)
    (hd : ∀ v, IsTreeInternal H.tree v → d ≤ H.tree.degree v) :
    d * H.internalFinset.card + H.cycleLen ≤ 2 * (Fintype.card V - 1) := by
  classical
  have hsum : ∑ v : V, H.tree.degree v = 2 * H.tree.edgeFinset.card :=
    H.tree.sum_degrees_eq_twice_card_edges
  have hedges : H.tree.edgeFinset.card + 1 = Fintype.card V := by
    have ht := (SimpleGraph.isTree_iff_connected_and_card (G := H.tree)).mp H.isTree
    have hc : Nat.card H.tree.edgeSet = H.tree.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    omega
  have hsplit : ∑ v : V, H.tree.degree v =
      (∑ v ∈ H.internalFinset, H.tree.degree v) + (∑ v ∈ H.leafFinset, H.tree.degree v) := by
    have hdisj : Disjoint H.internalFinset H.leafFinset := by
      rw [HalinGraph.internalFinset]
      exact disjoint_sdiff_self_left
    have hunion : H.internalFinset ∪ H.leafFinset = Finset.univ := by
      rw [HalinGraph.internalFinset]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
    rw [← Finset.sum_union hdisj, hunion]
  have hint_lb : d * H.internalFinset.card ≤ ∑ v ∈ H.internalFinset, H.tree.degree v := by
    calc d * H.internalFinset.card
        = ∑ _v ∈ H.internalFinset, d := by simp [mul_comm]
      _ ≤ ∑ v ∈ H.internalFinset, H.tree.degree v :=
          Finset.sum_le_sum fun v hv ↦ hd v ((H.mem_internalFinset_iff v).mp hv)
  have hleaf_eq : ∑ v ∈ H.leafFinset, H.tree.degree v = H.cycleLen := by
    calc ∑ v ∈ H.leafFinset, H.tree.degree v
        = ∑ _v ∈ H.leafFinset, 1 :=
          Finset.sum_congr rfl fun v hv ↦
            H.tree_degree_of_isTreeLeaf ((H.mem_leafFinset_iff v).mp hv)
      _ = H.leafFinset.card := by simp
      _ = H.cycleLen := H.card_leafFinset
  omega

/-- Claim `clm:nbound` combinatorial bound: `|int(T)| + 2 ≤ l`. -/
theorem HalinGraph.card_internalFinset_le_cycleLen_sub_two [Fintype V] (H : HalinGraph V) :
    H.internalFinset.card + 2 ≤ H.cycleLen := by
  classical
  have h1 := H.handshaking_internal_bound 3 (fun v hv ↦
    H.three_le_tree_degree_of_isTreeInternal hv)
  have h2 := H.card_internalFinset_add_cycleLen
  have h3 := H.four_le_card
  omega

/-- `2 * l ≥ n + 2` for every Halin graph. -/
theorem HalinGraph.two_mul_cycleLen_ge_card_add_two [Fintype V] (H : HalinGraph V) :
    Fintype.card V + 2 ≤ 2 * H.cycleLen := by
  have h1 := H.card_internalFinset_le_cycleLen_sub_two
  have h2 := H.card_internalFinset_add_cycleLen
  omega

/-- If every internal vertex of `H.tree` has degree at least `4`, then `3 * l ≥ 2 * n + 2`. -/
theorem HalinGraph.three_mul_cycleLen_ge_two_mul_card_add_two [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj] (hd : ∀ v, IsTreeInternal H.tree v → 4 ≤ H.tree.degree v) :
    2 * Fintype.card V + 2 ≤ 3 * H.cycleLen := by
  have h1 := H.handshaking_internal_bound 4 hd
  have h2 := H.card_internalFinset_add_cycleLen
  have h3 := H.four_le_card
  omega

end HalinBasic

/-! ### 2. Planar-Rotation Face-Boundary Lemmas -/

section PlanarRotationLemmas

variable {V : Type*}

/-- At a leaf `v` of `H.tree`, `H.rot.rot` fixes the unique outgoing dart from `v`. -/
theorem HalinGraph.rot_leaf_dart_eq_self (H : HalinGraph V) (d : H.tree.Dart)
    (hl : IsTreeLeaf H.tree d.fst) : H.rot.rot d = d := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact H.rot.fst_rot d
  · have hadj1 : H.tree.Adj d.fst (H.rot.rot d).snd := by
      have h := (H.rot.rot d).adj
      rwa [H.rot.fst_rot d] at h
    exact hl.unique hadj1 d.adj

/-- Key planar-rotation lemma: if two consecutive outgoing darts `d` and `H.rot.rot d` around an
internal vertex `u` both go to leaves `H.cycle i` and `H.cycle j`, then `j = i + 1`. -/
theorem HalinGraph.cycle_succ_of_rot_leaf (H : HalinGraph V) (d : H.tree.Dart)
    (i j : ZMod H.cycleLen)
    (hd : d.snd = H.cycle i) (hd' : (H.rot.rot d).snd = H.cycle j) :
    j = i + 1 := by
  have hu_int : IsTreeInternal H.tree d.fst :=
    H.isTreeInternal_of_tree_adj_cycle (hd ▸ d.adj)
  have hdsym_fst : d.symm.fst = H.cycle i := by simpa using hd
  have hfp1 : H.rot.facePerm d.symm = d := by
    rw [PlanarRotation.facePerm_apply,
      H.rot_leaf_dart_eq_self d.symm (hdsym_fst ▸ H.isTreeLeaf_cycle i), Dart.symm_symm]
  have hfp2 : (H.rot.facePerm ^ 2) d.symm = (H.rot.rot d).symm := by
    rw [pow_two, Equiv.Perm.mul_apply, hfp1, PlanarRotation.facePerm_apply]
  obtain ⟨k, hk0, hkfst, hmid⟩ := H.cycle_respects_rot i d.symm hdsym_fst
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    rw [pow_one, hfp1] at hkfst
    have hl : IsTreeLeaf H.tree d.fst := hkfst ▸ H.isTreeLeaf_cycle (i + 1)
    exact not_isTreeInternal_of_isTreeLeaf hl hu_int
  have hk_le2 : k ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hleaf2 : IsTreeLeaf H.tree ((H.rot.facePerm ^ 2) d.symm).fst := by
      rw [hfp2]
      change IsTreeLeaf H.tree (H.rot.rot d).snd
      rw [hd']
      exact H.isTreeLeaf_cycle j
    exact hmid 2 (by omega) hgt hleaf2
  have hk2 : k = 2 := by omega
  subst hk2
  rw [hfp2] at hkfst
  change (H.rot.rot d).snd = H.cycle (i + 1) at hkfst
  rw [hd'] at hkfst
  exact H.cycle_injective hkfst

/-- For any internal vertex `u` of `H.tree`, the number of leaves `cᵢ` adjacent to `u` such that
`c_{i+1}` is not adjacent to `u` is at most the number of internal neighbors of `u` in `H.tree`. -/
theorem HalinGraph.card_leaf_right_boundary_le_internal_deg [Fintype V] (H : HalinGraph V)
    (u : V) :
    have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
    let _ := Classical.decEq V
    let _ := Classical.decRel H.tree.Adj
    (Finset.univ.filter fun i : ZMod H.cycleLen ↦
      H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))).card ≤
    (H.internalFinset.filter fun w ↦ H.tree.Adj u w).card := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  let B := Finset.univ.filter fun i : ZMod H.cycleLen ↦
    H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))
  let N := H.internalFinset.filter fun w ↦ H.tree.Adj u w
  let g : ZMod H.cycleLen → V := fun i ↦
    if hi : i ∈ B then (H.rot.rot ⟨(u, H.cycle i), (Finset.mem_filter.mp hi).2.1⟩).snd else u
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro i hi_coe
    have hi : i ∈ B := Finset.mem_coe.mp hi_coe
    change g i ∈ N
    simp only [g, hi, ↓reduceDIte]
    set d : H.tree.Dart := ⟨(u, H.cycle i), (Finset.mem_filter.mp hi).2.1⟩
    have hadj' : H.tree.Adj u (H.rot.rot d).snd := by
      have h := (H.rot.rot d).adj
      rwa [H.rot.fst_rot d] at h
    refine Finset.mem_filter.mpr ⟨(H.mem_internalFinset_iff _).mpr ?_, hadj'⟩
    rw [H.isTreeInternal_iff_not_isTreeLeaf]
    intro hleaf
    obtain ⟨j, hj⟩ := (H.isTreeLeaf_iff_mem_range _).mp hleaf
    have hji : j = i + 1 := H.cycle_succ_of_rot_leaf d i j rfl hj.symm
    have hnot : ¬ H.tree.Adj u (H.cycle (i + 1)) := (Finset.mem_filter.mp hi).2.2
    rw [← hji, hj] at hnot
    exact hnot hadj'
  · intro i₁ hi₁_coe i₂ hi₂_coe heq
    have hi₁ : i₁ ∈ B := Finset.mem_coe.mp hi₁_coe
    have hi₂ : i₂ ∈ B := Finset.mem_coe.mp hi₂_coe
    simp only [g, hi₁, hi₂, ↓reduceDIte] at heq
    set d₁ : H.tree.Dart := ⟨(u, H.cycle i₁), (Finset.mem_filter.mp hi₁).2.1⟩
    set d₂ : H.tree.Dart := ⟨(u, H.cycle i₂), (Finset.mem_filter.mp hi₂).2.1⟩
    have hrot_eq : H.rot.rot d₁ = H.rot.rot d₂ := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · rw [H.rot.fst_rot d₁, H.rot.fst_rot d₂]
      · exact heq
    have hd_eq : d₁ = d₂ := H.rot.rot.injective hrot_eq
    have hsnd : H.cycle i₁ = H.cycle i₂ := congrArg (fun d : H.tree.Dart ↦ d.snd) hd_eq
    exact H.cycle_injective hsnd

/-- For any internal vertex `u`, the number of leaves adjacent to `u` whose cycle-successor is
not adjacent to `u` is also at most the number of leaves adjacent to `u`. -/
theorem HalinGraph.card_leaf_right_boundary_le_leaf_deg (H : HalinGraph V) (u : V) :
    have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
    let _ := Classical.decRel H.tree.Adj
    (Finset.univ.filter fun i : ZMod H.cycleLen ↦
      H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))).card ≤
    (Finset.univ.filter fun i : ZMod H.cycleLen ↦ H.tree.Adj u (H.cycle i)).card := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Finset.mem_filter.mp hi).2.1⟩

/-- Construct a `SimpleGraph.PlanarRotation T` on any finite nontrivial tree `T` from a
vertex-cyclic dart permutation `rot` whose face permutation `dartRev T * rot` is a single cycle
(automatically discharging `euler_eq_two` via `|V| + (|V| - 1) + 1 = 2(|V| - 1) + 2`). -/
def mkTreePlanarRotation [Finite V] {T : SimpleGraph V} (hT : T.IsTree) [Nontrivial V]
    (rot : Equiv.Perm T.Dart)
    (hfst : ∀ d : T.Dart, (rot d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : T.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (hface : ∀ d₁ d₂ : T.Dart, (dartRev T * rot).SameCycle d₁ d₂) :
    SimpleGraph.PlanarRotation T where
  rot := rot
  fst_rot := hfst
  sameCycle_of_fst_eq := hsame
  euler_eq_two := by
    classical
    have _ : Fintype V := Fintype.ofFinite V
    have hnoiso : ∀ v : V, ∃ w : V, T.Adj v w := by
      intro v
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected v u
      cases p with
      | nil => exact absurd rfl huv
      | cons hadj _ => exact ⟨_, hadj⟩
    have hrot_inv : ∀ d : T.Dart, (rot⁻¹ d).fst = d.fst := by
      intro d
      have h := hfst (rot⁻¹ d)
      rw [Equiv.Perm.inv_def, rot.apply_symm_apply] at h
      exact h.symm
    have hrot_zpow : ∀ (k : ℤ) (d : T.Dart), ((rot ^ k) d).fst = d.fst := by
      intro k
      induction k using Int.induction_on with
      | zero => intro d; rfl
      | succ k ih => intro d; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hfst]
      | pred k ih => intro d; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hrot_inv]
    have hsc : ∀ d₁ d₂ : T.Dart, rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
      ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hrot_zpow], hsame d₁ d₂⟩
    have horb_rot : TauCeti.orbitCount rot = Fintype.card V := by
      let e : Quotient (Equiv.Perm.SameCycle.setoid rot) ≃ V :=
        { toFun := Quotient.lift (fun d : T.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
          invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
          left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
          right_inv := fun _ ↦ rfl }
      rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card]
    have hdart_ne : Nonempty T.Dart := by
      obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
      obtain ⟨w, hw⟩ := hnoiso v
      exact ⟨⟨(v, w), hw⟩⟩
    have horb_face : TauCeti.orbitCount (dartRev T * rot) = 1 := by
      let d₀ : T.Dart := hdart_ne.some
      let e : Quotient (Equiv.Perm.SameCycle.setoid (dartRev T * rot)) ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟦d₀⟧
          left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound (hface d₀ d)
          right_inv := fun _ ↦ rfl }
      rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
    have hpm := (dartRev_isPerfectMatching T).two_mul_orbitCount
    have hedges : T.edgeFinset.card + 1 = Fintype.card V := by
      have ht := (SimpleGraph.isTree_iff_connected_and_card (G := T)).mp hT
      have hc : Nat.card T.edgeSet = T.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      omega
    have hdarts : Nat.card T.Dart = 2 * T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, T.dart_card_eq_twice_card_edges]
    rw [horb_rot, horb_face]
    omega

/-- The rotation permutation of `mkTreePlanarRotation` is the supplied `rot`. -/
theorem mkTreePlanarRotation_rot [Finite V] {T : SimpleGraph V} (hT : T.IsTree) [Nontrivial V]
    (rot : Equiv.Perm T.Dart)
    (hfst : ∀ d : T.Dart, (rot d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : T.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (hface : ∀ d₁ d₂ : T.Dart, (dartRev T * rot).SameCycle d₁ d₂) :
    (mkTreePlanarRotation hT rot hfst hsame hface).rot = rot := by rfl

/-- The face permutation of `mkTreePlanarRotation` is `dartRev T * rot`. -/
theorem mkTreePlanarRotation_facePerm [Finite V] {T : SimpleGraph V} (hT : T.IsTree) [Nontrivial V]
    (rot : Equiv.Perm T.Dart)
    (hfst : ∀ d : T.Dart, (rot d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : T.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (hface : ∀ d₁ d₂ : T.Dart, (dartRev T * rot).SameCycle d₁ d₂) :
    (mkTreePlanarRotation hT rot hfst hsame hface).facePerm = dartRev T * rot := by rfl

end PlanarRotationLemmas

/-! ### 3. Independent-Set and Vertex-Cover Lower Bounds (`2α(G) ≤ n - 1`, `obs:mvchalin`) -/

section VertexCoverLowerBounds

variable {V : Type*}

/-- On a cyclic group `ZMod l`, the number of left boundaries `{i | i ∉ K ∧ i + 1 ∈ K}` equals
the number of right boundaries `{i | i ∈ K ∧ i + 1 ∉ K}`. -/
private lemma card_left_boundary_eq_right_boundary {l : ℕ} [NeZero l] (K : Finset (ZMod l)) :
    (Finset.univ.filter fun i : ZMod l ↦ i ∉ K ∧ i + 1 ∈ K).card =
    (Finset.univ.filter fun i : ZMod l ↦ i ∈ K ∧ i + 1 ∉ K).card := by
  classical
  let Kpred : Finset (ZMod l) := K.image (fun i ↦ i - 1)
  have hKpred_mem : ∀ i : ZMod l, i ∈ Kpred ↔ i + 1 ∈ K := by
    intro i
    simp only [Kpred, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro h; exact ⟨i + 1, h, by ring⟩
  have hcard_eq : Kpred.card = K.card :=
    Finset.card_image_of_injective K (fun a b h ↦ by
      have := congrArg (· + 1) h; simpa using this)
  have hleft : Finset.univ.filter (fun i : ZMod l ↦ i ∉ K ∧ i + 1 ∈ K) = Kpred \ K := by
    ext i; simp [hKpred_mem, and_comm]
  have hright : Finset.univ.filter (fun i : ZMod l ↦ i ∈ K ∧ i + 1 ∉ K) = K \ Kpred := by
    ext i; simp [hKpred_mem]
  rw [hleft, hright, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, hcard_eq]

/-- In any finite tree `T`, the sum of internal degrees over an independent set `A ⊆ int(T)` is
at most `|int(T)| - 1`. -/
private lemma sum_internal_deg_le_of_indep [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj] (A : Finset V) (hA_sub : A ⊆ H.internalFinset)
    (hA_ind : H.tree.IsIndepSet (A : Set V)) :
    ∑ u ∈ A, (H.internalFinset.filter fun w ↦ H.tree.Adj u w).card ≤
      H.internalFinset.card - 1 := by
  classical
  let Ti := H.tree.induce (H.internalFinset : Set V)
  have hTi_acyc : Ti.IsAcyclic := H.isTree.isAcyclic.induce _
  have hTi_ne : Nonempty (H.internalFinset : Set V) := by
    obtain ⟨v, hv⟩ := H.exists_internal
    exact ⟨⟨v, (H.mem_internalFinset_iff v).mpr hv⟩⟩
  have hTi_edges : Ti.edgeSet.ncard + 1 ≤ Nat.card (H.internalFinset : Set V) :=
    hTi_acyc.ncard_edgeSet_add_one_le_card
  have hTi_card : Ti.edgeFinset.card + 1 ≤ H.internalFinset.card := by
    have h1 : Ti.edgeSet.ncard = Ti.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    have h2 : Nat.card (H.internalFinset : Set V) = H.internalFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe H.internalFinset
    omega
  let pairs : Finset (V × V) := A.biUnion fun u ↦
    (H.internalFinset.filter fun w ↦ H.tree.Adj u w).image (fun w ↦ (u, w))
  have hpairs_card : pairs.card =
      ∑ u ∈ A, (H.internalFinset.filter fun w ↦ H.tree.Adj u w).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
  rw [← hpairs_card]
  have hpairs_le : pairs.card ≤ Ti.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if hp : p.1 ∈ H.internalFinset ∧ p.2 ∈ H.internalFinset then
        s((⟨p.1, hp.1⟩ : (H.internalFinset : Set V)), (⟨p.2, hp.2⟩ : (H.internalFinset : Set V)))
      else s(Classical.arbitrary _, Classical.arbitrary _)) ?_ ?_
    · intro p hp_coe
      have hp : p ∈ pairs := Finset.mem_coe.mp hp_coe
      rcases Finset.mem_biUnion.mp hp with ⟨u, huA, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
      have hwI : w ∈ H.internalFinset := (Finset.mem_filter.mp hw).1
      have hadj : H.tree.Adj u w := (Finset.mem_filter.mp hw).2
      have huI : u ∈ H.internalFinset := hA_sub huA
      change (if hp : u ∈ H.internalFinset ∧ w ∈ H.internalFinset then _ else _) ∈ Ti.edgeFinset
      simp only [huI, hwI, and_self, ↓reduceDIte, SimpleGraph.mem_edgeFinset]
      exact hadj
    · intro p₁ hp₁_coe p₂ hp₂_coe heq
      have hp₁ : p₁ ∈ pairs := Finset.mem_coe.mp hp₁_coe
      have hp₂ : p₂ ∈ pairs := Finset.mem_coe.mp hp₂_coe
      rcases Finset.mem_biUnion.mp hp₁ with ⟨u₁, hu₁A, hmem₁⟩
      rcases Finset.mem_image.mp hmem₁ with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_biUnion.mp hp₂ with ⟨u₂, hu₂A, hmem₂⟩
      rcases Finset.mem_image.mp hmem₂ with ⟨w₂, hw₂, rfl⟩
      have hu₁I : u₁ ∈ H.internalFinset := hA_sub hu₁A
      have hw₁I : w₁ ∈ H.internalFinset := (Finset.mem_filter.mp hw₁).1
      have hu₂I : u₂ ∈ H.internalFinset := hA_sub hu₂A
      have hw₂I : w₂ ∈ H.internalFinset := (Finset.mem_filter.mp hw₂).1
      simp only [hu₁I, hw₁I, hu₂I, hw₂I, and_self, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have h1' : u₁ = w₂ := congrArg Subtype.val h1
        have hadj₂ : H.tree.Adj u₂ w₂ := (Finset.mem_filter.mp hw₂).2
        rw [← h1'] at hadj₂
        exact absurd hadj₂ (hA_ind hu₂A hu₁A hadj₂.ne)
  omega

/-- Every independent set `I` of a Halin graph on `n` vertices satisfies `2 * |I| ≤ n - 1`.
This yields both Observation `obs:mvchalin` (`⌈n/2⌉ ≤ mvc(G)`) and the strict even-`n`
improvement `⌊n/2⌋ + 1 ≤ mvc(G)` needed for Theorem `thm:improvedboundalgo1`. -/
theorem HalinGraph.two_mul_indep_le_card_sub_one [Fintype V] (H : HalinGraph V)
    {I : Finset V} (hI : H.graph.IsIndepSet (I : Set V)) :
    2 * I.card ≤ Fintype.card V - 1 := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  let A : Finset V := I ∩ H.internalFinset
  let B : Finset (ZMod H.cycleLen) := Finset.univ.filter fun i ↦ H.cycle i ∈ I
  have hI_card : I.card = A.card + B.card := by
    have hBI : (B.image H.cycle) = I ∩ H.leafFinset := by
      ext v
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, H.mem_leafFinset_iff, H.isTreeLeaf_iff_mem_range, Set.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hvI, i, rfl⟩; exact ⟨i, hvI, rfl⟩
    have hdisj : Disjoint A (I ∩ H.leafFinset) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (H.mem_internalFinset_iff v).mp (Finset.mem_inter.mp hv1).2
      have h2 := (H.mem_leafFinset_iff v).mp (Finset.mem_inter.mp hv2).2
      exact not_isTreeInternal_of_isTreeLeaf h2 h1
    have hunion : A ∪ (I ∩ H.leafFinset) = I := by
      ext v
      simp only [A, Finset.mem_union, Finset.mem_inter, H.mem_internalFinset_iff,
        H.mem_leafFinset_iff]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
        · exact Or.inr ⟨hv, hl⟩
        · exact Or.inl ⟨hv, hi⟩
    calc I.card = (A ∪ (I ∩ H.leafFinset)).card := by rw [hunion]
      _ = A.card + (I ∩ H.leafFinset).card := Finset.card_union_of_disjoint hdisj
      _ = A.card + (B.image H.cycle).card := by rw [hBI]
      _ = A.card + B.card := by rw [Finset.card_image_of_injective _ H.cycle_injective]
  let K : Finset (ZMod H.cycleLen) :=
    Finset.univ.filter fun i ↦ ∃ u ∈ A, H.tree.Adj u (H.cycle i)
  let B₁ : Finset (ZMod H.cycleLen) := B.filter fun i ↦ i + 1 ∉ K
  let B₂ : Finset (ZMod H.cycleLen) := B.filter fun i ↦ i + 1 ∈ K
  have hB_split : B.card = B₁.card + B₂.card := by
    have := Finset.card_filter_add_card_filter_not (s := B) (p := fun i ↦ i + 1 ∈ K)
    simpa [B₁, B₂, add_comm] using this.symm
  have hBK_disj : Disjoint B K := by
    rw [Finset.disjoint_left]
    intro i hiB hiK
    have hiI : H.cycle i ∈ I := (Finset.mem_filter.mp hiB).2
    obtain ⟨u, huA, hadj⟩ := (Finset.mem_filter.mp hiK).2
    have huI : u ∈ I := (Finset.mem_inter.mp huA).1
    exact hI huI hiI (H.tree.ne_of_adj hadj) (H.graph_adj_of_tree hadj)
  have hB1shift_K : Disjoint (B₁.image (· + 1)) K := by
    rw [Finset.disjoint_left]
    intro j hj1 hjK
    rcases Finset.mem_image.mp hj1 with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2 hjK
  have hB1shift_B : Disjoint (B₁.image (· + 1)) B := by
    rw [Finset.disjoint_left]
    intro j hj1 hjB
    rcases Finset.mem_image.mp hj1 with ⟨i, hi, rfl⟩
    have hiI : H.cycle i ∈ I := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hi1I : H.cycle (i + 1) ∈ I := (Finset.mem_filter.mp hjB).2
    exact hI hiI hi1I (H.graph.ne_of_adj (H.graph_adj_cycle_succ i)) (H.graph_adj_cycle_succ i)
  have hpack : K.card + B.card + B₁.card ≤ H.cycleLen := by
    have h1 : (K ∪ B ∪ B₁.image (· + 1)).card ≤ H.cycleLen := by
      calc (K ∪ B ∪ B₁.image (· + 1)).card ≤ (Finset.univ : Finset (ZMod H.cycleLen)).card :=
            Finset.card_le_univ _
        _ = H.cycleLen := by rw [Finset.card_univ, ZMod.card]
    have hdisj1 : Disjoint K B := hBK_disj.symm
    have hdisj2 : Disjoint (K ∪ B) (B₁.image (· + 1)) :=
      Finset.disjoint_union_left.mpr ⟨hB1shift_K.symm, hB1shift_B.symm⟩
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg (· - 1) h; simpa using this)] at h1
    exact h1
  let dL : V → ℕ := fun u ↦
    (Finset.univ.filter fun i : ZMod H.cycleLen ↦ H.tree.Adj u (H.cycle i)).card
  let dI : V → ℕ := fun u ↦ (H.internalFinset.filter fun w ↦ H.tree.Adj u w).card
  have hK_eq : K.card = ∑ u ∈ A, dL u := by
    have hK_biU : K = A.biUnion fun u ↦
        Finset.univ.filter fun i : ZMod H.cycleLen ↦ H.tree.Adj u (H.cycle i) := by
      ext i
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [hK_biU, Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      have h1 := H.eq_cycleNeighbor_of_tree_adj (Finset.mem_filter.mp hi₁).2.symm
      have h2 := H.eq_cycleNeighbor_of_tree_adj (Finset.mem_filter.mp hi₂).2.symm
      exact hne (h1.trans h2.symm)
  have hB2_le : B₂.card ≤ ∑ u ∈ A, min (dL u) (dI u) := by
    have hB2_sub : B₂ ⊆ Finset.univ.filter fun i : ZMod H.cycleLen ↦ i ∉ K ∧ i + 1 ∈ K := by
      intro i hi
      have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
      have hi1K : i + 1 ∈ K := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hBK_disj hiB, hi1K⟩
    have hrb_sub : (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i ∈ K ∧ i + 1 ∉ K) ⊆
        A.biUnion (fun u ↦ Finset.univ.filter fun i : ZMod H.cycleLen ↦
          H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))) := by
      intro i hi
      obtain ⟨u, huA, hadj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2.1).2
      have hnot : ¬ H.tree.Adj u (H.cycle (i + 1)) := fun h ↦
        (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huA, h⟩)
      exact Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj, hnot⟩⟩
    calc B₂.card
        ≤ (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i ∉ K ∧ i + 1 ∈ K).card :=
          Finset.card_le_card hB2_sub
      _ = (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i ∈ K ∧ i + 1 ∉ K).card :=
          card_left_boundary_eq_right_boundary K
      _ ≤ (A.biUnion fun u ↦ Finset.univ.filter fun i : ZMod H.cycleLen ↦
            H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))).card :=
          Finset.card_le_card hrb_sub
      _ ≤ ∑ u ∈ A, (Finset.univ.filter fun i : ZMod H.cycleLen ↦
            H.tree.Adj u (H.cycle i) ∧ ¬ H.tree.Adj u (H.cycle (i + 1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ A, min (dL u) (dI u) := by
          refine Finset.sum_le_sum fun u _ ↦ le_min ?_ ?_
          · exact H.card_leaf_right_boundary_le_leaf_deg u
          · exact H.card_leaf_right_boundary_le_internal_deg u
  have hA_ind_tree : H.tree.IsIndepSet (A : Set V) := by
    intro u hu v hv hne hadj
    exact hI (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne (H.graph_adj_of_tree hadj)
  have hdI_sum : ∑ u ∈ A, dI u ≤ H.internalFinset.card - 1 :=
    sum_internal_deg_le_of_indep H A Finset.inter_subset_right hA_ind_tree
  have hmax_ge : 2 * A.card ≤ ∑ u ∈ A, max (dL u) (dI u) := by
    calc 2 * A.card = ∑ _u ∈ A, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ A, max (dL u) (dI u) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huI : IsTreeInternal H.tree u :=
          (H.mem_internalFinset_iff u).mp (Finset.mem_inter.mp hu).2
        have hdeg3 : 3 ≤ H.tree.degree u := H.three_le_tree_degree_of_isTreeInternal huI
        have hdeg_split : H.tree.degree u = dL u + dI u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          let NL := H.leafFinset.filter fun w ↦ H.tree.Adj u w
          let NI := H.internalFinset.filter fun w ↦ H.tree.Adj u w
          have hdisj : Disjoint NL NI := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact not_isTreeInternal_of_isTreeLeaf
              ((H.mem_leafFinset_iff w).mp (Finset.mem_filter.mp hw1).1)
              ((H.mem_internalFinset_iff w).mp (Finset.mem_filter.mp hw2).1)
          have hunion : NL ∪ NI = H.tree.neighborFinset u := by
            ext w
            simp only [NL, NI, Finset.mem_union, Finset.mem_filter, H.mem_leafFinset_iff,
              H.mem_internalFinset_iff, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h
              rcases H.isTreeLeaf_or_isTreeInternal w with hl | hi
              · exact Or.inl ⟨hl, h⟩
              · exact Or.inr ⟨hi, h⟩
          have hNL_eq : NL.card = dL u := by
            have himg : NL = (Finset.univ.filter fun i : ZMod H.cycleLen ↦
                H.tree.Adj u (H.cycle i)).image H.cycle := by
              ext w
              simp only [NL, Finset.mem_filter, H.mem_leafFinset_iff, H.isTreeLeaf_iff_mem_range,
                Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨i, rfl⟩, hadj⟩; exact ⟨i, hadj, rfl⟩
              · rintro ⟨i, hadj, rfl⟩; exact ⟨⟨i, rfl⟩, hadj⟩
            rw [himg, Finset.card_image_of_injective _ H.cycle_injective]
          rw [← hunion, Finset.card_union_of_disjoint hdisj, hNL_eq]
        omega
  have hminmax : (∑ u ∈ A, min (dL u) (dI u)) + (∑ u ∈ A, max (dL u) (dI u)) =
      (∑ u ∈ A, dL u) + (∑ u ∈ A, dI u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ min_add_max (dL u) (dI u)
  have hcard_n := H.card_internalFinset_add_cycleLen
  have h1int := H.one_le_card_internalFinset
  omega

/-- Strengthened Halin vertex-cover lower bound: `⌊n/2⌋ + 1 ≤ mvc(G)` (`n + 1 ≤ 2 * mvc(G)`). -/
theorem HalinGraph.card_add_one_le_two_mul_mvc [Fintype V] (H : HalinGraph V) :
    Fintype.card V + 1 ≤ 2 * mvc H.graph := by
  classical
  obtain ⟨S, hSvc, hScard⟩ := exists_isVertexCover_card_eq_mvc H.graph
  let I : Finset V := Finset.univ \ S
  have hI_ind : H.graph.IsIndepSet (I : Set V) := by
    have hcoe : (I : Set V) = (S : Set V)ᶜ := by
      ext v; simp [I]
    rw [hcoe, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
    exact hSvc
  have h1 := H.two_mul_indep_le_card_sub_one hI_ind
  have hI_card : I.card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ S)
  have h4 := H.four_le_card
  omega

/-- **Observation `obs:mvchalin`** (`main.tex:597-599`): For every Halin graph `G` on `n` vertices,
`⌈n/2⌉ ≤ mvc(G)` (equivalently `(Fintype.card V + 1) / 2 ≤ mvc G`). -/
theorem HalinGraph.half_ceil_le_mvc [Fintype V] (H : HalinGraph V) :
    (Fintype.card V + 1) / 2 ≤ mvc H.graph := by
  have h := H.card_add_one_le_two_mul_mvc
  omega

/-- `2 ≤ mvc(G)` for every Halin graph `G`. -/
theorem HalinGraph.two_le_mvc [Finite V] (H : HalinGraph V) : 2 ≤ mvc H.graph := by
  have _ : Fintype V := Fintype.ofFinite V
  have h1 := H.card_add_one_le_two_mul_mvc
  have h2 := H.four_le_card
  omega

end VertexCoverLowerBounds

/-! ### 4. Fans and No-Three-Consecutive Minimum Vertex Cover -/

section FansAndNoThreeConsec

variable {V : Type*}

/-- Every Halin graph whose underlying tree has at least two internal vertices has at least two
distinct fan centers (Section 2, `main.tex:175-177`). -/
theorem HalinGraph.exists_two_fanCenters [Fintype V] (H : HalinGraph V)
    (h2 : 2 ≤ H.internalFinset.card) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ H.IsFanCenter v₁ ∧ H.IsFanCenter v₂ := by
  classical
  let Ti := H.tree.induce (H.internalFinset : Set V)
  have hTi_ne : Nonempty (H.internalFinset : Set V) := by
    obtain ⟨v, hv⟩ := H.exists_internal
    exact ⟨⟨v, (H.mem_internalFinset_iff v).mpr hv⟩⟩
  have hTi_conn : Ti.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p, hp⟩ := H.isTree.existsUnique_path x.1 y.1
    have hsupp : ∀ z ∈ p.support, z ∈ H.internalFinset := by
      intro z hz
      by_cases hzx : z = x.1
      · exact hzx ▸ x.2
      · by_cases hzy : z = y.1
        · exact hzy ▸ y.2
        · rw [H.mem_internalFinset_iff, isTreeInternal_iff]
          set htake := p.takeUntil z hz
          set hdrop := p.dropUntil z hz
          have htake_ne : ¬ htake.Nil := fun h ↦ hzx (SimpleGraph.Walk.Nil.eq h).symm
          have hdrop_ne : ¬ hdrop.Nil := fun h ↦ hzy (SimpleGraph.Walk.Nil.eq h)
          have hp_eq : htake.append hdrop = p := SimpleGraph.Walk.take_spec p hz
          have hpath : (htake.append hdrop).IsPath := hp_eq ▸ hp.1
          cases hd_eq : hdrop with
          | nil => exact absurd (hd_eq ▸ SimpleGraph.Walk.Nil.nil) hdrop_ne
          | @cons _ w₂ _ hadj₂ q₂ =>
            rw [hd_eq] at hpath
            cases hr : htake.reverse with
            | nil =>
              have hrevnil : htake.reverse.Nil := hr ▸ SimpleGraph.Walk.Nil.nil
              exact absurd (SimpleGraph.Walk.nil_reverse.mp hrevnil) htake_ne
            | @cons _ w₁ _ hadj₁ q₁ =>
              refine ⟨w₁, w₂, ?_, hadj₁, hadj₂⟩
              intro h12
              subst h12
              have hw1_in_take : w₁ ∈ htake.support := by
                have hrev_supp : htake.reverse.support = htake.support.reverse :=
                  SimpleGraph.Walk.support_reverse htake
                rw [hr] at hrev_supp
                have hmem_rev : w₁ ∈ htake.support.reverse := by
                  rw [← hrev_supp]
                  simp [SimpleGraph.Walk.support_cons]
                exact List.mem_reverse.mp hmem_rev
              have hmem_drop_tail : w₁ ∈ (SimpleGraph.Walk.cons hadj₂ q₂).support.tail := by
                simp [SimpleGraph.Walk.support_cons]
              have hnodup := hpath.support_nodup
              rw [SimpleGraph.Walk.support_append] at hnodup
              have hdisj := (List.nodup_append.mp hnodup).2.2
              exact hdisj w₁ hw1_in_take w₁ hmem_drop_tail rfl
    exact ⟨p.induce (H.internalFinset : Set V) hsupp⟩
  have hTi_tree : Ti.IsTree := ⟨hTi_conn, H.isTree.isAcyclic.induce _⟩
  have hTi_nontriv : Nontrivial (H.internalFinset : Set V) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have hc : Fintype.card (H.internalFinset : Set V) = H.internalFinset.card :=
      Fintype.card_coe H.internalFinset
    omega
  obtain ⟨x₁, x₂, hne, hdeg₁, hdeg₂⟩ := hTi_tree.exists_ne_and_degree_eq_one
  have hfan : ∀ x : (H.internalFinset : Set V), Ti.degree x = 1 → H.IsFanCenter x.1 := by
    intro x hdeg
    rw [H.isFanCenter_iff]
    refine ⟨(H.mem_internalFinset_iff x.1).mp x.2, fun u₁ u₂ hu₁ ha₁ hu₂ ha₂ ↦ ?_⟩
    let y₁ : (H.internalFinset : Set V) := ⟨u₁, (H.mem_internalFinset_iff u₁).mpr hu₁⟩
    let y₂ : (H.internalFinset : Set V) := ⟨u₂, (H.mem_internalFinset_iff u₂).mpr hu₂⟩
    have hy₁ : y₁ ∈ Ti.neighborFinset x := (SimpleGraph.mem_neighborFinset Ti x y₁).mpr ha₁
    have hy₂ : y₂ ∈ Ti.neighborFinset x := (SimpleGraph.mem_neighborFinset Ti x y₂).mpr ha₂
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hsub := Finset.card_le_one.mp (le_of_eq hdeg) y₁ hy₁ y₂ hy₂
    exact congrArg Subtype.val hsub
  exact ⟨x₁.1, x₂.1, fun h ↦ hne (Subtype.ext h), hfan x₁ hdeg₁, hfan x₂ hdeg₂⟩

/-- Every fan center `v` has at least two consecutive cycle neighbors `cᵢ, c_{i+1}` on `C`. -/
theorem HalinGraph.fanCenter_exists_two_consec_leaves [Finite V] (H : HalinGraph V)
    {v : V} (hv : H.IsFanCenter v) :
    ∃ i : ZMod H.cycleLen, H.tree.Adj v (H.cycle i) ∧ H.tree.Adj v (H.cycle (i + 1)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  have hdeg3 : 3 ≤ H.tree.degree v := H.three_le_tree_degree_of_isTreeInternal hv.isTreeInternal
  have hint_le1 : (H.internalFinset.filter fun w ↦ H.tree.Adj v w).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    exact hv.eq_of_adj_internal
      ((H.mem_internalFinset_iff w₁).mp (Finset.mem_filter.mp hw₁).1)
      (Finset.mem_filter.mp hw₁).2
      ((H.mem_internalFinset_iff w₂).mp (Finset.mem_filter.mp hw₂).1)
      (Finset.mem_filter.mp hw₂).2
  let Lv := Finset.univ.filter fun i : ZMod H.cycleLen ↦ H.tree.Adj v (H.cycle i)
  have hLv_ge2 : 2 ≤ Lv.card := by
    have hdeg_split : H.tree.degree v =
        Lv.card + (H.internalFinset.filter fun w ↦ H.tree.Adj v w).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let NL := H.leafFinset.filter fun w ↦ H.tree.Adj v w
      let NI := H.internalFinset.filter fun w ↦ H.tree.Adj v w
      have hdisj : Disjoint NL NI := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact not_isTreeInternal_of_isTreeLeaf
          ((H.mem_leafFinset_iff w).mp (Finset.mem_filter.mp hw1).1)
          ((H.mem_internalFinset_iff w).mp (Finset.mem_filter.mp hw2).1)
      have hunion : NL ∪ NI = H.tree.neighborFinset v := by
        ext w
        simp only [NL, NI, Finset.mem_union, Finset.mem_filter, H.mem_leafFinset_iff,
          H.mem_internalFinset_iff, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases H.isTreeLeaf_or_isTreeInternal w with hl | hi
          · exact Or.inl ⟨hl, h⟩
          · exact Or.inr ⟨hi, h⟩
      have hNL_eq : NL.card = Lv.card := by
        have himg : NL = Lv.image H.cycle := by
          ext w
          simp only [NL, Lv, Finset.mem_filter, H.mem_leafFinset_iff, H.isTreeLeaf_iff_mem_range,
            Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hadj⟩; exact ⟨i, hadj, rfl⟩
          · rintro ⟨i, hadj, rfl⟩; exact ⟨⟨i, rfl⟩, hadj⟩
        rw [himg, Finset.card_image_of_injective _ H.cycle_injective]
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hNL_eq]
    omega
  let RB := Finset.univ.filter fun i : ZMod H.cycleLen ↦
    H.tree.Adj v (H.cycle i) ∧ ¬ H.tree.Adj v (H.cycle (i + 1))
  have hRB_le1 : RB.card ≤ 1 := (H.card_leaf_right_boundary_le_internal_deg v).trans hint_le1
  have hlt : RB.card < Lv.card := by omega
  obtain ⟨i, hiLv, hiRB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hadj_i : H.tree.Adj v (H.cycle i) := (Finset.mem_filter.mp hiLv).2
  have hadj_i1 : H.tree.Adj v (H.cycle (i + 1)) := by
    by_contra hnot
    exact hiRB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj_i, hnot⟩)
  exact ⟨i, hadj_i, hadj_i1⟩

/-- Every fan center `v` has at least one cycle neighbor inside any vertex cover `S` of
`H.graph`. -/
theorem HalinGraph.fanCenter_exists_cycle_neighbor_in_vc [Finite V] (H : HalinGraph V)
    {v : V} (hv : H.IsFanCenter v) {S : Set V} (hS : H.graph.IsVertexCover S) :
    ∃ i : ZMod H.cycleLen, H.tree.Adj v (H.cycle i) ∧ H.cycle i ∈ S := by
  obtain ⟨i, h1, h2⟩ := H.fanCenter_exists_two_consec_leaves hv
  rcases hS (H.graph_adj_cycle_succ i) with hi | hi1
  · exact ⟨i, h1, hi⟩
  · exact ⟨i + 1, h2, hi1⟩

/-- **Observation (Section 5, `main.tex:868-873`)**: Every Halin graph `H` has a minimum vertex
cover `S` such that no three consecutive vertices of its outer cycle `C` lie in `S`. -/
theorem HalinGraph.exists_minVertexCover_no_three_consec [Finite V] (H : HalinGraph V) :
    ∃ S : Finset V,
      H.graph.IsVertexCover (S : Set V) ∧
      S.card = mvc H.graph ∧
      ∀ i : ZMod H.cycleLen,
        ¬ (H.cycle i ∈ S ∧ H.cycle (i + 1) ∈ S ∧ H.cycle (i + 2) ∈ S) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun k ↦
    ∃ S : Finset V, H.graph.IsVertexCover (S : Set V) ∧ S.card = mvc H.graph ∧
      (S ∩ H.leafFinset).card = k
  have hPne : ∃ k, P k := by
    obtain ⟨S, hvc, hcard⟩ := exists_isVertexCover_card_eq_mvc H.graph
    exact ⟨(S ∩ H.leafFinset).card, S, hvc, hcard, rfl⟩
  obtain ⟨S, hSvc, hScard, hSleaf⟩ := Nat.find_spec hPne
  refine ⟨S, hSvc, hScard, fun i ⟨h0, h1, h2⟩ ↦ ?_⟩
  let y := H.cycle (i + 1)
  let u := H.cycleNeighbor (i + 1)
  let S' : Finset V := insert u (S.erase y)
  have h11 : i + 1 + 1 = i + 2 := by ring
  have hmem_pred : H.cycle (i + 1 - 1) ∈ S' := by
    have hne : H.cycle (i + 1 - 1) ≠ y := by
      intro heq
      have h10 : (1 : ZMod H.cycleLen) = 0 := by
        have := congrArg (fun t ↦ t - i) (H.cycle_injective heq)
        simpa using this.symm
      exact H.one_ne_zero_zmod h10
    have hmem : H.cycle (i + 1 - 1) ∈ S := by simpa using h0
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hmem⟩)
  have hmem_succ : H.cycle (i + 1 + 1) ∈ S' := by
    have hne : H.cycle (i + 1 + 1) ≠ y := by
      intro heq
      have h10 : (1 : ZMod H.cycleLen) = 0 := by
        have := congrArg (fun t ↦ t - (i + 1)) (H.cycle_injective heq)
        simpa using this
      exact H.one_ne_zero_zmod h10
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, h11 ▸ h2⟩)
  have hS'_vc : H.graph.IsVertexCover (S' : Set V) := by
    intro a b hab
    by_cases ha : a = y
    · subst ha
      rcases (H.graph_adj_cycle_iff (i + 1) b).mp hab with rfl | rfl | rfl
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self u _))
      · exact Or.inr (Finset.mem_coe.mpr hmem_pred)
      · exact Or.inr (Finset.mem_coe.mpr hmem_succ)
    · by_cases hb : b = y
      · subst hb
        rcases (H.graph_adj_cycle_iff (i + 1) a).mp hab.symm with rfl | rfl | rfl
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self u _))
        · exact Or.inl (Finset.mem_coe.mpr hmem_pred)
        · exact Or.inl (Finset.mem_coe.mpr hmem_succ)
      · rcases hSvc hab with haS | hbS
        · exact Or.inl (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha, haS⟩)))
        · exact Or.inr (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb, hbS⟩)))
  have hS'_card_le : S'.card ≤ S.card := by
    calc S'.card ≤ (S.erase y).card + 1 := Finset.card_insert_le _ _
      _ = S.card := Finset.card_erase_add_one h1
  have hS'_card_eq : S'.card = mvc H.graph :=
    le_antisymm (hS'_card_le.trans_eq hScard) (mvc_le_card hS'_vc)
  have hu_not_leaf : u ∉ H.leafFinset := by
    rw [H.mem_leafFinset_iff]
    exact fun hl ↦ not_isTreeInternal_of_isTreeLeaf hl (H.isTreeInternal_cycleNeighbor (i + 1))
  have hy_leaf : y ∈ H.leafFinset := (H.mem_leafFinset_iff y).mpr (H.isTreeLeaf_cycle (i + 1))
  have hS'_leaf : S' ∩ H.leafFinset = (S ∩ H.leafFinset).erase y := by
    ext v
    simp only [S', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hvS⟩, hvL⟩
      · exact absurd hvL hu_not_leaf
      · exact ⟨hne, hvS, hvL⟩
    · rintro ⟨hne, hvS, hvL⟩
      exact ⟨Or.inr ⟨hne, hvS⟩, hvL⟩
  have hlt : (S' ∩ H.leafFinset).card < Nat.find hPne := by
    rw [hS'_leaf, ← hSleaf]
    exact Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨h1, hy_leaf⟩)
  exact Nat.find_min hPne hlt ⟨S', hS'_vc, hS'_card_eq, rfl⟩

end FansAndNoThreeConsec

end Papers.arxiv_2607_23155
