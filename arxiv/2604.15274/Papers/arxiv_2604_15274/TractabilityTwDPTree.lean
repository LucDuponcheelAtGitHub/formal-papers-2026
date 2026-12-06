module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwDPBag
public import Papers.arxiv_2604_15274.TractabilityTwDPJoin

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD

/-!
# Treewidth DP Tree Traversal and Exactness (`arXiv:2604.15274`)

This module implements rooted BFS ordering, postorder traversal, child-list extraction, and the
bottom-up bitvector dynamic programming algorithm `twDPAlg` on a mixed-graph tree decomposition,
proving its exact decision equivalence (`twDPAlg_eq_true_iff`) via the Bridge Lemma for
**Theorem 15** (`paper.tex:753–766`).

## Main definitions

* `Papers.«arxiv-2604.15274».treeAdjBool`, `bfsRound`, `treeBfsOrder`, `treePostOrder`,
  `treeChildrenOf`: polynomial-time rooted BFS ordering and child-list extraction.
* `Papers.«arxiv-2604.15274».dpStep`, `twDPRun`, `twDPAlg`: bottom-up bitvector DP for mixed
  `k`-coloring on a tree decomposition.

## Main results

* `Papers.«arxiv-2604.15274».twDPAlg_eq_true_iff`: exact decision equivalence on every valid
  width-`w` tree decomposition.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Rooted Tree BFS, Postorder Traversal, and Bridge Lemma -/

/-- Decidable adjacency on tree-decomposition node indices `0, ..., bags.length - 1`. -/
@[expose]
def treeAdjBool (x : MixedTreeDecompInstance) (i j : ℕ) : Bool :=
  decide (i ≠ j) && (decide ((i, j) ∈ x.treeEdges) || decide ((j, i) ∈ x.treeEdges))

theorem treeAdjBool_eq_true_iff (x : MixedTreeDecompInstance)
    (i j : Fin x.bags.length) :
    treeAdjBool x i.1 j.1 = true ↔ x.treeGraph.Adj i j := by
  rw [MixedTreeDecompInstance.treeGraph_adj_iff]
  simp [treeAdjBool, Fin.ext_iff]

/-- Single BFS frontier expansion step on `0, ..., x.bags.length - 1`. -/
@[expose]
def bfsRound (x : MixedTreeDecompInstance) (vis : List ℕ) : List ℕ :=
  vis ++ (List.range x.bags.length).filter
    fun j ↦ !decide (j ∈ vis) && vis.any (fun u ↦ treeAdjBool x u j)

/-- BFS order from root `0` over `0, ..., x.bags.length - 1`. -/
@[expose]
def treeBfsOrder (x : MixedTreeDecompInstance) : List ℕ :=
  if x.bags.isEmpty then []
  else (List.range x.bags.length).foldl (fun vis _ ↦ bfsRound x vis) [0]

/-- Postorder traversal (reverse BFS order) processing children strictly before parents. -/
@[expose]
def treePostOrder (x : MixedTreeDecompInstance) : List ℕ :=
  (treeBfsOrder x).reverse

/-- Children of tree node `t` in the BFS-rooted decomposition tree. -/
@[expose]
def treeChildrenOf (x : MixedTreeDecompInstance) (t : ℕ) : List ℕ :=
  let ord := treeBfsOrder x
  (List.range x.bags.length).filter
    fun c ↦ treeAdjBool x t c && decide (ord.idxOf t < ord.idxOf c)

/-- List of tree-decomposition bag indices visited after `r` BFS rounds from bag `0`. -/
@[expose]
def bfsAt (x : MixedTreeDecompInstance) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun vis _ ↦ bfsRound x vis) [0]

theorem bfsAt_nodup_lt {x : MixedTreeDecompInstance} (hm : 0 < x.bags.length) (r : ℕ) :
    (bfsAt x r).Nodup ∧ ∀ u ∈ bfsAt x r, u < x.bags.length := by
  induction r with
  | zero => exact ⟨List.nodup_singleton 0, fun u hu ↦ by simp [bfsAt] at hu; omega⟩
  | succ r ih =>
    obtain ⟨hnd, hlt⟩ := ih
    have heq : bfsAt x (r + 1) = bfsRound x (bfsAt x r) := by
      simp [bfsAt, List.range_succ, List.foldl_append]
    rw [heq]
    unfold bfsRound
    constructor
    · rw [List.nodup_append]
      refine ⟨hnd, (List.nodup_range).filter _, fun a ha b hb hab ↦ ?_⟩
      subst hab
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hb
      exact hb.2.1 ha
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hlt u h1
      · exact List.mem_range.mp (List.mem_filter.mp h2).1

private theorem bfsAt_prefix (x : MixedTreeDecompInstance) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bfsAt x r₁ <+: bfsAt x r₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    have heq : bfsAt x (m + 1) = bfsRound x (bfsAt x m) := by
      simp [bfsAt, List.range_succ, List.foldl_append]
    rw [heq]
    exact ih.trans (List.prefix_append _ _)

private theorem treeBfsOrder_nodup_lt (x : MixedTreeDecompInstance) :
    (treeBfsOrder x).Nodup ∧ ∀ u ∈ treeBfsOrder x, u < x.bags.length := by
  unfold treeBfsOrder
  by_cases he : x.bags.isEmpty = true
  · simp only [he, ↓reduceIte]; exact ⟨List.nodup_nil, fun _ h ↦ nomatch h⟩
  · have hm : 0 < x.bags.length := by cases h : x.bags <;> simp_all
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact bfsAt_nodup_lt hm x.bags.length

theorem treePostOrder_nodup_lt (x : MixedTreeDecompInstance) :
    (treePostOrder x).Nodup ∧ ∀ u ∈ treePostOrder x, u < x.bags.length := by
  obtain ⟨h1, h2⟩ := treeBfsOrder_nodup_lt x
  exact ⟨List.nodup_reverse.mpr h1, fun u hu ↦ h2 u (List.mem_reverse.mp hu)⟩

theorem treeChildrenOf_lt (x : MixedTreeDecompInstance) (t c : ℕ)
    (hc : c ∈ treeChildrenOf x t) : c < x.bags.length :=
  List.mem_range.mp (List.mem_filter.mp hc).1

private noncomputable def rootPath {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (u : Fin x.bags.length) :
    x.treeGraph.Walk ⟨0, hm⟩ u :=
  (hTree.existsUnique_path ⟨0, hm⟩ u).choose

private theorem rootPath_isPath {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (u : Fin x.bags.length) :
    (rootPath hTree hm u).IsPath :=
  (hTree.existsUnique_path ⟨0, hm⟩ u).choose_spec.1

private theorem rootPath_unique {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {u : Fin x.bags.length}
    {p : x.treeGraph.Walk ⟨0, hm⟩ u} (hp : p.IsPath) :
    p = rootPath hTree hm u :=
  (hTree.existsUnique_path ⟨0, hm⟩ u).choose_spec.2 p hp

private noncomputable def rootDepth {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (u : Fin x.bags.length) : ℕ :=
  (rootPath hTree hm u).length

private theorem rootPath_zero {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) :
    rootPath hTree hm ⟨0, hm⟩ = SimpleGraph.Walk.nil :=
  (rootPath_unique hTree hm SimpleGraph.Walk.IsPath.nil).symm

private theorem rootDepth_zero {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) :
    rootDepth hTree hm ⟨0, hm⟩ = 0 := by
  simp [rootDepth, rootPath_zero]

private theorem rootDepth_le_walk {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {u : Fin x.bags.length}
    (w : x.treeGraph.Walk ⟨0, hm⟩ u) : rootDepth hTree hm u ≤ w.length := by
  have heq : w.toPath.1 = rootPath hTree hm u := rootPath_unique hTree hm w.toPath.2
  rw [rootDepth, ← heq]
  exact SimpleGraph.Walk.length_bypass_le_length w

private theorem rootDepth_lt_bags {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (u : Fin x.bags.length) :
    rootDepth hTree hm u < x.bags.length := by
  have hnd := (rootPath_isPath hTree hm u).support_nodup
  have hcard := hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
  unfold rootDepth; omega

private theorem mem_bfsAt_iff {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (r : ℕ) (u : Fin x.bags.length) :
    u.1 ∈ bfsAt x r ↔ rootDepth hTree hm u ≤ r := by
  induction r generalizing u with
  | zero =>
    simp only [bfsAt, List.range_zero, List.foldl_nil, List.mem_singleton, Nat.le_zero]
    constructor
    · intro hu
      have : u = ⟨0, hm⟩ := Fin.ext hu
      rw [this, rootDepth_zero]
    · intro hd
      cases h : rootPath hTree hm u with
      | nil => rfl
      | cons _ _ => simp [rootDepth, h] at hd
  | succ r ih =>
    have heq : bfsAt x (r + 1) = bfsRound x (bfsAt x r) := by
      simp [bfsAt, List.range_succ, List.foldl_append]
    rw [heq]
    unfold bfsRound
    simp only [List.mem_append, List.mem_filter, List.mem_range, u.2, true_and,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
    constructor
    · rintro (hprev | ⟨_, v, hv, hadj⟩)
      · exact ((ih u).mp hprev).trans (Nat.le_succ _)
      · have hv_lt : v < x.bags.length := (bfsAt_nodup_lt hm r).2 v hv
        have hdv : rootDepth hTree hm ⟨v, hv_lt⟩ ≤ r := (ih ⟨v, hv_lt⟩).mp hv
        have hadj' : x.treeGraph.Adj ⟨v, hv_lt⟩ u :=
          (treeAdjBool_eq_true_iff x ⟨v, hv_lt⟩ u).mp hadj
        let hw := (rootPath hTree hm ⟨v, hv_lt⟩).concat hadj'
        have hle := rootDepth_le_walk hTree hm hw
        rw [SimpleGraph.Walk.length_concat] at hle
        exact hle.trans (Nat.succ_le_succ hdv)
    · intro hd
      by_cases hle : rootDepth hTree hm u ≤ r
      · exact Or.inl ((ih u).mpr hle)
      · right
        have hnot : u.1 ∉ bfsAt x r := fun hmem ↦ hle ((ih u).mp hmem)
        refine ⟨hnot, ?_⟩
        have hpos : 0 < (rootPath hTree hm u).length := by unfold rootDepth at hle; omega
        have hrev_pos : 0 < (rootPath hTree hm u).reverse.length := by
          rw [SimpleGraph.Walk.length_reverse]; exact hpos
        cases hrev : (rootPath hTree hm u).reverse with
        | nil => simp [hrev] at hrev_pos
        | @cons _ v _ hadj rest =>
          have hlen_rest : rest.length = r := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            unfold rootDepth at hd hle; omega
          have hdv : rootDepth hTree hm v ≤ r := by
            have := rootDepth_le_walk hTree hm rest.reverse
            rwa [SimpleGraph.Walk.length_reverse, hlen_rest] at this
          exact ⟨v.1, (ih v).mpr hdv, (treeAdjBool_eq_true_iff x v u).mpr hadj.symm⟩

private theorem treeBfsOrder_complete {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) :
    (treeBfsOrder x).Nodup ∧ (∀ u, u ∈ treeBfsOrder x ↔ u < x.bags.length) ∧
      (treeBfsOrder x).length = x.bags.length := by
  have hne : x.bags.isEmpty = false := by
    cases h : x.bags with | nil => simp [h] at hm | cons _ _ => rfl
  have hord : treeBfsOrder x = bfsAt x x.bags.length := by
    unfold treeBfsOrder; simp [hne, bfsAt]
  obtain ⟨hnd, hlt⟩ := bfsAt_nodup_lt hm x.bags.length
  have hmem : ∀ u, u ∈ treeBfsOrder x ↔ u < x.bags.length := fun u ↦ by
    rw [hord]
    exact ⟨hlt u, fun hu ↦ (mem_bfsAt_iff hTree hm x.bags.length ⟨u, hu⟩).mpr
      (rootDepth_lt_bags hTree hm ⟨u, hu⟩).le⟩
  have hlen : (treeBfsOrder x).length = x.bags.length := by
    have hfs : (treeBfsOrder x).toFinset = Finset.range x.bags.length := by
      ext u; simp [hmem]
    rw [← List.toFinset_card_of_nodup (hord ▸ hnd), hfs, Finset.card_range]
  exact ⟨hord ▸ hnd, hmem, hlen⟩

private theorem bfsIdx_lt_of_depth_lt {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {u v : Fin x.bags.length}
    (hlt : rootDepth hTree hm u < rootDepth hTree hm v) :
    (treeBfsOrder x).idxOf u.1 < (treeBfsOrder x).idxOf v.1 := by
  have hne : x.bags.isEmpty = false := by
    cases h : x.bags with | nil => simp [h] at hm | cons _ _ => rfl
  have hord : treeBfsOrder x = bfsAt x x.bags.length := by
    unfold treeBfsOrder; simp [hne, bfsAt]
  set d := rootDepth hTree hm u
  have hd_le : d ≤ x.bags.length := (rootDepth_lt_bags hTree hm u).le
  have hpref : bfsAt x d <+: treeBfsOrder x := by rw [hord]; exact bfsAt_prefix x hd_le
  have hu_in : u.1 ∈ bfsAt x d := (mem_bfsAt_iff hTree hm d u).mpr le_rfl
  have hv_not : v.1 ∉ bfsAt x d := fun hmem ↦ by
    have := (mem_bfsAt_iff hTree hm d v).mp hmem; omega
  have hu_idx : (treeBfsOrder x).idxOf u.1 < (bfsAt x d).length := by
    rw [← hpref.idxOf_eq_of_mem hu_in]
    exact List.idxOf_lt_length_iff.mpr hu_in
  have hv_idx : (bfsAt x d).length ≤ (treeBfsOrder x).idxOf v.1 := by
    obtain ⟨tail, htail⟩ := hpref
    rw [← htail, List.idxOf_append_of_notMem hv_not]
    exact Nat.le_add_right _ _
  omega

private theorem rootPath_adj_cases {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {u v : Fin x.bags.length}
    (hadj : x.treeGraph.Adj u v) :
    (rootDepth hTree hm v = rootDepth hTree hm u + 1 ∧
      rootPath hTree hm v = (rootPath hTree hm u).concat hadj) ∨
    (rootDepth hTree hm u = rootDepth hTree hm v + 1 ∧
      rootPath hTree hm u = (rootPath hTree hm v).concat hadj.symm) := by
  by_cases hv : v ∈ (rootPath hTree hm u).support
  · right
    have hpv_isPath : ((rootPath hTree hm u).takeUntil v hv).IsPath :=
      (rootPath_isPath hTree hm u).takeUntil hv
    have hpv_eq : (rootPath hTree hm u).takeUntil v hv = rootPath hTree hm v :=
      rootPath_unique hTree hm hpv_isPath
    have hu_not_pv : u ∉ (rootPath hTree hm v).support := by
      intro hu_in
      rw [← hpv_eq] at hu_in
      have hsplit := SimpleGraph.Walk.take_spec (rootPath hTree hm u) hv
      have hnd := (rootPath_isPath hTree hm u).support_nodup
      have hdrop_len : 0 < ((rootPath hTree hm u).dropUntil v hv).length := by
        cases h : (rootPath hTree hm u).dropUntil v hv with
        | nil => exact (hadj.ne rfl).elim
        | cons _ _ => simp
      have hsup : (rootPath hTree hm u).support =
          ((rootPath hTree hm u).takeUntil v hv).support ++
            ((rootPath hTree hm u).dropUntil v hv).support.tail := by
        conv_lhs => rw [← hsplit]
        rw [SimpleGraph.Walk.support_append]
      rw [hsup, List.nodup_append] at hnd
      have hu_in_tail : u ∈ ((rootPath hTree hm u).dropUntil v hv).support.tail := by
        cases h : (rootPath hTree hm u).dropUntil v hv with
        | nil => simp [h] at hdrop_len
        | cons _ rest => simp [SimpleGraph.Walk.end_mem_support]
      exact hnd.2.2 u hu_in u hu_in_tail rfl
    have hconcat_path : ((rootPath hTree hm v).concat hadj.symm).IsPath :=
      (rootPath_isPath hTree hm v).concat hu_not_pv hadj.symm
    have hpu_eq := (rootPath_unique hTree hm hconcat_path).symm
    refine ⟨?_, hpu_eq⟩
    unfold rootDepth; rw [hpu_eq, SimpleGraph.Walk.length_concat]
  · left
    have hconcat_path : ((rootPath hTree hm u).concat hadj).IsPath :=
      (rootPath_isPath hTree hm u).concat hv hadj
    have hpv_eq := (rootPath_unique hTree hm hconcat_path).symm
    refine ⟨?_, hpv_eq⟩
    unfold rootDepth; rw [hpv_eq, SimpleGraph.Walk.length_concat]

private theorem mem_treeChildrenOf_iff {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (t c : Fin x.bags.length) :
    c.1 ∈ treeChildrenOf x t.1 ↔
      ∃ hadj : x.treeGraph.Adj t c, rootPath hTree hm c = (rootPath hTree hm t).concat hadj := by
  unfold treeChildrenOf
  simp only [List.mem_filter, List.mem_range, c.2, true_and, Bool.and_eq_true, decide_eq_true_eq,
    treeAdjBool_eq_true_iff x t c]
  constructor
  · rintro ⟨hadj, hidx⟩
    rcases rootPath_adj_cases hTree hm hadj with ⟨_, hpc⟩ | ⟨hd, _⟩
    · exact ⟨hadj, hpc⟩
    · have := bfsIdx_lt_of_depth_lt hTree hm (u := c) (v := t) (by omega)
      omega
  · rintro ⟨hadj, hpc⟩
    refine ⟨hadj, bfsIdx_lt_of_depth_lt hTree hm ?_⟩
    unfold rootDepth; rw [hpc, SimpleGraph.Walk.length_concat]; omega

private theorem child_before_parent_postOrder {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {t c : Fin x.bags.length}
    (hc : c.1 ∈ treeChildrenOf x t.1) :
    (treePostOrder x).idxOf c.1 < (treePostOrder x).idxOf t.1 := by
  obtain ⟨hnd, hmem, hlen⟩ := treeBfsOrder_complete hTree hm
  have hidx_bfs : (treeBfsOrder x).idxOf t.1 < (treeBfsOrder x).idxOf c.1 := by
    unfold treeChildrenOf at hc
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2.2
  have hrev_idx : ∀ u : Fin x.bags.length,
      (treePostOrder x).idxOf u.1 = x.bags.length - 1 - (treeBfsOrder x).idxOf u.1 := fun u ↦ by
    have hu_in : u.1 ∈ treeBfsOrder x := (hmem u.1).mpr u.2
    have hi_lt : (treeBfsOrder x).idxOf u.1 < (treeBfsOrder x).length :=
      List.idxOf_lt_length_iff.mpr hu_in
    have hget : (treePostOrder x)[x.bags.length - 1 - (treeBfsOrder x).idxOf u.1]'(by
        unfold treePostOrder; rw [List.length_reverse, hlen]; omega) = u.1 := by
      unfold treePostOrder
      rw [List.getElem_reverse]
      have heq : (treeBfsOrder x).length - 1 - (x.bags.length - 1 - (treeBfsOrder x).idxOf u.1) =
          (treeBfsOrder x).idxOf u.1 := by omega
      simp only [heq, List.getElem_idxOf hi_lt]
    have hnd_rev : (treePostOrder x).Nodup := List.nodup_reverse.mpr hnd
    have hpos_lt : x.bags.length - 1 - (treeBfsOrder x).idxOf u.1 < (treePostOrder x).length := by
      unfold treePostOrder; rw [List.length_reverse, hlen]; omega
    have hidx_rev_lt : (treePostOrder x).idxOf u.1 < (treePostOrder x).length :=
      List.idxOf_lt_length_iff.mpr (by unfold treePostOrder; rw [List.mem_reverse]; exact hu_in)
    exact (List.Nodup.getElem_inj_iff hnd_rev).mp
      ((List.getElem_idxOf hidx_rev_lt).trans hget.symm)
  have hc_lt : (treeBfsOrder x).idxOf c.1 < x.bags.length := by
    have h1 := List.idxOf_lt_length_iff.mpr ((hmem c.1).mpr c.2)
    omega
  rw [hrev_idx c, hrev_idx t]; omega

/-- Subtree membership: `u` lies in the rooted subtree of `t` iff `t` lies on the unique path
from root `0` to `u`. -/
private def inSubtree {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length)
    (t u : Fin x.bags.length) : Prop :=
  t ∈ (rootPath hTree hm u).support

private theorem inSubtree_self {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (t : Fin x.bags.length) :
    inSubtree hTree hm t t :=
  SimpleGraph.Walk.end_mem_support _

private theorem inSubtree_root {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (u : Fin x.bags.length) :
    inSubtree hTree hm ⟨0, hm⟩ u :=
  SimpleGraph.Walk.start_mem_support _

private theorem inSubtree_trans {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {a b c : Fin x.bags.length}
    (hab : inSubtree hTree hm a b) (hbc : inSubtree hTree hm b c) :
    inSubtree hTree hm a c := by
  have hp : (rootPath hTree hm c).takeUntil b hbc = rootPath hTree hm b :=
    rootPath_unique hTree hm ((rootPath_isPath hTree hm c).takeUntil hbc)
  rw [inSubtree, ← hp] at hab
  exact SimpleGraph.Walk.support_takeUntil_subset_support (rootPath hTree hm c) hbc hab

private theorem inSubtree_iff_eq_or_child {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (t u : Fin x.bags.length) :
    inSubtree hTree hm t u ↔
      u = t ∨ ∃ c : Fin x.bags.length, c.1 ∈ treeChildrenOf x t.1 ∧ inSubtree hTree hm c u := by
  constructor
  · intro htu
    by_cases heq : u = t
    · exact Or.inl heq
    · right
      have hsplit := SimpleGraph.Walk.take_spec (rootPath hTree hm u) htu
      cases hdrop : (rootPath hTree hm u).dropUntil t htu with
      | nil => exact (heq rfl).elim
      | @cons _ c _ hadj rest =>
        have ht_eq : (rootPath hTree hm u).takeUntil t htu = rootPath hTree hm t :=
          rootPath_unique hTree hm ((rootPath_isPath hTree hm u).takeUntil htu)
        have hpu_eq : rootPath hTree hm u =
            ((rootPath hTree hm t).concat hadj).append rest := by
          rw [SimpleGraph.Walk.concat_eq_append, ← SimpleGraph.Walk.append_assoc]
          conv_lhs => rw [← hsplit, ht_eq, hdrop]
          rfl
        have hnd := (rootPath_isPath hTree hm u).support_nodup
        have hpc_path : ((rootPath hTree hm t).concat hadj).IsPath := by
          have hsub : ((rootPath hTree hm t).concat hadj).support <+:
              (rootPath hTree hm u).support := by
            rw [hpu_eq, SimpleGraph.Walk.support_append]
            exact List.prefix_append _ _
          exact SimpleGraph.Walk.IsPath.mk' (hnd.sublist hsub.sublist)
        have hpc_eq : rootPath hTree hm c = (rootPath hTree hm t).concat hadj :=
          (rootPath_unique hTree hm hpc_path).symm
        refine ⟨c, (mem_treeChildrenOf_iff hTree hm t c).mpr ⟨hadj, hpc_eq⟩, ?_⟩
        unfold inSubtree
        rw [hpu_eq, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  · rintro (rfl | ⟨c, hc, hcu⟩)
    · exact inSubtree_self hTree hm u
    · obtain ⟨hadj, hpc⟩ := (mem_treeChildrenOf_iff hTree hm t c).mp hc
      have htc : inSubtree hTree hm t c := by
        unfold inSubtree; rw [hpc, SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      exact inSubtree_trans hTree hm htc hcu

private theorem inSubtree_children_disjoint {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {t c₁ c₂ u : Fin x.bags.length}
    (hc₁ : c₁.1 ∈ treeChildrenOf x t.1) (hc₂ : c₂.1 ∈ treeChildrenOf x t.1)
    (hu₁ : inSubtree hTree hm c₁ u) (hu₂ : inSubtree hTree hm c₂ u) : c₁ = c₂ := by
  obtain ⟨h1, hp1⟩ := (mem_treeChildrenOf_iff hTree hm t c₁).mp hc₁
  obtain ⟨h2, hp2⟩ := (mem_treeChildrenOf_iff hTree hm t c₂).mp hc₂
  have ht1 : (rootPath hTree hm u).takeUntil c₁ hu₁ = rootPath hTree hm c₁ :=
    rootPath_unique hTree hm ((rootPath_isPath hTree hm u).takeUntil hu₁)
  have ht2 : (rootPath hTree hm u).takeUntil c₂ hu₂ = rootPath hTree hm c₂ :=
    rootPath_unique hTree hm ((rootPath_isPath hTree hm u).takeUntil hu₂)
  have hg : ∀ {c : Fin x.bags.length} (hcu : inSubtree hTree hm c u)
      (hadj : x.treeGraph.Adj t c),
      rootPath hTree hm c = (rootPath hTree hm t).concat hadj →
      (rootPath hTree hm u).takeUntil c hcu = rootPath hTree hm c →
      (rootPath hTree hm u).getVert (rootDepth hTree hm t + 1) = c := by
    intro c hcu hadj hpc htc
    have hsplit := SimpleGraph.Walk.take_spec (rootPath hTree hm u) hcu
    have hlen : ((rootPath hTree hm u).takeUntil c hcu).length = rootDepth hTree hm t + 1 := by
      rw [htc, hpc, SimpleGraph.Walk.length_concat]; rfl
    conv_lhs => rw [← hsplit]
    rw [SimpleGraph.Walk.getVert_append]
    simp [hlen]
  rw [← hg hu₁ h1 hp1 ht1, hg hu₂ h2 hp2 ht2]

private theorem not_inSubtree_parent {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {t c : Fin x.bags.length}
    (hc : c.1 ∈ treeChildrenOf x t.1) : ¬ inSubtree hTree hm c t := by
  intro hct
  obtain ⟨hadj, hpc⟩ := (mem_treeChildrenOf_iff hTree hm t c).mp hc
  have hle : rootDepth hTree hm c ≤ rootDepth hTree hm t := by
    have hp : (rootPath hTree hm t).takeUntil c hct = rootPath hTree hm c :=
      rootPath_unique hTree hm ((rootPath_isPath hTree hm t).takeUntil hct)
    unfold rootDepth
    rw [← hp]
    exact SimpleGraph.Walk.length_takeUntil_le_length _ _
  have hgt : rootDepth hTree hm c = rootDepth hTree hm t + 1 := by
    unfold rootDepth; rw [hpc, SimpleGraph.Walk.length_concat]
  omega

/-- **Bridge Lemma**: every tree edge leaving `Subtree(c)` (`c` a child of `t`) is the unique edge
`(c, t)`. -/
private theorem bridge_edge_of_child {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {t c a b : Fin x.bags.length}
    (hc : c.1 ∈ treeChildrenOf x t.1) (hadj : x.treeGraph.Adj a b)
    (ha : inSubtree hTree hm c a) (hb : ¬ inSubtree hTree hm c b) :
    a = c ∧ b = t := by
  obtain ⟨htc, hpc⟩ := (mem_treeChildrenOf_iff hTree hm t c).mp hc
  rcases rootPath_adj_cases hTree hm hadj with ⟨_, hpb⟩ | ⟨_, hpa⟩
  · exfalso; apply hb; unfold inSubtree
    rw [hpb, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ ha
  · unfold inSubtree at ha hb
    rw [hpa, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at ha
    have hac : c = a := ha.resolve_left hb
    subst hac
    have hget_concat : ∀ {u v : Fin x.bags.length} (w : x.treeGraph.Walk ⟨0, hm⟩ u)
        (h : x.treeGraph.Adj u v), (w.concat h).getVert w.length = u := fun w h ↦ by
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
      simp
    have hpenult : ∀ {v₁ v₂ : Fin x.bags.length} (h₁ : x.treeGraph.Adj v₁ c)
        (h₂ : x.treeGraph.Adj v₂ c),
        (rootPath hTree hm v₁).concat h₁ = (rootPath hTree hm v₂).concat h₂ → v₁ = v₂ := by
      intro v₁ v₂ h₁ h₂ heq
      have hlen : (rootPath hTree hm v₁).length = (rootPath hTree hm v₂).length := by
        have := congrArg SimpleGraph.Walk.length heq
        simp only [SimpleGraph.Walk.length_concat] at this; omega
      have hg := congrArg (fun w ↦ w.getVert (rootPath hTree hm v₁).length) heq
      rw [hget_concat, hlen, hget_concat] at hg
      exact hg
    exact ⟨rfl, hpenult hadj.symm htc (hpa.symm.trans hpc)⟩

/-- Any walk in `x.treeGraph` from inside `Subtree(c)` to outside `Subtree(c)` visits both `c` and
its parent `t`. -/
private theorem walk_visits_child_and_parent {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) {t c a b : Fin x.bags.length}
    (hc : c.1 ∈ treeChildrenOf x t.1) (q : x.treeGraph.Walk a b)
    (ha : inSubtree hTree hm c a) (hb : ¬ inSubtree hTree hm c b) :
    c ∈ q.support ∧ t ∈ q.support := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons u v w hadj rest ih =>
    by_cases hv : inSubtree hTree hm c v
    · obtain ⟨h1, h2⟩ := ih hv hb
      exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩
    · obtain ⟨rfl, rfl⟩ := bridge_edge_of_child hTree hm hc hadj ha hv
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)⟩

/-! ### 2. Bottom-Up Treewidth DP Algorithm and Exactness -/

/-- Updates entry `t` of `tables` to `merged` (if `t < x.bags.length`). -/
@[expose]
def dpStep (x : MixedTreeDecompInstance) (k : ℕ) (tables : List (List Bool)) (t : ℕ) :
    List (List Bool) :=
  let Bt := x.canonBag t
  let base := validBagTable x.graph k Bt
  let merged := (treeChildrenOf x t).foldl
    (fun acc c ↦ bvAnd acc (bvProjectAndLift k (x.canonBag c) Bt ((tables.drop c).headD [])))
    base
  if decide (t < x.bags.length) then
    tables.take t ++ (merged :: tables.drop (t + 1))
  else tables

theorem dpStep_eq_of_lt (x : MixedTreeDecompInstance) (k : ℕ) (tables : List (List Bool))
    {t : ℕ} (ht : t < x.bags.length) :
    dpStep x k tables t =
      tables.take t ++
        (((treeChildrenOf x t).foldl
          (fun acc c ↦ bvAnd acc
            (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tables.drop c).headD [])))
          (validBagTable x.graph k (x.canonBag t))) :: tables.drop (t + 1)) := by
  unfold dpStep
  simp only [decide_eq_true ht, ↓reduceIte]

/-- Bottom-up dynamic program returning `true` iff the root bag table has a valid coloring. -/
@[expose]
def twDPRun (x : MixedTreeDecompInstance) (k : ℕ) : Bool :=
  let tables := (treePostOrder x).foldl (dpStep x k) (List.replicate x.bags.length [])
  bvAnyTrue (tables.headD [])

/-- Capped color budget `min (|V| + 1) k` (polynomial-time computable in unary). -/
@[expose]
def dpCappedBudget (x : MixedTreeDecompInstance) : ℕ :=
  min (x.graph.vertices.length + 1) x.k

theorem dpCappedBudget_eq (x : MixedTreeDecompInstance) :
    dpCappedBudget x = min (x.graph.vertices.length + 1) x.k := rfl

/-- Full exact `O^*(k^{\mathrm{tw}})` decision algorithm for **Theorem 15**. -/
@[expose]
def twDPAlg (x : MixedTreeDecompInstance) : Bool :=
  if !x.graph.isAcyclicBool then false
  else
    let k := dpCappedBudget x
    if decide (x.graph.vertices.length ≤ k) then true
    else if x.bags.isEmpty || decide (k = 0) then false
    else twDPRun x k

theorem dpStep_length (x : MixedTreeDecompInstance) (k : ℕ) (tables : List (List Bool))
    (t : ℕ) (hlen : tables.length = x.bags.length) :
    (dpStep x k tables t).length = x.bags.length := by
  unfold dpStep
  split_ifs with ht
  · simp only [decide_eq_true_eq] at ht
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hlen]
    omega
  · exact hlen

private theorem dpStep_getElem_self (x : MixedTreeDecompInstance) (k : ℕ)
    (tables : List (List Bool)) {t : ℕ} (ht : t < x.bags.length)
    (hlen : tables.length = x.bags.length) :
    (dpStep x k tables t)[t]'(dpStep_length x k tables t hlen ▸ ht) =
      (treeChildrenOf x t).foldl
        (fun acc c ↦ bvAnd acc
          (bvProjectAndLift k (x.canonBag c) (x.canonBag t) ((tables.drop c).headD [])))
        (validBagTable x.graph k (x.canonBag t)) := by
  unfold dpStep
  simp only [decide_eq_true ht, ↓reduceIte]
  have htake : (tables.take t).length = t := by rw [List.length_take, hlen]; omega
  rw [List.getElem_append_right (by omega)]
  simp [htake]

private theorem dpStep_getElem_ne (x : MixedTreeDecompInstance) (k : ℕ)
    (tables : List (List Bool)) {t j : ℕ} (hj : j < x.bags.length) (hne : j ≠ t)
    (hlen : tables.length = x.bags.length) :
    (dpStep x k tables t)[j]'(dpStep_length x k tables t hlen ▸ hj) =
      tables[j]'(hlen ▸ hj) := by
  unfold dpStep
  split_ifs with ht
  · simp only [decide_eq_true_eq] at ht
    have htake : (tables.take t).length = t := by rw [List.length_take, hlen]; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega)]
      have hidx_eq : j - (tables.take t).length = (j - t - 1) + 1 := by omega
      simp only [hidx_eq, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  · rfl

theorem drop_headD_eq_getElem {l : List (List Bool)} {c : ℕ} (hc : c < l.length) :
    (l.drop c).headD [] = l[c] := by
  rw [List.drop_eq_getElem_cons hc]; rfl

private def subVerts {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length)
    (t : Fin x.bags.length) : Set {v // v ∈ x.graph.vertices} :=
  {v | ∃ u : Fin x.bags.length, inSubtree hTree hm t u ∧ v ∈ x.bagSet u}

private theorem mem_canonBag_of_bagSet {x : MixedTreeDecompInstance}
    {t : Fin x.bags.length} {v : {w // w ∈ x.graph.vertices}}
    (hv : v ∈ x.bagSet t) : v.1 ∈ x.canonBag t.1 :=
  (x.mem_canonBag_iff t.1 v.1).mpr ⟨hv, v.2⟩

private theorem mem_bagSet_of_canonBag {x : MixedTreeDecompInstance}
    {t : Fin x.bags.length} {v : ℕ} (hv : v ∈ x.canonBag t.1) :
    ⟨v, ((x.mem_canonBag_iff t.1 v).mp hv).2⟩ ∈ x.bagSet t :=
  ((x.mem_canonBag_iff t.1 v).mp hv).1

private def ExtendsToSubtree {x : MixedTreeDecompInstance}
    (hTree : x.treeGraph.IsTree) (hm : 0 < x.bags.length) (k : ℕ)
    (t : Fin x.bags.length) (idx : ℕ) : Prop :=
  ∃ f : {v // v ∈ x.graph.vertices} → Fin k,
    (∀ u ∈ subVerts hTree hm t, ∀ v ∈ subVerts hTree hm t,
      x.graph.toMixedGraph.Edge u v → f u ≠ f v) ∧
    (∀ u ∈ subVerts hTree hm t, ∀ v ∈ subVerts hTree hm t,
      x.graph.toMixedGraph.Arc u v → f u < f v) ∧
    (∀ p : Fin (x.canonBag t.1).length,
      (f ⟨(x.canonBag t.1)[p.1],
        ((x.mem_canonBag_iff t.1 _).mp (List.getElem_mem p.2)).2⟩).1 =
        baseKDigit k p.1 idx)

private theorem fiber_mem_child_and_parent {x : MixedTreeDecompInstance} {w : ℕ}
    (hTD : x.IsValidTreeDecomp w) (hm : 0 < x.bags.length)
    {t c u₁ u₂ : Fin x.bags.length} (hc : c.1 ∈ treeChildrenOf x t.1)
    {v : {z // z ∈ x.graph.vertices}}
    (hv₁ : v ∈ x.bagSet u₁) (hv₂ : v ∈ x.bagSet u₂)
    (hu₁ : inSubtree hTD.1.1 hm c u₁) (hu₂ : ¬ inSubtree hTD.1.1 hm c u₂) :
    v ∈ x.bagSet c ∧ v ∈ x.bagSet t := by
  have hreach := hTD.1.preconnected_fiber v ⟨u₁, hv₁⟩ ⟨u₂, hv₂⟩
  obtain ⟨q⟩ := hreach
  let qT := q.map (SimpleGraph.Embedding.induce {b | v ∈ x.bagSet b}).toHom
  obtain ⟨hc_sup, ht_sup⟩ := walk_visits_child_and_parent hTD.1.1 hm hc qT hu₁ hu₂
  rw [SimpleGraph.Walk.support_map] at hc_sup ht_sup
  obtain ⟨⟨c', hc'⟩, _, hceq⟩ := List.mem_map.mp hc_sup
  obtain ⟨⟨t', ht'⟩, _, hteq⟩ := List.mem_map.mp ht_sup
  change c' = c at hceq
  change t' = t at hteq
  subst hceq; subst hteq
  exact ⟨hc', ht'⟩

private theorem dp_invariant {x : MixedTreeDecompInstance} {w : ℕ}
    (hTD : x.IsValidTreeDecomp w) (hm : 0 < x.bags.length) {k : ℕ} (hk : 0 < k) :
    ∀ r ≤ (treePostOrder x).length,
      let tabs := ((treePostOrder x).take r).foldl (dpStep x k) (List.replicate x.bags.length [])
      ∃ hlen_tabs : tabs.length = x.bags.length,
        ∀ (t : Fin x.bags.length), t.1 ∈ (treePostOrder x).take r →
          ∃ hlen : (tabs[t.1]'(Nat.lt_of_lt_of_eq t.2 hlen_tabs.symm)).length =
              k ^ (x.canonBag t.1).length,
            ∀ (idx : ℕ) (hidx : idx < k ^ (x.canonBag t.1).length),
              (tabs[t.1]'(Nat.lt_of_lt_of_eq t.2 hlen_tabs.symm))[idx]'(hlen ▸ hidx) = true ↔
                ExtendsToSubtree hTD.1.1 hm k t idx := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨by simp, fun _ h ↦ nomatch h⟩
  | succ r ih =>
    obtain ⟨ht_len, ht_inv⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    set prev := ((treePostOrder x).take r).foldl (dpStep x k) (List.replicate x.bags.length [])
    set tVal := (treePostOrder x)[r]'(by omega)
    have ht_lt : tVal < x.bags.length :=
      (treePostOrder_nodup_lt x).2 tVal (List.getElem_mem (by omega))
    let t : Fin x.bags.length := ⟨tVal, ht_lt⟩
    have hlen_new : (dpStep x k prev tVal).length = x.bags.length :=
      dpStep_length x k prev tVal ht_len
    refine ⟨hlen_new, fun s hs ↦ ?_⟩
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs_prev | hs_eq
    · have hne : s.1 ≠ tVal := by
        intro heq
        have hnd_po : (treePostOrder x).Nodup := (treePostOrder_nodup_lt x).1
        obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hs_prev
        rw [List.length_take] at hj
        rw [List.getElem_take] at hget_j
        have : j = r := (List.Nodup.getElem_inj_iff hnd_po).mp (hget_j.trans heq)
        omega
      have hget_eq := dpStep_getElem_ne x k prev s.2 hne ht_len
      obtain ⟨hl, hsp⟩ := ht_inv s hs_prev
      refine ⟨hget_eq ▸ hl, fun idx hidx ↦ ?_⟩
      simpa only [hget_eq] using hsp idx hidx
    · have hst : s = t := Fin.ext hs_eq
      subst hst
      have hself := dpStep_getElem_self x k prev ht_lt ht_len
      -- Every child of `t` is already in `(treePostOrder x).take r`:
      have hchild_in_prev : ∀ c : Fin x.bags.length, c.1 ∈ treeChildrenOf x t.1 →
          c.1 ∈ (treePostOrder x).take r := fun c hc ↦ by
        have hnd_po : (treePostOrder x).Nodup := (treePostOrder_nodup_lt x).1
        have hidx_t : (treePostOrder x).idxOf t.1 = r := by
          have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
            (List.getElem_mem (by omega : r < (treePostOrder x).length)))
          exact (List.Nodup.getElem_inj_iff hnd_po).mp this
        have hidx_c : (treePostOrder x).idxOf c.1 < r := by
          rw [← hidx_t]; exact child_before_parent_postOrder hTD.1.1 hm hc
        have hc_mem : c.1 ∈ treePostOrder x := by
          unfold treePostOrder; rw [List.mem_reverse]
          exact ((treeBfsOrder_complete hTD.1.1 hm).2.1 c.1).mpr c.2
        have hget_c : ((treePostOrder x).take r)[(treePostOrder x).idxOf c.1]'(by
            rw [List.length_take]; omega) = c.1 := by
          rw [List.getElem_take]
          exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hc_mem)
        rw [← hget_c]; exact List.getElem_mem _
      -- Analyze the inner fold over `treeChildrenOf x t.1`:
      have hch_fold : ∀ l : List ℕ, (∀ c ∈ l, c ∈ treeChildrenOf x t.1) →
          let res := l.foldl
            (fun acc c ↦ bvAnd acc
              (bvProjectAndLift k (x.canonBag c) (x.canonBag t.1) ((prev.drop c).headD [])))
            (validBagTable x.graph k (x.canonBag t.1))
          ∃ hres : res.length = k ^ (x.canonBag t.1).length,
            ∀ (idx : ℕ) (hidx : idx < k ^ (x.canonBag t.1).length),
              res[idx]'(hres ▸ hidx) = true ↔
                (validBagTable x.graph k (x.canonBag t.1))[idx]'(validBagTable_length hk _ ▸ hidx) =
                  true ∧
                ∀ (c : Fin x.bags.length), c.1 ∈ l →
                  ∃ (idx_c : ℕ) (hidx_c : idx_c < k ^ (x.canonBag c.1).length),
                    ExtendsToSubtree hTD.1.1 hm k c idx_c ∧
                    MatchesOn k (x.canonBag c.1) idx_c (x.canonBag t.1) idx := by
        intro l hl
        have hgen : ∀ (init : List Bool) (hinit : init.length = k ^ (x.canonBag t.1).length),
            let res := l.foldl
              (fun acc c ↦ bvAnd acc
                (bvProjectAndLift k (x.canonBag c) (x.canonBag t.1) ((prev.drop c).headD [])))
              init
            ∃ hres : res.length = k ^ (x.canonBag t.1).length,
              ∀ (idx : ℕ) (hidx : idx < k ^ (x.canonBag t.1).length),
                res[idx]'(hres ▸ hidx) = true ↔
                  init[idx]'(hinit ▸ hidx) = true ∧
                  ∀ (c : Fin x.bags.length), c.1 ∈ l →
                    ∃ (idx_c : ℕ) (hidx_c : idx_c < k ^ (x.canonBag c.1).length),
                      ExtendsToSubtree hTD.1.1 hm k c idx_c ∧
                      MatchesOn k (x.canonBag c.1) idx_c (x.canonBag t.1) idx := by
          induction l with
          | nil =>
            intro init hinit; exact ⟨hinit, fun _ _ ↦ by simp⟩
          | cons cVal rest ih_l =>
            intro init hinit
            simp only [List.foldl_cons]
            have hc_ch : cVal ∈ treeChildrenOf x t.1 := hl cVal List.mem_cons_self
            have hc_lt : cVal < x.bags.length := treeChildrenOf_lt x t.1 cVal hc_ch
            let c : Fin x.bags.length := ⟨cVal, hc_lt⟩
            have hc_prev := hchild_in_prev c hc_ch
            obtain ⟨hclen, hcspec⟩ := ht_inv c hc_prev
            have hdrop_eq : (prev.drop cVal).headD [] = prev[cVal]'(ht_len ▸ hc_lt) :=
              drop_headD_eq_getElem (ht_len ▸ hc_lt)
            have hlift_len :
                (bvProjectAndLift k (x.canonBag cVal) (x.canonBag t.1)
                  ((prev.drop cVal).headD [])).length = k ^ (x.canonBag t.1).length := by
              rw [hdrop_eq]
              exact bvProjectAndLift_length hk (x.canonBag_nodup cVal) (x.canonBag_nodup t.1) hclen
            have hand_len :
                (bvAnd init (bvProjectAndLift k (x.canonBag cVal) (x.canonBag t.1)
                  ((prev.drop cVal).headD []))).length = k ^ (x.canonBag t.1).length := by
              rw [bvAnd_length, hinit, hlift_len, min_self]
            obtain ⟨hres, hres_get⟩ := ih_l (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)) _ hand_len
            refine ⟨hres, fun idx hidx ↦ ?_⟩
            rw [hres_get idx hidx, bvAnd_getElem (i := idx) (hand_len.symm ▸ hidx),
              Bool.and_eq_true]
            have hpl_iff :
                (bvProjectAndLift k (x.canonBag cVal) (x.canonBag t.1)
                  ((prev.drop cVal).headD []))[idx]'(hlift_len ▸ hidx) = true ↔
                ∃ (idx_c : ℕ) (hidx_c : idx_c < k ^ (x.canonBag c.1).length),
                  ExtendsToSubtree hTD.1.1 hm k c idx_c ∧
                  MatchesOn k (x.canonBag c.1) idx_c (x.canonBag t.1) idx := by
              simp only [hdrop_eq]
              rw [bvProjectAndLift_getElem_iff hk (x.canonBag_nodup cVal) (x.canonBag_nodup t.1)
                hclen hidx]
              refine exists_congr fun idx_c ↦ exists_congr fun hidx_c ↦ ?_
              rw [hcspec idx_c hidx_c]
            rw [hpl_iff]
            constructor
            · rintro ⟨⟨hi, hc_ex⟩, hall⟩
              refine ⟨hi, fun c' hc' ↦ ?_⟩
              rcases List.mem_cons.mp hc' with heq | hmem
              · have : c' = c := Fin.ext heq; subst this; exact hc_ex
              · exact hall c' hmem
            · rintro ⟨hi, hall⟩
              exact ⟨⟨hi, hall c List.mem_cons_self⟩,
                fun c' hc' ↦ hall c' (List.mem_cons_of_mem _ hc')⟩
        exact hgen _ (validBagTable_length hk _)
      obtain ⟨hres_len, hres_spec⟩ := hch_fold (treeChildrenOf x t.1) fun _ h ↦ h
      refine ⟨hself ▸ hres_len, fun idx hidx ↦ ?_⟩
      have hget_idx :
          ((dpStep x k prev tVal)[t.1]'(Nat.lt_of_lt_of_eq t.2 hlen_new.symm))[idx]'(
            (hself ▸ hres_len) ▸ hidx) =
          ((treeChildrenOf x t.1).foldl
            (fun acc c ↦ bvAnd acc
              (bvProjectAndLift k (x.canonBag c) (x.canonBag t.1) ((prev.drop c).headD [])))
            (validBagTable x.graph k (x.canonBag t.1)))[idx]'(hres_len ▸ hidx) := by
        congr 1
      rw [hget_idx, hres_spec idx hidx]
      have hBt_sub : ∀ v ∈ x.canonBag t.1, v ∈ x.graph.vertices := fun v hv ↦
        ((x.mem_canonBag_iff t.1 v).mp hv).2
      rw [validBagTable_getElem_iff hk hBt_sub hidx]
      constructor
      · -- Soundness: glue bag coloring at `t` with child subtree colorings!
        rintro ⟨⟨hBt_edge, hBt_arc⟩, hch_ext⟩
        classical
        choose idxOfC hidxOfC hExtC hMatchC using fun c (hc : c.1 ∈ treeChildrenOf x t.1) ↦
          hch_ext c hc
        choose fC hfC_edge hfC_arc hfC_bag using fun c (hc : c.1 ∈ treeChildrenOf x t.1) ↦
          hExtC c hc
        let fBag (v : {z // z ∈ x.graph.vertices}) (hv : v ∈ x.bagSet t) : Fin k :=
          let p := (x.canonBag t.1).idxOf v.1
          ⟨baseKDigit k p idx, baseKDigit_lt hk⟩
        have hfBag_eq : ∀ (p : Fin (x.canonBag t.1).length),
            let v : {z // z ∈ x.graph.vertices} :=
              ⟨(x.canonBag t.1)[p.1], hBt_sub _ (List.getElem_mem p.2)⟩
            ∀ hv : v ∈ x.bagSet t, (fBag v hv).1 = baseKDigit k p.1 idx := fun p hv ↦ by
          dsimp only [fBag]
          have hidx_p : (x.canonBag t.1).idxOf (x.canonBag t.1)[p.1] = p.1 := by
            have hlt_p := List.idxOf_lt_length_iff.mpr (List.getElem_mem p.2)
            exact (List.Nodup.getElem_inj_iff (x.canonBag_nodup t.1)).mp (List.getElem_idxOf hlt_p)
          rw [hidx_p]
        have hfC_agrees_bag : ∀ (c : Fin x.bags.length) (hc : c.1 ∈ treeChildrenOf x t.1)
            (v : {z // z ∈ x.graph.vertices}) (hvc : v ∈ x.bagSet c) (hvt : v ∈ x.bagSet t),
            fC c hc v = fBag v hvt := by
          intro c hc v hvc hvt
          have hvc_mem : v.1 ∈ x.canonBag c.1 := mem_canonBag_of_bagSet hvc
          have hvt_mem : v.1 ∈ x.canonBag t.1 := mem_canonBag_of_bagSet hvt
          let pc : Fin (x.canonBag c.1).length :=
            ⟨(x.canonBag c.1).idxOf v.1, List.idxOf_lt_length_iff.mpr hvc_mem⟩
          let pt : Fin (x.canonBag t.1).length :=
            ⟨(x.canonBag t.1).idxOf v.1, List.idxOf_lt_length_iff.mpr hvt_mem⟩
          have hget_c : (x.canonBag c.1)[pc.1] = v.1 := List.getElem_idxOf pc.2
          have hget_t : (x.canonBag t.1)[pt.1] = v.1 := List.getElem_idxOf pt.2
          apply Fin.ext
          have h1 := hfC_bag c hc pc
          have hv_eq : (⟨(x.canonBag c.1)[pc.1],
              ((x.mem_canonBag_iff c.1 _).mp (List.getElem_mem pc.2)).2⟩ :
              {z // z ∈ x.graph.vertices}) = v := Subtype.ext hget_c
          rw [hv_eq] at h1
          rw [h1, hMatchC c hc pc pt (hget_c.trans hget_t.symm)]
        -- Define global function `f` on `V(G)`:
        let f : {z // z ∈ x.graph.vertices} → Fin k := fun v ↦
          if hvt : v ∈ x.bagSet t then fBag v hvt
          else if hex : ∃ c : Fin x.bags.length,
              c.1 ∈ treeChildrenOf x t.1 ∧ v ∈ subVerts hTD.1.1 hm c then
            fC hex.choose hex.choose_spec.1 v
          else ⟨0, hk⟩
        have hf_eq_fC : ∀ (c : Fin x.bags.length) (hc : c.1 ∈ treeChildrenOf x t.1)
            (v : {z // z ∈ x.graph.vertices}), v ∈ subVerts hTD.1.1 hm c →
            f v = fC c hc v := by
          intro c hc v ⟨u, hcu, hvu⟩
          dsimp only [f]
          by_cases hvt : v ∈ x.bagSet t
          · simp only [hvt, ↓reduceDIte]
            have hvc : v ∈ x.bagSet c :=
              (fiber_mem_child_and_parent hTD hm hc hvu hvt hcu
                (not_inSubtree_parent hTD.1.1 hm hc)).1
            exact (hfC_agrees_bag c hc v hvc hvt).symm
          · simp only [hvt, ↓reduceDIte]
            have hex : ∃ c' : Fin x.bags.length,
                c'.1 ∈ treeChildrenOf x t.1 ∧ v ∈ subVerts hTD.1.1 hm c' := ⟨c, hc, ⟨u, hcu, hvu⟩⟩
            simp only [hex, ↓reduceDIte]
            obtain ⟨hc', u', hcu', hvu'⟩ := hex.choose_spec
            have heq_c : hex.choose = c := by
              by_contra hne
              have hu'_not : ¬ inSubtree hTD.1.1 hm c u' := fun hin ↦
                hne (inSubtree_children_disjoint hTD.1.1 hm hc' hc hcu' hin)
              exact hvt (fiber_mem_child_and_parent hTD hm hc hvu hvu' hcu hu'_not).2
            subst heq_c; rfl
        have hf_edge_or_arc : ∀ {u v : {z // z ∈ x.graph.vertices}},
            u ∈ subVerts hTD.1.1 hm t → v ∈ subVerts hTD.1.1 hm t →
            x.graph.toMixedGraph.underlyingGraph.Adj u v →
            (u ∈ x.bagSet t ∧ v ∈ x.bagSet t) ∨
            ∃ c : Fin x.bags.length, c.1 ∈ treeChildrenOf x t.1 ∧
              u ∈ subVerts hTD.1.1 hm c ∧ v ∈ subVerts hTD.1.1 hm c := by
          intro u v ⟨bu, hbu, hub⟩ ⟨bv, hbv, hvb⟩ hadj
          obtain ⟨bw, hwu, hwv⟩ := hTD.1.exists_bag_of_adj hadj
          by_cases hw_in : inSubtree hTD.1.1 hm t bw
          · rcases (inSubtree_iff_eq_or_child hTD.1.1 hm t bw).mp hw_in with rfl | ⟨c, hc, hcw⟩
            · exact Or.inl ⟨hwu, hwv⟩
            · exact Or.inr ⟨c, hc, ⟨bw, hcw, hwu⟩, ⟨bw, hcw, hwv⟩⟩
          · -- `bw ∉ Subtree(t)`, so `t ≠ 0`; `t` has parent `p` and fiber walks visit `t`:
            left
            have ht_ne0 : t ≠ ⟨0, hm⟩ := fun h0 ↦ hw_in (h0 ▸ inSubtree_root hTD.1.1 hm bw)
            -- Take parent `p` of `t` from `(rootPath t).reverse`:
            have hlen_pos : 0 < (rootPath hTD.1.1 hm t).length := by
              by_contra h0
              have hlen0 : (rootPath hTD.1.1 hm t).length = 0 := by omega
              exact ht_ne0 (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
            have hpos : 0 < (rootPath hTD.1.1 hm t).reverse.length := by
              rwa [SimpleGraph.Walk.length_reverse]
            have hwalk_cons : ∀ {u v : Fin x.bags.length} (w : x.treeGraph.Walk u v),
                0 < w.length → ∃ (p : Fin x.bags.length) (hadj : x.treeGraph.Adj u p)
                  (rest : x.treeGraph.Walk p v), w = SimpleGraph.Walk.cons hadj rest := by
              intro u v w hw
              cases w with
              | nil => simp at hw
              | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩
            obtain ⟨p, hadj_tp, rest, hrev⟩ := hwalk_cons (rootPath hTD.1.1 hm t).reverse hpos
            have hpt : t.1 ∈ treeChildrenOf x p.1 := by
              apply (mem_treeChildrenOf_iff hTD.1.1 hm p t).mpr
              refine ⟨hadj_tp.symm, ?_⟩
              have hpath_t : rootPath hTD.1.1 hm t = rest.reverse.concat hadj_tp.symm := by
                have := congrArg SimpleGraph.Walk.reverse hrev
                simpa [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
                  SimpleGraph.Walk.concat_eq_append] using this
              have hrest_path : rest.reverse.IsPath := by
                have hsub : rest.reverse.support <+: (rootPath hTD.1.1 hm t).support := by
                  rw [hpath_t, SimpleGraph.Walk.support_concat]; exact List.prefix_append _ _
                exact SimpleGraph.Walk.IsPath.mk'
                  ((rootPath_isPath hTD.1.1 hm t).support_nodup.sublist hsub.sublist)
              rw [hpath_t, rootPath_unique hTD.1.1 hm hrest_path]
            exact ⟨(fiber_mem_child_and_parent hTD hm hpt hub hwu hbu hw_in).1,
              (fiber_mem_child_and_parent hTD hm hpt hvb hwv hbv hw_in).1⟩
        refine ⟨f, fun u hu v hv hedge ↦ ?_, fun u hu v hv harc ↦ ?_, fun p ↦ ?_⟩
        · have hadj : x.graph.toMixedGraph.underlyingGraph.Adj u v :=
            MixedGraph.underlyingGraph_adj.mpr (Or.inl hedge)
          rcases hf_edge_or_arc hu hv hadj with ⟨hut, hvt⟩ | ⟨c, hc, huc, hvc⟩
          · dsimp only [f]; simp only [hut, hvt, ↓reduceDIte]
            intro heq
            have hval := congrArg Fin.val heq
            let pu : Fin (x.canonBag t.1).length :=
              ⟨(x.canonBag t.1).idxOf u.1,
                List.idxOf_lt_length_iff.mpr (mem_canonBag_of_bagSet hut)⟩
            let pv : Fin (x.canonBag t.1).length :=
              ⟨(x.canonBag t.1).idxOf v.1,
                List.idxOf_lt_length_iff.mpr (mem_canonBag_of_bagSet hvt)⟩
            have hgu : (⟨(x.canonBag t.1)[pu.1], hBt_sub _ (List.getElem_mem pu.2)⟩ :
                {z // z ∈ x.graph.vertices}) = u := Subtype.ext (List.getElem_idxOf pu.2)
            have hgv : (⟨(x.canonBag t.1)[pv.1], hBt_sub _ (List.getElem_mem pv.2)⟩ :
                {z // z ∈ x.graph.vertices}) = v := Subtype.ext (List.getElem_idxOf pv.2)
            exact hBt_edge pu pv (hgu.symm ▸ hgv.symm ▸ hedge) hval
          · rw [hf_eq_fC c hc u huc, hf_eq_fC c hc v hvc]
            exact hfC_edge c hc u huc v hvc hedge
        · have hadj : x.graph.toMixedGraph.underlyingGraph.Adj u v :=
            MixedGraph.underlyingGraph_adj.mpr (Or.inr (Or.inl harc))
          rcases hf_edge_or_arc hu hv hadj with ⟨hut, hvt⟩ | ⟨c, hc, huc, hvc⟩
          · dsimp only [f]; simp only [hut, hvt, ↓reduceDIte]
            let pu : Fin (x.canonBag t.1).length :=
              ⟨(x.canonBag t.1).idxOf u.1,
                List.idxOf_lt_length_iff.mpr (mem_canonBag_of_bagSet hut)⟩
            let pv : Fin (x.canonBag t.1).length :=
              ⟨(x.canonBag t.1).idxOf v.1,
                List.idxOf_lt_length_iff.mpr (mem_canonBag_of_bagSet hvt)⟩
            have hgu : (⟨(x.canonBag t.1)[pu.1], hBt_sub _ (List.getElem_mem pu.2)⟩ :
                {z // z ∈ x.graph.vertices}) = u := Subtype.ext (List.getElem_idxOf pu.2)
            have hgv : (⟨(x.canonBag t.1)[pv.1], hBt_sub _ (List.getElem_mem pv.2)⟩ :
                {z // z ∈ x.graph.vertices}) = v := Subtype.ext (List.getElem_idxOf pv.2)
            exact Fin.lt_def.mpr (hBt_arc pu pv (hgu.symm ▸ hgv.symm ▸ harc))
          · rw [hf_eq_fC c hc u huc, hf_eq_fC c hc v hvc]
            exact hfC_arc c hc u huc v hvc harc
        · have hv : (⟨(x.canonBag t.1)[p.1], hBt_sub _ (List.getElem_mem p.2)⟩ :
              {z // z ∈ x.graph.vertices}) ∈ x.bagSet t :=
            mem_bagSet_of_canonBag (List.getElem_mem p.2)
          dsimp only [f]; simp only [hv, ↓reduceDIte]
          exact hfBag_eq p hv
      · -- Completeness: restrict `f` to bag `t` and each child subtree `c`!
        rintro ⟨f, hf_edge, hf_arc, hf_bag⟩
        refine ⟨⟨fun p q hedge ↦ ?_, fun p q harc ↦ ?_⟩, fun c hc ↦ ?_⟩
        · have hp_sub : (⟨(x.canonBag t.1)[p.1], hBt_sub _ (List.getElem_mem p.2)⟩ :
              {z // z ∈ x.graph.vertices}) ∈ subVerts hTD.1.1 hm t :=
            ⟨t, inSubtree_self hTD.1.1 hm t, mem_bagSet_of_canonBag (List.getElem_mem p.2)⟩
          have hq_sub : (⟨(x.canonBag t.1)[q.1], hBt_sub _ (List.getElem_mem q.2)⟩ :
              {z // z ∈ x.graph.vertices}) ∈ subVerts hTD.1.1 hm t :=
            ⟨t, inSubtree_self hTD.1.1 hm t, mem_bagSet_of_canonBag (List.getElem_mem q.2)⟩
          rw [← hf_bag p, ← hf_bag q]
          exact fun h ↦ hf_edge _ hp_sub _ hq_sub hedge (Fin.ext h)
        · have hp_sub : (⟨(x.canonBag t.1)[p.1], hBt_sub _ (List.getElem_mem p.2)⟩ :
              {z // z ∈ x.graph.vertices}) ∈ subVerts hTD.1.1 hm t :=
            ⟨t, inSubtree_self hTD.1.1 hm t, mem_bagSet_of_canonBag (List.getElem_mem p.2)⟩
          have hq_sub : (⟨(x.canonBag t.1)[q.1], hBt_sub _ (List.getElem_mem q.2)⟩ :
              {z // z ∈ x.graph.vertices}) ∈ subVerts hTD.1.1 hm t :=
            ⟨t, inSubtree_self hTD.1.1 hm t, mem_bagSet_of_canonBag (List.getElem_mem q.2)⟩
          rw [← hf_bag p, ← hf_bag q]
          exact Fin.lt_def.mp (hf_arc _ hp_sub _ hq_sub harc)
        · have hBc_sub : ∀ v ∈ x.canonBag c.1, v ∈ x.graph.vertices := fun v hv ↦
            ((x.mem_canonBag_iff c.1 v).mp hv).2
          obtain ⟨idx_c, hidx_c, hdig_c⟩ := exists_idx_of_fn hk
            (fun p : Fin (x.canonBag c.1).length ↦
              (f ⟨(x.canonBag c.1)[p.1], hBc_sub _ (List.getElem_mem p.2)⟩).1)
            (fun p ↦ (f _).2)
          have hsub_c : subVerts hTD.1.1 hm c ⊆ subVerts hTD.1.1 hm t := by
            rintro v ⟨u, hcu, hvu⟩
            exact ⟨u, (inSubtree_iff_eq_or_child hTD.1.1 hm t u).mpr (Or.inr ⟨c, hc, hcu⟩), hvu⟩
          refine ⟨idx_c, hidx_c,
            ⟨f, fun u hu v hv ↦ hf_edge u (hsub_c hu) v (hsub_c hv),
              fun u hu v hv ↦ hf_arc u (hsub_c hu) v (hsub_c hv),
              fun p ↦ (hdig_c p).symm⟩,
            fun i j hij ↦ ?_⟩
          rw [hdig_c i, ← hf_bag j]
          congr 2; exact Subtype.ext hij

private theorem card_mem_list_le_length' (l : List ℕ) :
    Fintype.card {v // v ∈ l} ≤ l.length := by
  have heq : {v // v ∈ l} ≃ {v // v ∈ l.toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
  rw [Fintype.card_congr heq, Fintype.card_coe]
  exact l.toFinset_card_le

theorem twDPAlg_eq_true_iff (x : MixedTreeDecompInstance) {w : ℕ} (hTD : x.IsValidTreeDecomp w) :
    twDPAlg x = true ↔ x.graph.toMixedGraph.Colorable x.k := by
  unfold twDPAlg
  by_cases ha : x.graph.isAcyclicBool = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hacyc : x.graph.toMixedGraph.IsAcyclic :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mp ha
    set capK := dpCappedBudget x
    by_cases hbig : x.graph.vertices.length ≤ capK
    · simp only [decide_eq_true hbig, ↓reduceIte, true_iff]
      have hcard : Fintype.card {v // v ∈ x.graph.vertices} ≤ x.k := by
        have h1 := card_mem_list_le_length' x.graph.vertices
        have h2 : capK ≤ x.k := Nat.min_le_right _ _
        omega
      exact x.graph.toMixedGraph.colorable_of_isAcyclic_card_le hacyc hcard
    · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
      have hlt_v : capK < x.graph.vertices.length := by omega
      have hcap_eq : capK = x.k := by dsimp only [capK, dpCappedBudget] at hlt_v ⊢; omega
      have hV_pos : 0 < x.graph.vertices.length := by omega
      have hm : 0 < x.bags.length := by
        cases h : x.bags with
        | nil =>
          have hv0 : (⟨x.graph.vertices[0]'hV_pos, List.getElem_mem hV_pos⟩ :
              {v // v ∈ x.graph.vertices}) ∈ Set.univ := Set.mem_univ _
          rw [← hTD.1.2.1] at hv0
          obtain ⟨S, ⟨t, rfl⟩, _⟩ := hv0
          have h0 : x.bags.length = 0 := by rw [h]; rfl
          exact absurd t.2 (by omega)
        | cons _ _ => simp
      have hne_bags : x.bags.isEmpty = false := by
        cases h : x.bags with | nil => simp [h] at hm | cons _ _ => rfl
      by_cases hk0 : capK = 0
      · simp only [hne_bags, Bool.false_or, decide_eq_true hk0, ↓reduceIte, Bool.false_eq_true,
          false_iff]
        intro ⟨c⟩
        have hv0 : {v // v ∈ x.graph.vertices} :=
          ⟨x.graph.vertices[0]'hV_pos, List.getElem_mem hV_pos⟩
        have := (c.color hv0).2
        omega
      · simp only [hne_bags, Bool.false_or, decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
        have hk : 0 < capK := by omega
        unfold twDPRun
        obtain ⟨hpo_len, hpo_inv⟩ := dp_invariant hTD hm hk (treePostOrder x).length le_rfl
        simp only [List.take_length] at hpo_len hpo_inv
        have hroot_mem : 0 ∈ treePostOrder x := by
          unfold treePostOrder; rw [List.mem_reverse]
          exact ((treeBfsOrder_complete hTD.1.1 hm).2.1 0).mpr hm
        obtain ⟨h0_len, h0_spec⟩ := hpo_inv ⟨0, hm⟩ hroot_mem
        set tabs := (treePostOrder x).foldl (dpStep x capK) (List.replicate x.bags.length [])
        have hhead_eq : tabs.headD [] = tabs[0]'(by omega) := by
          simpa using drop_headD_eq_getElem (l := tabs) (c := 0) (by omega)
        dsimp only
        rw [hhead_eq, bvAnyTrue_eq_true_iff]
        have hsub_univ : ∀ v : {z // z ∈ x.graph.vertices}, v ∈ subVerts hTD.1.1 hm ⟨0, hm⟩ := by
          intro v
          obtain ⟨u, hu⟩ := hTD.1.exists_mem_of_vertex v
          exact ⟨u, inSubtree_root hTD.1.1 hm u, hu⟩
        rw [← hcap_eq]
        constructor
        · rintro ⟨idx, hidx, htrue⟩
          have hidx' : idx < capK ^ (x.canonBag 0).length := h0_len ▸ hidx
          obtain ⟨f, hf_edge, hf_arc, _⟩ := (h0_spec idx hidx').mp htrue
          exact ⟨{
            color := f
            valid_edge := fun {u v} he ↦ hf_edge u (hsub_univ u) v (hsub_univ v) he
            valid_arc := fun {u v} ha ↦ hf_arc u (hsub_univ u) v (hsub_univ v) ha }⟩
        · rintro ⟨c⟩
          have hB0_sub : ∀ v ∈ x.canonBag 0, v ∈ x.graph.vertices := fun v hv ↦
            ((x.mem_canonBag_iff 0 v).mp hv).2
          obtain ⟨idx, hidx, hdig⟩ := exists_idx_of_fn hk
            (fun p : Fin (x.canonBag 0).length ↦
              (c.color ⟨(x.canonBag 0)[p.1], hB0_sub _ (List.getElem_mem p.2)⟩).1)
            (fun p ↦ (c.color _).2)
          refine ⟨idx, h0_len.symm ▸ hidx, (h0_spec idx hidx).mpr ⟨c.color,
            fun u _ v _ he ↦ c.valid_edge he, fun u _ v _ ha ↦ c.valid_arc ha,
            fun p ↦ (hdig p).symm⟩⟩
  · have haf : x.graph.isAcyclicBool = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hcol
    exact ha ((MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mpr hcol.isAcyclic)


end Papers.arxiv_2604_15274
