module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.AxialLoops
public import Papers.arxiv_2603_12093.ForceMethod
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Six-Node Nine-Bar Wrench Superposition and the $K_5$ Rigid Frame Topology

This module instantiates the cellular loop-homology and cut-bivector wrench superposition
theorems on the 6-node 9-bar benchmark (`LoopDecomposition.pdf`) and the $K_5$ frame topology in
standard Lean axioms, following Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed
3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093`):

1. **6-node, 9-bar 3D frame self-stress benchmark and FORCE $W_4$ dual loops**:
   `Module.finrank ℝ (RigidFrameSelfStress pos fig3Orientation) = 24` (`6 * (9 - 6 + 1) = 24`),
   all five FORM spanning-tree wrench superpositions `fig3_wrench_treeBar_{f, a, b, i, k}` over
   tree `{a, b, f, i, k}` and cut chords `{c, g, h, j}`, and the complete FORCE-side 5-node
   8-edge wheel graph $W_4$ (`fig3ForceGraph`, star spanning tree `fig3ForceSpanningTree` of
   4 spokes, 4 triangular dual loops `fig3ForceLoop{C, G, H, J}`, spoke cancellations matching
   `a, b, i, k`, and non-degenerate 4D realization `fig3DualLoopSelfStress`).
2. **$K_5$ graph, complete-graph isomorphism, non-planarity bound, and fundamental loops**:
   5-node, 10-bar `k5Graph` with exact bar orientations matching the source equations verbatim,
   simplicity (`k5Graph_simple`), multigraph isomorphism `k5GraphIsoCompleteGraph` to
   `Graph.ofSimpleGraph (⊤ : SimpleGraph K5Node)`, Euler planar-triangulation edge obstruction
   `E(k5Graph).ncard > 3 * V(k5Graph).ncard - 6` (`10 > 9`), star spanning tree `{a, b, c, w}`,
   all six fundamental loops (`p - c + b`, `q - a + c`, `r - b + a`, `x - w + a`, `y - w + b`,
   `z - w + c`), 3-loop adjacency at every tree spoke, 36-dimensional rigid-frame self-stress
   space, and exact tree-bar wrench superpositions (`A = -Q + R + X`, `B = P + Y - R`).

## Main declarations

* `Papers.arxiv_2603_12093.fig3_finrank_rigidFrameSelfStress`,
  `Papers.arxiv_2603_12093.fig3_wrench_treeBar_f`,
  `Papers.arxiv_2603_12093.fig3_wrench_treeBar_a`,
  `Papers.arxiv_2603_12093.fig3_wrench_treeBar_b`,
  `Papers.arxiv_2603_12093.fig3_wrench_treeBar_i`,
  `Papers.arxiv_2603_12093.fig3_wrench_treeBar_k`
* `Papers.arxiv_2603_12093.Fig3ForceNode`, `Papers.arxiv_2603_12093.Fig3ForceBar`,
  `Papers.arxiv_2603_12093.fig3ForceGraph`,
  `Papers.arxiv_2603_12093.fig3ForceSpanningTree_isSpanningTree`,
  `Papers.arxiv_2603_12093.fig3Force_cyclomaticNumber`,
  `Papers.arxiv_2603_12093.fig3ForceLoopC`, `Papers.arxiv_2603_12093.fig3ForceLoopG`,
  `Papers.arxiv_2603_12093.fig3ForceLoopH`, `Papers.arxiv_2603_12093.fig3ForceLoopJ`,
  `Papers.arxiv_2603_12093.fig3Force_dual_spoke_cancellations`,
  `Papers.arxiv_2603_12093.fig3ForcePos4D`,
  `Papers.arxiv_2603_12093.fig3DualLoopSelfStress`,
  `Papers.arxiv_2603_12093.fig3DualLoopSelfStress_wrenches`
* `Papers.arxiv_2603_12093.K5Node`, `Papers.arxiv_2603_12093.K5Bar`,
  `Papers.arxiv_2603_12093.k5Graph`, `Papers.arxiv_2603_12093.k5Orientation`,
  `Papers.arxiv_2603_12093.k5GraphIsoCompleteGraph`,
  `Papers.arxiv_2603_12093.k5_euler_planar_obstruction`,
  `Papers.arxiv_2603_12093.k5SpanningTree`,
  `Papers.arxiv_2603_12093.k5_fundamentalLoop_p`,
  `Papers.arxiv_2603_12093.k5_wrench_treeBar_a`,
  `Papers.arxiv_2603_12093.k5_wrench_treeBar_b`,
  `Papers.arxiv_2603_12093.k5_finrank_rigidFrameSelfStress`

## Source correspondence

Source file: `main.tex`:

* §2.1 (lines 124, 140–145, Fig. 3 `LoopDecomposition.pdf`):
  `fig3_finrank_rigidFrameSelfStress`, `fig3_wrench_treeBar_{f, a, b, i, k}`,
  `fig3ForceGraph`, `fig3ForceSpanningTree_isSpanningTree`, `fig3ForceLoop{C, G, H, J}`,
  `fig3Force_dual_spoke_cancellations`, `fig3DualLoopSelfStress_wrenches`.
* §3.1 (lines 198–244, Fig. 5–6): `k5Graph`, `k5GraphIsoCompleteGraph`,
  `k5_euler_planar_obstruction`, `k5SpanningTree`, `k5_fundamentalLoop_p` through
  `k5_fundamentalLoop_z`, `k5_natCard_fundamentalLoops_containing_treeBar`, `k5_wrench_treeBar_a`,
  `k5_wrench_treeBar_b`, `k5_finrank_rigidFrameSelfStress`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. Six-Node Nine-Bar Frame Self-Stress Benchmark and FORCE $W_4$ Dual Loops -/

section Fig3SelfStress

private theorem finset_sum_finsupp_single_k5 {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

/-- The 6-node, 9-bar 3D frame has a 24-dimensional rigid-jointed self-stress space
(`6 * (9 - 6 + 1) = 24`), independent of the node embedding `pos`. -/
theorem fig3_finrank_rigidFrameSelfStress (pos : fig3Graph.vertexSet → (Fin 3 → ℝ)) :
    Module.finrank ℝ (RigidFrameSelfStress pos fig3Orientation) = 24 := by
  have hV : Finite V(fig3Graph) := Subtype.finite
  have hE : Finite E(fig3Graph) := Subtype.finite
  rw [@finrank_rigidFrameSelfStress_eq_of_connected _ _ _ hV hE fig3Graph_connected pos
    fig3Orientation, fig3_ncard_edgeSet, fig3_ncard_vertexSet]

private theorem fig3_wrench_eq_four_chord_sum (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) (bar : Fig3Bar) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    let b : fig3Graph.edgeSet := ⟨bar, Set.mem_univ _⟩
    (s.1.force b, totalMomentTail pos fig3Orientation s.1 b) =
      wrenchBivectorEquiv
        (((((σ fig3ChordC : ℤ) : ℝ) *
            (fig3BarChain ℝ .c + fig3BarChain ℝ .a + fig3BarChain ℝ .b) b) •
            cut fig3ChordC) +
         ((((σ fig3ChordG : ℤ) : ℝ) *
            (fig3BarChain ℝ .g - fig3BarChain ℝ .i - fig3BarChain ℝ .f - fig3BarChain ℝ .a) b) •
            cut fig3ChordG) +
         ((((σ fig3ChordH : ℤ) : ℝ) *
            (fig3BarChain ℝ .h + fig3BarChain ℝ .k - fig3BarChain ℝ .f + fig3BarChain ℝ .b) b) •
            cut fig3ChordH) +
         ((((σ fig3ChordJ : ℤ) : ℝ) *
            (fig3BarChain ℝ .j + fig3BarChain ℝ .k + fig3BarChain ℝ .i) b) •
            cut fig3ChordJ)) := by
  intro cut b
  have hF : Finite {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} := inferInstance
  rw [@rigidFrameSelfStress_wrench_eq_sum_cutBivector _ _ _ pos fig3Orientation _
    fig3SpanningTree_isSpanningTree.isSpanningForest σ hF s b]
  congr 1
  have huniv : (Finset.univ : Finset {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}) =
      {fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ} := by decide
  have hinst : @Finset.univ _
      (Fintype.ofFinite {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}) =
      ({fig3ChordC, fig3ChordG, fig3ChordH, fig3ChordJ} :
        Finset {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}) := by
    rw [Subsingleton.elim (Fintype.ofFinite _) inferInstance]
    exact huniv
  rw [hinst, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [signedFundamentalLoop_def, Submodule.coe_smul_of_tower, Finsupp.smul_apply,
    zsmul_eq_mul, fig3_fundamentalLoop_c, fig3_fundamentalLoop_g, fig3_fundamentalLoop_h,
    fig3_fundamentalLoop_j]
  abel

/-- On central longitudinal bridge `f` of the 6-node, 9-bar frame, the wrench of any self-stress
equals `-cut(g) - cut(h)` from the two quadrilateral loops sharing `f`. -/
theorem fig3_wrench_treeBar_f (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.f, Set.mem_univ _⟩,
      totalMomentTail pos fig3Orientation s.1 ⟨.f, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        (-(σ fig3ChordG : ℤ) • cut fig3ChordG - (σ fig3ChordH : ℤ) • cut fig3ChordH) := by
  intro cut
  rw [fig3_wrench_eq_four_chord_sum pos σ s .f]
  congr 1
  dsimp only [cut]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, fig3BarChain_apply]
  norm_num
  simp only [Int.cast_smul_eq_zsmul]
  abel

/-- On spanning-tree bar `a` of the 6-node, 9-bar frame, the wrench of any self-stress equals
`cut(c) - cut(g)`. -/
theorem fig3_wrench_treeBar_a (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.a, Set.mem_univ _⟩,
      totalMomentTail pos fig3Orientation s.1 ⟨.a, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        ((σ fig3ChordC : ℤ) • cut fig3ChordC - (σ fig3ChordG : ℤ) • cut fig3ChordG) := by
  intro cut
  rw [fig3_wrench_eq_four_chord_sum pos σ s .a]
  congr 1
  dsimp only [cut]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, fig3BarChain_apply]
  norm_num
  simp only [Int.cast_smul_eq_zsmul]
  abel

/-- On spanning-tree bar `b` of the 6-node, 9-bar frame, the wrench of any self-stress equals
`cut(c) + cut(h)`. -/
theorem fig3_wrench_treeBar_b (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.b, Set.mem_univ _⟩,
      totalMomentTail pos fig3Orientation s.1 ⟨.b, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        ((σ fig3ChordC : ℤ) • cut fig3ChordC + (σ fig3ChordH : ℤ) • cut fig3ChordH) := by
  intro cut
  rw [fig3_wrench_eq_four_chord_sum pos σ s .b]
  congr 1
  dsimp only [cut]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, fig3BarChain_apply]
  norm_num
  simp only [Int.cast_smul_eq_zsmul]

/-- On spanning-tree bar `i` of the 6-node, 9-bar frame, the wrench of any self-stress equals
`cut(j) - cut(g)`. -/
theorem fig3_wrench_treeBar_i (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.i, Set.mem_univ _⟩,
      totalMomentTail pos fig3Orientation s.1 ⟨.i, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        ((σ fig3ChordJ : ℤ) • cut fig3ChordJ - (σ fig3ChordG : ℤ) • cut fig3ChordG) := by
  intro cut
  rw [fig3_wrench_eq_four_chord_sum pos σ s .i]
  congr 1
  dsimp only [cut]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, fig3BarChain_apply]
  norm_num
  simp only [Int.cast_smul_eq_zsmul]
  abel

/-- On spanning-tree bar `k` of the 6-node, 9-bar frame, the wrench of any self-stress equals
`cut(j) + cut(h)`. -/
theorem fig3_wrench_treeBar_k (pos : fig3Graph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos fig3Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos fig3Orientation
      fig3SpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.k, Set.mem_univ _⟩,
      totalMomentTail pos fig3Orientation s.1 ⟨.k, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        ((σ fig3ChordJ : ℤ) • cut fig3ChordJ + (σ fig3ChordH : ℤ) • cut fig3ChordH) := by
  intro cut
  rw [fig3_wrench_eq_four_chord_sum pos σ s .k]
  congr 1
  dsimp only [cut]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, fig3BarChain_apply]
  norm_num
  simp only [Int.cast_smul_eq_zsmul]
  abel

/-- The 5 vertices of the wheel graph $W_4$ forming the FORCE diagram of Fig. 3
(`LoopDecomposition.pdf`): central interior vertex `hub` and 4 outer quadrilateral vertices
`nw, ne, se, sw`. -/
inductive Fig3ForceNode : Type
  | hub | nw | ne | se | sw
  deriving DecidableEq, Repr

instance : Fintype Fig3ForceNode where
  elems := ⟨([.hub, .nw, .ne, .se, .sw] : List Fig3ForceNode), by decide⟩
  complete u := by cases u <;> simp

/-- The 8 edges of the wheel graph $W_4$ forming the FORCE diagram of Fig. 3
(`LoopDecomposition.pdf`): 4 radial star spanning-tree spokes `{sNW, sNE, sSE, sSW}` radiating
from `hub`, and 4 outer quadrilateral non-tree cut edges `{eLeft, eTop, eRight, eBot}`. -/
inductive Fig3ForceBar : Type
  | sNW | sNE | sSE | sSW | eLeft | eTop | eRight | eBot
  deriving DecidableEq, Repr

instance : Fintype Fig3ForceBar where
  elems := ⟨([.sNW, .sNE, .sSE, .sSW, .eLeft, .eTop, .eRight, .eBot] : List Fig3ForceBar),
    by decide⟩
  complete e := by cases e <;> simp

/-- Initial (tail) node of each edge in the FORCE $W_4$ wheel graph. -/
@[expose] def fig3ForceTail : Fig3ForceBar → Fig3ForceNode
  | .sNW | .sNE | .sSE | .sSW => .hub
  | .eLeft => .sw
  | .eTop => .nw
  | .eRight => .ne
  | .eBot => .se

/-- Final (head) node of each edge in the FORCE $W_4$ wheel graph. -/
@[expose] def fig3ForceHead : Fig3ForceBar → Fig3ForceNode
  | .sNW => .nw
  | .sNE => .ne
  | .sSE => .se
  | .sSW => .sw
  | .eLeft => .nw
  | .eTop => .ne
  | .eRight => .se
  | .eBot => .sw

/-- The 5-node, 8-edge FORCE diagram multigraph $W_4$ on the right side of Fig. 3
(`LoopDecomposition.pdf`). -/
@[expose] def fig3ForceGraph : Graph Fig3ForceNode Fig3ForceBar :=
  ofEndpoints fig3ForceTail fig3ForceHead

/-- Canonical edge orientation on `fig3ForceGraph`. -/
@[expose] def fig3ForceOrientation : fig3ForceGraph.Orientation :=
  canonicalOrientation fig3ForceTail fig3ForceHead

@[simp]
theorem fig3ForceOrientation_tail (e : fig3ForceGraph.edgeSet) :
    fig3ForceOrientation.tail e = ⟨fig3ForceTail e.1, Set.mem_univ _⟩ := rfl

@[simp]
theorem fig3ForceOrientation_head (e : fig3ForceGraph.edgeSet) :
    fig3ForceOrientation.head e = ⟨fig3ForceHead e.1, Set.mem_univ _⟩ := rfl

/-- Helper embedding a `Fig3ForceBar` as a chain generator in `C₁(fig3ForceGraph; R)`. -/
noncomputable def fig3ForceChain (R : Type*) [Ring R] (e : Fig3ForceBar) :
    edgeChainGroup fig3ForceGraph R :=
  Finsupp.single ⟨e, Set.mem_univ e⟩ 1

@[simp]
theorem fig3ForceChain_apply (R : Type*) [Ring R] (e : Fig3ForceBar)
    (f : fig3ForceGraph.edgeSet) :
    fig3ForceChain R e f = if f.1 = e then 1 else 0 := by
  rw [fig3ForceChain, Finsupp.single_apply]
  by_cases h : f.1 = e
  · have hf : (⟨e, Set.mem_univ e⟩ : fig3ForceGraph.edgeSet) = f := Subtype.ext h.symm
    simp [hf, h]
  · have hf : (⟨e, Set.mem_univ e⟩ : fig3ForceGraph.edgeSet) ≠ f :=
      fun heq ↦ h (congrArg Subtype.val heq).symm
    simp [hf, h]

/-- The 4-edge radial star spanning tree `{sNW, sNE, sSE, sSW}` drawn on the FORCE side of
Fig. 3 (`LoopDecomposition.pdf`). -/
@[expose] def fig3ForceTreeBarSet : Set Fig3ForceBar := {.sNW, .sNE, .sSE, .sSW}

/-- The 4-edge spanning tree subgraph of `fig3ForceGraph`. -/
@[expose] def fig3ForceSpanningTree : Graph Fig3ForceNode Fig3ForceBar :=
  fig3ForceGraph.restrict fig3ForceTreeBarSet

/-- `fig3ForceGraph` has 5 vertices. -/
theorem fig3Force_ncard_vertexSet : V(fig3ForceGraph).ncard = 5 := by
  change (Set.univ : Set Fig3ForceNode).ncard = 5
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig3ForceGraph` has 8 edges. -/
theorem fig3Force_ncard_edgeSet : E(fig3ForceGraph).ncard = 8 := by
  change (Set.univ : Set Fig3ForceBar).ncard = 8
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `fig3ForceSpanningTree` has 4 edges. -/
theorem fig3Force_ncard_spanningTree_edgeSet : E(fig3ForceSpanningTree).ncard = 4 := by
  have heq : E(fig3ForceSpanningTree) =
      (({.sNW, .sNE, .sSE, .sSW} : Finset Fig3ForceBar) : Set Fig3ForceBar) := by
    ext e; simp [fig3ForceSpanningTree, fig3ForceGraph, fig3ForceTreeBarSet]
  rw [heq, Set.ncard_coe_finset]; decide

/-- `fig3ForceSpanningTree` is a genuine spanning tree of `fig3ForceGraph`. -/
theorem fig3ForceSpanningTree_isSpanningTree :
    fig3ForceSpanningTree.IsSpanningTree fig3ForceGraph := by
  have hlink : ∀ e ∈ fig3ForceTreeBarSet,
      fig3ForceSpanningTree.IsLink e (fig3ForceTail e) (fig3ForceHead e) :=
    fun e he ↦ ⟨he, ofEndpoints_isLink_self fig3ForceTail fig3ForceHead e⟩
  have hreach : ∀ u : Fig3ForceNode, fig3ForceSpanningTree.Reachable .hub u := by
    intro u
    cases u with
    | hub => exact Graph.Reachable.refl (by simp [fig3ForceSpanningTree, fig3ForceGraph])
    | nw => exact (hlink .sNW (by simp [fig3ForceTreeBarSet])).reachable
    | ne => exact (hlink .sNE (by simp [fig3ForceTreeBarSet])).reachable
    | se => exact (hlink .sSE (by simp [fig3ForceTreeBarSet])).reachable
    | sw => exact (hlink .sSW (by simp [fig3ForceTreeBarSet])).reachable
  have hconn : fig3ForceSpanningTree.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨.hub, by simp [fig3ForceSpanningTree, fig3ForceGraph]⟩,
      fun u v _ _ ↦ (hreach u).symm.trans (hreach v)⟩
  have hV : Finite V(fig3ForceSpanningTree) := by
    rw [fig3ForceSpanningTree, Graph.vertexSet_restrict, fig3ForceGraph, vertexSet_ofEndpoints]
    infer_instance
  have hE : Finite E(fig3ForceSpanningTree) := Set.toFinite E(fig3ForceSpanningTree)
  rw [Graph.isSpanningTree_def]
  refine ⟨fig3ForceGraph.restrict_isSpanningSubgraph fig3ForceTreeBarSet, ?_⟩
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hV hE]
  refine ⟨hconn, ?_⟩
  have hv : V(fig3ForceSpanningTree).ncard = 5 := by
    simpa [fig3ForceSpanningTree] using fig3Force_ncard_vertexSet
  rw [hv, fig3Force_ncard_spanningTree_edgeSet]

/-- `fig3ForceGraph` has cyclomatic number `4` (`8 - 5 + 1 = 4`). -/
theorem fig3Force_cyclomaticNumber : fig3ForceGraph.cyclomaticNumber = 4 := by
  have hV : Finite V(fig3ForceGraph) := by
    rw [fig3ForceGraph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(fig3ForceGraph) := by
    rw [fig3ForceGraph, edgeSet_ofEndpoints]; infer_instance
  rw [@cyclomaticNumber_eq_of_connected _ _ _ hV hE
    fig3ForceSpanningTree_isSpanningTree.connected,
    fig3Force_ncard_edgeSet, fig3Force_ncard_vertexSet]

private theorem fig3Force_link_c0 : fig3ForceGraph.IsLink .sSW .hub .sw := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_c1 : fig3ForceGraph.IsLink .eLeft .sw .nw := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_c2 : fig3ForceGraph.IsLink .sNW .nw .hub := Or.inr ⟨rfl, rfl⟩

private theorem fig3Force_link_g0 : fig3ForceGraph.IsLink .sNW .nw .hub := Or.inr ⟨rfl, rfl⟩
private theorem fig3Force_link_g1 : fig3ForceGraph.IsLink .sNE .hub .ne := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_g2 : fig3ForceGraph.IsLink .eTop .ne .nw := Or.inr ⟨rfl, rfl⟩

private theorem fig3Force_link_h0 : fig3ForceGraph.IsLink .sSW .sw .hub := Or.inr ⟨rfl, rfl⟩
private theorem fig3Force_link_h1 : fig3ForceGraph.IsLink .sSE .hub .se := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_h2 : fig3ForceGraph.IsLink .eBot .se .sw := Or.inl ⟨rfl, rfl⟩

private theorem fig3Force_link_j0 : fig3ForceGraph.IsLink .sNE .hub .ne := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_j1 : fig3ForceGraph.IsLink .eRight .ne .se := Or.inl ⟨rfl, rfl⟩
private theorem fig3Force_link_j2 : fig3ForceGraph.IsLink .sSE .se .hub := Or.inr ⟨rfl, rfl⟩

private def fig3ForceWalkC : fig3ForceGraph.Walk .hub .hub :=
  .cons .sSW fig3Force_link_c0 (.cons .eLeft fig3Force_link_c1 (.cons .sNW fig3Force_link_c2 .nil))

private def fig3ForceWalkG : fig3ForceGraph.Walk .nw .nw :=
  .cons .sNW fig3Force_link_g0 (.cons .sNE fig3Force_link_g1 (.cons .eTop fig3Force_link_g2 .nil))

private def fig3ForceWalkH : fig3ForceGraph.Walk .sw .sw :=
  .cons .sSW fig3Force_link_h0 (.cons .sSE fig3Force_link_h1 (.cons .eBot fig3Force_link_h2 .nil))

private def fig3ForceWalkJ : fig3ForceGraph.Walk .hub .hub :=
  .cons .sNE fig3Force_link_j0 (.cons .eRight fig3Force_link_j1 (.cons .sSE fig3Force_link_j2 .nil))

/-- Left triangular dual loop in `integralLoopCycles fig3ForceOrientation` (`sSW + eLeft - sNW`),
dual to FORM left triangle chord `c`. -/
noncomputable def fig3ForceLoopC : integralLoopCycles fig3ForceOrientation :=
  ⟨walkChain fig3ForceOrientation ℤ fig3ForceWalkC,
    walkChain_mem_loopCycleSubmodule fig3ForceOrientation ℤ fig3ForceWalkC⟩

/-- Top triangular dual loop in `integralLoopCycles fig3ForceOrientation` (`-sNW + sNE - eTop`),
dual to FORM top quad chord `g`. -/
noncomputable def fig3ForceLoopG : integralLoopCycles fig3ForceOrientation :=
  ⟨walkChain fig3ForceOrientation ℤ fig3ForceWalkG,
    walkChain_mem_loopCycleSubmodule fig3ForceOrientation ℤ fig3ForceWalkG⟩

/-- Bottom triangular dual loop in `integralLoopCycles fig3ForceOrientation` (`-sSW + sSE + eBot`),
dual to FORM bottom quad chord `h`. -/
noncomputable def fig3ForceLoopH : integralLoopCycles fig3ForceOrientation :=
  ⟨walkChain fig3ForceOrientation ℤ fig3ForceWalkH,
    walkChain_mem_loopCycleSubmodule fig3ForceOrientation ℤ fig3ForceWalkH⟩

/-- Right triangular dual loop in `integralLoopCycles fig3ForceOrientation` (`sNE + eRight - sSE`),
dual to FORM right triangle chord `j`. -/
noncomputable def fig3ForceLoopJ : integralLoopCycles fig3ForceOrientation :=
  ⟨walkChain fig3ForceOrientation ℤ fig3ForceWalkJ,
    walkChain_mem_loopCycleSubmodule fig3ForceOrientation ℤ fig3ForceWalkJ⟩

theorem fig3ForceLoopC_coe :
    fig3ForceLoopC.1 =
      fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .eLeft - fig3ForceChain ℤ .sNW := by
  change walkChain fig3ForceOrientation ℤ fig3ForceWalkC = _
  rw [fig3ForceWalkC, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil, add_zero,
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_c0 rfl rfl,
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_c1 rfl rfl,
    stepChain_of_not_tail_eq_and_head_eq _ _ fig3Force_link_c2 (by decide)]
  simp only [fig3ForceChain]; abel

theorem fig3ForceLoopG_coe :
    fig3ForceLoopG.1 =
      -fig3ForceChain ℤ .sNW + fig3ForceChain ℤ .sNE - fig3ForceChain ℤ .eTop := by
  change walkChain fig3ForceOrientation ℤ fig3ForceWalkG = _
  rw [fig3ForceWalkG, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil, add_zero,
    stepChain_of_not_tail_eq_and_head_eq _ _ fig3Force_link_g0 (by decide),
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_g1 rfl rfl,
    stepChain_of_not_tail_eq_and_head_eq _ _ fig3Force_link_g2 (by decide)]
  simp only [fig3ForceChain]; abel

theorem fig3ForceLoopH_coe :
    fig3ForceLoopH.1 =
      -fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .sSE + fig3ForceChain ℤ .eBot := by
  change walkChain fig3ForceOrientation ℤ fig3ForceWalkH = _
  rw [fig3ForceWalkH, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil, add_zero,
    stepChain_of_not_tail_eq_and_head_eq _ _ fig3Force_link_h0 (by decide),
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_h1 rfl rfl,
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_h2 rfl rfl]
  simp only [fig3ForceChain]; abel

theorem fig3ForceLoopJ_coe :
    fig3ForceLoopJ.1 =
      fig3ForceChain ℤ .sNE + fig3ForceChain ℤ .eRight - fig3ForceChain ℤ .sSE := by
  change walkChain fig3ForceOrientation ℤ fig3ForceWalkJ = _
  rw [fig3ForceWalkJ, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil, add_zero,
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_j0 rfl rfl,
    stepChain_of_tail_eq_and_head_eq _ _ fig3Force_link_j1 rfl rfl,
    stepChain_of_not_tail_eq_and_head_eq _ _ fig3Force_link_j2 (by decide)]
  simp only [fig3ForceChain]; abel

/-- **Dual spoke cancellations on the FORCE $W_4$ diagram**: the FORM-side homological
superpositions for spanning-tree arms `{a, b, i, k}` cancel each corresponding internal radial
spoke `{sNW, sSW, sNE, sSE}` on the FORCE side, producing closed 4-edge quad loops around the
outer perimeter. -/
theorem fig3Force_dual_spoke_cancellations :
    ((fig3ForceLoopC - fig3ForceLoopG).1 ⟨.sNW, Set.mem_univ _⟩ = 0 ∧
      (fig3ForceLoopC - fig3ForceLoopG).1 =
        fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .eLeft +
          fig3ForceChain ℤ .eTop - fig3ForceChain ℤ .sNE) ∧
    ((fig3ForceLoopC + fig3ForceLoopH).1 ⟨.sSW, Set.mem_univ _⟩ = 0 ∧
      (fig3ForceLoopC + fig3ForceLoopH).1 =
        fig3ForceChain ℤ .eLeft - fig3ForceChain ℤ .sNW +
          fig3ForceChain ℤ .sSE + fig3ForceChain ℤ .eBot) ∧
    ((fig3ForceLoopJ - fig3ForceLoopG).1 ⟨.sNE, Set.mem_univ _⟩ = 0 ∧
      (fig3ForceLoopJ - fig3ForceLoopG).1 =
        fig3ForceChain ℤ .eRight - fig3ForceChain ℤ .sSE +
          fig3ForceChain ℤ .sNW + fig3ForceChain ℤ .eTop) ∧
    ((fig3ForceLoopJ + fig3ForceLoopH).1 ⟨.sSE, Set.mem_univ _⟩ = 0 ∧
      (fig3ForceLoopJ + fig3ForceLoopH).1 =
        fig3ForceChain ℤ .sNE + fig3ForceChain ℤ .eRight -
          fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .eBot) := by
  have ha : (fig3ForceLoopC - fig3ForceLoopG).1 =
      fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .eLeft +
        fig3ForceChain ℤ .eTop - fig3ForceChain ℤ .sNE := by
    simp only [Submodule.coe_sub, fig3ForceLoopC_coe, fig3ForceLoopG_coe]; abel
  have hb : (fig3ForceLoopC + fig3ForceLoopH).1 =
      fig3ForceChain ℤ .eLeft - fig3ForceChain ℤ .sNW +
        fig3ForceChain ℤ .sSE + fig3ForceChain ℤ .eBot := by
    simp only [Submodule.coe_add, fig3ForceLoopC_coe, fig3ForceLoopH_coe]; abel
  have hi : (fig3ForceLoopJ - fig3ForceLoopG).1 =
      fig3ForceChain ℤ .eRight - fig3ForceChain ℤ .sSE +
        fig3ForceChain ℤ .sNW + fig3ForceChain ℤ .eTop := by
    simp only [Submodule.coe_sub, fig3ForceLoopJ_coe, fig3ForceLoopG_coe]; abel
  have hk : (fig3ForceLoopJ + fig3ForceLoopH).1 =
      fig3ForceChain ℤ .sNE + fig3ForceChain ℤ .eRight -
        fig3ForceChain ℤ .sSW + fig3ForceChain ℤ .eBot := by
    simp only [Submodule.coe_add, fig3ForceLoopJ_coe, fig3ForceLoopH_coe]; abel
  refine ⟨⟨?_, ha⟩, ⟨?_, hb⟩, ⟨?_, hi⟩, ⟨?_, hk⟩⟩
  · rw [ha]; simp [fig3ForceChain_apply]
  · rw [hb]; simp [fig3ForceChain_apply]
  · rw [hi]; simp [fig3ForceChain_apply]
  · rw [hk]; simp [fig3ForceChain_apply]

/-- Explicit non-degenerate 4D embedding of the FORCE $W_4$ wheel graph realizing all 4 dual
loops in `ℝ⁴`. -/
@[expose] def fig3ForcePos4D : fig3ForceGraph.vertexSet → (Fin 4 → ℝ)
  | ⟨.hub, _⟩ => ![0, 0, 0, 1]
  | ⟨.nw, _⟩ => ![-1, 1, 0, 0]
  | ⟨.ne, _⟩ => ![1, 1, 1, 0]
  | ⟨.se, _⟩ => ![2, -1, 0, 2]
  | ⟨.sw, _⟩ => ![-2, -1, 1, 0]

private noncomputable def fig3ForceChordLoop :
    {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} →
      integralLoopCycles fig3ForceOrientation :=
  fun c ↦
    match c.1.1 with
    | .c => fig3ForceLoopC
    | .g => fig3ForceLoopG
    | .h => fig3ForceLoopH
    | _ => fig3ForceLoopJ

private theorem fig3ForceChordLoop_c : fig3ForceChordLoop fig3ChordC = fig3ForceLoopC := rfl
private theorem fig3ForceChordLoop_g : fig3ForceChordLoop fig3ChordG = fig3ForceLoopG := rfl
private theorem fig3ForceChordLoop_h : fig3ForceChordLoop fig3ChordH = fig3ForceLoopH := rfl
private theorem fig3ForceChordLoop_j : fig3ForceChordLoop fig3ChordJ = fig3ForceLoopJ := rfl

private noncomputable def fig3ForceCutBivectors :
    {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)} →₀ ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  ∑ c : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)},
    Finsupp.single c
      (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D (fig3ForceChordLoop c))

private theorem fig3ForceCutBivectors_apply
    (c : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)}) :
    fig3ForceCutBivectors c =
      integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D (fig3ForceChordLoop c) := by
  change (∑ d : {e : fig3Graph.edgeSet // e.1 ∉ E(fig3SpanningTree)},
    Finsupp.single d
      (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
        (fig3ForceChordLoop d))) c = _
  rw [finset_sum_finsupp_single_k5]
  simp

/-- Nonzero rigid-frame self-stress on any 6-node, 9-bar 3D frame `(fig3Graph, pos)` generated
by assembling the 4 dual triangular loops `fig3ForceLoop{C, G, H, J}` of the FORCE $W_4$ wheel
graph embedded in 4D via `fig3ForcePos4D`. -/
noncomputable def fig3DualLoopSelfStress (pos : fig3Graph.vertexSet → (Fin 3 → ℝ)) :
    RigidFrameSelfStress pos fig3Orientation :=
  (rigidFrameSelfStressCutEquiv pos fig3Orientation
    fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).symm fig3ForceCutBivectors

/-- Dual cycle in `integralLoopCycles fig3ForceOrientation` assigned to each bar of `fig3Graph`. -/
noncomputable def fig3BarDualCycle : Fig3Bar → integralLoopCycles fig3ForceOrientation
  | .c => fig3ForceLoopC
  | .g => fig3ForceLoopG
  | .h => fig3ForceLoopH
  | .j => fig3ForceLoopJ
  | .f => -(fig3ForceLoopG + fig3ForceLoopH)
  | .a => fig3ForceLoopC - fig3ForceLoopG
  | .b => fig3ForceLoopC + fig3ForceLoopH
  | .i => fig3ForceLoopJ - fig3ForceLoopG
  | .k => fig3ForceLoopJ + fig3ForceLoopH

private theorem fig3ForceLoopC_biv :
    integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D fig3ForceLoopC =
      polygonBivectorArea
        ⟨![![0, 0, 0, 1], ![-2, -1, 1, 0], ![-1, 1, 0, 0]]⟩ := by
  exact (integralCycleBivectorArea_walkChain_three fig3ForceOrientation fig3ForcePos4D
    fig3Force_link_c0 fig3Force_link_c1 fig3Force_link_c2).trans (by congr 1)

private theorem fig3ForceLoopG_biv :
    integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D fig3ForceLoopG =
      polygonBivectorArea
        ⟨![![-1, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 1, 0]]⟩ := by
  exact (integralCycleBivectorArea_walkChain_three fig3ForceOrientation fig3ForcePos4D
    fig3Force_link_g0 fig3Force_link_g1 fig3Force_link_g2).trans (by congr 1)

private theorem fig3ForceLoopH_biv :
    integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D fig3ForceLoopH =
      polygonBivectorArea
        ⟨![![-2, -1, 1, 0], ![0, 0, 0, 1], ![2, -1, 0, 2]]⟩ := by
  exact (integralCycleBivectorArea_walkChain_three fig3ForceOrientation fig3ForcePos4D
    fig3Force_link_h0 fig3Force_link_h1 fig3Force_link_h2).trans (by congr 1)

private theorem fig3ForceLoopJ_biv :
    integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D fig3ForceLoopJ =
      polygonBivectorArea
        ⟨![![0, 0, 0, 1], ![1, 1, 1, 0], ![2, -1, 0, 2]]⟩ := by
  exact (integralCycleBivectorArea_walkChain_three fig3ForceOrientation fig3ForcePos4D
    fig3Force_link_j0 fig3Force_link_j1 fig3Force_link_j2).trans (by congr 1)

/-- **Bar-wise 4D dual-loop self-stress realization for `LoopDecomposition.pdf`**:
for every node embedding `pos`, the wrench of `fig3DualLoopSelfStress pos` on every bar
`bar : Fig3Bar` equals `wrenchBivectorEquiv` of `integralCycleBivectorArea` on the corresponding
dual loop or spoke-canceling homological combination `fig3BarDualCycle bar`, with both
`forceProjection ≠ 0` and `momentProjection ≠ 0` on all 9 bars
(hence `fig3DualLoopSelfStress pos ≠ 0`). -/
theorem fig3DualLoopSelfStress_wrenches (pos : fig3Graph.vertexSet → (Fin 3 → ℝ)) :
    fig3DualLoopSelfStress pos ≠ 0 ∧
      ∀ bar : Fig3Bar,
        let e : fig3Graph.edgeSet := ⟨bar, Set.mem_univ _⟩
        let B := integralCycleBivectorArea
          fig3ForceOrientation fig3ForcePos4D (fig3BarDualCycle bar)
        (fig3DualLoopSelfStress pos).1.force e = forceProjection B ∧
          totalMomentTail pos fig3Orientation (fig3DualLoopSelfStress pos).1 e =
            momentProjection B ∧
          forceProjection B ≠ 0 ∧
          momentProjection B ≠ 0 := by
  have hw : ∀ bar : Fig3Bar,
      let e : fig3Graph.edgeSet := ⟨bar, Set.mem_univ _⟩
      ((fig3DualLoopSelfStress pos).1.force e,
        totalMomentTail pos fig3Orientation (fig3DualLoopSelfStress pos).1 e) =
        wrenchBivectorEquiv
          (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
            (fig3BarDualCycle bar)) := by
    intro bar e
    have hcut : rigidFrameSelfStressCutEquiv pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
          (fig3DualLoopSelfStress pos) = fig3ForceCutBivectors :=
      (rigidFrameSelfStressCutEquiv pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).apply_symm_apply
          fig3ForceCutBivectors
    cases bar with
    | c =>
      have hch := rigidFrameSelfStress_wrench_chord pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
        (fig3DualLoopSelfStress pos) fig3ChordC
      have he : fig3ChordC.1 = e := rfl
      rw [hcut, fig3ForceCutBivectors_apply, fig3ForceChordLoop_c, Units.val_one, one_smul] at hch
      simpa [← he, fig3BarDualCycle] using hch
    | g =>
      have hch := rigidFrameSelfStress_wrench_chord pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
        (fig3DualLoopSelfStress pos) fig3ChordG
      have he : fig3ChordG.1 = e := rfl
      rw [hcut, fig3ForceCutBivectors_apply, fig3ForceChordLoop_g, Units.val_one, one_smul] at hch
      simpa [← he, fig3BarDualCycle] using hch
    | h =>
      have hch := rigidFrameSelfStress_wrench_chord pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
        (fig3DualLoopSelfStress pos) fig3ChordH
      have he : fig3ChordH.1 = e := rfl
      rw [hcut, fig3ForceCutBivectors_apply, fig3ForceChordLoop_h, Units.val_one, one_smul] at hch
      simpa [← he, fig3BarDualCycle] using hch
    | j =>
      have hch := rigidFrameSelfStress_wrench_chord pos fig3Orientation
        fig3SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)
        (fig3DualLoopSelfStress pos) fig3ChordJ
      have he : fig3ChordJ.1 = e := rfl
      rw [hcut, fig3ForceCutBivectors_apply, fig3ForceChordLoop_j, Units.val_one, one_smul] at hch
      simpa [← he, fig3BarDualCycle] using hch
    | f =>
      rw [fig3_wrench_treeBar_f pos (fun _ ↦ 1) (fig3DualLoopSelfStress pos), hcut,
        fig3ForceCutBivectors_apply, fig3ForceCutBivectors_apply,
        fig3ForceChordLoop_g, fig3ForceChordLoop_h]
      congr 1
      simp only [Units.val_one, one_smul, fig3BarDualCycle, map_neg, map_add]
      abel
    | a =>
      rw [fig3_wrench_treeBar_a pos (fun _ ↦ 1) (fig3DualLoopSelfStress pos), hcut,
        fig3ForceCutBivectors_apply, fig3ForceCutBivectors_apply,
        fig3ForceChordLoop_c, fig3ForceChordLoop_g]
      congr 1
      simp only [Units.val_one, one_smul, fig3BarDualCycle, sub_eq_add_neg, map_add, map_neg]
    | b =>
      rw [fig3_wrench_treeBar_b pos (fun _ ↦ 1) (fig3DualLoopSelfStress pos), hcut,
        fig3ForceCutBivectors_apply, fig3ForceCutBivectors_apply,
        fig3ForceChordLoop_c, fig3ForceChordLoop_h]
      congr 1
      simp only [Units.val_one, one_smul, fig3BarDualCycle, map_add]
    | i =>
      rw [fig3_wrench_treeBar_i pos (fun _ ↦ 1) (fig3DualLoopSelfStress pos), hcut,
        fig3ForceCutBivectors_apply, fig3ForceCutBivectors_apply,
        fig3ForceChordLoop_j, fig3ForceChordLoop_g]
      congr 1
      simp only [Units.val_one, one_smul, fig3BarDualCycle, sub_eq_add_neg, map_add, map_neg]
    | k =>
      rw [fig3_wrench_treeBar_k pos (fun _ ↦ 1) (fig3DualLoopSelfStress pos), hcut,
        fig3ForceCutBivectors_apply, fig3ForceCutBivectors_apply,
        fig3ForceChordLoop_j, fig3ForceChordLoop_h]
      congr 1
      simp only [Units.val_one, one_smul, fig3BarDualCycle, map_add]
  have hfc : forceProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopC) = ![-1 / 2, -1 / 2, -3 / 2] := by
    rw [fig3ForceLoopC_biv, ← polygonForce_def, polygonForce_three]
    ext i; fin_cases i <;> norm_num [proj3D_sub, proj3D_apply, cross_apply]
  have hmc : momentProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopC) = ![1 / 2, 1, -1 / 2] := by
    rw [fig3ForceLoopC_biv, ← polygonTotalMoment_def, polygonTotalMoment_three]
    ext i; fin_cases i <;> norm_num [stressCoord_def, proj3D_sub, proj3D_apply]
  have hfg : forceProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopG) = ![-1 / 2, -1 / 2, 1] := by
    rw [fig3ForceLoopG_biv, ← polygonForce_def, polygonForce_three]
    ext i; fin_cases i <;> norm_num [proj3D_sub, proj3D_apply, cross_apply]
  have hmg : momentProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopG) = ![-1, 0, -1 / 2] := by
    rw [fig3ForceLoopG_biv, ← polygonTotalMoment_def, polygonTotalMoment_three]
    ext i; fin_cases i <;> norm_num [stressCoord_def, proj3D_sub, proj3D_apply]
  have hfh : forceProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopH) = ![-1 / 2, -1, -2] := by
    rw [fig3ForceLoopH_biv, ← polygonForce_def, polygonForce_three]
    ext i; fin_cases i <;> norm_num [proj3D_sub, proj3D_apply, cross_apply]
  have hmh : momentProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopH) = ![0, 1, -1 / 2] := by
    rw [fig3ForceLoopH_biv, ← polygonTotalMoment_def, polygonTotalMoment_three]
    ext i; fin_cases i <;> norm_num [stressCoord_def, proj3D_sub, proj3D_apply]
  have hfj : forceProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopJ) = ![1 / 2, 1, -3 / 2] := by
    rw [fig3ForceLoopJ_biv, ← polygonForce_def, polygonForce_three]
    ext i; fin_cases i <;> norm_num [proj3D_sub, proj3D_apply, cross_apply]
  have hmj : momentProjection (integralCycleBivectorArea fig3ForceOrientation fig3ForcePos4D
      fig3ForceLoopJ) = ![3 / 2, 0, 1 / 2] := by
    rw [fig3ForceLoopJ_biv, ← polygonTotalMoment_def, polygonTotalMoment_three]
    ext i; fin_cases i <;> norm_num [stressCoord_def, proj3D_sub, proj3D_apply]
  have hall : ∀ bar : Fig3Bar,
      let e : fig3Graph.edgeSet := ⟨bar, Set.mem_univ _⟩
      let B := integralCycleBivectorArea
        fig3ForceOrientation fig3ForcePos4D (fig3BarDualCycle bar)
      (fig3DualLoopSelfStress pos).1.force e = forceProjection B ∧
        totalMomentTail pos fig3Orientation (fig3DualLoopSelfStress pos).1 e =
          momentProjection B ∧
        forceProjection B ≠ 0 ∧
        momentProjection B ≠ 0 := by
    intro bar e B
    have hwe := hw bar
    dsimp only at hwe
    rw [wrenchBivectorEquiv_apply] at hwe
    have hf1 : (fig3DualLoopSelfStress pos).1.force e = forceProjection B := by
      dsimp only [e, B]
      exact congrArg Prod.fst hwe
    have hm1 : totalMomentTail pos fig3Orientation (fig3DualLoopSelfStress pos).1 e =
        momentProjection B := by
      dsimp only [e, B]
      exact congrArg Prod.snd hwe
    refine ⟨hf1, hm1, ?_, ?_⟩
    · cases bar <;> intro h0
      · have hk := congrFun h0 2
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_sub, map_sub, hfc, hfg] at hk
        norm_num at hk
      · have hk := congrFun h0 2
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_add, map_add, hfc, hfh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hfc] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_neg, map_add, map_neg, map_add, hfg, hfh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hfg] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hfh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_sub, map_sub, hfj, hfg] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hfj] at hk
        norm_num at hk
      · have hk := congrFun h0 2
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_add, map_add, hfj, hfh] at hk
        norm_num at hk
    · cases bar <;> intro h0
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_sub, map_sub, hmc, hmg] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_add, map_add, hmc, hmh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hmc] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_neg, map_add, map_neg, map_add, hmg, hmh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hmg] at hk
        norm_num at hk
      · have hk := congrFun h0 1
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hmh] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_sub, map_sub, hmj, hmg] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [hmj] at hk
        norm_num at hk
      · have hk := congrFun h0 0
        dsimp only [B, fig3BarDualCycle] at hk
        rw [map_add, map_add, hmj, hmh] at hk
        norm_num at hk
  refine ⟨fun h0 ↦ ?_, hall⟩
  obtain ⟨hf, _, hne, _⟩ := hall .c
  rw [h0, Submodule.coe_zero, RigidFrameStressState.zero_force, Finsupp.zero_apply] at hf
  exact hne hf.symm

end Fig3SelfStress

/-! ### 2. The $K_5$ Graph, Complete-Graph Isomorphism, Non-Planarity, and Fundamental Loops -/

section K5GraphAndHomology

/-- The five vertices of the $K_5$ frame: central hub `o` and outer tetrahedron corners
`v1, v2, v3, v4`. -/
inductive K5Node : Type
  | o | v1 | v2 | v3 | v4
  deriving DecidableEq, Repr

instance : Fintype K5Node where
  elems := ⟨([.o, .v1, .v2, .v3, .v4] : List K5Node), by decide⟩
  complete u := by cases u <;> simp

/-- The ten bars of the $K_5$ frame: four radial tree spokes `{a, b, c, w}` from `o` and six outer
chords `{p, q, r, x, y, z}` forming the surrounding $K_4$. -/
inductive K5Bar : Type
  | a | b | c | w | p | q | r | x | y | z
  deriving DecidableEq, Repr

instance : Fintype K5Bar where
  elems := ⟨([.a, .b, .c, .w, .p, .q, .r, .x, .y, .z] : List K5Bar), by decide⟩
  complete bar := by cases bar <;> simp

/-- Initial (tail) node of each directed bar in `k5Graph`. -/
@[expose] def k5Tail : K5Bar → K5Node
  | .a => .o | .b => .o | .c => .o | .w => .o
  | .p => .v2 | .q => .v3 | .r => .v1
  | .x => .v1 | .y => .v2 | .z => .v3

/-- Final (head) node of each directed bar in `k5Graph`. -/
@[expose] def k5Head : K5Bar → K5Node
  | .a => .v1 | .b => .v2 | .c => .v3 | .w => .v4
  | .p => .v3 | .q => .v1 | .r => .v2
  | .x => .v4 | .y => .v4 | .z => .v4

/-- The 5-node, 10-bar $K_5$ frame multigraph. -/
@[expose] def k5Graph : Graph K5Node K5Bar := ofEndpoints k5Tail k5Head

/-- Unfolding identity for `k5Graph`. -/
theorem k5Graph_def : k5Graph = ofEndpoints k5Tail k5Head := rfl

/-- Canonical bar orientation on `k5Graph`. -/
@[expose] def k5Orientation : k5Graph.Orientation := canonicalOrientation k5Tail k5Head

/-- Unfolding identity for `k5Orientation`. -/
theorem k5Orientation_def : k5Orientation = canonicalOrientation k5Tail k5Head := rfl

@[simp, grind =]
theorem k5Orientation_tail (e : k5Graph.edgeSet) :
    k5Orientation.tail e = ⟨k5Tail e.1, Set.mem_univ _⟩ := rfl

@[simp, grind =]
theorem k5Orientation_head (e : k5Graph.edgeSet) :
    k5Orientation.head e = ⟨k5Head e.1, Set.mem_univ _⟩ := rfl

instance : Fintype k5Graph.edgeSet :=
  Fintype.ofEquiv K5Bar
    { toFun := fun bar ↦ ⟨bar, by simp [k5Graph_def]⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `k5Graph` has exactly 5 vertices. -/
theorem k5_ncard_vertexSet : V(k5Graph).ncard = 5 := by
  rw [k5Graph_def, vertexSet_ofEndpoints, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- `k5Graph` has exactly 10 bars. -/
theorem k5_ncard_edgeSet : E(k5Graph).ncard = 10 := by
  rw [k5Graph_def, edgeSet_ofEndpoints, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- Every bar of `k5Graph` links two distinct nodes. -/
theorem k5_tail_ne_head (e : K5Bar) : k5Tail e ≠ k5Head e := by
  cases e <;> decide

/-- `k5Graph` is loopless. -/
instance k5Graph_loopless : k5Graph.Loopless where
  not_isLoopAt e x h := by
    rw [Graph.IsLoopAt, k5Graph_def, ofEndpoints_isLink] at h
    rcases h with ⟨rfl, hh⟩ | ⟨rfl, ht⟩
    · exact k5_tail_ne_head e hh
    · exact k5_tail_ne_head e ht.symm

/-- `k5Graph` is a simple graph (loopless with no parallel bars). -/
instance k5Graph_simple : k5Graph.Simple where
  eq_of_isLink e f x y he hf := by
    rw [k5Graph_def, ofEndpoints_isLink] at he hf
    cases e <;> cases f <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [k5Tail, k5Head]

private def k5BarOfNodes : K5Node → K5Node → K5Bar
  | .o, .v1 | .v1, .o => .a
  | .o, .v2 | .v2, .o => .b
  | .o, .v3 | .v3, .o => .c
  | .o, .v4 | .v4, .o => .w
  | .v2, .v3 | .v3, .v2 => .p
  | .v3, .v1 | .v1, .v3 => .q
  | .v1, .v2 | .v2, .v1 => .r
  | .v1, .v4 | .v4, .v1 => .x
  | .v2, .v4 | .v4, .v2 => .y
  | .v3, .v4 | .v4, .v3 => .z
  | _, _ => .a

private theorem k5BarOfNodes_symm (u v : K5Node) :
    k5BarOfNodes u v = k5BarOfNodes v u := by
  cases u <;> cases v <;> rfl

private theorem k5BarOfNodes_ends (e : K5Bar) :
    k5BarOfNodes (k5Tail e) (k5Head e) = e := by
  cases e <;> rfl

private theorem k5_sym2_ends_k5BarOfNodes {u v : K5Node} (hne : u ≠ v) :
    s(k5Tail (k5BarOfNodes u v), k5Head (k5BarOfNodes u v)) = s(u, v) := by
  cases u <;> cases v <;> first | contradiction | decide

private def k5VertexEquiv :
    V(k5Graph) ≃ V(Graph.ofSimpleGraph (⊤ : SimpleGraph K5Node)) where
  toFun v := ⟨v.1, by simp⟩
  invFun v := ⟨v.1, by simp [k5Graph_def]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def k5EdgeEquiv :
    E(k5Graph) ≃ E(Graph.ofSimpleGraph (⊤ : SimpleGraph K5Node)) where
  toFun e := ⟨s(k5Tail e.1, k5Head e.1), by simp [k5_tail_ne_head e.1]⟩
  invFun p := ⟨Sym2.lift ⟨k5BarOfNodes, k5BarOfNodes_symm⟩ p.1, by simp [k5Graph_def]⟩
  left_inv e := Subtype.ext (k5BarOfNodes_ends e.1)
  right_inv := fun ⟨p, hp⟩ ↦ by
    induction p using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using hp
      exact Subtype.ext (k5_sym2_ends_k5BarOfNodes hne)

/-- Explicit multigraph isomorphism between `k5Graph` and the complete graph
`Graph.ofSimpleGraph (⊤ : SimpleGraph K5Node)`. -/
def k5GraphIsoCompleteGraph :
    k5Graph.Iso (Graph.ofSimpleGraph (⊤ : SimpleGraph K5Node)) where
  vertexEquiv := k5VertexEquiv
  edgeEquiv := k5EdgeEquiv
  map_isLink_iff e x y := by
    have hmem : s(k5Tail e.1, k5Head e.1) ∈ (⊤ : SimpleGraph K5Node).edgeSet := by
      simp [k5_tail_ne_head e.1]
    change s(k5Tail e.1, k5Head e.1) = s(x.1, y.1) ∧
        s(k5Tail e.1, k5Head e.1) ∈ (⊤ : SimpleGraph K5Node).edgeSet ↔
      (x.1 = k5Tail e.1 ∧ y.1 = k5Head e.1) ∨ (x.1 = k5Head e.1 ∧ y.1 = k5Tail e.1)
    simp only [hmem, and_true, Sym2.eq_iff]
    tauto

/-- **Euler planar-triangulation edge obstruction for $K_5$**: `k5Graph` has $v = 5 \ge 3$ nodes
and $e = 10 > 9 = 3v - 6$ bars, exceeding the maximum edge count $3v - 6$ of any simple planar
graph. -/
theorem k5_euler_planar_obstruction :
    3 ≤ V(k5Graph).ncard ∧ E(k5Graph).ncard > 3 * V(k5Graph).ncard - 6 := by
  rw [k5_ncard_vertexSet, k5_ncard_edgeSet]
  decide

/-- Helper embedding a `K5Bar` as a bar-chain generator in `C₁(k5Graph; R)`. -/
@[expose] noncomputable def k5BarChain (R : Type*) [Ring R] (e : K5Bar) :
    edgeChainGroup k5Graph R :=
  Finsupp.single ⟨e, by simp [k5Graph_def]⟩ 1

/-- Unfolding identity for `k5BarChain`. -/
theorem k5BarChain_def (R : Type*) [Ring R] (e : K5Bar) :
    k5BarChain R e = Finsupp.single ⟨e, by simp [k5Graph_def]⟩ 1 := rfl

@[simp, grind =]
theorem k5BarChain_apply (R : Type*) [Ring R] (e : K5Bar) (f : k5Graph.edgeSet) :
    k5BarChain R e f = if f.1 = e then 1 else 0 := by
  rw [k5BarChain_def, Finsupp.single_apply]
  by_cases h : f.1 = e
  · have hf : (⟨e, by simp [k5Graph_def]⟩ : k5Graph.edgeSet) = f := Subtype.ext h.symm
    simp [hf, h]
  · have hf : (⟨e, by simp [k5Graph_def]⟩ : k5Graph.edgeSet) ≠ f :=
      fun heq ↦ h (congrArg Subtype.val heq).symm
    simp [hf, h]

/-- The 4-bar star spanning tree edge set `{a, b, c, w}` radiating from central hub `o`. -/
@[expose] def k5TreeBarSet : Set K5Bar := {.a, .b, .c, .w}

/-- Unfolding identity for `k5TreeBarSet`. -/
theorem k5TreeBarSet_def : k5TreeBarSet = ({.a, .b, .c, .w} : Set K5Bar) := rfl

/-- The spanning tree subgraph `k5SpanningTree` of `k5Graph`. -/
@[expose] def k5SpanningTree : Graph K5Node K5Bar := k5Graph.restrict k5TreeBarSet

/-- Unfolding identity for `k5SpanningTree`. -/
theorem k5SpanningTree_def : k5SpanningTree = k5Graph.restrict k5TreeBarSet := rfl

/-- `k5SpanningTree` has 4 bars (`5 - 1 = 4`). -/
theorem k5_ncard_spanningTree_edgeSet : E(k5SpanningTree).ncard = 4 := by
  have heq : E(k5SpanningTree) = (({.a, .b, .c, .w} : Finset K5Bar) : Set K5Bar) := by
    ext e
    simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]
  rw [heq, Set.ncard_coe_finset]
  decide

/-- `k5SpanningTree` is connected across all 5 vertices. -/
theorem k5SpanningTree_connected : k5SpanningTree.Connected := by
  have hlink : ∀ e ∈ k5TreeBarSet, k5SpanningTree.IsLink e (k5Tail e) (k5Head e) :=
    fun e he ↦ ⟨he, ofEndpoints_isLink_self k5Tail k5Head e⟩
  have hreach_from_o : ∀ u : K5Node, k5SpanningTree.Reachable .o u := by
    have ha := (hlink .a (by simp [k5TreeBarSet_def])).reachable
    have hb := (hlink .b (by simp [k5TreeBarSet_def])).reachable
    have hc := (hlink .c (by simp [k5TreeBarSet_def])).reachable
    have hw := (hlink .w (by simp [k5TreeBarSet_def])).reachable
    intro u
    cases u with
    | o => exact Graph.Reachable.refl (by simp [k5SpanningTree_def, k5Graph_def])
    | v1 => exact ha
    | v2 => exact hb
    | v3 => exact hc
    | v4 => exact hw
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.o, by simp [k5SpanningTree_def, k5Graph_def]⟩,
    fun u v _ _ ↦ (hreach_from_o u).symm.trans (hreach_from_o v)⟩

/-- `k5SpanningTree` is a spanning tree of `k5Graph`. -/
theorem k5SpanningTree_isSpanningTree : k5SpanningTree.IsSpanningTree k5Graph := by
  have hV : Finite V(k5SpanningTree) := by
    rw [k5SpanningTree_def, Graph.vertexSet_restrict, k5Graph_def, vertexSet_ofEndpoints]
    infer_instance
  have hE : Finite E(k5SpanningTree) := Set.toFinite E(k5SpanningTree)
  rw [Graph.isSpanningTree_def]
  refine ⟨by rw [k5SpanningTree_def]; exact k5Graph.restrict_isSpanningSubgraph k5TreeBarSet, ?_⟩
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hV hE]
  refine ⟨k5SpanningTree_connected, ?_⟩
  have hv : V(k5SpanningTree).ncard = 5 := by
    simpa [k5SpanningTree_def] using k5_ncard_vertexSet
  rw [hv, k5_ncard_spanningTree_edgeSet]

/-- `k5Graph` is connected. -/
theorem k5Graph_connected : k5Graph.Connected := k5SpanningTree_isSpanningTree.connected

/-- Non-tree chord `p` (`v2 → v3`) in `k5Graph`. -/
@[expose] def k5ChordP : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.p, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

/-- Non-tree chord `q` (`v3 → v1`) in `k5Graph`. -/
@[expose] def k5ChordQ : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.q, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

/-- Non-tree chord `r` (`v1 → v2`) in `k5Graph`. -/
@[expose] def k5ChordR : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.r, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

/-- Non-tree chord `x` (`v1 → v4`) in `k5Graph`. -/
@[expose] def k5ChordX : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.x, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

/-- Non-tree chord `y` (`v2 → v4`) in `k5Graph`. -/
@[expose] def k5ChordY : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.y, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

/-- Non-tree chord `z` (`v3 → v4`) in `k5Graph`. -/
@[expose] def k5ChordZ : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} :=
  ⟨⟨.z, by simp [k5Graph_def]⟩, by simp [k5SpanningTree_def, k5Graph_def, k5TreeBarSet_def]⟩

@[simp] theorem k5ChordP_val : k5ChordP.1.1 = .p := rfl
@[simp] theorem k5ChordQ_val : k5ChordQ.1.1 = .q := rfl
@[simp] theorem k5ChordR_val : k5ChordR.1.1 = .r := rfl
@[simp] theorem k5ChordX_val : k5ChordX.1.1 = .x := rfl
@[simp] theorem k5ChordY_val : k5ChordY.1.1 = .y := rfl
@[simp] theorem k5ChordZ_val : k5ChordZ.1.1 = .z := rfl

instance : Fintype {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} where
  elems := ⟨([k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY, k5ChordZ] :
    List {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}), by decide⟩
  complete := by
    rintro ⟨⟨e, _⟩, heT⟩
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY,
      k5ChordZ, Subtype.ext_iff]

/-- Fundamental loop defined by non-tree bar `p`: `p - c + b`. -/
theorem k5_fundamentalLoop_p (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordP).1 =
      k5BarChain R .p - k5BarChain R .c + k5BarChain R .b := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordP, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hep : e ≠ .p := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

/-- Fundamental loop defined by non-tree bar `q`: `q - a + c`. -/
theorem k5_fundamentalLoop_q (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordQ).1 =
      k5BarChain R .q - k5BarChain R .a + k5BarChain R .c := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordQ, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have heq : e ≠ .q := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

/-- Fundamental loop defined by non-tree bar `r`: `r - b + a`. -/
theorem k5_fundamentalLoop_r (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordR).1 =
      k5BarChain R .r - k5BarChain R .b + k5BarChain R .a := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordR, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have her : e ≠ .r := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

/-- Fundamental loop defined by non-tree bar `x`: `x - w + a`. -/
theorem k5_fundamentalLoop_x (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordX).1 =
      k5BarChain R .x - k5BarChain R .w + k5BarChain R .a := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordX, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hex : e ≠ .x := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

/-- Fundamental loop defined by non-tree bar `y`: `y - w + b`. -/
theorem k5_fundamentalLoop_y (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordY).1 =
      k5BarChain R .y - k5BarChain R .w + k5BarChain R .b := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordY, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hey : e ≠ .y := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

/-- Fundamental loop defined by non-tree bar `z`: `z - w + c`. -/
theorem k5_fundamentalLoop_z (R : Type*) [Ring R] :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest R k5ChordZ).1 =
      k5BarChain R .z - k5BarChain R .w + k5BarChain R .c := by
  symm
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, k5BarChain_def, frameBoundary_single,
      k5Orientation_head, k5Orientation_tail, k5Head, k5Tail]
    abel
  · simp [k5ChordZ, k5BarChain_apply]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have hez : e ≠ .z := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ k5TreeBarSet := by simpa [k5SpanningTree_def, k5Graph_def] using heT
    cases e <;> simp_all [k5TreeBarSet_def, k5BarChain_apply]

private theorem k5_fundamentalLoop_int_apply_ne_zero_iff
    (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) (bar : K5Bar) :
    (fundamentalLoop k5Orientation k5SpanningTree_isSpanningTree.isSpanningForest ℤ c).1
        ⟨bar, by simp [k5Graph_def]⟩ ≠ 0 ↔
      (c = k5ChordP ∧ (bar = .p ∨ bar = .c ∨ bar = .b)) ∨
      (c = k5ChordQ ∧ (bar = .q ∨ bar = .a ∨ bar = .c)) ∨
      (c = k5ChordR ∧ (bar = .r ∨ bar = .b ∨ bar = .a)) ∨
      (c = k5ChordX ∧ (bar = .x ∨ bar = .w ∨ bar = .a)) ∨
      (c = k5ChordY ∧ (bar = .y ∨ bar = .w ∨ bar = .b)) ∨
      (c = k5ChordZ ∧ (bar = .z ∨ bar = .w ∨ bar = .c)) := by
  have hc : c ∈ (Finset.univ : Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :=
    Finset.mem_univ c
  have huniv : (Finset.univ : Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) =
      {k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY, k5ChordZ} := by decide
  rw [huniv] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [k5_fundamentalLoop_p]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide
  · rw [k5_fundamentalLoop_q]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide
  · rw [k5_fundamentalLoop_r]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide
  · rw [k5_fundamentalLoop_x]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide
  · rw [k5_fundamentalLoop_y]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide
  · rw [k5_fundamentalLoop_z]
    cases bar <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply] <;> decide

/-- **Three-loop adjacency at every tree spoke of $K_5$**: each spanning-tree bar
`t ∈ {.a, .b, .c, .w}` belongs to the support of exactly 3 of the 6 fundamental basis loops
(`{q, r, x}` for `a`, `{p, r, y}` for `b`, `{p, q, z}` for `c`, and `{x, y, z}` for `w`). -/
theorem k5_natCard_fundamentalLoops_containing_treeBar (t : K5Bar) (ht : t ∈ k5TreeBarSet) :
    Nat.card {c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} //
      ⟨t, by simp [k5Graph_def]⟩ ∈
        (fundamentalLoop k5Orientation
          k5SpanningTree_isSpanningTree.isSpanningForest ℤ c).1.support} = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} ↦
        ⟨t, by simp [k5Graph_def]⟩ ∈
          (fundamentalLoop k5Orientation
            k5SpanningTree_isSpanningTree.isSpanningForest ℤ c).1.support) =
      Finset.univ.filter (fun c ↦
        (c = k5ChordP ∧ (t = .p ∨ t = .c ∨ t = .b)) ∨
        (c = k5ChordQ ∧ (t = .q ∨ t = .a ∨ t = .c)) ∨
        (c = k5ChordR ∧ (t = .r ∨ t = .b ∨ t = .a)) ∨
        (c = k5ChordX ∧ (t = .x ∨ t = .w ∨ t = .a)) ∨
        (c = k5ChordY ∧ (t = .y ∨ t = .w ∨ t = .b)) ∨
        (c = k5ChordZ ∧ (t = .z ∨ t = .w ∨ t = .c))) := by
    ext c
    simp [Finsupp.mem_support_iff, k5_fundamentalLoop_int_apply_ne_zero_iff]
  rw [hfilter]
  rw [k5TreeBarSet_def] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

/-- The 5-node, 10-bar $K_5$ rigid-jointed frame has a 36-dimensional self-stress space
(`6 * (10 - 5 + 1) = 36`). -/
theorem k5_finrank_rigidFrameSelfStress (pos : k5Graph.vertexSet → (Fin 3 → ℝ)) :
    Module.finrank ℝ (RigidFrameSelfStress pos k5Orientation) = 36 := by
  have hV : Finite V(k5Graph) := by rw [k5Graph_def, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(k5Graph) := by rw [k5Graph_def, edgeSet_ofEndpoints]; infer_instance
  rw [@finrank_rigidFrameSelfStress_eq_of_connected _ _ _ hV hE k5Graph_connected pos
    k5Orientation, k5_ncard_edgeSet, k5_ncard_vertexSet]

private theorem k5_wrench_eq_six_chord_sum (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (s : RigidFrameSelfStress pos k5Orientation) (bar : K5Bar) :
    let cut := rigidFrameSelfStressCutEquiv pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) s
    let b : k5Graph.edgeSet := ⟨bar, by simp [k5Graph_def]⟩
    (s.1.force b, totalMomentTail pos k5Orientation s.1 b) =
      wrenchBivectorEquiv
        ((k5BarChain ℝ .p - k5BarChain ℝ .c + k5BarChain ℝ .b) b • cut k5ChordP +
         (k5BarChain ℝ .q - k5BarChain ℝ .a + k5BarChain ℝ .c) b • cut k5ChordQ +
         (k5BarChain ℝ .r - k5BarChain ℝ .b + k5BarChain ℝ .a) b • cut k5ChordR +
         (k5BarChain ℝ .x - k5BarChain ℝ .w + k5BarChain ℝ .a) b • cut k5ChordX +
         (k5BarChain ℝ .y - k5BarChain ℝ .w + k5BarChain ℝ .b) b • cut k5ChordY +
         (k5BarChain ℝ .z - k5BarChain ℝ .w + k5BarChain ℝ .c) b • cut k5ChordZ) := by
  intro cut b
  have hF : Finite {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} := inferInstance
  rw [@rigidFrameSelfStress_wrench_eq_sum_cutBivector _ _ _ pos k5Orientation _
    k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) hF s b]
  congr 1
  have huniv : (Finset.univ : Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) =
      {k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY, k5ChordZ} := by decide
  have hinst : @Finset.univ _
      (Fintype.ofFinite {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) =
      ({k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY, k5ChordZ} :
        Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) := by
    rw [Subsingleton.elim (Fintype.ofFinite _) inferInstance]
    exact huniv
  rw [hinst, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [signedFundamentalLoop_def, Units.val_one, one_smul,
    k5_fundamentalLoop_p, k5_fundamentalLoop_q, k5_fundamentalLoop_r,
    k5_fundamentalLoop_x, k5_fundamentalLoop_y, k5_fundamentalLoop_z]
  abel

/-- **Tree-bar wrench superposition on spoke `a`**: with unit positive-face signs `σ = 1`, the
wrench on tree bar `a` equals `wrenchBivectorEquiv (-cut Q + cut R + cut X)`, matching
$A = -Q + R + X$ verbatim. -/
theorem k5_wrench_treeBar_a (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (s : RigidFrameSelfStress pos k5Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) s
    (s.1.force ⟨.a, by simp [k5Graph_def]⟩,
      totalMomentTail pos k5Orientation s.1 ⟨.a, by simp [k5Graph_def]⟩) =
      wrenchBivectorEquiv (-cut k5ChordQ + cut k5ChordR + cut k5ChordX) := by
  intro cut
  rw [k5_wrench_eq_six_chord_sum pos s .a]
  congr 1
  simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply, reduceCtorEq, ↓reduceIte,
    sub_self, add_zero, zero_sub, zero_add, zero_smul, neg_one_smul, one_smul]
  abel

/-- **Tree-bar wrench superposition on spoke `b`**: with unit positive-face signs `σ = 1`, the
wrench on tree bar `b` equals `wrenchBivectorEquiv (cut P + cut Y - cut R)`, matching
$B = P + Y - R$ verbatim. -/
theorem k5_wrench_treeBar_b (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (s : RigidFrameSelfStress pos k5Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) s
    (s.1.force ⟨.b, by simp [k5Graph_def]⟩,
      totalMomentTail pos k5Orientation s.1 ⟨.b, by simp [k5Graph_def]⟩) =
      wrenchBivectorEquiv (cut k5ChordP + cut k5ChordY - cut k5ChordR) := by
  intro cut
  rw [k5_wrench_eq_six_chord_sum pos s .b]
  congr 1
  simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply, reduceCtorEq, ↓reduceIte,
    sub_self, add_zero, zero_sub, zero_add, zero_smul, neg_one_smul, one_smul]
  abel

/-- **Tree-bar wrench superposition on spoke `c`**: with unit positive-face signs `σ = 1`, the
wrench on tree bar `c` equals `wrenchBivectorEquiv (-cut P + cut Q + cut Z)`. -/
theorem k5_wrench_treeBar_c (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (s : RigidFrameSelfStress pos k5Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) s
    (s.1.force ⟨.c, by simp [k5Graph_def]⟩,
      totalMomentTail pos k5Orientation s.1 ⟨.c, by simp [k5Graph_def]⟩) =
      wrenchBivectorEquiv (-cut k5ChordP + cut k5ChordQ + cut k5ChordZ) := by
  intro cut
  rw [k5_wrench_eq_six_chord_sum pos s .c]
  congr 1
  simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply, reduceCtorEq, ↓reduceIte,
    sub_self, add_zero, zero_sub, zero_add, zero_smul, neg_one_smul, one_smul]
  abel

/-- **Tree-bar wrench superposition on spoke `w`**: with unit positive-face signs `σ = 1`, the
wrench on tree bar `w` equals `wrenchBivectorEquiv (-cut X - cut Y - cut Z)`. -/
theorem k5_wrench_treeBar_w (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (s : RigidFrameSelfStress pos k5Orientation) :
    let cut := rigidFrameSelfStressCutEquiv pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) s
    (s.1.force ⟨.w, by simp [k5Graph_def]⟩,
      totalMomentTail pos k5Orientation s.1 ⟨.w, by simp [k5Graph_def]⟩) =
      wrenchBivectorEquiv (-cut k5ChordX - cut k5ChordY - cut k5ChordZ) := by
  intro cut
  rw [k5_wrench_eq_six_chord_sum pos s .w]
  congr 1
  simp only [Finsupp.sub_apply, Finsupp.add_apply, k5BarChain_apply, reduceCtorEq, ↓reduceIte,
    sub_self, add_zero, zero_sub, zero_add, zero_smul, neg_one_smul]
  abel

end K5GraphAndHomology

end Papers.arxiv_2603_12093
