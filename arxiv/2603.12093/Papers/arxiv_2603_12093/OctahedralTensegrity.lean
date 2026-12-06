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

import Mathlib.Tactic.FinCases

/-!
# The Octahedral Three-Prism Tensegrity and Its 4D Legendre Reciprocal Loops

This module formalizes the octahedral three-prism tensegrity benchmark, its 42-dimensional
rigid-frame self-stress space, its 1-dimensional purely axial tensegrity self-stress on the unit
cylinder, and the 9-node Legendre dual arising from Zero-Bar coning under standard Lean axioms,
following Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology
of loops* (`arXiv:2603.12093`). The zero-area bow-tie quads, 5-faced equilibrium pyramid closure
across all six joints, and purely 3D (`h = 0`) impossibility (`ZeroQuadAndImpossibility`,
`prismZeroQuad*`, `prism_pyramid_bivector_sum_eq_zero`,
`prism_no_3D_dual_polygons_for_axialSelfStress`) are formalized in
`Papers/arxiv_2603_12093/OctahedralDualFaces.lean`.

1. **Octahedral three-prism graph, spanning tree, and 42D rigid self-stress space**: `PrismNode`,
   `PrismBar`, `prismGraph`, `prismOrientation`, the 5-bar spanning tree `prismSpanningTree`
   (`{BE, AB, BC, DE, EF}`), the 7 non-tree chords and tree-bar wrench superposition on bar `ab`,
   and `prism_finrank_rigidFrameSelfStress = 42`.
2. **Unit-cylinder geometry and 1D axial uniqueness**: `prismPos` placing all 6 joints on the unit
   cylinder `x ^ 2 + y ^ 2 = 1` at `z = ±1/2` with a `30°` twist, `prism_isFourValent`, the
   explicit tensegrity self-stress `prismAxialWitness` (`+1` on horizontal triangles, `+√3` on
   vertical cables, `-√3` on compression struts), and `prism_finrank_axialSelfStress = 1`.
3. **Zero-Bar coning, 9-node Legendre dual, and origin-intercept analysis**: `PrismDualNode`,
   `prismDualGrad` (6 nodes on the unit cylinder at `z = ±1/2` and 3 nodes on the `z`-axis),
   `prismDualPhi`, exact Legendre incidence `g ⬝ᵥ x - φ = f` on all 8 interior coned tetrahedra,
   equivalence `g_ext ⬝ᵥ prismPos v - φ_ext = 1 / 4 ↔ φ_ext = -1 / 4` at the origin node `ext`,
   4D Legendre reciprocity across all 12 bar dual triangles `prismBarDualTriangle (-1 / 4) bar`,
   and nonzero internal moment for `φ_ext = -1`.

## Main declarations

* `Papers.arxiv_2603_12093.PrismNode`, `Papers.arxiv_2603_12093.PrismBar`,
  `Papers.arxiv_2603_12093.prismGraph`, `Papers.arxiv_2603_12093.prismOrientation`,
  `Papers.arxiv_2603_12093.prismSpanningTree`,
  `Papers.arxiv_2603_12093.prism_finrank_rigidFrameSelfStress`
* `Papers.arxiv_2603_12093.prismPos`, `Papers.arxiv_2603_12093.prismPos_on_unitCylinder`,
  `Papers.arxiv_2603_12093.prism_isFourValent`, `Papers.arxiv_2603_12093.prismAxialWitness`,
  `Papers.arxiv_2603_12093.prism_finrank_axialSelfStress`
* `Papers.arxiv_2603_12093.PrismDualNode`, `Papers.arxiv_2603_12093.prismDualGrad`,
  `Papers.arxiv_2603_12093.prismDualGrad_geometry`, `Papers.arxiv_2603_12093.prismDualPhi`,
  `Papers.arxiv_2603_12093.prismDualLift4D`, `Papers.arxiv_2603_12093.prismBarDualTriangle`,
  `Papers.arxiv_2603_12093.prismDual_ext_legendre_iff`,
  `Papers.arxiv_2603_12093.prismDual_ext_legendre_unique`,
  `Papers.arxiv_2603_12093.prism_legendreOrigin_ne_neg_one`,
  `Papers.arxiv_2603_12093.prismBarDualTriangle_reciprocity_neg_quarter`,
  `Papers.arxiv_2603_12093.prismBarDualTriangle_ab_internalMoment_ne_zero_of_neg_one`

## Source correspondence

Source file: `main.tex` (§3.2.1, lines 255–334, Figs. 7–10):

* Spanning tree `{BE, BA, BC, ED, EF}`, 7 non-tree cuts, and `7 × 6 = 42` rigid-frame self-stresses
  (lines 281–283, Fig. 9b): `prismSpanningTree`, `prismSpanningTree_isSpanningTree`,
  `prism_natCard_chords`, `prism_finrank_rigidFrameSelfStress`, `prism_wrench_treeBar_ab`.
* Valence-4 no-three-coplanar axial uniqueness on the three-prism tensegrity (line 283):
  `prismPos`, `prism_isFourValent`, `prismAxialWitness`, `prism_finrank_axialSelfStress`.
* Unit-cylinder Zero-Bar coning (`r = 1`, `z = ±0.5`, `f = 0.25` at the 6 nodes, `f(0) = 0`) and
  9-node Legendre dual (lines 300–301, Figs. 7–10): `PrismDualNode`, `prismDualGrad`,
  `prismDualGrad_geometry`, `prismDualPhi`, `prismDual_interior_legendre_origin`,
  `prismDual_interior_legendre_face`, `prismDual_ext_legendre_unique`, `prismBarDualTriangle`,
  `prismBarDualTriangle_reciprocity_neg_quarter`.
* Ghost bow-tie quads, 5-faced pyramid closure, and purely 3D impossibility
  (`ZeroQuadsAndPyramids`, `Impossibility3D`: `prismZeroQuad*`,
  `prism_pyramid_bivector_sum_eq_zero`, and `prism_no_3D_dual_polygons_for_axialSelfStress`) in
  `Papers/arxiv_2603_12093/OctahedralDualFaces.lean`.

## Formalization Notes

* In `arXiv:2603.12093v1`, §3.2.1, parenthetical aside on lines 300–301, for the unit-cylinder
  configuration (`x ^ 2 + y ^ 2 = 1`, `z = ±0.5`) with primal stress function `f = 0.25` at all six
  structural nodes and `f = 0` at the origin coning pole, the text states that the dual stress
  function `φ` vanishes at the eight interior-tetrahedron dual nodes and takes the value `φ = -1`
  at the origin dual node (`g = 0`, dual to the exterior cell where `f = 0.25` on the six outer
  vertices). Under the Legendre relation `g ⬝ x - φ = f` at `g = 0` and `f = 0.25`, the unique
  consistent intercept at the origin dual node is `φ = -0.25` (`-1 / 4`), verified in
  `prismDual_ext_legendre_iff`, `prismDual_ext_legendre_unique`, and
  `prismBarDualTriangle_reciprocity_neg_quarter`, whereas
  `φ = -1` gives `0 - (-1) = 1 ≠ 1 / 4` (`prism_legendreOrigin_ne_neg_one`) and produces a nonzero
  internal bending/torsional moment at joint `A` on bar `ab`
  (`prismBarDualTriangle_ab_internalMoment_ne_zero_of_neg_one`).
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. Octahedral Three-Prism Graph, Spanning Tree, and 42D Rigid Self-Stress Space -/

section PrismTopology

/-- The 6 vertices `{A, B, C}` (upper triangle) and `{D, E, F}` (lower triangle) of the octahedral
three-prism tensegrity. -/
inductive PrismNode : Type
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

instance : Fintype PrismNode where
  elems := ⟨([.A, .B, .C, .D, .E, .F] : List PrismNode), by decide⟩
  complete u := by cases u <;> simp

/-- The 12 bars of the octahedral three-prism tensegrity:
* 3 upper triangle cables (`ab, bc, ca`),
* 3 lower triangle cables (`de, ef, fd`),
* 3 near-vertical tension cables (`ad, be, cf`),
* 3 diagonal compression struts (`ae, bf, cd`). -/
inductive PrismBar : Type
  | ab | bc | ca | de | ef | fd | ad | be | cf | ae | bf | cd
  deriving DecidableEq, Repr

instance : Fintype PrismBar where
  elems := ⟨([.ab, .bc, .ca, .de, .ef, .fd, .ad, .be, .cf, .ae, .bf, .cd] : List PrismBar),
    by decide⟩
  complete bar := by cases bar <;> simp

/-- Tail node of each bar in `prismGraph`. -/
@[expose] def prismTail : PrismBar → PrismNode
  | .ab => .A | .bc => .B | .ca => .C
  | .de => .D | .ef => .E | .fd => .F
  | .ad => .A | .be => .B | .cf => .C
  | .ae => .A | .bf => .B | .cd => .C

/-- Head node of each bar in `prismGraph`. -/
@[expose] def prismHead : PrismBar → PrismNode
  | .ab => .B | .bc => .C | .ca => .A
  | .de => .E | .ef => .F | .fd => .D
  | .ad => .D | .be => .E | .cf => .F
  | .ae => .E | .bf => .F | .cd => .D

/-- The 6-node, 12-bar octahedral three-prism tensegrity multigraph. -/
@[expose] def prismGraph : Graph PrismNode PrismBar :=
  ofEndpoints prismTail prismHead

instance : Fintype prismGraph.vertexSet :=
  Fintype.ofEquiv PrismNode
    { toFun := fun u ↦ ⟨u, Set.mem_univ _⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : Fintype prismGraph.edgeSet :=
  Fintype.ofEquiv PrismBar
    { toFun := fun bar ↦ ⟨bar, Set.mem_univ _⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical bar orientation on `prismGraph`. -/
@[expose] def prismOrientation : prismGraph.Orientation :=
  canonicalOrientation prismTail prismHead

@[simp, grind =]
theorem prismOrientation_tail (e : prismGraph.edgeSet) :
    prismOrientation.tail e = ⟨prismTail e.1, Set.mem_univ _⟩ := rfl

@[simp, grind =]
theorem prismOrientation_head (e : prismGraph.edgeSet) :
    prismOrientation.head e = ⟨prismHead e.1, Set.mem_univ _⟩ := rfl

/-- Helper embedding a `PrismBar` as a bar-chain generator over `R` in `C₁(prismGraph; R)`. -/
noncomputable def prismBarChain (R : Type*) [Ring R] (e : PrismBar) :
    edgeChainGroup prismGraph R :=
  Finsupp.single ⟨e, Set.mem_univ e⟩ 1

@[simp, grind =]
theorem prismBarChain_apply (R : Type*) [Ring R] (e : PrismBar) (f : prismGraph.edgeSet) :
    prismBarChain R e f = if f.1 = e then 1 else 0 := by
  rw [prismBarChain, Finsupp.single_apply]
  by_cases h : f.1 = e
  · have : (⟨e, Set.mem_univ e⟩ : prismGraph.edgeSet) = f := Subtype.ext h.symm
    simp [this, h]
  · have : (⟨e, Set.mem_univ e⟩ : prismGraph.edgeSet) ≠ f :=
      fun hf ↦ h (congrArg Subtype.val hf).symm
    simp [this, h]

/-- The 5-bar spanning tree edge set `{be, ab, bc, de, ef}` of `prismGraph`. -/
@[expose] def prismTreeBarSet : Set PrismBar := {.be, .ab, .bc, .de, .ef}

/-- The 5-bar spanning tree subgraph `prismSpanningTree` of `prismGraph`. -/
@[expose] def prismSpanningTree : Graph PrismNode PrismBar :=
  prismGraph.restrict prismTreeBarSet

/-- `prismGraph` has 6 vertices. -/
theorem prism_ncard_vertexSet : V(prismGraph).ncard = 6 := by
  change (Set.univ : Set PrismNode).ncard = 6
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `prismGraph` has 12 bars. -/
theorem prism_ncard_edgeSet : E(prismGraph).ncard = 12 := by
  change (Set.univ : Set PrismBar).ncard = 12
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `prismSpanningTree` has 5 bars (`6 - 1 = 5`). -/
theorem prism_ncard_spanningTree_edgeSet : E(prismSpanningTree).ncard = 5 := by
  have heq : E(prismSpanningTree) =
      (({.be, .ab, .bc, .de, .ef} : Finset PrismBar) : Set PrismBar) := by
    ext e; simp [prismSpanningTree, prismGraph, prismTreeBarSet]
  rw [heq, Set.ncard_coe_finset]; decide

/-- `prismSpanningTree` is connected across all 6 nodes. -/
theorem prismSpanningTree_connected : prismSpanningTree.Connected := by
  have hlink : ∀ e ∈ prismTreeBarSet, prismSpanningTree.IsLink e (prismTail e) (prismHead e) :=
    fun e he ↦ ⟨he, ofEndpoints_isLink_self prismTail prismHead e⟩
  have hreach_from_B : ∀ u : PrismNode, prismSpanningTree.Reachable .B u := by
    have hab := (hlink .ab (by simp [prismTreeBarSet])).symm.reachable
    have hbc := (hlink .bc (by simp [prismTreeBarSet])).reachable
    have hbe := (hlink .be (by simp [prismTreeBarSet])).reachable
    have hde := (hlink .de (by simp [prismTreeBarSet])).symm.reachable
    have hef := (hlink .ef (by simp [prismTreeBarSet])).reachable
    intro u; cases u with
    | A => exact hab
    | B => exact Graph.Reachable.refl (by simp [prismSpanningTree, prismGraph])
    | C => exact hbc
    | D => exact hbe.trans hde
    | E => exact hbe
    | F => exact hbe.trans hef
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.B, by simp [prismSpanningTree, prismGraph]⟩,
    fun u v _ _ ↦ (hreach_from_B u).symm.trans (hreach_from_B v)⟩

/-- `prismSpanningTree` is a spanning tree of `prismGraph`. -/
theorem prismSpanningTree_isSpanningTree : prismSpanningTree.IsSpanningTree prismGraph := by
  have hV : Finite V(prismSpanningTree) := by
    rw [prismSpanningTree, Graph.vertexSet_restrict, prismGraph, vertexSet_ofEndpoints]
    infer_instance
  have hE : Finite E(prismSpanningTree) := Set.toFinite E(prismSpanningTree)
  rw [Graph.isSpanningTree_def]
  refine ⟨prismGraph.restrict_isSpanningSubgraph prismTreeBarSet, ?_⟩
  rw [@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hV hE]
  refine ⟨prismSpanningTree_connected, ?_⟩
  have hv : V(prismSpanningTree).ncard = 6 := by
    simpa [prismSpanningTree] using prism_ncard_vertexSet
  rw [hv, prism_ncard_spanningTree_edgeSet]

/-- `prismGraph` is connected. -/
theorem prismGraph_connected : prismGraph.Connected :=
  prismSpanningTree_isSpanningTree.connected

/-- There are `12 - 6 + 1 = 7` non-tree chords outside `prismSpanningTree`. -/
theorem prism_natCard_chords :
    Nat.card {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} = 7 := by
  have hV : Finite V(prismGraph) := by rw [prismGraph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(prismGraph) := by rw [prismGraph, edgeSet_ofEndpoints]; infer_instance
  rw [@natCard_chordEdge_eq_of_isSpanningTree _ _ _ _ hV hE prismSpanningTree_isSpanningTree,
    prism_ncard_edgeSet, prism_ncard_vertexSet]

/-- When treated as a rigid-jointed 3D frame, the octahedral three-prism has a
`6 * (12 - 6 + 1) = 42`-dimensional space of states of self-stress. -/
theorem prism_finrank_rigidFrameSelfStress (pos : prismGraph.vertexSet → (Fin 3 → ℝ)) :
    Module.finrank ℝ (RigidFrameSelfStress pos prismOrientation) = 42 := by
  have hV : Finite V(prismGraph) := by rw [prismGraph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(prismGraph) := by rw [prismGraph, edgeSet_ofEndpoints]; infer_instance
  rw [@finrank_rigidFrameSelfStress_eq_of_connected _ _ _ hV hE prismGraph_connected pos
    prismOrientation, prism_ncard_edgeSet, prism_ncard_vertexSet]

/-- Non-tree chord `ca` relative to `prismSpanningTree`. -/
@[expose] def prismChordCA : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.ca, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `fd` relative to `prismSpanningTree`. -/
@[expose] def prismChordFD : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.fd, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `ad` relative to `prismSpanningTree`. -/
@[expose] def prismChordAD : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.ad, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `cf` relative to `prismSpanningTree`. -/
@[expose] def prismChordCF : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.cf, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `ae` relative to `prismSpanningTree`. -/
@[expose] def prismChordAE : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.ae, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `bf` relative to `prismSpanningTree`. -/
@[expose] def prismChordBF : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.bf, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

/-- Non-tree chord `cd` relative to `prismSpanningTree`. -/
@[expose] def prismChordCD : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} :=
  ⟨⟨.cd, Set.mem_univ _⟩, by simp [prismSpanningTree, prismGraph, prismTreeBarSet]⟩

instance : Fintype {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} where
  elems := ⟨([prismChordCA, prismChordFD, prismChordAD, prismChordCF, prismChordAE,
    prismChordBF, prismChordCD] :
    List {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}), by decide⟩
  complete := by
    rintro ⟨⟨e, _⟩, heT⟩
    have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
    cases e <;> simp_all [prismTreeBarSet, prismChordCA, prismChordFD, prismChordAD,
      prismChordCF, prismChordAE, prismChordBF, prismChordCD, Subtype.ext_iff]

/-- Fundamental loop of chord `ca`: `ca + ab + bc`. -/
theorem prism_fundamentalLoop_ca (R : Type*) [Ring R] :
    (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
      R prismChordCA).1 = prismBarChain R .ca + prismBarChain R .ab + prismBarChain R .bc := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_add, prismBarChain, frameBoundary_single,
      prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
  · simp [prismChordCA]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have he_ca : e ≠ .ca := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
    cases e <;> simp_all [prismTreeBarSet]

/-- Fundamental loop of chord `ad`: `ad + de - be - ab`. -/
theorem prism_fundamentalLoop_ad (R : Type*) [Ring R] :
    (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
      R prismChordAD).1 =
      prismBarChain R .ad + prismBarChain R .de - prismBarChain R .be - prismBarChain R .ab := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, map_add, prismBarChain, frameBoundary_single,
      prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
  · simp [prismChordAD]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have he_ad : e ≠ .ad := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
    cases e <;> simp_all [prismTreeBarSet]

/-- Fundamental loop of chord `ae`: `ae - be - ab`. -/
theorem prism_fundamentalLoop_ae (R : Type*) [Ring R] :
    (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
      R prismChordAE).1 = prismBarChain R .ae - prismBarChain R .be - prismBarChain R .ab := by
  symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
  · rw [mem_loopCycleSubmodule_iff]
    simp only [map_sub, prismBarChain, frameBoundary_single,
      prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
  · simp [prismChordAE]
  · rintro ⟨⟨e, _⟩, heT⟩ hne
    have he_ae : e ≠ .ae := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
    cases e <;> simp_all [prismTreeBarSet]

private theorem prism_fundamentalLoop_other_apply_ab (R : Type*) [Ring R]
    {c : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}}
    (hc : c = prismChordFD ∨ c = prismChordCF ∨ c = prismChordBF ∨ c = prismChordCD) :
    (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest R c).1
      ⟨.ab, Set.mem_univ _⟩ = 0 := by
  rcases hc with rfl | rfl | rfl | rfl
  · have hfd : (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
        R prismChordFD).1 = prismBarChain R .fd + prismBarChain R .de + prismBarChain R .ef := by
      symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
      · rw [mem_loopCycleSubmodule_iff]
        simp only [map_add, prismBarChain, frameBoundary_single,
          prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
      · simp [prismChordFD]
      · rintro ⟨⟨e, _⟩, heT⟩ hne
        have he_fd : e ≠ .fd := fun h ↦ hne (Subtype.ext (Subtype.ext h))
        have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
        cases e <;> simp_all [prismTreeBarSet]
    rw [hfd]; simp
  · have hcf : (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
        R prismChordCF).1 =
        prismBarChain R .cf - prismBarChain R .ef - prismBarChain R .be + prismBarChain R .bc := by
      symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
      · rw [mem_loopCycleSubmodule_iff]
        simp only [map_sub, map_add, prismBarChain, frameBoundary_single,
          prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
      · simp [prismChordCF]
      · rintro ⟨⟨e, _⟩, heT⟩ hne
        have he_cf : e ≠ .cf := fun h ↦ hne (Subtype.ext (Subtype.ext h))
        have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
        cases e <;> simp_all [prismTreeBarSet]
    rw [hcf]; simp
  · have hbf : (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
        R prismChordBF).1 = prismBarChain R .bf - prismBarChain R .ef - prismBarChain R .be := by
      symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
      · rw [mem_loopCycleSubmodule_iff]
        simp only [map_sub, prismBarChain, frameBoundary_single,
          prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
      · simp [prismChordBF]
      · rintro ⟨⟨e, _⟩, heT⟩ hne
        have he_bf : e ≠ .bf := fun h ↦ hne (Subtype.ext (Subtype.ext h))
        have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
        cases e <;> simp_all [prismTreeBarSet]
    rw [hbf]; simp
  · have hcd : (fundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
        R prismChordCD).1 =
        prismBarChain R .cd + prismBarChain R .de - prismBarChain R .be + prismBarChain R .bc := by
      symm; rw [fundamentalLoop_mem_iff_unique]; refine ⟨?_, ?_, ?_⟩
      · rw [mem_loopCycleSubmodule_iff]
        simp only [map_sub, map_add, prismBarChain, frameBoundary_single,
          prismOrientation_head, prismOrientation_tail, prismHead, prismTail]; abel
      · simp [prismChordCD]
      · rintro ⟨⟨e, _⟩, heT⟩ hne
        have he_cd : e ≠ .cd := fun h ↦ hne (Subtype.ext (Subtype.ext h))
        have he_not : e ∉ prismTreeBarSet := by simpa [prismSpanningTree, prismGraph] using heT
        cases e <;> simp_all [prismTreeBarSet]
    rw [hcd]; simp

/-- On spanning-tree bar `ab`, the wrench `(force, totalMomentTail)` of any rigid-frame self-stress
is the homological combination `cut(ca) - cut(ad) - cut(ae)` of the three non-tree cut bivectors
whose fundamental loops traverse `ab`. -/
theorem prism_wrench_treeBar_ab (pos : prismGraph.vertexSet → (Fin 3 → ℝ))
    (σ : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} → ℤˣ)
    (s : RigidFrameSelfStress pos prismOrientation) :
    let cut := rigidFrameSelfStressCutEquiv pos prismOrientation
      prismSpanningTree_isSpanningTree.isSpanningForest σ s
    (s.1.force ⟨.ab, Set.mem_univ _⟩,
      totalMomentTail pos prismOrientation s.1 ⟨.ab, Set.mem_univ _⟩) =
      wrenchBivectorEquiv
        ((σ prismChordCA : ℤ) • cut prismChordCA -
          (σ prismChordAD : ℤ) • cut prismChordAD -
          (σ prismChordAE : ℤ) • cut prismChordAE) := by
  intro cut
  have hF : Finite {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)} := inferInstance
  rw [@rigidFrameSelfStress_wrench_eq_sum_cutBivector _ _ _ pos prismOrientation _
    prismSpanningTree_isSpanningTree.isSpanningForest σ hF s ⟨.ab, Set.mem_univ _⟩]
  congr 1
  have huniv : (Finset.univ : Finset {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}) =
      {prismChordCA, prismChordFD, prismChordAD, prismChordCF, prismChordAE,
        prismChordBF, prismChordCD} := by decide
  have hinst : @Finset.univ _
      (Fintype.ofFinite {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}) =
      ({prismChordCA, prismChordFD, prismChordAD, prismChordCF, prismChordAE,
        prismChordBF, prismChordCD} :
        Finset {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}) := by
    rw [Subsingleton.elim (Fintype.ofFinite _) inferInstance]
    exact huniv
  have hca : (signedFundamentalLoop prismOrientation
      prismSpanningTree_isSpanningTree.isSpanningForest ℝ σ prismChordCA).1
      ⟨.ab, Set.mem_univ _⟩ = ((σ prismChordCA : ℤ) : ℝ) := by
    rw [signedFundamentalLoop_def, Submodule.coe_smul_of_tower, Finsupp.smul_apply,
      prism_fundamentalLoop_ca]
    simp
  have had : (signedFundamentalLoop prismOrientation
      prismSpanningTree_isSpanningTree.isSpanningForest ℝ σ prismChordAD).1
      ⟨.ab, Set.mem_univ _⟩ = -((σ prismChordAD : ℤ) : ℝ) := by
    rw [signedFundamentalLoop_def, Submodule.coe_smul_of_tower, Finsupp.smul_apply,
      prism_fundamentalLoop_ad]
    simp
  have hae : (signedFundamentalLoop prismOrientation
      prismSpanningTree_isSpanningTree.isSpanningForest ℝ σ prismChordAE).1
      ⟨.ab, Set.mem_univ _⟩ = -((σ prismChordAE : ℤ) : ℝ) := by
    rw [signedFundamentalLoop_def, Submodule.coe_smul_of_tower, Finsupp.smul_apply,
      prism_fundamentalLoop_ae]
    simp
  have hother : ∀ {c : {e : prismGraph.edgeSet // e.1 ∉ E(prismSpanningTree)}},
      (c = prismChordFD ∨ c = prismChordCF ∨ c = prismChordBF ∨ c = prismChordCD) →
      (signedFundamentalLoop prismOrientation prismSpanningTree_isSpanningTree.isSpanningForest
        ℝ σ c).1 ⟨.ab, Set.mem_univ _⟩ = 0 := by
    intro c hc
    rw [signedFundamentalLoop_def, Submodule.coe_smul_of_tower, Finsupp.smul_apply,
      prism_fundamentalLoop_other_apply_ab ℝ hc, smul_zero]
  rw [hinst]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hca, had, hae,
    hother (Or.inl rfl), hother (Or.inr (Or.inl rfl)),
    hother (Or.inr (Or.inr (Or.inl rfl))), hother (Or.inr (Or.inr (Or.inr rfl)))]
  simp only [zero_smul, neg_smul, Int.cast_smul_eq_zsmul]
  abel

end PrismTopology

/-! ### 2. Unit-Cylinder Geometry (`r = 1`, `z = ±1/2`, `30°` Twist) and 1D Axial Uniqueness -/

section UnitCylinderGeometry

/-- Exact unit-cylinder 3D tensegrity geometry (`x ^ 2 + y ^ 2 = 1`, `z = ±1/2`, `30°` twist
between upper equilateral triangle `ABC` and lower equilateral triangle `DEF`). -/
@[expose] noncomputable def prismPos : prismGraph.vertexSet → (Fin 3 → ℝ)
  | ⟨.A, _⟩ => ![1, 0, 1 / 2]
  | ⟨.B, _⟩ => ![-1 / 2, Real.sqrt 3 / 2, 1 / 2]
  | ⟨.C, _⟩ => ![-1 / 2, -Real.sqrt 3 / 2, 1 / 2]
  | ⟨.D, _⟩ => ![Real.sqrt 3 / 2, 1 / 2, -1 / 2]
  | ⟨.E, _⟩ => ![-Real.sqrt 3 / 2, 1 / 2, -1 / 2]
  | ⟨.F, _⟩ => ![0, -1, -1 / 2]

@[simp, grind =]
theorem prismPos_A (h : PrismNode.A ∈ V(prismGraph)) :
    prismPos ⟨.A, h⟩ = ![1, 0, 1 / 2] := rfl

@[simp, grind =]
theorem prismPos_B (h : PrismNode.B ∈ V(prismGraph)) :
    prismPos ⟨.B, h⟩ = ![-1 / 2, Real.sqrt 3 / 2, 1 / 2] := rfl

@[simp, grind =]
theorem prismPos_C (h : PrismNode.C ∈ V(prismGraph)) :
    prismPos ⟨.C, h⟩ = ![-1 / 2, -Real.sqrt 3 / 2, 1 / 2] := rfl

@[simp, grind =]
theorem prismPos_D (h : PrismNode.D ∈ V(prismGraph)) :
    prismPos ⟨.D, h⟩ = ![Real.sqrt 3 / 2, 1 / 2, -1 / 2] := rfl

@[simp, grind =]
theorem prismPos_E (h : PrismNode.E ∈ V(prismGraph)) :
    prismPos ⟨.E, h⟩ = ![-Real.sqrt 3 / 2, 1 / 2, -1 / 2] := rfl

@[simp, grind =]
theorem prismPos_F (h : PrismNode.F ∈ V(prismGraph)) :
    prismPos ⟨.F, h⟩ = ![0, -1, -1 / 2] := rfl

private theorem prismPos_univ (u : PrismNode) :
    prismPos ⟨u, Set.mem_univ _⟩ = match u with
      | .A => ![1, 0, 1 / 2]
      | .B => ![-1 / 2, Real.sqrt 3 / 2, 1 / 2]
      | .C => ![-1 / 2, -Real.sqrt 3 / 2, 1 / 2]
      | .D => ![Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .E => ![-Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .F => ![0, -1, -1 / 2] := by
  cases u <;> rfl

/-- Every node of `prismPos` lies on the unit cylinder `x ^ 2 + y ^ 2 = 1` in the horizontal planes
`z = 1 / 2` (upper triangle `ABC`) or `z = -1 / 2` (lower triangle `DEF`). -/
theorem prismPos_on_unitCylinder (v : prismGraph.vertexSet) :
    (prismPos v 0) ^ 2 + (prismPos v 1) ^ 2 = 1 ∧
      (prismPos v 2 = 1 / 2 ∨ prismPos v 2 = -1 / 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases v with ⟨u, hu⟩
  cases u <;> refine ⟨?_, ?_⟩
  · norm_num [prismPos]
  · left; rfl
  · simp only [prismPos, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
  · left; rfl
  · simp only [prismPos, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
  · left; rfl
  · simp only [prismPos, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
  · right; rfl
  · simp only [prismPos, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
  · right; rfl
  · norm_num [prismPos]
  · right; rfl

private noncomputable def evalZSqrt3 (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3

private def addQ (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def subQ (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)
private def mulQ (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 + 3 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private theorem evalZSqrt3_addQ (p q : ℤ × ℤ) :
    evalZSqrt3 (addQ p q) = evalZSqrt3 p + evalZSqrt3 q := by
  simp only [evalZSqrt3, addQ, Int.cast_add]; ring

private theorem evalZSqrt3_subQ (p q : ℤ × ℤ) :
    evalZSqrt3 (subQ p q) = evalZSqrt3 p - evalZSqrt3 q := by
  simp only [evalZSqrt3, subQ, Int.cast_sub]; ring

private theorem evalZSqrt3_mulQ (p q : ℤ × ℤ) :
    evalZSqrt3 (mulQ p q) = evalZSqrt3 p * evalZSqrt3 q := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [evalZSqrt3, mulQ, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    (p.1 : ℝ) * q.1 + 3 * p.2 * q.2 + (p.1 * q.2 + p.2 * q.1) * Real.sqrt 3 =
      (p.1 : ℝ) * q.1 + (p.2 * q.2) * (Real.sqrt 3 * Real.sqrt 3) +
        (p.1 * q.2 + p.2 * q.1) * Real.sqrt 3 := by rw [hsq]; ring
    _ = ((p.1 : ℝ) + p.2 * Real.sqrt 3) * ((q.1 : ℝ) + q.2 * Real.sqrt 3) := by ring

private theorem evalZSqrt3_ne_zero_of_xor {p : ℤ × ℤ}
    (h : (p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≠ 0)) : evalZSqrt3 p ≠ 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [evalZSqrt3, h2, h1]
  · have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp [evalZSqrt3, h1, h2, hs]

private def prismPos2Q : PrismNode → Fin 3 → ℤ × ℤ
  | .A => ![(2, 0), (0, 0), (1, 0)]
  | .B => ![(-1, 0), (0, 1), (1, 0)]
  | .C => ![(-1, 0), (0, -1), (1, 0)]
  | .D => ![(0, 1), (1, 0), (-1, 0)]
  | .E => ![(0, -1), (1, 0), (-1, 0)]
  | .F => ![(0, 0), (-2, 0), (-1, 0)]

private theorem prismPos_eq_half_evalZSqrt3 (v : PrismNode) (i : Fin 3) :
    prismPos ⟨v, Set.mem_univ _⟩ i = (1 / 2 : ℝ) * evalZSqrt3 (prismPos2Q v i) := by
  cases v <;> fin_cases i <;> simp [prismPos, prismPos2Q, evalZSqrt3] <;> ring

private def prismBarVec2Q (e : PrismBar) (i : Fin 3) : ℤ × ℤ :=
  subQ (prismPos2Q (prismHead e) i) (prismPos2Q (prismTail e) i)

private theorem prismPos_barVec2Q (e : PrismBar) (i : Fin 3) :
    (prismPos (prismOrientation.head ⟨e, Set.mem_univ _⟩) -
      prismPos (prismOrientation.tail ⟨e, Set.mem_univ _⟩)) i =
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q e i) := by
  rw [Pi.sub_apply, prismOrientation_head, prismOrientation_tail,
    prismPos_eq_half_evalZSqrt3, prismPos_eq_half_evalZSqrt3, prismBarVec2Q, evalZSqrt3_subQ]
  ring

/-- Every bar of `prismPos` has distinct endpoint positions (`pos (head e) ≠ pos (tail e)`). -/
theorem prismPos_head_ne_tail (e : prismGraph.edgeSet) :
    prismPos (prismOrientation.head e) ≠ prismPos (prismOrientation.tail e) := by
  rcases e with ⟨bar, _⟩
  intro h
  have hexists : ∃ i : Fin 3,
      ((prismBarVec2Q bar i).1 ≠ 0 ∧ (prismBarVec2Q bar i).2 = 0) ∨
        ((prismBarVec2Q bar i).1 = 0 ∧ (prismBarVec2Q bar i).2 ≠ 0) := by
    cases bar
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  obtain ⟨i, hi⟩ := hexists
  have hsub : (prismPos (prismOrientation.head ⟨bar, Set.mem_univ _⟩) -
      prismPos (prismOrientation.tail ⟨bar, Set.mem_univ _⟩)) i = 0 := by
    rw [h, sub_self, Pi.zero_apply]
  rw [prismPos_barVec2Q] at hsub
  exact mul_ne_zero (by norm_num) (evalZSqrt3_ne_zero_of_xor hi) hsub

private def prismIncBars : PrismNode → Fin 4 → PrismBar
  | .A => ![.ab, .ca, .ad, .ae]
  | .B => ![.ab, .bc, .be, .bf]
  | .C => ![.bc, .ca, .cf, .cd]
  | .D => ![.de, .fd, .ad, .cd]
  | .E => ![.de, .ef, .be, .ae]
  | .F => ![.ef, .fd, .cf, .bf]

private def prismIncIdx (v : PrismNode) (e : PrismBar) : Fin 4 :=
  if prismIncBars v 0 = e then 0
  else if prismIncBars v 1 = e then 1
  else if prismIncBars v 2 = e then 2
  else 3

private theorem prism_loopless : ∀ e : prismGraph.edgeSet,
    prismOrientation.tail e ≠ prismOrientation.head e := by
  rintro ⟨e, _⟩ h
  have hv := congrArg Subtype.val h
  cases e <;> simp [prismTail, prismHead] at hv

private theorem prismIncIdx_prismIncBars (v : PrismNode) (i : Fin 4) :
    prismIncIdx v (prismIncBars v i) = i := by
  cases v <;> fin_cases i <;> rfl

private theorem prismIncBars_prismIncIdx {v : PrismNode} {e : PrismBar}
    (he : prismTail e = v ∨ prismHead e = v) : prismIncBars v (prismIncIdx v e) = e := by
  cases v <;> cases e <;> simp_all [prismTail, prismHead, prismIncBars, prismIncIdx]

private def prismIncEquiv (v : prismGraph.vertexSet) :
    Fin 4 ≃
      {e : prismGraph.edgeSet // prismOrientation.tail e = v ∨ prismOrientation.head e = v} where
  toFun := fun i ↦ ⟨⟨prismIncBars v.1 i, Set.mem_univ _⟩, by
    rcases v with ⟨v, _⟩
    cases v <;> fin_cases i <;> simp [prismIncBars, prismTail, prismHead]⟩
  invFun := fun ⟨⟨e, _⟩, _⟩ ↦ prismIncIdx v.1 e
  left_inv := fun i ↦ prismIncIdx_prismIncBars v.1 i
  right_inv := fun ⟨⟨e, _⟩, he⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    rcases he with ht | hh
    · exact prismIncBars_prismIncIdx (Or.inl (congrArg Subtype.val ht))
    · exact prismIncBars_prismIncIdx (Or.inr (congrArg Subtype.val hh))

private def prismDet3Q (v : PrismNode) (k : Fin 4) : ℤ × ℤ :=
  let e0 := prismIncBars v (k.succAbove 0)
  let e1 := prismIncBars v (k.succAbove 1)
  let e2 := prismIncBars v (k.succAbove 2)
  let m00 := prismBarVec2Q e0 0; let m01 := prismBarVec2Q e0 1; let m02 := prismBarVec2Q e0 2
  let m10 := prismBarVec2Q e1 0; let m11 := prismBarVec2Q e1 1; let m12 := prismBarVec2Q e1 2
  let m20 := prismBarVec2Q e2 0; let m21 := prismBarVec2Q e2 1; let m22 := prismBarVec2Q e2 2
  addQ (mulQ m00 (subQ (mulQ m11 m22) (mulQ m12 m21)))
    (subQ (mulQ m02 (subQ (mulQ m10 m21) (mulQ m11 m20)))
          (mulQ m01 (subQ (mulQ m10 m22) (mulQ m12 m20))))

private theorem prismDet3Q_xor (v : PrismNode) (k : Fin 4) :
    ((prismDet3Q v k).1 ≠ 0 ∧ (prismDet3Q v k).2 = 0) ∨
      ((prismDet3Q v k).1 = 0 ∧ (prismDet3Q v k).2 ≠ 0) := by
  cases v <;> fin_cases k <;> decide

private theorem linearIndependent_of_det3_ne_zero (u₀ u₁ u₂ : Fin 3 → ℝ)
    (hdet : Matrix.det !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] ≠ 0) :
    LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : ∀ k : Fin 3, u₀ k * c 0 + u₁ k * c 1 + u₂ k * c 2 = 0 := by
    intro k
    have hck := congrFun hc k
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Pi.zero_apply] at hck
    linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![u₀ 0, u₁ 0, u₂ 0; u₀ 1, u₁ 1, u₂ 1; u₀ 2, u₁ 2, u₂ 2]
  have hmul : A *ᵥ c = 0 := by
    ext k; fin_cases k
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 0
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 1
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 2
  have hAdet : A.det ≠ 0 := by
    have hT : A = Matrix.transpose !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT, Matrix.det_transpose]
    exact hdet
  have hinv : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hAdet hmul
  intro i; rw [hinv]; rfl

/-- Every joint of `prismPos` has valence 4 with no three coplanar incident bars. -/
theorem prism_isFourValent : IsFourValentNoThreeCoplanar prismPos prismOrientation := by
  refine isFourValentNoThreeCoplanar_of_equiv prism_loopless prismIncEquiv fun ⟨v, _⟩ k ↦ ?_
  have hfun : (fun j : Fin 3 ↦
      let e := (prismIncEquiv ⟨v, Set.mem_univ _⟩ (k.succAbove j)).1
      prismPos (prismOrientation.head e) - prismPos (prismOrientation.tail e)) =
      ![fun i ↦ (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 0)) i),
        fun i ↦ (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 1)) i),
        fun i ↦ (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 2)) i)] := by
    ext j i
    fin_cases j <;> exact prismPos_barVec2Q _ i
  rw [hfun]
  refine linearIndependent_of_det3_ne_zero _ _ _ ?_
  have hdet8 : Matrix.det !![
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 0)) 0),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 0)) 1),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 0)) 2);
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 1)) 0),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 1)) 1),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 1)) 2);
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 2)) 0),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 2)) 1),
      (1 / 2 : ℝ) * evalZSqrt3 (prismBarVec2Q (prismIncBars v (k.succAbove 2)) 2)] =
      (1 / 8 : ℝ) * evalZSqrt3 (prismDet3Q v k) := by
    have halg : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ,
        Matrix.det !![
          (1 / 2 : ℝ) * a00, (1 / 2 : ℝ) * a01, (1 / 2 : ℝ) * a02;
          (1 / 2 : ℝ) * a10, (1 / 2 : ℝ) * a11, (1 / 2 : ℝ) * a12;
          (1 / 2 : ℝ) * a20, (1 / 2 : ℝ) * a21, (1 / 2 : ℝ) * a22] =
          (1 / 8 : ℝ) * (a00 * (a11 * a22 - a12 * a21) +
            (a02 * (a10 * a21 - a11 * a20) - a01 * (a10 * a22 - a12 * a20))) := by
      intro a00 a01 a02 a10 a11 a12 a20 a21 a22
      simp [Matrix.det_fin_three]; ring
    rw [halg]
    simp only [prismDet3Q, evalZSqrt3_addQ, evalZSqrt3_subQ, evalZSqrt3_mulQ]
  rw [hdet8]
  exact mul_ne_zero (by norm_num) (evalZSqrt3_ne_zero_of_xor (prismDet3Q_xor v k))

/-- Scalar force density of the canonical axial tensegrity self-stress on `prismPos`: `+1` on upper
and lower horizontal cables (`ab, bc, ca, de, ef, fd`), `+√3` on vertical cables (`ad, be, cf`),
and `-√3` on diagonal compression struts (`ae, bf, cd`). -/
@[expose] noncomputable def prismAxialDensity : PrismBar → ℝ
  | .ab | .bc | .ca | .de | .ef | .fd => 1
  | .ad | .be | .cf => Real.sqrt 3
  | .ae | .bf | .cd => -Real.sqrt 3

@[simp, grind =] theorem prismAxialDensity_ab : prismAxialDensity .ab = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_bc : prismAxialDensity .bc = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_ca : prismAxialDensity .ca = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_de : prismAxialDensity .de = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_ef : prismAxialDensity .ef = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_fd : prismAxialDensity .fd = 1 := rfl
@[simp, grind =] theorem prismAxialDensity_ad : prismAxialDensity .ad = Real.sqrt 3 := rfl
@[simp, grind =] theorem prismAxialDensity_be : prismAxialDensity .be = Real.sqrt 3 := rfl
@[simp, grind =] theorem prismAxialDensity_cf : prismAxialDensity .cf = Real.sqrt 3 := rfl
@[simp, grind =] theorem prismAxialDensity_ae : prismAxialDensity .ae = -Real.sqrt 3 := rfl
@[simp, grind =] theorem prismAxialDensity_bf : prismAxialDensity .bf = -Real.sqrt 3 := rfl
@[simp, grind =] theorem prismAxialDensity_cd : prismAxialDensity .cd = -Real.sqrt 3 := rfl

private def prismAxialWeightQ : PrismBar → ℤ × ℤ
  | .ab | .bc | .ca | .de | .ef | .fd => (1, 0)
  | .ad | .be | .cf => (0, 1)
  | .ae | .bf | .cd => (0, -1)

private theorem prismAxialDensity_eq_evalZSqrt3 (bar : PrismBar) :
    prismAxialDensity bar = evalZSqrt3 (prismAxialWeightQ bar) := by
  cases bar <;> simp [prismAxialDensity, prismAxialWeightQ, evalZSqrt3]

private def prismAllBars : List PrismBar :=
  [.ab, .bc, .ca, .de, .ef, .fd, .ad, .be, .cf, .ae, .bf, .cd]

private def prismNodalForce2Q (v : PrismNode) (i : Fin 3) : ℤ × ℤ :=
  (prismAllBars.map fun e ↦
    let sign : ℤ := (if prismHead e = v then 1 else 0) - (if prismTail e = v then 1 else 0)
    let w := prismAxialWeightQ e
    let d := prismBarVec2Q e i
    mulQ (sign * w.1, sign * w.2) d).foldl addQ (0, 0)

private theorem prismNodalForce2Q_eq_zero (v : PrismNode) (i : Fin 3) :
    prismNodalForce2Q v i = (0, 0) := by
  cases v <;> fin_cases i <;> decide

private theorem foldl_addQ_eval (l : List (ℤ × ℤ)) (acc : ℤ × ℤ) :
    evalZSqrt3 (l.foldl addQ acc) = evalZSqrt3 acc + (l.map evalZSqrt3).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalZSqrt3_addQ]
    ring

private theorem finset_sum_finsupp_single_fun {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

private theorem axialForceOfDensity_sum_eval {V E : Type*} [DecidableEq V] {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (s : Finset G.edgeSet) (w : G.edgeSet → ℝ) (v : G.vertexSet) (i : Fin 3) :
    vecBoundary o (Fin 3 → ℝ)
      (axialForceOfDensity pos o (∑ e ∈ s, Finsupp.single e (w e))) v i =
      ∑ e ∈ s, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then 1 else 0) - (if o.tail e = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s hes ih =>
    rw [Finset.sum_insert hes, Finset.sum_insert hes, map_add, map_add, Finsupp.add_apply,
      Pi.add_apply, ih]
    congr 1
    have hs : axialForceOfDensity pos o (Finsupp.single e (w e)) =
        Finsupp.single e (w e • (pos (o.head e) - pos (o.tail e))) := by
      ext f j
      by_cases hfe : f = e
      · subst hfe; simp [axialForceOfDensity_apply]
      · simp [axialForceOfDensity_apply, Finsupp.single_eq_of_ne hfe]
    rw [hs, vecBoundary_single]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply]
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;> simp [hh, ht]

/-- Explicit nonzero purely axial tensegrity self-stress on `prismPos` (`+1` on horizontal cables,
`+√3` on vertical cables, `-√3` on compression struts). -/
noncomputable def prismAxialWitness : AxialSelfStress prismPos prismOrientation :=
  ⟨∑ e : prismGraph.edgeSet, Finsupp.single e (prismAxialDensity e.1), by
    rw [mem_axialSelfStress_iff]
    ext ⟨v, hv⟩ i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForceOfDensity_sum_eval]
    have hsum : (∑ e : prismGraph.edgeSet,
        prismAxialDensity e.1 *
          (prismPos (prismOrientation.head e) i - prismPos (prismOrientation.tail e) i) *
          ((if prismOrientation.head e = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if prismOrientation.tail e = ⟨v, hv⟩ then 1 else 0))) =
        (1 / 2 : ℝ) * evalZSqrt3 (prismNodalForce2Q v i) := by
      have huniv : (Finset.univ : Finset prismGraph.edgeSet) =
          (prismAllBars.map (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : prismGraph.edgeSet))).toFinset
          := by decide
      have hnodup : (prismAllBars.map
          (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : prismGraph.edgeSet))).Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnodup, List.map_map]
      unfold prismNodalForce2Q
      rw [foldl_addQ_eval, show evalZSqrt3 (0, 0) = 0 by simp [evalZSqrt3], zero_add,
        List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun bar _ ↦ ?_
      change prismAxialDensity bar *
          (prismPos (prismOrientation.head ⟨bar, Set.mem_univ bar⟩) -
            prismPos (prismOrientation.tail ⟨bar, Set.mem_univ bar⟩)) i *
          ((if prismOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if prismOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
        (1 / 2 : ℝ) * evalZSqrt3 (mulQ
          (((if prismHead bar = v then (1 : ℤ) else 0) -
            (if prismTail bar = v then 1 else 0)) * (prismAxialWeightQ bar).1,
           ((if prismHead bar = v then (1 : ℤ) else 0) -
            (if prismTail bar = v then 1 else 0)) * (prismAxialWeightQ bar).2)
          (prismBarVec2Q bar i))
      rw [prismAxialDensity_eq_evalZSqrt3, prismPos_barVec2Q bar i]
      have hsgn : ((if prismOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then
            (1 : ℝ) else 0) -
            (if prismOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
          (((if prismHead bar = v then (1 : ℤ) else 0) -
            (if prismTail bar = v then 1 else 0) : ℤ) : ℝ) := by
        simp [prismOrientation_head, prismOrientation_tail, Subtype.ext_iff]
      rw [hsgn, evalZSqrt3_mulQ]
      dsimp only [evalZSqrt3]
      simp only [Int.cast_mul, Int.cast_sub]
      ring
    exact hsum.trans (by rw [prismNodalForce2Q_eq_zero v i]; simp [evalZSqrt3])⟩

/-- Bar-wise evaluation of `prismAxialWitness` recovers `prismAxialDensity`. -/
@[simp, grind =]
theorem prismAxialWitness_apply (e : prismGraph.edgeSet) :
    prismAxialWitness.1 e = prismAxialDensity e.1 := by
  change (∑ f : prismGraph.edgeSet, Finsupp.single f (prismAxialDensity f.1)) e = _
  rw [finset_sum_finsupp_single_fun]
  simp

/-- `prismAxialWitness` is nonzero. -/
theorem prismAxialWitness_ne_zero : prismAxialWitness ≠ 0 := by
  intro h
  have hab := congrArg (fun ω : AxialSelfStress prismPos prismOrientation ↦
    ω.1 ⟨.ab, Set.mem_univ _⟩) h
  simp at hab

/-- **Exact 1D axial uniqueness on the octahedral three-prism tensegrity**: on `prismPos`, the
space of purely axial states of self-stress has dimension `1`, compared with `42` for the
rigid-jointed frame. -/
theorem prism_finrank_axialSelfStress :
    Module.finrank ℝ (AxialSelfStress prismPos prismOrientation) = 1 :=
  (finrank_axialSelfStress_eq_one_of_ne_zero prismGraph_connected prism_isFourValent
    prismAxialWitness_ne_zero).1

end UnitCylinderGeometry

/-! ### 3. Zero-Bar Coning (`f = 1/4`), 9-Node Legendre Dual, and Origin-Intercept Analysis -/

section LegendreDual

/-- The 9 dual nodes of the coned octahedral three-prism tensegrity:
* `top`, `bot`: duals to the upper (`OABC`) and lower (`ODEF`) coned tetrahedra on the `z`-axis,
* `ext`: dual at the origin `(0, 0, 0)` to the exterior cell surrounding the octahedron,
* `abe, bcf, cad, ade, bef, cfd`: duals to the 6 lateral coned tetrahedra on the unit cylinder. -/
inductive PrismDualNode : Type
  | top | bot | ext | abe | bcf | cad | ade | bef | cfd
  deriving DecidableEq, Repr

instance : Fintype PrismDualNode where
  elems := ⟨([.top, .bot, .ext, .abe, .bcf, .cad, .ade, .bef, .cfd] : List PrismDualNode),
    by decide⟩
  complete u := by cases u <;> simp

/-- There are 9 dual nodes in `PrismDualNode`. -/
theorem prismDualNode_card : Fintype.card PrismDualNode = 9 := by decide

/-- 3D Maxwell--Rankine stress-function gradient `g : Fin 3 → ℝ` at each of the 9 dual nodes. -/
@[expose] noncomputable def prismDualGrad : PrismDualNode → (Fin 3 → ℝ)
  | .top => ![0, 0, 1 / 2]
  | .bot => ![0, 0, -1 / 2]
  | .ext => ![0, 0, 0]
  | .abe => ![1 / 2, Real.sqrt 3 / 2, -1 / 2]
  | .bcf => ![-1, 0, -1 / 2]
  | .cad => ![1 / 2, -Real.sqrt 3 / 2, -1 / 2]
  | .ade => ![0, 1, 1 / 2]
  | .bef => ![-Real.sqrt 3 / 2, -1 / 2, 1 / 2]
  | .cfd => ![Real.sqrt 3 / 2, -1 / 2, 1 / 2]

@[simp, grind =] theorem prismDualGrad_top : prismDualGrad .top = ![0, 0, 1 / 2] := rfl
@[simp, grind =] theorem prismDualGrad_bot : prismDualGrad .bot = ![0, 0, -1 / 2] := rfl
@[simp, grind =] theorem prismDualGrad_ext : prismDualGrad .ext = ![0, 0, 0] := rfl
@[simp, grind =]
theorem prismDualGrad_abe : prismDualGrad .abe = ![1 / 2, Real.sqrt 3 / 2, -1 / 2] := rfl
@[simp, grind =] theorem prismDualGrad_bcf : prismDualGrad .bcf = ![-1, 0, -1 / 2] := rfl
@[simp, grind =]
theorem prismDualGrad_cad : prismDualGrad .cad = ![1 / 2, -Real.sqrt 3 / 2, -1 / 2] := rfl
@[simp, grind =] theorem prismDualGrad_ade : prismDualGrad .ade = ![0, 1, 1 / 2] := rfl
@[simp, grind =]
theorem prismDualGrad_bef : prismDualGrad .bef = ![-Real.sqrt 3 / 2, -1 / 2, 1 / 2] := rfl
@[simp, grind =]
theorem prismDualGrad_cfd : prismDualGrad .cfd = ![Real.sqrt 3 / 2, -1 / 2, 1 / 2] := rfl

/-- Geometric locus of the 9 dual gradients: 3 nodes (`top, bot, ext`) lie on the `z`-axis, and
6 nodes (`abe, bcf, cad, ade, bef, cfd`) lie on the unit cylinder `x ^ 2 + y ^ 2 = 1` at
`z = ±1 / 2`. -/
theorem prismDualGrad_geometry :
    (∀ u : PrismDualNode, u = .top ∨ u = .bot ∨ u = .ext →
      prismDualGrad u 0 = 0 ∧ prismDualGrad u 1 = 0) ∧
    (∀ u : PrismDualNode,
      u = .abe ∨ u = .bcf ∨ u = .cad ∨ u = .ade ∨ u = .bef ∨ u = .cfd →
      (prismDualGrad u 0) ^ 2 + (prismDualGrad u 1) ^ 2 = 1 ∧
        (prismDualGrad u 2 = 1 / 2 ∨ prismDualGrad u 2 = -1 / 2)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rintro u (rfl | rfl | rfl) <;> simp
  · rintro u (rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_⟩
    · simp only [prismDualGrad_abe, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
    · right; rfl
    · norm_num [prismDualGrad_bcf]
    · right; rfl
    · simp only [prismDualGrad_cad, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
    · right; rfl
    · norm_num [prismDualGrad_ade]
    · left; rfl
    · simp only [prismDualGrad_bef, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
    · left; rfl
    · simp only [prismDualGrad_cfd, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hsq]
    · left; rfl

/-- All 9 dual gradient vectors in `ℝ³` are pairwise distinct. -/
theorem prismDualGrad_injective : Function.Injective prismDualGrad := by
  have hs : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  have h2 := congrFun huv 2
  cases u <;> cases v <;> first | rfl |
    (simp only [prismDualGrad_top, prismDualGrad_bot, prismDualGrad_ext, prismDualGrad_abe,
      prismDualGrad_bcf, prismDualGrad_cad, prismDualGrad_ade, prismDualGrad_bef,
      prismDualGrad_cfd, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at h0 h1 h2;
     linarith)

/-- Dual Legendre stress-function intercept `φ : PrismDualNode → ℝ`, equal to `0` at all 8 interior
coned tetrahedra and parameterized by `φ_ext` at the exterior-cell origin node `.ext`. -/
@[expose] def prismDualPhi (φ_ext : ℝ) : PrismDualNode → ℝ
  | .ext => φ_ext
  | _ => 0

@[simp, grind =] theorem prismDualPhi_ext (φ_ext : ℝ) : prismDualPhi φ_ext .ext = φ_ext := rfl
@[simp, grind =] theorem prismDualPhi_top (φ_ext : ℝ) : prismDualPhi φ_ext .top = 0 := rfl
@[simp, grind =] theorem prismDualPhi_bot (φ_ext : ℝ) : prismDualPhi φ_ext .bot = 0 := rfl
@[simp, grind =] theorem prismDualPhi_abe (φ_ext : ℝ) : prismDualPhi φ_ext .abe = 0 := rfl
@[simp, grind =] theorem prismDualPhi_bcf (φ_ext : ℝ) : prismDualPhi φ_ext .bcf = 0 := rfl
@[simp, grind =] theorem prismDualPhi_cad (φ_ext : ℝ) : prismDualPhi φ_ext .cad = 0 := rfl
@[simp, grind =] theorem prismDualPhi_ade (φ_ext : ℝ) : prismDualPhi φ_ext .ade = 0 := rfl
@[simp, grind =] theorem prismDualPhi_bef (φ_ext : ℝ) : prismDualPhi φ_ext .bef = 0 := rfl
@[simp, grind =] theorem prismDualPhi_cfd (φ_ext : ℝ) : prismDualPhi φ_ext .cfd = 0 := rfl

@[simp]
theorem prismDualPhi_of_ne_ext (φ_ext : ℝ) {u : PrismDualNode} (hu : u ≠ .ext) :
    prismDualPhi φ_ext u = 0 := by
  cases u <;> simp_all

/-- 4D Legendre lift `(g_u, φ_u) ∈ ℝ⁴` of each dual node `u : PrismDualNode`. -/
@[expose] noncomputable def prismDualLift4D (φ_ext : ℝ) (u : PrismDualNode) : Fin 4 → ℝ :=
  legendreLift4D (prismDualGrad u) (prismDualPhi φ_ext u)

theorem prismDualLift4D_def (φ_ext : ℝ) (u : PrismDualNode) :
    prismDualLift4D φ_ext u = legendreLift4D (prismDualGrad u) (prismDualPhi φ_ext u) := rfl

@[simp, grind =]
theorem proj3D_prismDualLift4D (φ_ext : ℝ) (u : PrismDualNode) :
    proj3D (prismDualLift4D φ_ext u) = prismDualGrad u :=
  proj3D_legendreLift4D _ _

@[simp, grind =]
theorem stressCoord_prismDualLift4D (φ_ext : ℝ) (u : PrismDualNode) :
    stressCoord (prismDualLift4D φ_ext u) = prismDualPhi φ_ext u :=
  stressCoord_legendreLift4D _ _

/-- Incidence relation recording which structural vertices `v : PrismNode` belong to the cell
represented by `u : PrismDualNode` (each interior tetrahedron has its 3 octahedral face vertices,
and the exterior cell `ext` meets all 6 structural vertices). -/
@[expose] def IsPrismCellVertex : PrismDualNode → PrismNode → Prop
  | .top, v => v = .A ∨ v = .B ∨ v = .C
  | .bot, v => v = .D ∨ v = .E ∨ v = .F
  | .ext, _ => True
  | .abe, v => v = .A ∨ v = .B ∨ v = .E
  | .bcf, v => v = .B ∨ v = .C ∨ v = .F
  | .cad, v => v = .C ∨ v = .A ∨ v = .D
  | .ade, v => v = .A ∨ v = .D ∨ v = .E
  | .bef, v => v = .B ∨ v = .E ∨ v = .F
  | .cfd, v => v = .C ∨ v = .F ∨ v = .D

/-- At the coning pole `O = (0, 0, 0)` where `f(0) = 0`, all 8 interior coned tetrahedra (`u ≠ ext`)
satisfy the exact Legendre transform equation `g_u ⬝ᵥ 0 - φ_u = 0`. -/
theorem prismDual_interior_legendre_origin (φ_ext : ℝ) {u : PrismDualNode} (hu : u ≠ .ext) :
    prismDualGrad u ⬝ᵥ (0 : Fin 3 → ℝ) - prismDualPhi φ_ext u = 0 := by
  simp [prismDualPhi_of_ne_ext φ_ext hu]

/-- On every triangular face of the 8 interior coned tetrahedra (`u ≠ ext`), the dual gradient and
zero intercept `φ_u = 0` satisfy the exact Legendre equation `g_u ⬝ᵥ prismPos v - φ_u = 1 / 4`. -/
theorem prismDual_interior_legendre_face (φ_ext : ℝ) {u : PrismDualNode} (hu : u ≠ .ext)
    {v : PrismNode} (huv : IsPrismCellVertex u v) :
    prismDualGrad u ⬝ᵥ prismPos ⟨v, Set.mem_univ _⟩ - prismDualPhi φ_ext u = 1 / 4 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [prismDualPhi_of_ne_ext φ_ext hu, sub_zero, prismPos_univ]
  cases u with
  | ext => exact (hu rfl).elim
  | top => rcases huv with rfl | rfl | rfl <;> norm_num [prismDualGrad_top, Matrix.vec3_dotProduct]
  | bot => rcases huv with rfl | rfl | rfl <;> norm_num [prismDualGrad_bot, Matrix.vec3_dotProduct]
  | abe =>
    rcases huv with rfl | rfl | rfl <;>
      (simp only [prismDualGrad_abe, Matrix.vec3_dotProduct, Matrix.cons_val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]; nlinarith [hsq])
  | bcf => rcases huv with rfl | rfl | rfl <;> norm_num [prismDualGrad_bcf, Matrix.vec3_dotProduct]
  | cad =>
    rcases huv with rfl | rfl | rfl <;>
      (simp only [prismDualGrad_cad, Matrix.vec3_dotProduct, Matrix.cons_val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]; nlinarith [hsq])
  | ade => rcases huv with rfl | rfl | rfl <;> norm_num [prismDualGrad_ade, Matrix.vec3_dotProduct]
  | bef =>
    rcases huv with rfl | rfl | rfl <;>
      (simp only [prismDualGrad_bef, Matrix.vec3_dotProduct, Matrix.cons_val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]; nlinarith [hsq])
  | cfd =>
    rcases huv with rfl | rfl | rfl <;>
      (simp only [prismDualGrad_cfd, Matrix.vec3_dotProduct, Matrix.cons_val_succ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]; nlinarith [hsq])

/-- **Sharp Legendre intercept characterization at the origin dual node**: for the exterior cell
`ext` (`g_ext = 0`) meeting the outer vertices where `f(v) = 1 / 4`, the Legendre equation
`g_ext ⬝ᵥ prismPos v - φ_ext = 1 / 4` holds if and only if `φ_ext = -1 / 4`. -/
theorem prismDual_ext_legendre_iff (φ_ext : ℝ) (v : prismGraph.vertexSet) :
    prismDualGrad .ext ⬝ᵥ prismPos v - prismDualPhi φ_ext .ext = 1 / 4 ↔ φ_ext = -1 / 4 := by
  have hzero : prismDualGrad .ext = 0 := by ext i; fin_cases i <;> rfl
  rw [hzero, zero_dotProduct, prismDualPhi_ext, zero_sub]
  constructor <;> intro h <;> linarith

/-- Setting `φ_ext = -1` at the origin dual node gives `g_ext ⬝ᵥ prismPos v - (-1) = 1 ≠ 1 / 4`,
violating the Legendre transform equation for `f = 1 / 4`. -/
theorem prism_legendreOrigin_ne_neg_one (v : prismGraph.vertexSet) :
    prismDualGrad .ext ⬝ᵥ prismPos v - prismDualPhi (-1) .ext ≠ 1 / 4 := by
  rw [ne_eq, prismDual_ext_legendre_iff]
  norm_num

/-- Even without fixing `g_ext = 0` in advance, the Legendre incidence equation
`g ⬝ᵥ prismPos v - φ = 1 / 4` at all six octahedral vertices `A..F` uniquely forces
`g = 0` and `φ = -1 / 4`. -/
theorem prismDual_ext_legendre_unique (g : Fin 3 → ℝ) (φ : ℝ)
    (h : ∀ v : prismGraph.vertexSet, g ⬝ᵥ prismPos v - φ = 1 / 4) :
    g = 0 ∧ φ = -1 / 4 := by
  have hA := h ⟨.A, Set.mem_univ _⟩
  have hB := h ⟨.B, Set.mem_univ _⟩
  have hC := h ⟨.C, Set.mem_univ _⟩
  have hD := h ⟨.D, Set.mem_univ _⟩
  simp only [prismPos_univ, Matrix.vec3_dotProduct, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply] at hA hB hC hD
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hg1 : g 1 = 0 := by
    have hBC : Real.sqrt 3 * g 1 = 0 := by linarith
    exact (mul_eq_zero.mp hBC).resolve_left hs
  rw [hg1] at hA hB hD
  have hg0 : g 0 = 0 := by linarith
  rw [hg0] at hA hD
  have hg2 : g 2 = 0 := by linarith
  have hφ : φ = -1 / 4 := by linarith
  refine ⟨?_, hφ⟩
  ext i; fin_cases i <;> assumption

/-- Ordered triple `(ext, u₁, u₂)` of dual nodes bounding each structural bar `bar : PrismBar`. -/
@[expose] def prismBarDualNodes : PrismBar → Fin 3 → PrismDualNode
  | .ab => ![.ext, .top, .abe]
  | .bc => ![.ext, .top, .bcf]
  | .ca => ![.ext, .top, .cad]
  | .de => ![.ext, .ade, .bot]
  | .ef => ![.ext, .bef, .bot]
  | .fd => ![.ext, .cfd, .bot]
  | .ad => ![.ext, .ade, .cad]
  | .be => ![.ext, .bef, .abe]
  | .cf => ![.ext, .cfd, .bcf]
  | .ae => ![.ext, .abe, .ade]
  | .bf => ![.ext, .bcf, .bef]
  | .cd => ![.ext, .cad, .cfd]

/-- The 4D dual triangle `Polygon (Fin 4 → ℝ) 3` associated with structural bar `bar : PrismBar`
at exterior origin-node intercept `φ_ext`. -/
@[expose] noncomputable def prismBarDualTriangle (φ_ext : ℝ) (bar : PrismBar) :
    Polygon (Fin 4 → ℝ) 3 :=
  ⟨fun k ↦ prismDualLift4D φ_ext (prismBarDualNodes bar k)⟩

@[simp, grind =]
theorem prismBarDualTriangle_apply (φ_ext : ℝ) (bar : PrismBar) (k : Fin 3) :
    prismBarDualTriangle φ_ext bar k = prismDualLift4D φ_ext (prismBarDualNodes bar k) := rfl

/-- For `φ_ext = -1 / 4`, all three vertices of every bar's dual triangle satisfy the exact
Legendre incidence equation `g_k ⬝ᵥ x - φ_k = 1 / 4` at both endpoints of the bar. -/
theorem prismBarDualTriangle_legendre_incidence_neg_quarter (bar : PrismBar) (k : Fin 3) :
    let u := prismBarDualNodes bar k
    prismDualGrad u ⬝ᵥ prismPos (prismOrientation.tail ⟨bar, Set.mem_univ _⟩) -
        prismDualPhi (-1 / 4) u = 1 / 4 ∧
      prismDualGrad u ⬝ᵥ prismPos (prismOrientation.head ⟨bar, Set.mem_univ _⟩) -
        prismDualPhi (-1 / 4) u = 1 / 4 := by
  intro u
  fin_cases k
  · have hu : u = .ext := by cases bar <;> rfl
    rw [hu]
    exact ⟨(prismDual_ext_legendre_iff (-1 / 4) _).mpr rfl,
      (prismDual_ext_legendre_iff (-1 / 4) _).mpr rfl⟩
  · have hne : u ≠ .ext := by cases bar <;> decide
    have htail : IsPrismCellVertex u (prismTail bar) := by
      cases bar <;> simp [u, prismBarDualNodes, prismTail, IsPrismCellVertex]
    have hhead : IsPrismCellVertex u (prismHead bar) := by
      cases bar <;> simp [u, prismBarDualNodes, prismHead, IsPrismCellVertex]
    exact ⟨prismDual_interior_legendre_face (-1 / 4) hne htail,
      prismDual_interior_legendre_face (-1 / 4) hne hhead⟩
  · have hne : u ≠ .ext := by cases bar <;> decide
    have htail : IsPrismCellVertex u (prismTail bar) := by
      cases bar <;> simp [u, prismBarDualNodes, prismTail, IsPrismCellVertex]
    have hhead : IsPrismCellVertex u (prismHead bar) := by
      cases bar <;> simp [u, prismBarDualNodes, prismHead, IsPrismCellVertex]
    exact ⟨prismDual_interior_legendre_face (-1 / 4) hne htail,
      prismDual_interior_legendre_face (-1 / 4) hne hhead⟩

/-- Explicit force vector of each 4D bar dual triangle: `polygonForce` equals `(√3 / 12)` times the
bar force vector of `prismAxialWitness` (independent of `φ_ext`), so it is strictly nonzero and
parallel to the structural bar. -/
theorem prismBarDualTriangle_polygonForce (φ_ext : ℝ) (bar : PrismBar) :
    polygonForce (prismBarDualTriangle φ_ext bar) =
      (Real.sqrt 3 / 12) •
        axialForceOfDensity prismPos prismOrientation prismAxialWitness.1
          ⟨bar, Set.mem_univ _⟩ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  rw [polygonForce_three, axialForceOfDensity_apply, prismAxialWitness_apply]
  ext i
  cases bar <;> fin_cases i <;>
    simp only [prismBarDualTriangle_apply, proj3D_sub, proj3D_prismDualLift4D, prismBarDualNodes,
      prismOrientation_head, prismOrientation_tail, prismHead, prismTail,
      prismDualGrad_ext, prismDualGrad_top, prismDualGrad_bot, prismDualGrad_abe,
      prismDualGrad_bcf, prismDualGrad_cad, prismDualGrad_ade, prismDualGrad_bef,
      prismDualGrad_cfd, prismPos_A, prismPos_B, prismPos_C, prismPos_D, prismPos_E, prismPos_F,
      prismAxialDensity_ab, prismAxialDensity_bc, prismAxialDensity_ca, prismAxialDensity_de,
      prismAxialDensity_ef, prismAxialDensity_fd, prismAxialDensity_ad, prismAxialDensity_be,
      prismAxialDensity_cf, prismAxialDensity_ae, prismAxialDensity_bf, prismAxialDensity_cd,
      cross_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] <;>
    (dsimp; ring_nf) <;> (simp only [hsq, hcube]; ring)

/-- Every bar dual triangle carries a nonzero 3D force vector. -/
theorem prismBarDualTriangle_polygonForce_ne_zero (φ_ext : ℝ) (bar : PrismBar) :
    polygonForce (prismBarDualTriangle φ_ext bar) ≠ 0 := by
  rw [prismBarDualTriangle_polygonForce, axialForceOfDensity_apply, prismAxialWitness_apply]
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc : Real.sqrt 3 / 12 ≠ 0 := div_ne_zero hs (by norm_num)
  have hw : prismAxialDensity bar ≠ 0 := by
    cases bar <;> simp [hs]
  have hbar : prismPos (prismOrientation.head ⟨bar, Set.mem_univ _⟩) -
      prismPos (prismOrientation.tail ⟨bar, Set.mem_univ _⟩) ≠ 0 :=
    sub_ne_zero.mpr (prismPos_head_ne_tail ⟨bar, Set.mem_univ _⟩)
  rw [smul_smul]
  exact smul_ne_zero (mul_ne_zero hc hw) hbar

/-- **4D Legendre reciprocity for all 12 bar dual triangles at `φ_ext = -1 / 4`**:
1. Each dual triangle's `polygonForce` is nonzero and parallel to its bar.
2. `polygonTotalMoment` equals `x_tail ⨯₃ F = x_head ⨯₃ F`, so `polygonInternalMomentAt = 0` at
   both endpoints.
3. The assembled bar forces satisfy exact nodal force equilibrium `vecBoundary = 0` at all 6
   joints, yielding the nonzero purely axial self-stress `(√3 / 12) • prismAxialWitness`. -/
theorem prismBarDualTriangle_reciprocity_neg_quarter :
    (∀ bar : PrismBar,
      let e : prismGraph.edgeSet := ⟨bar, Set.mem_univ _⟩
      let tri := prismBarDualTriangle (-1 / 4) bar
      polygonForce tri ⨯₃ (prismPos (prismOrientation.head e) - prismPos (prismOrientation.tail e))
          = 0 ∧
        polygonForce tri ≠ 0 ∧
        polygonTotalMoment tri = prismPos (prismOrientation.tail e) ⨯₃ polygonForce tri ∧
        polygonTotalMoment tri = prismPos (prismOrientation.head e) ⨯₃ polygonForce tri ∧
        polygonInternalMomentAt tri (prismPos (prismOrientation.tail e)) = 0 ∧
        polygonInternalMomentAt tri (prismPos (prismOrientation.head e)) = 0) ∧
    vecBoundary prismOrientation (Fin 3 → ℝ)
      (∑ e : prismGraph.edgeSet,
        Finsupp.single e (polygonForce (prismBarDualTriangle (-1 / 4) e.1))) = 0 := by
  refine ⟨fun bar ↦ ?_, ?_⟩
  · dsimp only
    have hrec := legendreLift4D_reciprocity
      (prismBarDualTriangle_legendre_incidence_neg_quarter bar)
    have htail0 := legendreLift4D_internalMoment_eq_zero_of_mem_affineSpan
      (prismBarDualTriangle_legendre_incidence_neg_quarter bar)
      (left_mem_affineSpan_pair ℝ _ _)
    have hhead0 := legendreLift4D_internalMoment_eq_zero_of_mem_affineSpan
      (prismBarDualTriangle_legendre_incidence_neg_quarter bar)
      (right_mem_affineSpan_pair ℝ _ _)
    exact ⟨hrec.2.2.1, prismBarDualTriangle_polygonForce_ne_zero (-1 / 4) bar,
      hrec.2.2.2.1, hrec.2.2.2.2, htail0, hhead0⟩
  · have hsum_eq : (∑ e : prismGraph.edgeSet,
        Finsupp.single e (polygonForce (prismBarDualTriangle (-1 / 4) e.1))) =
        (Real.sqrt 3 / 12) •
          axialForceOfDensity prismPos prismOrientation prismAxialWitness.1 := by
      ext e i
      rw [finset_sum_finsupp_single_fun]
      simp [prismBarDualTriangle_polygonForce]
    rw [hsum_eq, LinearMap.map_smul,
      (mem_axialSelfStress_iff prismPos prismOrientation prismAxialWitness.1).mp
        prismAxialWitness.2,
      smul_zero]

/-- **Counterexample for `φ_ext = -1`**: when the origin dual node is assigned `φ_ext = -1` instead
of `-1 / 4`, the dual triangle for bar `ab` produces a strictly nonzero internal bending/torsional
moment `(M_tot - A ⨯₃ F)_2 = 3 / 8 ≠ 0` at joint `A`. -/
theorem prismBarDualTriangle_ab_internalMoment_ne_zero_of_neg_one :
    polygonInternalMomentAt (prismBarDualTriangle (-1) .ab)
      (prismPos ⟨.A, Set.mem_univ _⟩) ≠ 0 := by
  intro h0
  have h2 := congrFun h0 2
  rw [polygonInternalMomentAt_def, Pi.sub_apply, polygonTotalMoment_three, polygonForce_three,
    Pi.zero_apply, prismPos_univ] at h2
  norm_num [prismBarDualNodes, prismDualLift4D_def, cross_apply] at h2

end LegendreDual

end Papers.arxiv_2603_12093
