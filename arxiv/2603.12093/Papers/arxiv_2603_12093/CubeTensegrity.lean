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

public import Papers.arxiv_2603_12093.OctahedralTensegrity
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Tactic.FinCases

/-!
# The Cubic (Mercedes-Star) Tensegrity, Bent-Quad Dual Loops, and Cube-Octahedron Reciprocity

This module formalizes the 8-node, 12-bar cubic (Mercedes-star) three-prism tensegrity, its
isomorphism with the 3-cube graph $Q_3$, its homological loop decomposition on the shared 9-node 4D
Legendre dual graph into non-planar bent quadrilaterals, and its Vector-based Graphic Statics
reciprocity with the octahedral three-prism tensegrity under standard Lean axioms, following Allan
McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*
(`arXiv:2603.12093`).

1. **8-node, 12-bar cubic tensegrity, $Q_3$ graph isomorphism, and axial self-stress**:
   `CubeStarNode`, `CubeStarBar`, `cubeStarGraph`, `cubeStarOrientation`,
   `cubeStar_finrank_rigidFrameSelfStress = 30`, the explicit multigraph isomorphism
   `cubeStarIsoCube3 : Graph.Iso cubeStarGraph cube3Graph` onto the 3-cube graph on
   `Bool × Bool × Bool`, the unit-cylinder Mercedes-star geometry `cubeStarPos`, and the explicit
   nonzero purely axial self-stress `cubeStarAxialWitness` (`+3` on radial star spokes, `+√3` on
   vertical cables, `-√3` on diagonal compression struts).
2. **Shared 9-node dual graph and non-planar bent-quad homological sum**: `prismDualGraph` and
   `prismDualOrientation` on the 9 Legendre-lifted 4D dual nodes from `OctahedralTensegrity`, the
   12 octahedral triangular dual cycles `prismDualCycle` (`dualCycleAb`, `dualCycleBc`,
   `dualCycleCa`, `dualCycleDe`, `dualCycleEf`, `dualCycleFd`), and the homological difference
   `dualCycleCa - dualCycleAb` (and all 6 spoke cycles `cubeDualCycle`) proving:
   * cancellation of the shared `z`-axis edge `(ext — top)` leaving a closed 4-edge support walk
     `(top → cad → ext → abe → top)`,
   * genuine 3D non-planarity (`Matrix.det ≠ 0` for the three 3D edge displacements from `ext`),
   * nonzero radial force along `cubeStarPos A - cubeStarPos U` with zero internal bending/torsional
     moments (`M = A ⨯₃ F = U ⨯₃ F`), assembling with the 6 lateral dual triangles into a nonzero
     purely axial self-stress of `cubeStarGraph`.
3. **Vector-based Graphic Statics cube-octahedron reciprocity**: an explicit 3D cube tensegrity
   embedding `vectorReciprocalCubePos` and bar bijection `cubeOctaEdgeEquiv` whose 12 directed bar
   vectors equal the 12 axial bar force vectors of `prismAxialWitness` on the octahedral
   three-prism tensegrity, closing the 4-bar skew force polygons around every octahedral joint while
   supporting its own nonzero purely axial tensegrity self-stress.

## Main declarations

* `Papers.arxiv_2603_12093.CubeStarNode`, `Papers.arxiv_2603_12093.CubeStarBar`,
  `Papers.arxiv_2603_12093.cubeStarGraph`, `Papers.arxiv_2603_12093.cubeStarOrientation`,
  `Papers.arxiv_2603_12093.cubeStar_finrank_rigidFrameSelfStress`
* `Papers.arxiv_2603_12093.cube3SimpleGraph`, `Papers.arxiv_2603_12093.cube3Graph`,
  `Papers.arxiv_2603_12093.cubeStarIsoCube3`
* `Papers.arxiv_2603_12093.cubeStarPos`, `Papers.arxiv_2603_12093.cubeStarAxialWitness`
* `Papers.arxiv_2603_12093.PrismDualEdge`, `Papers.arxiv_2603_12093.prismDualGraph`,
  `Papers.arxiv_2603_12093.prismDualOrientation`, `Papers.arxiv_2603_12093.prismDualCycle`,
  `Papers.arxiv_2603_12093.cubeDualCycle`,
  `Papers.arxiv_2603_12093.bentQuad_ua_cancels_zAxis_and_has_card_four`,
  `Papers.arxiv_2603_12093.bentQuad_ua_nonplanar_det_ne_zero`,
  `Papers.arxiv_2603_12093.cubeDualCycle_reciprocity`
* `Papers.arxiv_2603_12093.vectorReciprocalCubePos`,
  `Papers.arxiv_2603_12093.cubeOctaEdgeEquiv`,
  `Papers.arxiv_2603_12093.vectorReciprocalCubePos_bar_eq_prismForce`,
  `Papers.arxiv_2603_12093.vectorReciprocalCubeAxialWitness`

## Source correspondence

Source file: `main.tex` (§3.2.1, lines 345–346, Fig. 11):

* Replacement of upper and lower triangles by Mercedes stars with central hubs on the `z`-axis and
  cubic ($Q_3$) topology (line 345, Fig. 11a): `CubeStarNode`, `CubeStarBar`, `cubeStarGraph`,
  `cubeStar_finrank_rigidFrameSelfStress`, `cubeStarIsoCube3`, `cubeStarPos`,
  `cubeStarAxialWitness`.
* Shared 9-node, 20-line Rankine-like dual diagram and homological sum of two triangular loops into
  a non-planar bent quad for each Mercedes spoke (lines 345–346, Fig. 11b–d): `prismDualGraph`,
  `prismDualCycle`, `dualCycleAb`, `dualCycleBc`, `dualCycleCa`, `cubeDualCycle`,
  `bentQuad_ua_cancels_zAxis_and_has_card_four`, `bentQuad_ua_nonplanar_det_ne_zero`,
  `cubeDualCycle_reciprocity`.
* Vector-based Graphic Statics reciprocity between the octahedral three-prism tensegrity and a cube
  tensegrity (line 345): `vectorReciprocalCubePos`, `cubeOctaEdgeEquiv`,
  `vectorReciprocalCubePos_bar_eq_prismForce`, `vectorReciprocalCubePos_jointA_skewPolygon_closes`,
  `vectorReciprocalCubeAxialWitness`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. 8-Node, 12-Bar Cubic (Mercedes-Star) Tensegrity, $Q_3$ Isomorphism, and Axial Stress -/

section CubeStarTopologyAndAxial

/-- The 8 nodes of the cubic (Mercedes-star) three-prism tensegrity: 3 upper corners `A, B, C` with
central `z`-axis hub `U`, and 3 lower corners `D, E, F` with central `z`-axis hub `L`. -/
inductive CubeStarNode : Type
  | A | B | C | U | D | E | F | L
  deriving DecidableEq, Repr

instance : Fintype CubeStarNode where
  elems := ⟨([.A, .B, .C, .U, .D, .E, .F, .L] : List CubeStarNode), by decide⟩
  complete u := by cases u <;> simp

/-- The 12 bars of the cubic (Mercedes-star) three-prism tensegrity:
* 3 upper radial Mercedes-star spokes (`ua, ub, uc`),
* 3 lower radial Mercedes-star spokes (`ld, le, lf`),
* 3 near-vertical tension cables (`ad, be, cf`),
* 3 diagonal compression struts (`ae, bf, cd`). -/
inductive CubeStarBar : Type
  | ua | ub | uc | ld | le | lf | ad | be | cf | ae | bf | cd
  deriving DecidableEq, Repr

instance : Fintype CubeStarBar where
  elems := ⟨([.ua, .ub, .uc, .ld, .le, .lf, .ad, .be, .cf, .ae, .bf, .cd] : List CubeStarBar),
    by decide⟩
  complete bar := by cases bar <;> simp

/-- Tail node of each bar in `cubeStarGraph`. -/
@[expose] def cubeStarTail : CubeStarBar → CubeStarNode
  | .ua => .U | .ub => .U | .uc => .U
  | .ld => .L | .le => .L | .lf => .L
  | .ad => .A | .be => .B | .cf => .C
  | .ae => .A | .bf => .B | .cd => .C

/-- Head node of each bar in `cubeStarGraph`. -/
@[expose] def cubeStarHead : CubeStarBar → CubeStarNode
  | .ua => .A | .ub => .B | .uc => .C
  | .ld => .D | .le => .E | .lf => .F
  | .ad => .D | .be => .E | .cf => .F
  | .ae => .E | .bf => .F | .cd => .D

/-- The 8-node, 12-bar cubic (Mercedes-star) three-prism tensegrity multigraph. -/
@[expose] def cubeStarGraph : Graph CubeStarNode CubeStarBar :=
  ofEndpoints cubeStarTail cubeStarHead

instance : Fintype cubeStarGraph.vertexSet :=
  Fintype.ofEquiv CubeStarNode
    { toFun := fun u ↦ ⟨u, Set.mem_univ _⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : Fintype cubeStarGraph.edgeSet :=
  Fintype.ofEquiv CubeStarBar
    { toFun := fun bar ↦ ⟨bar, Set.mem_univ _⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical bar orientation on `cubeStarGraph`. -/
@[expose] def cubeStarOrientation : cubeStarGraph.Orientation :=
  canonicalOrientation cubeStarTail cubeStarHead

@[simp, grind =]
theorem cubeStarOrientation_tail (e : cubeStarGraph.edgeSet) :
    cubeStarOrientation.tail e = ⟨cubeStarTail e.1, Set.mem_univ _⟩ := rfl

@[simp, grind =]
theorem cubeStarOrientation_head (e : cubeStarGraph.edgeSet) :
    cubeStarOrientation.head e = ⟨cubeStarHead e.1, Set.mem_univ _⟩ := rfl

/-- `cubeStarGraph` has 8 vertices. -/
theorem cubeStar_ncard_vertexSet : V(cubeStarGraph).ncard = 8 := by
  change (Set.univ : Set CubeStarNode).ncard = 8
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `cubeStarGraph` has 12 bars. -/
theorem cubeStar_ncard_edgeSet : E(cubeStarGraph).ncard = 12 := by
  change (Set.univ : Set CubeStarBar).ncard = 12
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `cubeStarGraph` is connected. -/
theorem cubeStarGraph_connected : cubeStarGraph.Connected := by
  have hlink : ∀ e : CubeStarBar, cubeStarGraph.IsLink e (cubeStarTail e) (cubeStarHead e) :=
    ofEndpoints_isLink_self cubeStarTail cubeStarHead
  have hreach_from_U : ∀ u : CubeStarNode, cubeStarGraph.Reachable .U u := by
    have hua := (hlink .ua).reachable
    have hub := (hlink .ub).reachable
    have huc := (hlink .uc).reachable
    have had := (hlink .ad).reachable
    have hbe := (hlink .be).reachable
    have hcf := (hlink .cf).reachable
    have hld := (hlink .ld).symm.reachable
    intro u; cases u with
    | U => exact Graph.Reachable.refl (by simp [cubeStarGraph])
    | A => exact hua
    | B => exact hub
    | C => exact huc
    | D => exact hua.trans had
    | E => exact hub.trans hbe
    | F => exact huc.trans hcf
    | L => exact hua.trans (had.trans hld)
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨.U, by simp [cubeStarGraph]⟩,
    fun u v _ _ ↦ (hreach_from_U u).symm.trans (hreach_from_U v)⟩

/-- As a rigid-jointed 3D frame, the 8-node, 12-bar cubic tensegrity has a
`6 * (12 - 8 + 1) = 30`-dimensional space of states of self-stress. -/
theorem cubeStar_finrank_rigidFrameSelfStress (pos : cubeStarGraph.vertexSet → (Fin 3 → ℝ)) :
    Module.finrank ℝ (RigidFrameSelfStress pos cubeStarOrientation) = 30 := by
  have hV : Finite V(cubeStarGraph) := by rw [cubeStarGraph, vertexSet_ofEndpoints]; infer_instance
  have hE : Finite E(cubeStarGraph) := by rw [cubeStarGraph, edgeSet_ofEndpoints]; infer_instance
  rw [@finrank_rigidFrameSelfStress_eq_of_connected _ _ _ hV hE cubeStarGraph_connected pos
    cubeStarOrientation, cubeStar_ncard_edgeSet, cubeStar_ncard_vertexSet]

/-- Hamming distance between binary triples in `Bool × Bool × Bool`. -/
@[expose] def cube3HammingDist (u v : Bool × Bool × Bool) : ℕ :=
  (if u.1 = v.1 then 0 else 1) +
    (if u.2.1 = v.2.1 then 0 else 1) +
    (if u.2.2 = v.2.2 then 0 else 1)

/-- The 3-cube simple graph $Q_3$ on `Bool × Bool × Bool`: two vertices are adjacent iff they
differ in a single bit (`cube3HammingDist u v = 1`). -/
@[expose] def cube3SimpleGraph : SimpleGraph (Bool × Bool × Bool) where
  Adj u v := cube3HammingDist u v = 1
  symm := ⟨by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    revert a1 a2 a3 b1 b2 b3; decide⟩
  loopless := ⟨by rintro ⟨a1, a2, a3⟩; revert a1 a2 a3; decide⟩

/-- The 3-cube multigraph `Graph.ofSimpleGraph cube3SimpleGraph` on `Bool × Bool × Bool`. -/
@[expose] def cube3Graph : Graph (Bool × Bool × Bool) (Sym2 (Bool × Bool × Bool)) :=
  Graph.ofSimpleGraph cube3SimpleGraph

/-- Explicit vertex bijection between `CubeStarNode` and the 8 binary vertices of the 3-cube
`Bool × Bool × Bool`. -/
@[expose] def cubeStarNodeEquivBool3 : CubeStarNode ≃ Bool × Bool × Bool where
  toFun
    | .U => (false, false, false)
    | .A => (true, false, false)
    | .B => (false, true, false)
    | .C => (false, false, true)
    | .D => (true, false, true)
    | .E => (true, true, false)
    | .F => (false, true, true)
    | .L => (true, true, true)
  invFun
    | (false, false, false) => .U
    | (true, false, false) => .A
    | (false, true, false) => .B
    | (false, false, true) => .C
    | (true, false, true) => .D
    | (true, true, false) => .E
    | (false, true, true) => .F
    | (true, true, true) => .L
  left_inv u := by cases u <;> rfl
  right_inv b := by rcases b with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def cubeStarBarToSym2 (bar : CubeStarBar) : Sym2 (Bool × Bool × Bool) :=
  s(cubeStarNodeEquivBool3 (cubeStarTail bar), cubeStarNodeEquivBool3 (cubeStarHead bar))

private theorem cubeStarBarToSym2_mem (bar : CubeStarBar) :
    cubeStarBarToSym2 bar ∈ E(cube3Graph) := by
  rw [cube3Graph, Graph.edgeSet_ofSimpleGraph]
  cases bar <;>
    simp only [cubeStarBarToSym2, SimpleGraph.mem_edgeSet, cube3SimpleGraph, cube3HammingDist] <;>
    decide

private def sym2ToCubeStarBar (p : Sym2 (Bool × Bool × Bool)) : CubeStarBar :=
  if p = cubeStarBarToSym2 .ua then .ua
  else if p = cubeStarBarToSym2 .ub then .ub
  else if p = cubeStarBarToSym2 .uc then .uc
  else if p = cubeStarBarToSym2 .ld then .ld
  else if p = cubeStarBarToSym2 .le then .le
  else if p = cubeStarBarToSym2 .lf then .lf
  else if p = cubeStarBarToSym2 .ad then .ad
  else if p = cubeStarBarToSym2 .be then .be
  else if p = cubeStarBarToSym2 .cf then .cf
  else if p = cubeStarBarToSym2 .ae then .ae
  else if p = cubeStarBarToSym2 .bf then .bf
  else .cd

private theorem sym2ToCubeStarBar_left_inv (bar : CubeStarBar) :
    sym2ToCubeStarBar (cubeStarBarToSym2 bar) = bar := by
  cases bar <;> decide

private theorem cubeStarBarToSym2_right_inv :
    ∀ u v : Bool × Bool × Bool, cube3HammingDist u v = 1 →
      cubeStarBarToSym2 (sym2ToCubeStarBar s(u, v)) = s(u, v) := by
  decide

private theorem cubeStarIsoCube3_isLink_decide :
    ∀ (bar : CubeStarBar) (u v : CubeStarNode),
      (cubeStarBarToSym2 bar = s(cubeStarNodeEquivBool3 u, cubeStarNodeEquivBool3 v) ∧
        cube3HammingDist (cubeStarNodeEquivBool3 u) (cubeStarNodeEquivBool3 v) = 1) ↔
      ((u = cubeStarTail bar ∧ v = cubeStarHead bar) ∨
        (u = cubeStarHead bar ∧ v = cubeStarTail bar)) := by
  decide

/-- **Explicit $Q_3$ graph isomorphism**: `cubeStarGraph` is isomorphic to the 3-cube graph
`cube3Graph` on `Bool × Bool × Bool`. -/
def cubeStarIsoCube3 : Graph.Iso cubeStarGraph cube3Graph where
  vertexEquiv :=
    { toFun := fun ⟨u, _⟩ ↦ ⟨cubeStarNodeEquivBool3 u, by simp [cube3Graph]⟩
      invFun := fun ⟨b, _⟩ ↦ ⟨cubeStarNodeEquivBool3.symm b, Set.mem_univ _⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (cubeStarNodeEquivBool3.symm_apply_apply u)
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (cubeStarNodeEquivBool3.apply_symm_apply b) }
  edgeEquiv :=
    { toFun := fun ⟨bar, _⟩ ↦ ⟨cubeStarBarToSym2 bar, cubeStarBarToSym2_mem bar⟩
      invFun := fun ⟨p, _⟩ ↦ ⟨sym2ToCubeStarBar p, Set.mem_univ _⟩
      left_inv := fun ⟨bar, _⟩ ↦ Subtype.ext (sym2ToCubeStarBar_left_inv bar)
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
        change cubeStarBarToSym2 (sym2ToCubeStarBar p) = p
        rw [cube3Graph, Graph.edgeSet_ofSimpleGraph] at hp
        revert hp
        refine Sym2.ind (fun u v huv ↦ ?_) p
        simp only [SimpleGraph.mem_edgeSet, cube3SimpleGraph] at huv
        exact cubeStarBarToSym2_right_inv u v huv }
  map_isLink_iff := fun ⟨bar, _⟩ ⟨u, _⟩ ⟨v, _⟩ ↦ by
    change cube3Graph.IsLink (cubeStarBarToSym2 bar)
        (cubeStarNodeEquivBool3 u) (cubeStarNodeEquivBool3 v) ↔
      cubeStarGraph.IsLink bar u v
    rw [cube3Graph, Graph.ofSimpleGraph_isLink, cubeStarGraph, ofEndpoints_isLink]
    refine (and_congr_right fun h ↦ ?_).trans (cubeStarIsoCube3_isLink_decide bar u v)
    rw [h, SimpleGraph.mem_edgeSet]
    rfl

/-- 3D unit-cylinder geometry of the cubic (Mercedes-star) tensegrity: hubs `U = (0, 0, 1/2)` and
`L = (0, 0, -1/2)` on the `z`-axis, with outer corners `A..F` at `prismPos`. -/
@[expose] noncomputable def cubeStarPos : cubeStarGraph.vertexSet → (Fin 3 → ℝ)
  | ⟨.U, _⟩ => ![0, 0, 1 / 2]
  | ⟨.L, _⟩ => ![0, 0, -1 / 2]
  | ⟨.A, _⟩ => prismPos ⟨.A, Set.mem_univ _⟩
  | ⟨.B, _⟩ => prismPos ⟨.B, Set.mem_univ _⟩
  | ⟨.C, _⟩ => prismPos ⟨.C, Set.mem_univ _⟩
  | ⟨.D, _⟩ => prismPos ⟨.D, Set.mem_univ _⟩
  | ⟨.E, _⟩ => prismPos ⟨.E, Set.mem_univ _⟩
  | ⟨.F, _⟩ => prismPos ⟨.F, Set.mem_univ _⟩

@[simp, grind =]
theorem cubeStarPos_U (h : CubeStarNode.U ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.U, h⟩ = ![0, 0, 1 / 2] := rfl
@[simp, grind =]
theorem cubeStarPos_L (h : CubeStarNode.L ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.L, h⟩ = ![0, 0, -1 / 2] := rfl
@[simp, grind =]
theorem cubeStarPos_A (h : CubeStarNode.A ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.A, h⟩ = prismPos ⟨.A, Set.mem_univ _⟩ := rfl
@[simp, grind =]
theorem cubeStarPos_B (h : CubeStarNode.B ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.B, h⟩ = prismPos ⟨.B, Set.mem_univ _⟩ := rfl
@[simp, grind =]
theorem cubeStarPos_C (h : CubeStarNode.C ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.C, h⟩ = prismPos ⟨.C, Set.mem_univ _⟩ := rfl
@[simp, grind =]
theorem cubeStarPos_D (h : CubeStarNode.D ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.D, h⟩ = prismPos ⟨.D, Set.mem_univ _⟩ := rfl
@[simp, grind =]
theorem cubeStarPos_E (h : CubeStarNode.E ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.E, h⟩ = prismPos ⟨.E, Set.mem_univ _⟩ := rfl
@[simp, grind =]
theorem cubeStarPos_F (h : CubeStarNode.F ∈ V(cubeStarGraph)) :
    cubeStarPos ⟨.F, h⟩ = prismPos ⟨.F, Set.mem_univ _⟩ := rfl

/-- Scalar force densities of the canonical purely axial tensegrity self-stress on `cubeStarPos`:
`+3` on the 6 radial Mercedes-star spokes (`ua, ub, uc, ld, le, lf`), `+√3` on the 3 vertical
cables (`ad, be, cf`), and `-√3` on the 3 diagonal compression struts (`ae, bf, cd`). -/
@[expose] noncomputable def cubeStarAxialDensity : CubeStarBar → ℝ
  | .ua | .ub | .uc | .ld | .le | .lf => 3
  | .ad | .be | .cf => Real.sqrt 3
  | .ae | .bf | .cd => -Real.sqrt 3

@[simp, grind =] theorem cubeStarAxialDensity_ua : cubeStarAxialDensity .ua = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_ub : cubeStarAxialDensity .ub = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_uc : cubeStarAxialDensity .uc = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_ld : cubeStarAxialDensity .ld = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_le : cubeStarAxialDensity .le = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_lf : cubeStarAxialDensity .lf = 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_ad : cubeStarAxialDensity .ad = Real.sqrt 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_be : cubeStarAxialDensity .be = Real.sqrt 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_cf : cubeStarAxialDensity .cf = Real.sqrt 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_ae : cubeStarAxialDensity .ae = -Real.sqrt 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_bf : cubeStarAxialDensity .bf = -Real.sqrt 3 := rfl
@[simp, grind =] theorem cubeStarAxialDensity_cd : cubeStarAxialDensity .cd = -Real.sqrt 3 := rfl

private noncomputable def evalZSqrt3Cube (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3

private def addQCube (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def subQCube (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)
private def mulQCube (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 + 3 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private theorem evalZSqrt3Cube_addQ (p q : ℤ × ℤ) :
    evalZSqrt3Cube (addQCube p q) = evalZSqrt3Cube p + evalZSqrt3Cube q := by
  simp only [evalZSqrt3Cube, addQCube, Int.cast_add]; ring

private theorem evalZSqrt3Cube_subQ (p q : ℤ × ℤ) :
    evalZSqrt3Cube (subQCube p q) = evalZSqrt3Cube p - evalZSqrt3Cube q := by
  simp only [evalZSqrt3Cube, subQCube, Int.cast_sub]; ring

private theorem evalZSqrt3Cube_mulQ (p q : ℤ × ℤ) :
    evalZSqrt3Cube (mulQCube p q) = evalZSqrt3Cube p * evalZSqrt3Cube q := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [evalZSqrt3Cube, mulQCube, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    (p.1 : ℝ) * q.1 + 3 * p.2 * q.2 + (p.1 * q.2 + p.2 * q.1) * Real.sqrt 3 =
      (p.1 : ℝ) * q.1 + (p.2 * q.2) * (Real.sqrt 3 * Real.sqrt 3) +
        (p.1 * q.2 + p.2 * q.1) * Real.sqrt 3 := by rw [hsq]; ring
    _ = ((p.1 : ℝ) + p.2 * Real.sqrt 3) * ((q.1 : ℝ) + q.2 * Real.sqrt 3) := by ring

private def cubeStarPos2Q : CubeStarNode → Fin 3 → ℤ × ℤ
  | .U => ![(0, 0), (0, 0), (1, 0)]
  | .L => ![(0, 0), (0, 0), (-1, 0)]
  | .A => ![(2, 0), (0, 0), (1, 0)]
  | .B => ![(-1, 0), (0, 1), (1, 0)]
  | .C => ![(-1, 0), (0, -1), (1, 0)]
  | .D => ![(0, 1), (1, 0), (-1, 0)]
  | .E => ![(0, -1), (1, 0), (-1, 0)]
  | .F => ![(0, 0), (-2, 0), (-1, 0)]

private theorem prismPos_univ (u : PrismNode) :
    prismPos ⟨u, Set.mem_univ u⟩ = match u with
      | .A => ![1, 0, 1 / 2]
      | .B => ![-1 / 2, Real.sqrt 3 / 2, 1 / 2]
      | .C => ![-1 / 2, -Real.sqrt 3 / 2, 1 / 2]
      | .D => ![Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .E => ![-Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .F => ![0, -1, -1 / 2] := by
  cases u
  · exact prismPos_A _
  · exact prismPos_B _
  · exact prismPos_C _
  · exact prismPos_D _
  · exact prismPos_E _
  · exact prismPos_F _

private theorem cubeStarPos_eq_half_eval (v : CubeStarNode) (i : Fin 3) :
    cubeStarPos ⟨v, Set.mem_univ _⟩ i = (1 / 2 : ℝ) * evalZSqrt3Cube (cubeStarPos2Q v i) := by
  cases v <;> fin_cases i <;>
    simp [cubeStarPos, prismPos_univ, cubeStarPos2Q, evalZSqrt3Cube] <;> ring

private def cubeStarWeightQ : CubeStarBar → ℤ × ℤ
  | .ua | .ub | .uc | .ld | .le | .lf => (3, 0)
  | .ad | .be | .cf => (0, 1)
  | .ae | .bf | .cd => (0, -1)

private theorem cubeStarAxialDensity_eq_eval (bar : CubeStarBar) :
    cubeStarAxialDensity bar = evalZSqrt3Cube (cubeStarWeightQ bar) := by
  cases bar <;> simp [cubeStarAxialDensity, cubeStarWeightQ, evalZSqrt3Cube]

private def cubeStarAllBars : List CubeStarBar :=
  [.ua, .ub, .uc, .ld, .le, .lf, .ad, .be, .cf, .ae, .bf, .cd]

private def cubeStarNodalForce2Q (v : CubeStarNode) (i : Fin 3) : ℤ × ℤ :=
  (cubeStarAllBars.map fun e ↦
    let sign : ℤ :=
      (if cubeStarHead e = v then 1 else 0) - (if cubeStarTail e = v then 1 else 0)
    let w := cubeStarWeightQ e
    let d := subQCube (cubeStarPos2Q (cubeStarHead e) i) (cubeStarPos2Q (cubeStarTail e) i)
    mulQCube (sign * w.1, sign * w.2) d).foldl addQCube (0, 0)

private theorem cubeStarNodalForce2Q_eq_zero (v : CubeStarNode) (i : Fin 3) :
    cubeStarNodalForce2Q v i = (0, 0) := by
  cases v <;> fin_cases i <;> decide

private theorem foldl_addQCube_eval (l : List (ℤ × ℤ)) (acc : ℤ × ℤ) :
    evalZSqrt3Cube (l.foldl addQCube acc) =
      evalZSqrt3Cube acc + (l.map evalZSqrt3Cube).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalZSqrt3Cube_addQ]
    ring

private theorem finset_sum_single_cube {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

private theorem axialForce_sum_eval_cube {V E : Type*} [DecidableEq V] {G : Graph V E}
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

/-- Explicit nonzero purely axial tensegrity self-stress on `cubeStarPos` (`+3` on radial Mercedes
spokes, `+√3` on vertical cables, `-√3` on compression struts). -/
noncomputable def cubeStarAxialWitness : AxialSelfStress cubeStarPos cubeStarOrientation :=
  ⟨∑ e : cubeStarGraph.edgeSet, Finsupp.single e (cubeStarAxialDensity e.1), by
    rw [mem_axialSelfStress_iff]
    ext ⟨v, hv⟩ i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForce_sum_eval_cube]
    have hsum : (∑ e : cubeStarGraph.edgeSet,
        cubeStarAxialDensity e.1 *
          (cubeStarPos (cubeStarOrientation.head e) i -
            cubeStarPos (cubeStarOrientation.tail e) i) *
          ((if cubeStarOrientation.head e = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if cubeStarOrientation.tail e = ⟨v, hv⟩ then 1 else 0))) =
        (1 / 2 : ℝ) * evalZSqrt3Cube (cubeStarNodalForce2Q v i) := by
      have huniv : (Finset.univ : Finset cubeStarGraph.edgeSet) =
          (cubeStarAllBars.map
            (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : cubeStarGraph.edgeSet))).toFinset := by decide
      have hnodup : (cubeStarAllBars.map
          (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : cubeStarGraph.edgeSet))).Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnodup, List.map_map]
      unfold cubeStarNodalForce2Q
      rw [foldl_addQCube_eval, show evalZSqrt3Cube (0, 0) = 0 by simp [evalZSqrt3Cube], zero_add,
        List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun bar _ ↦ ?_
      change cubeStarAxialDensity bar *
          (cubeStarPos (cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩) i -
            cubeStarPos (cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩) i) *
          ((if cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
        (1 / 2 : ℝ) * evalZSqrt3Cube (mulQCube
          (((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0)) * (cubeStarWeightQ bar).1,
           ((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0)) * (cubeStarWeightQ bar).2)
          (subQCube (cubeStarPos2Q (cubeStarHead bar) i) (cubeStarPos2Q (cubeStarTail bar) i)))
      have hbarVec : cubeStarPos (cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩) i -
          cubeStarPos (cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩) i =
          (1 / 2 : ℝ) * evalZSqrt3Cube
            (subQCube (cubeStarPos2Q (cubeStarHead bar) i)
              (cubeStarPos2Q (cubeStarTail bar) i)) := by
        rw [cubeStarOrientation_head, cubeStarOrientation_tail, cubeStarPos_eq_half_eval,
          cubeStarPos_eq_half_eval, evalZSqrt3Cube_subQ]
        ring
      have hsgn : ((if cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then
            (1 : ℝ) else 0) -
            (if cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
          (((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0) : ℤ) : ℝ) := by
        simp [cubeStarOrientation_head, cubeStarOrientation_tail, Subtype.ext_iff]
      rw [cubeStarAxialDensity_eq_eval, hbarVec, hsgn, evalZSqrt3Cube_mulQ]
      dsimp only [evalZSqrt3Cube]
      simp only [Int.cast_mul, Int.cast_sub]
      ring
    exact hsum.trans (by rw [cubeStarNodalForce2Q_eq_zero v i]; simp [evalZSqrt3Cube])⟩

@[simp, grind =]
theorem cubeStarAxialWitness_apply (e : cubeStarGraph.edgeSet) :
    cubeStarAxialWitness.1 e = cubeStarAxialDensity e.1 := by
  change (∑ f : cubeStarGraph.edgeSet, Finsupp.single f (cubeStarAxialDensity f.1)) e = _
  rw [finset_sum_single_cube]
  simp

/-- `cubeStarAxialWitness` is nonzero. -/
theorem cubeStarAxialWitness_ne_zero : cubeStarAxialWitness ≠ 0 := by
  intro h
  have hua := congrArg (fun ω : AxialSelfStress cubeStarPos cubeStarOrientation ↦
    ω.1 ⟨.ua, Set.mem_univ _⟩) h
  simp at hua

end CubeStarTopologyAndAxial

/-! ### 2. Shared 9-Node Dual Graph and Non-Planar Bent-Quad Homological Sum -/

section SharedDualGraphAndBentQuads

/-- The 20 edges of the shared 9-node Rankine-like dual 1-skeleton `prismDualGraph`:
* 8 radial edges joining the exterior node `ext` to the 8 interior-tetrahedron dual nodes,
* 12 interior tetrahedron-to-tetrahedron edges dual to the 12 octahedral bars. -/
inductive PrismDualEdge : Type
  | ext_top | ext_bot | ext_abe | ext_bcf | ext_cad | ext_ade | ext_bef | ext_cfd
  | top_abe | top_bcf | top_cad
  | ade_bot | bef_bot | cfd_bot
  | ade_cad | bef_abe | cfd_bcf
  | abe_ade | bcf_bef | cad_cfd
  deriving DecidableEq, Repr

instance : Fintype PrismDualEdge where
  elems := ⟨([.ext_top, .ext_bot, .ext_abe, .ext_bcf, .ext_cad, .ext_ade, .ext_bef, .ext_cfd,
    .top_abe, .top_bcf, .top_cad, .ade_bot, .bef_bot, .cfd_bot, .ade_cad, .bef_abe, .cfd_bcf,
    .abe_ade, .bcf_bef, .cad_cfd] : List PrismDualEdge), by decide⟩
  complete e := by cases e <;> simp

/-- Tail dual node of each edge in `prismDualGraph`. -/
@[expose] def prismDualTail : PrismDualEdge → PrismDualNode
  | .ext_top | .ext_bot | .ext_abe | .ext_bcf
  | .ext_cad | .ext_ade | .ext_bef | .ext_cfd => .ext
  | .top_abe | .top_bcf | .top_cad => .top
  | .ade_bot | .ade_cad => .ade
  | .bef_bot | .bef_abe => .bef
  | .cfd_bot | .cfd_bcf => .cfd
  | .abe_ade => .abe
  | .bcf_bef => .bcf
  | .cad_cfd => .cad

/-- Head dual node of each edge in `prismDualGraph`. -/
@[expose] def prismDualHead : PrismDualEdge → PrismDualNode
  | .ext_top => .top | .ext_bot => .bot
  | .ext_abe => .abe | .ext_bcf => .bcf | .ext_cad => .cad
  | .ext_ade => .ade | .ext_bef => .bef | .ext_cfd => .cfd
  | .top_abe => .abe | .top_bcf => .bcf | .top_cad => .cad
  | .ade_bot => .bot | .bef_bot => .bot | .cfd_bot => .bot
  | .ade_cad => .cad | .bef_abe => .abe | .cfd_bcf => .bcf
  | .abe_ade => .ade | .bcf_bef => .bef | .cad_cfd => .cfd

/-- The shared 9-node, 20-edge dual multigraph underlying both the octahedral and cubic tensegrity
loop decompositions. -/
@[expose] def prismDualGraph : Graph PrismDualNode PrismDualEdge :=
  ofEndpoints prismDualTail prismDualHead

instance : Fintype prismDualGraph.edgeSet :=
  Fintype.ofEquiv PrismDualEdge
    { toFun := fun e ↦ ⟨e, Set.mem_univ _⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical edge orientation on `prismDualGraph`. -/
@[expose] def prismDualOrientation : prismDualGraph.Orientation :=
  canonicalOrientation prismDualTail prismDualHead

/-- Exact 4D Legendre-lifted positions `(prismDualGrad u, prismDualPhi (-1 / 4) u)` on the 9 nodes
of `prismDualGraph`. -/
@[expose] noncomputable def prismDualPos4D (u : prismDualGraph.vertexSet) : Fin 4 → ℝ :=
  prismDualLift4D (-1 / 4) u.1

@[simp, grind =]
theorem prismDualPos4D_apply (u : prismDualGraph.vertexSet) :
    prismDualPos4D u = prismDualLift4D (-1 / 4) u.1 := rfl

/-- First edge along the triangular dual walk `prismDualTriWalk bar`. -/
@[expose] def prismBarDualEdge0 : PrismBar → PrismDualEdge
  | .ab | .bc | .ca => .ext_top
  | .de | .ad => .ext_ade
  | .ef | .be => .ext_bef
  | .fd | .cf => .ext_cfd
  | .ae => .ext_abe
  | .bf => .ext_bcf
  | .cd => .ext_cad

/-- Second edge along the triangular dual walk `prismDualTriWalk bar`. -/
@[expose] def prismBarDualEdge1 : PrismBar → PrismDualEdge
  | .ab => .top_abe | .bc => .top_bcf | .ca => .top_cad
  | .de => .ade_bot | .ef => .bef_bot | .fd => .cfd_bot
  | .ad => .ade_cad | .be => .bef_abe | .cf => .cfd_bcf
  | .ae => .abe_ade | .bf => .bcf_bef | .cd => .cad_cfd

/-- Third edge along the triangular dual walk `prismDualTriWalk bar`. -/
@[expose] def prismBarDualEdge2 : PrismBar → PrismDualEdge
  | .ab | .be => .ext_abe
  | .bc | .cf => .ext_bcf
  | .ca | .ad => .ext_cad
  | .de | .ef | .fd => .ext_bot
  | .ae => .ext_ade
  | .bf => .ext_bef
  | .cd => .ext_cfd

private theorem prismBarDual_isLink0 (bar : PrismBar) :
    prismDualGraph.IsLink (prismBarDualEdge0 bar)
      (prismBarDualNodes bar 0) (prismBarDualNodes bar 1) := by
  cases bar <;> exact Or.inl ⟨rfl, rfl⟩

private theorem prismBarDual_isLink1 (bar : PrismBar) :
    prismDualGraph.IsLink (prismBarDualEdge1 bar)
      (prismBarDualNodes bar 1) (prismBarDualNodes bar 2) := by
  cases bar <;> exact Or.inl ⟨rfl, rfl⟩

private theorem prismBarDual_isLink2 (bar : PrismBar) :
    prismDualGraph.IsLink (prismBarDualEdge2 bar)
      (prismBarDualNodes bar 2) (prismBarDualNodes bar 0) := by
  cases bar <;> exact Or.inr ⟨rfl, rfl⟩

/-- Closed 3-step triangular walk `ext → u₁ → u₂ → ext` in `prismDualGraph` dual to octahedral bar
`bar : PrismBar`. -/
def prismDualTriWalk (bar : PrismBar) :
    prismDualGraph.Walk (prismBarDualNodes bar 0) (prismBarDualNodes bar 0) :=
  .cons (prismBarDualEdge0 bar) (prismBarDual_isLink0 bar) <|
    .cons (prismBarDualEdge1 bar) (prismBarDual_isLink1 bar) <|
      .cons (prismBarDualEdge2 bar) (prismBarDual_isLink2 bar) .nil

private theorem prismDualTriWalk_def (bar : PrismBar) :
    prismDualTriWalk bar =
      .cons (prismBarDualEdge0 bar) (prismBarDual_isLink0 bar)
        (.cons (prismBarDualEdge1 bar) (prismBarDual_isLink1 bar)
          (.cons (prismBarDualEdge2 bar) (prismBarDual_isLink2 bar) .nil)) := rfl

/-- Integral 3-bar triangular 1-cycle in `integralLoopCycles prismDualOrientation` dual to
octahedral bar `bar : PrismBar`. -/
noncomputable def prismDualCycle (bar : PrismBar) :
    integralLoopCycles prismDualOrientation :=
  ⟨walkChain prismDualOrientation ℤ (prismDualTriWalk bar),
    walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (prismDualTriWalk bar)⟩

/-- Explicit `C₁(prismDualGraph; ℤ)` chain expansion of `prismDualCycle bar` in terms of its
three oriented dual edges. -/
theorem prismDualCycle_coe (bar : PrismBar) :
    (prismDualCycle bar).1 =
      Finsupp.single ⟨prismBarDualEdge0 bar, Set.mem_univ _⟩ 1 +
        Finsupp.single ⟨prismBarDualEdge1 bar, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨prismBarDualEdge2 bar, Set.mem_univ _⟩ 1 := by
  have ht0 :
      prismDualOrientation.tail ⟨prismBarDualEdge0 bar, Set.mem_univ _⟩ =
        prismBarDualNodes bar 0 := by
    cases bar <;> rfl
  have hh0 :
      prismDualOrientation.head ⟨prismBarDualEdge0 bar, Set.mem_univ _⟩ =
        prismBarDualNodes bar 1 := by
    cases bar <;> rfl
  have ht1 :
      prismDualOrientation.tail ⟨prismBarDualEdge1 bar, Set.mem_univ _⟩ =
        prismBarDualNodes bar 1 := by
    cases bar <;> rfl
  have hh1 :
      prismDualOrientation.head ⟨prismBarDualEdge1 bar, Set.mem_univ _⟩ =
        prismBarDualNodes bar 2 := by
    cases bar <;> rfl
  have hne2 :
      ¬(prismDualOrientation.tail ⟨prismBarDualEdge2 bar, Set.mem_univ _⟩ =
          prismBarDualNodes bar 2 ∧
        prismDualOrientation.head ⟨prismBarDualEdge2 bar, Set.mem_univ _⟩ =
          prismBarDualNodes bar 0) := by
    cases bar <;> decide
  change walkChain prismDualOrientation ℤ (prismDualTriWalk bar) = _
  rw [prismDualTriWalk_def, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil,
    add_zero, stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink0 bar) ht0 hh0,
    stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink1 bar) ht1 hh1,
    stepChain_of_not_tail_eq_and_head_eq _ _ (prismBarDual_isLink2 bar) hne2]
  abel

/-- Upper triangle dual 3-cycle for bar `ab` (`ext → top → abe → ext`). -/
noncomputable abbrev dualCycleAb : integralLoopCycles prismDualOrientation := prismDualCycle .ab
/-- Upper triangle dual 3-cycle for bar `bc` (`ext → top → bcf → ext`). -/
noncomputable abbrev dualCycleBc : integralLoopCycles prismDualOrientation := prismDualCycle .bc
/-- Upper triangle dual 3-cycle for bar `ca` (`ext → top → cad → ext`). -/
noncomputable abbrev dualCycleCa : integralLoopCycles prismDualOrientation := prismDualCycle .ca
/-- Lower triangle dual 3-cycle for bar `de` (`ext → ade → bot → ext`). -/
noncomputable abbrev dualCycleDe : integralLoopCycles prismDualOrientation := prismDualCycle .de
/-- Lower triangle dual 3-cycle for bar `ef` (`ext → bef → bot → ext`). -/
noncomputable abbrev dualCycleEf : integralLoopCycles prismDualOrientation := prismDualCycle .ef
/-- Lower triangle dual 3-cycle for bar `fd` (`ext → cfd → bot → ext`). -/
noncomputable abbrev dualCycleFd : integralLoopCycles prismDualOrientation := prismDualCycle .fd

/-- Every octahedral triangular cycle `prismDualCycle bar` has `integralCycleBivectorArea` equal to
`polygonBivectorArea (prismBarDualTriangle (-1 / 4) bar)`. -/
theorem integralCycleBivectorArea_prismDualCycle (bar : PrismBar) :
    integralCycleBivectorArea prismDualOrientation prismDualPos4D (prismDualCycle bar) =
      polygonBivectorArea (prismBarDualTriangle (-1 / 4) bar) := by
  refine (integralCycleBivectorArea_walkChain_three prismDualOrientation prismDualPos4D
    (prismBarDual_isLink0 bar) (prismBarDual_isLink1 bar) (prismBarDual_isLink2 bar)).trans ?_
  congr 1; congr 1
  ext k j
  fin_cases k <;> rfl

/-- Dual integral 1-cycle in `prismDualGraph` for each bar of the cubic (Mercedes-star) tensegrity:
each Mercedes spoke (`ua, ub, uc, ld, le, lf`) is represented by the homological difference of the
two adjacent octahedral triangle cycles, while the 6 lateral bars reuse their triangular cycles. -/
noncomputable def cubeDualCycle : CubeStarBar → integralLoopCycles prismDualOrientation
  | .ua => dualCycleCa - dualCycleAb
  | .ub => dualCycleAb - dualCycleBc
  | .uc => dualCycleBc - dualCycleCa
  | .ld => dualCycleFd - dualCycleDe
  | .le => dualCycleDe - dualCycleEf
  | .lf => dualCycleEf - dualCycleFd
  | .ad => prismDualCycle .ad
  | .be => prismDualCycle .be
  | .cf => prismDualCycle .cf
  | .ae => prismDualCycle .ae
  | .bf => prismDualCycle .bf
  | .cd => prismDualCycle .cd

/-- Defining homological differences for `cubeDualCycle` on all six radial Mercedes spokes. -/
theorem cubeDualCycle_spoke_eq :
    cubeDualCycle .ua = dualCycleCa - dualCycleAb ∧
    cubeDualCycle .ub = dualCycleAb - dualCycleBc ∧
    cubeDualCycle .uc = dualCycleBc - dualCycleCa ∧
    cubeDualCycle .ld = dualCycleFd - dualCycleDe ∧
    cubeDualCycle .le = dualCycleDe - dualCycleEf ∧
    cubeDualCycle .lf = dualCycleEf - dualCycleFd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bentQuadWalkUa_link0 : prismDualGraph.IsLink .top_cad .top .cad :=
  Or.inl ⟨rfl, rfl⟩
private theorem bentQuadWalkUa_link1 : prismDualGraph.IsLink .ext_cad .cad .ext :=
  Or.inr ⟨rfl, rfl⟩
private theorem bentQuadWalkUa_link2 : prismDualGraph.IsLink .ext_abe .ext .abe :=
  Or.inl ⟨rfl, rfl⟩
private theorem bentQuadWalkUa_link3 : prismDualGraph.IsLink .top_abe .abe .top :=
  Or.inr ⟨rfl, rfl⟩

/-- Closed 4-step bent-quad walk `top → cad → ext → abe → top` in `prismDualGraph` representing the
homological difference `dualCycleCa - dualCycleAb` dual to Mercedes spoke `ua`. -/
def bentQuadWalkUa : prismDualGraph.Walk .top .top :=
  .cons .top_cad bentQuadWalkUa_link0 <|
    .cons .ext_cad bentQuadWalkUa_link1 <|
      .cons .ext_abe bentQuadWalkUa_link2 <|
        .cons .top_abe bentQuadWalkUa_link3 .nil

private theorem bentQuadWalkUa_def :
    bentQuadWalkUa =
      .cons .top_cad bentQuadWalkUa_link0
        (.cons .ext_cad bentQuadWalkUa_link1
          (.cons .ext_abe bentQuadWalkUa_link2
            (.cons .top_abe bentQuadWalkUa_link3 .nil))) := rfl

/-- **Edge cancellation and 4-edge bent-quad support for spoke `ua`**: in
`integralLoopCycles prismDualOrientation`, the homological difference `dualCycleCa - dualCycleAb`
cancels the shared `z`-axis edge `(ext — top)`, equals the 4-step closed walk chain of
`bentQuadWalkUa` (`top → cad → ext → abe → top`), and has support of cardinality `4`. -/
theorem bentQuad_ua_cancels_zAxis_and_has_card_four :
    (dualCycleCa - dualCycleAb).1 ⟨.ext_top, Set.mem_univ _⟩ = 0 ∧
      (dualCycleCa - dualCycleAb).1 = walkChain prismDualOrientation ℤ bentQuadWalkUa ∧
      (dualCycleCa - dualCycleAb).1.support =
        {⟨.top_cad, Set.mem_univ _⟩, ⟨.ext_cad, Set.mem_univ _⟩,
          ⟨.ext_abe, Set.mem_univ _⟩, ⟨.top_abe, Set.mem_univ _⟩} ∧
      (dualCycleCa - dualCycleAb).1.support.card = 4 := by
  have hca : dualCycleCa.1 =
      Finsupp.single ⟨.ext_top, Set.mem_univ _⟩ 1 +
        Finsupp.single ⟨.top_cad, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.ext_cad, Set.mem_univ _⟩ 1 := by
    change walkChain prismDualOrientation ℤ (prismDualTriWalk .ca) = _
    rw [prismDualTriWalk_def, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil,
      add_zero, stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink0 .ca) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink1 .ca) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (prismBarDual_isLink2 .ca) (by decide)]
    abel
  have hab : dualCycleAb.1 =
      Finsupp.single ⟨.ext_top, Set.mem_univ _⟩ 1 +
        Finsupp.single ⟨.top_abe, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.ext_abe, Set.mem_univ _⟩ 1 := by
    change walkChain prismDualOrientation ℤ (prismDualTriWalk .ab) = _
    rw [prismDualTriWalk_def, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_nil,
      add_zero, stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink0 .ab) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (prismBarDual_isLink1 .ab) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (prismBarDual_isLink2 .ab) (by decide)]
    abel
  have hwalk : walkChain prismDualOrientation ℤ bentQuadWalkUa =
      Finsupp.single ⟨.top_cad, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.ext_cad, Set.mem_univ _⟩ 1 +
        Finsupp.single ⟨.ext_abe, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.top_abe, Set.mem_univ _⟩ 1 := by
    rw [bentQuadWalkUa_def, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_cons,
      walkChain_nil, add_zero,
      stepChain_of_tail_eq_and_head_eq _ _ bentQuadWalkUa_link0 rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ bentQuadWalkUa_link1 (by decide),
      stepChain_of_tail_eq_and_head_eq _ _ bentQuadWalkUa_link2 rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ bentQuadWalkUa_link3 (by decide)]
    abel
  have hdiff : (dualCycleCa - dualCycleAb).1 =
      Finsupp.single ⟨.top_cad, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.ext_cad, Set.mem_univ _⟩ 1 +
        Finsupp.single ⟨.ext_abe, Set.mem_univ _⟩ 1 -
        Finsupp.single ⟨.top_abe, Set.mem_univ _⟩ 1 := by
    rw [Submodule.coe_sub, hca, hab]; abel
  have hsupp : (dualCycleCa - dualCycleAb).1.support =
      {⟨.top_cad, Set.mem_univ _⟩, ⟨.ext_cad, Set.mem_univ _⟩,
        ⟨.ext_abe, Set.mem_univ _⟩, ⟨.top_abe, Set.mem_univ _⟩} := by
    ext ⟨e, _⟩
    rw [Finsupp.mem_support_iff, hdiff]
    cases e <;> simp [Subtype.ext_iff]
  refine ⟨?_, hdiff.trans hwalk.symm, hsupp, ?_⟩
  · rw [hdiff]; simp [Subtype.ext_iff]
  · rw [hsupp]; decide

/-- **Genuine 3D non-planarity of the bent quad `(top → cad → ext → abe → top)`**: the 3 spatial
displacement vectors in `ℝ³` from `prismDualGrad .ext` to `.top`, `.abe`, and `.cad` have nonzero
determinant (`-√3 / 4 ≠ 0`), so the 4 vertices of the dual quad are affinely independent in `ℝ³`. -/
theorem bentQuad_ua_nonplanar_det_ne_zero :
    let d_top := prismDualGrad .top - prismDualGrad .ext
    let d_abe := prismDualGrad .abe - prismDualGrad .ext
    let d_cad := prismDualGrad .cad - prismDualGrad .ext
    Matrix.det !![d_top 0, d_top 1, d_top 2;
      d_abe 0, d_abe 1, d_abe 2;
      d_cad 0, d_cad 1, d_cad 2] = -Real.sqrt 3 / 4 ∧
    Matrix.det !![d_top 0, d_top 1, d_top 2;
      d_abe 0, d_abe 1, d_abe 2;
      d_cad 0, d_cad 1, d_cad 2] ≠ 0 := by
  intro d_top d_abe d_cad
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdet : Matrix.det !![d_top 0, d_top 1, d_top 2;
      d_abe 0, d_abe 1, d_abe 2;
      d_cad 0, d_cad 1, d_cad 2] = -Real.sqrt 3 / 4 := by
    simp only [d_top, d_abe, d_cad, Matrix.det_fin_three, Pi.sub_apply, prismDualGrad_top,
      prismDualGrad_abe, prismDualGrad_cad, prismDualGrad_ext, Matrix.of_apply,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    nlinarith [hsq]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) (by norm_num)

private theorem prismHead_eq (bar : PrismBar) :
    prismHead bar = match bar with
      | .ab => .B | .bc => .C | .ca => .A
      | .de => .E | .ef => .F | .fd => .D
      | .ad => .D | .be => .E | .cf => .F
      | .ae => .E | .bf => .F | .cd => .D := by
  cases bar <;> rfl

private theorem prismTail_eq (bar : PrismBar) :
    prismTail bar = match bar with
      | .ab => .A | .bc => .B | .ca => .C
      | .de => .D | .ef => .E | .fd => .F
      | .ad => .A | .be => .B | .cf => .C
      | .ae => .A | .bf => .B | .cd => .C := by
  cases bar <;> rfl

/-- **Homological bent-quad reciprocity for the cubic tensegrity**:
1. On every bar `bar : CubeStarBar` (both the 6 bent-quad Mercedes spokes and the 6 lateral
   triangles), `forceProjection (integralCycleBivectorArea ... (cubeDualCycle bar))` equals
   `(√3 / 12)` times the axial bar force of `cubeStarAxialWitness` (in particular nonzero and
   purely radial along `A - U` on spoke `ua`).
2. `momentProjection` equals `pos (tail bar) ⨯₃ F = pos (head bar) ⨯₃ F` (zero internal bending
   and torsional moment at both endpoints of every bar).
3. Assembling the 12 cycle bivectors yields a nonzero purely axial rigid-frame self-stress on
   `cubeStarGraph` equal to `axialToRigidSelfStress ... ((√3 / 12) • cubeStarAxialWitness)`. -/
theorem cubeDualCycle_reciprocity :
    (∀ bar : CubeStarBar,
      let e : cubeStarGraph.edgeSet := ⟨bar, Set.mem_univ _⟩
      let B := integralCycleBivectorArea prismDualOrientation prismDualPos4D (cubeDualCycle bar)
      forceProjection B =
          (Real.sqrt 3 / 12) •
            axialForceOfDensity cubeStarPos cubeStarOrientation cubeStarAxialWitness.1 e ∧
        forceProjection B ≠ 0 ∧
        momentProjection B = cubeStarPos (cubeStarOrientation.tail e) ⨯₃ forceProjection B ∧
        momentProjection B = cubeStarPos (cubeStarOrientation.head e) ⨯₃ forceProjection B) ∧
    vecBoundary cubeStarOrientation (Fin 3 → ℝ)
      (∑ e : cubeStarGraph.edgeSet,
        Finsupp.single e
          (forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
            (cubeDualCycle e.1)))) = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hF : ∀ bar : CubeStarBar,
      forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
        (cubeDualCycle bar)) =
        (Real.sqrt 3 / 12) •
          axialForceOfDensity cubeStarPos cubeStarOrientation cubeStarAxialWitness.1
            ⟨bar, Set.mem_univ _⟩ := by
    intro bar
    cases bar
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
        ← polygonForce_def, prismBarDualTriangle_polygonForce, axialForceOfDensity_apply,
        prismAxialWitness_apply, cubeStarAxialWitness_apply]
      ext i; fin_cases i <;>
        simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ] <;>
        nlinarith [hsq]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
    · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonForce_def,
        prismBarDualTriangle_polygonForce]
      simp [prismHead_eq, prismTail_eq, cubeStarHead, cubeStarTail, prismPos_univ]
  refine ⟨fun bar ↦ ?_, ?_⟩
  · dsimp only
    have hFbar := hF bar
    have hFne : forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
        (cubeDualCycle bar)) ≠ 0 := by
      rw [hFbar, axialForceOfDensity_apply, cubeStarAxialWitness_apply, smul_smul]
      have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hc : Real.sqrt 3 / 12 ≠ 0 := div_ne_zero hs (by norm_num)
      have hw : cubeStarAxialDensity bar ≠ 0 := by
        cases bar <;> simp [hs]
      have hvec : cubeStarPos (cubeStarOrientation.head ⟨bar, Set.mem_univ _⟩) -
          cubeStarPos (cubeStarOrientation.tail ⟨bar, Set.mem_univ _⟩) ≠ 0 := by
        intro h0
        cases bar
        · have h := congrFun h0 0; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 0; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 0; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 1; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 1; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 1; simp [cubeStarHead, cubeStarTail, prismPos_univ] at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
        · have h := congrFun h0 2
          simp [cubeStarHead, cubeStarTail, prismPos_univ] at h; norm_num at h
      exact smul_ne_zero (mul_ne_zero hc hw) hvec
    have hhead : momentProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
        (cubeDualCycle bar)) =
        cubeStarPos (cubeStarOrientation.head ⟨bar, Set.mem_univ _⟩) ⨯₃
          forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
            (cubeDualCycle bar)) := by
      have hrec := prismBarDualTriangle_reciprocity_neg_quarter.1
      cases bar
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .ca).2.2.2.1, (hrec .ab).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .ab).2.2.2.1, (hrec .bc).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .bc).2.2.2.1, (hrec .ca).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .fd).2.2.2.1, (hrec .de).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .de).2.2.2.1, (hrec .ef).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · simp only [cubeDualCycle, map_sub, integralCycleBivectorArea_prismDualCycle,
          ← polygonTotalMoment_def, ← polygonForce_def, (hrec .ef).2.2.2.1, (hrec .fd).2.2.1]
        simp [prismHead_eq, prismTail_eq, cubeStarHead, prismPos_univ, ← map_sub]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .ad).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .be).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .cf).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .ae).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .bf).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
      · rw [cubeDualCycle, integralCycleBivectorArea_prismDualCycle, ← polygonTotalMoment_def,
          ← polygonForce_def, (hrec .cd).2.2.2.1]
        simp [prismHead_eq, cubeStarHead, prismPos_univ]
    have htail : momentProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
        (cubeDualCycle bar)) =
        cubeStarPos (cubeStarOrientation.tail ⟨bar, Set.mem_univ _⟩) ⨯₃
          forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
            (cubeDualCycle bar)) := by
      rw [hhead]
      have hdiff_zero : (cubeStarPos (cubeStarOrientation.head ⟨bar, Set.mem_univ _⟩) -
          cubeStarPos (cubeStarOrientation.tail ⟨bar, Set.mem_univ _⟩)) ⨯₃
          forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
            (cubeDualCycle bar)) = 0 := by
        rw [hFbar, axialForceOfDensity_apply, smul_smul, LinearMap.map_smul, cross_self, smul_zero]
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hdiff_zero
      exact hdiff_zero
    exact ⟨hFbar, hFne, htail, hhead⟩
  · have hsum_eq : (∑ e : cubeStarGraph.edgeSet,
        Finsupp.single e
          (forceProjection (integralCycleBivectorArea prismDualOrientation prismDualPos4D
            (cubeDualCycle e.1)))) =
        (Real.sqrt 3 / 12) •
          axialForceOfDensity cubeStarPos cubeStarOrientation cubeStarAxialWitness.1 := by
      ext e i
      simp only [finset_sum_single_cube, Finset.mem_univ, ↓reduceIte]
      rw [hF e.1]
      rfl
    rw [hsum_eq, LinearMap.map_smul,
      (mem_axialSelfStress_iff cubeStarPos cubeStarOrientation cubeStarAxialWitness.1).mp
        cubeStarAxialWitness.2,
      smul_zero]

end SharedDualGraphAndBentQuads

/-! ### 3. Vector-Based Graphic Statics Cube-Octahedron Reciprocity -/

section VectorReciprocalCube

/-- Explicit 3D embedding of `cubeStarGraph` realizing the Vector-based Graphic Statics reciprocal
of the octahedral three-prism tensegrity (`prismPos`, `prismAxialWitness`). -/
@[expose] noncomputable def vectorReciprocalCubePos : cubeStarGraph.vertexSet → (Fin 3 → ℝ)
  | ⟨.U, _⟩ => ![0, 0, 0]
  | ⟨.A, _⟩ => ![-3 / 2, Real.sqrt 3 / 2, 0]
  | ⟨.B, _⟩ => ![0, -Real.sqrt 3, 0]
  | ⟨.C, _⟩ => ![3 / 2, Real.sqrt 3 / 2, 0]
  | ⟨.D, _⟩ => ![Real.sqrt 3, 0, Real.sqrt 3]
  | ⟨.E, _⟩ => ![-Real.sqrt 3 / 2, 3 / 2, Real.sqrt 3]
  | ⟨.F, _⟩ => ![-Real.sqrt 3 / 2, -3 / 2, Real.sqrt 3]
  | ⟨.L, _⟩ => ![0, 0, Real.sqrt 3]

/-- Explicit bar bijection between the 12 bars of `cubeStarGraph` and the 12 bars of `prismGraph`
induced by Platonic face-vertex duality between the cube and the octahedron. -/
@[expose] def cubeOctaBarEquiv : CubeStarBar ≃ PrismBar where
  toFun
    | .ua => .ab | .ub => .bc | .uc => .ca
    | .ld => .de | .le => .ef | .lf => .fd
    | .ad => .ae | .be => .bf | .cf => .cd
    | .ae => .be | .bf => .cf | .cd => .ad
  invFun
    | .ab => .ua | .bc => .ub | .ca => .uc
    | .de => .ld | .ef => .le | .fd => .lf
    | .ae => .ad | .bf => .be | .cd => .cf
    | .be => .ae | .cf => .bf | .ad => .cd
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

/-- Edge-set bijection `cubeStarGraph.edgeSet ≃ prismGraph.edgeSet` lifted from
`cubeOctaBarEquiv`. -/
@[expose] def cubeOctaEdgeEquiv : cubeStarGraph.edgeSet ≃ prismGraph.edgeSet where
  toFun e := ⟨cubeOctaBarEquiv e.1, Set.mem_univ _⟩
  invFun e := ⟨cubeOctaBarEquiv.symm e.1, Set.mem_univ _⟩
  left_inv e := Subtype.ext (cubeOctaBarEquiv.symm_apply_apply e.1)
  right_inv e := Subtype.ext (cubeOctaBarEquiv.apply_symm_apply e.1)

/-- Reciprocal bar orientation on `cubeStarGraph` aligning each cube bar direction with the axial
force direction of its dual octahedral bar in `prismAxialWitness`. -/
@[expose] def vectorReciprocalCubeOrientation : cubeStarGraph.Orientation where
  tail e := match e.1 with
    | .ua | .ub | .uc => ⟨.U, Set.mem_univ _⟩
    | .ad => ⟨.A, Set.mem_univ _⟩
    | .be => ⟨.B, Set.mem_univ _⟩
    | .cf => ⟨.C, Set.mem_univ _⟩
    | .ae => ⟨.E, Set.mem_univ _⟩
    | .bf => ⟨.F, Set.mem_univ _⟩
    | .cd | .ld => ⟨.D, Set.mem_univ _⟩
    | .le => ⟨.E, Set.mem_univ _⟩
    | .lf => ⟨.F, Set.mem_univ _⟩
  head e := match e.1 with
    | .ua => ⟨.A, Set.mem_univ _⟩
    | .ub => ⟨.B, Set.mem_univ _⟩
    | .uc | .cd => ⟨.C, Set.mem_univ _⟩
    | .ad => ⟨.D, Set.mem_univ _⟩
    | .be => ⟨.E, Set.mem_univ _⟩
    | .cf => ⟨.F, Set.mem_univ _⟩
    | .ae => ⟨.A, Set.mem_univ _⟩
    | .bf => ⟨.B, Set.mem_univ _⟩
    | .ld | .le | .lf => ⟨.L, Set.mem_univ _⟩
  isLink := by
    rintro ⟨bar, _⟩
    cases bar <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

/-- **Vector-based Graphic Statics cube-octahedron reciprocity**: the 12 directed bar vectors of
`vectorReciprocalCubePos` (under `vectorReciprocalCubeOrientation`) are in bijection with and
identically equal to the 12 axial bar force vectors of `prismAxialWitness` on the octahedral
three-prism tensegrity `prismPos`. -/
theorem vectorReciprocalCubePos_bar_eq_prismForce (e : cubeStarGraph.edgeSet) :
    vectorReciprocalCubePos (vectorReciprocalCubeOrientation.head e) -
      vectorReciprocalCubePos (vectorReciprocalCubeOrientation.tail e) =
      axialForceOfDensity prismPos prismOrientation prismAxialWitness.1 (cubeOctaEdgeEquiv e) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases e with ⟨bar, _⟩
  rw [axialForceOfDensity_apply, prismAxialWitness_apply]
  ext i
  cases bar <;> fin_cases i <;>
    simp [vectorReciprocalCubeOrientation, vectorReciprocalCubePos, cubeOctaEdgeEquiv,
      cubeOctaBarEquiv, prismHead_eq, prismTail_eq] <;>
    nlinarith [hsq]

/-- **4-bar skew force polygon closure at octahedral joint `A`**: the 4 cube edges `(U → A → D → C
→ U)` dual to the 4 octahedral bars `(ab, ae, ad, ca)` incident to joint `A` form a closed,
genuinely non-planar 3D skew quadrilateral (`Matrix.det ≠ 0`) whose directed edge vectors equal the
4 equilibrated joint force vectors `F(ab) + F(ae) + F(ad) - F(ca) = 0`. -/
theorem vectorReciprocalCubePos_jointA_skewPolygon_closes :
    let p := fun u : CubeStarNode ↦ vectorReciprocalCubePos ⟨u, Set.mem_univ _⟩
    let F := fun bar : PrismBar ↦
      axialForceOfDensity prismPos prismOrientation prismAxialWitness.1 ⟨bar, Set.mem_univ _⟩
    (p .A - p .U = F .ab ∧
      p .D - p .A = F .ae ∧
      p .C - p .D = F .ad ∧
      p .U - p .C = -F .ca) ∧
    (p .A - p .U) + (p .D - p .A) + (p .C - p .D) + (p .U - p .C) = 0 ∧
    Matrix.det !![(p .A - p .U) 0, (p .A - p .U) 1, (p .A - p .U) 2;
      (p .D - p .U) 0, (p .D - p .U) 1, (p .D - p .U) 2;
      (p .C - p .U) 0, (p .C - p .U) 1, (p .C - p .U) 2] ≠ 0 := by
  intro p F
  have h1 : p .A - p .U = F .ab :=
    vectorReciprocalCubePos_bar_eq_prismForce ⟨.ua, Set.mem_univ _⟩
  have h2 : p .D - p .A = F .ae :=
    vectorReciprocalCubePos_bar_eq_prismForce ⟨.ad, Set.mem_univ _⟩
  have h3 : p .C - p .D = F .ad :=
    vectorReciprocalCubePos_bar_eq_prismForce ⟨.cd, Set.mem_univ _⟩
  have h4 : p .U - p .C = -F .ca := by
    have huc := vectorReciprocalCubePos_bar_eq_prismForce ⟨.uc, Set.mem_univ _⟩
    change p .C - p .U = F .ca at huc
    rw [← huc, neg_sub]
  refine ⟨⟨h1, h2, h3, h4⟩, by abel, ?_⟩
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdet : Matrix.det !![(p .A - p .U) 0, (p .A - p .U) 1, (p .A - p .U) 2;
      (p .D - p .U) 0, (p .D - p .U) 1, (p .D - p .U) 2;
      (p .C - p .U) 0, (p .C - p .U) 1, (p .C - p .U) 2] = 9 / 2 := by
    simp only [p, vectorReciprocalCubePos, Matrix.det_fin_three, Pi.sub_apply, Matrix.of_apply,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    nlinarith [hsq]
  rw [hdet]
  norm_num

private def vecRecipPos2Q : CubeStarNode → Fin 3 → ℤ × ℤ
  | .U => ![(0, 0), (0, 0), (0, 0)]
  | .A => ![(-3, 0), (0, 1), (0, 0)]
  | .B => ![(0, 0), (0, -2), (0, 0)]
  | .C => ![(3, 0), (0, 1), (0, 0)]
  | .D => ![(0, 2), (0, 0), (0, 2)]
  | .E => ![(0, -1), (3, 0), (0, 2)]
  | .F => ![(0, -1), (-3, 0), (0, 2)]
  | .L => ![(0, 0), (0, 0), (0, 2)]

private theorem vectorReciprocalCubePos_eq_half_eval (v : CubeStarNode) (i : Fin 3) :
    vectorReciprocalCubePos ⟨v, Set.mem_univ _⟩ i =
      (1 / 2 : ℝ) * evalZSqrt3Cube (vecRecipPos2Q v i) := by
  cases v <;> fin_cases i <;> simp [vectorReciprocalCubePos, vecRecipPos2Q, evalZSqrt3Cube] <;> ring

/-- Scalar force densities of the purely axial tensegrity self-stress supported by
`vectorReciprocalCubePos` itself (`+3` on radial spokes, `-√3` on struts `ad, be, cf`, `+√3` on
cables `ae, bf, cd`). -/
@[expose] noncomputable def vectorReciprocalCubeDensity : CubeStarBar → ℝ
  | .ua | .ub | .uc | .ld | .le | .lf => 3
  | .ad | .be | .cf => -Real.sqrt 3
  | .ae | .bf | .cd => Real.sqrt 3

private def vecRecipWeightQ : CubeStarBar → ℤ × ℤ
  | .ua | .ub | .uc | .ld | .le | .lf => (3, 0)
  | .ad | .be | .cf => (0, -1)
  | .ae | .bf | .cd => (0, 1)

private theorem vectorReciprocalCubeDensity_eq_eval (bar : CubeStarBar) :
    vectorReciprocalCubeDensity bar = evalZSqrt3Cube (vecRecipWeightQ bar) := by
  cases bar <;> simp [vectorReciprocalCubeDensity, vecRecipWeightQ, evalZSqrt3Cube]

private def vecRecipNodalForce2Q (v : CubeStarNode) (i : Fin 3) : ℤ × ℤ :=
  (cubeStarAllBars.map fun e ↦
    let sign : ℤ :=
      (if cubeStarHead e = v then 1 else 0) - (if cubeStarTail e = v then 1 else 0)
    let w := vecRecipWeightQ e
    let d := subQCube (vecRecipPos2Q (cubeStarHead e) i) (vecRecipPos2Q (cubeStarTail e) i)
    mulQCube (sign * w.1, sign * w.2) d).foldl addQCube (0, 0)

private theorem vecRecipNodalForce2Q_eq_zero (v : CubeStarNode) (i : Fin 3) :
    vecRecipNodalForce2Q v i = (0, 0) := by
  cases v <;> fin_cases i <;> decide

/-- The Vector-based Graphic Statics reciprocal `vectorReciprocalCubePos` is itself a self-stressed
3D cube tensegrity admitting an explicit nonzero purely axial state of self-stress. -/
noncomputable def vectorReciprocalCubeAxialWitness :
    AxialSelfStress vectorReciprocalCubePos cubeStarOrientation :=
  ⟨∑ e : cubeStarGraph.edgeSet, Finsupp.single e (vectorReciprocalCubeDensity e.1), by
    rw [mem_axialSelfStress_iff]
    ext ⟨v, hv⟩ i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForce_sum_eval_cube]
    have hsum : (∑ e : cubeStarGraph.edgeSet,
        vectorReciprocalCubeDensity e.1 *
          (vectorReciprocalCubePos (cubeStarOrientation.head e) i -
            vectorReciprocalCubePos (cubeStarOrientation.tail e) i) *
          ((if cubeStarOrientation.head e = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if cubeStarOrientation.tail e = ⟨v, hv⟩ then 1 else 0))) =
        (1 / 2 : ℝ) * evalZSqrt3Cube (vecRecipNodalForce2Q v i) := by
      have huniv : (Finset.univ : Finset cubeStarGraph.edgeSet) =
          (cubeStarAllBars.map
            (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : cubeStarGraph.edgeSet))).toFinset := by decide
      have hnodup : (cubeStarAllBars.map
          (fun bar ↦ (⟨bar, Set.mem_univ bar⟩ : cubeStarGraph.edgeSet))).Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnodup, List.map_map]
      unfold vecRecipNodalForce2Q
      rw [foldl_addQCube_eval, show evalZSqrt3Cube (0, 0) = 0 by simp [evalZSqrt3Cube], zero_add,
        List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun bar _ ↦ ?_
      change vectorReciprocalCubeDensity bar *
          (vectorReciprocalCubePos (cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩) i -
            vectorReciprocalCubePos (cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩) i) *
          ((if cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
        (1 / 2 : ℝ) * evalZSqrt3Cube (mulQCube
          (((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0)) * (vecRecipWeightQ bar).1,
           ((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0)) * (vecRecipWeightQ bar).2)
          (subQCube (vecRecipPos2Q (cubeStarHead bar) i) (vecRecipPos2Q (cubeStarTail bar) i)))
      have hbarVec : vectorReciprocalCubePos (cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩) i -
          vectorReciprocalCubePos (cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩) i =
          (1 / 2 : ℝ) * evalZSqrt3Cube
            (subQCube (vecRecipPos2Q (cubeStarHead bar) i)
              (vecRecipPos2Q (cubeStarTail bar) i)) := by
        rw [cubeStarOrientation_head, cubeStarOrientation_tail,
          vectorReciprocalCubePos_eq_half_eval, vectorReciprocalCubePos_eq_half_eval,
          evalZSqrt3Cube_subQ]
        ring
      have hsgn : ((if cubeStarOrientation.head ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then
            (1 : ℝ) else 0) -
            (if cubeStarOrientation.tail ⟨bar, Set.mem_univ bar⟩ = ⟨v, hv⟩ then 1 else 0)) =
          (((if cubeStarHead bar = v then (1 : ℤ) else 0) -
            (if cubeStarTail bar = v then 1 else 0) : ℤ) : ℝ) := by
        simp [cubeStarOrientation_head, cubeStarOrientation_tail, Subtype.ext_iff]
      rw [vectorReciprocalCubeDensity_eq_eval, hbarVec, hsgn, evalZSqrt3Cube_mulQ]
      dsimp only [evalZSqrt3Cube]
      simp only [Int.cast_mul, Int.cast_sub]
      ring
    exact hsum.trans (by rw [vecRecipNodalForce2Q_eq_zero v i]; simp [evalZSqrt3Cube])⟩

/-- `vectorReciprocalCubeAxialWitness` is nonzero. -/
theorem vectorReciprocalCubeAxialWitness_ne_zero : vectorReciprocalCubeAxialWitness ≠ 0 := by
  intro h
  have hua := congrArg (fun ω : AxialSelfStress vectorReciprocalCubePos cubeStarOrientation ↦
    ω.1 ⟨.ua, Set.mem_univ _⟩) h
  change (∑ f : cubeStarGraph.edgeSet, Finsupp.single f (vectorReciprocalCubeDensity f.1))
    ⟨.ua, Set.mem_univ _⟩ = 0 at hua
  rw [finset_sum_single_cube] at hua
  norm_num [vectorReciprocalCubeDensity] at hua

end VectorReciprocalCube

end Papers.arxiv_2603_12093
