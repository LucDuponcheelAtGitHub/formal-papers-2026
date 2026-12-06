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

public import Papers.arxiv_2603_12093.CubeTensegrity
public import Papers.arxiv_2603_12093.OctahedralDualFaces

import Mathlib.Tactic.FinCases

/-!
# Uniform Bent-Quad Dual Loops and Six-Joint Skew Force Polygons for the Cubic Tensegrity

This module generalizes the spoke-`ua` and joint-`A` results of
`Papers.arxiv_2603_12093.CubeTensegrity` uniformly across all six radial Mercedes-star spokes
(`ua, ub, uc, ld, le, lf`) and all six octahedral joints (`A, B, C, D, E, F`), under standard Lean
axioms, following Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2:
Homology of loops* (`arXiv:2603.12093`, §3.2.1):

1. **All 6 Mercedes-spoke bent-quad dual loops (`ua, ub, uc, ld, le, lf`)**:
   `CubeSpoke`, `bentQuadBase`, `bentQuadZAxisEdge`, the 4-step closed walks `bentQuadWalk`,
   4-edge support sets `bentQuadSupportEdges`, z-axis edge cancellation and 4-edge walk-chain
   identity for `cubeDualCycle` (`bentQuad_cancels_zAxis_and_has_card_four`,
   `bentQuadWalk_cancels_zAxis_and_has_card_four`), and genuine 3D non-planarity
   (`Matrix.det = ±√3 / 4 ≠ 0` and `LinearIndependent`) across all 6 spokes
   (`bentQuad_nonplanar_det_ne_zero`).
2. **All 6 octahedral-joint skew force polygons (`A..F`)**:
   `cubeSkewFaceVertices` mapping every octahedral joint `v : PrismNode` to its dual 4-cycle on
   `vectorReciprocalCubePos`, proving uniformly in `vectorReciprocalCubePos_skewPolygon_closes`
   that its 4 directed edges equal the signed `prismAxialWitness` bar forces incident to `v`,
   sum to `0`, visit 4 distinct vertices, and form a genuinely non-planar 3D skew quadrilateral
   (`Matrix.det = ±9 / 2 ≠ 0` and `LinearIndependent`), together with the explicit 6-joint
   specialization `vectorReciprocalCubePos_joint_skewPolygon_explicit`.

## Main declarations

* `Papers.arxiv_2603_12093.CubeSpoke`, `Papers.arxiv_2603_12093.CubeSpoke.toBar`,
  `Papers.arxiv_2603_12093.bentQuadBase`, `Papers.arxiv_2603_12093.bentQuadZAxisEdge`,
  `Papers.arxiv_2603_12093.bentQuadWalk`, `Papers.arxiv_2603_12093.bentQuadSupportEdges`,
  `Papers.arxiv_2603_12093.bentQuadWalk_cancels_zAxis_and_has_card_four`,
  `Papers.arxiv_2603_12093.bentQuad_cancels_zAxis_and_has_card_four`,
  `Papers.arxiv_2603_12093.bentQuadNonplanarVerts`,
  `Papers.arxiv_2603_12093.bentQuad_nonplanar_det_ne_zero`
* `Papers.arxiv_2603_12093.cubeSkewFaceVertices`,
  `Papers.arxiv_2603_12093.vectorReciprocalCubePos_injective`,
  `Papers.arxiv_2603_12093.vectorReciprocalCubePos_skewPolygon_closes`,
  `Papers.arxiv_2603_12093.vectorReciprocalCubePos_joint_skewPolygon_explicit`

## Source correspondence

Source file: `main.tex` (§3.2.1, lines 345–346, Fig. 11):

* Six bent-quad dual loops for the 3 upper and 3 lower Mercedes-star spokes (lines 345–346,
  Fig. 11d): `CubeSpoke`, `bentQuadWalk`, `bentQuadSupportEdges`,
  `bentQuadWalk_cancels_zAxis_and_has_card_four`, `bentQuad_cancels_zAxis_and_has_card_four`,
  `bentQuad_nonplanar_det_ne_zero`.
* Vector-based Graphic Statics skew force-polygon closure around every octahedral joint `A..F`
  (line 345): `cubeSkewFaceVertices`, `vectorReciprocalCubePos_skewPolygon_closes`,
  `vectorReciprocalCubePos_joint_skewPolygon_explicit`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. All Six Mercedes-Spoke Bent-Quad Dual Loops (`ua, ub, uc, ld, le, lf`) -/

section BentQuadDualLoops

/-- The 6 radial Mercedes-star spokes of the cubic three-prism tensegrity:
3 upper spokes (`ua, ub, uc`) and 3 lower spokes (`ld, le, lf`). -/
inductive CubeSpoke : Type
  | ua | ub | uc | ld | le | lf
  deriving DecidableEq, Repr

instance : Fintype CubeSpoke where
  elems := ⟨([.ua, .ub, .uc, .ld, .le, .lf] : List CubeSpoke), by decide⟩
  complete s := by cases s <;> simp

/-- Embeds a `CubeSpoke` into `CubeStarBar`. -/
@[expose] def CubeSpoke.toBar : CubeSpoke → CubeStarBar
  | .ua => .ua | .ub => .ub | .uc => .uc
  | .ld => .ld | .le => .le | .lf => .lf

/-- Base dual node of the closed 4-step bent-quad walk for spoke `s`:
`.top` for upper spokes (`ua, ub, uc`) and `.ext` for lower spokes (`ld, le, lf`). -/
@[expose] def bentQuadBase : CubeSpoke → PrismDualNode
  | .ua | .ub | .uc => .top
  | .ld | .le | .lf => .ext

/-- Shared `z`-axis edge cancelled in the homological difference for spoke `s`:
`.ext_top` for upper spokes (`ua, ub, uc`) and `.ext_bot` for lower spokes (`ld, le, lf`). -/
@[expose] def bentQuadZAxisEdge : CubeSpoke → PrismDualEdge
  | .ua | .ub | .uc => .ext_top
  | .ld | .le | .lf => .ext_bot

private def bentQuadV1 : CubeSpoke → PrismDualNode
  | .ua => .cad | .ub => .abe | .uc => .bcf
  | .ld => .cfd | .le => .ade | .lf => .bef

private def bentQuadV2 : CubeSpoke → PrismDualNode
  | .ua | .ub | .uc => .ext
  | .ld | .le | .lf => .bot

private def bentQuadV3 : CubeSpoke → PrismDualNode
  | .ua => .abe | .ub => .bcf | .uc => .cad
  | .ld => .ade | .le => .bef | .lf => .cfd

/-- The ordered 4 edges traversed along the bent-quad loop for each Mercedes spoke `s`. -/
@[expose] def bentQuadEdges : CubeSpoke → Fin 4 → PrismDualEdge
  | .ua => ![.top_cad, .ext_cad, .ext_abe, .top_abe]
  | .ub => ![.top_abe, .ext_abe, .ext_bcf, .top_bcf]
  | .uc => ![.top_bcf, .ext_bcf, .ext_cad, .top_cad]
  | .ld => ![.ext_cfd, .cfd_bot, .ade_bot, .ext_ade]
  | .le => ![.ext_ade, .ade_bot, .bef_bot, .ext_bef]
  | .lf => ![.ext_bef, .bef_bot, .cfd_bot, .ext_cfd]

private theorem bentQuad_isLink0 (s : CubeSpoke) :
    prismDualGraph.IsLink (bentQuadEdges s 0) (bentQuadBase s) (bentQuadV1 s) := by
  cases s <;> exact Or.inl ⟨rfl, rfl⟩

private theorem bentQuad_isLink1 (s : CubeSpoke) :
    prismDualGraph.IsLink (bentQuadEdges s 1) (bentQuadV1 s) (bentQuadV2 s) := by
  cases s
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem bentQuad_isLink2 (s : CubeSpoke) :
    prismDualGraph.IsLink (bentQuadEdges s 2) (bentQuadV2 s) (bentQuadV3 s) := by
  cases s
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem bentQuad_isLink3 (s : CubeSpoke) :
    prismDualGraph.IsLink (bentQuadEdges s 3) (bentQuadV3 s) (bentQuadBase s) := by
  cases s <;> exact Or.inr ⟨rfl, rfl⟩

/-- Closed 4-step bent-quad walk in `prismDualGraph` for each Mercedes spoke `s : CubeSpoke`. -/
def bentQuadWalk (s : CubeSpoke) : prismDualGraph.Walk (bentQuadBase s) (bentQuadBase s) :=
  .cons (bentQuadEdges s 0) (bentQuad_isLink0 s) <|
    .cons (bentQuadEdges s 1) (bentQuad_isLink1 s) <|
      .cons (bentQuadEdges s 2) (bentQuad_isLink2 s) <|
        .cons (bentQuadEdges s 3) (bentQuad_isLink3 s) .nil

private theorem bentQuadWalk_def (s : CubeSpoke) :
    bentQuadWalk s =
      .cons (bentQuadEdges s 0) (bentQuad_isLink0 s)
        (.cons (bentQuadEdges s 1) (bentQuad_isLink1 s)
          (.cons (bentQuadEdges s 2) (bentQuad_isLink2 s)
            (.cons (bentQuadEdges s 3) (bentQuad_isLink3 s) .nil))) := rfl

/-- The 4-edge support set of the closed bent-quad walk for Mercedes spoke `s : CubeSpoke`. -/
@[expose] def bentQuadSupportEdges (s : CubeSpoke) : Finset prismDualGraph.edgeSet :=
  {⟨bentQuadEdges s 0, Set.mem_univ _⟩, ⟨bentQuadEdges s 1, Set.mem_univ _⟩,
    ⟨bentQuadEdges s 2, Set.mem_univ _⟩, ⟨bentQuadEdges s 3, Set.mem_univ _⟩}

private theorem walkChain_bentQuadWalk_formula (s : CubeSpoke) :
    walkChain prismDualOrientation ℤ (bentQuadWalk s) =
      Finsupp.single ⟨bentQuadEdges s 0, Set.mem_univ _⟩ 1 +
        (if s = .ua ∨ s = .ub ∨ s = .uc then
          -Finsupp.single ⟨bentQuadEdges s 1, Set.mem_univ _⟩ 1 +
            Finsupp.single ⟨bentQuadEdges s 2, Set.mem_univ _⟩ 1
        else
          Finsupp.single ⟨bentQuadEdges s 1, Set.mem_univ _⟩ 1 -
            Finsupp.single ⟨bentQuadEdges s 2, Set.mem_univ _⟩ 1) -
        Finsupp.single ⟨bentQuadEdges s 3, Set.mem_univ _⟩ 1 := by
  rw [bentQuadWalk_def, walkChain_cons, walkChain_cons, walkChain_cons, walkChain_cons,
    walkChain_nil, add_zero]
  cases s
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .ua) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .ua) (by decide),
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .ua) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .ua) (by decide)]
    simp [sub_eq_add_neg, add_assoc]
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .ub) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .ub) (by decide),
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .ub) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .ub) (by decide)]
    simp [sub_eq_add_neg, add_assoc]
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .uc) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .uc) (by decide),
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .uc) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .uc) (by decide)]
    simp [sub_eq_add_neg, add_assoc]
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .ld) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .ld) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .ld) (by decide),
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .ld) (by decide)]
    simp [sub_eq_add_neg, add_assoc]
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .le) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .le) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .le) (by decide),
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .le) (by decide)]
    simp [sub_eq_add_neg, add_assoc]
  · rw [stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink0 .lf) rfl rfl,
      stepChain_of_tail_eq_and_head_eq _ _ (bentQuad_isLink1 .lf) rfl rfl,
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink2 .lf) (by decide),
      stepChain_of_not_tail_eq_and_head_eq _ _ (bentQuad_isLink3 .lf) (by decide)]
    simp [sub_eq_add_neg, add_assoc]

private theorem cubeStarHead_eq (bar : CubeStarBar) :
    cubeStarHead bar = match bar with
      | .ua => .A | .ub => .B | .uc => .C
      | .ld => .D | .le => .E | .lf => .F
      | .ad => .D | .be => .E | .cf => .F
      | .ae => .E | .bf => .F | .cd => .D := by
  cases bar <;> rfl

private theorem cubeStarTail_eq (bar : CubeStarBar) :
    cubeStarTail bar = match bar with
      | .ua => .U | .ub => .U | .uc => .U
      | .ld => .L | .le => .L | .lf => .L
      | .ad => .A | .be => .B | .cf => .C
      | .ae => .A | .bf => .B | .cd => .C := by
  cases bar <;> rfl

private theorem cubeStarPos_univ (u : CubeStarNode) :
    cubeStarPos ⟨u, Set.mem_univ _⟩ = match u with
      | .U => ![0, 0, 1 / 2]
      | .L => ![0, 0, -1 / 2]
      | .A => ![1, 0, 1 / 2]
      | .B => ![-1 / 2, Real.sqrt 3 / 2, 1 / 2]
      | .C => ![-1 / 2, -Real.sqrt 3 / 2, 1 / 2]
      | .D => ![Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .E => ![-Real.sqrt 3 / 2, 1 / 2, -1 / 2]
      | .F => ![0, -1, -1 / 2] := by
  cases u <;> rfl

private theorem prismDualGrad_eq (u : PrismDualNode) :
    prismDualGrad u = match u with
      | .top => ![0, 0, 1 / 2]
      | .bot => ![0, 0, -1 / 2]
      | .ext => ![0, 0, 0]
      | .abe => ![1 / 2, Real.sqrt 3 / 2, -1 / 2]
      | .bcf => ![-1, 0, -1 / 2]
      | .cad => ![1 / 2, -Real.sqrt 3 / 2, -1 / 2]
      | .ade => ![0, 1, 1 / 2]
      | .bef => ![-Real.sqrt 3 / 2, -1 / 2, 1 / 2]
      | .cfd => ![Real.sqrt 3 / 2, -1 / 2, 1 / 2] := by
  cases u <;> rfl

private theorem bentQuadWalk_forceProjection (s : CubeSpoke) :
    let c := walkChain prismDualOrientation ℤ (bentQuadWalk s)
    forceProjection
        (integralCycleBivectorArea prismDualOrientation prismDualPos4D
          ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩) =
      forceProjection
        (integralCycleBivectorArea prismDualOrientation prismDualPos4D
          (cubeDualCycle s.toBar)) := by
  intro c
  have harea :
      integralCycleBivectorArea prismDualOrientation prismDualPos4D
          ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩ =
        polygonBivectorArea ⟨![prismDualPos4D ⟨bentQuadBase s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV1 s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV2 s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV3 s, Set.mem_univ _⟩]⟩ := by
    simpa [c, bentQuadWalk] using
      integralCycleBivectorArea_walkChain_four prismDualOrientation prismDualPos4D
        (bentQuad_isLink0 s) (bentQuad_isLink1 s) (bentQuad_isLink2 s) (bentQuad_isLink3 s)
  have hrec := cubeDualCycle_reciprocity.1 s.toBar
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
  rw [harea, ← polygonForce_def, polygonForce_four, hrec.1, axialForceOfDensity_apply,
    cubeStarAxialWitness_apply]
  ext i
  cases s <;> fin_cases i <;>
    simp [bentQuadBase, bentQuadV1, bentQuadV2, bentQuadV3, CubeSpoke.toBar,
      cubeStarOrientation_head, cubeStarOrientation_tail, cubeStarHead_eq, cubeStarTail_eq,
      cubeStarPos_univ, prismDualGrad_eq, cross_apply] <;>
    nlinarith [hsq, hcube]

private theorem bentQuadWalk_momentProjection (s : CubeSpoke) :
    let c := walkChain prismDualOrientation ℤ (bentQuadWalk s)
    momentProjection
        (integralCycleBivectorArea prismDualOrientation prismDualPos4D
          ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩) =
      momentProjection
        (integralCycleBivectorArea prismDualOrientation prismDualPos4D
          (cubeDualCycle s.toBar)) := by
  intro c
  have harea :
      integralCycleBivectorArea prismDualOrientation prismDualPos4D
          ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩ =
        polygonBivectorArea ⟨![prismDualPos4D ⟨bentQuadBase s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV1 s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV2 s, Set.mem_univ _⟩,
          prismDualPos4D ⟨bentQuadV3 s, Set.mem_univ _⟩]⟩ := by
    simpa [c, bentQuadWalk] using
      integralCycleBivectorArea_walkChain_four prismDualOrientation prismDualPos4D
        (bentQuad_isLink0 s) (bentQuad_isLink1 s) (bentQuad_isLink2 s) (bentQuad_isLink3 s)
  have hrec := cubeDualCycle_reciprocity.1 s.toBar
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [harea, ← polygonTotalMoment_def, polygonTotalMoment_four, hrec.2.2.2, hrec.1,
    axialForceOfDensity_apply, cubeStarAxialWitness_apply]
  ext i
  cases s <;> fin_cases i <;>
    simp [bentQuadBase, bentQuadV1, bentQuadV2, bentQuadV3, CubeSpoke.toBar,
      cubeStarOrientation_head, cubeStarOrientation_tail, cubeStarHead_eq, cubeStarTail_eq,
      cubeStarPos_univ, prismDualGrad_eq, cross_apply] <;>
    nlinarith [hsq]

/-- **Z-axis edge cancellation, 4-edge support, and bivector equivalence for all 6 Mercedes
spokes**: for every spoke `s : CubeSpoke`, the 4-step bent-quad walk chain vanishes on the shared
`z`-axis edge `bentQuadZAxisEdge s`, has support equal to the 4-edge set `bentQuadSupportEdges s`
of cardinality `4`, and carries the exact same 4D bivector area as `cubeDualCycle s.toBar`. -/
theorem bentQuadWalk_cancels_zAxis_and_has_card_four (s : CubeSpoke) :
    let c := walkChain prismDualOrientation ℤ (bentQuadWalk s)
    c ⟨bentQuadZAxisEdge s, Set.mem_univ _⟩ = 0 ∧
      c.support = bentQuadSupportEdges s ∧
      c.support.card = 4 ∧
      integralCycleBivectorArea prismDualOrientation prismDualPos4D
        ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩ =
      integralCycleBivectorArea prismDualOrientation prismDualPos4D (cubeDualCycle s.toBar) := by
  intro c
  have hformula := walkChain_bentQuadWalk_formula s
  have hz : c ⟨bentQuadZAxisEdge s, Set.mem_univ _⟩ = 0 := by
    change walkChain prismDualOrientation ℤ (bentQuadWalk s)
      ⟨bentQuadZAxisEdge s, Set.mem_univ _⟩ = 0
    rw [hformula]
    cases s <;> simp [bentQuadZAxisEdge, bentQuadEdges, Subtype.ext_iff]
  have hsupp : c.support = bentQuadSupportEdges s := by
    ext ⟨e, _⟩
    rw [Finsupp.mem_support_iff]
    dsimp only [c]
    rw [hformula]
    cases s <;> cases e <;>
      simp [bentQuadSupportEdges, bentQuadEdges, Subtype.ext_iff]
  have hcard : c.support.card = 4 := by
    rw [hsupp]
    cases s <;> decide
  have hbiv :
      integralCycleBivectorArea prismDualOrientation prismDualPos4D
          ⟨c, walkChain_mem_loopCycleSubmodule prismDualOrientation ℤ (bentQuadWalk s)⟩ =
        integralCycleBivectorArea prismDualOrientation prismDualPos4D (cubeDualCycle s.toBar) := by
    apply wrenchBivectorEquiv.injective
    rw [wrenchBivectorEquiv_apply, wrenchBivectorEquiv_apply]
    exact Prod.ext (bentQuadWalk_forceProjection s) (bentQuadWalk_momentProjection s)
  exact ⟨hz, hsupp, hcard, hbiv⟩

private theorem prismBarDualEdge0_eq (bar : PrismBar) :
    prismBarDualEdge0 bar = match bar with
      | .ab | .bc | .ca => .ext_top
      | .de | .ad => .ext_ade
      | .ef | .be => .ext_bef
      | .fd | .cf => .ext_cfd
      | .ae => .ext_abe
      | .bf => .ext_bcf
      | .cd => .ext_cad := by
  cases bar <;> rfl

private theorem prismBarDualEdge1_eq (bar : PrismBar) :
    prismBarDualEdge1 bar = match bar with
      | .ab => .top_abe | .bc => .top_bcf | .ca => .top_cad
      | .de => .ade_bot | .ef => .bef_bot | .fd => .cfd_bot
      | .ad => .ade_cad | .be => .bef_abe | .cf => .cfd_bcf
      | .ae => .abe_ade | .bf => .bcf_bef | .cd => .cad_cfd := by
  cases bar <;> rfl

private theorem prismBarDualEdge2_eq (bar : PrismBar) :
    prismBarDualEdge2 bar = match bar with
      | .ab | .be => .ext_abe
      | .bc | .cf => .ext_bcf
      | .ca | .ad => .ext_cad
      | .de | .ef | .fd => .ext_bot
      | .ae => .ext_ade
      | .bf => .ext_bef
      | .cd => .ext_cfd := by
  cases bar <;> rfl

private theorem cubeDualCycle_coe_eq_walkChain (s : CubeSpoke) :
    (cubeDualCycle s.toBar).1 = walkChain prismDualOrientation ℤ (bentQuadWalk s) := by
  have hwalk := walkChain_bentQuadWalk_formula s
  have hsp := cubeDualCycle_spoke_eq
  cases s with
  | ua =>
    rw [CubeSpoke.toBar, hsp.1, Submodule.coe_sub]
    change (prismDualCycle .ca).1 - (prismDualCycle .ab).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]
  | ub =>
    rw [CubeSpoke.toBar, hsp.2.1, Submodule.coe_sub]
    change (prismDualCycle .ab).1 - (prismDualCycle .bc).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]
  | uc =>
    rw [CubeSpoke.toBar, hsp.2.2.1, Submodule.coe_sub]
    change (prismDualCycle .bc).1 - (prismDualCycle .ca).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]
  | ld =>
    rw [CubeSpoke.toBar, hsp.2.2.2.1, Submodule.coe_sub]
    change (prismDualCycle .fd).1 - (prismDualCycle .de).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]
  | le =>
    rw [CubeSpoke.toBar, hsp.2.2.2.2.1, Submodule.coe_sub]
    change (prismDualCycle .de).1 - (prismDualCycle .ef).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]
  | lf =>
    rw [CubeSpoke.toBar, hsp.2.2.2.2.2, Submodule.coe_sub]
    change (prismDualCycle .ef).1 - (prismDualCycle .fd).1 = _
    rw [prismDualCycle_coe, prismDualCycle_coe, hwalk]
    ext ⟨e, _⟩
    cases e <;>
      simp [bentQuadEdges, prismBarDualEdge0_eq, prismBarDualEdge1_eq, prismBarDualEdge2_eq,
        Subtype.ext_iff]

/-- **Edge cancellation and 4-edge bent-quad support for all 6 Mercedes spokes**: in
`integralLoopCycles prismDualOrientation`, `cubeDualCycle s.toBar` cancels the shared `z`-axis
edge `bentQuadZAxisEdge s`, equals the 4-step closed walk chain `walkChain ... (bentQuadWalk s)`,
and has support equal to the 4-edge set `bentQuadSupportEdges s` of cardinality `4`. -/
theorem bentQuad_cancels_zAxis_and_has_card_four (s : CubeSpoke) :
    (cubeDualCycle s.toBar).1 ⟨bentQuadZAxisEdge s, Set.mem_univ _⟩ = 0 ∧
      (cubeDualCycle s.toBar).1 = walkChain prismDualOrientation ℤ (bentQuadWalk s) ∧
      (cubeDualCycle s.toBar).1.support = bentQuadSupportEdges s ∧
      (cubeDualCycle s.toBar).1.support.card = 4 := by
  have hw := bentQuadWalk_cancels_zAxis_and_has_card_four s
  have hcoe := cubeDualCycle_coe_eq_walkChain s
  refine ⟨?_, hcoe, ?_, ?_⟩
  · rw [hcoe]
    exact hw.1
  · rw [hcoe]
    exact hw.2.1
  · rw [hcoe]
    exact hw.2.2.1

/-- The 3 vertices `(v₀, v₁, v₂)` of the bent-quad loop for spoke `s` other than `.ext`:
* upper spokes: `(.top, .abe, .cad)`, `(.top, .bcf, .abe)`, `(.top, .cad, .bcf)`
* lower spokes: `(.bot, .ade, .cfd)`, `(.bot, .bef, .ade)`, `(.bot, .cfd, .bef)`. -/
@[expose] def bentQuadNonplanarVerts : CubeSpoke → Fin 3 → PrismDualNode
  | .ua => ![.top, .abe, .cad]
  | .ub => ![.top, .bcf, .abe]
  | .uc => ![.top, .cad, .bcf]
  | .ld => ![.bot, .ade, .cfd]
  | .le => ![.bot, .bef, .ade]
  | .lf => ![.bot, .cfd, .bef]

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
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![u₀ 0, u₁ 0, u₂ 0; u₀ 1, u₁ 1, u₂ 1; u₀ 2, u₁ 2, u₂ 2]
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

/-- **Genuine 3D non-planarity of all 6 Mercedes-spoke bent quads**: for every spoke `s`, the 3
spatial displacement vectors `prismDualGrad (bentQuadNonplanarVerts s k) - prismDualGrad .ext`
in `ℝ³` have determinant `-√3 / 4` (for `ua, ub, uc`) or `+√3 / 4` (for `ld, le, lf`), hence
nonzero determinant and `LinearIndependent ℝ` in `ℝ³`. -/
theorem bentQuad_nonplanar_det_ne_zero (s : CubeSpoke) :
    let d : Fin 3 → (Fin 3 → ℝ) :=
      fun k ↦ prismDualGrad (bentQuadNonplanarVerts s k) - prismDualGrad .ext
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![d 0 0, d 0 1, d 0 2; d 1 0, d 1 1, d 1 2; d 2 0, d 2 1, d 2 2]
    M.det = (if s = .ua ∨ s = .ub ∨ s = .uc then -Real.sqrt 3 / 4 else Real.sqrt 3 / 4) ∧
      M.det ≠ 0 ∧
      LinearIndependent ℝ d := by
  intro d M
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdet :
      M.det = if s = .ua ∨ s = .ub ∨ s = .uc then -Real.sqrt 3 / 4 else Real.sqrt 3 / 4 := by
    cases s <;>
      · simp only [M, d, bentQuadNonplanarVerts, Matrix.det_fin_three, Pi.sub_apply,
          prismDualGrad_top, prismDualGrad_bot, prismDualGrad_ext, prismDualGrad_abe,
          prismDualGrad_bcf, prismDualGrad_cad, prismDualGrad_ade, prismDualGrad_bef,
          prismDualGrad_cfd, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, ite_true, ite_false, or_true, true_or, reduceCtorEq, or_self]
        nlinarith [hsq]
  have hne : M.det ≠ 0 := by
    rw [hdet]
    have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    split_ifs
    · exact div_ne_zero (neg_ne_zero.mpr hs) (by norm_num)
    · exact div_ne_zero hs (by norm_num)
  have hd_eq : d = ![d 0, d 1, d 2] := by
    ext k i; fin_cases k <;> rfl
  refine ⟨hdet, hne, ?_⟩
  rw [hd_eq]
  exact linearIndependent_of_det3_ne_zero (d 0) (d 1) (d 2) hne

end BentQuadDualLoops

/-! ### 2. All Six Octahedral-Joint Skew Force Polygons in `vectorReciprocalCubePos` -/

section SkewForcePolygons

/-- Ordered 4-tuple of cube vertices tracing the skew force polygon dual to the 4 octahedral bars
`prismPyramidBars v` incident to joint `v : PrismNode`:
* `A`: `(U, A, D, C)`
* `B`: `(U, B, E, A)`
* `C`: `(U, C, F, B)`
* `D`: `(D, L, F, C)`
* `E`: `(E, L, D, A)`
* `F`: `(F, L, E, B)`. -/
@[expose] def cubeSkewFaceVertices : PrismNode → Fin 4 → CubeStarNode
  | .A => ![.U, .A, .D, .C]
  | .B => ![.U, .B, .E, .A]
  | .C => ![.U, .C, .F, .B]
  | .D => ![.D, .L, .F, .C]
  | .E => ![.E, .L, .D, .A]
  | .F => ![.F, .L, .E, .B]

/-- At every octahedral joint `v`, the 4 cube vertices `cubeSkewFaceVertices v` are distinct. -/
theorem cubeSkewFaceVertices_injective (v : PrismNode) :
    Function.Injective (cubeSkewFaceVertices v) := by
  intro i j hij
  cases v <;> fin_cases i <;> fin_cases j <;> simp_all [cubeSkewFaceVertices]

private theorem vectorReciprocalCubePos_univ (u : CubeStarNode) :
    vectorReciprocalCubePos ⟨u, Set.mem_univ _⟩ = match u with
      | .U => ![0, 0, 0]
      | .A => ![-3 / 2, Real.sqrt 3 / 2, 0]
      | .B => ![0, -Real.sqrt 3, 0]
      | .C => ![3 / 2, Real.sqrt 3 / 2, 0]
      | .D => ![Real.sqrt 3, 0, Real.sqrt 3]
      | .E => ![-Real.sqrt 3 / 2, 3 / 2, Real.sqrt 3]
      | .F => ![-Real.sqrt 3 / 2, -3 / 2, Real.sqrt 3]
      | .L => ![0, 0, Real.sqrt 3] := by
  cases u <;> rfl

private theorem prismPyramidBars_eq (v : PrismNode) :
    prismPyramidBars v = match v with
      | .A => ![.ab, .ae, .ad, .ca]
      | .B => ![.bc, .bf, .be, .ab]
      | .C => ![.ca, .cd, .cf, .bc]
      | .D => ![.de, .fd, .cd, .ad]
      | .E => ![.ef, .de, .ae, .be]
      | .F => ![.fd, .ef, .bf, .cf] := by
  cases v <;> rfl

private theorem prismTail_eq (bar : PrismBar) :
    prismTail bar = match bar with
      | .ab => .A | .bc => .B | .ca => .C
      | .de => .D | .ef => .E | .fd => .F
      | .ad => .A | .be => .B | .cf => .C
      | .ae => .A | .bf => .B | .cd => .C := by
  cases bar <;> rfl

/-- All 8 vertices of `vectorReciprocalCubePos` occupy distinct points in `ℝ³`. -/
theorem vectorReciprocalCubePos_injective : Function.Injective vectorReciprocalCubePos := by
  have hs : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  rintro ⟨u, hu⟩ ⟨w, hw⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases u <;> cases w <;> first | rfl |
    (simp only [vectorReciprocalCubePos_univ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply] at h0 h1 h2;
     linarith)

private def cubeSkewFaceBar (v : PrismNode) (i : Fin 4) : CubeStarBar :=
  cubeOctaBarEquiv.symm (prismPyramidBars v i)

private theorem cubeSkewFace_edge_match (v : PrismNode) (i : Fin 4) :
    if prismTail (prismPyramidBars v i) = v then
      (vectorReciprocalCubeOrientation.tail ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩).1 =
          cubeSkewFaceVertices v i ∧
        (vectorReciprocalCubeOrientation.head ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩).1 =
          cubeSkewFaceVertices v (finRotate 4 i)
    else
      (vectorReciprocalCubeOrientation.tail ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩).1 =
          cubeSkewFaceVertices v (finRotate 4 i) ∧
        (vectorReciprocalCubeOrientation.head ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩).1 =
          cubeSkewFaceVertices v i := by
  cases v <;> fin_cases i <;> decide

/-- **4-bar skew force polygon closure at every octahedral joint `v : PrismNode`**:
for all 6 joints `A, B, C, D, E, F`:
1. Every directed edge `i : Fin 4` of the cube face `cubeSkewFaceVertices v` equals the signed
   axial bar force of `prismAxialWitness` on `prismPyramidBars v i` (`+1` if outgoing from `v`,
   `-1` if incoming).
2. The 4 directed edges sum to `0`.
3. The 4 vertices occupy 4 pairwise distinct points in `ℝ³`.
4. The 3 edge displacements from vertex `0` have determinant `+9 / 2` (on `A, B, C`) or `-9 / 2`
   (on `D, E, F`), hence `Matrix.det ≠ 0` and `LinearIndependent ℝ` (genuine 3D non-planarity). -/
theorem vectorReciprocalCubePos_skewPolygon_closes (v : PrismNode) :
    let p := fun u : CubeStarNode ↦ vectorReciprocalCubePos ⟨u, Set.mem_univ _⟩
    let F := fun bar : PrismBar ↦
      axialForceOfDensity prismPos prismOrientation prismAxialWitness.1 ⟨bar, Set.mem_univ _⟩
    (∀ i : Fin 4,
      p (cubeSkewFaceVertices v (finRotate 4 i)) - p (cubeSkewFaceVertices v i) =
        (if prismTail (prismPyramidBars v i) = v then (1 : ℝ) else -1) •
          F (prismPyramidBars v i)) ∧
    (∑ i : Fin 4, (p (cubeSkewFaceVertices v (finRotate 4 i)) - p (cubeSkewFaceVertices v i))) =
      0 ∧
    Function.Injective (fun i : Fin 4 ↦ p (cubeSkewFaceVertices v i)) ∧
    let d : Fin 3 → (Fin 3 → ℝ) :=
      fun j ↦ p (cubeSkewFaceVertices v j.succ) - p (cubeSkewFaceVertices v 0)
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![d 0 0, d 0 1, d 0 2; d 1 0, d 1 1, d 1 2; d 2 0, d 2 1, d 2 2]
    M.det = (if v = .A ∨ v = .B ∨ v = .C then (9 / 2 : ℝ) else -9 / 2) ∧
      M.det ≠ 0 ∧
      LinearIndependent ℝ d := by
  intro p F
  let d : Fin 3 → (Fin 3 → ℝ) :=
    fun j ↦ p (cubeSkewFaceVertices v j.succ) - p (cubeSkewFaceVertices v 0)
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![d 0 0, d 0 1, d 0 2; d 1 0, d 1 1, d 1 2; d 2 0, d 2 1, d 2 2]
  have hedges : ∀ i : Fin 4,
      p (cubeSkewFaceVertices v (finRotate 4 i)) - p (cubeSkewFaceVertices v i) =
        (if prismTail (prismPyramidBars v i) = v then (1 : ℝ) else -1) •
          F (prismPyramidBars v i) := by
    intro i
    have hbar := vectorReciprocalCubePos_bar_eq_prismForce ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩
    have hequiv :
        cubeOctaEdgeEquiv ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩ =
          ⟨prismPyramidBars v i, Set.mem_univ _⟩ :=
      Subtype.ext (cubeOctaBarEquiv.apply_symm_apply (prismPyramidBars v i))
    rw [hequiv] at hbar
    have hm := cubeSkewFace_edge_match v i
    by_cases htail : prismTail (prismPyramidBars v i) = v
    · simp only [htail, ↓reduceIte, one_smul] at hm ⊢
      have ht : vectorReciprocalCubeOrientation.tail ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩ =
          ⟨cubeSkewFaceVertices v i, Set.mem_univ _⟩ := Subtype.ext hm.1
      have hh : vectorReciprocalCubeOrientation.head ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩ =
          ⟨cubeSkewFaceVertices v (finRotate 4 i), Set.mem_univ _⟩ := Subtype.ext hm.2
      simpa [p, F, ht, hh] using hbar
    · simp only [htail, ↓reduceIte] at hm ⊢
      have ht : vectorReciprocalCubeOrientation.tail ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩ =
          ⟨cubeSkewFaceVertices v (finRotate 4 i), Set.mem_univ _⟩ := Subtype.ext hm.1
      have hh : vectorReciprocalCubeOrientation.head ⟨cubeSkewFaceBar v i, Set.mem_univ _⟩ =
          ⟨cubeSkewFaceVertices v i, Set.mem_univ _⟩ := Subtype.ext hm.2
      rw [ht, hh] at hbar
      have hneg := congrArg Neg.neg hbar
      simpa [p, F, neg_sub, neg_one_smul] using hneg
  have hsum :
      (∑ i : Fin 4, (p (cubeSkewFaceVertices v (finRotate 4 i)) - p (cubeSkewFaceVertices v i))) =
        0 := by
    rw [Fin.sum_univ_four]
    change (p (cubeSkewFaceVertices v 1) - p (cubeSkewFaceVertices v 0)) +
      (p (cubeSkewFaceVertices v 2) - p (cubeSkewFaceVertices v 1)) +
      (p (cubeSkewFaceVertices v 3) - p (cubeSkewFaceVertices v 2)) +
      (p (cubeSkewFaceVertices v 0) - p (cubeSkewFaceVertices v 3)) = 0
    abel
  have hinj : Function.Injective (fun i : Fin 4 ↦ p (cubeSkewFaceVertices v i)) := by
    intro i j hij
    have hin := vectorReciprocalCubePos_injective hij
    exact cubeSkewFaceVertices_injective v (congrArg Subtype.val hin)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdet : M.det = if v = .A ∨ v = .B ∨ v = .C then (9 / 2 : ℝ) else -9 / 2 := by
    cases v <;>
      · simp only [M, d, p, cubeSkewFaceVertices, Matrix.det_fin_three, Pi.sub_apply,
          vectorReciprocalCubePos_univ, Matrix.of_apply, Matrix.cons_val_succ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, ite_true, ite_false, or_true, true_or,
          reduceCtorEq, or_self]
        nlinarith [hsq]
  have hne : M.det ≠ 0 := by
    rw [hdet]
    split_ifs <;> norm_num
  have hd_eq : d = ![d 0, d 1, d 2] := by
    ext k i; fin_cases k <;> rfl
  refine ⟨hedges, hsum, hinj, hdet, hne, ?_⟩
  change LinearIndependent ℝ d
  rw [hd_eq]
  exact linearIndependent_of_det3_ne_zero (d 0) (d 1) (d 2) hne

/-- Explicit 6-joint edge-by-edge skew force-polygon expansion on `vectorReciprocalCubePos`:
* `A`: `U → A → D → C → U` realizes `(F .ab, F .ae, F .ad, -F .ca)`
* `B`: `U → B → E → A → U` realizes `(F .bc, F .bf, F .be, -F .ab)`
* `C`: `U → C → F → B → U` realizes `(F .ca, F .cd, F .cf, -F .bc)`
* `D`: `D → L → F → C → D` realizes `(F .de, -F .fd, -F .cd, -F .ad)`
* `E`: `E → L → D → A → E` realizes `(F .ef, -F .de, -F .ae, -F .be)`
* `F`: `F → L → E → B → F` realizes `(F .fd, -F .ef, -F .bf, -F .cf)`. -/
theorem vectorReciprocalCubePos_joint_skewPolygon_explicit :
    let p := fun u : CubeStarNode ↦ vectorReciprocalCubePos ⟨u, Set.mem_univ _⟩
    let F := fun bar : PrismBar ↦
      axialForceOfDensity prismPos prismOrientation prismAxialWitness.1 ⟨bar, Set.mem_univ _⟩
    (p .A - p .U = F .ab ∧ p .D - p .A = F .ae ∧ p .C - p .D = F .ad ∧ p .U - p .C = -F .ca) ∧
    (p .B - p .U = F .bc ∧ p .E - p .B = F .bf ∧ p .A - p .E = F .be ∧ p .U - p .A = -F .ab) ∧
    (p .C - p .U = F .ca ∧ p .F - p .C = F .cd ∧ p .B - p .F = F .cf ∧ p .U - p .B = -F .bc) ∧
    (p .L - p .D = F .de ∧ p .F - p .L = -F .fd ∧ p .C - p .F = -F .cd ∧ p .D - p .C = -F .ad) ∧
    (p .L - p .E = F .ef ∧ p .D - p .L = -F .de ∧ p .A - p .D = -F .ae ∧ p .E - p .A = -F .be) ∧
    (p .L - p .F = F .fd ∧ p .E - p .L = -F .ef ∧ p .B - p .E = -F .bf ∧ p .F - p .B = -F .cf) := by
  intro p F
  have hj := fun (v : PrismNode) (i : Fin 4) ↦
    (vectorReciprocalCubePos_skewPolygon_closes v).1 i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .A 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .A 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .A 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .A 3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .B 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .B 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .B 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .B 3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .C 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .C 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .C 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .C 3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .D 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .D 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .D 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .D 3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .E 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .E 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .E 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .E 3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .F 0
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .F 1
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .F 2
    · simpa [p, F, cubeSkewFaceVertices, prismPyramidBars_eq, prismTail_eq] using hj .F 3

end SkewForcePolygons

end Papers.arxiv_2603_12093
