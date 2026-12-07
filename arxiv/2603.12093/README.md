# Formalization of *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Dual Legendre stress value at the origin dual node for the octahedral three-prism tensegrity**
   (`arXiv:2603.12093v1`, §3.2.1, parenthetical aside on lines 300–301):
   For the unit-cylinder configuration ($x^2 + y^2 = 1$, $z = \pm 0.5$) with primal stress
   function $f = 0.25$ at all six structural nodes and $f = 0$ at the origin coning pole, the
   source text states that the dual stress function $\phi$ vanishes at the eight
   interior-tetrahedron dual nodes and takes the value $\phi = -1$ at the origin dual node
   ($\mathbf{g} = \mathbf{0}$, dual to the exterior cell where $f = 0.25$ on all six outer
   vertices). Under the paper's Legendre incidence relation $\mathbf{g} \cdot \mathbf{x} - \phi = f$
   at $\mathbf{g} = \mathbf{0}$ and $f = 0.25$, the unique consistent intercept at the origin dual
   node is $\phi = -0.25 = -1/4$ (formalized and verified across all 12 bars in
   `Papers.arxiv_2603_12093.prismDual_ext_legendre_iff`,
   `Papers.arxiv_2603_12093.prismDual_ext_legendre_unique`, and
   `Papers.arxiv_2603_12093.prismBarDualTriangle_reciprocity_neg_quarter` in
   `Papers/arxiv_2603_12093/OctahedralTensegrity.lean`), whereas $\phi = -1$ yields
   $0 - (-1) = 1 \neq 1/4$ (`prism_legendreOrigin_ne_neg_one`) and produces a nonzero internal
   bending/torsional moment at joint $A$ on bar $ab$
   (`prismBarDualTriangle_ab_internalMoment_ne_zero_of_neg_one`).

## Source & Attribution

- **Title**: *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*
- **Author(s)**: Allan McRobie
- **Copyright**: Copyright © 2026 Allan McRobie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12093 (`arXiv:2603.12093v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), of the mathematical framework and examples in Allan McRobie's preprint *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093v1`).

The formalization covers all compiled mathematical content of `main.tex` (Sections 1–4 up to `\end{document}`) and all 11 source figures (`Figures/*.pdf`):

- **Section 2 (Homology of loops, §§2–2.3; Figs. 1–4)**: cellular chain groups $C_0(G; R)$ and $C_1(G; R)$, the cellular boundary map $\partial : C_1 \to C_0$, cycle spaces $Z_1 = \ker \partial$, orientation-freedom isomorphisms, forest acyclicity, spanning-tree fundamental loop bases with unimodular $\{-1, 0, 1\}$ coefficients, cyclomatic counting ($e - v + 1$ for connected frames and $e - v + N$ in general), statically determinate tree equilibrium, the exact 6-node 10-bar Fig. 1 multigraph (`Fig1Graph.pdf`, with parallel bars $g, j : p \to q$, pendant bar $h : z \to r$, and thick spanning tree $\{a, c, f, g, h\}$), 4D stress space $\mathbb{R}^4$ and six bivector projections $\bigwedge^2 \mathbb{R}^4$ (`SixProjections.pdf`: forces in $ij, jk, ki$ planes and total moments about the origin in $ih, jh, kh$ planes), polygonal dual-loop areas and 5-gon realizability, lever-arm moment decomposition $M_{\mathrm{total}} = M_{\mathrm{int}} + x \times F$, non-existence of purely 3D ($h=0$) axial dual loops for off-origin bars, 4D Legendre polyhedral lifting, the completeness isomorphism $\mathrm{RigidFrameSelfStress} \simeq Z_1(G; \mathbb{R}) \otimes \bigwedge^2 \mathbb{R}^4$, cut-face sign conventions (`SignConvention.pdf`) and the $6(e - v + 1)$ self-stress dimension theorem, the Force Method (static tree equilibrium and affine self-stress superposition; linear-elastic compatibility is set aside by the author in §2.2), and the 6-node 9-bar loop-decomposition benchmark (`LoopDecomposition.pdf`: FORM spanning tree $\{a, b, f, i, k\}$ with all five tree-bar superpositions and FORCE $W_4$ wheel dual loops realizing $\dim = 24$).
- **Section 3 (Examples, §§3.1–3.2.1; Figs. 5–11)**: purely axial self-stress subspace and the valence-4 no-three-coplanar uniqueness theorem ($\dim \le 1$); the $K_5$ rigid frame ($\dim = 36$, `K5.pdf` star spanning tree $\{a, b, c, w\}$ and tree-bar superpositions $A = -Q + R + X$, $B = P + Y - R$) and all six $K_5$ varieties (`K5varieties.pdf`, together with the 2D $K_4$ coned-triangle and cross-braced-quad warmups): 3D interior hub (`k5Pos`, $\dim_{\mathrm{axial}} = 1$, 4D 5-cell Legendre dual), 3D exterior hub (`k5ExteriorHubPos`, $\dim_{\mathrm{axial}} = 1$, mixed spoke signs, 4D 5-cell Legendre dual), 3D-coned planar $K_4$ (`k5PlanarConedPos`), 2D 1-crossing $K_5$ (`k5OneCrossingPos3D`) with crossing-planarized 6-node 12-bar triangulation ($E = 3V - 6$), Airy/Maxwell reciprocal, and crossing-parallelogram pushforward, regular pentagram (`k5PentagonPos`), and coned square (`k5SquareInnerPos`), each with a non-degenerate 4D 5-cell lift ($\det \ne 0$); the octahedral three-prism tensegrity (`PrismFirst.pdf`, `PrismDecomposition.pdf`, `PrismTensegRecip34Both2.pdf`, `FormForcMinkCombined.pdf`: $\dim = 42$ rigid vs. $\dim_{\mathrm{axial}} = 1$ at $30^\circ$ twist, 9-node 4D Legendre dual, all six ghost zero-area bow-tie quads `A0..F0`, 5-faced equilibrium pyramid closures at every joint $A..F$, and $h=0$ impossibility); and the cubic Mercedes-star three-prism tensegrity (`PrismSecond.pdf`: $\dim = 30$, $Q_3$ isomorphism, all six radial spoke bent-quad homological sums with $z$-axis cancellation and $\det \ne 0$, and Vector-based Graphic Statics cube-octahedron skew force-polygon reciprocity across all six joints $A..F$).
- **Figures and future-paper scope**: All 11 source figures (`Fig1Graph.pdf`, `SixProjections.pdf`, `LoopDecomposition.pdf`, `SignConvention.pdf`, `K5varieties.pdf`, `K5.pdf`, `PrismFirst.pdf`, `PrismDecomposition.pdf`, `PrismTensegRecip34Both2.pdf`, `FormForcMinkCombined.pdf`, and `PrismSecond.pdf`) were visually inspected from the distributed source archive (`Figures/`) and formalized directly; higher-dimensional CW-complex cell liftings and kinematic Virtual Work are explicitly deferred by the author to subsequent papers in the sequence (§1, §4). See `## Formalization Notes` for the Legendre dual origin-node intercept discrepancy ($\phi = -0.25$ vs. $\phi = -1$) in §3.2.1.

## Module Map

| File | Paper Section | Key Declarations |
|---|---|---|
| [`LoopHomology.lean`](Papers/arxiv_2603_12093/LoopHomology.lean) | §2 (Chain groups, cycles, spanning trees) | `nodeChainGroup`, `edgeChainGroup`, `frameBoundary`, `loopCycleSubmodule`, `reorientCycleEquiv`, `fundamentalLoopBasis`, `frameBoundaryTreeEquiv`, `finrank_loopCycleSubmodule_eq_cyclomaticNumber` |
| [`CutsAndBenchmark.lean`](Papers/arxiv_2603_12093/CutsAndBenchmark.lean) | §2, §2.1, §2.3 (Cut conventions, Fig. 1 multigraph & Fig. 3 FORM tree) | `CutFace`, `signedFundamentalLoop`, `cutFaceLoop_opposite`, `signedFundamentalLoopBasis`, `fig1Graph`, `fig1Graph_not_simple`, `fig1CycleT`, `fig1CycleU`, `fig1WalkU`, `fig3Graph`, `fig3SpanningTree_isSpanningTree` |
| [`StressBivectors.lean`](Papers/arxiv_2603_12093/StressBivectors.lean) | §2.1, §3.2.1 (4D bivector areas & Legendre lifting) | `wrenchBivectorEquiv`, `polygonBivectorArea`, `polygonTotalMoment`, `polygonBivectorArea_five_surjective`, `internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan`, `polygonForce_map_embed3D_zero_three`, `legendreLift4D`, `legendreLift4D_reciprocity` |
| [`DualLoops.lean`](Papers/arxiv_2603_12093/DualLoops.lean) | §2.1, §2.2 (Completeness & $6(e-v+1)$ dimension) | `RigidFrameStressState`, `totalMomentTail_apply`, `equilibrium_iff_totalMoment_eq`, `RigidFrameSelfStress`, `rigidFrameSelfStressCycleEquiv`, `rigidFrameSelfStressCutEquiv`, `exists_pentagon_realizing_selfStress`, `finrank_rigidFrameSelfStress_eq_of_connected` |
| [`ForceMethod.lean`](Papers/arxiv_2603_12093/ForceMethod.lean) | §2.2 (Force Method static equilibrium & superposition) | `rigidFrameSelfStress_eq_bot_of_isForest`, `existsUnique_rigidFrameEquilibrium_of_isTree`, `rigidFrameEquilibrium_iff_sub_mem_selfStress` |
| [`AxialLoops.lean`](Papers/arxiv_2603_12093/AxialLoops.lean) | §3.1, §3.2.1 (Axial self-stresses & valence-4 uniqueness) | `AxialSelfStress`, `axialToRigidSelfStress`, `exists_axialToRigidSelfStress_eq_of_totalMoment`, `IsFourValentNoThreeCoplanar`, `finrank_axialSelfStress_le_one_of_fourValent`, `finrank_axialSelfStress_eq_one_of_ne_zero` |
| [`K5Frame.lean`](Papers/arxiv_2603_12093/K5Frame.lean) | §2.1, §3.1 (Fig. 3 FORM/FORCE $W_4$ & $K_5$ rigid frame) | `fig3_finrank_rigidFrameSelfStress`, `fig3_wrench_treeBar_f`, `fig3ForceGraph`, `fig3DualLoopSelfStress`, `k5Graph`, `k5GraphIsoCompleteGraph`, `k5_euler_planar_obstruction`, `k5SpanningTree`, `k5_fundamentalLoop_p`, `k5_wrench_treeBar_a`, `k5_wrench_treeBar_b`, `k5_finrank_rigidFrameSelfStress` |
| [`K5Axial.lean`](Papers/arxiv_2603_12093/K5Axial.lean) | §3.1 (Interior 3D $K_5$ truss, 5-cell Legendre dual & coned $K_4$) | `k5Pos`, `k5_isFourValent`, `k5AxialWitness`, `k5_finrank_axialSelfStress`, `k5DualPos4D`, `k5_dualLoop_superposition_a`, `k5LegendreSelfStress`, `k5LegendreSelfStress_exists_axial_ne_zero`, `k5PlanarConedPos`, `k5PlanarConedAxialWitness` |
| [`K5Varieties.lean`](Papers/arxiv_2603_12093/K5Varieties.lean) | §3.1 (Exterior-hub 3D $K_5$, 5-cell dual & 2D $K_4$ warmups) | `k5_hub_mem_convexHull`, `k5ExteriorHubPos`, `k5ExteriorHub_notMem_convexHull`, `k5ExteriorHubAxialWitness`, `k5ExteriorHub_finrank_axialSelfStress`, `k5ExteriorLegendreSelfStress_eq_eighth_axial`, `k4GraphIsoCompleteGraph`, `k4ConedTriangleAxialWitness`, `k4ConedTriangleLift3D_proj_and_det`, `k4CrossQuadAxialWitness`, `k4CrossQuadLift3D_proj_and_det` |
| [`K5PlanarAndConed.lean`](Papers/arxiv_2603_12093/K5PlanarAndConed.lean) | §3.1 (2D $K_5$ varieties, crossing Airy dual & 4D 5-cell lifts) | `k5OneCrossingPos3D`, `k5OneCrossing_bars_b_x_intersect`, `k5PlanarGraph`, `k5Planar_euler_planar_equality`, `k5Planar_airy_incidence`, `k5PlanarMaxwellAxialWitness`, `k5OneCrossingAxialWitness`, `k5PentagonPos`, `k5PentagonAxialWitness`, `k5SquareInnerPos`, `k5SquareInnerAxialWitness`, `k5InteriorLift4D_proj_and_det`, `k5SquareInnerLift4D_proj_and_det` |
| [`OctahedralTensegrity.lean`](Papers/arxiv_2603_12093/OctahedralTensegrity.lean) | §3.2.1 (Octahedral three-prism tensegrity & 4D Legendre dual) | `prismGraph`, `prism_finrank_rigidFrameSelfStress`, `prism_isFourValent`, `prismAxialWitness`, `prism_finrank_axialSelfStress`, `prismDualGrad`, `prismDualPhi`, `prismDual_ext_legendre_iff`, `prismBarDualTriangle_reciprocity_neg_quarter` |
| [`OctahedralDualFaces.lean`](Papers/arxiv_2603_12093/OctahedralDualFaces.lean) | §3.2.1 (Ghost bow-tie quads `A0..F0`, 5-faced pyramids & 3D obstruction) | `prismZeroQuad`, `prismZeroQuad_diagonals_collinear`, `prismZeroQuad_bivectorArea_eq_zero`, `prism_pyramid_bivector_sum_eq_zero`, `prism_nodeA_pyramid_bivector_sum_eq_zero`, `prism_no_3D_dual_polygons_for_axialSelfStress` |
| [`CubeTensegrity.lean`](Papers/arxiv_2603_12093/CubeTensegrity.lean) | §3.2.1 (Cubic Mercedes-star tensegrity, $Q_3$ & dual cycle framework) | `cubeStarGraph`, `cubeStar_finrank_rigidFrameSelfStress`, `cubeStarIsoCube3`, `cubeStarPos`, `cubeStarAxialWitness`, `cubeDualCycle`, `bentQuad_ua_cancels_zAxis_and_has_card_four`, `bentQuad_ua_nonplanar_det_ne_zero`, `cubeDualCycle_reciprocity`, `vectorReciprocalCubePos_bar_eq_prismForce` |
| [`CubeDualAndReciprocity.lean`](Papers/arxiv_2603_12093/CubeDualAndReciprocity.lean) | §3.2.1 (All 6 spoke bent quads & 6-joint skew force polygons) | `CubeSpoke`, `bentQuadWalk`, `bentQuad_cancels_zAxis_and_has_card_four`, `bentQuad_nonplanar_det_ne_zero`, `cubeSkewFaceVertices`, `vectorReciprocalCubePos_skewPolygon_closes`, `vectorReciprocalCubePos_joint_skewPolygon_explicit` |

## Correspondence Summary

| Source Statement / Topic | Lean Declaration | Module | Status |
|---|---|---|---|
| Chain groups $C_0, C_1$ and boundary $\partial(e) = \mathrm{head}(e) - \mathrm{tail}(e)$ (§2) | `nodeChainGroup`, `edgeChainGroup`, `frameBoundary` | `LoopHomology.lean` | Proved |
| Orientation freedom on bar directions (§2) | `reorientChainEquiv`, `reorientCycleEquiv` | `LoopHomology.lean` | Proved |
| Cycle space $Z_1 = \ker \partial$ & spanning-tree basis of rank $e - v + 1$ (§2) | `fundamentalLoopBasis`, `finrank_loopCycleSubmodule_eq_cyclomaticNumber` | `LoopHomology.lean` | Proved |
| Statically determinate tree equilibrium (§2, §2.2) | `frameBoundaryTreeEquiv`, `existsUnique_frameBoundary_eq_of_isTree` | `LoopHomology.lean` | Proved |
| Cut-face sign conventions, Fig. 1 multigraph & Fig. 3 FORM tree (§2, §2.1, §2.3) | `signedFundamentalLoop`, `fig1Graph_not_simple`, `fig1CycleT`, `fig1CycleU`, `fig3SpanningTree_isSpanningTree` | `CutsAndBenchmark.lean` | Proved |
| 4D bivector projections $(F, M_{\mathrm{total}})$ & dual-loop polygon areas (§2.1) | `wrenchBivectorEquiv`, `polygonBivectorArea`, `polygonBivectorArea_five_surjective` | `StressBivectors.lean` | Proved |
| Lever-arm total-moment conservation & nodal equilibrium (§2.1) | `totalMomentTail_apply`, `equilibrium_iff_totalMoment_eq` | `DualLoops.lean` | Proved |
| Purely 3D ($h=0$) axial obstruction for bars missing the origin (§2.1, §3.2.1) | `internalMoment_ne_zero_of_stressCoord_eq_zero_of_notMem_affineSpan` | `StressBivectors.lean` | Proved |
| Completeness & $6(e-v+1)$ self-stress count (§2.1, §2.2) | `rigidFrameSelfStressCycleEquiv`, `rigidFrameSelfStressCutEquiv`, `finrank_rigidFrameSelfStress_eq_of_connected` | `DualLoops.lean` | Proved |
| Force Method static tree equilibrium and superposition (§2.2) | `existsUnique_rigidFrameEquilibrium_of_isTree`, `rigidFrameEquilibrium_iff_sub_mem_selfStress` | `ForceMethod.lean` | Proved |
| Purely axial uniqueness for 4-valent no-3-coplanar frames (§3.2.1) | `IsFourValentNoThreeCoplanar`, `finrank_axialSelfStress_le_one_of_fourValent`, `finrank_axialSelfStress_eq_one_of_ne_zero` | `AxialLoops.lean` | Proved |
| Fig. 3 FORM/FORCE $W_4$ benchmark & $K_5$ rigid-frame homology (§2.1, §3.1) | `fig3_finrank_rigidFrameSelfStress`, `fig3_wrench_treeBar_f`, `fig3DualLoopSelfStress`, `k5_finrank_rigidFrameSelfStress`, `k5_wrench_treeBar_a`, `k5_wrench_treeBar_b` | `K5Frame.lean` | Proved |
| General-position interior 3D $K_5$ truss, 5-cell dual & coned $K_4$ (§3.1) | `k5_finrank_axialSelfStress`, `k5LegendreSelfStress_exists_axial_ne_zero`, `k5PlanarConedAxialWitness` | `K5Axial.lean` | Proved |
| Exterior-hub 3D $K_5$, 5-cell Legendre dual & 2D $K_4$ warmups (§3.1) | `k5ExteriorHub_notMem_convexHull`, `k5ExteriorLegendreSelfStress_eq_eighth_axial`, `k4ConedTriangleLift3D_proj_and_det`, `k4CrossQuadLift3D_proj_and_det` | `K5Varieties.lean` | Proved |
| 1-crossing Airy/Maxwell planarized $K_5$, pentagram, coned square & 4D 5-cell lifts (§3.1) | `k5Planar_airy_incidence`, `k5PlanarMaxwellAxialWitness`, `k5OneCrossingAxialWitness`, `k5PentagonAxialWitness`, `k5SquareInnerAxialWitness`, `k5InteriorLift4D_proj_and_det`, `k5SquareInnerLift4D_proj_and_det` | `K5PlanarAndConed.lean` | Proved |
| Octahedral three-prism tensegrity & 4D Legendre dual (§3.2.1) | `prism_finrank_rigidFrameSelfStress`, `prism_finrank_axialSelfStress`, `prismDual_ext_legendre_iff`, `prismBarDualTriangle_reciprocity_neg_quarter` | `OctahedralTensegrity.lean` | Proved |
| Six ghost zero-area bow-tie quads `A0..F0`, 5-faced pyramids & $h=0$ impossibility (§3.2.1) | `prismZeroQuad`, `prismZeroQuad_bivectorArea_eq_zero`, `prism_pyramid_bivector_sum_eq_zero`, `prism_nodeA_pyramid_bivector_sum_eq_zero`, `prism_no_3D_dual_polygons_for_axialSelfStress` | `OctahedralDualFaces.lean` | Proved |
| Cubic (Mercedes-star) tensegrity, $Q_3$ & Vector-based Graphic Statics (§3.2.1) | `cubeStar_finrank_rigidFrameSelfStress`, `cubeStarIsoCube3`, `cubeDualCycle_reciprocity`, `vectorReciprocalCubePos_bar_eq_prismForce` | `CubeTensegrity.lean` | Proved |
| All 6 radial spoke bent-quad dual loops & 6-joint skew force polygons (§3.2.1) | `bentQuad_cancels_zAxis_and_has_card_four`, `bentQuad_nonplanar_det_ne_zero`, `vectorReciprocalCubePos_skewPolygon_closes`, `vectorReciprocalCubePos_joint_skewPolygon_explicit` | `CubeDualAndReciprocity.lean` | Proved |

## Verification

- `lake build` — passed (`0` errors, `0` warnings).
- `runLinter` (`.lake/packages/PaperLib/scripts/runLinter.lean --no-build`, all 14 modules) — passed.
- `lake exe module-system Papers.arxiv_2603_12093.*` (all 14 modules) — passed.
- Axiom audit (`lake exe axioms` across all 14 `Papers.arxiv_2603_12093.*` modules, 3,897 declarations): standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
