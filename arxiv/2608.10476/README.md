# Finite Good Witnesses for Generalized Curve Projections at the Rectifiable Endpoint

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Finite Good Witnesses for Generalized Curve Projections at the Rectifiable Endpoint*
- **Author(s)**: Caleb Marshall
- **Copyright**: Copyright © 2026 Caleb Marshall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10476 (`arXiv:2608.10476v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, and counterexample in `arXiv:2608.10476v1`, inside `namespace Papers.arxiv_2608_10476`. All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses.

Mathematical objects are stated directly on shared canonical carriers:
- Ambient Euclidean spaces `EuclideanSpace ℝ (Fin d)` (`Euc d`), Hausdorff measures `μH[1]`, `1`-rectifiable sets (`TauCeti.CountablyRectifiable 1`), purely `1`-unrectifiable sets (`MeasureTheory.PurelyUnrectifiable`), and Lipschitz area/multiplicity formulas;
- Embedded $C^k$ and $C^\infty$ submanifolds (`Manifold.IsEmbeddedSubmanifold`), submanifold tangent spaces (`Manifold.submanifoldTangentSubspace`), and local diffeomorphisms (`PartialDiffeomorph`, `OpenPartialHomeomorph`);
- Symmetric convex bodies, polar bodies, polytopes, Minkowski gauges, and polyhedral norms (`ConvexBody`, `ConvexBody.polarBody`, `Convex.IsPolytope`, `NormedSpace.IsPolyhedral`), together with Gibbs--Boltzmann `Finset.logSumExp` and `Finset.softmax` regularizations and autonomous/non-autonomous ODE flows (`ODE.globalSolution`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1 (Introduction) & §4.2 (Parameterized definitions) | `Papers/arxiv_2608_10476/Defs.lean` | `IsRectifiable1Set`, `HasGoodWitnessFor`, `HasGoodWitnessProperty` (Def. 1.1), `IsGoodWitnessParam`, `IsGoodWitnessTupleOn`, `badParameters`, `goodParameters`, `IsCriticalHypersurfaceOn`, `IsTangentialImmersionOn`, `IsAdmissibleOn` (Def. 1.3), `IsFoldNondegenerateAt`, `IsFoldNondegenerateOn` (Def. 1.5). |
| §1.1 (Federer's Projection Theorem & $d$-lines) | `Papers/arxiv_2608_10476/FedererProjection.lean` | `federerProjection`, `federerProjection_toReal` (Thm. 1.2), `hasGoodWitnessProperty_orthoCoordProj`, `federer_d_linearForms`, `federer_d_lines`. |
| §2 (Pinned distances) & §3 (Planar radial projections) | `Papers/arxiv_2608_10476/PinnedAndRadial.lean` | `pinnedSqDist_isFoldNondegenerate`, `pinnedSqDist_isAdmissible` (Prop. 2.1), `pinnedDist_finiteWitness`, `pinnedDist_badSet_subset_affineSubspace` (Cor. 2.2), `stablePinnedDistWitnesses` (Cor. 2.3), `radialAngle_criticalSetOn`, `radialAngle_isCriticalHypersurfaceOn`, `radialAngle_tangentialRank_zero`, `radialAngle_not_isTangentialImmersionOn`, `radialAngle_not_isFoldNondegenerateAt` (Prop. 3.1), `stableRadialWitnesses` (Prop. 3.2). |
| §4.1–§4.2 (Generalized curve projections & exceptional sets) | `Papers/arxiv_2608_10476/CurveProjections.lean` | `curvedFedererProjectionOn`, `curvedFedererProjection` (Thm. 4.1), `dCurvesProjectionOn`, `dCurvesProjection` (Cor. 4.2), `goodWitness_of_isAdmissible`, `hasGoodWitnessProperty_of_isAdmissible` (Thm. 1.4), `badParameters_disjoint_admissibleTuples`, `badParameters_subset_affineSubspace` (Prop. 4.5), `localGoodParameterNeighbourhood` (Thm. 4.6). |
| §4.3–§4.4 (Fold stability, escaping critical line & Peres--Schlag comparison) | `Papers/arxiv_2608_10476/FoldStability.lean` | `localFoldStability` (Thm. 4.9), `stableGoodWitnessNeighbourhoods` (Thm. 4.10), `introStableFiniteWitnesses` (Thm. 1.6), `globalStableGoodWitnessNeighbourhoods` (Cor. 4.11), `isOpen_goodParameters` (Prop. 4.12), `escapingCriticalLine` global instability counterexample (Ex. 4.13), `IsPeresSchlagOrderZero`, `squaredDistance_isPeresSchlagOrderZero`, `collinearPins3_not_isFoldNondegenerate` (§4.4). |
| §5.1, §5.2.1 & §5.3 (Anisotropic distances, strictly convex Bregman folds & prescribed $C^2$ folds) | `Papers/arxiv_2608_10476/ExoticExamples.lean` | `anisotropicDistance_isFoldNondegenerate` (Prop. 5.1), `anisotropicDistance_badSet_subset_affineSubspace` (Cor. 5.2), `bregman_isFoldNondegenerate`, `bregman_isAdmissible` (Prop. 5.3), `prescribedFold_criticalSet`, `prescribedFold_isFoldNondegenerate` (Prop. 5.9), `prescribedFold_badSet_subset_affineSubspace` (Cor. 5.10), `prescribedFold_not_isPeresSchlagOrderZero_univ`. |
| §5.2.2 (Polyhedral norms & log-sum-exp Bregman regularization) | `Papers/arxiv_2608_10476/PolyhedralRegularization.lean` | `polyhedralUnitBall`, `polarPolytope`, `polarVertices`, `polyhedralNorm_eq_sup_polarVertices`, `polyhedralLogSumExp`, `polyhedralLogSumExp_bounds`, `polyhedralLogSumExp_uniform_tendsto`, `hessian_polyhedralLogSumExp_pos`, `exists_diffeomorphism_gradient_polyhedralLogSumExp`, `range_gradient_polyhedralLogSumExp_subset_interior`, `polyhedralBregmanWitness` (Cor. 5.5), `stablePolyhedralBregmanPins` (Cor. 5.6). |
| §5.2.2 (Bregman spheres, smooth variation & normal velocity) | `Papers/arxiv_2608_10476/BregmanSpheres.lean` | `bregmanBall`, `bregmanSphere`, `bregmanUnitNormal`, `isEmbeddedSubmanifold_bregmanSpaceTime`, `smoothVariationBregmanSpheres_flow`, `bregmanSphere_normalVelocity` (Prop. 5.7 Parts (1)–(2)). |
| §5.2.2 (Rescaled Bregman spheres & Hessian ellipsoids) | `Papers/arxiv_2608_10476/BregmanEllipsoids.lean` | `rescaledBregmanSphere`, `bregmanEllipsoid`, `uniform_hessian_lower_bound`, `bregmanEllipsoidNormal`, `bregmanTaylorQuad`, `bregmanTaylorQuad_contDiff`, `mem_rescaledBregmanSphere_iff_bregmanTaylorQuad` (Prop. 5.7 Part (3)). |
| §5.2.2 (Hessian-ellipsoid $C^\infty$ asymptotics) | `Papers/arxiv_2608_10476/BregmanAsymptotics.lean` | `bregmanRescaledSphere_normalGraph_tendsto`, `bregmanRescaledSphere_normalGraph_tendsto_nhds`, `bregmanRescaledSphere_normalGraph_tendsto_polyhedral` (Prop. 5.7 Part (3)). |
| §5.2.2 (Dual Bregman exceptional submanifolds) | `Papers/arxiv_2608_10476/BregmanDualExceptional.lean` | `polyhedralDualFn`, `bregmanFn_eq_polyhedralDualFn`, `polyhedralBregmanExceptionalSet` `(d - 2)`-dimensional exceptional-parameter bounds (Cor. 5.8). |
| Appendix A (Differential geometry of curve projections) | `Papers/arxiv_2608_10476/DifferentialGeometry.lean` | `manifoldInverseFunction`, `embeddedSubmanifoldInverseFunction_bilipschitz` (Prop. A.1), `restrictedRankEquivalences` (Prop. A.2), `regularLevelSet_submanifold`, `kernelTransversalityCriterion` (Prop. A.3), `IsFoldNondegenerateOn.isAdmissibleOn` (Lem. 4.8). |
