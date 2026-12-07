# The Existence and Stability of Generalized Multi-Source Weber Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, and theorems in:

- **Title**: *The Existence and Stability of Generalized Multi-Source Weber Problems*
- **Authors**: V. S. T. Long, N. M. Nam, T. H. Tai, C. Tammer
- **e-Print**: [`arXiv:2607.27900`](https://arxiv.org/abs/2607.27900) (`math.OC`, 2026)

## Scope

All formalizable definitions, examples, lemmas, propositions, and theorems from Sections 2–6 of
`arXiv:2607.27900` are formalized inside `namespace Papers.arxiv_2607_27900` and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In results that divide by $\|F\|$ or $\|F^\circ\|$ (such as `minTimePt_div_setNorm_polarSet_le`,
`isCompact_globalSolSet_iff`, `unbounded_globalSolSet_of_far_center`,
`isCompact_globalSolSet_of_pairwiseDisjoint`, `exists_radius_attainingCenters_eq`,
`abs_componentTime_sub_le`, and the solution-mapping stability theorems in Sections 5–6), the
ambient Euclidean dimension $d \ge 1$ is recorded explicitly via `[NeZero d]`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2607_27900.*`) |
|:--- |:--- |:--- |
| Sections 2–3 (Preliminaries & Problem Formulation) | [`Papers/arxiv_2607_27900/Basic.lean`](Papers/arxiv_2607_27900/Basic.lean) | `Euclid`, `CenterSpace`, `CompactTarget`, `polarSet`, `setNorm`, `minTime`, `minTimePt`, `weberObj`, `optimalValue`, `globalSolSet`, `enlargement`, `minTime_eq_sInf_gauge`, `lipschitzWith_minTime`, `minTimePt_triangle`, `isCompact_enlargement` |
| Section 4.1 (Global Optimal Solutions) | [`Papers/arxiv_2607_27900/GlobalSolutions.lean`](Papers/arxiv_2607_27900/GlobalSolutions.lean) | `continuous_weberObj`, `nonempty_globalSolSet`, `isClosed_globalSolSet`, `isCompact_globalSolSet_one`, `convex_globalSolSet_one`, `exampleUnboundedSolSet_unbounded`, `isCompact_globalSolSet_iff`, `attractionSet`, `IsAttractive`, `naturalCluster`, `naturalCluster_eq_sdiff`, `outlierRadius`, `drop_far_center_mem_globalSolSet`, `unbounded_globalSolSet_of_far_center`, `isCompact_globalSolSet_of_pairwiseDisjoint`, `mem_enlargement_of_mem_globalSolSet_of_pairwiseDisjoint` |
| Section 4.2 (Local Optimal Solutions) | [`Papers/arxiv_2607_27900/LocalSolutions.lean`](Papers/arxiv_2607_27900/LocalSolutions.lean) | `IsLocalOptimalSol`, `IsStrictLocalOptimalSol`, `localSolSet`, `globalSolSet_subset_localSolSet`, `attractedIndices`, `attainingCenters`, `exists_radius_attainingCenters_eq`, `singleSourceWeberObj`, `IsGlobalSingleSourceSol`, `isLocalOptimalSol_of_singleSourceGlobal`, `isLocalOptimalSol_iff_singleSourceGlobal_of_convex` |
| Section 5 (Lipschitz Continuity) | [`Papers/arxiv_2607_27900/Stability.lean`](Papers/arxiv_2607_27900/Stability.lean) | `paramSpaceDist`, `componentTime`, `abs_componentTime_sub_le`, `lipschitzWith_componentTime`, `clusterMinTime`, `abs_clusterMinTime_sub_le`, `lipschitzWith_clusterMinTime`, `abs_weberObj_sub_le`, `lipschitzWith_weberObj`, `abs_optimalValue_sub_le`, `lipschitzWith_optimalValue` |
| Section 6 (Stability of Solution Mappings) | [`Papers/arxiv_2607_27900/Stability.lean`](Papers/arxiv_2607_27900/Stability.lean) | `IsClosedMapAt`, `IsInnerSemicontinuousAt`, `globalSolMap`, `isGraphClosed_globalSolMap`, `isClosedMapAt_globalSolMap`, `isUpperContinuousAt_globalSolMap`, `eventually_isCompact_globalSolSet`, `localSolMap`, `isInnerSemicontinuousAt_localSolMap`, `isLowerContinuousAt_localSolMap` |
| Root Export | [`Papers/arxiv_2607_27900.lean`](Papers/arxiv_2607_27900/) | Re-exports `Basic`, `GlobalSolutions`, `LocalSolutions`, and `Stability` |

## Source & Attribution

- **Title**: *The Existence and Stability of Generalized Multi-Source Weber Problems*
- **Authors**: V. S. T. Long, N. M. Nam, T. H. Tai, C. Tammer
- **Source**: [`arXiv:2607.27900v1`](https://arxiv.org/abs/2607.27900)
- **Copyright**: Copyright (c) 2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
  [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties
  (see Section 5 of the legalcode).
- **Adaptation notice**: This Lean 4 formalization is an AI-generated adapted work translating the
  mathematical statements and proofs of `arXiv:2607.27900` into formal Lean 4 code. No endorsement
  by the original authors is implied.
