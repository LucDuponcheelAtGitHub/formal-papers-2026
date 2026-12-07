# Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions, theorems, corollaries, and explicit examples in Jongha Lee, Suhwan Lee, and Jae Won Lee, *Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations* (`arXiv:2609.00668`).

## Source & Attribution

- **Title**: *Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations*
- **Author(s)**: Jongha Lee, Suhwan Lee, Jae Won Lee
- **Copyright**: Copyright © 2026 Jongha Lee, Suhwan Lee, Jae Won Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00668 (`arXiv:2609.00668v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical items in `arXiv:2609.00668` (Definitions 2.1, 2.2, 2.4, 2.7, 3.12; Lemmas 2.6, 2.8, 2.10, 3.13; Propositions 2.3, 2.5, 3.5, 3.7, 3.8; Theorem 3.1; Corollaries 2.9, 3.6, 3.10, 3.14; Examples 3.2, 3.15; Remarks 2.11, 3.4, 3.9, 3.11; and Equations (1.1)–(3.15)) are formalized on `EuclideanSpace ℝ (Fin n)` using canonical `Mathlib`, `TauCeti`, and `PaperLib` submanifold and mean-curvature carriers.

## Module Organization

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_00668.lean`](Papers/arxiv_2609_00668/) | Umbrella export | Public re-export of all paper modules |
| [`LevelSetGeometry.lean`](Papers/arxiv_2609_00668/LevelSetGeometry.lean) | Section 2: Definitions 2.1–2.2, Proposition 2.3, Eqs. (2.1)–(2.4) | `IsEmbeddedHypersurface`, `IsEmbeddedC2Hypersurface`, `IsEmbeddedAnalyticHypersurface`, `IsRegularDefiningFunction`, `secondFundamentalFormVec`, `secondFundamentalFormScalar`, `meanCurvatureVec`, `IsEuclideanMinimal`, `levelSetMinOp`, `prop_minop` |
| [`DiagonalDilation.lean`](Papers/arxiv_2609_00668/DiagonalDilation.lean) | Section 2 & Section 3: Definitions 2.4, 2.7; Proposition 2.5; Lemma 2.6; Proposition 3.5; Remark 3.4; Eqs. (2.5)–(2.14) | `IsPosWeights`, `IsUniformWeights`, `IsNonuniformWeights`, `diagDilation`, `diagDilationEquiv`, `transportedDefiningFun`, `pairCoeff`, `prop_dilationidentity`, `pairVec`, `pairCoeff_eq_norm_gradient_mul_secondFundamentalFormScalar`, `levelSetMinOp_eq_sum_hessianBilin_pairVec`, `IsPairSumNonresonant`, `isPairSumNonresonant_fin3_iff` |
| [`SeparationFlatness.lean`](Papers/arxiv_2609_00668/SeparationFlatness.lean) | Section 2 & Section 3: Lemma 2.8, Corollary 2.9, Lemma 2.10, Remark 2.11, flatness-to-hyperplane step of Theorem 3.1 | `eq_zero_of_sum_exp_neg_mul_eq_zero`, `lem_separation`, `cor_accumulation`, `cor_accumulation_Ioi`, `graphDefiningFun`, `rem_graph_pairCoeff`, `lem_allcoeffflat`, `IsConnectedOpenInAffineHyperplane`, `isConnectedOpenInAffineHyperplane_of_secondFundamentalFormVec_eq_zero` |
| [`ResonantExamples.lean`](Papers/arxiv_2609_00668/ResonantExamples.lean) | Section 3: Proposition 3.7(1)–(2), Remark 3.9, Eqs. (3.2)–(3.4) | `resonance_pair_classification`, `not_isPairSumNonresonant_iff`, `helicoidWeights`, `helicoidDefiningFun`, `helicoidPatch`, `prop_resonance_helicoid`, `coneWeights`, `coneDefiningFun`, `regularQuadraticCone`, `prop_resonance_cone` |
| [`ShearedHelicoid.lean`](Papers/arxiv_2609_00668/ShearedHelicoid.lean) | Section 3: Proposition 3.8, Eq. (3.5) | `shearedHelicoidDefiningFun`, `shearedHelicoidPatch`, `isEuclideanMinimal_diagDilation_shearedHelicoidPatch`, `prop_repeatedweights` |
| [`MainRigidity.lean`](Papers/arxiv_2609_00668/MainRigidity.lean) | Section 3: Theorem 3.1, Example 3.2, Corollary 3.6, Corollary 3.10, Remark 3.11 | `affineHyperplane`, `coordHyperplane`, `thm_main`, `thm_main_iff`, `thm_main_exactCard`, `ex_affine`, `cor_3d`, `IsConnectedOpenInCoordHyperplane`, `cor_invariant`, `cor_invariant_iff` |
| [`ProductionIsoquants.lean`](Papers/arxiv_2609_00668/ProductionIsoquants.lean) | Section 3: Definition 3.12, Lemma 3.13, Corollary 3.14, Example 3.15, Eqs. (3.7)–(3.15) | `posOrthant`, `IsWeightedHomProductionFun`, `isoquant`, `lem_isoquanttransport_image`, `lem_isoquanttransport_nonempty`, `prodGauge`, `cor_production`, `threeInputWeights`, `threeInputProductionFun`, `ex_production`, `mrts`, `mrts_eq_on_isoquant`, `convex_upperContourSet_of_prodGauge` |
