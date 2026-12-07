# Proximity Operator of the Weighted Squared $\ell_{2,\infty}$ Norm with Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergio López-Rivera, *Proximity operator of the weighted squared $\ell_{2,\infty}$ norm with applications* (`arXiv:2609.30237v1`, submitted 2026-09-24, updated 2026-09-25).

## Scope

Every compiled definition, lemma, proposition, and theorem from `main_prox.tex` (Sections 2.1, 2.2, 3.1, and 3.2) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_30237`.

## Module Map & Source Correspondence

| Module | Source Section / References | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_30237.lean` | Root umbrella export | Re-exports `Defs`, `ConvexProx`, `WeaklyConvexProx`, `Applications` |
| `Papers/arxiv_2609_30237/Defs.lean` | Equations (2.1), (2.2), (2.5), (2.6), (2.9), (2.11), (2.14), (2.15), (3.2), (3.3), (3.5), (3.6), (3.8), (3.9) | `BlockSpace`, `weightedL2InftySq`, `weightedL2InftySqShift`, `negWeightedL2InftySq`, `negWeightedL2InftySqShift`, `convexAuxObj`, `convexThresholdIdx`, `convexSimplexSol`, `weaklyConvexAuxObj`, `weaklyConvexThresholdIdx`, `weaklyConvexSimplexSol`, `denoisingSmoothObj`, `denoisingGrad`, `denoisingFBStepReg`, `denoisingFBIterReg`, `denoisingFBStep`, `denoisingFBIter`, `diagonalSubspace`, `projDiagonal`, `dispersionPenaltyObj`, `dispersionSmoothObj`, `dispersionGrad`, `dispersionSmoothingObj`, `dispersionVSStep`, `dispersionVSIter`, `dispersionRateConst` |
| `Papers/arxiv_2609_30237/ConvexProx.lean` | Section 2.1: Proposition 2.1, Proposition 2.2 | `isProper_weightedL2InftySq`, `lowerSemicontinuous_weightedL2InftySq`, `convex_epigraph_weightedL2InftySq`, `isMaxOn_convexAuxObj_of_eq_zero`, `proximalMap_weightedL2InftySq_eq`, `convexThresholdPred_last`, `convexThresholdIdx_spec`, `convexSimplexSol_mem_stdSimplex`, `isMaxOn_convexAuxObj_convexSimplexSol`, `proximalMap_weightedL2InftySq_zero`, `proximalMap_weightedL2InftySq_closed_form` |
| `Papers/arxiv_2609_30237/WeaklyConvexProx.lean` | Section 2.2: Lemma 2.1, Lemma 2.2, Proposition 2.3, Proposition 2.4 | `isWeaklyConvexEReal_piSum`, `proximalMap_piSum_of_isWeaklyConvexEReal`, `isWeaklyConvex_piSum`, `proximalMap_piSum_of_isWeaklyConvex`, `isWeaklyConvexEReal_comp_sub`, `proximalMap_comp_sub_of_isWeaklyConvexEReal`, `isWeaklyConvex_comp_sub`, `proximalMap_comp_sub_of_isWeaklyConvex`, `isWeaklyConvex_negWeightedL2InftySq`, `proximalMap_negWeightedL2InftySq_eq`, `isMaxOn_weaklyConvexAuxObj_single_of_eq_zero`, `weaklyConvexThresholdPred_last`, `weaklyConvexThresholdIdx_spec`, `weaklyConvexSimplexSol_mem_stdSimplex`, `isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol`, `eq_weaklyConvexSimplexSol_of_isMaxOn`, `proximalMap_negWeightedL2InftySq_closed_form`, `proximalMap_negWeightedL2InftySqShift_eq`, `proximalMap_negWeightedL2InftySqShift_closed_form` |
| `Papers/arxiv_2609_30237/Applications.lean` | Section 3.1: Proposition 3.1 and Equation (3.3); Section 3.2: Theorem 3.1, Equation (3.8), and Equation (3.9) | `hasGradientAt_denoisingSmoothObj`, `lipschitzWith_denoisingGrad`, `hasLipschitzGrad_denoisingSmoothObj`, `convexOn_denoisingSmoothObj`, `exists_isMinOn_denoisingObj`, `denoisingFBStepReg_closed_form`, `tendsto_denoisingFBIterReg`, `tendsto_denoisingFBIter`, `projDiagonal_eq_metricProj`, `normalCone_diagonalSubspace_eq_orth`, `dispersionPenaltyObj_eq_moreauEnvelope`, `hasGradientAt_dispersionSmoothObj`, `lipschitzWith_dispersionGrad`, `dispersion_diag_reformulation`, `dispersionVSStep_closed_form`, `dispersion_projected_variable_smoothing_rate`, `joint_witness_convex_and_denoising`, `joint_witness_weaklyConvex_and_dispersion` |

## Formalization Notes

- **Generalizations**: Lemma 2.1 and Lemma 2.2 are proved over general Hilbert spaces for both extended-real and real-valued weakly convex functions; Proposition 3.1 is proved both in the paper's shared-parameter form (`tendsto_denoisingFBIter`) and with independent regularization and step-size parameters (`tendsto_denoisingFBIterReg`); Theorem 3.1 relaxes compactness of the nonempty convex constraint set $S$ to closedness.
- **Explicit standing assumptions**: Proposition 2.3 makes the standing positivity assumption $\omega_i > 0$ on the weights explicit in the Lean statement.

## Source & Attribution

- **Title**: *Proximity operator of the weighted squared $\ell_{2,\infty}$ norm with applications*
- **Author(s)**: Sergio López-Rivera
- **Copyright**: Copyright © 2026 Sergio López-Rivera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30237 (`arXiv:2609.30237v1`, submitted 2026-09-24, updated 2026-09-25); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
