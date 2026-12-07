# Formalization of *A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation* (`arXiv:2607.21398v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every compiled definition, lemma, proposition, corollary, and theorem in Xianqiang Li and Zhuowei Liu, *"A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation"* (`arXiv:2607.21398v1`, `math.DS`), built on `Mathlib`, `TauCeti`, and shared `PaperLib` foundations and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled definitions, lemmas, propositions, corollaries, and theorems in `main.tex` (`arXiv:2607.21398v1`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero discrepancies.

## Source & Attribution

- **Title**: *A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation*
- **Author(s)**: Xianqiang Li, Zhuowei Liu
- **Copyright**: Copyright © 2026 Xianqiang Li, Zhuowei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21398 (`arXiv:2607.21398v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2607.21398v1` (`main.tex`, ending at `\end{document}`, line 944; 0 figures).
- **Discrepancies**: None (`## Formalization Notes`).

## Module & Theorem Map

### Shared `PaperLib` Foundations Used

- [`PaperLib/Dynamics/SoficMeanDimension/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/SoficMeanDimension/Defs.lean): sequential sofic approximations (`Group.IsSoficApproxSeq`), $\ell^2$ and $\ell^\infty$ product metrics (`Dynamics.prodDistL2`, `Dynamics.prodDistInfty`), microstate spaces (`Dynamics.soficMapSet`), and topological sofic mean dimension (`Dynamics.soficMeanDim`).
- [`PaperLib/Dynamics/SoficMeanDimension/OpenCover.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/SoficMeanDimension/OpenCover.lean): open-cover characterization of sofic mean dimension (`Dynamics.soficOpenCoverMeanDim_eq_soficMeanDim`) and the essential cube cover theorem (`Topology.coverMinOrder_finsetCoverPow_cubeBinaryCover`, formalizing `lem:cube-cover`).
- [`PaperLib/Dynamics/SoficMeanDimension/MetricMeanDim.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/SoficMeanDimension/MetricMeanDim.lean): lower and upper sofic metric mean dimensions (`Dynamics.soficLowerMetricMeanDimWith`, `Dynamics.soficUpperMetricMeanDimWith`), intrinsic sofic metric mean dimension (`Dynamics.soficMetricMeanDim`), and dynamically generating pseudometric characterization (`Dynamics.soficMetricMeanDim_eq_iInf_isDynamicallyGenerating`, formalizing `eq:metric-inf-dyn`).
- [`PaperLib/Dynamics/SoficMeanDimension/MetricComparison.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/SoficMeanDimension/MetricComparison.lean): Li's metric comparison inequality (`Dynamics.soficMeanDim_le_soficMetricMeanDim`, formalizing `eq:comparison`).
- [`PaperLib/Dynamics/Topological/ChainRecurrence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Topological/ChainRecurrence.lean): topological mixing (`MulAction.IsTopologicallyMixing`).
- [`PaperLib/GroupTheory/FreeGroup/HallSeparability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FreeGroup/HallSeparability.lean): residual finiteness of free groups (`IsFreeGroup.residuallyFinite`).

### Paper Modules (`namespace Papers.arxiv_2607_21398`)

- [`Papers/arxiv_2607_21398.lean`](Papers/arxiv_2607_21398/): root entry point re-exporting all submodules below.
- [`Papers/arxiv_2607_21398/Defs.lean`](Papers/arxiv_2607_21398/Defs.lean):
  - Section 1 & 2.1 (`eq:sofic-free`): `IsHomSoficApprox`, `isHomSoficApprox_iff_fix`, `isHomSoficApprox_of_infinite`.
  - Section 2.3 (Action graph & Cayley graph definitions): `actionGraphAdj`, `actionGraphLoop`, `actionGraphSimpleGraph`, `IsActionGraphIndep`, `actionGraphIndepNum`, `indepRatioLiminf`, `indepRatioLimsup`, `cayleySimpleGraph`.
  - Section 1 & 3.2 (`eq:hardcore`): `hardCoreSet`, `hardCoreMulSubshift`, `HardCoreSubshift` (compact metrizable continuous shift space with left-shift action), `rootCoordPseudometric`, `isContinuousPseudometricFn_rootCoordPseudometric`, `isDynamicallyGenerating_rootCoordPseudometric`.
- [`Papers/arxiv_2607_21398/HardCore.lean`](Papers/arxiv_2607_21398/HardCore.lean):
  - Section 3.1 (`prop:mixing`): `hardCoreGlue`, `hardCore_glue`, `isTopologicallyMixing_hardCoreSubshift`.
  - Section 3.2 (`lem:exact-cube`): `exactCubeWeight`, `exactCubeMap`, `exactCubeMap_smul`, `exactCubeMap_mem_soficMapSet`, `isEmbedding_exactCubeMap`, `prodDistInfty_rootCoordPseudometric_exactCubeMap`, `isometry_exactCubeMap`.
  - Section 3.2 (`prop:top-lower`, `prop:metric-lower`): `indepRatioLimsup_le_soficMeanDim`, `indepRatioLimsup_le_soficLowerMetricMeanDimWith`, `indepRatioLimsup_le_soficUpperMetricMeanDimWith`.
  - Section 3.3 (`lem:threshold`, `prop:metric-upper`): `exists_subset_isActionGraphIndep_thresholdVertices`, `thresholdVertices_card_le`, `soficUpperMetricMeanDimWith_le_indepRatioLimsup`, `soficLowerMetricMeanDimWith_le_indepRatioLimsup`.
  - Section 1 & 3.3 (`thm:model-formula`): `model_dimension_formula`.
- [`Papers/arxiv_2607_21398/BipartiteApprox.lean`](Papers/arxiv_2607_21398/BipartiteApprox.lean):
  - Section 4 (`lem:residual-chain`): `parityHom`, `residualSubgroupChain`, `dBip`, `bipEquiv`, `sigmaBip`, `isHomSoficApprox_sigmaBip`.
  - Section 4 (`prop:bip-alpha`): `quotientParityHom`, `bipEvenFinset`, `bipOddFinset`, `even_dBip`, `actionGraphIndepNum_sigmaBip`, `actionGraphIndepNum_sigmaBip_div`, `indepRatioLimsup_sigmaBip`, `soficMeanDim_sigmaBip`, `soficMetricMeanDim_sigmaBip`.
- [`Papers/arxiv_2607_21398/UniformRandom.lean`](Papers/arxiv_2607_21398/UniformRandom.lean):
  - Section 1 & 5.1 (`eq:Phi-intro`, `lem:first-moment`): `freeGroupTwoPermHom`, `unifPermPairMeasure`, `indepSetCardCount`, `Phi2`, `card_perm_disjoint_image`, `expected_indepSetCardCount`, `tendsto_log_expected_indepSetCardCount_div`, `eventually_prob_indepNum_ge_floor_lt_pow`, `tendsto_prob_indepNum_ge_floor_exp_neg`, `tendsto_prob_indepNum_ge`.
  - Section 5.1 (`lem:phi-negative`): `Phi2_nine_twentieths_lt`, `tendsto_prob_indepNum_ge_nine_twentieths`.
- [`Papers/arxiv_2607_21398/AsymptoticFree.lean`](Papers/arxiv_2607_21398/AsymptoticFree.lean):
  - Section 5.2 (`lem:random-free`): `prob_fix_eq_le`, `expected_fixCard_le`, `tendsto_prob_fixCard_div_gt`.
  - Section 5.2 (`prop:uniform-sequence`): `dUnif`, `sigmaUnif`, `strictMono_dUnif`, `isHomSoficApprox_sigmaUnif`, `indepRatioLimsup_sigmaUnif_le`, `actionGraphIndepNum_ge_sub_loops_div`, `one_fifth_le_indepRatioLiminf_sigmaUnif`, `one_fifth_le_indepRatioLimsup_sigmaUnif`.
  - Section 1 & 5.2 (`thm:main`): `soficMeanDim_sigmaUnif_eq`, `one_fifth_le_soficMeanDim_sigmaUnif`, `soficMeanDim_sigmaUnif_le_nine_twentieths`, `approximation_dependence`.
