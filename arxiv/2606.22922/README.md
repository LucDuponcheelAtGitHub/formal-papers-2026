# Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra* (`arXiv:2606.22922v1`), by Giorgi Butbaia, Paul Orland, Coco Huang, Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper, and Sergei Gukov (2026).

## Source & Attribution

- **Title:** *Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra*
- **Authors:** Giorgi Butbaia, Paul Orland, Coco Huang, Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper, Sergei Gukov
- **Source:** [`arXiv:2606.22922v1`](https://arxiv.org/abs/2606.22922) (2026)
- **Original copyright:** Copyright © 2026 the author(s).
- **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & non-endorsement:** This directory is an AI-generated Lean 4 formalization adapting the definitions, theorem statements, algorithms, and proofs of `arXiv:2606.22922v1`, provided without warranties under CC BY 4.0 Section 5. No endorsement by the original authors is implied.

## Overview & Module Structure

### Shared `PaperLib` Foundations

- [`PaperLib/RingTheory/GradedResolution/AlgebraicHirsch.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/GradedResolution/AlgebraicHirsch.lean):
  - Graph classes $\mathcal{G}'(k, n)$ (`SimpleGraph.IsInterLocallyConnected`, `SimpleGraph.inCalGPrime`), $\mathcal{G}(d, n)$ (`SimpleGraph.IsSubsetLocallyConnected`, `SimpleGraph.inCalG`), complement duality (`SimpleGraph.complLabel`, `SimpleGraph.inCalG_complLabel_iff`, `SimpleGraph.generatorGraphComplIso`), and the degree $\le 2$ diameter bound `SimpleGraph.diam_generatorGraph_le_of_inCalG`.
  - Equigenerated squarefree monomial ideals (`MvPolynomial.squarefreeMonomialIdeal`, `MvPolynomial.exists_finset_eq_squarefreeMonomialIdeal`), linear presentation (`MvPolynomial.IsLinearlyPresented`), and invariance under polarization (`MvPolynomial.isLinearlyPresented_polarizeIdeal_iff`).
  - Open conjectures stated strictly as `Prop` definitions: `SimpleGraph.KalaiAPHCConjecture` and `MvPolynomial.MonomialLinearDiamPolyConjecture`.

### Paper Formalization (`Papers.arxiv_2606_22922`)

- [`Papers/arxiv_2606_22922.lean`](Papers/arxiv_2606_22922/): top-level export umbrella.
- [`Defs.lean`](Papers/arxiv_2606_22922/Defs.lean): `IsNonHirsch`, `IsSpine`, `IsSupportingSpine`, state/action space (`toggleAction`, `card_stateSpace`, `card_actionSpace`), `maxFamily`, `maxIdeal`, `maxGraph`, `maxGraphIsoJohnson`, `levelEdges`, `syzygyMap`, `syzygyMod`, `syzygyGen`, `IsReducibleEdge`, `irredHeuristic`, and binary generator encoding (`binaryEncodeFinset`, `finsetToBitVec`, `bitVecToFinset`).
- [`LinearPresentation.lean`](Papers/arxiv_2606_22922/LinearPresentation.lean): $\mathbb{N}^V$-multidegree projection, Schreyer first-syzygy basis (`syzygyMod_eq_span_syzygyGen`), walk-in-union characterization of reducible edges (`isReducibleEdge_iff_walk_in_union`), linear presentation characterization (`thm_reducible`, `irredHeuristic_eq_zero_iff_isLinearlyPresented`), and the Dao–Eisenbud graph characterization (`dao2022linearity`).
- [`EdgeReduction.lean`](Papers/arxiv_2606_22922/EdgeReduction.lean): bitwise `lcm`/`gcd`/`m_{ww'}` identities, level-1 bitmask characterization (`isLevelOneBitVec`), literal vs. repaired Edge Reduction Algorithm (`algReductionLiteral`, `algReductionRepaired`), `d = 3, n = 5` counterexample to literal line 104 (`algReductionLiteral_counterexample_false`, `isReducibleEdge_counterexample_true`, `algReductionRepaired_counterexample_true`), and soundness/completeness of the repaired algorithm (`algReductionRepaired_eq_true_iff_walk`, `thm_algReductionRepaired`).
- [`IdealOperations.lean`](Papers/arxiv_2606_22922/IdealOperations.lean): low-degree Hirsch bound `d ≤ 2` (`diam_generatorGraph_le_of_le_two`, `not_isNonHirsch_of_le_two`), minimal first-syzygy degree set `syzOneDegrees` and Macaulay2 `isLinear` test (`m2_isLinear_iff`, `m2_isLinear_iff_isGreatest`, `m2_isLinear_counterexample`), single-variable lifting `I ↦ x_{n+1}I` (`liftOptionFamily`, `diam_liftOptionFamily`, `isLinearlyPresented_liftOptionFamily_iff`), and polarization reduction to squarefree ideals (`isLinearlyPresented_polarizeIdeal_squarefree_iff`).
- [`SpinesAndHRL.lean`](Papers/arxiv_2606_22922/SpinesAndHRL.lean): `maxGraph` embedding (`generatorGraphEmbed`, `stateMask`, `generatorGraphIsoInduceMaxGraph`), deterministic MDP (`toggleKernel`, `naiveReward`), step-cost/PBRS/HuRL/priority-buffer/HER/goal-hitting/soft-constraint/ICM rewards (`pbrs_optimal_policy_invariant`, `priorityFn_eq_zero_iff`, `herReward_eq_zero_iff`), graph cycle rank (`cycleRank_eq_zero_iff_isAcyclic`, `minCycleRankFreq`), supporting spines (`exists_supportingSpine_of_isNonHirsch`, `thm_spineToLin`), and Chained Constrained Options trajectory factorization (`optionSwitchPolicy`, `chainedPolicy`, `chainedOptionPrefixProb`, `chainedPolicy_prefixProb`).
- [`SConv.lean`](Papers/arxiv_2606_22922/SConv.lean): SConv preprocessing (`sconvPreprocess`), scaled dot-product cross-attention (`scaledDotProductAttn`, `crossAttention`), message passing over `E₁(G_max) ∪ E_irr(S)` (`sconvMessagePassing`, `sconvEdgeRel`), node-index permutation equivariance (`sconv_perm_equivariant`), and variable-relabeling equivariance (`isReducibleEdge_map_equiv`, `sconv_varPerm_equivariant`).
- [`BitmaskCheck.lean`](Papers/arxiv_2606_22922/BitmaskCheck.lean): computable BFS/bitmask certificate checker (`checkIdeal`) and full soundness theorem (`checkIdeal_sound`, `isNonHirsch_familyOfMasks`, `isNonHirsch_familyOfBitVecs`) plus variable-relabeling transfer (`optionFinEquiv`, `mapFamilyEquiv`, `diam_mapFamilyEquiv`, `inCalG_of_mapFamilyEquiv`).
- [`ConcreteIdeals.lean`](Papers/arxiv_2606_22922/ConcreteIdeals.lean): kernel-verified concrete non-Hirsch ideals from the paper's figures: `nonHirschD7Diam9` (`fig:nonHirschD2`, 24 generators, degree 7, diameter 9), Appendix E (`appendixEBase`, `appendixELifted`, `appendixEExtended`, lifting diameter 8 to 9 in degree 8), all 24 HRL-generated degree-7 diameter-8 ideals (`hrlSolutionsD7`, `fig:solutionsD7`, `fig:solutionsD7_2`, with `hrlSolutionsD7 8 = appendixEBase`), and non-vacuity witnesses (`nonvacuous_isNonHirsch`, `nonvacuous_isNonHirsch_field`).

## Claim-by-Claim Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Non-Hirsch ideal ($\mathrm{diam}(I) > d$, linear presentation) | `src/setup.tex:5-9` (`eq:algebraicHirsch`) | `Papers.arxiv_2606_22922.IsNonHirsch` |
| State/action space, toggle action, cardinalities | `src/search_algorithms.tex:34-40` (`eq:stateActionScaling`) | `toggleAction`, `card_stateSpace`, `card_actionSpace` |
| Maximal ideal & graph $G_{\mathsf{max}}(d, n)$ | `src/search_algorithms.tex:45-48`, `src/sconv.tex:3-9` | `maxFamily`, `maxIdeal`, `maxGraph`, `maxGraphIsoJohnson`, `generatorGraphEmbed`, `generatorGraphIsoInduceMaxGraph` |
| Irreducible-edge heuristic $h(I)$ | `src/search_algorithms.tex:57-60` (`eq:heuristic`) | `irredHeuristic`, `irredHeuristic_eq_zero_iff_isLinearlyPresented` |
| Binary generator encoding & bitwise ops | `src/sconv.tex:22-26` (`eq:binaryMap`), `src/appendices/linear_ideals.tex:154-158` | `binaryEncodeFinset`, `finsetToBitVec`, `bitLcm_finsetToBitVec`, `bitGcd_finsetToBitVec`, `bitM_finsetToBitVec` |
| SConv message passing & equivariance | `src/sconv.tex:12,27-32`, `src/appendices/training.tex:4-54` (`alg:sconvPrep`) | `sconvPreprocess`, `scaledDotProductAttn`, `crossAttention`, `sconvMessagePassing`, `sconv_perm_equivariant`, `sconv_varPerm_equivariant` |
| MDP & naive/PBRS/HuRL/HER/soft/ICM rewards | `src/attempts.tex:9-28` (`eq:naiveRewards`, `eq:frequency`), `src/HRL.tex:22-56,117-123`, `src/appendices/soft_nonspines.tex:2`, `src/appendices/training.tex:96-103` | `toggleKernel`, `naiveReward`, `pbrs_optimal_policy_invariant`, `hurlReward`, `priorityFn_eq_zero_iff`, `herReward_eq_zero_iff`, `goalHittingReward`, `softConstraintCost`, `icmReward`, `cycleRank_eq_zero_iff_isAcyclic`, `minCycleRankFreq` |
| Spine definition | `src/HRL.tex:14-16` | `IsSpine`, `isSpine_iff_isTree_maxDeg_two_and_lt_diam` |
| Chained constrained options ($\omega_S, \omega_L$, $p(\tau)$) | `src/HRL.tex:89-108` (`eq:constraintS`, `eq:constraintL`) | `optionInitS`, `optionTermS`, `optionInitL`, `optionTermL`, `constraintS`, `constraintL`, `exists_spine_trajectory_from_singleton`, `chainedPolicy`, `chainedOptionPrefixProb`, `chainedPolicy_prefixProb` |
| Kalai's APHC, $\mathcal{G}'(k,n) \leftrightarrow \mathcal{G}(d,n)$ | `src/appendices/linear_ideals.tex:4-16` | `SimpleGraph.KalaiAPHCConjecture`, `SimpleGraph.inCalG_complLabel_iff`, `SimpleGraph.kalaiAPHCConjecture_iff_inCalGPrime` |
| Proposition (`dao2022linearity`) | `src/appendices/linear_ideals.tex:17-25` | `Papers.arxiv_2606_22922.dao2022linearity` |
| Monomial Hirsch conjecture & polarization remark | `src/appendices/linear_ideals.tex:34-40` | `MvPolynomial.MonomialLinearDiamPolyConjecture`, `MvPolynomial.isLinearlyPresented_polarizeIdeal_iff`, `isLinearlyPresented_polarizeIdeal_squarefree_iff` |
| $d \le 2$ Hirsch bound | `src/appendices/linear_ideals.tex:42-43` | `diam_generatorGraph_le_of_le_two`, `not_isNonHirsch_of_le_two` |
| Non-Hirsch ideal of degree $7$, diameter $9$ | `src/appendices/linear_ideals.tex:44-52` (`fig:nonHirschD2`) | `nonHirschD7Diam9`, `card_nonHirschD7Diam9`, `diam_nonHirschD7Diam9`, `isNonHirsch_nonHirschD7Diam9` |
| First syzygy Schreyer basis & reducible edge definition | `src/appendices/linear_ideals.tex:68-70` (`eq:basis`), `123-137` (`eq:reduction`) | `syzygyMod_eq_span_syzygyGen`, `IsReducibleEdge`, `isReducibleEdge_iff_walk_in_union` |
| Theorem (`thm:reducible`) | `src/appendices/linear_ideals.tex:139-142` | `Papers.arxiv_2606_22922.thm_reducible` |
| Algorithm 1 & reducibility theorem | `src/appendices/linear_ideals.tex:81-117` (`alg:reduction`), `165-178` | `algReductionLiteral`, `algReductionRepaired`, `algReductionLiteral_counterexample_false`, `thm_algReductionRepaired` |
| Theorem (`thm:spineToLin`) & existence of supporting spines | `src/HRL.tex:60-65`, `src/appendices/linear_ideals.tex:183-187` | `exists_supportingSpine_of_isNonHirsch`, `Papers.arxiv_2606_22922.thm_spineToLin` |
| 24 HRL-generated degree-7 ideals & Macaulay2 test | `src/appendices/rl_generated.tex:4-30` (`fig:solutionsD7`, `fig:solutionsD7_2`, `lst:m2`) | `hrlSolutionsD7`, `diam_hrlSolutionsD7`, `isNonHirsch_hrlSolutionsD7`, `m2_isLinear_iff`, `m2_isLinear_counterexample` |
| Lifting $I \mapsto x_{n+1} I$ and extended degree-8 ideal | `src/appendices/new_ideals_from_old.tex:4-31` | `liftOptionFamily`, `diam_liftOptionFamily`, `isLinearlyPresented_liftOptionFamily_iff`, `appendixEBase`, `appendixELifted`, `appendixEExtended`, `isNonHirsch_appendixEExtended` |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.KalaiAPHCConjecture` and `MvPolynomial.MonomialLinearDiamPolyConjecture` are defined as ordinary `Prop` predicates in `PaperLib.RingTheory.GradedResolution.AlgebraicHirsch` (no conjecture axioms are introduced).

## Formalization Notes

1. **Edge Reduction Algorithm guard (`src/appendices/linear_ideals.tex:104`, `arXiv:2606.22922v1`):** Line 104 of Algorithm 1 prints the divisibility condition as $m \mid m_{vw'} == m$, whereas the proof at line 167 ($m_{i+2,i+1} \mid r(e_i) m_{i,i+1}$) and mathematical soundness require $m \mid m_{ww'} = m$. Both versions are formalized (`algReductionLiteral` and `algReductionRepaired` in [`EdgeReduction.lean`](Papers/arxiv_2606_22922/EdgeReduction.lean)): on the 4-generator degree-3 ideal `algReductionCounterexampleS` in 5 variables (`{0,1,2} — {1,2,3} — {2,3,4} — {0,3,4}`), the edge `({0,1,2}, {0,3,4})` is a reducible level-2 edge (`isReducibleEdge_counterexample_true`), yet `algReductionLiteral` outputs `false` (`algReductionLiteral_counterexample_false`), whereas `algReductionRepaired` outputs `true` (`algReductionRepaired_counterexample_true`) and characterizes reducibility sharply (`thm_algReductionRepaired`).
2. **Macaulay2 `isLinear` test on ideals with at most one generator (`src/appendices/rl_generated.tex:20-30`, `arXiv:2606.22922v1`):** The script `{d+1} == max degrees source syz gens I` assumes the first syzygy module is nonzero (i.e., `2 ≤ S.card`). When `S.card ≤ 1` (e.g., a principal ideal `{{0, 1}}` in `Fin 2`), `squarefreeMonomialIdeal k S` is linearly presented (`isLinearlyPresented_of_card_le_one`), while `syzOneDegrees k S` is empty (`syzOneDegrees_eq_empty_of_card_le_one`, `m2_isLinear_counterexample`). Under `2 ≤ S.card`, the criterion is exact (`m2_isLinear_iff`, `m2_isLinear_iff_isGreatest`).
3. **Empirical figures/hyperparameters:** Training curves, hyperparameter tables (`tab:benchmarks`, `tab:sconvHyperparams`, `tab:trainHyperparams`), and distribution plots contain empirical ML evaluation statistics rather than mathematical theorems; all mathematical definitions and theorems in the main text and appendices—together with all concrete ideals depicted in `fig:nonHirschD2`, `fig:solutionsD7`, `fig:solutionsD7_2`, and Appendix E—are formalized in full.
