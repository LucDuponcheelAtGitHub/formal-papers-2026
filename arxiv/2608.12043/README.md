# Direct Acceleration of Stochastic Root-Finding Without Variance Reduction and Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.12043` (*"Direct Acceleration of Stochastic Root-Finding Without Variance Reduction and Regularization"* by TaeHo Yoon and Nicolas Loizou).

## Source & Attribution

- **Title**: *Direct Acceleration of Stochastic Root-Finding Without Variance Reduction and Regularization*
- **Author(s)**: TaeHo Yoon, Nicolas Loizou
- **Copyright**: Copyright © 2026 TaeHo Yoon, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12043 (`arXiv:2608.12043v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original theoretical definitions, lemmas, propositions, theorems, corollaries, and benchmark operator properties in the paper (Sections 3–5 and Appendix A) are formalized in Lean 4 on real Hilbert spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`) and general probability spaces (`[MeasurableSpace Ξ] [IsProbabilityMeasure ν]`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical runtime plots in Section 5 and Appendix B are outside scope; the analytical properties of the three Section 5 benchmark operators (Park–Ryu, finite-sum rank-one projections, and Huber strongly-convex–strongly-concave minimax saddle) and concrete joint-satisfiability instantiations of Theorems 4.1 and 4.5 are proved in `BenchmarkOperators.lean` and `StronglyMonotone.lean`. See `## Formalization Notes` below for details on scope and measure-theoretic hypotheses.

## Module Map

| Module | Paper Section / Results | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_12043.lean` | Umbrella re-export | Re-exports all modules under `Papers.arxiv_2608_12043` |
| `Papers/arxiv_2608_12043/Operators.lean` | Section 3.1, Section 4.2 | `nonexpansiveOp`, `isCocoercive_of_isStronglyMonotone_of_lipschitz`, `lipschitzWith_one_nonexpansiveOp_of_isCocoercive`, `saddleOp`, `isStronglyMonotoneOperator_saddleOp`, `contractionFactor`, `norm_nonexpansiveOp_sub_le_contractionFactor` |
| `Papers/arxiv_2608_12043/Algebraic.lean` | Equation `(S-Dual-OHM)`, Lemma A.1, Lemma A.2 algebra | `dualOHMSeq`, `dualOHMWeight`, `sum_dualOHMWeight_eq`, `dualOHMSeq_eq_convex_comb`, `loo_weight_recursion_step`, `norm_sum_smul_sq_le` |
| `Papers/arxiv_2608_12043/MagicIdentity.lean` | Lemma 4.2, Section 4.1.1, Appendix A.1 | `dualOHMLambda`, `dualOHMQ`, `dualOHMSeq_magic_identity`, `sum_dualOHMLambda_eq`, `ohmSeq_magic_identity`, `sum_ohmNu_eq` |
| `Papers/arxiv_2608_12043/Deterministic.lean` | Equations `(OHM)`–`(Dual-OHM)`, Proposition 3.3, Lemma 4.7, Appendix A.5 | `dualOHMIter`, `norm_sub_halpernIter_sq_le`, `norm_sub_dualOHMIter_sq_le`, `norm_apply_dualOHMIter_sq_le_of_isCocoercive`, `norm_dualOHMIter_sub_terminal_le` |
| `Papers/arxiv_2608_12043/StochasticOracle.lean` | Section 3.2, Assumptions 3.1 & 3.2 | `IsStochasticOracle`, `IsCocoerciveInExpectation`, `miniBatchOp`, `miniBatchT`, `integral_miniBatchOp`, `integral_norm_miniBatchOp_sub_sq_le`, `isCocoerciveInExpectation_miniBatchOp`, `integral_norm_miniBatchT_sub_sq_le_sq_norm` |
| `Papers/arxiv_2608_12043/TrajectorySpace.lean` | Section 4, Appendix A.3 | `sDualOHM`, `sDualOHMError`, `replaceBatch`, `sDualOHMLoo`, `sDualOHMMeasure`, `sDualOHMLooMeasure`, `integral_inner_eq_zero_of_coord_indep`, `integral_loo_inner_eq_zero_of_indep` |
| `Papers/arxiv_2608_12043/TrajectoryMeasurability.lean` | Sections 4.1–4.2, Appendix A | `stronglyMeasurable_uncurry_of_continuous`, `sDualOHM_stronglyMeasurable_and_L2`, `sDualOHMError_stronglyMeasurable`, `integrable_norm_sDualOHMError_sq` |
| `Papers/arxiv_2608_12043/LeaveOneOutMeasurability.lean` | Appendix A.2–A.4 | `measurePreserving_replaceBatch`, `sDualOHMLoo_stronglyMeasurable_and_L2`, `integral_norm_sDualOHMError_sq_le`, `integral_inner_nonexpansiveOp_sDualOHMError_eq_zero`, `integral_inner_T_diff_stepT_error_eq_zero` |
| `Papers/arxiv_2608_12043/LeaveOneOutStability.lean` | Lemma 4.3, Lemma A.2, Appendix A.2–A.3 | `sDualOHM_extract_dependence`, `sDualOHM_loo_stability`, `sDualOHM_loo_stability_terminal` |
| `Papers/arxiv_2608_12043/MainCocoercive.lean` | Lemma 4.4, Theorem 4.1, Appendix A.3 | `sDualOHM_cross_term_expectation_bound`, `sDualOHM_cocoercive_rate`, `sDualOHM_fixedPoint_residual_rate`, `sDualOHM_cocoercive_complexity` |
| `Papers/arxiv_2608_12043/BenchmarkOperators.lean` | Section 5 (Experiments 1–3) | `parkRyuH`, `parkRyuOp`, `isCocoercive_half_parkRyuOp`, `finiteSumProjOp`, `isCocoercive_one_finiteSumProjOp`, `huberClip`, `huberSaddleOp`, `isStronglyMonotoneOperator_huberSaddleOp`, `lipschitz_huberSaddleOp`, `isCocoercive_huberSaddleOp` |
| `Papers/arxiv_2608_12043/StronglyMonotone.lean` | Lemma 4.6, Theorem 4.5, Appendix A.4, Section 5 witnesses | `sDualOHM_trajectory_deviation_bound`, `sDualOHM_stronglyMonotone_tail_bound`, `sDualOHM_stronglyMonotone_rate`, `sDualOHM_stronglyMonotone_early_stopping`, `parkRyu_sDualOHM_witness`, `huberSaddle_sDualOHM_witness` |

## Formalization Notes

- **Proposition 3.4 (informal prior-work summary)**: Proposition 3.4 summarizes prior work (Cai et al., 2022) on Stochastic OHM (`S-OHM`) informally using asymptotic notation without a proof in the paper and is intentionally not formalized. The paper's own Section 4.1.1 primal OHM comparison identity (`ohmSeq`, `ohmNu`, `sum_ohmNu_eq`, `ohmSeq_magic_identity`) is formalized in `Papers/arxiv_2608_12043/MagicIdentity.lean`.
- **Joint strong measurability hypothesis**: In the measure-theoretic formalization on general real Hilbert spaces and probability spaces `(Ξ, ν)`, Theorems 4.1 and 4.5 (together with Lemmas 4.3, 4.4, 4.6, and A.2) include the standard joint-measurability hypothesis `StronglyMeasurable (Function.uncurry Fhat)` so that recursive S-Dual-OHM and leave-one-out trajectories are strongly measurable and Bochner `L²`-integrable. Helper lemmas in `Papers/arxiv_2608_12043/TrajectoryMeasurability.lean` discharge this hypothesis under standard sufficient conditions (such as Carathéodory continuity, additive noise, or countable `Ξ`), and end-to-end instantiations on concrete benchmark problems are verified in `parkRyu_sDualOHM_witness` and `huberSaddle_sDualOHM_witness` (`Papers/arxiv_2608_12043/StronglyMonotone.lean`).
- **Generalization to real Hilbert spaces**: All deterministic and stochastic results are formalized over general real inner product / Hilbert spaces rather than finite-dimensional `ℝ^d`, strictly generalizing the Euclidean statements in the source paper.
