# Linking PageRank, Time Reversal, and Policy Evaluation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and Policy Evaluation* (`arXiv:2605.00532v2`, `conference_final.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and Policy Evaluation* (`arXiv:2605.00532v2`, `conference_final.tex`), two minor edge cases in the statement hypotheses were identified and handled explicitly:

### 1. Zero-Self-Loop Transient Singleton Classes (Section 3.3, Equation (10) & Theorem 3)

- **Source location**: `conference_final.tex`, Section 3.3 (Equation (10) and Theorem 3).
- **Note**: Section 3.3 states after Equation (10) that every transient diagonal block $Q^{(j)}$ on $\mathcal{T}_j$ is substochastic and irreducible. However, a singleton transient communicating class $\mathcal{T}_j = \{s\}$ with zero self-loop probability $P_\pi(s, s) = 0$ has $1 \times 1$ block $Q^{(j)} = (0)$, which is not irreducible and has Perron root $\lambda^{(j)} = 0$, so the Doob $h$-transform $\widetilde Q^{(j)} = \lambda^{-1} H^{-1} Q^{(j)} H$ (Equation (12)) is undefined; instead, $(I - \gamma Q^{(j)}) v^{(j)} = \tilde r^{(j)}$ reduces directly to $v(s) = \tilde r^{(j)}(s)$.
- **Counterexample and formalization**: `Papers.arxiv_2605_00532.finTwoZeroSelfLoop_singleton_counterexample` (`GeneralDecomposition.lean`) constructs $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ with $r = (1, 2)$ and $\gamma = 1/2$, where $\{0\}$ is a transient singleton with $Q^{(0)} = (0)$, $\rho(Q^{(0)}) = 0$, and $v(0) = \tilde r^{(0)}(0) = 1 + \tfrac{1}{2} \cdot 4 = 3$. The dichotomy between irreducible transient blocks and zero-self-loop singletons is formalized in `submatrixClass_transient_dichotomy` and `valueFunction_decomposition_pagerank` (`GeneralDecomposition.lean`).

### 2. Nonzero Transient Reward Normalization in Undiscounted Absorbing MDPs (Section 3.4, Theorem 4)

- **Source location**: `conference_final.tex`, Section 3.4 (Theorem 4).
- **Note**: Theorem 4 defines the restart probability distribution $u(s) = r(s)\nu(s)/\langle r_T \rangle_\nu$ for a non-negative reward vector $r$ on the transient states $\mathcal{T}$, which implicitly requires $r|_{\mathcal{T}} \ne 0$ (i.e., $\exists s \in \mathcal{T},\; r(s) > 0$) so that the normalization denominator $\langle r_T \rangle_\nu$ is strictly positive. When $r|_{\mathcal{T}} = 0$, the value function vanishes identically (`absorbingValueFunction_eq_zero_of_compl`, `absorbingValueFunction_zero`), whereas `rewardRestartVec 0 ν = 0` is not a probability vector (`not_isProbVec_rewardRestartVec_zero_qsd`). In addition, `absorbingValueFunction_eq_pageRankVector` explicitly surfaces the standing Section 2.2 almost-sure finite-time absorption hypothesis (yielding $\rho(Q_\pi) < 1$ via `perronRoot_submatrixClass_lt_one_absorbing`).
- **Counterexample and formalization**: `not_isProbVec_rewardRestartVec_zero_qsd` (`QuasiStationaryDoob.lean`) and `absorbingValueFunction_eq_zero_of_compl`, `absorbingValueFunction_zero`, `absorbingValueFunction_eq_pageRankVector` (`AbsorbingAndStickyWalk.lean`).

## Source & Attribution

- **Title**: *Linking PageRank, Time Reversal, and Policy Evaluation*
- **Author(s)**: Konstantin Avrachenkov, Lorenzo Gregoris, Nelly Litvak
- **Copyright**: Copyright © 2026 Konstantin Avrachenkov, Lorenzo Gregoris, Nelly Litvak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00532 (`arXiv:2605.00532v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, remarks, and models in Sections 2–4 of `conference_final.tex` (`arXiv:2605.00532v2`) under standard Lean axioms:

- **Section 2 (Preliminaries)**: finite Markov chains, unique stationary distributions of irreducible row-stochastic matrices, matrix time reversal $P^* = M^{-1} P^\top M$ (Equation (1)), power telescoping (Equation (9)), spectral invariance, Markov-kernel time reversal, finite MDPs, Bellman and discounted Poisson equations (Equations (3) and (4)), Neumann series, pathwise discounted trajectory expectations (Equation (2)), PageRank equations (Equation (5)), geometric-stopping pathwise representations, and the undamped $c \to 1^-$ limit.
- **Section 3.1 (Irreducible Discounted Policy Evaluation)**: both the algebraic proof (`valueFunction_eq_pageRankVector`) and the probabilistic proof (`valueFunction_eq_pageRankVector_probabilistic`) of Theorem 1 (Equation (6)), the stationary-initialized expected discounted return remark (Remark 1), and Corollary 1 on the $\gamma \to 1^-$ time-average limit.
- **Section 3.2 (Operator & Measure Duality)**: $L^2(\mathcal{S}, \mu)$ and `SignedMeasure S` pairings, forward and backward resolvents, Hilbert-space adjointness on $L^2(\mathcal{S}, \mu)$ (Proposition 1), and the Riesz conjugacy diagram $R_\gamma^*(\varphi f) = \varphi(R_\gamma f)$ (Theorem 2).
- **Section 3.3 (General Reducible MDPs, QSDs & Doob $h$-Transforms)**: communicating-class block upper-triangular decomposition (Equation (10)), classwise Poisson decomposition (Remark 2, Equation (11)), Theorem 3, quasi-stationary distributions, Doob $h$-transforms (Equation (12)), time-reversed Doob transforms (Equation (13)), and Lemma 1 (including the $\lambda = 1, \gamma < 1$ stochastic boundary).
- **Section 3.4 & Section 4 Model (Undiscounted Absorbing MDPs & Sticky Random Walks)**: Theorem 4 on undiscounted MDPs with absorbing terminal states, and the Section 4 sticky random walk model on connected undirected graphs (`stickyWalkMatrix`, `stickyStationaryDist` matching Equation (14), detailed balance, time-reversal invariance, and single-PageRank policy evaluation reduction). The empirical runtime and residual plots in Section 4 (`Table I` and `Figure 1`) are numerical benchmarks outside the scope of formal theorem proving.

See `## Formalization Notes` for two edge cases handled during formalization (zero-self-loop transient singletons in Theorem 3, and the implicit $r|_{\mathcal{T}} \ne 0$ normalization condition in Theorem 4).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2605_00532.TimeReversal` | Section 2.1 | `stationaryDist`, `stationaryPMF`, `timeRevMatrix`, `timeRevMatrix_mem_rowStochastic`, `timeRevMatrix_isIrreducible`, `charpoly_timeRevMatrix`, `spectrum_timeRevMatrix`, `pow_timeRevMatrix_apply`, `toKernel_timeRevMatrix_eq_timeReversed`, `timeRevMatrix_eq_self_iff_detailedBalance` |
| `Papers.arxiv_2605_00532.PageRank` | Section 2.3 | `IsPageRankVector`, `pageRankVector`, `existsUnique_isPageRankVector`, `isProbVec_pageRankVector`, `pageRankVector_eq_vecMul_inv`, `hasSum_pageRankVector`, `tendsto_pageRankVector_nhdsWithin_Iio_one`, `rewardRestartVec`, `pageRankVector_eq_tsum_geometricMeasure` |
| `Papers.arxiv_2605_00532.PolicyEvaluation` | Section 2.2 | `FiniteMDP`, `FiniteMDP.inducedTransition`, `FiniteMDP.inducedReward`, `IsBellmanSolution`, `isBellmanSolution_iff_poisson`, `valueFunction`, `existsUnique_isBellmanSolution`, `valueFunction_add_const`, `hasSum_valueFunction`, `mdpValueFunction`, `discountedTrajectoryReward`, `integral_discountedTrajectoryReward_dirac`, `integral_discountedTrajectoryReward_stationaryPMF` |
| `Papers.arxiv_2605_00532.IrreduciblePageRank` | Sections 3.1–3.2 | `valueFunction_eq_pageRankVector`, `mdpValueFunction_eq_pageRankVector`, `markovChainLaw_dirac_timeRevMatrix_eq`, `valueFunction_eq_pageRankVector_probabilistic`, `tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one`, `l2Inner`, `canonicalPairing`, `phiDensity`, `phiSignedMeasure`, `forwardResolvent`, `backwardResolventMeas`, `backwardResolventL2`, `l2Inner_forwardResolvent_eq`, `adjoint_lpForwardResolvent`, `backwardResolventMeas_phiDensity`, `backwardResolventSignedMeasure_phiSignedMeasure` |
| `Papers.arxiv_2605_00532.QuasiStationaryDoob` | Section 3.3 | `perronRoot_le_one_of_isRowSubstochastic`, `perronRoot_lt_one_of_isIrreducible_of_isStrictlyRowSubstochastic`, `existsUnique_quasiStationaryDist`, `quasiStationaryDist`, `existsUnique_perronRightEigenvector`, `perronRightEigenvector`, `doobTransformMatrix`, `stationaryDist_doobTransformMatrix`, `timeRevDoobMatrix`, `stationaryDist_timeRevDoobMatrix`, `transPoisson_eq_pageRankVector`, `transPoisson_eq_pageRankVector_stochastic_boundary`, `trans_teleport_prob_ge` |
| `Papers.arxiv_2605_00532.GeneralDecomposition` | Section 3.3 | `submatrixClass_mem_rowStochastic_of_isSink`, `submatrixClass_isIrreducible_of_isSink`, `submatrixClass_transient_substochastic`, `submatrixClass_transient_dichotomy`, `exists_scc_block_upper_triangular_order`, `effectiveReward`, `effectiveReward_congr_downstream`, `submatrixClass_poisson_eq_effectiveReward`, `valueFunction_decomposition_pagerank`, `valueFunction_decomposition_pagerank_of_nonneg`, `mdpValueFunction_decomposition_pagerank` |
| `Papers.arxiv_2605_00532.AbsorbingAndStickyWalk` | Sections 3.4 & 4 | `perronRoot_submatrixClass_lt_one_absorbing`, `absorbingValueFunction`, `absorbingValueFunction_eq_zero_of_compl`, `absorbingValueFunction_bellman_unique`, `hasSum_absorbingValueFunction`, `integral_totalTrajectoryReward_dirac_absorbing`, `absorbingValueFunction_eq_pageRankVector`, `stickyWalkMatrix`, `stickyStationaryDist`, `stickyWalkMatrix_reversible`, `stickyWalkMatrix_valueFunction_eq_pageRankVector`, `stickyCompleteThreeMDP` |
