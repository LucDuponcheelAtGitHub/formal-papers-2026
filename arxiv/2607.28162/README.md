# On The Most Discriminative Boolean Functions for Correlated Sources

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Chen, Shun Watanabe, and Lei Yu, *On The Most Discriminative Boolean
Functions for Correlated Sources* (`arXiv:2607.28162v1`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *On The Most Discriminative Boolean Functions for Correlated Sources*
- **Author(s)**: Jun Chen, Shun Watanabe, Lei Yu
- **Copyright**: Copyright © 2026 Jun Chen, Shun Watanabe, Lei Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28162 (`arXiv:2607.28162v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, proposition, lemma, and remark of `arXiv:2607.28162v1` is formalized inside
`namespace Papers.arxiv_2607_28162` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms.

The two open problems discussed in Section 4 — the general two-function Kullback–Leibler divergence
maximization problem (`\eqref{eq:divergence-conjecture}`) and the Amari–Kobayashi Fisher
information conjecture (`\eqref{eq:AK-conjecture}`) — are formalized as `Prop` predicates
(`InformationTheory.CorrelatedBooleanDivergenceConjecture` and
`InformationTheory.AmariKobayashiConjecture`), never as axioms. Their local Taylor implication is
proved conditionally as
`amariKobayashiConjecture_of_correlatedBooleanDivergenceConjecture`, while all partial resolutions
and hypothesis-testing theorems proved in the paper are established under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2607_28162/FourierIdentities.lean` | Parity character formulas (`walshChar_eq_prod_neg_one_pow`, `walshChar_eq_neg_one_pow_sum`), unbiased Parseval identity (`sum_nonempty_fourierCoeff_sq_eq_one`), uniform & $\rho$-correlated source marginals (`correlatedSourceMeasure_map_fst`, `correlatedSourceMeasure_map_snd`), conditional expectation representation of $T_\rho$ (`noiseOp_eq_condExpect_sum`), spectral cross-expectation & agreement formulas (`crossExpect_eq_sum_fourierCoeff`, `crossExpect_eq_two_mul_prob_sub_one`, `noiseStab_eq_two_mul_prob_sub_one`, `prob_eq_of_isBoolValued`), level-$k$ output law (`realOutputJointMeasure_real_singleton_self_of_isLevelK`), and non-parity level-$2$ factorization (`nonParityLevelTwo_eq_factored`). |
| Sections 3.1–3.3 | `Papers/arxiv_2607_28162/KLDivergence.lean` | Level-$k$ divergence identity (`klDiv_realOutputJointMeasure_self_of_isLevelK`), two-vector inner-product binary divergence inequality (`innerProductBinaryKL_le_fin`, `toReal_innerProductBinaryKL_le_fin`), unbiased divergence optimality (`klDiv_unbiased_le`, `toReal_klDiv_unbiased_le`) via both `\eqref{eq:min-joint-convexity-bound}` (`klDiv_unbiased_le_min_weighted`) and joint convexity `\eqref{eq:joint-convexity-bound}` (`klDiv_unbiased_le_jointConvexity`, `klDiv_unbiased_le_of_jointConvexity`), $(\eta,\tau)$-pair reduction (`etaTauPairKL_le_half`), biased identical & negated optimality on $[0, 1)$ (`klDiv_biased_self_le`, `klDiv_biased_neg_le`), negative-$\tau$ counterexamples (`not_klDiv_signedEtaTauMeasure_le_half_of_neg_left`, `not_klDiv_signedEtaTauMeasure_le_half_of_neg_right`), matching-mean nonnegative cross-correlation bound (`klDiv_biased_same_mean_nonneg_corr_le`), and level-$k$ local optimality via Markov kernel composition (`localOptKernel`, `klDiv_le_self_of_isLevelK`). |
| Section 3.4 (`\subsection{Remarks on the Remaining Case}`, setup) | `Papers/arxiv_2607_28162/RelaxedSetup.lean` | Fourier sign partition (`posCoeffSupport`, `negCoeffSupport`, `crossCorrCoeff_eq_pos_add_neg`), WLOG marginal ordering (`exists_wlog_marginalPos_ordered`), feasible constraints (`fourier_crossCorr_bounds`, `fourier_l1_cross_le_sqrt_marginals`), relaxed set ${\cal Z}({\cal P}, {\cal N}, \bm{a}, \bm{b})$ (`relaxedTheta`, `relaxedCoeffSet`, `relaxedJointMeasure`), and relaxation upper bound (`klDiv_le_sSup_relaxed`). |
| Section 3.4 (`\subsection{Remarks on the Remaining Case}`, $\rho_1 = 0$) | `Papers/arxiv_2607_28162/RelaxedIndependence.lean` | Mutual-information upper bound $\ln 2 - h\bigl(\frac{1+\rho_0}{2}\bigr)$ for the relaxed optimization problem at $\rho_1 = 0$ (`klDiv_relaxedJointMeasure_zero_right_le`, `sSup_klDiv_relaxedJointMeasure_zero_right_le`). |
| Section 3.4 (`\subsection{Remarks on the Remaining Case}`, tightness & unboundedness) | `Papers/arxiv_2607_28162/RelaxedDivergence.lean` | Tightness of the relaxation for $g = f$ (${\cal N} = \emptyset$, $\bm{a} = \bm{b}$, $\rho_0, \rho_1 \in [0, 1)$) (`klDiv_relaxedJointMeasure_self_le`, `sSup_klDiv_relaxedJointMeasure_self_eq`) and unboundedness (`⊤`) for general $(\rho_0, \rho_1)$ and $f \neq g$ (`exists_relaxedCoeffSet_klDiv_eq_top`, `exists_sSup_relaxed_eq_top`). |
| Section 4 (`\label{section:Fisher}`, setup & conjectures) | `Papers/arxiv_2607_28162/FisherIdentities.lean` | Parametric Fisher information `correlatedFisherInfo`, four-corner score-squared and Walsh–Fourier expansions (`correlatedFisherInfo_eq_scoreSqSum`, `correlatedFisherInfo_eq_fourierSum`), parity and level-$k$ evaluations (`correlatedFisherInfo_parity`, `correlatedFisherInfo_of_isLevelK`), parity supremum equivalence (`sSup_parity_correlatedFisherInfo_eq`), and conjecture equivalences (`amariKobayashiConjecture_eq`, `correlatedBooleanDivergenceConjecture_eq`). |
| Section 4 (`\label{section:Fisher}`, curvature & Taylor limit) | `Papers/arxiv_2607_28162/FisherCurvature.lean` | Vanishing first derivative (`deriv_klDiv_eq_zero`), second-order KL curvature identity (`iteratedDeriv_two_klDiv_eq_correlatedFisherInfo`), quadratic Taylor limit (`tendsto_two_mul_klDiv_div_sq_eq_correlatedFisherInfo`), and conditional derivation of the Amari–Kobayashi conjecture from the correlated Boolean divergence conjecture (`amariKobayashiConjecture_of_correlatedBooleanDivergenceConjecture`). |
| Sections 4.1–4.2 | `Papers/arxiv_2607_28162/FisherOptimality.lean` | Unbiased Fisher information optimality (`fisherInfo_unbiased_le`), biased-to-unbiased rational weight bound (`fisherBiasedWeightFun_le`), and biased identical-function Fisher information optimality on $[0, 1)$ including $\rho = 0$ (`fisherInfo_biased_le`). |
| Sections 5 & 5.1 | `Papers/arxiv_2607_28162/BayesianTesting.lean` | Uniform-prior Bayesian testing (`BayesHypothesis`, `bayesCorrectProb`), optimal decision rule (`optDecisionRule`, `bayesCorrectProb_le_optDecisionRule`, `bayesCorrectProb_optDecisionRule_eq`) with all four partition cases, sharp level-$k^\star$ Bayesian bound & attainment (`bayesCorrectProb_le_max_pow_sub`, `bayesCorrectProb_eq_of_isLevelK`), maximal correlation difference bound (`abs_crossExpect_sub_le_maxCorrDiff`), Hadamard semigroup & Walsh orthogonal diagonalization (`binarySemigroupMatrix_eq_hadamard_mul`, `walshNormalizedMatrix_transpose_mul_corrDiffMatrix_mul`), exact MCD formula (`maxCorrDiff_correlatedSourcePMF_eq`), and level-$k^\star$ sharpness (`abs_crossExpect_sub_eq_maxCorrDiff_of_isLevelK`). |
| Section 6 | `Papers/arxiv_2607_28162/OneFunctionDivergence.lean` | Exact one-function divergence formula (`klDiv_oneFunJointMeasure_eq`, `toReal_klDiv_oneFunJointMeasure_eq`), level-$k$ evaluation (`klDiv_oneFunJointMeasure_of_isLevelK`), exact three-bit majority formula (`toReal_klDiv_oneFunJointMeasure_majThree`), and certified $n = 3$ strict inequalities showing majority beats all level-$k$ functions at $(3/10, 19/20)$ and $(19/20, -19/20)$ (`majThree_oneFun_gt_levelK_at_three_tenths`, `majThree_oneFun_gt_levelK_at_opposite_signs`) while level-$2$ parity beats majority and levels $1, 3$ at $(2/5, 19/20)$ (`levelTwo_oneFun_gt_majThree_and_levelOne_three_at_four_tenths`). |
