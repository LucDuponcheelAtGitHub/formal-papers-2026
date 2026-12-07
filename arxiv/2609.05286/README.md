# Statistical Reduction Before the Target Is Known: Two Boundary Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, theorems, corollaries, and proofs in Rianne de Heide, *"Statistical reduction before the target is known: two boundary results"* (`arXiv:2609.05286`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Statistical reduction before the target is known: two boundary results*
- **Author(s)**: Rianne de Heide
- **Copyright**: Copyright © 2026 Rianne de Heide (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05286 (`arXiv:2609.05286v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies two extreme boundary cases in which the downstream inferential target is unknown at the time data are reduced or collected:

1. **Bayes-risk preservation and sufficiency (Section 2)**: In a finite statistical experiment $\{P_\theta : \theta \in \Theta\}$ with full-support prior $\pi$, a statistic $T : \mathcal{X} \to \mathcal{S}$ preserves the Bayes risk $R_X(\pi, L) = R_T(\pi, L)$ across every finite decision problem $(\mathcal{A}, L)$ if and only if $P_\theta = K \circ Q_\theta$ for a $\theta$-independent Markov kernel $K$ (Blackwell sufficiency), which in turn is equivalent to classical sufficiency of $T$. Consequently, when distinct observations in the support have non-proportional likelihood vectors, every Bayes-risk preserving statistic is injective on the support.
2. **Post-sampling target specification in independent Gaussian streams (Section 3)**: When sampling adaptively from $m$ independent unit-variance Gaussian streams $N(\sigma_j \Delta, 1)$ ($\sigma \in \{-1, +1\}^m$, $\Delta > 0$) before an external query reveals which coordinate $j$ must be classified with error probability at most $\alpha \in (0, 1/2)$, the optimal symmetric average sample size satisfies $C_m^{\mathrm{post}}(\alpha, \Delta) = m \, C_1(\alpha, \Delta)$ for every $m \ge 1$, and every $\alpha$-correct procedure satisfies the binary relative-entropy lower bounds $\mathbb{E}_\sigma[N_j(\tau)] \ge \mathrm{kl}(1 - \alpha, \alpha) / (2\Delta^2)$ and $\mathbb{E}_\sigma[\tau] \ge m \, \mathrm{kl}(1 - \alpha, \alpha) / (2\Delta^2)$.

## Module Map

All declarations live in `namespace Papers.arxiv_2609_05286` and are re-exported by [Papers/arxiv-2609.05286.lean](Papers/arxiv_2609_05286/):

- [BayesRiskSufficiency.lean](Papers/arxiv_2609_05286/BayesRiskSufficiency.lean): Finite decision problems, Bayes-risk data processing, `IsBayesRiskPreserving` (Definition 1), prior invariance, three-way equivalence `equiv_sufficiency_tfae` (Theorem 1), support injectivity `injOn_support_of_isBayesRiskPreserving` (Corollary 2), and concrete `Bool × Bool` / `Bool` witnesses.
- [SequentialModels.lean](Papers/arxiv_2609_05286/SequentialModels.lean): One-coordinate and `m`-coordinate adaptive Gaussian stream models (`OneCoordSeqTest`, `oneCoordSampleComplexity`, `MultiCoordSeqProc`, `postSampleComplexity`), per-coordinate sample counts `coordSampleCount`, additive sample-size decomposition, and fixed-sample Chebyshev witnesses establishing finiteness of $C_1(\alpha, \Delta)$.
- [ProductProcedure.lean](Papers/arxiv_2609_05286/ProductProcedure.lean): Step-disintegration uniqueness for Ionescu–Tulcea trajectory measures, finite-prefix coordinate stream extraction, construction of the sequential product procedure `productMultiCoordProc`, and the upper bound $C_m^{\mathrm{post}}(\alpha, \Delta) \le m \, C_1(\alpha, \Delta)$ of Theorem 3.
- [LinearSamplePrice.lean](Papers/arxiv_2609_05286/LinearSamplePrice.lean): Randomized `m`-to-`1` coordinate emulation `emulatedOneCoordTest`, reverse lower bound $m \, C_1(\alpha, \Delta) \le C_m^{\mathrm{post}}(\alpha, \Delta)$, and the exact linear scaling identities `postSampleComplexity_eq_mul` and `toReal_postSampleComplexity_eq_mul` (Theorem 3).
- [InformationLowerBound.lean](Papers/arxiv_2609_05286/InformationLowerBound.lean): Binary KL monotonicity, Gaussian Radon–Nikodym step identity, stopped log-likelihood ratio expectations, and the one-coordinate and `m`-coordinate binary relative-entropy lower bounds (Corollary 4).

## Main Results & Source Correspondence

| Source Item (`statistical_reduction_boundary_results_v4.tex`) | Lean Declaration(s) in `Papers.arxiv_2609_05286` |
|:--- |:--- |
| Section 2, Definition 1 (Bayes-risk preserving statistic) | `IsBayesRiskPreserving`, `isBayesRiskPreserving_iff_of_fullSupport` |
| Section 2, Theorem 1 (Equivalence with sufficiency) | `equiv_sufficiency_tfae`, `isBayesRiskPreserving_iff_blackwellSufficient`, `isBayesRiskPreserving_iff_isSufficientStatistic` |
| Section 2, Corollary 2 (Injectivity under singleton minimal-sufficiency classes) | `injOn_support_of_isBayesRiskPreserving` |
| Section 3, Theorem 3 (Exact additive acquisition cost) | `postSampleComplexity_eq_mul`, `toReal_postSampleComplexity_eq_mul` |
| Section 3, Corollary 4 (Information lower bound) | `expectedSampleSize_true_ge_of_isAlphaCorrect`, `expectedSampleSize_false_ge_of_isAlphaCorrect`, `oneCoordSampleComplexity_ge_kl`, `postSampleComplexity_ge_kl`, `expectedCoordSamples_ge_of_isUniformAlphaCorrect`, `expectedStoppingTime_ge_of_isUniformAlphaCorrect` |

## Scope

- Every definition, lemma, theorem, and corollary in `arXiv:2609.05286` is formalized completely with zero `sorry`s and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No substantive divergences from the source paper.
