# Formalization of *On design-unbiased algorithmic Machine Learning* (`arXiv:2606.28795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and minor algebraic notes encountered while formalizing *On design-unbiased algorithmic Machine Learning* (`arXiv:2606.28795v1`, `designUnbiasML.tex`). Compiling finite-population counterexamples and exact repaired expressions are provided in [`ErrataExamples.lean`](Papers/arxiv_2606_28795/ErrataExamples.lean).

### Discrepancies with Compiling Counterexamples

1. **Example 2 (`designUnbiasML.tex`, lines 258–260)**:
   - *Printed expressions*: For a population of size $N$ with $x_i = 1$ ($i = 1, 2$), $x_i = 0$ ($i \neq 1, 2$), $y_1 = 1$, $y_i = 0$ ($i \neq 1$), and $k = 1$ under an SRS-SRS $pq$-design, Example 2 writes the biases for $\bar{Y}_R$ as $(N - 1)^{-1} \bigl(\frac{n}{N - 1} - 1\bigr)$ (sample-1NN), $(N - 1)^{-1} \bigl(\frac{n_1}{N - 1} - 1\bigr)$ (SRB-1NN), and $(N - 1)^{-1} \bigl(\frac{5n}{4(N - 1)} - 1\bigr)$ (residual-tuned SRB-1NN for $n_1 = n_2$).
   - *Discrepancy and repair*: Following Appendix B (`designUnbiasML.tex`, lines 644–682), dividing the total out-of-sample error expectation by $N - n$ yields leading factor $N^{-1}$ rather than $(N - 1)^{-1}$, and for $n_1 = n_2 = n/2$ the residual-tuned bias is
     $$\frac{1}{N}\Bigl(\frac{n_1}{N - 1} - 1\Bigr) + \frac{N - n}{2 N (N - 1)} = \frac{2 - N}{2 N (N - 1)}.$$
     For $(N, n, n_1, n_2) = (8, 6, 3, 3)$, the exact biases are $-1/56$, $-1/14$, and $-3/56$, whereas the printed expressions evaluate to $-1/49$, $-4/49$, and $1/98$ (`counterexample_example2_toy_bias_formulas` in [`ErrataExamples.lean`](Papers/arxiv_2606_28795/ErrataExamples.lean); exact general formulas in `toyExample_bias_sampleKNN`, `toyExample_bias_srbKNN`, and `toyExample_bias_residTunedSRBKNN_equal_split` in [`ToyExample.lean`](Papers/arxiv_2606_28795/ToyExample.lean)).

2. **Appendix C (`designUnbiasML.tex`, line 756)**:
   - *Printed expression*: For $B(s_1) = N^{-1} \sum_{i \notin s} e_i(s_1)$, the Horvitz–Thompson variance estimator $\hat{V}_s\{B(s_1) \mid s_1\}$ is written as $\sum_{i \in s_2} \sum_{j \in s_2} \bigl(1 - \frac{\pi_{2i}\pi_{2j}}{\pi_{2ij}}\bigr) e_i(s_1) e_j(s_1)$, omitting the leading $N^{-2}$ factor.
   - *Discrepancy and repair*: Because $B(s_1) = N^{-1} \sum_{i \notin s} e_i(s_1)$ carries the factor $N^{-1}$ and $\sum_{i \in s_2} e_i(s_1) = \pi_{2i} \sum_{i \in s_2} \pi_{2i}^{-1} e_i(s_1)$ for constant $\pi_{2i} = n_2 / (N - n_1)$, multiplying line 756 by $N^{-2}$ yields $\hat{V}_s\{B(s_1) \mid s_1\} = (n_2 / N)^2 v_2$, whereas dividing by $\pi_{2i}\pi_{2j}$ as well yields the full Horvitz–Thompson variance estimator $((N - n_1)/N)^2 v_2$ (`htVarOutOfSampleError_eq` in [`Inference.lean`](Papers/arxiv_2606_28795/Inference.lean)). With $N = 4$, $n_1 = 1$, $n_2 = 2$, $s_1 = \{3\}$, and $e = (1, 0, 0, 0)$ on `Fin 4`, the unscaled double sum has conditional expectation $2/9$, whereas $\mathrm{Var}_s(B(s_1) \mid s_1) = 1/72$ (differing by $N^2 = 16$; `counterexample_appendixC_ht_var_scaling` in [`ErrataExamples.lean`](Papers/arxiv_2606_28795/ErrataExamples.lean)).

3. **Appendix D (`designUnbiasML.tex`, line 819)**:
   - *Printed expression*: The Monte Carlo sample variance approximation is written as $\frac{1}{T - 1}\bigl(\sum_{t=1}^T \hat{P}(s_1^{(t)}) - \frac{1}{T} \sum_{t=1}^T \hat{P}(s_1^{(t)})\bigr)^2$, placing the outer summation inside the square.
   - *Discrepancy and repair*: Plunging the outer summation inside the square yields $\frac{T - 1}{T^2} \bigl(\sum_{t=1}^T X_t\bigr)^2$ (for example, $1/4$ instead of $1/2$ on $(0, 1)$ and $0$ instead of $2$ on $(1, -1)$ at $T = 2$). Placing the summation outside the squared deviations, $\frac{1}{T - 1}\sum_{t=1}^T \bigl(X_t - \frac{1}{T}\sum_{r=1}^T X_r\bigr)^2$, restores unbiasedness for $T \ge 2$ (`counterexample_appendixD_mc_var_sum_placement` in [`ErrataExamples.lean`](Papers/arxiv_2606_28795/ErrataExamples.lean) and `mcVarQEst_unbiased` in [`Inference.lean`](Papers/arxiv_2606_28795/Inference.lean)).

### Additional Formalization Notes

- **Propositions 1–3 (`designUnbiasML.tex`, lines 180–211 and 393–398)**: The paper writes $q_{2i} \coloneq \Pr(i \in s_2 \mid i \in s)$ when conditioning on a realized sample $s \ni i$. Equating conditional expectations given $i \in s$ with those given $i \in s_2$ uses sample-homogeneity of the conditional OOB inclusion probability $\Pr(i \in s_2 \mid s) = \Pr(i \in s_2 \mid i \in s)$ across samples $s \ni i$ with $p(s) > 0$ (which holds automatically for SRS-$q$, Bernoulli-$q$, and balanced $L$-folding). `isPQUnbiased_of_qBenchmarking`, `oobTunedPredictor_isPUnbiased` ([`Prediction.lean`](Papers/arxiv_2606_28795/Prediction.lean)), and `oobAccuracyEstimator_isPQUnbiased` ([`Classification.lean`](Papers/arxiv_2606_28795/Classification.lean)) state this condition explicitly.
- **Section 4.1 (`designUnbiasML.tex`, lines 336–339)**: For stratum proportion $P_x = N_x^{-1} \sum_{i : x_i = x} y_i$ and independent draws $u_i \sim \mathrm{Unif}(0, 1)$, the expected predicted class-1 proportion $E_u\bigl(N_x^{-1} \sum_{i : x_i = x} \mathbb{I}(u_i \le P_x)\bigr)$ equals $P_x$, whereas the expected exact-match indicator $E_u\bigl(N_x^{-1} \sum_{i : x_i = x} \mathbb{I}(y_i = \mathbb{I}(u_i \le P_x))\bigr)$ equals $P_x^2 + (1 - P_x)^2$. Both identities are proved in [`Classification.lean`](Papers/arxiv_2606_28795/Classification.lean) (`expect_unit_randomizedClassifier_pred_eq` and `expect_unit_randomizedClassifier_accuracy_eq`).

## Source & Attribution

- **Title**: *On design-unbiased algorithmic Machine Learning*
- **Author(s)**: Li-Chun Zhang, Siu-Ming Tam, Luis Sanguiao-Sande, Wesley Yung, Anders Holmberg
- **Copyright**: Copyright © 2026 Li-Chun Zhang, Siu-Ming Tam, Luis Sanguiao-Sande, Wesley Yung, Anders Holmberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28795 (`arXiv:2606.28795v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, corollaries, and exact analytical examples of *On design-unbiased algorithmic Machine Learning* (`arXiv:2606.28795v1`, Sections 2–5 and Appendices A–D) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, the formalization establishes:
1. **Two-stage $pq$-sampling designs and representative training** (Section 2.1, Appendix A.1–A.3): joint factorization $q(s_1 \mid s) p(s) = f(s_1) f(s \mid s_1)$, necessary and sufficient characterizations of representative training for all predictors (`\eqref{RT:all}`) and for a fixed predictor via zero conditional covariance (`\eqref{RT:given}`), and exact verification for SRS-SRS, Poisson-Bernoulli, and the four-unit illustrative design.
2. **Design-unbiased prediction and OOB tuning** (Section 2.2, Appendix A.4–A.5): equivalence of population-total unbiasedness and out-of-sample prediction unbiasedness, $q$-benchmarking sufficiency (`\eqref{OOB-q}`), and exact $p$-unbiasedness of the out-of-bag tuned subsampling Rao-Blackwell (SRB) predictor (`\eqref{OOB-tuned}`).
3. **Design-based classification accuracy** (Section 4, Section 5, Appendix A.6–A.7): stratum-level unbiasedness of unit-level randomized classifiers, representative-training invariance of Monte Carlo SRB probabilities (`\eqref{unbiasMC}`), regularity condition `(M)`, satisfaction of `(M)` by randomized classifiers versus failure for deterministic threshold classifiers, Horvitz-Thompson OOB accuracy estimation (`\eqref{cls-est}`), Rao-Blackwellized accuracy indicators, and truncation accuracy loss (Example 3).
4. **Finite-sample kNN bias analysis and design-based variance/MSE inference** (Section 3.1, Appendices B–D): out-of-sample $p$-unbiasedness of the sample mean under SRSWOR, exact finite-population biases of sample-1NN, SRB-1NN, residual-tuned SRB-1NN, and OOB-tuned SRB-1NN (Example 2), conditional and unconditional bias and MSE unbiasedness for SRB-kNN predictors (Appendix C), and unbiased Monte Carlo $q$-variance and MSE estimators across $T \ge 2$ replicates (Appendix D).

Empirical Monte Carlo simulation tables (`tab:sim`, `tab:bias`, `tab:accuracy`) and the simulated scatter plot (`fig:popSim`) in Sections 3.2 and 5 are numerical experiments outside the scope of deductive formalization.

## Module Map

- [`Papers/arxiv_2606_28795.lean`](Papers/arxiv_2606_28795/): top-level entry point re-exporting all formalization modules.
- [`Papers/arxiv_2606_28795/Defs.lean`](Papers/arxiv_2606_28795/Defs.lean):
  - `PQDesign`: two-stage finite-population $pq$-sampling design with positive first-order inclusion probabilities $0 < \pi_i < 1$ and positive out-of-bag inclusion probabilities $\Pr(i \in s \setminus s_1) > 0$.
  - `IsRepresentativeTraining`, `SatisfiesRTAll`, `IsPQUnbiased`, `IsPUnbiased`: representative training (`\eqref{RT}`), universal inclusion criterion (`\eqref{RT:all}`), and out-of-sample unbiasedness predicates.
  - `srbPredictor`, `oobTunedShift`, `oobTunedPredictor`, `residTunedSRBPredictor`, `srsOOBTunedSRBPredictor`, `mcSRBPredictor`: SRB, residual-tuned, OOB-tuned, and Monte Carlo SRB predictors.
  - `oobAccuracyEstimator`, `outOfSampleAccuracyCount`, `outOfSampleAccuracy`: OOB and out-of-sample classification accuracy quantities (`\eqref{cls1}`, `\eqref{cls}`, `\eqref{cls-est}`).
- [`Papers/arxiv_2606_28795/Prediction.lean`](Papers/arxiv_2606_28795/Prediction.lean):
  - `PQDesign.jointProb_eq_marginalF_mul_condF`, `PQDesign.inclusionProbP_eq_inclusionProbS1_add_probOOB`: $pq$-factorization (`\eqref{pq}`) and inclusion probability decompositions.
  - `isRepresentativeTraining_forall_iff`, `isRepresentativeTraining_iff_cov_zero`: Lemma 1.
  - `srsSrsDesign`, `srsSrsDesign_satisfiesRTAll`, `example1Design`, `poissonBernoulliDesign`, `poissonBernoulliDesign_satisfiesRTAll`: Corollaries 1–2 and Example 1.
  - `expectP_predTotal_eq_iff`, `isPQUnbiased_of_qBenchmarking`, `srsSrsDesign_isPQUnbiased_of_sum_eq`, `oobTunedPredictor_isPUnbiased`, `srsSrsDesign_oobTunedShift_eq`, `srsSrsDesign_oobTunedPredictor_isPUnbiased`: Propositions 1–2 and Corollaries 3–4.
- [`Papers/arxiv_2606_28795/Classification.lean`](Papers/arxiv_2606_28795/Classification.lean):
  - `randomizedHitProb`, `integral_Icc_unit_randomizedHit`, `expect_unit_randomizedClassifier_pred_eq`, `expect_unit_randomizedClassifier_accuracy_eq`: unit-level and stratum-level randomized classification identities (`designUnbiasML.tex:336-339`).
  - `IsExchangeableSplitDesign`, `mcSRBPredictor_unbiased_of_representative`: Monte Carlo SRB representative-training invariance (`\eqref{unbiasMC}`).
  - `SatisfiesConditionM`, `condExpect_eq_of_conditionM`, `randomizedClassifier_satisfiesConditionM`, `deterministicClassifier_not_satisfiesConditionM`: Condition `(M)` and Lemma 2.
  - `oobAccuracyEstimator_isPQUnbiased`, `oobAccuracyEstimator_isPQUnbiased_classifier`, `oobAccuracyEstimator_isPQUnbiased_of_conditionM`: Proposition 3.
  - `raoBlackwellAccuracyIndicator`, `raoBlackwellAccuracyIndicator_eq_expect`, `clampUnit`, `example_inBounds_shift_accuracy_preserved`, `example_truncation_accuracy_drop`: Rao-Blackwellized accuracy indicator (`designUnbiasML.tex:437`) and Example 3 (`designUnbiasML.tex:501-502`).
- [`Papers/arxiv_2606_28795/ToyExample.lean`](Papers/arxiv_2606_28795/ToyExample.lean):
  - `srsSampleProb`, `srsSubsampleProb`, `srsSrsPQDesign`, `popMean`, `predPopMeanEst`, `outOfSampleMean`: SRS-SRS design and population-mean estimators.
  - `srs_sampleMean_isPUnbiased`, `srsSrs_sampleMean_isPUnbiased`: $p$-unbiasedness of the sample mean under SRSWOR (`designUnbiasML.tex:253`).
  - `toyX`, `toyY`, `toyKNN1`, `tieBrokenKNN1`, `toyKNN1_eq_tieBrokenKNN1`, `toyExample_bias_sampleKNN`, `toyExample_bias_srbKNN`, `toyExample_bias_residTunedSRBKNN`, `toyExample_bias_residTunedSRBKNN_equal_split`, `toyExample_bias_oobTunedSRBKNN`: Example 2 and Appendix B.
- [`Papers/arxiv_2606_28795/Inference.lean`](Papers/arxiv_2606_28795/Inference.lean):
  - `srbBiasEst_eq`, `srbCondBiasEst_unbiased`, `residTunedCondBiasEst_unbiased`, `htVarOutOfSampleError_eq`, `srbCondMSEEst_unbiased`, `srbMSEEst_unbiased`, `residTunedCondMSEEst_unbiased`, `residTunedMSEEst_unbiased`, `oobTunedCondMSEEst_unbiased`, `oobTunedMSEEst_unbiased`: Appendix C bias and MSE inference.
  - `mcSampleVar`, `mcSRBMSEEst`, `mcVarQEst_unbiased`, `mcSRBMSEEst_unbiased`: Appendix D Monte Carlo variance and MSE unbiasedness.
- [`Papers/arxiv_2606_28795/ErrataExamples.lean`](Papers/arxiv_2606_28795/ErrataExamples.lean):
  - `counterexample_example2_toy_bias_formulas`, `counterexample_appendixC_ht_var_scaling`, `counterexample_appendixD_mc_var_sum_placement`: compiling counterexamples and verified repairs for the algebraic discrepancies noted in `## Formalization Notes`.
