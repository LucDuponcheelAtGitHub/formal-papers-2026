# Adaptation to Intrinsic Dependence in Diffusion Language Models (`arXiv:2602.20126v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Adaptation to Intrinsic Dependence in Diffusion Language Models* by
Yunxiao Zhao and Changxiao Cai (`arXiv:2602.20126v1`).

## Source & Attribution

- **Title**: *Adaptation to Intrinsic Dependence in Diffusion Language Models*
- **Author(s)**: Yunxiao Zhao, Changxiao Cai
- **Copyright**: Copyright © 2026 Yunxiao Zhao, Changxiao Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20126 (`arXiv:2602.20126v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, corollary, and concrete distribution example in
`arXiv:2602.20126v1` is formalized inside `namespace Papers.arxiv_2602_20126` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero unproved conjecture or preprint hypotheses.

- **Logarithm base convention**: Following `Mathlib`, `TauCeti`, and `PaperLib`, discrete
  Shannon entropy, conditional entropy, Kullback–Leibler divergence, multi-information, total
  correlation (`pmfTotalCorrelationReal`), and dual total correlation
  (`pmfDualTotalCorrelationReal`) use the natural logarithm `Real.log` (nats). All KL divergence
  bounds and proportionality factors (`fTC`, `fDTC`) are base-invariant, while binary entropy, TC,
  and DTC evaluations in `Examples.lean` carry the explicit conversion factor `Real.log 2` (and
  `Real.log (Fintype.card F)` for Reed–Solomon codes over a finite field `F`).
- **Empirical simulation plots**: Section 5 (`experiment.tex`) also presents empirical Monte Carlo
  simulation plots (`Figures 2–3`, together with the batch-size illustration `Figure 1` in Section
  3.1); the mathematical Reed–Solomon code distribution and its exact entropy, TC, and DTC formulas
  from Section 5 are proved in `Examples.lean`, while empirical Monte Carlo plot generation is
  outside mathematical theorem scope.

## Module Map

- **`Papers/arxiv_2602_20126.lean`**: Top-level umbrella module re-exporting all eight leaf modules.
- **`Papers/arxiv_2602_20126/Process.lean`**: Extended token alphabet `Option X`, masking
  projections `maskProj`, forward masking sequence `forwardSeq`, factorized mask predictors
  `MaskPredictor`, optimal conditional predictor `trueMaskPredictor`, reverse unmasking Markov chain
  `reverseChain`, conditioned and marginal output distributions `condSampleDist` and
  `marginalSampleDist`, and the single-batch KL divergence identity (`single_batch_klDiv_eq_tc`,
  `toReal_single_batch_klDiv_eq_tc`).
- **`Papers/arxiv_2602_20126/Decomposition.lean`**: Recursive idealized sub-batch sampler
  `idealSubBatchLaw`, conditional law equivalence with the reverse unmasking chain under $p^\star$
  (`idealSubBatchLaw_fiberCond_eq`, `idealSubBatchLaw_univ_eq_condSampleDist`), and the exact
  one-step recursive KL divergence decomposition (`recursive_klDiv_decomposition`,
  `recursive_klDiv_decomposition_real`).
- **`Papers/arxiv_2602_20126/Objective.lean`**: Masked log-likelihood training objective
  `trainingObjectiveReal`, extended-real negative log-likelihood and
  log-likelihood (`expectedNegLogLik`, `expectedLogLik`), unique optimality of `trueMaskPredictor`,
  prediction error `predErrorENNReal` and `predErrorReal`, uniform batch
  exchangeability `HasUniformBatchExchangeability`, prediction-sampling decoupling
  (`decoupling_eq_ennreal`, `decoupling_eq_real`), and
  schedule-mixture convexity (`klDiv_marginalSampleDist_le`, `toReal_klDiv_marginalSampleDist_le`).
- **`Papers/arxiv_2602_20126/Schedule.lean`**: Distribution-agnostic recursive randomized unmasking
  schedule `recursiveSchedule` and first-batch law `firstBatchPMF`, generic weight/telescoping
  framework (`wGen`, `psiGen`), TC-adaptive schedule `tcSchedule` (`wTC`, `psiTC`, `fTC`), telescoping identities, and
  harmonic and logarithmic upper bounds (`fTC_le_harmonic_bound`, `fTC_le_log_div`).
- **`Papers/arxiv_2602_20126/DTCScheme.lean`**: DTC-adaptive schedule `dtcSchedule` (`wDTC`,
  `psiDTC`, `fDTC`),
  telescoping identities, and harmonic and logarithmic upper bounds (`fDTC_le_harmonic_bound`,
  `fDTC_top_le_harmonic_bound`, `harmonic_pred_le_log_add_one`).
- **`Papers/arxiv_2602_20126/TCAnalysis.lean`**: Uniform batch exchangeability of `tcSchedule`,
  specialization of the recursive KL decomposition to `recursiveSchedule`
  (`recursiveSchedule_klDiv_decomposition_real`), exact inductive TC characterization
  (`tc_klDiv_eq_fTC_mul_tc`, `tc_cond_klDiv_eq_fTC_mul_tc`, `tc_ideal_klDiv_eq_fTC_mul_tc_real`), main TC sampling theorem (`main_tc_theorem_ennreal`, `main_tc_theorem_real`), logarithmic bound (`main_tc_log_bound_real`), and iteration complexity
  (`main_tc_iteration_complexity`).
- **`Papers/arxiv_2602_20126/DTCAnalysis.lean`**: TC–DTC comparison inequality
  (`tc_subset_le_pred_mul_dtc`, `tc_le_pred_mul_dtc`), uniform batch
  exchangeability of `dtcSchedule`, inductive DTC KL bound (`dtc_klDiv_le_fDTC_mul_combo`,
  `dtc_cond_klDiv_le_fDTC_mul_combo`, `dtc_ideal_klDiv_le_fDTC_mul_dtc_real`), main DTC sampling theorem (`main_dtc_theorem_ennreal`,
  `main_dtc_theorem_real`), logarithmic bound (`main_dtc_log_bound_real`),
  and iteration complexity (`main_dtc_iteration_complexity`).
- **`Papers/arxiv_2602_20126/Examples.lean`**: Linear subspace distributions over $\mathbb{F}_2$
  (`linearSubspacePMF`), low-TC parity distribution (`parityPMF`), repetition code separation
  witness (`allOnesPMF`, `parity_and_allOnes_tc_dtc_separation`), and Reed–Solomon code
  distributions over arbitrary finite fields (`reedSolomonPMF`, `reedSolomonPMF_apply`,
  `reedSolomonPMF_tc`, `reedSolomonPMF_dtc`).

Shared polymatroid and measure-theoretic total correlation, dual total correlation, conditional
total correlation, conditional dual total correlation, and binomial double-counting identities are
developed in `PaperLib/InformationTheory/Entropy/TotalCorrelation.lean`.
