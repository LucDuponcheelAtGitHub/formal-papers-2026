# The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael Pass, *"The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`).

All definitions, lemmas, propositions, theorems, corollaries, and constructive witnesses are formalized inside `namespace Papers.arxiv_2608_16438` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized hypotheses.

## Source & Attribution

- **Title**: *The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach*
- **Author(s)**: Rafael Pass
- **Copyright**: Copyright © 2026 Rafael Pass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16438 (`arXiv:2608.16438v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, algorithmic remark, and qualitative disanalogy/sign-reversal observation in `prompt_value_final.tex` (`arXiv:2608.16438v2`, Sections 2–5, Section 6–7 qualitative phenomena, and Appendix A) is formalized and proved in Lean 4 under standard Lean axioms. Section 6 also reports empirical experiments on GSM8K using `DeepSeek-R1-Distill-Qwen-1.5B` (Figures 1–3); those empirical benchmark runs are outside formal proof, while the mathematical phenomena they illustrate (thinking reversing the non-thinking verdict, quantile-level sign reversals, and unbounded gaps between finite quantile grids and the quantile-free infimum) are formalized via explicit `ThinkingLLM Bool` witnesses in `ProperTimeSearch.lean`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_16438/Defs.lean` | Section 2 | `exp2ENNRealOrderIso`, `llmStepKernel`, `llmTrajMeasure`, `AutoregressiveLLM`, `seqProb`, `seqPMF`, `tsum_length_mul_seqProb_lt_top` |
| `Papers/arxiv_2608_16438/ProgramDefs.lean` | Section 2 | `outputInterval`, `dyadicInterval`, `AutoregressiveLLM.Forces`, `progK`, `aprioriK`, `progPromptVal`, `aprioriPromptVal` |
| `Papers/arxiv_2608_16438/ThinkingDefs.lean` | Sections 3.1–3.3 | `ThinkingLLM`, `rolloutPMF`, `TokenTimeFun`, `generatedThoughtCost`, `prefixPrefillCost`, `aprioriKt`, `progKt`, `measureLowerQuantile`, `pmfLowerQuantile`, `pKtt`, `pKt`, `thinkingAprioriVal`, `thinkingProgVal` |
| `Papers/arxiv_2608_16438/NonThinking.lean` | Section 2 & Appendix A | `dyadic_subinterval_exists`, `intervalProgK_bounds`, `refinedInterval`, `aprioriPromptVal_eq_tokenwise_sum`, `progK_sub_aprioriK_bounds`, `abs_progPromptVal_sub_aprioriPromptVal_lt_two`, `rem_leverage_arbitrarily_negative`, `rem_leverage_one_token_arbitrarily_large`, `evalPromptValFromLogProbs_exact`, `evalPromptValFromLogProbs_approx` |
| `Papers/arxiv_2608_16438/Estimation.lean` | Section 4 (`\label{sec:protocol}`, KV-cache remark) | `empiricalLowerQuantile`, `additive_chernoff_upper`, `additive_chernoff_lower`, `protocolMeasure`, `single_context_quantile_estimation`, `thm_estimate_simultaneous_quantiles`, `thm_estimate_prompt_value_interval`, `thm_estimate_polytime_bound`, `remark_kv_cache_token_evaluations` |
| `Papers/arxiv_2608_16438/TokenCost.lean` | Section 5 (`\label{sec:tokencost}`, general cost aggregators & Footnote 7) | `reproductionMeasure`, `tokenCost`, `bestPrefixTokenCost`, `thm_bill_tokenCost`, `prop_kttc`, `thm_pktcost`, `thm_pktcost_ratio`, `CostAggregator`, `generalizedAprioriKt`, `hybridCostAggregator` |
| `Papers/arxiv_2608_16438/ThinkingSemantics.lean` | Subsection 3.4 & cylinder-sum LLM constructors | `progKt_sub_aprioriKt_bounds`, `prop_pkt_semantics_complexity`, `prop_pkt_semantics_promptVal`, `mkAutoregressiveLLMOfRawSeqProb`, `mkBoundedAutoregressiveLLM` |
| `Papers/arxiv_2608_16438/VerifiedAcceptance.lean` | Subsection 3.5 | `VerdictToken`, `verdictThinkingLLM`, `verdictThinkingLLM_rolloutPMF_map_inl`, `acceptanceCost`, `verdict_aprioriKt_eq_log2_acceptanceCost`, `verdict_pKtt_eq_log2_quantile`, `verdict_promptVal_eq_logb_ratio` |
| `Papers/arxiv_2608_16438/ProperTimeSearch.lean` | Section 5 & Sections 6–7 witnesses | `singleMeasurePk`, `gridMeasurePk`, `properTimeSearchCost`, `exp2_singleMeasurePk_verdict_eq_properTimeSearchCost`, `dyadicQuantileGrid`, `thm_estimate_gridMeasurePk`, `gridMeasurePk_unbounded_gap_witness`, `thinking_reverses_nonthinking_verdict_witness`, `quantile_dependence_sign_reversal_witness`, `verified_acceptance_nonvacuity_witness` |
