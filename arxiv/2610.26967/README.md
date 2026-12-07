# When Weak Submodularity Meets Matroids: How Does Standard Greedy Behave? (`arXiv:2610.26967v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *When Weak Submodularity Meets Matroids:
How Does Standard Greedy Behave?* (`arXiv:2610.26967v2`).

## Formalization Notes

None.

Every formalizable theorem, proposition, and lemma statement in
`Zhang_Greedy_Weak_Submodularity_arXiv.tex` (`arXiv:2610.26967v2`)
holds as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: When Weak Submodularity Meets Matroids: How Does Standard Greedy Behave?
- **Authors**: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and Dacheng Tao
- **Copyright**: Copyright © 2026 Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and Dacheng Tao
  (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [`arXiv:2610.26967v2`](https://arxiv.org/abs/2610.26967) (`arXiv:2610.26967v2`, posted
  2026-10-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are
  provided as-is without warranties of any kind (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_26967/`,
  `Papers/arxiv_2610_26967.lean`, and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint, translating and mechanizing its mathematical
  definitions, statements, and proofs. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

- **Scope**: Formalizes every mathematical definition, lemma, proposition, and theorem in Sections
  1–5 and Appendices A–B of
  `Zhang_Greedy_Weak_Submodularity_arXiv.tex` (`arXiv:2610.26967v2`)
  inside `namespace Papers.arxiv_2610_26967`, over genuine finite `Matroid` types from
  `Mathlib`, `TauCeti.IsSubmodular` from `TauCeti`, `PaperLib.Combinatorics.Matroid`, and
  `PaperLib.Optimization.SubmodularityRatio`.

## Section-to-Module Mapping

| Source Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 3 template | `Defs.lean` | `IsWeaklySubmodular`, `isWeaklySubmodular_one_of_isSubmodular`, `isWeaklySubmodular_iff_le_submodularityRatio`, `isSubmodular_iff_isWeaklySubmodular_one`, `IsForwardGreedySeq`, `exists_isForwardGreedySeq`, `matroidOpt`, `greedyRatioSet`, `greedyApproxRatio`, `polyB`, `UpperGround`, `badGoodPartitionMatroid`, `templateObj`, `greedyApproxRatio_le_of_templateObj` |
| Section 3.1 & Appendix A.1–A.3 | `UpperHarmonic.lean` | `harmonicMean`, `harmonicCore`, `harmonicSetFn`, `concaveOn_harmonicCore`, `isWeaklySubmodular_harmonicSetFn`, `harmonicUpperTerm`, `greedyApproxRatio_le_harmonic_min`, `greedyApproxRatio_le_harmonic_rate`, `greedyApproxRatio_one_le_half`, `greedyApproxRatio_le_half`, `exists_harmonic_nonSubmodular_mem_greedyRatioSet` |
| Section 3.2 & Appendix A.4–A.6 | `UpperPower.lean` | `powerMeanCore`, `powerSetFn`, `powerRatioConst`, `concaveOn_powerMeanCore`, `sum_marginalReturn_powerSetFn_ge`, `tauGammaFn`, `exists_tau_eq`, `cappedPowerCore`, `cappedPowerSetFn`, `isWeaklySubmodular_cappedPowerSetFn`, `powerUpperTerm`, `greedyApproxRatio_le_power_of_le`, `greedyApproxRatio_le_power_min` |
| Section 3.3 & Appendix A.7 | `UpperUniform.lean` | `uniformProfile`, `greedyApproxRatio_le_twenty_mul_uniformProfile`, `greedyApproxRatio_le_uniform` |
| Section 4.1 & Appendix B.1–B.7 | `LowerUniversal.lean` | `greedyVal`, `greedyGain`, `weightedGain`, `prefixSum`, `weightedGain_eq_mul_sub_prefixSum`, `greedyVal_le_weightedGain`, `exists_optimal_base_ordering`, `delayed_marginal_le`, `prefix_opt_le`, `prefix_opt_terminal_le`, `recurrence_aggregation`, `universal_lower_of_seq`, `greedyApproxRatio_ge_universal`, `endpoint_lower_of_seq`, `greedyApproxRatio_ge_endpoint`, `greedyApproxRatio_ge_universal_max_endpoint`, `lower_strict_gt_gatmiry`, `greedyApproxRatio_gt_gatmiry` |
| Section 4.2 & Appendix B.8–B.10 | `LowerRefined.lean` | `polyD`, `near_delayed_marginal_le`, `near_prefix_opt_le`, `near_prefix_opt_terminal_le`, `near_lower_of_seq`, `greedyApproxRatio_ge_near`, `greedyApproxRatio_ge_uniform_fourth`, `greedyApproxRatio_ge_uniform` |
| Section 1, Section 3.1 endpoint equality & Section 5 | `Main.lean` | `greedyApproxRatio_one_eq_half`, `asymptoticProfile`, `greedyApproxRatio_complete_bounds`, `exists_theta_consts_greedyApproxRatio`, `greedyApproxRatio_isTheta_asymptoticProfile`, `greedyApproxRatio_theta_div_of_mul_le`, `greedyApproxRatio_isTheta_div_of_mul_le`, `greedyApproxRatio_isTheta_div_of_isBigO`, `greedyApproxRatio_theta_rpow_of_le_half_one_le_mul`, `greedyApproxRatio_isTheta_rpow_of_le_half`, `greedyApproxRatio_isTheta_rpow_of_tendsto`, `greedyApproxRatio_theta_inv_sqrt_of_fixed_gamma`, `greedyApproxRatio_isTheta_inv_sqrt`, `intended_domain_nonvacuity_check` |
