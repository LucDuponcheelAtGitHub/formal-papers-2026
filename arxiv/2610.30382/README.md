# Formalization of *The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The longest increasing subsequences of Luce permutations and permutons*
- **Author(s)**: Jacopo Borga, Victor Dubach
- **Copyright**: Copyright © 2026 Jacopo Borga, Victor Dubach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30382v2 (`arXiv:2610.30382v2`, v2 dated 2026-10-29); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, theorems, propositions, lemmas, corollaries, and worked examples of `arXiv:2610.30382v2` inside `namespace Papers.arxiv_2610_30382` (built via Lake library `Papers_arxiv_2610_30382` covering `Papers/arxiv_2610_30382/*.lean`), including McDiarmid's bounded-differences inequality, the exponential representation of Luce permutations, and all three parts of the Luce permuton limit theorem in `Permuton`.

## Axioms

All 1,331 declarations in `Papers.arxiv_2610_30382` are proved completely (`sorry_count = 0`) using only the three standard Lean 4 foundational axioms: `propext`, `Classical.choice`, and `Quot.sound` (zero custom axioms and zero `PaperLib` megatheorems, verified by `lake exe axioms --root Papers`).

## Module Structure & Paper Correspondence

| Module (`Papers/arxiv_2610_30382/...`) | Paper Results Formalized |
| :--- | :--- |
| `Defs.lean` | Core definitions: `inducedPerm`, `seqLIS`, `subPerm`, `restrictedLIS`, `luceMeasure`, `luceExpectedLIS`, `StochDom`, `AsympEq`, `AsympInProb`, `TendstoInProbConst`, `weightBucket`, `growthSum`, `canonicalWeights`, `levelMeasure`, `psiFn`, `luceCdf`, `luceCdfInv`, `luceDensity`, `lucePermutonMeasure`, variational functionals. |
| `AppendixLemmas.lean` | Lemma A.1 (`sqrt_binomial_expectation_asymp`), Lemma A.2 (`expCouplingMeasure`, `lemma_exponential_coupling`), Theorem A.3 (`dkw_inequality`), Corollary A.4 (`dkw_uniform_order_statistics`). |
| `ExponentialAndLuce.lean` | Lemma 1.3 (`map_inducedPerm_expMeasure_pi`), Theorem 1.4(b),(c) (`isPermuton_lucePermutonMeasure`, `lucePermutonMeasure_eq_withDensity`, `lucePermuton_pattern_density`), Example 1.5 (`sukhatme_luceCdf`, `sukhatme_luceDensity`), Lemma 3.1 (`unitSquareSamplePerm_lucePermuton_real_singleton`), Lemma 3.6 (`fixedXSample_luceDensity_eq_luceMeasure`), Lemma 3.8 (`map_subPerm_luceMeasure`). |
| `LucePermutonLimit.lean` | Theorem 1.4(a) (`luce_empiricalPermuton_rect_tendstoInProb`, `luce_empiricalPermuton_integral_tendstoInProb`, `luce_limit_permuton`). |
| `SuperuniformityAndUpperBound.lean` | Theorem 1.1 (`uniform_lis_tendstoInProb`, `uniform_lis_tendsto_moments`, `uniformExpectedLis_div_sqrt_tendsto`), Lemma 2.12 (`monotoneOn_exp_ratio`), Proposition 2.13 (`superuniformity_finite`, `superuniformity_top`, `superuniformity_expMeasure`), Lemma 2.15 (`lis_tail_le_of_density_le`, `lis_expectation_le_of_density_le`), Theorem 2.16 (`mcdiarmid_inequality`), Lemma 3.9 (`lis_high_exponentials_tail_le`, `lis_high_exponentials_expectation_le`). |
| `GrowthRate.lean` | Theorem 2.1 (`luceExpectedLIS_asymp_growthSum`), Corollary 2.14 (`luce_lis_ge_two_sqrt_in_prob`), Corollary 2.17 (`mcdiarmid_for_luce`), Corollary 2.18 (`luce_lis_close_to_expectation`), Theorem 1.6 (`intro_growth_rate_theorem`), Lemma 3.3 (`continuous_luce_expectedLIS_asymp_psiFn`), Example 3.5 (`counterexample_sukhatme_perturbed_lis_ge`). |
| `GrowthRatePsi.lean` | Example 2.3 (`mallowsLike_growthSum_asymp_*`), Proposition 2.4 (`convex_neg_log_imp_antitone_levelMeasure`, `growthSum_canonicalWeights_asymp_psiFn`, `growthSum_canonicalWeights_tail_le`), Lemma 2.8 (`psiFn_isBigO_sqrt_iff_summable_sqrt`). |
| `GrowthRateExamples.lean` | Example 2.9 (`polySukhatme_*`, `expolySukhatme_*`), Example 2.10 (`psiSeq_asymp_*`, `expolySukhatme_psiFn_asymp`), Lemma 2.11 (`levelMeasure_bounds_of_convex_neg_log`). |
| `Coupling.lean` | Proposition 3.7 (`coupling_discrete_and_continuous`). |
| `NorthWestBand.lean` | Corollary 3.10 (`bound_on_lis_northwest_band`). |
| `VariationalBridge.lean` | Equivalence between `ProbabilityTheory.variationalSquareLISConst` and right-continuous monotone curve integrals `variationalConstENN`, stretched density scaling, and convergence $K_{\alpha, \beta} \to K$ as $(\alpha, \beta) \to (1^-, 1^-)$. |
| `RestrictedPermutonLLN.lean` | Proposition 3.12 (`lln_restricted_permuton_samples`). |
| `VariationalReformulation.lean` | Lemma 3.14 (`variationalConst_eq_sSup_scoreU`, `variationalConstENN_eq_iSup_scoreU`) and Section 3.4 variational lower bounds (`variationalScoreU_naiveCurveU`, `variationalScoreU_sukhatme_naiveCurve`, `variationalScoreU_mallows_naiveCurve`, `mallowsLISConst_lt_variationalConst_of_seven_le`). |
| `LuceDensityRegularity.lean` | $C^1$ regularity and local positivity of $\rho_f$ on $[0, \gamma]^2$ (`luceDensity_contDiffOn_and_pos`), and Step 1 tail-index LIS expectation bounds (`discrete_tail_lis_expectation_limsup_le`, `continuous_tail_lis_expectation_limsup_le`). |
| `MainLLN.lean` | Scale invariance of Luce measures/permutons/variational constants, Theorem 3.13 (`lln_luce_with_variational_constant`), and Theorem 1.7 (`intro_lln_theorem`). |
| `Applications.lean` | Flagship instantiations and joint-hypothesis witnesses for Sukhatme weights (`sukhatme_lln`) and Mallows-like weights with Mueller–Starr comparison (`mallows_luce_lln`). |

## Formalization Notes

Source: Jacopo Borga and Victor Dubach, *The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382v2`, 2026).

No mathematical errata were found in the compiled text of `main.tex`. Every compiled theorem, proposition, lemma, corollary, and worked example was formalized faithfully with its stated hypotheses.
