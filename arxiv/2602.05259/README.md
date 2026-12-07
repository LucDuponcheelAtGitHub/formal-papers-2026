# An Asymptotic Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$ (`arXiv:2602.05259v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Asymptotic Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$*
- **Author(s)**: Ashwin Ram, Aaditya Ramdas
- **Copyright**: Copyright © 2026 Ashwin Ram, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05259 (`arXiv:2602.05259v1`, submitted 2026-02-05); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes **all 14 compiled results** (3 main theorems, 4 propositions, 6 lemmas, and 1 corollary) of `arXiv:2602.05259v1` in Lean 4 (`v4.36.0`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero conditional assumptions. The classical Hartman–Wintner law of the iterated logarithm for square-integrable i.i.d. real random variables — used throughout Sections 2–4 and Appendix C — is proved from scratch in `PaperLib.Probability.Concentration.HartmanWintner.Bounds` and `PaperLib.Probability.Concentration.HartmanWintner.Basic` via Kolmogorov's exponential lower-tail inequality, Bennett's inequality, Ottaviani's maximal inequality, and three-level truncation.

All paper-specific declarations reside inside `namespace Papers.arxiv_2602_05259` and are exported via `Papers/arxiv_2602_05259.lean`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2602.05259v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (`sec:upper-law`): empirical setup, $\mathrm{KL}_{\inf}(\nu, m)$, `lem:Taylor` | `Papers/arxiv_2602_05259/Defs.lean` | `empiricalMeasure`, `empiricalMean`, `empiricalVar`, `meanDeficit`, `klInf`, `lilRatio`, `neg_log_one_add_le`, `log_one_add_ge`, `klInf_le_quadratic_of_supp_Icc` |
| Section 2 (`thm:LIL-KLinf`, `eq:KL-asymp`): bounded-support upper LIL | `Papers/arxiv_2602_05259/BoundedLIL.lean` | `ae_eventually_klInf_le_one_add_mul_quadratic`, `ae_limsup_lilRatio_le_one`, `prob_limsup_lilRatio_le_one`, `ae_eventually_klInf_le_one_add_mul_log_log_div` |
| Section 3 (`lem:DV-lower`): Donsker–Varadhan variational lower bound & dual Taylor lower bounds | `Papers/arxiv_2602_05259/Defs.lean` | `donsker_varadhan_lower`, `donsker_varadhan_lower_toReal`, `klDiv_eq_top_of_not_ac`, `klInf_ge_integral_log_of_supp_Icc`, `klInf_ge_quadratic_of_supp_Icc`, `klInf_ge_quadratic_of_supp_Icc'` |
| Section 3 (`thm:LIL-KLinf-equality`, `eq:Delta-LIL`, `eq:KL-inf-asymp`): bounded-support exact LIL | `Papers/arxiv_2602_05259/BoundedLIL.lean` | `ae_hartman_wintner_empiricalMean`, `ae_limsup_meanDeficit_sq_div_eq_one`, `ae_limsup_mul_meanDeficit_sq_div_empiricalVar_eq_one`, `ae_eventually_klInf_ge_one_sub_mul_quadratic`, `ae_limsup_lilRatio_eq_one`, `prob_limsup_lilRatio_eq_one`, `ae_limsup_toReal_lilRatio_eq_one` |
| Section 4 (`prop:KLinf-degenerate`): unconstrained $\mathrm{KL}_{\inf}^{\mathbb{R}}$ collapse | `Papers/arxiv_2602_05259/Defs.lean` | `klInfReal`, `klInfReal_eq_zero` |
| Section 4 & Appendix A (`thm:LIL-growing-envelope`): growing-envelope exact LIL for $\mathrm{KL}_{\inf}^{(t)}$ | `Papers/arxiv_2602_05259/UnboundedLIL.lean` | `ae_eventually_klInfEnv_le_one_add_mul_quadratic`, `ae_eventually_klInfEnv_ge_one_sub_mul_quadratic`, `ae_limsup_lilEnvRatio_eq_one`, `prob_limsup_lilEnvRatio_eq_one`, `ae_limsup_toReal_lilEnvRatio_eq_one` |
| Appendix B (`lem:envelope-subG`, `lem:envelope-subexp`, `lem:envelope-moment`): subgaussian, subexponential, and $p > 2$ moment envelopes & end-to-end LILs | `Papers/arxiv_2602_05259/TailEnvelopes.lean`, `Papers/arxiv_2602_05259/UnboundedLIL.lean` | `subgaussianEnvelope`, `ae_mem_envelopeEvent_subgaussianEnvelope`, `isLittleO_subgaussianEnvelope`, `subexpEnvelope`, `ae_mem_envelopeEvent_subexpEnvelope`, `isLittleO_subexpEnvelope`, `momentEnvelope`, `ae_mem_envelopeEvent_momentEnvelope`, `isLittleO_momentEnvelope`, `ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one`, `ae_limsup_lilEnvRatio_subexpEnvelope_eq_one`, `ae_limsup_lilEnvRatio_momentEnvelope_eq_one` |
| Appendix C (`lem:sprinkling-upper`): boundary mass-sprinkling competitor | `Papers/arxiv_2602_05259/Defs.lean` | `sprinklingMeasure`, `sprinklingWeight_mem_Ioo`, `isProbabilityMeasure_sprinklingMeasure`, `sprinklingMeasure_compl_Icc_eq_zero`, `integral_id_sprinklingMeasure`, `klDiv_sprinklingMeasure_le`, `klInf_le_sprinkling`, `klDiv_sprinklingMeasure_eq_of_measure_singleton_eq_zero`, `tendsto_neg_log_one_sub_div`, `neg_log_one_sub_le_two_mul` |
| Appendix C (`prop:large-envelope-collapse`, `lem:envelope-p2`, `cor:p2-envelope-limsup0`, `prop:p2-no-small-envelope`): supercritical collapse & $p = 2$ threshold tightness | `Papers/arxiv_2602_05259/TailEnvelopes.lean`, `Papers/arxiv_2602_05259/UnboundedLIL.lean` | `tendsto_lilEnvRatio_zero_of_mem_envelopeEvent`, `ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop`, `ae_mem_envelopeEvent_of_summable_inv_sq`, `p2Envelope`, `ae_mem_envelopeEvent_p2Envelope`, `tendsto_p2Envelope_div_lilScale_atTop`, `ae_limsup_lilEnvRatio_p2Envelope_eq_zero`, `criticalP2Measure`, `exists_p2_no_small_envelope` |

## Concrete Domain Witnesses

- **Compact support ($[-1, 1]$)**: `ae_limsup_lilRatio_rademacher_eq_one` and `exists_bounded_klInf_lil_witness` (`BoundedLIL.lean`) instantiate the bounded-support upper and exact LIL theorems on the infinite product of Rademacher distributions.
- **Unbounded light and polynomial tails ($\mathcal{N}(0, 1)$)**: `ae_stdNormal_simultaneous_envelope_dichotomy` and `prob_stdNormal_simultaneous_envelope_dichotomy` (`UnboundedLIL.lean`) instantiate the subgaussian, subexponential, and $p = 4$ moment growing-envelope LILs (`limsup = 1`) alongside the supercritical $p = 2$ envelope collapse (`limsup = 0`) on a single unbounded standard normal i.i.d. process.
- **Critical finite-variance heavy tail ($p = 2$)**: `criticalP2Measure`, `criticalP2Process`, and `exists_p2_no_small_envelope` (`TailEnvelopes.lean`) construct the paper's symmetric survival-law distribution with zero mean and finite positive variance $e^{-1} + 2$ whose i.i.d. draws exceed $\sqrt{t / \log\log t}$ infinitely often with probability one.
