# Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions*
- **Author(s)**: Artatrana Suna, Prasanta Kumar Ray
- **Copyright**: Copyright © 2026 Artatrana Suna, Prasanta Kumar Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01268 (`arXiv:2607.01268v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes in Lean 4 (`v4.36.0`) **arXiv:2607.01268v1** (*"Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions"* by Artatrana Suna and Prasanta Kumar Ray, submitted 2026-06-30, revised 2026-07-03).

For $\lambda > 0$ and $u \in (-1/\lambda, \infty)$, Carlitz's degenerate exponential function is $e_\lambda(u) = (1 + \lambda u)^{1/\lambda}$, with $n$-th Taylor remainder
$$R_{n,\lambda}[e_\lambda](u) = e_\lambda(u) - \sum_{j=0}^{n} (1)_{j,\lambda} \frac{u^j}{j!}$$
and normalized remainder
$$T_{n,\lambda}[e_\lambda](u) = \frac{(n+1)!}{(1)_{n+1,\lambda}} \frac{R_{n,\lambda}[e_\lambda](u)}{u^{n+1}} = (n + 1) \int_0^1 (1 - v)^n (1 + \lambda u v)^{\frac{1}{\lambda} - n - 1}\,\mathrm{d}v.$$

All definitions, lemmas, theorems, and corollaries in Sections 2–8 of the compiled manuscript (`normalized_remainder_of_degenerate_exponential.tex`, `arXiv:2607.01268v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or open-conjecture hypotheses.

## Module Organization & Section-to-Module Mapping

| Source Section & Labels | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2 | Degenerate falling factorials, $e_\lambda(u)$, binomial expansion, uniform compact domination | `PaperLib.Analysis.DegenerateExponential` (`degFallingFactorial`, `Real.expDeg`, `Real.hasSum_expDeg`, `Real.exists_abs_one_add_mul_rpow_le`); `Papers.arxiv_2607_01268.IntegralRep` (`series_expansion`, `uniform_domination`) |
| Section 3 | Exceptional set $\Lambda_n$, $R_{n,\lambda}[e_\lambda]$, $T_{n,\lambda}[e_\lambda]$, integral representation, continuation across $\Lambda_n$, strict positivity | `Papers.arxiv_2607_01268.IntegralRep` (`exceptionalSet`, `degExpRemainder`, `degNormRemainderAlg`, `degNormRemainder`, `integral_rep`, `continuousOn_degNormRemainder_param`, `tendsto_degNormRemainderAlg_nhdsWithin`, `degNormRemainder_pos`) |
| Section 4 | Parameter $\alpha(\lambda,n) = \frac{1}{\lambda} - n - 1$, first derivative formula, strict monotonicity threshold at $\lambda = \frac{1}{n+1}$ | `Papers.arxiv_2607_01268.MonotonicityAndLogConvexity` (`alphaParam`, `deriv_degNormRemainder`, `hasDerivAt_degNormRemainder`, `strictMonoOn_degNormRemainder_of_lt`, `degNormRemainder_eq_one_of_eq`, `strictAntiOn_degNormRemainder_of_gt`, `monotonicity_threshold`) |
| Section 5 (`\label{thm:log-convex-failure}`, `\eqref{eq:kth-T}`) | Higher derivatives, phase transitions in logarithmic convexity across $\frac{n+1}{n^2+4n+5}$ and $\frac{1}{n+2}$, Beta factorization, $u^2 L(u) \to -\alpha < 0$, failure of global log-convexity on $(0, \infty)$ | `Papers.arxiv_2607_01268.IntegralRep` (`contDiffOn_degNormRemainder`, `iteratedDeriv_degNormRemainder`); `Papers.arxiv_2607_01268.MonotonicityAndLogConvexity` (`logSecondDeriv`, `log_convex_failure`, `asymptoticIntegral_isEquivalent`, `tendsto_sq_mul_logSecondDeriv_atTop`, `not_convexOn_log_degNormRemainder_Ioi`) |
| Section 6 | Absolute monotonicity on $[0, \infty)$ iff $\frac{1}{\lambda} - n - 1 \in \mathbb{N}$; countable, Lebesgue measure-zero parameter locus | `Papers.arxiv_2607_01268.AbsMonotonicity` (`IsAbsolutelyMonotone`, `isAbsolutelyMonotone_degNormRemainder_iff`, `absolutelyMonotoneOn_degNormRemainder_iff`, `absMonotoneParamSet_eq_range`, `volume_absMonotoneParamSet`, `ae_not_absolutelyMonotoneOn_degNormRemainder`) |
| Section 7 | Four-regime two-sided bounds on $T_{n,\lambda}[e_\lambda](u)$, pointwise sharpness at $u = 0$, truncation-error bounds for $R_{n,\lambda}[e_\lambda](u)$ | `Papers.arxiv_2607_01268.BoundsAndClassicalLimit` (`degNormRemainder_bounds_of_pos_of_lt`, `degNormRemainder_bounds_of_pos_of_gt`, `degNormRemainder_bounds_of_neg_of_lt`, `degNormRemainder_bounds_of_neg_of_gt`, `degNormRemainder_bounds_sharp_at_zero`, `degExpRemainder_bounds_of_pos`, `degExpRemainder_bounds_of_neg_of_odd`, `degExpRemainder_bounds_of_neg_of_even`) |
| Section 8 | Convergence $\lim_{\lambda \to 0^+} T_{n,\lambda}[e_\lambda](u) = T_n[e^u]$ and strict monotonicity in the increasing regime | `Papers.arxiv_2607_01268.BoundsAndClassicalLimit` (`classicalNormRemainder`, `tendsto_degNormRemainder_nhdsGT_zero`, `strictMonoOn_degNormRemainder_of_mem_Ioo`, `classical_limit_and_strictMono`) |

The top-level umbrella module `Papers/arxiv_2607_01268.lean` re-exports all four paper modules under `namespace Papers.arxiv_2607_01268`.
