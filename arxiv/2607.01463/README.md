# Two Multi-Draw Coupon Collector Models with Different Retention Rules (`arXiv:2607.01463`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Aristides V. Doumas and S. Spektor, *Two Multi--Draw Coupon
Collector models with different retention rules* (`arXiv:2607.01463`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Two Multi--Draw Coupon Collector models with different retention rules*
- **Author(s)**: Aristides V. Doumas, S. Spektor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.01463 (`arXiv:2607.01463v1`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered theorem, lemma, corollary, remark calculation, and illustrative table entry in the
compiled source (`d_CCP_03.tex`) is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
non-standard axioms.

## Module Map

- [`Papers/arxiv-2607.01463.lean`](Papers/arxiv_2607_01463/) — top-level public umbrella re-exporting all modules in `namespace Papers.«arxiv-2607.01463»`.
- [`Defs.lean`](Papers/arxiv_2607_01463/Defs.lean) — canonical uniform $d$-draw product probability space (`drawProcessMeasure`), Problem I keep-all process and stopping time $T_{N,d}$ (`keepAllTime`), Problem II least-collected process and stopping time $T_{N,1}$ (`leastCollectedTime`), Nørlund–Rice integrand definitions, and Problem I asymptotic coefficient recurrences.
- [`CdConstant.lean`](Papers/arxiv_2607_01463/CdConstant.lean) — constant $C_d = \int_0^1 ((1 - (1 - x)^d)^{-1} - (dx)^{-1})\,dx$ and $D_d$, bounds $0 < C_d < 1$, digamma representation $C_d = -(\psi(1/d) + \ln d + \gamma)/d$, strict monotonicity and $C_d \uparrow 1$ with $1 - C_d \sim (\ln d)/d$, and exact closed forms for $d = 2, 3, 4, 5, 6$.
- [`ProblemIIModel.lean`](Papers/arxiv_2607_01463/ProblemIIModel.lean) — phase decomposition $T_{N,1} = \sum_{j=1}^N Y_{j,N}$, independence and geometric distributions of phase waiting times, exact expectation $\mathbb{E}[T_{N,1}]$, exact variance $\mathrm{Var}[T_{N,1}]$, and normalized characteristic function.
- [`ProblemIPoles.lean`](Papers/arxiv_2607_01463/ProblemIPoles.lean) — real and complex pole classification of $\phi_N(s)$ and simplicity of all roots of $Q_N(s)$.
- [`ProblemIExact.lean`](Papers/arxiv_2607_01463/ProblemIExact.lean) — exact first and second moments of $T_{N,d}$, Nørlund–Rice contour representation, residue decomposition across $s = 0$ and the $d - 1$ nonzero poles, and exact residues at $s = 0$.
- [`ProblemIAsymptotics.lean`](Papers/arxiv_2607_01463/ProblemIAsymptotics.lean) — all-orders and leading-order asymptotic expansions of the $s = 0$ residues of $G_N(s)$ and $G_N^{(2)}(s)$.
- [`ProblemINonzeroRoots.lean`](Papers/arxiv_2607_01463/ProblemINonzeroRoots.lean) — asymptotic localization of the $d - 1$ nonzero roots $\omega_{j,N}$ of $Q_N(s)$ and logarithmic potential bounds.
- [`ProblemINonzeroPoles.lean`](Papers/arxiv_2607_01463/ProblemINonzeroPoles.lean) — double-pole residue formulas and exponential decay $O(e^{-AN})$ of the nonzero-pole residue sums for $\mathbb{E}[T_{N,d}]$ and $\mathbb{E}[T_{N,d}^2]$.
- [`ProblemIMain.lean`](Papers/arxiv_2607_01463/ProblemIMain.lean) — all-orders and four-term asymptotic expansions of $\mathbb{E}[T_{N,d}]$, $d = 1$ and $d = 3$ specializations, and leading-order variance $\mathrm{Var}[T_{N,d}] \sim \frac{\pi^2}{6}\frac{N^2}{d^2}$.
- [`ProblemIIExpansion.lean`](Papers/arxiv_2607_01463/ProblemIIExpansion.lean) — smooth inverse expansion of $S_N(x)$, smooth remainder functions $h_m(x; d)$, asymptotic coefficients $\alpha_m(d)$ and $u_j(d)$, and uniform $O(N^{-L-1})$ expansion.
- [`ProblemIIAsymptotics.lean`](Papers/arxiv_2607_01463/ProblemIIAsymptotics.lean) — all-orders and four-term asymptotic expansions of $\mathbb{E}[T_{N,1}]$, logarithmic coefficient equality $\lambda_m(d) = \alpha_{m+1}(d)$, $d = 1$ and $d = 3$ specializations, and second-order variance expansion of $\mathrm{Var}[T_{N,1}]$.
- [`GumbelLimit.lean`](Papers/arxiv_2607_01463/GumbelLimit.lean) — standard Gumbel distribution properties and weak convergence of normalized $T_{N,d}$ to standard Gumbel.
- [`ProblemIIGumbel.lean`](Papers/arxiv_2607_01463/ProblemIIGumbel.lean) — quantitative characteristic-function approximation, weak convergence of normalized $T_{N,1}$ to standard Gumbel, and $O(\log N / N)$ Kolmogorov distance rate for Problem II.
- [`ProblemIKolmogorov.lean`](Papers/arxiv_2607_01463/ProblemIKolmogorov.lean) — quantitative $O(\log N / N)$ Kolmogorov distance rate for Problem I and exact expected read counts $\mathbb{E}[T_{8,d}]$ ($d = 1, \dots, 6$) for combinatorial motif-based DNA data storage.

## Paper Correspondence

| Source Reference | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2, Theorem 1 | `integral_keepAllTime` | `ProblemIExact.lean` |
| Section 2, Lemma 3 | `Complex.sum_Icc_choose_mul_eq_norlundRice_integral`, `ofReal_integral_keepAllTime_eq_norlundRice_integral` | `PaperLib/Combinatorics/Analytic/NorlundRice.lean`, `ProblemIExact.lean` |
| Section 2, Theorem 5 | `keepAllQ_zero`, `deriv_keepAllQ_zero`, `keepAllQ_eq_zero_iff_of_odd`, `keepAllQ_eq_zero_iff_of_even`, `separable_keepAllQPoly`, `meromorphicOrderAt_keepAllPhi_lt_zero_iff` | `ProblemIPoles.lean` |
| Section 2, Theorem 6 | `ofReal_integral_keepAllTime_eq_neg_residue_sub_sum` | `ProblemIExact.lean` |
| Section 2.1, Lemma 7 | `neg_residue_keepAllIntegrand_zero_asymptotic` | `ProblemIAsymptotics.lean` |
| Section 2.1, Lemma 8 | `sum_residue_keepAllIntegrand_nonzero_isBigO_exp` | `ProblemINonzeroPoles.lean` |
| Section 2.1, Theorem 9 | `integral_keepAllTime_asymptotic_four_term` | `ProblemIMain.lean` |
| Section 2.1.1, Theorem 11 | `fullI_asymptotic_expansion` | `ProblemIMain.lean` |
| Section 3, Theorem 12 | `integral_leastCollectedTime` | `ProblemIIModel.lean` |
| Section 3.1, Theorem 14 | `integral_leastCollectedTime_asymptotic_four_term` | `ProblemIIAsymptotics.lean` |
| Section 3.1, Remark ($0 < C_d < 1$, digamma, $d = 2..6$) | `cdConst_pos`, `cdConst_lt_one`, `cdConst_eq_digamma`, `cdConst_two`–`cdConst_six` | `CdConstant.lean` |
| Section 3.1, Remark (monotonicity and ceiling of $C_d$) | `cdConst_strictMono`, `tendsto_cdConst_atTop`, `one_sub_cdConst_isEquivalent` | `CdConstant.lean` |
| Section 3.1, Theorem 17 | `integral_leastCollectedTime_full_asymptotic` | `ProblemIIAsymptotics.lean` |
| Section 3.1, Remark ($d = 3$ comparison) | `fullILambda_eq_fullIIAlpha`, `fullI_asymptotic_three`, `integral_leastCollectedTime_asymptotic_three` | `ProblemIIExpansion.lean`, `ProblemIMain.lean`, `ProblemIIAsymptotics.lean` |
| Section 3.1, Corollary 19 ($d = 1$ collapse) | `fullI_asymptotic_one`, `integral_leastCollectedTime_one`, `integral_leastCollectedTime_one_asymptotic` | `ProblemIMain.lean`, `ProblemIIAsymptotics.lean` |
| Section 4, Theorem 20 (Gumbel limit) | `tendstoInDistribution_keepAllNormalized`, `tendstoInDistribution_leastCollectedNormalized` | `GumbelLimit.lean`, `ProblemIIGumbel.lean` |
| Section 4, Remark (Kolmogorov rate) | `kolmogorov_dist_keepAllNormalizedLaw_isBigO`, `kolmogorov_dist_leastCollectedNormalizedLaw_isBigO` | `ProblemIKolmogorov.lean`, `ProblemIIGumbel.lean` |
| Section 5, Theorem 23 (Problem II variance) | `variance_leastCollectedTime_asymptotic` | `ProblemIIAsymptotics.lean` |
| Section 5, Theorem 25 (Problem I variance) | `tendsto_variance_keepAllTime_div`, `variance_keepAllTime_isEquivalent` | `ProblemIMain.lean` |
| Section 6, Table 3 (DNA storage read counts) | `integral_keepAllTime_eight_one`–`integral_keepAllTime_eight_six`, `integral_keepAllTime_eight_four_lt_quarter_one` | `ProblemIKolmogorov.lean` |

## Formalization Notes

- **Harmonic Bernoulli coefficients**: Equations (38) and (44) of the preprint write $h_r$ for the harmonic Bernoulli coefficients denoted $u_r$ in (43); in the Lean formalization (`Defs.lean` and `ProblemIAsymptotics.lean`), these are uniformly represented via `Real.harmonicBernoulliCoeff`.
