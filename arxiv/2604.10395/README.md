# Formalization of `arXiv:2604.10395v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A remark on the comparison of the sum and the maximum of positive random variables*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2026 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10395 (`arXiv:2604.10395`, formalized from `arXiv:2604.10395v3`, `disprove-AV-arXiv-v3.tex`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository provides a complete formalization of all definitions, lemmas, propositions, theorems, numerical table entries, and remarks in `arXiv:2604.10395v3`, proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

In particular:
- Theorem 1.1 (`thm:dis-AV`) is proved in full, including both the $\beta \ge 1$ stretched-exponential Chebyshev case and the $0 < \beta < 1$ subexponential case; the cited heavy-tail theorem of Denisov, Foss, and Korshunov (2008, Theorem 2) is proved from scratch in Lean rather than axiomatized.
- Specializations are established on canonical `TauCeti.Probability` laws: `generalizedGammaMeasure` (Stacy, 1962) and the half-normal family (`chiMeasure 1 s`, `foldedNormalMeasure 0 s`, and $|Z_i|$ for centered Gaussians $Z_i$), disproving the Arnold–Villaseñor conjecture $S_n \stackrel{d}{=} (n!)^{1/n} M_n$ for all $n \ge 3$.
- The alternative $n = 3$ proof for the standard half-normal law is formalized faithfully via $\mathbb{E}[S_3^2] = 3 + 12/\pi$, $\mathbb{E}[M_3^2] = 1 + 2\sqrt{3}/\pi$ (by two integrations by parts on $g(x) = 3 f(x) F(x)^2$), and the transcendence of $\pi$ over $\mathbb{Q}$ (`Real.transcendental_rat_pi`, derived from Hermite–Lindemann–Weierstrass), together with the positive $n = 2$ identity $X_1 + X_2 \stackrel{d}{=} \sqrt{2}\max\{X_1, X_2\}$.
- Every result in Table 1 (`tab:CI3`, all 30 values of $N(\alpha, \beta)$) is rigorously verified using explicit interval arithmetic around Binet's Stirling expansion and arctanh logarithm series.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2604_10395`.

| Module | Source Section | Main Formalized Items |
|:--- |:--- |:--- |
| [Papers/arxiv_2604_10395.lean](Papers/arxiv_2604_10395/) | Umbrella export | Re-exports all five modules below |
| [GammaSlope.lean](Papers/arxiv_2604_10395/GammaSlope.lean) | Section 1 (`h`, remarks), Section 2 (`C_{α,n}`), Lemma 2.2, Proposition 2.3, Table 1 | `gammaLogSlope`, `constScale`, `strictMonoOn_gammaLogSlope`, `strictConvexOn_gammaLogSlope_exp`, `slopeRatio`, `slopeRatio_lt_one`, `tendsto_slopeRatio`, `slopeRatio_strictMonoOn`, `exists_threshold_beta_lt`, `thresholdN`, `beta_lt_of_le_one`, `beta_lt_iff_three_le_of_one_two`, `table1_CI3` |
| [ZeroAsymptotic.lean](Papers/arxiv_2604_10395/ZeroAsymptotic.lean) | Section 1 (`S_n`, `M_n`), Section 2 (Lemma 2.1, Eq. (2.1), Eq. (2.2)) | `partialSum`, `partialMax`, `tendsto_measureReal_partialSum_le_div`, `tendsto_measureReal_partialMax_le_div`, `const_eq_of_identDistrib_partialSum_mul_partialMax` |
| [UpperTailDFK.lean](Papers/arxiv_2604_10395/UpperTailDFK.lean) | Section 2 (Eqs. (2.3), (2.4), (2.5), (2.6), (2.7), `[DFK2008, Thm. 2]`, Eq. (2.8)) | `eventually_tail_X_bounds_of_tendsto`, `tendsto_prob_iSup_tail_div_single`, `eventually_prob_iSup_lower_of_tendsto`, `integrable_exp_rpow_of_density_bound'`, `prob_sum_gt_le_exp_mul'`, `not_integrable_exp_mul_of_sublinear_rpow`, `dfk_theorem_two`, `frequently_prob_sum_le_mul_iSup` |
| [MainTheorem.lean](Papers/arxiv_2604_10395/MainTheorem.lean) | Section 1 (Theorem 1.1, Eq. (1.2), generalized gamma & half-normal remarks), Section 2 ($\beta \ge 1$, $0 < \beta < 1$, Eq. (2.9)) | `no_identDistrib_of_one_le_beta`, `no_identDistrib_of_beta_lt_one`, `no_identDistrib_partialSum_mul_partialMax`, `no_identDistrib_partialSum_mul_partialMax_of_generalizedGamma`, `no_identDistrib_partialSum_mul_partialMax_of_halfNormal`, `disprove_AV_conjecture`, `nonvacuity_halfNormal_three`, `nonvacuity_generalizedGamma`, `nonvacuity_subexponential_weibull_two` |
| [HalfNormalThree.lean](Papers/arxiv_2604_10395/HalfNormalThree.lean) | Section 1 (Eq. (1.1)), Section 2 Remark ($n = 3$ alternative proof, Lemma for $\mathbb{E}[M_3^2]$, transcendence contradiction & numerical estimates) | `integral_partialSum_three_sq_halfNormal`, `hasLaw_partialMax_three_halfNormal`, `integral_partialMax_three_sq_halfNormal`, `pi_mem_adjoin_sqrt_three_cbrt_six`, `no_identDistrib_partialSum_mul_partialMax_three_halfNormal`, `halfNormal_three_moment_ratio_bounds`, `six_rpow_two_thirds_bounds`, `identDistrib_partialSum_two_sqrt_two_mul_partialMax_halfNormal` |
