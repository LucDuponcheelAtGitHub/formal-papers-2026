# On the Approximation of Weierstrass Function via Superoscillations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On the approximation of Weierstrass function via superoscillations* (`arXiv:2603.05580v1`, submitted 2026-03-05) by Fabrizio Colombo, Irene Sabadini, and Daniele C. Struppa.

## Source & Attribution

- **Title**: *On the approximation of Weierstrass function via superoscillations*
- **Author(s)**: Fabrizio Colombo, Irene Sabadini, Daniele C. Struppa
- **Copyright**: Copyright © 2026 Fabrizio Colombo, Irene Sabadini, Daniele C. Struppa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05580 (`arXiv:2603.05580v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, explicit error estimates, convergence and divergence theorems, iterated-limit results, joint scaling laws, and concluding Lagrange-type superoscillation constructions in the compiled body of `arXiv:2603.05580v1`. Every declaration is placed in `namespace Papers.arxiv_2603_05580` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three minor hypothesis-domain clarifications in `arXiv:2603.05580v1` (the restriction $\gamma \ge 1$ in Lemma 2.1, and the standing Weierstrass lower bound $ab > 1 + \frac{3}{2}\pi$ in the local displays of Theorems 3.1 and 4.1) are documented in `## Formalization Notes` below with explicit compiling counterexamples and sharp repaired statements.

## Formalization Notes

All line references below refer to the compiled body of `4_MAR_26_WEIERSTRASS_SUPEROSCI.tex` (`arXiv:2603.05580v1`, submitted 2026-03-05).

1. **Exponent domain in Lemma 2.1 (`4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:173–178`, `arXiv:2603.05580v1`)**:
   - The lemma display states $|(1+y)^\gamma - 1| \le \gamma |y| e^{\gamma |y|}$ for all $\gamma > 0$ and $y > -1$, whereas Case 2 of the proof (`4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:216`) restricts to $\gamma \ge 1$ to bound $(1+t)^{\gamma - 1} \le 1$ on $[y, 0]$. For $0 < \gamma < 1$, $(1+t)^{\gamma - 1}$ diverges as $t \to -1^+$; at $\gamma = 1/4$ and $y = -15/16$, $|(1+y)^\gamma - 1| = 1/2 > 15/49 \ge \gamma |y| e^{\gamma |y|}$ (`Papers.arxiv_2603_05580.erratum_rpow_one_add_sub_one_gt`, `Papers.arxiv_2603_05580.exists_rpow_one_add_sub_one_gt`, `Papers.arxiv_2603_05580.not_forall_abs_one_add_rpow_sub_one_le`).
   - Sharp repairs in `Papers/arxiv_2603_05580/CarnotEstimate.lean`: `Papers.arxiv_2603_05580.abs_one_add_rpow_sub_one_le` proves the bound for $\gamma \ge 1$ and $y \ge -1$ (covering all $n \ge 2$ in Theorem 2.2), and `Papers.arxiv_2603_05580.abs_one_add_sqrt_sub_one_le` proves the $\gamma = 1/2$ case on $y \ge -1/2$ (covering $n = 1$ since $|x/n| \le \pi/4$ gives $(\alpha^2 - 1)\sin^2(x/n) \ge -1/2$).

2. **Standing Weierstrass lower bound in Theorem 3.1 (Eq. `(23)`, `4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:387–398`, `arXiv:2603.05580v1`)**:
   - The local theorem display lists $0 < a < 1$ and $b > 1$, while its proof (`4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:433`) invokes the paper's standing Weierstrass condition $ab > 1 + \frac{3}{2}\pi$ (from Section 1, line 143, and Definition 2.3, line 307) so that $a b^n \ge ab > 1$. Without a lower bound ensuring $a b^n \ge 1$, the fixed-$n$ series converges at $(a, b, n, M, x) = (1/4, 2, 1, 2, 1)$ (`Papers.arxiv_2603_05580.summable_superWeierstrassTerm_counterexample`).
   - Sharp repairs in `Papers/arxiv_2603_05580/FixedNLimits.lean`: `Papers.arxiv_2603_05580.not_tendsto_superWeierstrassApprox_of_one_lt_pow` ($1 < a b^n$), `Papers.arxiv_2603_05580.not_tendsto_superWeierstrassApprox_of_one_le_pow` ($1 \le a b^n$), and `Papers.arxiv_2603_05580.superWeierstrassApprox_fixedN_dichotomy_weierstrass` (under $0 < a < 1$, $b$ odd, and $ab > 1 + \frac{3}{2}\pi$).

3. **Standing Weierstrass lower bound and positive orders in Theorem 4.1 (Eqs. `(26)`–`(27)`, growth condition `eq:growth_condition`, `4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:497–506`, `arXiv:2603.05580v1`)**:
   - The local theorem display states $M > 0$, $0 < a < 1$, $b > 1$ odd, and $(a b^3)^N / n_N \to 0$, while its proof (`4_MAR_26_WEIERSTRASS_SUPEROSCI.tex:530–541`) uses the standing Weierstrass condition $ab > 1 + \frac{3}{2}\pi$ (giving $ab > 1$ and $a b^3 > 1$) and positive integer orders $n_N > 0$. Without $1 < ab$ (or $1 \le a b^3$), at $(a, b, M) = (1/54, 3, 1)$ and $n_N = 1$ we have $(a b^3)^N / n_N = 2^{-N} \to 0$ yet $\mathcal{W}_{N, 1}(1)$ fails to converge to $W(1)$ (`Papers.arxiv_2603_05580.not_tendstoUniformlyOn_superWeierstrassApprox_counterexample`).
   - Sharp repairs in `Papers/arxiv_2603_05580/JointConvergence.lean`: `Papers.arxiv_2603_05580.tendstoUniformlyOn_superWeierstrassApprox_joint`, `Papers.arxiv_2603_05580.tendsto_sSup_superWeierstrassApprox_joint`, and `Papers.arxiv_2603_05580.tendsto_sSup_superWeierstrassApprox_joint_weierstrass` (plus `Papers.arxiv_2603_05580.tendsto_sSup_superWeierstrassApprox_joint_weierstrass_pnat`).

## Section-to-Module Mapping

| Paper Section | Compiled Source Anchor(s) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (Introduction) | Eqs. `(1)`–`(11)` | `Papers/arxiv_2603_05580/Defs.lean`, `Papers/arxiv_2603_05580/Remarks.lean` | `superoscillatingSeq`, `superoscillatingSeq_eq_sum_exp`, `localWaveNumber`, `hasDerivAt_phase_eq_localWaveNumber`, `one_lt_localWaveNumber_iff`, `im_deriv_div_superoscillatingSeq_eq_localWaveNumber`, `weierstrassFn`, `truncatedWeierstrass`, `superWeierstrassApprox`, `re_weierstrassFn_eq` |
| Section 2 (Estimate of Truncated Weierstrass Function) | Lemma 2.1; Theorem 2.2 (Eq. `(12)`); Definitions 2.3–2.4 (Eqs. `(16)`–`(17)`); Theorem 2.5 (Eqs. `(19)`–`(21)`) | `Papers/arxiv_2603_05580/Defs.lean`, `Papers/arxiv_2603_05580/CarnotEstimate.lean` | `abs_one_add_rpow_sub_one_le`, `abs_one_add_sqrt_sub_one_le`, `norm_mul_exp_I_sub_exp_I_sq`, `norm_superoscillatingSeq_sub_exp_le`, `norm_truncatedWeierstrass_sub_superWeierstrassApprox_le`, `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass`, `tendstoUniformlyOn_superWeierstrassApprox` |
| Section 3 (Divergence of Fixed-$n$ Limit) | Theorem 3.1 (Eq. `(23)`); Theorem 3.2 (Eqs. `(24)`–`(25)`); Remark 3.3 | `Papers/arxiv_2603_05580/FixedNLimits.lean` | `tendsto_superWeierstrassApprox_zero`, `tendsto_ratio_norm_superWeierstrassTerm`, `not_tendsto_superWeierstrassApprox_weierstrass`, `superWeierstrassApprox_fixedN_dichotomy_weierstrass`, `tendsto_iteratedLimit_superWeierstrassApprox`, `tendsto_limUnder_superWeierstrassApprox`, `not_commute_iterated_limits_superWeierstrassApprox` |
| Section 4 (The Joint Convergence Theorem) | Theorem 4.1 (Eqs. `(26)`–`(27)`); Section 4.1 (Eq. `(31)`) | `Papers/arxiv_2603_05580/JointConvergence.lean` | `norm_superWeierstrassApprox_sub_weierstrassFn_le`, `tendstoUniformlyOn_superWeierstrassApprox_joint`, `tendsto_sSup_superWeierstrassApprox_joint_weierstrass`, `tendsto_stabilityRatio_supercriticalScaleSeq`, `tendstoUniformlyOn_superWeierstrassApprox_supercritical`, `subcritical_scale_o_pow`, `critical_regime_error_bound` |
| Section 5 (Concluding Remarks) | Eqs. `(32)`–`(34)` | `Papers/arxiv_2603_05580/Remarks.lean` | `lagrangeSuperoscillatingCoeff`, `lagrangeSuperoscillatingSeq`, `lagrangeSuperWeierstrassApprox`, `sum_lagrangeSuperoscillatingCoeff_eq_one`, `lagrangeSuperoscillatingSeq_zero_x`, `lagrangeSuperWeierstrassApprox_zero_x` |
