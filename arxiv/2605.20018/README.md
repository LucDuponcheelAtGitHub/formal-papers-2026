# The Law of the Iterated Logarithm for Smooth Functions (`arXiv:2605.20018`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José G. Llorente and Artur Nicolau, *The Law of the Iterated Logarithm for smooth functions*.

## Source & Attribution

- **Title**: *The Law of the iterated logaritm for smooth functions*
- **Author(s)**: José G. Llorente, Artur Nicolau
- **Copyright**: Copyright © 2026 José G. Llorente, Artur Nicolau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20018 (`arXiv:2605.20018v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and proved remarks of `main.tex` (`arXiv:2605.20018`), together with upper-bound and sharpness results established in the paper (external literature citations recalled without proof—namely the lower-bound sharpness remarks of Theorem A (`main.tex:199`) and `(3.2)` (`main.tex:592`), the lacunary-series citation in Section 4.3 (`main.tex:697–701`), and the bounded-compression Blaschke-product characterization citing `[IN]` in Remark 5.1 (`main.tex:871–875`)—are not re-proved here). General reusable theory is factored into two shared `PaperLib` modules:

- `PaperLib.Analysis.PDE.HarmonicGradientBounds`: interior Fréchet derivative bounds of orders $1, 2, 3$ for nonnegative harmonic functions on balls in finite-dimensional real inner product spaces, the identity $\Delta(\log v) = -\|Dv\|^2 / v^2$, and the upper half-space estimate $y^3 \|D \Delta(\log v)(x, y)\| \le C(d)$.
- `PaperLib.Probability.Martingale.DyadicLil`: predictable step-boundedness, almost-sure convergence and boundedness of square-integrable martingales on the finite predictable-quadratic-variation event, and the upper Law of the Iterated Logarithm on the infinite-variation event via Freedman's inequality and Borel–Cantelli.

All paper-specific declarations live inside `namespace Papers.arxiv_2605_20018` and are re-exported by `Papers/arxiv-2605.20018.lean`.

## Paper-to-Lean Mapping

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_20018.*`) | Module |
|---|---|---|
| Global Bloch bound (p. 1, L187) | `tendsto_limsup_div_log_le_of_bloch` | `Threshold` |
| Theorem A (`mak`, upper bound, L191) | `theorem_makarov_upper` | `MainCorollaries` |
| Bloch non-harmonic example $\log(1/y)$ (L203) | `example_log_inv_y_bloch_no_self_improvement` | `Applications` |
| Classes $\mathcal{B}_\psi$, $\mathcal{B}_{\psi,\varepsilon}$, $\mathcal{K}_{\psi,\eta}$, $\Psi$, $T$ (L208–240, 293) | `InBClass`, `InBEClass`, `InKClass`, `squareFunctionPsi`, `operatorT` | `Defs` |
| Doubling `(1.5)` (L220) | `hasDoublingBound_of_integralAverageBound` | `Preliminary` |
| **Theorem 1.1** (`maintheorem`, `(1.7)`, L229) | `theorem_main_lil` | `MainTheorems` |
| **Corollary 1.1** (`corlil1`, `(1.8)`, L245) | `corollary_lil_of_eps_integral` | `MainTheorems` |
| **Corollary 1.2** (`corlil2`, `(1.9)`, L266) | `corollary_lil_bloch` | `MainTheorems` |
| Consequence `(1.10)` & sharpness (L284–287) | `corollary_lil_bloch_inv_sqrt_log`, `sharpness_bloch_log_power` | `MainCorollaries` |
| Remark 1: $\mathcal{K}_{\psi,\eta}$ & `(1.11)` (L293–298) | `theorem_main_lil_inKClass`, `corollary_lil_inKClass`, `corollary_lil_inKClass_const`, `not_literal_lil_inKClass` | `MainCorollaries` |
| Harnack log-oscillation (L308) | `harnack_log_oscillation_le` | `PositiveHarmonicCore` |
| **Corollary 1.3** (`positiveharmonic`, L312) | `corollary_positive_harmonic` | `Applications` |
| Sharpness of $A^2(v)$ (L325, 820–849) | `squareFuncPosHarmonic_le_const_mul_log`, `exists_posHarmonic_squareFunc_ge_const_mul_log` | `PositiveHarmonicCore` |
| Schwarz–Pick $D_h(f) \le 1$ (L329–331) | `hyperbolicDeriv_le_one` | `AnalyticSelfMapsCore` |
| **Corollary 1.4** (`analyticselfmappings`, L333) | `corollary_analytic_self_maps`, `corollary_analytic_self_maps_angle` | `Applications` |
| **Lemma 2.1** (`Psiprop`, a–c, L363) | `squareFunctionPsi_ge_mul_log`, `tendsto_squareFunctionPsi_atTop`, `squareFunctionPsi_ge_const_mul_sq`, `squareFunctionPsi_doubling` | `Preliminary` |
| **Lemma 2.2** (`mainlem`, `main2`, L417) | `cubeAvgT_sub_eq_lateral_sum`, `abs_cubeAvgT_sub_le` | `CubeGreen` |
| **Corollary 2.1** (`cor2.1`, `TQ`, L449) | `cubeLimitT`, `tendsto_cubeAvgT_cubeLimitT` | `CubeEstimates` |
| **Corollary 2.2** (`corver`, `main3`–`main4`, L463) | `abs_cubeAvgT_sub_le_const_mul`, `abs_cubeAvgT_sub_cubeLimitT_le` | `CubeEstimates` |
| **Lemma 2.3** (`lemhor`, `Thoriz1`–`Thoriz2`, L484) | `abs_operatorT_sub_le`, `abs_operatorT_sub_le_of_dist_le` | `CubeEstimates` |
| **Lemma 2.4** (`matlemcor`, `horivert`, L517) | `abs_cubeAvgT_sub_operatorT_le`, `abs_cubeLimitT_sub_operatorT_le` | `CubeEstimates` |
| **Corollary 2.3** (`corTQ`, `incrT`, L543) | `abs_cubeLimitT_sub_cubeLimitT_le` | `CubeEstimates` |
| Section 3 dyadic martingale & LIL `(3.2)` (`LILmar`, L560–591) | `martingale_dyadicStepProcess`, `ae_tendsto_of_bddAbove_dyadicQuadVar`, `ae_limsup_dyadicMartingale_le`, `ae_dichotomy_dyadicMartingale` | `DyadicFiltration` |
| Dyadic martingale $\{T_n\}$ (`defmart`, L599) | `dyadicMartingaleT`, `martingale_dyadicMartingaleT` | `DyadicMartingale` |
| **Lemma 4.1** (`martpropert`, `matprop1`, L608) | `abs_u_sub_integral_sub_dyadicMartingaleT_le` | `DyadicMartingale` |
| **Lemma 4.2** (`martpropert2`, `matprop2`–`matprop3`, L633) | `abs_dyadicMartingaleT_sub_le`, `dyadicQuadVarT_le` | `DyadicMartingale` |
| Global bound `(4.5)` (`globalbound`, L702) | `abs_le_abs_one_add_integral_div` | `Threshold` |
| **Theorem 4.1** (`thmthreshold`, L712) | `tendsto_threshold_self_improving` | `Threshold` |
| Remark 4.1 example $\psi(y) = (\log(1/y))^\alpha$ (L730) | `remark_threshold_log_power_witness` | `Threshold` |
| **Lemma 4.3** (`discrete`, L740) | `tendsto_discrete_threshold` | `Threshold` |
| **Remark 5.1** (`blaschke`, L870–880) | `squareFuncSelfMap_le_add_log`, `squareFuncSelfMap_id_gt_log`, `not_remark_blaschke_literal_interval_id`, `squareFuncSelfMap_ge_const_mul_log_of_dyadic_lower` | `AnalyticSelfMaps`, `Applications` |
| Non-vacuity witnesses | `exists_nonconstant_harmonic_bloch_witness`, `exists_nonharmonic_inBEClass_inKClass_witness`, `exists_posHarmonic_nonconstant_witness`, `exists_analyticSelfMap_nonconstant_witness` | `MainCorollaries`, `Applications` |

## Formalization Notes

Four minor source details in `arXiv:2605.20018` required clarification, each proved with a counterexample and sharp repair under standard Lean axioms:

1. **Remark 1 (`main.tex:298`, `arXiv:2605.20018`) — denominator in the $\mathcal{K}_{\psi,\eta}$ corollary:** After noting that `(1.7)` holds for $u \in \mathcal{K}_{\psi,\eta}$ and that `(1.11)` bounds the Laplacian integral by the denominator $\sqrt{\Psi(y) \log\log \Psi(y)}$, the manuscript cites `(1.1)` (the logarithmic Bloch denominator $\sqrt{\log(1/y) \log\log\log(1/y)}$) instead of the $\Psi$-weighted denominator $\sqrt{\Psi(y) \log\log \Psi(y)}$. For non-constant $\psi$, literal `(1.1)` fails: taking $\psi(y) = y^{-1/2}$ ($A = 2$), $\eta(y) = \frac{3}{4} y^{-1/2}$ ($A' = 3 / 2$), and $u(x, y) = y^{-1/2} \in \mathcal{K}_{\psi,\eta}$, the ratio $|u(x, y)| / \sqrt{\log(1 / y) \log\log\log(1 / y)}$ diverges to $+\infty$ as $y \to 0^+$ at every $x \in \mathbb{R}^d$ (proved in `Papers.arxiv_2605_20018.not_literal_lil_inKClass`). The repaired $\Psi$-weighted estimate holds for every gauge satisfying `(1.2)`, `(1.4)`, and `(1.11)` (`Papers.arxiv_2605_20018.corollary_lil_inKClass`), and specializes to `(1.1)` whenever $\psi \equiv B > 0$ is constant (`Papers.arxiv_2605_20018.corollary_lil_inKClass_const`).

2. **Remark 5.1 (`main.tex:871`, `arXiv:2605.20018`) — upper bound on $A^2(f)(\xi, r)$:** The manuscript writes $A^2(f)(\xi, r) \le \log((1 - r)^{-1})$ for $0 < r < 1$ and $\xi \in \partial\mathbb{D}$. For $f = \mathrm{id}$, the integrand $4 \log(1 / t) (1 - t^2)^{-2}$ yields $A^2(\mathrm{id})(\xi, r) > \log(1 / (1 - r))$ for every $r \in (0, 1)$ and $\|\xi\| = 1$ (proved in `Papers.arxiv_2605_20018.squareFuncSelfMap_id_gt_log`). The repaired Schwarz–Pick upper bound with a universal additive constant, $A^2(f)(\xi, r) \le C_0 + \log(1 / (1 - r))$, is proved in `Papers.arxiv_2605_20018.squareFuncSelfMap_le_add_log`.

3. **Remark 5.1 (`main.tex:877`, `arXiv:2605.20018`) — shell integral limits:** The displayed lower bound integrates over $[(1 - r) / 2, 1 - r]$, which approaches $0$ rather than $1$ as $r \to 1^-$. For $f = \mathrm{id}$, this integral tends to $0$ as $r \to 1^-$ (`Papers.arxiv_2605_20018.tendsto_remark_blaschke_literal_interval_id`), so no positive uniform lower bound $c_2 > 0$ exists on $(0, 1)$ (`Papers.arxiv_2605_20018.not_remark_blaschke_literal_interval_id`). Replacing the shell with the boundary-adjacent interval $[1 - s, 1 - s / 2]$ ($s \in (0, 1)$) recovers the stated converse logarithmic bound $c_3 \log(1 / (1 - r)) \le A^2(f)(\xi, r)$ for $r \in (1 / 2, 1)$ (`Papers.arxiv_2605_20018.squareFuncSelfMap_ge_const_mul_log_of_dyadic_lower`).

4. **Section 5 sharpness sketch (`main.tex:830`, `arXiv:2605.20018`) — one-sided vs. two-sided vertical oscillation:** In the sketch for the sharpness of $A^2(v)(x, y) \le B \log(1 / y)$, the intermediate inequality $\sup\{v(x, t) : y < t < C_1 y\} \ge C_2 v(x, y)$ ($C_1, C_2 > 1$) is asserted for every $x \in \mathbb{R}^d$ and $y \in (0, 1 / 2]$. Any positive continuous function on $(0, \infty)$ satisfying this one-sided inequality on $(0, 1 / 2]$ is uniformly bounded above on $(0, 1 / 2]$ by its supremum on $[1 / 2, C_1 / 2]$ (`Papers.arxiv_2605_20018.bddAbove_of_sup_mul_le`), so the one-sided form fails along vertical rays where $v(x, y) \to +\infty$ as $y \to 0^+$. The sharpness conclusion itself—existence of a positive harmonic function $v$ on $\mathbb{R}^{d+1}_+$ with $C \log(1 / y) \le A^2(v)(x, y)$ for all $x \in \mathbb{R}^d$ and $y \in (0, 1 / 2]$—holds unconditionally and is proved in `Papers.arxiv_2605_20018.exists_posHarmonic_squareFunc_ge_const_mul_log` (explicitly via $v(x, y) = y$, for which $A^2(v)(x, y) = \log(1 / y)$).
