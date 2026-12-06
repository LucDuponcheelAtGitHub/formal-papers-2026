# On a class of Cauchy problems with applications in nonlinear partial differential equations (`arXiv:2601.05550v1`)

## Source & Attribution

- **Title**: *On a class of Cauchy problems with applications in nonlinear partial differential equations*
- **Author(s)**: Feida Jiang, Neil S. Trudinger, Qiao-Qiao Xu
- **Copyright**: Copyright © 2026 Feida Jiang, Neil S. Trudinger, Qiao-Qiao Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05550 (`arXiv:2601.05550v1`); DOI: https://doi.org/10.1016/j.jde.2026.114525; *Journal of Differential Equations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes every compiled theorem, lemma, corollary, and example of Jiang–Trudinger–Xu (`arXiv:2601.05550v1`, `JTX-Cauchy-2026.01.04.tex`) in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.Wkp`, `TauCeti.HasWeakFDerivOn`, `TauCeti.PDE.hessianMatrix`, `TauCeti.PDE.elemSymmMatrix`, `BoundedContinuousFunction.arzela_ascoli`, and `Matrix.IsHermitian.eigenvalues₀`), with all declarations isolated inside `namespace Papers.arxiv_2601_05550`.

Specifically, the formalization covers:

- **Section 2 (Local existence and regularity)**: Euler polygonal approximation and Arzelà–Ascoli construction, maximal-interval extension dichotomy, Theorem 1.1 (`theorem_1_1`, regimes (i)–(iii) including $W^{2,\delta}(0, R)$ via `TauCeti.Wkp`), and Lemma 2.1 (`lemma_2_2`, labeled `\label{Lemma 2.2}` in the source TeX).
- **Section 3 (Entire existence and nonexistence)**: Lemma 3.1 (`lemma_3_1`, plus generalized `lemma_3_1_xi` for arbitrary $\xi \in (0, 1)$), Theorem 1.2 (`theorem_1_2`, $\tau \ge \theta q + 1$), and Theorem 1.3 (`theorem_1_3`, $\theta q < \tau < \theta q + 1$).
- **Section 4 ($k$-Hessian type equations)**: Weyl monotonicity for $S_k$ on $\Gamma_k$, $p$-Hessian similarity and comparison (`pHessian_comparison_at_max`), radial formulas (4.4)–(4.6) and (4.14)–(4.15), $W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ and $C^1$ regularity of $|Dw|^{p-2}Dw$, cone-barrier maximum principle at the origin, Lemma 4.1 (`lemma_4_1_i`, `lemma_4_1_ii`), Lemma 4.2 (`lemma_4_2_i`, `lemma_4_2_ii`), Theorem 4.1 (`theorem_4_1`), Theorem 4.2 (`theorem_4_2`), and special cases (4.7), (4.10), (4.16).
- **Section 5 ($\Pi_k$-Hessian type equations)**: Weyl monotonicity for $\Pi_k$ on $\mathcal{P}_k$, radial formulas (5.4)–(5.5) and (5.12), Section 5.3 analogues of Lemmas 4.1 and 4.2 (`lemma_5_1_i`, `lemma_5_1_ii`, `lemma_5_2_i`, `lemma_5_2_ii`), Theorem 5.1 (`theorem_5_1`), Theorem 5.2 (`theorem_5_2`), and special cases (5.6), (5.9), (5.13).
- **Section 6 (Remarks, Corollaries, and Examples)**: Remark 6.6 (`remark_6_6_cauchy_positive`), Corollary 6.1 (`corollary_1_1_*`, labeled `\label{Co 1.1}` in the source TeX, exponential nonlinearities $f(t) = e^{ct}$ across Theorems 4.1, 4.2, 5.1, 5.2), Corollary 6.2 (`corollary_1_2_*`, labeled `\label{Co 1.2}` in the source TeX, nonnegative power nonlinearities across Theorems 4.1, 4.2, 5.1, 5.2), Examples 6.1–6.3 & 6.6 (`example_6_1`, `example_6_2`, `example_6_3`, `example_6_6`), Case-1 counterexamples and sharp repairs for Examples 6.4 & 6.5 (see `## Formalization Notes`), and unconditional non-vacuity witnesses (`nonvacuity_witnesses`).

## Modules

- `Papers/arxiv_2601_05550.lean` — Root module re-exporting all 15 leaf modules.
- `Papers/arxiv_2601_05550/Defs.lean` — Cauchy problem (1.1), Keller–Osserman conditions (1.2)/(1.3), `W^{2,\delta}` / `W^{2,\delta}_{\mathrm{loc}}` via `TauCeti.Wkp`, `pGrad`, `pHessianMatrix`, `elemSymmVec`, `piKVec`, `GardingVecCone`, `PiKVecCone`, and subsolution predicates.
- `Papers/arxiv_2601_05550/LocalRegularity.lean` — Integral-equation equivalence, ODE identity (3.1), asymptotics near $0$, regularity regimes (i)–(iii), and Lemma 2.1 (`lemma_2_2`).
- `Papers/arxiv_2601_05550/LocalExistence.lean` — Shifted Euler polygonal approximations, Arzelà–Ascoli compactness, Theorem 1.1, and Zorn maximal-interval extension dichotomy.
- `Papers/arxiv_2601_05550/KellerOssermanCriteria.lean` — Keller–Osserman divergence/boundedness equivalences, dyadic tail decay, and shift-invariance estimates.
- `Papers/arxiv_2601_05550/CauchyLemma31.lean` — Unboundedness of entire solutions and Lemma 3.1 (including general $\xi \in (0, 1)$).
- `Papers/arxiv_2601_05550/CauchyScalingKO.lean` — Power-type scaling of blow-up solutions and exact Keller–Osserman criteria for power and exponential nonlinearities.
- `Papers/arxiv_2601_05550/EntireExistence.lean` — Regularity of entire solutions, Theorem 1.2, and Theorem 1.3.
- `Papers/arxiv_2601_05550/SpectralMonotonicity.lean` — Spectral invariance, Weyl eigenvalue monotonicity, $S_k$/$\Pi_k$ monotonicity, $A(\xi)^{1/2}$ similarity, and maximum-point comparison (`pHessian_comparison_at_max`).
- `Papers/arxiv_2601_05550/RadialHessian.lean` — Radial $C^1$/$C^2$ regularity, radial $p$-Hessian eigenvalue formula (4.14), radial $S_k$/$\Pi_k$ formulas (4.15)/(5.12), admissibility, and radial scaling.
- `Papers/arxiv_2601_05550/RadialSobolev.lean` — Radial $W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ membership via `TauCeti.Wkp`, $C^1$ regularity of $|Dw|^{p-2}Dw$, and the cone-barrier maximum principle at the origin.
- `Papers/arxiv_2601_05550/ComparisonBarrier.lean` — Perturbed radial barrier construction, exact radial PDE identities, and unified comparison principles for both $k$-Hessian and $\Pi_k$-Hessian equations (including vanishing subsolution nonlinearities).
- `Papers/arxiv_2601_05550/KHessian.lean` — Section 4 parameter equivalences, forward radial solutions, Lemma 4.1, Lemma 4.2, Theorem 4.1, Theorem 4.2, and Section 4.1–4.2 special cases.
- `Papers/arxiv_2601_05550/PiKHessian.lean` — Section 5 parameter equivalences, forward radial solutions, Section 5.3 Lemmas 5.1 & 5.2, Theorem 5.1, Theorem 5.2, and Section 5.1–5.2 special cases.
- `Papers/arxiv_2601_05550/Examples.lean` — Explicit Examples 6.1–6.3 & 6.6 together with counterexamples and sharp repairs for Examples 6.4 & 6.5.
- `Papers/arxiv_2601_05550/Corollaries.lean` — Remark 6.6, Corollaries 6.1 & 6.2 (`corollary_1_1_*`, `corollary_1_2_*`) across all four main PDE theorems, and unconditional non-vacuity witnesses.

## Formalization Notes

- **Singular $W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ regularity clarification**: For the singular regime ($p > \alpha + \beta + 2$, $(p - 1)\alpha + \beta \ge 0$), `IsEntireKHessianSubsolW2` and `IsEntirePiKHessianSubsolW2` include `ContDiff ℝ 1 u` ($u \in C^1(\mathbb{R}^n)$, in addition to $C^2(\mathbb{R}^n \setminus \{0\}) \cap W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ and `DifferentiableAt ℝ (pGrad p u) x` on $\mathbb{R}^n \setminus \{0\}$). This matches the explicit regularity stated in Theorems 4.2 and 5.2 and is required for the pointwise comparison argument at the origin in Lemma 4.1(ii), although $C^1(\mathbb{R}^n)$ is omitted in the source statements of Lemma 4.1(ii), Lemma 4.2(ii), Theorem 4.1(ii), and Theorem 5.1(ii).

Two explicit examples in Section 6 of `arXiv:2601.05550v1` contain minor arithmetic/exponent discrepancies in their stated parameter thresholds (neither example is used by any downstream theorem):

1. **Example 6.4 (`JTX-Cauchy-2026.01.04.tex:1430-1436`, `arXiv:2601.05550v1`)**: The source states that $u(x) = \frac{1}{4} a |x|^4 + j$ is an entire admissible subsolution of (1.6) with $\alpha = 0$, $\beta = \frac{1}{6 C_n^k}$, $p = \frac{3}{2}$, $f \equiv 1$ for $a \ge ((k + \frac{1}{2}) C_{n-1}^{k-1} + k C_{n-1}^k)^{-3}$. Direct radial evaluation yields
   $$\Pi_k^{1/C_n^k}[D(|Du|^{-1/2}Du)](x) = (k + \tfrac{1}{2})^{k/n} k^{(n-k)/n} a^{1/2} |x|^{1/2}, \qquad |Du(x)|^\beta = a^\beta |x|^{3\beta}.$$
   Whenever $C_n^k > 1$, the stated $\beta = \frac{1}{6 C_n^k}$ gives $3\beta = \frac{1}{2 C_n^k} < \frac{1}{2}$, so the subsolution inequality fails near the origin for every $a > 0$ (and the multiplicative factor $(k + \frac{1}{2})^{k/n} k^{(n-k)/n}$ was written as an unnormalized sum). We prove the general and concrete disproofs `Papers.arxiv_2601_05550.example_6_4_counterexample` and `Papers.arxiv_2601_05550.example_6_4_counterexample_concrete`, together with the sharp repair `Papers.arxiv_2601_05550.example_6_4_repaired` for $\beta = \frac{1}{6}$ and $a \ge \big((k + \frac{1}{2})^{k/n} k^{(n-k)/n}\big)^{-3}$.

2. **Example 6.5 (`JTX-Cauchy-2026.01.04.tex:1438-1444`, `arXiv:2601.05550v1`)**: The source states that $u(x) = \frac{2}{3} a |x|^{3/2} + j$ is an entire admissible subsolution of (1.6) with $\alpha = 0$, $\beta = \frac{9}{C_n^k}$, $p = 11$, $f \equiv 1$, $1 \le k \le n - 1$, for $a \ge ((k + \frac{9}{2}) C_{n-1}^{k-1} + k C_{n-1}^k)^{-1/2}$. Direct radial evaluation gives $(v'(r))^{10} = a^{10} r^5$, radial eigenvalues $\lambda_1 = 5 a^{10} r^4$ and $\mu = a^{10} r^4$ (hence $\lambda_1 + (k - 1)\mu = (k + 4) a^{10} r^4$), and
   $$\Pi_k^{1/C_n^k}[D(|Du|^9 Du)](x) = (k + 4)^{k/n} k^{(n-k)/n} a^{10} |x|^4, \qquad |Du(x)|^\beta = a^\beta |x|^{\beta/2}.$$
   Since $1 \le k \le n - 1$ implies $C_n^k \ge 2$, the stated $\beta = \frac{9}{C_n^k}$ yields $\frac{\beta}{2} = \frac{9}{2 C_n^k} \le \frac{9}{4} < 4$, so the subsolution inequality fails near the origin for every $a > 0$. We prove the general and concrete disproofs `Papers.arxiv_2601_05550.example_6_5_counterexample` and `Papers.arxiv_2601_05550.example_6_5_counterexample_concrete`, together with the sharp repair `Papers.arxiv_2601_05550.example_6_5_repaired` for $\beta = 8$, $\delta \in (1, 2) = (1, \frac{p - \beta - 1}{p - \alpha - \beta - 2})$, and $a \ge \big((k + 4)^{k/n} k^{(n-k)/n}\big)^{-1/2}$.

Minor notational slips in the source that do not affect any theorem statement are silently normalized: $C^{l-1}$ in eq. (2.24) (`JTX-Cauchy-2026.01.04.tex:479`, proved as $C^{p-1}$ at lines 495 and 500) is formalized as $C^{p-1}$ in Lemma 2.1 (`lemma_2_2`, labeled `\label{Lemma 2.2}` in the source TeX), and the inverted exponent on $C$ in the prose right after eqs. (5.15) and (5.16) (labeled `\label{5.17}` in the source TeX; `JTX-Cauchy-2026.01.04.tex:1181,1193,1488,1490`) follows the exact displayed Cauchy problems (5.15) and (5.16) with exponent $\frac{k}{n(p - \beta - 1)}$.
