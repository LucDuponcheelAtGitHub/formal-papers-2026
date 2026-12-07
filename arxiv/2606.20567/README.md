# Monotonicity Property of Non-Archimedean Heat Equation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Monotonicity Property of Non-Archimedean Heat Equation* (`arXiv:2606.20567`, source file `monotone-4.tex`) by Alexandra V. Antoniouk and Anatoly N. Kochubei.

## Formalization Notes

### 1. Constant-Mode Normalization in the Regional Heat Kernel Expansion

- **Location**: Section 3, Equation (8) of `monotone-4.tex` (`arXiv:2606.20567`).
- **Source statement**: $H_\alpha(t, x, y) = 1 + \sum_\psi e^{-t \rho_\psi} \psi(x) \overline{\psi(y)}$.
- **Formalization note**: When Haar measure $\mu_K$ is normalized by $\mu_K(\mathcal{O}_K) = 1$, the ball $\Omega = B_K(-N)$ has measure $\mu_K(\Omega) = q^N$, so the $L^2(\Omega, \mu_K)$-normalized constant eigenfunction is $q^{-N/2} \mathbf{1}_\Omega$ and its projection kernel is $q^{-N} = (\mu_K(\Omega))^{-1}$ (which equals $1$ when $N = 0$ or when $\Omega$ is given unit measure). Both constant terms are independent of $\alpha$, so the monotonicity properties of $H_\alpha$ and $G_\alpha$ are identical under either convention.

### 2. Order Generalization and Sharpness of $N \le -1$

- **Location**: Section 4, unnumbered Theorem of `monotone-4.tex` (`arXiv:2606.20567`).
- **Formalization note**: The unnumbered Theorem in Section 4 of `monotone-4.tex` assumes $N \le -1$ and $n < \alpha_0 < \alpha_1$. The formalization proves the strict anti-monotonicity inequality $\mathrm{Re}\,G_{\alpha_1, n}(t, x, x) < \mathrm{Re}\,G_{\alpha_0, n}(t, x, x)$ under the strictly weaker order hypothesis $0 < \alpha_0 < \alpha_1$ (`dirichletHeatKernel_diag_strictAnti`), with `dirichletHeatKernel_diag_strictAnti_of_one_lt` specializing to $1 < \alpha_0 < \alpha_1$ (both implied by $n < \alpha_0$ since $n \ge 1$). In addition, [`ErrataCounterexamples.lean`](Papers/arxiv_2606_20567/ErrataCounterexamples.lean) records a concrete sharpness witness at $N = 0$ over $\mathbb{Q}_2$ showing that $G_2(1, 0, 0) < G_3(1, 0, 0)$ when $N = 0$.

## Source & Attribution

- **Title**: *Monotonicity Property of Non-Archimedean Heat Equation*
- **Author(s)**: Alexandra V. Antoniouk, Anatoly N. Kochubei
- **Copyright**: Copyright © 2026 Alexandra V. Antoniouk, Anatoly N. Kochubei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20567 (`arXiv:2606.20567v3`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, and main theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary non-Archimedean local fields $K$ and dimensions $n \ge 1$.

In the paper's main monotonicity theorem (`monotone-4.tex`, Section 4, unnumbered Theorem), the inequality $G_{\alpha_0}(t, x, x) > G_{\alpha_1}(t, x, x)$ is stated for $N \le -1$ and $n < \alpha_0 < \alpha_1$, for all $t > 0$ and $x \in \Omega = \{y \in K^n \mid \|y\|_{K^n} \le q^N\}$. The formalization proves this strict anti-monotonicity theorem for all integers $N \le -1$ and all $0 < \alpha_0 < \alpha_1$ (in particular $1 < \alpha_0 < \alpha_1$ and $n < \alpha_0 < \alpha_1$) across every dimension $n \ge 1$, together with a verified sharpness witness at the boundary value $N = 0$ where $\lambda_0^{(\alpha)}$ is strictly decreasing in $\alpha$ and $G_2(1, 0, 0) < G_3(1, 0, 0)$ over $\mathbb{Q}_2$.

## Module Map

- [`Papers/arxiv-2606.20567.lean`](Papers/arxiv_2606_20567/): top-level module re-exporting all formalization leaves.
- [`VladimirovTaibleson.lean`](Papers/arxiv_2606_20567/VladimirovTaibleson.lean): ultrametric sup-norm and balls $\Omega \subset K^n$, normalizing constants $c_{n,\alpha}$, Vladimirov--Taibleson fractional differential operators $D^{\alpha, n}$, regional operators $\Delta_\Omega^\alpha$, boundary eigenvalues $\lambda_N^{(\alpha)}$, and the 1D Dirichlet splitting identity $D^{\alpha, 1} u(x) = \Delta_\Omega^\alpha u(x) + \lambda_N^{(\alpha)} u(x)$ (Sections 1 and 3, Equations (1) and (4)).
- [`UnramifiedIso.lean`](Papers/arxiv_2606_20567/UnramifiedIso.lean): unramified extension $L/K$ of degree $n$, canonical integral and field bases, coordinate linear isometry $U : L \simeq_K K^n$ satisfying $\lvert x \rvert_L = \|U x\|_{K^n}^n$, normalized Haar measure pushforward, and equivalence of $D^{\alpha, n}$ on $K^n$ with $D_L^{\alpha/n}$ on $L$ (Section 2, Equation (3)).
- [`KozyrevWavelets.lean`](Papers/arxiv_2606_20567/KozyrevWavelets.lean): explicit construction of Kozyrev's $p$-adic wavelets $\psi_{k, b, a}$ on $\Omega = B_K(-N)$, $L^2(\Omega, \mu_K)$-orthonormality, and exact eigenvalues $\rho_{k, \alpha}$ under $\Delta_\Omega^\alpha$ (Section 3, Equation (7)).
- [`CoefficientMonotonicity.lean`](Papers/arxiv_2606_20567/CoefficientMonotonicity.lean): exact $\alpha$-derivatives and strict monotonicity/anti-monotonicity of $c_{1,\alpha}$ and $\lambda_N^{(\alpha)}$ for $N \le -1$ and $N = 0$ (Section 4).
- [`HeatKernel.lean`](Papers/arxiv_2606_20567/HeatKernel.lean): Cauchy problem exponential rescaling reduction, summability of the wavelet series $H_\alpha(t, x, y)$, and the 1D and $n$-dimensional Dirichlet heat kernels $G_\alpha(t, x, y)$ and $G_{\alpha, n}(t, x, y)$ (Section 3, Equations (5)--(6) and (8)--(9); Section 4).
- [`Monotonicity.lean`](Papers/arxiv_2606_20567/Monotonicity.lean): strict monotonicity of Kozyrev eigenvalues $\rho_{k, \alpha}$ ($N \le 0$), strict anti-monotonicity of $H_\alpha(t, x, x)$ ($N \le 0$), and strict anti-monotonicity of $G_{\alpha, n}(t, x, x)$ in $\alpha > 0$ for all $N \le -1$ and $n \ge 1$ (Section 4, unnumbered Theorem).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2606_20567/ErrataCounterexamples.lean): verified sharpness witness at $N = 0$ over $\mathbb{Q}_2$ ($n = 1$, $\alpha_0 = 2 < 3 = \alpha_1$, $t = 1$, $x = 0$).
