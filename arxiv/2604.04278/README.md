# Efficient estimation of relative risk, odds ratio and their logarithms for rare events (`arXiv:2604.04278v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis Mendo, *"Efficient estimation of relative risk, odds ratio and their logarithms for rare events"* (`arXiv:2604.04278v2`, DOI: `10.1007/s44199-026-00191-w`). All definitions, algorithms, propositions, and theorems are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Both formalization notes documented below occur in intermediate steps within the proof of Theorem 4
in `Mendo4.tex`
(`arXiv:2604.04278v2`). Theorem 4 itself holds unconditionally as stated, and every compiled
definition, proposition, and theorem in the paper is formalized under standard Lean axioms.

1. **Lower-bound infimum over $\theta \in [1, \infty)$**
   (`Mendo4.tex:930-934`, `[1, \infty)` infimum in the proof of Theorem 4):
   - **Original claim**: Applying the inversion symmetry $(\theta, \alpha) \mapsto (1/\theta, -\alpha)$
     to the $(0, 1]$ infimum in the proof of Theorem 4,
     the paper states $\inf_{\theta \in [1, \infty)} \omega = (1 - \rho) / (r - \alpha)$.
   - **Counterexample**: The monotonicity proof on $(0, 1]$ uses $\alpha \ge 0$ (via
     the derivative evaluation at $\theta = 1$ in the proof of Theorem 4), which reverses sign when replacing
     $\alpha$ by $-\alpha$ for $\alpha = 1$. Whenever $r \rho < \alpha$, evaluation at $\theta = 1$
     yields $\omega = 1/r < (1 - \rho)/(r - \alpha)$
     (`Papers.arxiv_2604_04278.orMainFactor_one_lt_inv_sub`); specifically, for odds-ratio
     estimation ($\alpha = 1$) with $r = 2$, $p_1 = 1/5$, and $p_2 = 1/10$ ($\rho = 1/5$,
     $\theta = 2 > 1$), $\omega < (1 - \rho)/(r - \alpha)$ already holds on $(1, \infty)$
     (`Papers.arxiv_2604_04278.exists_orMainFactor_large_lt_inv_sub`).
   - **Formalization**: The greatest lower bound over $\theta \in [1, \infty)$ is
     $\min(1/r, (1 - \rho)/(r - \alpha))$ (`Papers.arxiv_2604_04278.isGLB_orMainFactor_Ici_one`,
     proved via `Papers.arxiv_2604_04278.orMainFactor_large_ge` and
     `Papers.arxiv_2604_04278.tendsto_orMainFactor_atTop`). Since
     $(1 - \rho)/(r + \alpha) \le \min(1/r, (1 - \rho)/(r - \alpha))$ for all $r \ge 2$,
     $\alpha \in [0, 1]$, and $\rho \in (0, 1)$
     (`Papers.arxiv_2604_04278.orMainFactor_inv_div_add_le_min`), the infimum over $(0, \infty)$
     remains $(1 - \rho)/(r + \alpha)$ and Theorem 4 holds unchanged.

2. **Quadratic root count in Descartes' rule remark**
   (`Mendo4.tex:903`):
   - **Original claim**: For $\rho > (r - \alpha)/(2r)$, the paper states that the upward-opening
     quadratic numerator of $\partial\omega/\partial\theta$ has two positive roots by Descartes'
     rule of signs.
   - **Counterexample**: With two sign changes in its coefficients, Descartes' rule of signs implies
     *two or zero* positive real roots rather than necessarily two. For $r = 2$, $\alpha = 1$, and
     $\rho = 9/10 > 1/4$, the numerator equals
     $\frac{117}{50}(\theta - \frac{15}{13})^2 + \frac{47}{325} > 0$ for all $\theta \in \mathbb{R}$
     and has no real roots (`Papers.arxiv_2604_04278.orMainFactorSmall_deriv_num_pos_witness`).
   - **Resolution**: Nonnegativity of the derivative on $(0, 1]$
     still holds unconditionally
     and is proved directly by algebraic factorization in
     `Papers.arxiv_2604_04278.deriv_orMainFactorSmall_nonneg`.

## Source & Attribution

- **Title**: *Efficient estimation of relative risk, odds ratio and their logarithms for rare events*
- **Author(s)**: Luis Mendo
- **Copyright**: Copyright © 2026 Luis Mendo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04278 (`arXiv:2604.04278v2`); DOI: https://doi.org/10.1007/s44199-026-00191-w; Journal of Statistical Theory and Applications, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results in `Mendo4.tex` (`arXiv:2604.04278v2`) under standard Lean axioms:

- **Association parameters and reparameterizations** (`Defs.lean`): relative risk $\theta = p_1/p_2$, log relative risk $\Theta = \log(p_1/p_2)$, odds ratio $\psi = p_1(1-p_2)/(p_2(1-p_1))$, log odds ratio $\Psi = \log\psi$, transformed Bernoulli parameters $p$, geometric-mean $\phi = \sqrt{p_1 p_2}$ and maximum $\rho = \max\{p_1, p_2\}$ parameter bounds (Proposition 6), estimator constants $\alpha, \mu, r = \lceil 1/A + \mu \rceil$, and variance efficiency factor $\tau \in (0, 1)$.
- **Inner probability transformations** (`InnerRR.lean`, `InnerOR.lean`): Markov-chain probability spaces for Algorithm 1 and Algorithm 2, almost-sure termination, marginal Bernoulli distributions, conditional and unconditional sample-count expectations, and conditional difference variance $\mathrm{Var}[T_1 - T_2 \mid Y = j]$ (Propositions 1 and 2).
- **Outer sequential estimation procedure and joint distribution** (`OuterDefs.lean`, `OuterJointPMF.lean`, `OuterPairBounds.lean`): product probability space for Algorithm 3, almost-sure termination of both inverse binomial sampling (IBS) stages, product negative-binomial distribution and independence of $(V', V'')$, 4-variable and 2-variable joint PMFs of $(U_1, U_2)$ and expected pair-count series (Proposition 3), law-of-total-variance evaluation of $\mathrm{Var}[U_1 - U_2]$, strict Jensen inequality $\mathrm{E}[|U_1 - U_2|] < \sqrt{\mathrm{Var}[U_1 - U_2]}$, strict upper bound on $\mathrm{E}[U]$, strict lower bound and rare-event limit $\lim_{\phi \to 0^+} \sigma = 1$ for the sampling efficiency factor $\sigma$ (Proposition 4), and almost-sure equality $U_1 = U_2$, expected sample counts, and $\sigma = 1$ for OR and LOR (Proposition 5).
- **Unbiasedness, MSE bounds, and Cramér–Rao efficiency** (`OuterEstimator.lean`, `EfficiencyAnalysis.lean`, `EfficiencyBounds.lean`): bridges to single-population inverse-binomial odds and log-odds estimators (`PaperLib.Statistics.Sequential.InverseBinomialOdds`), unbiasedness, strict relative-MSE and MSE bounds, and $< A$ target-accuracy guarantees (Theorem 1), pair-sampling Cramér–Rao efficiency $\eta$ lower bounds in $(p_1, p_2)$ and $(\phi, \theta)$ coordinates (Theorem 2), and $\theta$-independent efficiency lower bounds and rare-event $\liminf$ asymptotics as $\phi \to 0^+$ or $\rho \to 0^+$ (Theorems 3 and 4).

All compiled definitions, propositions, and theorems hold under standard Lean axioms. Two minor intermediate-step formalization notes within the proof of Theorem 4 (`Mendo4.tex:903` and `Mendo4.tex:930-934`) are disproved and amended (`Papers.arxiv_2604_04278.isGLB_orMainFactor_Ici_one`, `Papers.arxiv_2604_04278.orMainFactorSmall_deriv_num_pos_witness`) without affecting Theorem 4 itself; see `## Formalization Notes`.

Monte Carlo simulation figures (Figures 1–9) are empirical illustrations of the proved theoretical bounds and are not part of the formal mathematical claims.

## Module Map

- `Papers/arxiv_2604_04278.lean` — Root module re-exporting all formalization files.
- `Papers/arxiv_2604_04278/Defs.lean` — Association parameters, transformed Bernoulli parameters, $(\phi, \rho, \theta)$ reparameterizations (Proposition 6), target sample-size constants, and variance efficiency factor $\tau$.
- `Papers/arxiv_2604_04278/InnerRR.lean` — Inner Bernoulli transformation for RR/LRR (Algorithm 1, Proposition 1).
- `Papers/arxiv_2604_04278/InnerOR.lean` — Inner Bernoulli transformation for OR/LOR (Algorithm 2, Proposition 2).
- `Papers/arxiv_2604_04278/EfficiencyAnalysis.lean` — Pair-sampling Cramér–Rao numerator, $(\phi, \theta)$ reparameterizations, and optimization/monotonicity of the $\theta$-independent efficiency bound factors.
- `Papers/arxiv_2604_04278/OuterDefs.lean` — Infinite product sample space, outer IBS stopping times $(V', V'')$, sequential estimator $\hat{\zeta}$, population sample counts $(U_1, U_2)$, pair count $U = \max\{U_1, U_2\}$, sampling efficiency $\sigma$, and Cramér–Rao efficiency $\eta$.
- `Papers/arxiv_2604_04278/OuterJointPMF.lean` — Joint probability mass functions of $(U_1, U_2, V', V'')$ and $(U_1, U_2)$ and infinite series for $\mathrm{E}[U]$ (Proposition 3).
- `Papers/arxiv_2604_04278/OuterPairBounds.lean` — Outer IBS termination, product negative-binomial laws, expected sample counts, total-variance and Jensen pair bounds, and $\sigma \to 1$ rare-event limit (Propositions 3, 4, and 5).
- `Papers/arxiv_2604_04278/OuterEstimator.lean` — Unbiasedness, sharp and uniform relative-MSE/MSE bounds, target-accuracy guarantees at $r = \lceil 1/A + \mu \rceil$, and Cauchy–Schwarz variance lower bounds (Theorem 1).
- `Papers/arxiv_2604_04278/EfficiencyBounds.lean` — Cramér–Rao efficiency lower bounds (Theorem 2), $\theta$-independent efficiency lower bounds and $\liminf$ rare-event limits (Theorems 3 and 4), and rare-event non-vacuity witnesses.
- `PaperLib/Statistics/Sequential/InverseBinomialOdds.lean` — Reusable inverse-binomial odds and log-odds estimators, reciprocal and harmonic negative-binomial moments, and sharp variance bounds.
