# Equilibrium Stability for a Continuous Time Scale with Discrete Uniform Gaps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Douglas R. Anderson, *"Equilibrium stability for a continuous time scale with discrete uniform gaps"* (`arXiv:2606.02635v1`).

## Formalization Notes

The following minor mathematical slips in `Equilibrium-DashGap.tex` (`arXiv:2606.02635v1`) were identified and resolved during formalization:

1. **Section 3, Figure 1 caption (line 372)**:
   - *Source text*: States $\rho = \frac{-1}{e^2}$ at the bifurcation point $\alpha = \beta = 1$, $\phi = \pi$, $\lambda = -2$.
   - *Correction*: In Eq. (3.1), $\rho > 0$ denotes the modulus of $(1 + \beta\lambda)e^{\alpha\lambda} = \rho e^{i\phi}$. At $\alpha = \beta = 1$ and $\lambda = -2$, $(1 + (-2))e^{-2} = -e^{-2} = e^{-2} e^{i\pi}$, so $\rho = e^{-2} > 0$ and $\phi = \pi$. Formalized in `Papers.arxiv_2606_02635.deltaLambertParam_bifurcation_witness` (`Papers/arxiv_2606_02635/ComplexEquilibrium.lean`).

2. **Section 4, Theorem 4.3(2)–(3) statement and proof (lines 471–480, 532, 535, 548–558)**:
   - *Source text*: Eqs. (4.3)–(4.4) (lines 473 and 478, as well as lines 532, 535, 582, and 586) print $R$ in place of $\rho$ in the third numerator term $R e^{(j-\alpha)\operatorname{Re}(\lambda)}(\beta\operatorname{Re}(\lambda) - 1)$. In addition, Theorem 4.3(3) (lines 476–480) gives Eq. (4.4) with $(1 - \rho)\operatorname{Re}(\lambda)$ in the denominator without providing the boundary formula for $\operatorname{Re}(\lambda) = 0$ (unlike Theorem 4.3(2), which explicitly states $K = \frac{\rho(\beta + \alpha)}{\rho - 1}$ when $\operatorname{Re}(\lambda) = 0$). Furthermore, line 548 of the proof asserts $\operatorname{Re}(\lambda) < 0$ when $0 < \rho < 1$, overlooking both $\operatorname{Re}(\lambda) = 0$ (where $0 < \rho < 1$ is possible, e.g., $\alpha = \beta = 1$, $\lambda = i$, $\rho = 1/\sqrt{2}$) and $\operatorname{Re}(\lambda) > 0$ (where $0 < \rho < 1$ holds on the real large-gap interval $(\widehat{\lambda}_0, \widehat{\lambda}_{-1}) \subset (1/\beta, \infty)$).
   - *Correction*: Replacing $R$ by $\rho$ in Eqs. (4.3)–(4.4) and supplying the $\operatorname{Re}(\lambda) = 0$ limit, Theorem 4.3(3) establishes Hyers–Ulam stability (an upper bound `HasNablaHUSConstant`, matching the paper's "with HUS constant at most"; sharpness `IsBestNablaHUSConstant` is proved only for real eigenvalues in Theorem 4.2) with constant
     $$K_{0 < \rho < 1} = \begin{cases} \displaystyle\max_{j \in [0, \alpha]} \frac{\rho - 1 + e^{j\operatorname{Re}(\lambda)} + \rho e^{(j-\alpha)\operatorname{Re}(\lambda)}(\beta\operatorname{Re}(\lambda) - 1)}{(1 - \rho)\operatorname{Re}(\lambda)}, & \operatorname{Re}(\lambda) \neq 0, \\[10pt] \dfrac{\alpha + \rho\beta}{1 - \rho}, & \operatorname{Re}(\lambda) = 0. \end{cases}$$
     For every $\operatorname{Re}(\lambda) \neq 0$ and $0 < \rho < 1$, both summands in $C_0 = \frac{e^{-\alpha\operatorname{Re}(\lambda)}\beta\rho}{1-\rho} + \frac{\rho(1 - e^{-\alpha\operatorname{Re}(\lambda)})}{(1-\rho)\operatorname{Re}(\lambda)}$ are strictly positive (since $(1 - e^{-\alpha r})/r = \int_0^\alpha e^{-ru}\,du > 0$ for all $r \neq 0$), so the proof's choice $x(0) = \phi(0) - \varepsilon C_0$ works uniformly for both $\operatorname{Re}(\lambda) < 0$ and $\operatorname{Re}(\lambda) > 0$, while at $\operatorname{Re}(\lambda) = 0$ the limit gives $C_0 = \frac{\rho(\alpha + \beta)}{1 - \rho}$ and $K_{0 < \rho < 1} = \frac{\alpha + \rho\beta}{1 - \rho}$ (with $|\widehat{e}_\lambda(k(\alpha+\beta)+j, 0)| = \rho^k e^{j\operatorname{Re}(\lambda)} \to 0$ as $k \to \infty$ for all $\lambda$ with $0 < \rho < 1$). Formalized in `Papers.arxiv_2606_02635.theorem_4_3_lt_one`, `Papers.arxiv_2606_02635.complexNablaHUSConstLtOne`, and `Papers.arxiv_2606_02635.complexNablaHUSConstLtOne_eq_sSup` (`Papers/arxiv_2606_02635/ComplexHyersUlam.lean`).

3. **Section 4, Theorem 4.4 proof (lines 579 and 585–587)**:
   - *Source text*: In the case $1 - \beta\lambda < 0$, line 579 writes $\rho = (1 - \beta\lambda)^{-1} e^{-\alpha\lambda}$ instead of $\rho = (\beta\lambda - 1)^{-1} e^{\alpha\lambda}$ (note that $(1 - \beta\lambda)^{-1} e^{-\alpha\lambda} < 0$ when $1 - \beta\lambda < 0$, whereas $\rho = |(1 - \beta\lambda)^{-1} e^{\alpha\lambda}| = (\beta\lambda - 1)^{-1} e^{\alpha\lambda} > 0$). In addition, lines 585–587 evaluate $K_{0 < \rho < 1}$ only for $\lambda < 0$, omitting the case $1 - \beta\lambda < 0$ and $0 < \rho < 1$ (which arises on $(\widehat{\lambda}_0, \widehat{\lambda}_{-1})$ in Theorem 4.2(3)(c)).
   - *Correction*: Using $\rho = (\beta\lambda - 1)^{-1} e^{\alpha\lambda} > 0$, the algebraic substitution into Theorem 4.3 yields $\widehat{K}_{\mathbb{R}}$ for $\rho > 1$ and $|\widehat{K}_{\mathbb{R}}| = -\widehat{K}_{\mathbb{R}}$ for $0 < \rho < 1$, matching Theorem 4.2(3)(c). Formalized in `Papers.arxiv_2606_02635.theorem_4_4_neg_one_sub` (`Papers/arxiv_2606_02635/RealHyersUlam.lean`).

## Source & Attribution

- **Title**: *Equilibrium stability for a continuous time scale with discrete uniform gaps*
- **Author(s)**: Douglas R. Anderson
- **Copyright**: Copyright © 2026 Douglas R. Anderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02635 (`arXiv:2606.02635v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, examples, remarks, and theorems in Sections 1–4 of `Equilibrium-DashGap.tex` are formalized in Lean 4. For Remarks 2.3 and 2.6, the $\alpha = 0$ discrete-limit subcases are formalized as the algebraic step-base modulus trichotomies $|1 + \beta\lambda| \lesseqgtr 1$ and $|(1 - \beta\lambda)^{-1}| \lesseqgtr 1$ (`remark_2_3_discrete_trichotomy` and `remark_2_6_discrete_trichotomy` in `RealEquilibrium.lean`), alongside the $\alpha \to 0^+$ critical-eigenvalue limits.

## Module Map

- `Papers/arxiv_2606_02635/TimeScale.lean`: Periodic dash-gap time scale $\mathbb{P}_{\alpha,\beta} = \bigcup_{k \in \mathbb{N}} [k(\alpha+\beta), k(\alpha+\beta)+\alpha]$ ($\alpha, \beta > 0$), topological properties, step index and offset coordinates, and Hilger forward ($\sigma$) and backward ($\rho$) jump operators.
- `Papers/arxiv_2606_02635/DeltaCalculus.lean`: Hilger delta derivative $x^{\Delta}$, delta exponential $e_{\lambda}(\cdot, 0)$, step-base multiplier $(1+\beta\lambda)e^{\alpha\lambda}$, and uniqueness of solutions to $x^{\Delta}(t) = \lambda x(t)$.
- `Papers/arxiv_2606_02635/NablaCalculus.lean`: Hilger nabla derivative $x^{\nabla}$ on $\mathbb{P}_{\alpha,\beta}$ (two-sided derivative on $(\tau_k, \tau_k+\alpha)$, left-hand derivative at $\tau_k+\alpha$, right-hand derivative at $0$, and backward difference $(x(\tau_k)-x(\tau_{k-1}+\alpha))/\beta$ at left dash endpoints $\tau_k$ for $k \ge 1$).
- `Papers/arxiv_2606_02635/NablaExp.lean`: Hilger nabla exponential $\widehat{e}_{\lambda}(\cdot, 0)$ for $\lambda \neq 1/\beta$, nabla step-base multiplier $(1-\beta\lambda)^{-1}e^{\alpha\lambda}$, quotient rule, and uniqueness of solutions to $x^{\nabla}(t) = \lambda x(t)$.
- `Papers/arxiv_2606_02635/Defs.lean`: Lyapunov equilibrium stability, asymptotic stability, and instability definitions for both delta and nabla dynamic equations, step-base modulus characterizations, left-dense continuity (`IsLdContinuous`), and nabla Hyers–Ulam stability (`HasNablaHUSConstant`, `IsNablaHyersUlamStable`, `IsBestNablaHUSConstant`).
- `Papers/arxiv_2606_02635/RealEquilibrium.lean`: Section 2 real eigenvalue stability classifications for delta (Theorem 2.1) and nabla (Theorem 2.5) equations across small-gap ($\beta < \alpha / W_0(e^{-1})$), critical-gap ($\beta = \alpha / W_0(e^{-1})$), and large-gap ($\beta > \alpha / W_0(e^{-1})$) regimes, Example 2.2, and small-dash ($\alpha \to 0^+$, $\alpha = 0$) limit behavior (Remarks 2.3 and 2.6).
- `Papers/arxiv_2606_02635/ComplexEquilibrium.lean`: Section 3 branch-indexed complex Lambert $W_z$ ($z \in \mathbb{Z}$) parameterizations of $\mathbb{C} \setminus \{-1/\beta\}$ and $\mathbb{C} \setminus \{1/\beta\}$ and complex equilibrium stability classifications for delta (Theorem 3.1) and nabla (Theorem 3.3) equations, plus the $\alpha = \beta = 1$, $\lambda = -2$ bifurcation witness from Figure 1.
- `Papers/arxiv_2606_02635/NablaIntegral.lean`: Hilger nabla integral $\int_0^t g(s)\,\nabla s$ on $\mathbb{P}_{\alpha,\beta}$, fundamental theorem of nabla calculus, and variation-of-parameters representation for $x^{\nabla}(t) - \lambda x(t)$.
- `Papers/arxiv_2606_02635/ComplexHyersUlam.lean`: Section 4 closed-form majorant integrals and complex nabla Hyers–Ulam stability across $\rho = 1$, $\rho > 1$, and $0 < \rho < 1$ (Theorem 4.3).
- `Papers/arxiv_2606_02635/RealHyersUlam.lean`: Section 4 real specialization of the complex Hyers–Ulam constants (Theorem 4.4) and sharp real nabla Hyers–Ulam stability across all three gap-size regimes (Theorem 4.2).
- `PaperLib/Analysis/SpecialFunctions/ComplexLambertW.lean`: Reusable, paper-independent multi-branch complex Lambert $W$ function $W_z(w)$ ($z \in \mathbb{Z}$) and its functional equation $W_z(w) e^{W_z(w)} = w$.
