# Accelerated Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms for Comonotone Inclusions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yan Tang** and **Jun Dong**, *Accelerated Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms for Comonotone Inclusions* (`arXiv:2609.02479`).

## Overview & Mathematical Scope

This formalization covers the mathematical definitions, lemmas, propositions, theorems, parameter schedules, time-discretization consistency bounds, algorithm specializations, and analytical application formulations of `arXiv:2609.02479` inside `namespace Papers.arxiv_2609_02479` on arbitrary complete real Hilbert spaces (without convenience finite-dimensionality or separability assumptions).

All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses.

In Section 5.2 (Numerical Experiments), the analytical problem formulations — Split Feasibility Problem reformulation via normal cones and projection gradients, $\ell_1$-regularized least squares (LASSO and image deblurring) reformulation via Fréchet gradients and convex subdifferentials, closed-form coordinatewise soft thresholding for $J_{\gamma \partial(\mu\|\cdot\|_1)}$, zero-set optimality equivalences, and discrete parameter-schedule admissibility for Experiments I and II — are formalized; empirical MATLAB simulation plots and numerical MSE/PSNR/SSIM benchmark curves are numerical illustrations outside theorem scope.

Three mathematical refinements identified during formalization (maximality in Proposition 2.5(2) and Lemma 2.1, modulus monotonicity in Lemma 2.2, and large-$t_0$ dominance in Remark 4.1) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_02479.lean`](Papers/arxiv_2609_02479/) | Public umbrella exporting all modules of the formalization. |
| [`Operators.lean`](Papers/arxiv_2609_02479/Operators.lean) | Set-valued $\rho$-monotonicity and maximal $\rho$-comonotonicity (Def. 2.1), planar non-monotone comonotone witness (Rem. 2.1), cocoercivity and $\alpha$-averagedness equivalences and Ogura–Yamada composition (Def. 2.2, Props. 2.1–2.3), Minty surjectivity and resolvent/Yosida cocoercivity (Props. 2.4–2.5), cocoercivity of $T_{\lambda,\gamma}$ (Lem. 2.1), uniform positivity of $\Omega(\gamma(t))$ (Lem. 4.1), and parameter sensitivity of $J_{\gamma A}$ and $\lambda T_{\lambda,\gamma}$ (Lem. 4.2(i)–(ii)). |
| [`Trajectories.lean`](Papers/arxiv_2609_02479/Trajectories.lean) | Hilbert-space absolute continuity, Komura's Radon–Nikodym theorem, and local absolute continuity calculus `IsLocallyACOnIci` on $[t_0, +\infty)$ (Def. 2.3). |
| [`CaratheodoryOpial.lean`](Papers/arxiv_2609_02479/CaratheodoryOpial.lean) | Global Banach-space Carathéodory Cauchy–Lipschitz existence and uniqueness (Lem. 2.2), continuous-time Opial's lemma (Lem. 2.3), and weighted decay criterion (Lem. 2.4). |
| [`WellPosedness.lean`](Papers/arxiv_2609_02479/WellPosedness.lean) | Auxiliary functions $\Gamma, \alpha, \beta, b$ (Eq. 6), standing assumptions `(H1)`–`(H3)`, strong global solutions (Def. 3.1), first-order reformulation (Thm. 3.1), global existence and uniqueness on `WithLp 2 (H × H)` (Thm. 3.2), time-derivative bound for $\lambda(t) T_{\lambda(t),\gamma(t)}(x(t))$ (Lem. 4.2(iii)), and infinite-dimensional non-monotone witness. |
| [`Lyapunov.lean`](Papers/arxiv_2609_02479/Lyapunov.lean) | Generalized velocity $v(t)$, Lyapunov functional $\mathcal{E}(t)$ (Eq. 18), conditions `(C1)`–`(C7)`, dissipation inequality, trajectory boundedness, weighted integrability (Thm. 4.1), and $\mathcal{O}(1/\lambda)$, $\mathcal{O}(1/m)$, $\mathcal{O}(\dot{m}/(m\lambda))$ rates (Thm. 4.2(1)–(2)). |
| [`Asymptotics.lean`](Papers/arxiv_2609_02479/Asymptotics.lean) | Conditions `(C8)`–`(C12)`, $\mathcal{O}(\dot{m}/m^2)$ acceleration bound, $o(1/m)$ velocity and $o(1/\lambda)$/$o(1/\gamma)$ residual decay rates (Thm. 4.2(3)), anchor-distance limits, demiclosedness of weak sequential cluster points, and weak trajectory convergence to $\mathrm{zer}(A + B)$ (Thm. 4.3). |
| [`ParameterSchedule.lean`](Papers/arxiv_2609_02479/ParameterSchedule.lean) | Power-law parameter schedule definitions and closed-form derivative and Lyapunov weight identities (Rem. 4.1). |
| [`Parameters.lean`](Papers/arxiv_2609_02479/Parameters.lean) | Large-$t_0$ joint compatibility of `(H1)`–`(H3)`, `LyapunovFuncReg`, and `(C1)`–`(C12)` for the power-law schedule, $t_0 = 1$ counterexample, and infinite-dimensional non-monotone accelerated weak-convergence witness (Rem. 4.1). |
| [`Discretization.lean`](Papers/arxiv_2609_02479/Discretization.lean) | Balance potentials $\Phi, \Psi$, global conservation law $\Phi(t) - \Psi(t) = \Phi(t_0) - \Psi(t_0)$ along strong global solutions, and uniform-grid $\mathcal{O}(h^2)$ consistency bounds (Sec. 5.1, Eqs. 24–25). |
| [`Algorithm.lean`](Papers/arxiv_2609_02479/Algorithm.lean) | Trajectory-level $\mathcal{O}(h^2)$ consistency along `IsStrongGlobalSol`, discrete DI-H-FBS iteration `dihfbsIter` (Algorithm 1), bracket identity, fixed-point stationarity on $\mathrm{zer}(A + B)$, and reductions to classical FBS, Lorenz–Pock, relaxed inertial FBS, and Cholamjiak–Cholamjiak–Suantai inertial Halpern FBS (Sec. 5.1). |
| [`Applications.lean`](Papers/arxiv_2609_02479/Applications.lean) | Split Feasibility Problem and $\ell_1$-regularized least squares (LASSO and image deblurring) monotone-inclusion formulations, soft-thresholding resolvent, optimality equivalences, and discrete parameter-schedule admissibility (Sec. 5.2). |

## Formalization Notes

The notes below record three mathematical hypotheses omitted in statements of **Yan Tang** and **Jun Dong**, *Accelerated Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms for Comonotone Inclusions* (`arXiv:2609.02479`, `main.tex`), together with formal counterexamples and the amended statements proved in `namespace Papers.arxiv_2609_02479`.

### 1. Maximal $\rho$-Comonotonicity in Proposition 2.5(2) and Lemma 2.1

- **Source location**: Proposition 2.5(2) (`prop:max_comonotone_properties`, `main.tex` lines 276–282) and Lemma 2.1 (`thm:coco_T_final`, `main.tex` lines 284–293) of `arXiv:2609.02479`.
- **Statement in source**: Both results assume that $A : \mathcal{H} \rightrightarrows \mathcal{H}$ is $\rho$-comonotone and $\gamma > \max\{0, -2\rho\}$, and conclude global properties on all of $\mathcal{H}$: single-valuedness and $(\frac{1}{2} + \frac{\rho}{\gamma})$-averagedness of $J_{\gamma A} : \mathcal{H} \to \mathcal{H}$, $(\gamma + \rho)$-cocoercivity of $A_\gamma : \mathcal{H} \to \mathcal{H}$, and global $\Lambda$-cocoercivity of $T_{\lambda, \gamma} : \mathcal{H} \to \mathcal{H}$.
- **Mathematical analysis**: By Proposition 2.4(2) of `arXiv:2609.02479`, the resolvent domain $\mathrm{dom}(J_{\gamma A}) = \mathrm{ran}(\mathrm{Id} + \gamma A)$ equals $\mathcal{H}$ if and only if $A$ is **maximally** $\rho$-comonotone (which is indeed assumed throughout the main results in Assumption `(H1)` and Lemma 4.2; cf. Tan, Hu, and Fang 2024). Without maximality, $\mathrm{dom}(J_{\gamma A})$ can be empty or a proper subset of $\mathcal{H}$ (for instance, the empty-graph operator on $\mathbb{R}$ is $\rho$-comonotone for every $\rho \in \mathbb{R}$ with $\mathrm{ran}(\mathrm{Id} + \gamma A) = \emptyset \ne \mathbb{R}$).
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2609_02479.exists_isRhoComonotone_not_surjective_resolvent` in [`Operators.lean`](Papers/arxiv_2609_02479/Operators.lean).
  - Domain-restricted repairs on $\mathrm{dom}(J_{\gamma A})$ under mere $\rho$-comonotonicity: `isCocoerciveOn_yosidaApprox_of_isRhoComonotone` and `isAveragedOn_resolvent_of_isRhoComonotone` in [`Operators.lean`](Papers/arxiv_2609_02479/Operators.lean).
  - Global repairs on $\mathcal{H}$ under maximal $\rho$-comonotonicity (`IsMaximalRhoComonotone ρ A`): `hasSingleValuedResolvent_of_isMaximalRhoComonotone`, `isMaximalRhoComonotone_iff_isCocoercive_yosidaApprox`, `isAveraged_resolvent_of_isMaximalRhoComonotone`, `isCocoercive_fbResidualOp`, and `isCocoercive_splittingOp` in [`Operators.lean`](Papers/arxiv_2609_02479/Operators.lean).

### 2. Modulus Monotonicity in the Global Carathéodory Uniqueness Criterion (Lemma 2.2)

- **Source location**: Lemma 2.2 (`cauchy-lipschitz`, `main.tex` lines 295–305) of `arXiv:2609.02479`.
- **Statement in source**: Condition (i) requires that for every $x, y \in \mathcal{H}$ and almost every $t \ge t_0$, $\|F(t, x) - F(t, y)\| \le M(t, \|x\| + \|y\|)\|x - y\|$ where $M(\cdot, l) \in L^1_{\mathrm{loc}}([t_0, +\infty))$ for every $l > 0$, and concludes existence and uniqueness of a global trajectory on $[t_0, +\infty)$.
- **Mathematical analysis**: In the classical Carathéodory Cauchy–Lipschitz criterion on bounded balls (Haraux 1991, Proposition 6.2.1), the Lipschitz modulus either satisfies the bounded-set implication $\|x\| + \|y\| \le l \implies \|F(t, x) - F(t, y)\| \le M(t, l)\|x - y\|$ or, equivalently when evaluated at $l = \|x\| + \|y\|$, is nondecreasing in $l \in (0, +\infty)$. Without monotonicity in $l$, $M(t, \|x\| + \|y\|)$ can blow up as $\|x\| + \|y\| \to 0^+$ while still satisfying $M(\cdot, l) \in L^1_{\mathrm{loc}}([t_0, +\infty))$ at every fixed $l > 0$. For example, on $\mathcal{H} = \mathbb{R}$, the autonomous bounded continuous vector field $F(t, x) = \min(1, \sqrt{|x|})$ satisfies $|F(t, x) - F(t, y)| \le (|x| + |y|)^{-1/2} |x - y|$ for all $x \ne y$ (with constant modulus $M(t, l) = l^{-1/2} \in L^1_{\mathrm{loc}}([t_0, +\infty))$ for every fixed $l > 0$) and $|F(t, x)| \le 1$, yet the initial value problem $\dot{x}(t) = F(t, x(t))$, $x(t_0) = 0$ admits both $x(t) \equiv 0$ and a strictly positive Peano branching solution. In Section 3 of `arXiv:2609.02479`, Lemma 2.2 is invoked only with a state-independent modulus $L_F(t)$, which is constant in $l$ and therefore unaffected.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2609_02479.exists_nonunique_without_monotone_lip_modulus` in [`CaratheodoryOpial.lean`](Papers/arxiv_2609_02479/CaratheodoryOpial.lean).
  - Amended theorems: `existsUnique_caratheodoryGlobalSol` (with `MonotoneOn (M t) (Set.Ioi 0)`), `existsUnique_caratheodoryGlobalSol_of_ball_lipschitz` (with the bounded-ball hypothesis `‖x‖ + ‖y‖ ≤ l`), and `existsUnique_caratheodoryGlobalSol_of_lipschitz` (state-independent Lipschitz modulus used in Theorem 3.2) in [`CaratheodoryOpial.lean`](Papers/arxiv_2609_02479/CaratheodoryOpial.lean).

### 3. Initial-Time Threshold $t_0$ in the Power-Law Parameter Schedule (Remark 4.1)

- **Source location**: Remark 4.1 (`sec:Analysis of Parameter Conditions`, `main.tex` lines 938–951) of `arXiv:2609.02479`.
- **Statement in source**: Remark 4.1 sets $\phi(t) \equiv k_\phi$, $\psi(t) \equiv k_\psi$ with $0 \le k_\psi \le k_\phi < 1$, $g_\psi := 1 - k_\psi$, $\Delta := k_\phi - k_\psi \ge 0$, $m(t) = t$, $a(t) \equiv a > 1$, $c > 0$, $\gamma(t) \equiv \gamma \in (\max\{0, -2\rho\}, 2\nu)$, $\lambda(t) = \lambda t^2$ with $\lambda > 0$, $\theta(t) = \frac{\theta}{t}$, $\delta(t) = \frac{\delta}{t^q}$ with $\delta > 0$, $q := a + 1 + \frac{c}{a} > 2$, and $c(t) = a \frac{\frac{\delta}{t^{q-1}} + \frac{\theta\Delta}{t}}{g_\psi - \frac{\theta\Delta}{t}} + c$, and states that for $t \ge t_0 \ge 1$ satisfying $g_\psi - \frac{\theta \Delta}{t_0} > 0$ and $0 < \theta < \frac{2 c g_\psi (a^2 + c)\Omega(\gamma)}{a^3}$, conditions `(C1)`–`(C12)` are simultaneously satisfied on $[t_0, +\infty)$.
- **Mathematical analysis**: The strict inequality $0 < \theta < \frac{2 c g_\psi (a^2 + c)\Omega(\gamma)}{a^3}$ ensures that the leading asymptotic coefficient of $t$ in $\mathcal{W}_T(t)$ is strictly positive as $t \to +\infty$. However, at finite times $t \ge t_0$, $\mathcal{Q}_2(t)$ contains decaying $\delta t^{1-q}$-terms (and `(H1)` requires $\theta(t) = \theta / t \le 1$, i.e., $t_0 \ge \theta$). If $t_0 = 1$ and $\delta > 0$ is chosen large while all stated inequalities of Remark 4.1 hold, $\mathcal{W}_T(1)$ can be strictly negative, violating `(C2)` ($\mathcal{W}_T(t) \ge 0$ on $[t_0, +\infty)$). Requiring $t_0 \ge T_0$ for a sufficiently large threshold $T_0 \ge 1$ guarantees that the positive leading-order asymptotic terms dominate uniformly on $[t_0, +\infty)$.
- **Formal counterexample and repair**:
  - Counterexample at $t_0 = 1$: `Papers.arxiv_2609_02479.exists_remarkParams_not_conditionC2_at_one` in [`Parameters.lean`](Papers/arxiv_2609_02479/Parameters.lean) ($\mathcal{W}_T(1) = -37/32 < 0$ for $a = 2, c_0 = 2, \delta_0 = 15, \theta_0 = 1$ under admissible parameters satisfying all stated inequalities of Remark 4.1 at $t_0 = 1$).
  - Asymptotic compatibility repair: `Papers.arxiv_2609_02479.exists_t0_remarkParams_compatible` in [`Parameters.lean`](Papers/arxiv_2609_02479/Parameters.lean), proving the existence of $T_0 \ge 1$ such that all standing assumptions `(H1)`–`(H3)`, `LyapunovFuncReg`, and `(C1)`–`(C12)` hold jointly on $[t_0, +\infty)$ for every $t_0 \ge T_0$.

## Source & Attribution

- **Title**: *Accelerated Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms for Comonotone Inclusions*
- **Author(s)**: Yan Tang, Jun Dong
- **Copyright**: Copyright © 2026 Yan Tang, Jun Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02479 (`arXiv:2609.02479v1`, submitted 2026-09-02, updated 2026-09-03); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
