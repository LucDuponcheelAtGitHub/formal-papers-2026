# Mission Efficiency Optimization in Low-Altitude Economy (`arXiv:2609.39776v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, optimization
reformulations, closed-form subproblem solutions, and primal-dual iterative algorithm in
`arXiv:2609.39776v1`.

## Formalization Notes

Source: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, and Qihui Wu, *"Mission Efficiency
Optimization in Low-Altitude Economy: Adaptive Power Allocation for Coordinating Heterogeneous
Aircraft Swarms"*, `arXiv:2609.39776v1` (`Manuscript.tex`).

### 1. Missing $e^{w_k}$ Factor in the Water-Filling Branch of Proposition 2 (Eq. (18))

- **Compiled source statement**: In Section III, Proposition 2, for fixed auxiliary variables $\mathbf{w} = [w_1, \dots, w_K]$, subproblem (P3) (Eq. (13)) maximizes $\sum_{k=1}^K R_k(w_k, p_k)$ subject to $\sum_{k=1}^K p_k \le P_{\max}$, $p_k \ge 0$, and $R_k(w_k, p_k) \le E_k$, where Eq. (12) defines
  \[
    R_k(w_k, p_k) = \frac{B_k T}{\ln 2}\left\{\ln\!\left(1 + \frac{p_k l_k^2}{e^{w_k} \sigma^2}\right) + (w_k + e^{-w_k} - 1)\right\}.
  \]
  While the upper power cap in Eq. (19) retains the factor $e^{w_k}$ in $\frac{\sigma^2 e^{w_k}}{l_k^2}$, the water-filling branch in Eq. (18) writes
  \[
    p_k^* = \min\!\left\{p_k^{\mathrm{upper}},\; \max\!\left\{0,\; \frac{B_k T}{\lambda} - \frac{\sigma^2}{l_k^2}\right\}\right\},
  \]
  omitting the factor $e^{w_k}$ from the noise-to-gain offset.

- **Counterexample under standing assumptions**: Consider $K = 2$ channels (`Fin 2`) with $B_1 = B_2 = 1$, $T = \ln 2$, $l_1 = l_2 = 1$, $\sigma^2 = 1$, $E_1 = E_2 = 5$, $P_{\max} = 2$, and fixed feasible auxiliary vector $w = (\ln 4, 0)$ (satisfying $w_k \ge 0$ and $R_k(w_k, 0) \le E_k$). Here $\sum_{k=1}^2 p_k^{\mathrm{upper}} > P_{\max}$. Because $\frac{B_k T}{\lambda} - \frac{\sigma^2}{l_k^2} = \frac{\ln 2}{\lambda} - 1$ is identical for $k = 1, 2$, the unique $\lambda > 0$ for which the displayed formula sums to $P_{\max} = 2$ yields $p^{\mathrm{paper}} = (1, 1)$, achieving total rate $\ln(5/4) + \ln 2 + (\ln 4 - 3/4) = \ln(5/2) + (\ln 4 - 3/4)$. However, the feasible allocation $p = (0, 2)$ achieves strictly larger total rate $\ln 3 + (\ln 4 - 3/4)$. This counterexample is proved under standard Lean axioms in `Papers.arxiv_2609_39776.errata_prop2_missing_exp_counterexample` (`Papers/arxiv_2609_39776/Subproblems.lean`).

- **Formalization**: Differentiating $R_k(w_k, p_k)$ with respect to $p_k$ in the Karush–Kuhn–Tucker stationarity condition gives the exact water-filling allocation
  \[
    p_k^* = \min\!\left\{p_k^{\mathrm{upper}},\; \max\!\left\{0,\; \frac{B_k T}{\lambda} - \frac{\sigma^2 e^{w_k}}{l_k^2}\right\}\right\}
  \]
  (absorbing $\ln 2$ into $\lambda > 0$), which coincides with Eq. (18) at the initial iterate $w^0 = 0$ (`subproblemP3Waterfilling_zero_aux`) and is globally optimal for all $w$ (`subproblemP3Waterfilling`, `proposition2_optimal_p3_waterfilling`).

### 2. Plateau Non-Uniqueness of the Dual Water Level $\lambda$ in Proposition 2 (Eq. (18))

- **Compiled source statement**: Proposition 2 (Eq. (18)) states that in the water-filling regime $\sum_{k=1}^K p_k^{\mathrm{upper}} > P_{\max}$, the multiplier $\lambda$ is the unique value satisfying $\sum_{k=1}^K p_k^* = P_{\max}$.

- **Counterexample under standing assumptions**: Even at $w = (0, 0)$ (where $e^{w_k} = 1$, so Eq. (18) and its amended form coincide) with strictly positive parameters $K = 2$, $B = (4, 1)$, $T = 1$, $l = (1, 1)$, $\sigma^2 = 1$, $E_1 = 4$, $E_2 = 1$ (so $p^{\mathrm{upper}} = (1, 1)$), and $P_{\max} = 1 \in (0, p_1^{\mathrm{upper}} + p_2^{\mathrm{upper}})$, every $\lambda \in [1, 2]$ produces the clamped allocation $p^*(\lambda) = (1, 0)$ with $\sum_{k=1}^2 p_k^*(\lambda) = 1 = P_{\max}$; in particular $\lambda_1 = 1$ and $\lambda_2 = 2$ are distinct positive solutions. This counterexample is proved under standard Lean axioms in `Papers.arxiv_2609_39776.errata_prop2_nonunique_lambda_counterexample` (`Papers/arxiv_2609_39776/Subproblems.lean`).

- **Formalization**: When $0 < P_{\max} < \sum_{k=1}^K p_k^{\mathrm{upper}}$, a positive water level $\lambda > 0$ satisfying $\sum_{k=1}^K p_k^*(\lambda) = P_{\max}$ always exists (`proposition2_exists_waterLevel`), the induced primal allocation $p^*$ is uniquely determined and invariant across all such $\lambda > 0$ (`proposition2_unique_p3_waterfilling`, `proposition2_primal_unique_p3`), and $\lambda > 0$ itself is unique whenever at least one subchannel satisfies $0 < p_k^* < p_k^{\mathrm{upper}}$ (`proposition2_waterLevel_unique_of_strict`). (When $P_{\max} = 0$, the unique feasible and optimal allocation is $p^* = 0$, proved in `proposition2_zero_budget`.)

## Source & Attribution

- **Title**: *Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation for Coordinating Heterogeneous Aircraft Swarms*
- **Author(s)**: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, Qihui Wu
- **Copyright**: Copyright © 2026 Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, Qihui Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39776 (`arXiv:2609.39776v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem` dependencies, and
zero unproved conjecture hypotheses.

- **Formalized scope (Sections II and III of `Manuscript.tex`)**:
  - Downlink wireless channel model over orthogonal subchannels, ergodic capacity, closed-form
    variational capacity approximation, and operational-capability entropy (OCE) constraints.
  - Discrete linear time-invariant (LTI) swarm dynamics, finite-horizon and asymptotic average
    quadratic LQR stage cost, coupled discrete algebraic Riccati equations bridged to
    `Matrix.riccatiStep`, intrinsic entropy rate, normalized Shannon entropy power bridged to
    `InformationTheory.shannonEntropyPower`, Kostina–Hassibi rate-cost lower bound, and strict
    monotonicity of the LQR cost lower bound in the mission data rate.
  - Problem formulations (P1) and (P2), Lemma 1 (asymptotic coercivity, explicit finite upper
    bound on the auxiliary variables $w_k$, and compactness of the joint feasible set), and
    Proposition 1 (exact diagonal second partial derivatives, uniform strong concavity in
    $\mathbf{p}$ and strong convexity in $\mathbf{w}$ on the compact feasible box, coordinatewise
    decoupling of (P4), and automatic OCE preservation).
  - Proposition 2 (box-constrained water-filling optimal power allocation for (P3), bridged to
    `Optimization.boxWaterfillingAlloc`, including two statement discrepancies and their compiling
    `Fin 2` counterexamples and adjusted formulations documented in `## Formalization Notes`) and Proposition 3
    (closed-form minimizer $w_k^*$ for (P4), infeasibility certificate when the OCE constraint is
    violated, and exact variational evaluation of $C_{k,ap}$).
  - Diagonal Hessian eigenvalue and operator-norm characterizations, positivity of the primal-dual
    step-length constants $\lambda_{\mathbf{w},\mathbf{p}}$, $\lambda_{\mathbf{p},\mathbf{w}}$,
    $M_{\mathbf{w},\mathbf{p}}$, $\tilde{\sigma}$, and $\alpha = \beta \in (0, 1]$, global strong
    minimax duality and unique fixed point $(w^*, p^*)$ of (P2), exact end-to-end equivalence
    between (P2) and the minimum LQR cost of (P1), Algorithm 1, Remark 1
    feasible-region initialization and all-step invariance, unconditional global linear convergence of
    both the primal suboptimality $R^* - g(\mathbf{p}^s)$ and the stopping duality gap
    (`pdsdGap`), finite-step $\delta$-termination (`exists_pdsdIter_certified_delta_optimal`), global
    linear squared-norm iterate convergence $\mathbf{p}^s \to \mathbf{p}^*$ via uniform strong
    concavity of $g$, convergence $\mathbf{w}^s \to \mathbf{w}^*$ in both OCE-saturated and
    power-limited regimes, and a concrete heterogeneous `Fin 2` swarm + LTI non-vacuity witness.
- **Empirical simulation boundary (Section IV of `Manuscript.tex`)**:
  - Numerical Monte Carlo plots in Figs. 3–6 (`Manuscript.tex:277–314`) are empirical simulation
    summaries rather than mathematical theorems and are outside formal theorem scope.

## Module Map

- `Papers/arxiv_2609_39776.lean` (`Papers.arxiv_2609_39776`): top-level umbrella re-exporting all
  paper modules.
- `Papers/arxiv_2609_39776/Model.lean` (`Papers.arxiv_2609_39776.Model`): Section II channel,
  OCE, discrete LTI, Riccati, and LQR rate-cost definitions together with problem formulations (P1)
  and (P2).
- `Papers/arxiv_2609_39776/Convexity.lean` (`Papers.arxiv_2609_39776.Convexity`): Lemma 1 and
  Proposition 1 (coercivity, finite bounds, Hessian identities, strong concavity/convexity, and
  subproblem decoupling).
- `Papers/arxiv_2609_39776/Subproblems.lean` (`Papers.arxiv_2609_39776.Subproblems`):
  Propositions 2 and 3 (closed-form optimal solutions to subproblems (P3) and (P4), variational
  capacity identity, and `Fin 2` counterexamples for `## Formalization Notes`).
- `Papers/arxiv_2609_39776/Algorithm.lean` (`Papers.arxiv_2609_39776.Algorithm`): primal-dual
  step-length constants, strong minimax duality of (P2), end-to-end equivalence with (P1),
  Algorithm 1, Remark 1 invariance, conditional stopping-criterion optimality, and `Fin 2`
  non-vacuity witness.
- `Papers/arxiv_2609_39776/Convergence.lean` (`Papers.arxiv_2609_39776.Convergence`): smoothness
  of the reduced rate, exact step-length formula $\beta = 1 / (2\tilde{\sigma})$, 1-step geometric
  contraction, global linear decay of $R^* - g(\mathbf{p}^s)$ and stopping residual `pdsdGap`,
  and unconditional finite-step $\delta$-termination.
- `Papers/arxiv_2609_39776/IterateConvergence.lean`
  (`Papers.arxiv_2609_39776.IterateConvergence`): uniform strong concavity of $g$, quadratic error
  bound and global linear squared-norm convergence $\mathbf{p}^s \to \mathbf{p}^*$, and
  convergence $G(\mathbf{p}^s) \to \mathbf{w}^*$ and $\mathbf{w}^s \to \mathbf{w}^*$.
- `## Formalization Notes`: statement discrepancies in Proposition 2, concrete `Fin 2`
  counterexamples, and adjusted formulations.
- Companion general optimization module:
  `PaperLib/Optimization/BoxProjection/Waterfilling.lean`
  (`PaperLib.Optimization.BoxProjection.Waterfilling`), formalizing box-constrained weighted
  logarithmic water-filling over finite index sets under standard Lean axioms.
