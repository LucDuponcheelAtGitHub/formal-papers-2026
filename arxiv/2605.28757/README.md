# Learning Approximate Solutions to Multiparametric Generalized Nash Equilibrium Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, surrogate Nikaido–Isoda learning formulations,
sensitivity analysis under strong variational stability, and analytical game benchmarks from
`arXiv:2605.28757` by Alberto Bemporad and Tatiana Tatarenko.

## Formalization Notes

Formalization notes for *Learning Approximate Solutions to Multiparametric Generalized Nash
Equilibrium Problems* by Alberto Bemporad and Tatiana Tatarenko (`arXiv:2605.28757`).

### 1. Penalty-Weight Scaling in the $\gamma \to \infty$ Limit of Equation (9)

- **Compiled source location (`arXiv:2605.28757`)**: Section 3.3 ("Constraint relaxation"),
  `main.tex` lines 279–288, immediately following equation (9) and
  referencing equation (8).
- **Statement note**: Equation (9) defines the smooth log-sum-exp constraint penalty
  $$\ell^{\,c}_{\beta, \gamma}(\theta_2) = \frac{\beta}{\gamma} \log \left( \sum_{k \in \mathcal{K}} \left( \sum_{j=1}^{n_g} e^{\gamma \max(g_j(\hat{x}(p_k, \theta_2), p_k), 0)} + \sum_{t=1}^{n_h} e^{\gamma |h_t(\hat{x}(p_k, \theta_2), p_k)|} \right) \right)$$
  with weighting parameter $\beta > 0$ and smoothing parameter $\gamma > 0$ ($\beta, \gamma \gg 1$),
  and remarks on line 288: *"Note that, as $\gamma \to \infty$, the term in (9) converges to the
  left-hand side expression in (8)."* Let $V(\theta_2)$ denote the left-hand side of equation (8)
  (the worst-case constraint violation across sampled parameters). Because $\ell^{\,c}_{\beta, \gamma}(\theta_2)$
  includes the factor $\beta$ in the prefactor $\beta / \gamma$, its limit as $\gamma \to +\infty$
  is $\beta \, V(\theta_2)$ rather than $V(\theta_2)$ whenever $\beta \neq 1$ and $V(\theta_2) > 0$
  (equivalently, it is the rescaled quantity $\ell^{\,c}_{\beta, \gamma}(\theta_2) / \beta$ that
  converges to $V(\theta_2)$, while $\ell^{\,c}_{\beta, \gamma}(\theta_2)$ converges to $0 = V(\theta_2)$
  when all sampled constraints are satisfied).
- **Counterexample in Lean**: `Papers.arxiv_2605_28757.not_tendsto_smoothConstraintPenalty_unweighted`
  (in `Papers/arxiv_2605_28757/Learning.lean`, together with the general disproof
  `Papers.arxiv_2605_28757.ParametricGNEP.not_tendsto_smoothConstraintPenalty_unweighted_of_pos`).
  On the concrete single-agent parametric problem `penaltyWeightExampleGame` over
  $\mathcal{P} = [-1, 1]$ with quadratic objective $J_0(x, p) = \frac{1}{2} x_0^2$, linear
  inequality constraint $x_0 - p_0 \le 0$ (which admits the exact equilibrium $x^\star = 0$ at
  $p_0 = 0$, proved in `penaltyWeightExampleGame_zero_mem_and_isGNE`), sample size $M = 1$ at
  $p_0 = 0$, penalty weight $\beta = 100 > 0$ (matching Section 6.1), and linear surrogate
  $\hat{x}(p, \theta_2) = \theta_2$ evaluated at $\theta_2 = 1$, the worst-case violation is
  $V(\theta_2) = 1$, whereas $\ell^{\,c}_{100, \gamma}(\theta_2) = 100$ for every $\gamma > 0$, so
  $\ell^{\,c}_{100, \gamma}(\theta_2)$ does not converge to $V(\theta_2) = 1$ as $\gamma \to +\infty$.
- **Amended statement in Lean**:
  - `Papers.arxiv_2605_28757.ParametricGNEP.tendsto_smoothConstraintPenalty_atTop` proves that for
    $M > 0$, $n_g + n_h > 0$, and $\beta > 0$,
    $\lim_{\gamma \to +\infty} \ell^{\,c}_{\beta, \gamma}(\theta_2) = \beta \, V(\theta_2)$.
  - `Papers.arxiv_2605_28757.ParametricGNEP.tendsto_smoothConstraintPenalty_div_atTop` proves that
    $\lim_{\gamma \to +\infty} \ell^{\,c}_{\beta, \gamma}(\theta_2) / \beta = V(\theta_2)$, and
    `Papers.arxiv_2605_28757.ParametricGNEP.tendsto_smoothConstraintPenalty_atTop_of_eq_zero`
    proves convergence to $0$ whenever $V(\theta_2) = 0$.

## Source & Attribution

- **Title**: *Learning Approximate Solutions to Multiparametric Generalized Nash Equilibrium Problems*
- **Author(s)**: A. Bemporad, T. Tatarenko
- **Copyright**: Copyright © 2026 A. Bemporad, T. Tatarenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28757 (`arXiv:2605.28757v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, optimization reformulations, sensitivity lemmas and propositions,
single-agent and decoupled reductions, and analytical benchmark derivations in `arXiv:2605.28757`
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems or unproved assumptions:

- **Formalized in full**:
  - **Section 2 (`sec:problem_formulation`)**: $N$-agent multiparametric generalized Nash
    equilibrium problems (mpGNEPs) on Euclidean decision and parameter spaces with shared inequality
    and equality constraints, unilateral best-response sets, optimal best-response value functions,
    and GNE fixed-point characterizations.
  - **Section 3 (`sec:learning_problem`)**: Nikaido–Isoda (NI) gap non-negativity and zero-gap GNE
    equivalence; best-response training samples, elastic-net regularized value-function regression,
    bilevel-free surrogate NI residuals, worst-case sample constraint violation equivalence,
    non-asymptotic bounds and sharp $\gamma \to +\infty$ convergence of the log-sum-exp smooth
    constraint penalty, linear/positive-part/smooth-max NI losses (including uniform
    $N \sqrt{\varepsilon} / 2$ error bounds and $\varepsilon \to 0^+$ convergence), and
    post-prediction Euclidean projection with unique closed-form hyper-box clipping.
  - **Section 4 & Appendix (`sec:structured`, `lem:Assum`, `prop:cont`)**: Mangasarian–Rosen joint
    convexity and open-domain continuity of optimal value functions; jointly convex GNEPs, Riesz
    pseudo-gradient mappings, variational GNEs (v-GNEs) and the implication v-GNE $\implies$ GNE;
    strong variational stability (Assumption 1), its relaxation of strong monotonicity, and v-GNE
    uniqueness; the Robinson–Slater convex inequality error bound, local equilibrium boundedness,
    and Lemma 4.1 establishing Assumption 2 (together with automatic satisfaction of Assumption 3)
    under Slater's condition and parameter-Lipschitz convex constraints; and Proposition 4.2
    establishing continuity of the parametric v-GNE mapping $p \mapsto x^\star(p)$ on $\mathcal{P}$.
  - **Section 5 (`sec:single-agent`)**: equivalence of single-agent ($N = 1$) GNEPs with standard
    multiparametric programming, constant-shift equivalence between the exact NI learning problem
    and the value-function-free objective (sharing identical global minimizers), and splitting of
    decoupled $N$-agent games with product feasible sets into $N$ independent parametric programs.
  - **Section 6 Analytical Benchmarks (`sec:examples`)**: $1$-strong monotonicity of the two-agent
    linear-quadratic game in Section 6.1; complete verification on the coupled non-monotone
    linear-quadratic game in Section 6.2 of non-monotonicity ($G_s$ Rayleigh quotients $7/2$ and
    $-3/2$), uniform strong variational stability ($\nu = 1$), Slater and Lipschitz projection
    regularity, and continuous two-regime piecewise-linear v-GNE optimality; and strict unilateral
    convexity, exact closed-form best responses $x_i^\star = \max\{\ell, \sqrt{p a_i} - a_i\}$, and
    symmetric parametric GNEs for the $N$-agent nonlinear internet switching game in Section 6.4.
- **Outside formalization scope**: numerical neural-network training runs, random problem
  ensembles, and empirical solver timing comparisons in Section 6 (Tables 1–4, random LQ/mpQP/mpQCQP
  benchmarks, numerical QCQP experiment (19), and L-BFGS-B timing on example (21)).

All paper-specific declarations reside inside `namespace Papers.arxiv_2605_28757` and are
re-exported through `Papers/arxiv_2605_28757.lean`. See `## Formalization Notes` for one minor
scaling note on the $\gamma \to \infty$ limit remark following equation (9) in Section 3.3.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`namespace Papers.arxiv_2605_28757`) |
|:--- |:--- |:--- |
| §1.1, §2 (`sec:problem_formulation`), §3 opening (`eq:NI-function`) | `Papers/arxiv_2605_28757/Defs.lean` | `AgentSpace`, `JointSpace`, `OpponentSpace`, `ParamSpace`, `ParametricGNEP`, `ParametricGNEP.IsBestResponse`, `ParametricGNEP.valueFunction`, `ParametricGNEP.IsGNE`, `ParametricGNEP.IsParametricGNE`, `ParametricGNEP.nikaidoIsodaGap`, `ParametricGNEP.isGNE_iff_feasible_and_nikaidoIsodaGap_eq_zero`, `ParametricGNEP.isMinOn_nikaidoIsodaGap_iff_isGNE` |
| §3.1–§3.3 (`sec:learning_problem`), §5 (`sec:single-agent`) | `Papers/arxiv_2605_28757/Learning.lean` | `TrainingSample`, `ParametricGNEP.niDirectObjective`, `valueLearningObjective`, `ParametricGNEP.approxNITerm`, `ParametricGNEP.maxConstraintViolation`, `ParametricGNEP.smoothConstraintPenalty`, `ParametricGNEP.tendsto_smoothConstraintPenalty_atTop`, `niLossSum`, `niLossPosPart`, `niLossSoftMax`, `boxClip_unique_minimizer`, `ParametricGNEP.isMinOn_gneLearningObjective_iff_singleAgent`, `ParametricGNEP.isGNE_decoupled_iff` |
| §4 (`sec:structured`), Appendix (`lem:Assum`, `prop:cont`) | `Papers/arxiv_2605_28757/Sensitivity.lean` | `ParametricGNEP.convexOn_valueFunction_of_jointConvex`, `ParametricGNEP.IsJointlyConvexGNEP`, `ParametricGNEP.pseudoGradient`, `ParametricGNEP.IsVGNE`, `ParametricGNEP.IsVGNE.isGNE`, `IsStronglyVariationallyStableAt`, `ParametricGNEP.IsUniformlySVSGNEP`, `slater_convex_error_bound`, `ParametricGNEP.isLocallyLipschitzFeasibleProj_of_slater`, `ParametricGNEP.isContinuousParametricProj_of_slater`, `ParametricGNEP.continuousOn_vGNE_of_assumptions`, `ParametricGNEP.exists_continuousOn_vGNE_of_assumptions` |
| §6.1 (`eq:GNE_LQ`), §6.2 (`eq:GNE_LQ_non-monotone`), §6.4 (`eq:A1-FK09`) | `Papers/arxiv_2605_28757/Examples.lean` | `stronglyMonotoneLQGNEP`, `stronglyMonotoneLQGNEP_stronglyMonotone_univ`, `nonMonotoneLQGNEP`, `nonMonotoneLQSol`, `nonMonotoneLQGNEP_not_monotone`, `nonMonotoneLQGNEP_isUniformlySVS`, `nonMonotoneLQGNEP_continuousOn_sol`, `internetSwitchingGNEP`, `internetSwitchingGNEP_isBestResponse_iff`, `internetSwitchingGNEP_isParametricGNE_symmetricSol` |
