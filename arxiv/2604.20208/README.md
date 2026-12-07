# Formalization of `arXiv:2604.20208v2`: *Stochastic Barrier Certificates in the Presence of Dynamic Obstacles*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stochastic Barrier Certificates in the Presence of Dynamic Obstacles*
- **Author(s)**: Rayan Mazouz, Luca Laurenti, Morteza Lahijanian
- **Copyright**: Copyright © 2026 Rayan Mazouz, Luca Laurenti, Morteza Lahijanian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20208 (`arXiv:2604.20208v2`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 the mathematical definitions, dynamic-programming safety bounds, sum-of-squares (SOS) relaxations, extensions, and Appendix benchmark models from Rayan Mazouz, Luca Laurenti, and Morteza Lahijanian, *"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"* (`arXiv:2604.20208v2`).

All declarations in `Papers/arxiv_2604_20208/` live inside `namespace Papers.arxiv_2604_20208` and build on canonical `Mathlib` measure/probability, multivariate polynomial, and Gaussian carriers, `TauCeti.IsSemialgebraic`, and the general discrete-time Markov chain finite-horizon safety and stochastic barrier library `PaperLib.Probability.MarkovChain.StochasticBarrier`.

## Module Structure

- **`PaperLib.Probability.MarkovChain.StochasticBarrier`** ([`StochasticBarrier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/StochasticBarrier.lean)):
  Paper-independent finite-horizon safety and failure probabilities `ProbabilityTheory.Kernel.finiteHorizonSafetyProb` and `ProbabilityTheory.Kernel.finiteHorizonFailureProb` over time-varying safe sets `X_safe : ℕ → Set S`, complement duality, one-step Bellman recursion, backward dynamic programming barrier bounds (`finiteHorizonSafetyProb_ge_of_timeVaryingBarrier`, `finiteHorizonSafetyProb_const_ge_of_barrier`), and base-case/sharpness witnesses on `Bool`.
- **`Papers.arxiv_2604_20208.Problem`** ([`Problem.lean`](Papers/arxiv_2604_20208/Problem.lean)):
  Discrete-time stochastic system (`StochasticSystem`, Eq. (1)), pushforward transition kernel (`StochasticSystem.transitionKernel`, Eq. (2)), deterministic dynamic obstacle families (`DynamicObstacle`, `DynamicObstacleFamily`, Eq. (3)), finite-horizon probabilistic safety (`probabilisticSafety`, `probabilisticSafetyStatic`, Definition 1 *Probabilistic Safety* in Section 2), Assumption 1 (`SatisfiesAssumption1`), and Problem 1 (`SafetyVerificationProblem`).
- **`Papers.arxiv_2604_20208.BarrierPrelim`** ([`BarrierPrelim.lean`](Papers/arxiv_2604_20208/BarrierPrelim.lean)):
  Time-invariant stochastic barrier functions (`IsTimeInvariantSBF`, Eq. (4)), finite-horizon static safety bound (`theorem_barrier`, Theorem 1, Eq. (5)), unconditional non-degenerate witness (`witness_theorem_barrier`), SOS multivariate polynomials (`IsSOSPoly`, Definition 2), polynomial S-procedure (`prop_s_procedure`, Proposition 1), and both the counterexample (`counterexample_cor_sosp1_literal`) and sharp repair (`cor_sosp1_repaired`) for Corollary 1.
- **`Papers.arxiv_2604_20208.Centralized`** ([`Centralized.lean`](Papers/arxiv_2604_20208/Centralized.lean)):
  Composed state space `ComposedState` ($Z$), joint dynamics `composedDynamics` (Eq. (6)) and Markov kernel `composedTransitionKernel`, composed sets `composedObstacleSet`, `composedSafeSet`, and `composedInitialSet` (Definition 3 *Sets of Interests in the Composed Space* in Section 4), static obstacle equivalence (`lemma_obstacleSetInZ`, Lemma 1, Eq. (7)), finite-horizon trajectory equivalence (`composed_safetyProb_eq_dynamic`, `probabilisticSafety_composed_eq_dynamic`), counterexample (`counterexample_timeInvariant_literal`) and sharp repaired time-invariant certificate (`theorem_timeInvariant_repaired`, Theorem 2, Eqs. (8)–(9)) with non-degenerate witness (`witness_theorem_timeInvariant_repaired`), stochastic dynamic obstacles (`StochasticDynamicObstacleFamily`, `theorem_timeInvariant_stochasticObstacles`, `witness_theorem_timeInvariant_stochasticObstacles`, Remark 1), and semialgebraicity of composed sets (`remark_composedSets_isSemialgebraic`, Remark 2).
- **`Papers.arxiv_2604_20208.TimeVarying`** ([`TimeVarying.lean`](Papers/arxiv_2604_20208/TimeVarying.lean)):
  Repaired time-varying SBF (`IsTimeVaryingSBF`, `theorem_timeVarying_repaired`, Theorem 3, Eqs. (10)–(11)) with forward-clock index `H - i`, counterexample to literal Theorem 3 (`counterexample_timeVarying_literal`), counterexamples to literal Theorem 4 (`counterexample_oneShotSOS_literal`, `counterexample_oneShotSOS_vectorObstacleSign`), sharp repaired one-shot SOS certificates (`theorem_oneShotSOS_repaired`, `theorem_oneShotSOS_repaired_scalarObstacle`, Theorem 4, Eq. (12)), and closed-loop state-feedback synthesis (`closedLoopSystem`, `theorem_timeVarying_closedLoopControl`, Remark 3).
- **`Papers.arxiv_2604_20208.TimeVaryingWitnesses`** ([`TimeVaryingWitnesses.lean`](Papers/arxiv_2604_20208/TimeVaryingWitnesses.lean)):
  Unconditional non-degenerate joint-hypothesis witnesses for `theorem_timeVarying_repaired` (`witness_theorem_timeVarying_repaired`), `theorem_timeVarying_closedLoopControl` (`witness_theorem_timeVarying_closedLoopControl`), `theorem_oneShotSOS_repaired` (`witness_theorem_oneShotSOS_repaired`), and `theorem_oneShotSOS_repaired_scalarObstacle` (`witness_theorem_oneShotSOS_repaired_scalarObstacle`).
- **`Papers.arxiv_2604_20208.Benchmarks`** ([`Benchmarks.lean`](Papers/arxiv_2604_20208/Benchmarks.lean)):
  Centered multivariate Gaussian noise law `gaussianNoiseMeasure` built on `ProbabilityTheory.multivariateGaussian`, all five Appendix benchmark models (`unstable1DSystem`, `unstable2DSystem`, `oscillatorDynamics`, `lotkaVolterraDynamics`, `dubinsCarDynamics`, `quadrotorDynamics`) with polynomial-map proofs and dynamic obstacles, plus an explicit quadratic SBF safety certification on `unstable1DSystem` (`unstable1D_quadratic_sbf`, `unstable1D_safety_lower_bound`, `unstable1D_safety_H5`). For the planar quadrotor benchmark, `quadrotorObstacle` intersects the 2D ball in $(p_x, v_x)$ with the safe-set bounds $|\theta| \le 3/2 \wedge |\omega| \le 5$ so that each obstacle region in $\mathbb{R}^4$ is compact (matching Section 2) while agreeing with the Appendix's 2D obstacle projection throughout `quadrotorSafeSet`.
- **`Papers.arxiv_2604_20208`** ([`../arxiv_2604_20208.lean`](Papers/arxiv_2604_20208/)):
  Root umbrella module re-exporting all six paper submodules.

## Formalization Notes

During formalization of `arXiv:2604.20208v2`, four localized statement discrepancies were found in the compiled LaTeX source (Corollary 1, Theorem 2, Theorem 3, and Theorem 4 / program Eq. (12)). For each item, we formalize under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) both a concrete counterexample satisfying all standing hypotheses of the literal statement and the sharp repaired theorem:

1. **Converse S-Procedure (Corollary 1, `CDC26/sections/3_preliminaries.tex:59-62`, `arXiv:2604.20208v2`)**:
   - *Literal statement*: If $\gamma(x) \ge 0$ on $X = \{x \in \mathbb{R}^n \mid h_l(x) \ge 0\;\forall l\}$ and $\mathcal{L}(x)$ is an $L$-dimensional vector of SOS polynomials, then $\gamma(x) - \mathcal{L}(x)^{\top} h(x)$ is SOS.
   - *Counterexample* (`Papers.arxiv_2604_20208.counterexample_cor_sosp1_literal`): For $n = L = 1$, $h_1(x) = -x^2$ (cutting out the compact nonempty singleton $X = \{0\}$), and $\gamma(x) = x \ge 0$ on $X$, no SOS multiplier $\lambda_1 \in \Sigma^2[x]$ makes $x + \lambda_1(x) x^2$ SOS because it takes strictly negative values near $0^-$.
   - *Sharp repair* (`Papers.arxiv_2604_20208.cor_sosp1_repaired`): State the sound sufficient condition matching Proposition 1: if $\mathcal{L}_l \in \Sigma^2[x]$ for each $l$ and $\gamma - \mathcal{L}^{\top} h \in \Sigma^2[x]$, then $\gamma(x) \ge 0$ for all $x \in X$.

2. **Unsafe-Region Boundary Condition in Centralized SBF (Theorem 2, `CDC26/sections/4_centralized.tex:140-165`, `arXiv:2604.20208v2`)**:
   - *Literal statement*: Enforces $B(z) \ge 1$ only on $Z_o$ rather than on the full unsafe complement $Z \setminus Z_{\mathrm{s}} = Z_o \cup \{(x, o) \in Z \mid x \notin X_{\mathrm{s}}\}$.
   - *Counterexample* (`Papers.arxiv_2604_20208.counterexample_timeInvariant_literal`): On $\mathbb{R}^1$ with $X_{\mathrm{s}} = [-1, 1]$, $X_0 = \{0\}$, $X_o^1(o) = [9, 11]$, $o_0^1 = 10$, $f(x, w) = 2$, and $B(x, o) = (x / 9)^2$, all literal hypotheses hold at $H = 1$ with $\alpha = 0$, $\beta = 4/81$ ($1 - (\alpha + \beta H) = 77/81 > 0$), yet $x_1 = 2 \notin X_{\mathrm{s}}$ gives $P_{\mathrm{s}} = 0$.
   - *Sharp repair* (`Papers.arxiv_2604_20208.theorem_timeInvariant_repaired`, `Papers.arxiv_2604_20208.theorem_timeInvariant_repaired_sub`): Require $B(z) \ge 1$ for all $z \in Z \setminus Z_{\mathrm{s}}$, matching Theorem 1 applied to $Z_{\mathrm{s}} \subseteq Z$.

3. **Time-Index Alignment in Time-Varying SBF (Theorem 3, `CDC26/sections/5_timevarying.tex:16-51`, `arXiv:2604.20208v2`)**:
   - *Literal statement*: Condition Eq. (10c) bounds $B(x, H) \le \alpha$ on $X_0$ and Eq. (10d) steps backward from $i$ to $i - 1$ (so index $i$ counts remaining steps, i.e., forward time $k = H - i$), whereas Eq. (10b) requires $B(x, i) \ge 1$ on $X_{\mathrm{u}}(i)$ instead of $X_{\mathrm{u}}(H - i)$.
   - *Counterexample* (`Papers.arxiv_2604_20208.counterexample_timeVarying_literal`): On $\mathbb{R}^1$ with $H = 1$, $X_{\mathrm{s}} = [-1, 1]$, $X_0 = \{0\}$, $f(x, w) = 1/2$, moving obstacle $o_0 = 5$, $o_{k+1} = o_k - 9/2$, radius $1/10$, and polynomials $B(x, 0) = (2x - 1)^2$, $B(x, 1) = 9x^2$, all literal conditions hold with $\alpha = \beta_1 = 0$ (bound $1$), while $x_1 = 1/2 \in X_o(1)$ gives $P_{\mathrm{s}} = 0$.
   - *Sharp repair* (`Papers.arxiv_2604_20208.IsTimeVaryingSBF`, `Papers.arxiv_2604_20208.theorem_timeVarying_repaired`): Align the unsafe and safe sets at barrier index $i \in \{0, \dots, H\}$ to forward-clock time $H - i$, i.e., $X_{\mathrm{u}}(H - i)$ in Eq. (10b) and $X_{\mathrm{s}} \setminus X_o(H - i)$ in Eq. (10d).

4. **One-Shot SOS Program (Theorem 4, Eq. (12), `CDC26/sections/5_timevarying.tex:145-171`, `arXiv:2604.20208v2`)**:
   - *Literal statement*: Constraint Eq. (12c) evaluates $h_{o, i}^j$ at step $i$ instead of $H - i$, and Eq. (12e) adds $+\mathcal{L}_{o, i}^j(x, o_i^j)^{\top} h_{o, i}^j(x, o_i^j)$ while reusing the multiplier from Eq. (12c). When an obstacle is cut out by $m_o^j \ge 2$ polynomial inequalities, a safe point $x \notin X_o^j(H - i)$ only violates *some* component $h_{o, H-i, l}^j(x) < 0$, so positive components can relax the supermartingale inequality.
   - *Counterexamples*: `Papers.arxiv_2604_20208.counterexample_oneShotSOS_literal` disproves the literal program Eq. (12) under all standing assumptions (certified bound $3/20 > 0$ while $P_{\mathrm{s}} = 0$), and `Papers.arxiv_2604_20208.counterexample_oneShotSOS_vectorObstacleSign` shows that keeping $+\mathcal{L}_o^j(x)^{\top} h_{o, H-i}^j(x)$ in Eq. (12e) remains invalid for a $2$-component vector obstacle even after correcting the index to $H - i$ and using independent SOS multipliers (bound $1 > 0 = P_{\mathrm{s}}$).
   - *Sharp repairs*: `Papers.arxiv_2604_20208.theorem_oneShotSOS_repaired` (and `theorem_oneShotSOS_repaired_sub`) uses forward-clock obstacle polynomials $h_{o, H-i}^j$ in Eq. (12c) and omits the invalid $+\mathcal{L}_o^{\top} h_o$ term in Eq. (12e) for arbitrary vector obstacle descriptions; `Papers.arxiv_2604_20208.theorem_oneShotSOS_repaired_scalarObstacle` shows that for scalar obstacle polynomials ($m_o^j = 1$, as in the Euclidean ball obstacles of Section 6 and the Appendix), including $+\mathcal{L}_{o, \mathrm{drift}, i}^j h_{o, H-i}^j$ with an independent scalar SOS multiplier in Eq. (12e) is sound.

## Notes on Empirical Sections

Section 6 (`CDC26/sections/6_results.tex`, Tables 1–2, and Figure 2) reports numerical Julia/`SumOfSquares.jl`/`JuMP` semidefinite programming timings and Monte Carlo trajectory plots rather than mathematical theorems; the underlying dynamical systems, disturbance distributions, and obstacle sets are formalized in [`Benchmarks.lean`](Papers/arxiv_2604_20208/Benchmarks.lean).
