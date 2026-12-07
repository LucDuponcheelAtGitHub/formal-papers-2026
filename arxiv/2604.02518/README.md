# Viscosity Solutions of the Integro-Differential Equation for the Cramér–Lundberg Model with Annuity Payments and Investments

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Platon Promyslov, *"Viscosity solutions of the integro-differential equation for the Cramér--Lundberg model with annuity payments and investments"* (`arXiv:2604.02518v2`). All definitions, intermediate lemmas, theorems, and corollaries are formalized in `namespace Papers.arxiv_2604_02518` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

## Formalization Notes

Source paper: Platon Promyslov, *"Viscosity solutions of the integro-differential equation for the Cramér--Lundberg model with annuity payments and investments"*, `arXiv:2604.02518v2` (`Pro_VSandR_L_20260406_1.tex`).

### Item 1 — Corollary 2 (`Pro_VSandR_L_20260406_1.tex`, Section 5, lines 296–302)

- **Compiled source statement**: Corollary 2 states: *"The viscosity solution of the considered boundary value problem is unique in the class of bounded functions $B([0, \infty))$."* The proof takes two viscosity solutions $\Phi_1, \Phi_2$ of the boundary value problem (Definition 2, Section 3) and applies the comparison principle (Theorem 5.1, Section 5) directly to conclude $\Phi_1 \le \Phi_2$ and $\Phi_2 \le \Phi_1$.
- **Note**: In Definition 1 (Section 3), a function $w : [0, \infty) \to \mathbb{R}$ is a viscosity subsolution / supersolution on the open half-line $(0, \infty)$ via touching conditions on its semicontinuous envelopes $w^*(x) = \limsup_{y \to x,\, y \ge 0} w(y)$ and $w_*(x) = \liminf_{y \to x,\, y \ge 0} w(y)$ at interior points $x_0 \in (0, \infty)$, while Definition 2 requires $w : [0, \infty) \to [0, 1]$ to satisfy the viscosity equation in $(0, \infty)$ together with the pointwise boundary condition $w(0) = 0$ and $\lim_{u \to \infty} w(u) = 1$. Theorem 5.1 requires an upper semicontinuous subsolution $U$ and a lower semicontinuous supersolution $V$ on $[0, \infty)$ satisfying $U(0) \le V(0)$. For a bounded function $w : [0, \infty) \to [0, 1]$ that is discontinuous at $u = 0$, $w(0) = 0$ does not imply $w^*(0) = 0$: specifically, the indicator function
  $$w(u) = \mathbf{1}_{(0, \infty)}(u) = \begin{cases} 1, & u > 0, \\ 0, & u \le 0, \end{cases}$$
  satisfies $w(0) = 0$, $\lim_{u \to \infty} w(u) = 1$, and $w^*(x_0) = w_*(x_0) = 1$ for every $x_0 > 0$. Any test function $\varphi \in C^2((0, \infty)) \cap C_b([0, \infty))$ touching $w^* \equiv 1$ from above (respectively $w_* \equiv 1$ from below) locally near $x_0 > 0$ and globally on $[x_0, \infty)$ has an interior local minimum (respectively local maximum) at $x_0$ with $\varphi(x_0) = 1$, $\varphi'(x_0) = 0$, $\varphi''(x_0) \ge 0$ (respectively $\le 0$), and $\varphi(x_0 + y) - \varphi(x_0) \ge 0$ (respectively $\le 0$) for all $y > 0$, whence $\mathcal{L}\varphi(x_0) \ge 0$ (respectively $\le 0$). Thus $\mathbf{1}_{(0, \infty)}$ is a viscosity solution of the boundary value problem in the sense of Definition 2 under all standing model assumptions (including net profit $a > \sigma^2 / 2$ and full positive jump support on $(0, \infty)$), whereas the survival probability $\Phi$ satisfies $\lim_{u \to 0^+} \Phi(u) = 0$ by Lemma 1, so $\Phi(u) < 1 = w(u)$ for sufficiently small $u > 0$.
- **Formalized counterexample**:
  - `Papers.arxiv_2604_02518.isViscosityBVPSolution_indicator_Ioi_zero` (`Papers/arxiv_2604_02518/ComparisonPrinciple.lean`) proves `IsViscosityBVPSolution p (fun x ↦ if 0 < x then 1 else 0)` for every `p : ModelParams`.
  - `Papers.arxiv_2604_02518.counterexample_corollary2_discontinuous` (`Papers/arxiv_2604_02518/ComparisonPrinciple.lean`) instantiates `p = ModelParams.expStandard` (which satisfies `SatisfiesNetProfit` and `HasFullPositiveSupport`) and exhibits $u > 0$ with `survivalProb ModelParams.expStandard u ≠ w u`.
- **Formalization**: Adding right-continuity at $0$ (`ContinuousWithinAt w (Ici 0) 0`, which the target survival probability $\Phi$ already satisfies by Lemma 1, `continuousWithinAt_survivalProb_Ici_zero`) ensures $w^*(0) = w(0) = 0 = w_*(0)$, allowing Theorem 5.1 (`comparison_principle`) to be applied to $w^*$ and $w_*$ as in Step 1 of Theorem 6.1. This yields continuity on $[0, \infty)$ and uniqueness on $[0, \infty)$ across the entire bounded class $B([0, \infty))$ (`continuousOn_of_isViscositySolution_bounded` and `unique_isViscositySolution_bounded` in `ComparisonPrinciple.lean`, and `eq_survivalProb_of_isViscositySolution_bounded` in `Existence.lean`), as well as for `[0, 1]`-valued `IsViscosityBVPSolution` functions (`continuousOn_of_isViscosityBVPSolution`, `unique_isViscosityBVPSolution`, and `eq_survivalProb_of_isViscosityBVPSolution`). Note that Theorem 6.2 (uniqueness of classical solutions in $C^2((0, \infty)) \cap C_b([0, \infty))$, `unique_isClassicalBVPSolution` and `existsUniqueOn_isClassicalBVPSolution`) is unaffected because $C_b([0, \infty))$ already includes continuity at $0$.

## Source & Attribution

- **Title**: *Viscosity solutions of the integro-differential equation for the Cramér--Lundberg model with annuity payments and investments*
- **Author(s)**: Platon Promyslov
- **Copyright**: Copyright © 2026 Platon Promyslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02518 (`arXiv:2604.02518v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

The paper studies the surplus process $X = (X_t)_{t \ge 0}$ of an insurance company paying continuous annuities at rate $c > 0$, receiving positive jump inflows $P_t = \sum_{i=1}^{N_t} \xi_i$ with intensity $\lambda > 0$ and jump distribution $F$ of finite first moment, and investing reserves in a risky geometric Brownian asset with return $a \in \mathbb{R}$ and volatility $\sigma > 0$:
$$\mathrm{d}X_t = (a X_t - c)\,\mathrm{d}t + \sigma X_t\,\mathrm{d}W_t + \mathrm{d}P_t, \qquad X_0 = u \ge 0.$$
Let $\tau = \inf\{t \ge 0 : X_t \le 0\}$ be the ruin time and $\Phi(u) = \mathbb{P}(\tau = \infty \mid X_0 = u)$ the survival probability (extended by $0$ on $(-\infty, 0]$). Because jumps are strictly positive, crossing zero occurs continuously ($X_\tau = 0$ almost surely on $\{\tau < \infty\}$), making the singular second-order integro-differential operator
$$\mathcal{L}\varphi(u) = \frac{\sigma^2 u^2}{2}\varphi''(u) + (a u - c)\varphi'(u) + \lambda \int_0^\infty [\varphi(u + y) - \varphi(u)]\,\mathrm{d}F(y)$$
degenerate at $u = 0$.

Using viscosity solutions with one-sided global touching on $[x_0, \infty)$, the formalization establishes:
1. **Boundary asymptotics** (Lemmas 1–2): $\lim_{u \to 0^+} \Phi(u) = 0$ and, under the net profit condition $a > \sigma^2 / 2$ ($\gamma := 2a/\sigma^2 > 1$), $\lim_{u \to \infty} \Phi(u) = 1$.
2. **Dynamic Programming Principle and Viscosity Existence** (Theorems 4.1–4.3, Corollary 1): $\Phi(u) = \mathbb{E}_u[\Phi(X_{\theta \wedge \tau})]$ for every finite stopping time $\theta$, and $\Phi$ is a viscosity solution of the boundary value problem.
3. **Non-Local Comparison Principle and Uniqueness** (Theorem 5.1, Corollary 2): under full positive support of $F$ on $(0, \infty)$, any bounded upper semicontinuous subsolution $U$ and bounded lower semicontinuous supersolution $V$ satisfying $U(0) \le V(0)$ and $\limsup_{u \to \infty}(U(u) - V(u)) \le 0$ obey $U \le V$ on $[0, \infty)$. Consequently, any bounded viscosity BVP solution that is right-continuous at $0$ is continuous on $[0, \infty)$ and coincides with $\Phi$ (see `## Formalization Notes` for the necessity of right-continuity at $0$ and the counterexample $\mathbf{1}_{(0, \infty)}$).
4. **Smoothness Upgrade and Classical BVP Well-Posedness** (Theorems 6.1–6.2): combining continuity of $\Phi$, uniform continuity of the shifted jump integral, solvability of local Dirichlet problems for the linearized elliptic ODE on compact intervals $[u_1, u_2] \subset (0, \infty)$, and local ODE viscosity comparison upgrades $\Phi$ to $C^2((0, \infty))$, proving that $\Phi$ is the unique classical solution in $C^2((0, \infty)) \cap C_b([0, \infty))$ of the boundary value problem.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2604.02518/Model.lean` | `ModelParams`, net profit condition `SatisfiesNetProfit` (equation (1)), `HasFullPositiveSupport`, benchmark `ModelParams.expStandard`, canonical product probability space `SampleSpace`, Brownian and compound Poisson drivers, variation-of-constants strong solution `capitalProcess`, `ruinTime`, and `survivalProb`. |
| `Papers/arxiv-2604.02518/Boundary.lean` | Boundary limits `tendsto_survivalProb_nhdsGT_zero` and `continuousWithinAt_survivalProb_Ici_zero` (Lemma 1), and `tendsto_survivalProb_atTop` under `SatisfiesNetProfit` (Lemma 2). |
| `Papers/arxiv-2604.02518/Viscosity.lean` | `IsTestFunction`, `ideOperator`, semicontinuous envelopes `uscEnv` and `lscEnv`, `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution` (Definition 1), classical consistency `isViscositySolution_of_classical` (Remark 2), `SatisfiesBoundaryConditions` (boundary conditions (2)), and `IsViscosityBVPSolution` (Definition 2). |
| `Papers/arxiv-2604.02518/Filtration.lean` | Natural filtration `riskFiltration`, adaptedness of `capitalProcess`, stopped value `stoppedCapitalAtRuin`, `capitalProcess_untopA_ruinTime_nonpos`, and almost-sure nonexplosion of arrival times. |
| `Papers/arxiv-2604.02518/MarkovShift.lean` | Pathwise Markov time-shift operator `shiftSampleSpace`, cocycle identity `capitalProcess_add_eq`, independence from `riskFiltration s`, rational non-ruin characterization, and `isFilteredPreBrownianReal_brownianDriver_riskFiltration`. |
| `Papers/arxiv-2604.02518/DynamicProgramming.lean` | Continuity `continuousOn_survivalProb_Ici` on $[0, \infty)$ (Remark 1) and the Dynamic Programming Principle `survivalProb_eq_integral_stopped` (Theorem 4.1). |
| `Papers/arxiv-2604.02518/PreJumpExit.lean` | Pre-first-jump corridor exit stopping time `preJumpExitTime`, uniform lower bound `exists_pos_lower_bound_integral_preJumpExitTime`, and `ProbabilityTheory.IsItoProcess` representations `isItoProcess_gbmFactor` and `isItoProcess_jumpFreeProcess`. |
| `Papers/arxiv-2604.02518/JumpDiffusionIto.lean` | Stopped jump-diffusion Dynkin expectation formula `integral_stopped_jumpDiffusion_eq_ideOperator` and accompanying integrability theorems. |
| `Papers/arxiv-2604.02518/Comparison.lean` | Closed-semijet viscosity inequalities `closedUpperSemijet_ide_ineq` and `closedLowerSemijet_ide_ineq` for `ideOperator`. |
| `Papers/arxiv-2604.02518/ComparisonPrinciple.lean` | Non-local Crandall–Ishii lemma `nonlocal_ishii_lemma` (matrix inequality (3)), Theorem 5.1 `comparison_principle`, continuity (`continuousOn_of_isViscositySolution_bounded`, `continuousOn_of_isViscosityBVPSolution`) and uniqueness (`unique_isViscositySolution_bounded`, `unique_isViscosityBVPSolution`) for bounded (`B([0, ∞))`) and `[0, 1]`-valued viscosity BVP solutions right-continuous at `0`, and discontinuous counterexamples `isViscosityBVPSolution_indicator_Ioi_zero` and `counterexample_corollary2_discontinuous`. |
| `Papers/arxiv-2604.02518/LinearODEBVP.lean` | Classical $C^2$ Dirichlet boundary value problem solver `exists_contDiff_uniqueOn_linearODE_dirichletBVP` for the linearized elliptic ODE (equation (4)) via nonautonomous linear propagators and Duhamel's formula. |
| `Papers/arxiv-2604.02518/Regularity.lean` | `IsClassicalBVPSolution`, uniform continuity of the shifted jump integral `uniformContinuousOn_jumpIntegral`, local ODE viscosity comparison `local_ode_viscosity_comparison`, interior $C^2((0, \infty))$ upgrade (`contDiffOn_two_of_isViscositySolution_bounded`, `contDiffOn_two_of_isViscosityBVPSolution`; Theorem 6.1), classical upgrade (`isClassicalBVPSolution_of_isViscositySolution_bounded`, `isClassicalBVPSolution_of_isViscosityBVPSolution`), and uniqueness `unique_isClassicalBVPSolution`. |
| `Papers/arxiv-2604.02518/Existence.lean` | Almost-sure zero capital at finite ruin `ae_capitalProcess_untopA_ruinTime_eq_zero`, Theorems 4.2–4.3 (`isViscositySubsolution_survivalProb`, `isViscositySupersolution_survivalProb`), Corollary 1 (`isViscosityBVPSolution_survivalProb`), Corollary 2 (`eq_survivalProb_of_isViscositySolution_bounded`, `eq_survivalProb_of_isViscosityBVPSolution`), Theorem 6.1 (`contDiffOn_two_survivalProb`), Theorem 6.2 (`isClassicalBVPSolution_survivalProb`, `eq_survivalProb_of_isClassicalBVPSolution`, `existsUniqueOn_isClassicalBVPSolution`), and concrete benchmark instantiation `isClassicalBVPSolution_survivalProb_expStandard`. |
| `Papers/arxiv-2604.02518.lean` | Top-level umbrella module re-exporting all modules of the formalization. |

## Paper-to-Lean Correspondence

| Paper Result | Lean Declaration(s) |
|:--- |:--- |
| Equation `(1)` (net profit condition) | `ModelParams.SatisfiesNetProfit`, `ModelParams.satisfiesNetProfit_iff_one_lt_gamma` |
| Ruin boundary value $X_\tau = 0$ a.s. on $\{\tau < \infty\}$ (Sec. 2) | `ae_capitalProcess_untopA_ruinTime_eq_zero` |
| Lemma 1 (boundary behavior at $0$) | `tendsto_survivalProb_nhdsGT_zero`, `continuousWithinAt_survivalProb_Ici_zero` |
| Lemma 2 (boundary behavior at $\infty$) | `tendsto_survivalProb_atTop` |
| Boundary conditions `(2)` | `SatisfiesBoundaryConditions`, `satisfiesBoundaryConditions_survivalProb` |
| Definition 1 (viscosity solution) | `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution` |
| Remark 1 (continuity & envelope coincidence) | `continuousOn_survivalProb_Ici`, `uscEnv_eq_of_upperSemicontinuousWithinAt`, `lscEnv_eq_of_lowerSemicontinuousWithinAt` |
| Remark 2 (classical consistency) | `isViscositySolution_of_classical`, `isViscositySolution_of_isClassicalBVPSolution` |
| Definition 2 (viscosity BVP solution) | `IsViscosityBVPSolution` |
| Theorem 4.1 (Dynamic Programming Principle) | `survivalProb_eq_integral_stopped` |
| Theorem 4.2 (viscosity subsolution) | `isViscositySubsolution_survivalProb` |
| Theorem 4.3 (viscosity supersolution) | `isViscositySupersolution_survivalProb`, `isViscositySolution_survivalProb` |
| Corollary 1 (viscosity BVP existence) | `isViscosityBVPSolution_survivalProb` |
| Matrix inequality `(3)` (Ishii's lemma) | `nonlocal_ishii_lemma`, `closedUpperSemijet_ide_ineq`, `closedLowerSemijet_ide_ineq` |
| Theorem 5.1 (comparison principle) | `comparison_principle` |
| Corollary 2 (uniqueness; see `## Formalization Notes`) | `continuousOn_of_isViscositySolution_bounded`, `unique_isViscositySolution_bounded`, `eq_survivalProb_of_isViscositySolution_bounded`, `unique_isViscosityBVPSolution`, `eq_survivalProb_of_isViscosityBVPSolution`, `counterexample_corollary2_discontinuous` |
| Linearized ODE `(4)` | `exists_contDiff_linearODE_dirichletBVP`, `uniformContinuousOn_jumpIntegral`, `local_ode_viscosity_comparison` |
| Theorem 6.1 (interior $C^2$ smoothness) | `contDiffOn_two_of_isViscositySolution_bounded`, `contDiffOn_two_of_isViscosityBVPSolution`, `contDiffOn_two_survivalProb` |
| Theorem 6.2 (classical BVP well-posedness) | `IsClassicalBVPSolution`, `isClassicalBVPSolution_survivalProb`, `eq_survivalProb_of_isClassicalBVPSolution`, `existsUniqueOn_isClassicalBVPSolution` |

## Verification

All declarations compile without `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_02518'
```
