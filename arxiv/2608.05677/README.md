# Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example (`arXiv:2608.05677`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the constructive asymptotic expansion and periodic solution existence theorems for the one-dimensional steady forced viscous Burgers equation.

## Formalization Notes

All references below are to the compiled LaTeX source `Periodic-example0806.tex` (`arXiv:2608.05677`). Formalized theorems in `Papers/arxiv_2608_05677/` adopt the corrected mathematical formulations while recording compiling counterexamples for the literal preprint formulas.

### 1. Constant Mode of $u_2$ and $n = 0$ Cosine Normalization in `\eqref{0.1}` / `\eqref{3.1}`

- **Compiled location**: Section 1, line 143 (`u_2(x)` display) and lines 148–151 (`Theorem \ref{0-1}`, `\eqref{0.1}`); Section 2.2 summary table, line 562; Section 2.4, lines 574–577 (`Theorem \ref{th-3.1}`, `\eqref{3.1}`).
- **Note**: In Section 2.2 (lines 368, 426, and 433), the Fourier cosine series of $u_2$ is written as
  $$u_2(x) = \frac{a_{2,0}}{2} + \sum_{n=1}^{\infty} a_{2,n} \cos(nx)$$
  with $a_{2,0} = -\frac{\sqrt{3}}{18}$ and $a_{2,n} = -t^n\bigl(\frac{\sqrt{3}}{2} n^2 + \frac{n}{3} + \frac{\sqrt{3}}{18}\bigr)$ ($t = -2 + \sqrt{3}$), so the actual constant term ($n = 0$) is $\frac{a_{2,0}}{2} = -\frac{\sqrt{3}}{36}$. However, line 143 and the summary table at line 562 omit the factor of $\frac{1}{2}$ at $n = 0$ and give $-\frac{\sqrt{3}}{18}$ instead of $-\frac{\sqrt{3}}{36}$. Similarly, `\eqref{0.1}` and `\eqref{3.1}` write the even-$k$ cosine series starting at $n = 0$ without dividing the $n = 0$ coefficient by $2$.
- **Lean counterexamples**: [`not_literal_u2_const_eq`](Papers/arxiv_2608_05677/ApproxSolutions.lean) (shows that the literal series with constant term $-\frac{\sqrt{3}}{18}$ differs from `approxSol 2` and fails `\eqref{2.7}` at $x = 0$) and [`not_literal_eq_0_1_u2_eq`](Papers/arxiv_2608_05677/ApproxSolutions.lean) (shows that no polynomial $Q$ of degree $\le 2$ satisfies `approxSol 2 x = ∑' n, tRoot^n * Q(n) * cos(n x)` without the $1/2$ normalization at $n = 0$).
- **Amended formalization**: [`cosFourierSeries`](Papers/arxiv_2608_05677/FourierSeries.lean) defines the cosine expansion as `c₀ / 2 + ∑' n, t^(n+1) * P(n+1) * cos ((n+1) * x)` with $c_0 = P(0)$, yielding [`approxSol_two_eq`](Papers/arxiv_2608_05677/ApproxSolutions.lean), [`hasFourierForm_approxSol`](Papers/arxiv_2608_05677/ApproxSolutions.lean), and [`theorem_0_1`](Papers/arxiv_2608_05677/ApproxSolutions.lean).

### 2. Missing $1/\lambda^2$ Chain-Rule Scaling in `\eqref{6.4}`

- **Compiled location**: Section 3.2, line 1101 (`F_1(\lambda^2 y)` in the first-order reformulation `\eqref{6.4}` of `\eqref{6.3}`).
- **Note**: Integrating `\eqref{6.3}` with respect to $y$ from $0$ to $y$ gives $\int_0^y F(\lambda^2 t)\,dt = \frac{1}{\lambda^2} \int_0^{\lambda^2 y} F(s)\,ds$. Line 1101 defines $F_1(\lambda^2 y) = \int_0^{\lambda^2 y} F(t)\,dt$, omitting the $\frac{1}{\lambda^2}$ factor required by the change of variables $s = \lambda^2 t$. (In line 1237, the paper itself later writes $\frac{F_1(t)}{\lambda^2}$ in the remainder integral, matching the $\frac{1}{\lambda^2}$-normalized antiderivative.)
- **Lean counterexample**: [`not_literal_eq_6_4`](Papers/arxiv_2608_05677/MainResults.lean) (for $n = 1 \in \mathbb{N}_+$, $\lambda = 1/2$, $x_0 = -2$, $y_0 = 0$, verifies at $y = 2\pi$ ($\lambda^2 y = \pi/2$) that $\frac{d}{dy}\bigl(\int_0^{\lambda^2 y} F(t)\,dt\bigr)\big|_{y=2\pi} \ne F(\pi/2)$ and constructs a global $C^2$ trajectory $v$ satisfying the literal first-order IVP `\eqref{6.4}` on $[0, 2\pi + 1]$ with $v(0) = x_0$, $v'(0) = y_0$ that fails `\eqref{6.3}` at $y = 2\pi$).
- **Amended formalization**: [`scaledErrorForcing`](Papers/arxiv_2608_05677/ErrorAlgebra.lean) and [`scaledErrorAntideriv`](Papers/arxiv_2608_05677/ErrorAlgebra.lean) normalize $F(x) = \lambda^2 \cdot \mathrm{scaledErrorForcing}\;n\;\lambda\;x$ and define the chain-rule antiderivative `∫ t in 0..x, scaledErrorForcing n lam t`, restoring exact Cauchy equivalence in [`firstOrder_implies_secondOrder_at`](Papers/arxiv_2608_05677/ErrorAlgebra.lean) and [`secondOrder_implies_firstOrder`](Papers/arxiv_2608_05677/ErrorAlgebra.lean).

### 3. Barrier Exponential Decay Rates in `\eqref{6.12}` and `\eqref{6.13}`

- **Compiled location**: Section 3.2, line 1289 (explicit formula following `\eqref{6.12}`) and line 1301 (explicit formula following `\eqref{6.13}`).
- **Note**:
  1. The upper-barrier ODE `\eqref{6.12}` is $\frac{d}{dy} z = -\frac{1}{2} z + 1$ with $z(0) = 0$, whose solution is $2(1 - e^{-y/2})$; line 1289 instead prints $2(1 - e^{-2y})$.
  2. The lower-barrier ODE `\eqref{6.13}` is $\frac{d}{dy} z = -(2M_{n+1} + 4) z + 1$ with $z(0) = 0$, whose solution is $\frac{1}{2M_{n+1} + 4}\bigl(1 - e^{-(2M_{n+1}+4)y}\bigr)$; line 1301 instead prints $\frac{1}{2M_{n+1} + 4}\bigl(1 - e^{-\frac{y}{2M_{n+1} + 4}}\bigr)$.
- **Lean counterexamples**: [`not_literal_eq_6_12`](Papers/arxiv_2608_05677/ErrorHigherOrder.lean) and [`not_literal_eq_6_13`](Papers/arxiv_2608_05677/ErrorHigherOrder.lean) (prove that both literal barrier formulas fail their defining differential equations at $y = 0$).
- **Amended formalization**: [`deriv_orderHigherPhi_sub_one_bound`](Papers/arxiv_2608_05677/ErrorHigherOrder.lean) uses the corrected barriers $2(1 - e^{-y/2})$ and $\frac{1}{2M + 4}(1 - e^{-(2M + 4)y})$, yielding $0 \le \partial_{y_0} v_{n+1} \le 2$ as claimed.

## Source & Attribution

- **Title**: *Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example*
- **Author(s)**: Quansen Jiu, Yuhan Cao
- **Copyright**: Copyright © 2026 Quansen Jiu, Yuhan Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05677 (`arXiv:2608.05677v1`, submitted `2026-08-06`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file formalized**: `Periodic-example0806.tex` (`arXiv:2608.05677`, 1,357 compiled lines, `\end{document}` at line 1357; zero figures).
- **Canonical shared carriers**: Periodic and steady Burgers statements interoperate directly with `TauCeti.PDE.viscousBurgersResidual`, `TauCeti.PDE.viscousBurgersSpatialOp`, `PDE.IsPeriodicViscousBurgersSol`, `PDE.IsSteadyPeriodicViscousBurgersSol`, `PDE.isSteadyPeriodicViscousBurgersSol_rescale`, `ODE.nonautFlowGlobal`, and `ODE.ode_comparison_le_of_le`.
- **Formalization notes**: Three minor formula discrepancies identified in the preprint are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Architecture & Source Correspondence

| Module (`Papers.arxiv_2608_05677.*`) | Paper Sections & Targets | Summary |
|:--- |:--- |:--- |
| [`FourierSeries.lean`](Papers/arxiv_2608_05677/FourierSeries.lean) | Section 2 | Characteristic roots `tRoot = -2 + √3` and `qRoot = -2 - √3`, `C^∞` polynomial-weighted Fourier series (`cosFourierSeries`, `sinFourierSeries`), coefficient uniqueness, and Bernoulli power-sum polynomials. |
| [`FourierApprox.lean`](Papers/arxiv_2608_05677/FourierApprox.lean) | Section 2.1–2.4 | Product closure for exponentially decaying polynomial-weighted cosine/sine series and explicit tridiagonal solvers `-(2 + cos x) u = R`. |
| [`ApproxSolutions.lean`](Papers/arxiv_2608_05677/ApproxSolutions.lean) | Section 1, Section 2 | Recursive approximate solutions `approxSol k`, regularity/periodicity/parity, explicit `u₁` (`approxSol_one_eq`) and `u₂` (`approxSol_two_eq`), `lemma_2_1`, `theorem_0_1`, and `not_literal_u2_const_eq` / `not_literal_eq_0_1_u2_eq`. |
| [`ErrorAlgebra.lean`](Papers/arxiv_2608_05677/ErrorAlgebra.lean) | Section 1 & Section 3 (`\eqref{a}`, `\eqref{b}`, `\eqref{4.1}`–`\eqref{4.4}`, `\eqref{6.1}`–`\eqref{6.4}`) | Truncated sums `approxSum`, remainder forcing `errorRemainderForcing`, chain-rule antiderivative `scaledErrorAntideriv`, exact residual identity `trial_burgers_eq`, and first/second-order ODE equivalences. |
| [`ErrorFlow.lean`](Papers/arxiv_2608_05677/ErrorFlow.lean) | Section 3.1–3.2 (`\eqref{4.3}`, `\eqref{6.3}`, `\eqref{555}`) | Smooth cutoff ODE flow `errorSolFlow`, shooting derivative `errorSolFlowDeriv`, local Cauchy well-posedness (`local_error_cauchy`), variational ODE, and exponential damping estimate (`ode_damping_three_bound`). |
| [`ErrorOrderOne.lean`](Papers/arxiv_2608_05677/ErrorOrderOne.lean) | Section 3.1 | Local Cauchy uniqueness (`lemma_3_1`), integrating-factor barriers (`lemma_4_2`), variational bounds, and shooting existence/uniqueness (`th_4_1_shooting_unique`, `th_4_1`). |
| [`ErrorHigherOrder.lean`](Papers/arxiv_2608_05677/ErrorHigherOrder.lean) | Section 3.2 | General-order Cauchy uniqueness (`lemma_3_3`), uniform barriers (`lemma_6_2`), shooting uniqueness (`th_6_1_unique_shooting`, `th_6_1`), and `not_literal_eq_6_12` / `not_literal_eq_6_13`. |
| [`MainResults.lean`](Papers/arxiv_2608_05677/MainResults.lean) | Section 1, Section 3.2 (`\eqref{6.4}`) | Synthesis of `prop_1`, `prop_2`, `th_1_3`, `th_11_2`, `th_11_2_firstOrder`, canonical carrier rescaling `th_11_2_isSteadyPeriodic`, and `not_literal_eq_6_4`. |
| [`Papers/arxiv_2608_05677.lean`](Papers/arxiv_2608_05677/) | Umbrella export | Public re-export of all eight paper submodules. |

## Verification

Build and verify the formalization from the repository root via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_05677'
lake exe axioms --module 'Papers.arxiv_2608_05677'
```
