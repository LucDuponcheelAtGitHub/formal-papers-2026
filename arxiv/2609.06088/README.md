# `arxiv-2609.06088` — Dynamical Systems and Nonconvex Quadratic Programs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Nguyen Nang Thieu, *Dynamical Systems and Nonconvex Quadratic Programs*, `arXiv:2609.06088v1` (submitted `2026-09-05`, updated `2026-09-09`, `Thieu_p3_260828_arxiv.tex`).

## Formalization Notes

Formalization notes for Nguyen Nang Thieu, *Dynamical Systems and Nonconvex Quadratic Programs*, `arXiv:2609.06088v1` (submitted `2026-09-05`, updated `2026-09-09`, `Thieu_p3_260828_arxiv.tex`).

### 1. Sign of $\alpha$ and Nonnegativity of $\tau_\varepsilon$ in Remark 1

- **Source location**: `Thieu_p3_260828_arxiv.tex`, Section 3, Remark 1 (lines 627–629), `arXiv:2609.06088v1` (submitted `2026-09-05`, updated `2026-09-09`).
- **Source statement**: When $Q$ is positive definite and $\rho \in (4^{-1}\lambda_{\max}(Q), +\infty)$, so that $\sigma(Q) \subset (0, 4\rho)$, the text states:
  > "Given any $\varepsilon>0$ and suppose that $x^0\neq x^*$, from (29) any [sic] the fact that $\alpha >0$ we can easily deduce that $\|x(t)-x^*\|\leq \varepsilon$ for all $t\geq \tau_\varepsilon$ with $\tau_\varepsilon:=\dfrac{\eta}{\alpha}\ln\dfrac{\varepsilon}{\|x^0-x^*\|}$. In particular, solving the initial value problem (8) just for $t\in[0,\tau_\varepsilon]$ one gets a piece of the trajectory of (8) which satisfies the condition $\|x(\tau_\varepsilon)-x^*\|\leq \varepsilon$."
- **Note**: Under the hypotheses of Remark 1 ($Q$ symmetric positive definite and $\rho > \frac{1}{4}\lambda_{\max}(Q)$), every eigenvalue $\lambda \in \sigma(Q)$ satisfies $0 < \lambda < 4\rho$, so Lemma 9 gives $\alpha = \max_{\lambda \in \sigma(Q)} \frac{\lambda}{\rho}(\frac{\lambda}{4\rho} - 1) < 0$ rather than $\alpha > 0$. Furthermore, when $\varepsilon > \|x^0 - x^*\|$, we have $\ln(\varepsilon / \|x^0 - x^*\|) > 0$ and $\alpha < 0$, which makes $\tau_\varepsilon = \frac{\eta}{\alpha}\ln\frac{\varepsilon}{\|x^0 - x^*\|} < 0$, so the interval $[0, \tau_\varepsilon]$ is empty and the trajectory bound applies for $t \ge \max(0, \tau_\varepsilon)$ (with $\tau_\varepsilon \ge 0$ when $0 < \varepsilon \le \|x^0 - x^*\|$).
- **Lean counterexample**: `Papers.arxiv_2609_06088.remark_one_sign_counterexample` in [`Remarks.lean`](Papers/arxiv_2609_06088/Remarks.lean) constructs the positive-definite quadratic program on $\mathbb{R}^2$ with $Q = I_2$, $q = 0$, $C = \mathbb{R}^2$ ($A = 0$, $b = 0$), $\eta = 1$, $\rho = 1 > \frac{1}{4}\lambda_{\max}(I_2) = \frac{1}{4}$, unique solution $x^* = (0, 0) \in C_*$, initial point $x^0 = (1, 0) \neq x^*$, and $\varepsilon = 2 > 0$, and proves $\alpha = -3/4 < 0$ and $\tau_\varepsilon = -(4/3)\ln 2 < 0$.
- **Amended Lean statement**: `Papers.arxiv_2609_06088.remark_one_repaired` in [`Remarks.lean`](Papers/arxiv_2609_06088/Remarks.lean) proves $\alpha < 0$, $\|x(t) - x^*\| \le \varepsilon$ for all $t \ge \max(0, \tau_\varepsilon)$, and $0 \le \tau_\varepsilon$ with $\|x(\tau_\varepsilon) - x^*\| \le \varepsilon$ whenever $0 < \varepsilon \le \|x^0 - x^*\|$.

## Source & Attribution

- **Title**: *Dynamical Systems and Nonconvex Quadratic Programs*
- **Author(s)**: Nguyen Nang Thieu
- **Copyright**: Copyright © 2026 Nguyen Nang Thieu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06088 (`arXiv:2609.06088v1`, submitted `2026-09-05`, updated `2026-09-09`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every compiled mathematical definition, lemma, theorem, corollary, remark, algorithm step, and example in Sections 1–4 of `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088v1`, submitted `2026-09-05`, updated `2026-09-09`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry` or additional axioms:

- **Section 2 (Preliminaries)**: quadratic objective $f(x) = \tfrac{1}{2} x^\top Q x + q^\top x$, polyhedral constraint set $C = \{x \in \mathbb{R}^n \mid A x \ge b\}$, Karush–Kuhn–Tucker point set $C_*$ (`Definition 1`), first-order KKT necessity for local minimizers, equivalence with the affine variational inequality $\mathrm{VI}(C, x \mapsto Qx + q)$, finite polyhedral connected-component decomposition with positive separation and componentwise objective constancy (`Lemma 1`), Luo–Tseng local projected-gradient error bound (`Lemma 2`), global $C^1$ existence and uniqueness of the projected dynamical system (`Theorem 3`), and Nagumo forward flow invariance of $C$ (`Theorem 4`).
- **Section 3 (Main Results)**: asymptotic convergence $\lim_{t \to +\infty} \mathrm{dist}(x(t), C_*) = 0$ and locking onto a single polyhedral connected component $\Omega \subseteq C_*$ (`Theorem 5`), subsequence convergence when $C$ is bounded (`Corollary 6`), spectral quadratic bound (`Lemma 7`), exponential distance estimate $\|x(t) - x^*\| \le \exp((\alpha/\eta)t)\|x^0 - x^*\|$ (`Theorem 8`), spectral rate sign trichotomy (`Lemma 9`), convergence-rate trichotomy (`Corollary 10`), integral objective descent $f(x(t_2)) \le f(x(t_1)) - \rho\eta \int_{t_1}^{t_2} \|\dot{x}(s)\|^2\,ds$ and monotonicity along trajectories (`Theorem 11`), and `Remarks 1–4` (including the repaired hitting-time estimate and concrete `Fin 2` counterexample for Remark 1's sign slip; see `## Formalization Notes`).
- **Section 4 (Examples & Algorithm)**: exact KKT/solution set $C_* = E_+ \cup E_-$, closed-form metric projection onto the Lorentz cone $C = \{x \in \mathbb{R}^2 \mid x_1 \ge |x_2|\}$, and explicit closed-form trajectories and asymptotic limits across all cases of `Example 1`; equilibrium characterization of `Algorithm 1` (`ContIQP`) vs. discrete DCA, exact 4-point KKT set, global minimizers, and discrete DCA convergence to a non-global KKT point in `Example 2` (and `Remark 5`).

All declarations in `Papers/arxiv_2609_06088/` live inside `namespace Papers.arxiv_2609_06088` and are stated on canonical shared carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix`, `TauCeti.IsConvexPolyhedron`, `GameTheory.IsVariationalInequalitySol`, `GameTheory.hilbertProjection`, and `ODE.globalSolution`), building on reusable polyhedral error-bound and polyhedral-union infrastructure in `PaperLib/Optimization/MonotoneOperator/PolyhedralErrorBound.lean` and `PaperLib/Optimization/VariationalAnalysis/PolyhedralUnion.lean`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_06088.lean`](Papers/arxiv_2609_06088/) | Public re-export umbrella for all paper modules. |
| [`Defs.lean`](Papers/arxiv_2609_06088/Defs.lean) | Quadratic objective `iqpObj`, polyhedral constraint set `iqpFeasible`, KKT set `iqpKKTSet`, metric projection `iqpProj`, projected vector field `iqpFlowField`, global Lipschitz estimate, and unique global trajectory `iqpTrajectory`. |
| [`Preliminaries.lean`](Papers/arxiv_2609_06088/Preliminaries.lean) | First-order KKT necessity (`mem_iqpKKTSet_of_isLocalMinOn`), AVI equivalence (`mem_iqpKKTSet_iff_isVariationalInequalitySol`), polyhedral connected-component decomposition of $C_*$ (`iqpKKTComponents`), Luo–Tseng local error bound (`exists_errorBound_iqpKKTSet`), global $C^1$ well-posedness (`global_sol_iqp`), Nagumo forward invariance (`iqpFeasible_flow_invariant`), and intended-domain indefinite witness. |
| [`Convergence.lean`](Papers/arxiv_2609_06088/Convergence.lean) | Differential Lyapunov-descent inequality (`iqpTrajectory_deriv_norm_sq_add_inner_le_zero`), asymptotic convergence to $C_*$ and component locking (`iqpTrajectory_tendsto_kktSet`), and bounded-feasible subsequence convergence (`iqpTrajectory_subseq_tendsto_of_isBounded`). |
| [`RatesAndMonotonicity.lean`](Papers/arxiv_2609_06088/RatesAndMonotonicity.lean) | Spectral rate exponent `spectralRate`, spectral quadratic bound (`quadratic_spectral_bound`), exponential trajectory estimate (`iqpTrajectory_dist_solution_le`), spectral rate trichotomy (`spectralRate_trichotomy`), rate trichotomy (`iqpTrajectory_rate_trichotomy`), and integral objective descent (`iqpObj_trajectory_sub_le`, `antitoneOn_iqpObj_trajectory`). |
| [`Remarks.lean`](Papers/arxiv_2609_06088/Remarks.lean) | Repaired Remark 1 (`remark_one_repaired`), concrete `Fin 2` Remark 1 sign counterexample (`remark_one_sign_counterexample`), and Remarks 2–4 (`remark_two_posDef_tendsto`, `remark_three_posSemidef_subseq`, `remark_four_not_posSemidef`). |
| [`ExampleOne.lean`](Papers/arxiv_2609_06088/ExampleOne.lean) | Example 1 problem data, Lorentz cone characterization, $C_* = E_+ \cup E_-$, connectedness, global optimality coincidence, closed-form metric projection formula, and trajectory ODE helpers. |
| [`ExampleOneTrajectories.lean`](Papers/arxiv_2609_06088/ExampleOneTrajectories.lean) | Exact closed-form solutions and asymptotic limits for Example 1 across Case 1, Case 2 ($x_2^0 \ge 0$ and $x_2^0 < 0$), and Case 3 ($\sigma_0 = 0$, $0 < \sigma_0 \le \gamma/\beta$, and $-\gamma/\beta \le \sigma_0 < 0$). |
| [`ExampleTwo.lean`](Papers/arxiv_2609_06088/ExampleTwo.lean) | Discrete DCA iteration `dcaStep`/`dcaIter`, Algorithm 1 (`contIQPStep`), equilibrium characterization (`iqpFlowField_eq_zero_iff_mem_iqpKKTSet`), and Example 2 KKT set, global minimizers, box projection, and discrete DCA trajectory to $(2, 2)$. |

## Source Correspondence Table

| Source item (`Thieu_p3_260828_arxiv.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Eq. (1) (lines 170–172) | `iqpObj`, `iqpFeasible` | Quadratic objective and polyhedral constraint set $C = \{x \mid Ax \ge b\}$. |
| Section 2, Definition 1, Eq. (2) (lines 195–200) | `iqpKKTSet`, `mem_iqpKKTSet_iff`, `iqpKKTSet_subset_iqpFeasible` | Karush–Kuhn–Tucker point set $C_*$. |
| Section 2, KKT necessity (line 202) | `mem_iqpKKTSet_of_isLocalMinOn` | Local minimizers on $C$ lie in $C_*$ for symmetric $Q$. |
| Section 2, AVI equivalence, Eq. (3) (lines 202–205) | `mem_iqpKKTSet_iff_isVariationalInequalitySol` | Equivalence between $x \in C_*$ and $\mathrm{VI}(C, u \mapsto Qu + q)$. |
| Section 2, Lemma 1 (lines 210–219) | `iqpKKTComponents`, `isClosed_iqpKKTSet` | Finite polyhedral connected components, uniform separation $\delta > 0$, and componentwise constancy of $f$. |
| Section 2, Lemma 2 (lines 223–231) | `exists_errorBound_iqpKKTSet` | Local projected-gradient error bound $d(x, C_*) \le \ell \|P_C(x - \rho^{-1}(Qx+q)) - x\|$. |
| Section 2, Eq. (8) & Theorem 3 (lines 277–298) | `iqpFlowField`, `lipschitzWith_iqpFlowField`, `iqpTrajectory`, `contDiff_iqpTrajectory`, `global_sol_iqp` | Global Lipschitz vector field and unique $C^1$ solution on $[0, \infty)$. |
| Section 2, Theorem 4 (lines 302–303) | `iqpFeasible_flow_invariant` | Forward flow invariance $x(t) \in C$ for all $t \ge 0$ via Nagumo viability. |
| Section 3, Theorem 5 (lines 309–315) | `iqpTrajectory_deriv_norm_sq_add_inner_le_zero`, `iqpTrajectory_tendsto_kktSet` | Convergence $\mathrm{dist}(x(t), C_*) \to 0$, component locking $\mathrm{dist}(x(t), \Omega) \to 0$, and point convergence when $C_*$ is finite. |
| Section 3, Corollary 6 (lines 455–457) | `iqpTrajectory_subseq_tendsto_of_isBounded` | Subsequence convergence to a KKT point when $C$ is bounded. |
| Section 3, Lemma 7 (lines 470–476) | `spectralRate`, `quadratic_spectral_bound` | Spectral quadratic upper bound with $\alpha = \max_{\lambda \in \sigma(Q)} \frac{\lambda}{\rho}(\frac{\lambda}{4\rho} - 1)$. |
| Section 3, Theorem 8 (lines 497–504) | `iqpTrajectory_dist_solution_le` | Exponential bound $\|x(t) - x^*\| \le \exp((\alpha/\eta)t)\|x^0 - x^*\|$. |
| Section 3, Lemma 9 (lines 549–558) | `spectralRate_trichotomy` | Sign trichotomy $\alpha < 0$, $\alpha = 0$, $\alpha > 0$ from $\sigma(Q)$ vs. $(0, 4\rho)$. |
| Section 3, Corollary 10 (lines 585–599) | `iqpTrajectory_rate_trichotomy` | Exponential convergence, ball invariance, and growth rate bounds (a)–(c). |
| Section 3, Theorem 11 (lines 610–616) | `iqpObj_trajectory_sub_le`, `antitoneOn_iqpObj_trajectory` | Integral objective descent and monotone nonincreasing objective along trajectories. |
| Section 3, Remark 1 (lines 627–629) | `remark_one_repaired`, `remark_one_sign_counterexample` | Repaired hitting-time bound ($\alpha < 0$, $t \ge \max(0, \tau_\varepsilon)$) and `Fin 2` counterexample (Note 1). |
| Section 3, Remarks 2–4 (lines 631–643) | `remark_two_posDef_tendsto`, `remark_three_posSemidef_subseq`, `remark_four_not_posSemidef` | Positive-definite, positive-semidefinite, and non-PSD spectral regime corollaries. |
| Section 4.1, Example 1 (lines 650–853) | `ex1KKTSet_eq`, `ex1Proj_eq`, `ex1Trajectory_case1`, `ex1Trajectory_case2_nonneg`, `ex1Trajectory_case2_neg`, `ex1Trajectory_case3_zero`, `ex1Trajectory_case3_pos`, `ex1Trajectory_case3_neg` | Unbounded Lorentz-cone IQP: KKT rays $E_+ \cup E_-$, closed-form projection, and exact solutions in Cases 1–3. |
| Section 4.2, Algorithm 1 (`ContIQP`), Example 2 & Remark 5 (lines 862–922) | `dcaStep`, `dcaIter`, `contIQPStep`, `iqpFlowField_eq_zero_iff_mem_iqpKKTSet`, `ex2KKTSet_eq`, `ex2_global_minimizers`, `ex2_dca_iter_trajectory` | Equilibrium correspondence, 4-point KKT set, global minimizers $(-2, 2)$ and $(2, -2)$, and discrete DCA convergence to $(2, 2)$. |
