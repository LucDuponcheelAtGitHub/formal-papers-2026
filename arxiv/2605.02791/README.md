# Risk-Averse Ensemble Control for Control-Affine Systems (`arXiv:2605.02791`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file audited: `main.tex` (`arXiv:2605.02791`, submitted 2026-05-04, single version). All counterexamples below are formalized on genuine canonical carriers satisfying every standing assumption of the paper in `Papers/arxiv-2605.02791/QuantumAndErrata.lean`.

---

### 1. Assumption 1 (`ass:fields`) and Lemma 2.2 (`lem:bound_traj`, `eq:bound_X`)

### 1(a). Bound at `x = 1` instead of `x = 0` in Assumption 1

* **Source location**: `main.tex`, Assumption 1 (`ass:fields`, line 218) and Lemma 2.2 (`lem:bound_traj`, `eq:bound_X`, lines 323–329).
* **Note**: The displayed inequality at line 218 prints
  $$\sup_{i=1,\ldots,k} |F_i(1, \theta)| \le C$$
  for $\mu$-a.e. $\theta \in \Theta$, rather than evaluating $F_i$ at the origin $0 \in \mathbb{R}^n$ (`|F_i(0, \theta)| \le C`). Note that in the proof of Proposition 2.1 (`main.tex`, line 298), the authors explicitly refer to *"the boundedness at the origin provided by Assumption 1"*, and Remark 1 (line 230) imposes $|\tilde F_i(0, z)| \le \tilde C(z)$. If only $|F_i(1, \theta)| \le C$ is assumed, Lemma 2.2 (`eq:bound_X`) does not hold.
* **Lean counterexample**: `Papers.arxiv_2605_02791.erratum_ass_fields_one_breaks_bound` (`Papers/arxiv-2605.02791/QuantumAndErrata.lean`). Taking $n = k = 1$, $T = 1/10$, $q = 2$, $L = 2$, $C = 1$, $F_0(x) = 3 - 2x$, $x_0 = 0$, and $u \equiv 1$ in $L^2([0, 1/10], \mathbb{R})$ (`\|u\|_{L^1} = 1/10`), we have $|F_0(x_1) - F_0(x_2)| = 2|x_1 - x_2|$ and $|F_0(1)| = 1 = C$, while the exact trajectory is $x_u(t) = \frac{3}{2}(1 - e^{-2t})$, giving
  $$\|x_u(1/10)\| \ge \frac{1}{4} > \frac{1}{8} \ge (\|x_0\| + C \|u\|_{L^1}) e^{L \|u\|_{L^1}}.$$
* **Formalized statement**: `FieldAssumptionsWith` (`Papers/arxiv-2605.02791/Defs.lean`) replaces the value bound at $1$ with $\forall^{\mathrm{ae}}_\mu\theta,\, \forall i,\, \|F_i(0, \theta)\| \le C$.

### 1(b). Coordinate $L^1$ norm vs. Euclidean Bochner $L^1$ norm for $k \ge 2$

* **Source location**: `main.tex`, Lemma 2.2 (`lem:bound_traj`, `eq:bound_X`, lines 323–329).
* **Note**: Equation `eq:bound_X` writes
  $$\sup_{t \in [0, T]} |x_u^\theta(t)| \le (|x_0(\theta)| + C \|u\|_{L^1}) e^{L \|u\|_{L^1}}.$$
  For $k \ge 2$ controls, this inequality holds when $\|u\|_{L^1}$ denotes the coordinate-sum $L^1$ norm $\sum_{i=1}^k \int_0^T |u_i(t)|\,dt$ (`controlCoordL1`), but fails as stated if $\|u\|_{L^1}$ denotes the standard Bochner $L^1$ norm $\int_0^T \|u(t)\|_2\,dt$ (`controlBochnerL1`) without an additional factor of $\sqrt{k}$.
* **Lean counterexample**: `Papers.arxiv_2605_02791.erratum_bound_traj_bochner_l1_fails` (`Papers/arxiv-2605.02791/QuantumAndErrata.lean`). Taking $n = 1$, $k = 2$, $T = 1$, $q = 2$, $L = 1/20$, $C = 1$, $F_0 = F_1 \equiv 1$ (satisfying the repaired `FieldAssumptionsWith`), $x_0 = 0$, $\mu = \delta_{()}$, and $u \equiv (1, 1)$, we have $\int_0^1 \|u(t)\|_2\,dt = \sqrt{2}$ and $x_u(t) = 2t$, giving
  $$\|x_u(1)\| = 2 > \frac{5}{3} \ge \sqrt{2}\, e^{\sqrt{2}/20} = (\|x_0\| + C \|u\|_{L^1_{\mathrm{Bochner}}}) e^{L \|u\|_{L^1_{\mathrm{Bochner}}}}.$$
* **Amended statements**: `norm_pointwiseTraj_le` (`Papers/arxiv-2605.02791/EnsembleTrajectories.lean`) proves `eq:bound_X` using `controlCoordL1`, and `norm_pointwiseTraj_le_sqrt` establishes the Bochner $L^1$ estimate with $\sqrt{k}\, \|u\|_{L^1_{\mathrm{Bochner}}}$.

---

### 2. Omitted $\|v\|_{L^1}$ terms in Grönwall exponentials (`lem:lipsch_traj`, `lem:traj_diff`, `prop:diff_Frechet`)

* **Source location**: `main.tex`, Lemma A.2 (`lem:lipsch_traj`, lines 1516–1554), Lemma 5.2 (`lem:traj_diff`, `eq:traj_diff`–`eq:comput_xi_2`, lines 858–942), and Proposition 5.3 (`prop:diff_Frechet`, `eq:diff_Frechet`, lines 950–959).
* **Note**: In the proof of Lemma A.2 (lines 1543–1545), $|F_i^\theta(x_{u+v}^\theta(s))|$ is bounded using $\sup_{s} |x_u^\theta(s)|$ rather than $\sup_{s} |x_{u+v}^\theta(s)|$ (equivalently omitting the $L |v_i(s)| |x_{u+v}^\theta(s) - x_u^\theta(s)|$ term from the Grönwall integral). As a result, the stated estimates in Lemma A.2 (`e^{L\|u\|_{L^1}}` and `e^{2L\|u\|_{L^1}}`), Lemma 5.2 (`eq:def_kappa`, `eq:comput_xi_1`, `eq:comput_xi_2`: `e^{4L\|u\|_{L^1}}` and `e^{2L\|u\|_{L^1}}`), and Proposition 5.3 (`eq:diff_Frechet`, referencing $\kappa_u(\theta)$ from `eq:def_kappa`) omit the perturbation norm $\|v\|_{L^1}$ inside the exponential factors. Note that the qualitative Fréchet differentiability conclusion of Proposition 5.3 still holds, since $\|v\|_{L^1}$ is bounded on the ball $\|v\|_{L^q} \le 1$.
* **Lean counterexample**: `Papers.arxiv_2605_02791.erratum_lipsch_traj_and_diff_frechet_unrepaired_fail` (`Papers/arxiv-2605.02791/QuantumAndErrata.lean`), with `erratum2_assumptions` verifying all standing assumptions. On $n = k = 1$, $T = 1$, $q = 2$, $p_0 = 4$, $p_1 = 2$, $L = 3$, $C = 1$, $L' = 1$, $F_0(x) = 1 + 3x$, $x_0 = 0$, $\mu = \delta_{()}$, $u = 0$, and $v \equiv 1$ ($\|v\|_{L^2} = 1 \le 1$, $\|u\|_{L^1} = 0$, $\|v\|_{L^1} = 1$), we have $x_0 \equiv 0$, $x_{0+v}(t) = \frac{1}{3}(e^{3t} - 1)$, $y_{0,v}(t) = t$, and $\kappa_0 = 3$, giving:
  1. Failure of the printed Lemma A.2 estimate:
     $$\|x_{0+v}(1) - x_0(1)\| = \frac{e^3 - 1}{3} \ge 5.125 > 1 = (C + L(\|x_0\| + C\|u\|_{L^1})) e^{2L\|u\|_{L^1}} \|v\|_{L^1};$$
  2. Failure of the printed Lemma 5.2 and Proposition 5.3 (`eq:diff_Frechet`) estimates:
     $$\|X_1^{0+v} - X_1^0 - Y_1^{0,v}\|_{L^{p_1}_\mu} = \|x_{0+v}(1) - x_0(1) - y_{0,v}(1)\| = \frac{e^3 - 1}{3} - 1 \ge 4.125 > 3 = \|\kappa_0\|_{L^{p_1}_\mu} \|v\|_{L^1}^2.$$
* **Amended statements**:
  * `norm_pointwiseTraj_add_sub_le` and `norm_pointwiseTraj_add_sub_le'` (`Papers/arxiv-2605.02791/EnsembleTrajectories.lean`) restore the $\exp(L(\|u\|_{L^1} + \|v\|_{L^1}))$ factor in Lemma A.2.
  * `trajDiffRemainder`, `norm_pointwiseTraj_add_sub_sub_lin_le`, `trajDiffBound`, `norm_ensembleTrajLp1_add_sub_sub_lin_le`, and `hasFDerivAt_ensembleTrajLp1` (`Papers/arxiv-2605.02791/LinearizedDifferentiability.lean`) include $\exp(4L\|u\|_{L^1} + 2L\|v\|_{L^1})$ and $\exp(2L\|u\|_{L^1} + L\|v\|_{L^1})$, establishing the full Fréchet differentiability statement of Proposition 5.3 with the ball-uniform bound `trajDiffBound`.

---

### 3. Missing convexity of $\mathcal{U}$ in `eq:primal-opt-nosup` and Theorem 6.2 (`thm:dfoop`)

* **Source location**: `main.tex`, Section 2 (line 254, assuming only that $\mathcal{U} \subseteq L^q([0, T], \mathbb{R}^k)$ is weakly closed) and Section 6, `eq:primal-opt-nosup` (lines 1170–1173) and Theorem 6.2 (`thm:dfoop`, `eq:dual_gen_eq`, lines 1179–1197).
* **Note**: While Theorem 6.1 (`thm:pfoop`, `eq:primal-opt`, lines 1161–1166) holds for an arbitrary control set $\mathcal{U}$, both `eq:primal-opt-nosup` (which pulls $\vartheta^\star \in \partial \mathcal{R}(\mathcal{J}_{u^\star})$ outside the inequality over $\delta u \in T_{\mathcal{U}}(u^\star)$) and Theorem 6.2 (`eq:dual_gen_eq`, $0 \in \lambda^\star + \alpha \eta^\star + N_{\mathcal{U}}(u^\star)$) require $\mathcal{U}$ to be convex (which also holds in the Section 7 application). Under weak closedness of $\mathcal{U}$ alone, both claims admit counterexamples. (In passing, line 1176 also prints $\forall w \in \mathcal{U}$ in the display definition of $N_{\mathcal{U}}(u^\star)$ where the test variable is $\forall u \in \mathcal{U}$.)
* **Lean counterexamples**:
  * **3(a) (`thm:dfoop`, `eq:dual_gen_eq`)**: `Papers.arxiv_2605_02791.erratum_dfoop_fails_without_convexity` (`Papers/arxiv-2605.02791/QuantumAndErrata.lean`), with `erratum3a_field_assumptions`. Taking $\mathcal{U} = \{0, 3\} \subset L^2([0, 1], \mathbb{R})$ (weakly closed, nonconvex), $F_0 \equiv 1$, $x_0 = 0$, $a(t, x) = (x - 3)^2$, $f(t, v) = \frac{1}{2}|v|^2$, $\alpha = 1$, $\nu = \delta_1$, and $\mathcal{R} = \mathbb{E}_\mu$ ($\mu = \delta_{()}$), all standing assumptions hold and $u^\star \equiv 3 \in \mathcal{U}$ is the strict global minimizer ($\mathcal{I}(3) = 9/2 < 9 = \mathcal{I}(0)$). Yet $\lambda^\star = 0$, any $\eta^\star \in \partial \rho(3)$ satisfies $\langle \eta^\star, 0 - 3 \rangle \le -9/2$, whereas $0 \in \alpha \eta^\star + N_{\mathcal{U}}(3)$ against $0 \in \mathcal{U}$ would force $\langle \eta^\star, 0 - 3 \rangle \ge 0$.
  * **3(b) (`eq:primal-opt-nosup`)**: `Papers.arxiv_2605_02791.erratum_primal_nosup_fails_without_convexity` (`Papers/arxiv-2605.02791/QuantumAndErrata.lean`), with `erratum3b_field_assumptions`. Taking the weakly closed nonconvex cross-cone
    $$\mathcal{U} = \{u \in L^2([0, 1], \mathbb{R}^2) : (u_1 = 0 \land u_0 \ge 0) \lor (u_0 = 0 \land u_1 \ge 0)\},$$
    $\Theta = \mathrm{Fin}\,2$, $\mu = \mathrm{uniformOn}$, $\nu = \delta_1$, $F_0(0) = 1, F_1(0) = -2$, $F_0(1) = -2, F_1(1) = 1$, $x_0 = 0$, $a(t, x) = (x + 2)^2$, $f(t, v) = \frac{1}{2}\|v\|^2$, $\alpha = 1$, and $\mathcal{R} = \mathrm{AVaR}_{1/2}$, all standing assumptions hold and $u^\star = 0 \in \mathcal{U}$ is the global minimizer ($\mathcal{I}(0) = 4 \le \mathcal{I}(u)$ for every $u \in \mathcal{U}$). However, every $\vartheta^\star \in \partial \mathrm{AVaR}_{1/2}(\mathcal{J}_0)$ satisfies $\vartheta^\star_0, \vartheta^\star_1 \ge 0$ and $\vartheta^\star_0 + \vartheta^\star_1 = 2$, while $\rho'(0; \delta u) = 0$ and the tangent rays $e_0, e_1 \in T_{\mathcal{U}}(0)$ evaluate $\mathbb{E}_\mu[\vartheta^\star D_u \mathcal{J}_0[e_0]] = 2(\vartheta^\star_0 - 2\vartheta^\star_1)$ and $\mathbb{E}_\mu[\vartheta^\star D_u \mathcal{J}_0[e_1]] = 2(-2\vartheta^\star_0 + \vartheta^\star_1)$, which cannot simultaneously be $\ge 0$.
* **Amended statements**: `primal_first_order_optimality_nosup` and `dual_first_order_optimality` (`Papers/arxiv-2605.02791/OptimalityConditions.lean`) add `(hU : Convex ℝ U)` as an explicit hypothesis. (Theorem 6.1 `primal_first_order_optimality` in `Papers/arxiv-2605.02791/TrackingDiffAndRisk.lean` holds without convexity of $\mathcal{U}$.)

## Source & Attribution

- **Title**: *Risk-Averse Ensemble Control for Control-Affine Systems*
- **Author(s)**: Alessandro Scagliotti, Thomas M. Surowiec
- **Copyright**: Copyright © 2026 Alessandro Scagliotti, Thomas M. Surowiec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02791v1 (`arXiv:2605.02791v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2605.02791` (`main.tex`, submitted 2026-05-04), isolated inside `namespace Papers.arxiv_2605_02791` and exported through `Papers/arxiv_2605_02791.lean`.

* **Axioms**: Every theorem, lemma, proposition, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
* **Canonical carriers**: Trajectories, control spaces, dual pairings, Bochner–Sobolev paths, weak topologies, convex subdifferentials, and expected shortfall ($\mathrm{AVaR}_\beta$) are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`EuclideanSpace`, `MeasureTheory.Lp`, `TauCeti.WeakDerivStep`, `WeakSpace`, `TauCeti.subdifferential`, `ProbabilityTheory.l1ExpectedShortfall`).
* **Scope**: All formalizable mathematical definitions, standing assumptions, lemmas, propositions, and theorems across Sections 2–7 and Appendix A are formalized, together with adjusted formulations and compiling counterexamples for the three formalization notes recorded in `## Formalization Notes`. In Section 7 (`sec:num`), the two-level quantum qubit ensemble system (`eq:qubit_sys`, `eq:def_qubit_worst`–`eq:def_qubit_AVaR`), its Schrödinger unit-norm conservation law, verification of all standing assumptions, and joint instantiation of Theorems 4.1, 5.6, 6.1, and 6.2 (`N = 100`, `E = 1`, `T = 20`, `q = 2`, `p₀ = 5`, `p₁ = 5/2`, `α = 2⁻⁴`, `β = 0.95`) are formalized; the empirical PyTorch/L-BFGS discretization runs and Figure 1 plots are computational experiments outside the formal theorem scope.

---

## Section-to-Module Mapping

| Source Location | Content Formalized | Module / Key Declarations |
|---|---|---|
| Export umbrella | Public re-export of all paper modules | `Papers/arxiv-2605.02791.lean` |
| Sec. 2–6 (`ass:*`, defs) | Spaces (`StateVec`, `ControlVec`, `ControlLp`, `ControlDualLp`, `EnsembleLp`, `BochnerW1q`), weak convergence/closedness, standing assumptions, `radonIntegralCLM`, `runningCost`, `ensembleObjective`, cones & subdifferentials | `Defs.lean` (`FieldAssumptions`, `SmoothFieldAssumptions`, `InitialDataAssumption`, `AdmissibleIntegrandAssumptions`, `RiskMeasureAssumptions`, `ControlCostAssumptions`) |
| Sec. 3, App. A (`prop:diff_nemytskij_A`, `lem:lipschitz_nemytskij_A`–`lem:lipschitz_nemytskij_der_A`) | $L^\infty$ and $C^0$ Nemytskij operators $A$ and $D_x A$, local Lipschitz regularity, $C^0$-invariance, continuous Fréchet differentiability | `NemytskijOperators.lean` (`nemytskijA`, `nemytskijDerA`, `nemytskijACont`, `hasFDerivAt_nemytskijA`, `contDiff_one_nemytskijA`, `contDiff_one_nemytskijACont`) |
| Sec. 2, App. A (`prop:existence_ODE_Banach`, `lem:bound_traj`, `prop:unif_conv_map_X`, `thm:existence_ODE`, `lem:lipsch_traj`) | Banach-space $L^q$-Carathéodory ODE well-posedness, finite-dimensional noise & drift-augmented control-affine reductions, pointwise/Bochner lifting, growth & perturbation bounds, weak-to-strong continuity | `EnsembleTrajectories.lean` (`existsUnique_bochnerW1q_ode`, `driftAugmentedField`, `pointwiseTraj`, `norm_pointwiseTraj_le`, `norm_pointwiseTraj_add_sub_le`, `ensembleTraj`, `tendsto_ensembleTrajLp1_of_weakTendsto`) |
| Sec. 3, Sec. 4 (`lem:bochner_operator`, `lem:Bochner_integr`, `prop:continuity_tracking`, `thm:Existence`) | Bochner/Fubini identification and weak-to-strong continuity of $\mathcal{J}_u$, convexity and weak LSC of $\rho$, existence of optimal controls | `TrackingAndExistence.lean` (`trackingPath`, `trackingTerm`, `tendsto_trackingTerm_of_weakTendsto`, `weak_lsc_runningCost`, `exists_minimizer_ensembleObjective`) |
| Sec. 5 (`ass:fields_C1`, `prop:existence_diff_ODE_Banach`) | Linearized ensemble trajectory $Y^{u,v}$, $L^q$-Carathéodory/Lipschitz verification, growth estimate | `LinearizedTrajectory.lean` (`GoodSmoothParam`, `linMatrix`, `linForcing`, `pointwiseLinTraj`, `ensembleLinTraj`) |
| Sec. 5 (`lem:traj_diff`, `prop:diff_Frechet`, `lem:conv_fund_mat`, `prop:strong_conv_diff`) | Fundamental matrix $M_u^\theta$ and inverse, variation of constants, second-order Taylor remainder, Fréchet differentiability of $u \mapsto X^u$, weak-to-strong convergence of $D_u X^u$ | `LinearizedDifferentiability.lean` (`fundMat`, `fundMatInv`, `ensembleLinTrajCLM`, `norm_pointwiseTraj_add_sub_sub_lin_le`, `hasFDerivAt_ensembleTrajLp1`, `tendsto_ensembleLinTrajCLM_of_weakTendsto`, `contDiff_one_ensembleTrajLp1`) |
| Sec. 5–6 (`thm:frechet_diff`, `thm:pfoop`, `eq:primal-opt`) | Continuous Fréchet differentiability and complete continuity of $\mathcal{J}_u$, Hadamard calculus under `RiskMeasureAssumptions`, $L^{q'}$ control duality, primal optimality condition | `TrackingDiffAndRisk.lean` (`trackingTermFDerivCLM`, `hasFDerivAt_trackingTerm`, `contDiff_one_trackingTerm`, `directionalDeriv_riskReal_eq_sSup`, `primal_first_order_optimality`) |
| Sec. 6 (`eq:dual_adjoint_eq`, `eq:P_star_y`) | Pointwise BV adjoint state $P^\star_t(\theta)$, measure-valued backward ODE, Lebesgue–Stieltjes integration by parts, pointwise duality | `AdjointState.lean` (`pointwiseAdjoint`, `boundedVariationOn_pointwiseAdjoint`, `adjoint_vectorMeasure_Icc`, `adjoint_lebesgue_stieltjes_ibp`, `adjoint_duality_identity`) |
| Sec. 6 (`eq:primal-opt-nosup`, `thm:dfoop`, `rmk:pmp_connection`) | Convex-set multiplier optimality, Banach BV adjoint $P^\star$, dual multiplier $\lambda^\star$, dual optimality system, Hamiltonians, box-projection PMP | `OptimalityConditions.lean` (`primal_first_order_optimality_nosup`, `ensembleAdjoint`, `dualLambda`, `dual_first_order_optimality`, `pointwiseHamiltonian`, `box_projection_of_normalCone`) |
| Sec. 6 (`rem:cvar-effect`), Sec. 7 (`eq:qubit_sys`–`eq:def_qubit_AVaR`) | $\mathrm{AVaR}_\beta$ Rockafellar–Uryasev formula and subdifferential bounds, $\mathbb{R}^4 \leftrightarrow \mathbb{C}^2$ qubit Schrödinger flow, unit-norm invariance, Section 7 joint instantiation | `QuantumAVaR.lean` (`avarRiskMeasure`, `isLeast_rockafellarUryasev_l1ExpectedShortfall`, `mem_riskSubdifferential_avarRiskMeasure_bounds`, `qubitFields`, `qubit_norm_sq_traj_eq_one`, `quantum_avar_joint_nonvacuity`) |
| App. / Sec. 2, 5, 6 formalization notes | Compiling counterexamples on genuine carriers for the three formalization notes | `QuantumAndErrata.lean` (`erratum_ass_fields_one_breaks_bound`, `erratum_bound_traj_bochner_l1_fails`, `erratum_lipsch_traj_and_diff_frechet_unrepaired_fail`, `erratum_dfoop_fails_without_convexity`, `erratum_primal_nosup_fails_without_convexity`) |

---

## Formalization Context

Full mathematical details, exact source locations, Lean counterexamples, and amended theorems are given in `## Formalization Notes`:

1. **Assumption 1 (`ass:fields`) & Lemma 2.2 (`lem:bound_traj`, `eq:bound_X`)**: the printed origin bound writes $|F_i(1,\theta)| \le C$ instead of $|F_i(0,\theta)| \le C$, and `eq:bound_X` requires the coordinate $L^1$ norm $\sum_i \int_0^T |u_i|$ rather than the Bochner Euclidean norm $\int_0^T \|u\|_2$ (or else a $\sqrt{k}$ factor) when $k \ge 2$.
2. **Lemma A.2 (`lem:lipsch_traj`), Lemma 5.2 (`lem:traj_diff`), & Proposition 5.3 (`prop:diff_Frechet`)**: the Grönwall exponentials omit $\|v\|_{L^1}$ (`exp(L(\|u\|_{L^1} + \|v\|_{L^1}))`, etc.). Qualitative Fréchet differentiability remains true on the ball $\|v\|_{L^q} \le 1$, and the repaired explicit bounds are proved.
3. **Multiplier primal optimality (`eq:primal-opt-nosup`) & Theorem 6.2 (`thm:dfoop`)**: both statements require $\mathcal{U}$ to be convex in addition to weakly closed; counterexamples are proved on $\mathcal{U} = \{0, 3\}$ and on a weakly closed nonconvex cross-cone in $L^2([0, 1], \mathbb{R}^2)$ under $\mathrm{AVaR}_{1/2}$.
