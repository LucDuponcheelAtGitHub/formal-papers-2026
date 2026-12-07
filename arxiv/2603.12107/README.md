# Social Distancing Equilibria in Games under Conventional SI Dynamics (`arXiv:2603.12107v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Connor D. Olson and Timothy C. Reluga, *"Social Distancing Equilibria in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`).

All definitions, intermediate lemmas, propositions, theorems, and corollaries are formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

## Formalization Notes

All notes below reference the compiled LaTeX source of Connor D. Olson and Timothy C. Reluga, *"Social Distancing Equilibria in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`, `main.tex`). Every mathematical discrepancy is accompanied by a compiling Lean witness in namespace `Papers.arxiv_2603_12107` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement & Proof Discrepancies

#### 1. Section 4.2 — Factor `I₀` omitted in emblematic disutility formula (Eq. (17), `main.tex:710-712`)

- **Source expression**: In Eq. (17) (`main.tex:710-712`), `arXiv:2603.12107v3` writes
  $$\mathcal{E}(\overline{x}) = D(\overline{x}, \overline{x}) = 1 - \frac{1 - \overline{x}/m}{1 - I_0 + \exp(t_f - \overline{x})}.$$
- **Note**: From Eq. (`SI·DDG-e`) (`main.tex:564-567`), $1 - I(t_f - \overline{x}) = \frac{(1 - I_0)\exp(-(t_f - \overline{x}))}{I_0 + (1 - I_0)\exp(-(t_f - \overline{x}))} = \frac{1 - I_0}{1 - I_0 + I_0 \exp(t_f - \overline{x})}$, so substituting into $p(\overline{x}, \overline{x}) = (1 - I(t_f - \overline{x}))/(1 - I_0)$ yields an additional factor $I_0$ multiplying $\exp(t_f - \overline{x})$:
  $$\mathcal{E}(\overline{x}) = 1 - \frac{1 - \overline{x}/m}{1 - I_0 + I_0 \exp(t_f - \overline{x})}.$$
  This corrected expression also reconciles Eq. (17) with the epidemic burden formula Eq. (23) (`main.tex:746-751`, `B(xbar) = I₀ + (1 - I₀) 𝓔(xbar) = I(t_f - xbar) + (xbar / m)(1 - I(t_f - xbar))`).
- **Lean witness**: `section42_emblematic_formula_erratum_witness` in [`DelayEquilibrium.lean`](Papers/arxiv_2603_12107/DelayEquilibrium.lean) shows that at `m = 2`, `t_f = 1`, `I₀ = 1 / 2`, `xbar = 0`, the true `emblematicDisutility` is strictly smaller than `1 - (1 - xbar / m) / (1 - I₀ + exp(t_f - xbar))`.

#### 2. Section 4.2 — First branch of equilibrium emblematic disutility (`main.tex:731-740`)

- **Source expression**: For $x^* = 0$ (`main.tex:734`), `arXiv:2603.12107v3` writes $\mathcal{E}(0) = (1 - I(t_f)) / (1 - I_0)$.
- **Note**: The ratio $(1 - I(t_f)) / (1 - I_0)$ equals the survival probability $p(0, 0)$ rather than the disutility $\mathcal{E}(0) = 1 - p(0, 0) = (I(t_f) - I_0) / (1 - I_0)$. (At $x^* = 0$, $B(0) = I_0 + (1 - I_0)\mathcal{E}(0) = I(t_f)$ holds only with $(I(t_f) - I_0)/(1 - I_0)$.)
- **Lean witness**: `section42_emblematic_zero_branch_erratum_witness` in [`DelayEquilibrium.lean`](Papers/arxiv_2603_12107/DelayEquilibrium.lean) constructs `m = 1`, `t_f = 2`, `I₀ = 1 / 2` (so `delayEquilibriumDuration m I₀ t_f = 0`) and proves `(1 - logisticPrevalence I₀ t_f) / (1 - I₀) < emblematicDisutility m t_f I₀ 0`; the corrected formula is proved in `emblematicDisutility_at_zero` and `emblematicDisutility_equilibrium_cases`.

#### 3. Section 6 Corollary 7 — Extraneous factor `1 / I₀` in `c* = 0` terminal time (`main.tex:1300-1310`)

- **Source expression**: For single-phase $c^* = 0$ BVP solutions, Corollary 7 (`main.tex:1303`) prints
  $$t_f(\Phi_0) = \ln\!\left(\frac{1}{\Phi_0 I_0} - \frac{1 - I_0}{I_0}\right).$$
- **Note**: Solving $\Phi_0 e^{t_f} = I(t_f) = \frac{I_0}{I_0 + (1 - I_0) e^{-t_f}}$ from Eq. (41) (`main.tex:1140-1143`) gives $e^{t_f} = \frac{1}{\Phi_0} - \frac{1 - I_0}{I_0}$, hence
  $$t_f(\Phi_0) = \ln\!\left(\frac{1}{\Phi_0} - \frac{1 - I_0}{I_0}\right),$$
  without the factor $1 / I_0$ multiplying $1 / \Phi_0$. With the factor removed, $t_f(I_0) = 0$ and the formula matches the two-phase formula continuously along the boundary $\Phi_0 = I_0 (m - 1) / (m(1 - I_0))$ as claimed in the text following Corollary 7.
- **Lean witness**: `section6_corollary_zero_phase_erratum_witness` in [`GeneralUniqueness.lean`](Papers/arxiv_2603_12107/GeneralUniqueness.lean) verifies at `m = 2`, `I₀ = 1 / 4`, `Φ₀ = 1 / 4` that the true shooting time is `0 = log (1 / Φ₀ - (1 - I₀) / I₀)`, whereas `2 < log (1 / (Φ₀ * I₀) - (1 - I₀) / I₀)`. The corrected three-regime formulas are proved in `terminal_time_of_init_potential`.

#### 4. Appendix B — Missing square in `dq / dxbar` for `x < xbar` (Eq. (53b), `main.tex:1546-1553`)

- **Source expression**: Eq. (53b) (`main.tex:1551`) prints
  $$\frac{dq}{d\overline{x}} = \frac{I(t_f - \overline{x})(1 - I(t_f - \overline{x}))(\overline{x} - x)}{1 - I_0} \exp\big(-I(t_f - \overline{x})(\overline{x} - x)\big).$$
- **Note**: Because $q(x, \overline{x}) = \frac{1 - I(t_f - \overline{x})}{1 - I_0} \exp(-I(t_f - \overline{x})(\overline{x} - x))$ for $x < \overline{x}$ and $\frac{d}{d\overline{x}} I(t_f - \overline{x}) = -I(t_f - \overline{x})(1 - I(t_f - \overline{x}))$, the exponential terms from differentiating the prefactor and the linear factor in the exponent cancel (`+I(1-I)/(1-I₀) * exp(...) - I(1-I)/(1-I₀) * exp(...) = 0`), leaving the derivative of the $I(t_f - \overline{x})$ factor inside the exponent:
  $$\frac{dq}{d\overline{x}} = \frac{I(t_f - \overline{x})(1 - I(t_f - \overline{x}))^2 (\overline{x} - x)}{1 - I_0} \exp\big(-I(t_f - \overline{x})(\overline{x} - x)\big).$$
  The limit as $x \to \overline{x}^-$ remains `0`, so `C¹` continuity across the diagonal `x = xbar` still holds.
- **Lean witness**: `appendixB_eqB4b_erratum_witness` in [`DelayStrategies.lean`](Papers/arxiv_2603_12107/DelayStrategies.lean) checks at `t_f = 2`, `I₀ = 1 / 2`, `x = 1 / 2`, `xbar = 1` that the true derivative is strictly less than the expression linear in `1 - I(t_f - xbar)`. Corrected formulas and joint `C¹` regularity are proved in `hasDerivAt_restrictedSurvival_xbar` and `contDiff_restrictedSurvival`.

#### 5. Appendix C — Sign inversion in the criticality derivative expression (Eq. (57), `main.tex:1621-1623`)

- **Source expression**: In Eq. (57) (`main.tex:1622`), the criticality equation writes
  $$0 = \frac{1 - I(t_f - x^*)}{m(1 - I_0)} \big((m - x^*)I(t_f - x) - 1\big),$$
  while the diagonal derivative formula in Appendix B (`main.tex:1598`) is commented out in `arXiv:2603.12107v3`.
- **Note**: Differentiating $D(x, \overline{x}) = 1 - q(x, \overline{x})(1 - x/m)$ using $\frac{dq}{dx}\big|_{x=\overline{x}} = \frac{I(t_f - x)(1 - I(t_f - x))}{1 - I_0}$ gives
  $$\frac{dD}{dx}\Big|_{x=\overline{x}} = \frac{d\mathcal{E}}{dx} = \frac{1 - I(t_f - x)}{m(1 - I_0)} \big(1 - I(t_f - x)(m - x)\big),$$
  which has the opposite sign to $((m - x^*)I(t_f - x) - 1)$ (consistent with $x^*$ being a local minimum of $x \mapsto D(x, x^*)$ and $x \mapsto D(x, x)$ rather than a maximum). The zero-derivative criticality condition $I(t_f - x^*) = 1 / (m - x^*)$ (Eq. (58), `main.tex:1625-1626`) is unaffected.
- **Lean witness**: `appendixC_deriv_sign_erratum_witness` in [`DelayStrategies.lean`](Papers/arxiv_2603_12107/DelayStrategies.lean) shows at `m = 1`, `t_f = 2`, `I₀ = 1 / 2`, `x = 1` that both true derivatives are strictly positive while the negated expression is strictly negative. Corrected formulas are in `hasDerivAt_restrictedDisutility_x`, `restrictedDisutilityDerivX_diag_of_lt_one`, and `hasDerivAt_restrictedDisutility_diag_of_lt_one`.

#### 6. Appendix C — Application of Lemma 8 in the `x* < y` invasion proof (Theorem 12, Eq. (59b), `main.tex:1681-1689`)

- **Source argument**: In the proof of Theorem 12 (`main.tex:1634-1643`), invasion condition Eq. (59b), for the subcase $x^* < y$ (`main.tex:1686`), `arXiv:2603.12107v3` sets $C = I(t_f - y)$ and applies Lemma 8 (`main.tex:1448-1456`) to claim that $x^*$ globally minimizes $z \mapsto \exp(C z)(z / m - 1)$.
- **Note**: Since $x^* < y$ and $I$ is strictly increasing when $I_0 \in (0, 1)$, one has $C = I(t_f - y) < I(t_f - x^*) = 1/(m - x^*)$, so the hypothesis $C = 1/(m - x^*)$ of Lemma 8 does not hold at $x^*$. The true global minimizer of $z \mapsto \exp(C z)(z / m - 1)$ lies strictly to the left at $m - 1/C < x^*$. Nevertheless, the inequality $D(x^*, y) < D(y, y)$ in Eq. (59b) remains true because $\frac{d}{dz}\big[\exp(C z)(z/m - 1)\big] = \exp(C z)\big(C(z/m - 1) + 1/m\big) > 0$ on $(m - 1/C, \infty) \supseteq [x^*, y]$, making $z \mapsto \exp(C z)(z/m - 1)$ strictly increasing on $[x^*, y]$.
- **Lean witness**: `appendixC_firstmin_invasion_erratum_witness` in [`DelayStrategies.lean`](Papers/arxiv_2603_12107/DelayStrategies.lean) verifies at `m = 3`, `t_f = 2`, `I₀ = 1 / (1 + exp 1)`, `x_star = 1`, `y = 2` that `I(t_f - x_star) = 1 / (m - x_star)`, yet `C = I(t_f - y) ≠ 1 / (m - x_star)` and `z = 0` achieves a strictly smaller value of `w ↦ exp(C * w) * (w / m - 1)` than `x_star`. The repaired proof of Theorem 12 is formalized in `delay_interior_invasion` and `delay_interior_ess`.

### Typographical and Formalization Clarifications

These minor typographical/notation clarifications do not reflect false mathematical claims:

- **Section 5 (Lemma 2, Eq. (38), `main.tex:1043-1050`)**: The integral identity writes $-(\sigma(c) + h)(s - t_0)$ with discounting `h` inside the zero-discounting Section 5–6 analysis where `h = 0` (Eq. (37c), `main.tex:1035`). Formalized at `h = 0` in `decisionPotential_integrating_factor` in [`PontryaginSetup.lean`](Papers/arxiv_2603_12107/PontryaginSetup.lean).
- **Section 6 (`dot Phi` lower bound, `main.tex:1071-1072`)**: `arXiv:2603.12107v3` states the sharp uniform lower bound $\dot{\Phi} \ge \min(\Phi_0, I_0 / m) > 0$ (proved in `IsDecisionPotentialSolution.min_deriv_le` in [`GeneralUniqueness.lean`](Papers/arxiv_2603_12107/GeneralUniqueness.lean)); `section6_phi_deriv_lower_bound_erratum_witness` additionally illustrates why the naive bound $\min(\Phi_0, 1 / m)$ fails whenever $I_0 < 1$.
- **Standing regularity and boundary hypotheses**: Implicit hypotheses (such as piecewise continuity of controls, `I₀ ∈ (0, 1]` vs `I₀ = 0`, `t_f ≥ 0` in Necessary Conditions 1 at `main.tex:1018-1038`, and weak inequalities on regime boundaries in `unique_sisdg_nash_equilibrium` matching the strict boundary guards `< 1` and `> 1` of Eq. (12) at `main.tex:631-641`) are stated explicitly across the Lean declarations.
- **Scope and heuristic discussions**: Following Sections 4–6 of `arXiv:2603.12107v3`, the global BVP and full-game Nash uniqueness analysis treats the zero-discounting normalized game (`h = 0`) with threshold-linear infection risk `σ(c) = max 0 (1 - m * c)`, `m > 0`, `t_f > 0`, and `I₀ ∈ (0, 1]` (with `t_f ≥ 0` and `I₀ = 0` covered explicitly where applicable). The preprint's informal numerical heuristic for the peak-improvement arrival time Eq. (26) (`main.tex:770-774`, `t_f^{@}(m, I₀) ≈ ln((m - 1)(1 / I₀ - 1))`) and Section 7 outlook remarks (`b ∈ [0, 1)` imperfect distancing, SIR models, positive discounting `h > 0`) are informal discussions rather than mathematical theorems; the rigorous boundary and asymptotic formulas proved in Section 4.1 (Eq. (12), Eq. (16)) and Section 4.2 (`tendsto_equilibriumImprovement_zero_right`, `tendsto_equilibriumImprovement_atTop`, `equilibriumImprovement_le_one_sub_inv`) are formalized in [`DelayEquilibrium.lean`](Papers/arxiv_2603_12107/DelayEquilibrium.lean).
- **Discrepancy summary**: Six minor mathematical discrepancies between printed expressions or intermediate proof steps in `arXiv:2603.12107v3` and the proved mathematics are documented with compiling Lean counterexamples above.

## Source & Attribution

- **Title**: *Social Distancing Equilibria in Games under Conventional SI Dynamics*
- **Author(s)**: Connor D Olson, Timothy C Reluga
- **Copyright**: Copyright © 2026 Connor D Olson, Timothy C Reluga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12107 (`arXiv:2603.12107v3`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

| Module | Source sections | Key formalized results |
|:--- |:--- |:--- |
| [`GameModel.lean`](Papers/arxiv_2603_12107/GameModel.lean) | Sections 1–2, 3, 5 setup | Piecewise-continuous calculus off finite sets; unnormalized SI prevalence/survival ODEs and integration-by-parts disutility equivalence (`rawExpectedDisutility_eq_discountedDisutility`); dimensionless normalized SISDG (`unnorm_to_sisdg_equivalence`, `half_infected_time_eq_log`); full-game `IsSISDGNashEquilibrium`, `IsSISDGInvasionStable`, `IsSISDGESS`, `IsSubgamePerfectSISDGNash` |
| [`PreliminaryBounds.lean`](Papers/arxiv_2603_12107/PreliminaryBounds.lean) | Section 3, Section 4 setup | Prevalence and survival bounds; unavoidable epidemic cost and zero-distancing upper bound; global optimality and ESS of zero distancing for `0 < m ≤ 1` (`no_distancing_optimal_of_le_one`, `zero_distancing_ess_of_le_one`); disease-free equilibrium (`zero_prevalence_disutility_eq`, `zero_prevalence_ess`); logistic prevalence `logisticPrevalence` and closed-form restricted DSISDG disutility (`sisdgDisutility_delayStrategy_eq_restrictedDisutility`) |
| [`DelayStrategies.lean`](Papers/arxiv_2603_12107/DelayStrategies.lean) | Appendices A, B, C; Section 4.1 helpers | Exact partial derivatives, total Fréchet differentiability, and `C¹` regularity of `restrictedSurvival` and `restrictedDisutility` (`hasFDerivAt_restrictedSurvival`, `contDiff_restrictedSurvival`, `contDiff_restrictedDisutility`); global minimization lemmas (`first_special_global_min`, `second_special_global_min`); local best-response / social-optimum equivalence and global ESS theorem (`delay_interior_ess`, `delay_zero_ess`, `delay_full_ess`) |
| [`DelayEquilibrium.lean`](Papers/arxiv_2603_12107/DelayEquilibrium.lean) | Sections 4.1–4.2 (incl. Figs. 2–5) | Closed-form Lambert `W₀` equilibrium delay duration `delayEquilibriumDuration`; universal DSISDG strict Nash/ESS uniqueness (`delayEquilibriumDuration_ess`, `delayEquilibriumDuration_unique_nash`); `o(exp(-t_f))` and `O(t_f²)` asymptotics (`delayEquilibriumDuration_isLittleO_exp_neg`, `delayEquilibriumDuration_isBigO_sq`); emblematic disutility, absence of free-riding (`emblematicDisutility_strictMin`), epidemic burden monotonicity in `t_f` and `m`, and improvement-over-indifference limits (`equilibriumImprovement_le_one_sub_inv`, `tendsto_equilibriumImprovement_zero_right`, `tendsto_equilibriumImprovement_atTop`) |
| [`PontryaginSetup.lean`](Papers/arxiv_2603_12107/PontryaginSetup.lean) | Section 5, Section 6 IVP | Pontryagin Hamiltonian and `Dynamics.pontryaginHamiltonian` bridge (`sisdgHamiltonian`, `neg_sisdgHamiltonian_eq_pontryaginHamiltonian`); personal-state adjoint ODE (`sisdgAdjoint`, `eq_sisdgAdjoint`); exact perturbation identity (`sisdgDisutility_sub_eq_integral_adjoint`), sufficiency (`pontryagin_sufficiency_nash`), and needle-perturbation necessity (`pontryagin_necessity_inBestResponse`); divergence bounds (`adjoint_terminal_zero_implies_mem_Icc`); decision-potential transformation `Φ = I(V + 1)`, integrating-factor formula (`decisionPotential_integrating_factor`), and global IVP well-posedness on `(0, 1] × [0, I₀]` (`exists_unique_decisionPotentialSolution`) |
| [`GeneralUniqueness.lean`](Papers/arxiv_2603_12107/GeneralUniqueness.lean) | Section 6 | Shooting monotonicity lemmas (Lemmas 3–5); bijective shooting map `shootingTerminalTime` onto `[0, ∞)` (`exists_unique_shootingTerminalTime`); global uniqueness of the decision-potential BVP (`unique_decisionPotentialBVP`); full-game and subgame-perfect Nash characterization by the Lambert `W₀` delay strategy (`unique_sisdg_nash_equilibrium_delayEquilibriumDuration`, `exists_sisdg_nash_equilibrium_delayEquilibriumDuration`, `exists_subgamePerfect_sisdg_nash_delayEquilibriumDuration`); sharp derivative bound `IsDecisionPotentialSolution.min_deriv_le`; terminal-time corollary and boundary agreement (`terminal_time_of_init_potential`, `terminal_time_boundary_agreement`); unconditional interior non-vacuity witness (`sisdg_main_theorems_nonvacuous`) |
