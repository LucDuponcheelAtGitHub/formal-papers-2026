# Due Process on Hold: A Queueing Framework for Improving Access in SNAP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, fluid limit, steady-state equilibrium analysis,
sensitivity derivatives, comparative statics, and elasticity results of `arXiv:2605.15165v1`.

## Formalization Notes

The notes below record two minor typographical statement discrepancies in compiled equations of
Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`),
each accompanied by a Lean 4 counterexample on the intended mathematical carriers under all
standing model assumptions together with the corresponding amended statement.

### 1. Omitted Attrition Term in Displayed Stochastic Equation `\eqref{BDef}` (`for-EAAMO.tex`, lines 563–627)

- **Compiled location**: Section 4, displayed stochastic integral equations `\eqref{QDef}`–`\eqref{RLDef}`
  (`for-EAAMO.tex`, lines 563–627) and Proposition `\ref{fluidLimit}` (`for-EAAMO.tex`, lines 690–708).
- **Note**:
  1. In `\eqref{BDef}` (lines 595–603), the enrolled-beneficiary count is written as
     $$B(t) = B(0) + \Pi_{\mathsf{Q:+}}\!\left(\int_0^t \mu_+(Q(s) \wedge c)\,\mathrm{d}s\right) - \Pi_{\mathsf{B}}\!\left(\int_0^t \delta_{\mathsf{B}} B(s)\,\mathrm{d}s\right),$$
     omitting the exogenous attrition departure term $-\Pi_\gamma\!\left(\int_0^t \gamma B(s)\,\mathrm{d}s\right)$
     (and omitting $\gamma$ from the channel index set $\mathcal{I}$ on line 627). By contrast,
     Figure 1 (`\label{queueFig}`, line 497), the model prose on line 550 ("at rate $\gamma B(t)$,
     $B(t)$ will simply be decremented"), Appendix C (`\label{apx-addl-discussion}`, line 1279),
     and the companion fluid ODE $\dot{b}(t) = \mu_+(q(t) \wedge c) - (\delta_{\mathsf{B}} + \gamma) b(t)$
     (line 664) all include exogenous beneficiary attrition at rate $\gamma B(t)$.
  2. In `\eqref{QDef}` (line 568), the fresh arrival term is written $\Pi_\lambda(t)$ while line 627
     specifies that $\Pi_i(\cdot)$ are unit-rate Poisson processes; Proposition `\ref{fluidLimit}`
     (line 691) clarifies that external arrivals have rate $\lambda$ (scaled to $\lambda n$ at
     scale $n$), corresponding to $\Pi_\lambda(\lambda t)$.
- **Formal counterexample**: `Papers.arxiv_2605_15165.exists_counterexample_literal_bDef_fluidLimit`
  in `Papers/arxiv_2605_15165/FluidModel.lean` constructs a probability space carrying mutually
  independent unit-rate Poisson processes and scaled stochastic trajectories governed by the
  nine-channel $\gamma$-omitted equation `\eqref{BDef}` (even with external arrivals properly scaled
  at rate $\lambda n$) under strictly positive parameters ($\lambda = c = \mu_+ = \mu_- = \gamma = \delta_{\mathsf{B}} = \delta_{\mathsf{S}} = \delta_{\mathsf{L}} = \theta_{\mathsf{A}} = \theta_{\mathsf{S}} = \theta_{\mathsf{L}} = 1$)
  and initial fluid state $(0, 1, 0, 0)$, and proves that the fluid-scaled process fails almost
  surely to converge uniformly on $[0, 1]$ to the fluid ODE solution of `\eqref{qDef}`–`\eqref{rlDef}`
  (its $b$-component has initial right-derivative $-1$ rather than $-(\delta_{\mathsf{B}} + \gamma) = -2$).
- **Resolution in formalization**: `SnapChannel`, `snapChannelRate`, `IsSnapQueueingPath`, and
  `snap_fluidLimit` in `Papers/arxiv_2605_15165/FluidModel.lean` include all ten transition
  channels of Figure 1 and lines 548–560, including exogenous arrivals at rate
  $\lambda$ and enrolled attrition at rate $\gamma B(t)$.

### 2. Extraneous Staffing Factor `c` in Redial-Congestion Threshold (`for-EAAMO.tex`, line 1108)

- **Compiled location**: Section 6, Corollary (*Directional comparative statics*, `for-EAAMO.tex`,
  lines 1107–1109), compared against Appendix E, Proposition `\ref{dECRprop}` (`for-EAAMO.tex`,
  lines 2142–2185).
- **Note**: Line 1108 states that endogenous congestion from redials ($\mathrm{EC}_{\mathsf{R}}$)
  increases in staffing $c$ and service rate $\mu$ when
  $$\theta_{\mathsf{A}}(1 - p_+)(\gamma + \delta_{\mathsf{B}}) > p_+ \gamma c (\theta_{\mathsf{S}} + \theta_{\mathsf{L}})$$
  and decreases otherwise. From Proposition `\ref{dECRprop}` (`for-EAAMO.tex`, lines 2150–2164),
  $$\frac{\partial \mathrm{EC}_{\mathsf{R}}}{\partial c} = \mu(1 - p_+) - \frac{\gamma \mu p_+ (\theta_{\mathsf{S}} + \theta_{\mathsf{L}})}{\theta_{\mathsf{A}}(\gamma + \delta_{\mathsf{B}})}, \qquad \frac{\partial \mathrm{EC}_{\mathsf{R}}}{\partial \mu} = c(1 - p_+) - \frac{\gamma c p_+ (\theta_{\mathsf{S}} + \theta_{\mathsf{L}})}{\theta_{\mathsf{A}}(\gamma + \delta_{\mathsf{B}})},$$
  in which $c$ factors out of $\partial \mathrm{EC}_{\mathsf{R}} / \partial \mu$ and does not appear
  at all in $\partial \mathrm{EC}_{\mathsf{R}} / \partial c$. The factor of $c$ on the right-hand
  side of line 1108 is extraneous; the exact sign threshold implied by Proposition `\ref{dECRprop}` is
  $$\theta_{\mathsf{A}}(1 - p_+)(\gamma + \delta_{\mathsf{B}}) > p_+ \gamma (\theta_{\mathsf{S}} + \theta_{\mathsf{L}}).$$
- **Formal counterexample**: `Papers.arxiv_2605_15165.exists_counterexample_unrepaired_ecr_condition`
  in `Papers/arxiv_2605_15165/ComparativeStatics.lean` exhibits strictly overloaded call center
  configurations with positive integer staffing levels ($c_1 = 3 < 4 = c_2$, $\lambda = 10$,
  $\mu_1 = 1 < 2 = \mu_2$, $p_+ = 1/2$, $\gamma = \delta_{\mathsf{B}} = \delta_{\mathsf{S}} = \delta_{\mathsf{L}} = \theta_{\mathsf{A}} = 1$,
  $\theta_{\mathsf{S}} = \theta_{\mathsf{L}} = 1/2$) for which the printed $c$-scaled inequality fails
  at both $c_1$ and $c_2$, yet `redialCongestion` strictly increases from $c_1$ to $c_2$ and from
  $\mu_1$ to $\mu_2$ with strictly positive partial derivatives in both $c$ and $\mu$.
- **Resolution in formalization**: `redialCongestion_deriv_signs`, `directional_comparative_statics`,
  `redialCongestion_monotoneOn`, and `directional_comparative_statics_monotoneOn` in
  `Papers/arxiv_2605_15165/ComparativeStatics.lean` establish the necessary and sufficient
  $c$-independent threshold $\theta_{\mathsf{A}}(1 - p_+)(\gamma + \delta_{\mathsf{B}}) > p_+ \gamma (\theta_{\mathsf{S}} + \theta_{\mathsf{L}})$.

## Source & Attribution

- **Title**: *Due Process on Hold: A Queueing Framework for Improving Access in SNAP*
- **Author(s)**: Andrew Daw, Chloe Pache, Angela Zhou
- **Copyright**: Copyright © 2026 Andrew Daw, Chloe Pache, Angela Zhou (retained under CC BY 4.0; source LaTeX template metadata `\copyrightyear{2018}`)
- **Source**: https://arxiv.org/abs/2605.15165 (`arXiv:2605.15165v1`); arXiv cs.CY / math.PR / stat.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.15165v1`. Mathematical definitions, statements, and proofs have been translated into Lean 4, and two minor typographical discrepancies in displayed equations are documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Mathematical Scope**:
  - Section 4 & Appendix C (`for-EAAMO.tex`, lines 471–836, 1275–1280): the ten-channel time-changed Poisson Markovian service network `(Q, B, R_S, R_L)`, Poisson thinning and competing-clock branching shares, global well-posedness and `[0, ∞)^4` positive invariance of the fluid ODE system `(q, b, r_S, r_L)`, the functional strong law of large numbers fluid limit (Proposition `fluidLimit`, proved from first principles via a general Banach-space Poisson-network FSLLN), general steady-state equilibrium existence and uniqueness across underloaded and overloaded regimes, transient and steady-state arrival rates, and the overloaded regime characterization (Corollary `overCor`).
  - Section 5 & Appendix E (`for-EAAMO.tex`, lines 875–1003, 1808–2222): all steady-state performance and utilization metrics (`proceduralDenialRate`, `meanWaitingCallers`, `meanWaitingTime`, `avgSpeedToAnswer`, `abandonmentFraction`, `redialCongestion`, `recertCongestion`, `utilization`, `impliedUtilization`), the seven-equation observable parameter-matching system, overloaded arrival-rate identities, representations in terms of procedural denials (Lemma `rateLemma`), and all twenty-four partial derivatives across $(\delta_{\mathsf{B}}, c, \mu, p_+)$ (Propositions `dPDprop`, `qNumWaitprop`, `dWaitprop`, `dASAprop`, `dECRprop`, `dECBprop`), proved both as interior `HasDerivAt` certificates and as boundary-inclusive `HasDerivWithinAt` certificates on the closed overloaded domains.
  - Section 6 (`for-EAAMO.tex`, lines 1064–1200): strict positivity of focal metrics in the strictly overloaded regime, interior and global order-monotonicity directional comparative statics, local elasticities and elasticity equivalences across $(c, \mu, p_+)$, bundled-lever cross-partial staffing-efficiency derivatives with respect to $(\mu, c)$ and $(\delta_{\mathsf{B}}, c)$, and concrete witnesses calibrated to Missouri DSS SNAP Call Center #2 parameters (`c = 52` overloaded and `c = 200` underloaded).
  - Empirical tables, VAR regression outputs, dashboard screenshots, and numerical curve plots in Section 5, Section 6, and Appendix D are empirical/visual artifacts rather than mathematical theorems; the analytical equations, parameter-matching identities, slope synergies, and calibrated Call Center #2 regime checks underlying Sections 5–6 are formalized in `SteadyState.lean`, `ComparativeStatics.lean`, and `Elasticities.lean`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2605_15165`)

- `Papers/arxiv_2605_15165.lean` — Top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2605_15165/FluidModel.lean` — Ten-channel SNAP stochastic queueing network (`SnapChannel`, `snapJumpVec`, `snapChannelRate`, `IsSnapQueueingPath`), Poisson thinning identities (`snap_thinning_split_identities`), global autonomous fluid flow and `[0, ∞)^4` invariance (`snapFluidFlow`, `isGlobalODESolutionIci_snapFluidFlow`, `eqOn_snapFluidFlow`, `snapFluidFlow_nonneg`), functional strong law fluid limit (`snap_fluidLimit`, `snap_fluidLimit_compact`, `exists_snap_fluidLimit_realization`), and counterexample for the attrition-omitted display equation (`exists_counterexample_literal_bDef_fluidLimit`).
- `Papers/arxiv_2605_15165/SteadyState.lean` — Fluid drift field (`snapFluidField`), equilibrium existence and uniqueness (`snapFluidField_eq_zero_iff_steadyState`), overloaded characterization (`overloaded_regime_characterization`), observable parameter-matching system (`overloaded_parameter_matching_system`), utilization bounds (`utilization_le_one`, `overloaded_utilization_eq_one_and_impliedUtilization_ge_one`), overloaded arrival rates (`overloaded_arrival_rates`), and procedural-denial representations (`overloaded_metrics_in_terms_of_pd`).
- `Papers/arxiv_2605_15165/SensitivityProps.lean` — Closed overloaded parameter sets (`overloadedDeltaBSet`, `overloadedStaffingSet`, `overloadedServiceSet`, `overloadedSuccessSet`) and interior/boundary partial derivatives for procedural denials, waiting callers, mean waiting time, average speed to answer, redial congestion, and recertification congestion.
- `Papers/arxiv_2605_15165/ComparativeStatics.lean` — Strict positivity of focal metrics (`overloaded_focal_metrics_pos`), underloaded regime characterization (`underloaded_focal_metrics_and_utilization`), directional comparative statics (`directional_comparative_statics`, `directional_comparative_statics_monotoneOn`), and counterexample to the `c`-scaled redial-congestion threshold (`exists_counterexample_unrepaired_ecr_condition`).
- `Papers/arxiv_2605_15165/Elasticities.lean` — Local elasticity operator (`localElasticity`), elasticity equivalences (`elasticity_equivalences`), bundled-lever cross-partial derivatives (`bundled_staffing_efficiency_proceduralDenialRate`), and calibrated Missouri DSS SNAP Call Center #2 witnesses (`missouri_dss_callCenter2_overloaded_witness`, `missouri_dss_callCenter2_underloaded_witness`, `exists_overloaded_ecr_increasing_and_decreasing_witnesses`).

### Supporting General Theory (`PaperLib`)

- `PaperLib/Probability/LevyProcess/UnitPoissonProcess.lean` — Unit-rate Poisson processes, infinite-product existence of mutually independent families (`ProbabilityTheory.exists_indepUnitPoissonFamily`), almost sure integer-valued paths, and scalar compact-uniform FSLLN (`ProbabilityTheory.IsUnitPoissonProcess.ae_tendstoUniformlyOn_scaled`).
- `PaperLib/Probability/Queueing/PoissonNetworkPath.lean` — Time-changed Poisson Markovian service network drift and sample-path equations (`ProbabilityTheory.poissonNetworkDrift`, `ProbabilityTheory.IsPoissonNetworkPath`) and non-explosive pathwise existence (`ProbabilityTheory.exists_isPoissonNetworkPath`, `ProbabilityTheory.ae_exists_isPoissonNetworkPath_scaled`).
- `PaperLib/Probability/Queueing/PoissonNetworkFluid.lean` — Global well-posedness of autonomous Lipschitz ODEs on `[0, ∞)` in Banach spaces (`ProbabilityTheory.globalAutonomousFlow`) and the Mandelbaum–Massey–Reiman functional strong law of large numbers for Poisson-driven service networks (`ProbabilityTheory.tendstoUniformlyOn_poissonNetwork_fluidLimit`).
