# Constructing Deployment Scenarios for Reserve Deliverability via Adaptive Robust Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Guillaume Van Caelenberg, Akylas Stratigakos, and Elina Spyrou,
*"Constructing Deployment Scenarios for Reserve Deliverability via Adaptive Robust Optimization"*
(`arXiv:2603.16752v3`).

## Formalization Notes

The notes below record the three mathematical discrepancies identified during the formalization of
Guillaume Van Caelenberg, Akylas Stratigakos, and Elina Spyrou, *"Constructing Deployment Scenarios
for Reserve Deliverability via Adaptive Robust Optimization"*, `arXiv:2603.16752v3`
(`main.tex`), together with their compiling Lean 4 counterexamples and repaired formalizations,
plus notes on componentwise violation penalties and the illustrative 5-bus parameterization.

---

### 1. Bounded Equality Dual Multiplier in the Inner Real-Time Problem (Eq. (10) and Algorithm 2)

#### Source Location
`main.tex` (`arXiv:2603.16752v3`), Section III-C, Eq. (10) (specifically Eq. (10c)) and Algorithm 2
(line 3), referencing the unnumbered compact real-time recourse display (`align*`) in Section II-B
and the real-time power-balance constraint Eq. (3b).

#### Note
In the unnumbered compact second-stage real-time recourse formulation (`align*`) in Section II-B,
the real-time active power balance equality Eq. (3b),
$\mathbf{1}^\top \mathbf{p}^{\mathrm{rec}} = \mathbf{1}^\top \boldsymbol{\xi}_0$, is represented
as two opposite linear inequalities whose corresponding entries in the slack vector
$\mathbf{s} = (\mathbf{0}, \mathbf{g}^+, \mathbf{g}^-, \boldsymbol{\ell}^+, \boldsymbol{\ell}^-)$
are zero. In the inner dual maximization Eq. (10), constraint Eq. (10c) and Algorithm 2 (line 3)
write the dual bounds uniformly as $\mathbf{0} \le \boldsymbol{\pi} \le \mathbf{c}^{\mathrm{viol}}$
(note that `main.tex` includes a footnote on Eq. (10c) acknowledging that this upper bound should be
omitted for the dual variable corresponding to Eq. (3b) because it is an equality constraint with no
feasibility slack, though Algorithm 2 line 3 still displays $\mathbf{0} \le \boldsymbol{\pi} \le
\mathbf{c}^{\mathrm{viol}}$).

While the multipliers associated with the slack-bearing reserve and transmission-flow constraints are
bounded above componentwise by $\mathbf{c}^{\mathrm{viol}}$ (`violPenaltyGenUp`, `violPenaltyGenDown`,
`violPenaltyLineUp`, `violPenaltyLineDown`) via dual feasibility with respect to $\mathbf{s} \ge
\mathbf{0}$, the two opposite inequality multipliers $\pi_{\mathrm{eq}}^+, \pi_{\mathrm{eq}}^- \ge 0$
for the equality power-balance constraint Eq. (3b) have zero columns in the slack matrix and
therefore carry no upper bound $\mathbf{c}^{\mathrm{viol}}$. Their difference $\pi_{\mathrm{bal}} =
\pi_{\mathrm{eq}}^- - \pi_{\mathrm{eq}}^+ \in \mathbb{R}$ (`DualMultipliers.balanceDual`) is
sign-unrestricted and unbounded a priori in $\mathbb{R}$ (bounded indirectly by
$(\sum_\ell |(\mathbf{M}\mathbf{A})_{\ell, g}| + 1) c_{\max}^{\mathrm{viol}}$ through dual
stationarity when $\mathcal{G} \neq \emptyset$). Enforcing $|\pi_{\mathrm{bal}}| \le c^{\mathrm{viol}}$
(when $\mathbf{c}^{\mathrm{viol}} = c^{\mathrm{viol}} \mathbf{1}$) produces a strict duality gap
whenever the marginal penalty of aggregate forecast error exceeds $c^{\mathrm{viol}}$.

#### Counterexample and Formalization
- **Counterexample (`erratum_adm_inner_strict_duality_gap` in
  `Papers/arxiv_2603_16752/ErrataWitnesses.lean`)**: Constructs a KCL-consistent, day-ahead feasible
  3-bus radial grid (`radial3Grid`, `radial3Inc`, `radial3Forecast`, `radial3Schedule`) with uniform
  componentwise violation penalty `1000` (`violPenaltyGenUp = violPenaltyGenDown = violPenaltyLineUp =
  violPenaltyLineDown = fun _ ↦ 1000`) and forecast error `radial3Error = ![1, 0, 0] ∈ uncertaintySet
  radial3Forecast`. The true second-stage recourse value is `rtValue radial3Grid radial3Forecast
  radial3Schedule radial3Error = 2000`, whereas every dual-feasible multiplier `π` satisfying
  `|π.balanceDual| ≤ 1000` has `rtDualObj radial3Grid radial3Forecast radial3Schedule radial3Error
  π ≤ 1000`.
- **Repaired Formalization (`DualMultipliers`, `IsRtDualFeasible`, `rt_weak_duality`,
  `exists_isRtOptimal_and_isRtDualOptimal`, `rtValue_eq_sSup_rtDualObj` in
  `Papers/arxiv_2603_16752/AdaptiveRobustReformulation.lean` and `PowerGrid` in
  `Papers/arxiv_2603_16752/NetworkFramework.lean`)**: Models $\mathbf{c}^{\mathrm{viol}}$ via the
  four componentwise penalty vectors `violPenaltyGenUp`, `violPenaltyGenDown`, `violPenaltyLineUp`,
  `violPenaltyLineDown`, and models `balanceDual : ℝ` as sign-unrestricted and unbounded above by
  $\mathbf{c}^{\mathrm{viol}}$, matching the footnote caveat on Eq. (10c) and recovering exact
  strong LP duality.

---

### 2. Single-Vertex Closed-Form Rule for ADM Box Initialization (Eq. (11))

#### Source Location
`main.tex` (`arXiv:2603.16752v3`), Section III-C, Eq. (11) and the accompanying closed-form vertex
rule.

#### Note
For a fixed line $\ell$ and day-ahead flow $\dot{f}_\ell^e$, maximizing the convex function
$\boldsymbol{\xi} \mapsto |\dot{f}_\ell^e - \mathbf{M}_\ell \boldsymbol{\xi}|$ over the box
$\mathcal{U}^{\mathrm{box}} = [\underline{\boldsymbol{\xi}}, \overline{\boldsymbol{\xi}}]$ equals
$$\max\Big(\dot{f}_\ell^e - \min_{\boldsymbol{\xi} \in \mathcal{U}^{\mathrm{box}}} \mathbf{M}_\ell
\boldsymbol{\xi},\; \max_{\boldsymbol{\xi} \in \mathcal{U}^{\mathrm{box}}} \mathbf{M}_\ell
\boldsymbol{\xi} - \dot{f}_\ell^e\Big),$$
which is attained by evaluating the two extreme box vertices `initVertexPos` (minimizing
$\mathbf{M}_\ell \boldsymbol{\xi}$) and `initVertexNeg` (maximizing $\mathbf{M}_\ell
\boldsymbol{\xi}$). The prose following Eq. (11) instead specifies a single vertex `initVertexPaper`
choosing $\overline{\xi}_j$ when $\mathrm{sign}(\dot{f}_\ell^e) M_{\ell, j} < 0$ and
$\underline{\xi}_j$ otherwise. For $\dot{f}_\ell^e \neq 0$, this single-vertex choice attains the
box maximum if and only if $\mathbf{M}_\ell \boldsymbol{\xi}$ is constant on
$\mathcal{U}^{\mathrm{box}}$ or $\dot{f}_\ell^e$ lies on the same side of the box-midpoint flow as
of $0$; on asymmetric boxes where $\dot{f}_\ell^e$ lies on the opposite side of the box-midpoint
flow, the opposite vertex achieves a strictly larger value.

#### Counterexample and Formalization
- **Counterexample (`erratum_init_vertex_suboptimal` in
  `Papers/arxiv_2603_16752/ErrataWitnesses.lean`; see also `exists_counterexample_initVertexPaper`
  in `Papers/arxiv_2603_16752/DeploymentAlgorithms.lean`)**: Constructs a KCL-consistent, day-ahead
  feasible 2-bus grid (`twoBusInitGrid`, `twoBusInitInc`, `twoBusInitForecast`,
  `twoBusInitSchedule`) with $\dot{f}_0^e = 1$ and $\mathcal{U}^{\mathrm{box}} = [0, 0] \times
  [-4, 0]$. Both `initVertexPaper` and `initVertexNeg` belong to `uncertaintyBox
  twoBusInitForecast`, with `|daFlow - (ptdf *ᵥ initVertexPaper) 0| = |1 - 0| = 1`, whereas
  `|daFlow - (ptdf *ᵥ initVertexNeg) 0| = |1 - 4| = 3`.
- **Repaired Formalization (`initVertexPos`, `initVertexNeg`, `abs_flow_sub_le_max_initVertices`,
  `initVertexPaper_optimal_of_midpoint`, `initVertexPaper_optimal_iff_of_ne_zero` in
  `Papers/arxiv_2603_16752/DeploymentAlgorithms.lean`)**: Proves the tight two-vertex maximum bound
  over `initVertexPos` and `initVertexNeg` and characterizes exact optimality of the single-vertex
  rule.

---

### 3. Non-Strict Termination Guard in the CCG Loop (Algorithm 1)

#### Source Location
`main.tex` (`arXiv:2603.16752v3`), Section III-C, Algorithm 1 (`while` condition
$\texttt{UB} - \texttt{LB} \ge 0$ in line 2 and conditional update `if`
$\tilde{Q}(\dot{\mathbf{x}}_j) > 0$ in lines 6–8).

#### Note
When the unconstrained day-ahead schedule (obtained on $\mathcal{S}_0 = \emptyset$ with master
epigraph $\eta_0 = 0$) already incurs zero real-time violation across $\mathcal{U}$ ($Q(\dot{\mathbf{x}}_0)
= 0$), the first iteration sets $\texttt{LB} = 0$ and $\texttt{UB} = 0$. Because the conditional
update adds a scenario and increments $j \leftarrow j + 1$ only when $\tilde{Q}(\dot{\mathbf{x}}_j) >
0$, neither $\mathcal{S}_j$ nor $j$ changes; however, the loop guard tests the non-strict
inequality $\texttt{UB} - \texttt{LB} \ge 0$ (which holds as $0 - 0 \ge 0$), leaving the algorithm in
an infinite stationary loop at $(\mathcal{S}, \texttt{LB}, \texttt{UB}, j) = (\emptyset, 0, 0, 0)$
for any iteration bound $M \ge 0$. Replacing the guard with the strict inequality $\texttt{UB} >
\texttt{LB}$ (terminating when $\texttt{UB} \le \texttt{LB}$) exits immediately at global ARO
optimality.

#### Counterexample and Formalization
- **Counterexample (`erratum_ccg_literal_nontermination` in
  `Papers/arxiv_2603_16752/ErrataWitnesses.lean`)**: Constructs a KCL-consistent, day-ahead feasible
  2-bus grid (`twoBusZeroGrid`, `twoBusZeroInc`, `twoBusZeroForecast`, `twoBusZeroSchedule`) where
  `twoBusZeroSchedule` is day-ahead optimal with optimal master epigraph value `0` on `∅` and
  `worstCaseRtValue = 0`. Using `ccgStepLiteral_fixed_point_at_zero`, it proves that for every
  `maxIter : ℕ` and step count `n : ℕ`, iterating `ccgStepLiteral` `n` times from `⟨∅, 0, 0, 0⟩`
  leaves the state equal to `⟨∅, 0, 0, 0⟩` with `ub - lb ≥ 0 ∧ iter ≤ maxIter`, while
  `exists_ccgRun` + `ccg_finite_termination` terminates finitely with `IsAroOptimal`.
- **Repaired Formalization (`CcgRun`, `exists_ccgRun`, `ccg_optimal_of_worstCase_le_eta`,
  `ccg_finite_termination` in `Papers/arxiv_2603_16752/DeploymentAlgorithms.lean`)**: Uses the
  strict-gap update condition `eta j < worstCaseRtValue grid fc (x j)` and proves finite
  termination within $|\mathrm{ext}(\mathcal{U})|$ iterations at global ARO optimality.

## Source & Attribution

- **Title**: *Constructing Deployment Scenarios for Reserve Deliverability via Adaptive Robust Optimization*
- **Author(s)**: Guillaume Van Caelenberg, Akylas Stratigakos, Elina Spyrou
- **Copyright**: Copyright © 2026 Guillaume Van Caelenberg, Akylas Stratigakos, Elina Spyrou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16752 (`arXiv:2603.16752v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical model, analytical duality and regularity theorems,
deployment scenario generation algorithms, and network reserve deliverability theory from
Sections II–III and Sections IV-A–IV-C of `arXiv:2603.16752v3`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and no custom axioms:

- **Sections II-A–II-B (Operating Framework & ARO Reformulation)**: Empirical quantile reserve
  requirements $\hat{\rho}^+, \hat{\rho}^-$ (Eq. (1)), day-ahead (DA) scheduling polyhedron
  compactness and existence of optimal schedules (Eq. (2)), second-stage real-time (RT) recourse
  with unconditional complete recourse and componentwise violation penalties $\mathbf{c}^{\mathrm{viol}}$
  (Eq. (3)), compact matrix representation, polyhedral uncertainty set
  $\mathcal{U} = \mathcal{U}_\alpha^{\mathrm{agg}} \cap \mathcal{U}^{\mathrm{box}}$ (Eqs. (6)–(7)),
  repaired second-stage LP strong duality (Eq. (10)), convexity and global Lipschitz continuity of the
  recourse value function $Q_{\mathrm{in}}(\mathbf{x}, \boldsymbol{\xi})$, Bauer extreme-point
  attainment of worst-case penalty $Q(\mathbf{x})$ (Eq. (9)), and exact equivalence between the
  two-stage ARO problem (Eq. (4)) and its finite vertex master reformulation (Eq. (5)).
- **Sections III-B–III-C (Deployment Scenario Construction & Solution Algorithms)**: Nodal
  marginal-quantile allocation factors $e_j^+, e_j^-$ (Eq. (8)) and Euclidean metric projection onto
  $\mathcal{U}$ yielding extreme deployment scenarios $\boldsymbol{\xi}^+, \boldsymbol{\xi}^-$,
  repaired two-vertex box maximization for Alternating Direction Method (ADM) initialization
  (Eq. (11)), unconditional ADM monotone ascent, limit convergence, coordinatewise KKT / normal-cone
  stationarity, and multi-start dominance over extreme deployment scenarios (Algorithm 2), together
  with finite termination of Column-and-Constraint Generation (CCG) at global ARO optimality
  (Algorithm 1).
- **Sections IV-A–IV-C (Network Deliverability & Illustrative Benchmarks)**: General cut-set
  reserve deliverability slack lower bound, congestion-driven reserve undeliverability under cut
  bottlenecks, deliverability restoration via transmission headroom or local nodal reserves, exact
  stylized modified IEEE 5-bus DC-OPF benchmark (`5bus.tex`, whose external numerical generator/line
  tables and 1,000-sample Gaussian draws are referenced externally via Mieth and Poor (2024); the
  formalization verifies exact `1 / 11` PTDF entries, cost ordering with most expensive generator at
  bus 3 and cheapest at bus 5, global DA optimality and congestion undeliverability of `DSW`, and
  zero-violation global ARO optimality of `CCG` with unchanged DA energy dispatch), and a two-bus
  witness showing how DA energy-dispatch curtailment creates recourse transmission headroom
  $f^{\max} - \dot{f}^e$.

### Explicit Scope Boundaries

1. **Empirical RTS-GMLC 2019 Simulation & External Monte Carlo Tables (Sections IV-B–IV-C)**: The
   large-scale annual numerical benchmark on the 73-bus, 120-line RTS-GMLC 2019 system (500
   probabilistic forecast scenarios across 8,760 hourly periods) and the 1,000 Gaussian Monte Carlo
   draws in Section IV-B are not executed in Lean; external IEEE 5-bus parameter tables from
   Mieth and Poor (2024) are represented via the exact stylized rational instance `fiveBusGrid` /
   `fiveBusForecast` preserving the paper's topology, cost ordering, and `DSW` vs. `CCG` optimality
   separation. The qualitative mechanism highlighted in Section IV-C—DA energy curtailment expanding
   recourse transmission headroom—is captured analytically by the cut-set deliverability theorems
   (`cut_slack_lower_bound`, `deliverable_of_headroom_and_local_reserve`) and verified concretely
   on `curtailment_eliminates_rt_violation`.
2. **Exact Worst-Case Oracle in CCG vs. Unconditional ADM Guarantees**: Finite convergence to global
   two-stage ARO optimality (`ccg_finite_termination`) assumes an exact worst-case extreme-point
   oracle at each CCG iteration (`CcgRun.xiWc_ext`, `CcgRun.xiWc_max`). In contrast, monotone
   ascent (`admLb_le_admUb`, `admUb_le_admLb_succ`), limit convergence (`adm_tendsto_limit`),
   coordinatewise KKT stationarity (`adm_coordinatewise_max_of_eq`,
   `adm_variational_stationarity_of_eq`), and multi-start dominance over extreme deployment scenarios
   (`multiStartAdm_dominates_ext`) are proved unconditionally for the heuristic ADM inner solver.

## Module Overview

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_16752/NetworkFramework.lean` | II-A, II-B | `PowerGrid` (with componentwise $\mathbf{c}^{\mathrm{viol}}$), `DemandForecast`, `DayAheadSchedule`, `RealTimeRecourse`, empirical quantiles, DA compactness & optimality, RT complete recourse, compact matrix form |
| `Papers/arxiv_2603_16752/AdaptiveRobustReformulation.lean` | II-B, III-A, III-C | `uncertaintySet`, repaired `DualMultipliers` & strong LP duality, `rtValue` convexity & Lipschitz continuity, extreme-point attainment, ARO–master equivalence |
| `Papers/arxiv_2603_16752/DeploymentAlgorithms.lean` | III-B, III-C | `extScenarios` via Euclidean projection, two-vertex box initialization, `AdmRun` convergence/stationarity/dominance, `CcgRun` finite termination |
| `Papers/arxiv_2603_16752/NetworkDeliverability.lean` | II-A, IV-B, IV-C | `IsKclConsistentPTDF`, `cut_slack_lower_bound`, `undeliverable_of_cut_bottleneck`, 5-bus benchmark (`fiveBusGrid`, `isDaOptimal_fiveBusDswSchedule`, `isAroOptimal_fiveBusCcgSchedule`), 2-bus curtailment headroom witness |
| `Papers/arxiv_2603_16752/ErrataWitnesses.lean` | III-C, IV-B | Compiling KCL-consistent, DA-feasible counterexamples for the 3 formalization notes and 5-bus joint inhabitation certificate |

## Main Declarations

- **Core Model & Recourse (`NetworkFramework.lean`)**: `PowerGrid`, `DemandForecast`,
  `DayAheadSchedule`, `RealTimeRecourse`, `reqResUp`, `reqResDown`, `reqResDown_le_reqResUp`,
  `IsDaFeasible`, `IsDaOptimal`, `isCompact_daFeasibleVecSet`, `exists_isDaOptimal_of_nonempty`,
  `IsRtFeasible`, `IsRtOptimal`, `complete_recourse_nonempty`, `isRtFeasible_iff_compactMatrix`.
- **Uncertainty Set, Strong Duality & ARO Reformulation (`AdaptiveRobustReformulation.lean`)**:
  `uncertaintyAgg`, `uncertaintyBox`, `uncertaintySet`, `uncertaintySet_nonempty`,
  `isCompact_uncertaintySet`, `finite_extremePoints_uncertaintySet`, `DualMultipliers`,
  `IsRtDualFeasible`, `rtDualObj`, `rt_weak_duality`, `exists_isRtOptimal_and_isRtDualOptimal`,
  `rtValue`, `rtValue_eq_sSup_rtDualObj`, `convexOn_rtValue`, `lipschitzWith_rtValue`,
  `worstCaseRtValue`, `exists_mem_extremePoints_uncertaintySet_isGreatest`, `IsMasterFeasible`,
  `IsMasterOptimal`, `IsAroFeasible`, `IsAroOptimal`, `isAroOptimal_iff_isMasterOptimal`,
  `aroValue_eq_masterValue`, `zero_violation_everywhere_of_master_zero`.
- **Deployment Scenarios, ADM & CCG (`DeploymentAlgorithms.lean`)**: `allocFactorUp`,
  `allocFactorDown`, `projectOntoUncertaintySet`, `extScenarioUp`, `extScenarioDown`,
  `extScenarios`, `initVertexPos`, `initVertexNeg`, `initVertexPaper`,
  `abs_flow_sub_le_max_initVertices`, `initVertexPaper_optimal_iff_of_ne_zero`, `AdmRun`,
  `exists_admRun`, `admLb_le_admUb`, `admUb_le_admLb_succ`, `adm_tendsto_limit`,
  `adm_coordinatewise_max_of_eq`, `adm_variational_stationarity_of_eq`,
  `multiStartAdm_dominates_ext`, `CcgState`, `ccgStepLiteral`, `ccgStepLiteral_fixed_point_at_zero`,
  `CcgRun`, `exists_isMasterOptimal_of_daNonempty`, `exists_ccgRun`, `ccg_lower_bound`,
  `ccg_upper_bound`, `ccg_optimal_of_worstCase_le_eta`, `ccg_finite_termination`.
- **Network Deliverability & Benchmarks (`NetworkDeliverability.lean`)**: `LineIncidence`,
  `IsKclConsistentPTDF`, `isKclConsistentPTDF_of_slackReducedPTDF`, `IsGenAtBus`, `cutHeadroom`,
  `cutSlack`, `cut_slack_lower_bound`, `undeliverable_of_cut_bottleneck`,
  `deliverable_of_headroom_and_local_reserve`, `deliverable_of_nodal_reserve`, `fiveBusGrid`,
  `fiveBusPtdf_eq_slackReducedPTDF`, `isKclConsistentPTDF_fiveBus`, `isDaOptimal_fiveBusDswSchedule`,
  `fiveBusDswSchedule_undeliverable`, `worstCaseRtValue_fiveBusCcgSchedule`,
  `isAroOptimal_fiveBusCcgSchedule`, `curtailment_eliminates_rt_violation`.
- **Formalization Notes Witnesses & Joint Inhabitation (`ErrataWitnesses.lean`)**:
  `erratum_adm_inner_strict_duality_gap`, `erratum_init_vertex_suboptimal`,
  `erratum_ccg_literal_nontermination`, `intended_domain_joint_inhabitation`.
