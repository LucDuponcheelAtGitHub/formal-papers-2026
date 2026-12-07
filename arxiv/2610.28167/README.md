# From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in Offshore Wind Farms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, mixed-integer linear programming formulation, and
rolling-horizon scheduling algorithm from Section 2 and Appendix A of Wang, Mieth, and Ezzat
(`arXiv:2610.28167v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Keyi Wang, Robert Mieth, and Ahmed Aziz Ezzat, *From Market Signals to Maintenance Decisions:
Grid-Informed Maintenance Optimization in Offshore Wind Farms* (`arXiv:2610.28167v1`,
compiled source `IISE_Transactions_Latex_Template.tex`).

### 1. Support-Domain Condition in Proposition 1 (`prop:aware_vs_blind`)

- **Compiled location**: Section 2.1, Proposition 1 (`\label{prop:aware_vs_blind}`, Equation
  `\label{eq:aware_vs_blind}`, `IISE_Transactions_Latex_Template.tex`, lines 536–556), and
  Appendix A (`\label{app:proof_aware_blind}`, lines 1417–1429).
- **Note**: Proposition 1 assumes that for any $c_2 > c_1$, the likelihood ratio
  $v \mapsto f_{V \mid C}(v \mid c_2) / f_{V \mid C}(v \mid c_1)$ is nonincreasing in $v$ *over the
  support of $f_{V \mid C}(\cdot \mid c_1)$*. Restricting this monotonicity requirement solely to
  the support of $f_{V \mid C}(\cdot \mid c_1)$ leaves values of $v$ outside that support
  unconstrained; in particular, $f_{V \mid C}(\cdot \mid c_2)$ can place probability mass strictly
  above the support of $f_{V \mid C}(\cdot \mid c_1)$, violating the cross-multiplication step used
  in Appendix A (lines 1419–1429),
  $$f_{V \mid C}(v_2 \mid c_2)\, f_{V \mid C}(v_1 \mid c_1)
    \le f_{V \mid C}(v_1 \mid c_2)\, f_{V \mid C}(v_2 \mid c_1)
    \qquad (c_1 \le c_2,\; v_1 \le v_2).$$
- **Compiling counterexample**: Formalized in `Papers/arxiv_2610_28167/Counterexample.lean`
  (`Papers.arxiv_2610_28167.not_expected_loss_informed_le_blind_of_support_ratio`). Consider
  $N_{\mathcal{D}} = 2$ i.i.d. days, $P^{\mathrm{nom}} = 1$, $\Delta G = 1/2$, marginal curtailment
  density $f_C(c) = \frac{32}{15}(1 - c)\mathbf{1}_{[0, 3/4]}(c)$, and conditional revenue density
  $$f_{V \mid C}(v \mid c) =
    \begin{cases}
      2\,\mathbf{1}_{[1, 3/2]}(v) & \text{if } c < 1/2, \\
      \mathbf{1}_{[2, 3]}(v) & \text{if } c \ge 1/2,
    \end{cases}$$
  with $K_d = V_d / (1 - C_d) \in [1, 12]$. All standing assumptions $\mathcal{A}1$–$\mathcal{A}3$
  hold, $f_C$ and $f_{V \mid C}(\cdot \mid c)$ are genuine probability densities with unit
  integrals, and for every $c_1 \le c_2$, the ratio $f_{V \mid C}(v \mid c_2) / f_{V \mid C}(v \mid
  c_1)$ is constant ($1$ or $0$), hence nonincreasing, on both $\{v : f_{V \mid C}(v \mid c_1) > 0\}$
  and its topological closure. Yet exact computation (`ce_expected_loss_blind`,
  `ce_expected_loss_informed`) yields
  $$\mathbb{E}[\Delta V^{\mathrm{B}}] = \frac{1}{3} = \frac{75}{225}
    < \frac{86}{225} = \mathbb{E}[\Delta V^{\mathrm{I}}],$$
  refuting $\mathbb{E}[\Delta V^{\mathrm{I}}] \le \mathbb{E}[\Delta V^{\mathrm{B}}]$ under the
  literal support-restricted ratio condition.
- **Formalization**: Replace the support-restricted ratio hypothesis with the cross-product reverse
  monotone likelihood ratio condition (`ProbabilityTheory.IsLikelihoodRatioDominated (fun v ↦ fVC v
  c₂) (fun v ↦ fVC v c₁)` for $c_1 \le c_2$ in $[0, 1]$), which matches the inequality applied in
  Appendix A (lines 1419–1429) without requiring division by zero and remains valid for shifting
  supports (such as $V \mid (C = c)$ supported on $(0, (1 - c) K_{\max})$). Proved in
  `Papers/arxiv_2610_28167/GridInformationValue.lean` as
  `Papers.arxiv_2610_28167.expected_loss_informed_le_blind`, together with the common-support
  ratio corollary `Papers.arxiv_2610_28167.expected_loss_informed_le_blind_of_antitoneOn_div`
  recovering the ratio phrasing when all conditional densities $f_{V \mid C}(\cdot \mid c)$ share a
  common support set $S$.

## Source & Attribution

- **Title**: *From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in Offshore Wind Farms*
- **Author(s)**: Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat
- **Copyright**: Copyright © 2026 Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28167 (`arXiv:2610.28167v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with no `sorry`, no custom axioms, and no external axiomatized theorems.
- **Formalized mathematical scope**: Section 2.1 (stylized single-turbine setting, Equations (1)–(2),
  and Proposition 1), Appendix A (complete proof of Proposition 1 via loss-fraction factorization,
  Bayes-rule likelihood-ratio reversal, conditional first-order stochastic dominance, and
  independence conditioning), Section 2.2 (the full GIMS MILP objective, constraints, farm-grid
  generation bounds, curtailment absorption, and big-$M$ optimality properties), and Section 2.3
  (Algorithm 1 rolling-horizon windows, turbine health transition, and schedule concatenation).
- **Statement discrepancy repaired**: The literal statement of Proposition 1 (`prop:aware_vs_blind`)
  restricts likelihood-ratio monotonicity solely to the support of $f_{V \mid C}(\cdot \mid c_1)$,
  which admits a counterexample when $f_{V \mid C}(\cdot \mid c_2)$ places mass strictly above that
  support. See `## Formalization Notes` for the exact details, the compiling counterexample in
  `Counterexample.lean`, and the sharp cross-product (`IsLikelihoodRatioDominated`) and
  common-support ratio repairs proved in `GridInformationValue.lean`.
- **Availability constraint boundary**: In Equations (25)–(26) of Section 2.2 (`eq:availabilitys`,
  `eq:availability2s`), the ratios $(24 - \tilde{t})/(24 - t)$ and
  $(N_{\mathcal{D}} - \tilde{d})/(N_{\mathcal{D}} - d)$ are guarded to $t < 24$ and
  $d < N_{\mathcal{D}}$ in `GimsFeasible` to avoid zero denominators at the terminal period.
- **Outside formal proof scope**: Sections 3 and 4 report empirical case studies (NYSERDA met-ocean
  measurements, PJM 7-zone market simulations, exponential/Poisson synthetic degradation tuning, and
  Python/Gurobi solver benchmarks on 5-turbine and 50-turbine test cases), which are numerical
  evaluations rather than mathematical theorems.

## Module Overview

- `Papers/arxiv_2610_28167.lean`: Umbrella entry point exporting all modules below.
- `Papers/arxiv_2610_28167/StylizedModel.lean`: Section 2.1 Equations (1)–(2) (`postCurtailedGen`,
  `dailyRevenue`, `maintenanceLoss`, `maintenanceLoss_eq_posPart`), Appendix A loss fraction $q(c)$
  (`lossFraction`, `maintenanceLoss_eq_dailyRevenue_mul_lossFraction`, `hasDerivAt_lossFraction`,
  `antitone_lossFraction`), canonical measurable minimum-revenue day selector (`minRevenueDay`,
  `measurable_minRevenueDay`), and conditional expected maintenance loss (`condExpectedLoss`).
- `Papers/arxiv_2610_28167/GridInformationValue.lean`: Complete Appendix A proof chain
  (`isLikelihoodRatioDominated_condPDF_of_revMLR`, `isStochasticallyDominated_condPDF_of_revMLR`,
  `condDensityCDF_mono_of_revMLR`, `integral_lossFraction_condPDF_mono`, `condExpectedLoss_monoOn`,
  `expected_loss_blind_eq_single_day`, `condExp_maintenanceLoss_single_ae_eq`,
  `condExp_maintenanceLoss_informed_ae_eq`, `expected_loss_informed_eq_integral_orderStatistic`),
  amended Proposition 1 (`expected_loss_informed_le_blind`), common-support ratio corollary
  (`expected_loss_informed_le_blind_of_antitoneOn_div`), canonical selector specialization
  (`expected_loss_minRevenueDay_le_fixedDay`), and a non-degenerate two-day joint satisfiability
  witness (`exists_nontrivial_gridInfo_witness`).
- `Papers/arxiv_2610_28167/Counterexample.lean`: Explicit two-day probability space and bivariate
  density (`ceFC`, `ceFVC`, `ceProb`, `ceC`, `ceK`) satisfying all standing assumptions
  $\mathcal{A}1$–$\mathcal{A}3$ and support-restricted likelihood-ratio antitonicity while giving
  $\mathbb{E}[\Delta V^{\mathrm{B}}] = 1/3 < 86/225 = \mathbb{E}[\Delta V^{\mathrm{I}}]$
  (`not_expected_loss_informed_le_blind_of_support_ratio`).
- `Papers/arxiv_2610_28167/OptimizationModel.lean`: Section 2.2 GIMS MILP (`GimsProblem`,
  `GimsSchedule`, `sthProfit`, `lthProfit`, `totalProfit`, `GimsFeasible`), farm-grid effective
  generation bounds and curtailment absorption (`sth_effective_generation_bound`,
  `lth_effective_generation_bound`, `curtailment_absorbs_outage_sth`,
  `sth_outage_cap_loss_eq_posPart`), big-$M$ optimality properties
  (`unfinished_zero_optimal_of_remTime_zero`, `vesselSth_zero_optimal_of_no_sth_maint`,
  `vesselLth_zero_optimal_of_no_lth_maint`), Section 2.3 Algorithm 1 (`sthWindow`, `lthWindow`,
  `TurbineHealth`, `gimsTurbineUpdate`, `gimsRollingRun`), and concrete two-turbine positive and
  negative feasibility benchmarks (`exists_feasible_gimsSchedule`,
  `not_feasible_gimsSchedule_unscheduled`).
