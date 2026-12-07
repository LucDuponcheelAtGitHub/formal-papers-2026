# A Discrete-Time Model of the Academic Pipeline in Mathematical Sciences with Constrained Hiring in the United States (`arXiv:2602.12188v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Oluwatosin Babasola, Olayemi Adeyemi, Ron Buckmire, Daozhou Gao,
Maila Hallare, Olaniyi Iyiola, Deanna Needell, Chad M. Topaz, and Andrés R. Vindas-Meléndez**,
*A Discrete-Time Model of the Academic Pipeline in Mathematical Sciences with Constrained Hiring
in the United States* (`arXiv:2602.12188v1`).

## Source & Attribution

- **Title**: *A Discrete-Time Model of the Academic Pipeline in Mathematical Sciences with
  Constrained Hiring in the United States*
- **Authors**: Oluwatosin Babasola, Olayemi Adeyemi, Ron Buckmire, Daozhou Gao, Maila Hallare,
  Olaniyi Iyiola, Deanna Needell, Chad M. Topaz, and Andrés R. Vindas-Meléndez
- **Copyright**: Copyright © 2026 Oluwatosin Babasola, Olayemi Adeyemi, Ron Buckmire, Daozhou Gao,
  Maila Hallare, Olaniyi Iyiola, Deanna Needell, Chad M. Topaz, and Andrés R. Vindas-Meléndez,
  retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2602.12188 (`arXiv:2602.12188v1`, 12 February 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind
  pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_12188/`,
  `Papers/arxiv_2602_12188.lean`, and `README.md` constitute an AI-generated Lean 4
  formalization adapted from the source preprint `arXiv:2602.12188v1`, translating and proving its
  mathematical definitions, equations, and analytical results in Lean 4. No endorsement by or
  affiliation with the original authors, their institutions, or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, model recurrences, observation and stock-reconstruction equations, analytical
theorems, vacancy-limited regime properties, comparative statics, and baseline calibration
benchmarks in `arXiv:2602.12188v1` are formalized inside `namespace Papers.arxiv_2602_12188` and
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` declarations, zero megatheorem axioms, and zero conditional open-conjecture hypotheses.

- **Analytical core formalized**:
  - Four-stage stock–flow state space $(U_t, G_t, P_t, F_t) \in \mathbb{R}^4$, continuous linear
    equivalence onto `EuclideanSpace ℝ (Fin 4)`, nonnegative feasible orthant $\Omega$, and
    unconstrained recurrence.
  - Vacancy-limited hiring supply, Beverton–Holt postdoctoral competition intensity $p^{PF}(F_t)$,
    piecewise-linear graduate capacity truncation $p^{UG}(G_t)$, vacancy-capped hires
    $H_t = \min\{V_t, C_t^{\mathrm{dir}} + C_t^{\mathrm{post}}\}$, proportional postdoctoral pool
    allocation $H_t^{\mathrm{post}}$, and downstream $(P_t, F_t)$ state updates.
  - Degree observation equations, empirical graduate degree share estimators
    $r_M, r_D$, latent undergraduate and graduate stock reconstruction, internal degree-flow consistency, and exact invariance of
    downstream vacancy-limited dynamics under positive variations in $g^G$.
  - Theorem 1 (`\label{thm:positivity}` — positivity and forward invariance of $\Omega$), Theorem 2
    (`\label{thm:boundedness}` — trajectory boundedness under bounded inflow and positive stage
    exit), and Theorem 3 (`\label{thm:accumulation}` — necessary and sufficient one-step
    postdoctoral and faculty accumulation conditions), together with boundary sharpness witnesses.
  - Analytical downstream properties for the vacancy-limited regime: forward positivity of
    `downstreamFeasible`, unconditional faculty non-expansion ($F_{t+1} \le F_t \le F_0$),
    boundedness in `EuclideanSpace ℝ (Fin 2)`, exact agreement with unconstrained dynamics in the
    unsaturated regime, frozen faculty stock and strict postdoctoral rationing in the
    oversubscribed regime, one-for-one shift of unhired postdoctoral candidates into postdoctoral
    accumulation, single-parameter comparative statics, and joint baseline calibration benchmarks.
- **Empirical data plots and numerical simulations**: Historical NCES time-series plots, Monte
  Carlo partial rank correlation coefficient (PRCC) bar charts, and numerical trajectory/heatmap
  figures in Sections 2.4.4, 2.5, and 3 are empirical visualizations rather than formal theorems;
  their underlying deterministic identities, regime dichotomies, and parameter monotonicities are
  captured analytically in `Reconstruction.lean`, `VacancyDynamics.lean`, and
  `ComparativeStatics.lean`.

## Module Structure & Source Mapping

| Source section / item (`arXiv:2602.12188v1`) | Lean module | Principal declarations |
| :--- | :--- | :--- |
| §2.1 Unconstrained four-stage stock–flow model & §2.4 baseline calibration | `Papers/arxiv_2602_12188/Defs.lean` | `PipelineState`, `PipelineState.totalStock`, `feasibleRegion`, `PipelineRates`, `CapacityScales`, `CapacityScales.pPF`, `CapacityScales.pUG`, `unconstrainedStep`, `unconstrainedTrajectory`, `totalStock_unconstrainedStep_sub`, `baselineRates`, `baselineCapacity`, `defaultBaselineCapacity` |
| §2.2–§2.3 Vacancy-limited hiring, candidate supply, and downstream updates | `Papers/arxiv_2602_12188/VacancyDefs.lean` | `vacancies`, `directCandidates`, `postdocCandidates`, `totalCandidates`, `totalHires`, `postdocHires`, `directHires`, `directHires_add_postdocHires`, `DownstreamState`, `downstreamFeasible`, `vacancyLimitedStep`, `vacancyLimitedTrajectory`, `marketPressure`, `postdocHireShare`, `postdocHireShare_eq_candidate_share`, `postdocFacultyRatio` |
| §2.1–§2.3 Euclidean and real vector space structure on $\mathbb{R}^4$ and $\mathbb{R}^2$ state spaces | `Papers/arxiv_2602_12188/StateSpace.lean` | `PipelineState.instAddCommGroup`, `PipelineState.instModuleReal`, `PipelineState.toEuclidean`, `PipelineState.toEuclidean_mem_nonnegOrthant_iff`, `DownstreamState.instAddCommGroup`, `DownstreamState.instModuleReal`, `DownstreamState.toEuclidean`, `DownstreamState.toEuclidean_mem_nonnegOrthant_iff` |
| §2.4–§2.5 Observation links, empirical degree shares, stock reconstruction, and $g^G$-invariance | `Papers/arxiv_2602_12188/Reconstruction.lean` | `bachelorDegreeFlow`, `masterDegreeFlow`, `doctoralDegreeFlow`, `masterShare`, `doctoralShare`, `reconstructUndergrad`, `reconstructGrad`, `bachelorDegreeFlow_reconstructUndergrad`, `sum_masterDegreeFlow_reconstructGrad`, `sum_doctoralDegreeFlow_reconstructGrad`, `vacancyLimitedStep_reconstructGrad_eq`, `vacancyLimitedTrajectory_reconstructGrad_eq`, `reconstructUndergrad_antitone_gU`, `baselineRates_national_benchmark` |
| §2.6 Theorem 1, Theorem 2, Theorem 3 | `Papers/arxiv_2602_12188/Analysis.lean` | `unconstrainedStep_mem_feasibleRegion`, `unconstrainedTrajectory_mem_feasibleRegion`, `CapacityScales.unconstrainedTrajectory_mem_feasibleRegion`, `unconstrainedTrajectory_undergrad_le`, `exists_nonneg_bounds_unconstrainedTrajectory`, `isBounded_range_unconstrainedTrajectory`, `CapacityScales.isBounded_range_unconstrainedTrajectory`, `postdocIncrement_pos_iff`, `facultyIncrement_pos_iff`, `baseline_joint_wellPosed` |
| §3–§4 Vacancy-limited regime structure, faculty ceiling, and postdoctoral buffer shift | `Papers/arxiv_2602_12188/VacancyDynamics.lean` | `vacancyLimitedTrajectory_mem_downstreamFeasible`, `vacancyLimitedTrajectory_faculty_antitone`, `CapacityScales.isBounded_range_vacancyLimitedTrajectory`, `vacancyLimitedStep_eq_unconstrainedStep_of_le`, `vacancyLimitedStep_faculty_eq_of_vacancies_le`, `vacancyLimitedStep_postdoc_sub_unconstrainedStep`, `unconstrainedStep_postdoc_lt_vacancyLimitedStep_of_oversubscribed` |
| §2.5 & §3 Single-parameter comparative statics and baseline vacancy congestion (`\label{fig:sensitivity_oat1}`–`\label{fig:sensitivity_oat3}`) | `Papers/arxiv_2602_12188/ComparativeStatics.lean` | `CapacityScales.pPF_le_pPF`, `CapacityScales.pPF_le_of_αF_le`, `CapacityScales.pPF_le_of_pPFMax_le`, `CapacityScales.pPF_le_of_KF_le`, `marketPressure_le_of_aF_le`, `totalHires_le_of_aF_le`, `marketPressure_le_of_αF_le`, `marketPressure_le_of_pPFMax_le`, `marketPressure_le_of_KF_le`, `vacancyLimitedStep_postdoc_le_of_aP_le`, `vacancyLimitedStep_postdoc_le_of_pGP_le`, `marketPressure_le_of_pGF_le`, `isBounded_range_baseline_vacancyLimitedTrajectory`, `baseline_vacancy_congestion` |
| Top-level paper umbrella | `Papers/arxiv_2602_12188.lean` | Re-exports `Analysis`, `ComparativeStatics`, `Defs`, `Reconstruction`, `StateSpace`, `VacancyDefs`, and `VacancyDynamics` |

## Formalization Notes

None.
