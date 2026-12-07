# Formalization of *Benchmarking Realistic Synthetic Instances Against a Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of the mathematical models, instance-generation formulas, mixed-integer unit commitment formulation, and lexicographic optimization framework from `arXiv:2606.02195`.

## Formalization Notes

1. **Section 4.1 (`\label{eq:activation}`, start-up activation constraint)**
   - **Source statement (`main.tex`, `arXiv:2606.02195`)**: For all generating units $i \in I$ and time steps $t \in T$, with binary variables $z_{i,t}, s_{i,t} \in \{0, 1\}$, the status-change inequalities are written as
     $$s_{i,t} \le z_{i,t}, \qquad s_{i,t} \le 1 - z_{i,t}, \qquad s_{i,t} \ge z_{i,t} - z_{i,t-1}.$$
   - **Note**: Because $z_{i,t} \in \{0, 1\}$, the first two inequalities $s_{i,t} \le z_{i,t}$ and $s_{i,t} \le 1 - z_{i,t}$ together with $s_{i,t} \in \{0, 1\}$ force $s_{i,t} = 0$ at every time step $t$ (`literalActivation_s_eq_zero` in `MipFormulation.lean`). Combined with $s_{i,t} \ge z_{i,t} - z_{i,t-1}$, this forces $z_{i,t} \le z_{i,t-1}$ for all $t \ge 1$ (`literalActivation_z_antitone`), prohibiting any unit start-up transition $(z_{i,t-1}, z_{i,t}) = (0, 1)$, and reduces the minimum up- and down-time inequalities to vacuous bounds (`literalActivation_minUpDown_trivial`).
   - **Counterexample**: `literalActivation_infeasible_on_startup` (`Papers/arxiv_2606_02195/MipFormulation.lean`) constructs a concrete two-step, single-unit feasible heating schedule with a unit turning on at $t = 1$ ($z_0 = 0, z_1 = 1$) satisfying all balance, conversion, ramping, and capacity constraints, and proves that no binary variable assignment $s$ can satisfy the literal inequalities (`SatisfiesLiteralActivation`).
   - **Formalized statement**: Replacing the second inequality by $s_{i,t} \le 1 - z_{i,t-1}$ for $t \ge 1$ (with $s_{i,0} = 0$, formalized as `SatisfiesRepairedActivation`) restores exact identification of $s_{i,t}$ with the canonical binary start-up indicator (`repairedActivation_eq_startUpVec`) and is jointly feasible with start-up schedules (`witness_heatingMip_feasible`).

## Source & Attribution

- **Title**: *Benchmarking Realistic Synthetic Instances Against a Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin*
- **Author(s)**: Annika Buchholz, Stephanie Riedmüller, Matthew Passage, Janina Zittel
- **Copyright**: Copyright © 2026 Annika Buchholz, Stephanie Riedmüller, Matthew Passage, Janina Zittel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02195 (`arXiv:2606.02195v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Directed multi-energy network graph representation ($G = (V, A)$ with vertex role partition and arc resource types), the concrete 24-vertex / 36-arc two-production-site base illustration (`figures/model_base.tex`), weighted greedy fuel-market assignment, and Table 2 benchmark structural configurations (Sections 2, 3.3, 5.1).
  - Converter two-point characteristic curves, linear conversion ratios, series converter contraction $\vartheta \circ \varphi$, fuel emission costs, and uniform parameter sampling laws (Sections 3.2–3.3).
  - Stylized 6-step periodic diurnal temperature profiles with uniform amplitude bounds, clipped seasonal AR(1) heat demand processes with Gaussian innovations, and Dirichlet–Gamma spatial demand disaggregation (Section 3.4).
  - The discrete-time mixed-integer linear programming (MIP) unit commitment and network flow formulation, storage telescoping, bridges to discrete minimum up/down-time constraints, and analysis of the start-up activation inequality (Section 4.1).
  - Sequential $n$-stage and tri-objective lexicographic optimization (cost, CO₂ emissions, negative CHP heat), objective-vector uniqueness, Pareto efficiency, and $\varepsilon$-tolerance constraint relaxation and scaling (Sections 4.1, 4.2, 5).
- **Out of scope**: Empirical solver benchmarks, Gurobi runtime/presolve measurements, and empirical performance plots in Section 5 (Sections 1, 3.5, and 5.3–5.4 narrative) are computational experiments rather than formal mathematical claims and are not formalized.

## Module Structure

| Source section / figure | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sec. 2, Fig. `fig:MV`, Sec. 3.3 (Step 5), Table 2 | [`NetworkModel.lean`](Papers/arxiv_2606_02195/NetworkModel.lean) | `EnergyNetwork`, `modelBaseNetwork`, reachability walks, `fuelWeight`, `fuelDeficit`, `greedyAssignTwo`, `BenchmarkConfig` |
| Sec. 3.2, Sec. 3.3 ($\vartheta \circ \varphi$) | [`Components.lean`](Papers/arxiv_2606_02195/Components.lean) | `oneToOneCharacteristicCurve`, `oneToTwoTargetSeries`, `linearConversion`, `composeConversion`, `emissionCost`, uniform sampling laws |
| Sec. 3.4.1–3.4.2 | [`TemporalProfiles.lean`](Papers/arxiv_2606_02195/TemporalProfiles.lean) | `diurnalHarmonic`, `tempProfile`, `ar1ClippedTrajectory`, `demandNoiseLaw`, `spatialBaseLaw`, `gammaNoiseLaw`, `spatialShare`, `nodalDemand` |
| Sec. 4.1 (`mip`–`eq:capacities`) | [`MipFormulation.lean`](Papers/arxiv_2606_02195/MipFormulation.lean) | `HeatingMipParams`, `HeatingMipDecision`, `HeatingMipCostWeights`, `chpHeat`, `IsRepairedFeasible`, `repairedActivation_eq_startUpVec`, `storage_telescoping`, `witness_heatingMip_objectives_pos`, `literalActivation_infeasible_on_startup` |
| Sec. 4.1–4.2, Sec. 5 ($\varepsilon = 10^{-1}$) | [`Lexicographic.lean`](Papers/arxiv_2606_02195/Lexicographic.lean) | `IsSeqLexMinOn`, `IsTriHeatingLexOpt`, `IsHeatingMipLexOpt`, `IsSeqLexMinOn.isEfficient`, `IsHeatingMipLexOpt.isEfficient`, `IsHeatingMipEpsLexOpt`, `isHeatingMipEpsLexOpt_scale_ten_neg_three_iff`, `mipDispatchD2_isHeatingMipLexOpt`, `mipDispatchEps_not_isEfficient` |
| Top-level re-export | [`../arxiv-2606.02195.lean`](Papers/arxiv_2606_02195/) | Public umbrella re-exporting all five paper modules |
