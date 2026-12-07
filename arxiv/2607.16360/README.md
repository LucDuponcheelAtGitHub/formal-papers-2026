# Formalization of arXiv:2607.16360v1 — *EML-AirComp: Layered Over-the-Air Computation from a Single Nomographic Gate*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Onur Günlü, *EML-AirComp: Layered Over-the-Air Computation
from a Single Nomographic Gate* (`arXiv:2607.16360v1`, `main_v3.tex`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *EML-AirComp: Layered Over-the-Air Computation from a Single Nomographic Gate*
- **Author(s)**: Onur Günlü
- **Copyright**: Copyright © 2026 Onur Günlü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16360 (`arXiv:2607.16360v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Every definition, fact, proposition, theorem, corollary, and remark in `arXiv:2607.16360v1` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external theorem assumptions:

1. **Single EML gate over AWGN and coherent flat-fading channels (`Papers/arxiv_2607_16360/SingleGate.lean`)**:
   - Defines nomographic functions (`IsNomographic`, `\eqref{eq:nomographic}`), the two-input
     exp-minus-log gate $\mathrm{eml}(u, v) = \exp(u) - \log(v)$ (`eml`, `emlPhiL`, `emlPhiR`,
     `emlPsi`), and the compact-interval logarithmic amplitude bound $B_J = \max\{|\log c|, |\log d|\}$
     (`intervalLogBound`), establishing Fact 1 (`\label{fact:eml_gate}`, `fact_eml_gate`).
   - Models the real two-user AWGN multiple-access gate (`awgnChannelOut`, `awgnEstimate`) with
     extended-real maximum feasible scaling $A_{\max}^{\mathrm{AWGN}} \in \mathbb{R}_{\ge 0}^\infty$
     (`awgnMaxScaling`, capturing $\sqrt{P_{\mathrm{R}}}/0 = \infty$ natively when $B_J = 0$),
     proving peak-power feasibility (`fact_awgn_gate_feasible_iff`, `fact_awgn_gate_feasible`),
     exact Gaussian error law $\xi = Z / A \sim \mathcal{N}(0, \sigma^2 / A^2)$, MSE
     $\sigma^2 / A^2$, tail probability $2 Q(A \varepsilon / \sigma)$ (`fact_awgn_gate_law_mse_tail`),
     and MSE optimality of $A_{\max}^{\mathrm{AWGN}}$ (`fact_awgn_gate_min_mse`).
   - Models the complex coherent flat-fading MAC with channel inversion (`fadingTxLeft`,
     `fadingTxRight`, `fadingChannelOut`, `fadingEstimate`, `fadingMaxScaling`), proving peak-power
     feasibility (`fact_fading_gate_feasible`), unconditional and conditional MSE and Gaussian tail
     laws given $(h_{\mathrm{L}}, h_{\mathrm{R}})$ (`fact_fading_gate_law_mse_tail`,
     `fact_fading_gate_uncond_law_mse_tail`, `fact_fading_gate_cond_mse_tail`), conditional MSE
     optimality (`fact_fading_gate_min_mse`), and the exact Rayleigh channel-inversion feasibility
     probability $p_{\mathrm{feas}}(A)$ (`rayleighFeasibilityProb`,
     `fact_fading_gate_rayleigh_feas`).
2. **Explicit EML trees and layered AirComp schedules (`Papers/arxiv_2607_16360/TreeSchedule.lean`)**:
   - Formalizes finite binary EML computation trees (`EMLTree`), concrete node occurrences
     (`EMLNode`, `EMLLeaf`, `EMLInternalNode`), recursive node evaluation (`eval`, `nodeEval`),
     gate count $W(T)$ (`gateCount`), dependency depth $\mathrm{depth}(T)$ (`depth`), and
     real-admissibility (`IsRealAdmissible`), proving continuity of all node functions and
     compactness of all node value ranges on compact domains (`continuousOn_nodeEval`,
     `isCompact_image_nodeEval`).
   - Formalizes admissible evaluation orders (`IsAdmissibleOrder`), canonical postorder traversal
     (`postorder`), sequential schedule execution (`runSchedule`), and Proposition 1
     (`prop_compiler_awgn`, `prop_compiler_fading`, `prop_compiler`).
   - Formalizes parallel schedule feasibility (`HasParallelSchedule`), layer gate counts $W_\ell$
     (`layerGateCount`), minimum parallel latency $D_P^\star(T)$ (`minScheduleLatency`), and
     Remark 1 (`rem_parallelism_latency`), including $D_1^\star(T) = W(T)$
     (`minScheduleLatency_one`) and $D_P^\star(T) = \mathrm{depth}(T)$ for $P \ge \max_\ell W_\ell$
     (`minScheduleLatency_of_ge_max_layer`).
3. **Tree-level error propagation, positivity, and reliability (`Papers/arxiv_2607_16360/ErrorPropagation.lean`)**:
   - Formalizes local rectangle sensitivity factors $L_q^{\mathrm{L}} = \exp(b_q)$ and
     $L_q^{\mathrm{R}} = 1 / c_q$ (`leftSensitivity`, `rightSensitivity`), the local Lipschitz
     bound on $[a_q, b_q] \times [c_q, d_q]$ (`eml_local_lipschitz`), directed node-to-root paths
     (`pathToRoot`), path sensitivity products $M(p \to \rho)$ (`pathSensitivity`), and recursive
     error budgets $\delta_p$ (`errorBudget`, `errorBudget_root_eq_sum`).
   - Proves Theorem 1 (`thm_path_bound`, `thm_path_bound_schedule`) on deterministic path-product
     error propagation and logarithm-input positivity (generalized to arbitrary domains satisfying
     the buffered range conditions, which automatically imply right-child positivity), Corollary 1
     (`cor_hp_awgn_tree`) on high-probability AWGN tree reliability, and Corollary 2
     (`cor_digital_interface`) on quantized leaf inputs and finite-alphabet / digital gate errors.
4. **Hierarchical four-terminal two-hop example (`Papers/arxiv_2607_16360/HierarchicalExample.lean`)**:
   - Formalizes the four-terminal two-hop tree `hierarchicalTree` on the compact rectangular domain
     $D = [a_1, b_1] \times [c_2, d_2] \times [a_3, b_3] \times [c_4, d_4]$, proving exact
     first-level output image equalities $U_1(D) = [\underline{u}_1, \overline{u}_1]$ and
     $U_2(D) = [\underline{u}_2, \overline{u}_2]$ (`hierarchical_first_level_image_eq`),
     real-admissibility for $\underline{u}_2 > 0$ (`hierarchicalTree_isRealAdmissible`), and
     latencies $D_1^\star(T) = 3$ and $D_P^\star(T) = 2$ for $P \ge 2$.
   - Proves Proposition 2 (`prop_hierarchical_example`) and connects it explicitly to Theorem 1
     (`prop_hierarchical_example_eq_path_bound`), formalizes quantile-calibrated tolerances
     $\eta_q = (\sigma_q / A_q) Q^{-1}(\kappa_q / 2)$ (`hierQuantileTol`,
     `hierarchical_hp_awgn_bound`), proves conditioned AWGN and coherent flat-fading peak-power
     guarantees (`hierarchical_conditioned_peak_power`, `hierarchical_fading_conditioned_bound`),
     and constructs a concrete product-Gaussian non-vacuity witness
     (`hierarchicalExample_nonvacuous_witness`).

## Source-to-Lean Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2607_16360` and are re-exported
by `Papers/arxiv_2607_16360.lean`.

| Paper Item (`arXiv:2607.16360v1`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Nomographic form `\eqref{eq:nomographic}` | `Papers/arxiv_2607_16360/SingleGate.lean` | `Papers.arxiv_2607_16360.IsNomographic` |
| Section 2.1 & Fact 1 | `Papers/arxiv_2607_16360/SingleGate.lean` | `Papers.arxiv_2607_16360.eml`, `Papers.arxiv_2607_16360.intervalLogBound`, `Papers.arxiv_2607_16360.isNomographic_eml`, `Papers.arxiv_2607_16360.fact_eml_gate` |
| Section 2.2 & Fact 2 | `Papers/arxiv_2607_16360/SingleGate.lean` | `Papers.arxiv_2607_16360.awgnMaxScaling`, `Papers.arxiv_2607_16360.awgnMaxScalingReal`, `Papers.arxiv_2607_16360.fact_awgn_gate_feasible`, `Papers.arxiv_2607_16360.fact_awgn_gate_law_mse_tail`, `Papers.arxiv_2607_16360.fact_awgn_gate_min_mse` |
| Section 2.3 & Fact 3 | `Papers/arxiv_2607_16360/SingleGate.lean` | `Papers.arxiv_2607_16360.fadingMaxScaling`, `Papers.arxiv_2607_16360.fact_fading_gate_feasible`, `Papers.arxiv_2607_16360.fact_fading_gate_cond_mse_tail`, `Papers.arxiv_2607_16360.fact_fading_gate_min_mse`, `Papers.arxiv_2607_16360.rayleighFeasibilityProb`, `Papers.arxiv_2607_16360.fact_fading_gate_rayleigh_feas` |
| Definitions 1 & 2 | `Papers/arxiv_2607_16360/TreeSchedule.lean` | `Papers.arxiv_2607_16360.EMLTree`, `Papers.arxiv_2607_16360.EMLNode`, `Papers.arxiv_2607_16360.eval`, `Papers.arxiv_2607_16360.gateCount`, `Papers.arxiv_2607_16360.depth`, `Papers.arxiv_2607_16360.IsRealAdmissible`, `Papers.arxiv_2607_16360.isCompact_image_nodeEval` |
| Proposition 1 | `Papers/arxiv_2607_16360/TreeSchedule.lean` | `Papers.arxiv_2607_16360.IsAdmissibleOrder`, `Papers.arxiv_2607_16360.runSchedule`, `Papers.arxiv_2607_16360.prop_compiler_awgn`, `Papers.arxiv_2607_16360.prop_compiler_fading`, `Papers.arxiv_2607_16360.prop_compiler` |
| Remark 1 | `Papers/arxiv_2607_16360/TreeSchedule.lean` | `Papers.arxiv_2607_16360.layerGateCount`, `Papers.arxiv_2607_16360.HasParallelSchedule`, `Papers.arxiv_2607_16360.minScheduleLatency`, `Papers.arxiv_2607_16360.rem_parallelism_latency`, `Papers.arxiv_2607_16360.minScheduleLatency_one`, `Papers.arxiv_2607_16360.minScheduleLatency_of_ge_max_layer` |
| Section 4 setup (`\eqref{eq:rectangles}`–`\eqref{eq:recursive_error_budget}`) | `Papers/arxiv_2607_16360/ErrorPropagation.lean` | `Papers.arxiv_2607_16360.leftSensitivity`, `Papers.arxiv_2607_16360.rightSensitivity`, `Papers.arxiv_2607_16360.eml_local_lipschitz`, `Papers.arxiv_2607_16360.pathSensitivity`, `Papers.arxiv_2607_16360.errorBudget`, `Papers.arxiv_2607_16360.errorBudget_root_eq_sum` |
| Theorem 1 | `Papers/arxiv_2607_16360/ErrorPropagation.lean` | `Papers.arxiv_2607_16360.thm_path_bound`, `Papers.arxiv_2607_16360.thm_path_bound_schedule` |
| Corollary 1 | `Papers/arxiv_2607_16360/ErrorPropagation.lean` | `Papers.arxiv_2607_16360.cor_hp_awgn_tree` |
| Corollary 2 | `Papers/arxiv_2607_16360/ErrorPropagation.lean` | `Papers.arxiv_2607_16360.leafQuantBound`, `Papers.arxiv_2607_16360.cor_digital_interface` |
| Section 5 setup (`\eqref{eq:hier_tree}`, `\eqref{eq:hier_ranges}`) | `Papers/arxiv_2607_16360/HierarchicalExample.lean` | `Papers.arxiv_2607_16360.hierarchicalTree`, `Papers.arxiv_2607_16360.hierarchicalDomain`, `Papers.arxiv_2607_16360.hierarchical_first_level_image_eq`, `Papers.arxiv_2607_16360.hierarchicalTree_isRealAdmissible`, `Papers.arxiv_2607_16360.hierarchicalTree_latency_one`, `Papers.arxiv_2607_16360.hierarchicalTree_latency_ge_two` |
| Proposition 2 | `Papers/arxiv_2607_16360/HierarchicalExample.lean` | `Papers.arxiv_2607_16360.prop_hierarchical_example`, `Papers.arxiv_2607_16360.prop_hierarchical_example_eq_path_bound` |
| Quantile tolerances `\eqref{eq:hier_local_tolerances}` & conditioned bounds | `Papers/arxiv_2607_16360/HierarchicalExample.lean` | `Papers.arxiv_2607_16360.hierQuantileTol`, `Papers.arxiv_2607_16360.hierarchical_hp_awgn_bound`, `Papers.arxiv_2607_16360.hierarchical_conditioned_peak_power`, `Papers.arxiv_2607_16360.hierarchical_fading_conditioned_bound`, `Papers.arxiv_2607_16360.hierarchicalExample_nonvacuous_witness` |
