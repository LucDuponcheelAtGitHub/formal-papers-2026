# Regulation Zero 2: Sequential Flow-Centric Air Traffic Flow Management (`arXiv:2604.19641v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, flow-centric heuristics, hierarchical Monte Carlo
Tree Search (MCTS) formulation, Kullback–Leibler regularized policy optimization theory, and
finite-sample concentration bounds from **Thinh Hoang, Zhengyi Wang, Leïla Zerrouki, and Daniel
Delahaye**, *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework to Counter
Regulation Cascading in Pre-tactical Air Traffic Flow Management* (`arXiv:2604.19641v1`).

## Source & Attribution

- **Title**: *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management*
- **Author(s)**: Thinh Hoang, Zhengyi Wang, Leïla Zerrouki, Daniel Delahaye
- **Copyright**: Copyright © 2026 Thinh Hoang, Zhengyi Wang, Leïla Zerrouki, Daniel Delahaye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19641 (`arXiv:2604.19641v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, equations, diagram examples, and sample-complexity bounds
in Section 1.2.2 (Figure 3), Section 3, and Appendix A are proved inside
`namespace Papers.arxiv_2604_19641` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or conditional hypotheses.

Empirical simulation benchmarks on pan-European summer-peak DDR2 traffic days, Simulated Annealing /
NSGA-II / greedy baseline tables, and empirical ablation plots in Sections 4 and 5 (along with the
external Leiden modularity-optimization heuristic referenced in Section 3.3 for extracting a
community partition `Finpartition`) lie outside the scope of mathematical theorem formalization.

## Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 1.2.2 (Figure 3) & Section 3.1 | `Papers/arxiv_2604_19641/SlotAllocation.lean` | 15-minute time bins $\mathcal{T} = \{0,\dots,95\}$, rolling-hour entry demand $D_{v,t}$, overload $G_{v,t}$ and maximal contiguous hotspots; flow regulations and effective active windows $I_c^{\mathrm{eff}}$; deterministic First-Planned-First-Served (FPFS) FIFO slot allocation, nonnegativity of flight delays, FCFS order preservation, and 60-minute rolling-hour rate cap $\le \tau_c$; Most Penalizing Regulation (MPR) vs. sequential delay arbitration with explicit Figure 3 divergence (`7, 3, 4 -> MPR 7` vs. `sequential 7 -> 7 -> 8`); network objective $J(s) = J_{\mathrm{CAP}}(s) + w_{\mathrm{DELAY}} J_{\mathrm{DELAY}}(s)$ and telescoping step improvements |
| Sections 3.2, 3.3 & 3.4 | `Papers/arxiv_2604_19641/FlowHeuristics.lean` | Flight/flow TV footprints, touched windows $\mathcal{I}_{v,\mathcal{C}_j}$, hot volumes/cells, `Finpartition` demand additivity, Nominal Relief (`NomRel`), overflow windows $\mathcal{I}_{v,\mathcal{C}_j}^+$, and Induced Overload (`InLoad`) bounds; Jaccard demand-impact similarity $s_h(f,g) \in [0,1]$, Figure 6 EGLMU airspace `1/3` benchmark, thresholded `SimpleGraph` similarity graph and monotonic connected-component refinement; conservative capacity $C_{\min}(h)$, overload-weighted demand share $p(S \mid s) \in [0,1]$, nominal rate $\tau_0(S)$, and rate perturbation grid $\mathcal{T}(S)$; deterministic MCTS transition kernel, discounted return telescoping, tempered softmax hotspot prior (`ProbabilityTheory.gibbsPMF`), PUCT exploration decay, node value backups $(n, W, Q)$, and Regulation Zero Proposition 1 instantiation |
| Section 3.4.3 & Appendix A.1 | `Papers/arxiv_2604_19641/RegularizedPolicy.lean` | Discrete `PMF` bridge to `InformationTheory.klDiv`; factored hotspot-proposal policies $\pi(h,r \mid s) = \pi_H(h \mid s)\pi_R(r \mid h,s)$ and mixed forward/reverse KL regularizer $\Omega_s(\pi)$; Proposition 1 (`prop:pi_ref`) proving existence and uniqueness of the inner Lagrange multiplier $\alpha_h > \max_r q_h(r)$, closed-form reverse-KL proposal policy $\bar{\pi}_R$, inner optimal value $U_h(s)$, outer Boltzmann hotspot policy $\bar{\pi}_H$, and nested joint supremum $G_s(q)$; exact coordinate-derivative equivalence between the reverse-KL regularized objective and the PUCT selection score |
| Appendix A.2 | `Papers/arxiv_2604_19641/SampleComplexity.lean` | Factored policy supremum-norm decomposition (`eq:joint-reduction`); deterministic reversed-KL tracking bound $\|\hat{\pi}_R(\cdot \mid h) - \bar{\pi}_R(\cdot \mid h)\|_\infty \le (|R| - 1) / (|R| + n_H(h))$ (`eq:inner-bound`); root hotspot concentration via `ProbabilityTheory.HasSubgaussianMGF` Hoeffding inequality and union bound (`eq:outer-bound`); anytime high-probability joint $L^\infty$ sample complexity bound (`eq:anytime-bound`) and concrete product-measure (`MeasureTheory.Measure.pi`) instantiation |
| Umbrella | `Papers/arxiv_2604_19641.lean` | Re-exports all modules of `Papers.arxiv_2604_19641` |
