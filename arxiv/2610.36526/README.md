# Formalization of *Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied Variant of the TSP with Profits* (`arXiv:2610.36526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, dynamic programming and heuristic routing
algorithms, complexity bounds, hierarchical decomposition analysis, and Euclidean base-scenario
properties presented in `arXiv:2610.36526v1` (`arXiv:2610.36526v1`).

## Formalization Notes

The notes below record two minor numerical and tabular discrepancies identified in the compiled
source `templateArxiv.tex` of Aron da Silva Bezerra and Francisco Márcio Barboza, *Hybridizing 0/1
Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied Variant of the TSP with Profits*
(`arXiv:2610.36526v1`, staged version `arXiv:2610.36526v1`), together with their Lean 4 verification
and sharp statements. Neither discrepancy affects the structural validity of the priority-weighted
0/1 Knapsack dynamic program, the VNN-P preference criterion $d_{i,3} < 3^\alpha d_{i,1}$, or the
2-opt local refinement algorithm.

---

### 1. Priority-3 Amplification Factor and VNN-P Score at $\alpha = 0.55$

- **Compiled source location (`arXiv:2610.36526v1`)**: `templateArxiv.tex`, Section 3.4.1 (line
  232), Section 7 Table 6 (`\label{tab:alpha}`, line 495), and Section 7 (line 502).
- **Note**: For $\alpha = 0.55$ and a high-priority customer ($p = 3$) at reference distance
  $d_{ij} = 10\text{ km}$, the text and Table 6 report $3^{0.55} \approx 1.90$ (`Factor` $= 1.90\times$)
  and $s_{ij} = 10 / 3^{0.55} \approx 5.25$. In exact real arithmetic,
  $$3^{0.55} = 3^{11/20} = 1.829857\ldots \in (1.829,\, 1.830)$$
  (which rounds to $1.83\times$, whereas $3^\alpha = 1.90$ corresponds to
  $\alpha = \ln(1.90)/\ln(3) \approx 0.5842$), and consequently
  $$s_{ij} = \frac{10}{3^{0.55}} = 5.464906\ldots \in (5.464,\, 5.465)$$
  (which rounds to $5.46$, whereas $10 / 1.90 \approx 5.263$). All four remaining rows of Table 6
  ($\alpha \in \{0.00,\, 0.25,\, 1.00,\, 2.00\}$) match exact two-decimal rounding.
- **Lean verification and sharp statement**: In `Papers/arxiv_2610_36526/Routing.lean` (inside
  `namespace Papers.arxiv_2610_36526`), `prefFactor_point55_bounds`, `prefFactor_point55_lt_183`,
  and `prefFactor_point55_ne_190` prove $1.829 < 3^{0.55} < 1.830$ and $3^{0.55} \neq 1.90$;
  `vnnpScore_ten_three_point55_bounds`, `vnnpScore_ten_three_point55_gt_546`, and
  `vnnpScore_ten_three_point55_ne_525` prove $5.464 < \mathrm{vnnpScore}(10, 3, 0.55) < 5.465$ and
  $\mathrm{vnnpScore}(10, 3, 0.55) \neq 5.25$. The symbolic preference equivalence
  $\mathrm{vnnpScore}(d_3, 3, \alpha) < \mathrm{vnnpScore}(d_1, 1, \alpha) \iff d_3 < 3^\alpha d_1$
  holds for every $\alpha \ge 0$ (`vnnpScore_priority3_lt_priority1_iff`).

---

### 2. Priority-Tier Population Denominators in Table 5 (`n = 14` Base Scenario)

- **Compiled source location (`arXiv:2610.36526v1`)**: `templateArxiv.tex`, Section 6.2 Table 5
  (`\label{tab:expoente}`, lines 448–450), compared against Section 5.1 Table 3
  (`\label{tab:parametros}`, line 351) and Section 6.1 (line 433).
- **Note**: Section 5.1 Table 3 specifies $n = 14$ candidate customers on the base scenario,
  and Section 6.1 states that at $q = 2$ the 0/1 Knapsack selects $|S| = 9$ customers and excludes
  $5$ customers, all $5$ of which have low priority ($p = 1$). In Section 6.2 Table 5, the columns
  `High prio.`, `Medium prio.`, and `Low prio.` list fractions with denominators $4$, $6$, and $5$
  (specifically `4/4`, `5/6`, and `0/5` at $q = 2$, whose numerators sum to $4 + 5 + 0 = 9$, `3/4`,
  `4/6`, `3/5` at $q = 1$ summing to $10$, and `4/4`, `4/6`, `0/5` at $q = 3$ summing to $8$).
  However, the denominators sum to $4 + 6 + 5 = 15 \neq 14$, and if a sixth medium-priority customer
  existed while only $5$ were served at $q = 2$, at least one excluded customer would have medium
  priority ($p = 2$), contrary to Section 6.1's statement that all $5$ excluded customers have
  $p = 1$.
- **Lean verification and sharp statement**: In `Papers/arxiv_2610_36526/Pipeline.lean` (inside
  `namespace Papers.arxiv_2610_36526`), `priority_population_sum_eq_n` proves that for every
  `cust : Fin n → Customer`, the population counts across `.high`, `.medium`, and `.low` sum to $n$;
  `no_fourteen_customer_instance_four_six_five` proves that no `Fin 14 → Customer` family can
  simultaneously have $4$ high-, $6$ medium-, and $5$ low-priority customers; and
  `priority_population_of_baseScenario_selection` proves that whenever $S$ serves $4$ high-, $5$
  medium-, and $0$ low-priority customers on $n = 14$ with all excluded customers having low
  priority, $|S| = 9$, $|\mathrm{univ} \setminus S| = 5$, and the unique consistent population
  totals are $4$ high, $5$ medium (`5/5` at $q = 2$), and $5$ low (`0/5` at $q = 2$), realized
  concretely by `baseWitness_joint_verification`.

## Source & Attribution

- **Title**: *Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied Variant of the TSP with Profits*
- **Author(s)**: Aron da Silva Bezerra, Francisco Márcio Barboza
- **Copyright**: Copyright © 2026 Aron da Silva Bezerra, Francisco Márcio Barboza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36526 (`arXiv:2610.36526v1`, `arXiv:2610.36526v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2610_36526` and are exported
  through `Papers/arxiv_2610_36526.lean`.
- **Empirical tables and figures**: The source preprint leaves the multi-instance comparative
  simulation entries in Table 4 and the $q = 1, 3$ revenue
  cells of Table 5 blank as a proposed experimental protocol, and does not
  tabulate the individual pseudorandom customer coordinates of the seed-42 Python run depicted in
  Figures 2–3. We formalize the complete mathematical formulation, exact DP and `VNN-P + 2-opt`
  algorithms, comparative greedy and integrated Exact IP baselines, optimality-gap calculus,
  priority-exponent sensitivity regimes ($q \in \{1, 2, 3\}$), $\alpha$-regime evaluations, and an
  explicit 14-customer planar Euclidean instance (`EuclideanSpace ℝ (Fin 2)`) realizing all base
  scenario KPIs ($C = 1{,}100\text{ kg}$, $|S| = 9$, load $1{,}060\text{ kg}$, slack $40\text{ kg}$,
  revenue $\text{R\$ }18{,}392.60$, and exclusion of all $5$ low-priority orders). Two minor
  numerical and tabular discrepancies in Table 5 and Table 6 of `arXiv:2610.36526v1` are recorded in
  `## Formalization Notes`.

## Module Overview & Section Mapping

| Module | Paper Sections | Formalized Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_36526/Knapsack.lean` | §3.1–3.3, §4.1, §5.2, §6.2 | Service priorities `PriorityLevel` ($\{1,2,3\}$), planar Euclidean carrier `PlanePos` (`EuclideanSpace ℝ (Fin 2)`), customer model `Customer`, priority-weighted 0/1 Knapsack ($v_i p_i^q$), quadratic $9:1$ vs. linear $3:1$ amplification ratios, subset and binary-vector equivalence (`knapsackBinaryEquiv`), descending-sweep 0/1 Knapsack dynamic programming with `keep` backtracking (`knapsackDPSelect`, `customerKnapsackDP`) and unconditional feasibility/optimality proofs (`customerKnapsackDP_isKnapsackOptimal`), greedy density baselines (`greedyKnapsackClassical`, `greedyKnapsackPriority`) with strict suboptimality witness, and Euclidean $q \in \{1,2,3\}$ sensitivity witnesses. |
| `Papers/arxiv_2610_36526/Routing.lean` | §2.1, §3.4, §4.2, §7 | List and permutation depot-anchored TSP tour costs (`routeTourCost`, `tourCostPerm`), Hamiltonian cycle embedding on `SimpleGraph.completeGraph (Option (Fin m))` (`isHamiltonianCycle_tourWalk`), undirected tour count $(n-1)!/2$ for $n \ge 3$ (`card_undirectedDepotTours`), Priority-Biased Nearest Neighbor score $s_{ij} = d_{ij}/p_j^\alpha$ (`vnnpScore`), preference equivalence $d_{i,3} < 3^\alpha d_{i,1}$ and Euclidean indifference/preference balls (`indifferenceZone`, `strictPreferenceZone`), constructive `vnnpRoute`, exact bounds across $\alpha \in \{0, 0.25, 0.55, 1, 2\}$, 2-opt segment reversal (`twoOptSwap`), exact tour-cost delta (`routeTourCost_twoOptSwap`), finite termination in at most $m!$ passes (`twoOptRefine`), and integrated `vnnpTwoOpt`. |
| `Papers/arxiv_2610_36526/Pipeline.lean` | §2.3–2.4, §4.3–4.4, §5.1–5.3, §6.1, §6.3, §8 | End-to-end hierarchical pipeline (`integratedPipeline`), greedy comparative pipelines (`greedyClassicalPipeline`, `greedyPriorityPipeline`), terminating `|S| > 0?` / `Adjust C` flowchart loop (`flowchartPipelineWithAdjust`), loop operation-count bounds $n C + m^2(k+1)$ (`integratedStepCount_le_quadratic`), Feillet–Dejax–Gendreau TSPP classes (OP, PCTSP, PTP), capacitated Exact IP optima and optimality gaps, planar Euclidean proofs of hierarchical decomposition suboptimality (`exists_hierarchical_decomposition_suboptimal`, `exists_lexicographic_decomposition_suboptimal`), base-scenario KPI bounds (`baseScenario_kpi_bounds`), and joint 14-customer Euclidean verification (`baseWitness_joint_verification`). |
| `Papers/arxiv_2610_36526.lean` | All sections | Top-level umbrella module re-exporting `Knapsack`, `Routing`, and `Pipeline`. |
