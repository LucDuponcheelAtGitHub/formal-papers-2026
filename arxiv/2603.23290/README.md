# Traveling Salesman Problem with a preprocessing method for classical and quantum optimization (`arXiv:2603.23290v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, integer linear programming (ILP)
formulation, Cost-based Arc Filtering (CAF) preprocessing algorithm, and Hamiltonian feasibility
guarantees from Alessia Ciacco, Luigi Di Puglia Pugliese, and Francesca Guerriero, *"Traveling
Salesman Problem with a preprocessing method for classical and quantum optimization"*
(`arXiv:2603.23290v2`).

## Source & Attribution

- **Title**: *Traveling Salesman Problem with a preprocessing method for classical and quantum optimization*
- **Author(s)**: Alessia Ciacco, Luigi Di Puglia Pugliese, Francesca Guerriero
- **Copyright**: Copyright © 2026 Alessia Ciacco, Luigi Di Puglia Pugliese, Francesca Guerriero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23290 (`arXiv:2603.23290v2`); DOI: https://doi.org/10.1109/SmartComp-Companion70724.2026.00036; Proceedings - 2026 IEEE International Conference on Smart Computing Workshops and Other Affiliated Events, SMARTCOMP Companion 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Mathematical Scope

All declarations in `Papers.arxiv_2603_23290` are proved with zero `sorry`s strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering 100% of the
mathematical definitions, formulations, and theoretical results of `arXiv:2603.23290v2`
(`short_paper_v2.tex`):

- **Section 2 & Subsection 2.1**: The complete loopless directed graph
  `(⊤ : SimpleGraph V).toDigraph` (`|A| = n(n - 1)`), symmetric non-negative travel cost
  matrices (`IsSymmetricNonnegCost`), the Dantzig–Fulkerson–Johnson (DFJ) TSP ILP formulation
  (`\eqref{eq:objective}`–`\eqref{eq:binary}`) on `Matrix V V ℝ` using
  `Optimization.TravelingSalesman.tourCost` and `Optimization.TravelingSalesman.permToMatrix`, its
  equivalence with `Optimization.TravelingSalesman.IsTourILPFeasible`
  (`isDfjFeasible_iff_isTourILPFeasible_and_support`,
  `isDfjFeasible_toDigraph_top_iff_isTourILPFeasible`, `isDfjOptimal_toDigraph_top_iff`),
  feasibility and optimal-value monotonicity under arc filtering, the characterization of ILP
  feasibility via directed and undirected Hamiltonian cycles, and existence of optimal DFJ tours.
- **Section 3, Algorithm 1, Subsection 3.1 (Theorem 1),
  & Subsection 3.2 (*Optimality Considerations*)**: Both the general specification
  (`IsCafNeighborSelection`) and the concrete sorted-list implementation (`cafNeighborsWithTie`,
  `cafNeighbors`) of Cost-based Arc Filtering with threshold `k = ⌈n / 2⌉`
  (`cafNeighborCount_eq_natCeil_div_two`), the symmetric reduced digraph `cafDigraph`, the
  minimum-degree bound `δ(G_U) ≥ ⌈n / 2⌉` (`cafNeighborCount_le_minDegree_toSimpleGraphStrict`),
  **Theorem 1** (*Feasibility of the Reduced Graph*, proved via Dirac's minimum-degree theorem),
  ILP feasibility and optimal-tour existence, arc-count bounds
  `n * ⌈n / 2⌉ ≤ |Ã| ≤ n * (n - 1)` and parity, planar Euclidean distance matrices in
  `EuclideanSpace ℝ (Fin 2)` satisfying `IsSymmetricNonnegCost` and
  `SatisfiesTriangleInequality`, threshold sharpness at `k < ⌈n / 2⌉`, a 6-point planar Euclidean
  witness formally confirming Subsection 3.2 (`short_paper_v2.tex:294`) and Subsection 5.2
  (`short_paper_v2.tex:422`) that CAF does not in general preserve optimal tours
  (`exists_strictly_suboptimal_caf_euclidean`, `exists_strict_opt_gap_caf_euclidean`), and a
  concrete 5-city metric TSP instance (`pentagonCost5Real`, `theorem1_standing_nonvacuity`) with
  proven optimal tour cost `5`.
- **Computational Sections (Sections 4–6)**: Sections 4–6 report empirical runtime and
  optimality-gap benchmarks for Gurobi 11.0.1 and D-Wave `LeapHybridCQMSampler` on subsets of
  `berlin52.tsp` and contain no additional mathematical theorems.

## Formalization Notes

None.

## Module Structure

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2603_23290.lean` | Umbrella export | Re-exports all paper modules |
| `Papers/arxiv_2603_23290/ProblemFormulation.lean` | §2, §2.1 (`\eqref{eq:objective}`–`\eqref{eq:binary}`), §3.2 | `arcCount_toDigraph_top`, `IsSymmetricNonnegCost`, `SatisfiesTriangleInequality`, `euclideanCostMatrix`, `IsDfjFeasible`, `IsDfjOptimal`, `isDfjFeasible_iff_isTourILPFeasible_and_support`, `isDfjOptimal_toDigraph_top_iff`, `isDfjFeasible_nonempty_iff_isHamiltonian`, `exists_isDfjOptimal_of_isHamiltonian` |
| `Papers/arxiv_2603_23290/CafPreprocessing.lean` | §3, Algorithm 1, §3.1 (Theorem 1) | `cafNeighborCount`, `cafNeighborCount_eq_natCeil_div_two`, `IsCafNeighborSelection`, `cafNeighborsWithTie`, `cafNeighbors`, `cafDigraph`, `cafNeighborCount_le_minDegree_toSimpleGraphStrict`, `isHamiltonian_toSimpleGraphStrict_cafDigraph`, `exists_isDfjFeasible_cafDigraph`, `exists_isDfjOptimal_cafDigraph`, `card_mul_cafNeighborCount_le_arcCount_cafDigraph` |
| `Papers/arxiv_2603_23290/SharpnessAndInstances.lean` | §3.1 sharpness, §3.2 Euclidean non-optimality & §5.1 Table 2 (`V = 5`) | `IsThresholdNeighborSelection`, `exists_not_isHamiltonian_of_subthreshold`, `euclideanPts6`, `exists_strictly_suboptimal_caf_euclidean`, `exists_strict_opt_gap_caf_euclidean`, `pentagonCost5`, `arcCount_cafDigraph_pentagonCost5`, `isDfjFeasible_cafDigraph_pentagonCost5`, `isDfjOptimal_pentagonCost5Real`, `theorem1_standing_nonvacuity` |
