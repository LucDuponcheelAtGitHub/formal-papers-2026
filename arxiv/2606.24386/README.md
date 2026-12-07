# Line Planning at Scale: Models, Methods, and Insights

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, structural hierarchy, decomposition and
column-generation algorithms, separation examples, and demand sparsification results from
*Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386v2`).

## Source & Attribution

- **Title**: *Line Planning at Scale: Models, Methods, and Insights*
- **Author(s)**: Rolf van Lieshout, Bart van Rossum
- **Copyright**: Copyright © 2026 Rolf van Lieshout, Bart van Rossum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24386 (`arXiv:2606.24386v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions and theorems (pinned against `arXiv:2606.24386v2`) compile with zero
`sorry`s and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`):

- **Formalized mathematical scope**:
  - **Section 3 (`Sections/3Formulation.tex`)**: public transport network (`SimpleGraph`), directed
    lines, change-and-go network (`CGN`), line-plan constraints, and the `CGN` optimization model.
  - **Section 4 (`Sections/4Models.tex`)**: `PTN`, `PTN-BDC` (with equivalence between unaggregated
    and aggregated direct connection constraints), `PTN-FDC`, direction-expanded PTN (`DPTN`),
    vertex/arc size bounds (`Table tab:models`), the five-model objective value hierarchy
    `z(PTN) <= z(PTN-BDC) <= z(PTN-FDC) <= z(CGN)` and `z(PTN) <= z(DPTN) <= z(CGN)`, restricted
    route-set monotonicity, and all separation instances (`fig:karbFail`, `fig:dptn-ex1`,
    `fig:dptn-ex2`). Note that Example 2 (`Sections/4Models.tex`, lines 182–195, `fig:dptn-ex2`)
    uses the shared 6-station PTN and inherits the four unit-demand OD pairs
    `{A → E, A → F, B → E, B → F}` introduced immediately above in Example 1 while replacing the
    line pool with `{A → C → D → E, B → C, D → F}`, giving exact objectives
    `z(PTN-BDC) = z(PTN-FDC) = 3σ < 4σ = z(DPTN) = z(CGN)`.
  - **Section 5 (`Sections/5Solution.tex`)**: disaggregation subproblem LP weak/strong duality and
    exact dcmetric Benders cut separation/master equivalence for `PTN-FDC` (Section 5.1);
    restricted master LPs (`CGN` and `DPTN`), shortest-path pricing reductions, column-generation
    optimality certificates, three-level branching completeness, root diving finite termination, and
    strong disaggregated capacity and activation inequalities (Section 5.2); OD splitting (both over
    all valid DPTN routes and over line-supported DPTN routes) and through-station aggregation with
    finite termination proofs (Section 5.3).
  - **Section 6.1 (`Sections/6Results.tex`)**: transfer-count and travel-time characterization of
    DPTN routes and zero-transfer DPTN realizations of direct CGN routes and directed lines.
- **Empirical computational benchmark boundary**: Section 6 empirical experiments solving 972 Dutch
  and Swiss railway instances with `CPLEX22.1.0` across 16 solver variants (`Tables 2–5`,
  `Figures 5–11`) are computational benchmarks outside the scope of deductive theorem proving.

## Module Map

- `Papers/arxiv_2606_24386.lean` — Root module re-exporting all sixteen sub-modules.
- `Papers/arxiv_2606_24386/Network.lean` — PTN, `DirectedLine`, `LinePlanningInstance`, `CGN`, and
  `DPTN` network carriers and travel-time identities.
- `Papers/arxiv_2606_24386/NetworkSizes.lean` — Exact DPTN vertex count and CGN/DPTN cardinality
  bounds (`card_cgnVertex_le`, `card_cgnArc_le`, `card_dptnVertex_eq`, `card_dptnArc_le`).
- `Papers/arxiv_2606_24386/Formulations.lean` — `CGN`, `PTN`, `PTN-BDC`, `PTN-FDC`, and `DPTN`
  formulations, universal feasibility, and restricted route-set monotonicity.
- `Papers/arxiv_2606_24386/Hierarchy.lean` — PTN-based hierarchy
  `z(PTN) <= z(PTN-BDC) <= z(PTN-FDC) <= z(CGN)` (unrestricted and restricted).
- `Papers/arxiv_2606_24386/Benders.lean` — Disaggregation subproblem LP duality, exact dcmetric
  Benders cut validity/separation, master equivalence, and recourse transfer.
- `Papers/arxiv_2606_24386/BranchAndPrice.lean` — CGN/DPTN restricted master LPs, shortest-path
  pricing, and three-level branching completeness.
- `Papers/arxiv_2606_24386/ColumnGenOptimality.lean` — Dual restricted master LPs, weak LP duality,
  column-generation optimality certificates, and joint-hypothesis optimality witnesses.
- `Papers/arxiv_2606_24386/RootDiving.lean` — Root diving heuristic, budget pruning, and finite
  termination with compatible integer line plans (Section 5.2).
- `Papers/arxiv_2606_24386/StrongInequalities.lean` — Strong disaggregated capacity and
  line-activation inequalities for `CGN` and `DPTN` (Section 5.2.1).
- `Papers/arxiv_2606_24386/DPTNProjection.lean` — DPTN-to-PTN projection, transfer-arc
  decomposition, and `z(PTN) <= z(DPTN)`.
- `Papers/arxiv_2606_24386/DPTNHierarchy.lean` — CGN-to-DPTN loop erasure, `z(DPTN) <= z(CGN)`,
  combined five-model `model_hierarchy`, and direct line DPTN realizations.
- `Papers/arxiv_2606_24386/ExamplesKarbstein.lean` — Karbstein failure instance (`fig:karbFail`)
  showing `z(PTN-BDC) = 0 < σ = z(PTN-FDC)`.
- `Papers/arxiv_2606_24386/ExamplesComparison.lean` — Examples 1 and 2 (`fig:dptn-ex1`,
  `fig:dptn-ex2`), proving `PTN-DC` and `DPTN` incomparable and restricted overestimation.
- `Papers/arxiv_2606_24386/Sparsification.lean` — Bellman substructure, potential decrease, and
  finite termination for unrestricted DPTN OD splitting (Section 5.3).
- `Papers/arxiv_2606_24386/SupportedSparsification.lean` — Line-supported DPTN OD splitting,
  `dptnOptVal_eq_supported`, and active OD-splitting step witness.
- `Papers/arxiv_2606_24386/ThroughAggregation.lean` — Through-station corridors, junction-exit
  theorem, and finite termination of through-station aggregation.

## Formalization Notes

Source version checked: `arXiv:2606.24386v2`.

None.
