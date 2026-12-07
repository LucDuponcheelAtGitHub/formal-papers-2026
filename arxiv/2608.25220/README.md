# FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving (`arXiv:2608.25220v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Orientation of Figure 3 in the Proofs of Propositions F.4 and F.5**
   - **Source location**: Appendix F.1, Figure 3, Proposition F.4, and Proposition F.5 in `arXiv:2608.25220v1`.
   - **Statement discrepancy / proof-figure note**: Both Propositions F.4 and F.5 are mathematically true as stated. In their proofs, the text evaluates the candidate cuts at 1-indexed $(i, j) = (2, 2)$ and substitutes $h_{22} = 1$, $t_2^{11} = 0$ (for `v1-EC1`: $h_{22} \le t_2^{11}$) and $s_2^{33} = 0$ (for `v1-EC2`: $h_{22} \le s_2^{33}$) to obtain $1 \le 0$, citing the $N = 3$ tiling depicted in Figure 3. However, Figure 3 depicts the horizontally reflected $3 \times 3$ tiling whose holes lie on the anti-diagonal $(1, 3), (2, 2), (3, 1)$ (`0`-indexed `(0, 2), (1, 1), (2, 0)`), with $2 \times 1$ vertical tiles covering rows $1..2$ in column $1$ and rows $2..3$ in column $3$; accordingly, the matrices printed in Figure 3 have $t_2^{11} = 1$ and $s_2^{33} = 1$, so the anti-diagonal tiling in Figure 3 satisfies both candidate cuts across all rows and columns.
   - **Formalized counterexample and repair (`Papers/arxiv_2608_25220/RectangularTiling.lean`)**:
     - `Papers.arxiv_2608_25220.imo6AntiDiagVars_feasible_and_satisfies_cuts` (and `imo6AntiDiagVars_isOptimal`) formalizes the exact $3 \times 3$ anti-diagonal assignment printed in Figure 3 and verifies that it is feasible (and optimal, using 4 tiles) while satisfying both `imo6CutV1EC1` and `imo6CutV1EC2`.
     - `Papers.arxiv_2608_25220.imo6MainDiagVars` formalizes the horizontally reflected $3 \times 3$ tiling with main-diagonal holes $(1, 1), (2, 2), (3, 3)$ (`0`-indexed `(0, 0), (1, 1), (2, 2)`), which has $h_{22} = 1$, $t_2^{11} = 0$, and $s_2^{33} = 0$ exactly as written in the text proofs, is feasible and optimal with objective value $4$ (`imo6MainDiagVars_isOptimal`), and proves both unmodified Proposition statements (`not_admitsCut_imo6CutV1EC1`, `not_admitsCut_imo6CutV1EC2`, and `imo6MainDiagVars_isOptimal_and_excluded_by_cuts`).

## Source & Attribution

- **Title**: *FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving*
- **Author(s)**: Henry Robbins, Connor Lawless, Madeleine Udell, Ellen Vitercik
- **Copyright**: Copyright © 2026 Henry Robbins, Connor Lawless, Madeleine Udell, Ellen Vitercik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25220 (`arXiv:2608.25220v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical definitions, optimization formulations, lemmas,
propositions, and proofs of `arXiv:2608.25220v1` inside `namespace Papers.arxiv_2608_25220`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
`megatheorem` axioms and no unproved conjecture hypotheses.

- **Formalized mathematical scope**: Sections 3–4 and Appendices A, B, and F — including concrete
  matrix-and-lattice mixed-integer linear programming (MILP) formulations (`LinearMILP`) and the
  general parametric `MILPFormulation` representation, injective finite-alphabet binary rational
  variable encodings (`FormulationEncoding`), polynomial-time constructive reformulations
  (`ReformulationConstruction`, `ConstructiveReformulation`,
  `InstantiatedConstructiveReformulation`), Audet reformulations (`AudetReformulation`), and
  Quasi-Karp equivalence (`QuasiKarpEquivalence`) on deterministic multi-stack Turing machines;
  the implications from constructive reformulation to Audet reformulation and Quasi-Karp
  equivalence (Proposition 4.6); the objective-level attained-value bijection and cardinality
  obstruction (Lemma F.6); Dantzig-Fulkerson-Johnson (DFJ) and Miller-Tucker-Zemlin (MTZ)
  formulations of the traveling salesman problem (TSP), their constructively verified
  reformulation, their four-city linear-relaxation separation, and invalidity proofs for three
  candidate TSP cutting planes (Propositions F.1–F.3); the $N \times N$ rectangular tiling
  formulation with one hole per row and column, $3 \times 3$ optimality proofs, and invalidity
  proofs for two candidate cutting planes (Propositions F.4–F.5; see `## Formalization Notes` for a
  formalization note on Figure 3); and bidirectional non-reformulation proofs under the identity
  parameter mapping for the Air Traffic Management (ATM, Proposition F.7), UN Humanitarian
  Disaster Response Hub (UNHDR, Proposition F.8), and World Food Program (WFP, Section F.2.3)
  formulation pairs.
- **Empirical / software scope boundary**: Sections 5–6 and Appendices C–E, G–H describe the
  `FLARE` and `FLARE-NL` software pipelines, prompt templates, dataset packaging, and empirical
  LLM accuracy/cost evaluations, and state no mathematical theorems.

## Module Map

| Module | Contents & Main Results |
|:--- |:--- |
| `Papers/arxiv_2608_25220/Formulations.lean` | `MILPFormulation`, concrete matrix-halfspace `LinearMILP` (`Matrix.halfspacePolyhedron` $\cap$ `mixedIntPoints`, `constraintFun`, `toMILPFormulation`), injective binary rational encodings (`FormulationEncoding`, `encodeRatVec_injective`, `LinearMILP.encoding`), `IsOptimal`, `HasOptimal`, `attainedValues`, `AdmitsCut`, and `addCut` (Definition 3.1, Footnote 2, Listing 1). |
| `Papers/arxiv_2608_25220/Reformulations.lean` | `MILPReformulation`, polynomial-time `ReformulationConstruction`, `ConstructiveReformulation`, `InstantiatedConstructiveReformulation`, `AudetReformulation`, and `QuasiKarpEquivalence`; `ConstructiveReformulation.audetReformulation`, `InstantiatedConstructiveReformulation.quasiKarpEquivalence`, and `constructive_implies_audet_and_quasiKarp` (Definitions 4.1, 4.3, 4.4, Proposition 4.6); `bijOn_attainedValues` and `cardinal_attainedValues_eq` (Lemma F.6); `AdmitsCut.constructiveReformulation`; and non-bijective slack-lifting witness `liftedSlack_milpReformulation_and_card_ne`. |
| `Papers/arxiv_2608_25220/TSPFormulations.lean` | `TSPInstance`, `MTZVars`, `dfjFormulation`, `mtzFormulation`, integer-arc equivalence `mtzFeasible_iff_listing` (Listing 2), binary encodings `dfjEncoding` / `mtzEncoding` / `dfjBinaryEncoding` / `mtzBinaryEncoding`, and reformulation theorems `mtzMILPReformulationDFJ`, `mtz_constructiveReformulation_dfj`, `mtz_audetReformulation_dfj`, and `mtz_quasiKarpEquivalence_dfj`. |
| `Papers/arxiv_2608_25220/TSPCuttingPlanes.lean` | Linear-programming relaxations `dfjLPFeasible` and `mtzLPFeasible`, four-city fractional separation `exists_mtzLPFeasible_not_dfjLPFeasible`, two-city and three-city tours (`tspTwoTourVars`, `tspThreeTourVars`), and cutting-plane invalidity theorems `not_admitsCut_tspCutV1EC3`, `not_admitsCut_tspCutV2EC1`, and `not_admitsCut_tspCutV2EC2` (Propositions F.1–F.3). |
| `Papers/arxiv_2608_25220/RectangularTiling.lean` | `IMO6Instance`, `ColInterval`, `IMO6Vars`, `imo6Formulation`, `imo6CutV1EC1`, `imo6CutV1EC2`, $3 \times 3$ lower bound `four_le_imo6Formulation_obj_three`, optimal tilings `imo6AntiDiagVars_isOptimal` and `imo6MainDiagVars_isOptimal`, and invalidity theorems `not_admitsCut_imo6CutV1EC1`, `not_admitsCut_imo6CutV1EC2`, and `imo6MainDiagVars_isOptimal_and_excluded_by_cuts` (Propositions F.4–F.5). |
| `Papers/arxiv_2608_25220/InvalidReformulations.lean` | ATM (`atmInefficientFormulation`, `atmEfficientFormulation`) and UNHDR (`unhdrInefficientFormulation`, `unhdrEfficientFormulation`) formulations, attained-value characterizations on `atmSingleInstance` (`{-2}` vs. `{-1, 0}`) and `unhdrCounterexample M` (`{1}` vs. continuum `[1/2, 1]`), and bidirectional non-reformulation theorems `atm_not_constructive_either_direction`, `atm_not_reformulationConstruction_either_direction`, `unhdr_not_constructive_either_direction`, and `unhdr_not_reformulationConstruction_either_direction` (Propositions F.7–F.8). |
| `Papers/arxiv_2608_25220/WorldFoodProgram.lean` | Partitioned-`Digraph` WFP network parameters (`WFPInstance`, `WFPSimplePath`), path-based and node-based formulations (`wfpInefficientFormulation`, `wfpEfficientFormulation`), shared-optimum separation theorems via transshipment cycles (`wfpCycleInstance_optimal_zero_and_attainedValues`) and excess-demand shipping (`wfpExcessDemandInstance_optimal_zero_and_attainedValues`), and bidirectional non-reformulation theorems `wfp_not_constructive_either_direction` and `wfp_not_reformulationConstruction_either_direction` (Section F.2.3). |
| `Papers/arxiv_2608_25220.lean` | Root umbrella module re-exporting all seven modules above. |
