# On $2$-Factors of Hamiltonian Graphs (`arXiv:2605.11288`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg**,
> *On $2$-factors of Hamiltonian graphs*, `arXiv:2605.11288v1`
> (`https://arxiv.org/abs/2605.11288`).

## Overview

The main result (Theorem 1, `thm:main`) establishes a polynomial-factor improvement on the minimum-degree condition guaranteeing that a Hamiltonian graph (more generally, any graph containing a $2$-factor with at most $k$ cycles) contains a $2$-factor consisting of **exactly** $k$ cycles: for every $\delta \in (0, 1]$, there exist $\varepsilon > 0$ and $n_0 \in \mathbb{N}$ such that every $n$-vertex graph $G$ ($n \ge n_0$) with $\delta(G) \ge n^{1-\varepsilon}$ that contains a $2$-factor with at most $k$ cycles ($1 \le k \le \lfloor n^{1-\delta}\rfloor$) also contains a $2$-factor with exactly $k$ cycles.

All paper-specific declarations live inside `namespace Papers.arxiv_2605_11288` and are exported via `Papers/arxiv_2605_11288.lean`. Paper-independent definitions and published geometric-drawing theorems for straight-line embeddings in $\mathbb{R}^2$ are placed in `PaperLib.Combinatorics.PlanarIncidence.{GeometricDrawing,GeometricCrossingPillars}`.

## Module Structure

### Paper modules (`Papers/arxiv_2605_11288/`)

- `Papers/arxiv_2605_11288.lean`: Top-level umbrella module re-exporting all submodules below.
- `Papers/arxiv_2605_11288/Defs.lean`: Core definitions (`IsTwoFactor`, `cycleCount`, `HasTwoFactorWithCycles`, `HasTwoFactorAtMostCycles`, `IsHamiltonCycle`, `FormsC4`, `IsImplantedC4Pair`, `implantedC4Graph`, `manyC4Verts`, `manyC4SetVerts`, `DominatesIn`) and bridges to `SimpleGraph.IsHamiltonian` and `cycleGraph`.
- `Papers/arxiv_2605_11288/Chernoff.lean`: Lemma 2 (`lem:Chernoff`), two-sided multiplicative Chernoff bounds for inhomogeneous sums of independent Bernoulli random variables and for hypergeometric random variables (via `TauCeti.Probability.hypergeometricMeasure` and `PaperLib.Probability.Concentration.*`).
- `Papers/arxiv_2605_11288/Thomassen.lean`: Lemma 3 (`lem:thomassen`), Thomassen's second Hamilton cycle lemma (`thomassen_second_hamilton_cycle`, `thomassen_second_hamilton_cycle_adj`), together with the sharpness lemma `thomassen_empty_counterexample` confirming the tacit nonemptiness condition $S \neq \varnothing$.
- `Papers/arxiv_2605_11288/ThomassenCor.lean`: Corollary 4 (`lem:thomassen_new`), probabilistic corollary preserving a prescribed set of cycle edges $E$ and $B'$-adjacencies (`thomassen_preserve_edges`, `thomassen_preserve_edges_adj`, `thomassen_preserve_edges_degree`).
- `Papers/arxiv_2605_11288/Partition.lean`: Claim 1 (`claim:M`, `claim_M_subset`) and Claim 2 (`claim:R`, `claim_R_common_neighbors`) in the proof of Lemma 7.
- `Papers/arxiv_2605_11288/PartitionLemma.lean`: Lemma 7 (`lm:part`), common-neighbor vertex partition (`graph_common_neighbor_partition`, `graph_pair_common_neighbor_partition`, `graph_common_neighbor_partition_minDegree`).
- `Papers/arxiv_2605_11288/ImplantedHelpers.lean`: Lemma 9 (`lm:covervtxs`, `exists_subgraph_cover_manyC4`) and Lemma 10 (`lm:closeC4`, `exists_subgraph_close_manyC4`).
- `Papers/arxiv_2605_11288/ImplantedCycles.lean`: Lemma 8 (`cor:stage`), existence of a Hamilton cycle preserving a small edge set $E_0$ with at least $n^{2-\eta}$ implanted $C_4$ pairs (`exists_hamiltonCycle_many_implantedC4`, `exists_hamiltonCycle_many_implantedC4_minDegree`).
- `Papers/arxiv_2605_11288/SwitchConfigs.lean`: Cycle-list parameterizations and cycle-splicing bridges.
- `Papers/arxiv_2605_11288/SwitchCases.lean`: Explicit $C_4$-switch constructions increasing the cycle count by $1$ across all four single-cycle and two-cycle configurations (`case1_blue_same_cycle`, `case2_red_crossing_same_cycle`, `case3_red_monotone_two_cycles`, `case4_blue_antimonotone_two_cycles`).
- `Papers/arxiv_2605_11288/SwitchClaim.lean`: Lemma 5 (`lm:crossing`, `lm_crossing`), Lemma 6 (`lm:noncrossing`, `lm_noncrossing`), Claim 3 (`claim:2cycles`, `claim_two_cycles`), and extraction of a `SwitchConfiguration` (`extract_switch_config_of_claim_2cycles`).
- `Papers/arxiv_2605_11288/Switches.lean`: Lemma 11 (`lm:switch`, `lm_switch`), inductive $C_4$-switch lemma increasing the cycle count from $\ell$ to any $k \le n^{1-\delta}$.
- `Papers/arxiv_2605_11288/MainTheorem.lean`: Theorem 1 (`thm:main`, `two_factor_exact_cycles`), its Hamiltonian specialization (`two_factor_exact_cycles_of_isHamiltonian`), and unconditional joint-hypothesis non-vacuity witnesses (`two_factor_exact_cycles_nonvacuous`, `lm_switch_nonvacuous`).

### Shared `PaperLib` modules added

- `PaperLib/Combinatorics/PlanarIncidence/GeometricDrawing.lean`: Straight-line graph drawings in `EuclideanSpace ℝ (Fin 2)` (`SimpleGraph.IsGeneralPositionDrawing`, `SimpleGraph.EdgesCross`, `SimpleGraph.EdgesDisconnected`), convex parabola drawings, two-parallel-line bipartite drawings, and segment intersection characterizations (standard Lean axioms only).
- `PaperLib/Combinatorics/PlanarIncidence/GeometricCrossingPillars.lean`: Unconditional standard-Lean-axioms proofs of the straight-line crossing/disjointness theorems (`SimpleGraph.aapps_three_pairwise_crossing`, `SimpleGraph.gkk_three_pairwise_disconnected`, backed by `DisjointSegmentsBound`, `PolygonalWinding`, `StraightLineRotation`, `StraightLineEuler`, `QuasiPlanarArrangement`, and `QuasiPlanarDischarging`), sorted parabola and two-line corollaries, and base-case and sharpness theorems.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_11288.*`) | Notes |
| --- | --- | --- |
| Theorem 1 (`thm:main`, L404–408) | `two_factor_exact_cycles`, `two_factor_exact_cycles_of_isHamiltonian` | Exact statement + Hamiltonian specialization + `two_factor_exact_cycles_nonvacuous` |
| Lemma 2 (`lem:Chernoff`, L641–645) | `chernoff_bernoulli_sum_abs_ge`, `chernoff_hypergeometric_abs_ge`, `chernoff_hypergeometric_hasLaw_abs_ge` | Both independent Bernoulli sums and hypergeometric distributions |
| Lemma 3 (`lem:thomassen`, L654–658) | `thomassen_second_hamilton_cycle`, `thomassen_second_hamilton_cycle_adj` | Tacit $S \neq \varnothing$ made explicit; sharpness verified by `thomassen_empty_counterexample` |
| Corollary 4 (`lem:thomassen_new`, L667–673) | `thomassen_preserve_edges`, `thomassen_preserve_edges_adj`, `thomassen_preserve_edges_degree` | Preserves $E$ and all $B'$-adjacencies |
| Lemma 5 (`lm:crossing`, L705–707) | `lm_crossing` | Instantiates `SimpleGraph.aapps_three_pairwise_crossing` |
| Lemma 6 (`lm:noncrossing`, L711–713) | `lm_noncrossing` | Instantiates `SimpleGraph.gkk_three_pairwise_disconnected` |
| Lemma 7 (`lm:part`, L732–736) | `graph_common_neighbor_partition`, `graph_pair_common_neighbor_partition`, `graph_common_neighbor_partition_minDegree` | Common-neighbor vertex partition |
| Claim 1 (`claim:M`, L761–763) | `claim_M_subset` | Subset $M \subseteq A$ inside proof of Lemma 7 |
| Claim 2 (`claim:R`, L788–790) | `claim_R_common_neighbors` | Subset $R \subseteq B$ inside proof of Lemma 7 |
| Lemma 8 (`cor:stage`, L835–840) | `exists_hamiltonCycle_many_implantedC4`, `exists_hamiltonCycle_many_implantedC4_minDegree` | Hamilton cycle with $n^{2-\eta}$ implanted $C_4$ pairs |
| Lemma 9 (`lm:covervtxs`, L856–864) | `exists_subgraph_cover_manyC4` | Covering edges for $M_{G,\zeta}(E)$ |
| Lemma 10 (`lm:closeC4`, L890–900) | `exists_subgraph_close_manyC4` | Closing edges for $M_{G,\zeta}(E)$ |
| Lemma 11 (`lm:switch`, L999–1003) | `lm_switch` | Inductive $C_4$-switch lemma + `lm_switch_nonvacuous` |
| Claim 3 (`claim:2cycles`, L1010–1012) | `claim_two_cycles` | Dense bipartite/within-cycle implanted-$C_4$ pair inside proof of Lemma 11 |

Section 6 (`Concluding remarks`, L1374–1469) also poses two open research questions (L1417–1420 and L1464–1469) on prescribed cycle lengths; these are open problems rather than claimed results and are not formalized as theorems.

## Formalization Notes

None.

## Source & Attribution

- **Title:** On $2$-factors of Hamiltonian graphs
- **Authors:** Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg
- **Source:** `arXiv:2605.11288` (https://arxiv.org/abs/2605.11288)
- **Original copyright:** Copyright (c) 2026 the author(s).
- **Source license:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode). Under Section 5 of the CC BY 4.0 license, the original work is provided "as is", without warranties of any kind.
- **Adaptation notice:** This directory contains an AI-authored Lean 4 formalization adapting the mathematical definitions, theorem statements, and proofs of the source paper into machine-checked Lean 4 code. No endorsement by the original authors is implied.
