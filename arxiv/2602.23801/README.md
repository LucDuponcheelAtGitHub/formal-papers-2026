# Colour Diversity in Spanning Structures under Dirac-Type Conditions (`arXiv:2602.23801v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled TeX of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions*, `Colourful_Hamilton_cycles.tex`) and live inside `namespace Papers.arxiv_2602_23801`.

### 1. Missing Upper Bound in Proposition `\label{prop:pathforest}` (Section 2.1)

- **Source location**: `Colourful_Hamilton_cycles.tex`, Proposition `\label{prop:pathforest}` (lines 324–326) and proof setup (line 339).
- **Note**: The proposition states `2 c < t δ < δ² n / 2` without bounding `t` from above (or `δ ≤ 2`). On line 339, the proof invokes Dirac's theorem to require `t ≤ n / 2`, which follows from `t < δ n / 2` when `δ ≤ 1`, but fails when `δ > 2`. For example, taking `c = 3 / 4`, `δ = 4`, `t = n + 1`, and `G = K_n` for `n ≥ 4` satisfies `2 c < t δ < δ² n / 2` and `δ(G) = n - 1 ≥ (3 / 4) n`, whereas no spanning linear forest on `n` vertices can have `n + 1` connected components.
- **Counterexample and formalization**:
  - Counterexample (`PathForestTheorem.lean`): `prop_pathforest_large_delta_counterexample` proves that for every `n₀ : ℕ`, `n = max n₀ 4`, `G = (⊤ : SimpleGraph (Fin n))`, `δ = 4`, `t = n + 1`, and canonical rainbow coloring satisfy all unguarded hypotheses while `IsEmpty (PathForest G t)` and no `t`-component spanning linear forest exists.
  - Amended statements (`PathForestTheorem.lean`): adding `t ≤ Fintype.card V` (`exists_pathForest_colorCount_ge`) or `δ ≤ 2` (`exists_pathForest_colorCount_ge_of_delta_le_two`) restores the proposition in full generality. Downstream applications (`exists_pathForest_sqrt_colorCount_ge`) take `δ = 4 n^{-1/2} ≤ 2` and `t = ⌊n^{1/2}⌋ ≤ n`.

### 2. Scale Coupling and Integrality in Lemma `\label{lem:reservoir}` (Section 2.2)

- **Source location**: `Colourful_Hamilton_cycles.tex`, Lemma `\label{lem:reservoir}` (lines 590–601).
- **Note**: The lemma assumes `m ≤ ε n / (2 d)` independently of `C > 1` while excluding an arbitrary vertex set `W ⊆ V(G)` with `|W| ≤ C m` and requiring `R ⊆ V(G) \ W` of exact cardinality `|R| = d m`. Whenever `C > 2 d / ε` (for example `d = 1 / 8`, `ε = 1 / 4`, `C = 2`, `m = n`), the bound `|W| ≤ C m` permits `|W| = (1 - d) n + 1`, leaving `|V(G) \ W| = d m - 1 < d m` so no subset `R ⊆ V(G) \ W` of size `d m` (or `⌊d m⌋₊`) exists. In addition, `d m` need not be an integer for arbitrary real `d` and integer `m`.
- **Counterexample and formalization**:
  - Counterexample (`Reservoir.lean`): `lem_reservoir_large_m_counterexample` constructs, for every `n₀ : ℕ`, a complete graph `K_n` (`n = max n₀ 8` divisible by `8`), parameters `d = 1 / 8`, `ε = 1 / 4`, `C = 2`, `m = n`, and `W` of size `n - n / 8 + 1 ≤ C m` for which no `R ⊆ V(G) \ W` has cardinality `⌊d m⌋₊`.
  - Amended statements (`Reservoir.lean`): tightening the scale bound to `m ≤ ε n / (4 C)` and taking target cardinality `⌊d m⌋₊` (`exists_reservoir_set`, and `exists_reservoir_set_eq_mul` when `d m` is a natural number) yields the complete probabilistic reservoir result used in the proof of `\label{thm:main}` (`HamiltonCycle.lean`).

### 3. Integrality and Clique-Forest Edge Bounds in Propositions `\label{Prop:construction}` and `\label{Prop:construction2}` (Sections 1 & 4)

- **Source location**: `Colourful_Hamilton_cycles.tex`, Propositions `\label{Prop:construction}` (lines 265–267) and `\label{Prop:construction2}` (lines 301–303), and Section 4 proofs (lines 856–912).
- **Note**: Both propositions assert exact real-valued edge counts `e(F) = c n` and `e(M) = c n` for arbitrary `1 / 2 < c < 1`, and Section 4 places a linear forest `F` with `c n` edges inside a clique `G[B]` of order `|B| = c n`. Two integrality/forest-size artifacts arise:
  1. For irrational `c ∈ (1 / 2, 1)` (e.g. `c = √2 / 2`), `c n` is not an integer for any `n ≥ 1`, so no subgraph has literally `c n` edges.
  2. Even when `c n = b ∈ ℕ`, a linear forest supported inside a vertex set `B` of cardinality `b ≥ 1` is acyclic and therefore has at most `b - 1` edges (`|E(F)| ≤ b - 1`), not `b`.
- **Counterexample and formalization**:
  - Counterexamples (`SplitJoinConstruction.lean`): `prop_construction_noninteger_witness` (`c = √2 / 2`) and `prop_construction_clique_forest_lt` (`|E(F)| ≤ |B| - 1`).
  - Repaired constructions (`SplitJoinConstruction.lean`, `BipartiteBlockConstruction.lean`): taking `b = ⌈c n⌉₊` on `splitJoinGraph n ⌈c n⌉₊` and `bipartiteBlockGraph n ⌈c n⌉₊` yields constructions with `|E(F)| = ⌈c n⌉₊ - 1`, `|E(M)| = ⌈c n⌉₊ ≥ c n`, and Hamilton-cycle / perfect-matching intersection at most `2 ⌈c n⌉₊ - n < (2 c - 1) n + 2` (equaling `(2 c - 1) n` whenever `c n ∈ ℕ`; `exists_graph_linearForest_hamiltonianCycle_inter_le`, `exists_balancedBipartite_matching_inter_le`).

## Source & Attribution

- **Title**: *Colour diversity in spanning structures under Dirac-type conditions*
- **Author(s)**: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, Zhifei Yan
- **Copyright**: Copyright © 2026 Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, Zhifei Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23801 (`arXiv:2602.23801v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete formalization in Lean 4 of every compiled theorem, proposition, lemma, claim, extremal construction, and open-conjecture statement in `arXiv:2602.23801v1` (`Colourful_Hamilton_cycles.tex`), all enclosed strictly inside `namespace Papers.arxiv_2602_23801` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All three open conjectures discussed in Sections 1 and 5 (`PengYanConjecture`, `ManyColorfulHamiltonCyclesConjecture`, `ColorfulBoundedDegreeTreeConjecture`) are formalized as explicit `Prop` definitions (alongside universe-polymorphic `Fintype` equivalences) in `Conjectures.lean` and are never assumed as axioms or hypotheses by any proved theorem. Four minor statement discrepancies identified during formalization are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

Root export module: [Papers/arxiv_2602_23801.lean](Papers/arxiv_2602_23801/).

- `ColoringDefs.lean` — Edge-coloring color sets, counts (`subgraphColorCount`, `walkColorCount`), rainbow subgraph predicate (`IsRainbowSubgraph`), colored neighborhood API (`coloredNeighbors`, `coloredNeighborsIn`), and proper-coloring bounds.
- `ForestDefs.lean` — Linear forest predicates (`IsLinearForest`, `IsLinearForestSubgraph`, `IsSpanningLinearForest`), `PathForest` decompositions, Dirac forest extraction (`exists_isSpanningLinearForest_of_dirac`), and `IsBalancedBipartite`.
- `Conjectures.lean` — Open conjectures (`PengYanConjecture`, `ManyColorfulHamiltonCyclesConjecture`, `ColorfulBoundedDegreeTreeConjecture`), universe-polymorphic equivalences, and definition benchmarks.
- `PathForestReach.lean` — Path-forest coordinates (`pathIdx`, `posIdx`), predecessor maps (`predVert`, `predEdge`, `predColor`), and iterative reachable color sets (`reachableColors`).
- `PathForestSurgery.lean` — Bridge-cut forest surgery (`surgerySubgraph`), acyclicity, edge count, and connected-component preservation.
- `PathForestTheorem.lean` — Decreasing reachable-color chains (`IsValidChain`), rigidity of color-maximal path-forests (`predColor_ne_of_isColorMaximal`), large-`δ` counterexample, and `\label{thm:pathforest}`.
- `AndersenTheorem.lean` — Andersen's theorem on properly edge-colored complete graphs (`exists_isHamiltonianCycle_top_colorCount_ge`).
- `AbsorbingTuple.lean` — Dirac common-neighbor bound, 4-vertex absorbing tuples (`IsAbsorberTuple`), unabsorbed/absorbed walks, and connector disjointness.
- `AbsorbingPath.lean` — Chain splicing and the absorbing-path lemma (`exists_absorbing_path`).
- `Reservoir.lean` — Probabilistic reservoir construction (`exists_reservoir_set`, `exists_reservoir_set_eq_mul`) and scale-coupling counterexample (`lem_reservoir_large_m_counterexample`).
- `HamiltonCycleMerge.lean` — Induced complementary path-forest extraction, reservoir connector selection, and path-to-cycle merging.
- `HamiltonCycle.lean` — Main colourful Dirac Hamilton cycle theorem (`exists_isHamiltonianCycle_colorCount_ge`), sublinear corollary (`exists_isHamiltonianCycle_colorCount_ge_sublinear`), and complete-graph non-vacuity witness.
- `SplitJoinConstruction.lean` — Extremal split-join graph (`splitJoinGraph`), linear-forest intersection upper bound, integrality/clique-forest witnesses, and finite threshold benchmarks.
- `BipartiteBlockConstruction.lean` — Balanced bipartite block graph (`bipartiteBlockGraph`), horizontal matching overlap bound, and sharp involutive realization.
- `BipartiteDiracMatching.lean` — Hall/Dirac perfect and near-perfect matchings in balanced bipartite graphs, leftover-color neighborhood bounds (`\label{eq:N(v)inM}`, `\label{eq:|N_{C_0}(v, V(M))|}`), and Section 3.2 greedy matching-completion lemma.
- `MatchingTraceback.lean` — Matching hierarchy specification (`IsMatchingHierarchy`), recursive single-round trace-back (`traceback_single`), and `\label{claim:traceback}` (1)–(3).
- `NearPerfectMatching.lean` — Edge-wise `R`-degree double counting and inductive proof of `\label{lem:matchingkey}`.
- `BipartiteMatchingMain.lean` — Near-perfect matching proposition, main bipartite perfect matching theorem, Latin square transversal corollary (`exists_perm_latinSquare_distinct_symbols`), and `K_{3,3}` + `LatinSquare.add (ZMod 3)` witness.

## Source Correspondence

| Source item | Section | Lean declaration(s) |
|:--- |:--- |:--- |
| Andersen's theorem | §1.1 | `exists_isHamiltonianCycle_top_colorCount_ge`, `exists_eventually_isHamiltonianCycle_top_colorCount_ge` |
| `\label{conj:PY}` | §1.1 | `PengYanConjecture`, `pengYanConjecture_iff_forall_fintype` |
| `\label{thm:main}` | §1.1 & §2.2 | `exists_isHamiltonianCycle_colorCount_ge`, `exists_isHamiltonianCycle_colorCount_ge_sublinear` |
| `\label{thm:pathforest}` | §1.1 | `exists_pathForest_sqrt_colorCount_ge`, `exists_isSpanningLinearForest_colorCount_ge` |
| `\label{Prop:construction}` | §1.1 & §4 | `exists_graph_linearForest_hamiltonianCycle_inter_le` |
| `\label{thm:bipartite}` | §1.2 & §3.2 | `exists_isPerfectMatching_colorCount_ge` |
| Latin square corollary | §1.2 | `exists_perm_latinSquare_distinct_symbols` |
| `\label{Prop:construction2}` | §1.2 & §4 | `exists_balancedBipartite_matching_inter_le` |
| `\label{prop:pathforest}` | §2.1 | `exists_pathForest_colorCount_ge`, `exists_pathForest_colorCount_ge_of_delta_le_two` |
| `\label{lem:keyobs}` | §2.1 | `PathForest.predColor_ne_of_isColorMaximal`, `PathForest.predColor_ne_of_isColorMaximal_of_lt` |
| `\label{lem:absorber}` | §2.2 | `exists_absorbing_path` |
| `\label{lem:reservoir}` | §2.2 | `exists_reservoir_set`, `exists_reservoir_set_eq_mul` |
| `\label{prop:matching}` | §3.1 | `exists_isMatching_colorCount_ge` |
| `\label{lem:matchingkey}` | §3.1 | `exists_matchingHierarchy_of_color_lt` |
| `\label{claim:traceback}` | §3.1 | `claim_traceback_one`, `claim_traceback_two`, `claim_traceback_three` |
| Matching completion lemma | §3.2 | `exists_isPerfectMatching_inter_card_ge_of_dirac`, `exists_isPerfectMatching_inter_card_ge` |
| Section 5 conjectures | §5 | `ManyColorfulHamiltonCyclesConjecture`, `ColorfulBoundedDegreeTreeConjecture` |

## Non-Vacuity Witnesses and Benchmarks

- `exists_colorful_hamiltonianCycle_completeGraph_witness` (`HamiltonCycle.lean`): verifies joint satisfiability of the hypotheses and conclusion of `exists_isHamiltonianCycle_colorCount_ge` at `c = 3 / 4` on `⊤ : SimpleGraph (Fin n)` with canonical rainbow coloring `fun e ↦ e.1`.
- `completeBipartite_zmodThree_rainbow_matching_witness` (`BipartiteMatchingMain.lean`): constructs an explicit `3`-color rainbow perfect matching on `completeBipartiteGraph (ZMod 3) (ZMod 3)` colored by `LatinSquare.add (ZMod 3)`.
- Positive and negative benchmarks (`ColoringDefs.lean`, `Conjectures.lean`, `SplitJoinConstruction.lean`, `BipartiteBlockConstruction.lean`): verify `IsRainbowSubgraph` (`pathGraph 4`), `IsLinearForest` (`pathGraph 4` vs. `cycleGraph 4` and `K_{1,3}`), `IsBalancedBipartite` (`K_{3,3}` vs. `K_{2,4}`), and Hamiltonicity/overlap thresholds on `splitJoinGraph 5 3`, `splitJoinGraph 5 2`, and `bipartiteBlockGraph 5 3`.
