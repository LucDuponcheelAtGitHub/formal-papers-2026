# The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of Length 6 Already

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of Length 6 Already*
- **Author(s)**: Nikolai Chukhin, Alexander S. Kulikov, Ivan Mihajlin, Alexander Smal
- **Copyright**: Copyright © 2026 Nikolai Chukhin, Alexander S. Kulikov, Ivan Mihajlin, Alexander Smal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20018 (`arXiv:2608.20018v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all 16 compiled results (4 theorems, 1 proposition, 11 lemmas) plus the exact corollary $\rho_3 = 9/5$ and the Section 3.1 cyclic-spectrum greedy property from `arXiv:2608.20018` in Lean 4 (`v4.36.0`). All definitions and theorems live inside `namespace Papers.arxiv_2608_20018` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero custom axioms.

## Upstream Libraries Reused

- **`Mathlib`**: finite sets, lists, real supremum (`sSup`), relation closures (`Relation.EqvGen`, `Relation.ReflTransGen`), linear arithmetic, and order/cardinality API.
- **`Cslib` / `CslibFrontier`**: `CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST` (`Cslib.Multidigraph.IsEulerianCircuit`), bridged from our finite directed multigraph Euler tour existence theorem (`FinMultidigraph.exists_isEulerianCircuit_of_eulerTour`).

## Formalized Results (1:1 Mapping)

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2608_20018.*`) | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`thm:half-compression`, L237–241) | `half_compression`, `half_compression_nat` | `Greedy.lean` |
| Lemma 2.2 (`lem:endpoint-inheritance`, L244–247) | `endpoint_inheritance` | `Greedy.lean` |
| Lemma 2.3 (`lem:eulerian-optimum`, L263–268) | `eulerian_optimum` | `TrailCovers.lean` |
| Section 3.1 cyclic-spectrum property (L286–305) | `greedyReaches_merge_cspectrum`, `greedyOutput_cspectrum_csubstr` | `LowerBoundK.lean` |
| Theorem 3.1 (`thm:rhok-lower`, L279–281) | `approxRatio_ge_two`, `approxRatio_six_ge_two` | `LowerBoundK.lean` |
| Theorem 4.1 (`thm:lower_3`, L431–433) | `approxRatio_three_ge` | `LowerBound3.lean` |
| Theorem 5.1 (`thm:rho3-upper`, L517–519) | `approxRatio_three_le`, `greedy_ratio_lt_nine_fifths`, `five_mul_greedy_lt_nine_mul_optLen` | `UpperBound3.lean` |
| Corollary ($\rho_3 = 9/5$, Abstract & Section 1) | `approxRatio_three_eq` | `UpperBound3.lean` |
| Lemma 5.2 (`lem:opt-lower`, L546–548) | `optLen_ge_card_add_tau_add_one` | `UpperBound3Setup.lean` |
| Proposition 5.3 (L564–568) | `ratio_lt_five_thirds_of_closed_ge_three` | `UpperBound3Setup.lean` |
| Lemma 5.4 (`lem:terminal-packing`, L614–616) | `two_mul_kappa1_le_kappa2_add_tau_M` | `UpperBound3Setup.lean` |
| Lemma 5.5 (`lem:pair-component-accounting`, L638–641) | `FinMultidigraph.trailCoverNum_eq_sum_weakComponents`, `FinMultidigraph.card_openTrails_in_component` | `TrailCovers.lean` |
| Lemma 5.6 (`lem:trail-accounting`, L682–684) | `two_mul_kappa2_add_sigma_le` | `UpperBound3Budget.lean` |
| Lemma 5.7 (`lem:zero-delta-shape`, L700–703) | `zero_delta_shape`, `zero_delta_vertex_structure` | `UpperBound3Budget.lean` |
| Lemma 5.8 (`lem:isolated-loop-charging`, L763–768) | `isolated_loop_charging` | `UpperBound3Local.lean` |
| Lemma 5.9 (`lem:connector-budget`, L778–782) | `connector_budget` | `UpperBound3Local.lean` |
| Lemma 5.10 (`lem:local-connector-cover`, L802–805) | `local_connector_cover` | `UpperBound3Local.lean` |
| Lemma 5.11 (`lem:M-cover`, L841–844) | `M_trailCoverNum_le` | `UpperBound3.lean` |

## Module Overview

- `Papers/arxiv_2608_20018.lean`: Root umbrella exporting all submodules.
- `Papers/arxiv_2608_20018/Defs.lean`: Overlaps, overlap-merge, Monge inequality, linear and cyclic spectra, `k`-SCS instances, `GREEDY` step/reachability/output relations, and worst-case ratio `approxRatio` ($\rho_k$).
- `Papers/arxiv_2608_20018/Multidigraph.lean`: Finite directed multigraphs, degree imbalances, weak components, trails, maximal trail covers, directed Hierholzer's theorem, and bridge to `Cslib.Multidigraph.IsEulerianCircuit`.
- `Papers/arxiv_2608_20018/TrailCovers.lean`: Component trail-cover accounting (Lemma 5.5), de Bruijn subgraphs, trail spelling, and Pevzner's Eulerian optimum theorem (Lemma 2.3).
- `Papers/arxiv_2608_20018/Greedy.lean`: Endpoint inheritance (Lemma 2.2), half-compression theorem (Theorem 2.1), and deterministic greedy-execution helpers.
- `Papers/arxiv_2608_20018/LowerBound3.lean`: Parameterized length-3 lower-bound family achieving $\rho_3 \ge 9/5$ (Theorem 4.1).
- `Papers/arxiv_2608_20018/LowerBoundK.lean`: Cyclic-spectrum greedy property and parameterized length-$k$ lower-bound family achieving $\rho_k \ge 2$ for every $k \ge 6$ (Theorem 3.1).
- `Papers/arxiv_2608_20018/UpperBound3Setup.lean`: Two-phase greedy decomposition for $3$-SCS (`ThreeGreedyDecomp`), Lemma 5.2, Proposition 5.3, and Lemma 5.4.
- `Papers/arxiv_2608_20018/UpperBound3Budget.lean`: Non-loop trails, loop assignment, free positions, trail budgets, Lemma 5.6, Lemma 5.7, and zero-budget bundles.
- `Papers/arxiv_2608_20018/UpperBound3Components.lean`: Connectors, weak-component cut dichotomy, endpoint/internal bundle assignments, and single-trail absorption of endpoint bundles.
- `Papers/arxiv_2608_20018/UpperBound3Local.lean`: Isolated-in-$\mathcal{M}$ loops, local subgraphs $\mathcal{D}_P$, and Lemmas 5.8, 5.9, and 5.10.
- `Papers/arxiv_2608_20018/UpperBound3.lean`: Non-isolated loop insertion, Lemma 5.11, Theorem 5.1, Corollary $\rho_3 = 9/5$, and non-degenerate joint-hypothesis witnesses (`witness_three_scs_instance`, `witness_eulerian_optimum`).

## Verification

All modules are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe module-system Papers.arxiv_2608_20018`
- `lake exe axioms --module Papers.arxiv_2608_20018`
- `lake exe runLinter --no-build`
