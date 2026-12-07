# An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination (`arXiv:2605.20526`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kleitos Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast
Domination* (`arXiv:2605.20526`), proving all 19 compiled definitions, structural theorems,
state-digraph lemmas, peel-one-ball lemmas, and both main Word-RAM algorithmic complexity theorems
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorems and zero sorries.

## Source & Attribution

- **Title**: *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination*
- **Author(s)**: Kleitos Papadopoulos
- **Copyright**: Copyright © 2026 Kleitos Papadopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20526 (`arXiv:2605.20526`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Algorithmic Model

Every theorem in the paper — including the Section 2 structural results of Dunbar et al. (2006)
and Heggernes–Lokshtanov (2006) — is proved unconditionally under standard Lean axioms. Both
Algorithm 1 (`Fast-Path-Broadcast`) and Algorithm 2 (`Fast-Optimal-Broadcast`) are formalized as
single uniform, width-blind (`¬prog.ReadsWidth`), randomness-free (`prog.IsRandFree`) Word-RAM
programs (`Cslib.WordRAM.Program .standard` and `Cslib.WordRAM.Code .standard`, compiled via
`CslibFrontier.Computability.WordRAM.Realization`) with explicit `ExecBounded` working-space
envelopes and exact step-count bounds (`O(s^3)` time / `O(s^3)` space for Algorithm 1, and
`O(n^5)` time / `O(n^3)` working space for Algorithm 2).

All Lean declarations reside inside `namespace Papers.arxiv_2605_20526` and are re-exported from
`Papers/arxiv_2605_20526.lean`.

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`main.tex:80`) | `exists_fastPathBroadcast_program` | `WordRAM/PathAlgo.lean` |
| Theorem 1.2 (`thm:general-main`, `main.tex:84`) | `exists_fastOptimalBroadcast_program` | `WordRAM/GeneralAlgo.lean` |
| Lemma 2.1 (`lem:efficient-optimum`, `main.tex:105`) | `exists_efficient_optimal_broadcast` | `Structure.lean` |
| Theorem 2.2 (`thm:HLstructure`, `main.tex:125`) | `exists_path_or_cycle_optimal_broadcast` | `Structure.lean` |
| Corollary 2.3 (`cor:peel`, `main.tex:136`) | `exists_peel_optimal_broadcast` | `Structure.lean` |
| Lemma 3.1 (`lem:intersection`, `main.tex:155`) | `ball_intersection_iff` | `Defs.lean` |
| Lemma 3.2 (`lem:tight`, `main.tex:169`) | `disjoint_ball_adj_iff_dist_eq`, `disjoint_and_adj_of_dist_eq` | `Defs.lean` |
| Definition 4.1 (State, `main.tex:203`) | `OrientedState` | `StateDigraph.lean` |
| Lemma 4.2 (`lem:containment`, `main.tex:479`) | `stateDigraph_containment` | `StateDigraph.lean` |
| Lemma 4.3 (`lem:dag`, `main.tex:493`) | `stateDigraph_leftSide_card_lt`, `stateDigraph_acyclic` | `StateDigraph.lean` |
| Lemma 4.4 (`lem:soundness`, `main.tex:521`) | `statePathBroadcast_sound` | `StateDigraph.lean` |
| Lemma 4.5 (`lem:completeness`, `main.tex:552`) | `exists_statePath_of_optimalPathBroadcast` | `StateDigraph.lean` |
| Algorithm 1 (`alg:path`, `main.tex:627`) | `pathCoreProg`, `fastPathBroadcastProg` | `WordRAM/PathAlgo.lean` |
| Theorem 4.6 (`thm:path`, `main.tex:652`) | `pathCoreProg_spec`, `exists_fastPathBroadcast_program` | `WordRAM/PathAlgo.lean` |
| Algorithm 2 (`alg:general`, `main.tex:680`) | `generalCoreProg`, `fastOptimalBroadcastProg` | `WordRAM/GeneralCore.lean`, `WordRAM/GeneralAlgo.lean` |
| Lemma 5.1 (`lem:candidatefeasible`, `main.tex:716`) | `peelEmpty_isDominatingBroadcast`, `peelSingleton_isDominatingBroadcast`, `peelExtend_isDominatingBroadcast` | `GeneralTheory.lean` |
| Lemma 5.2 (`lem:no-singleton-peel`, `main.tex:731`) | `residual_card_ne_one_of_efficient` | `GeneralTheory.lean` |
| Lemma 5.3 (`lem:optconsidered`, `main.tex:742`) | `exists_peel_optimal_candidate` | `GeneralTheory.lean` |
| Theorem 5.4 (`thm:general`, `main.tex:784`) | `generalCoreProg_spec`, `exists_fastOptimalBroadcast_program` | `WordRAM/GeneralAlgo.lean` |

## Module Structure

- `Papers/arxiv_2605_20526/Defs.lean`: closed balls, open neighborhoods, broadcasts, efficiency,
  domination graphs `G_f`, `γ_b(G)`, `γ_path(G)`, eccentricities, radius, radial bounds, and
  Section 3 metric lemmas.
- `Papers/arxiv_2605_20526/Structure.lean`: degree-at-most-2 path/cycle characterization and
  unconditional proofs of Lemma 2.1, Theorem 2.2, and Corollary 2.3.
- `Papers/arxiv_2605_20526/StateDigraph.lean`: `OrientedState`, `stateDigraph` (`D(H)`),
  requirement values `reqValue` (`Req`), and Lemmas 4.2–4.5.
- `Papers/arxiv_2605_20526/GeneralTheory.lean`: peel-one-ball broadcasts (`peelSingletonBroadcast`,
  `peelExtendBroadcast`) and Lemmas 5.1–5.3.
- `Papers/arxiv_2605_20526/WordRAM/Layout.lean`: graph encoding `encodeGraph`, `PathCtx` cubic
  workspace layout, bounded-space uniform program lifting
  (`exists_bounded_standard_program_of_realizesBounded`), and range fill/copy primitives.
- `Papers/arxiv_2605_20526/WordRAM/APSP.lean`: `O(s^3)` Floyd–Warshall APSP and `O(s^2)`
  eccentricity/radius routines.
- `Papers/arxiv_2605_20526/WordRAM/Components.lean` & `ComponentsSpec.lean`: Phase 2 `O(s^3)`
  residual connected-component labeling via decreasing-radius DSU.
- `Papers/arxiv_2605_20526/WordRAM/ReqTable.lean`: Phase 3 `O(s^3)` requirement-value table `Req`
  and slot decoding to `OrientedState`.
- `Papers/arxiv_2605_20526/WordRAM/PathDP.lean`, `PathDPBest.lean` & `PathDPSpec.lean`: Phase 4
  `O(s^3)` topological dynamic programming, best-sink selection, and predecessor-pointer broadcast
  reconstruction.
- `Papers/arxiv_2605_20526/WordRAM/PathAlgo.lean`: Algorithm 1 (`pathCoreProg`,
  `fastPathBroadcastProg`) and Theorem 1.1 / Theorem 4.6 (`exists_fastPathBroadcast_program`).
- `Papers/arxiv_2605_20526/WordRAM/GeneralResidual.lean` & `GeneralCore.lean`: `GeneralCtx`
  reusable `O(n^3)` workspace, residual-subgraph and peeling subroutines, `O(n^5)` memory-operation
  bound, and width-`w` history validity.
- `Papers/arxiv_2605_20526/WordRAM/GeneralAlgo.lean`: residual graph isomorphism transport,
  subroutine correctness, standalone `fastOptimalBroadcastProg`, and Theorem 1.2 / Theorem 5.4
  (`exists_fastOptimalBroadcast_program`).
- `Papers/arxiv_2605_20526/Witnesses.lean`: concrete non-degenerate intended-domain witnesses on
  `P_6` (`rad(P_6) = 3`, `γ_b(P_6) = γ_path(P_6) = 2 < 3`), including concrete `OrientedState`s,
  a directed arc in `D(P_6)`, and joint instantiation of both Word-RAM main theorems.
- `Papers/arxiv_2605_20526.lean`: top-level umbrella module re-exporting all submodules.

## Upstream Reuse

This formalization builds directly on:

- `Mathlib`: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Metric`, `SimpleGraph.Diam`,
  `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `Digraph`.
- `Cslib` & `CslibFrontier`: `Cslib.WordRAM` (`Program`, `Code`, `Runs`, `step`, `Data`,
  `InputFits`, `Fits`, `Basis.standard`, `Basis.exact`), `Cslib.DataStructure.Memory`,
  `Cslib.WordRAM.Realization` (`RealizesBounded`, `WordEncoding`, `iterate`, `memoryCost`,
  `ValidHistory`, `ExecBounded`), `Cslib.Algorithms.WordRAM.Karger` (`flattenMatrix`,
  `inputPrefix`, `stripRand`).

## Formalization Notes

No mathematical discrepancies were found in the compiled text of `arXiv:2605.20526`. Every compiled
definition, lemma, corollary, and theorem is formalized faithfully as stated. As noted in Section 1
and Section 5 of the paper, the standing assumption in the main text is $|V| \ge 2$, with the
one-vertex graph handled by the convention $\gamma_b(K_1) = \gamma_{\mathrm{path}}(K_1) = 0$; both
standalone Word-RAM theorems explicitly cover $n = 1$ (returning $0$ and the zero broadcast) as
well as $n \ge 2$.
