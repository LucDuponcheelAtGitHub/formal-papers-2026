# The Power of the Score Sequence of a Tournament (`arXiv:2607.15260v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all compiled theorems, lemmas, propositions, facts,
corollaries, and remarks in Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`, July 2026), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Power of the Score Sequence of a Tournament*
- **Author(s)**: Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, Sagnik Mukhopadhyay
- **Copyright**: Copyright © 2026 Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, Sagnik Mukhopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15260v1 (`arXiv:2607.15260v1`, July 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2607_15260` across the standalone modules in
[`Papers/arxiv_2607_15260/`](Papers/arxiv_2607_15260/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2607_15260/Defs.lean) | Loopless digraphs, multiset skeletons (`Skeleton`), tournaments (`IsTournament`), `k`-close-to-tournament digraphs (`IsKCloseToTournament`), directed cuts (`inCut`, `outCut`, `cutProfile`), and cycle reversal (`ReversesCycle`, `CycleReversible`, `ReversesDisjointCycles`, `IsCycleReversalInvariant`). |
| [`Characterization.lean`](Papers/arxiv_2607_15260/Characterization.lean) | Eulerian cycle decomposition of balanced arc sets (`balanced_arcFinset_decomp`), **Lemma 3.1(1)**, **Corollary 3.2** / **Theorem 1.2**, **Remark 3.3** (arbitrary vs. edge-disjoint cycle reversals), **Corollary 3.4**, **Corollary 4.1**, and **Theorem 1.1**. |
| [`Reconstruction.lean`](Papers/arxiv_2607_15260/Reconstruction.lean) | Computable Eulerian orientation of even edges (`orientEvenEdges`, `two_mul_card_orientEvenEdges_eq`), demand-network reduction (`demandNetwork`), parametric black-box max-flow reconstruction (`reconstructDigraphWith`, `reconstructDigraphWith_isSome_iff`, `solve_from_skel_inDeg_with`, `solve_from_tournament_inDeg_with`), executable polynomial-time instantiation via `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`, and uniform Word-RAM `O((n + 3)^5)` max-flow execution (`demandNetwork_wordRAM_maxFlow`) (**Lemma 3.1(2)**, **Theorem 1.1**, **Theorem 1.2**). |
| [`SparseRecovery.lean`](Papers/arxiv_2607_15260/SparseRecovery.lean) | Deterministic `O(k log(N + M))`-bit single-pass `k`-sparse vector recovery (`sparseRecoveryAlg`, **Fact 2.1**) via Bertrand prime modular syndromes and Vandermonde/Hankel Prony decoding. |
| [`GraphRecovery.lean`](Papers/arxiv_2607_15260/GraphRecovery.lean) | Deterministic `O(m log n)` / `O(n²)` undirected graph recovery from cut queries (`recoverSimpleGraph`, **Fact 2.2**), directed skeleton & indegree recovery in `≤ 2n + 2n²` directed cut queries (`recoverSkeletonAndInDeg`), and `k`-close complement-cut simulation (`simComplementCut`). |
| [`SublinearModels.lean`](Papers/arxiv_2607_15260/SublinearModels.lean) | Deterministic single-pass streaming (`O(n log n)` bits), directed cut-query (`n` queries), and one-way communication (`O(n log n)` bits) algorithms for tournaments (**Theorem 1.3**, including parametric `*With` max-flow forms) and `k`-close digraphs (**Corollary 1.5**, including parametric `*With` max-flow forms), parametric max-flow post-processing (`solveOnSkelInDegWith`, `solveOnTournamentInDegWith`), `O(n²)` general cut-query templates (`generalDigraphCutQueryAlgWith`), cut-query-to-streaming transfer (**Lemma 5.1**), and cut-query-to-communication simulation (`randCutQueryToPublicCoin`). |
| [`Problems.lean`](Papers/arxiv_2607_15260/Problems.lean) | Formal definitions of all nine digraph problems from Section 2.3 (`s,t`-reachability, strong connectivity, SCC decomposition & `sccCondensationGraph`, acyclicity, topological sorting, global minimum cut, `s,t`-minimum cut, cutwidth, and optimal linear arrangement), polynomial-time classical algorithms via `Cslib.Algorithms.Lean.DFS` and `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` (`stMinCutAlg_augmentations_le`), uniform Word-RAM runtime theorems (`topoSort_wordRAM_lineartime`, `scc_wordRAM_lineartime`, `stMinCut_wordRAM_polytime`), and tournament indegree-sorting optimality (`sortByInDeg_isOptimalCutwidthOrdering`, `sortByInDeg_isOLA`). |
| [`ProblemInvariance.lean`](Papers/arxiv_2607_15260/ProblemInvariance.lean) | Cycle-reversal invariance for all nine problems (including `tournamentSCCDecomp` for SCC decomposition and condensation ordering), `O(n²)` directed cut-query minimum cut (**Corollary 1.6**, concrete and parametric `quadCutQuery*With` forms), and the sublinear upper bounds of **Corollary 1.4** for all `n : ℕ`. |
| [`LowerBounds.lean`](Papers/arxiv_2607_15260/LowerBounds.lean) | Matching general-`n` randomized public-coin communication (`Ω(n)` bits), single-pass streaming (`Ω(n)` bits), and directed cut-query (`Ω(n / log n)` queries) lower bounds for all nine tournament problems (**Corollary 1.4**, value, ordering, and `cor_algs_lower_sccCondensation` condensation variants, with `k = n / 3`, `(n - 3) / 3`, `n / 2`, and `3 ≤ n` for `s,t`-reachability and `s,t`-minimum cut) via Set Disjointness (`Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`) and Yao's principle (`Cslib.Communication.PublicCoin.Solves.exists_distributionalError_le`). |
| [`Separation.lean`](Papers/arxiv_2607_15260/Separation.lean) | Minimum Feedback Arc Set on Tournaments (`fastSize`), randomized single-pass semi-streaming `(1 + ε)`-approximation via Johnson–Lindenstrauss random sign projections (`Cslib.Probability.signProjection`, `fastStreamAlg`), and cut-query `o(n)`-approximation impossibility (`baseTour` vs. `flippedTour`, **Proposition 5.2**). |
| [`Witnesses.lean`](Papers/arxiv_2607_15260/Witnesses.lean) | Concrete intended-domain non-vacuity witnesses on `Fin 5` (`witness_distinct_equiv_tournaments`, `witness_kclose_strict`, `witness_acyclic_and_strongly_connected`). |

## Mapping to Compiled Source Results

Every numbered theorem, lemma, proposition, fact, corollary, and remark in
`arXiv:2607.15260v1` (`main.tex`) is formalized in `namespace Papers.arxiv_2607_15260`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`thm:tour-comb`, L263) | `tournament_determinedByInDeg_iff_cycleReversalInvariant`, `solve_from_tournament_inDeg`, `solve_from_tournament_inDeg_with`, `demandNetwork_wordRAM_maxFlow` |
| Theorem 1.2 (`thm:gendig-comb`, L273) | `determinedBySkelIndeg_iff_cycleReversalInvariant`, `solve_from_skel_inDeg`, `solve_from_skel_inDeg_with`, `demandNetwork_wordRAM_maxFlow` |
| Theorem 1.3 (`thm:cycinv`, L286) | `thm_cycinv_streaming`, `thm_cycinv_streaming_with`, `thm_cycinv_cutQuery`, `thm_cycinv_cutQuery_with`, `thm_cycinv_communication`, `thm_cycinv_communication_with` |
| Corollary 1.4 (`cor:algs`, L294) | Upper bounds: `cor_algs_upper_bundle`, `cor_algs_upper_cutQuery_and_comm`, `topoSort_wordRAM_lineartime`, `scc_wordRAM_lineartime`, `stMinCut_wordRAM_polytime`; Lower bounds: `cor_algs_lower_acyclic`, `cor_algs_lower_cutwidth_val`, `cor_algs_lower_ola_val`, `cor_algs_lower_strongConn`, `cor_algs_lower_stReachable`, `cor_algs_lower_scc`, `cor_algs_lower_sccCondensation`, `cor_algs_lower_globalMinCut`, `cor_algs_lower_stMinCut`, `cor_algs_lower_topoSort`, `cor_algs_lower_cutwidth_ord`, `cor_algs_lower_ola_ord` |
| Corollary 1.5 (`cor:kclose`, L312) | `cor_kclose_streaming`, `cor_kclose_streaming_with`, `cor_kclose_cutQuery`, `cor_kclose_cutQuery_with`, `cor_kclose_communication`, `cor_kclose_communication_with` |
| Corollary 1.6 (`cor:quadcutq`, L323) | `cor_quadcutq_stMinCut`, `cor_quadcutq_stMinCut_with`, `cor_quadcutq_globalMinCut`, `cor_quadcutq_globalMinCut_with` |
| Fact 2.1 (`fact:sp-rec`, L383) | `sparseRecoveryAlg`, `sparseRecovery_fact` |
| Fact 2.2 (`fact:graph-req-cq`, L387) | `recoverSimpleGraph`, `undirected_graph_recovery_fact`, `undirected_graph_recovery_sparse_bound`, `undirected_graph_recovery_dense_bound` |
| Lemma 3.1 (`lem:main`, L419) | (1) `skelIndegEquiv_iff_reversesDisjointCycles`, `skelIndegEquiv_iff_cycleReversible`; (2) `two_mul_card_orientEvenEdges_eq`, `reconstructDigraphWith_mem_equivClass`, `reconstructDigraphWith_isSome_iff`, `reconstructDigraph_mem_equivClass`, `reconstructDigraph_isSome_iff`, `reconstructDigraph_augmentations_le`, `demandNetwork_wordRAM_maxFlow` |
| Corollary 3.2 (`cor:maincombnec`, L481) | `determinedBySkelIndeg_iff_cycleReversalInvariant` |
| Remark 3.3 (L485) | `cycleReversible_iff_reversesDisjointCycles` |
| Corollary 3.4 (`cor:cut-invariance`, L546) | `cutProfile_eq_of_skelIndegEquiv`, `cutProfile_eq_of_mem_equivClass` |
| Corollary 4.1 (`cor:tour-indeg`, L578) | `tournament_inDeg_eq_iff_reversesDisjointCycles`, `tournament_inDeg_eq_iff_cycleReversible` |
| Lemma 5.1 (`lem:qry-solve-semi-str`, L637) | `lem_qry_implies_streaming_tournament`, `lem_qry_implies_streaming_kclose` |
| Proposition 5.2 (`prop:qrystrsep`, L656) | `prop_qrystrsep_streaming`, `prop_qrystrsep_cutQuery_det`, `prop_qrystrsep_cutQuery_rand` |

## Upstream Libraries Reused

This formalization directly reuses the following upstream components from `Mathlib`, `Cslib`, and
`CslibFrontier`:

- **Digraphs & query trees**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Cslib.FreeM`,
  `Cslib.Query.ValueQuery`.
- **Graph algorithms & Word-RAM complexity**: `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`
  (max-flow / min-cut reconstruction and cut solvers), `Cslib.Algorithms.Lean.DFS.dfs`,
  `DFS.sccs` (Kosaraju SCC condensation), `DFS.topologicalSort`,
  `Cslib.Algorithms.WordRAM.DFS.{topoProgram, sccProgram}` (`O(n + m)` Word-RAM execution), and
  `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_edmondsKarp_program` (`O((n + 1)^5)` Word-RAM
  max-flow and `s,t`-min-cut execution).
- **Streaming & communication complexity**: `Cslib.Streaming.Algorithm`, `Cslib.Streaming.Randomized`,
  `Cslib.Streaming.Randomized.ecomplexityFun_le_of_spaceLE`, `Cslib.Communication.Protocol`,
  `Cslib.Communication.PublicCoin`, `Cslib.Communication.disjointness`,
  `Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`, and
  `Cslib.Communication.PublicCoin.Solves.exists_distributionalError_le`.
- **Probability & sketching**: `Cslib.Probability.signProjection` and
  `Cslib.Probability.dens_lt_abs_norm_signProjection_sq_sub_le` (Achlioptas / Johnson–Lindenstrauss
  random sign projection).

## Formalization Notes

- **Black-box max-flow reduction and Word-RAM runtime modeling**: Lemma 3.1(2), Theorems 1.1–1.3,
  and Corollaries 1.4–1.6 build an exact `O(m)`-arc bipartite flow network `demandNetwork` (on
  `n + 2` vertices and at most `2 * S.edgeCount + n` positive-capacity arcs) paired with exact
  edge-peeling (`two_mul_card_orientEvenEdges_eq`). Correctness is proved parametrically for *any*
  exact `(s,t)`-max-flow black box via `reconstructDigraphWith_isSome_iff`,
  `solve_from_skel_inDeg_with`, `solve_from_tournament_inDeg_with`, `thm_cycinv_*_with`,
  `cor_kclose_*_with`, `generalDigraphCutQueryAlgWith_spec`, and `cor_quadcutq_*_with` (establishing
  a `1`-call max-flow reduction overhead on `demandNetwork`), while the concrete
  `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` instantiation proves polynomial augmentation
  bounds (`reconstructDigraph_augmentations_le`, `stMinCutAlg_augmentations_le`) alongside exact
  streaming space, cut-query count, and one-way communication bit bounds. Uniform Word-RAM runtime
  bounds are formally proved for the flow and graph subroutines (`demandNetwork_wordRAM_maxFlow`
  in `≤ C * (n + 3) ^ 5` steps, `stMinCut_wordRAM_polytime` in `≤ C * (n + 1) ^ 5` steps,
  `topoSort_wordRAM_lineartime` in `≤ 128 * (n + edgeCount G + 1)` steps, and
  `scc_wordRAM_lineartime` in `≤ 256 * (n + edgeCount G + 1)` steps on `Cslib.WordRAM`). The
  external `O(m^{1+o(1)})` almost-linear max-flow solver of van den Brand et al. (FOCS 2023) is
  supported via the parametric `*With` black-box interface rather than axiomatized, so every
  declaration rests solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **General-`n` Corollary 1.4 statements**: `cor_algs_upper_bundle` is stated for every `n : ℕ`
  (quantifying `∀ s t : Fin n` inside the `(s, t)`-parameterized problems and establishing the
  SCC partition, full Kosaraju condensation `IsSCCCondensation`, and linear condensation
  SCC-graph `sccCondensationGraph` order in clause (3)). Matching randomized lower bounds in
  `LowerBounds.lean` (`cor_algs_lower_*`, including `cor_algs_lower_sccCondensation`) hold for
  general vertex counts `n : ℕ` (with `k = n / 3`, `(n - 3) / 3`, `n / 2`, and `3 ≤ n` for the
  two-terminal problems `stReachable` and `stMinCut`).
- **Cutwidth & OLA optimal ordering on tournaments**: `Problems.lean` proves explicitly that
  sorting tournament vertices in non-decreasing order of indegree (`sortByInDeg`) simultaneously
  minimizes both cutwidth and linear arrangement cost in polynomial time.
- **FAST semi-streaming sketch**: `Separation.lean` formalizes Proposition 5.2's `(1 + ε)`-
  approximation via a single-pass integer Rademacher sketch backed by
  `Cslib.Probability.signProjection` using `fastSketchSpaceBits n ε = O((n log² n) / ε²)` bits
  and failure probability at most `1 / 3` for all `n : ℕ` and `ε > 0`.
