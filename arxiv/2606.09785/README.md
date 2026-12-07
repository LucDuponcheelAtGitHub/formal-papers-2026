# Biclique Decompositions from Welzl Orders

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*"Biclique decompositions from Welzl orders"* (`arXiv:2606.09785`).

## Source & Attribution

- **Title**: *Biclique decompositions from Welzl orders*
- **Author(s)**: Jean Cardinal, Rose McCarty, Yelena Yuditsky
- **Copyright**: Copyright © 2026 Jean Cardinal, Rose McCarty, Yelena Yuditsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09785 (`arXiv:2606.09785`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all compiled definitions, lemmas, theorems, and corollaries in
`main.tex` inside `namespace Papers.arxiv_2606_09785`, verified
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
zero megatheorem axioms:

- **Core biclique decompositions & Welzl orders** (`thm:main`, `lem:bipbc_from_cont`,
  `thm:bc_from_avg_cont`, `thm:VCalt`, `thm:widthcont`, `lem:mstub`, `lem:mstlb`, `thm:mstalg`,
  `lem:ordalg`, `thm:alg`): proved unconditionally, including an explicit `TimeM`-instrumented
  `O(n² log n)` randomized algorithm (`bicliqueDecompAlg`), weighted Haussler packing,
  low-crossing spanning trees, and exact DFS-preorder contiguity bounds.
- **Width-parameter graph classes** (`cor:width`): proved **unconditionally** under standard Lean
  axioms for bounded twin-width (`SimpleGraph.HasBoundedTwinWidth`, via a self-contained
  Marcus–Tardos / mixed-minor linear neighborhood complexity proof), bounded rank-width
  (`SimpleGraph.HasRankwidthLe`), bounded flip-width (`HasBoundedFlipWidth`, via a self-contained
  hideout proof of `η_G(m) ≤ (k * 2^k + 1) * m` from radius-2 flip-width `≤ k`, sharpening
  Bonamy–Geniet `[BG25]`, `arXiv:2504.08266`), and bounded merge-width (`HasBoundedMergeWidth`, via
  a self-contained proof of Dreier–Toruńczyk's reduction `mw_{2r}(G) ≤ w → fw_r(G) ≤ w + 2^w`).
  The fifth branch (monadically dependent classes via `FirstOrder.Language` FO transductions,
  `IsMonadicallyDependent`) takes the almost-linear neighborhood complexity conjecture announced
  as `[monDep26]` at `main.tex:243` (subsequently posted as `arXiv:2607.10941`) as an explicit
  named `Prop` hypothesis (`MonadicallyDependentAlmostLinearConjecture`).
- **Applications** (Sections 3.1–3.4):
  - *Zarankiewicz problem & optimality* (`lemma:sizeviaZarankiewicz`, Section 3.1 Corollary,
    `thm:LBZarankiewicz`, `thm:LB`): proved unconditionally, including a full self-contained proof
    of Kollár–Rónyai–Szabó Theorem 3.1 (`KollarRonyaiSzabo.lean`) and Alon–Rónyai–Szabó projective
    norm graphs over `GaloisField`.
  - *Adjacency-matrix multiplication* (`thm:mult` and almost-linear remark): proved unconditionally
    in `TimeM` (`MatrixMult.lean`).
  - *Quantum circuit complexity* (`lem:localComplStabilizer`, `lem:pivotStabilizer`,
    `thm:quantumCircuit`, `lem:intervalCircle`): proved unconditionally on
    `CslibFrontier.Computability.Circuit.Quantum.Basic` (`GraphStates.lean`, `QuantumCircuit.lean`,
    `ComparabilityDecomp.lean`, `IntervalCircle.lean`).
  - *Single-source & all-pairs shortest paths* (`lem:sssp` and Section 3.4 APSP theorem): proved
    unconditionally in `TimeM` (`ShortestPaths.lean`).

Two minor discrepancies in the source preprint (`main.tex:348` and `main.tex:639`) are documented
in `## Formalization Notes` below, each accompanied by a compiling counterexample theorem and a
sharp repair from which all downstream results follow without loss.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2606_09785.MonadicallyDependentAlmostLinearConjecture` — almost-linear
    neighborhood complexity of monadically dependent graph classes (announced as `[monDep26]` at
    `main.tex:243`; subsequently posted by Dreier, Mählmann, McCarty, Pilipczuk, and Toruńczyk as
    unrefereed preprint `arXiv:2607.10941`). Used by:
    `Papers.arxiv_2606_09785.cor_width_monadicallyDependent`.

## Upstream Library Reuse

This formalization directly reuses upstream definitions and theorems from `Mathlib`, `Cslib`,
`CslibFrontier`, and `PaperLib`:

- **`Cslib.Algorithms.Lean.TimeM`**: `TimeM`, `TimeM.tick`, `TimeM.ret_bind`, `TimeM.time_bind`
  for all instrumented deterministic and randomized algorithms (`IntervalTree.lean`,
  `ContiguityDecomp.lean`, `TreeOrder.lean`, `PrimMST.lean`, `HammingMST.lean`,
  `Algorithms.lean`, `MatrixMult.lean`, `ShortestPaths.lean`).
- **`CslibFrontier.Computability.Circuit.Quantum.Basic`**: `Cslib.Quantum.Qubits`,
  `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`,
  `Cslib.Quantum.Circuit.IsOver`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.ket`
  (`GraphStates.lean`, `QuantumCircuit.lean`).
- **`PaperLib.Combinatorics.SimpleGraph.TwinWidth.Basic`**: `SimpleGraph.HasBoundedTwinWidth`
  (`TwinWidthLinear.lean`, `WidthClasses.lean`).
- **`PaperLib.Combinatorics.SimpleGraph.RankWidth.Basic`**: `SimpleGraph.HasRankwidthLe`
  (`RankWidthLinear.lean`, `WidthClasses.lean`).
- **`PaperLib.Combinatorics.SimpleGraph.BicliquePartition.Basic`**: `SimpleGraph.IsBicliquePartition`
  (`Defs.lean`, `IsBicliqueDecomposition.to_isBicliquePartition`).
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.edist`, `SimpleGraph.IsTree`,
  `GaloisField`, `Algebra.norm`, `Nat.exists_prime_lt_and_le_two_mul`, `FirstOrder.Language`,
  `PMF`, `Matrix.unitaryGroup`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `Biclique`, `bicliqueCoverSize`, `IsBicliqueCover`, `IsBicliqueDecomposition`, `openNeighborhoodComplexity`, `HasPolyNeighborhoodComplexity`, `HasLinearNeighborhoodComplexity`, `contiguity`, `totalContiguity`, `neighborhoodHammingDist`, `minSpanningTreeHammingWeight` |
| `IntervalTree.lean` | Dyadic `IntervalTree`, `O(n)` `maximalNodesTimeM`, `dyadic_interval_decomp_counterexample_sixteen` |
| `ContiguityDecomp.lean` | `bicliqueDecompOfOrdering`, `buildBicliqueDecompTimeM`, sharp repair of `lem:bipbc_from_cont`, `thm:bc_from_avg_cont` |
| `TreeOrder.lean` | `RootedTree.preorderTimeM`, Euler-tour / DFS-preorder contiguity bound (`lem:mstlb`) |
| `WelzlOrders.lean` | Weighted Haussler packing, `thm:VCalt`, `thm:widthcont`, existential biclique decompositions |
| `RankWidthLinear.lean` | Unconditional linear neighborhood complexity & `O(n log² n)` decompositions for bounded rank-width |
| `MixedMinors.lean` | Self-contained Marcus–Tardos / mixed-minor matrix bound for twin-width |
| `TwinWidthLinear.lean` | Unconditional linear neighborhood complexity & `O(n log² n)` decompositions for bounded twin-width |
| `WidthClasses.lean` | Genuine flip-width, merge-width, and monadic-dependence carriers + all branches of `cor:width` |
| `PrimMST.lean` | `O(n²)` Prim's MST algorithm in `TimeM` |
| `HammingMST.lean` | `O(n² log n)` randomized `O(log n)`-approximate Hamming MST (`thm:mstalg`) |
| `Algorithms.lean` | `lem:mstub`, `lem:mstlb`, `lem:ordalg`, `thm:alg`, and `thm:main` |
| `KollarRonyaiSzabo.lean` | Self-contained proof of Kollár–Rónyai–Szabó Theorem 3.1 |
| `Zarankiewicz.lean` | `HasKstSubgraph`, `lemma:sizeviaZarankiewicz`, Section 3.1 Corollary, `thm:LBZarankiewicz`, `thm:LB` |
| `MatrixMult.lean` | `bicliqueMatVecTimeM`, `bicliqueMatMatTimeM`, `fastAdjMatrixMulAlg`, `thm:mult`, almost-linear remark |
| `GraphStates.lean` | `{H, S, CZ}` stabilizer basis, `graphState`, `localComplement`, `localComplStabilizer_literal_counterexample`, sharp repair of `lem:localComplStabilizer` |
| `QuantumCircuit.lean` | `pivot`, `pivot_comm`, `lem:pivotStabilizer`, `thm:quantumCircuit` |
| `ComparabilityDecomp.lean` | 1D/2D comparability, clique, and permutation-graph biclique decompositions |
| `IntervalCircle.lean` | `RealInterval`, `intervalGraph`, `circleGraph`, `lem:intervalCircle` |
| `ShortestPaths.lean` | Auxiliary digraph `D`, `O(s)` BFS (`lem:sssp`), `O(n² log² n)` APSP (Section 3.4) |
| `Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses on `P_4`, `C_4`, and 3-interval families |

## Theorem Mapping (`main.tex` to Lean)

| Source label (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_09785` | Status |
| :--- | :--- | :--- |
| `thm:main` (`main.tex:213-220`) | `main_bicliqueDecomp_poly_timeM`, `main_bicliqueDecomp_linear_timeM`, `exists_bicliqueDecomp_of_polyNeighborhoodComplexity`, `exists_bicliqueDecomp_of_linearNeighborhoodComplexity` | Unconditional |
| `cor:width` (`main.tex:243-246`) | `cor_width_twinWidth`, `cor_width_rankWidth`, `cor_width_flipWidth`, `cor_width_mergeWidth`; conditional on `[monDep26]`: `cor_width_monadicallyDependent` | Unconditional for twin/rank/flip/merge-width; explicit conjecture hyp for monadically dependent |
| `O(log² n)`-contiguity remark (`main.tex:250`) | `exists_bicliqueDecomp_of_sqLogContiguity` | Unconditional |
| `lem:bipbc_from_cont` (`main.tex:341-350`) | `bicliqueDecomp_of_contiguity`, `bicliqueDecomp_of_contiguity_le_one`, `dyadic_interval_decomp_counterexample_sixteen` | Sharp repair (see Formalization Notes) |
| `thm:bc_from_avg_cont` (`main.tex:364-370`) | `exists_bicliqueDecomp_of_totalContiguity`, `exists_bicliqueDecomp_of_totalContiguity_log`, `bicliqueDecompOfOrdering_size_le`, `buildBicliqueDecompTimeM_time_le` | Unconditional |
| `thm:VCalt` (`main.tex:384-390`) | `exists_lowCrossing_spanningTree_of_poly` | Unconditional |
| `thm:widthcont` (`main.tex:393-402`) | `contiguity_le_of_polyNeighborhoodComplexity`, `contiguity_le_of_linearNeighborhoodComplexity` | Unconditional |
| `lem:mstub` (`main.tex:412-425`) | `minSpanningTreeHammingWeight_le_two_mul_totalContiguity` | Unconditional |
| `lem:mstlb` (`main.tex:432-445`) | `sum_intervalCount_of_dfsPreorder_le`, `orderingOfSpanningTreeTimeM_spec` | Unconditional |
| `thm:mstalg` (`main.tex:453-458`) | `approxHammingMST_timeM` | Unconditional |
| `lem:ordalg` (`main.tex:460-472`) | `approxTotalContiguityOrder_timeM` | Unconditional |
| `thm:alg` (`main.tex:478-485`) | `bicliqueDecompAlg_timeM` | Unconditional |
| `lemma:sizeviaZarankiewicz` (`main.tex:505-510`) | `card_edgeFinset_le_of_bicliqueCover_of_free` | Unconditional |
| Section 3.1 Corollary (`main.tex:514-518`) | `card_edgeFinset_le_of_polyNeighborhoodComplexity_of_free` | Unconditional |
| `thm:LBZarankiewicz` (`main.tex:523-527`) | `exists_bipartite_kstFree_many_edges` (via `kollar_ronyai_szabo_card_solutions_le`) | Unconditional |
| `thm:LB` (`main.tex:529-535`) | `exists_polyNeighborhoodComplexity_bicliqueCover_lowerBound` | Unconditional |
| `thm:mult` & almost-linear remark (`main.tex:546-573`) | `bicliqueMatVecTimeM_ret`, `bicliqueMatMatTimeM_ret`, `fastAdjMatrixMul_timeM`, `fastAdjMatrixMul_almostLinear_timeM` | Unconditional |
| `lem:localComplStabilizer` (`main.tex:637-640`) | `localComplement_stabilizerCircuit`, `localComplStabilizer_literal_counterexample` | Sharp repair (see Formalization Notes) |
| Pivot symmetry (`main.tex:643`) | `pivot_comm` | Unconditional |
| `lem:pivotStabilizer` (`main.tex:792-795`) | `pivot_stabilizerCircuit` | Unconditional |
| `thm:quantumCircuit` (`main.tex:800-803`) | `graphState_stabilizerCircuit_of_bicliqueDecomp`, `exists_stabilizerCircuit_size_le_linear` | Unconditional |
| `lem:intervalCircle` (`main.tex:822-826`) | `exists_bicliqueDecomp_intervalGraph`, `exists_bicliqueDecomp_circleGraph` | Unconditional |
| `lem:sssp` (`main.tex:848-851`) | `bicliqueDigraph_edge_count`, `bicliqueDigraph_edist_eq_two_mul`, `bfsFromBicliqueCover_timeM_spec` | Unconditional |
| Section 3.4 APSP Theorem (`main.tex:858-860`) | `bicliqueAPSPTimeM_spec`, `fastAPSP_timeM` | Unconditional |

## Formalization Notes

1. **Dyadic interval decomposition bound in Lemma `lem:bipbc_from_cont` (`main.tex:348`, `arXiv:2606.09785`)**:
   In the proof of Lemma `lem:bipbc_from_cont`, the preprint writes that each contiguous interval
   in an `n`-element dyadic interval tree decomposes into at most `⌈log₂ n⌉` maximal dyadic
   intervals (at most one per level of the tree), leading to the stated per-vertex multiplicity
   bound `(k + 1) ⌈log₂ n⌉`. In a binary interval tree, however, an interior interval can select
   up to two maximal canonical nodes per level (one on the left boundary path and one on the right
   boundary path), giving up to `2 ⌈log₂ n⌉` maximal canonical nodes per interval.
   - **Witness**: `Papers.arxiv_2606_09785.dyadic_interval_decomp_counterexample_sixteen`
     (`IntervalTree.lean`) proves unconditionally under standard Lean axioms that for `n = 16`
     (`⌈log₂ 16⌉ = 4`), the single contiguous interval `[1, 14]` decomposes into `6 > 4` maximal
     dyadic intervals `[(1, 2), (2, 4), (4, 8), (8, 12), (12, 14), (14, 15)]`.
   - **Sharp repair**: Using the exact `≤ 2 ⌈log₂ n⌉` bound per interval (`IntervalTree.maximalNodes_fin_length_le`),
     `Papers.arxiv_2606_09785.bicliqueDecomp_of_contiguity` (`ContiguityDecomp.lean`) proves
     the per-vertex multiplicity bound `(2 * contiguity G + 1) * Nat.clog 2 n` (and recovers the
     literal `(contiguity G + 1) * Nat.clog 2 n` bound when `contiguity G ≤ 1` in
     `bicliqueDecomp_of_contiguity_le_one`). All downstream asymptotic bounds (`thm:bc_from_avg_cont`,
     `thm:alg`, `thm:main`, and all Section 3 applications) hold unchanged.

2. **Vertex gate in Lemma `lem:localComplStabilizer` (`main.tex:639`, `arXiv:2606.09785`)**:
   The statement of Lemma `lem:localComplStabilizer` writes that `|G * v⟩` is obtained from `|G⟩`
   by applying `H S H` to qubit `v` and `S` to each neighbor of `v`. With `S = diag(1, i)`
   (`main.tex:606-608`), the standard local-complementation unitary of Van den Nest, Dehaene, and
   De Moor `[LCEquiv]` applies `√(-i X) = H S† H = H S³ H` on `v` together with `S` on each
   neighbor of `v` (equivalently `H S H` on `v` paired with `S† = S³` on each neighbor).
   - **Witness**: `Papers.arxiv_2606_09785.localComplStabilizer_literal_counterexample`
     (`GraphStates.lean`) proves unconditionally under standard Lean axioms that on the 2-vertex
     complete graph `K_2` at vertex `0`, applying `[H_0, S_0, H_0, S_1]` to `|K_2⟩` does not equal
     `c • |K_2 * 0⟩` for any global phase `c : ℂ` (its amplitudes at `|00⟩` and `|01⟩` are `+1/2`
     and `-1/2`, whereas `|K_2 * 0⟩ = |K_2⟩` has amplitude `+1/2` at both).
   - **Sharp repair**: `Papers.arxiv_2606_09785.localComplement_stabilizerCircuit`
     (`GraphStates.lean`) proves that applying `H S³ H` on qubit `v` and `S` on each neighbor of
     `v` gives a stabilizer circuit of exact size `5 + deg_G(v)` mapping `|G⟩` to `|G * v⟩` with
     exact global phase `+1`. Both `lem:pivotStabilizer` (`pivot_stabilizerCircuit`) and
     `thm:quantumCircuit` (`graphState_stabilizerCircuit_of_bicliqueDecomp`) follow directly with
     no change to their statements or asymptotic bounds.
