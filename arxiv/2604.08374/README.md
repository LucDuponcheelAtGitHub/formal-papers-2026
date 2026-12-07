# City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall (`arXiv:2604.08374v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, data-structure encodings,
algorithmic invariants, complexity bounds, and space-syntax metric properties in Alex Hodge and
Melissa Barrientos Triñanes, *City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall*
(`arXiv:2604.08374v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall*
- **Author(s)**: Alex Hodge, Melissa Barrientos Triñanes
- **Copyright**: Copyright © 2026 Alex Hodge, Melissa Barrientos Triñanes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08374v1 (`arXiv:2604.08374v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal mathematical definitions, equations, algorithmic invariants,
compression and complexity bounds, and space-syntax metric properties from Sections 1–3, 4.2–4.3,
and 6 of `main.tex` (`arXiv:2604.08374v1`):

1. **Geometric visibility graphs and edge-density scaling** (`Papers/arxiv_2604_08374/VisibilityGraph.lean`,
   `main.tex:138-141, 164-172, 245-263, 680-692`): 2D Euclidean grid visibility graphs with
   obstacles and bounded or unlimited visibility radius, radius monotonicity, obstacle
   antitonicity, uniform degree bound `(2 * ⌊r / s⌋₊ + 1) ^ 2 - 1`, linear edge scaling
   `|E| = O(|V|)` under bounded radius, and exact quadratic edge growth `2 * |E| = |V| * (|V| - 1)`
   in obstacle-free unlimited-radius domains.
2. **Delta-compressed CSR and unsigned LEB128 varints** (`Papers/arxiv_2604_08374/DeltaCSR.lean`,
   `main.tex:274-360`): unsigned LEB128 encoding and streaming decoding
   (`InformationTheory.IsPrefixFree`, streaming round-trip, exact `1`-byte / `2`-byte / `k`-byte
   length characterizations), `CompressedCsr` representation, lossless `NeighborIter` row decoding
   from `CompressedCsr.ofSimpleGraph`, bridge to `Cslib.Algorithms.WordRAM.DFS.csrOffset`, exact
   `4×` and `≥ 2×` compression-ratio bounds, and vertex-permutation / Hilbert-reordering invariance.
3. **HyperLogLog sketches, chunked GPU reduction, 4-bit packing, and estimators**
   (`Papers/arxiv_2604_08374/HyperLogLog.lean`, `main.tex:204-215, 373-396, 491-533`): `HllSketch`
   register-wise max-union semilattice, 64-bit SplitMix64 finalizer hash, exact equivalence between
   chunked shared-memory GPU decode-union and sequential/setwise union, 4-bit nibble packing
   bijection `(Fin 16 × Fin 16) ≃ UInt8` and `N * 2 ^ p` double-buffer byte footprint, and
   monotonicity of the Flajolet harmonic-mean and small-range linear-counting estimators.
4. **HyperBall algorithm (Equations (1)–(3), Algorithm 1)** (`Papers/arxiv_2604_08374/HyperBall.lean`,
   `main.tex:95-106, 217-237, 362-466, 785-798`): Equation (1) distance-sum identity (depth-limited
   and global, with `G.diam` specialization on connected graphs), Equation (2) propagation invariant
   proving `hyperballState G init t v` equals the HLL sketch of the exact `t`-hop closed ball
   `G.closedBallFinset v t`, ball and register stabilization at `maxComponentDiam G`, active
   ball-expansion count `min d (maxComponentDiam G)`, Algorithm 1 termination bound
   `≤ min d (maxComponentDiam G + 1)` for every deterministic HLL estimator, exact count
   `min d (maxComponentDiam G + 1)` and exact distance-sum recovery under exact cardinalities,
   `O(min(d, D + 1) · |E| · 2 ^ p)` work bounds, strict speedup condition over all-pairs BFS, and
   exact depth-proportional work scaling.
5. **Space-syntax VGA metrics, sharp bounds, and non-degenerate witnesses**
   (`Papers/arxiv_2604_08374/VGAMetrics.lean`, `main.tex:144-155, 322-333, 405-435, 583-588, 964-970`):
   exact component sizes `N_v`, Visual Mean Depth sharp `[1, N_v / 2]` bounds with equality
   characterization and zero denominator relative-error amplification, Relative Asymmetry in
   `[0, 1]`, Integration [P-value], Teklenburg Integration global `1 / (3 * ln 2)` Lipschitz
   stability, Integration [HH] strict rank-order reversal, local control conservation, upstream
   `PaperLib` bridges for connectivity and clustering coefficient, isomorphism invariance of all
   VGA metrics, and concrete non-degenerate witnesses (L-shaped 2D obstacle corridor, `pathGraph 4`,
   and `HllSketch 2` pipeline).

Sections 4 and 5 of the preprint report empirical hardware benchmarks (laptop RTX 3080 Ti CUDA
timings, `depthmapXcli` accuracy correlations, and the Valdivia, Chile urban case study) rather
than formal mathematical theorems, and are therefore outside the formal proof scope.

## Module Structure & Source Correspondence

| Module | Source locations (`main.tex`, `arXiv:2604.08374v1`) | Key declarations (`Papers.arxiv_2604_08374.*`) |
| :--- | :--- | :--- |
| [Papers/arxiv_2604_08374/VisibilityGraph.lean](Papers/arxiv_2604_08374/VisibilityGraph.lean) | §§2.1–2.2, 3.1, 4.3 (`L138-141`, `L164-172`, `L245-263`, `L680-692`) | `gridPoint`, `visibilityGraph`, `gridVisibilityGraph`, `degree_gridVisibilityGraph_le`, `two_mul_card_edgeFinset_gridVisibilityGraph_le`, `two_mul_card_edgeFinset_gridUnlimitedVisibilityGraph_empty` |
| [Papers/arxiv_2604_08374/DeltaCSR.lean](Papers/arxiv_2604_08374/DeltaCSR.lean) | §3.2 (`L274-360`) | `leb128Encode`, `leb128DecodeOne`, `isPrefixFree_range_leb128Encode`, `leb128Encode_length_le_iff`, `CompressedCsr`, `CompressedCsr.decodeRow_ofSimpleGraph`, `CompressedCsr.data_length_eq_csrOffset_of_lt_128`, `permuteGraphIso`, `card_closedBallFinset_permuteGraph` |
| [Papers/arxiv_2604_08374/HyperLogLog.lean](Papers/arxiv_2604_08374/HyperLogLog.lean) | §§2.3, 3.3–3.4 (`L204-215`, `L373-396`, `L491-533`) | `HllSketch`, `splitMix64`, `chunkedUnion_eq_foldUnion`, `foldUnion_map_eq_sup`, `nibbleEquiv`, `unpackNibble_packedNibbleMax`, `doubleBufferBytes_eq`, `hllRawEstimate_mono`, `hllLinearCounting_mono` |
| [Papers/arxiv_2604_08374/HyperBall.lean](Papers/arxiv_2604_08374/HyperBall.lean) | §§1, 2.3, 3.3, 4.3 (`L95-106`, `L224-228` Eq. (1), `L387-392` Eq. (2), `L401-466` Eq. (3) / Algorithm 1, `L785-798`) | `sumDist_eq_hyperball_sum`, `Connected.sumDist_eq_hyperball_sum_diam`, `hyperballState_eq_sup_closedBallFinset`, `hyperballState_eq_of_ge_maxComponentDiam`, `card_activeBallSteps_eq_min`, `hyperballRunSteps_hll_le`, `hyperballRunSteps_exact_eq`, `hyperballRunSumD_exact_eq_sumDist`, `hyperballTotalWork_le_of_no_isolated`, `hyperballExactWork_depth_proportional` |
| [Papers/arxiv_2604_08374/VGAMetrics.lean](Papers/arxiv_2604_08374/VGAMetrics.lean) | §§2.1, 3.2–3.3, 4.2, 6 (`L144-155`, `L322-333`, `L405-435`, `L583-588`, `L964-970`) | `componentSize`, `visualMeanDepth`, `one_le_visualMeanDepth`, `visualMeanDepth_le_half_componentSize`, `rel_error_visualMeanDepthFromSum`, `relativeAsymmetry_mem_Icc`, `integrationPValue_exact_mem_Icc`, `abs_integrationTekl_sub_le`, `integrationHH_lt_iff`, `sum_visualControl_eq_card_nonisolated`, `visualMeanDepth_iso`, `witness_lShaped_visibilityGraph`, `witness_pathGraph_four_vga_and_csr`, `witness_hll_pipeline` |
| [Papers/arxiv_2604_08374.lean](Papers/arxiv_2604_08374/) | Root package re-export | Re-exports all five submodules |

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.edist`, `SimpleGraph.diam`,
  `SimpleGraph.ediam`, `SimpleGraph.Iso`, `EuclideanSpace ℝ (Fin 2)`, `segment`,
  `InformationTheory.IsPrefixFree`, `Real.log`, `Real.logb`.
- **`PaperLib`**: `SimpleGraph.closedBallFinset` (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`),
  `SimpleGraph.sphereFinset` and `SimpleGraph.vertexClusteringCoeff`
  (`PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`), and `SimpleGraph.degreeCentrality`
  (`PaperLib.Combinatorics.SimpleGraph.Centrality.Basic`).
- **`CslibFrontier`**: `Cslib.Algorithms.WordRAM.DFS.csrOffset`
  (`CslibFrontier.Algorithms.WordRAM.DFS.CSR`), bridging uncompressed CSR edge-offset counts to
  delta-compressed byte streams.

## Formalization Notes

1. **Algorithm 1 convergence-detection iteration count (`main.tex:101-102, 411-415, 459, 785-786`, `arXiv:2604.08374v1`)**:
   The text states that Algorithm 1 stops when $\max_v (\hat{c}_t[v] - \hat{c}_{t-1}[v]) \le 0.5$,
   converging in at most $D$ iterations (or $\min(d, D)$ iterations under depth limit $d$), where
   $D$ is the graph diameter. While every closed ball $B(v, t)$ and HLL register array reaches its
   fixed point by iteration $D$ (`Papers.arxiv_2604_08374.hyperballState_eq_of_ge_maxComponentDiam`)
   and the number of iterations up to $d$ on which at least one ball grows is exactly
   $\min(d, D)$ (`Papers.arxiv_2604_08374.card_activeBallSteps_eq_min`), the post-step increment
   criterion $\max_v (\hat{c}_t[v] - \hat{c}_{t-1}[v]) \le 0.5$ in Algorithm 1 (`main.tex:459`)
   requires one additional confirmation iteration $t = D + 1$ whenever some node discovers at least
   one new vertex at distance $D$. The concrete compiling witness
   `Papers.arxiv_2604_08374.hyperballRunSteps_exact_pathGraph_three` verifies on `pathGraph 3`
   ($D = 2$) that under exact cardinalities Algorithm 1 executes $3 = D + 1$ iterations before
   breaking, while the extra iteration contributes $(D + 1) \cdot 0 = 0$ and leaves the accumulated
   distance sum exact (`Papers.arxiv_2604_08374.hyperballRunSumD_exact_eq_sumDist`). Both the
   exact `min d (maxComponentDiam G)` active-expansion theorem and the universal
   `≤ min d (maxComponentDiam G + 1)` stopping-loop bound are formalized.
2. **Hillier–Hanson diamond normalization (`main.tex:424-425`, `arXiv:2604.08374v1`)**:
   The text defines Integration [HH] as the reciprocal of Real Relative Asymmetry (`RRA`), citing
   Hillier and Hanson (1984) without writing the explicit $D_k$ formula in the paper.
   `Papers.arxiv_2604_08374.realRelativeAsymmetry` and `Papers.arxiv_2604_08374.integrationHH`
   therefore take any positive diamond value `dVal > 0`, ensuring the strict rank-order reversal
   theorem (`Papers.arxiv_2604_08374.integrationHH_lt_iff`) and isomorphism invariance hold
   uniformly.
3. **Teklenburg Integration formula (`main.tex:426`, `arXiv:2604.08374v1`)**:
   `Papers.arxiv_2604_08374.integrationTekl` follows `main.tex:426` verbatim as
   `Real.logb 2 ((md + 2) / 3)`, proving non-negativity for `md ≥ 1`, strict monotonicity, and the
   Lipschitz error bound `Papers.arxiv_2604_08374.abs_integrationTekl_sub_le` quantifying the
   robustness observation in Section 6 (`main.tex:968-969`).
4. **Unbounded `ℕ` HLL registers vs. 4-bit nibble packing (`main.tex:373-381, 444, 520-533`, `arXiv:2604.08374v1`)**:
   `Papers.arxiv_2604_08374.HllSketch` models standard HyperLogLog registers with unbounded `ℕ`
   values, whereas the 4-bit packed register layout (`Papers.arxiv_2604_08374.nibbleEquiv`,
   `Papers.arxiv_2604_08374.packedNibbleMax`, and `Papers.arxiv_2604_08374.doubleBufferBytes_eq`)
   is formalized separately on `Fin 16` without an explicit clamping bridge between `ℕ` and `Fin 16`.
