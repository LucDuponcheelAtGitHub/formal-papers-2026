# MERIT: Efficient In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, structural theorems, complexity
bounds, and probabilistic version-counter lifetime analysis in `arXiv:2607.29173`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *MERIT: Efficient In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes*
- **Author(s)**: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen
- **Copyright**: Copyright © 2026 Zekai Wu, Jiabao Jin, Peng Cheng, Wangze Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29173 (`arXiv:2607.29173v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithmic invariants, structural theorems,
asymptotic complexity bounds, and probabilistic lifetime bounds in Sections 2, 4, and 5 of
`main.tex` (`arXiv:2607.29173`). Sections 3 and 6 report empirical benchmark evaluations
(latency, throughput, and recall across Sift1M, Gist1M, Deep1M/10M/100M, GloVe, and MSong) and
contain no formal mathematical claims.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def:knns`, `main.tex:282-292`): exact $k$-NN and threshold equivalence | `Papers.arxiv_2607_29173.IsExactKNN`, `Papers.arxiv_2607_29173.IsThresholdKNN`, `Papers.arxiv_2607_29173.isExactKNN_iff_isThresholdKNN`, `Papers.arxiv_2607_29173.exists_isExactKNN` |
| Definition 2 (`def:anns`, `main.tex:296-310`): approximate $k$-NN and $\mathrm{Recall@}k$ | `Papers.arxiv_2607_29173.IsApproxKNN`, `Papers.arxiv_2607_29173.recallAtK`, `Papers.arxiv_2607_29173.recallAtK_nonneg`, `Papers.arxiv_2607_29173.recallAtK_le_one`, `Papers.arxiv_2607_29173.recallAtK_eq_one_iff` |
| Algorithm 1 (`alg:anns`, `main.tex:326-346`) & version-filtered search (`main.tex:672`) | `Papers.arxiv_2607_29173.knnSearch`, `Papers.arxiv_2607_29173.knnSearch_length_le`, `Papers.arxiv_2607_29173.knnSearch_nodup`, `Papers.arxiv_2607_29173.knnSearch_mem_reachable`, `Papers.arxiv_2607_29173.knnSearchFiltered`, `Papers.arxiv_2607_29173.knnSearchFiltered_all_valid`, `Papers.arxiv_2607_29173.knnSearchFiltered_mem_reachable` |
| Update latency metrics (`main.tex:388-396`) | `Papers.arxiv_2607_29173.avgLatency`, `Papers.arxiv_2607_29173.updateLatency`, `Papers.arxiv_2607_29173.updateLatency_eq_add_div` |
| Algorithm 2 (`alg:delete`, `main.tex:514-544`): logical invalidation and `MERIT-Delete` | `Papers.arxiv_2607_29173.DynamicGraphIndex`, `Papers.arxiv_2607_29173.DynamicGraphIndex.meritDelete`, `Papers.arxiv_2607_29173.DynamicGraphIndex.markInvalid_not_edgeValid_target`, `Papers.arxiv_2607_29173.DynamicGraphIndex.meritDelete_isolated_in_validDigraph` |
| Candidate recovery & size bound (`main.tex:550, 558, 633-635, 686`) | `Papers.arxiv_2607_29173.recoveredInNeighbors`, `Papers.arxiv_2607_29173.repairCandidateSet`, `Papers.arxiv_2607_29173.recoveredInNeighbors_subset_liveInNeighbors`, `Papers.arxiv_2607_29173.vd_notMem_repairCandidateSet`, `Papers.arxiv_2607_29173.card_repairCandidateSet_le_maxDeg_add` |
| Definitions 3–5 & Algorithm 3 (`alg:repair`, `main.tex:554-655`): MST, Toussaint RNG, $k_r$-MST connectivity, directed edge stream & edge redundancy | `Papers.arxiv_2607_29173.IsMST`, `Papers.arxiv_2607_29173.relativeNeighborhoodGraph`, `Papers.arxiv_2607_29173.isMST_le_relativeNeighborhoodGraph`, `Papers.arxiv_2607_29173.primBackbone_isMST`, `Papers.arxiv_2607_29173.krMstDirectedEdges`, `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_connected`, `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_stronglyConnected`, `Papers.arxiv_2607_29173.krMstRepairGraph_ncard_edgeSet_le`, `Papers.arxiv_2607_29173.krMstRepairGraph_extra_edges_le`, `Papers.arxiv_2607_29173.applyLocalRepair_validDigraph_reachable` |
| Degree-capped `InsertAndPrune(G, u, w, M)` & end-to-end `meritDelete`/`meritRepair` (`main.tex:525-544, 619, 627-655, 672`) | `Papers.arxiv_2607_29173.insertAndPrune`, `Papers.arxiv_2607_29173.insertAndPrune_degreeBounded`, `Papers.arxiv_2607_29173.insertAndPrune_all_edgeValid`, `Papers.arxiv_2607_29173.applyInsertAndPruneEdges_validDigraph_reachable`, `Papers.arxiv_2607_29173.meritRepair`, `Papers.arxiv_2607_29173.meritRepair_validDigraph_reachable`, `Papers.arxiv_2607_29173.meritDelete_meritRepair_spec` |
| Section 4.3 (`main.tex:656-673`) & Section 5.2 deterministic bound (`main.tex:690`): 64-bit versioned edge codec, ABA safety, wrap-around & compaction | `Papers.arxiv_2607_29173.meritEdgeEquiv`, `Papers.arxiv_2607_29173.decodeEdgeVersion_encodeEdgeWord`, `Papers.arxiv_2607_29173.decodeEdgeId_encodeEdgeWord`, `Papers.arxiv_2607_29173.encodeEdgeWord_decode`, `Papers.arxiv_2607_29173.DynamicGraphIndex.stale_edge_invalid_after_reuse_before_wrap`, `Papers.arxiv_2607_29173.DynamicGraphIndex.merit_aba_safe_before_65536`, `Papers.arxiv_2607_29173.DynamicGraphIndex.merit_aba_wrap_at_65536`, `Papers.arxiv_2607_29173.DynamicGraphIndex.compactAdjList_all_edgeValid` |
| Section 5.1 (`main.tex:678-687`): deletion time $O(M\log n + M^2\log M)$ and space $O(nM)$ | `Papers.arxiv_2607_29173.deletionCost_le_const_mul_specialized`, `Papers.arxiv_2607_29173.deletionCost_isBigO`, `Papers.arxiv_2607_29173.completeGraph_edges_le_sq`, `Papers.arxiv_2607_29173.insertAndPrune_directedEdges_work_le`, `Papers.arxiv_2607_29173.deletionCost_repairCandidateSet_le`, `Papers.arxiv_2607_29173.totalStoredEdges_le_card_mul_maxDeg`, `Papers.arxiv_2607_29173.totalSpace_le_three_mul` |
| Section 5.2 (`eq:wrap-bound`, `main.tex:688-700`): $\mathrm{Binomial}(U,1/n)$ law, Chernoff + union bound Eq. `(3)`, unique safe budget $\mu_\delta$, and calibration | `Papers.arxiv_2607_29173.slotCount_hasLaw_binomial`, `Papers.arxiv_2607_29173.prob_slotCount_ge_le`, `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_le`, `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_zero`, `Papers.arxiv_2607_29173.wrapRateFn_pos`, `Papers.arxiv_2607_29173.wrapRateFn_strictAntiOn`, `Papers.arxiv_2607_29173.existsUnique_safeMean`, `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_le_of_le_safeMean`, `Papers.arxiv_2607_29173.merit_calibration_bounds` |

## Formalization Notes

1. **Local RNG pruning and degree-capped global `InsertAndPrune` (Section 4.2, `main.tex:615-619, 644-647`, `arXiv:2607.29173`):**
   As proved in `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_connected` and
   `Papers.arxiv_2607_29173.krMstRepairGraph_rngPrune_stronglyConnected`, for every nonempty
   finite candidate set $C$ and $k_r \ge 1$, the Prim MST backbone $T$ is contained in
   $H \cap \mathrm{RNG}(C)$ (via Toussaint's theorem `isMST_le_relativeNeighborhoodGraph`), so
   open-lune RNG pruning on $C$ unconditionally preserves connectivity and bidirectional
   reachability of the local repair graph $H$. Moreover, `Papers.arxiv_2607_29173.insertAndPrune`,
   `Papers.arxiv_2607_29173.meritRepair`, and `Papers.arxiv_2607_29173.meritDelete_meritRepair_spec`
   formalize the full degree-capped ($\le M$), open-lune RNG-pruned, version-stamped,
   stale-compacting Algorithm 3 + Algorithm 2 pipeline on `DynamicGraphIndex`, proving that
   preserving the MST backbone in the ambient graph requires two sharp boundary conditions:
   - the degree cap $M$ must accommodate the existing valid out-neighbors and $k_r$-MST repair edges (`Papers.arxiv_2607_29173.degree_bound_necessity_counterexample` proves that for $M = 1$ on 3 points, no bidirectional simple graph of max degree $\le 1$ is connected); and
   - no external valid neighbor $z \notin C$ may open-lune occlude an MST backbone edge (`Papers.arxiv_2607_29173.external_vertex_rng_occlusion_counterexample`).

2. **Deletion complexity envelope and operational bounds (Section 5.1, `main.tex:678-687`, `arXiv:2607.29173`):**
   `Papers.arxiv_2607_29173.deletionCost` formalizes the algebraic deletion complexity bound
   $M + ef'_c \log n + |C|^2 \log |C| + |C| k_r M$ (`main.tex:682-686`), incorporating the
   cited bounded beam-search distance-evaluation term $ef'_c \log n$.
   `Papers.arxiv_2607_29173.deletionCost_isBigO` proves the $O(M \log n + M^2 \log M)$
   asymptotic specialization, `Papers.arxiv_2607_29173.deletionCost_repairCandidateSet_le`
   couples the complexity envelope directly to the concrete `DynamicGraphIndex` candidate set
   `repairCandidateSet`, and `Papers.arxiv_2607_29173.completeGraph_edges_le_sq` and
   `Papers.arxiv_2607_29173.insertAndPrune_directedEdges_work_le` prove exact structural bounds on
   $K(C)$ and the operational `krMstDirectedEdges` `InsertAndPrune` work.

3. **Positivity guard, $U = 0$ boundary, and numerical bracketing in Eq. `(3)` (Section 5.2, `main.tex:690-699`, `arXiv:2607.29173`):**
   The Chernoff bound `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_le` assumes $U > 0$ so that
   the mean $\mu = U / n$ is strictly positive (ensuring $\ln(V_{\max}/\mu)$ is well-defined),
   while `Papers.arxiv_2607_29173.prob_maxSlotCount_ge_zero` handles the complementary $U = 0$
   case ($V_{\max} \ge 1$), where the wrap-around event is empty and has probability $0$. For the
   calibration example $V_{\max} = 2^{16} = 65\,536$, $n = 10^8$, and $\delta = 10^{-6}$,
   `Papers.arxiv_2607_29173.merit_calibration_bounds` proves that the unique root $\mu_\delta$
   of $n e^{-g(\mu)} = \delta$ lies strictly in $(63\,501, 63\,502)$ (matching the paper's rounded
   estimate $\mu_\delta \approx 63\,502$ and safe budget $U_{\mathrm{safe}} \approx 6.35 \times 10^{12}$),
   so $\mu = 63\,501$ (`U = 6.3501 × 10^{12}`) strictly meets the $10^{-6}$ bound while
   $\mu = 63\,502$ sits slightly above $10^{-6}$.

## Module Structure

- [`Papers/arxiv_2607_29173/Defs.lean`](Papers/arxiv_2607_29173/Defs.lean): shared `VersionedEdge`, `DynamicGraphIndex`, filtered `Digraph` views, and atomic index transitions.
- [`Papers/arxiv_2607_29173/AnnsSearch.lean`](Papers/arxiv_2607_29173/AnnsSearch.lean): exact/approximate $k$-NN search, `Recall@k`, update latency, and Algorithm 1 (`KnnSearch`) with version filtering.
- [`Papers/arxiv_2607_29173/VersionedEdges.lean`](Papers/arxiv_2607_29173/VersionedEdges.lean): 64-bit edge word codec, Algorithm 2 (`MERIT-Delete`), ABA safety before $2^{16}$, wrap-around at $2^{16}$, and progressive compaction.
- [`Papers/arxiv_2607_29173/LocalRepair.lean`](Papers/arxiv_2607_29173/LocalRepair.lean): candidate recovery, Toussaint's RNG theorem, Prim MST correctness, Algorithm 3 $k_r$-MST connectivity, directed edge stream, and boundary sharpness witnesses.
- [`Papers/arxiv_2607_29173/InsertAndPrune.lean`](Papers/arxiv_2607_29173/InsertAndPrune.lean): degree-capped open-lune RNG `insertAndPrune`, full Algorithm 3 (`meritRepair`), end-to-end `meritDelete_meritRepair_spec`, and Euclidean non-vacuity witness.
- [`Papers/arxiv_2607_29173/Complexity.lean`](Papers/arxiv_2607_29173/Complexity.lean): explicit, index-coupled, and `Asymptotics.IsBigO` deletion time bounds, operational `InsertAndPrune` work bounds, and $O(nM)$ space bounds.
- [`Papers/arxiv_2607_29173/VersionLifetime.lean`](Papers/arxiv_2607_29173/VersionLifetime.lean): exact `Binomial(U, 1/n)` law, Chernoff + union bound Eq. `(3)` via `CslibFrontier.Probability.Chernoff`, $U = 0$ boundary, unique safe budget, and numerical calibration.
