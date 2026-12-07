# InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search (`arXiv:2608.08751`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search*
- **Author(s)**: Yuemeng Xu, Zongxi Liu, Junyu Long, Yiming Huang, Jiarui Guo, Yangyujia Wang, Jiachen Xu, Dongyuan Yu, Zongwei Lv, Tong Yang
- **Copyright**: Copyright © 2026 Yuemeng Xu, Zongxi Liu, Junyu Long, Yiming Huang, Jiarui Guo, Yangyujia Wang, Jiachen Xu, Dongyuan Yu, Zongwei Lv, Tong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08751 (`arXiv:2608.08751v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

`arXiv:2608.08751` is a heterogeneous CPU–GPU approximate nearest neighbor search (ANNS) systems
paper with no numbered theorem environments in the source manuscript. This Lean 4 package
formalizes all compiled mathematical equations in `main.tex` (Equations (1)–(6) and the §4.3
Residual-PQ lookup and accumulation equations) together with exact correctness, approximation,
communication-volume, and pipelining guarantees of the InSituANN-Flat, InSituANN-PQ, and
snapshot–delta update architectures. All theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical hardware measurements, QPS–Recall
plots, SIMD kernel benchmarks, and wall-clock index build experiments (§5 and Appendices A–H) are
empirical evaluations rather than mathematical claims and are outside the scope of formal proof.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_08751` and are re-exported by
`Papers/arxiv_2608_08751.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_08751/Defs.lean` | Core definitions (`IsTopK`, `IsMinSumTopK`, `IVFIndex`, `batchSqDistMatrix`, `subvec`, `reassemble`, `PQCodebook`, `adcLUT`, `adcDist`, `residualLUT`, `residualADCDist`, `serialMakespan`, `pipeFinishGPU`, `pipeFinishCPU`, `pipelineMakespan`) |
| `Papers/arxiv_2608_08751/IVF.lean` | Top-`K` equivalence and existence, IVF partitioning and cluster-major bijection, exact recovery and probe monotonicity, cluster-radius lower bounds, and Equation (6) batched GEMM L2 expansion |
| `Papers/arxiv_2608_08751/ProductQuantization.lean` | Subspace Pythagorean identity, PQ existence and global product-codebook optimality, exact ADC and Residual-PQ identities and distortion bounds, and Lloyd centroid variance decomposition |
| `Papers/arxiv_2608_08751/HierarchicalPipeline.lean` | Partitioned and two-level chunk–group–query top-`K` merge exactness, fused-first equivalence, InSituANN-PQ recall preservation under bounded residual error, PCIe handoff bounds, producer–consumer pipeline makespan and asymptotic speedup, snapshot–delta exactness, and non-vacuity witness |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2608_08751` | Mathematical Content |
| :--- | :--- | :--- |
| §2.1 Eqs. (1)–(2) (`L339–358`) | `IsMinSumTopK`, `IsTopK`, `isMinSumTopK_iff_isTopK`, `exists_isMinSumTopK`, `IVFIndex.IsCoarseProbe`, `IVFIndex.IsFineResult` | Sum-minimizing top-`K` / top-`P` selection equals threshold dominance and always exists when `K ≤ |U|` |
| §2.1, §3.1, §4.2 (`L326–334`, `467–473`, `584–590`) | `IVFIndex.pairwiseDisjoint_lists`, `IVFIndex.sum_card_lists_eq`, `IVFIndex.exists_listMajorEquiv` | Disjoint inverted lists and bijective cluster-major contiguous host-memory layout `[listOffset i, listOffset i + |L_i|)` |
| §2.1 (`L336–364`) | `IVFIndex.isFineResult_exact_of_full_probe`, `IVFIndex.isFineResult_exact_of_subset`, `IVFIndex.isFineResult_sum_mono`, `IVFIndex.dist_lower_bound_of_mem_list` | Full-probe and covering-probe exact `K`-NN recovery, probe-set monotonicity, and cluster-radius triangle-inequality lower bound |
| §4.1 Eq. (6) (`L544–554`) | `sq_dist_eq_norm_sq_add_sub_two_inner`, `batchSqDistMatrix_eq_norm_sq_sub_two_mul_transpose`, `isTopK_sq_dist_iff_dist`, `isTopK_sq_dist_iff_reduced_score` | Euclidean squared-norm expansion, batched GEMM matrix form `Q Cᵀ`, and order invariance under squaring and dropping `‖q‖₂²` |
| §2.2 Eq. (3) (`L375–386`) | `norm_sq_eq_sum_subvec`, `norm_sub_sq_eq_sum_subvec`, `PQCodebook.exists_isPQCode`, `PQCodebook.isPQCode_iff_global_optimal` | Orthogonal subspace decomposition; independent subspace quantization is globally optimal over all `K^M` product codewords |
| §2.2 Eqs. (4)–(5) (`L390–407`) | `PQCodebook.adcDist_eq_sq_dist_decode`, `PQCodebook.adc_dist_error_le`, `PQCodebook.adcDist_exact_of_decode_eq` | Exact ADC identity `adcDist q code = ‖q - decode code‖₂²` and triangle-inequality distortion bound |
| §4.3 (`L616–644`) | `PQCodebook.residualADCDist_eq_sq_dist`, `PQCodebook.residualPQ_dist_error_le`, `PQCodebook.isPQCode_residual_global_optimal`, `cluster_sq_dist_decomp`, `residual_energy_le_raw_energy`, `residual_energy_lt_raw_energy_of_mean_ne_zero` | Exact Residual-PQ identity `d̃(q, x) = ‖q - (c + r̂)‖₂²`, residual distortion bound, and Lloyd centroid variance decomposition proving residual energy reduction |
| §3.2, §4.1, §4.2, §4.4 (`L510–512`, `567–569`, `597–599`, `673–705`) | `hierarchical_topK_merge_exact`, `twoLevel_chunkGroup_merge_exact`, `fusedFirst_eq_twoLevel_optimal_sum` | Exact global top-`K` optimality of worker/tile/chunk merging, two-level chunk–group–query merging, and fused-first equivalence |
| §1, §2.2, §4.3, §4.4 (`L264–270`, `404–407`, `528–535`, `641–643`, `692–695`) | `IVFIndex.isPQRerankResult_eq_flat_of_budget_ge`, `IVFIndex.isPQRerankResult_exact_of_margin` | Full-budget equivalence of InSituANN-PQ with InSituANN-Flat and exact recall preservation when top-`K` vectors satisfy a `2ε` margin bound |
| §4.1, §4.4, §4.5 (`L562–566`, `692–695`, `724–732`) | `coarse_handoff_total_eq`, `coarse_handoff_lt_full_matrix`, `pq_handoff_total_le` | Exact `B * P` coarse routing traffic (strictly below `B * N_list` for `P < N_list`) and `≤ B * nRerank` PQ handoff bound |
| §4.5 (`L706–722`) | `pipelineMakespan_le_serialMakespan`, `pipelineMakespan_ge_max_sum`, `pipelineMakespan_const`, `pipeline_speedup_le_two`, `pipeline_asymptotic_speedup` | One-batch-deep producer–consumer makespan bounds, steady-state formula `g + c + (n - 1) max(g, c)`, speedup ceiling `≤ 2`, and asymptotic speedup limit `(g + c) / max(g, c)` |
| Appendix A (`L1093–1119`) | `snapshotDelta_topK_exact` | Exactness of merging live main-snapshot and published-delta local top-`K` results over `(mainSet \ deleted) ∪ delta` |
| Joint Non-Vacuity | `insituANN_nonvacuity_witness` | Unconditional non-degenerate `ℝ⁴` witness inhabiting `IVFIndex`, `PQCodebook`, coarse/fine/PQ-rerank search, optimal residual codes, and strict pipeline speedup |

## Formalization Notes

- **Distance metric generality**: `IVFIndex` and Equations (1)–(2) are stated over an arbitrary
  `[PseudoMetricSpace X]`, while Equation (6), subspace PQ (Equations (3)–(5)), and Residual-PQ
  (§4.3) are stated on Mathlib's `EuclideanSpace ℝ (Fin d)` (with `d = M * s` for PQ subspace
  factorization via `finProdFinEquiv`) and general real `[InnerProductSpace ℝ E]`.
- **Squared L2 vs. Euclidean distance**: In §2.2 and §4.3 the paper writes generic `dist` in
  Equations (1)–(5) and squared Euclidean distance `‖·‖₂²` in Equation (6) and §4.3. For
  Asymmetric Distance Computation in Equations (4)–(5), `PQCodebook.adcLUT` uses squared L2
  distance `‖·‖₂²` (consistent with the Residual-PQ lookup table in §4.3) so that summing subspace
  LUT entries in `PQCodebook.adcDist` exactly reconstructs the full squared L2 distance
  `‖q - cb.decode code‖₂²` (`PQCodebook.adcDist_eq_sq_dist_decode`). Moreover,
  `isTopK_sq_dist_iff_dist` verifies that squared L2 and Euclidean `dist` induce identical top-`K`
  selections.
- **One-batch-deep pipeline model**: In §4.5 (`main.tex:716–721`), GPU work for batch `i + 1`
  overlaps with CPU re-ranking for batch `i` through a one-batch-deep handoff buffer. This is
  modeled by `pipeFinishGPU` and `pipeFinishCPU`, where batch `k + 2` begins on the GPU at
  `max (pipeFinishGPU g c (k + 1)) (pipeFinishCPU g c k)` once batch `k` vacates the handoff slot.
- **Compiled source discrepancies**: None.
