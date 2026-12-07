# DaiSy: A Library for Scalable Data Series Similarity Search (`arXiv:2603.27719`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, distance measures, lower-bounding
guarantees, z-normalization properties, exact top-$k$ similarity search algorithms, and
execution-environment backend selection described in *DaiSy: A Library for Scalable Data Series
Similarity Search* (`arXiv:2603.27719`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *DaiSy: A Library for Scalable Data Series Similarity Search*
- **Author(s)**: Francesca Del Gaudio, Manos Chatzakis, Gayathiri Ravendirane, Botao Peng, Themis Palpanas
- **Copyright**: Copyright © 2026 Francesca Del Gaudio, Manos Chatzakis, Gayathiri Ravendirane, Botao Peng, Themis Palpanas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27719 (`arXiv:2603.27719`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source manuscript (`arXiv:2603.27719`) is a systems and library paper (`cs.DB`) without
numbered theorem/proof environments; its mathematical definitions and exactness claims appear in
prose across Sections 1–4 (`main.tex`). This formalization
precisely formalizes and proves under standard Lean axioms all mathematical components invoked by
the library:

1. **Data Series, Euclidean `L2` / `L2 Squared`, Early Abandoning, and Z-Normalization**
   (`Papers/arxiv_2603_27719/DataSeries.lean`, `main.tex:142, 148, 237–246`):
   - Canonical modeling of `n`-dimensional data series on Mathlib's `EuclideanSpace ℝ (Fin n)`
     together with `TimestampedSeries` value-position pairs `(uᵢ, tᵢ)`.
   - Exact formula `l2Dist T S = Real.sqrt (l2Sq T S)` and order-equivalence
     `l2Dist_le_iff_l2Sq_le`.
   - Exact early-terminating partial-sum evaluation (`l2SqEarlyAbandon_eq_none_iff`,
     `l2SqEarlyAbandon_eq_some_iff`).
   - Z-normalization properties: mean `0` (`seriesMean_zNormalize`), variance `1`
     (`seriesVariance_zNormalize`), standard deviation `1` (`seriesStdDev_zNormalize`), positive
     affine invariance (`zNormalize_affine`), and exact Pearson-correlation identity
     (`l2Sq_zNormalize_eq_pearson`).
2. **PAA, Variable-Cardinality iSAX Summaries, Lower Bounds, and Hierarchical Refinement**
   (`Papers/arxiv_2603_27719/ISAX.lean`, `main.tex:144, 148, 212–217, 246`):
   - Piecewise Aggregate Approximation (`paa`) and the Cauchy-Schwarz PAA lower bound
     (`paa_l2Sq_le_l2Sq`).
   - Strictly increasing breakpoint tables (`Breakpoints`), exact disjoint symbolic partitioning
     (`Breakpoints.mem_inRegion_encodeScalar`, `Breakpoints.eq_of_inRegion`), and
     variable-cardinality iSAX summary words (`ISAXWord`).
   - Query-to-iSAX (`isaxQueryDistSq_le_l2Sq`, `sqrt_isaxQueryDistSq_le_l2Dist`) and
     iSAX-to-iSAX (`isaxSummaryDistSq_le_l2Sq`, `sqrt_isaxSummaryDistSq_le_l2Dist`) lower-bound
     theorems.
   - Monotonic lower-bound tightening under hierarchical iSAX cardinality refinement
     (`isaxQueryDistSq_mono_refine`, `isaxSummaryDistSq_mono_refine`).
3. **Dynamic Time Warping (DTW), DP Optimality, and `LB_Keogh` Lower-Bounding**
   (`Papers/arxiv_2603_27719/DTW.lean`, `main.tex:148, 238–241`):
   - Valid warping paths (`WarpingPathTo`, `WarpingPath`) and cumulative squared alignment cost
     (`pathCost`).
   - Dynamic programming table `dtwDP` / `dtwSq` and exact optimality over all valid warping paths
     (`dtwSq_le_pathCost` and `exists_optimal_warpingPath`), plus symmetry (`dtwSq_symm`),
     identity (`dtwSq_self`), and domination by `L2 Squared` (`dtwSq_le_l2Sq`).
   - Sakoe-Chiba band-constrained DTW (`bandDtwSq`), Keogh warping envelopes (`bandUpper`,
     `bandLower`), exact lower-bound theorem (`lbKeoghSq_le_pathCost`, `lbKeoghSq_le_bandDtwSq`),
     and partial-sum monotonicity for early abandoning (`lbKeoghPrefix_mono`).
4. **Exact Top-k Similarity Search, `Bruteforce`, `LbBruteforce`, Index-Tree Pruning, and Backend
   Selection** (`Papers/arxiv_2603_27719/Search.lean`, `main.tex:102, 118, 146, 202, 209,
   212–234, 281–285`):
   - Exact top-`k` similarity search specification (`IsExactTopK`), exact top-`1` optimality
     (`isExactTopK_one_spec`), and exact `L2`/`L2 Squared` search equivalence
     (`isExactTopK_l2Dist_iff_l2Sq`).
   - Exactness of `Bruteforce` (`bruteforceTopK_isExactTopK`) and exact equivalence/correctness
     of `LbBruteforce` (`lbBruteforceTopK_eq_bruteforceTopK`, `lbBruteforceTopK_isExactTopK`).
   - Hierarchical summary-indexed tree (`IndexTree`) and subtree pruning exactness
     (`prunedTreeSearch_eq_bruteforceTopK`, `prunedTreeSearch_isExactTopK`).
   - End-to-end exactness instantiations for iSAX-pruned `L2` search
     (`isaxLbBruteforce_isExactTopK`, `isaxIndexTree_isExactTopK`) and `LB_Keogh`-pruned
     band-constrained DTW search (`dtwLbBruteforce_isExactTopK`).
   - Exact characterization of DaiSy's 4-way execution-environment backend selection decision tree
     (`selectAlgorithm`, `selectAlgorithm_spec`).
5. **Non-Degenerate Concrete Witnesses** (`Papers/arxiv_2603_27719/Witnesses.lean`):
   - Unconditional 4D concrete witnesses verifying non-vacuity and strict separation for
     z-normalization, early abandoning, hierarchical iSAX refinement (`0 < 36 < 100 < 200`),
     DTW warping vs. Euclidean distance (`0 < lbKeoghSq ≤ bandDtwSq ≤ 1 < 13 = l2Sq`), and
     multi-branch `IsISAXIndexTree` exact top-`2` search.

Empirical runtime benchmarks (Section 4.3, Deep100M/Seismic100M timing experiments against
FAISS-IndexFlat) and C++/Python API usage snippets (Section 4.4) are non-mathematical software
engineering content outside the scope of formal proof.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §2 Data Series (`main.tex:142`) | `DataSeries`, `TimestampedSeries`, `TimestampedSeries.toDataSeries` |
| §2 L2 & L2 Squared (`main.tex:148`) | `l2Dist`, `l2Sq`, `l2Dist_eq_sqrt_l2Sq`, `l2Dist_le_iff_l2Sq_le`, `isExactTopK_l2Dist_iff_l2Sq` |
| §2 iSAX Summary & Lower Bound (`main.tex:144, 148`) | `paa`, `paa_l2Sq_le_l2Sq`, `Breakpoints`, `ISAXWord`, `isaxQueryDistSq_le_l2Sq`, `isaxSummaryDistSq_le_l2Sq`, `isaxQueryDistSq_mono_refine`, `isaxSummaryDistSq_mono_refine` |
| §2, §3.2 DTW & Lower Bound (`main.tex:148, 238–241`) | `WarpingPath`, `dtwSq`, `dtwSq_le_pathCost`, `exists_optimal_warpingPath`, `dtwSq_le_l2Sq`, `bandDtwSq`, `lbKeoghSq`, `lbKeoghSq_le_pathCost`, `lbKeoghSq_le_bandDtwSq` |
| §3.2 Early Termination (`main.tex:240`) | `l2SqEarlyAbandon`, `l2SqEarlyAbandon_eq_none_iff`, `l2SqEarlyAbandon_eq_some_iff`, `lbKeoghPrefix_mono` |
| §3.3 Z-Normalization (`main.tex:244–246`) | `zNormalize`, `seriesMean_zNormalize`, `seriesVariance_zNormalize`, `seriesStdDev_zNormalize`, `zNormalize_affine`, `l2Sq_zNormalize_eq_pearson` |
| §1, §2, §3.1 Exact Top-k, `Bruteforce`, `LbBruteforce`, Index Pruning (`main.tex:102, 118, 146, 209, 212–234`) | `IsExactTopK`, `bruteforceTopK_isExactTopK`, `lbBruteforceTopK_eq_bruteforceTopK`, `prunedTreeSearch_eq_bruteforceTopK`, `isaxLbBruteforce_isExactTopK`, `isaxIndexTree_isExactTopK`, `dtwLbBruteforce_isExactTopK` |
| §4.3 Algorithm Selection (`main.tex:281–285`) | `ExecutionConfig`, `DaisyBackend`, `selectAlgorithm`, `selectAlgorithm_spec` |

## Formalization Notes

- The source paper (`arXiv:2603.27719`) states the iSAX, DTW, early-abandoning, z-normalization,
  and exact pruning principles in prose while citing prior works (Shieh & Keogh 2008 for iSAX,
  Keogh & Ratanamahatana 2005 for DTW/Sakoe-Chiba envelopes, Rakthanmanon et al. 2012 for early
  abandoning, and Peng/Chatzakis et al. for ParIS+, MESSI, SING, and Odyssey). Where the prose
  omits explicit boundary hypotheses (such as positive dimensionality `0 < n`, positive standard
  deviation `0 < seriesStdDev S` for z-normalization, and strictly increasing breakpoints for iSAX
  regions), standard mathematical hypotheses are stated explicitly in the Lean signatures.
- All declarations live inside `namespace Papers.arxiv_2603_27719` and are exported via the
  umbrella module `Papers/arxiv_2603_27719.lean`.
