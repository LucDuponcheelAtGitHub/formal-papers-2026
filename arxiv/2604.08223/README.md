# The Quantum Query Complexity of Finding a Tarski Fixed Point on the 2D Grid (`arXiv:2604.08223`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Reed Phillips, *"The Quantum Query Complexity of Finding a Tarski Fixed Point on
the 2D Grid"* (`arXiv:2604.08223`).

## Source & Attribution

- **Title**: *The Quantum Query Complexity of Finding a Tarski Fixed Point on the 2D Grid*
- **Author(s)**: Reed Phillips
- **Copyright**: Copyright © 2026 Reed Phillips (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08223 (`arXiv:2604.08223v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All paper-specific carriers, constructions, intermediate lemmas, and main results are formalized in
`namespace Papers.arxiv_2604_08223` and re-exported through `Papers/arxiv_2604_08223.lean`,
building on reusable `Mathlib`, `CslibFrontier`, and `PaperLib` modules:

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/Matrix/HilbertMatrix.lean` (`namespace PaperLib.Matrix`): weighted Schur test,
  entrywise monotonicity, nonnegative symmetric Perron–Frobenius eigenvector attainment, Kronecker
  operator-norm multiplicativity, Choi's finite Hilbert matrix bound `‖H_m‖ ≤ π`
  (`PaperLib.Matrix.opNorm_hilbertMatrix_le_pi`), and inverse-distance Toeplitz / interval-masked
  bounds (`PaperLib.Matrix.log_div_two_le_opNorm_invDistMatrix`,
  `PaperLib.Matrix.opNorm_invDistMatrix_hadamard_intervalMask_le`).
- `PaperLib/Computability/QueryComplexity/ValueSpectralAdversary.lean`
  (`namespace PaperLib.Quantum`): distinguisher matrices, nonnegative spectral adversary `SA(f)` on
  arbitrary finite alphabets (`PaperLib.Quantum.indexedSpectralAdversary`,
  `PaperLib.Quantum.valueSpectralAdversary`), `c`-point distinguisher-cover reductions
  (`PaperLib.Quantum.indexedSpectralAdversary_div_le_of_cover`), and the Špalek–Szegedy Theorem 3.1
  lower bound (`PaperLib.Quantum.one_sub_two_mul_sqrt_mul_valueSpectralAdversary_le_two_mul`).
- `PaperLib/Computability/QueryComplexity/GeneralizedSearchComposition.lean`
  (`namespace PaperLib.Quantum`): generalized search functions
  (`PaperLib.Quantum.GeneralizedSearch`), uniform adversary optimality via the automorphism
  principle (`PaperLib.Quantum.GeneralizedSearch.uniformSpectralAdversary_eq`), tile distinguisher
  reductions, and spectral adversary composition
  (`PaperLib.Quantum.le_indexedSpectralAdversary_comp`).

### Paper Modules (`Papers/arxiv_2604_08223/`)

- `Defs.lean`: grid lattice `GridLattice n k := Fin k → Fin n`, `IsTarskiFixedPoint`,
  `MonotoneGridFns`, finite Knaster–Tarski theorem (`exists_tarskiFixedPoint`),
  `UniqueTarskiDomain`, `tarskiSpectralAdversary`, bitwise-XOR quantum query algorithms
  (`XorQuantumAlgorithm`, `quantumQueryComplexity`, `tarskiQuantumQueryComplexity`), and ordered
  search problems (`orderedSearch`, `hiddenSymbolOrderedSearch`, `nestedOrderedSearch`).
- `Composition.lean`: Prior Theorem A (`spectral_adversary_lower_bound`,
  `tarski_spectral_adversary_lower_bound`), Lemmas 1–4 (`uniform_adversary_optimal`,
  `uniform_adversary_bound_in_terms_of_tile`, `composite_function_matrix_construction`,
  `composite_matrix_respects_distinguisher`), and Theorem 2
  (`composition_with_generalized_search`, `composition_with_generalized_search_set`).
- `OrderedSearch.lean`: Lemma 15 (`hilbert_matrix_bounds`), Lemma 5 (`hsos_lower_bound_explicit`,
  `hsos_lower_bound`), Lemma 6 (`os_lower_bound_explicit`, `os_lower_bound`), and Lemma 7
  (`nos_lower_bound_explicit`, `nos_lower_bound`).
- `Herringbone.lean`: valid spines (`IsValidSpine`), herringbone monotone functions
  (`herringbone`, `herringbone_monotone`, `isTarskiFixedPoint_herringbone_iff`,
  `herringbone_mem_uniqueTarskiDomain`), rounded straight-line segments (`roundHalfUp`,
  `gridLine`), and Lemmas 8–10 (`straight_line_valid_spine`, `straight_line_monotone_left`,
  `straight_line_monotone_right`, `point_sliding_contiguous_regions_right`,
  `point_sliding_contiguous_regions_left`).
- `ChunkedSpine.lean`: grid side length `tarskiGridSize n = n(n^2 + n - 1)`, diagonal boundary and
  region geometry (`boundarySet`, `gridRegion`, `chunkLow`, `chunkHigh`, `boundaryPoint`), Lemmas
  11–12 (`region_boundary_size_n`, `region_shape_rectangular`), and chunked spines
  (`chunkedSpine`, `isValidSpine_chunkedSpine`).
- `TarskiHardInstances.lean`: Definition 12 (`tarskiChunkBound`, `tarskiHardFn`,
  `tarskiHardInstances`), unique fixed-point characterization (`uniqueTarskiFn_tarskiHardFn`), and
  chunk-boundary distinguisher equivalence (`tarskiHardFn_eq_at_chunkBound_iff`).
- `TarskiLowerBound.lean`: Lemma 13 (`tarski_nos_reduction`, proving
  `SA(NOS_{n+1, n}) / 7 ≤ SA(TARSKI(n', 2))` for all `2 ≤ n`).
- `TarskiDecisionTree.lean` & `TarskiUpperBound.lean`: classical query decision trees, exact
  embedding into `XorQuantumAlgorithm` (`quantumQueryComplexityRel_le_of_decisionTree`), and
  `O((log n)^2)` upper bounds for `TARSKI(n, 2)` (`tarski_2d_quantum_query_upper_bound_nat`,
  following Dang, Qi, and Ye 2011) and `TARSKI(n, 3)` (`tarski_3d_quantum_query_upper_bound_nat`,
  following Fearnley, Pálvölgyi, and Savani 2022 and Chen and Li 2022).
- `MainResults.lean`: Lemma 14 (`tarski_complexity_monotone`), Theorem 1
  (`tarski_2d_quantum_query_lower_bound_explicit`, `tarski_2d_quantum_query_lower_bound`),
  Corollary 1 (`tarski_kd_quantum_query_lower_bound_explicit`,
  `tarski_kd_quantum_query_lower_bound`), Corollary 2 (`tarski_2d_3d_quantum_query_theta`), and
  intended-domain non-vacuity witnesses (`nondegenerate_tarski_witnesses`).

## Formalization Notes

Three minor constant or boundary-condition adjustments were needed relative to the literal compiled
text of `main.tex` (`arXiv:2604.08223`), none of which affect any asymptotic theorem or corollary:

1. **Prior Theorem A (`thm:spectral-adversary-method`, `main.tex:153-163`)**: Equation `(5)`
   (`main.tex:161`) writes $Q_\varepsilon(f) \ge (1 - 2\sqrt{\varepsilon(1 - \varepsilon)})\,SA(f)$,
   omitting the factor $1/2$ from Theorem 3.1 of Špalek and Szegedy (*Theory of Computing* **2**
   (2006), 1–18). In the §3 bitwise-XOR oracle model (`main.tex:118-138`), 2-bit parity is solved
   with zero error in `1` query by Deutsch–Jozsa while `SA(parity2) ≥ 2`; this is witnessed under
   standard Lean axioms by `Papers.arxiv_2604_08223.not_unhalved_spectral_adversary_bound`
   (`Composition.lean`), and the sharp bound
   $Q_\varepsilon(f) \ge \frac{1 - 2\sqrt{\varepsilon(1 - \varepsilon)}}{2}\,SA(f)$ is proved in
   `Papers.arxiv_2604_08223.spectral_adversary_lower_bound`.
2. **Lemma 10 (`lem:point-sliding-contiguous-regions`, `main.tex:451-473`)**: In the `1`-indexed
   grid `[n]^2`, the four contiguous-interval thresholds $\delta_1 \le \delta_2 \le \delta_3 \le
   \delta_4$ can take the empty-prefix boundary value alongside $\{1, \dots, n\}$ (modeled by
   `Fin (n + 1)` representing `{0, 1, …, n}`), and the diagonal-step clauses returning coordinate
   sum $c + 1$ (when $c < c^*$) or $c - 1$ (when $c > c^*$) require strict interiority $c < d$
   (respectively $b < c$) so the shifted diagonal remains inside the segment $[b, d]$. The
   necessity of both boundary conditions on valid straight-line herringbone spines is witnessed
   under standard Lean axioms by
   `Papers.arxiv_2604_08223.not_point_sliding_unextended_thresholds` and
   `Papers.arxiv_2604_08223.not_point_sliding_at_upper_endpoint` (`Herringbone.lean`), and the
   repaired statement is proved in
   `Papers.arxiv_2604_08223.point_sliding_contiguous_regions_right` and
   `Papers.arxiv_2604_08223.point_sliding_contiguous_regions_left`.
3. **Lemma 13 (`lem:tarski-nos-reduction`, `main.tex:585-591`)**: At $n = 1$,
   $n' = n(n^2 + n - 1) = 1$, so $\mathcal{L}_1^2$ has a single vertex and every monotone map on
   $\mathcal{L}_1^2$ shares the same unique fixed point (`SA(TARSKI(1, 2)) = 0`), whereas
   `SA(NOS_{2, 1}) ≥ 1`; this edge case is witnessed under standard Lean axioms by
   `Papers.arxiv_2604_08223.not_tarski_nos_reduction_one` (`TarskiLowerBound.lean`). For all
   $n \ge 2$, the reduction $SA(TARSKI(n', 2)) \ge \frac{1}{7}\,SA(NOS_{n+1, n})$ holds as stated
   and is proved in `Papers.arxiv_2604_08223.tarski_nos_reduction`.
