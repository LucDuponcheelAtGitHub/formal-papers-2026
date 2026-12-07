# Formalization of arXiv:2605.25088 — *The Size of the Spanning-Tree Spectrum of Simple Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Vishesh Jain, *The Size of the Spanning-Tree Spectrum of Simple Graphs* ([arXiv:2605.25088](https://arxiv.org/abs/2605.25088))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2605.25088.lean` (`Papers.arxiv_2605_25088`)
- **`TauCeti` & `PaperLib` reused foundations**:
  - `PaperLib.Combinatorics.MatrixTree.Laplacian` and `PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees` (unweighted and weighted Kirchhoff Matrix-Tree theorems for `Graph` and `SimpleGraph`)
  - `PaperLib.Combinatorics.LabeledTree.Cayley` (Cayley's $n^{n - 2}$ labeled-tree count)
  - `PaperLib.LinearAlgebra.Determinant.UpperHessenberg` (`Matrix.subNegOneTridiag` tridiagonal continuant determinants)
  - `PaperLib.LowDimTopology.Plumbing.HirzebruchJung` (`TauCeti.minusContinuant`, `TauCeti.hjFraction`, `TauCeti.eq_of_minusContinuant_eq_of_two_le`)
  - `TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds` (`TauCeti.exists_pos_card_divisors_le_rpow`)
- **Verification**: `lake build` succeeds with `0` errors, `0` warnings, `0` `sorry`s, and standard Lean axioms only.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *The size of the spanning-tree spectrum of simple graphs*
- **Author(s)**: Vishesh Jain
- **Source**: [https://arxiv.org/abs/2605.25088](https://arxiv.org/abs/2605.25088) (latest arXiv record: [`arXiv:2605.25088v1`](https://arxiv.org/abs/2605.25088v1), 2026-05-24)
- **Copyright**: Copyright © 2026 Vishesh Jain (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2605.25088.lean` and `Papers/arxiv-2605.25088/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview & Highlights

1. **Matrix-Tree, Divisor & Two-Copy Block-Determinant Preliminaries (`MatrixTreePrelims.lean`)**:
   - Defines `spanningTreeCount` (`\tau(G)`) and `spanningTreeSpectrum` (`\mathcal{T}_n`), proving Cayley's upper bounds `\tau(G) \le n^{n - 2}` (`spanningTreeCount_le_cayley`) and `|\mathcal{T}_n| \le n^{n - 2} + 1` (`ncard_spanningTreeSpectrum_le_cayley_add_one`), isomorphism invariance, and universe-polymorphic `Fintype` characterization (`mem_spanningTreeSpectrum_iff_exists_fintype`).
   - Provides Kirchhoff's Matrix-Tree Theorem (Theorem 2.1) for multigraphs (`det_reducedLaplacian_one_int`) and arbitrary root deletions on simple graphs (`reducedLapMatrix`, `det_reducedLapMatrix_one`, `det_reducedLapMatrix_one_int`).
   - Establishes the uniform divisor bound `\sigma_0(M) \le X^\eta` (Lemma 2.2: `card_divisors_le_rpow_of_le`, `card_divisors_le_rpow_of_le_real`, `sigma_zero_le_rpow_of_le`, `sigma_zero_le_rpow_of_le_real`), the positive factorization-fiber bound (`ncard_mul_eq_le_card_divisors`), the two-copy twin-subspace determinant identity (Lemma 2.6: `det_twoCopyBlockMatrix`, `det_twoCopyBlockMatrix_fin_int`), and concrete witnesses (`det_reducedLapMatrix_top_fin_three`, `spanningTreeCount_top_fin_three`, `witness_twoCopyBlockMatrix_fin_one_int`, `infinite_mul_eq_zero`).
2. **Minus-Sign Continuants & Continued-Fraction Reconstruction (`Continuants.lean`)**:
   - Formalizes the recursive minus-sign continuants `continuant`, `continuantVec`, and `continuantPrefix`, the symmetric tridiagonal matrix `tridiagContinuant` (`\det T_r = K_r`), and the finite minus continued fraction `minusContFract` (`[x_r, \dots, x_1]_-`), bridging them to `TauCeti.minusContinuant` and `TauCeti.hjFraction`.
   - Proves Lemma 2.4 (continuant reconstruction): strict monotonicity, positivity, the continued-fraction ratio identity `continuant_div_eq_minusContFract`, and injectivity of the ordered continuant pair `(K_r, K_{r-1})` on words with entries `\ge 2` (`continuantPrefixPair_injOn`, `continuantPair_injOn`), Lemma 2.5 (product bound: `add_one_le_continuant`, `continuant_two_le_le_prod`), and witnesses (`continuant_witness_fin_three`, `continuant_lt_succ_sharpness_one`).
3. **Warm-Up Rooted Multigraph Construction (`MultigraphWarmup.lean`)**:
   - Formalizes Section 3 directly on Mathlib's `Graph (WarmupVertex m) (WarmupEdge m)` carrier with active edges parameterized by `w : Fin m → ℤ`: two disjoint paths of lengths `m` and `m - 1` joined to a root `\rho` by parallel edge bundles of multiplicities `w_i - \delta_i^{(m)}` and `w_i - \delta_i^{(m-1)}` (`warmupPathDeg`, `degree_pathGraph_eq_warmupPathDeg`).
   - Proves connectivity (`connected_warmupMultigraph`), the exact block-diagonal reduced Laplacian `diag(T_m(w), T_{m-1}(w))` (`reducedLaplacian_warmupMultigraph_submatrix`), Proposition 3.1 (`spanningTreeCount_warmupMultigraph`: `\tau(H_{\boldsymbol w}) = K_m(w_1, \dots, w_m) K_{m-1}(w_1, \dots, w_{m-1})`), and witness `warmupMultigraph_witness_m3`.
4. **Twin-Anchor Simple Graph Family & Cofactor Factorization (`SimpleGraphFamily.lean`)**:
   - Formalizes the leaf-padding operator `padLeaves` and its spanning-tree invariance (`spanningTreeCount_padLeaves`, Equation (4.1)).
   - Constructs the `(4m + q - 1)`-vertex simple graph `twinAnchorGraph q w` (`G_{\boldsymbol w}`) and its `n`-vertex leaf-padded graph `paddedTwinAnchorGraph` (`G_{\boldsymbol w}^{(n)}`), proving connectivity and membership `\tau(G_{\boldsymbol w}) \in \mathcal{T}_n`.
   - Identifies the root-deleted Laplacian cofactor with the `5 \times 5` block matrix `twinAnchorCofactorMatrix` (Equation (4.2)) and peels off both duplicated path blocks via `det_twoCopyBlockMatrix` (Equations (4.3) and (4.4)) to prove Proposition 4.1 (`continuantDivisor_dvd_spanningTreeCount`: `D_{\boldsymbol w} \mid \tau(G_{\boldsymbol w})`, and `natAbs_continuantDivisor_dvd_spanningTreeCount`), verified on `witness_twinAnchorGraph_fin_three`.
5. **Two-Stage Divisor Counting & Proof of the Main Theorem (`Counting.lean`)**:
   - Formalizes family spanning-tree spectra (`familySpanningTreeSpectrum`, `familySpanningTreeSpectrum_univ`), the asymptotic Cayley upper bound `|\mathcal{T}_n| \le \exp((1 + \varepsilon) n \log n)` (`ncard_spanningTreeSpectrum_le_exp_one_add_mul_log`), `\mathcal{W}_{m,q} = \{2, \dots, q + 1\}^m` (`weightWords`, `ncard_weightWords`), the factorization-fiber bound (`ncard_fiber_continuantDivisor_le`), the distinct-divisor lower bound (Equation (5.1): `ncard_continuantDivisorValues_ge`), and Proposition 5.1 (`ncard_twinAnchorTreeCounts_ge`).
   - Specializes `q = \lfloor \varepsilon m \rfloor` (Equation (5.2): `log_ncard_twinAnchorTreeCounts_ge`), inverts the maximal parameter `m` for large `n` (Equation (5.3): `log_mul_ge_of_maximalTwinAnchorParam`, `mlogm_vs_nlogn`), proves Theorem 1.1 (`exp_mul_log_le_ncard_spanningTreeSpectrum`, `eventually_exp_mul_log_le_ncard_spanningTreeSpectrum`) resolving Conjecture 5.2 of Chan–Kontorovich–Pak, and verifies joint intended-domain non-vacuity in `witness_weightWords_and_main_bound`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (in `Papers.arxiv_2605_25088`) |
|:--- |:--- |:--- |
| Sec. 1, `\tau(G)`, `\mathcal{T}(\mathcal{G})`, `\mathcal{T}_n`, Cayley bounds, Theorem 1.1 (lines 62–82) | `MatrixTreePrelims.lean`, `Counting.lean` | `spanningTreeCount`, `familySpanningTreeSpectrum`, `spanningTreeSpectrum`, `ncard_spanningTreeSpectrum_le_cayley_add_one`, `ncard_spanningTreeSpectrum_le_exp_one_add_mul_log`, `exp_mul_log_le_ncard_spanningTreeSpectrum`, `eventually_exp_mul_log_le_ncard_spanningTreeSpectrum`, `witness_weightWords_and_main_bound` |
| Sec. 2, Theorem 2.1 (Matrix-Tree) & Lemma 2.2 (divisor bound) (lines 354–371) | `MatrixTreePrelims.lean` | `det_reducedLaplacian_one_int`, `reducedLapMatrix`, `det_reducedLapMatrix_one`, `det_reducedLapMatrix_one_int`, `card_divisors_le_rpow_of_le`, `card_divisors_le_rpow_of_le_real`, `sigma_zero_le_rpow_of_le`, `sigma_zero_le_rpow_of_le_real`, `ncard_mul_eq_le_card_divisors`, `det_reducedLapMatrix_top_fin_three`, `spanningTreeCount_top_fin_three`, `infinite_mul_eq_zero` |
| Sec. 2, Continuants `K_r`, `T_r`, `[x_r,\dots,x_1]_-`, Lemmas 2.4 & 2.5 (lines 374–525) | `Continuants.lean` | `continuant`, `continuantVec`, `continuantPrefix`, `tridiagContinuant`, `det_tridiagContinuant`, `minusContFract`, `continuant_div_eq_minusContFract`, `continuantPrefixPair_injOn`, `continuantPair_injOn`, `add_one_le_continuant`, `continuant_two_le_le_prod`, `continuant_witness_fin_three`, `continuant_lt_succ_sharpness_one` |
| Sec. 2, Lemma 2.6 (two-copy block determinant) (lines 513–570) | `MatrixTreePrelims.lean` | `twoCopyBlockMatrix`, `det_twoCopyBlockMatrix`, `det_twoCopyBlockMatrix_fin_int`, `witness_twoCopyBlockMatrix_fin_one_int` |
| Sec. 3, Warm-up multigraph `H_{\boldsymbol w}`, Proposition 3.1 (lines 572–703) | `MultigraphWarmup.lean` | `warmupPathDeg`, `degree_pathGraph_eq_warmupPathDeg`, `WarmupVertex`, `WarmupEdge`, `warmupMultigraph`, `connected_warmupMultigraph`, `reducedLaplacian_warmupMultigraph_submatrix`, `spanningTreeCount_warmupMultigraph`, `warmupMultigraph_witness_m3` |
| Sec. 4, Simple graph family `G_{\boldsymbol w}`, `G_{\boldsymbol w}^{(n)}`, Eq. (4.1), Proposition 4.1 (lines 706–984) | `SimpleGraphFamily.lean` | `padLeaves`, `spanningTreeCount_padLeaves`, `TwinAnchorVertex`, `twinAnchorGraph`, `paddedTwinAnchorGraph`, `spanningTreeCount_paddedTwinAnchorGraph`, `continuantDivisor`, `submatrix_reducedLapMatrix_twinAnchorGraph`, `det_twinAnchorCofactorMatrix_eq_after_first_peel`, `det_twinAnchorCofactorMatrix`, `continuantDivisor_dvd_spanningTreeCount`, `natAbs_continuantDivisor_dvd_spanningTreeCount`, `witness_twinAnchorGraph_fin_three` |
| Sec. 5, `\mathcal{W}_{m,q}`, Eq. (5.1), Proposition 5.1, Eq. (5.2), Eq. (5.3), Proof of Theorem 1.1 (lines 987–1123) | `Counting.lean` | `weightWords`, `ncard_weightWords`, `ncard_fiber_continuantDivisor_le`, `ncard_continuantDivisorValues_ge`, `ncard_twinAnchorTreeCounts_ge`, `log_ncard_twinAnchorTreeCounts_ge`, `maximalTwinAnchorParam`, `log_mul_ge_of_maximalTwinAnchorParam`, `mlogm_vs_nlogn`, `witness_weightWords_and_main_bound` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2605.25088/Continuants.lean` | 651 |
| `Papers/arxiv-2605.25088/MatrixTreePrelims.lean` | 619 |
| `Papers/arxiv-2605.25088/MultigraphWarmup.lean` | 998 |
| `Papers/arxiv-2605.25088/SimpleGraphFamily.lean` | 1,447 |
| `Papers/arxiv-2605.25088/Counting.lean` | 990 |
| `Papers/arxiv-2605.25088.lean` | 131 |
| **Total (`Papers/arxiv-2605.25088*`)** | **4,836** |
