# Memory Is No Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering (`arXiv:2606.21540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, spectral identities, Krylov exactness theorems, filter constructions, and space/time complexity analyses of Jin-Duk Park and Won-Yong Shin, *"Memory Is No Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering"* (`arXiv:2606.21540v1`). All declarations in `Papers/arxiv-2606.21540/` reside in `namespace Papers.arxiv_2606_21540` and compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or unproved conjecture hypotheses.

## Formalization Notes

Source paper: Jin-Duk Park and Won-Yong Shin, *"Memory Is No Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering"*, `arXiv:2606.21540v1` (https://arxiv.org/abs/2606.21540, licensed under CC BY 4.0).

All main methodological definitions, Lanczos recurrences, Krylov exactness theorems (Theorem IV.1), predefined polynomial filters, and complexity bounds in `arXiv:2606.21540v1` hold as stated. Two minor notational discrepancies in background display equations are recorded below together with their formal resolutions.

### 1. Ordered-Pair vs. Unordered-Edge Factor of $2$ in the Graph Smoothness Identity (`main.tex`, Section III.A, Eq. (1), line 205)

- **Compiled statement**: For an undirected weighted graph with symmetric adjacency matrix $\mathbf{A} \in \mathbb{R}^{|V| \times |V|}$, degree matrix $\mathbf{D} = \mathrm{diag}(\mathbf{A}\mathbf{1})$, and combinatorial Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{A}$, Eq. (1) writes
  $$S(\mathbf{x}) = \sum_{i,j} A_{i,j} (x_i - x_j)^2 = \mathbf{x}^T \mathbf{L} \mathbf{x}.$$
- **Mathematical note**: When $\sum_{i,j}$ ranges over all ordered vertex pairs $(i, j) \in V \times V$, each undirected edge $\{i, j\}$ is counted twice, so $\sum_{i,j} A_{i,j} (x_i - x_j)^2 = 2\,\mathbf{x}^T \mathbf{L} \mathbf{x}$; summing over unordered pairs $i < j$ recovers $\mathbf{x}^T \mathbf{L} \mathbf{x}$ without the factor of $2$.
- **Counterexample & formal resolution (`Papers/arxiv-2606.21540/Preliminaries.lean`)**:
  - `Papers.arxiv_2606_21540.graphSmoothness_ne_laplacianQuadForm_counterexample` exhibits the unweighted loopless two-vertex complete graph $K_2$ (`A = Matrix.of ![![0, 1], ![1, 0]]`, symmetric, nonnegative, and zero-diagonal) and signal `x = ![1, 0]`, for which the ordered double sum equals $2$ while $\mathbf{x}^\top \mathbf{L} \mathbf{x} = 1$.
  - `Papers.arxiv_2606_21540.laplacianQuadForm_graphLaplacian_eq_half_graphSmoothness` and `graphSmoothness_eq_two_mul_laplacianQuadForm` prove $\mathbf{x}^\top \mathbf{L} \mathbf{x} = \frac{1}{2} \sum_{i,j} A_{i,j} (x_i - x_j)^2$ for every symmetric adjacency matrix $\mathbf{A}$, while `sum_lt_mul_sub_sq_eq_laplacianQuadForm` proves $\sum_{i < j} A_{i,j} (x_i - x_j)^2 = \mathbf{x}^\top \mathbf{L} \mathbf{x}$.

### 2. User- vs. Item-Degree Matrix Subscript in Background GF-CF Display (`main.tex`, Section IV.A, Eq. (7), line 273)

- **Compiled background display**: Reviewing prior GF-CF filters, Eq. (7) writes
  $$\mathbf{s}_u = \bigl(\tilde{\mathbf{P}} + \mu \mathbf{D}_U^{-1/2} \bar{\mathbf{U}} \bar{\mathbf{U}}^T \mathbf{D}_I^{-1/2}\bigr) \mathbf{r}_u,$$
  where $\tilde{\mathbf{P}} \in \mathbb{R}^{|\mathcal{I}| \times |\mathcal{I}|}$, $\mathbf{r}_u \in \mathbb{R}^{|\mathcal{I}|}$, and $\bar{\mathbf{U}} \in \mathbb{R}^{|\mathcal{I}| \times k}$ are item-indexed, whereas $\mathbf{D}_{\mathcal{U}} \in \mathbb{R}^{|\mathcal{U}| \times |\mathcal{U}|}$ is user-indexed.
- **Formal resolution (`Papers/arxiv-2606.21540/MemGF.lean`)**: Whenever $|\mathcal{U}| \ne |\mathcal{I}|$, left-multiplying $\bar{\mathbf{U}} \in \mathbb{R}^{|\mathcal{I}| \times k}$ by $\mathbf{D}_{\mathcal{U}}^{-1/2} \in \mathbb{R}^{|\mathcal{U}| \times |\mathcal{U}|}$ is ill-typed and cannot be added to $\tilde{\mathbf{P}} \in \mathbb{R}^{|\mathcal{I}| \times |\mathcal{I}|}$. In `Papers.arxiv_2606_21540.gfcfScore`, both outer degree scalings act on the item space via $\mathbf{D}_{\mathcal{I}}^{-1/2} \bar{\mathbf{U}} \bar{\mathbf{U}}^\top \mathbf{D}_{\mathcal{I}}^{-1/2} \in \mathbb{R}^{|\mathcal{I}| \times |\mathcal{I}|}$.

## Source & Attribution

- **Title**: *Memory Is No Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering*
- **Author(s)**: Jin-Duk Park, Won-Yong Shin
- **Copyright**: Copyright © 2026 Jin-Duk Park, Won-Yong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21540 (`arXiv:2606.21540v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2606_21540` and the companion numerical linear algebra module `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized mathematical scope**: Covers 100% of the mathematical definitions, equations, algorithmic recurrences, remarks, theorems, predefined polynomial graph filters, and complexity bounds in Sections III and IV (plus the algebraic Krylov threshold thresholds of Section V.E / Table V):
  - Weighted undirected graph Laplacians, normalized Laplacians, Dirichlet smoothness forms, ordered spectral decompositions, Graph Fourier Transform (GFT) and inverse GFT, spectral graph filters (bridged to Mathlib's continuous functional calculus `Matrix.IsHermitian.cfc`), graph convolution, $k$-low-pass graph filters, and matrix Krylov subspaces (Section III).
  - Degree-normalized user–item interaction matrices, conventional item similarity matrices, GF-CF and homogeneous polynomial graph filters with shifted-Laplacian frequency responses $\sum_{n=1}^N a_n (1 - \lambda)^n$, Hadamard-power adjusted interaction matrices $\bar{\mathbf{R}} = \tilde{\mathbf{R}}^{\circ s}$, matrix-free Gram multiplication $\tilde{\mathbf{P}} q = \bar{\mathbf{R}}^\top (\bar{\mathbf{R}} q)$, per-user three-term Lanczos tridiagonalization (Algorithm 1), reduced Krylov polynomial filtering, and prefix-truncation reuse of cached $(\mathbf{Q}_u, \mathbf{T}_u)$ pairs for lower-order filters $N < K' \le K$ (Section IV.A–IV.B.2, Remark).
  - Theorem IV.1 (zero-error polynomial graph filtering in Krylov subspaces when $N < K$), sufficiency of $K = N + 1$, sharpness counterexample when $K \le N$, the Gaussian target response $e^{-\tau \lambda^2}$ and all four predefined polynomial filters (`Mem-GF-1`, `Mem-GF-2`, `Mem-GF-3`, `Mem-GF-5`), exact sparsity preservation $\mathrm{nnz}(\bar{\mathbf{R}}) = \mathrm{nnz}(\mathbf{R})$ for nonnegative interaction matrices and nonzero $s$, two-hop item co-interaction fill-in, working-set memory footprint $\mathrm{nnz}(\mathbf{R}) + |\mathcal{I}| K + K^2$, and sparse Lanczos/Horner arithmetic operation-count bounds scaling linearly in $|\mathcal{U}| K (\mathrm{nnz}(\mathbf{R}) + |\mathcal{I}|)$ (Section IV.B.2–IV.B.4, Section V.E).
- **Non-theorem empirical boundary**: Empirical wall-clock runtime, GPU VRAM/RAM benchmarks, and Recall@20 / NDCG@20 evaluations on Yelp, Amazon-book, MovieLens-20M, and SciPy synthetic matrices in Section V (RQ1–RQ4, RQ6–RQ7) are experimental measurements rather than mathematical claims.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/Lanczos.lean` | Paper-independent Hermitian three-term Lanczos tridiagonalization (`Matrix.symTridiagonal`, `Matrix.IsLanczosDecomp`, `Matrix.lanczosVec`, `Matrix.lanczosQ`, `Matrix.lanczosT`), coincidence with Modified Gram–Schmidt Arnoldi under Hermiticity and non-breakdown, unconditional polynomial Krylov exactness, and prefix truncation invariance. |
| `Papers/arxiv-2606.21540/Preliminaries.lean` | Section III: `degreeMatrix`, `graphLaplacian`, `normalizedLaplacian`, `graphSmoothness`, `laplacianQuadForm`, `eigenvectorOrthogonal`, `graphFourierTransform`, `invGraphFourierTransform`, `graphFilter` (bridged to `cfc`), `graphConvolution`, `lpfRatio`, `IsKLowPass`, `isKLowPass_gaussian`, and `matrixKrylovSubspace`. |
| `Papers/arxiv-2606.21540/MemGF.lean` | Section IV.A–IV.B.2, Algorithm 1 & Remark: `userSignal`, `normalizedInteraction`, `conventionalSimilarity`, `gfcfScore`, `conventionalPolyFilter`, `adjustedInteraction`, `memGFSimilarity`, `gramMulVec`, `userKrylovBasis`, `userProjectedTridiag`, `polyGraphFilter`, `memGFScore`, `memGFAllScores`, `cachedMemGFScore`, and `memGFScore_prefix_eq`. |
| `Papers/arxiv-2606.21540/ExactnessAndComplexity.lean` | Section IV.B.2–IV.B.4 & Section V.E: Theorem IV.1 (`memGFScore_eq_polyGraphFilter_mulVec`, `isLanczosDecomp_and_memGFScore_eq`, `cachedMemGFScore_eq_polyGraphFilter_mulVec_of_isLanczosDecomp`), $K = N + 1$ corollary and $K \le N$ sharpness counterexample, `gaussianFilterResponse` and `memGF{1,2,3,5}Filter`, `nnz_adjustedInteraction_eq`, `exists_twoHop_nnz_quadratic`, `memGFSpaceFootprint_adjustedInteraction_eq`, `memGFTotalOps_adjustedInteraction_le`, `memGFTridiagOps_adjustedInteraction_le`, and `benchmarkInteraction_joint_guarantees`. |
| `Papers/arxiv-2606.21540.lean` | Top-level umbrella module exporting `Preliminaries`, `MemGF`, and `ExactnessAndComplexity`. |
