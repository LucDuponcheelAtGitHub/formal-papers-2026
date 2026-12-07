# Formalization of *A Unified Trace-Optimization Framework for Multidimensionality Reduction* (`arXiv:2601.00729v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies and formalization notes relative to the compiled LaTeX source
`main.tex` (`arXiv:2601.00729v1`, "A Unified Trace-Optimization
Framework for Multidimensionality Reduction" by M. El Guide, A. El Ichi, K. Jbilou, L. Reichel,
and H. Alqahtani), all accompanied by machine-checked counterexamples in
`Papers/arxiv-2601.00729/ErrataExamples.lean`.

1. **Fourier-domain transpose vs. conjugate transpose** (Section 2, Definition 2.2 (i), (iii)–(iv) &
   Definition 2.3, lines 204–231; Section 3, Theorems 3.3, 3.4, 3.5, lines 366–491; Section 4,
   (15), lines 574–601; Section 5, (19), lines 646–659; Section 6, (23)–(27), lines 760–904;
   Section 7, (30)–(34), lines 988–1062):
   - *Source statement*: For a real tensor $\mathcal{A} \in \mathbb{R}^{m \times n \times p}$, the
     paper writes the Fourier frontal slices of $\mathcal{A}^T$ as $\widehat{A}_i^T$, writes
     $\mathcal{V}^T * \mathcal{V} = \mathcal{I}$ as $\widehat{V}_i^T \widehat{V}_i = I_d$, and
     treats the transformed slices $\widehat{A}_i$, $\widehat{B}_i$, $\widehat{M}_i$,
     $\widehat{N}_i$, $\widehat{L}_i$ as real symmetric matrices.
   - *Discrepancy*: For a general real tensor $\mathcal{A}$ with $p \ge 3$, the mode-3 DFT
     weights $e^{-2\pi i (k-1)(r-1)/p}$ are complex for $1 < k < p$, so the frontal slices
     $\widehat{A}_k \in \mathbb{C}^{m \times n}$ are complex matrices satisfying conjugate symmetry
     $\overline{\widehat{A}_k} = \widehat{A}_{p-k+2}$ rather than being real matrices, and the
     Fourier slice of $\mathcal{A}^T$ is the Hermitian conjugate transpose $\widehat{A}_k^H$
     rather than the untransposed transpose $\widehat{A}_k^T$. Likewise,
     $\mathcal{V}^T * \mathcal{V} = \mathcal{I}$ is equivalent to $\widehat{V}_k^H \widehat{V}_k = I_d$,
     and f-symmetry corresponds to Hermitian slices $\widehat{A}_k^H = \widehat{A}_k$ (so that
     $\mathrm{Re}\,\mathrm{tr}(\widehat{V}_k^H \widehat{A}_k \widehat{V}_k)$ is real).
   - *Counterexample*:
     [`fourier_transpose_ne_conjTranspose_counterexample`](Papers/arxiv_2601_00729/ErrataExamples.lean) and
     [`fourier_orthogonality_transpose_ne_conjTranspose_counterexample`](Papers/arxiv_2601_00729/ErrataExamples.lean)
     construct explicit $2 \times 2 \times 3$ and $2 \times 1 \times 3$ real tensors (`errataTensorA`
     and `errataTensorV`) where $\mathcal{V}^T * \mathcal{V} = \mathcal{I}_1$ and
     $\widehat{V}_1^H \widehat{V}_1 = I_1$, whereas $\widehat{V}_1^T \widehat{V}_1 = [-1] \neq I_1$.
   - *Formalized formulation*: All Fourier-slice transpose and orthogonality statements in
     `TProduct/Fourier.lean`, `TProduct/FrontalTrace.lean`, `TProduct/PositiveDefinite.lean`,
     `Preliminaries.lean`, `TraceOptimization.lean`, `GeneralizedTraceOptimization.lean`,
     `LinearMethods.lean`, `KernelPCA.lean`, `KernelONPP.lean`, `LocallyLinearEmbedding.lean`, and
     `LaplacianEigenmaps.lean` use the Hermitian conjugate transpose $\widehat{A}_k^H$ and
     Hermitian Ky Fan spectral bounds.

2. **Dimension condition $d \le m$ in trace optimization** (Section 3, Theorems 3.3, 3.4, 3.5,
   lines 338–485):
   - *Source statement*: Theorems 3.3, 3.4, and 3.5 take
     $\mathcal{V} \in \mathbb{R}^{m \times d \times p}$ without explicitly stating $d \le m$ (and
     note $1 \le d \ll m$ only later in Section 4, line 514).
   - *Discrepancy*: If $d > m$, the constraint $\mathcal{V}^T * \mathcal{V} = \mathcal{I}_d$ (or
     $\mathcal{V}^T * \mathcal{B} * \mathcal{V} = \mathcal{I}_d$) has empty feasible set, because
     an $m \times d$ matrix with $d > m$ cannot have orthonormal columns.
   - *Counterexample*: [`stiefel_empty_of_dim_gt`](Papers/arxiv_2601_00729/ErrataExamples.lean) proves that for
     $(m, d, p) = (1, 2, 1)$, no tensor $V \in \mathbb{R}^{1 \times 2 \times 1}$ satisfies
     $V^T * V = \mathcal{I}_2$.
   - *Formalized formulation*: Upper/lower inequality bounds hold for arbitrary $d, m$, and all
     attainment theorems explicitly include `hd : d ≤ m` (or `hd : d ≤ n` / `hd : d + 1 ≤ n` for
     MLLE/MLE).

3. **Laplacian degree matrix definition in MLE** (Section 7.2, lines 1104–1105):
   - *Source statement*: After defining Gaussian similarity weights $\widehat{W}_{lq i}$ with
     diagonal entries $1$, line 1104 writes "Let the diagonal matrices $\widehat{D}_i$,
     $i=1,\ldots,p$, be made up of the diagonal entries of the symmetric matrix $\widehat{W}_i$".
   - *Discrepancy*: The graph Laplacian $\widehat{L}_i = \widehat{D}_i - \widehat{W}_i$ requires
     the degree matrix $\widehat{D}_i = \mathrm{diag}\bigl(\sum_{q=1}^n (\widehat{W}_i)_{lq}\bigr)$
     (row sums), not the diagonal part $\mathrm{diag}(\widehat{W}_i)$ (which equals $I_n$ for
     the Gaussian kernel, violating $\widehat{L}_i \mathbf{1} = 0$ whenever off-diagonal weights are
     positive).
   - *Counterexample*: [`mle_laplacian_diag_vs_rowSum`](Papers/arxiv_2601_00729/ErrataExamples.lean) constructs a
     $2 \times 2$ symmetric Gaussian-like affinity matrix `errataAffinityW` where
     $(\mathrm{diag}(W) - W)\mathbf{1} \neq 0$, whereas $(\mathrm{diag}(W \mathbf{1}) - W)\mathbf{1} = 0$.
   - *Formalized formulation*: Section 7.2 (`LaplacianEigenmaps.lean`) both parameterizes MLE
     explicitly by `(D, W)` satisfying T-PD `D`, T-PSD `L = D - W`, and `L̂_ξ *ᵥ 1 = 0`, and
     constructs the Gaussian row-sum degree tensor `mleDegreeTensor` and concrete Laplacian
     `mleLaplacianFromData` from `mleAffinityTensor`.

4. **Input-space centering vs. feature-space centering in MKPCA** (Section 6, lines 705–714, and
   Section 6.1, lines 728–800, (20), (21)):
   - *Source statement*: After defining input-space centered samples
     $\overline{\vec{\mathcal{X}}}_i = \vec{\mathcal{X}}_i - \vec{\mathcal{M}}$ (lines 729–737),
     Section 6.1 evaluates $\overline{\Psi} = [\Phi(\overline{\vec{\mathcal{X}}}_1),\ldots,
     \Phi(\overline{\vec{\mathcal{X}}}_n)]$ (line 740) and writes $(\overline{G}_i)_{lq} =
     \langle \Phi(\overline{\vec{\mathcal{X}}}_l), \Phi(\overline{\vec{\mathcal{X}}}_q)\rangle_{\mathcal{H}}
     = K(\overline{\vec{\mathcal{X}}}_l, \overline{\vec{\mathcal{X}}}_q)$ (lines 783–787), while
     also defining $\overline{G}_i = H G_i H$ with $H = I_n - \frac{1}{n}\mathbf{1}\mathbf{1}^T$
     from the uncentered Gram matrix $G_i$ (lines 795–800).
   - *Discrepancy*: Evaluating a nonlinear kernel $K$ or nonlinear feature map $\Phi$ on
     input-centered data $\overline{\mathcal{X}}$ does not equal feature-space double centering
     $H G H$ (which takes inner products of $\Phi(\vec{\mathcal{X}}_l) - \frac{1}{n}\sum_r
     \Phi(\vec{\mathcal{X}}_r)$). In particular, for shift-invariant RBF/Gaussian kernels
     (20)–(21), differences
     $\overline{\vec{\mathcal{X}}}_l - \overline{\vec{\mathcal{X}}}_q =
     \vec{\mathcal{X}}_l - \vec{\mathcal{X}}_q$ cancel the mean shift, leaving the RBF Gram matrix
     unchanged (`G_in_cent = G_uncent ≠ H G_uncent H`).
   - *Counterexamples*: [`mkpca_rbf_input_centering_ne_feature_centering`](Papers/arxiv_2601_00729/ErrataExamples.lean)
     verifies for `rbfKernel 1` that `(G_in_cent) 0 0 = 1` whereas
     `(centeredGramMatrix G_uncent) 0 0 = (1 - exp (-1)) / 2 ≠ 1`;
     [`mkpca_feature_map_input_centering_ne_feature_centering`](Papers/arxiv_2601_00729/ErrataExamples.lean) verifies for
     $\Phi(x) = (x_{0,0,0}, x_{0,0,0}^2) \in \mathbb{R}^2$ that
     `gramMatrix Φ (centeredTensor X) 0 0 = 5 / 16 ≠ 1 / 2 = centeredGramMatrix (gramMatrix Φ X) 0 0`.
   - *Formalized formulation*: `KernelMatrices.lean` proves `centeredGramMatrix_gramMatrix_eq`
     directly for feature-space double centering (`H G H`), and `KernelPCA.lean` applies mode-3
     centering in finite-dimensional sample feature coordinates (`centeredTensor
     (sampleFeatureCoordTensor Φ X)`).

5. **Zero-eigenvalue scope of MKPCA/MKONPP feature-to-sample eigenvector equivalence**
   (Section 6.1, lines 789–795; Section 6.2, lines 894–904):
   - *Source statement*: For MKPCA (lines 791–794) and MKONPP (lines 896–904), the text presents
     $u \mapsto \widehat{\overline{\Psi}}_i^T u$ as establishing equivalent eigenproblems between
     feature space ($\widehat{M}_i^{(\mathrm{ker})} u = \lambda u$) and sample space
     ($\overline{G}_i \widehat{Q}_i v = \lambda v$) without restricting to $\lambda \neq 0$.
   - *Discrepancy*: The two eigenproblems are isomorphic via $u \mapsto \widehat{\overline{\Psi}}_i^H u$
     strictly for nonzero eigenvalues $\lambda \neq 0$. At $\lambda = 0$, a nonzero feature-space
     eigenvector $u \in \ker(\widehat{\overline{\Psi}}_i^H)$ maps to $v = 0$ (not an eigenvector),
     and a nonzero vector $v \in \ker(\overline{G}_i \widehat{Q}_i)$ need not lie in the image of
     $\widehat{\overline{\Psi}}_i^H$.
   - *Counterexample*: [`mkonpp_zero_eigenvalue_equivalence_counterexample`](Papers/arxiv_2601_00729/ErrataExamples.lean)
     exhibits centered `PsiBar` (`centeredTensor PsiBar = PsiBar`) and row-normalized weights `W`
     (`∑ q, Ŵ_0 l q = 1`) where `u₀ = ![0, 1] ≠ 0` satisfies `M̂_0^{(ker)} u₀ = 0 • u₀` with
     `Ψ̄̂_0ᴴ u₀ = 0`, and `v₀ = ![1, 1] ≠ 0` satisfies `(Ḡ_0 Q̂_0) v₀ = 0 • v₀` with
     `∀ u, Ψ̄̂_0ᴴ u ≠ v₀`.
   - *Formalized formulation*: `KernelPCA.lean` and `KernelONPP.lean` restrict the non-vanishing
     property (`*_ne_zero`), converse sample-to-feature transfer (`*_converse`), and linear
     eigenspace equivalences (`mkpca_eigenspace_equiv`, `mkpca_eigenspace_equiv_centeredGramMatrix`,
     `mkonpp_eigenspace_equiv`, `mkonpp_eigenspace_equiv_centeredGramMatrix`) to `lam ≠ 0`.

6. **Omitted zero-mean / $D$-orthogonality constraints in MLLE and MLE** (Section 7.1,
   (29)–(31), lines 950–1016; Section 7.2, (33)–(35), lines 1040–1079):
   - *Source statement*: (29)–(30) minimize
     $\operatorname{Trace}_f(\mathcal{Y} * \mathcal{N} * \mathcal{Y}^T)$ under
     $\mathcal{Y} * \mathcal{Y}^T = \mathcal{I}_d$ alone, and (33) minimizes
     $\operatorname{Trace}_f(\mathcal{Z} * \mathcal{L} * \mathcal{Z}^T)$ under
     $\mathcal{Z} * \mathcal{D} * \mathcal{Z}^T = \mathcal{I}_d$ alone, yet (31) and
     (34)–(35) discard the zero eigenvalue $\lambda_1^{(i)} = 0$ and take
     eigenvectors $v_i^{(2)},\ldots,v_i^{(d+1)}$.
   - *Discrepancy*: Without adding the orthogonality constraint $\mathcal{Y} * \mathbf{1} = 0$
     in MLLE and $\mathcal{Z} * \mathcal{D} * \mathbf{1} = 0$ in MLE, the trivial constant mode
     $v_i^{(1)} \propto \mathbf{1}$ is feasible and attains objective $0$, strictly less than the
     nontrivial minimum $\frac{1}{p}\sum_i \sum_{j=2}^{d+1} \lambda_j^{(i)}$ whenever
     $\lambda_2^{(i)} > 0$.
   - *Counterexamples*: [`mlle_unconstrained_vs_nontrivial_counterexample`](Papers/arxiv_2601_00729/ErrataExamples.lean)
     constructs a row-normalized MLLE instance where `Y_triv` attains `mlleObjective = 0 < 4`
     while every `Y` satisfying `Y * Yᵀ = I₁` and `Y * 𝟏 = 0` satisfies `4 ≤ mlleObjective Y W`;
     [`mle_unconstrained_vs_nontrivial_counterexample`](Papers/arxiv_2601_00729/ErrataExamples.lean) constructs an MLE
     instance with `IsTPD D` and `L̂_0 1 = 0` where `Z_triv` attains `mleObjective = 0 < 2/3`
     while every `Z` satisfying `Z * D * Zᵀ = I₁` and `Z * D * 𝟏 = 0` satisfies
     `2/3 ≤ mleObjective Z D W`.
   - *Formalized formulation*: `LocallyLinearEmbedding.lean` and `LaplacianEigenmaps.lean`
     formalize both the unconstrained formulations ((29)–(30),
     (33)–(34)) and the nontrivial-mode bounds and attainment theorems
     (`mlleObjective_nontrivial_ge`, `exists_mlleObjective_nontrivial_eq`,
     `mleObjective_nontrivial_ge`, `exists_mleObjective_nontrivial_eq`,
     `mleObjective_fromData_nontrivial_ge`, `exists_mleObjective_fromData_nontrivial_eq`) with the
     explicit orthogonality constraints backed by `NontrivialSpectrum.lean`.

## Source & Attribution

- **Title**: *A Unified Trace-Optimization Framework for Multidimensionality Reduction*
- **Author(s)**: Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel, Hessah Alqahtani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.00729 (`arXiv:2601.00729v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, tensor-algebraic identities, spectral decompositions, trace-optimization theorems, and linear/kernel/nonlinear dimensionality-reduction formulations in Sections 2–7 of `main.tex` (`arXiv:2601.00729v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s on the canonical third-order tensor carrier `Fin p → Matrix m n ℝ`:

- **Section 2 (`Preliminaries.lean`)**: Tensor slices and fibers, conjugate-even symmetry ((1)), mode-3 FFT conjugate symmetry ((4)), block-circulant Fourier diagonalization ((3)), t-product algebra, f-diagonality and t-invertibility (Definitions 2.2 (v)–(vi) and 2.3), t-SVD (Theorem 2.4, `Papers.arxiv_2601_00729.exists_orderedFullTSVD` / `Matrix.exists_orderedFullTSVD` / `Matrix.exists_economicTSVD`), eigentubes and eigenslices ((6)), absolute-eigenvalue ordering, and f-diagonalization (Definition 2.6).
- **Section 3 (`TraceOptimization.lean`, `GeneralizedTraceOptimization.lean`)**: Frontal tensor trace (Definition 3.1, (7)), Frobenius norm and inner-product trace identities (Proposition 3.2, (8)), standard and generalized tensor Ky Fan trace maximization and minimization (Theorems 3.3, 3.4, 3.5), and generalized eigentube optimality (`A * V = B * V * D` with `IsEigentubePair`).
- **Sections 4–5 (`LinearMethods.lean`)**: Section 4 Multidimensional Principal Component Analysis (MPCA) variance-to-trace reformulation ((14)–(15)), covariance T-PSD property, and optimal Ky Fan variance bound/attainment; Section 5 Multidimensional Orthogonal Neighborhood Preserving Projections (MONPP) objective-to-trace reformulation ((16)–(18)), scatter-tensor Fourier factorization and quadratic-form nonnegativity, and optimal Ky Fan lower bound/attainment ((19)).
- **Section 6 (`KernelMatrices.lean`, `KernelPCA.lean`, `KernelONPP.lean`)**: Euclidean slice flattening, Hilbert feature kernels, `RKHS.gramMatrix`, Gaussian/RBF tensor kernels ((20), (21)) with `RKHS.OfKernel` realizations, and double centering (`H G H`) in `KernelMatrices.lean`; Section 6.1 MKPCA ((22)–(24)), arbitrary-Hilbert-space `sampleFeatureCoordTensor` reduction, singular-value trace identities, nonzero-eigenvalue sample/feature eigenspace isomorphisms (`mkpca_eigenspace_equiv`, `mkpca_eigenspace_equiv_centeredGramMatrix`), and embedding reconstruction in `KernelPCA.lean`; Section 6.2 MKONPP ((25)–(28)), scatter tensor T-PSD theory, arbitrary-`H` `centeredGramMatrix` eigenspace isomorphisms (`mkonpp_eigenspace_equiv`, `mkonpp_eigenspace_equiv_centeredGramMatrix`), slicewise Gaussian reconstruction weights, and an infinite-dimensional `RKHS.OfKernel` witness (`exists_mkpca_mkonpp_nondegenerate_witness`) in `KernelONPP.lean`.
- **Section 7 (`NontrivialSpectrum.lean`, `LocallyLinearEmbedding.lean`, `LaplacianEigenmaps.lean`)**: Nontrivial-mode matrix and generalized Ky Fan trace minimization orthogonal to a zero-eigenvalue mode (`NontrivialSpectrum.lean`); Section 7.1 MLLE ((29)–(31)) unconstrained and zero-mean (`Y * 𝟏 = 0`) bounds/attainment and slice reconstruction (`LocallyLinearEmbedding.lean`); Section 7.2 MLE ((32)–(37)) Gaussian affinity and row-sum degree tensors, graph Laplacian quadratic form/PSD/kernel properties, unconstrained and `D`-orthogonal (`Z * D * 𝟏 = 0`) generalized Ky Fan bounds/attainment, and a concrete non-degenerate MLE witness (`LaplacianEigenmaps.lean`).
- **Section 8 (Numerical Experiments)**: Empirical benchmark tables, dataset preprocessing, and classifier accuracy plots in Section 8 are experimental evaluations outside the mathematical theorem scope and are not formalized.
- **Formalization notes (`## Formalization Notes`, `ErrataExamples.lean`)**: Documents six source-statement notes (Fourier-domain conjugate transposition `ᴴ` vs. `ᵀ`, the feasibility bound `d ≤ m`, the row-sum graph degree matrix in MLE, input-space vs. feature-space centering in MKPCA, nonzero-eigenvalue scope in MKPCA/MKONPP eigenvector equivalence, and the missing zero-mean / `D`-orthogonality constraints in MLLE and MLE), each backed by compiling counterexamples.

## Module Map

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/Spectral/KyFanTrace.lean`: Hermitian and real-symmetric Ky Fan trace maximization and minimization, spectral square root and inverse square root of positive-definite matrices, generalized eigenvalues, and generalized Ky Fan trace extremality under `Vᴴ * B * V = 1`.
- `PaperLib/Analysis/ReproducingKernel/ProductKernel.lean`: Scalar PSD and strictly PD kernels, finite Gram matrices, product kernels, Moore--Aronszajn Hilbert space realizations (`RKHS.OfKernel`), and Gaussian/RBF kernel positive definiteness.
- `PaperLib/LinearAlgebra/Matrix/BlockEigenvalue.lean`: Block Schur complement spectral reductions and real-to-complex positive-(semi)definiteness lifting (`Matrix.posSemidef_map_ofReal_iff`, `Matrix.posDef_map_ofReal_iff`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/TProduct/Defs.lean`: Third-order tensor carrier `Fin p → Matrix m n R`, `bcirc`/`matVec`/`matVecInv`, Kilmer--Martin t-product, t-transpose, identity tensor, t-orthogonality, and f-diagonality.
- `PaperLib/NumericalAnalysis/LinearAlgebra/TProduct/Fourier.lean`: Mode-3 DFT/IDFT, real conjugate-even symmetry, t-product and t-transpose Fourier diagonalization, Parseval--Frobenius trace identities, and Fourier-domain t-symmetry/T-PSD characterizations (`Matrix.IsTSymmetric`, `Matrix.IsTPSD`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/TProduct/FrontalTrace.lean`: Third-order tensor slices and fibers (`Matrix.tHorizontalSlice`, `Matrix.tLateralSlice`, `Matrix.tColFiber`, `Matrix.tRowFiber`, `Matrix.tTubeFiber`), Kronecker block-diagonalization (`Matrix.tBdiag`), frontal trace (`Matrix.tFTrace`), cyclicity, and Frobenius inner-product identities.
- `PaperLib/NumericalAnalysis/LinearAlgebra/TProduct/PositiveDefinite.lean`: Tensor positive definiteness (`Matrix.IsTPD`), t-invertibility characterizations, spectral tensor square root (`Matrix.tPosDefSqrt`) and inverse square root (`Matrix.tPosDefInvSqrt`), and conjugate-symmetric Fourier-slice lifting (`Matrix.exists_tTensor_of_tFftReal_prop`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/TProduct/TSVD.lean`: Ordered full and economic real tensor singular value decompositions (`Matrix.exists_orderedFullTSVD`, `Matrix.exists_economicTSVD`).

### Paper Modules (`Papers/arxiv-2601.00729/`)

- `Papers/arxiv-2601.00729.lean`: Barrel module re-exporting all eleven paper modules.
- `Papers/arxiv-2601.00729/Preliminaries.lean`: Section 2 preliminaries (fibers, DFT conjugate-even symmetry, f-diagonality, t-invertibility, eigentubes, and f-diagonalization).
- `Papers/arxiv-2601.00729/TraceOptimization.lean`: Section 3.1–3.3 frontal trace, Frobenius identities, and standard Ky Fan trace extremality.
- `Papers/arxiv-2601.00729/GeneralizedTraceOptimization.lean`: Section 3.4 generalized eigentubes, generalized Ky Fan trace extremality, and eigentube optimality conditions.
- `Papers/arxiv-2601.00729/LinearMethods.lean`: Section 4 MPCA and Section 5 MONPP formalization.
- `Papers/arxiv-2601.00729/KernelMatrices.lean`: Section 6 tensor kernel functions, Gram matrices, Gaussian/RBF RKHS realizations, and double centering.
- `Papers/arxiv-2601.00729/KernelPCA.lean`: Section 6.1 Multidimensional Kernel PCA formalization.
- `Papers/arxiv-2601.00729/KernelONPP.lean`: Section 6.2 Multidimensional Kernel ONPP formalization and infinite-dimensional RKHS witness.
- `Papers/arxiv-2601.00729/NontrivialSpectrum.lean`: Orthogonal-complement matrix and generalized Ky Fan trace minimization supporting Section 7.
- `Papers/arxiv-2601.00729/LocallyLinearEmbedding.lean`: Section 7.1 Multidimensional Locally Linear Embedding formalization.
- `Papers/arxiv-2601.00729/LaplacianEigenmaps.lean`: Section 7.2 Multidimensional Laplacian Eigenmaps formalization.
- `Papers/arxiv-2601.00729/ErrataExamples.lean`: Compiling counterexamples for `## Formalization Notes`.
