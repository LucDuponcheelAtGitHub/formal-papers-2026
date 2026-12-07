# Fast Karhunen–Loève Expansions via FFT-Accelerated Toeplitz Operators (`arXiv:2609.26459v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, exact-arithmetic Krylov
invariance theorems, $d$-dimensional BTTB circulant-embedding operators, masked-domain extensions,
positive-definite kernel validations, asymptotic scaling bounds, and $C_4$-symmetry
repeated-eigenvalue truncation-ambiguity results from Nils Wildt and Wolfgang Nowak's paper
`arXiv:2609.26459v2`.

## Source & Attribution

- **Title**: *Fast Karhunen–Loève Expansions via FFT-Accelerated Toeplitz Operators*
- **Author(s)**: Nils Wildt, Wolfgang Nowak
- **Copyright**: Copyright © 2026 Nils Wildt, Wolfgang Nowak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26459 (`arXiv:2609.26459v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Exact-arithmetic formalization vs. empirical hardware benchmarks**:
  - All mathematical claims across Sections 1–4 of
    `fft_kld.tex` (`arXiv:2609.26459v2`,
    submitted `2026-09-23`), Table 1, and Table 2 are formalized
    in exact real arithmetic under standard Lean axioms (`propext`, `Classical.choice`,
    `Quot.sound`).
  - Because Lean formalizes exact mathematical identities over $\mathbb{R}$ rather than hardware
    IEEE-754 `Float64` execution or FFTW/BLAS wall-clock runtime, empirical timings (Figure 1,
    1-thread and 10-thread speedup numbers) and numerical floating-point residuals in Table 1 are
    outside scope.
  - **Table 1 Lanczos convergence & Full-Dense reference**: Exact-arithmetic agreement holds for
    both operator-substitution (`KernelValidation.lean`) and direct full-dense eigendecomposition
    comparisons (`FullDenseValidation.lean`): whenever $k$-step Lanczos reaches exact breakdown on
    an invariant subspace containing the top $k$ eigenmodes (in particular at $k = N$ on simple
    spectra, or at smaller $k$ for seeds spanning the top $k$ distinct modes), all eigenvalues and
    residuals normalized by $\lambda_1^{\text{full}}$ match identically
    (`Table1FullDenseSpectralAgreement`), with zero largest principal angle
    (`Table1FullDenseAgreement`) whenever $\lambda_{m+1} < \lambda_m$; more generally, even on
    $C_4$-degenerate spectra, block/subspace Rayleigh--Ritz over any orthonormal basis covering the
    top $r$ modes satisfies the non-vacuous `Table1SubspaceFullDenseContract` across all seven
    Table 1 configurations (`paper_table1_fullDense_validation`). Simple-spectrum convergence is
    witnessed unconditionally on the $3$-cell Toeplitz covariance
    (`unitGrid3_negSpec_fullDense_validation_witness`), and repeated-eigenvalue omission of
    principal angles (`---` in Table 1) is witnessed on `grid2x2` (`m = 1` vs `m = 2`,
    `grid2x2_squaredExpKernel_fullDense_validation_witness`).
  - **Table 2 mixed-radix FFT & general-grid complexity**: Constructive FFT matvec identities and
    operation-count bounds cover arbitrary grid sizes via both dyadic `Nat.clog 2` circulant padding
    (`BttbOperator.lean`) and constructive 2-3-5-smooth mixed-radix Cooley–Tukey FFT/IFFT
    (`MixedRadixFFT.lean`, proving exact agreement with naive DFT and $O(M \log_2 M)$ work bounds,
    instantiated on `grid48x48` padded to $96 = 2^5 \cdot 3$ and `grid20x20` padded to
    $40 = 2^3 \cdot 5$).
  - **$C_4$-symmetry repeated eigenvalues (`circularCutoutMask`)**: For the $1856$-cell
    `circularCutoutMask` covariance matrix, exact $C_4$ representation theory (`C4SymmetryCount.lean`,
    `TruncationAmbiguity.lean`) proves multiplicity $\ge 2$ and at least $464 = 1856 / 4$ distinct
    straddling truncation ranks $0 < m < 1856$ (`circularCutoutMask_straddling_count_ge_464`), each
    realizing `IsTopMSplittingAmbiguity` ($\pi / 2$ principal angle, zero residual); similarly at
    least $576 = 2304 / 4$ on `grid48x48`. Furthermore, `circularCutoutMask_rank6_truncation_ambiguity`
    (via `SpectralCertificates.lean`, `CircularCutoutApprox.lean`, `CircularCutoutCerts.lean`, and
    `CircularCutoutSpectrum.lean`) certifies unconditionally under standard Lean axioms that the
    $1856 \times 1856$ Gaussian covariance matrix ($\ell = 0.15$) satisfies $126 \le \lambda_5$ and
    $100 \le \lambda_7 = \lambda_6 \le 117$, so $\lambda_6 = \lambda_7$ straddles truncation rank
    $m = 6$ and realizes `IsTopMSplittingAmbiguity` ($\pi / 2$ principal angle, zero normalized
    residual), matching Section 3 (`lines 431–434`). Closed-form straddling (`λ₂ = λ₃`) is also
    certified at $m = 2$ on `grid2x2` and on a $3 \times 3$ symmetric Toeplitz matrix.

## Module Structure

### Paper Formalization (`Papers/arxiv_2609_26459/`)

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`DiscreteKLE.lean`](Papers/arxiv_2609_26459/DiscreteKLE.lean) | `TensorGrid`, equal-volume Galerkin mass matrix, finite discrete KLE, Gaussian i.i.d. modes, top-$m$ MSE optimality, stationary Toeplitz structure, non-stationary & non-equispaced counterexamples | Sec. 1, Sec. 2 (BTTB), Sec. 4 |
| [`KrylovSubstitution.lean`](Papers/arxiv_2609_26459/KrylovSubstitution.lean) | Krylov/Arnoldi/Lanczos operator-substitution invariance, constructive Gram–Schmidt recurrence, three-term Lanczos, non-breakdown from distinct eigenvalues, Rayleigh–Ritz residuals, subspace iteration | Sec. 1, Sec. 2 (Substitution), Sec. 3–4 |
| [`MixedRadixFFT.lean`](Papers/arxiv_2609_26459/MixedRadixFFT.lean) | Constructive radix-2/3/5 mixed-radix Cooley–Tukey FFT/IFFT (`mixedRadixFFT`, `piVarMixedRadixFFT`), exact agreement with `ZMod.piVarDFT`/`piVarIDFT`, $O(M \log_2 M)$ work bounds | Sec. 2, Table 2 |
| [`BttbOperator.lean`](Papers/arxiv_2609_26459/BttbOperator.lean) | $d$-dimensional padded circulant embedding (`M_k ≥ 2 n_k - 1`), real spectrum for even kernels, 1D/dyadic/2-3-5-smooth FFT equivalence, negative-spectrum witness, row-major indexing, `O(2^d N)` / `O(M log M)` Table 2 bounds | Sec. 2 (Toeplitz, $d$-D BTTB), Table 2 |
| [`MaskedDomains.lean`](Papers/arxiv_2609_26459/MaskedDomains.lean) | Zero-extension $E$ & restriction $R = E^\top$, $R K E = K_{\Omega\Omega}$, symmetry/PSD/SPD preservation, Cauchy eigenvalue interlacing, bounding-box FFT Lanczos invariance, `lShapeMask` (`1728`), `circularCutoutMask` (`1856`) | Sec. 2 (Masked domains), Sec. 3, Fig. 2 |
| [`KernelValidation.lean`](Papers/arxiv_2609_26459/KernelValidation.lean) | Strict positive definiteness of `squaredExpKernel` and `mahalanobisGaussianKernel` (`paperNonsepMatrix` non-separability), Table 1 metrics, Björck–Golub principal angles, Table 1 Lanczos substitution agreement + witnesses | Sec. 3, Table 1 |
| [`FullDenseValidation.lean`](Papers/arxiv_2609_26459/FullDenseValidation.lean) | Direct comparison of BTTB/masked-FFT Lanczos and subspace Rayleigh–Ritz against full-dense eigendecomposition (`Table1FullDenseSpectralAgreement`, `Table1FullDenseAgreement`, `Table1SubspaceFullDenseContract`), $k \le N$ invariant-subspace & simple-spectrum convergence, Table 1 (`paper_table1_fullDense_validation`) & `unitGrid3` witnesses | Sec. 3, Table 1 |
| [`C4SymmetryCount.lean`](Papers/arxiv_2609_26459/C4SymmetryCount.lean) | Orthogonal permutation isometries (`permIsometry`), $C_4$ multiplicity $\ge 2$ mechanism, odd-$C_4$ subspace half-dimension & even eigenspace parity, quantitative $\lfloor |I|/4 \rfloor$ straddling-rank lower bound | Sec. 3 (Irregular domains) |
| [`SpectralCertificates.lean`](Papers/arxiv_2609_26459/SpectralCertificates.lean) | Schur row-sum quadratic-form bound, Gershgorin diagonal-dominance/congruence PSD criteria, subspace Rayleigh-quotient eigenvalue localization, scaled rank-one outer-product transfer bounds | Sec. 3 (Irregular domains) |
| [`CircularCutoutApprox.lean`](Papers/arxiv_2609_26459/CircularCutoutApprox.lean) | Rank-8 rational 1D kernel approximation `k1TildeReal` on `Fin 48`, rank-64 Kronecker surrogate `kMaskTilde` on `circularCutoutMask`, certified Schur operator-norm bound `‖K_mask - kMaskTilde‖₂ ≤ 4` | Sec. 3 (Irregular domains) |
| [`CircularCutoutCerts.lean`](Papers/arxiv_2609_26459/CircularCutoutCerts.lean) | Exact `decide` integer Gram matrices, lower-bound Rayleigh certificates, and Gershgorin congruence upper-bound certificates across the $D_4$ symmetry sectors of `kMaskTilde` on `circularCutoutMask` | Sec. 3 (Irregular domains) |
| [`CircularCutoutSpectrum.lean`](Papers/arxiv_2609_26459/CircularCutoutSpectrum.lean) | $D_4$ sector orthogonality and exact certification of `126 ≤ λ₅`, `100 ≤ λ₇ = λ₆ ≤ 117` (`circularCutoutMask_lambda6_eq_lambda7`) on the `1856 × 1856` circular cutout | Sec. 3 (Irregular domains) |
| [`TruncationAmbiguity.lean`](Papers/arxiv_2609_26459/TruncationAmbiguity.lean) | `IsSubspaceSplittingAmbiguity`, `IsTopMSplittingAmbiguity` (`maxPrincipalAngle = π / 2`, `normalizedResidualNorm = 0`), quantitative $C_4$ straddling counts (`≥ 576` on `grid48x48`, `≥ 464` on `circularCutoutMask`), certified rank-6 `circularCutoutMask_rank6_truncation_ambiguity`, `grid2x2` & Toeplitz witnesses | Sec. 3 (Irregular domains) |

### Supporting Library Modules (`PaperLib/`)

- [`PaperLib/Analysis/Fourier/ProductTorus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ProductTorus.lean): multivariate finite-product DFT (`ZMod.piVarDFT`, `ZMod.piVarIDFT`), Parseval/Plancherel identities, and circular convolution theorem on $\prod_k \mathbb{Z}/M_k\mathbb{Z}$.
- [`PaperLib/Analysis/Fourier/CooleyTukey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/CooleyTukey.lean): constructive radix-2 Cooley–Tukey FFT/IFFT (`ZMod.cooleyTukeyFFT`, `ZMod.piVarRadix2FFT`), correctness against naive DFT, and exact operation-count bounds (`O(M log M)`).
- [`PaperLib/Analysis/Fourier/ToeplitzEmbedding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ToeplitzEmbedding.lean): signed modular displacements, 1D and $d$-level Toeplitz/circulant embedding matrices (`multiToeplitz`, `multiCirculant`), real Fourier spectrum of symmetric arrays, and exact $O(M \log M)$ FFT matvec identity.
