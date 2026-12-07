# A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image Transmission (`arXiv:2601.20374`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image Transmission*
- **Author(s)**: Sura Khalid Salsal, Eman Shaker Mahmood, Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin
- **Copyright**: Copyright © 2026 Sura Khalid Salsal, Eman Shaker Mahmood, Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20374v1 (`arXiv:2601.20374v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical components, cryptosystem definitions, and formalizable claims of `arXiv:2601.20374` (Sections 4–7) in Lean 4 (`v4.36.0`) under standard Lean axioms with zero `sorry`s.

Every mathematical equation in Sections 4–5 (Equations (1)–(13)) and the mathematical image-fidelity definitions of Section 6.2 (MSE, PSNR, SSIM) are formalized on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers inside `namespace Papers.arxiv_2601_20374`. Three structural findings surfaced during formalization:

1. **Exact Spatial-Domain Collapse & Refutation of Section 7 Histogram Flattening**: Because the Arnold Cat Map $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ is a symmetric unimodular linear automorphism of $(\mathbb{Z}/b\mathbb{Z})^2$, conjugating it by the 2D DFT collapses identically to a pure spatial coordinate permutation (`IDFT(DFT(B) ∘ A^k) = B ∘ A^{-k}`, and `B ∘ A^k` under pushforward). Composing with pixel shuffling makes the entire cipher (Equations (5)–(8)) a pure coordinate permutation, leaving every image's pixel histogram strictly unchanged and refuting Section 7's claim that the cipher flattens histograms.
2. **Failure of Perfect Secrecy**: Packaging the 8-bit channel restriction as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, any two images with different histograms induce disjoint ciphertext supports for every key distribution `gen`, so the scheme is never `PerfectlySecret`.
3. **Section 4.3 Decryption Discrepancies & Linearity Miracle**: Literal Equations (9) and (10)–(12) contain index-direction and missing-final-transform discrepancies (each witnessed by a compiling counterexample and sharp repair). Remarkably, Section 4.3's prose transform sequence (`DFT ∘ ArnoldCatMap⁻¹ ∘ IDFT`) *does* invert encryption identically because `ArnoldCatMap` is linear and therefore commutes with point reflection $u \mapsto -u$ (whereas a nonlinear frequency permutation breaks the prose sequence, as proved by `blockDecryptProse_fails_for_nonlinear_perm`).

Empirical benchmark measurements in Section 6 (Tables 1–4 and Figures 3–5, reporting wall-clock runtime and floating-point PSNR/SSIM experiments) are non-theorem experimental data and are not restated as formal axioms.

## Formalization Notes

1. **Section 7 — Histogram Analysis vs. Exact Spatial-Domain Collapse (Section 7, `arXiv:2601.20374`)**:
   Section 7 asserts that applying Equations (5)–(8) produces encrypted images whose pixel histograms are very uniform and differ significantly from those of the original images. By 2D Fourier equivariance of invertible linear automorphisms (`Papers.arxiv_2601_20374.dft2D_comp_matApply`, `Papers.arxiv_2601_20374.idft2D_comp_dft2D_matApply_symm`), single-block encryption collapses identically to a spatial coordinate permutation (`Papers.arxiv_2601_20374.blockEncrypt_eq_spatial_perm`, `Papers.arxiv_2601_20374.blockEncryptPush_eq_spatial_perm`), and the full cipher collapses to `Papers.arxiv_2601_20374.fractalEncrypt_eq_comp_effectivePerm`. Consequently, every image's pixel histogram is strictly invariant (`Papers.arxiv_2601_20374.pixelHistogram_fractalEncrypt`, `Papers.arxiv_2601_20374.pixelHistogram_fractalEncryptPush`). We commit the unconditional disproof `Papers.arxiv_2601_20374.refute_section7_histogram_flattening` (for every image grid with more than 2 pixels and every pair of distinct intensities `v₀ ≠ v₁`, there exists a non-constant real image whose encrypted histogram is unchanged and non-uniform for all keys), the `Cslib` non-secrecy proof `Papers.arxiv_2601_20374.not_perfectlySecret_fractalEncScheme`, and the non-degenerate `4 × 4` joint witness `Papers.arxiv_2601_20374.nonvacuity_fractal_encryption_system`.

2. **Equation (9) — Inverse Pixel Shuffling Index Direction (Section 4.3(a), `arXiv:2601.20374`)**:
   Equation (8) defines forward shuffling by $I_{\text{encrypted}}(i) = I_{\text{transformed}}(P(i))$, while literal Equation (9) writes $I_{\text{unshuffled}}(P^{-1}(i)) = I_{\text{encrypted}}(i)$ (equivalently $I_{\text{unshuffled}}(j) = I_{\text{encrypted}}(P(j)) = I_{\text{transformed}}(P^2(j))$). Whenever $P^2 \neq \mathrm{id}$, literal Equation (9) does not invert Equation (8). We formalize the literal map (`pixelUnshuffleLiteral`), prove the counterexample `Papers.arxiv_2601_20374.pixelUnshuffleLiteral_counterexample` on a `2 × 2` real image with a 3-cycle permutation, and formalize the sharp repair `Papers.arxiv_2601_20374.pixelUnshuffle` ($I_{\text{unshuffled}}(P(i)) = I_{\text{encrypted}}(i)$, i.e. $I_{\text{unshuffled}}(j) = I_{\text{encrypted}}(P^{-1}(j))$), proving exact left and right inversion (`pixelUnshuffle_pixelShuffle`, `pixelShuffle_pixelUnshuffle`).

3. **Equations (10)–(12) — Block Decryption Transform Sequence (Section 4.3(h)–(j), `arXiv:2601.20374`)**:
   Equations (10)–(12) list `IDFT` followed by `ArnoldCatMap⁻¹` followed directly by `CombineBlocks`, omitting the final inverse transform back to the spatial domain. Applied to `blockEncrypt b iters B`, this literal sequence returns `idft2D B` rather than `B` (`Papers.arxiv_2601_20374.blockDecryptLiteral_blockEncrypt`), witnessed by the concrete real `2 × 2` counterexample `Papers.arxiv_2601_20374.blockDecryptLiteral_counterexample`. By contrast, restoring the final transform mentioned in Section 4.3's prose ("Lastly, IFFT is reversed on each block") gives `blockDecryptProse = DFT ∘ ArnoldCatMap⁻¹ ∘ IDFT`, which agrees identically with canonical conjugate decryption `blockDecrypt = IDFT ∘ ArnoldCatMap⁻¹ ∘ DFT` (`blockDecryptProse_eq_blockDecrypt`, `blockDecryptProse_blockEncrypt`) because the Arnold Cat Map is linear and commutes with coordinate reflection $u \mapsto -u$. For a nonlinear frequency permutation that does not commute with reflection, the prose order fails (`blockDecryptProse_fails_for_nonlinear_perm`).

4. **Section 6 — Empirical Benchmarks vs. Exact Arithmetic (Section 6, `arXiv:2601.20374`)**:
   Tables 1–4 report empirical timing and floating-point PSNR/SSIM values (34.5–42.5 dB, 0.88–0.98) reflecting numerical rounding or lossy implementation effects. Under exact real/complex arithmetic over `ℂ`, `fractalEncrypt` preserves real-valuedness (`fractalEncrypt_isReal`), block/global sums (`blockEncrypt_sum_eq`, `fractalEncrypt_sum_eq`), and $\ell^2$ energy (`fractalEncrypt_norm_sq_eq`), and `fractalDecrypt` achieves exact zero distortion (`mse_fractalDecrypt_fractalEncrypt` gives `MSE = 0`, `ssim_fractalDecrypt_fractalEncrypt` gives `SSIM = 1`), while `psnr_antitone_mse` confirms that PSNR decreases monotonically as MSE increases.

## Module Structure & Source Correspondence

| Source Reference (`arXiv:2601.20374`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §4.1(b) Eq. (1) 2D DFT | `Fourier2D.lean` | `dft2D`, `dft2D_apply`, `dft2D_apply_exp`, `sum_norm_sq_dft2D` |
| §4.1(b) Eq. (2) 2D IDFT | `Fourier2D.lean` | `idft2D`, `idft2D_apply`, `idft2D_apply_exp`, `idft2D_dft2D`, `dft2D_idft2D` |
| §5(a) Eq. (13) FFT = FastDFT | `Fourier2D.lean` | `fftRoot`, `cslibDft_fftRoot_eq_dft1D`, `eval_fft_eq_dft1D`, `eval_ifft_eq_idft1D`, `fft2DEval_eq_dft2D`, `fft_arith_cost`, `fft2D_separable_arith_cost` |
| §4.1(c) Eq. (3) & §4.3(i) Eq. (11) Arnold Cat Map | `ArnoldCatMap.lean` | `arnoldMatrix`, `arnoldInvMatrix`, `arnoldSL2`, `arnoldCatMap`, `arnoldCatMap_val`, `arnoldCatLinearEquiv`, `arnoldCatMap_fixed_iff`, `arnoldMatrix_pow_succ`, `arnoldCatMap_pow_succ_apply`, `arnoldCatMap_periodic`, `arnoldCatMap_order_two`/`three`/`four`, `arnoldEigenPlus`, `arnoldEigenMinus` |
| §4.1(d) & §4.2(g) Eqs. (4), (8) Pixel Shuffling | `BlockFramework.lean` | `pixelShuffle`, `pixelUnshuffle`, `pixelUnshuffle_pixelShuffle` |
| §4.3(a) Eq. (9) Inverse Pixel Shuffling | `BlockFramework.lean` | `pixelUnshuffleLiteral`, `pixelUnshuffleLiteral_pixelShuffle`, `pixelUnshuffleLiteral_counterexample` |
| §4.2 Eqs. (5)–(8) Block & Full Encryption | `BlockFramework.lean` | `blockIndexEquiv`, `splitBlocks`, `combineBlocks`, `blockEncrypt`, `blockEncryptPush`, `blockEncrypt_eq_spatial_perm`, `fractalEncrypt`, `effectivePerm`, `fractalEncrypt_eq_comp_effectivePerm`, `fractalEncrypt_isReal`, `fractalEncrypt_sum_eq`, `fractalEncrypt_norm_sq_eq` |
| §4.3 Eqs. (10)–(12) Block & Full Decryption | `BlockFramework.lean` | `blockDecrypt`, `blockDecryptProse`, `blockDecryptProse_eq_blockDecrypt`, `blockDecryptProse_fails_for_nonlinear_perm`, `blockDecryptLiteral`, `blockDecryptLiteral_counterexample`, `fractalDecrypt_fractalEncrypt`, `fractalDecryptProse_fractalEncrypt` |
| §7 Histogram Analysis | `SecurityAndFidelity.lean` | `pixelHistogram`, `pixelHistogram_fractalEncrypt`, `pixelHistogram_fractalEncryptPush`, `refute_section7_histogram_flattening`, `fractalEncScheme`, `ciphertextDist_disjoint_support_of_histogram_ne`, `not_perfectlySecret_fractalEncScheme` |
| §6.2 Image Fidelity Criteria | `SecurityAndFidelity.lean` | `mse`, `psnr`, `ssim`, `mse_eq_zero_iff`, `psnr_antitone_mse`, `ssim_self`, `mse_fractalDecrypt_fractalEncrypt`, `ssim_fractalDecrypt_fractalEncrypt`, `nonvacuity_fractal_encryption_system` |

## Upstream Libraries Used

- **`Mathlib`**: `ZMod`, `Complex.exp`, `Real.log`, `Real.sqrt`, `Matrix`, `Matrix.SpecialLinearGroup`, `Nat.fib`, `Equiv.Perm`, `orderOf`, `PMF`.
- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.ciphertextDist`, `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`, `EncScheme.perfectlySecret_iff_ciphertextIndist`.
- **`CslibFrontier`**: `Cslib.dft`, `Cslib.Query.fft`, `Cslib.Query.ifft`, `Cslib.Query.eval_fft`, `Cslib.Query.eval_ifft`, `Cslib.Query.cost_fft`, `Cslib.Query.ArithQuery.honest`, `Cslib.Query.ArithQuery.weight`.
