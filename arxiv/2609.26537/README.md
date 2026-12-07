# Notes on Fourier-Bessel Wavelets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2609.26537v1** (*"Notes on Fourier-Bessel wavelets"* by Marcel Venturotti and Georgios Exarchakis), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_26537`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing **arXiv:2609.26537v1** (*"Notes on Fourier-Bessel wavelets"* by Marcel Venturotti and Georgios Exarchakis, compiled source `fourer-bessel-wavelets.tex`) in Lean 4. For each item below, we cite the exact compiled source location in `arXiv:2609.26537v1`, explain the mathematical discrepancy, reference a compiling Lean counterexample on canonical carriers satisfying the source assumptions, and state the repaired Lean theorem.

---

### 1. Omitted $2\pi$ Prefactor in the 2D Fourier Wavelet Formula and Radial Fourier Response

#### Compiled Source Location (`arXiv:2609.26537v1`)
- **Theorem 5.1 (Equation (127))**: `fourer-bessel-wavelets.tex`, lines 1389–1450 (specifically lines 1393–1400 and proof step at line 1415).
- **Radial Fourier Response (Equations (106) and (111))**: `fourer-bessel-wavelets.tex`, lines 1223–1231 and 1273–1281.

#### Note
1. **Omitted $2\pi$ factor**: In Equation (118) (line 1338), the 2D Fourier transform is defined with unit Lebesgue measure:
   $$\widehat{f}(k_x, k_y) = \int_{\mathbb{R}^2} f(x,y) e^{-i(k_x x + k_y y)}\,\mathrm{d}x\,\mathrm{d}y.$$
   In Lemma 2 (Equation (122), line 1359), the angular integral is evaluated as:
   $$\int_0^{2\pi} e^{im\varphi} e^{-iq\rho\cos(\varphi - \phi)}\,\mathrm{d}\varphi = 2\pi (-i)^m e^{im\phi} J_m(q\rho).$$
   When substituting Lemma 2 into the polar 2D integral in the proof of Theorem 5.1 (line 1415), the $2\pi$ prefactor was omitted. Consequently, Equation (127) prints $(-i)^m e^{im\phi} N_{m,k} [\dots]$ without the prefactor $2\pi$, and Equations (106) and (111) omit $2\pi$ in $R_{m,k}(q)$ (which affects the unnormalised Fourier transform $\widehat{\psi}_{m,k}(q, \phi)$ and its squared magnitude in frame energy sums relative to the low-pass filter $\widehat{\phi}(q) = \exp(-\sigma^2 q^2/2)$, though the constant $2\pi$ cancels in the peak-normalised filter $N^{(1)}_{m,k} \widehat{\psi}_{m,k}$ and in the stationary-point Equations (109), (110), and (113)).
2. **Condition $m = 0$ on the radial correction integral**: In the proof of Theorem 5.1 (lines 1437–1449), the correction integral $\int_0^\infty e^{-\rho^2/(2\sigma^2)} J_m(q\rho) \rho\,\mathrm{d}\rho$ is replaced by $\sigma^2 e^{-\sigma^2 q^2/2}$. That evaluation holds specifically at $m = 0$ (for $m \ne 0$, the integral differs—for instance, at $m = 1, q = 0$, the integrand vanishes identically whereas $\sigma^2 e^{-\sigma^2 q^2/2} = \sigma^2 \ne 0$—and the formula holds for $m \ne 0$ because the zero-mean constant satisfies $K_{m,k} = 0$).

#### Compiling Lean Counterexample
In [FourierRepresentation.lean](Papers/arxiv_2609_26537/FourierRepresentation.lean), `Papers.arxiv_2609_26537.fourierWaveletUnscaledRHS` defines the expression printed in Equation (127) without the $2\pi$ factor, and `Papers.arxiv_2609_26537.exists_counterexample_fourierWavelet_unscaled` proves that at $(m, k, \sigma, K, N, q, \phi) = (1, 1, 1, 0, 1, \lambda_{1,1}, 0)$ (satisfying $1 \le k$, $0 < \sigma$, $m = 0 \lor K = 0$, $N \ne 0$, and $0 < q$):
```lean
fourierTransform2D (spatialWavelet m k σ K N) (MeasureTheory.polarVec2D q ϕ) ≠
  fourierWaveletUnscaledRHS m k σ K N q ϕ
```

#### Repaired Lean Statements
- **2D Fourier representation** ([FourierRepresentation.lean](Papers/arxiv_2609_26537/FourierRepresentation.lean)):
  - `Papers.arxiv_2609_26537.fourierWavelet_eq` includes both the explicit hypothesis `hmK : m = 0 ∨ K = 0` and the prefactor `2 * (π : ℂ)` on the right-hand side.
  - `Papers.arxiv_2609_26537.fourierWavelet_zeroMean_eq` specializes `K = zeroMeanConst m k σ` (where `m = 0 ∨ (zeroMeanConst m k σ : ℂ) = 0` holds unconditionally) with the `2 * (π : ℂ)` factor.
  - `Papers.arxiv_2609_26537.fourierWavelet_eq_two_pi_mul_unscaled` establishes the exact relation `fourierTransform2D (spatialWavelet m k σ K N) (MeasureTheory.polarVec2D q ϕ) = 2 * (π : ℂ) * fourierWaveletUnscaledRHS m k σ K N q ϕ`.
- **Radial Fourier response and peak normalisation** ([Normalisation.lean](Papers/arxiv_2609_26537/Normalisation.lean)):
  - `Papers.arxiv_2609_26537.unscaledRadialFourierResponse` captures the printed expression without $2\pi$, while `Papers.arxiv_2609_26537.radialFourierResponse` is `2 * π * unscaledRadialFourierResponse m k σ q`, and `Papers.arxiv_2609_26537.peakNormConst_eq_inv_two_pi_mul_unscaled` relates the resulting peak normalisation constants.

---

### 2. Zeroth-Order Root-Index Offset in McMahon's Asymptotic Formula

#### Compiled Source Location (`arXiv:2609.26537v1`)
- **McMahon Approximation (Equations (72) and (73))**: `fourer-bessel-wavelets.tex`, lines 861–870 (and repeated in Section 6 as Equations (134) and (135) at lines 1481–1489).

#### Note
Throughout `arXiv:2609.26537v1` (Proposition 3.1, lines 826–830, and Table 2, lines 1519–1523), the Neumann eigenvalues $\lambda_{m,k}$ ($k = 1, 2, \dots$) are defined as the *positive* roots of $J_m'$. For $m = 0$, $J_0'(0) = -J_1(0) = 0$ is a root at the origin that is excluded from the positive sequence $\lambda_{0,1} \approx 3.8317, \lambda_{0,2} \approx 7.0156, \dots$ (whereas for $m \ge 1$, the first positive root $\lambda_{m,1}$ corresponds to $k = 1$ in the standard McMahon phase). With the formula in Equation (73),
$$\beta_{m,k} = \left(k + \frac{m}{2} - \frac{3}{4}\right)\pi,$$
we have $\beta_{0,k} = (k - \frac{3}{4})\pi$, which matches $\lambda_{0,k-1}$ rather than $\lambda_{0,k}$ (for example, at $m = 0, k = 5$, Table 2 lists $\lambda_{0,5} \approx 16.4706$, whereas $\beta_{0,5} = 4.25\pi \approx 13.3518$ and $\beta_{0,6} = 5.25\pi \approx 16.4934$). Consequently, for $m = 0$, $\lambda_{0,k} - \beta_{0,k} \to \pi$ as $k \to \infty$ rather than $0$, while $\lambda_{0,k} - \beta_{0,k+1} \to 0$. (Consecutive eigenvalue differences $\lambda_{0,k+1} - \lambda_{0,k} \to \pi$ in Equation (136) are unaffected because the constant offset cancels.)

#### Compiling Lean Counterexample
In [DiskHarmonics.lean](Papers/arxiv_2609_26537/DiskHarmonics.lean), `Papers.arxiv_2609_26537.not_tendsto_neumannEigenvalue_zero_sub_mcmahonBeta` proves:
```lean
¬ Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 k) atTop (𝓝 0)
```
by showing `neumannEigenvalue 0 k - mcmahonBeta 0 k → π` and `π ≠ 0`.

#### Repaired Lean Statements
- **Asymptotic phase limits** ([DiskHarmonics.lean](Papers/arxiv_2609_26537/DiskHarmonics.lean)):
  - `Papers.arxiv_2609_26537.tendsto_neumannEigenvalue_sub_mcmahonBeta` proves `Tendsto (fun k : ℕ ↦ neumannEigenvalue m k - mcmahonBeta m k) atTop (𝓝 0)` for all `m ≠ 0`.
  - `Papers.arxiv_2609_26537.tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ` proves `Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1)) atTop (𝓝 0)` for `m = 0`.
  - `Papers.arxiv_2609_26537.tendsto_neumannEigenvalue_zero_sub_mcmahonBeta` proves `Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 k) atTop (𝓝 π)`.
  - `Papers.arxiv_2609_26537.tendsto_neumannEigenvalue_succ_sub` and `Papers.arxiv_2609_26537.tendsto_eigenvalueSpacing_atTop` ([FrequencyTiling.lean](Papers/arxiv_2609_26537/FrequencyTiling.lean)) prove `eigenvalueSpacing m k → π` for every integer order `m : ℤ`, including `m = 0`.

## Source & Attribution

- **Title**: *Notes on Fourier-Bessel wavelets*
- **Author(s)**: Marcel Venturotti, Georgios Exarchakis
- **Copyright**: Copyright © 2026 Marcel Venturotti, Georgios Exarchakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26537 (`arXiv:2609.26537v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This development formalizes the mathematical foundations, constructions, normalisation constants, Fourier-domain representation, and frequency-tiling frame theory developed in Sections 2–6 of `arXiv:2609.26537v1`, under standard Lean axioms and zero `sorry`s:

- **Included**: Every formal mathematical definition, lemma, proposition, and theorem in Sections 2–6 of `arXiv:2609.26537v1` (Bessel and modified Bessel properties, Plancherel and $L^1$–$L^\infty$ bounds, unit-disk Helmholtz eigenvalues and orthonormal disk harmonics, McMahon asymptotics and $\pi$-spacing, Weber's exponential integrals, spatial Fourier–Bessel wavelets and Gaussian low-pass filter, zeroth-order zero-mean correction, $L^2$ and peak normalisations, stationary-point equations for peak frequencies, 2D Fourier representation and angular phase equivariance, filter-bank frame energy conservation, pyramidal filter counts, and passband frame bounds on $\lVert\omega\rVert \le 0.75\pi$).
- **Excluded / Scoped**: Numerical tables and figures (such as the floating-point spacing table and numerical frame-ratio plots) and the companion Python `fbscatnet` scattering experiments are computational artifacts outside the formalization scope. Informal large-argument heuristic remarks in Section 4.4 ($q_{m,k}^\ast \approx \lambda_{m,k}$ when $\sigma^2 \lambda_{m,k}^2 \gg 1$) are not stated as formal theorems in the source; the exact stationary-point equations and existence of a positive global maximizer of the radial Fourier response are formalized in full.
- **Source Statement Discrepancies**: Two mathematical discrepancies identified during formalization of `arXiv:2609.26537v1`—namely, (1) the omitted $2\pi$ factor in the 2D Fourier wavelet representation and unscaled radial Fourier response (together with the $m = 0$ condition on the radial correction integral), and (2) the zeroth-order root-index offset in McMahon's asymptotic phase formula—are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

| Source Section (`arXiv:2609.26537v1`) | Lean Module | Key Declarations (`Papers.arxiv_2609_26537.*`) |
|:--- |:--- |:--- |
| Umbrella Export | [Papers/arxiv_2609_26537.lean](Papers/arxiv_2609_26537/) | Re-exports all six formalization modules |
| Section 2: Mathematical Background | [Background.lean](Papers/arxiv_2609_26537/Background.lean) | `besselJ_ode`, `besselJ_hasSum_series`, `exists_besselJ_largeArg_asymptotic`, `besselJ_neg_order`, `besselI_eq_complex_besselJ`, `besselI_hasSum_series`, `scaledBesselI`, `besselJ_deriv_eq_half_sub`, `besselJ_deriv_eq_sub_div`, `besselJ_deriv_eq_div_sub`, `HasZeroMean`, `fourierTransform1D`, `plancherel_1d`, `fourierTransformD`, `norm_fourierTransformD_le` |
| Section 3: Fourier–Bessel Disk Harmonics | [DiskHarmonics.lean](Papers/arxiv_2609_26537/DiskHarmonics.lean) | `polarLaplacian_besselJ_mul_cos`, `polarLaplacian_besselJ_mul_sin`, `radialBessel_ode`, `neumannEigenvalue`, `deriv_besselJ_neumannEigenvalue`, `diskOrthoNorm`, `diskHarmonic`, `laplacian_re_diskHarmonic`, `integral_diskHarmonic_mul_conj_diskHarmonic`, `mcmahonBeta`, `tendsto_neumannEigenvalue_sub_mcmahonBeta`, `tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ`, `tendsto_neumannEigenvalue_succ_sub` |
| Sections 4.1–4.2: Wavelets & Zero-Mean Correction | [Wavelets.lean](Papers/arxiv_2609_26537/Wavelets.lean) | `weber_first_integral`, `weber_second_integral`, `spatialWavelet`, `lowPassSpatial`, `lowPassFourier`, `integral_lowPassSpatial`, `fourier_lowPassSpatial_eq`, `zeroMeanConst`, `integral_spatialWavelet_zero_iff`, `integral_spatialWavelet_eq_zero` |
| Sections 4.3–4.4: $L^2$ & Peak Normalisation | [Normalisation.lean](Papers/arxiv_2609_26537/Normalisation.lean) | `l2NormDenomPosOrder`, `l2NormDenomZeroOrder`, `l2NormConst`, `integral_norm_sq_spatialWavelet_l2NormConst`, `unscaledRadialFourierResponse`, `radialFourierResponse`, `peakResponseSup`, `peakNormConst`, `exists_isMaxOn_abs_radialFourierResponse`, `besselI_deriv_eq_half_add`, `deriv_radialFourierResponse_of_ne_zero_eq_zero_iff`, `deriv_radialFourierResponse_zero_eq_zero_iff`, `exists_stationary_point_radialFourierResponse` |
| Section 5: Fourier-Domain Representation | [FourierRepresentation.lean](Papers/arxiv_2609_26537/FourierRepresentation.lean) | `fourierTransform2D`, `inner_polarVec2D_eq`, `angularFourierBesselIntegral`, `fourierWavelet_eq`, `fourierWavelet_zeroMean_eq`, `fourierWavelet_angular_shift`, `fourierWaveletUnscaledRHS`, `fourierWavelet_eq_two_pi_mul_unscaled`, `exists_counterexample_fourierWavelet_unscaled` |
| Section 6: Frequency Tiling & Eigenvalue Spacing | [FrequencyTiling.lean](Papers/arxiv_2609_26537/FrequencyTiling.lean) | `eigenvalueSpacing`, `tendsto_eigenvalueSpacing_atTop`, `tendsto_neumannEigenvalue_div_nat`, `mcmahonSecondOrder`, `tendsto_neumannEigenvalue_sub_mcmahonSecondOrder`, `filterBankEnergy`, `IsFilterBankFrame`, `IsTightFilterBankFrame`, `plancherel_2d`, `tightFilterBankFrame_energy_conservation`, `filterBankFrame_subband_energy_bounds`, `exists_isTightFilterBankFrame`, `pyramidalFilterIndices`, `card_pyramidalFilterIndices`, `isPassbandFilterBankFrame_pyramidal_benchmark`, `not_isFiniteFilterBankFrame_fbWaveletFilter` |
