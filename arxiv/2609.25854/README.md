# Formalization of `arXiv:2609.25854`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hans Georg Brachtendorf and Kai Bittner, *A Multirate Transient Simulation
Technique for Circuits described by Integro-Differential Equations* (`arXiv:2609.25854`, submitted
2026-09-22, compiled source `MultirateConvolutionArXiv.tex`).

## Formalization Notes

All references below refer strictly to compiled LaTeX before `\end{document}` in
`MultirateConvolutionArXiv.tex` (`arXiv:2609.25854`, 2026-09-22).

### 1. Omitted `\partial / \partial \hat{t}` derivative in `(eq.2)` and `(eq.4)`

- **Source location**: Section 2, `(eq.2)` (`MultirateConvolutionArXiv.tex`, lines 231–236);
  Section 3, `(eq.4)` (`MultirateConvolutionArXiv.tex`, lines 281–288).
- **Note**: In both equations, the middle term is printed as
  `+\,\frac{d(\omega(\tau)\,\tau)}{d\tau}\,q(\hat{x}(\tau,\hat{t}))`, omitting the partial
  derivative `\frac{\partial}{\partial \hat{t}}` on `q(\hat{x}(\tau,\hat{t}))`. Differentiating
  `q(\hat{x}(t,\omega(t)t+\Theta))` with respect to `t` along a characteristic curve produces
  `\frac{\partial}{\partial \tau} q(\hat{x}) + \frac{d(\omega(\tau)\tau)}{d\tau}\frac{\partial}{\partial \hat{t}} q(\hat{x})`.
  Without `\frac{\partial}{\partial \hat{t}}`, neither `(eq.2)` nor `(eq.4)` agrees with the
  underlying DAE `(eq.1)` or integro-DAE `(eq.3)` along characteristics.
- **Lean counterexample**: `Papers.arxiv_2609_25854.literal_eq2_counterexample`
  ([`MultirateDAE.lean`](Papers/arxiv_2609_25854/MultirateDAE.lean)) constructs a smooth `N = 1` model with `q = id`,
  `i = 0`, constant frequency `\omega(t) = 1`, `s(t) = \cos t`, `\hat{s}(\tau,\hat{t}) = \cos \hat{t}`,
  and `x_0(\theta) = \sin \theta`, proving both directions:
  1. `\hat{x}(\tau,\hat{t}) = \sin \hat{t}` satisfies the repaired multirate PDE (`IsCorrectedMultiratePde`)
     and restricts to a DAE solution (`IsDaeSolution`), yet fails both literal equations
     (`IsLiteralMultiratePde` and `IsLiteralMultirateIntegroPde` with `\hat{Y} = 0`).
  2. `\tilde{x}(\tau,\hat{t}) = e^{-\tau}\sin\hat{t} + (1 - e^{-\tau})\cos\hat{t}` satisfies both
     literal equations with matching initial condition and characteristic source, yet its
     characteristic restriction fails `IsDaeSolution` at `t = \pi/2`.
- **Amended formalization**: `IsCorrectedMultiratePde`, `IsCorrectedMultirateIntegroPde`,
  `isDaeSolution_along_characteristic_iff`, `isIntegroDaeSolution_along_characteristic_of_eq1`, and
  `isIntegroDaeSolution_along_characteristic_of_eq2` in [`MultirateDAE.lean`](Papers/arxiv_2609_25854/MultirateDAE.lean)
  include the `\partial/\partial \hat{t}` directional derivative term `ω' • D (0, 1)`.

### 2. Upper integration limit `\tau` in `(60)`

- **Source location**: Section 4, `(60)` (`MultirateConvolutionArXiv.tex`, line 473).
- **Note**: Equation `(60)` evaluates `\hat{y}(t, \omega_0 t + \Theta)` along the
  characteristic `(t, \omega_0 t + \Theta)` by substituting `\tau = t` into `(eq.5a)`, writing
  `\int_{-\infty}^\tau h(t - \tau') \hat{x}(\tau', \omega_0 \tau' + \Theta) d\tau'` instead of
  upper limit `\int_{-\infty}^t`. The immediately following equalities in `(60)` (`\int_0^\infty`
  and `h(t) * x_\Theta(t)`) correspond to upper limit `t`.
- **Lean counterexample**: `Papers.arxiv_2609_25854.characteristic_60_upperLimit_counterexample`
  ([`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean)) takes the causal `L¹` kernel
  `h(s) = 1_{[0,\infty)}(s) e^{-s} I`, constant `\hat{x}(\tau, \hat{t}) = (1)`, `\omega_0 = 1`,
  `\theta = 0`, `t = 1`, and `\tau = 0`, showing
  `bivariateMeasureConv h (periodicDiracKernel 1) xHat 1 1 ≠ ∫_{-∞}^0 h(1 - τ') \hat{x}(τ', τ') dτ'`.
- **Amended formalization**: `constFreqConv_along_characteristic`
  ([`MultirateDAE.lean`](Papers/arxiv_2609_25854/MultirateDAE.lean)) and
  `bivariateMeasureConv_periodicDirac_along_characteristic`
  ([`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean)) prove `(60)` with the upper
  limit `t`.

### 3. Unsigned `1 / \omega_0` scaling in the proof of Theorem 5.2

- **Source location**: Section 5, proof of Theorem 5.2
  (`MultirateConvolutionArXiv.tex`, lines 581–586).
- **Note**: The intermediate rescaling step writes
  `\frac{1}{2\pi} h(\tau)\sum_k e^{-j k \omega_0 \tau} e^{j k \hat{t}} = \frac{1}{\omega_0} h(\tau) \delta(\tau - \hat{t}/\omega_0)`
  and then appeals to `\delta(a t - t_0) = \frac{1}{|a|}\delta(t - t_0 / a)` to conclude
  `h(\tau)\sum_k \delta(\omega_0 \tau - \hat{t})`. Writing `1/\omega_0` rather than `1/|\omega_0|`
  (with `\omega_0 \neq 0`) introduces a sign mismatch `|\omega_0|/\omega_0 = -1` when `\omega_0 < 0`
  and divides by zero when `\omega_0 = 0` (the final right-hand expression also omits `- 2\pi k`
  shifts inside the sum over periodic translates). The statement of Theorem 5.2
  itself holds on `\mathbb{T}` for all `\omega_0 \in \mathbb{R}`.
- **Lean counterexample**: `Papers.arxiv_2609_25854.theorem_5_2_negFreq_counterexample`
  ([`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean)) takes the constant smooth
  periodic test function `\varphi \equiv 1` on `Torus` and `\omega_0 = -2`, proving
  `((|\omega_0| / \omega_0 : ℝ) : ℂ) * \varphi(\omega_0 \tau) ≠ \varphi(\omega_0 \tau)` for all
  `\tau \in \mathbb{R}`, while simultaneously confirming `weakPeriodicDiracSum_hasSum` holds at
  both `\omega_0 = -2` and `\omega_0 = 0`.
- **Amended proof**: `weakPeriodicDiracSum_hasSum` and `weakPeriodicDiracSum_hasSum_of_c2`
  ([`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean)) prove Theorem 5.2
  directly by Fourier-series inversion on `Torus = AddCircle (2 * π)` for arbitrary `\omega_0 \in \mathbb{R}`.

## Source & Attribution

- **Title**: *A Multirate Transient Simulation Technique for Circuits described by Integro-Differential Equations*
- **Author(s)**: Hans Georg Brachtendorf, Kai Bittner
- **Copyright**: Copyright © 2026 Hans Georg Brachtendorf, Kai Bittner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25854 (`arXiv:2609.25854v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Sections covered**: Every formalizable definition, equation, theorem, and remark across
  Sections 2–6 of `arXiv:2609.25854` (`MultirateConvolutionArXiv.tex`) is formalized, exported
  through [`Papers.arxiv_2609_25854`](Papers/arxiv_2609_25854/). Section 1 (Introduction) and
  the Conclusion/Acknowledgment consist of informal motivation and summaries.
- **Explicit regularity & repairs**: Analytic statements make routine integrability, smoothness,
  or summability assumptions explicit (`Integrable`, `MemLp ... 2`, `ContDiff ℝ 2`, `Summable`,
  real-valuedness `IsRealValuedL2`/`IsRealValuedL2C` for equal power and RF reconstruction).
  Three compiled source discrepancies are amended in the main theorems and documented with
  formal counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (`eq.1`, `eq.2`, `eq.2a`, characteristic equivalence) | [`MultirateDAE.lean`](Papers/arxiv_2609_25854/MultirateDAE.lean) | `phase`, `characteristic`, `xTheta`, `IsDaeSolution`, `IsCorrectedMultiratePde`, `isDaeSolution_along_characteristic_iff`, `eq_of_unique_dae_along_characteristic` |
| Sec. 3 (`eq.3`, `eq.4`, `eq.5`, `eq.5b`, Theorem 3.2) | [`MultirateDAE.lean`](Papers/arxiv_2609_25854/MultirateDAE.lean) | `IsCausal`, `univariateConv`, `univariateConvLpCLM`, `IsIntegroDaeSolution`, `IsCorrectedMultirateIntegroPde`, `constFreqConv`, `bivariateConv`, `bivariateConvLpCLM`, `SatisfiesKernelEq1`, `SatisfiesKernelEq2`, `isIntegroDaeSolution_along_characteristic_of_eq1`, `rcIntegroDaeWitness` |
| Sec. 4 (`(70)`, Theorem 4.1, `eq.5a`, `(60)`) | [`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean) | `periodicDirac`, `periodicDiracKernel`, `bivariateMeasureConv`, `SatisfiesMeasureKernelEq1`, `SatisfiesMeasureKernelEq2`, `satisfiesMeasureKernelEq1_periodicDirac`, `satisfiesMeasureKernelEq2_periodicDirac`, `bivariateMeasureConv_periodicDirac_eq_constFreqConv`, `bivariateMeasureConv_periodicDirac_along_characteristic` |
| Sec. 5 (`eq.6`, `8a`, `eq.8`, Theorem 5.1 / `(80)`, Remark 5.1 (bandpass truncation, distinct from Theorem 5.1), Theorem 5.2) | [`PeriodicDiracAndFourier.lean`](Papers/arxiv_2609_25854/PeriodicDiracAndFourier.lean) | `xHatCoeff`, `xHatCoeff_neg`, `hasSum_xHatCoeff_fourier`, `fourierCoeff_constFreqConv`, `constFreqConv_hasSum_modes`, `angFourier`, `angFourier_modulated_causal_conv`, `fourier_orthogonality_volume`, `weakKernel_of_fourierSeries`, `bandpass_twoModeApprox_error`, `weakPeriodicDiracSum_hasSum`, `constFreqWitness` |
| Sec. 6.1 & Remark 6.1 (Hilbert transform, analytic signal, ECB signal, quadrature, inverse, equal power) | [`HilbertAndBasebandSignal.lean`](Papers/arxiv_2609_25854/HilbertAndBasebandSignal.lean) | `hilbertL2`, `analyticSignalPosL2`, `analyticSignalNegL2`, `isRealValuedL2_hilbertTransform`, `modulateL2`, `ecbSignalL2`, `basebandInphase`, `basebandQuadrature`, `rfSignalFromEcbL2`, `ae_rfSignalFromEcbVecL2_ecbSignalL2`, `norm_ecbSignalL2_of_isRealValued`, `norm_ecbSignalL2_of_isRealValuedC` |
| Sec. 6.2, Remark 6.2 & `(eq.8)` `k = 1` compatibility | [`EquivalentComplexBaseband.lean`](Papers/arxiv_2609_25854/EquivalentComplexBaseband.lean) | `ecbFilterFreq`, `ecbImpulseL2`, `l1ConvL2`, `conv_L2_eq_fourierInv_mul`, `coeFn_fourier_ecbConv_eq_mul`, `ae_ecbConv_eq_conv`, `ecbImpulseOpL2`, `coeFn_fourier_ecbConvVec_eq_mul`, `ae_ecbConvVec_eq_conv`, `coeFn_fourier_ecbConvVec_eq_angFourier_shift`, `ae_modulated_causal_conv_L2_eq_ecbConvVec`, `ecbWitness` |
| Discrepancies & counterexamples | `## Formalization Notes` | `literal_eq2_counterexample`, `characteristic_60_upperLimit_counterexample`, `theorem_5_2_negFreq_counterexample` |
