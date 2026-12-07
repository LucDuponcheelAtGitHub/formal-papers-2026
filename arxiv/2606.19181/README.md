# Noise Seeded Oscillators: Demographic Fluctuations in a Multi-Populations Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in:

> Francesca Di Patti, Duccio Fanelli, Perla Rosi,
> *Noise seeded oscillators: on the role of demographic fluctuations in a multi-populations model*,
> `arXiv:2606.19181v1` (`nlin.AO`, `math-ph`, `math.MP`, June 2026).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Francesca Di Patti, Duccio Fanelli, and Perla Rosi, *Noise seeded oscillators: on the role of demographic fluctuations in a multi-populations model* (`arXiv:2606.19181v1`, `main_JComplex.tex`).

### 1. Missing Exponent in Constant Term $C$ of the Power-Spectrum Denominator (Section 3, Eq. (16))

- **Location**: `main_JComplex.tex`, Section 3, Eq. `\eqref{eq:denominatorP}` (Eq. (16), lines 228–242).
- **Statement in preprint**: Under the standing model assumptions $r > 0$, $\gamma > 0$, $\alpha_z > 0$, $\delta_z > 0$, $V > 0$, $V_1 > 0$, and $1 - \gamma\frac{\alpha_z}{\delta_z} > 0$, the preprint writes
  $$\det(\Phi)\det(\Phi^{\dagger}) = (\delta_z^2 + \omega_{\tau_1}^2)\left\{[\omega_{\tau_1}^2 - A]^2 + 2\omega_{\tau_1}^2 B + C\right\}$$
  with
  $$C = \frac{V_1^4}{V^4}\left(1 + \gamma\frac{\alpha_z}{\delta_z}\right)^4\left[1 + \frac{r^2}{8}\left(1 - \gamma\frac{\alpha_z}{\delta_z}\right)\right].$$
- **Note**: Letting $a = \frac{V_1}{V}\left(1 + \gamma\frac{\alpha_z}{\delta_z}\right)$ and $w = \frac{V_1}{V}\frac{r}{4}\left(1 - \gamma^2\frac{\alpha_z^2}{\delta_z^2}\right)$, direct expansion of $|\det\Phi(\omega_{\tau_1})|^2 = \det(\Phi)\det(\Phi^{\dagger})$ gives
  $$\det(\Phi)\det(\Phi^{\dagger}) = (\delta_z^2 + \omega_{\tau_1}^2)\left[(\omega_{\tau_1}^2 - w^2)^2 + 2a^2\omega_{\tau_1}^2 + a^4 + 2a^2 w^2\right].$$
  Since $w^2 = \frac{r^2}{16}\frac{V_1^2}{V^2}\left(1 - \gamma\frac{\alpha_z}{\delta_z}\right)^2\left(1 + \gamma\frac{\alpha_z}{\delta_z}\right)^2$, the constant term inside the braces is
  $$C_{\mathrm{exact}} = a^4 + 2a^2 w^2 = \frac{V_1^4}{V^4}\left(1 + \gamma\frac{\alpha_z}{\delta_z}\right)^4\left[1 + \frac{r^2}{8}\left(1 - \gamma\frac{\alpha_z}{\delta_z}\right)^2\right],$$
  so the factor $\left(1 - \gamma\frac{\alpha_z}{\delta_z}\right)$ in the preprint's formula for $C$ omits the square exponent. Because $C_{\mathrm{exact}}$ does not depend on $\omega_{\tau_1}$, minimizing $[\omega_{\tau_1}^2 - A]^2$ still yields the approximate peak frequency $\omega_{\tau_1}^* = \frac{r}{4}\frac{V_1}{V}\left(1 - \gamma^2\frac{\alpha_z^2}{\delta_z^2}\right)$ in Eq. `\eqref{eq:omegaPeak}` (Eq. (17)).
- **Counterexample & Formal Repair**:
  - For every parameter tuple satisfying $r, \gamma, \alpha_z, \delta_z, V, V_1 > 0$ and $0 < 1 - \gamma\frac{\alpha_z}{\delta_z}$, we have $1 - \gamma\frac{\alpha_z}{\delta_z} \in (0, 1)$, so $C_{\mathrm{exact}} < C_{\mathrm{paper}}$ and Eq. `\eqref{eq:denominatorP}` fails for every $\omega_{\tau_1} \in \mathbb{R}$ (`Papers.arxiv_2606_19181.denomCoeffCExact_lt_denomCoeffCPaper`, `Papers.arxiv_2606_19181.paper_denominatorP_ne_of_pos`).
  - Explicitly, at the preprint's benchmark parameters $(r, \gamma, \alpha_z, \delta_z, V, V_1) = (50, 0.9, 0.4, 0.8, 200, 100)$, $C_{\mathrm{exact}} = \frac{2162158017}{81920000} \ne \frac{978169623}{20480000} = C_{\mathrm{paper}}$ (`Papers.arxiv_2606_19181.denomCoeffCExact_benchmark_eq`, `Papers.arxiv_2606_19181.denomCoeffCPaper_benchmark_eq`, `Papers.arxiv_2606_19181.paper_denominatorP_benchmark_counterexample`).
  - The exact algebraic identity with $C_{\mathrm{exact}}$ is proved in `Papers.arxiv_2606_19181.det_mul_conjTranspose_fourierResolvent3` (`Papers/arxiv_2606_19181/PowerSpectrumAndQuasiCycles.lean`).

### 2. Omitted Timescale Factor $V / V_1$ When Relating $J$ to $\mathcal{J}$ (Section 4, Eq. (24))

- **Location**: `main_JComplex.tex`, Section 4, prose immediately following Eq. `\eqref{eq:LangVinf}` (Eq. (24), line 346).
- **Statement in preprint**: In the slow-time ($\tau = t / V$) linear Langevin equation `\eqref{eq:LangVinf}`, the text states that "$J$ is the $2 \times 2$ sub-matrix obtained by removing the third row and the third column from the Jacobian matrix $\mathcal{J}$ defined in Eq. `\eqref{eq:JfixedPoint}`" (Eq. (9)).
- **Note**: Because $\mathcal{J}$ in Eq. (9) is expressed in fast time $\tau_1 = t / V_1$ rather than $\tau = t / V$, its upper-left $2 \times 2$ block carries an overall factor of $V_1 / V$, whereas linearizing Eqs. `\eqref{eq:adiabaticEq}` (Eq. (21)) in $\tau$ yields the unscaled $2 \times 2$ Jacobian $J$ (with diagonal entries $-1 - \gamma \frac{\alpha_z}{\delta_z}$). Literally removing row 3 and column 3 of $\mathcal{J}$ equals $(V_1 / V) J$, which differs from $J$ whenever $V \ne V_1$ (as in the Fig. 4 simulation regime $V = 10000$, $V_1 = 200$).
- **Counterexample & Formal Reconciliation**:
  - `Papers.arxiv_2606_19181.hasDerivAt_adiabaticDriftVec_dir_steadyState` derives the reduced $2 \times 2$ matrix `reducedJacobian2` directly by differentiating the slow-time adiabatic drift (`adiabaticDriftX`, `adiabaticDriftY`), and `Papers.arxiv_2606_19181.reducedJacobian2_eq_rescaled_jacobianSteadyState` proves `reducedJacobian2 i j = (V / V₁) * jacobianSteadyState i.castSucc j.castSucc` for `V ≠ 0`, `V₁ ≠ 0`.
  - `Papers.arxiv_2606_19181.reducedJacobian2_ne_submatrix_of_ne` proves that `reducedJacobian2 ≠ (jacobianSteadyState ...).submatrix Fin.castSucc Fin.castSucc` for every valid parameter tuple with `V ≠ V₁` (`V ≠ 0`, `0 ≤ γ`, `0 ≤ α_z`, `0 < δ_z`).
  - At the Fig. 4 adiabatic-regime parameters $(r, \gamma, \alpha_z, \delta_z, V, V_1) = (50, 0.9, 0.4, 0.8, 10000, 200)$, `(reducedJacobian2 ... ) 0 0 = -29 / 20 ≠ -29 / 1000 = (jacobianSteadyState ... ) 0 0` (`Papers.arxiv_2606_19181.reducedJacobian2_fig4_counterexample`).

## Source & Attribution

- **Title**: *Noise seeded oscillators: on the role of demographic fluctuations in a multi-populations model*
- **Author(s)**: Francesca Di Patti, Duccio Fanelli, Perla Rosi
- **Copyright**: Copyright © 2026 Francesca Di Patti, Duccio Fanelli, Perla Rosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19181 (`arXiv:2606.19181v1`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems in `Papers/arxiv-2606.19181` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers the analytical derivations across Sections 2–4 and Appendices A–B of `arXiv:2606.19181v1`; numerical Euler–Maruyama trajectory and empirical power-spectrum plots in Figures 1–4 are outside the scope of theorem statements, while the paper's benchmark parameter set $(r, \gamma, \alpha_z, \delta_z, V, V_1) = (50, 0.9, 0.4, 0.8, 200, 100)$ is explicitly verified to satisfy all standing hypotheses jointly.

## Module Map

- **`Papers/arxiv_2606_19181.lean`** (`Papers.arxiv_2606_19181`): Root module exporting all four submodules.
- **`Papers/arxiv_2606_19181/ModelAndMeanField.lean`** (Section 2, Eqs. (1)–(8), (10); Appendix A, Eqs. (A1)–(A7)):
  - Sigmoidal activation function `sigmoid` and linear synaptic inputs `sigmoidArgX`, `sigmoidArgY`.
  - Microscopic transition rates `transitionRate`, step operators `stepOp{X,Y,Z}{Plus,Minus}`, exact equivalence `masterEquationRHS_eq_stepOpRHS` between the expanded master equation and step-operator form, and exact first-moment evolution identities (`meanDriftX_eq`, `meanDriftY_eq`, `meanDriftZ_eq`).
  - Kramers–Moyal drift vector `kramersMoyalDrift`, diagonal diffusion vector `kramersMoyalDiffusion`, noise-amplitude matrix `kramersMoyalNoiseScale`, agreement with the mean-field vector field (`kramersMoyalDrift_eq_meanField`), and outer-product factorization (`kramersMoyalNoiseScale_mul_transpose`).
  - Deterministic mean-field vector field `meanFieldDrift`, equilibrium `(1/2, 1/2, α_z / δ_z)` (`steadyState`), steepness tuning `steadyStateSteepness`, and positivity equivalence `steadyStateSteepness_pos_iff` (`0 < 1 - γ * (α_z / δ_z)`).
- **`Papers/arxiv_2606_19181/JacobianAndLinearNoise.lean`** (Section 2, Eq. (9); Section 3, Eqs. (11)–(12); Appendix B, Eq. (B1)):
  - Steady-state Jacobian matrix `jacobianSteadyState` and exact coordinate-slice derivative agreement (`hasDerivAt_meanFieldDrift_steadyState`).
  - Real and complex characteristic polynomial factorizations (`charpoly_jacobianSteadyState`, `charpoly_jacobianSteadyState_complex`), explicit eigenvalues `eigenvalue1`, `eigenvalue2`, `eigenvalue3`, asymptotic stability (`re_eigenvalue{1,2,3}_neg`), and non-vanishing imaginary part (`im_eigenvalue2_ne_zero`).
  - Linear noise approximation linearization of sigmoids (`hasDerivAt_sigmoid_comp_arg{X,Y}_half_steadyState`), LNA diffusion matrix `lnaDiffusionMatrix`, steady-state reduction `kramersMoyalNoiseScale_steadyState_eq`, and covariance factorization `lnaDiffusionMatrix_mul_transpose`.
- **`Papers/arxiv_2606_19181/PowerSpectrumAndQuasiCycles.lean`** (Section 3, Eqs. (13)–(17)):
  - Complex Fourier resolvent $\Phi(\omega_{\tau_1}) = -\mathcal{J} - i\omega_{\tau_1}\mathbb{I}_3$ (`fourierResolvent3`, `fourierResolvent3_eq_neg_jacobianSteadyState_sub`, `fourier_linearLangevin_iff`), determinant factorization `det_fourierResolvent3`, non-vanishing `det_fourierResolvent3_ne_zero`, and closed-form inverse `fourierResolvent3Inv`.
  - Exact squared-modulus determinant identity `det_mul_conjTranspose_fourierResolvent3` (repairing the exponent in $C$ in Eq. (16)) together with counterexample theorems `paper_denominatorP_ne_of_pos`, `denomCoeffCExact_benchmark_eq`, `denomCoeffCPaper_benchmark_eq`, and `paper_denominatorP_benchmark_counterexample`.
  - Hermitian power spectral density matrix `powerSpectrum3` linked to `lnaDiffusionMatrix` via `diagonalNoiseCov3_eq_lnaDiffusionMatrix_mul_transpose`, common-denominator representations `powerSpectrum3_00_eq_div_det_mul_conj` and `powerSpectrum3_11_eq_div_det_mul_conj`, closed-form Lorentzian spectrum `powerSpectrum3_22_eq` for species $Z$, and strict antitonicity `strictAntiOn_powerSpectrum3_22_re` on $[0, \infty)$ showing the absence of a nonzero peak for $Z$.
  - Approximate spectral peak frequency `peakFreq3` ($\omega_{\tau_1}^* = \frac{r}{4}\frac{V_1}{V}(1 - \gamma^2\frac{\alpha_z^2}{\delta_z^2})$), minimization of the resonant term (`resonantTerm_minimized_at_peakFreq3`), strict decrease in $\gamma$ (`strictAntiOn_peakFreq3_gamma`), and limit `tendsto_peakFreq3_suppression` as $\gamma \to \delta_z / \alpha_z$.
- **`Papers/arxiv_2606_19181/AdiabaticElimination.lean`** (Section 4, Eqs. (18)–(26)):
  - Dual-timescale rescaling (`slowTimeDrift{X,Y}_eq_rescaled`) and adiabatic elimination of fast species $Z$ via the Ornstein–Uhlenbeck stationary Gaussian distribution (`fastSpeciesStationaryMeasure_eq`, `fastSpeciesKernel_invariant`, `fastSpeciesStationaryMeasure_eq_map_stdNormal`).
  - Effective two-species adiabatic drift and variance addition (`adiabaticNoiseVariance_eq_sum`), directional linearization `hasDerivAt_adiabaticDriftVec_dir_steadyState` of the $2 \times 2$ Jacobian `reducedJacobian2`, its timescale reconciliation `reducedJacobian2_eq_rescaled_jacobianSteadyState` and submatrix counterexamples (`reducedJacobian2_ne_submatrix_of_ne`, `reducedJacobian2_fig4_counterexample`), noise amplification variance `noiseAmplificationVar`, and strict noise enhancement `noiseAmplificationVar_gt_baseline`.
  - Reduced $2 \times 2$ power spectrum `powerSpectrum2` (`powerSpectrum2_00_eq`, `powerSpectrum2_11_eq`), denominator identity `mul_star_det_fourierResolvent2`, resonant peak frequency `peakFreq2` (`peakFreq2_sq_eq`, `resonantTerm2_minimized_at_peakFreq2`), and joint parameter witness `benchmarkParameters_joint_witness`.

## Source Notes

One exponent discrepancy in the constant term $C$ of the power-spectrum denominator Eq. (16) and the omitted $V / V_1$ time-rescaling factor when comparing $J$ and $\mathcal{J}$ after Eq. (24) in `arXiv:2606.19181v1` are documented with compiling counterexamples and exact formal repairs in `## Formalization Notes`.
