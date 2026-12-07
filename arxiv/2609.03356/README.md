# Finite-SNR Closed Form for the Square Marčenko–Pastur MIMO Capacity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Finite-SNR Closed Form for the Full-CSI Capacity of the Square
Marčenko–Pastur MIMO Channel* (`arXiv:2609.03356v1`) by Mohamed Akrout and Robert W. Heath.

## Source & Attribution

- **Title**: *Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity*
- **Author(s)**: Mohamed Akrout, Robert W. Heath
- **Copyright**: Copyright © 2026 Mohamed Akrout, Robert W. Heath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03356 (`arXiv:2609.03356v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, propositions, and asymptotic
expansions of `arXiv:2609.03356v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms or megatheorems:

1. **Full-CSIT MIMO Waterfilling and Marčenko–Pastur Setup (Section II and Subsections III-A, III-B, III-D)**:
   - Linear MIMO signal model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{v}$, average received
     SNR, and energy-normalized input covariance $\mathbf{\Phi}$ with
     $\mathrm{tr}(\mathbf{\Phi}) = N_{\mathrm{t}}$.
   - Shannon transform $\mathcal{V}_\mu(\mathsf{SNR}) = \int \log(1 + \mathsf{SNR}\,x)\,d\mu(x)$
     bridged to `ProbabilityTheory.marchenkoPasturShannonTransform`, Weinstein–Aronszajn
     determinant identity
     $\det(\mathbf{I}_{N_{\mathrm{r}}} + c\,\mathbf{H}\mathbf{\Phi}\mathbf{H}^*) =
     \det(\mathbf{I}_{N_{\mathrm{t}}} + c\,\mathbf{\Phi}\mathbf{H}^*\mathbf{H})$, and complete
     complex matrix log-determinant reduction `matrixLogDetRate_waterfill`.
   - Waterfilling power allocation $[\mathbf{P}]_{j,j} = (\nu - \frac{1}{\mathsf{SNR}\,\lambda_j})^+$
     recalled from `InformationTheory.waterfillPower`, pointwise and finite-sum positive-part
     logarithmic rate reductions, global KKT concavity optimality over arbitrary non-negative power
     allocations, and empirical spectral CDF and measure (`empiricalSpectralCDF`,
     `empiricalSpectralMeasure`).
   - Marčenko–Pastur support edges $a(\beta) = (1 - \sqrt{\beta})^2$ and
     $b(\beta) = (1 + \sqrt{\beta})^2$ and density $f_\beta(\lambda)$ bridged directly to
     `ProbabilityTheory.marchenkoPasturDensity` and `TauCeti.Probability.marchenkoPastur`,
     soft-edge gap characterization $a(\beta) > 0 \leftrightarrow \beta \ne 1$, waterfilling cutoff
     and capacity/power-constraint integrals, and square-ratio ($\beta = 1$) hard-edge divergence
     $f_1(\lambda) = \frac{1}{2\pi}\sqrt{(4 - \lambda)/\lambda} \to +\infty$ as $\lambda \to 0^+$.

2. **Solvability of the Non-Square Regime (Subsection III-C)**:
   - Finite-SNR transmitter–receiver reciprocity
     $\mathsf{C}(\beta, \mathsf{SNR}) = \beta\,\mathsf{C}(1/\beta, \mathsf{SNR})$ for both
     truncated-support and positive-part capacity functionals and the total-power constraint.
   - Exact total mass, inverse first moment $(1 - \beta)^{-1}$, and logarithmic moment
     $\frac{1 - \beta}{\beta}\log\frac{1}{1 - \beta} - 1$ of $f_\beta$ on $[a(\beta), b(\beta)]$
     for $0 < \beta < 1$.
   - Full-support high-SNR closed-form capacity `nonSquareHighSNRCapacity` proved for both
     $0 < \beta < 1$ and $\beta > 1$ (deduced by reciprocity), together with existence of a finite
     full-support SNR threshold for every $\beta \ne 1$.

3. **Trigonometric Parametrization and Parametric Operating SNR (Section IV preamble and Subsection IV-A, Proposition 1)**:
   - Quarter-circle trigonometric substitution $\lambda(\theta) = 4\sin^2\theta$ with inverse
     $\theta_0(\lambda) = \arcsin(\sqrt{\lambda}/2)$, bijections $(0, \pi/2] \leftrightarrow (0, 4]$
     and $(0, \pi/2) \leftrightarrow (0, 4)$, and raised-cosine pushforward
     $f_1(\lambda(\theta)) \cdot 8\sin\theta\cos\theta = \frac{4}{\pi}\cos^2\theta$.
   - Closed-form evaluations of $J_0(\theta_0) = \int_{\theta_0}^{\pi/2} \cos^2\theta\,d\theta$ and
     $K_0(\theta_0) = \int_{\theta_0}^{\pi/2} \cot^2\theta\,d\theta$, change-of-variables reduction
     of the truncated Marčenko–Pastur waterfilling power constraint, Proposition 1:
     $$\mathsf{SNR}(\theta_0) = \frac{1}{\pi}\left[\left(\frac{\pi}{2} - \theta_0\right)
       \left(1 + \frac{1}{2\sin^2\theta_0}\right) - \frac{3}{2}\cot\theta_0\right],$$
     strict decrease on $(0, \pi/2)$, endpoint limits $\mathsf{SNR}(\theta_0) \to 0$ as
     $\theta_0 \to (\pi/2)^-$ and $4\theta_0^2\,\mathsf{SNR}(\theta_0) \to 1$
     ($\mathsf{SNR}(\theta_0) \to +\infty$) as $\theta_0 \to 0^+$, bijection from $(0, \pi/2)$
     onto $(0, \infty)$, and existence and uniqueness of the positive water level $\nu > 0$ solving
     the unit-power constraint at any $\mathsf{SNR} > 0$.

4. **Closed-Form Parametric Capacity (Subsection IV-B, Proposition 2)**:
   - Clausen function $\mathrm{Cl}_2(x) = \mathrm{Im}\,\mathrm{Li}_2(e^{ix}) =
     \sum_{n \ge 1} \frac{\sin(nx)}{n^2}$, derivative $\mathrm{Cl}_2'(x) = -\log(2\sin(x/2))$ on
     $(0, 2\pi)$, Lobachevsky integral
     $\int_0^\phi \log(\sin t)\,dt = -\phi\log 2 - \frac{1}{2}\mathrm{Cl}_2(2\phi)$ on $[0, \pi]$,
     and closed-form antiderivative $G(\theta)$ of $\log(\sin\theta)\cos^2\theta$.
   - Proposition 2 proving that both the truncated and positive-part square Marčenko–Pastur
     waterfilling capacity integrals equal:
     $$\mathsf{C}(\theta_0) = -(2\log 2 + 1) + \frac{4\theta_0}{\pi}\log 2 +
       \frac{2}{\pi}\mathrm{Cl}_2(2\theta_0) + \frac{2\theta_0}{\pi} +
       \frac{\sin(2\theta_0)}{\pi} - \left(2 - \frac{4\theta_0}{\pi}\right)\log(\sin\theta_0),$$
     together with the combined Propositions 1 and 2 uniqueness and evaluation theorem for every
     $\mathsf{SNR} > 0$.

5. **Asymptotics, No-CSIT Comparison, and Cutoff-Eigenvalue Parametrization (Subsection IV-B and Section V)**:
   - Differential waterfilling relation
     $\mathsf{C}'(\theta_0) = 4\sin^2\theta_0\,\mathsf{SNR}'(\theta_0)$, two-sided spectral-edge
     bounds $4\sin^2\theta_0\,\mathsf{SNR}(\theta_0) \le \mathsf{C}(\theta_0) \le
     4\,\mathsf{SNR}(\theta_0)$, fifth-order low-SNR expansions with exact $O(\delta^7)$
     remainders:
     $$\mathsf{SNR}(\pi/2 - \delta) = \frac{2\delta^5}{15\pi} + O(\delta^7), \qquad
       \mathsf{C}(\pi/2 - \delta) = \frac{8\delta^5}{15\pi} + O(\delta^7),$$
     and low-SNR slope $\lim_{\theta_0 \to (\pi/2)^-} \mathsf{C}(\theta_0)/\mathsf{SNR}(\theta_0) = 4 = b(1)$.
   - High-SNR asymptote
     $\lim_{\theta_0 \to 0^+} (\mathsf{C}(\theta_0) - (\log\mathsf{SNR}(\theta_0) - 1)) = 0$,
     closed-form no-CSIT isotropic capacity at $\beta = 1$ with the same high-SNR asymptote,
     non-negativity of the waterfilling gain
     $\mathcal{V}_{f_1}(\mathsf{SNR}(\theta_0)) \le \mathsf{C}(\theta_0)$, and vanishing of the
     waterfilling gain as $\theta_0 \to 0^+$.
   - Explicit cutoff-eigenvalue formulas `snrOfCutoff_eq_explicit` and
     `capacityOfCutoff_eq_explicit` in $\lambda_{\mathrm{cut}} \in (0, 4]$ and concrete
     operating-point benchmarks at $\theta_0 = \pi/4$ ($\lambda_{\mathrm{cut}} = 2$).
   - Note on Section V: the empirical Monte Carlo simulation plot at $N_{\mathrm{t}} = N_{\mathrm{r}} = 64$
     in Fig. 1 (`capacity_vs_snr.eps`) is numerical validation; its analytical statements (the
     high-SNR asymptote $\log\mathsf{SNR} - 1$ and the non-negative, asymptotically vanishing
     waterfilling gain over isotropic input without CSIT) are formally proved in `Asymptotics.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:2609.03356v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II & Subsections III-A, III-B, III-D | `Papers.arxiv_2609_03356.WaterfillingModel` | `receivedSignal`, `avgReceivedSNR`, `normalizedInputCovariance`, `shannonTransform`, `shannonTransform_marchenkoPasturMeasure`, `matrixLogDetRate`, `det_one_add_smul_channel_gram_comm`, `matrixLogDetRate_unitary_diagonal`, `matrixLogDetRate_waterfill`, `waterfillPower`, `sum_log_one_add_le_waterfillPower`, `empiricalSpectralCDF`, `empiricalSpectralMeasure`, `mpLowerEdge`, `mpUpperEdge`, `mpDensity`, `marchenkoPastur_eq_withDensity_mpDensity`, `waterfillCutoff`, `mpWaterfillCapacityPosPart`, `mpWaterfillCapacityIntegral`, `mpWaterfillCapacityPosPart_eq_integral`, `mpPowerConstraintIntegral`, `mpLowerEdge_pos_iff`, `mpSquareDensity`, `tendsto_mpSquareDensity_zero_atTop`, `max_mpLowerEdge_one_waterfillCutoff` |
| Subsection III-C: Non-square reciprocity & high-SNR closed form | `Papers.arxiv_2609_03356.NonSquareRegime` | `mpPowerConstraintIntegral_reciprocity`, `mpWaterfillCapacityIntegral_reciprocity`, `mpWaterfillCapacityPosPart_reciprocity`, `integral_mpDensity_Icc_of_lt_one`, `integral_inv_mul_mpDensity_Icc_of_lt_one`, `integral_log_mul_mpDensity_Icc_of_lt_one`, `nonSquareHighSNRCapacity`, `nonSquareHighSNRCapacity_reciprocity`, `mpPowerConstraintIntegral_fullSupport_of_lt_one`, `mpWaterfillCapacityIntegral_fullSupport_of_lt_one`, `mpWaterfillCapacityIntegral_fullSupport_of_one_lt`, `exists_snr_fullSupport_of_ne_one` |
| Section IV & Subsection IV-A: Trigonometric substitution & Proposition 1 | `Papers.arxiv_2609_03356.ParametricSNR` | `lambdaOfAngle`, `angleOfCutoff`, `bijOn_lambdaOfAngle_Ioc`, `bijOn_lambdaOfAngle_Ioo`, `mpSquareDensity_lambdaOfAngle_mul_deriv`, `kappaOfAngle`, `integralJ0`, `integralK0`, `integral_cos_sq_eq_integralJ0`, `integral_cot_sq_eq_integralK0`, `parametricSNR`, `mpPowerConstraintIntegral_one_eq_one_iff`, `hasDerivAt_parametricSNR`, `strictAntiOn_parametricSNR`, `tendsto_parametricSNR_pi_div_two`, `tendsto_four_mul_sq_mul_parametricSNR_zero`, `tendsto_parametricSNR_zero_atTop`, `bijOn_parametricSNR`, `existsUnique_angle_of_snr`, `existsUnique_waterLevel_of_snr` |
| Subsection IV-B: Clausen function, Lobachevsky integral, & Proposition 2 | `Papers.arxiv_2609_03356.ParametricCapacity` | `clausen2`, `hasSum_clausen2`, `clausen2_eq_multipleClausen`, `hasDerivAt_clausen2`, `integral_log_sin_zero_to`, `integralI3`, `antiderivG`, `hasDerivAt_antiderivG`, `integralI3_eq_sub_antiderivG`, `parametricCapacity`, `mpWaterfillCapacityIntegral_one_eq_parametricCapacity`, `mpWaterfillCapacityPosPart_one_eq_parametricCapacity`, `existsUnique_angle_waterLevel_capacity_of_snr` |
| Subsection IV-B asymptotics/cutoff parametrization & Section V | `Papers.arxiv_2609_03356.Asymptotics` | `hasDerivAt_parametricCapacity`, `deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR`, `lambdaOfAngle_mul_parametricSNR_le_parametricCapacity`, `parametricCapacity_le_four_mul_parametricSNR`, `tendsto_parametricCapacity_div_parametricSNR_pi_div_two`, `tendsto_parametricSNR_pi_div_two_sub_div_pow_five`, `isBigO_parametricSNR_pi_div_two_sub_pow_seven`, `tendsto_parametricCapacity_pi_div_two_sub_div_pow_five`, `isBigO_parametricCapacity_pi_div_two_sub_pow_seven`, `tendsto_parametricCapacity_sub_log_parametricSNR_zero`, `shannonTransform_marchenkoPasturMeasure_one_eq`, `shannonTransform_marchenkoPasturMeasure_one_le_parametricCapacity`, `tendsto_waterfillGain_zero`, `snrOfCutoff`, `capacityOfCutoff`, `snrOfCutoff_eq_explicit`, `capacityOfCutoff_eq_explicit`, `bijOn_snrOfCutoff`, `parametricSNR_pi_div_four`, `parametricCapacity_pi_div_four` |
