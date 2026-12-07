# Analytical Channel Modeling and Stability-Aware Optimization of Optical Inter-Satellite Links (`arXiv:2609.17431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Hossein Safi, Ziheng Wang, Stijn Mast, Harald Haas, and Iman Tavakkolnia,
*Analytical Channel Modeling and Stability Aware Optimization of Optical Inter Satellite Links*
(`arXiv:2609.17431v1`, compiled source `OISL_Model_revised.tex`).
All counterexamples and amended statements below compile in `namespace Papers.arxiv_2609_17431`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. First-Order KKT Condition for Beam Divergence (`Section V-C.1`, `Eq. (35)` / `eq:kkt_thetadiv`, `OISL_Model_revised.tex:719–723`)

- **Source statement**: In the transmitter-limited regime ($\phi_{\text{tx}} < \phi_{\text{rx}}$) with $P_{\text{tx}} = P_{\text{tx,max}}$ active and $M(\theta_{\text{div}}, P_{\text{tx,max}}) = C_{\text{margin}} P_{\text{tx,max}} / \theta_{\text{div}}^2$, Eq. (35) states that an interior stationary point $\theta_{\text{div}}^\star$ of Problem `(P1)` satisfies
  $$\theta_{\text{div}}^{\star\,2} = 4\sigma_{\text{tx}}^2 \ln M(\theta_{\text{div}}^\star, P_{\text{tx,max}}),$$
  equivalently $\phi_{\text{tx}}^\star = \ln M$.
- **Note**: Differentiating the exact asymmetric outage formula Eq. (24) directly with respect to $\theta_{\text{div}}$ via $\phi_{\text{tx}} = \theta_{\text{div}}^2/(4\sigma_{\text{tx}}^2)$ (`hasDerivAt_designOutageProb_thetaDiv`) keeps the $\phi_{\text{tx}}$ prefactor and quotient denominator coupling intact, yielding the exact equivalence (`kkt_thetaDiv_iff` in [`BeamwidthOptimization.lean`](Papers/arxiv_2609_17431/BeamwidthOptimization.lean)):
  $$\ln M = \left(1 + \frac{1}{\phi_{\text{rx}} - \phi_{\text{tx}}}\right)\left(1 - M^{-(\phi_{\text{rx}} - \phi_{\text{tx}})}\right).$$
  Consequently, at every interior stationary point with $\phi_{\text{tx}} < \phi_{\text{rx}}$ and $M > 1$:
  - $1 < \ln M < 1 + (\phi_{\text{rx}} - \phi_{\text{tx}})^{-1}$ (`one_lt_kkt_logMargin`, `kkt_logMargin_lt`);
  - $\ln M \to 1$ as $\phi_{\text{rx}} \to \infty$ with $\phi_{\text{tx}}$ bounded (`tendsto_kkt_logMargin_of_rx_atTop`), rather than $\ln M = \phi_{\text{tx}}$;
  - Eq. (35) is ruled out whenever $1 + (\phi_{\text{rx}} - \phi_{\text{tx}})^{-1} \le \phi_{\text{tx}}$ (`kkt_eq35_impossible`).
- **Counterexample and formalization**: `exists_kkt_eq35_counterexample` constructs explicit positive parameters ($C_{\text{margin}} = 16 e^{e-1}$, $\sigma_{\text{tx}} = \sigma_{\text{rx}} = 1$, $\theta_{\text{div}} = 4$, $\theta_{\text{fov}} = 2\sqrt{4 + (e-1)^{-1}}$, $P_{\text{tx}} = 1$) satisfying $\phi_{\text{tx}} = 4 < 4 + (e-1)^{-1} = \phi_{\text{rx}}$, $M = e^{e-1} > 1$, and exact first-order stationarity (`HasDerivAt ... 0 4`), while $\theta_{\text{div}}^2 = 16 \ne 4(e - 1) = 4\sigma_{\text{tx}}^2 \ln M$. The exact KKT characterization is `kkt_thetaDiv_iff`.

---

### 2. Coordinatewise Log-Convexity in `θ_div` (`Section V-C.1`, `OISL_Model_revised.tex:726`)

- **Source statement**: Following Problem `(P1)`, line 726 asserts that in the high-margin regime ($M \gg 1$), the objective $P_{\text{out}}(\theta_{\text{div}}, \theta_{\text{fov}}, P_{\text{tx}})$ is log-convex in each design variable separately.
- **Note**: In the beam-divergence coordinate $\theta_{\text{div}}$, the leading high-margin asymptotic factor $(C_{\text{margin}} P_{\text{tx}} / \theta_{\text{div}}^2)^{-\theta_{\text{div}}^2/(4\sigma_{\text{tx}}^2)}$ has logarithmic second derivative
  $$\frac{d^2}{d\theta_{\text{div}}^2}\ln\left(\left(\frac{C}{\theta_{\text{div}}^2}\right)^{-\theta_{\text{div}}^2/(4\sigma_{\text{tx}}^2)}\right) = \frac{1}{2\sigma_{\text{tx}}^2}\left(3 - \ln M\right)$$
  (`secondDeriv_leadingLogOutage_thetaDiv`), which is strictly negative on the entire high-margin region $M > e^3$ (`strictConcaveOn_leadingLogOutage_thetaDiv`). The exact objective `designOutageProb` likewise fails log-convexity in $\theta_{\text{div}}$ at high margin.
- **Counterexample and formalization**: `exists_logOutage_thetaDiv_nonconvex` (`BeamwidthOptimization.lean`) gives an explicit counterexample at $(C_{\text{margin}} = 16 e^4,\, \sigma_{\text{tx}} = \sigma_{\text{rx}} = 1,\, \theta_{\text{fov}} = 20,\, P_{\text{tx}} = 1)$ on $\theta_{\text{div}} \in [2, 4]$, where $M \ge e^4 > e^3$ and $\phi_{\text{tx}} \le 4 < 100 = \phi_{\text{rx}}$ throughout, proving
  $$\frac{1}{2}\ln P_{\text{out}}(2) + \frac{1}{2}\ln P_{\text{out}}(4) < \ln P_{\text{out}}(3)$$
  and `¬ ConvexOn ℝ (Icc 2 4) (fun θ ↦ Real.log (designOutageProb ...))`. Under reparameterization by the transmitter stability variable $\phi_{\text{tx}} = \theta_{\text{div}}^2/(4\sigma_{\text{tx}}^2)$ (with $M = K/\phi_{\text{tx}}$), the logarithm of the asymptotic leading term `asymLogOutageOfPhi` is strictly convex on $(0, \phi_{\text{rx}})$ (`strictConvexOn_asymLogOutageOfPhi`).

---

### 3. High-SNR Ergodic Capacity Reference Normalization (`Section V-B`, `OISL_Model_revised.tex:676–681`)

- **Source statement**: Lines 676–681 approximate Eq. (30) at high SNR ($\gamma \gg 1$) as
  $$C \approx \log_2(\gamma G_{\text{ch}}^\xi) = \log_2(\gamma) + \xi \log_2(G_{\text{ch}}),$$
  describing $\log_2(\gamma)$ as the static-channel capacity and identifying the expectation of the second term with the pointing-jitter capacity penalty Eq. (33), $\Delta C_{\text{jitter}} \approx -(\xi/\ln 2)(1/\phi_{\text{tx}} + 1/\phi_{\text{rx}})$.
- **Note**: In Eq. (31) (line 672) and throughout the paper, $G_{\text{ch}} = G_{\text{peak}} Z$ with $G_{\text{peak}} \ne 1$ in general (e.g., $G_{\text{peak}} \approx -53.65\text{ dB}$ in Table I). Hence $\mathbb{E}[\log_2(G_{\text{ch}})] = \log_2(G_{\text{peak}}) + \mathbb{E}[\log_2(Z)]$, and
  $$\lim_{\gamma \to \infty}\bigl(\bar{C}(\gamma) - \log_2(\gamma)\bigr) = \xi \log_2(G_{\text{peak}}) + \Delta C_{\text{jitter}}$$
  (`tendsto_exactErgodicCapacity_sub_logb_gamma` in [`ErgodicCapacity.lean`](Papers/arxiv_2609_17431/ErgodicCapacity.lean)), which agrees with $\Delta C_{\text{jitter}}$ only under $G_{\text{peak}} = 1$ (or when subtracting the peak static-channel capacity $\log_2(1 + \gamma G_{\text{peak}}^\xi)$).
- **Counterexample and formalization**: `exists_ergodicCapacity_limit_ne_capacityPenalty` exhibits the instance $(G_{\text{peak}} = 1/2,\, \phi_{\text{tx}} = 1,\, \phi_{\text{rx}} = 1,\, \xi = 1)$ satisfying all positivity hypotheses where $\lim_{\gamma\to\infty}(\bar{C}(\gamma) - \log_2 \gamma) = -1 + \Delta C_{\text{jitter}} \ne \Delta C_{\text{jitter}}$. The exact peak-normalized limit relative to $\log_2(1 + \gamma G_{\text{peak}}^\xi)$ is proved in `tendsto_exactErgodicCapacity_sub_peak`.

---

### 4. Bidirectional Margin Penalty Threshold at `φ_min = 3` (`Section V-D`, `OISL_Model_revised.tex:801`)

- **Source statement**: Following Eq. (42), $\Delta M_{\text{worst}} = (10\log_{10} 2)/\phi_{\text{min}}\text{ dB} \approx 3.01/\phi_{\text{min}}\text{ dB}$, line 801 states: *"For example, it is below $1$~dB for $\phi_{\text{min}}\ge 3$ and below $0.3$~dB for the reference design of Table~I."*
- **Note**: Because $2^{10} = 1024 > 10^3$, we have $10\log_{10} 2 > 3$, so at $\phi_{\text{min}} = 3$ the exact penalty is $(10\log_{10} 2)/3 \approx 1.00343\text{ dB} > 1\text{ dB}$.
- **Counterexample and formalization**: `fhMarginPenalty_three_gt_one` (`BidirectionalAndValidation.lean`) proves `1 < fhMarginPenalty 3`. The exact sub-$1\text{ dB}$ threshold is $\phi_{\text{min}} > 10\log_{10} 2 \approx 3.0103$, verified for $\phi_{\text{min}} = 4$ (`fhMarginPenalty_four_lt_one`) and for the Table I reference stability `φ_min = 13.3` (`fhMarginPenalty_ref_lt`, strictly `< 0.3` dB).

---

### Additional Formalization Notes (Verified Consistent)

- **Symmetric margin outage (`Eq. (29)`, line 649)**: Eq. (29) writes $P_{\text{out}}(M) = M^{-\phi}(1 + \phi \ln M)$ under $M \to \infty$; in [`OutageAndAsymptotics.lean`](Papers/arxiv_2609_17431/OutageAndAsymptotics.lean), `outageMarginProb_eq_sym` proves this identity **exact** for every $M \ge 1$ (since $\ln(G_{\text{th}}/G_{\text{peak}}) = -\ln M$).
- **Gaussian-validity high-stability bounds (`Section VI-B.1`, lines 995–1002)**: Line 1002 rounds $\ln(10^3)/(2\beta_{\text{tx}}^2) \approx 7.05$ and $\ln(10^3)/(2\beta_{\text{rx}}^2) \approx 38.38$ to $\phi_{\text{tx}} \ge 7$ and $\phi_{\text{rx}} \ge 38$, where the exact tail values are $e^{-6.86} < 1.06 \times 10^{-3}$ and $e^{-6.84} < 1.08 \times 10^{-3}$ (reported consistently on line 996 as $1.05 \times 10^{-3}$ and $1.07 \times 10^{-3}$); Table I (`φ_tx = 13.3225`, `φ_rx = 39.0625`) strictly satisfies $< 10^{-3}$ on both terminals (`table1_reference_validity`).

## Source & Attribution

- **Title**: *Analytical Channel Modeling and Stability Aware Optimization of Optical Inter Satellite Links*
- **Author(s)**: Hossein Safi, Ziheng Wang, Stijn Mast, Harald Haas, Iman Tavakkolnia
- **Copyright**: Copyright © 2026 Hossein Safi, Ziheng Wang, Stijn Mast, Harald Haas, Iman Tavakkolnia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17431 (`arXiv:2609.17431v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Status

Every mathematical definition, derivation, theorem, asymptotic limit, and realization in this directory lives strictly inside `namespace Papers.arxiv_2609_17431` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external axiomatized pillars.

- **Formalized analytical content**:
  - Physical channel geometry, Klein–Degnan truncated-Gaussian far-field intensity pattern (`< 1` on-axis taper efficiency), 2D Airy focal-plane coupling (`< 1` on-axis detector spillover), Rayleigh radial pointing-jitter derivation from independent zero-mean Gaussian angular jitter components, Gaussian-validity exceedance probabilities, and anisotropic (Hoyt) / biased (Rician) extensions (Section II).
  - Gaussian main-lobe loss law `Beta(φ, 1)` derived from the Rayleigh jitter law, Mellin-transform factorization, multiplicative convolution integrals, symmetric Erlang-2 (`Gamma(2, φ)`) log-loss derivation, continuity at `φ_tx = φ_rx`, and the end-to-end composite channel gain density `channelGainPDF` and `HasLaw` pushforward theorems (Section III).
  - Closed-form asymmetric and symmetric outage probabilities in gain-threshold and link-margin forms, strict anti-monotonicity in `M ≥ 1`, high-margin asymptotic equivalence with relative error `O(M ^ (-(φ_max - φ_min)))`, weakest-link decay exponent `d = min(φ_tx, φ_rx)`, and asymptotic power offset monotonicity and saturation limit `1` (Sections IV and V-A).
  - Exact finite-SNR ergodic capacity integral `exactErgodicCapacity`, integrability and expectation equivalence, expected logarithmic loss `E[ln L̃_i] = -1 / φ_i`, and dominated-convergence high-SNR spectral-efficiency penalty limits (Section V-B).
  - Constrained beamwidth optimization problem `(P1)`, feasibility equivalence, strict monotonicity in `P_tx` and `θ_fov` (implying active upper bounds at minimizers), exact first-order KKT stationarity condition in `θ_div`, high-margin log-convexity repair in `φ_tx`, and counterexamples to the source Eq. (35) and line 726 claims (Section V-C).
  - Bi-directional outage inclusion–exclusion, general and nonnegatively correlated Fréchet–Hoeffding envelopes with full-interval sharpness via explicit finite joint laws, factor-of-two ratio and margin-penalty bounds, invariance of the global weakest-link decay exponent, high-SNR equivalent SNR and symmetric data rate limits, asymmetric terminal stability balancing and `σ^2` power-scaling rules, Gaussian-validity threshold equivalences, Table I stability checks, and an explicit joint end-to-end probability-space realization (`exists_endToEnd_OISL_realization`) (Sections V-D, V-E, V-F, and VI).
- **Non-theorem empirical and numerical material**:
  - Monte Carlo simulation curves and histograms (`Figs/pdf1.eps`–`pdf4.eps`, `Outage_slope.eps`, `Outage_slope_gain.eps`, `beamwidth_optimization.eps`), exact diffraction numerical plots (`FFIP_Exact_vs_approximation_Zoomed.eps`, `RXgain_Exact_vs_approximation.eps`, `Fig2b_GaussApproxError.eps`), contour plot `capacity_penalty.eps`, exact-model lookup-table Monte Carlo margin offsets (`Table II`), APD/TIA hardware circuit noise budget derivations (`Table I` before `G_th`, `G_peak`, `φ_tx`, `φ_rx`), and the iterative heuristic loop in `Algorithm 1` are numerical/engineering artifacts rather than mathematical theorems; the mathematical models, analytical equations, Table I validity bounds, and `(P1)` optimization properties underlying them are formalized rigorously.
- **Confirmed source discrepancies**: Four mathematical discrepancies in `arXiv:2609.17431v1` (`OISL_Model_revised.tex`) are documented with compiling Lean 4 counterexamples and amended theorems in `## Formalization Notes` (Eq. (35) KKT equation, line 726 coordinatewise log-convexity in `θ_div`, line 679 unnormalized `G_peak = 1` high-SNR comparison, and line 801 `φ_min ≥ 3` `< 1 dB` margin-penalty claim).

## Module Map

| File | Paper Sections / Equations | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_17431.lean`](Papers/arxiv_2609_17431/) | Full paper export | Public re-export of all 7 formalization modules |
| [`ChannelModel.lean`](Papers/arxiv_2609_17431/ChannelModel.lean) | Sec. II (Eqs. (1)–(8), Sec. II-F) | `kleinDegnanFFIP`, `airyPattern`, `rxCouplingEfficiency`, `rxCouplingEfficiency_rotate`, `rxCouplingEfficiency_radial`, `peakChannelGain`, `hasLaw_radial_rayleighMeasure`, `validityExceedanceProb`, `anisotropyRatio`, `hasLaw_anisotropicRadial_hoyt`, `hasLaw_anisotropicRadial_eq_rayleigh_of_anisotropyRatio_one`, `ricianKFactor`, `hasLaw_noncentralRadialSq`, `hasLaw_ricianRadial`, `ricianPDFReal_eq_besselI`, `ricianMeasure_zero_eq_rayleighMeasure` |
| [`LossDistributions.lean`](Papers/arxiv_2609_17431/LossDistributions.lean) | Sec. III (Eqs. (9)–(15)) | `gaussPointingLoss`, `biasDegradedPeakGain_gaussPointingLoss`, `txStabilityParam`, `rxStabilityParam`, `hasLaw_gaussPointingLoss`, `productLossPDF`, `channelGainPDF`, `hasMellin_asymProductLossPDF`, `hasLaw_symLogLossSum_gammaMeasure` |
| [`GainDistribution.lean`](Papers/arxiv_2609_17431/GainDistribution.lean) | Sec. III-C (Eqs. (15)–(18)) | `integral_productLossPDF`, `prod_betaMeasure_map_mul_eq_withDensity`, `integral_channelGainPDF`, `hasLaw_instChannelGain`, `hasLaw_endToEndChannelGain` |
| [`OutageAndAsymptotics.lean`](Papers/arxiv_2609_17431/OutageAndAsymptotics.lean) | Secs. IV & V-A (Eqs. (19)–(29)) | `outageProb`, `outageMarginProb`, `prob_endToEndOutage_eq`, `powerOffset`, `isEquivalent_outageMarginProb_asym`, `relError_outageMarginProb_isBigO`, `tendsto_outageDecayExponent` |
| [`ErgodicCapacity.lean`](Papers/arxiv_2609_17431/ErgodicCapacity.lean) | Sec. V-B (Eqs. (30)–(33)) | `instSpectralEfficiency`, `exactErgodicCapacity`, `capacityPenalty`, `endToEndErgodicCapacity_eq`, `tendsto_exactErgodicCapacity_sub_peak`, `tendsto_exactErgodicCapacity_sub_logb_gamma`, `exists_ergodicCapacity_limit_ne_capacityPenalty`, `tendsto_capacityPenalty_zero` |
| [`BeamwidthOptimization.lean`](Papers/arxiv_2609_17431/BeamwidthOptimization.lean) | Sec. V-C (Eqs. (34)–(35)) | `OptFeasible`, `opt_Ptx_eq_max_of_isMin`, `opt_fov_eq_max_of_isMin`, `hasDerivAt_designOutageProb_thetaDiv`, `kkt_thetaDiv_iff`, `kkt_eq35_impossible`, `exists_kkt_eq35_counterexample`, `strictConvexOn_asymLogOutageOfPhi`, `strictConcaveOn_leadingLogOutage_thetaDiv`, `exists_logOutage_thetaDiv_nonconvex` |
| [`BidirectionalAndValidation.lean`](Papers/arxiv_2609_17431/BidirectionalAndValidation.lean) | Secs. V-D/E/F & VI (Eqs. (36)–(54), including Eqs. (42), (47)–(50), (53), Table I) | `frechet_hoeffding_full`, `frechet_hoeffding_nonneg_corr_sharp`, `bidirIndepOutage_div_max_le_two`, `fhMarginPenalty_char`, `fhMarginPenalty_three_gt_one`, `tendsto_bidirOutage_decayExponent`, `symmetricDataRate`, `balanced_tx_stability_iff`, `aligned_power_scaling_rule`, `validityExceedanceProb_le_iff`, `table1_reference_validity`, `exists_endToEnd_OISL_realization` |

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2609_17431
```
