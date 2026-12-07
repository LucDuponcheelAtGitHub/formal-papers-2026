# Stacked Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, block-diagonal matrix approximation (BDMA)
channel statistics, closed-form outage probability, and wave-domain phase-shift gradient analysis
from `arXiv:2605.22053v1`.

## Formalization Notes

This document records statement discrepancies and typographical notes identified during the Lean 4
formalization of Anastasios Papazafeiropoulos, *"Stacked Intelligent Metasurface-Assisted Fluid
Antenna Systems: Outage Probability"* (`arXiv:2605.22053v1`, `FAS_SIM_SPL.tex`).

## Source & Attribution

- **Title**: *Stacked Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability*
- **Author(s)**: Anastasios Papazafeiropoulos
- **Copyright**: Copyright © 2026 Anastasios Papazafeiropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22053 (`arXiv:2605.22053v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, and proofs in `Papers/arxiv-2605.22053/` are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or open-conjecture
hypotheses:

- **Section II (`SystemModel.lean`)**: Formalizes the $(L + 1)$-layer stacked intelligent
  metasurface (SIM) wave-domain precoding transformation
  $\mathbf{g}_{\mathrm{SIM}} = \bigl(\prod_{\ell=2}^{L+1} \boldsymbol{\Theta}_\ell
  \mathbf{W}_\ell\bigr)\boldsymbol{\Theta}_1 \mathbf{w}_1$, the single-layer factorization
  $\mathbf{g}_{\mathrm{SIM}} = \mathbf{D}_\ell \boldsymbol{\Theta}_\ell \mathbf{u}_\ell$, the
  Rician fading channel vector $\mathbf{h}_k$, the Jakes spatial correlation coefficients
  $\mu_{1,k} = J_0(2\pi(k-1)W/(N-1))$ and symmetric Toeplitz correlation matrix
  $\boldsymbol{\Sigma}$ built on `Matrix.toeplitz`, the BDMA block-diagonal correlation matrix
  $\hat{\boldsymbol{\Sigma}} = \mathrm{Blkdiag}(\mathbf{C}_1, \ldots, \mathbf{C}_B)$ built on
  `Matrix.toeplitz` and `Matrix.blockDiagonal'` together with its positive semidefiniteness for
  $|\mu_b| \le 1$, the equivalent block-correlated channel representation, the received baseband
  signal $y_k$, the post-selection signal-to-noise ratio
  $\gamma = P \max_k |C_k|^2 / \sigma^2$, and the equivalence between the rate-outage event
  $\log_2(1 + \gamma) < R$ and the simultaneous port-envelope condition
  $\forall k, |C_k| < \sqrt{\gamma_{\mathrm{th}}}$.
- **Section III (`ChannelStatistics.lean` and `OutageProbability.lean`)**: Formalizes the effective
  channel decomposition $\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}} = \delta + \mu_b Z_1 +
  \sqrt{1 - \mu_b^2}\,Z_2$, proves on `TauCeti.Probability.properComplexGaussianMeasure` that
  $Z_1, Z_2 \sim \mathcal{CN}(0, \tilde{\sigma}^2)$ with effective variance
  $\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$, constructs the full
  joint BDMA product probability measure `bdmaChannelMeasure`, derives the Rice
  (`TauCeti.Probability.noncentralChiMeasure 2`) modulus laws and PDFs of $\Delta_b$ and
  conditioned $C_k$, proves on canonical `ProbabilityTheory.marcumQ1` that
  $1 - Q_1(a, b) = \mathrm{cdf}(\chi_2(a, 1))(b)$ and
  $\int_0^{r_k} f_{C_k \mid \Delta_b}(t \mid r_b)\,\mathrm{d}t = 1 - Q_1(\kappa_b r_b,
  \kappa_b r_k)$, and proves directly on `bdmaChannelMeasure` that the joint port-envelope CDF
  equals `bdmaJointCDF` (Eq. (15)) and the rate-outage probability
  $\Pr[\log_2(1 + \gamma) < R]$ equals `outageProbability`
  $P_{\mathrm{out}} = \prod_{b=1}^{B} J_b(\tilde{\sigma}^2, |\delta|) \in (0, 1]$ for
  $\gamma_{\mathrm{th}} > 0$ (Eqs. (9) and (16)).
- **Section IV & Appendix A (`PhaseCalculus.lean`, `AppendixDerivatives.lean`,
  `LeibnizDerivatives.lean`, and `Optimization.lean`)**: Formalizes the phase-angle constraint set
  $[0, 2\pi)^M$, the unit-modulus manifold $\Theta_\ell$, the modulo-$2\pi$ projection operator
  $P_{\Theta_\ell}$, the coordinatewise partial derivatives of $\mathbf{g}_{\mathrm{SIM}}$,
  $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$, $\tilde{\sigma}^2$, $\delta$, and $|\delta|$ with respect to
  $\theta_{\ell,m}$, all inner derivative identities in Appendix A including the partial
  derivatives and joint differentiability of $Q_1(a, b)$ and the closed-form partial derivatives of
  $f_b(r_b; \tilde{\sigma}^2, |\delta|)$ and the single-block outage integrand with respect to
  $\tilde{\sigma}^2$ and $|\delta|$, Leibniz differentiation under the integral sign on $(0, \infty)$
  for $\partial J_b / \partial \tilde{\sigma}^2$ and $\partial J_b / \partial |\delta|$, the
  logarithmic product-rule derivatives $\partial P_{\mathrm{out}} / \partial \tilde{\sigma}^2$ and
  $\partial P_{\mathrm{out}} / \partial |\delta|$, the closed-form SIM phase-shift gradient formula
  of Proposition 1 (Eq. (18)), the multi-layer projected gradient iteration of Algorithm 1, and joint
  non-vacuity on a concrete two-layer, two-atom, two-block SIM–FAS system. Compiling counterexamples
  to four Appendix A typographical discrepancies are documented in `## Formalization Notes`.
- **Section V (`OutageProbability.lean`)**: Proves the analytical monotonicity properties
  illustrated in the numerical simulation plots (Figures 1–3): $P_{\mathrm{out}}$ is nondecreasing
  in the SNR threshold $\gamma_{\mathrm{th}}$ and target rate $R$, nonincreasing in the transmit
  power $P$, and nonincreasing in each BDMA block size $L_b$ (spatial diversity gain), and
  characterizes the single-port ("Without FAS") benchmark $B = 1, L_1 = 1$.

## Section-to-Module Mapping

| Paper section (`arXiv:2605.22053v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II (Eqs. (1)–(8)) | `Papers/arxiv-2605.22053/SystemModel.lean` | `simLayerDiag`, `simPrecodingVec`, `simPrecodingVec_eq_post_mul_diag_mul_pre`, `ricianChannelVec`, `jakesCorrelation`, `jakesToeplitzMatrix`, `isToeplitz_jakesToeplitzMatrix`, `bdmaBlockMatrix`, `isToeplitz_bdmaBlockMatrix`, `bdmaCorrelationMatrix`, `posSemidef_bdmaCorrelationMatrix`, `bdmaEquivChannel`, `receivedSignal`, `portComplexGain`, `portSNR`, `postSelectionSNR`, `snrThreshold`, `outage_rate_lt_iff_forall` |
| Section III (Eqs. (10)–(14)) | `Papers/arxiv-2605.22053/ChannelStatistics.lean` | `portComplexGain_bdmaEquivChannel`, `effectiveVariance_pos`, `map_dotProduct_properComplexGaussianMeasure`, `map_blockCommonEnvelope_properComplexGaussianMeasure`, `map_condPortEnvelope_properComplexGaussianMeasure`, `condPortEnvelopePDF_eq_noncentralChiPDFReal`, `integral_condPortEnvelopePDF_eq_one`, `blockCommonEnvelopePDF_eq_noncentralChiPDFReal`, `integral_blockCommonEnvelopePDF_eq_one`, `jointCondBlockEnvelopePDF_const`, `bdmaChannelMeasure`, `condPortEnvelopes_measure_le`, `condPortEnvelopes_measure_lt` |
| Section III (Eqs. (9), (15)–(16)), Appendix A (Eq. (20)), & Section V | `Papers/arxiv-2605.22053/OutageProbability.lean` | `marcumIntegrand_eq_noncentralChiPDFReal`, `one_sub_marcumQ1_eq_cdf`, `one_sub_marcumQ1_eq_integral_Ioc`, `integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1`, `bdmaJointCDF_eq_prod_integral_condPortEnvelopePDF`, `bdmaJointCDF_const_eq_outageProbability`, `bdmaChannelMeasure_portEnvelopes_le_eq_bdmaJointCDF`, `bdmaChannelMeasure_portEnvelopes_lt_eq_bdmaJointCDF`, `bdmaChannelMeasure_rateOutage_eq_outageProbability`, `eq20_sqrt_rb_inside_radical_counterexample`, `blockOutageIntegral_pos`, `outageProbability_pos`, `outageProbability_le_one`, `outageProbability_mono_γth`, `outageProbability_anti_power`, `outageProbability_mono_rate`, `outageProbability_anti_L`, `outageProbability_singleBlock_singlePort` |
| Section IV (Problem $(\mathcal{P})$ Eqs. (17a)–(17d), Algorithm 1) & Appendix A (Eqs. (24)–(30), (33)) | `Papers/arxiv-2605.22053/PhaseCalculus.lean` | `phaseAngleSet`, `unitModulusSet`, `projectPhaseAngle`, `projectedGradientStep`, `hasDerivAt_simPrecodingVec_phase`, `simVarianceGradVec`, `hasDerivAt_norm_sq_simPrecodingVec_phase`, `hasDerivAt_effectiveVariance_phase`, `unconjugated_simVarianceGradVec_counterexample`, `simLosPostVec`, `simLosGradVec`, `simNormalizedLosGradVec`, `hasDerivAt_losComponent_phase`, `hasDerivAt_norm_losComponent_phase`, `unnormalized_simLosGradVec_counterexample` |
| Appendix A (Eqs. (19)–(22), (31)–(32)) | `Papers/arxiv-2605.22053/AppendixDerivatives.lean` | `hasDerivAt_besselI_zero`, `hasDerivAt_inv_sigmaTildeSq`, `hasDerivAt_exp_neg_div_sigmaTildeSq`, `hasDerivAt_besselI_zero_div_sigmaTildeSq`, `hasDerivAt_marcumArg_sigmaTildeSq`, `hasDerivAt_marcumQ1_right`, `hasDerivAt_marcumQ1_left`, `differentiableAt_marcumQ1`, `hasDerivAt_bivariate_chainRule`, `hasDerivAt_blockCommonEnvelopePDF_absDelta`, `blockCommonEnvelopePDF_absDelta_plus_sign_counterexample`, `blockCommonEnvelopePDFDerivSigma`, `hasDerivAt_blockCommonEnvelopePDF_sigmaTildeSq`, `marcumQ1BlockDerivSigma`, `hasDerivAt_marcumQ1_block_sigmaTildeSq`, `blockOutageIntegrandDerivSigma`, `hasDerivAt_blockOutageIntegrand_sigmaTildeSq`, `blockOutageIntegrandDerivDelta`, `hasDerivAt_blockOutageIntegrand_absDelta` |
| Appendix A (Eqs. (31)–(32), Leibniz integration) | `Papers/arxiv-2605.22053/LeibnizDerivatives.lean` | `abs_besselI_one_le_besselI_zero`, `abs_besselI_one_div_besselI_zero_le_one`, `besselI_zero_le_exp_abs`, `exp_neg_quad_mul_besselI_zero_le_one`, `abs_exp_neg_quad_mul_besselI_one_le_one`, `blockOutageDerivSigma`, `blockOutageDerivDelta`, `hasFDerivAt_blockOutageIntegral`, `hasDerivAt_blockOutageIntegral_sigmaTildeSq`, `hasDerivAt_blockOutageIntegral_absDelta` |
| Section IV (Proposition 1 Eq. (18), Algorithm 1) & Appendix A (Eqs. (22), (31)–(32)) | `Papers/arxiv-2605.22053/Optimization.lean` | `hasDerivAt_prod_div`, `outageDerivSigma`, `hasDerivAt_outageProbability_sigmaTildeSq`, `outageDerivDelta`, `hasDerivAt_outageProbability_absDelta`, `outageProbability_absDelta_plus_sign_counterexample`, `differentiableAt_outageProbability`, `outagePhaseGradVec`, `hasDerivAt_outageProbability_simPhase`, `simPhaseGradientStep`, `simPhaseGradientIter`, `intendedDomain_sim_fas_nonvacuous` |

## 1. Complex Conjugation in the Variance-Gradient Vector $\mathbf{g}_\ell$ (Appendix A, Eq. (30), line 539)

- **Source location**: `arXiv:2605.22053v1`, `FAS_SIM_SPL.tex`, Appendix A,
  Equations (29)–(30) (lines 518–540).
- **Note**: In Equation (29) (line 522) and the first line of Equation (30) (line 530), the
  partial derivative of $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ and $\tilde{\sigma}^2$ with respect to
  $\theta_{\ell,m}$ is written componentwise in terms of
  $$\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}\,u_{\ell,m}\,
  \mathbf{g}_{\mathrm{SIM}}^{\mathsf{H}}\mathbf{d}_{\ell,m}\right\},$$
  where $\mathbf{d}_{\ell,m}$ is the $m$-th column of $\mathbf{D}_\ell$. Because the $m$-th entry
  of the column vector $\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}$ is
  $\mathbf{d}_{\ell,m}^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}} =
  \overline{\mathbf{g}_{\mathrm{SIM}}^{\mathsf{H}}\mathbf{d}_{\ell,m}}$, rewriting the scalar
  expression in vector Hadamard form requires complex conjugation on
  $\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}$:
  $$(\mathbf{g}_\ell)_m = \overline{(\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}})_m}\,
  u_{\ell,m} = (\mathbf{g}_{\mathrm{SIM}}^{\mathsf{H}}\mathbf{d}_{\ell,m})\,u_{\ell,m}.$$
  Line 539 writes $\mathbf{g}_\ell \triangleq \mathrm{diag}(\mathbf{D}_\ell^{\mathsf{H}}
  \mathbf{g}_{\mathrm{SIM}}) \odot \mathbf{u}_\ell$ without the complex conjugate. On a
  two-layer, two-atom SIM ($L = 1, M = 2, \mathbf{W}_2 = \mathbf{I}_2, \mathbf{w}_1 =
  (1, 1)^{\mathsf{T}}, \theta_{0,m} = \pi / 4, \theta_{1,m} = 0$), the effective variance
  $\tilde{\sigma}^2 = \frac{2\alpha}{K + 1}$ is constant in $\theta_{0,0}$ with true derivative
  $0$, whereas omitting the conjugate yields $-\frac{2\alpha}{K + 1} \ne 0$.
- **Lean counterexample and amended statement**:
  - Counterexample to the unconjugated formula:
    `Papers.arxiv_2605_22053.unconjugated_simVarianceGradVec_counterexample`
    (`Papers/arxiv-2605.22053/PhaseCalculus.lean`).
  - Amended definition and derivative theorems:
    `Papers.arxiv_2605_22053.simVarianceGradVec`,
    `Papers.arxiv_2605_22053.hasDerivAt_norm_sq_simPrecodingVec_phase`, and
    `Papers.arxiv_2605_22053.hasDerivAt_effectiveVariance_phase`
    (`Papers/arxiv-2605.22053/PhaseCalculus.lean`).

## 2. Sign of the Exponential Term in $\partial f_b / \partial |\delta|$ and $\partial P_{\mathrm{out}} / \partial |\delta|$ (Appendix A, Eq. (32), line 591)

- **Source location**: `arXiv:2605.22053v1`, `FAS_SIM_SPL.tex`, Appendix A,
  Equation (32) (lines 582–601).
- **Note**: Differentiating the marginal block Rician density
  $$f_b(r_b; \tilde{\sigma}^2, |\delta|) = \frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}
  \exp\!\left(-\frac{r_b^2 + |\delta|^2}{\tilde{\sigma}^2\mu_b^2}\right)
  I_0\!\left(\frac{2 r_b |\delta|}{\tilde{\sigma}^2\mu_b^2}\right)$$
  with respect to $|\delta|$ by the product rule produces
  $-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$ from the exponential factor
  $\exp\bigl(-(r_b^2 + |\delta|^2)/(\tilde{\sigma}^2\mu_b^2)\bigr)$ and
  $+\frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}\frac{I_1(u)}{I_0(u)}$ from the Bessel factor $I_0(u)$
  where $u = \frac{2 r_b |\delta|}{\tilde{\sigma}^2\mu_b^2}$:
  $$\frac{\partial f_b(r_b; \tilde{\sigma}^2, |\delta|)}{\partial |\delta|} =
  f_b(r_b; \tilde{\sigma}^2, |\delta|)\left[-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2} +
  \frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}\,\frac{I_1(u)}{I_0(u)}\right].$$
  In Equation (32) (line 591), the first bracketed term is printed with a plus sign
  $+\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$ (and a stray character `s` appears after
  $\frac{1}{J_b}$ on line 587). Integrating the plus-sign expression shifts $\partial P_{\mathrm{out}}
  / \partial |\delta|$ upward by $P_{\mathrm{out}} \sum_{b=1}^{B}
  \frac{4|\delta|}{\tilde{\sigma}^2\mu_b^2} > 0$.
- **Lean counterexamples and amended statements**:
  - Integrand-level counterexample on $\tilde{\sigma}^2 = 1 > 0, \mu_b = 1/2 \in (0, 1), r_b = 1 > 0,
    |\delta| = 1 > 0$:
    `Papers.arxiv_2605_22053.blockCommonEnvelopePDF_absDelta_plus_sign_counterexample`
    (`Papers/arxiv-2605.22053/AppendixDerivatives.lean`).
  - Integral-level counterexample directly refuting Equation (32) as printed on the two-block
    domain ($B = 2, L_b = 2, \tilde{\sigma}^2 = 1, \mu_b = 1/2, |\delta| = 1,
    \gamma_{\mathrm{th}} = 1$):
    `Papers.arxiv_2605_22053.outageProbability_absDelta_plus_sign_counterexample`
    (`Papers/arxiv-2605.22053/Optimization.lean`).
  - Repaired derivative theorems:
    `Papers.arxiv_2605_22053.hasDerivAt_blockCommonEnvelopePDF_absDelta`,
    `Papers.arxiv_2605_22053.hasDerivAt_blockOutageIntegrand_absDelta`,
    `Papers.arxiv_2605_22053.hasDerivAt_blockOutageIntegral_absDelta`, and
    `Papers.arxiv_2605_22053.hasDerivAt_outageProbability_absDelta`
    (`Papers/arxiv-2605.22053/AppendixDerivatives.lean`,
    `Papers/arxiv-2605.22053/LeibnizDerivatives.lean`,
    `Papers/arxiv-2605.22053/Optimization.lean`).

## 3. Unit-Phase Factor $\bar{\delta}/|\delta|$ in $\tilde{\mathbf{g}}_\ell^{(\delta)}$ (Appendix A, Eq. (33), lines 608–613)

- **Source location**: `arXiv:2605.22053v1`, `FAS_SIM_SPL.tex`, Proposition 1 (Eq. (18), lines 374, 378)
  and Appendix A, Equation (33) (lines 605–613).
- **Note**: Proposition 1 (line 374) and Equation (33) (line 608) write the line-of-sight
  term of the phase gradient using $\tilde{\mathbf{g}}_\ell^{(\delta)}$, while line 613 defines
  only the un-tilded vector $\mathbf{g}_\ell^{(\delta)} \triangleq \mathbf{u}_\ell \odot
  \mathbf{s}_\ell$ with $\mathbf{s}_\ell \triangleq \mathbf{D}_\ell^{\mathsf{T}}\bar{\mathbf{h}}$
  and omits the explicit definition of $\tilde{\mathbf{g}}_\ell^{(\delta)}$. Since
  $\frac{\partial \delta}{\partial \theta_{\ell,m}} = \mathrm{i}\sqrt{\frac{\alpha K}{K+1}}\,
  \mathrm{e}^{\mathrm{i}\theta_{\ell,m}} (\mathbf{g}_\ell^{(\delta)})_m$ and
  $\frac{\partial |\delta|}{\partial \theta_{\ell,m}} = \mathrm{Re}\bigl(\frac{\bar{\delta}}{|\delta|}
  \frac{\partial \delta}{\partial \theta_{\ell,m}}\bigr)$ for $\delta \ne 0$, the vector
  $\tilde{\mathbf{g}}_\ell^{(\delta)}$ must include the unit-phase factor $\bar{\delta}/|\delta|$:
  $$\tilde{\mathbf{g}}_\ell^{(\delta)} = \frac{\bar{\delta}}{|\delta|}\,\mathbf{g}_\ell^{(\delta)}.$$
  On a two-layer, two-atom SIM ($L = 1, M = 2, \mathbf{W}_2 = \mathbf{I}_2, \mathbf{w}_1 =
  \bar{\mathbf{h}} = (1, 1)^{\mathsf{T}}, \theta_{0,m} = \pi / 2, \theta_{1,m} = 0$) with
  $\alpha > 0, K > 0$, $\delta \ne 0$ and $\frac{\partial |\delta|}{\partial \theta_{0,0}} = 0$ at
  $\theta_{0,0} = \pi / 2$, whereas substituting the unnormalized vector $\mathbf{g}_0^{(\delta)}$
  into Equation (33) yields $-\sqrt{\frac{\alpha K}{K + 1}} \ne 0$.
- **Lean counterexample and amended statement**:
  - Counterexample to the unnormalized formula:
    `Papers.arxiv_2605_22053.unnormalized_simLosGradVec_counterexample`
    (`Papers/arxiv-2605.22053/PhaseCalculus.lean`).
  - Amended definition and derivative theorem:
    `Papers.arxiv_2605_22053.simNormalizedLosGradVec` and
    `Papers.arxiv_2605_22053.hasDerivAt_norm_losComponent_phase`
    (`Papers/arxiv-2605.22053/PhaseCalculus.lean`).

## 4. Radical Placement in the First Marcum Argument in Equation (20) (Appendix A, line 452)

- **Source location**: `arXiv:2605.22053v1`, `FAS_SIM_SPL.tex`, Appendix A,
  Equation (20) (line 452), compared against Equation (16) (line 304).
- **Note**: In Equation (16) (line 304), the first argument of $Q_1$ is
  $\sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}\,r_b$, matching the change of variables in the
  conditional Rice CDF. When restating $J_b$ in Equation (20) (line 452), $r_b$ is placed inside
  the radical as $\sqrt{\frac{2 r_b}{\tilde{\sigma}^2(1 - \mu^2)}}$. On the physical domain
  $\tilde{\sigma}^2 = 1, \mu_b = 1/2, \gamma_{\mathrm{th}} = 1, r_b = 4$, the printed Marcum
  argument and resulting $(1 - Q_1)^{L_b}$ integrand factor strictly disagree with Equation (16)
  for every $L_b \ge 1$.
- **Lean counterexample and amended statement**:
  - Counterexample to the misplaced radical in Equation (20):
    `Papers.arxiv_2605_22053.eq20_sqrt_rb_inside_radical_counterexample`
    (`Papers/arxiv-2605.22053/OutageProbability.lean`).
  - Amended definition and exact derivation theorems:
    `Papers.arxiv_2605_22053.blockOutageIntegral`,
    `Papers.arxiv_2605_22053.integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1`,
    `Papers.arxiv_2605_22053.bdmaJointCDF_const_eq_outageProbability`, and
    `Papers.arxiv_2605_22053.bdmaChannelMeasure_rateOutage_eq_outageProbability`
    (`Papers/arxiv-2605.22053/SystemModel.lean`,
    `Papers/arxiv-2605.22053/OutageProbability.lean`).
