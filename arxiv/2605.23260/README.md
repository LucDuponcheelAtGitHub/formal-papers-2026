# MISO Downlink with Fluid Antenna Multiple Access (`arXiv:2605.23260v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical model, per-port signal-to-interference ratio (SIR)
distributions, cross-port correlation analysis, multiport outage bounds, and asymptotic scaling
laws of *MISO Downlink with Fluid Antenna Multiple Access* (`arXiv:2605.23260v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Anastasios Papazafeiropoulos, *"MISO Downlink with Fluid Antenna Multiple Access"*, `arXiv:2605.23260v1` (`https://arxiv.org/abs/2605.23260`)

The notes below record three mathematical statement discrepancies encountered while formalizing `arXiv:2605.23260v1`, together with the corresponding Lean 4 counterexamples on canonical carriers and the amended statements proved in `Papers/arxiv_2605_23260/`.

---

### 1. Non-Reference Port Projection Distribution and Reference-Port Coupling (Section III.A–III.B & Appendix A.1)

- **Source location**: `MISO_FAMA.tex`, Section III.A Eq. (21) (lines 543–547), Section III.B Eq. (34) (lines 678–683), Appendix A.1 (lines 1561–1570), and Section II.C.1–II.C.2 Eqs. (11), (14)–(15) (lines 400–437).
- **Statement in `arXiv:2605.23260v1`**:
  In Appendix A.1 (lines 1561–1570), for a fluid-antenna port $k$ whose normalized channel vector $\mathbf{h}_{u,k} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ is independent of the unit-norm MRT beamformer $\mathbf{w}_u^{\mathrm{MRT}} = \mathbf{h}_{u,1} / \|\mathbf{h}_{u,1}\|$, the inner product $\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{MRT}}$ is shown to be circularly symmetric complex Gaussian with zero mean and unit variance ($\mathcal{CN}(0, 1)$), from which it is concluded that $U_k^{\mathrm{MRT}} = |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{MRT}}|^2 \sim \Gamma(M, 1)$ (Section III.A Eq. (21)); Section III.B Eq. (34) (lines 678–683) analogously models the per-port ZF desired signal power across general ports $k$ as $U_k^{\mathrm{ZF}} \sim \Gamma(M - U + 1, 1)$. In Section III.A.1 (lines 567–569), $U_k^{\mathrm{MRT}} \sim \Gamma(M, 1)$ and $V_k^{\mathrm{MRT}} \sim \Gamma(L, 1)$ are treated as independent at each port $k$ so that $X_{u,k}^{\mathrm{MRT}} = U_k^{\mathrm{MRT}} / V_k^{\mathrm{MRT}} \sim \mathrm{Beta\text{-}prime}(M, L)$.
- **Note**:
  1. For any vector $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ independent of a deterministic unit-norm vector $\mathbf{w}$ ($\|\mathbf{w}\|^2 = 1$), the scalar projection $\mathbf{g}^{\mathsf{H}}\mathbf{w} \sim \mathcal{CN}(0, 1)$ has squared modulus $|\mathbf{g}^{\mathsf{H}}\mathbf{w}|^2 \sim \mathrm{Exp}(1) = \Gamma(1, 1)$ (mean $1$). In particular, at an uncorrelated displaced port ($\mu_k = 0$), $U_k^{\mathrm{MRT}} \sim \Gamma(1, 1) \neq \Gamma(M, 1)$ whenever $M \ge 2$ (both conditionally for any deterministic unit vector $\mathbf{w}$ and unconditionally with the independent random MRT precoder $\mathbf{w}_u^{\mathrm{MRT}} = \mathbf{x}_0 / \|\mathbf{x}_0\|$), and for any deterministic unit-norm ZF beamformer $\mathbf{w}_u^{\mathrm{ZF}}$, $U_k^{\mathrm{ZF}} \sim \Gamma(1, 1) \neq \Gamma(M - U + 1, 1)$ whenever $U < M$ ($M - U + 1 \ge 2$).
  2. At the reference port $k = 1$ ($\mu_1 = 1$), $U_1^{\mathrm{MRT}} = \|\mathbf{h}_{u,1}\|^2 \sim \Gamma(M, 1)$ and $U_1^{\mathrm{ZF}} = \|\mathbf{P}_u^\perp \mathbf{h}_{u,1}\|^2 \sim \Gamma(M - U + 1, 1)$ hold, while under MRT Cauchy–Schwarz bounds every interfering projection $|\mathbf{h}_{u,1}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{MRT}}|^2 \le \|\mathbf{h}_{u,1}\|^2$, so $V_1^{\mathrm{MRT}} \le (U - 1) U_1^{\mathrm{MRT}}$ deterministically; under mutually independent $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ reference-port channels ($M \ge 1, U > 1$), $V_1^{\mathrm{MRT}} > 0$ almost surely, hence $X_{u,1}^{\mathrm{MRT}} \ge \frac{1}{U - 1}$ almost surely and $\Pr\{X_{u,1}^{\mathrm{MRT}} < \gamma\} = 0 < I_{\gamma/(1+\gamma)}(M, U - 1)$ for all $0 < \gamma < \frac{1}{U - 1}$. Under ZF precoding, multiuser interference vanishes identically at $k = 1$ ($V_1^{\mathrm{ZF}} = 0$) and scales by $1 - \mu_k^2$ at displaced ports $k \ge 2$.
- **Lean counterexamples and formalization**:
  - `Papers.arxiv_2605_23260.hasLaw_desiredPower_displaced_zero_unit` (`SystemModel.lean`), `Papers.arxiv_2605_23260.hasLaw_desiredPower_displaced_zero_mrt` (`CrossPortCorrelation.lean`), and `Papers.arxiv_2605_23260.counterexample_nonref_port_gain_ne_gammaMeasure` (`SystemModel.lean`): proves the $\Gamma(1, 1)$ law at $\mu_k = 0$ (both for deterministic unit beamformers and unconditionally for the random MRT precoder) and $\Gamma(1, 1) \neq \Gamma(M, 1)$ for all $M \ge 2$ (including $M - U + 1 \ge 2$ when $U < M$).
  - `Papers.arxiv_2605_23260.interferencePower_mrt_ref_le`, `Papers.arxiv_2605_23260.inv_sub_one_le_portSIR_mrt_ref`, `Papers.arxiv_2605_23260.ae_pos_interferencePower_mrt_ref`, `Papers.arxiv_2605_23260.prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf`, and `Papers.arxiv_2605_23260.counterexample_mrt_ref_outage_M8_U4` (`CrossPortCorrelation.lean`): proves the deterministic reference-port coupling bound, almost-sure Gaussian interference positivity, zero outage below $\frac{1}{U - 1}$, and an explicit product-measure witness at $M = 8, U = 4, L = 3, \gamma = 1/6$.
  - `Papers.arxiv_2605_23260.hasLaw_desiredPower_ref_mrt`, `Papers.arxiv_2605_23260.desiredPower_ref_zfPrecoder`, `Papers.arxiv_2605_23260.desiredPower_ref_zfPrecoder_eq_vecNormSq_proj`, `Papers.arxiv_2605_23260.hasLaw_desiredPower_ref_zf`, `Papers.arxiv_2605_23260.hasLaw_vecNormSq_subspace_proj`, `Papers.arxiv_2605_23260.interferencePower_ref_zfPrecoder`, and `Papers.arxiv_2605_23260.desiredPower_displaced_zfPrecoder_of_ne` (`SystemModel.lean`) establish the exact physical MRT/ZF reference-port channel and co-user nullspace projection laws, while `Papers.arxiv_2605_23260.hasLaw_sir_betaPrimeMeasure` and `Papers.arxiv_2605_23260.hasLaw_portSIR_betaPrimeMeasure` (`StatisticalSIR.lean`, `CrossPortCorrelation.lean`) formalize the Section III independent-Gamma $\Gamma(M_{\mathrm{eff}}, 1)$ / $\Gamma(L, 1)$ statistical SIR model used throughout Sections III–IV.

---

### 2. Regime Condition for MRT vs. ZF Cross-Port SIR Correlation (Section IV.C & Remark 1)

- **Source location**: `MISO_FAMA.tex`, Section IV.C, display equation on line 917 (see also Remark 1, lines 744–747).
- **Statement in `arXiv:2605.23260v1`**:
  After deriving $\rho_U(k, \ell) \approx \mu_k^2 \mu_\ell^2 \frac{M_{\mathrm{eff}}}{M_{\mathrm{eff}} + L}$ (Lemma 1, Eq. (42)) and $\rho_X(k, \ell) \approx \rho_U(k, \ell) \frac{L}{L + M_{\mathrm{eff}} + 1}$ (Lemma 2, Eq. (43)), Section IV.C (lines 914–918) states that because $M_{\mathrm{eff}}$ is larger for MRT ($M$) than for ZF ($M - U + 1$), Eqs. (42)–(43) imply $\rho_X^{\mathrm{MRT}} < \rho_X^{\mathrm{ZF}}$.
- **Note**:
  Combining Eqs. (42) and (43) gives
  $$\rho_X(k, \ell) = \mu_k^2 \mu_\ell^2 \frac{M_{\mathrm{eff}} L}{(M_{\mathrm{eff}} + L)(L + M_{\mathrm{eff}} + 1)}.$$
  As a function of $M_{\mathrm{eff}} > 0$ for fixed $L > 0$, the factor $\frac{M_{\mathrm{eff}}}{(M_{\mathrm{eff}} + L)(L + M_{\mathrm{eff}} + 1)}$ is strictly increasing on $(0, \sqrt{L(L + 1)})$ and strictly decreasing only on $(\sqrt{L(L + 1)}, \infty)$. For $1 < U \le M$, $L = U - 1$, and nonzero spatial overlap $\mu_k \mu_\ell \neq 0$, comparing $m_1 = M - U + 1$ and $m_2 = M$ yields $\rho_X^{\mathrm{MRT}}(k, \ell) < \rho_X^{\mathrm{ZF}}(k, \ell)$ if and only if $(U - 1) U < (M - U + 1) M$. At the fully loaded simulation configuration $M = 4, U = 4, L = 3$ (considered in Section V, Fig. 4(a),(c),(d),(f)), $(M - U + 1) M = 4 < 12 = (U - 1) U$, so the reverse strict inequality $\rho_X^{\mathrm{ZF}}(k, \ell) = \frac{3}{20}\mu_k^2\mu_\ell^2 < \frac{3}{14}\mu_k^2\mu_\ell^2 = \rho_X^{\mathrm{MRT}}(k, \ell)$ holds.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_23260.counterexample_mrtRhoX_gt_zfRhoX_M4_U4` (`StatisticalSIR.lean`) and `Papers.arxiv_2605_23260.counterexample_mrtPortRhoX_gt_zfPortRhoX_W025_N8_M4_U4` (`CrossPortCorrelation.lean`): prove $\rho_X^{\mathrm{ZF}}(k, \ell) < \rho_X^{\mathrm{MRT}}(k, \ell)$ for $M = 4, U = 4, L = 3$ whenever $\mu_k \mu_\ell \neq 0$, and instantiate the strict reversal on distinct fluid-antenna ports $(k, \ell) = (1, 2)$ at aperture $W = 1/4, N = 8$ via `Papers.arxiv_2605_23260.besselJ_zero_pos_of_abs_lt_pi_div_two`.
  - `Papers.arxiv_2605_23260.rhoX_lt_rhoX_iff`, `Papers.arxiv_2605_23260.mrtRhoX_lt_zfRhoX_iff`, and `Papers.arxiv_2605_23260.mrtRhoX_lt_zfRhoX_benchmark_M8_U4` (`StatisticalSIR.lean`), together with `Papers.arxiv_2605_23260.mrtPortRhoX_lt_zfPortRhoX_iff` and `Papers.arxiv_2605_23260.mrtPortRhoX_lt_zfPortRhoX_benchmark_W025_N8_M8_U4` (`CrossPortCorrelation.lean`): prove the exact necessary and sufficient condition $(U - 1) U < (M - U + 1) M$ and verify it on distinct ports $(k, \ell) = (1, 2)$ at the default $M = 8, U = 4, L = 3$ benchmark.

---

### 3. Fixed-Threshold Large-$M$ Asymptotic Factor in Propositions 2 and 3 (Section IV.E.2 & Appendix G)

- **Source location**: `MISO_FAMA.tex`, Section IV.E.2, Proposition 2 (Eq. (54), lines 1128–1137), Proposition 3 (Eq. (56), lines 1190–1201), and Appendix G (lines 1993–2005).
- **Statement in `arXiv:2605.23260v1`**:
  Proposition 2 states that for fixed $L$ and fixed $\gamma < 1$, as $M \to \infty$,
  $$F_X^{\mathrm{MRT}}(\gamma) \sim \frac{M^{L - 1}}{\Gamma(L)} \gamma^M,$$
  and Proposition 3 states the analogous relation $F_X^{\mathrm{ZF}}(\gamma) \sim \frac{(M - U + 1)^{L - 1}}{\Gamma(L)} \gamma^{M - U + 1}$ as $M \to \infty$ with $U, L$ and $\gamma < 1$ fixed.
- **Note**:
  In Appendix G (lines 1998–2004), this formula is obtained by substituting $\frac{\Gamma(L + M)}{\Gamma(M + 1)} \sim M^{L - 1}$ into the small-$\gamma$ leading term $\gamma^M \frac{\Gamma(L + M)}{\Gamma(L)\Gamma(M + 1)}$ from Eq. (53). While that small-$\gamma$ leading term itself satisfies $\gamma^M \frac{\Gamma(L + M)}{\Gamma(L)\Gamma(M + 1)} \sim \frac{M^{L - 1}}{\Gamma(L)} \gamma^M$ as $M \to \infty$, for any fixed $\gamma > 0$ the exact Beta-prime CDF $F_X^{\mathrm{MRT}}(\gamma) = I_{\gamma / (1 + \gamma)}(M, L)$ evaluates the incomplete Beta function at $y = \gamma / (1 + \gamma)$ rather than $\gamma$, contributing an additional factor $(1 + \gamma)^{-(M + L - 1)}$ (respectively $(1 + \gamma)^{-(M - U + L)}$ under ZF). Because $(1 + \gamma)^{-M} \to 0$ exponentially as $M \to \infty$ for every fixed $\gamma > 0$, the ratio of the exact CDF to the stated right-hand side converges to $0$ rather than $1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_23260.tendsto_mrtSirCdf_div_unrepaired_zero`, `Papers.arxiv_2605_23260.not_isEquivalent_mrtSirCdf_unrepaired`, `Papers.arxiv_2605_23260.not_isEquivalent_zfSirCdf_unrepaired`, and `Papers.arxiv_2605_23260.counterexample_largeM_fixed_gamma_U4_L3` (`AsymptoticScaling.lean`): prove that for every integer $L \ge 1$ and fixed $\gamma > 0$ (instantiated at $U = 4, L = 3, \gamma = 1/2 \in (0, 1)$), the un-repaired fixed-$\gamma$ asymptotic equivalences do not hold.
  - `Papers.arxiv_2605_23260.isEquivalent_mrtSirCdf_atTop` and `Papers.arxiv_2605_23260.isEquivalent_zfSirCdf_atTop` (`AsymptoticScaling.lean`): prove the exact fixed-$\gamma > 0$ large-$M$ asymptotics
    $$F_X^{\mathrm{MRT}}(\gamma) \sim \frac{M^{L - 1}}{\Gamma(L)} \frac{\gamma^M}{(1 + \gamma)^{M + L - 1}}, \qquad F_X^{\mathrm{ZF}}(\gamma) \sim \frac{(M - U + 1)^{L - 1}}{\Gamma(L)} \frac{\gamma^{M - U + 1}}{(1 + \gamma)^{M - U + L}} \qquad (M \to \infty),$$
    alongside `Papers.arxiv_2605_23260.isEquivalent_mrtSmallGammaTerm_atTop`, `Papers.arxiv_2605_23260.isEquivalent_zfSmallGammaTerm_atTop` (for the small-$\gamma$ leading term), and `Papers.arxiv_2605_23260.isEquivalent_mrtSirCdf_of_mul_tendsto_zero`, `Papers.arxiv_2605_23260.isEquivalent_zfSirCdf_of_mul_tendsto_zero` (recovering $\frac{M_{\mathrm{eff}}^{L - 1}}{\Gamma(L)} \gamma_M^{M_{\mathrm{eff}}}$ in the joint scaling regime $M \gamma_M \to 0$).

## Source & Attribution

- **Title**: *MISO Downlink with Fluid Antenna Multiple Access*
- **Author(s)**: Anastasios Papazafeiropoulos
- **Copyright**: Copyright © 2026 Anastasios Papazafeiropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23260 (`arXiv:2605.23260v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: Formalizes all analytical definitions, lemmas, propositions, theorems, corollaries, mathematical remarks, and appendix derivations in Sections II–IV and Appendices A–H inside `namespace Papers.arxiv_2605_23260` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Real.besselJ`, `properComplexGaussianMeasure`, `gammaMeasure`, `expMeasure`, `betaPrimeMeasure`, `regularizedIncompleteBeta`, `lowerIncompleteGamma`, `regularizedGamma`, `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`).
- **Simulation plots & concrete benchmark**: Empirical Monte Carlo plots in Section V are represented by their analytical counterparts and instantiated jointly on a concrete product-measure probability space (`benchmarkChannelMeasure` and `benchmarkSirMeasure` in `AsymptoticScaling.lean`) for the paper's baseline configuration ($M = 8$ BS antennas, $U = 4$ users, $L = 3$ interferers, $N = 8$ fluid-antenna ports, $W = 4$, $\lambda = 1$).
- **Statement discrepancies**: Three localized discrepancies in `arXiv:2605.23260v1` (non-reference port projection distribution and reference-port coupling in Appendix A.1, the $(U - 1) U < (M - U + 1) M$ regime condition for $\rho_X^{\mathrm{MRT}} < \rho_X^{\mathrm{ZF}}$ in Section IV.C, and the $(1 + \gamma)^{-(M_{\mathrm{eff}} + L - 1)}$ factor in fixed-$\gamma$ large-$M$ asymptotics in Propositions 2–3) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_23260/SystemModel.lean` | Section II, Section III (channel gains), Appendix A | Uniform port displacements (`portDisplacement`), $J_0$ spatial correlation (`spatialCorrelationCoeff`, `portCorrelationMu`), constructive displaced complex Gaussian channel vectors (`portChannelVec`, `hasLaw_portChannelVec`) and cross-covariances, downlink SINR/SIR (`portSINR`, `portSIR`), MRT/ZF precoders (`mrtPrecoder`, `zfPrecoder`, `vecNormSq_zfPrecoder`), reference-port interference cancellation (`interferencePower_ref_zfPrecoder`), displaced-port residual interference (`desiredPower_displaced_zfPrecoder_of_ne`), exact co-user nullspace ZF projection identity (`desiredPower_ref_zfPrecoder_eq_vecNormSq_proj`), and end-to-end MRT/ZF Gamma and exponential projection laws (`hasLaw_desiredPower_ref_mrt`, `hasLaw_desiredPower_ref_zf`, `hasLaw_sum_expMeasure_eq_gammaMeasure`, `hasLaw_vecNormSq_subspace_proj`). |
| `Papers/arxiv_2605_23260/StatisticalSIR.lean` | Section III.A.1, III.B.1, IV.A, IV.C, Remark 1, Lemmas 1–2, Appendix B | Beta-prime per-port SIR law (`hasLaw_sir_betaPrimeMeasure`), regularized incomplete Beta and finite-sum binomial CDFs (`mrtSirCdf_eq_finiteSum`, `zfSirCdf_eq_finiteSum`), strict per-port dominance of MRT over ZF (`mrtSirCdf_lt_zfSirCdf`), common-component desired-gain correlation (`rhoU`, `covariance_decomposedGain_div_eq_rhoU`), cross-port SIR correlation (`rhoX`), and exact MRT-vs-ZF regime characterization (`mrtRhoX_lt_zfRhoX_iff`). |
| `Papers/arxiv_2605_23260/CrossPortCorrelation.lean` | Section II.A, Section IV.C, Appendix C | Bessel-coupled cross-port correlations and distinct-port regime witnesses (`portRhoU`, `portRhoX`, `mrtPortRhoX`, `zfPortRhoX`, `mrtPortRhoX_lt_zfPortRhoX_benchmark_W025_N8_M8_U4`, `counterexample_mrtPortRhoX_gt_zfPortRhoX_W025_N8_M4_U4`), end-to-end `portSIR` Beta-prime law (`hasLaw_portSIR_betaPrimeMeasure`), Gaussian reference-port MRT Cauchy–Schwarz coupling and unconditional $\mu_k = 0$ MRT law (`interferencePower_mrt_ref_le`, `ae_pos_interferencePower_mrt_ref`, `prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf`, `counterexample_mrt_ref_outage_M8_U4`, `hasLaw_desiredPower_displaced_zero_mrt`), and random-variable first-order Taylor linearized SIR moments, vanishing mixed covariances, and Pearson correlation (`covariance_linearizedSirRV`, `variance_linearizedSirRV`, `pearsonCorr_linearizedSirRV_eq`). |
| `Papers/arxiv_2605_23260/OutageBounds.lean` | Section IV.B, IV.D, IV.E.1, Theorems 1–2, Corollary 1, Remarks 2–3, Proposition 1, Corollaries 2–3, Appendices D–F | Effective FAMA SIR and outage probability (`famaEffectiveSIR`, `famaOutageProb`), general intersection upper bound (`famaOutageProb_le_inf`), union-bound lower bound (`famaOutageProb_ge_sub_sum`), Beta-prime two-sided bounds (`famaOutageProb_bounds_betaPrime`, `famaOutageProb_bounds_scheme`), single-port / fully correlated / independent-port benchmarks (`famaOutageProb_eq_of_ae_eq`, `famaOutageProb_eq_pow_of_iIndepFun`), and large-$N$ exponential outage approximations (`famaLargeNExpApprox`, `mrtLargeNExpApprox_lt_zfLargeNExpApprox`). |
| `Papers/arxiv_2605_23260/AsymptoticScaling.lean` | Section IV.E.2, IV.E.3, Section V, Propositions 2–4, Corollary 4, Remarks 4–5, Appendices G–H | Small-argument Gamma CDF asymptotic (`isEquivalent_regularizedGamma_nhdsGT_zero`), small-$\gamma$ SIR CDF asymptotics (`isEquivalent_mrtSirCdf_nhdsGT_zero`, `isEquivalent_zfSirCdf_nhdsGT_zero`), exact large-$M$ Beta-prime CDF asymptotics and joint $M \gamma_M \to 0$ recovery (`isEquivalent_mrtSirCdf_atTop`, `isEquivalent_zfSirCdf_atTop`, `isEquivalent_mrtSirCdf_of_mul_tendsto_zero`, `isEquivalent_zfSirCdf_of_mul_tendsto_zero`), small-$\gamma$ log-slope diversity orders (`tendsto_diversitySlope_famaOutageProb_mrt_indep`, `tendsto_diversitySlope_famaOutageProb_zf_indep`), large-SIR complementary tail asymptotics (`isEquivalent_one_sub_singlePortOutage_atTop`, `tendsto_tailSlope_prob_gt_scheme_atTop`), and concrete multiuser benchmark (`benchmark_M8_U4_L3_N8_W4_nonvacuity`). |

## Verification

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2605_23260.SystemModel Papers.arxiv_2605_23260.StatisticalSIR \
  Papers.arxiv_2605_23260.CrossPortCorrelation Papers.arxiv_2605_23260.OutageBounds \
  Papers.arxiv_2605_23260.AsymptoticScaling
lake exe module-system \
  Papers.arxiv_2605_23260.SystemModel Papers.arxiv_2605_23260.StatisticalSIR \
  Papers.arxiv_2605_23260.CrossPortCorrelation Papers.arxiv_2605_23260.OutageBounds \
  Papers.arxiv_2605_23260.AsymptoticScaling
lake exe axioms \
  --module Papers.arxiv_2605_23260.SystemModel \
  --module Papers.arxiv_2605_23260.StatisticalSIR \
  --module Papers.arxiv_2605_23260.CrossPortCorrelation \
  --module Papers.arxiv_2605_23260.OutageBounds \
  --module Papers.arxiv_2605_23260.AsymptoticScaling
```
