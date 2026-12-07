# Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence (`arXiv:2604.06657v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This Lean 4 formalization establishes **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) all sound mathematical definitions, queueing/SNC bounds, sensing coverage theorems, LMMSE channel estimation identities, exact finite-dimensional UatF SINR formulas, and stochastic-dominance monotonicity results of `arXiv:2604.06657v1`, while formally refuting two irreparably flawed key results (**Lemma 3** and **Theorem 2**) and omitting strictly dependent downstream expressions (`Eq. (18)`, `Eq. (19)`, `Theorem 3` / `Eq. (20)`, and $\tilde{\mathcal{P}}$) whose statements depend directly on them (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified Framework for Spatial Partitioning Toward xURLLC*
- **Author(s)**: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu Mei
- **Copyright**: Copyright © 2026 Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu Mei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06657 (`arXiv:2604.06657v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

All declarations live in `namespace Papers.arxiv_2604_06657`, exported from [`Papers/arxiv_2604_06657.lean`](Papers/arxiv_2604_06657/) across 10 focused modules, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All results reuse canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `lindleyWait`, `channelDispersion`, `fblAchievableRate`, `fblDecodingError`, `gaussianQ`, `stdNormalUpperQuantile`, `shiftedGeometricMeasure`, `expMeasure`, `properComplexGaussianMeasure`, `IsPoissonRandomMeasure`, `voidProb`, `thinning_of_prod_restrict_Icc`, `exists_isPoissonRandomMeasure_prod`, `ennrealShotNoise`, `Complex.ordinaryHypergeometricCut`, `Real.alzerScale`, and `Real.regularizedUpperGamma`).

| Paper Section / Result | Source Location | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| Sec. II-A: Network architecture diagram & FBC rate (`Eq. (1)`) | `bare_jrnl.tex:750–771`, `CF-MIMO_v2.pdf` | [`FbcService`](Papers/arxiv_2604_06657/FbcService.lean): `fbcRate`, `fbcRate_eq_mul_fblAchievableRate`, `fbcEffectiveRate`, `fbcErrorProb`, `fbcErrorProb_eq_fblDecodingError`, `fbcRate_fbcErrorProb`, `fbcRate_eq_effective_iff`, `strictAntiOn_fbcErrorProb`; [`SensingCoverage`](Papers/arxiv_2604_06657/SensingCoverage.lean): `exists_sensingCoverage_model` |
| Sec. II-B: Bounded path loss & Rayleigh fading | `bare_jrnl.tex:773–783` | [`SensingModel`](Papers/arxiv_2604_06657/SensingModel.lean): `boundedPathLoss`; [`ChannelModel`](Papers/arxiv_2604_06657/ChannelModel.lean): `commPathLoss`, `channelMeasure`, `channelVec` |
| Sec. II-C & III-A: Problem $\mathcal{P}$ (`Eq. (2)`), `Def. 1`, `Lemma 1`, `Eqs. (3)–(6)`, `Lemma 2` (`Eq. (7)`) & App. A | `bare_jrnl.tex:784–843`, `1418–1446` | [`SncQueue`](Papers/arxiv_2604_06657/SncQueue.lean): `IsOptimalPartition`, `IsExactServer`, `fcfsServiceStart`, `fcfsDeparture`, `fcfs_isExactServer`, `fcfsServiceStart_sub_eq_lindleyWait`, `instAoI`, `peakAoI`, `peakAoI_eq_sup_add`, `paoi_mgf_bound`, `pavp_mgf_upper_bound`, `pavp_mgf_upper_bound_at`; [`FbcService`](Papers/arxiv_2604_06657/FbcService.lean): `lemma2_hypotheses_nonvacuous` (using Cauchy–Schwarz `1 ≤ M_A(θ) M_A(-θ)` for the omitted overlap justification in App. A) |
| Sec. IV-A & App. B: `Theorem 1` (`Eqs. (8)–(9)`), far-field `₂F₁` & sector shot-noise Laplace | `bare_jrnl.tex:851–878`, `1448–1509` | [`SensingModel`](Papers/arxiv_2604_06657/SensingModel.lean): `sensingSector`, `echoPower`, `etaSensing`, `rhoSensing`, `singleApDetectionProb`, `networkSensingCoverageProb`, `uncondDetectionProb`, `ordinaryHypergeometricCut_one_sub_two_div_re`, `integral_Ioi_farField_interference`; [`SensingShotNoise`](Papers/arxiv_2604_06657/SensingShotNoise.lean): `lintegral_sensingSector_comp_norm`, `sectorInterferenceENNReal`, `sectorInterferenceENNReal_laplace`, `ae_sectorInterferenceENNReal_lt_top`, `integral_exp_neg_sectorInterference`; [`SensingCoverage`](Papers/arxiv_2604_06657/SensingCoverage.lean): `singleApDetection_prob`, `networkSensingCoverage_eq_voidProb`, `exists_sensingCoverage_model`, `networkSensingCoverageProb_tableDefault_mem_Ioo` |
| Sec. IV-B: Sensory inter-arrival MGF (`Eq. (10)`) | `bare_jrnl.tex:880–891` | [`FbcService`](Papers/arxiv_2604_06657/FbcService.lean): `shiftedGeometric_integrable_exp_iff`, `shiftedGeometric_mgf_eq`, `shiftedGeometric_mgf_eq_inv`, `shiftedGeometric_not_integrable_exp_of_le`; [`SensingCoverage`](Papers/arxiv_2604_06657/SensingCoverage.lean): `sensoryArrivalMgf`, `sensoryArrivalMgf_eq_mgf`, `sensoryArrivalMgf_tableDefault_neg_eq` |
| Sec. V: Uplink training & LMMSE estimation (`Eqs. (11)–(12)`) | `bare_jrnl.tex:893–924` | [`ChannelModel`](Papers/arxiv_2604_06657/ChannelModel.lean): `pilotInner`, `processedSignal`, `lmmseDenom`, `lmmseScale`, `lmmseEstimate`, `estError`, `estVar`, `errVar`, `precCoeff`, `covChannelMat`, `covEstMat_eq`, `precMat_eq`; [`ChannelEstimation`](Papers/arxiv_2604_06657/ChannelEstimation.lean): `hasLaw_aggLmmseEstimate`, `lmmse_orthogonality`, `integral_normSq_lmmseEstimate`, `integral_normSq_estError`, `lmmseEstimate_eq_cov_mul_inv` |
| Sec. VI-A & VI-C: Conjugate beamforming (`Eq. (13)`), exact UatF SINR (`Eq. (14)`), `Def. 2` | `bare_jrnl.tex:927–964`, `998–1002` | [`DownlinkSinr`](Papers/arxiv_2604_06657/DownlinkSinr.lean): `bfInner`, `powerNorm`, `powerNorm_eq_closedForm`, `complexVar`, `uatfSinr`, `uatfSinr_eq_closedForm`, `integral_bfInner_eq`, `variance_bfInner_self`, `commCoverageProb` |
| Sec. VI-B & App. C: `Lemma 3` (`Eq. (15)`, `Eqs. (23)–(28)`) | `bare_jrnl.tex:971`, `1511–1558` | **Refuted** in [`Lemma3Disproof`](Papers/arxiv_2604_06657/Lemma3Disproof.lean): `deSinrFormula`, `deSinrFormula_eq_scalar`, `lemma3_false_pilot_contamination`, `lemma3_false_single_user`, `lemma3_false_orthogonal_pilots` |
| Sec. VI-C & App. D: `Theorem 2` (`Eqs. (16)–(17)`, `Eqs. (29)–(40)`) | `bare_jrnl.tex:1006–1018`, `1561–1641` | **Refuted** in [`Theorem2Disproof`](Papers/arxiv_2604_06657/Theorem2Disproof.lean): `alzerEta`, `psiCoverage`, `theorem2CoverageLowerBound`, `one_lt_theorem2CoverageLowerBound_witness`, `theorem2_coverage_lower_bound_false`, `alzer_ccdf_upper_bound_opposite_direction`, `theorem2_standing_hypotheses_nonvacuous` |
| Sec. VI-D: Conditional FBC service MGF (`L1033–1037`) & `Remark 1` | `bare_jrnl.tex:1028–1051` | [`FbcService`](Papers/arxiv_2604_06657/FbcService.lean): `condServiceMgf`, `condServiceMgf_eq_div_exp_neg`, `condServiceMgf_eq_mgf`, `strictAntiOn_condServiceMgf_fbc`, `stochastic_dominance_cdf_iff_ccdf`, `stochastic_dominance_antitone_integral_le`, `condServiceMgf_fbc_integral_le` (`Eq. (18)` omitted) |
| Sec. VII-B: Sensing-vanishing limit ($\beta \to 1^-$) | `bare_jrnl.tex:1132` | [`SensingCoverage`](Papers/arxiv_2604_06657/SensingCoverage.lean): `networkSensingCoverageProb_tendsto_zero_of_beta_one` (`Eq. (19)`, `Theorem 3` / `Eq. (20)`, and $\tilde{\mathcal{P}}$ omitted) |
| Sec. VIII: Monte Carlo numerical plots (`Table I`, `Figs. 2–8`) | `bare_jrnl.tex:1179–1338` | `SensingCoverage.networkSensingCoverageProb_tableDefault_mem_Ioo` and `sensoryArrivalMgf_tableDefault_neg_eq` verify the `Table I` sensing parameters; empirical simulation plots are not theorems and are not formalized. |

## Verification

On a frozen `HEAD`, verify build, linters, module-system discipline, and standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_06657
lake exe axioms --module Papers.arxiv_2604_06657
```

## Formalization Notes

Source paper: Yanxi Zhang, Mingwu Yao, Qinghai Yang, and Muyu Mei, *Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified Framework for Spatial Partitioning Toward xURLLC*, `arXiv:2604.06657v1` (compiled source: `bare_jrnl.tex`).

Two key communication-subsystem results in `arXiv:2604.06657v1` — **Lemma 3** and **Theorem 2** — are mathematically false as stated under the paper's standing hypotheses. Below we document each discrepancy alongside machine-checked counterexamples and refutation theorems formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Lemma3Disproof.lean`](Papers/arxiv_2604_06657/Lemma3Disproof.lean) and [`Theorem2Disproof.lean`](Papers/arxiv_2604_06657/Theorem2Disproof.lean), and record the strictly dependent downstream expressions omitted from the formalization.

---

### 1. Lemma 3 (`bare_jrnl.tex:971`, `Eq. (15)`; Appendix C, `bare_jrnl.tex:1511`, `arXiv:2604.06657v1`)

### Statement discrepancy

Conditioned on a fixed spatial realization of $M$ communication APs and $K$ users (total cooperative antenna count $\aleph = M N$), `Lemma 3` (`bare_jrnl.tex:974`, `Eq. (15)`) claims that the deterministic equivalent of the downlink UatF SINR $\gamma_k$ (`Eq. (14)`, `bare_jrnl.tex:960`) as $\aleph \to \infty$ is

$$\bar{\gamma}_k \asymp \frac{\aleph}{\frac{1}{\aleph}\sum_{i \in \Phi_u} \operatorname{tr}\!\left(\mathbf{D}\mathbf{\Lambda}_i^{-2}\left(\mathbf{\Lambda}_k + \frac{\aleph}{P}\mathbf{I}_{\aleph}\right)\right) - 1}.$$

Evaluating the exact finite-dimensional UatF SINR (`Papers.arxiv_2604_06657.uatfSinr_eq_closedForm`) and comparing it with the scalar expansion of the claimed DE formula (`Papers.arxiv_2604_06657.deSinrFormula_eq_scalar`) exposes two compounding mathematical errors in Appendix C (`bare_jrnl.tex:1511–1558`):

1. **Omission of the $O(N^2)$ coherent pilot-contamination cross-term in `Eq. (28)` (`bare_jrnl.tex:1555`)**: Appendix C asserts
   $$\frac{1}{\aleph^2}\mathbb{E}\!\left[\left|\mathbf{h}_k^{\mathrm{H}}\mathbf{C}_i\hat{\mathbf{h}}_i\right|^2\right] \asymp \frac{1}{\aleph^2}\operatorname{tr}(\mathbf{C}_i^2\mathbf{\Omega}_i\mathbf{\Lambda}_k)$$
   on the ground of "mutual independence of $\mathbf{h}_k$ and $\hat{\mathbf{h}}_i$ for $i \neq k$." Whenever pilots are non-orthogonal ($\psi_i^{\mathrm{H}}\psi_k \neq 0$), $\hat{\mathbf{h}}_{mi}$ contains the linear pilot-contamination term $\kappa_{mi}(\psi_k^{\mathrm{H}}\psi_i)\mathbf{h}_{mk}$, so $\mathbf{h}_k$ and $\hat{\mathbf{h}}_i$ are **correlated** (`Papers.arxiv_2604_06657.integral_normSq_bfInner_ne`). The resulting nonzero mean produces a quadratic interference term
   $$|\psi_k^{\mathrm{H}}\psi_i|^2 N^2 \left(\sum_{m=1}^M \frac{l_{mk}}{l_{mi}}\right)^2,$$
   which remains $O(1)$ after normalizing by $\aleph^2 = M^2 N^2$ as $N \to \infty$, whereas `deSinrFormula` drops it entirely.
2. **Incorrect $N$-scaling of the noise and variance terms**: Under $\aleph^2$-normalization (`bare_jrnl.tex:1512`), the beamforming uncertainty and zero-mean MUI variance terms (`Eqs. (26)–(28)`, `bare_jrnl.tex:1541–1557`) scale as $O(N) / \aleph^2 = O(1/N)$, and the noise term $(\mu P)^{-1}/\aleph^2$ scales as $O(1/N^2)$ (`Papers.arxiv_2604_06657.powerNorm_eq_closedForm`). However, `Eq. (15)` keeps $\aleph$ in the numerator while placing $\aleph / P$ inside the denominator trace and failing to cancel the factor $1/\aleph$ against the variance terms (`deSinrFormula_eq_scalar`), producing a bounded $O(1)$ expression even when the true UatF SINR grows unboundedly as $\Theta(N)$. (In addition, `bare_jrnl.tex:923` omits the user subscript on $\mathbf{D}$, writing $\mathbf{D} = \operatorname{diag}(d_1 \mathbf{I}_N, \dots, d_M \mathbf{I}_N)$ rather than $\mathbf{D}_i$; even in the single-user case $K = 1$ where $\mathbf{D}_i = \mathbf{D}_k$ unconditionally, the scaling error persists.)

### Formal refutations (standard Lean axioms)

In `Papers/arxiv_2604_06657/Lemma3Disproof.lean`, `uatfSinr - deSinrFormula` is proved **not** to tend to $0$ as $N \to \infty$ (with fixed $M = 1$, bounded path loss $l_{mi} = \min(1, \|y_i - x_m\|^{-\alpha})$, $\alpha = 3 > 2$, $P = 1$, $\rho_{\mathrm{tr}} = 1$, unit-norm pilots):

- `Papers.arxiv_2604_06657.lemma3_false_pilot_contamination`: $K = 2$, $\tau_{\mathrm{tr}} = 1$, shared pilot $\psi_0 = \psi_1 = 1$, $y_0 = (1, 0)$, $y_1 = (2, 0)$ (so $l_{00} = 1$, $l_{01} = 1/8$). As $N \to \infty$, `uatfSinr → 1/64` whereas `deSinrFormula → 8/1105`, so their difference does not converge to $0$.
- `Papers.arxiv_2604_06657.lemma3_false_single_user`: $K = 1$, $\tau_{\mathrm{tr}} = 1$, $\psi_0 = 1$ (zero pilot contamination and no $\mathbf{D}_i$ index ambiguity). Here `uatfSinr = N^2 / (2N + 2) → ∞`, while `deSinrFormula ≤ 1` for all $N \ge 1$.
- `Papers.arxiv_2604_06657.lemma3_false_orthogonal_pilots`: $K = 2$, $\tau_{\mathrm{tr}} = 2$, orthonormal pilots $\psi_0 = (1,0)$, $\psi_1 = (0,1)$, $y_0 = (1, 0)$, $y_1 = (2, 0)$. Again there is no pilot contamination, `uatfSinr → ∞`, and `deSinrFormula ≤ 1` for all $N \ge 1$.

---

### 2. Theorem 2 (`bare_jrnl.tex:1006`, `Eqs. (16)–(17)`; Appendix D, `bare_jrnl.tex:1561`, `arXiv:2604.06657v1`)

### Statement discrepancy

For a pilot-contaminated CF-mMIMO coexistence network with independent homogeneous PPPs $\Phi_c$ (intensity $\lambda_c = \beta\lambda$) and $\Phi_u$ (intensity $\lambda_u$), `Theorem 2` (`bare_jrnl.tex:1009–1016`, `Eq. (16)` and `Eq. (17)`) claims

$$\mathbb{P}_{\mathrm{cv}}^{\mathrm{c}}(\gamma_{\mathrm{th}}) \ge 1 - \left(1 - e^{-\eta_c \gamma_{\mathrm{th}} \psi(\tilde{\aleph})}\right)^{\tilde{\aleph}},$$

where $\tilde{\aleph} = \mathbb{E}[\aleph]$, $\eta_c = \tilde{\aleph}(\tilde{\aleph}!)^{-1/\tilde{\aleph}}$, and

$$\psi(\tilde{\aleph}) = \frac{\lambda_u}{\lambda_c \tau_{\mathrm{tr}}}\left(\lambda_u + \frac{\alpha - 2}{\alpha\pi \rho_{\mathrm{tr}}}\right)\left(1 + \frac{(\alpha - 1)\tilde{\aleph}}{(\alpha - 2)P}\right) - 1.$$

Appendix D (`bare_jrnl.tex:1561–1641`, `Eqs. (29)–(40)`) contains multiple compounding errors that render this lower bound false:

1. **Reversal of Alzer's 1997 incomplete Gamma inequality (`bare_jrnl.tex:1573`)**: With shaping scale $s_n = (n!)^{-1/n}$ (`Real.alzerScale n`, so $\eta_c = n s_n$), Alzer's theorem gives an **upper** bound on the regularized upper incomplete Gamma CCDF $Q(n, x) \le 1 - (1 - e^{-s_n x})^n$ for $x \ge 0$, $n \ge 1$ (`Papers.arxiv_2604_06657.alzer_ccdf_upper_bound_opposite_direction`). Appendix D step (b) uses this upper bound in reverse as a lower bound.
2. **Dimensional mismatch and unnormalized $\mathbb{R}^2$ integral in `Eq. (37)` (`bare_jrnl.tex:1628`)**: Appendix D sets $\mathbb{E}[l_{mi}^v] = 2\pi\left(\int_0^1 y\,\mathrm{d}y + \int_1^\infty y^{-v\alpha+1}\,\mathrm{d}y\right) = \frac{v\alpha\pi}{v\alpha-2}$, integrating Lebesgue measure over all of $\mathbb{R}^2$ without normalizing by any spatial domain area (giving units of area) and substituting the reciprocal into Jensen's inequality $\mathbb{E}[l_{mi}^{-v}] \ge 1/\mathbb{E}[l_{mi}^v]$ (`Eq. (36)`, `bare_jrnl.tex:1622`). This produces the dimensionally inconsistent factor $\lambda_u + \frac{\alpha - 2}{\alpha \pi \rho_{\mathrm{tr}}}$ in $\psi(\tilde{\aleph})$, and allows $\psi(\tilde{\aleph}) < 0$ in valid regimes where $\lambda_c \tau_{\mathrm{tr}}$ is sufficiently large relative to $\lambda_u$.
3. **Dependence on refuted `Lemma 3` and non-integer $\tilde{\aleph}$ (`bare_jrnl.tex:1562–1575`)**: Appendix D substitutes `Lemma 3` (`Eq. (29)`, `bare_jrnl.tex:1565`) in step (a) and expands $(\cdot)^{\tilde{\aleph}}$ via a finite binomial sum $\sum_{n=1}^{\tilde{\aleph}}\binom{\tilde{\aleph}}{n}$ (`Eq. (30)`, `bare_jrnl.tex:1575`) even though $\tilde{\aleph} = \mathbb{E}[M] N$ is a continuous real expectation rather than an integer in general.

Whenever $\psi(\tilde{\aleph}) < 0$ and $\tilde{\aleph}$ is an odd integer, $1 - e^{-\eta_c \gamma_{\mathrm{th}} \psi(\tilde{\aleph})} < 0$, so its $\tilde{\aleph}$-th power is negative and the claimed lower bound strictly exceeds $1$ — contradicting $\mathbb{P}_{\mathrm{cv}}^{\mathrm{c}}(\gamma_{\mathrm{th}}) \le 1$ on **every** probability space.

### Formal refutations and standing-hypothesis non-vacuity (standard Lean axioms)

In `Papers/arxiv_2604_06657/Theorem2Disproof.lean`:

- `Papers.arxiv_2604_06657.one_lt_theorem2CoverageLowerBound_witness`: For the concrete valid regime $\lambda = 20, \beta = 1/2, \lambda_s = 10, \lambda_c = 10, \lambda_u = 1, \tau_{\mathrm{tr}} = 10, \alpha = 3 > 2, \rho_{\mathrm{tr}} = 10, P = 10, \tilde{\aleph} = 3, \gamma_{\mathrm{th}} = 1$, proves `psiCoverage < -1/2 < 0` and hence `1 < theorem2CoverageLowerBound 1 10 10 3 10 10 3 1`.
- `Papers.arxiv_2604_06657.theorem2_coverage_lower_bound_false`: For any probability space `(Ω, P_net)` and any SINR function `γ_k : Ω → ℝ`, proves `commCoverageProb P_net γ_k 1 < theorem2CoverageLowerBound 1 10 10 3 10 10 3 1`.
- `Papers.arxiv_2604_06657.alzer_ccdf_upper_bound_opposite_direction`: Formal statement of Alzer's upper bound showing the opposite inequality direction to Appendix D step (b).
- `Papers.arxiv_2604_06657.theorem2_standing_hypotheses_nonvacuous`: Jointly inhabits all Section II, V, and VI standing hypotheses on a genuine 2D PPP coexistence space constructed via location-dependent marked Poisson thinning (`Φ_m` of intensity $\lambda = 20$ on $\mathbb{R}^2 \times [0,1]$, independent thinned `Φ_s` of intensity $10$ and `Φ_c` of intensity $10$, independent user PPP `Φ_u` of intensity $1$, cooperative disk $S$ of area $1/10$ with $N = 3$ antennas per AP so $\mathbb{E}[\Phi_c(S) \cdot N] = 3$), with a non-degenerate measurable SINR `γ_k` satisfying `0 < commCoverageProb P_net γ_k 1 < 1` and strictly violating `Theorem 2`.

---

### 3. Omitted Strictly Dependent Downstream Expressions

Because `Theorem 2` (`Eqs. (16)–(17)`) is irreparably false and $\psi(\tilde{\aleph})$ can be negative in valid parameter regimes, the following downstream expressions that explicitly substitute `Theorem 2` (`Eqs. (16)–(17)` and its bound PDF) are not formalized (with zero conditional wrappers):

1. **`Eq. (18)` (`bare_jrnl.tex:1047`)**: Integrates the conditional service MGF against the density obtained by differentiating the invalid lower bound of `Theorem 2`. (In addition, `bare_jrnl.tex:1040,1046` normalizes the integral by $\mathbb{P}_{\mathrm{cv}}^{\mathrm{c}}(\gamma_{\mathrm{th}})$ rather than the bound normalization $1 - (1 - e^{-\eta_c \gamma_{\mathrm{th}} \psi(\tilde{\aleph})})^{\tilde{\aleph}}$.) Note that the general stochastic-dominance comparison principle (`Remark 1`, `bare_jrnl.tex:1051`) is itself sound and IS formalized unconditionally in `Papers.arxiv_2604_06657.condServiceMgf_fbc_integral_le` (`FbcService.lean`).
2. **`Eq. (19)` (`bare_jrnl.tex:1094`)**: Substitutes `Eq. (18)` into `Lemma 2`.
3. **`Theorem 3` (`Eq. (20)`, `bare_jrnl.tex:1115`)**: Defines the network-wide PAVP upper bound $\Upsilon_{\mathrm{nw}} = 1 - \mathbb{P}_{\mathrm{cv}}^{\mathrm{c}} \cdot (1 - \Upsilon)$ explicitly using $\mathbb{P}_{\mathrm{cv}}^{\mathrm{c}}$ from `Theorem 2` (`Eq. (16)`) and $\Upsilon$ from `Eq. (19)`.
4. **Surrogate optimization $\tilde{\mathcal{P}}$ (`bare_jrnl.tex:1124`)**: Minimizes $\Upsilon_{\mathrm{nw}}(\beta)$ from `Theorem 3` over $0 \le \beta \le 1$. (The sensing-only disappearance limit as $\beta \to 1$ from Sec. VII-B item 2 depends only on `Theorem 1` and IS formalized in `Papers.arxiv_2604_06657.networkSensingCoverageProb_tendsto_zero_of_beta_one` in `SensingCoverage.lean`.)
