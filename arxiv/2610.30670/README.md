# Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical Channel Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, analytical results, optimization
algorithms, and appendices of `arXiv:2610.30670v1` (`PASS_two_timescale.tex`).

## Source & Attribution

- **Title**: *Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical Channel Information*
- **Author(s)**: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui Zhang
- **Copyright**: Copyright © 2026 Jingze Ding, Zijian Zhou, Bingli Jiao, Rui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30670 (`arXiv:2610.30670v1`); DOI: https://doi.org/10.1109/TCOMM.2026.3745140; arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean 4 proofs compile with zero `sorry`s strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), without introducing any additional axioms or
external-theorem postulates.

- **Covered analytical and algorithmic content (Sections II–IV and Appendices A–B)**:
  - **System, channel, and signal model (Section II, Eqs. 1–12d)**: 3D PASS geometry on
    `EuclideanSpace ℝ (Fin 3)`, dielectric waveguide propagation, Rician multi-path LoS/NLoS model
    (Eqs. 8c–8d), concrete `Measure.pi` probability space realizing `RicianChannelLaw` with
    Gaussian NLoS second-moment and expected channel-power identities, receive SINR, achievable
    rates, and Problems (12a)–(12d) formulations.
  - **Single-user system and Algorithm 1 (Section III, Eqs. 13–34)**: MRT beamforming optimality
    (Eq. 13), ergodic rate vs. ergodic channel gain formulation (Eq. 14) and closed-form
    large-timescale positions `x_n^∘` (Eq. 15) together with positive scope theorems (`L_n = 1`,
    `D_n = 0`) and counterexamples outside those regimes, cosine-sum channel gain expansion
    (Eqs. 16–17f), one-path degeneracy (Eq. 18), two-path derivative/unimodality analysis
    (Eqs. 19–28, with an erratum repair for Eq. 26), multi-path periodicity via Dirichlet
    polynomials and quantized AoD minimal period reduction (Eqs. 29–32), and parallel grid
    search `singleUserAlg1` (Eqs. 33–34, Algorithm 1).
  - **Multi-user upper bound and single-path orthogonality (Section IV-A and Appendix A, Eqs. 35–41, 55–56)**:
    per-user SINR and `L^1` channel gain upper bounds with equality characterizations, max-min rate
    upper bound `R_ub` with equalizing power allocation, fractional-wavelength single-path channel
    orthogonality characterization, and an `N = 1, K = 2` witness showing the Eq. (41) locus can
    be empty.
  - **Multi-user ZF optimization and Algorithm 2 (Section IV-B and Appendix B, Eqs. 42–54, 57–61)**:
    normalized ZF beamforming (Eq. 42), equal-rate collapse (Eqs. 43–44), statistical-CSI surrogate
    problem (Eqs. 45–48), Sherman–Morrison rank-one coordinate updates and alternating sweeps with
    finite termination (Eqs. 49–51), box projection via `metricProj` (Eqs. 52–53), repaired boundary
    Armijo backtracking with global finite termination (repairing Eq. 54, with a genuine PASS
    `Robj` boundary counterexample in `MultiUserAlg2Counterexample`), exact closed-form ZF rate
    gradient via Wirtinger/Fréchet calculus (Eqs. 57–61, repairing Eq. 58), Algorithm 2 line-17
    stopping loop termination, end-to-end `alg2` linkage (`MultiUserAlg2`), and joint Table I
    physical-scale witnesses (`MultiUserAlg2Witness`).

- **Modeling scope and non-theorem sections**:
  - Section IV-B-1 introduces $\bar{R}(\mathbf{x}^\circ)$ (Eqs. 45–48) as a low-complexity
    statistical-CSI surrogate replacing $\mathbb{E}[\max_{\mathbf{x}} R(\mathbf{x})]$; the
    formalization proves the exact algebraic and algorithmic properties of the resulting surrogate
    problem and Sherman–Morrison alternating search (Eqs. 49–51).
  - Section V (*Simulation Results*, Table I and Figures 3–9) presents numerical Monte Carlo
    simulations and empirical plots rather than mathematical claims, so simulation runs are
    outside the theorem-proving scope; non-degenerate intended-domain witnesses at Table I
    physical scales are verified throughout.
  - Five compiled statement discrepancies identified during formalization (Eqs. 14, 15, 26, 54,
    and 58) are documented with machine-checked counterexamples and positive scope / sharp
    repaired theorems in [Formalization Notes](#formalization-notes).
  - Tacit regularity conditions made explicit in theorem signatures include positive transverse
    PA-to-user distance for path-loss monotonicity, $2 \le L_{k,n}$ for NLoS path variances in
    Eqs. (8c)–(8d), non-canceling or distinct-frequency path contributions for the necessity
    direction of Eq. (30), $Q_n \ge 2$ and $\tilde{Q}_n \ge 2$ for grid membership, and Gram
    positive definiteness (`(zfGram _).PosDef`) for ZF beamforming and differentiability.

## Module Map

All modules live under `namespace Papers.arxiv_2610_30670` and are re-exported by
[`Papers/arxiv-2610.30670.lean`](Papers/arxiv_2610_30670/):

| Module | Source correspondence | Main contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2610_30670/Defs.lean) | Section II, Eqs. (1)–(12d) | `PassGeometry`, `ChannelParams`, `PathRealization`, `IsLoSConsistent`, `RicianChannelLaw`, channels, SINR, rates |
| [`SingleUser.lean`](Papers/arxiv_2610_30670/SingleUser.lean) | Section III, Eqs. (13)–(18), (33)–(34), Alg. 1 | `singleUserMRT`, `singleUserLargeOpt`, `channelGain_eq_cos_sum`, `channelGain_onePath`, `parallelSearchSmallPos`, `singleUserAlg1` |
| [`SingleUserTwoPath.lean`](Papers/arxiv_2610_30670/SingleUserTwoPath.lean) | Section III-A-2, Eqs. (19)–(28) | `twoPathGain`, `hasDerivAt_twoPathGain`, `twoPath_maximizer_of_conds`, `twoPath_xe_bounds_of_leftInc`, `exists_twoPath_neg_maximizer_violating_nonneg` |
| [`SingleUserMultiPath.lean`](Papers/arxiv_2610_30670/SingleUserMultiPath.lean) | Section III-A-3, Eqs. (29)–(32) | `multiPathGain_periodic_iff_int_ratio`, `quantizedPeriod`, `reducedSmallRegion`, `exists_maximizer_in_reducedSmallRegion`, `exists_quantized_multiPath_witness` |
| [`StatisticalChannel.lean`](Papers/arxiv_2610_30670/StatisticalChannel.lean) | Section II Eqs. (8c)–(8d), (12a)–(12d); Sec. III Eqs. (14)–(15) | `ricianMeasure`, `ricianChannelRV_hasLaw`, `integral_sum_pathResp_normSq`, `problem12Opt`, `problem14Opt`, `problem14Opt_eq_of_onePath`, `problem12Opt_eq_of_onePath`, `problem14Opt_eq_of_zeroSmallLength` |
| [`SingleUserErgodic.lean`](Papers/arxiv_2610_30670/SingleUserErgodic.lean) | Section II Eq. (12); Section III Eq. (14) | `exists_eq14_strict_jensen_counterexample`, `exists_eq14_argmax_reversal_counterexample` |
| [`SingleUserLargeOptCounterexample.lean`](Papers/arxiv_2610_30670/SingleUserLargeOptCounterexample.lean) | Section II Eq. (12); Section III Eqs. (14)–(15) | `exists_eq15_counterexample` (`(7, 24, 25)` right-triangle counterexample for `problem14Opt` and `problem12Opt`) |
| [`MultiUserUpperBound.lean`](Papers/arxiv_2610_30670/MultiUserUpperBound.lean) | Section IV-A, App. A, Eqs. (35)–(41), (55)–(56) | `sinr_le_mrt_bound`, `userChannel_normSq_le`, `rateUpperBound`, `minAchievableRate_le_rateUpperBound`, `singlePath_orthogonal_iff`, `sampleUpperBound_joint_witness` |
| [`MultiUserZFAndSearch.lean`](Papers/arxiv_2610_30670/MultiUserZFAndSearch.lean) | Section IV-B-1, Alg. 2 (1–5), Eqs. (42)–(51) | `zfBeamformer`, `minAchievableRate_zfBeamformer`, `zfGram_statChannelMatrix_inv_eq_sherman`, `largeScaleUpdate`, `alg2LargeLoop`, `alg2LargeLoop_terminates` |
| [`MultiUserPGA.lean`](Papers/arxiv_2610_30670/MultiUserPGA.lean) | Section IV-B-2, Alg. 2 (6–19), Eqs. (52)–(54) | `smallFeasibleBox`, `boxProj_eq_metricProj`, `repairedArmijoAscentCond`, `exists_repairedArmijoAscent`, `repairedAlg2Iterate_strict_asc` |
| [`MultiUserGradient.lean`](Papers/arxiv_2610_30670/MultiUserGradient.lean) | App. B, Eqs. (57)–(61) | `dChannelMatrix`, `dZfGram_apply_eq_block`, `zfRatePartial`, `hasDerivAt_zfRate_coord`, `hasFDerivAt_zfRate_euclidean`, `exists_conjTranspose_erratum_counterexample` |
| [`MultiUserAlg2.lean`](Papers/arxiv_2610_30670/MultiUserAlg2.lean) | Section IV-B-2, Alg. 2 (6–20), Eq. (54) | `alg2SmallIterate`, `alg2SmallLoop`, `alg2SmallLoop_terminates`, `alg2`, `alg2_end_to_end`, `alg2_terminates` |
| [`MultiUserAlg2Counterexample.lean`](Papers/arxiv_2610_30670/MultiUserAlg2Counterexample.lean) | Section IV-B-2, Alg. 2 (13–16), Eq. (54) | `exists_Robj_boundary_armijo_counterexample` (`2 × 2` PASS `Robj` boundary counterexample) |
| [`MultiUserAlg2Witness.lean`](Papers/arxiv_2610_30670/MultiUserAlg2Witness.lean) | Section IV-B, Table I, Alg. 2 | `exists_alg2_smallIterate_joint_witness` (`3 × 2`, `L = 4` Table I physical-scale witness) |

## Formalization Notes

This document records compiled mathematical discrepancies identified in
`PASS_two_timescale.tex` (`arXiv:2610.30670v1`) during the Lean 4
formalization, together with machine-checked counterexamples satisfying the paper's standing
assumptions and sharp positive-scope or repaired theorems proved under standard Lean axioms.

### 1. Ergodic Rate vs. Ergodic Channel Gain Reformulation (`Section III, Eq. (14)`)

- **Compiled source location**: `PASS_two_timescale.tex`, Section II, Eqs. (12a)–(12d)
  (`\label{max1}`), and Section III, Eq. (14) (`\label{max2}`).
- **Source statement**: In the single-user (`K = 1`) case with MRT beamforming (Eq. 13), the paper
  replaces Problem (12)'s objective
  $$\mathbb{E}\!\left[\log_2\!\left(1 + \frac{P}{\sigma^2} \max_{\mathbf{x}} \|\mathbf{h}(\mathbf{x})\|_2^2\right)\right]$$
  with maximizing the expected instantaneous maximum channel gain
  $$\max_{\mathbf{x}^\circ} \; \mathbb{E}\!\left[\max_{\mathbf{x}} \|\mathbf{h}(\mathbf{x})\|_2^2\right]$$
  in Eq. (14).
- **Discrepancy**: Because $\log_2(1 + \cdot)$ is strictly concave and non-linear, swapping
  expectation and logarithm produces a strict Jensen gap whenever the inner maximum gain is
  non-degenerate, and can even reverse the ranking of two feasible large-timescale positions
  $\mathbf{x}_1^\circ, \mathbf{x}_2^\circ$ even when small-scale movement is absent ($D_n = 0$).
- **Machine-checked counterexamples and positive scope** ([`SingleUserErgodic.lean`](Papers/arxiv_2610_30670/SingleUserErgodic.lean),
  [`StatisticalChannel.lean`](Papers/arxiv_2610_30670/StatisticalChannel.lean)):
  - Strict Jensen gap: `exists_eq14_strict_jensen_counterexample` constructs a valid
    `N = 1, K = 1, L = 2, D = 0` configuration (`P = σ² = 1`) where both the pointwise objective
    at `singleUserLargeOpt g` and the global optimum satisfy
    `problem12Opt p g P σsq < Real.logb 2 (1 + P * problem14Opt p g / σsq)`.
  - Argmax reversal: `exists_eq14_argmax_reversal_counterexample` constructs a valid
    `N = 2, K = 1, L = 2, D = 0` configuration (`P = 1000, σ² = 1`) with
    $\mathbf{x}_1^\circ = [50, 0]^T$ and $\mathbf{x}_2^\circ = [0, 50]^T$ such that
    $\mathbf{x}_1^\circ$ strictly outperforms $\mathbf{x}_2^\circ$ in Problem (14)'s
    `ergodicSingleUserMaxGain` while $\mathbf{x}_2^\circ$ strictly outperforms $\mathbf{x}_1^\circ$
    in Problem (12)'s `ergodicMaxMinRate`.
  - Positive scope: `problem12Opt_eq_of_onePath` and
    `problem12Opt_eq_logb_problem14Opt_of_onePath` in [`StatisticalChannel.lean`](Papers/arxiv_2610_30670/StatisticalChannel.lean)
    prove that Eq. (14) holds identically in the deterministic one-path (`∀ n, L_n = 1`) regime.

### 2. Closed-Form Optimal Large-Timescale Position (`Section III, Eq. (15)`)

- **Compiled source location**: `PASS_two_timescale.tex`, Section III, Eq. (15)
  (`\label{large_optimal}`).
- **Source statement**: For single-user two-timescale optimization, Eq. (15) asserts that the
  optimal large-timescale PA positions are given in closed form by
  $$x_n^\circ = \min\!\left(\max\!\left(X_1, \frac{D_n}{2}\right),\, S_x - \frac{D_n}{2}\right).$$
- **Discrepancy**: While `singleUserLargeOpt g` minimizes the PA-to-user distance $d_n(x_n^\circ)$
  and maximizes the zero-small-length expected base power $\mathbb{E}[\|\mathbf{h}(\mathbf{x}^\circ)\|_2^2]$,
  when $D_n > 0$ and $L_{1,n} \ge 2$, small-scale optimization $\max_{\mathbf{x}} \|\mathbf{h}(\mathbf{x})\|_2^2$
  exploits the constructive-interference variation over $x_n \in [x_n^\circ - D_n/2, x_n^\circ + D_n/2]$.
  At the broadside position $x_n^\circ = X_1$ ($\cos \theta_n^{\mathrm{LoS}} = 0$), the expected
  virtual-AoD separation between the LoS and NLoS paths is smaller than at an off-broadside
  position, whose larger small-scale constructive-interference gain can outweigh the path-loss
  penalty for small path-loss exponent $\alpha$.
- **Machine-checked counterexample and positive scope** ([`SingleUserLargeOptCounterexample.lean`](Papers/arxiv_2610_30670/SingleUserLargeOptCounterexample.lean),
  [`StatisticalChannel.lean`](Papers/arxiv_2610_30670/StatisticalChannel.lean)):
  - Counterexample: `exists_eq15_counterexample` constructs a valid
    `N = 1, K = 1, L = 2, D = 1/100 > 0` configuration on a `(7, 24, 25)` right triangle (`P = 1`,
    `σ² = 20000`, `α = 1/100000`) where `xAlt = ![26]` strictly outperforms
    `singleUserLargeOpt g = ![50]` in both `ergodicSingleUserMaxGain` (hence strictly below
    `problem14Opt`) and `ergodicMaxMinRate` (hence strictly below `problem12Opt`).
  - Positive scope: `problem14Opt_eq_of_onePath` and `problem12Opt_eq_of_onePath` prove Eq. (15)
    when `∀ n, L_n = 1`, and `problem14Opt_eq_of_zeroSmallLength` proves Eq. (15) for Problem (14)
    whenever small-scale refinement is absent (`∀ n, D_n = 0`).

### 3. Two-Path Maximizer Lower Bound (`Section III-A-2, Eq. (26)`)

- **Compiled source location**: `PASS_two_timescale.tex`, Section III-A-2 (*Two-Path Case*),
  Eq. (26) (`\label{range2}`).
- **Source statement**: For a two-path (`L_n = 2`) maximizer $x_n^{\mathrm{e}} \in [-D_n/2, D_n/2]$
  of $G_n^{L_n = 2}(\tilde{x}_n)$ satisfying Eq. (25) (`\label{ine2}`), the paper writes
  $$0 \le x_n^{\mathrm{e}} \le \min\left(-\frac{D_n}{2} + \frac{\lambda}{2|\vartheta_n^{1,2}|},\, \frac{D_n}{2}\right).$$
- **Discrepancy**: Eq. (25) guarantees monotonicity on $[-D_n/2, x_n^{\mathrm{e}}]$, which bounds
  the distance $x_n^{\mathrm{e}} - (-D_n/2)$ from the left endpoint by $\lambda / (2|\vartheta_n^{1,2}|)$,
  not the sign of $x_n^{\mathrm{e}}$. Because the phase offset $\angle b_n^{1,2}$ shifts the cosine
  peak arbitrarily across $[-D_n/2, D_n/2]$, the global maximizer $x_n^{\mathrm{e}}$ can be strictly
  negative even when all geometry, channel-parameter, LoS-consistency, Eq. (22), and Eq. (25)
  conditions hold.
- **Machine-checked counterexample and sharp repair** ([`SingleUserTwoPath.lean`](Papers/arxiv_2610_30670/SingleUserTwoPath.lean)):
  - Counterexample: `exists_twoPath_neg_maximizer_violating_nonneg` constructs a valid
    `N = 1, K = 1, L = 2` LoS-consistent configuration with $x_0^{\mathrm{e}} = -1/8 < 0$ as the
    strict global maximizer on $[-D_0/2, D_0/2] = [-1/4, 1/4]$ satisfying both `TwoPathRightDecCond`
    (Eq. 22) and `TwoPathLeftIncCond` (Eq. 25).
  - Sharp repair: `twoPath_xe_bounds_of_leftInc` proves
    $$-\frac{D_n}{2} \le x_n^{\mathrm{e}} \le \min\left(-\frac{D_n}{2} + \frac{\lambda}{2|\vartheta_n^{1,2}|},\, \frac{D_n}{2}\right),$$
    and `twoPath_smallLength_le_period` verifies that Eq. (27) ($D_n \le \lambda/|\vartheta_n^{1,2}|$)
    follows unchanged from Eq. (23) and the repaired bound.

### 4. Boundary Armijo Condition in Projected Gradient Ascent (`Section IV-B-2, Eq. (54)`)

- **Compiled source location**: `PASS_two_timescale.tex`, Section IV-B-2 (*Small-Timescale PA Position Optimization*),
  Eq. (54) (`\label{condition}`), and Algorithm 2 (`\label{alg2}`), lines 13–16.
- **Source statement**: With projected gradient update $\mathbf{x}^{(t)} = \mathcal{P}(\mathbf{x}^{(t-1)} + \varpi^{(t)} \nabla_{\mathbf{x}} R(\mathbf{x}^{(t-1)}))$
  onto the box $\prod_n [x_n^\circ - D_n/2, x_n^\circ + D_n/2]$, backtracking line search shrinks
  $\varpi^{(t)} \leftarrow \delta \varpi^{(t)}$ until
  $$R(\mathbf{x}^{(t)}) \ge R(\mathbf{x}^{(t-1)}) + \xi \varpi^{(t)} \|\nabla_{\mathbf{x}} R(\mathbf{x}^{(t-1)})\|_2^2, \qquad \xi \in (0, 1).$$
- **Discrepancy**: At a non-stationary boundary point $\mathbf{x}^{(t-1)}$ where a coordinate sits
  at an upper or lower box bound and the corresponding gradient entry points strictly outward, the
  box projection $\mathcal{P}$ clamps that component so $\|\mathcal{P}(\mathbf{x} + \varpi \nabla R) - \mathbf{x}\|$
  grows strictly slower than $\varpi \|\nabla R\|_2$. Consequently, the sufficient-ascent term
  $\xi \varpi \|\nabla R\|_2^2$ exceeds the achievable increase $R(\mathbf{x}^{(t)}) - R(\mathbf{x}^{(t-1)})$
  for every step size $\varpi > 0$, causing the backtracking loop to fail to terminate.
- **Machine-checked counterexample and sharp repair** ([`MultiUserAlg2Counterexample.lean`](Papers/arxiv_2610_30670/MultiUserAlg2Counterexample.lean),
  [`MultiUserPGA.lean`](Papers/arxiv_2610_30670/MultiUserPGA.lean), [`MultiUserAlg2.lean`](Papers/arxiv_2610_30670/MultiUserAlg2.lean)):
  - Counterexample: `exists_Robj_boundary_armijo_counterexample` constructs a valid
    `N = 2, K = 2, L = 2` LoS-consistent PASS configuration with positive-definite Gram matrix
    `Z(x)` at the non-stationary boundary point `x = ![20 + 1/2, 20]` of `smallFeasibleBox`, with
    $\xi = 1/10 \in (0, 1)$, yet `armijoAscentCond` (Eq. 54) on `Robj` fails for every $\varpi > 0$.
  - Sharp repair: `repairedArmijoAscentCond` replaces the unconstrained term
    $\varpi \|\nabla_{\mathbf{x}} R(\mathbf{x})\|_2^2$ with the feasible directional inner product
    $\langle \nabla_{\mathbf{x}} R(\mathbf{x}), \mathcal{P}(\mathbf{x} + \varpi \nabla_{\mathbf{x}} R(\mathbf{x})) - \mathbf{x} \rangle$.
    It coincides with Eq. (54) at every interior step (`repairedArmijoAscentCond_iff_armijoAscentCond_of_mem`),
    succeeds in finitely many backtracking steps on the boundary counterexample
    (`exists_Robj_boundary_armijo_counterexample`), and guarantees global finite termination and
    strict objective ascent at every non-stationary feasible point (`exists_repairedArmijoAscent`,
    `repairedAlg2Iterate_strict_asc`, `alg2SmallLoop_terminates`, and `alg2_terminates`).

### 5. Conjugate Inverse in Closed-Form ZF Rate Derivative (`Appendix B, Eq. (58)`)

- **Compiled source location**: `PASS_two_timescale.tex`, Appendix B (*Derivation of Gradient $\nabla_{\mathbf{x}} R(\mathbf{x})$*, `\label{appendixB}`), Eq. (58).
- **Source statement**: For $\mathbf{Z}(\mathbf{x}) = \mathbf{H}(\mathbf{x})^H \mathbf{H}(\mathbf{x}) \in \mathbb{C}^{K \times K}$,
  Eq. (58) writes the trace factor in $\partial R(\mathbf{x}) / \partial x_n$ as
  $$\mathrm{tr}\!\left((\mathbf{Z}(\mathbf{x})^*)^{-1} \frac{\partial \mathbf{Z}(\mathbf{x})}{\partial x_n} (\mathbf{Z}(\mathbf{x})^*)^{-1}\right).$$
- **Discrepancy**: Because $\partial(\mathbf{Z}^{-1})/\partial x_n = -\mathbf{Z}^{-1} (\partial \mathbf{Z}/\partial x_n) \mathbf{Z}^{-1}$
  for complex matrices, the exact derivative uses $\mathbf{Z}(\mathbf{x})^{-1}$ rather than the
  entrywise conjugate inverse $(\mathbf{Z}(\mathbf{x})^*)^{-1} = (\mathbf{Z}(\mathbf{x})^T)^{-1}$.
  Since $\mathbf{Z}(\mathbf{x})$ is complex Hermitian rather than real symmetric,
  $(\mathbf{Z}^*)^{-1} \ne \mathbf{Z}^{-1}$ whenever $\mathbf{Z}(\mathbf{x})$ has non-real off-diagonal
  entries, and the trace with $(\mathbf{Z}^*)^{-1}$ can even have the opposite sign of the true
  partial derivative.
- **Machine-checked counterexample and sharp repair** ([`MultiUserGradient.lean`](Papers/arxiv_2610_30670/MultiUserGradient.lean)):
  - Counterexample: `exists_conjTranspose_erratum_counterexample` constructs a non-degenerate
    `N = 2, K = 2` multi-path (`2 ≤ L_{k,n}`) LoS-consistent PASS configuration with valid geometry,
    valid channel parameters, feasible positions, and positive-definite Gram matrix $\mathbf{Z}$
    where $\mathrm{Re}\,\mathrm{tr}((\mathbf{Z}^*)^{-1} (\partial_{x_0}\mathbf{Z}) (\mathbf{Z}^*)^{-1}) = -7\pi/375$
    whereas the true trace is $+7\pi/375$, so Eq. (58) gives the negated partial derivative.
  - Sharp repair: `zfRatePartial` uses $\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}(\mathbf{x})^{-1} (\partial_{x_n}\mathbf{Z}(\mathbf{x})) \mathbf{Z}(\mathbf{x})^{-1})$,
    verified to equal the true coordinate partial derivative (`hasDerivAt_zfRate_coord`) and Euclidean
    gradient (`hasFDerivAt_zfRate_euclidean`) for every $\mathbf{x}$ with positive-definite Gram matrix.
