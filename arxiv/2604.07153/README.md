# Non-Asymptotic Two-Sample Kernel Testing with the Spectrally Truncated Normalized MMD

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, and proofs from `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`). All formalized theorems and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Non-asymptotic two-sample kernel testing with the spectrally truncated normalized MMD*
- **Author(s)**: Perrine Lacroix, Bertrand Michel, Franck Picard, Vincent Rivoirard
- **Copyright**: Copyright © 2026 Perrine Lacroix, Bertrand Michel, Franck Picard, Vincent Rivoirard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07153 (`arXiv:2604.07153v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized scope**: Every theoretical definition, assumption, lemma, proposition, theorem, corollary, and proof across Sections 2–4 and Appendices A, B, C, and E of `arXiv:2604.07153v1`, all inside `namespace Papers.arxiv_2604_07153`.
- **Non-theorem sections**: Section 3.4's brief remark citing Lemma 1 of Laurent & Massart (2000) for $\chi^2(T)$ concentration is background heuristic motivation rather than an assumption or step of the proofs. Section 5 and Appendix D describe Monte Carlo and MNIST numerical experiments (`ktest` Python simulations) and contain no mathematical theorems.
- **Standalone sharp formulations**: In `the_theorem` (Theorem 1) and `bound_simple` (Corollary 2), global eigenvalue simplicity beyond $T$ is omitted because `(SP1)` already ensures strictly positive spectral gaps on $\{0, \dots, T-1\}$; [NonVacuityWitness.lean](Papers/arxiv_2604_07153/NonVacuityWitness.lean) verifies that all standing hypotheses—including global simplicity—hold jointly on a concrete non-degenerate 3-dimensional RKHS (`witness_the_theorem_hypotheses`, `witness_selectedTruncation_eq_two`). Companion formulations for exact diagonal supremum `kernelDiagSup`, continuous kernels on separable spaces, and ambient probability-space `iIndepFun` sample transport are also provided (`the_theorem_kernelDiagSup`, `the_theorem_of_continuous_scalarKernel`, `the_theorem_of_iIndepFun`, and their `bound_simple_*` counterparts).

## Canonical Shared Carriers

- Reproducing kernel Hilbert spaces & mean embeddings: `RKHS ℝ H Z ℝ` (`Mathlib.Analysis.InnerProductSpace.Reproducing`), `RKHS.featureMap`, `RKHS.meanEmbedding`, `RKHS.mmd` (`PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding`), and `MeasureTheory.SignedMeasure.IsCharacteristicKernel` (`PaperLib.Analysis.PositiveDefinite.CharacteristicKernel`)
- Hilbert–Schmidt operators & outer products: `TauCeti.HilbertSchmidtOp ℝ H H` (`PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt`)
- Singular-value eigenvalues & compact spectral bases: `ContinuousLinearMap.singularValue` (`TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic`, `.Compact`, `.Schmidt`) and `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector` (`TauCeti.Analysis.InnerProductSpace.Spectrum`)
- Concentration & Rademacher symmetrization: `ProbabilityTheory.HasBoundedDifferences` (`PaperLib.Probability.Concentration.BoundedDifferences`), `ProbabilityTheory.HasSubgaussianMGF` (`Mathlib.Probability.Moments.SubGaussian`), and `TauCeti.Probability.rademacherMeasure` (`TauCeti.Probability.Distributions.Rademacher.Basic`)
- Chi-squared law and quantiles: `TauCeti.Probability.chiSquaredMeasure` and `chiSquaredMeasure_quantile_pos` (`PaperLib.Statistics.Asymptotic.SalicruTest`)

## Formalization Notes

All references below are to the compiled preprint `arXiv:2604.07153v1`. Six minor statement discrepancies are resolved with sharp repaired formulations, all downstream results proved, and compiling counterexamples on genuine RKHS and Hilbert–Schmidt carriers in [Counterexamples.lean](Papers/arxiv_2604_07153/Counterexamples.lean) and [CalibrationCounterexamples.lean](Papers/arxiv_2604_07153/CalibrationCounterexamples.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Boundary spectral half-gap $\Delta_T$ (Section 3, Corollary 16)

- **Source text**: Section 3 defines the boundary spectral half-gap at $t = T$ as $\Delta_T = \frac{1}{2}\min(\lambda_T, \lambda_{T-1} - \lambda_T)$ (omitting $\lambda_{T+1}$), while the proof of Corollary 16 relies on $\lambda_t - \lambda_{t+1} \ge 2\Delta_t$ for every $t \in \{1, \ldots, T\}$.
- **Counterexample (`Papers.arxiv_2604_07153.counterexample_literalBoundarySpectralGap`, [Counterexamples.lean](Papers/arxiv_2604_07153/Counterexamples.lean))**: In a 6-point antipodal RKHS in $\mathbb{R}^3$ ($M_k = 30$, $T = 2$) with population eigenvalues $(\lambda_1, \lambda_2, \lambda_3) = (10, 1, 99/100)$ and empirical eigenvalues $(\widehat{\lambda}_1, \widehat{\lambda}_2, \widehat{\lambda}_3) = (10, 1089/1000, 9/10)$ (simple positive spectra), the literal boundary gap gives $\Delta_2^{\mathrm{lit}} = 1/2$ and $\|\widehat{\Sigma} - \Sigma\|_{\mathrm{HS}} < \Delta_2^{\mathrm{lit}} / 2 = 1/4$, yet the second eigenprojection flips to an orthogonal coordinate vector so $\|\Pi_{f_2} - \Pi_{\widehat{f}_2}\|_{\mathrm{HS}} = \sqrt{2} > 2\|\widehat{\Sigma} - \Sigma\|_{\mathrm{HS}} / \Delta_2^{\mathrm{lit}}$.
- **Repair**: `spectralHalfGap` in [Defs.lean](Papers/arxiv_2604_07153/Defs.lean) uses the uniform two-sided definition $\frac{1}{2}\min(\lambda_t - \lambda_{t+1}, \lambda_{t-1} - \lambda_t)$ for $t \ge 1$ (`spectralHalfGapFromSeq`), while `literalBoundarySpectralGap` retains the literal Section 3 boundary formula for comparison.

### 2. Sign-cancellation step in Appendix B.1 (proof of Theorem 1)

- **Source text**: In the proof of Theorem 1 (Appendix B.1), one step factors the mean $\frac{1}{n}\sum_{i=1}^n W_i$ out of $-\frac{2}{n}\sum_{i=1}^n \langle s f_t - \widehat{f}_t, W_i \rangle_{\mathcal{H}} \langle s f_t, W_i \rangle_{\mathcal{H}}$, even though the scalar coefficients $\langle s f_t, W_i \rangle_{\mathcal{H}}$ vary in sign.
- **Counterexample (`Papers.arxiv_2604_07153.counterexample_minorangle_line754`, [Counterexamples.lean](Papers/arxiv_2604_07153/Counterexamples.lean))**: In the unit 2-point RKHS on `EuclideanSpace ℝ (Fin 2)` (`scaledFinRKHS 2 1`, $M_k = 1$, $n = 2$) with $X = (0, 1)$, $Y = (1, 0)$, unit vector $f = e_0$, and $\widehat{f} = \frac{3}{5}e_0 + \frac{4}{5}e_1$, we have $\sum_i W_i = 0$ (making the right-hand penalty $0$), while $\frac{1}{2}\sum_i \langle \widehat{f}, W_i \rangle^2 = 1/25 < 1 = \frac{1}{2}\sum_i \langle f, W_i \rangle^2$.
- **Repair**: `empiricalEigenvalue_ge_target_decomp` in [DeterministicBounds.lean](Papers/arxiv_2604_07153/DeterministicBounds.lean) proves the needed empirical projection lower bound via Cauchy–Schwarz and triangle bounds on the quadratic difference $\lvert \|u\|^2 - \|v\|^2 \rvert \le \|u - v\|(\|u\| + \|v\|)$ directly (`eigenvalue_ge_inner_sub_quad`), yielding the same leading-order control in `quantileTermK1`.

### 3. Omitted $M_k$ factor in Proposition 4 (Section 3.4 and Appendix C.2)

- **Source text**: Proposition 4 (eq. (9), Section 3.4) states that $\lambda_t \Delta_t \ge c_1 M_k^2 \sqrt{\delta/n}$ implies $\lambda_t \ge c_2 (\delta/n)^{1/4}$ with $c_2$ independent of $M_k, n, \lambda_{1:T}, \Delta_{1:T}$, reflecting Appendix C.2 where $M_k \gtrsim 1$ treats $M_k$ as order $1$.
- **Counterexamples (`Papers.arxiv_2604_07153.counterexample_prop1_asymptotic_regime`, `counterexample_prop1_log_regime`, `counterexample_prop1_eigenvalue_lower_bound_scale`, [Counterexamples.lean](Papers/arxiv_2604_07153/Counterexamples.lean))**: For any $c_1 \in \mathbb{R}$, $c_2 > 0$, $\delta_0 > 0$, and sequence $\delta(n) \ge \delta_0$ with $\delta(n)/n \to 0$ (including $\delta(n) = \log(n+2)$), there exist a fixed $n$-independent $M_k > 0$ on `EuclideanSpace ℝ (Fin 2)` (`scaledFinRKHS 2 Mk`) and $n$-varying two-point distributions $P_n = (1 - q_n)\delta_0 + q_n\delta_1$ satisfying `(A₂)`, `(A₃)`, `(SP1)`, `(SP2)`, and $\lambda_0(n) \Delta_0(n) \ge c_1 M_k^2 \sqrt{\delta(n)/n}$ for all large $n$, while $\lambda_0(n) < c_2 (\delta(n)/n)^{1/4}$.
- **Repair**: `prop1_forward_nonasymptotic`, `prop1_asymptotic_regime`, and `prop1_log_regime` in [AsymptoticsAndCalibration.lean](Papers/arxiv_2604_07153/AsymptoticsAndCalibration.lean) include the explicit $M_k$ scale factor in $\lambda_t \ge \sqrt{24\sqrt{2}}\, M_k (\delta/n)^{1/4}$ and allow $n$-varying probability measures $P_n$.

### 4. Proposition 5 ($c_4$ dependence on $T$, uniform eq. (12) for $n$-independent $\rho$) and Remark 6 (Section 4.2)

- **Source text**:
  1. Proposition 5, eq. (11) (Section 4.1) states $\lambda_t \Delta_t \ge c_4 M_k^2 / \sqrt{n}$ for a constant $c_4$ "depending on $\alpha$ but not on $M_k, n, \lambda_{1:T}$ and $\Delta_{1:T}$", omitting dependence on the truncation level $T$ entering through $\delta = \log(9 T / \alpha)$ (Section 3.3).
  2. Proposition 5, eq. (12) (Section 4.1) asserts that for any valid $n$ and fixed $n$-independent constants $\rho_{1:T} > 0$ (with positive denominators), $\mathbb{P}_{H_0}(\widehat{D}_T^2 > q_{1-\alpha}(\chi^2(T)) \max_{t=1,\ldots,T}(1 - \rho_t/(\sqrt{n}\lambda_t \Delta_t))^{-1}) \le \alpha$. At fixed $\alpha$ sufficiently close to $1$, however, $q_{1-\alpha}(\chi^2(1))$ becomes arbitrarily small while $\mathbb{P}_{H_0}(\widehat{D}_1^2 \ge 2/n) \approx 1 - O(n^{-1/2})$ remains near $1$; an $n$-independent $\rho_1$ bounded by denominator positivity at a smaller valid $n_0$ forces the factor $(1 - \rho_1/(\sqrt{n_1}\lambda_1\Delta_1))^{-1}$ close to $1$ at a larger valid $n_1$, making the threshold strictly smaller than $2/n_1$ and violating the $\alpha$-level bound.
  3. Remark 6 (Section 4.2) asserts strict inequality $q_{1-\alpha}(\chi^2(T)) < \widehat{Q}_{1-\alpha}(T) < (1 - \eta)^{-1} q_{1-\alpha}(\chi^2(T))$ for all $\eta \in (0, 1)$, whereas at $T = 1$ the minimum in eq. (16) ranges over a singleton, yielding exact equality.
- **Counterexamples ([CalibrationCounterexamples.lean](Papers/arxiv_2604_07153/CalibrationCounterexamples.lean))**:
  - `Papers.arxiv_2604_07153.counterexample_prop2_c4_depends_on_T`: For any $c_4 > 0$ and $\alpha \in (0, 1)$, the antipodal RKHS on `Fin T × Bool` into `EuclideanSpace ℝ (Fin T)` with linearly decreasing weights produces a genuine probability measure satisfying `(A₂)`, `(A₃)`, `(SP1)`, and $c_4 M_k^2 / \sqrt{n} \le \lambda_t \Delta_t$ for all $t < T$ while violating `(SP2)`.
  - `Papers.arxiv_2604_07153.counterexample_prop2_n_independent_rho`: At $T = 1$ and $\alpha = 1 - 10^{-5}$ on `scaledFinRKHS 2 1` with $P = \frac{1}{2}(\delta_0 + \delta_1)$, both `(SP1)` and eq. (11) hold at $n_0 = 25{,}000{,}000$ and $n_1 = 10^{10}$ under $c_4 = 310\sqrt{\delta}$, yet no $n$-independent $\rho : \mathbb{N} \to \mathbb{R}$ satisfies denominator positivity at $n_0$ and the level-$\alpha$ probability bound in eq. (12) at $n_1$.
  - `Papers.arxiv_2604_07153.counterexample_remark486_strict_upper_at_T1` & `counterexample_remark486_concrete_sample`: At $T = 1$, $\widehat{Q}_{1-\alpha}(1) = (1 - \eta)^{-1} q_{1-\alpha}(\chi^2(1))$ whenever $\widehat{\lambda}_1 \widehat{\Delta}_1 > 0$.
- **Repair**: `prop2_forward_nonasymptotic`, `prop2_converse_and_calibrated_quantile`, and `prop2_converse_maxCalibratedQuantile_pointwise` in [AsymptoticsAndCalibration.lean](Papers/arxiv_2604_07153/AsymptoticsAndCalibration.lean) record the explicit dependence of $c_4$ on $(\alpha, T)$, establish eq. (12) uniformly across valid $n$ for `simplifiedQuantile` with $n$-independent $\rho$ (and pointwise for `maxCalibratedQuantile` for each fixed valid $n$ with $n$-dependent $\rho$), prove denominator positivity, strict upward adjustment $> q_{1-\alpha}(\chi^2(T))$, and convergence $\to q_{1-\alpha}(\chi^2(T))$ as $n \to \infty$. `dataDriven_empiricalQuantile_bounds` proves non-strict $\le$ for all $T \ge 1$, while `dataDriven_empiricalQuantile_strict_lt` establishes strict $<$ whenever $T \ge 2$ and $\widehat{\Sigma}$ has simple positive eigenvalues.

### 5. Index order in Theorem 25 (Appendix E)

- **Source text**: Theorem 25 (Appendix E) defines $\delta_r = \frac{1}{2}\min(\alpha_r - \alpha_{r-1}, \alpha_{r-1} - \alpha_{r-2})$ for a strictly decreasing sequence $\alpha_1 > \alpha_2 > \cdots$ and requires $\|B\|_{\mathrm{HS}} < \delta_r / 2$. Because $\alpha_r < \alpha_{r-1} < \alpha_{r-2}$, both differences are negative and $\delta_r < 0$.
- **Counterexample (`Papers.arxiv_2604_07153.counterexample_zwald_blanchard_gap_index_typo`, [CalibrationCounterexamples.lean](Papers/arxiv_2604_07153/CalibrationCounterexamples.lean))**: For any strictly decreasing sequence $\alpha$ and any Hilbert–Schmidt operator $B$, $\delta_r < 0$ and $\neg(\|B\|_{\mathrm{HS}} < \delta_r / 2)$.
- **Repair**: `zwald_blanchard_projector_perturbation` in [ExistingResults.lean](Papers/arxiv_2604_07153/ExistingResults.lean) uses the nonnegative spectral half-gap `spectralHalfGap A r` with decreasing differences $\alpha_r - \alpha_{r+1}$ and $\alpha_{r-1} - \alpha_r$.

### 6. Null-space condition $\mu_X - \mu_Y \notin \ker \Sigma$ in Remark 3 (Section 3.3)

- **Source text**: Remark 3 under $H_1$ (Section 3.3) infers from $(f_t)_{t \in \mathbb{N}^*}$ being an orthonormal basis of $\mathcal{H}_k$ that there exists $s \in \mathbb{N}^*$ with $\langle f_s, \mu_X - \mu_Y \rangle_{\mathcal{H}_k} \neq 0$, and then divides by $\lambda_s$. Whenever $\mu_X - \mu_Y \in \ker \Sigma$, however, every nonzero eigendirection $f_s$ with $\lambda_s > 0$ is orthogonal to $\mu_X - \mu_Y$ even for a characteristic bounded kernel and $P_X \neq P_Y$.
- **Counterexample (`Papers.arxiv_2604_07153.counterexample_h1_ker_sigma_remark384`, [CalibrationCounterexamples.lean](Papers/arxiv_2604_07153/CalibrationCounterexamples.lean))**: On `scaledFinRKHS 2 1` (bounded with $M_k = 1$ and characteristic), taking Dirac distributions $P_X = \delta_0 \neq \delta_1 = P_Y$ gives $\Sigma_X = \Sigma_Y = \Sigma = 0$, vacuous `HasSimpleEigenvalues 0`, $\lambda_s = 0$ for all $s$, $\langle \mu_X - \mu_Y, \Sigma(\mu_X - \mu_Y)\rangle = 0$, and $\widehat{D}_T^2 = 0$ almost surely for every $n, T > 0$.
- **Repair**: `exists_opEigenvec_inner_meanEmbedding_ne_zero` and `h1_alternative_rejection_justified` in [AlternativeDivergence.lean](Papers/arxiv_2604_07153/AlternativeDivergence.lean) assume the sharp condition $0 < \langle \mu_X - \mu_Y, \Sigma(\mu_X - \mu_Y) \rangle_{\mathcal{H}}$ (i.e., $\mu_X - \mu_Y \notin \ker \Sigma$), with direct corollaries `h1_alternative_rejection_justified_of_hasSimpleEigenvalues` and `h1_alternative_rejection_justified_of_ker_eq_bot` (for characteristic kernels when $\ker \Sigma = \bot$ and $P_X \neq P_Y$).

## Module Inventory

| Module | Summary |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2604_07153/Defs.lean) | Core RKHS feature maps (`RKHS.featureMap`), mean embeddings (`RKHS.meanEmbedding`), characteristic-kernel bridge, covariance operators, eigenvalues, spectral gaps, quantile terms, spectral conditions `(SP1)`–`(SP3)`, and data-driven selection rules |
| [Spectral.lean](Papers/arxiv_2604_07153/Spectral.lean) | Hilbert–Schmidt compactness, greedy orthonormal eigenbasis `opEigenvec`, population covariance trace-class bounds, `truncatedSpectralOp`, `stNormalizedMMD` (`D̂_T^2`), and empirical plug-in test predicates |
| [ExistingResults.lean](Papers/arxiv_2604_07153/ExistingResults.lean) | Product-sample probability measures, Hoeffding, Rademacher/balanced self-normalized tails, McDiarmid, Gretton MMD tail, Zwald–Blanchard covariance tail, Hoffman–Wielandt, and spectral projector perturbation |
| [DeterministicBounds.lean](Papers/arxiv_2604_07153/DeterministicBounds.lean) | Centered RKHS norm bounds, empirical eigenvalue decompositions, denominator perturbation estimates, and Hoeffding positivity lemmas |
| [CalibratedQuantiles.lean](Papers/arxiv_2604_07153/CalibratedQuantiles.lean) | Simplified quantile inequality `𝒬 ≤ 𝒬_s`, asymptotic quantile algebraic bounds, and `χ^2(T)` plug-in calibration bounds |
| [NonVacuityWitness.lean](Papers/arxiv_2604_07153/NonVacuityWitness.lean) | Concrete 3-dimensional RKHS (`witnessRKHS`), non-uniform distribution (`witnessMeasure`), and 24-point balanced sample (`witnessSample`) jointly satisfying `(A₁)`–`(A₃)`, `(SP1)`–`(SP3)`, and `selectedTruncation = 2` |
| [PreliminaryConcentration.lean](Papers/arxiv_2604_07153/PreliminaryConcentration.lean) | Covariance projection tails, centered covariance operator concentration, and empirical spectral gap and eigenprojector stability |
| [MainTheorems.lean](Papers/arxiv_2604_07153/MainTheorems.lean) | Finite-rank vanishing (`t ≥ n_X + n_Y`), Hilbert–Schmidt spectral sum convergence, `the_theorem` (Theorem 1), `bound_simple` (Corollary 2), continuous-kernel and ambient `iIndepFun` law-transport formulations, level-`α` calibration, and witness instantiations |
| [AlternativeDivergence.lean](Papers/arxiv_2604_07153/AlternativeDivergence.lean) | Single-direction lower bounds, nonzero projection existence under `H₁`, ratio consistency, and divergence `D̂_T^2 → +∞` in probability (Remark 3) |
| [AsymptoticsAndCalibration.lean](Papers/arxiv_2604_07153/AsymptoticsAndCalibration.lean) | Asymptotic regimes (Proposition 4, including `δ = γ log n`), fixed-level simplification (Proposition 5), and data-driven truncation selection and calibration bounds (Section 4.2, Remark 6) |
| [Counterexamples.lean](Papers/arxiv_2604_07153/Counterexamples.lean) | Concrete RKHS and Hilbert–Schmidt counterexamples for boundary gap `Δ_T`, Appendix B.1 sign cancellation, and Proposition 4 `M_k` scaling (`## Formalization Notes` §§1–3) |
| [CalibrationCounterexamples.lean](Papers/arxiv_2604_07153/CalibrationCounterexamples.lean) | Concrete RKHS counterexamples for `μ_X - μ_Y ∈ ker Σ`, Remark 6 equality at `T = 1`, Proposition 5 `c₄` and `n`-independent `ρ` failures, and Theorem 25 index order (`## Formalization Notes` §§4–6) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2604_07153
```
