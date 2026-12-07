# Exact Analytical Solution of the Non-Selfadjoint MCV Problem (`arXiv:2608.13164v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition* (`arXiv:2608.13164v1`, source file `mcv-dual.tex`).

## Formalization Notes

During formalization of Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition* (`arXiv:2608.13164v1`, `mcv-dual.tex`), twelve local statement discrepancies were identified in the compiled LaTeX source. All twelve are local slips or reversed inequalities whose sharp corrections restore the full mathematical framework; each discrepancy is verified by an explicit formal theorem and counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_13164`.

---

### 1. Root Half-Plane Preservation Under Conjugation (`mcv-dual.tex:905`)

- **Compiled text (`mcv-dual.tex:905`, Subsection II.B.1 footnote)**: In checking whether $\tilde{\nu}_m^*$ respects the root half-plane convention `eq:nu-def` (`\operatorname{Re}\nu \ge 0`, with `\operatorname{Im}\nu > 0` when `\operatorname{Re}\nu = 0`), the footnote states: *"Only $\operatorname{Im}\,\tilde{\nu}_m^* = 0$ is to address"*.
- **Discrepancy & counterexample**: Complex conjugation preserves the half-plane `InRootHalfPlane` if and only if $\operatorname{Re}\nu > 0 \lor \operatorname{Im}\nu = 0$ (`Papers.arxiv_2608_13164.star_inRootHalfPlane_iff`). Every purely imaginary root $\nu = \mathrm{i}\beta$ with $\beta > 0$ lies in `InRootHalfPlane`, whereas its conjugate $\nu^* = -\mathrm{i}\beta$ does not (`Papers.arxiv_2608_13164.not_inRootHalfPlane_star_of_pure_imag`).
- **Verified handling**: All eigenfunctions and inner-product evaluations are parametrized cleanly over $\mathbb{C} \setminus \{0\}$ (`rightEigenfn`, `leftEigenfn`, `InRootHalfPlane`), accounting explicitly for both real roots and purely imaginary roots $\nu = \mathrm{i}\beta$.

### 2. Branch-Selection Rule for Real Eigenvalues (`mcv-dual.tex:910`)

- **Compiled text (`mcv-dual.tex:910`, Subsection II.B.1)**: Defines the adjoint root ordering $\tilde{\nu}_n = \nu_n^{(*)}$ by setting $\tilde{\nu}_n = \nu_n$ whenever $\tilde{\mu}_n$ is real, and $\tilde{\nu}_n = \nu_n^*$ otherwise.
- **Discrepancy & counterexample**: Whenever $\nu = \mathrm{i}\beta$ ($\beta > 0$) is purely imaginary, the associated eigenvalue $\mu(\nu) = -\mathrm{Bi}\,\nu / \tan\nu$ is also real (`Papers.arxiv_2608_13164.eigenvalueOfRoot_im_eq_zero_of_re_eq_zero`), yet choosing $\tilde{\nu}_n = \nu_n$ flips the sign of the left eigenfunction (since `leftEigenfn` uses $\tilde{\nu}_n^* = -\nu_n$) and produces `mcvInner = -1` instead of `+1`. The theorem `Papers.arxiv_2608_13164.line910_real_eigenvalue_branch_counterexample` establishes an explicit witness at $\mathrm{Bi} = 10$, $\hat{\tau} = (\sinh^2 1 + 10\sinh 1\cosh 1)/(100\cosh^2 1) > 0$, $\nu = \mathrm{i}$ satisfying every eigenpair and nondegeneracy hypothesis with `mcvInner = -1` for $\tilde{\nu} = \nu$ and `+1` for $\tilde{\nu} = \nu^*$.
- **Verified repair**: Use the uniform pairing $\tilde{\nu}_n = \nu_n^*$ for all modes (as already written in Subsection II.E Step 1 at `mcv-dual.tex:1053`), under which `Papers.arxiv_2608_13164.mcvInner_leftEigenfn_rightEigenfn_kronecker` holds uniformly across real, purely imaginary, and complex conjugate modes.

### 3. Weight in the `(2, 2)` Entry of the Completeness Kernel (`mcv-dual.tex:967`)

- **Compiled text (`mcv-dual.tex:967`, Subsection II.C, `eq:dirac-mx`)**: Writes the `(2, 2)` matrix entry of the completeness kernel with dimensional relaxation time $\tau$: $\tau\,\Phi_n^\chi(\hat{x})\,(\tilde{\Phi}_n^\chi(\hat{x}'))^*$.
- **Discrepancy & counterexample**: The dimensionless inner product `mcvInner` (`fte`) weights the second component by dimensionless $\hat{\tau}$, not $\tau$. Using dimensional $\tau$ scales the $\chi$-component projection by $\tau / \hat{\tau}$ (`Papers.arxiv_2608_13164.completenessKernelBuggy_eq_scaled`), breaking the reproducing identity whenever $\tau \ne \hat{\tau}$, as formally verified by `Papers.arxiv_2608_13164.line967_tau_mismatch_counterexample` and the parameter-free theorem `Papers.arxiv_2608_13164.line967_tau_mismatch_explicit`.
- **Verified repair**: Replace $\tau$ with $\hat{\tau}$ in the `(2, 2)` entry (`completenessModeMatrix`), restoring the exact finite-mode reproducing formula `Papers.arxiv_2608_13164.completenessKernel_reproducing`.

### 4. Real vs. Imaginary Part in `ftp:beta` (`mcv-dual.tex:1732`)

- **Compiled text (`mcv-dual.tex:1732`, Appendix A.1, `ftp:beta`)**: Defines $g(\beta) := \operatorname{Im}\{ f(\mathrm{i}\beta) \} = (1 - \varepsilon\cosh\beta) - \mathrm{Bi}\,(1 + \varepsilon)\frac{\sinh\beta}{\beta}$.
- **Discrepancy & counterexample**: For $\omega = \mathrm{i}\beta$ ($\beta \in \mathbb{R}$), the imaginary part of $f(\mathrm{i}\beta)$ is identically zero (`Papers.arxiv_2608_13164.imagRoot_line1732_im_zero`), whereas the real part equals $g(\beta)$ (`Papers.arxiv_2608_13164.omegaTranscendental_I_mul_eq`).
- **Verified repair**: Interpret `imagRootFn` as $\operatorname{Re}\{ f(\mathrm{i}\beta) \}$.

### 5. Uniform Negative-Slope Condition via Maclaurin Tail (`mcv-dual.tex:1753`)

- **Compiled text (`mcv-dual.tex:1753`, Appendix A.1)**: States that a lower bound on $\varepsilon$ for which the slope of $g$ may remain negative for all $\beta > 0$ follows from $(1 + 2k + \mathrm{Bi})\varepsilon + \mathrm{Bi} > 0$, i.e., $0 > \varepsilon > -\frac{\mathrm{Bi}}{1 + 2k + \mathrm{Bi}} > -\frac{\mathrm{Bi}}{3 + \mathrm{Bi}}$ ($k = 1, 2, \dots$).
- **Note**: The condition $\varepsilon > -\mathrm{Bi}/(1 + 2k + \mathrm{Bi})$ becomes arbitrarily close to $0$ as $k \to \infty$ rather than being implied by $\varepsilon > -\mathrm{Bi}/(3 + \mathrm{Bi})$. Specifically, `Papers.arxiv_2608_13164.imagRoot_line1753_tail_coeff_negative` proves that for every $\mathrm{Bi} > 0$ and every $\varepsilon \in (\varepsilon_2(\mathrm{Bi}), 0)$, there exists $k \ge 1$ with $(1 + 2k + \mathrm{Bi})\varepsilon + \mathrm{Bi} < 0$; consequently, $g'(\beta; \varepsilon)$ is never uniformly negative on $(0, \infty)$ for any $\varepsilon < 0$.
- **Verified repair**: Negative slope on all of $(0, \infty)$ holds iff $\varepsilon \ge 0$ (`strictAntiOn_imagRootFn_of_nonneg`), while on $(\varepsilon_2(\mathrm{Bi}), 0)$ the function $g(\cdot; \varepsilon)$ is strictly unimodal with a unique positive minimum (`imagRootFn_unimodal_of_sepEps2_lt_of_neg`).

### 6. Slope of Separating Curve $g(\beta; \varepsilon_2)$ vs. $g(\beta; \varepsilon_3)$ (`mcv-dual.tex:1781`)

- **Compiled text (`mcv-dual.tex:1781`, Appendix A.1)**: First states that the slope of $g(\beta; \varepsilon_2)$ is positive for all $\beta > 0$, and then writes: *"In general, the slope of $g(\beta; \varepsilon_2)$ is indefinite, however, for $\mathrm{Bi} \le 1$ it is strictly negative and for $\mathrm{Bi} \ge 3$ it is strictly positive."* (Alongside a missing minus sign in the preceding Taylor coefficient expression for $g(\beta; \varepsilon_2)$.)
- **Discrepancy & counterexample**: For every $\mathrm{Bi} > 0$ and every $\varepsilon \le \varepsilon_2(\mathrm{Bi})$, the slope of $g(\cdot; \varepsilon)$ is strictly positive on $(0, \infty)$ (`Papers.arxiv_2608_13164.strictMonoOn_imagRootFn_of_le_sepEps2`). In particular, `Papers.arxiv_2608_13164.imagRoot_line1781_sepEps2_slope_counterexample` verifies at $\mathrm{Bi} = 1/2 \le 1$ that $0 < \operatorname{deriv}(g(\cdot; \varepsilon_2(1/2)))(1)$.
- **Verified repair**: The $\mathrm{Bi} \le 1$ negative-slope / $1 < \mathrm{Bi} < 3$ indefinite-slope / $\mathrm{Bi} \ge 3$ positive-slope trichotomy describes $g(\beta; \varepsilon_3(\mathrm{Bi}))$, proved in `Papers.arxiv_2608_13164.strictAntiOn_imagRootFn_sepEps3_of_le_one`, `Papers.arxiv_2608_13164.deriv_imagRootFn_sepEps3_sign_change`, and `Papers.arxiv_2608_13164.strictMonoOn_imagRootFn_sepEps3_of_three_le`.

### 7. Reversed Root-Count Inequality in Regime 1 ($0 < \mathrm{Bi} < 1$, `mcv-dual.tex:1799`)

- **Compiled text (`mcv-dual.tex:1799`, Appendix A.1)**: For $0 < \mathrm{Bi} < 1$ and $\varepsilon_2 < \varepsilon < \varepsilon_1 = 0$, states: *"there is one root for a certain $\tilde{\varepsilon}$, and zero or two roots for $\varepsilon > \tilde{\varepsilon}$ resp. $\varepsilon < \tilde{\varepsilon}$."*
- **Discrepancy & counterexample**: Because $g(\beta; \varepsilon)$ is strictly decreasing in $\varepsilon$ for $\beta \ge 0$, the zero-root and two-root intervals are reversed: zero positive roots occur for $\varepsilon_2 < \varepsilon < \tilde{\varepsilon}$, and two positive roots occur for $\tilde{\varepsilon} < \varepsilon < 0$. At $\mathrm{Bi} = 1/2$, `Papers.arxiv_2608_13164.imagRoot_line1799_regime1_counterexample` proves $-1/7 + 1/1000 < \tilde{\varepsilon} < -1/100$ with $0$ positive roots at $\varepsilon = -1/7 + 1/1000$ and $2$ positive roots at $\varepsilon = -1/100$.
- **Verified repair**: Full corrected classification established in `Papers.arxiv_2608_13164.imagRoot_regime1`.

### 8. Reversed / Ambiguous Root-Count Pairing in Regime 2 ($\mathrm{Bi} = 1$, `mcv-dual.tex:1806`)

- **Compiled text (`mcv-dual.tex:1806`, Appendix A.1)**: For $\mathrm{Bi} = 1$ and $\varepsilon_2 < \varepsilon < \varepsilon_3 = \varepsilon_1 = 0$, states: *"there is one root for a certain $\tilde{\varepsilon}$, and zero or two roots for $\varepsilon > \tilde{\varepsilon}$ or $\varepsilon < \tilde{\varepsilon}$."*
- **Discrepancy & counterexample**: Zero positive roots occur for $\varepsilon_2(1) < \varepsilon < \tilde{\varepsilon}$ and two positive roots occur for $\tilde{\varepsilon} < \varepsilon < 0$. `Papers.arxiv_2608_13164.imagRoot_line1806_regime2_counterexample` establishes $-1/4 + 1/1000 < \tilde{\varepsilon} < -1/100$, with $0$ positive roots at $\varepsilon = -1/4 + 1/1000$ and $2$ positive roots at $\varepsilon = -1/100$.
- **Verified repair**: Full corrected classification established in `Papers.arxiv_2608_13164.imagRoot_regime2`.

### 9. Reversed / Ambiguous Root-Count Pairing in Regime 3 ($1 < \mathrm{Bi} < 3$, `mcv-dual.tex:1814`)

- **Compiled text (`mcv-dual.tex:1814`, Appendix A.1)**: For $1 < \mathrm{Bi} < 3$ and $\varepsilon_2 < \varepsilon < \varepsilon_3$, states: *"there is one root for a certain $\tilde{\varepsilon}$, and zero or two roots for $\varepsilon > \tilde{\varepsilon}$ or $\varepsilon < \tilde{\varepsilon}$."*
- **Discrepancy & counterexample**: Zero positive roots occur for $\varepsilon_2(\mathrm{Bi}) < \varepsilon < \tilde{\varepsilon}$ and two positive roots occur for $\tilde{\varepsilon} < \varepsilon < \varepsilon_3(\mathrm{Bi})$. At $\mathrm{Bi} = 2$, `Papers.arxiv_2608_13164.imagRoot_line1814_regime3_counterexample` establishes $-2/5 + 1/1000 < \tilde{\varepsilon} < -17/50$, with $0$ positive roots at $\varepsilon = -2/5 + 1/1000$ and $2$ positive roots at $\varepsilon = -17/50$ (and $1$ positive root at $\varepsilon = \varepsilon_3(2) = -1/3$).
- **Verified repair**: Full corrected classification established in `Papers.arxiv_2608_13164.imagRoot_regime3`.

### 10. Dimension of the Finite-Difference Matrix System (`mcv-dual.tex:2369`)

- **Compiled text (`mcv-dual.tex:2369`, Appendix C)**: Refers to $\mathbf{1}$ in the update step $(\mathbf{1} - \varphi \mathbf{A})^{-1} [\mathbf{1} + (1 - \varphi)\mathbf{A}] \mathbf{Y}^j$ as *"the $2N \times 2N$ identity matrix."*
- **Discrepancy & counterexample**: Because the adiabatic left boundary node $\chi_0^j = 0$ and the right ghost node $\chi_N^j = 2\mathrm{Bi}\,\vartheta_{N-1/2}^j - \chi_{N-1}^j$ are eliminated, equations (2347)--(2359) contain $N$ temperature components and $N - 1$ internal flux components, so $\mathbf{Y}^j \in \mathbb{R}^{2N - 1}$ and $\mathbf{A}, \mathbf{1} \in \mathbb{R}^{(2N - 1) \times (2N - 1)}$ (`Papers.arxiv_2608_13164.fdSystemDim_ne_two_mul`, explicit $N = 2$ check `Papers.arxiv_2608_13164.fdSystemDim_two_counterexample`).
- **Verified repair**: All finite-difference operators and stability theorems in `FiniteDifference.lean` use dimension `2 * N - 1` for $N \ge 1$.

### 11. Normalization Symbol `\qNsc_n` vs. `\tNsc_n` in the $\hat{\tau} \to 0$ Limit (`mcv-dual.tex:1355`)

- **Compiled text (`mcv-dual.tex:1355`, Subsection III.A.3, `sec:MCV-vs-F`)**: Writing the $\hat{\tau} \to 0$ limit of the left normalization factor `eq:MCV:norm-fac` ($\tilde{N}_n^{(S,\chi)}$, defined at `mcv-dual.tex:926,1066`), line 1355 omits the tilde and prints $N_n^{(S,\chi)} = -\frac{2\mathrm{Bi}^2}{\tan^2\nu_n \left(1 + \frac{\sin(2\nu_n)}{2\nu_n}\right)}$, whereas `mcv-dual.tex:924` fixes the right normalization factor to $N_n^{(S,\chi)} := 1$.
- **Discrepancy & counterexample**: For every $\mathrm{Bi} > 0$ and every positive real Fourier root $\nu_n > 0$ of $-\nu_n \sin\nu_n + \mathrm{Bi}\cos\nu_n = 0$ (`fourierTranscendental`), $\tan^2\nu_n > 0$ and $1 + \frac{\sin(2\nu_n)}{2\nu_n} > 0$, so the right-hand side of line 1355 is strictly negative and therefore cannot equal $1 = N_n^{(S,\chi)}$ (`Papers.arxiv_2608_13164.line1355_rightNormFactor_ne_limit`). The parameter-free theorem `Papers.arxiv_2608_13164.line1355_rightNormFactor_counterexample` witnesses this at $\mathrm{Bi} = 1$ with $\nu \in (0, \pi/2)$.
- **Verified repair**: The right-hand side of line 1355 is the $\hat{\tau} \to 0$ limit of the left normalization factor $\tilde{N}_n^{(S,\chi)}$ (`Papers.arxiv_2608_13164.leftNormFactor_zero_tauHat`, `Papers.arxiv_2608_13164.tendsto_leftNormFactor_zero_tauHat`), restoring the limiting expansion coefficients `eq:c_n(0)-F` (`Papers.arxiv_2608_13164.initialCoeff_hom_fourier_limit`).

### 12. Relaxation Time Symbol `\ctau` vs. `\htau` in the Finite-Difference Matrix $\mathbf{A}$ (`mcv-dual.tex:2348–2359`, lines `2351, 2353, 2355, 2357`)

- **Compiled text (`mcv-dual.tex:2348–2359`, Appendix C, `sec:num-meth`)**: While `eq:MCV-disc-2` (`mcv-dual.tex:2305`) discretizes the constitutive equation using the main dimensionless relaxation time $\hat{\tau} = \tau / (X^2 / a)$ (`mcv-dual.tex:288–289`), lines 2351, 2353, 2355, and 2357 of the matrix $\mathbf{A}$ print $\check{\tau}$ (the Appendix B short-pulse dimensionless relaxation time $\check{\tau} = \tau / t_p$ from `mcv-dual.tex:2155`) in every odd-indexed flux row.
- **Discrepancy & counterexample**: Whenever $\check{\tau} \ne \hat{\tau}$ (with $N \ge 2$ and $\Delta\hat{t}, \Delta\hat{x}, \hat{\tau}, \check{\tau} \ne 0$), using $\check{\tau}$ in the odd rows disagrees with `eq:MCV-disc-2` (`StaggeredFluxStep` with $\hat{\tau}$), violates the matrix-step equation `mcv-dual.tex:2363`, and violates the physical weighted-energy dissipativity law (`Papers.arxiv_2608_13164.fdMatrix_ctau_mismatch_counterexample` and explicit $N = 2$, $\hat{\tau} = 1$, $\check{\tau} = 10$, $\varphi = 1$, $\mathrm{Bi} = 1/5$ witness `Papers.arxiv_2608_13164.fdMatrix_ctau_mismatch_explicit`).
- **Verified repair**: Use $\hat{\tau}$ in the odd rows of `fdMatrix`, under which `Papers.arxiv_2608_13164.staggeredStep_iff_matrixEq` and `Papers.arxiv_2608_13164.fdWeightedInner_fdMatrix_mulVec` hold identically.

## Source & Attribution

- **Title**: *Exact analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
- **Author(s)**: Mátyás Szücs, Tamás Fülöp
- **Copyright**: Copyright © 2026 Mátyás Szücs, Tamás Fülöp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13164 (`arXiv:2608.13164v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Mathematical Content**:
  - **Problem Formulation & Scaling** (Section II, Section IV): Dimensional and dimensionless Maxwell--Cattaneo--Vernotte (MCV) IBVPs with adiabatic left boundary and convective Robin right boundary, their exact chain-rule equivalence, and the sample-size-independent dimensionless identity $\hat{\tau}\,\mathrm{Bi}^2 = \tau / ((\lambda/\alpha)^2 / a)$.
  - **Non-Selfadjoint Operator & Hilbert Space** (Subsections II.A–II.B): Spatial operator $\mathcal{L}$, formal adjoint $\mathcal{L}^\dagger$, boundary predicates `RightBC` and `AdjointBC`, parity-flip intertwining, weighted Hilbert space `MCVHilbert` with metric $M = \operatorname{diag}(1, \hat{\tau})$, and explicit proofs that $\mathcal{L}$ is neither symmetric nor skew-symmetric whenever $\hat{\tau}, \mathrm{Bi} > 0$.
  - **Eigenproblem, Biorthogonality & Completeness Kernel** (Subsections II.A–II.E): Full ODE classification of generic and special ($\hat{\tau}\,\mathrm{Bi} = 1$, $\mu = -1/\hat{\tau}$) eigenpairs, nondegeneracy, Green integration-by-parts identity, strict dissipativity $\operatorname{Re}\,\mu < 0$, Kronecker-delta biorthonormality, the $2 \times 2$ reproducing kernel, and uniqueness of modal coefficients for convergent Hilbert-space expansions.
  - **Spectral Analysis** (Section III, Appendix A): Complete five-regime classification and global at-most-two bound for purely imaginary roots (`ImaginaryRootsRegimes.lean`), real-root localization via extrema/sign changes, fixed-parameter bounds and near-Fourier root proliferation (`RealSpectrum.lean`), entire extension, $\varepsilon = 0$ vertical divergence, and Rouché existence/simplicity/$O(1/k)$ asymptotics of complex conjugate root pairs (`AsymptoticSpectrum.lean`).
  - **Time Evolution, Applications & Limits** (Subsections II.D, III.A–III.B, IV): Single-mode, finite-sum, and infinite-series `mcvModalSeries` PDE solutions (via termwise differentiation), homogeneous cooling and flash-penetration expansion coefficients, real-valuedness of real and purely imaginary homogeneous modes, the $\hat{\tau} \to 0$ Carslaw--Jaeger Fourier limit, adiabatic self-adjoint limit, thermal wave speed $\hat{v} = 1/\sqrt{\hat{\tau}}$, and a joint non-vacuity benchmark realization at $\mathrm{Bi} = 0.2, \hat{\tau} = 1$.
  - **Pulse Initial Conditions & Staggered Finite Differences** (Appendices B–C): Short-pulse ($t_p \ll t_{\mathrm{diff}}$) asymptotic derivations for Fourier and MCV heat conduction, Dirac/short-pulse flash limits (including distributional spatial pairing of the Heaviside step function), staggered grid, second-order ghost-node elimination, $(2N-1) \times (2N-1)$ matrix formulation, weighted energy dissipativity, and implicit Euler / Crank--Nicolson energy decay.
- **Scope Details**:
  - In `mcv-dual.tex` (`sec:adjoint`, `sec:num-ex`, `Conclusions`), eigenfunction completeness in `MCVHilbert` is stated as a numerical observation (Fig. `fig:num-dirac`) rather than an analytic theorem. Accordingly, the formalization proves the exact finite-mode kernel reproducing identity (`completenessKernel_reproducing`) and proves that *whenever* a modal series converges in `MCVHilbert` to an initial state, its coefficients are uniquely given by `initialCoeff` (`coeff_eq_initialCoeff_of_tsum_MCVHilbert`, `mcvModalSeries_coeff_eq_initialCoeff`).
  - In `mcv-dual.tex:642–646`, termwise temporal and spatial differentiation of the infinite modal series is carried out *"assuming that the involved formal steps are mathematically allowed."* Accordingly, `mcvModalSeries_solvesDimensionlessMCV` and `mcvModalSeries_coeff_eq_initialCoeff` explicitly assume a standard Weierstrass M-test summability bound `hM` to justify termwise differentiation and `MCVHilbert` convergence rigorously, and `benchmark_mcvModalSeries_nonvacuity` exhibits an explicit infinite nonzero-coefficient spectral sequence satisfying all hypotheses at $\mathrm{Bi} = 1/5, \hat{\tau} = 1$.
  - Purely descriptive commentary, numerical floating-point tables, MATLAB/plotting descriptions, and prose conclusions are omitted as theorem obligations, while their underlying analytical equations and stability conditions are formalized directly and witnessed by `benchmark_table1_joint_nonvacuity`, `benchmark_special_mode_nonempty`, and `benchmark_mcvModalSeries_nonvacuity`.
  - Twelve local statement discrepancies in `arXiv:2608.13164v1` are formally shown not to hold as stated via counterexample under standard Lean axioms and repaired in `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2608_13164` across the modules under `Papers/arxiv_2608_13164/`:

| Module | Scope & Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| `Defs.lean` | Scaling definitions, `dimlessTau_mul_biotNumber_sq`, `SolvesDimensionalMCV`, `SolvesDimensionlessMCV`, `solvesDimensionalMCV_iff_dimensionless` | Section II (`probstatprep`), Section IV |
| `Operators.lean` | `mcvOp`, `mcvAdjointOp`, `RightBC`, `AdjointBC`, `parityFlip`, `mcvInner`, `MCVHilbert`, `mcvOp_not_symmetric`, `mcvOp_not_skewSymmetric` | Subsections II.A–II.B, II.E |
| `Eigenproblem.lean` | `InRootHalfPlane`, `transcendentalEq`, `eigenvalueOfRoot`, `rightEigenfn`, `leftEigenfn`, `specialRightEigenfn`, `isRightEigenpair_iff_classification`, `leftNormDenom_star_ne_zero_iff` | Subsections II.A–II.B, II.E, Appendix A |
| `Biorthogonality.lean` | `mcvInner_mcvOp_eq_mcvAdjointOp`, `adjointBC_iff_boundary_vanishes`, `rightEigenpair_re_lt_zero`, `mcvInner_leftEigenfn_rightEigenfn_kronecker`, lines 905/910 counterexamples | Subsections II.B, II.E Step 2 |
| `CompletenessKernel.lean` | `completenessModeMatrix`, `completenessKernel_reproducing`, `initialCoeff_eq_integral`, `coeff_eq_initialCoeff_of_tsum_MCVHilbert`, line 967 counterexample | Subsections II.C–II.D, II.E Step 3 |
| `ImaginaryRoots.lean` | `imagRootFn`, `hasSum_imagRootFn`, `sepEps1`/`2`/`3`, monotonicity and unimodality theorems (`imagRootFn_unimodal_of_sepEps2_lt_of_neg`) | Appendix A.1 |
| `ImaginaryRootsRegimes.lean` | `imagRoot_regime1`–`5`, `imagRoot_inRootHalfPlane_card_le_two`, six Appendix A.1 discrepancy theorems | Appendix A.1 |
| `RealSpectrum.lean` | `realRootFn`, `exists_deriv_eq_zero_of_sign_change`, `exists_realRoot_of_sign_change`, `realRoot_abs_le`, `exists_many_realRoots_near_fourier` | Section III item 2, Appendix A.2 |
| `AsymptoticSpectrum.lean` | `omegaEntire`, `finite_realRoots`, `tendsto_abs_im_of_injective_omegaTranscendental_zero`, `asymptotic_spectrum_rouche`, `asymptoticRoot_conj_pair` | Section III, Appendices A.2–A.3 |
| `PulseInitial.lean` | `fourierPulseTheta`, `fourierPulseFlux`, `mcvPulseFluxDouble`, `mcvPulseFlux`, `mcvPulseFlux_iff_ode_Ici`, `flash_pulse_theta_dirac`, `flash_pulse_flux_dirac`, `mcvPulseFlux_short_pulse_tendsto_zero` | Subsection III.B, Appendix B |
| `FiniteDifference.lean` | `StaggeredEnergyStep`, `StaggeredFluxStep`, `ghostFluxValue`, `fdMatrix`, `staggeredStep_iff_matrixEq`, `fdWeightedEnergy_implicitEuler_sub`, `fdSystemDim_ne_two_mul`, `fdMatrix_ctau_mismatch_counterexample` | Appendix C (`sec:num-meth`) |
| `ModeEvolution.lean` | `modeTimeCoeff_iff_ode`, `singleModeField_solvesDimensionlessMCV`, `mcvModalSeries_solvesDimensionlessMCV`, `mcvModalSeries_coeff_eq_initialCoeff`, `initialCoeff_hom`, `singleModeField_hom_im_eq_zero`, `initialCoeff_flash` | Subsections II.D, III.A, III.B |
| `FourierLimit.lean` | `fourierTranscendental`, `tendsto_transcendentalEq_zero`, `line1355_rightNormFactor_ne_limit`, `initialCoeff_hom_fourier_limit`, `fourier_carslaw_jaeger_mode_eq`, `fourierSolMode_solves_heat_eq`, `mcvWaveSpeed_mul_arrivalTime`, `benchmark_table1_joint_nonvacuity`, `benchmark_special_mode_nonempty`, `benchmark_mcvModalSeries_nonvacuity` | Subsections III.A.1–3, Section IV |

## Verification

Verified on a clean frozen commit under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped targets:

```bash
lake build
lake env lean --run .lake/packages/PaperLib/scripts/runLinter.lean --no-build Papers.arxiv_2608_13164.FourierLimit
lake exe module-system Papers.arxiv_2608_13164.FourierLimit
lake exe axioms --module Papers.arxiv_2608_13164.FourierLimit
python3 .lake/packages/PaperLib/scripts/pre_commit.py
```
