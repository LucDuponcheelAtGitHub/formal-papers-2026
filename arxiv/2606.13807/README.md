# A WKB-Related Time-Stepping Scheme for Differential Equations Describing Oscillatory Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juliane Rosemeier and Rupert Klein, *"A WKB-related time-stepping scheme for differential equations describing oscillatory systems"*, [`arXiv:2606.13807v1`](https://arxiv.org/abs/2606.13807) (`math.NA`, June 2026).

## Formalization Notes

The notes below record the mathematical and algorithmic discrepancies identified in Juliane Rosemeier and Rupert Klein, *"A WKB-related time-stepping scheme for differential equations describing oscillatory systems"* (`arXiv:2606.13807v1`, `main.tex`), together with the corresponding Lean 4 counterexamples, amended theorems, and domain/parameterization clarifications across [`ZeroEigenvalueSystem.lean`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean), [`VanDerPolSystem.lean`](Papers/arxiv_2606_13807/VanDerPolSystem.lean), [`WKBZeroEigStepping.lean`](Papers/arxiv_2606_13807/WKBZeroEigStepping.lean), [`WKBVdpStepping.lean`](Papers/arxiv_2606_13807/WKBVdpStepping.lean), [`MollifierSmoothing.lean`](Papers/arxiv_2606_13807/MollifierSmoothing.lean), and [`Errata.lean`](Papers/arxiv_2606_13807/Errata.lean).

### 1. Swapped Complex Eigenvectors for System 1 (Section 3.1, lines 306–308)

- **Source statement**: For the skew-symmetric matrix
  $$\mathcal{L} = \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix},$$
  Section 3.1 lists $\mathbf{r}_1 = \frac{1}{\sqrt{2}}(1, -i, 0)^T$ as the eigenvector for eigenvalue $\mu_1 = i$ and $\overline{\mathbf{r}_1} = \frac{1}{\sqrt{2}}(1, i, 0)^T$ as the eigenvector for $\overline{\mu}_1 = -i$.
- **Note**: Direct matrix multiplication gives $\mathcal{L}(1, -i, 0)^T = (-i, -1, 0)^T = -i(1, -i, 0)^T$ and $\mathcal{L}(1, i, 0)^T = (i, -1, 0)^T = +i(1, i, 0)^T$, so the two complex conjugate eigenvectors are swapped with respect to their eigenvalues.
- **Lean witness & repair**:
  - Counterexample: [`zeroEigLinearMatrix_mulVec_conj_ne_I`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L269) and [`erratum1_swapped_eigenvector_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L75).
  - Amended theorem: [`zeroEigLinearMatrix_mulVec_zeroEigVec1`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L252), [`zeroEigLinearMatrix_mulVec_conjZeroEigVec1`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L260), and [`erratum1_repaired_eigenvectors`](Papers/arxiv_2606_13807/Errata.lean#L99), using $\mathbf{r}_1 = \frac{1}{\sqrt{2}}(1, i, 0)^T$ (`zeroEigVec1`) for $+i$ and $\overline{\mathbf{r}_1} = \frac{1}{\sqrt{2}}(1, -i, 0)^T$ for $-i$.

### 2. Modal Sign in Second Coordinate and Phase Derivative for System 1 (Section 3.1.1 eq. (11), Appendix B.2 eqs. (41), (50)–(51))

- **Source statement**: Section 3.1.1 eq. (11) (lines 344–345) and Appendix B.2 eq. (41) (lines 1118–1120) expand the modal superposition for System 1 as
  $$\mathbf{y}(t) = \begin{pmatrix} \sqrt{2} a_1(t) \cos\!\left(\frac{t}{\varepsilon} + \psi_1(t)\right) \\ +\sqrt{2} a_1(t) \sin\!\left(\frac{t}{\varepsilon} + \psi_1(t)\right) \\ a_0(t) \end{pmatrix},$$
  and eqs. (50)–(51) (lines 1149–1150) equate the time derivative of this $+\sin$ ansatz to $\frac{1}{\varepsilon}\mathcal{L}\mathbf{y} + \mathcal{N}(\mathbf{y})$, concluding $\dot{\psi}_1 = 0$ in eq. (13).
- **Note**: Because $\mathcal{L}\mathbf{y} = (y_2, -y_1, 0)^T$, differentiating $y_1 = \sqrt{2} a_1 \cos(\theta)$ yields $-\frac{\sqrt{2}}{\varepsilon} a_1 (1 + \varepsilon\dot{\psi}_1)\sin(\theta)$, which equals $+\frac{\sqrt{2}}{\varepsilon} a_1 \sin(\theta)$ (for $a_1 \neq 0$) only if $1 + \varepsilon\dot{\psi}_1 = -1$, i.e., $\dot{\psi}_1 = -2/\varepsilon \neq 0$. Using the true $+i$ eigenvector $\mathbf{r}_1 = \frac{1}{\sqrt{2}}(1, i, 0)^T$ yields $y_2(t) = -\sqrt{2} a_1(t) \sin(t/\varepsilon + \psi_1(t))$ (which matches Algorithm 1, `main.tex` line 688) and $\dot{\psi}_1 = 0$.
- **Lean witness & repair**:
  - Counterexample: [`not_isWeaklyNonlinearSol_plusSin_counterexample`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L580), [`erratum2_plusSin_phase_rate_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L111) (proving that solving System 1 with the $+\sin$ ansatz forces `deriv psi1 t = -(2 / eps) ≠ 0`), and [`erratum2_plusSin_global_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L186).
  - Amended theorem: [`isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L939) and [`erratum2_repaired_zeroEig_ansatz`](Papers/arxiv_2606_13807/Errata.lean#L193) for `zeroEigAnsatz` (`eps ≠ 0`).

### 3. Missing Exponent on $a_0$ in the Reduced Slow ODEs for System 1 (Section 3.1.2 eqs. (12), (14))

- **Source statement**: Section 3.1.2 eqs. (12) and (14) (lines 353 and 355) write the reduced amplitude equations as
  $$\dot{a}_1 = -\lambda (2 a_1^2 + a_0) a_1, \qquad \dot{a}_0 = -\lambda (2 a_1^2 + a_0) a_0.$$
- **Note**: In Cartesian coordinates, $\|\mathbf{y}\|^2 = y_1^2 + y_2^2 + y_3^2 = 2 a_1^2 + a_0^2$ (as correctly derived in Appendix B.2 eqs. (45)–(46) and (50)–(52), lines 1132–1135 and 1149–1151). Whenever $\lambda \neq 0$ and $a_0 \notin \{0, 1\}$, the linear factor $2 a_1^2 + a_0$ differs from the quadratic norm squared $2 a_1^2 + a_0^2$.
- **Lean witness & repair**:
  - Counterexample: [`zeroEig_erratum_exponent_counterexample`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L809) and [`erratum3_linear_a0_exponent_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L205).
  - Amended theorem: [`IsForwardZeroEigSlowSystem`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L785) and [`erratum3_repaired_quadratic_factor`](Papers/arxiv_2606_13807/Errata.lean#L294) (`eps ≠ 0`).

### 4. Inverse $\varepsilon$ Scaling in the Phase Decomposition for van der Pol (Appendix C.1 eq. (62), line 1215)

- **Source statement**: Appendix C.1 eq. (62) (line 1215) writes
  $$\phi(t) = t + \frac{1}{\varepsilon} \psi(t),$$
  contradicting Section 2 eq. (6) (line 261) and Appendix C.3 eqs. (90)–(91) (lines 1381–1382), which use $\phi(t) = t + \varepsilon \psi(t)$.
- **Note**: Substituting $\phi_{\mathrm{wrong}}(t) = t + \frac{1}{\varepsilon}\psi(t)$ into the fast angle $\phi(t)/\varepsilon$ produces $t/\varepsilon + \psi(t)/\varepsilon^2$ and derivative $\dot{\phi}_{\mathrm{wrong}}(t) = 1 + \frac{1}{\varepsilon}\dot{\psi}(t)$ rather than $t/\varepsilon + \psi(t)$ and $\dot{\phi}(t) = 1 + \varepsilon\dot{\psi}(t)$ (eq. (22), line 451). Specifically, for $\varepsilon = \frac{1}{2}$, $a(t) = 2 - 3t$, and $\psi(t) = \frac{\pi}{4} - \frac{3}{2}t$ at $t = 0$, the pair $(a, \psi)$ satisfies the exact $(a, \psi)$ van der Pol ODEs at $t = 0$ ($\dot{a}(0) = -3$, $\dot{\psi}(0) = -\frac{3}{2}$) and the repaired phase `unitWkbPhase` ($\phi(t) = t + \varepsilon\psi(t)$) satisfies $\dot{\phi}(0) = \mathrm{vdpPhiRhs} = \frac{1}{4}$, whereas `phiWrong` gives $\dot{\phi}_{\mathrm{wrong}}(0) = -2 \neq 1 = \mathrm{vdpPhiRhs}$ and fast angle $2\phi_{\mathrm{wrong}}(0)/\varepsilon = 2\pi \neq \frac{\pi}{2} = 2(0/\varepsilon + \psi(0))$.
- **Lean witness & repair**:
  - Counterexample: [`erratum4_inverse_eps_phase_scaling_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L335).
  - Amended theorem: [`isVdpAmpPhaseSol_iff_ampPsi`](Papers/arxiv_2606_13807/VanDerPolSystem.lean#L866) and [`erratum4_repaired_wkb_phase_scaling`](Papers/arxiv_2606_13807/Errata.lean#L408) under `unitWkbPhase psi eps t = t + eps * psi t` (`eps ≠ 0`).

### 5. Unadjusted Phase Fit and Sign Convention in Algorithm 1 (Section 4.5, Algorithm 1, `main.tex` lines 666, 669–676)

- **Source statement**:
  1. In Algorithm 1 (`main.tex` line 671), for macro-step index $n > 0$, the algorithm computes the shifted continuous phase array $\phi_{\text{short}} \gets \phi_{1,\text{short}} - \phi_{1,\text{short}}[0] + \text{extrapolated}\_\phi_1[-1]$ to align with the previous macro-step's extrapolated phase, but `main.tex` line 676 calls $\mathrm{linear\_fit}(\text{short\_grid}, \phi_{1,\text{short}})$ on the unadjusted $\phi_{1,\text{short}}$ instead of $\phi_{\text{short}}$.
  2. In Algorithm 1 (`main.tex` line 666), $\phi_{1,\text{short}} \gets \mathrm{FindPhi}(y_1, y_2, \varepsilon)$ passes $+y_2$ rather than $-y_2$ (as in Algorithm 2, `main.tex` line 719, $\mathrm{FindPhi}((y_1, -y_2))$), even though `main.tex` line 688 reconstructs $y_2 \gets (-\sqrt{2}) a_1 \sin(\phi_1 / \varepsilon)$.
- **Note**:
  1. Because `FindPhi` returns $\phi_{1,\text{short}}[0] \in (-\varepsilon\pi, \varepsilon\pi]$, whenever the true phase at $t_0 = n \Delta T$ leaves $(-\varepsilon\pi, \varepsilon\pi]$ (e.g., $t_0 = 4 \in (\pi, 3\pi)$ with $\varepsilon = 1$), $\phi_{1,\text{short}}[0]$ jumps by $-2\pi k \varepsilon$, shifting the least-squares intercept by $-2\pi k \varepsilon$ if $\phi_{1,\text{short}}$ is fitted instead of $\phi_{\text{short}}$.
  2. When $y_2 = -\sqrt{2} a_1 \sin(\phi_1/\varepsilon)$, $\mathrm{arctan2}(y_2, y_1)$ yields $-\phi_1/\varepsilon \pmod{2\pi}$ rather than $+\phi_1/\varepsilon \pmod{2\pi}$.
- **Lean witness & repair**:
  - Counterexamples: [`erratum5_alg1_unadjusted_phase_fit_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L457) and [`erratum5b_alg1_findPhi_sign_counterexample`](Papers/arxiv_2606_13807/Errata.lean#L552).
  - Amended theorems: [`erratum5_repaired_alg1_adjusted_phase_fit_general`](Papers/arxiv_2606_13807/Errata.lean#L491), [`erratum5_repaired_alg1_adjusted_phase_fit`](Papers/arxiv_2606_13807/Errata.lean#L521), and [`wkbPolarMacroStepZeroEig`](Papers/arxiv_2606_13807/WKBZeroEigStepping.lean#L97).

### 6. Forward-Time Domain $[0, \infty)$ for System 1 (Section 3.1, Appendix B)

- **Note**: For $\lambda > 0$ and any nonzero initial state $\mathbf{y}(0) \neq 0$, the Lyapunov dissipation identity $\dot{V}(\mathbf{y}) = -\lambda \|\mathbf{y}\|^4 = -4\lambda V(\mathbf{y})^2$ yields $V(\mathbf{y}(t)) = V(\mathbf{y}(0)) / (1 + 4\lambda V(\mathbf{y}(0)) t)$, which blows up in finite backward time at $t = -1 / (4\lambda V(\mathbf{y}(0))) < 0$ (proved in [`not_isWeaklyNonlinearSol_of_pos_of_ne_zero`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L434)). Accordingly, the nonlinear System 1 theorems—Lyapunov stability, closed-form decay, amplitude–phase equivalence, and amplitude-ratio conservation—are formulated on the forward-time domain $[0, \infty)$ via [`IsForwardWeaklyNonlinearSol`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L324) and [`IsForwardZeroEigSlowSystem`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean#L785), while global-on-$\mathbb{R}$ statements remain valid for $\lambda = 0$ and the zero equilibrium.

### 7. Parameterized Smoothing Width $\eta$ in Algorithm 2 (Section 4.3, Algorithm 2 `main.tex:706`, Section 5.2 `main.tex:950, 955, 960`)

- **Note**: Rather than hardcoding Algorithm 2 line 706's $\eta = 4\pi\varepsilon$, [`wkbPolarMacroStepVdp`](Papers/arxiv_2606_13807/WKBVdpStepping.lean#L235), `wkbStepVdp`, and `wkbIntegrateVdp` take $\eta > 0$ as an explicit parameter, uniformly covering both $\eta = 4\pi\varepsilon$ and the fixed-width numerical regimes $\eta \in \{0.1, 0.01, 0.001\}$ in Section 5.2. Explicit positivity and nondegeneracy guards ($\varepsilon \neq 0$, $\eta > 0$) matching Sections 2 and 4.3 are stated wherever $1/\varepsilon$ or $1/\eta$ appears.

### 8. Exact Integral Kernel Normalization in Algorithm 10 (Section 4.3 `main.tex:564`, Algorithm 10 `main.tex:1693`)

- **Note**: Rather than using Algorithm 10 line 1693's 16-digit floating-point constant $\rho_0 = 0.007029858406609657$, [`MollifierSmoothing.lean`](Papers/arxiv_2606_13807/MollifierSmoothing.lean#L201) defines `bumpMass` as the exact Lebesgue integral $\int_{-1/2}^{1/2} \exp(1/((s - 1/2)(s + 1/2)))\,ds$ ($\approx 0.007029858406609689$), ensuring exact unit $L^1$ normalization $\|\rho\|_{L^1(\mathbb{R})} = 1$ (`l1_norm_wkbKernel_eq_one`) as specified in Section 4.3 (`main.tex` line 564).

## Source & Attribution

- **Title**: *A WKB-related time-stepping scheme for differential equations describing oscillatory systems*
- **Author(s)**: Juliane Rosemeier, Rupert Klein
- **Copyright**: Copyright © 2026 Juliane Rosemeier, Rupert Klein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13807 (`arXiv:2606.13807v1`); arXiv `math.NA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers the weakly nonlinear oscillatory ODE framework and variation-of-constants standard form (Section 2, Appendix A); the three-dimensional zero-eigenvalue system, Lyapunov stability, and exact amplitude–phase reduction (Section 3.1, Appendix B); the van der Pol oscillator, exact polar/phase ODEs, two-scale secular averaging, and Bernoulli limit cycle convergence (Section 3.2, Appendix C); the compactly supported $C^\infty$ mollifier kernel, high-frequency $O((\omega \eta)^{-2})$ attenuation, and $O(\Delta t^2)$ composite trapezoidal quadrature (Section 4.3, Equations (30)–(32), Algorithm 10); polar amplitude/phase extraction, $2\pi$ unwrapping, ordinary linear least-squares regression, $O(L^2 + L \Delta T)$ Euler comparison, and classical explicit RK4 integration (Sections 4.1–4.2, 4.4, Remark 4.1, Algorithms 5–8); the unsmoothed and kernel-smoothed WKB macro-stepping algorithms with exact linear reproduction and quantitative multiscale error decompositions (Section 4.5, Algorithms 1, 2, 9); and the discrete mean $\ell_1$ error metric, coarse-step admissibility $\Delta T \ge L$, and $\varepsilon$-independent operation count scaling (Section 5, Equations (34)–(35)).
- **Experimental figures vs. rigorous bounds**: Empirical floating-point plots from Python notebooks (Figures 2–5 and 7–10) are not re-executed as floating-point runs; instead, the formalization proves exact analytical solutions, quantitative deterministic error bounds for every stage of the algorithms, admissibility of all benchmark parameter regimes, and the asymptotic $\varepsilon$-independence of the fine-step count. Minor equation and pseudocode discrepancies, forward-time domain restrictions, and exact parameterization choices are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Appendix | Lean 4 Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2, Appendix A | [`WeaklyNonlinear.lean`](Papers/arxiv_2606_13807/WeaklyNonlinear.lean) | `WeaklyNonlinearSystem`, skew-symmetry norm conservation, multi-modal linear superpositions, time-dependent `wkbModalAnsatz` and polar surjectivity, variation-of-constants equivalence `isPerturbedODESol_iff_isStandardFormSol` |
| Section 3.1, Appendix B | [`ZeroEigenvalueSystem.lean`](Papers/arxiv_2606_13807/ZeroEigenvalueSystem.lean) | `zeroEigSystem`, cross-product equivalence, `zeroEigLyapunov` decay and backward blow-up, `IsForwardZeroEigSlowSystem` equivalence, amplitude ratio conservation $a_1 / a_0 = \mathrm{const.}$, `zeroEigBenchmarkSol` |
| Section 3.2.1, Appendices C.1–C.2 | [`VanDerPolSystem.lean`](Papers/arxiv_2606_13807/VanDerPolSystem.lean) | `IsVdpSecondOrderSol`, `IsVdpFirstOrderSol`, $\tau = \varepsilon t$ rescaling, `vdpAnsatz` polar surjectivity, exact `IsVdpAmpPhaseSol` $\leftrightarrow$ `IsVdpAmpPsiSol` polar ODE equivalences |
| Section 3.2.2, Appendix C.3 | [`VanDerPolAsymptotics.lean`](Papers/arxiv_2606_13807/VanDerPolAsymptotics.lean) | `twoScaleAnsatz` chain rule, $O(\varepsilon)$ residual expansion of exact polar ODEs, sublinear fast-scale averaging (`vdpLeadingOrderPhase_deriv_eq_zero`, `vdpLeadingOrderAmp_ode`), Bernoulli limit cycle `vdpLeadingAmpExact` $\to \sqrt{2}$ |
| Section 4.3, Equations (30)–(32), Algorithm 10 | [`MollifierSmoothing.lean`](Papers/arxiv_2606_13807/MollifierSmoothing.lean) | `wkbKernel` ($C^\infty$, unit $L^1$ norm), `smoothData_affine`, double-IBP attenuation `abs_smoothData_cos_le` / `abs_smoothData_sin_le`, composite trapezoidal quadrature `discreteSmoothData` |
| Sections 4.1–4.2, 4.4, Remark 4.1, Algorithms 5–8 | [`FittingAndRK4.lean`](Papers/arxiv_2606_13807/FittingAndRK4.lean) | `findAmplitude`, `findWrappedAngle`, `unwrapAngles`, `findPhi_polar_recover`, `IsLinearLeastSquaresFit`, `abs_linearFit_extrapolate_sub_euler_le`, `rk4Tableau` (order 4 on linear autonomous systems, Lipschitz increment) |
| Sections 4.1, 4.5, Algorithm 9 | [`WKBExtrapolation.lean`](Papers/arxiv_2606_13807/WKBExtrapolation.lean) | `shortTimeGrid`, `extrapolateVdp`, `extrapolateZeroEig`, $2\pi \varepsilon$ phase invariance, polar perturbation and interval-$C^2$ least-squares sensitivity bounds |
| Section 4.5, Algorithm 1 | [`WKBZeroEigStepping.lean`](Papers/arxiv_2606_13807/WKBZeroEigStepping.lean) | `wkbPolarMacroStepZeroEig`, `wkbStepZeroEig`, `wkbIntegrateZeroEig`, exact linear modal reproduction, quantitative interval-$C^2$ macro-step error bound and benchmark non-vacuity |
| Section 4.5, Algorithm 2 | [`WKBVdpStepping.lean`](Papers/arxiv_2606_13807/WKBVdpStepping.lean) | `vdpSmoothArray`, `wkbPolarMacroStepVdp`, `wkbStepVdp`, `wkbIntegrateVdp`, bridge to `discreteSmoothData`, multiscale smoothing-fitting error, $O(\varepsilon)$ floor, and discrete-grid non-vacuity |
| Section 5, Equations (34)–(35) | [`WKBTimeStepping.lean`](Papers/arxiv_2606_13807/WKBTimeStepping.lean) | `harmonicOscillatorAnsatz` exactness, `discreteMeanL1Error` on `evalWindowGrid` ($[T_{\max}, T_{\max} + L]$), `IsAdmissibleCoarseGrid` ($\Delta T = T_{\max}/N \ge L$), $\varepsilon$-independent `wkbTotalFineSteps` vs. $\Omega(\varepsilon^{-1})$ standard RK4 scaling, Sections 5.1–5.2 benchmark parameter regimes |
| Source discrepancies & repairs | [`Errata.lean`](Papers/arxiv_2606_13807/Errata.lean) | Compiling counterexamples and sharp amended theorems for all source equation and pseudocode discrepancies (summarized in `## Formalization Notes`) |
