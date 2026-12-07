# Qualitative Analysis, Chaotic Structure, and Exact Solutions of the Seventh-Order Caudrey–Dodd–Gibbon–KP Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source (`paper3.3.tex`) of S. S. Samanta, S. Sahoo, Vijil Kumar, and Rajib Mia, *"Qualitative analysis, chaotic structure and exact solution of the nonlinear seventh-order Caudrey-Dodd-Gibbon-KP equation"* (`arXiv:2608.04846v1`), together with their compiling Lean 4 counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2608_04846/ErrataCounterexamples.lean), sharp amended statements, and clarifications of implicit conventions and branch structure.

---

### 1. Misprinted Twice-Integrated Sixth-Order ODE (Eq. (2.7) and Section 3)

- **Source location**: `arXiv:2608.04846v1` (`paper3.3.tex`), Section 2.1, Eq. (2.7), line 272; repeated in Section 3, line 421.
- **Note**: Integrating the eighth-order traveling-wave ODE, Eq. (2.6), twice with respect to $\xi$ (with zero integration constants) yields
  $$u^{(6)} + 28 u u^{(4)} + 35 (u'')^2 + 210 u^2 u'' + 105 u^4 + (\alpha \omega^2 - \sigma) u = 0.$$
  In Eq. (2.7) (line 272), the term $105 u^4$ is misprinted as $105 u^{(4)}$ and $(\alpha \omega^2 - \sigma) u$ is misprinted as $(\alpha \omega^2 - \sigma) u'$. In Section 3 (line 421), $105 u^4$ is again misprinted as $105 u^{(iv)}$ and the numerical factor $35$ in $35 (u'')^2$ is omitted.
- **Compiling counterexample**: Along the paper's own Case 1 traveling-wave solution, Eq. (2.10), with $(B, C, \alpha, \omega, c_1, c_2) = (-2, 0, 1, 1, 1, 1)$ ($\Gamma = B^2 - 4C = 4 > 0$, $\sigma = 65$), formalized as `errataWitnessU`, the function is globally $C^\infty$, solves the `(2 + 1)`-dimensional sCDG-KP PDE (`errataWitnessU_global_pde`), and satisfies the exact twice-integrated ODE `sCDGKPOde6 1 1 65 errataWitnessU ξ = 0` everywhere on $\mathbb{R}$ (`errataWitnessU_ode6`), whereas at $\xi = 0$:
  - `printedOde27 1 1 65 errataWitnessU 0 = -21813 / 16 ≠ 0` (`errataWitnessU_printedOde27_at_zero`), and
  - `printedOdeSec3 1 1 65 errataWitnessU 0 = -25191 / 16 ≠ 0` (`errataWitnessU_printedOdeSec3_at_zero`).
- **Formalization**: Formalized as `sCDGKPOde6` in [Equation.lean](Papers/arxiv_2608_04846/Equation.lean), with `sCDGKPOde8_eq_iteratedDeriv_two_sCDGKPOde6` proving that $\frac{d^2}{d\xi^2}(\mathrm{sCDGKPOde6}\ \alpha\ \omega\ \sigma\ U)(\xi) = \mathrm{sCDGKPOde8}\ \alpha\ \omega\ \sigma\ U\ \xi$.

---

### 2. Omitted Quadratic Exponent in the $N = 2$ Expansion Display (Eq. (2.8))

- **Source location**: `arXiv:2608.04846v1` (`paper3.3.tex`), Section 2.1, Eq. (2.8), line 276.
- **Note**: For homogeneous balance $N = 2$, the displayed ansatz writes $a_2 \left(\frac{G_0}{G_0 + G + A}\right)$ without the exponent $2$ on the third term (and writes $G_0$ for $G'$), whereas the subsequent coefficient relations (Eq. (2.9)) and explicit solutions (Eqs. (2.10) and (2.11)) use the squared term $\left(\frac{G'}{G' + G + A}\right)^2$.
- **Compiling counterexample**: For $(B, C, \alpha, \omega, c_1, c_2) = (-2, 0, 1, 1, 1, 1)$ (`a_0 = 0`, `a_1 = 12`, `a_2 = -18`, `\sigma = 65`), evaluating `sCDGKPOde6 1 1 65` on the un-squared expression `printedAnsatz28` at $\xi = 0$ gives `24597 / 2 ≠ 0` (`errata_eq28_missing_square_at_zero`).
- **Formalization**: Formalized with the squared quadratic term in `expansionProfile` ([TravelingWaveSolutions.lean](Papers/arxiv_2608_04846/TravelingWaveSolutions.lean)), proved to solve `sCDGKPOde6`, `sCDGKPOde8`, and `sCDGKPPDE` in `isSCDGKPSolutionOn_expansionProfile`.

---

### 3. Placement of the Integration Constant in the First-Order Trial Equation (Eq. (3.4))

- **Source location**: `arXiv:2608.04846v1` (`paper3.3.tex`), Section 3, Eq. (3.4), line 443.
- **Note**: Taking square roots in the first integral $(u')^2 = 2 p_0 u + p_1 u^2 + \frac{2 p_2}{3} u^3 + d_0$ (unlabeled Eq. (3.3), line 439) places $+ d_0$ inside the radical with a $\pm$ sign, $u' = \pm\sqrt{2 p_0 u + p_1 u^2 + \frac{2 p_2}{3} u^3 + d_0}$, whereas Eq. (3.4) writes $u' = \sqrt{2 p_0 u + p_1 u^2 + \frac{2 p_2}{3} u^3} + d_0$ with $+ d_0$ outside the square root.
- **Compiling counterexample**: On the paper's own algebraic branch (Eq. (3.6)) at $R = 1$, where $(p_0, p_1, p_2, d_0) = (3/2, 1, -3/2, 4)$ and $(\alpha, \omega, \sigma) = (1, 1, -88)$, at $u = 0$ the true first integral $(u')^2 = 4$ gives $u' \in \{2, -2\}$, whereas `printedTrialRhs34 (3 / 2) 1 (-(3 / 2)) 4 0 = 4`, whose square is $16 \neq 4$ (`errata_eq34_counterexample`).
- **Formalization**: `IsQuadTrialODESolOn` in [PolynomialTrialAndHamiltonian.lean](Papers/arxiv_2608_04846/PolynomialTrialAndHamiltonian.lean) uses the squared first-integral identity $(u')^2 = 2 p_0 u + p_1 u^2 + \frac{2}{3} p_2 u^3 + d_0$, which yields the exact five-equation algebraic system (Eq. (3.5)) in `sCDGKPOde6_eq_trialPoly`.

---

### 4. Equilibrium Coordinates and Saddle/Center Classification in Subsection 3.1 (Cases 2–4)

- **Source location**: `arXiv:2608.04846v1` (`paper3.3.tex`), Subsection 3.1, Cases 2–4, lines 503–509 (and the unlabeled Jacobian determinant display Eq. (3.9) at line 494 of `paper3.3.tex`, which writes $s_1, s_2$ for $p_1, p_2$).
- **Discrepancies**:
  1. **Saddle vs. center assignment in Cases 2–4**: Whenever $p_2 < 0$ (such as $p_2 = -3/2$ from Eq. (3.6)) and the discriminant $\Delta = p_1^2 - 4 p_2 p_0 > 0$, the two equilibria $E_1 = \left(\frac{-p_1 + \sqrt{\Delta}}{2 p_2}, 0\right)$ and $E_2 = \left(\frac{-p_1 - \sqrt{\Delta}}{2 p_2}, 0\right)$ satisfy $u(E_1) < u(E_2)$ and
     $$\det DF(E_1) = -(p_1 + 2 p_2 u(E_1)) = -\sqrt{\Delta} < 0, \qquad \det DF(E_2) = -(p_1 + 2 p_2 u(E_2)) = +\sqrt{\Delta} > 0.$$
     Consequently, across all four parameter-sign quadrants (including Cases 2, 3, and 4), the left equilibrium $E_1$ is a saddle point and the right equilibrium $E_2$ is a center, reversing the center-left / saddle-right assignments stated in Cases 2, 3, and 4.
  2. **Numerical coordinates and discriminant condition when $p_0 < 0$**: For $p_2 = -3/2$, at Case 2 parameters $(p_0, p_1) = (-0.5, -4.5)$, the roots of $-\frac{3}{2} u^2 - \frac{9}{2} u - \frac{1}{2} = 0$ are $\frac{-9 \pm \sqrt{69}}{6} \approx (-2.8844, -0.1156)$ (both strictly negative, neither equal to $2.745$); at Case 4 parameters $(p_0, p_1) = (-0.5, 4.5)$, the roots are $\frac{9 \mp \sqrt{69}}{6} \approx (0.1156, 2.8844)$ (neither $0.121$ nor $2.745$ annihilates $p_2 u^2 + p_1 u + p_0$). In addition, when $p_0 < 0$ and $p_2 = -3/2$, real equilibria exist only under the discriminant condition $\Delta = p_1^2 + 6 p_0 \ge 0$.
- **Compiling counterexamples**: Proved in `errata_bifurcation_saddle_center_all_quadrants`, `errata_case2_numerical_witness`, `errata_case4_numerical_witness`, and `errata_quadrant2_quadrant4_empty_equilibria` ([ErrataCounterexamples.lean](Papers/arxiv_2608_04846/ErrataCounterexamples.lean)).
- **Formalization**: Formalized in `equilibria_classification_of_neg_p2`, `lyapunovStable_eqPoint2`, and `quadrant1_root_signs`–`quadrant4_root_signs` ([PolynomialTrialAndHamiltonian.lean](Papers/arxiv_2608_04846/PolynomialTrialAndHamiltonian.lean)).

---

### 5. Implicit Conventions and Algebraic Branch Structure in Section 3 (Eqs. (3.5)–(3.6))

- **Real cube-root convention**: In Eq. (3.6), the expressions $(-\sigma + \alpha \omega^2)^{1/3}$ and $(-\sigma + \alpha \omega^2)^{2/3}$ are interpreted via the real odd cube root `realCbrt` (`trialRateR`), ensuring real solutions of Eq. (3.5) for all real values of $-\sigma + \alpha \omega^2$, including negative values (`satisfiesTrialAlgebraicSystem_eq36`).
- **Branch classification and the $p_1 = 0$ Weierstrass branch**: The fifth algebraic equation of Eq. (3.5) factors as `trialPolyEq4 p2 = 0 ↔ p2 = -3/2 ∨ p2 = -1 ∨ p2 = -3` (`trialPolyEq4_eq_zero_iff`). On the paper's branch $p_2 = -3/2$, the algebraic system splits into two exact families (`satisfiesTrialAlgebraicSystem_dichotomy_of_p2_eq`):
  - the paper's $p_1 \neq 0$ cube-root family Eq. (3.6), which is uniquely determined when $p_1 \neq 0$ (`satisfiesTrialAlgebraicSystem_unique_of_p2_eq`), and
  - the $p_1 = 0$ Weierstrass branch (`satisfiesTrialAlgebraicSystem_weierstrass_branch`), where $p_0 = 0$ and $d_0 = (\alpha \omega^2 - \sigma) / 39$ (so $u'' = -\frac{3}{2} u^2$, $(u')^2 = -u^3 + d_0$).

## Source & Attribution

- **Title**: *Qualitative analysis, chaotic structure and exact solution of the nonlinear seventh-order Caudrey-Dodd-Gibbon-KP equation*
- **Author(s)**: S. S. Samanta, S. Sahoo, Vijil Kumar, Rajib Mia
- **Copyright**: Copyright © 2026 S. S. Samanta, S. Sahoo, Vijil Kumar, Rajib Mia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04846 (`arXiv:2608.04846v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This formalization covers the analytical and dynamical results of S. S. Samanta, S. Sahoo, Vijil Kumar, and Rajib Mia, *"Qualitative analysis, chaotic structure and exact solution of the nonlinear seventh-order Caudrey-Dodd-Gibbon-KP equation"* (`arXiv:2608.04846v1`, compiled source `paper3.3.tex`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_04846`.

- **Scope boundary**: All symbolic PDE/ODE reductions, exact traveling-wave solution families (both hyperbolic-exponential and trigonometric periodic branches), polynomial trial algebraic reductions, planar symplectic Hamiltonian conservation laws, Jacobian saddle/center classifications, nonlinear Lyapunov stability theorems, Cauchy–Lipschitz trajectory-separation and sensitivity equations, three-dimensional frequency-drift reductions, recurrence-matrix properties, discrete Fourier power-spectrum identities, and formalization notes counterexamples are formalized and proved under standard Lean axioms. Numerical ODE integrations, numerical box-counting dimension estimates (`1.689`), and graphical phase-portrait plots from Subsections 3.2–3.7 are outside the scope of symbolic theorem proving, while the underlying mathematical definitions and identities for recurrence plots and discrete Fourier power spectra are formalized directly.

## Section-to-Module Mapping

| Source Section / Equations | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.5)), Section 2 (Eqs. (2.2), (2.6), (2.7)) | [Equation.lean](Papers/arxiv_2608_04846/Equation.lean) | Defines the `(2 + 1)`-dimensional sCDG-KP PDE `sCDGKPPDE` on `TauCeti.CoordinateSpace 3`, the eighth-order traveling-wave ODE `sCDGKPOde8`, the exact twice-integrated sixth-order ODE `sCDGKPOde6`, the chain-rule reduction `sCDGKPPDE_travelingWaveMap_eq`, `sCDGKPOde8_eq_iteratedDeriv_two_sCDGKPOde6`, PDE solution lifting `isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn`, and homogeneous balance `homogeneousBalance_eq_two` (`N = 2`). |
| Section 2 (Eqs. (2.4), (2.5), (2.8)–(2.11)) | [TravelingWaveSolutions.lean](Papers/arxiv_2608_04846/TravelingWaveSolutions.lean) | Formalizes the auxiliary second-order linear ODE `IsAuxLinearODESolOn`, the Riccati transformation `auxRatio` (`isAuxRiccatiSolOn_auxRatio`), the `N = 2` expansion `expansionProfile` with coefficients `coeffA0`, `coeffA1`, `coeffA2`, `waveSpeedSigma`, the Case 1 (`B^2 - 4C > 0`) hyperbolic-exponential family `case1WaveSolution` (including global smoothness `isSCDGKPSolution_case1WaveSolution_global` and non-constant witnesses for `α = ±1`), and the Case 2 (`B^2 - 4C < 0`) periodic trigonometric family `case2WaveSolution` (`case2Profile_periodic`). |
| Section 3 & Subsection 3.1 (Eqs. (3.1)–(3.9); Eqs. (3.3) and (3.9) are unlabeled in `paper3.3.tex`) | [PolynomialTrialAndHamiltonian.lean](Papers/arxiv_2608_04846/PolynomialTrialAndHamiltonian.lean) | Proves the polynomial trial reduction `sCDGKPOde6_eq_trialPoly`, the exact real cube-root solution `satisfiesTrialAlgebraicSystem_eq36` (`realCbrt`) and branch classification `trialPolyEq4_eq_zero_iff` / `satisfiesTrialAlgebraicSystem_dichotomy_of_p2_eq`, equivalence of the 2D dynamical system `planarWaveField` with `(TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField waveHamiltonian`, energy conservation `waveHamiltonian_const_along_orbit`, Jacobian determinant `planarWaveJacobian_det`, saddle/center classification and nonlinear Lagrange–Dirichlet Lyapunov stability `equilibria_classification_of_neg_p2` / `lyapunovStable_eqPoint2`, four-quadrant root sign theorems, and saddle-node coalescence. |
| Subsections 3.2–3.7 (Eqs. (3.10), (3.11)) | [ChaoticDynamicsAndDiagnostics.lean](Papers/arxiv_2608_04846/ChaoticDynamicsAndDiagnostics.lean) | Formalizes the periodically forced system `perturbedWaveField` (`IsPerturbedWaveSolOn`), forced energy balance `hasDerivAt_perturbedEnergy`, zero spatial divergence `perturbedWaveField_spatialDivergence_eq_zero`, local Picard–Lindelöf existence `exists_local_perturbedWaveSol`, trajectory separation for distinct initial conditions `perturbedWaveSol_ne_of_ne_initial`, the forcing-free variational equation `isPerturbedWaveSolOn_diff_variational`, the 3D extended system `IsExtended3DWaveSolOn`, recurrence matrix identities (`recurrenceMatrix_symm`, `recurrenceMatrix_diag`, `recurrenceMatrix_periodic_diag`), and discrete Fourier power-spectrum Parseval identity `powerSpectrum_parseval`. |
| Sections 2–3 formalization notes & adjusted formulations | [ErrataCounterexamples.lean](Papers/arxiv_2608_04846/ErrataCounterexamples.lean) | Provides compiling counterexamples and adjusted formulations for the misprinted twice-integrated ODE (Eq. (2.7) and Section 3), the omitted square in Eq. (2.8), the radical placement in Eq. (3.4), and the equilibrium coordinates and saddle/center assignments in Subsection 3.1 Cases 2–4. |
| Umbrella Export | [../arxiv_2608_04846.lean](Papers/arxiv_2608_04846/) | Re-exports all five formalization modules under `Papers.arxiv_2608_04846`. |
