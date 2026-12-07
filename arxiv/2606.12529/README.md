# Formalization of *Analytic approaches to perturbations of strongly coupled Yang-Mills plasma* (`arXiv:2606.12529v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Analytic approaches to perturbations of strongly coupled Yang-Mills plasma*
- **Authors**: Inês Aniceto, Paolo Arnaudo, Alex Ratcliffe, Michał Spaliński
- **Source**: `arXiv:2606.12529v2` (`https://arxiv.org/abs/2606.12529`)
- **Root Lean Module**: [`Papers/arxiv_2606_12529.lean`](Papers/arxiv_2606_12529/) (`namespace Papers.arxiv_2606_12529`)

## Source & Attribution

- **Title**: *Analytic approaches to perturbations of strongly coupled Yang-Mills plasma*
- **Author(s)**: Inês Aniceto, Paolo Arnaudo, Alex Ratcliffe, Michał Spaliński
- **Copyright**: Copyright (c) 2026 the author(s) (Inês Aniceto, Paolo Arnaudo, Alex Ratcliffe, Michał Spaliński; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12529 (`arXiv:2606.12529v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all analytical derivations, differential equation equivalences, connection formulas, contour period evaluations, Borel-Laplace and Stokes discontinuity theorems, and perturbative/transseries recurrences across **Sections 2–6** and **Appendices A–F** of `article.tex` (`arXiv:2606.12529v2`):

| Source Section / Appendix | Key Equations / Results | Lean Module(s) | Core Formalized Declarations |
| --- | --- | --- | --- |
| **Sec. 2** | Eqs. (2.3), (2.4), (2.7), (2.8), (2.9) | `Defs.lean`, `HeunSW.lean` | `scalarV0`, `scalarV2`, `scalarPotential`, `IsScalarQNMSolution`, `heunNormalPotential`, `IsHeunNormalSolution`, `qnmHeunT`, `qnmHeunC`, `qnmHeunA0`, `qnmHeunA1`, `qnmHeunAt`, `qnmHeunAInf`, `isHeunNormalSolution_comp_iff_isScalarQNMSolution`, `isScalarQNMSolution_symmetry`, `heunIndicialEq_iff`, `heunIndicial_cpow_ansatz`, `heunNormalPotential_sign_inv` |
| **Sec. 3.1–3.2** | Eqs. (3.2), (3.3), (3.4) | `HeunSW.lean` | `biltConnGammaFactor`, `biltConnectionCoeff`, `biltConn_vanishes_iff_quantCond`, `biltConn_qnm_vanishes_iff_quantCond`, `matoneAccessory`, `matoneAccessory_neg` |
| **Sec. 4.1** | Eqs. (4.3), (4.4), (4.8) | `ExactWKB.lean` | `IsRiccatiSolution`, `riccati_iff_schrodinger`, `wkbRiccatiSeq`, `wkbPlus`, `wkbMinus`, `wkbOdd`, `wkbEven`, `wkbMinus_eq_neg_one_pow_mul_wkbPlus`, `riccati_even_eq_neg_deriv_odd_div` |
| **Sec. 4.2–4.3** | Eqs. (4.13), (4.14), (4.16), (4.18), (4.19), (4.20) | `ExactWKB.lean`, `ContourPeriods.lean` | `scalarV0_eq_zero_iff`, `deriv_scalarV0_at_turning`, `one_sub_sq_sector_signs`, `double_pole_residue_signs`, `stokesPosMat`, `stokesNegMat`, `normMat`, `spiral_limit`, `plusConnMat_eq`, `minusConnMat_eq`, `eqc_plus_equiv`, `eqc_minus_equiv`, `pnp_circleIntegral_eq`, `pnp_laurent_term_eq` |
| **Sec. 4.4** | Large-$q$ expansion of $\alpha$, leading-order quantisation condition, and leading frequency coefficient $\omega_1$ | `Defs.lean`, `FaaDiBrunoBell.lean`, `ContourPeriods.lean` | `wkbNu`, `wkbLeadingOmega1`, `wkbNu_eq_pi_gamma`, `wkbNu_ne_zero`, `leading_quantization_wkbLeadingOmega1`, `neg_half_cpow_leading_quantization`, `leading_alpha0_eq_hypergeometric` |
| **Sec. 4.5** | Double-scaling variables ($E$, $\mathcal{E}$, $\hbar$), $T_n(x)$ series, $\alpha_n$ expansion, and $E_n$ recurrence | `ResurgenceBell.lean` | `double_scaling_mul_eps`, `double_scaling_cube_pow_eq`, `double_scaling_s_sq_eq`, `wkbSeriesT`, `compWithScaledE`, `factorial_mul_seriesD_compWithScaledE`, `wkbAlphaCoeff`, `wkbAlphaCoeff_eq_zero_iff_recur`, `wkbESeries`, `wkbESeries_exists_unique` |
| **Sec. 5.1** | Shifted Borel transform, lateral Borel–Laplace summations, and two-parameter transseries | `BorelAiry.lean` | `shiftedBorelTransform`, `shiftedBorelTransform_neg_one_eq_borelTransformℂ`, `paperBorelLaplace`, `differentiableOn_paperBorelLaplace`, `tendsto_paperBorelLaplace_log_stokes`, `TwoParamTransseries`, `transseriesShiftOne`, `twoParamTransseries_disc_identity` |
| **Sec. 5.2** | Large-$N$ expansion of $\mathcal{E}$ | `TransseriesE.lean` | `wkbAlpha0RecipSeries`, `wkbLargeNInvSeries`, `wkbLargeNInvSeries_subst_right`, `wkbLargeNInvSeries_subst_left`, `coeff_even_wkbLargeNInvSeries` |
| **Sec. 5.3–5.4** | Expansion of $\mathrm{e}^\beta$, $\eta$ parameter, $\mathcal{T}_n$ transseries, and resummed $E_n$ recursion | `ResurgenceBell.lean`, `ContourPeriods.lean` | `wkbBetaTerm`, `exp_beta_eq_smul_completeBellSeries`, `pnp_double_scaling_beta_leading`, `wkbEta`, `one_add_exp_beta_factorization`, `coeff_logOf_one_add_eta_completeBell`, `wkbTransseriesT`, `wkbESeries_resummed_recurrence` |
| **Sec. 6.1 & 6.3** | Large-$q$ expansion of $\omega$ and Taylor series of $\omega$ around $q_*$ | `LargeQTaylor.lean` | `largeQSSeries`, `largeQOmegaOverQSeries`, `coeff_one_largeQOmegaOverQSeries_eq_wkbLeadingOmega1`, `evalBivarPolyPowerSeries`, `evalBivarPolyPowerSeries_linear_step`, `implicitPolyTaylorSeries`, `implicitPolyTaylorSeries_exists_unique`, `evalTaylorSeed_implicitPolyTaylorSeries` |
| **App. A** | Shifted mass variables, quantum Seiberg–Witten ODE, and fundamental mass dictionary | `HeunSW.lean` | `swShiftedMass`, `swQuantumODEPotential`, `IsSWQuantumCurveSolution`, `IsSWQuantumODESolution`, `isSWQuantumCurveSolution_iff_isSWQuantumODESolution`, `isSWQuantumODESolution_iff_isHeunNormalSolution`, `swHeunA0Sq_shiftedMass`, `swHeunC_shiftedMass`, `swClassicalCurvePoly`, `swQuantumODEPotential_tendsto_classical` |
| **App. B.1–B.2** | Fuchsian Heun equation, Floquet three-term recurrence, and Lisovyy–Naidiuk connection formula | `HeunRecurrence.lean` | `IsFuchsianHeunSolution`, `isHeunNormalSolution_mul_iff_isFuchsianHeunSolution`, `IsFloquetRecurrence`, `floquet_three_term_coeff_eq`, `floquet_cf_equation_of_solution`, `heunC0`, `heunC1`, `heunC2`, `floquet_expansion_matches_c0_c1_c2`, `isHeunNormalSolution_half_scaling`, `lnAlpha`, `lnBeta`, `lnRadicand`, `lnGammaPrefactor`, `lnCF`, `lnTruncatedConnProd`, `lnCF_half_scaling` |
| **App. C** | Nekrasov–Shatashvili instanton partition function and gauge mass dictionary | `NekrasovShatashvili.lean` | `boxArm`, `boxLeg`, `nsHyp`, `nsVec`, `nsTerm`, `nsInstantonCoeff1`, `nsInstantonCoeff2`, `nsF1`, `nsF2`, `tendsto_nsInstantonCoeff1`, `tendsto_nsInstantonCoeff2`, `ns_matone_matches_heunC0_c1_c2` |
| **App. D.1–D.2** | Plus/minus Stokes-graph connection formulas, boundary-condition matching, and uniform WKB Bessel/Hankel reduction | `ExactWKB.lean` | `spiral_partial_prod`, `spiral_limit`, `plusConnMat_eq`, `minusConnMat_eq`, `uniform_wkb_ode_via_schwarzian`, `besselRefPotential`, `bessel_scaled_ode_mu_two`, `besselPhiPlus`, `besselPhiMinus`, `bessel_hankel_mu_two_eq`, `bessel_hankel_mu_two_unique_K`, `eqc_plus_equiv`, `eqc_minus_equiv` |
| **App. D.3** | Leading period evaluation, $P(k, m)$ contour periods, low-order $S^+_j$ terms, and general $S_i$ polynomial structure | `Defs.lean`, `PeriodTheorem.lean`, `ContourPeriods.lean` | `wkbPoly`, `HasTotalDegBounds`, `wkbPoly_invariants`, `wkbPoly_odd_order_A_exponent_cpow`, `wkbBranchDomain`, `wkbSneg1Branch`, `wkbSneg1Branch_sq`, `wkbPlus_one_eq_paper`, `wkbPlus_two_eq_neg_paper`, `wkbPlus_three_eq_paper`, `wkbPlus_eq_evalBivarPoly`, `contourP`, `contourP_eq_gamma`, `contourP_eq_paper_trig`, `contourP4`, `contourP4_eq_paper_pochhammer`, `circleIntegral_neg_wkbCutSOddA_eq_laurent` |
| **App. E.1–E.2** | Faà di Bruno formula, Bell polynomial recurrences, $E^{4/3}$ expansion, small-$\delta$ log expansion, and $\mathcal{E}_\pm^{(n)}$ transseries recurrence | `FaaDiBrunoBell.lean`, `TransseriesE.lean` | `seriesD`, `faa_di_bruno_coeff_subst`, `incompleteBellPoly_succ_succ_range`, `completeBellPoly_succ_factorial_coeff`, `exp_subst_eq_completeBellSeries`, `seriesPow`, `seriesD_seriesPow_four_thirds`, `wkbE0ShiftInv`, `transBeta0Coeff`, `exp_beta0_factorization`, `transLogSeries`, `wkbTransEDelta`, `wkbTransEDelta_fixedPoint_and_recurrence`, `coeff_wkbTransEDelta_recurrence` |
| **App. F** | Airy ODE, transseries and asymptotic coefficients, and Taylor series recursion around $\kappa_0$ | `BorelAiry.lean` | `airyAi_ode`, `airyBi_ode`, `real_airyAi_ode`, `real_airyBi_ode`, `airyTransCoeff`, `airyTransCoeff_ode_cancellation`, `airyPartialSum_ode_remainder`, `isGevreySeries_airyTransCoeff`, `le_radius_borelTransform_airyTransCoeff`, `airyTaylorCoeff`, `airyTaylorCoeff_recur`, `airyAi_hasSum_taylorSeries`, `tendstoUniformlyOn_airyAi_taylorPartialSum`, `airyNormalized`, `airyRayLaplace`, `iteratedDeriv_airyRayLaplace_succ` |
| **Source Notes & Witnesses** | All verified source discrepancies and joint-hypothesis witnesses | `ErrataCounterexamples.lean`, `JointWitnesses.lean` | `erratum_swQuantumODE_leading_hbar_sq`, `erratum_fuchsianHeun_z_for_y`, `erratum_ns_u1_prefactor_sign`, `erratum_ns_arm_leg_swap`, `erratum_minusConnMat_missing_plus`, `erratum_app_eqc_intermediate_sign`, `erratum_bessel_hankel_wkb_basis`, `erratum_contourP_trig_phase`, `erratum_wkb_sneg1_and_s1_signs`, `erratum_alpha_m_missing_A_three_halves`, `erratum_E_recur_denominator_and_log_index`, `erratum_completeBell_and_transE_recur`, `witness_heun_qnm_equiv`, `witness_bilt_quantCond`, `witness_sw_quantum_curve_ode`, `witness_heun_gauge_and_floquet`, `witness_ns_matone_match`, `witness_riccati_solution`, `witness_exact_wkb_and_uniform_bessel`, `witness_period_theorem_and_contour_pnp`, `witness_resurgence_and_largeq_taylor`, `witness_borel_log_stokes_and_airy` |

### Scope Boundary

- **Computational tables and plots**: Empirical numerical tables and figures in the preprint—specifically Padé approximant pole plots, numerical QNM tables at concrete wave numbers and overtones, and numerical factorial-growth and Taylor-error benchmarks in Sections 3.3, 5.2, 6.2–6.3, and Appendix F—are numerical illustrations outside the deductive formalization scope. All analytical derivations, ODE and gauge equivalences, connection matrices, contour period evaluations, Borel-Laplace and Stokes discontinuity theorems, and formal/transseries recurrences are proved under standard Lean axioms.

## Formalization Notes

Nine minor typographical, sign, index, and prefactor discrepancies were identified in `article.tex` (`arXiv:2606.12529v2`) during its formalization in `Papers.arxiv_2606_12529`. All algebraic and analytic equation discrepancies (Items 1–8) are paired with explicit counterexample theorems to the literal source expressions in `ErrataCounterexamples.lean`, while purely syntactic or notational typos (the omitted `= 0` at `article.tex:1678`, unbound variable `s` at `article.tex:1799`, sector subscript $D_3$ at `article.tex:2078`, and undefined index $b_1^{(1)}$ at `article.tex:2673`) and every consistent mathematical statement are documented and verified directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Appendix A (`article.tex:1590`, quantum Seiberg-Witten ODE): Spurious Leading $\hbar^2$ in the Quantum Seiberg-Witten ODE

- **Source location**: `article.tex:1590` (Appendix A, quantum Seiberg-Witten ODE, `arXiv:2606.12529v2`).
- **Literal source expression (`arXiv:2606.12529v2`)**:
  $$\hbar^2\,\psi''(y) - \frac{1}{4 y^2 \hbar^2 (t - (t+1)y + y^2)^2}\bigl[\dots\bigr]\psi(y) = 0.$$
  Because the potential denominator already contains $\hbar^2$ (matching the $\hbar \to 0$ classical Seiberg-Witten curve at `article.tex:1624–1632` and the Heun normal-form dictionary at `article.tex:1598–1608`), the leading coefficient on $\psi''(y)$ should be $1$ rather than $\hbar^2$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2606_12529.erratum_swQuantumODE_leading_hbar_sq` exhibits explicit parameters (`M₁ = 2`, `M₂ = 0`, `M₃ = 0`, `M₄ = 0`, `t = 3`, `hbar = 2`, `lam = 2`, `y = 2`) and `ψ(w) = w^2 - 2` satisfying the normalized ODE `Papers.arxiv_2606_12529.IsSWQuantumODESolution` for which $\hbar^2 \psi''(y) + V_{\mathrm{SW}}(y)\psi(y) \neq 0$.
- **Repaired formalization (`Papers/arxiv_2606_12529/HeunSW.lean`)**: `Papers.arxiv_2606_12529.IsSWQuantumODESolution` (`deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y = 0`) and `Papers.arxiv_2606_12529.isSWQuantumCurveSolution_iff_isSWQuantumODESolution`.

### 2. Appendix B.1 (`article.tex:1655`, `article.tex:1678`): Variable Typo in Fuchsian Heun ODE and Omitted `= 0` in Three-Term Recurrence

- **Source locations**: `article.tex:1655` and `article.tex:1678` (Appendix B.1, Fuchsian Heun ODE and Floquet three-term recurrence, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:1655`, the Fuchsian Heun equation writes
     $$w''(y) + \left(\frac{\gamma}{y} + \frac{\delta}{y-1} + \frac{\epsilon}{y-t}\right)w'(y) + \frac{\alpha\,\beta\,z - q_{\text{Heun}}}{y(y-1)(y-t)}\,w(y) = 0,$$
     using `z` instead of the independent variable `y` in the numerator term $\alpha\,\beta\,y - q_{\text{Heun}}$.
  2. At `article.tex:1678`, the three-term recurrence for the Laurent coefficients $d_k$ of the Floquet ansatz is printed as an expression without `= 0`:
     $$A_k\,d_{k-1} - B_k\,d_k + t\,C_k\,d_{k+1}.$$
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2606_12529.erratum_fuchsianHeun_z_for_y` exhibits parameters (`a₀ = 0`, `a₁ = 0`, `aₜ = 0`, `aInf = 0`, `t = 2`, `c = -5/2`, `y = 3`, `z = 4`, `w = fun _ ↦ 1`) satisfying the Fuchsian Heun ODE in `y` (`Papers.arxiv_2606_12529.IsFuchsianHeunSolution`) for which substituting `z` leaves a nonzero residual.
- **Repaired formalization (`Papers/arxiv_2606_12529/HeunRecurrence.lean`)**: `Papers.arxiv_2606_12529.IsFuchsianHeunSolution` uses `heunAlpha * heunBeta * y - heunQ`, and `Papers.arxiv_2606_12529.IsFloquetRecurrence` states `floquetA ... k * d (k - 1) - floquetB ... k * d k + t * floquetC ... k * d (k + 1) = 0` (`Papers.arxiv_2606_12529.floquet_three_term_coeff_eq`, `Papers.arxiv_2606_12529.floquet_cf_equation_of_solution`).

### 3. Appendix C (`article.tex:1791`, `article.tex:1798–1799`, `article.tex:1819`): Arm/Leg Swap, Unbound Variable in $z_{\text{vec}}$, and $U(1)$ Prefactor Sign

- **Source locations**: `article.tex:1791`, `article.tex:1798–1799`, and `article.tex:1819` (Appendix C, Nekrasov-Shatashvili conventions, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:1791`, for a Young diagram $Y$ with column heights $(Y_1 \ge Y_2 \ge \dots)$ and row lengths $(Y'_1 \ge Y'_2 \ge \dots)$ and box $(i, j)$, the arm and leg lengths are printed with swapped roles:
     $$A_Y(i, j) = Y_j - i, \qquad L_Y(i, j) = Y'_i - j.$$
  2. At `article.tex:1798–1799`, the second product in the vector multiplet contribution $z_{\text{vec}}(\vec{a}, \vec{Y})$ over $t \in Y_j$ writes
     $$\prod_{t \in Y_j} \frac{1}{-a_j + a_i + \epsilon_1(L_{Y_i}(t) + 1) - \epsilon_2 A_{Y_j}(s)},$$
     leaving $s$ unbound in $A_{Y_j}(s)$ instead of evaluating $A_{Y_j}(t)$.
  3. At `article.tex:1819`, the $U(1)$ stripping factor inside the instanton free energy $F(t)$ is printed as
     $$(1 - t)^{-2\epsilon_2^{-1}\left(\frac{1}{2} + a_1\right)\left(\frac{1}{2} + a_t\right)}$$
     with $\frac{1}{2} + a_t$ rather than $\frac{1}{2} - a_t$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2606_12529.erratum_ns_arm_leg_swap` defines `Papers.arxiv_2606_12529.nsVecSwapped` with the swapped arm/leg convention of `article.tex:1791`. At `(a₀, a₁, a) = (0, 0, 2)` (with `aₜ = 1, aInf = 0`), `tendsto_nsInstantonCoeff2Swapped_sq_at_two` proves that the scaled 2-instanton combination `ε₂² (Z₂ - Z₁² / 2)` converges to `225 / 512 ≠ 0` along `𝓝[≠] 0`, so the `ε₂⁻²` pole fails to cancel and no finite `ε₂ → 0` free-energy coefficient `F₂` exists (or can equal `heunC2 0 0 2`).
  - `Papers.arxiv_2606_12529.erratum_ns_u1_prefactor_sign` proves at `(a₀, a₁, a) = (0, 0, 2)` (with `aₜ = 1, aInf = 0`) that subtracting `-2 * (1 / 2 + a₁) * (1 / 2 + aₜ)` from the 1-instanton free-energy coefficient `nsF1` does not equal `heunC1 a₀ a₁ a`.
- **Repaired formalization (`Papers/arxiv_2606_12529/NekrasovShatashvili.lean`)**: `Papers.arxiv_2606_12529.boxArm` ($A_Y(i, j) = Y'_i - j$), `Papers.arxiv_2606_12529.boxLeg` ($L_Y(i, j) = Y_j - i$), `Papers.arxiv_2606_12529.nsVec` (using $A_{Y_j}(t)$), and `Papers.arxiv_2606_12529.ns_matone_matches_heunC0_c1_c2` (with exponent $-2\epsilon_2^{-1}(\frac{1}{2} + a_1)(\frac{1}{2} - a_t)$, establishing exact equality with `heunC0`, `heunC1`, and `heunC2`).

### 4. Appendix D.1 (`article.tex:2078`, `article.tex:2224`): Sector Subscript Typo and Omitted `+` in Minus Connection Matrix

- **Source locations**: `article.tex:2078` and `article.tex:2224` (Appendix D.1, minus Stokes-graph connection formula, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:2078`, the lower component of the WKB column vector prior to crossing out of Stokes region $D_4$ is printed as $\psi_{\sqrt{1-s^2}, D_3}^-$ instead of $\psi_{\sqrt{1-s^2}, D_4}^-$.
  2. At `article.tex:2224`, the `(0, 1)` entry of the minus Stokes graph connection matrix is printed as
     $$\mathrm{i}(1 - \mathrm{e}^{-\pi q s})^{-1}(\mathrm{e}^\alpha + \mathrm{e}^{\beta - \pi q s})\,\mathrm{i}\,\mathrm{e}^{\beta},$$
     omitting the `+` operator before $\mathrm{i}\,\mathrm{e}^{\beta}$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2606_12529.erratum_minusConnMat_missing_plus` proves at `(α, β, q, s) = (0, 0, 1, 1)` that the literal product `(Complex.I * (1 - Complex.exp (-Real.pi * 1 * 1))⁻¹ * (Complex.exp 0 + Complex.exp (0 - Real.pi * 1 * 1))) * (Complex.I * Complex.exp 0)` does not equal `minusConnMat 0 0 1 1 0 1`.
- **Repaired formalization (`Papers/arxiv_2606_12529/ExactWKB.lean`)**: `Papers.arxiv_2606_12529.minusConnMat` and `Papers.arxiv_2606_12529.minusConnMat_eq` establish the `(0, 1)` entry `Complex.I * (1 - Complex.exp (-Real.pi * q * s))⁻¹ * (Complex.exp α + Complex.exp (β - Real.pi * q * s)) + Complex.I * Complex.exp β`.

### 5. Appendix D.2 (`article.tex:2256–2268`, `article.tex:2320`, `article.tex:2325–2326`): Hankel Indices/Signs and Intermediate Boundary-Condition Displays

- **Source locations**: `article.tex:2256–2268` (Appendix D.2, intermediate boundary-condition displays), `article.tex:2320` (Bessel-to-Hankel decomposition), and `article.tex:2325–2326` (WKB Hankel basis definitions, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:2320`, the decomposition of $J_2(q\xi^{1/2})$ into Hankel functions is written $\frac{\xi^{1/2}}{2(\xi')^{1/2}}(H_1^{(2)}(q\xi^{1/2}) + H_2^{(2)}(q\xi^{1/2}))$ instead of $H_2^{(1)}(q\xi^{1/2}) + H_2^{(2)}(q\xi^{1/2})$, and the WKB Hankel basis display (`article.tex:2325–2326`) writes
     $$\varphi_0^+(\xi) = -\sqrt{\pi}\,\xi^{1/2}\,H_1^{(2)}(q\xi^{1/2}), \qquad \varphi_0^-(\xi) = -i\sqrt{\pi}\,\xi^{1/2}\,H_1^{(2)}(q\xi^{1/2}),$$
     using order `1` instead of `2` (and $H_1^{(2)}$ instead of $H_2^{(1)}$ in $\varphi_0^+$) and `-i` instead of `+i` in $\varphi_0^-$, which would make $\varphi_0^+ + \mathrm{i}\varphi_0^-$ vanish identically instead of reproducing $J_2(q\xi^{1/2})$.
  2. At `article.tex:2256–2268`, the intermediate boundary-condition displays swap the plus and minus Stokes graph labels and flip the sign of $e^\beta$ ($\mathrm{e}^\alpha - \mathrm{e}^\beta - \mathrm{i}K = 0$ and $\mathrm{e}^{-\alpha} - \mathrm{e}^\beta + \mathrm{i}K^{-1} = 0$) before Eq. (4.18) (`article.tex:794`) recovers $\mathrm{e}^{\mp\alpha} + \mathrm{e}^\beta + 1 = 0$ at $K = \mathrm{i}$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2606_12529.erratum_bessel_hankel_wkb_basis` proves that the literal `article.tex:2325–2326` functions satisfy `φPlusPaper q ξ + Complex.I * φMinusPaper q ξ = 0` for all `q, ξ`, whereas `besselPhiPlus 1 1 + Complex.I * besselPhiMinus 1 1 ≠ 0`.
  - `Papers.arxiv_2606_12529.erratum_app_eqc_intermediate_sign` proves at `α = 0, β = Real.log 2, K = Complex.I` that `Complex.exp α - Complex.exp β - Complex.I * K = 0` whereas `Complex.exp (-α) + Complex.exp β + 1 ≠ 0`.
- **Repaired formalization (`Papers/arxiv_2606_12529/ExactWKB.lean`)**: `Papers.arxiv_2606_12529.besselPhiPlus` ($\varphi_0^+(\xi) = -\sqrt{\pi}\,\xi^{1/2}\,H_2^{(1)}(q\xi^{1/2})$), `Papers.arxiv_2606_12529.besselPhiMinus` ($\varphi_0^-(\xi) = +\mathrm{i}\sqrt{\pi}\,\xi^{1/2}\,H_2^{(2)}(q\xi^{1/2})$), `Papers.arxiv_2606_12529.bessel_hankel_mu_two_eq`, `Papers.arxiv_2606_12529.bessel_hankel_mu_two_unique_K`, `Papers.arxiv_2606_12529.eqc_plus_equiv`, and `Papers.arxiv_2606_12529.eqc_minus_equiv`.

### 6. Appendix D.3 (`article.tex:2411`, `article.tex:2416`, `article.tex:2418`, `article.tex:2461`): Contour Phase, $S^+_{-1}/S^+_1$ Signs, and $A^{3/2}$ Prefactor

- **Source locations**: `article.tex:2411` (Appendix D.3, trigonometric formula for $P(k, m)$), `article.tex:2416` & `article.tex:2418` (low-order $S^+_j$ terms), and `article.tex:2461` (`arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:2411`, the Beta-function formula for $P(k, m) = \oint_\gamma u^k (1 - u^2)^m\,\mathrm{d}u$ ($k, m \in \mathbb{Z} + \frac{1}{2}$) writes the phase factor $\mathrm{e}^{\pi\mathrm{i}(m + k/2 + 3/2)}$ instead of $\mathrm{e}^{\pi\mathrm{i}(m + k/2 + 1/2)}$ (an extra sign $-1$).
  2. At `article.tex:2416`, $S^+_{-1}(z)$ is written as $\sqrt{\frac{s^2 - 1 + z^2}{4z(z^2 - 1)^2}}$, whose square equals $-V_0(z)$ rather than $+V_0(z)$, and at `article.tex:2418`, $S^+_1(z)$ is written with the opposite overall numerator sign from the Riccati recursion generated by the `article.tex:2416` radical `wkbSneg1Branch` ($S_{-1}^2 = -V_0(z)$, whereas $S^+_2(z)$ at `article.tex:2419–2420` matches that `wkbSneg1Branch` Riccati recursion verbatim, and switching to $\sqrt{+V_0(z)} = \mathrm{i}\cdot\mathrm{wkbSneg1Branch}$ scales $S^+_i$ by $(-\mathrm{i})^i$).
  3. At `article.tex:2461`, the finite sum for $\alpha_m = \oint_{\gamma_\alpha} S_{\mathrm{odd}, 2m-1}(z)\,\mathrm{d}z$ is written as $\alpha_m = \sum_{k=0}^{2m-1} c_{m, 2m-k}\,A^{2k - 3m}$, omitting the overall factor $A^{3/2} = (1 - s^2)^{3/4}$ present in the Section 4.4 large-$q$ expansion of $\alpha$ (`article.tex:898`).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2606_12529.erratum_contourP_trig_phase` proves at `k₀ = 0, m₀ = 0` that the `article.tex:2411` phase evaluates to `-contourP 0 0 ≠ contourP 0 0`.
  - `Papers.arxiv_2606_12529.erratum_wkb_sneg1_and_s1_signs` proves at `s = 0, z = 2` that the square of `article.tex:2416` equals $1/24 \neq -1/24 = V_0(0, 2)$ and that `wkbPlus scalarV2 (wkbSneg1Branch 0) 2 2` does not equal the `article.tex:2418` expression.
  - `Papers.arxiv_2606_12529.erratum_alpha_m_missing_A_three_halves` proves at `m = 1, A = 4` that $A^{3/2} A^{2(0) - 3(1)} \neq A^{2(0) - 3(1)}$.
- **Repaired formalization (`Papers/arxiv_2606_12529/PeriodTheorem.lean` and `Papers/arxiv_2606_12529/ContourPeriods.lean`)**: `Papers.arxiv_2606_12529.contourP_eq_paper_trig` (using phase `m + k / 2 + 1 / 2`), `Papers.arxiv_2606_12529.wkbSneg1Branch_sq` ($S^+_{-1}(z)^2 = -V_0(z)$), `Papers.arxiv_2606_12529.i_mul_wkbSneg1Branch_sq` ($(\mathrm{i} S^+_{-1}(z))^2 = V_0(z)$), `Papers.arxiv_2606_12529.wkbPlus_two_eq_neg_paper` (proving `wkbPlus` generated by `wkbSneg1Branch` at order `1` is the exact negative of `article.tex:2418`), `Papers.arxiv_2606_12529.wkbPlus_three_eq_paper` (proving `wkbPlus` generated by `wkbSneg1Branch` at order `2` matches `article.tex:2419–2420` verbatim), `Papers.arxiv_2606_12529.wkbPlus_i_mul_branch_eq` ($(-\mathrm{i})^i$ scaling for $\mathrm{i}\cdot\mathrm{wkbSneg1Branch}$), `Papers.arxiv_2606_12529.wkbPoly_odd_order_A_exponent_cpow`, and `Papers.arxiv_2606_12529.circleIntegral_neg_wkbCutSOddA_eq_laurent` (including $(1 - s^2)^{3/4}$).

### 7. Sections 4.5, 5.3, and 5.4 (`article.tex:1021`, `article.tex:1179`, `article.tex:1263`): Recurrence Denominator and Non-Perturbative Log Index

- **Source locations**: `article.tex:1021` (Section 4.5, $E_n$ recurrence), `article.tex:1179` (Section 5.3), and `article.tex:1263` (Section 5.4, resummed $E_n$ recursion, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:1021` and `article.tex:1263`, the denominator of the $E_n$ recurrence is written $\mathcal{E}\bigl[\nu + D_1(T_0(E\mathcal{E}))\bigr]$ (resp. $\mathcal{E}\bigl[\nu + D_1(\mathcal{S}_\pm[\mathcal{T}_0^\pm](E\mathcal{E}))\bigr]$). By the chain rule (`Papers.arxiv_2606_12529.seriesD_one_compWithScaledE`), $D_1(T_0(E\mathcal{E})) = \mathcal{E}\,T_0'(\mathcal{E})\,E_1$, whereas the coefficient multiplying $E_n$ in the $\hbar^n$ expansion of $\alpha_n$ is $\mathcal{E}\bigl[\nu + T_0'(\mathcal{E})\bigr]$ (resp. $\mathcal{E}\bigl[\nu + \partial_x \mathcal{S}_\pm[\mathcal{T}_0^\pm](\mathcal{E})\bigr]$).
  2. At `article.tex:1179`, the intermediate logarithm is written $\log\!\left(1 + \eta \sum_{n=0}^\infty \frac{\hbar^n E^{4n/3}}{n!} B_n\right)$ starting at $n = 0$ ($B_0 = 1$) instead of $n = 1$ (which is corrected immediately in `article.tex:1180`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2606_12529.erratum_E_recur_denominator_and_log_index` proves via `seriesD_one_compWithScaledE` that for `nu = 1`, `eps = 1`, `tDeriv := fun _ _ ↦ 1`, and `E := 1 + 2 • PowerSeries.X`, `eps * (nu + seriesD 1 (compWithScaledE (tDeriv 0) eps E)) = 3 ≠ 2 = eps * (nu + tDeriv 0 1)`, and verifies that starting the truncated sum inside the logarithm at `n = 0` shifts the constant coefficient to `1 + η ≠ 1` at `η = 1 / 2`.
- **Repaired formalization (`Papers/arxiv_2606_12529/ResurgenceBell.lean`)**: `Papers.arxiv_2606_12529.wkbAlphaCoeff_eq_linear_add_rest`, `Papers.arxiv_2606_12529.wkbAlphaCoeff_eq_zero_iff_recur`, `Papers.arxiv_2606_12529.wkbESeries_exists_unique`, `Papers.arxiv_2606_12529.wkbESeries_resummed_recurrence`, `Papers.arxiv_2606_12529.one_add_exp_beta_factorization`, and `Papers.arxiv_2606_12529.coeff_logOf_one_add_eta_completeBell`.

### 8. Appendix E.1–E.2 (`article.tex:2516`, `article.tex:2573`, `article.tex:2598`): Complete Bell Recurrence, $1/n!$ in $\mathrm{e}^{\beta_0}$, and $(2\pi\mathrm{i})^{-k}$ in Transseries Recurrence

- **Source locations**: `article.tex:2516` (Appendix E.1), `article.tex:2573`, and `article.tex:2598` (Appendix E.2, $\mathcal{E}_\pm^{(n)}$ transseries recurrence, `arXiv:2606.12529v2`).
- **Literal source expressions (`arXiv:2606.12529v2`)**:
  1. At `article.tex:2516`, the complete exponential Bell polynomial recurrence writes
     $$B_{n+1}(f_1, \dots, n! f_n) = \sum_{i=0}^n \binom{n}{i} (i+1)! f_i B_{n-i}(f_1, \dots, (n-i)! f_{n-i}),$$
     writing $f_i$ instead of $f_{i+1}$ in the summand and truncating the left-hand side arguments at $n! f_n$ instead of $(n+1)! f_{n+1}$.
  2. At `article.tex:2573`, the small-$\delta$ expansion of $\mathrm{e}^{\beta_0(\mathcal{E}^\pm)}$ is written $\mathrm{e}^{\beta_0(\mathcal{E}^\pm)} = \delta \sum_{n=0}^\infty \delta^n B_n(\beta_0)$, omitting the factor $\frac{1}{n!}$.
  3. At `article.tex:2598`, the recurrence for $\mathcal{E}_\pm^{(n)}(N + 1/2)$ writes $(\mp 1)^k$ instead of $\bigl(\mp \frac{1}{2\pi\mathrm{i}}\bigr)^k$ arising from the $2\pi\mathrm{i}$ scaling of the argument in the inverse $\mathcal{E}$ relation (`article.tex:2561`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2606_12529.erratum_completeBell_and_transE_recur` establishes concrete counterexamples to all three literal expressions (at $n = 0$ for the complete Bell recurrence, at $n = 2$ for the missing $1/n!$ in $\exp(\delta)$, and at $k = 1$ for $(-1)^1 \neq (-1/(2\pi\mathrm{i}))^1$).
- **Repaired formalization (`Papers/arxiv_2606_12529/FaaDiBrunoBell.lean` and `Papers/arxiv_2606_12529/TransseriesE.lean`)**: `Papers.arxiv_2606_12529.completeBellPoly_succ_factorial_coeff`, `Papers.arxiv_2606_12529.exp_beta0_factorization` (including $1/n!$), and `Papers.arxiv_2606_12529.coeff_wkbTransEDelta_recurrence` (including $(\mp 1 / (2\pi\mathrm{i}))^k$).

### 9. Appendix F (`article.tex:2673`): Initial Condition Index in the Airy Taylor Recursion

- **Source location**: `article.tex:2673` (Appendix F, prose following the Airy Taylor recursion around $\kappa_0$, `arXiv:2606.12529v2`).
- **Literal source expression (`arXiv:2606.12529v2`)**: Following $b_{\ell+2}^{(0)} = \ell\,b_{\ell-1}^{(0)} + \kappa_0\,b_\ell^{(0)}$ ($\ell \ge 0$), the prose states *"with $b_0^{(0)}$ and $b_1^{(1)}$ being initial conditions"*, writing $b_1^{(1)}$ instead of $b_1^{(0)} = \mathrm{Ai}'(\kappa_0)$.
- **Repaired formalization (`Papers/arxiv_2606_12529/BorelAiry.lean`)**: `Papers.arxiv_2606_12529.airyTaylorCoeff`, `Papers.arxiv_2606_12529.airyTaylorCoeff_recur`, and `Papers.arxiv_2606_12529.airyAi_hasSum_taylorSeries` formalize the Taylor coefficients $\{b_\ell^{(0)}\}_{\ell \ge 0}$ initialized by $b_0^{(0)} = \mathrm{Ai}(\kappa_0)$ and $b_1^{(0)} = \mathrm{Ai}'(\kappa_0)$.

## Canonical Upstream Carriers

This formalization builds directly on the following canonical upstream definitions and theorems across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Schwarzian derivative & conformal analysis**: `TauCeti.schwarzian` (`TauCeti.Analysis.Complex.Conformal.Schwarzian`)
- **Bessel & Hankel cylinder functions**: `Complex.besselJ`, `Complex.hankelH1`, `Complex.hankelH2` (`Mathlib.Analysis.SpecialFunctions.Bessel`, `PaperLib.Analysis.SpecialFunctions.Bessel`, `PaperLib.Analysis.CylinderFunction.Hankel`)
- **Airy functions**: `TauCeti.airyAi`, `TauCeti.airyBi`, `Real.airyAi`, `Real.airyBi` (`PaperLib.Analysis.SpecialFunctions.Airy`)
- **Hypergeometric, Gamma, and Beta functions**: `ordinaryHypergeometric`, `ascPochhammer`, `Complex.betaIntegral`, `Complex.Gamma` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`, `Mathlib.Analysis.SpecialFunctions.Gamma.Beta`, `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`)
- **Young diagrams**: `YoungDiagram` (`Mathlib.Combinatorics.Young.YoungDiagram`)
- **Bell polynomials & power series substitution**: `Combinatorics.incompleteBellPoly`, `Combinatorics.completeBellPoly`, `PowerSeries.completeBellSeries`, `PowerSeries.subst` (`PaperLib.Combinatorics.Enumerative.ExponentialBell`, `Mathlib.RingTheory.PowerSeries.Substitution`, `TauCeti.RingTheory.PowerSeries.Substitution`)
- **Gevrey-Borel resummation**: `Asymptotics.directionalBorelSum`, `PowerSeries.borelTransform` (`PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel`, `PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation`)
- **Complex contour homology**: `HomologyCauchy` (`TauCeti.Analysis.Contour.Cycle.HomologyCauchy`)
