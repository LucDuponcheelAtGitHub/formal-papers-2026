# Cumulative Euler Flows (`arXiv:2604.22073v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helge Kristian Jenssen, *Cumulative Euler flows* (`arXiv:2604.22073v1`,
2026-04-23).

All theorems, propositions, lemmas, remarks, and examples in the compiled paper are formalized
inside `namespace Papers.arxiv_2604_22073` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Five statement discrepancies identified in the compiled LaTeX source are documented with compiling
Lean counterexamples on intended-domain solutions and sharp amended theorems in
[Formalization Notes](#formalization-notes).

## Canonical Carriers & Upstream Reuse

The formalization states its definitions and theorems directly on shared library types:

- Multi-dimensional Euclidean domain and calculus: `EuclideanSpace ℝ (Fin n)`, `fderiv`,
  `gradient`, `deriv`, and `Matrix.hasFDerivAt_det` (`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`).
- Rank-one matrix identities for radial Jacobians: `Matrix.det_add_vecMulVec` and
  `Matrix.sherman_morrison_inv_add_smul_vecMulVec` (`PaperLib.LinearAlgebra.Matrix.Woodbury`).
- Compressible Euler equations and radial fields: `polytropicPressure`, `polytropicSoundSpeedSq`,
  `specificTotalEnergy`, `multiDSpecificTotalEnergy`, `multiDMassResidual`,
  `multiDMomentumResidual`, `multiDEnergyResidual`, `radialMassResidual`,
  `radialMomentumResidual`, `radialSoundSpeedResidual`, `IsRadialEulerSolution`,
  `radialUnitDir`, `radialScalarField`, and `radialVectorField`
  (`PaperLib.Analysis.CompressibleEuler.RadialEquations`).
- Measure theory, improper integration, Gaussian integrals, and bounded variation:
  `MeasureTheory.Integrable`, `MeasureTheory.IntegrableOn`, `intervalIntegral`,
  `integral_gaussian`, and `eVariationOn` / `BoundedVariationOn`.

## Section-to-Module Mapping

| Paper section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2 & 2.1 (Euler system & radial reduction) | `Papers/arxiv_2604_22073/EulerSystem.lean` | Non-conservative vs. conservative multi-D Euler equivalence (`isMultiDEulerNonCons_iff_conservative`), ideal polytropic gas thermodynamics (`idealGas_intEnergy_eq`, `idealGas_pressure_eq`, `soundSpeed_polytropic`), radial reduction (`isRadialEulerFlow_iff_multiD`, `isRadialEulerFlow_iff_isRadialEulerSolution`), and non-vacuity (`exists_isRadialEulerFlow_quiescent`). |
| Sections 3–4 (Lagrangian formulation & EOM) | `Papers/arxiv_2604_22073/Lagrangian.lean` | Jacobi's formula (`hasDerivAt_jacobianDet`), Lemma 3.1 scalar PDE (`lemma_scalar_pde`), exact Lagrangian mass/energy/pressure/entropy transport (`lagrangian_rho_solves_mass`, `lagrangian_eps_solves_intEnergy`, `lagrangian_p_solves_pressure`, `lagrangian_S_solves_entropy`), Lagrangian EOM equivalence (`isLagrangianEOM_iff_eulerMomentum`), and Remark 4.1 Galilean invariance (`isLagrangianEOM_galilean_shift`). |
| Sections 5–6 (Radial motions & separated flows) | `Papers/arxiv_2604_22073/RadialMotions.lean` | Radial Jacobian matrix/determinant/inverse transpose (`jacobianMatrix_radialMotion`, `jacobianDet_radialMotion`, `jacobianMatrix_radialMotion_inv_transpose`), radial EOM (`isLagrangianEOM_radialMotion_iff`, `radialEOM_generates_isRadialEulerFlow`), separated velocity and McVittie relation (`separated_velocity_eq`, `mcvittie_linear_velocity_separated`), forward separation of variables (`separated_radialEOM_separates`), Proposition 6.1 (`proposition_septd_vs_affine`, `proposition_septd_vs_affine_ne_zero`, `proposition_septd_vs_affine_zero`), and Note 1 (`erratum_separated_inverse_literal_counterexample`, `separated_inverse_repaired`). |
| Section 7 & Section 9 setup (Affine motions & invariants) | `Papers/arxiv_2604_22073/AffineSetup.lean` | Affine scale ODE (`IsAffineScaleODE`), Observation 7.1 (`observation_obs1_velocity`, `observation_obs1_accel`), Definition 7.1 accumulation (`IsAccumulatingMotion`, `IsRadialAccumulation`), total accumulation and pressure blowup (`affine_radial_accumulation_of_tendsto_zero`, `affine_pressure_blowup_of_tendsto_zero`), $\lambda \ne 0$ Euler flow and sign condition (`affineNonzero_isRadialEulerFlow`, `affineNonzero_sign_condition`), characteristic ODE (`affineNonzero_char_ode_iff`), first integral (`affineEnergy_const_of_ode`), threshold $a_0$ and turning radius $\alpha_*$ (`a_ge_aZero_of_init`, `alphaStar_le_one_of_pos`, `alphaStar_ge_one_of_neg`), and quadratic witness family (`alphaQuad_isAffineScaleODE`). |
| Section 8 ($\lambda = 0$ radial affine flows) | `Papers/arxiv_2604_22073/ZeroLambda.lean` | $\lambda = 0$ Euler flows (`affineZero_isRadialEulerFlow`), expanding vs. purely inertial accumulation (`affineZero_expanding_global`, `affineZero_accumulating`), Features (3)–(4) finite-mass vs. unbounded-temperature dichotomy (`affineZero_pos_inf_infinite_mass`, `affineZero_finite_mass_unbounded_temp`), 1-characteristic ODE and quadrature (`affineZero_oneChar_ode_iff`, `affineZero_oneChar_integral`), Example 8.1 (`example_lam_zero_power`, `example_lam_zero_const`, `example_lam_zero_const_linear`), and Note 2 (`erratum_ex_lam_0_inv_sq_literal_counterexample`, `example_lam_zero_inv_sq_repaired`). |
| Section 9.1 (Case (A): $\lambda > 0$) | `Papers/arxiv_2604_22073/CasePositiveLambda.lean` | Lower bound $\alpha \ge \alpha_*$, asymptotic speed, and no accumulation (`caseA_lower_bound_and_no_accumulation`), Remark 9.1 integrability (`caseA_remark_intgrbl`), quadrature formulas (`caseA_alpha_formula_pos_branch`, `caseA_alpha_formula_neg_branch`), Formalization note 3a (`erratum_caseA_post_stagnation_sign_counterexample`, `caseA_post_stagnation_formula_repaired`), global $C^2$ existence (`caseA_exists_global_solution`), Cases (Aa)/(Ab) (`caseAa_unbounded_velocity_far_field`, `caseAb_vacuum_interface`), Example 9.1 (`example_instant_blowup`), and Remark 9.2 smooth global 1D Gaussian Euler flow, uniform $L^1$/$BV$ smallness, and strict hyperbolicity (`instantBlowup1DRho`, `instantBlowup1D_isRadialEulerFlow`, `remark_instant_blowup_1d_formulas`, `remark_instant_blowup_1d_L1_BV_uniform`, `remark_instant_blowup_strict_hyperbolicity`). |
| Section 9.2 (Case (B): $\lambda < 0$) | `Papers/arxiv_2604_22073/CaseNegativeLambda.lean` | Case (B1) speed bound, integrability, quadrature, global expansion (B1a), and finite-time accumulation (B1b) (`caseB1_speed_gt_sqrt_a`, `caseB1_integrable`, `caseB1_alpha_formula`, `caseB1a_exists_global_expansion`, `caseB1b_exists_finite_accumulation`); Case (B2) Remark 9.2 integrability (`caseB2_remark_intgrbl2`), quadrature formulas (`caseB2_alpha_formula_pre_stagnation`, `caseB2b_alpha_formula`), Formalization note 3b (`erratum_caseB2a_post_stagnation_sign_counterexample`, `caseB2a_post_stagnation_formula_repaired`), stagnation-accumulation (B2a) and monotone accumulation (B2b) existence (`caseB2a_exists_stagnation_accumulation`, `caseB2b_exists_accumulation`), impossibility of exterior vacuum (`caseB_no_exterior_vacuum`), and Example 9.2 with 1-characteristic overtaking (`example_lam_neg_scale`, `example_lam_neg_oneChar`, `example_lam_neg_overtaking`). |
| Section 10 (1D non-affine cumulative flows) | `Papers/arxiv_2604_22073/NonAffine.lean` | Constant-in-space Jacobian ansatz characterization and EOM (`radialJacobian_constJacMotion`, `constJac_motion_characterization`, `constJacMotion_isRadialEOM_iff`, `constJacMotion_eom_1d_iff`), Note 4 and repaired 1D classification (`erratum_non_affine_dichotomy_counterexample`, `constJac_1d_classification_repaired`), explicit 1D non-affine motions and Eulerian flow verification (`nonAffinePsi_second_deriv`, `nonAffineMotion_solves_1d_eom`, `nonAffineMotion_generates_1d_euler`, `nonAffineMotion_unbounded_init_velocity`), global expansion and $\gamma \ge 2$ blow-away (`nonAffine_b_pos_global`, `nonAffine_b_neg_blow_away_gamma_ge_two`), and Note 5 with $1 < \gamma < 2$ finite-time accumulation (`nonAffine_b_neg_accumulation_repaired`, `erratum_non_affine_rc_sign_counterexample`). |

## Formalization Notes

The following five statement discrepancies were identified in the compiled LaTeX source
`Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`, submitted
2026-04-23). Each item is accompanied by a compiling Lean 4 counterexample on genuine solutions
satisfying all standing assumptions of the paper, together with a proof of the sharp repaired
statement.

---

### 1. Separated radial inverse map (`Section 6.1`, line 827)

- **Source statement (`arXiv:2604.22073v1`, line 827)**: For a separated radial motion
  $r = R(t, s) = \alpha(t) f(s)$ with invertible $f$, the paper writes the inverse
  position-to-label map as
  $$S(t, r) = f^{-1}\!\left(\frac{\alpha(t)}{r}\right).$$
- **Note**: Inverting $r = \alpha(t) f(s)$ for $s$ yields $f(s) = r / \alpha(t)$, so the
  ratio inside $f^{-1}$ is inverted in line 827 (note that lines 839 and 846 subsequently substitute
  the correct argument $r / \alpha(t)$ into $\tilde{p}$ and $\tilde{p}'$).
- **Lean counterexample**: `Papers.arxiv_2604_22073.erratum_separated_inverse_literal_counterexample`
  in `Papers/arxiv_2604_22073/RadialMotions.lean` (taking the non-quiescent $\lambda = 2$ separated
  solution $n = 3$, $\gamma = 5/3$, $\alpha(t) = \sqrt{2 t^2 + 1}$, $f(s) = s$,
  $\bar{p}(s) = e^{-s^2}$, $\bar{\rho}(s) = e^{-s^2}$, verified to satisfy $\alpha(0) = 1$,
  $\alpha(1) \ne 1$, $\ddot{\alpha} = 2\alpha^{-3}$, and `IsRadialEOM 3 (5 / 3)` for all
  $t \in \mathbb{R}$ and $s > 0$, where $R(0, S_{\mathrm{lit}}(0, 2)) = 1/2 \ne 2$ and
  $R(1, S_{\mathrm{lit}}(1, 2)) = 3/2 \ne 2$).
- **Formalized statement**: `Papers.arxiv_2604_22073.separated_inverse_repaired` proves
  $\alpha(t)\, f(f^{-1}(r / \alpha(t))) = r$ whenever $\alpha(t) \ne 0$, and Proposition 6.1
  (`proposition_septd_vs_affine`, `proposition_septd_vs_affine_ne_zero`,
  `proposition_septd_vs_affine_zero`) uses the repaired inverse $S(t, r) = f^{-1}(r / \alpha(t))$.

---

### 2. Missing multiplicative factor $m$ in singular $\lambda = 0$ 1-characteristics (`Section 8`, Example 8.1 `\label{ex_lam_0}`, line 1180)

- **Source statement (`arXiv:2604.22073v1`, line 1180)**: For $n = 3$, $\lambda = 0$, $b < 0$, and
  initial density $\bar{\rho}(s) = s^{-2}$, the paper derives from `\label{1-char_lam_0}` the
  1-characteristic formula
  $$r(t) = r(0)(1 + b t)\exp\!\left[1 - (1 + b t)^{-\frac{3(\gamma - 1)}{2}}\right].$$
- **Note**: Integrating $\int_{F(t)}^{r(0)} \xi^{-1}\,d\xi = \ln(r(0) / F(t))$ in
  `\label{1-char_lam_0}` gives
  $$\ln\!\left(\frac{r(0)}{F(t)}\right) = m\!\left[(1 + b t)^{-\frac{3(\gamma - 1)}{2}} - 1\right],
  \qquad m = \frac{2\sqrt{\gamma p_0}}{3|b|(\gamma - 1)},$$
  so the factor $m$ multiplies the bracket inside the exponential. Omitting $m$ fails the
  1-characteristic ODE whenever $m \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2604_22073.erratum_ex_lam_0_inv_sq_literal_counterexample`
  in `Papers/arxiv_2604_22073/ZeroLambda.lean` (taking $n = 3$, $\gamma = 5/3$, $b = -1$,
  $p_0 = 15$, $r_0 = 1$, where $m = 5$, $\dot{r}_{\mathrm{lit}}(0) = -2$, while
  $u(0, 1) - c(0, 1) = -6$).
- **Formalized statement**: `Papers.arxiv_2604_22073.example_lam_zero_inv_sq_repaired` proves that
  $$r(t) = r_0 (1 + b t)\exp\!\left[m\left(1 - (1 + b t)^{-\frac{3(\gamma - 1)}{2}}\right)\right]$$
  solves the 1-characteristic ODE `\label{1_chars}` on $[0, -1/b)$ and satisfies $r(t) \to 0$ and
  $\dot{r}(t) \to 0$ as $t \uparrow t_c = -1/b$.

---

### 3. Post-stagnation sign rule in the quadrature formulas (`Section 9.1` lines 1371–1372 and `Section 9.2` lines 1577–1578)

- **Source statements (`arXiv:2604.22073v1`)**:
  - **Case (A), $\lambda > 0$, $\dot{\alpha}(0) < 0$ (lines 1371–1372)**: Referring to
    `\label{alpha_formula}`,
    $\int_1^{\alpha(t)} \frac{\xi^{n(\gamma - 1)/2}}{\sqrt{\xi^{n(\gamma - 1)} - \alpha_*^{n(\gamma - 1)}}}\,d\xi = \pm \sqrt{a}\,t$,
    the text states that the `$-$` sign should be used for $t < t_*$ and the `$+$` sign should be
    used for $t > t_*$.
  - **Case (B2a), $\lambda < 0$, $a_0 \le a < 0$, $\dot{\alpha}(0) > 0$ (lines 1577–1578)**:
    Referring to `\label{alpha_formula3}`,
    $\int_1^{\alpha(t)} \frac{\xi^{n(\gamma - 1)/2}}{\sqrt{\alpha_*^{n(\gamma - 1)} - \xi^{n(\gamma - 1)}}}\,d\xi = \pm \sqrt{|a|}\,t$,
    the text states that the `$+$` sign should be used for $t < t_*$ and the `$-$` sign should be
    used for $t > t_*$.
- **Note**: Flipping the sign in the equation with lower integration limit $1$ and
  right-hand side $\pm\sqrt{|a|}\,t$ fails to match the value of the integral across the turning
  point $t = t_*$: in both regimes, at $t = 2 t_* > t_*$ the trajectory returns to $\alpha(2 t_*) = 1$,
  so the integral from $1$ to $\alpha(2 t_*)$ vanishes, whereas $\pm\sqrt{|a|}\,(2 t_*) \ne 0$.
  Integrating from the turning point $t_*$ (where $\alpha(t_*) = \alpha_*$) instead yields a shift
  by $2 t_*$ when written with lower limit $1$.
- **Lean counterexamples**:
  - Case (A): `Papers.arxiv_2604_22073.erratum_caseA_post_stagnation_sign_counterexample` in
    `Papers/arxiv_2604_22073/CasePositiveLambda.lean` (using the exact quadratic ODE solution
    $\alpha(t) = \sqrt{2 t^2 - 2 t + 1}$ for $n = 3$, $\gamma = 5/3$, $\lambda = 1$, $a = 2$,
    $b = -1$, $t_* = 1/2$, evaluated at $t = 1 > t_*$, where $\alpha(1) = 1$ and the integral is
    $0 \ne \sqrt{2}$).
  - Case (B2a): `Papers.arxiv_2604_22073.erratum_caseB2a_post_stagnation_sign_counterexample` in
    `Papers/arxiv_2604_22073/CaseNegativeLambda.lean` (using the exact quadratic ODE solution
    $\alpha(t) = \sqrt{-t^2 + 2 t + 1}$ for $n = 3$, $\gamma = 5/3$, $\lambda = -2$, $a = -1$,
    $b = 1$, $t_* = 1$, $t_c = 1 + \sqrt{2}$, evaluated at $t = 2 \in (t_*, t_c)$, where
    $\alpha(2) = 1$ and the integral is $0 \ne -2$).
- **Amended statements**:
  - Case (A): `Papers.arxiv_2604_22073.caseA_post_stagnation_formula_repaired` proves for
    $t \ge t_*$ that $\int_{\alpha_*}^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = \sqrt{a}\,(t - t_*)$
    and equivalently $\int_1^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = \sqrt{a}\,(t - 2 t_*)$.
  - Case (B2a): `Papers.arxiv_2604_22073.caseB2a_post_stagnation_formula_repaired` proves for
    $t \in [t_*, t_c)$ that
    $\int_{\alpha(t)}^{\alpha_*} \mathrm{caseB2Integrand}\,d\xi = \sqrt{|a|}\,(t - t_*)$ and
    equivalently $\int_1^{\alpha(t)} \mathrm{caseB2Integrand}\,d\xi = \sqrt{|a|}\,(2 t_* - t)$.

---

### 4. Separation dichotomy for the 1D constant-Jacobian EOM (`Section 10`, line 1751)

- **Source statement (`arXiv:2604.22073v1`, line 1751)**: From the 1D equation of motion
  `\label{jac_t_eom_1_d}`,
  $$\ddot{\psi}(t) + \ddot{J}(t) s = -J(t)^{-\gamma} \frac{\bar{p}'(s)}{\bar{\rho}(s)},$$
  the text writes: *"There are two possibilities: either $\ddot{\psi} \equiv 0$ or $\ddot{J} \equiv 0$."*
- **Note**: Multiplying by $J(t)^\gamma$ shows that $J(t)^\gamma \ddot{\psi}(t) +
  J(t)^\gamma \ddot{J}(t) s = -\bar{p}'(s)/\bar{\rho}(s)$ is affine in $s$, so separating $t$ and
  $s$ yields two arbitrary constants $c_1, c_2 \in \mathbb{R}$ with
  $J(t)^\gamma \ddot{\psi}(t) \equiv c_1$ and $J(t)^\gamma \ddot{J}(t) \equiv c_2$. Both $c_1$ and
  $c_2$ may be simultaneously nonzero (in which case $\ddot{\psi} \not\equiv 0$ and
  $\ddot{J} \not\equiv 0$, though the resulting motion is still a Galilean plus spatial translation
  of a 1D affine motion).
- **Lean counterexample**: `Papers.arxiv_2604_22073.erratum_non_affine_dichotomy_counterexample`
  in `Papers/arxiv_2604_22073/NonAffine.lean` (with $\gamma = 3$, $J(t) = \sqrt{1 - 2 t}$,
  $\psi(t) = \sqrt{1 - 2 t} - 1$, $\bar{\rho}(s) = 1$, $\bar{p}(s) = 1 + s + s^2 / 2$, solving
  `\label{ics}` and `IsRadialEOM 1` for all $t < 1/2$ and $s \in \mathbb{R}$ with
  $\ddot{\psi}(0) = \ddot{J}(0) = -1 \ne 0$).
- **Formalized statement**: `Papers.arxiv_2604_22073.constJac_1d_classification_repaired` proves
  that every solution satisfies $J^\gamma \ddot{\psi} \equiv c_1$, $J^\gamma \ddot{J} \equiv c_2$,
  and $\bar{p}'/\bar{\rho} = -(c_1 + c_2 s)$; when $c_2 \ne 0$, the motion reduces to a Galilean
  plus spatial shift of a 1D affine motion (`IsAffineScaleODE 1 γ c₂ J`), and when $c_2 = 0$, it
  reduces to $J(t) = 1 + b t$ and $\ddot{\psi}(t) = c_1 (1 + b t)^{-\gamma}$.

---

### 5. Sign of the 1D non-affine accumulation point $r_c$ (`Section 10`, line 1807)

- **Source statement (`arXiv:2604.22073v1`, line 1807)**: For the 1D non-affine motion
  `\label{non_aff_motns}` with $b < 0$ and $1 < \gamma < 2$, the paper states that all particle
  trajectories accumulate as $t \uparrow t_c = -1/b$ at
  $$r_c := \frac{\lambda}{(\gamma - 1)(\gamma - 2) b^2}.$$
- **Note**: In `\label{non_aff_motns}`,
  $$R(t, s) = \frac{\lambda}{(\gamma - 1)(\gamma - 2) b^2}\left[(1 + b t)^{2 - \gamma} - 1\right]
  + (1 + b t) s.$$
  Since $2 - \gamma > 0$, as $t \uparrow -1/b$ we have $1 + b t \to 0^+$ and
  $(1 + b t)^{2 - \gamma} - 1 \to -1$, so the limit is
  $$r_c = -\frac{\lambda}{(\gamma - 1)(\gamma - 2) b^2}$$
  (note that $(\gamma - 2) < 0$, so the minus sign also gives $r_c$ the same sign as $\lambda$,
  matching the sign of the acceleration $\ddot{\psi}(t) = \lambda (1 + b t)^{-\gamma}$).
- **Lean counterexample**: `Papers.arxiv_2604_22073.erratum_non_affine_rc_sign_counterexample`
  in `Papers/arxiv_2604_22073/NonAffine.lean` (with $\gamma = 3/2$, $\lambda = 1$, $b = -1$,
  $s = 0$, proving $R(t, 0) \to 4$ as $t \uparrow 1$, whereas
  $\lambda / ((\gamma - 1)(\gamma - 2) b^2) = -4 \ne 4$).
- **Formalized statement**: `Papers.arxiv_2604_22073.nonAffine_b_neg_accumulation_repaired` proves
  that for all $b < 0$ and $1 < \gamma < 2$, every particle trajectory converges to
  $r_c = -\frac{\lambda}{(\gamma - 1)(\gamma - 2) b^2}$ as $t \uparrow t_c = -1/b$, yielding
  `IsAccumulatingMotion` at $r_c \mathbf{e}_1$ and time $t_c$.

## Source & Attribution

- **Title**: *Cumulative Euler flows*
- **Author**: Helge Kristian Jenssen
- **Identifier**: `arXiv:2604.22073v1` (`arXiv:2604.22073v1`, 2026-04-23), https://arxiv.org/abs/2604.22073
- **Copyright**: Original paper copyright (c) 2026 Helge Kristian Jenssen (the author(s)).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (see
  Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation notice**: This directory is an adapted work (an AI-generated Lean 4
  formalization translating and formalizing the mathematical statements and proofs of the source
  paper, with five source-statement discrepancies documented in `## Formalization Notes`). No endorsement by the
  original author is implied.
