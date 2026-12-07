# Formalization of `arXiv:2602.24076v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical and variational theory in *A computational model for
short-range van der Waals interactions between beams and shells* (`arXiv:2602.24076v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external megatheorems.

## Source & Attribution

- **Title**: *A computational model for short-range van der Waals interactions between beams and shells*
- **Author(s)**: Aleksandar Borković, Michael H. Gfrerer, Roger A. Sauer
- **Copyright**: Copyright © 2026 Aleksandar Borković, Michael H. Gfrerer, Roger A. Sauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.24076 (`arXiv:2602.24076v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: Formalizes every compiled mathematical definition, potential integral,
  asymptotic error estimate, shell/beam kinematic identity, first variation, and consistent
  second-variation tangent stiffness operator across Sections 2–5 and Appendices A–F of
  `beamshell03.tex` (`arXiv:2602.24076v1`).
- **Numerical examples note**: Section 6 (`beamshell03.tex:2833-4146`) consists of isogeometric
  finite-element numerical simulations and CSV-plotted reaction-force / stress-resultant figures
  with no analytical theorem statements; those empirical plots are not formalized, while the full
  variational equations and consistent Newton–Raphson tangents that drive them are formalized and
  assembled in `CoupledSystem.lean`.
- **Formalization discrepancies & repairs**: Eight repairable typographical/clerical discrepancies
  (plus a notational $1/\sqrt{j_{\mathrm{B}}} \to 1/j_{\mathrm{B}}$ Jacobian normalization) in
  intermediate displays of `arXiv:2602.24076v1` were identified during formalization. Each
  mathematical discrepancy is refuted by a verified counterexample theorem on genuine smooth curves
  or surfaces, repaired sharply, and propagated through all downstream proofs; see
  [Formalization Notes](#formalization-notes) for details and counterexample references.

## Module Map

All declarations live in `namespace Papers.arxiv_2602_24076` and are re-exported by
[`Papers/arxiv_2602_24076.lean`](Papers/arxiv_2602_24076/):

| Module | Paper Section | Summary |
| --- | --- | --- |
| `CoarseGraining.lean` | Section 2 | Inverse-power point-pair and Lennard–Jones potentials, coarse-grained spatial/material volume integrals, beam–shell product reduction, stationary total potential energy weak form, and $C^2 \times C^1$ / $C^2$ beam–shell configuration spaces. |
| `AnalyticalPotentials.lean` | Section 4.1 | `SE(3)`-invariant 3D point–half-space, 5D tilted disk–half-space, and 5D tilted disk–infinite-plate (`m = 6`) Bochner integrals (`diskHalfSpaceLaw6`, `diskPlateLaw6`). |
| `SphericalPotentials.lean` | Sections 4.2–4.3, Appendix F | Exact 3D point–sphere and 5D perpendicular disk–sphere / disk–spherical-shell (`m = 6`) Bochner integrals, short-range (`g → 0⁺`) relative-error limits, `< 1%` accuracy threshold, and logarithmic scaling factor laws. |
| `KirchhoffLoveShell.lean` | Section 3.1 | Kirchhoff–Love midsurface and equidistant-surface geometry on smooth maps `ℝ² → ℝ³`, plane-stress Saint Venant–Kirchhoff law, thickness integration, strain variations, and shell virtual work. |
| `ShellLinearization.lean` | Appendix A | Consistent linearization of shell membrane/bending strain variations, contravariant basis, Christoffel symbols, material + geometric stiffness, and exact `(δu, Δu)` symmetry. |
| `BernoulliEulerBeam.lean` | Sections 3.2.1–3.2.2 | Bernoulli–Euler space-curve kinematics on `ℝ → ℝ³`, smallest-rotation (SR) director transport, twist angle, equidistant-line metric, and Green–Lagrange beam strains. |
| `BeamCrossSection.lean` | Section 3.2.3 (`961–994`) | 2D Bochner cross-sectional moments (`F`, `I_{ςς}`, `I_{ηη}`, `I_t`), hyperelastic section resultants, strain energy density, and reparameterization invariance. |
| `BeamVariation.lean` | Section 3.2.3 (`995–1059`) | Multiplicative spin variation, exact first variations of axial, torsional, and bending strains, and external point-moment virtual work. |
| `BeamLinearization.lean` | Appendix B (`4263–4344`) | Second-variation curvature tangent operator blocks `C¹, C², C³` and analytic symmetry of `C³`. |
| `BeamSecondVariation.lean` | Appendix B (`4263–4344`) | Directional derivatives of exact first variations `δκ₁, δκ₂, δκ₃` under SR director transport. |
| `BeamTangentStiffness.lean` | Appendix B (`4263–4344`) | Material and geometric beam tangent stiffness, full consistent linearization of beam virtual work, `(δ, Δ)` symmetry, and Appendix B discrepancy witness. |
| `BeamPointMoment.lean` | Appendix B (`4345–4362`) | Consistent linearization (`l₁, l₂, l₃`) of external point-moment virtual work and non-symmetry witness. |
| `SBSVariation.lean` | Section 5, Appendix C | Closest-point orthogonality, symmetric shift tensor `\hat{C}_{αβ}`, normal/tangent variations, and FF, RF1, RF2 surrogate beam–shell virtual works. |
| `SBSLinearizationRF2.lean` | Appendix D | Consistent `3 × 3` block RF2 tangent stiffness, exact `(δ, Δ)` symmetry, and `k_{33}` discrepancy counterexample. |
| `SBSLinearizationRF1.lean` | Appendix E | Consistent `4 × 4` block RF1 tangent stiffness (including `diskPlateLaw6` specialization) and non-symmetry witness. |
| `CoupledSystem.lean` | Section 2.3 (`eq: poten`), Sec. 5.2, App. A–E | Coupled KL shell + BE beam + SBS total potential energy, stationary-energy first variations, coupled RF2/RF1 consistent tangents, symmetry vs. non-symmetry theorems, and joint curved-shell + curved-3D-beam non-vacuity witness (`coupledSystem_curvedShell_curvedBeam_nonvacuous`). |

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`beamshell03.tex` (`arXiv:2602.24076v1`, Aleksandar Borković,
Michael H. Gfrerer, and Roger A. Sauer, *A computational model for short-range van der Waals
interactions between beams and shells*). Every numbered discrepancy below is a repairable
typographical or clerical mismatch in an intermediate display or bound: each is backed by a public
Lean 4 counterexample theorem proved under standard Lean axioms on genuine smooth curves or
surfaces, together with the proved repaired formula and all downstream derivations.

---

### 1. Kirchhoff–Love equidistant Green–Lagrange strain factor (Section 3.1.2)

- **Location**: `beamshell03.tex:667` (`arXiv:2602.24076v1`).
- **Discrepancy**: The final equality in the displayed equidistant Green–Lagrange strain prints
  $\bar{E}_{\alpha\beta} = \frac{1}{2} E_{\alpha\beta} - \zeta K_{\alpha\beta}$, introducing an
  extra factor of $\frac{1}{2}$ on the membrane strain $E_{\alpha\beta}$.
- **Repair**: Substituting the linearized equidistant metrics
  $\bar{g}_{\alpha\beta}^{\mathrm{lin}} = g_{\alpha\beta} - 2\zeta b_{\alpha\beta}$ and
  $\bar{G}_{\alpha\beta}^{\mathrm{lin}} = G_{\alpha\beta} - 2\zeta B_{\alpha\beta}$ into
  $\frac{1}{2}(\bar{g}_{\alpha\beta}^{\mathrm{lin}} - \bar{G}_{\alpha\beta}^{\mathrm{lin}})$
  gives $\bar{E}_{\alpha\beta} = E_{\alpha\beta} - \zeta K_{\alpha\beta}$, which is the formula
  used in the thickness integration of Section 3.1.3.
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_equidistantStrain_witness_regular` and
  `Papers.arxiv_2602_24076.erratum_equidistantStrain_printed_factor_ne`
  (`Papers/arxiv_2602_24076/KirchhoffLoveShell.lean`), evaluated on a globally regular smooth
  uniformly stretched flat shell.

---

### 2. Omitted geometric stiffness terms in shell linearization opening display (Appendix A)

- **Location**: `beamshell03.tex:4201-4204` (`arXiv:2602.24076v1`; see also the intermediate sign
  misprint $+\Delta\Gamma^{\gamma}_{\alpha\beta} \bm{n} \cdot \delta\bm{u}_{,\gamma}$ at line
  `4216`, which is already written with the accurate minus sign in the final 5-term formula at
  lines `4254-4255`).
- **Discrepancy**: The opening displayed expression for $\Delta\delta\Pi_{\mathrm{S,str}}$ prints
  only the constitutive (material) stiffness terms
  $h C^{\alpha\beta\nu\gamma} \Delta E_{\nu\gamma}\delta E_{\alpha\beta} +
  \frac{h^3}{12} C^{\alpha\beta\nu\gamma} \Delta K_{\nu\gamma}\delta K_{\alpha\beta}$
  and omits the geometric (initial-stress) stiffness terms
  $N^{\alpha\beta}\Delta\delta E_{\alpha\beta} + M^{\alpha\beta}\Delta\delta K_{\alpha\beta}$,
  even though the rest of Appendix A (`4208-4256`) immediately derives $\Delta\delta E_{\alpha\beta}$
  and $\Delta\delta K_{\alpha\beta}$ to form those terms.
- **Repair**: The consistent directional derivative of the shell virtual work integrand equals the
  sum of the material and geometric stiffness integrands
  (`Papers.arxiv_2602_24076.hasDerivAt_shellVirtualWorkIntegrand`).
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_shellLinearization_geometricStiffness_ne_zero`
  (`Papers/arxiv_2602_24076/ShellLinearization.lean`), exhibiting a smooth prestressed flat shell
  with out-of-plane perturbation where $\Delta E = \Delta K = 0$ (material stiffness vanishes) while
  $N^{00}\Delta\delta E_{00} \neq 0$.

---

### 3. Bernoulli–Euler equidistant beam strain definitions (Section 3.2.2)

- **Location**: `beamshell03.tex:935-938` (`\label{eq:beamstrain}`, `arXiv:2602.24076v1`).
- **Discrepancy**: The displayed strain equations omit the factor $\frac{1}{2}$ in
  $\epsilon_{11} := a_{11} - A_{11}$ and in the shear strains $\bar{\epsilon}_{12}, \bar{\epsilon}_{13}$,
  reverse the sign of $\bar{\epsilon}_{13}$, and write $\kappa_\alpha := a(k_\alpha - K_\alpha)$
  instead of $a k_\alpha - A K_\alpha$.
- **Repair**: Expanding $\bar{\epsilon}_{ij} = \frac{1}{2}(\bar{a}_{ij} - \bar{A}_{ij})$ to first
  order in cross-sectional coordinates yields
  $\epsilon_{11} = \frac{1}{2}(a_{11} - A_{11})$,
  $\bar{\epsilon}_{12} = -\frac{1}{2}\zeta\,\kappa_1$,
  $\bar{\epsilon}_{13} = \frac{1}{2}\eta\,\kappa_1$, and
  $\kappa_\alpha = a k_\alpha - A K_\alpha$.
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_beamAxialStrain_stretched_straight`,
  `Papers.arxiv_2602_24076.erratum_beamShearStrain_twisted_straight`, and
  `Papers.arxiv_2602_24076.erratum_beamBendingStrain_expanded_circle`
  (`Papers/arxiv_2602_24076/BernoulliEulerBeam.lean`).

---

### 4. Metric scaling of hyperelastic beam section resultants (Section 3.2.3)

- **Location**: `beamshell03.tex:967, 973, 986` (`\label{eq:varstrainb}`, `arXiv:2602.24076v1`).
- **Discrepancy**: Line `967` prints the current metric $a$ in all three equidistant stresses
  $\bar{S}^{11} \approx \frac{E}{a^2}\bar{\epsilon}_{11}$,
  $\bar{S}^{12} \approx 2\frac{\mu}{a}\bar{\epsilon}_{12}$,
  $\bar{S}^{13} \approx 2\frac{\mu}{a}\bar{\epsilon}_{13}$, line `973` omits the symmetry factor
  $2$ in the shear-strain contraction $2\bar{S}^{1\alpha}\delta\bar{\epsilon}_{1\alpha}$, and line
  `986` prints all four section resultants using the current metric $a$:
  $N := \frac{E F}{a}\epsilon_{11}$, $M^1 := \frac{\mu I_t}{\sqrt{a}}\kappa_1$,
  $M^2 := \frac{E I_{\varsigma\varsigma}}{a}\kappa_2$, and
  $M^3 := \frac{E I_{\eta\eta}}{a}\kappa_3$. These match the hyperelastic Saint Venant–Kirchhoff
  model on unit-speed inextensible curves ($A = a = 1$), but depend on the deformed metric $a$ and
  break parametric reparameterization invariance when $A \neq 1$.
- **Repair**: Using the contravariant reference metric $A^{11} = 1/A$, $A^{22} = A^{33} = 1$ with
  reference Jacobian $J_{\mathrm{B}} = \sqrt{A}$ yields reparameterization-invariant hyperelastic
  resultants $N = \frac{E F}{A^2}\epsilon_{11}$, $M^1 = \frac{\mu I_t}{A}\kappa_1$,
  $M^2 = \frac{E I_{\varsigma\varsigma}}{A^2}\kappa_2$, and
  $M^3 = \frac{E I_{\eta\eta}}{A^2}\kappa_3$.
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_beamSectionResultants_reparam`
  (`Papers/arxiv_2602_24076/BeamCrossSection.lean`), verified on the reparameterized straight beam
  $R_{\mathrm{B}}(\xi) = (2\xi, 0, 0)$ for all four resultants $N, M^1, M^2, M^3$.

---

### 5. Current vs. reference curvatures and metric factors in beam strain variations (Section 3.2.3)

- **Location**: `beamshell03.tex:1041-1046` (`arXiv:2602.24076v1`; note also a stray closing
  parenthesis at line `1032`).
- **Discrepancy**: The displayed formulas for $\delta\kappa_1, \delta\kappa_2, \delta\kappa_3$
  substitute reference curvatures $K_2, K_3$ in place of current curvatures $k_2, k_3$ throughout
  (including $+a K_3 \delta\varphi$ in $\delta\kappa_2$ at line `1044` and $-a K_2 \delta\varphi$
  in $\delta\kappa_3$ at line `1045`), print $\frac{1}{a t_T}$ instead of $\frac{1}{\sqrt{a}\,t_T}$
  on both the $\delta\bm{u}_{\mathrm{B},1}$ bracket (`1041`) and the
  $-\frac{\bm{T}\times\bm{t}}{a\,t_T}\cdot\delta\bm{u}_{\mathrm{B},11}$ term (`1042`), print
  $\frac{1}{a}(K_2 \bm{a}_2 + K_3 \bm{a}_3)$ instead of $k_2 \bm{a}_2 + k_3 \bm{a}_3$ in
  $\delta\kappa_1$ (`1042`), and omit the factor $\sqrt{a}$ on
  $\frac{k_\alpha}{t_T}(\bm{T} \times \bm{t})$ in $\delta\kappa_2$ and $\delta\kappa_3$
  (`1044-1045`).
- **Repair**: Exact differentiation of the SR-transported director frame gives the current-curvature
  variations proved in `Papers.arxiv_2602_24076.hasDerivAt_beamTorsion`,
  `hasDerivAt_beamBendingStrain2`, and `hasDerivAt_beamBendingStrain3`.
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_beamStrainVariation_cur_vs_ref`
  (`Papers/arxiv_2602_24076/BeamVariation.lean`), evaluated on the smooth curved beam
  $R_{\mathrm{B}}(s) = (s, 0, 0)$, $r_{\mathrm{B}}(s) = (s^2, 2s, s^2)$.

---

### 6. Clerical mismatches in beam curvature tangent operator blocks (Appendix B)

- **Location**: `beamshell03.tex:4291-4324` (`arXiv:2602.24076v1`; note also the omitted closing
  parenthesis in $\bm{l}_3$ at line `4360`, whose mathematical expression is otherwise exact).
- **Discrepancy**:
  1. In $\bm{C}^1$ (`4291-4297`), line `4291` prints `-1/g` (undefined `g`, intended `-1/a`),
     $\bm{T}_\times$ instead of $\bm{t}_\times$, and reference curvatures $K_2, K_3$ instead of
     current curvatures $k_2, k_3$; line `4295` omits the factor $(\bm{t}\cdot\bm{T})_{,1}$; and
     line `4297` prints $+\frac{1}{a}\bm{T}_\times$ instead of $+\frac{1}{a}\bm{t}_\times$.
  2. In $\bm{C}^2$ (`4304-4310`) and $\bm{C}^3$ (`4318-4324`), the printed blocks write $K_2, K_3$
     in place of $k_2, k_3$, print $\bm{c}^2_{13} := \bm{c}^3_{31}$ for $\bm{c}^2_{31}$ (`4308`)
     and $\bm{c}^2_{23} := \bm{c}^3_{32}$ for $\bm{c}^2_{32}$ (`4309`), divide by $\sqrt{a}$
     instead of multiplying by $\sqrt{a}$ on the $k_\alpha (\bm{T}\times\bm{t}) / t_T$ terms
     (`4308`, `4322`), and omit the factor $a$ on $-a k_\alpha$ (`4310`, `4324`).
- **Repair**: The exact second-variation blocks are proved via formal differentiation in
  `Papers/arxiv_2602_24076/BeamLinearization.lean`, `BeamSecondVariation.lean`, and
  `BeamTangentStiffness.lean` (`hasDerivAt_beamTorsionVariation`,
  `hasDerivAt_beamBendingStrain2Variation`, `hasDerivAt_beamBendingStrain3Variation`, and
  `hasDerivAt_beamVirtualWorkIntegrand`).
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_beamLinearization_appB`
  (`Papers/arxiv_2602_24076/BeamTangentStiffness.lean`), evaluated on the smooth curved beam
  $R_{\mathrm{B}}(s) = (s, s^2 / 2, 0)$ with deformed curved axis and twist.

---

### 7. Point–sphere and disk–sphere integral typos (Appendix F) and `< 1%` error bound (Section 4.3)

- **Locations**:
  - Appendix F, Eq. (F1) (`beamshell03.tex:4631-4633`, `arXiv:2602.24076v1`).
  - Appendix F, Eq. (F4) (`beamshell03.tex:4658-4661`, `arXiv:2602.24076v1`).
  - Section 4.3 (`beamshell03.tex:1839`, `arXiv:2602.24076v1`).
- **Discrepancies**:
  1. Printed Eq. (F1) writes $\frac{4\pi R_{\mathrm{S}}}{3 t^3 (t + 2 R_{\mathrm{S}})}$ instead of
     the exact 3D ball integral $\frac{4\pi R_{\mathrm{S}}^3}{3 (t^2 - R_{\mathrm{S}}^2)^3}$
     (missing the exponent $3$ on $R_{\mathrm{S}}$ and printing $t^3(t + 2 R_{\mathrm{S}})$ in the
     denominator).
  2. Printed Eq. (F4) (`beamshell03.tex:4660`) misprints the radical denominator base inside
     $\{\dots\}^{3/2}$ in the closed-form 5D perpendicular disk–sphere integral
     $\Pi_{\mathrm{D\text{-}S}}$ as
     $\left[d^2 - (R_{\mathrm{D}} + R_{\mathrm{S}})\right]^2 \left[d^2 + (R_{\mathrm{D}} + R_{\mathrm{S}})\right]^2$
     instead of the exact factored product
     $(d^2 - (R_{\mathrm{D}} + R_{\mathrm{S}})^2)(d^2 - (R_{\mathrm{D}} - R_{\mathrm{S}})^2)$.
  3. Section 4.3 (line `1839`) states that the upper bound of the short-range (`g → 0⁺`) relative
     error drops below $1\%$ for $R_{\mathrm{SS}} / R_{\mathrm{C}} > 10$. By the exact limit
     $1 - \sqrt{1 + 2 R_{\mathrm{D}} / (h + 2 R_{\mathrm{SS}})}$, the magnitude falls strictly
     below $1\%$ if and only if $\frac{20000}{201} R_{\mathrm{D}} < h + 2 R_{\mathrm{SS}}$ (in
     particular, for all $R_{\mathrm{SS}} \ge 50 R_{\mathrm{D}}$ with $h > 0$). At
     $R_{\mathrm{D}} = 1$, $R_{\mathrm{SS}} = 20$, $h = 1/10$ (where $R_{\mathrm{SS}} / R_{\mathrm{D}}
     = 20 > 10$), the limiting relative error is $\sqrt{421 / 401} - 1 \approx 2.46\% > 1\%$, and
     for all sufficiently small gaps $g > 0$ the finite-gap relative error strictly exceeds $1\%$.
- **Repairs**: Proved exact 3D and 5D Bochner integrals (`integral_closedBall_inv_pow_six`,
  `integral_disk_closedBall_perp_inv_pow_six`, `integral_disk_sphericalShell3D_perp_inv_pow_six`),
  exact short-range limit (`tendsto_relError_diskSphericalShell_diskPlate`), and sharp `< 1%`
  characterization (`abs_diskPlateRelErrorLimit_lt_one_percent_iff`,
  `abs_diskPlateRelErrorLimit_lt_one_percent_of_ratio_ge_fifty`).
- **Formal verification**:
  `Papers.arxiv_2602_24076.pointSphereLaw6_ne_printed`,
  `Papers.arxiv_2602_24076.diskSphereLaw6_ne_printed`,
  `Papers.arxiv_2602_24076.erratum_diskPlateRelErrorLimit_gt_one_percent`, and
  `Papers.arxiv_2602_24076.eventually_relError_diskSphericalShell_diskPlate_gt_one_percent`
  (`Papers/arxiv_2602_24076/SphericalPotentials.lean`).

---

### 8. Omitted $\phi_{,d}$ factor in printed RF2 tangent block $\bm{k}_{33}$ (Appendix D)

- **Location**: `beamshell03.tex:4518` (`\label{eq:linvar3}`, `arXiv:2602.24076v1`).
- **Discrepancy**: The summary block definition prints
  $\bm{k}_{33} := -d (\hat{\bm{n}} \otimes \hat{\bm{n}}) \hat{C}^{\alpha\beta}$, omitting the
  scalar derivative factor $\phi_{,d}$ that was present in the preceding derivation at line `4494`.
- **Repair**: The consistent block is
  $\bm{k}_{33} := -\phi_{,d}\,d\,\hat{C}^{\alpha\beta}(\hat{\bm{n}} \otimes \hat{\bm{n}})$,
  yielding exact consistent linearization (`hasDerivAt_sbsVirtualWorkIntegrand_RF2`) and exact
  $(\delta, \Delta)$ symmetry (`sbsTangentStiffnessIntegrand_RF2_symm`).
- **Formal verification**:
  `Papers.arxiv_2602_24076.erratum_sbsRF2_k33_missing_phi_d`
  (`Papers/arxiv_2602_24076/SBSLinearizationRF2.lean`), verified on a smooth flat shell and parallel
  horizontal beam interacting via `diskPlateLaw6`.

---

### 9. Beam arc-length Jacobian notation in SBS moment vectors (Section 5.2 and Appendix E)

- **Location**: `beamshell03.tex:2095, 2099` (`\label{eq:var1a1a110}`, Section 5.2) and
  `beamshell03.tex:4582, 4603` (`\label{eq:linvars}`, Appendix E), `arXiv:2602.24076v1`.
- **Discrepancy**: Section 3.2.1 (`beamshell03.tex:782`) defines the beam
  arc-length Jacobian as $j_{\mathrm{B}} = \sqrt{a} = \|\bm{r}_{\mathrm{B},1}\|$, and Appendix E
  (`beamshell03.tex:4573`) consistently writes $\frac{1}{\sqrt{a}}$ in
  $\Delta \bm{t}$. However, lines `2095, 2099` ($\tilde{\bm{f}}_{\mathrm{CB}}$) and lines
  `4582, 4603` ($\bar{\bm{k}}_{12}$) print $\frac{1}{\sqrt{j_{\mathrm{B}}}}$ or
  $\frac{1}{\sqrt{j}}$ (a vestige of the earlier notation $j = a = \|\bm{r}_{\mathrm{B},1}\|^2$).
- **Repair**: Formalized with the exact arc-length normalization factor
  $\frac{1}{j_{\mathrm{B}}} = \frac{1}{\sqrt{a}} = \|\bm{r}_{\mathrm{B},1}\|^{-1}$ in
  `Papers.arxiv_2602_24076.sbsTildeFCB` (`Papers/arxiv_2602_24076/SBSVariation.lean`) and
  `Papers.arxiv_2602_24076.sbsRF1_barK12` (`Papers/arxiv_2602_24076/SBSLinearizationRF1.lean`),
  verified by `hasDerivAt_sbsBeamUnitTangent`, `hasDerivAt_sbsTangentNormalProj`,
  `hasDerivAt_sbsPointwisePotential_FF`, and `hasDerivAt_sbsVirtualWorkIntegrand_RF1`.
