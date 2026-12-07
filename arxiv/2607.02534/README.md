# Formalization of `arXiv:2607.02534v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Manjit Singh and Radhika, *"Exact self similar solutions for nonlinear coupled heat elastic wave systems with temperature dependent material properties"* (`arXiv:2607.02534v1`, submitted 2026-06-17).

All theorems are proved completely (`0` `sorry`s, `0` custom axioms) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_02534` across the 17 modules in `Papers/arxiv_2607_02534/`.

## Formalization Notes

The notes below record mathematical and algebraic discrepancies encountered while formalizing Manjit Singh and Radhika, *"Exact self-similar solutions for nonlinear coupled heat–elastic wave systems with temperature-dependent material properties"* (`arXiv:2607.02534v1`, submitted 2026-06-17, `main.tex`). In each case, both the exact mathematical theorem and a concrete machine-checked counterexample to the literal printed expression are formalized in `Papers/arxiv_2607_02534/`.

### Section 2 — Determining System and Constitutive Symmetry Classification

1. **Determining equation `(de8)` (Eq. (5k), `main.tex:253-254`; Eq. (48), `main.tex:642-645`)**:
   - *Printed expression*: In Eq. (5k) (`de8Printed`), the $w_z$-coefficient extracted from the second prolongation of $\rho w_{tt} = E(u) w_{zz} + E'(u) u_z w_z + \beta u_z$ is printed as $E(u)\,\xi_{z,z} - 2E(u)\,\phi_{w,z} - \eta_u E_u = 0$, using $-\eta_u E'(u)$ instead of the true second-prolongation coefficient $-\eta_z E'(u)$. In Case 2 (`main.tex:640-650`), substituting $\eta = u$ ($\eta_u = 1, \eta_z = 0$) into printed Eq. (5k) therefore forces $r = 0$ ($E(u) = E_0$, Eq. (48)). (Separately, Eq. (17) at `main.tex:359-366` has a typographical paste repeating the $K$-class formula after $2\xi_z - 2\tau_t$.)
   - *Exact mathematics and counterexample*: Under the true second prolongation (`pr2SecondEq` / `SolvesDeterminingEqs`), any two-parameter power-law triple $C(u) = C_0 u^p$, $K(u) = K_0 u^q$, $E(u) = E_0 u^r$ with $r = \frac{2q - 4p}{3}$ admits the generalized scaling generator $\mathcal{X}^{(2)}_{\mathrm{gen}}(p,q) = \frac{2q-p}{3} z \partial_z + \frac{p+q}{3} t \partial_t + u \partial_u + (p+1) w \partial_w$ (`vecX2Gen`). Taking $p = 1, q = 5, r = 2$ gives a finite 1-parameter Lie group symmetry violating `de8Printed` at $u = 1$. Moreover, in `GroupClassificationPower.power_solvesDetSystemOn_classification`, the $r \neq 0$ branch also excludes $r = 1$ because for $E(u) = E_0 u$ the derivative $E'(u) = E_0$ is constant, allowing Eq. (5o) (`main.tex:268-271`) to couple a nonzero $z\partial_w$ coefficient $b_1$ linearly to $c_\eta$ rather than forcing $b_1 = 0$.
   - *Lean declarations*: `SymmetryClassification.pr2SecondEq_on_manifold`, `SymmetryClassification.pr2SecondEq_wz_coeff_ne_de8Printed`, `SymmetryCases.vecX2Gen_solvesDeterminingEqs`, `SymmetryCases.powerGenGroup_preserves_solvesThermoelastic`, `SymmetryCases.de8_counterexample_solvesThermoelastic`, `GroupClassificationPower.power_de8Printed_forces_r_zero`, `GroupClassificationPower.power_solvesDetSystemOn_classification`.

2. **Galilean shift symmetry at $\gamma = 0$ and omitted $z \partial_w$ generator in Case 2 (`main.tex:539`, Eq. (55)–(56), `main.tex:692-711`)**:
   - *Case $\gamma = 0$*: As explicitly noted at `main.tex:539`, the displayed algebras assume $\gamma \neq 0$, whereas $\gamma = 0$ introduces the additional kernel generator $t \partial_w$ (`SymmetryClassification.vecTW_solvesDeterminingEqs_gamma_zero`, `SymmetryClassification.vecTW_preserves_solvesThermoelastic_gamma_zero`).
   - *Omitted $z \partial_w$ in Case 2*: Once Case 2 restricts to $r = 0$ ($E(u) = E_0$, constant elasticity), the determining system unconditionally admits $z \partial_w$ (`vfZW`) because $E_u = 0$ in Eq. (5o) (`main.tex:268-271`) and all second derivatives of $z \partial_w$ vanish. Yet Eq. (55)–(56) (`main.tex:692-711`) display only $\mathfrak{g}^{(1)}_2 = \langle \partial_t, \partial_w, \mathcal{X}^{(2)} \rangle$ and $\mathfrak{g}^{(2)}_2 = \langle \partial_t, \partial_z, \partial_w, \mathcal{X}^{(2)} \rangle$, omitting $z \partial_w$. (By contrast, Eq. (67)–(68) at `main.tex:801-829` in Case 3 include $z \partial_w$.)
   - *Lean declarations*: Repaired algebras `GroupClassificationPower.algG12WithZW`, `GroupClassificationPower.algG22WithZW`, bidirectional Case 2 classifications `GroupClassificationPower.power_r_zero_solvesDetSystemOn_nu_nonzero_iff`, `GroupClassificationPower.power_r_zero_solvesDetSystemOn_nu_zero_iff`, and counterexample `GroupClassificationPower.vfZW_not_eq_on_power_algG1_2`.

### Section 3 — Optimal Systems of One-Dimensional Subalgebras

Under Olver's adjoint-action definition (`LieAlgebra.IsOptimalOneDimSystem` with respect to the group generated by inner automorphisms $\exp(\mathrm{ad}\,X)$ and one-parameter scaling automorphisms, formalized as `innerAutG1_1`–`innerAutG23`), five of the six printed optimal lists in `main.tex:900-1071` omit parameter exclusions or continuous scalar parameters, or retain conjugate pairs:

3. **Algebra $\mathfrak{g}_1^{(1)}$ ($\mathcal{O}_1^{(1)}$, `main.tex:900-918`)**:
   - *Discrepancy*: The generic conditions at `main.tex:907` state $p \neq 0$ and $p + q \neq 0$, omitting $q \neq 2p$. At $q = 2p$ with $p \neq 0$, the adjoint weights of $\mathcal{X}^{(1)}$ on $\partial_t$ and $\partial_w$ coincide ($\frac{p+q}{3} = p$), so $\langle \partial_t + c\,\partial_w \rangle$ ($c \notin \{0, \pm 1\}$) is invariant and not conjugate to any representative in $\mathcal{O}_1^{(1)}$.
   - *Lean declarations*: Repaired complete system `OptimalSystems.isOptimalOneDim_G1_1`; counterexample `OptimalSystems.not_isOptimal_printedO1_1_at_q_eq_2p`.

4. **Algebra $\mathfrak{g}_2^{(1)}$ ($\mathcal{O}_2^{(1)}$, `main.tex:921-950`)**:
   - *Discrepancy*: Under `main.tex:931` ($p \neq 0$, $p + q \neq 0$, $2q - p \neq 0$), scaling any pair of $(\partial_t, \partial_z, \partial_w)$ to $\pm 1$ leaves the third coordinate arbitrary in $\mathbb{R} \setminus \{0\}$ whenever all three weights are nonzero, so restricting three-component representatives in $\mathcal{O}_2^{(1)}$ (`main.tex:936-950`) for $\mathfrak{g}_2^{(1)}$ (Eq. (46)) to $\varepsilon_i = \pm 1$ fails to cover generic vectors such as $\partial_t + \partial_z + 2\partial_w$; additionally, $q \neq 2p$ (and distinctness of $\frac{p+q}{3}, \frac{2q-p}{3}, p$) is needed to avoid extra continuous normal forms.
   - *Lean declarations*: Repaired complete system `OptimalSystems.isOptimalOneDim_G2_1`; counterexample `OptimalSystems.not_isOptimal_printedO2_1`.

5. **Algebra $\mathfrak{g}_2^{(2)}$ ($\mathcal{O}_2^{(2)}$, `main.tex:972-996`)**:
   - *Discrepancies*: (i) Taking $\alpha = 0$ in `main.tex:989,992` ($\langle \partial_t + \alpha \partial_z \rangle$, $\langle \partial_t + \alpha \partial_z + \varepsilon \partial_w \rangle$ with $\alpha \in \mathbb{R}$) duplicates $\langle \partial_t \rangle$ and $\langle \partial_t + \varepsilon \partial_w \rangle$, violating pairwise inequivalence (`OptimalSystems.printedO2_2_alpha_zero_redundant`); (ii) `main.tex:972-996` omits the exclusions $p \neq 0$ and $p + 1 \neq 0$, so at $p = -1$ the central generator $\partial_w$ yields uncovered subalgebras such as $\langle \mathcal{X}^{(2)} + \partial_w \rangle$.
   - *Lean declarations*: Repaired complete system `OptimalSystems.isOptimalOneDim_G2_2`; counterexamples `OptimalSystems.printedO2_2_alpha_zero_redundant`, `OptimalSystems.not_isOptimal_printedO2_2_at_p_eq_neg_one`.

6. **Algebra $\mathfrak{g}_1^{(3)}$ ($\mathcal{O}_1^{(3)}$, `main.tex:999-1029`)**:
   - *Discrepancies*: While $\langle \partial_w \rangle$ is listed at `main.tex:1018`, (i) the three-component family $\langle \partial_t + \varepsilon_1 \partial_w + \varepsilon_2 z \partial_w \rangle$ (`main.tex:1025`, $\varepsilon_i = \pm 1$) omits the continuous modulus parameter needed to conjugate $\partial_t + \partial_w + 2 z \partial_w$, and (ii) `main.tex:1010` omits $p \neq q$, under which at $p = q \neq 0$ the elements $\partial_t$ and $z \partial_w$ share adjoint weight $p$, leaving $\langle \partial_t + 2 z \partial_w \rangle$ uncovered.
   - *Lean declarations*: Repaired complete system `OptimalSystems.isOptimalOneDim_G1_3`; counterexamples `OptimalSystems.not_isOptimal_printedO1_3`, `OptimalSystems.not_isOptimal_printedO1_3_at_p_eq_q`.

7. **Algebra $\mathfrak{g}_2^{(3)}$ ($\mathcal{O}_2^{(3)}$, `main.tex:1032-1071`)**:
   - *Discrepancies*: The commutator display at `main.tex:1035-1042` omits the non-vanishing bracket $[\partial_z, z\partial_w] = \partial_w$ (`LieAlgebras.lie_vfZ_vfZW`). Because $\exp(-\mathrm{ad}(z \partial_w))(\partial_z) = \partial_z + \partial_w$, the printed representatives $\langle \partial_z \rangle$ (`main.tex:1049`) and $\langle \partial_z + \partial_w \rangle$ (`main.tex:1057`) are conjugate inside $\mathrm{Int}(\mathfrak{g}_2^{(3)})$, breaking irredundancy; moreover, under $[\partial_z, z \partial_w] = \partial_w$, every two-, three-, and four-term combination mixing $\partial_w$ with $\partial_z$ or $z \partial_w$ is redundant (conjugate to a representative without $\partial_w$), while `main.tex:1071` also allows $\alpha = 0$ and omits $p \neq q$ ($p = 0, q = 0, p + q = 0$ are noted at `main.tex:1073`).
   - *Lean declarations*: Exact algebra & bracket `LieAlgebras.lie_vfZ_vfZW`, `LieAlgebras.algG2_3_eq_lieSpan_four`; repaired complete system `OptimalSystems.isOptimalOneDim_G2_3`; counterexample `OptimalSystems.not_isOptimal_printedO2_3`.

### Section 5 and Section 7 — Exact Self-Similar and Travelling-Wave Solutions

8. **Section 5.1 exponential scaling specialization (`main.tex:1436-1625`) and Conclusion formula (`main.tex:2084`)**:
   - *Parameter mismatch*: At `main.tex:1437-1440`, setting $p = q = r = 1$ and $\delta = 0$ in `RedOdeX1` does not match Eq. (91)–(92) (`main.tex:1453-1463`), since $p = q = 1$ yields $\alpha = 1/2$, $\delta = 3/2$, $\sigma = 3/2$, and $r = -2/3 \neq 1$ (`InvariantExpScaling.specializedOdeX1_vs_redOdeX1_param_mismatch`).
   - *Outer profile non-exactness*: The explicit profile $F(s) = 2\ln s$, $G(s) = \frac{8}{3s} + C_1 s^{-1/4}$ solves Eq. (97) (`main.tex:1538-1544`) and Eq. (92) (`main.tex:1458-1462`, `InvariantExpScaling.expX1OuterG_solves_ode3`), and is invariant under the outer differential balance, but cannot solve Eq. (95) (`main.tex:1504-1508`) identically on $(0, \infty)$ for any $C_1$ (`InvariantExpScaling.expX1OuterG_not_solves_ode1_all`), matching the paper's own interpretation as a leading-order outer asymptotic similarity profile. Moreover, retaining a constant shift $F(s) = 2\ln s + F_0$ (`main.tex:1598`) satisfies Eq. (92) iff $F_0 = 0 \lor C_1 = 0$ (`InvariantExpScaling.expX1OuterG_shifted_ode2_iff`), so setting $C_1 = 0$ (`main.tex:1603`) restores Eq. (92) for arbitrary $F_0$ (`InvariantExpScaling.expX1_outer_profiles`).
   - *Section 7 Conclusion typo (`main.tex:2084`)*: Eq. (99) (`main.tex:1608-1612`) writes $u(z, t) = 2 \ln z - 2 \ln t + F_0$, whereas the summary at `main.tex:2084` prints $u = 2\ln(z/t) - 2t^2/z^2$, adding an extraneous $-2t^2/z^2$ term (`InvariantExpScaling.expX1_conclusion_u_mismatch`).

9. **Cylindrical logarithmic quadrature lower limit at $z_0 = 0$ (Eq. (108), `main.tex:1726-1742`; power-law $\nu = 1$, `main.tex:1849-1872`)**:
   - *Discrepancy*: For cylindrical geometry ($\nu = 1$) with $A_1 \neq 0$, the auxiliary flux $\Phi_B(\zeta)$ (`main.tex:1653-1656`, written $\Psi(\zeta)$ in `main.tex:1738-1739`) or $\Psi_B(\zeta)$ (`main.tex:1853-1857`) contains a logarithmic term $\ln \zeta \to -\infty$ as $\zeta \to 0^+$. Whenever $q A_1 / K_0 > 0$ (exponential case) or $(2p + 1) A_1 / K_0 > 0$ (power-law case) and the flux is positive at $z > 0$, intermediate value continuity forces an interior zero $\zeta_0 \in (0, z)$ where the integrand blows up (`InvariantExpTravellingWave.expTwPhiB_has_zero_of_pos_coeff`, `InvariantPowerTravellingWave.powerTwPsiB_has_zero_of_pos_coeff`). Replacing the lower limit $0$ by an arbitrary positive basepoint $z_0 > 0$ (`expTwGBWith`, `powerTwGBWith`) yields valid exact PDE solutions on flux-positive intervals; for $q A_1 / K_0 < 0$ in the exponential case, the improper integral from $0$ is Lebesgue integrable and solves the PDE directly (`InvariantExpTravellingWave.expTwGB_solvesThermoelastic`).

10. **Section 5.3 power-law $X^{(2)}$ scaling solution (Eq. (81), `main.tex:1224-1236`; Eq. (109)–(110), `main.tex:1798-1806`)**:
    - *Discrepancies*:
      1. *Thermal amplitude $A^p$*: Printed at `main.tex:1799` as $-\frac{C_0 p}{2 K_0 (p + 1)(p + 2)}$ instead of $-\frac{C_0 p}{2 K_0 ((\nu + 3)p + 2)}$; the two agree iff $p = \nu$ (`InvariantPowerScaling.powerX2_printedAPow_iff_eq`, `InvariantPowerScaling.powerX2_printedA_fails_redOde`).
      2. *Omitted decoupling and elastic conditions ($\gamma = 0$, $E_0 = 0$)*: In `RedOdeX2` (`main.tex:1210-1236`), the first ODE contains $\gamma (\frac{p+1}{p} G - s G')$, so solving for $F(s) = A s^{2/p}$ independently requires $\gamma = 0$ (`InvariantPowerScaling.powerX2_nonzero_gamma_fails_redOde`), while the second ODE (Eq. (81)) contains $(E_0 - \rho s^2) G''$, so pure Euler–Cauchy power-law modes require $E_0 = 0$; for $E_0 \neq 0$, the printed homogeneous modes fail (`InvariantPowerScaling.powerX2_nonzero_E0_fails_redOde`).
      3. *Physical reconstruction $w(z, t) = t^{(p+1)/p} G(z/t)$*: In Eq. (110) (`main.tex:1801-1805`), the $C_2$ homogeneous mode is printed as $C_2 z^{1/p} t^{1/p}$ instead of $C_2 z^{1/p} t$, and the $D$ thermoelastic coupling mode is printed as $D z^{2/p - 1} t$ instead of $D z^{2/p - 1} t^{2 - 1/p}$ where $D = \frac{2 \beta A p}{\rho (2p - 1)(p - 1)}$ (`InvariantPowerScaling.powerX2_printedW_mode2_fails`, `InvariantPowerScaling.powerX2_printedW_mode3_fails`).
    - *Repaired exact PDE theorem*: `InvariantPowerScaling.powerX2Repaired_solvesThermoelastic`.

11. **Section 5.4 Gauss hypergeometric prefactor (`main.tex:1900-1901`)**:
    - *Discrepancy*: Evaluating $\int_0^z (A_2 - \lambda \zeta^2)^{1/(2p+1)}\,d\zeta$ gives $A_2^{1/(2p+1)} z \, {}_2F_1(\tfrac{1}{2}, -\tfrac{1}{2p+1}; \tfrac{3}{2}; \frac{\lambda z^2}{A_2})$, whereas `main.tex:1900-1901` prints the prefactor $\frac{A_2^{(2p+2)/(2p+1)}}{\sqrt{A_2 \lambda}} = A_2^{1/(2p+1)} \sqrt{A_2 / \lambda}$, matching the true evaluation iff $A_2 = \lambda$ (`InvariantPowerTravellingWave.powerTwHypPrintedPrefactor_eq_true_iff`, `InvariantPowerTravellingWave.powerTwGHypPrinted_fails_redOde`).

12. **Section 5.4 quadratic-conductivity ($p = 1$, $\Psi = F^3$) Taylor coefficients (`main.tex:2001-2003`)**:
    - *Discrepancy*: Expanding $z \, {}_2F_1(\tfrac{1}{2}, -\tfrac{1}{3}; \tfrac{3}{2}; \frac{\lambda z^2}{A_2})$ gives Taylor coefficients $1$, $\frac{(-1/3)(1/2)}{(3/2) \cdot 1!} = -\frac{1}{9}$ on $\frac{\lambda z^3}{A_2}$, and $\frac{(-1/3)(2/3)(1/2)(3/2)}{(3/2)(5/2) \cdot 2!} = -\frac{1}{45}$ on $\frac{\lambda^2 z^5}{A_2^2}$, whereas `main.tex:2001-2003` prints $-\frac{1}{5}$ and $-\frac{1}{40}$ (`InvariantPowerTravellingWave.powerTwG1_hasSum`, `InvariantPowerTravellingWave.powerTwG1_printed_series_erratum`).

13. **Section 5.4 isothermal limit $p \to \infty$ (`main.tex:2012-2053`)**:
    - *Clarification*: Holding $\lambda = \frac{(2p + 1) \gamma_p \varepsilon}{2 K_0 (\nu + 1)}$ fixed as $p \to \infty$ yields $F_p(z) \to 1$ and $G_p(z) \to \frac{B_1 - \beta}{E_0} z + B_2$ (`InvariantPowerTravellingWave.powerTwIsothermalF_tendsto_one`, `InvariantPowerTravellingWave.powerTwIsothermalG_tendsto_linear`), while $\gamma_p \varepsilon = \frac{2 K_0 (\nu + 1) \lambda}{2p + 1} \to 0$. Consistently, the limiting isothermal state $(1, \varepsilon t + \frac{B_1 - \beta}{E_0} z + B_2)$ satisfies the governing thermoelastic PDEs iff $\gamma \varepsilon = 0$ (`InvariantPowerTravellingWave.powerTwIsothermalLimit_solvesThermoelastic_iff`).

## Source & Attribution

- **Title**: *Exact self similar solutions for nonlinear coupled heat elastic wave systems with temperature dependent material properties*
- **Author(s)**: Manjit Singh, Radhika
- **Copyright**: Copyright © 2026 Manjit Singh, Radhika (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02534 (`arXiv:2607.02534v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The source paper (`main.tex`, `arXiv:2607.02534v1`) investigates the nonlinear coupled heat–elastic wave PDE system

$$C(u) u_t = z^{-\nu} (K(u) z^\nu u_z)_z + \gamma w_t, \qquad \rho w_{tt} = (E(u) w_z)_z + \beta u_z,$$

carrying out a Lie point symmetry classification using infinitesimals $(\xi, \tau, \eta, \phi)$ for $(z, t, u, w)$ (Section 2), adjoint inner-automorphism and optimal one-dimensional subalgebra classification for six symmetry Lie algebras (Section 3), characteristic invariance and bidirectional similarity reductions to coupled nonlinear ODE systems (Section 4), and exact/asymptotic invariant solutions for exponential and power-law material laws together with linear ($p = 0$), quadratic-conductivity ($p = 1$), and isothermal ($p \to \infty$) limits (Section 5).

Every compiled mathematical definition, constitutive classification, commutator table, optimal-system classification, similarity reduction, bidirectional ODE-to-PDE equivalence, quadrature/closed-form invariant solution, and asymptotic limit in `main.tex` is formalized on canonical shared carriers:

- **Smooth vector fields and Lie algebras**: `VectorField.lieBracket` (`Mathlib.Analysis.Calculus.VectorField`), `LieSubalgebra` (`Mathlib.Algebra.Lie.Subalgebra`), `Module.Basis` and `Module.finrank` (`Mathlib.LinearAlgebra.Dimension.StrongRankCondition`).
- **Inner automorphisms and optimal subalgebra systems**: `TauCeti.expAd` (`TauCeti.Algebra.Lie.InnerAutomorphism`) and `LieSubalgebra.IsAutSubgroup`, `LieAlgebra.IsOptimalOneDimSystem`, `LieAlgebra.oneDimSubalgebra`, `LieAlgebra.oneDimSubalgebras`, `LieSubalgebra.IsOptimalSubalgebraSystem` (`PaperLib.Algebra.Lie.OptimalSubalgebra`).
- **Special functions and quadratures**: `Real.artanh` (`Mathlib.Analysis.SpecialFunctions.Artanh`, `TauCeti.Analysis.SpecialFunctions.Artanh`), `ordinaryHypergeometric` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`), and `PaperLib.Analysis.SpecialFunctions.Hypergeometric.BinomialQuadrature`.

Where algebraic or sign discrepancies occur in printed formulas of `arXiv:2607.02534v1` (documented in `## Formalization Notes`), both the repaired exact mathematical theorem and a concrete machine-checked counterexample to the literal printed formula are formalized.

## Module Structure

| Module | Lines | Contents |
|:--- | ---: |:--- |
| `Papers/arxiv_2607_02534/Equations.lean` | 350 | Divergence (`SolvesThermoelasticDiv`) and expanded (`SolvesThermoelastic`) PDEs, equivalence, constitutive laws (`expConstitutive`, `powerConstitutive`, `shiftedPowerConstitutive`), symmetry generators (`vecT`–`vecX3`). |
| `Papers/arxiv_2607_02534/SymmetryClassification.lean` | 1,088 | Second-prolongation determining system (`SolvesDeterminingEqs`), `de8` sign analysis (`pr2SecondEq_on_manifold`, `pr2SecondEq_wz_coeff_ne_de8Printed`), coordinate reductions (`det01_03_reduced_form`, `de6_de7_phi_reduced`, `de12_branch_condition`, `de_Kclass`, `de_Eclass`, `de5_reduced_radial`), kernel infinitesimals (`kernel_infinitesimals_classification`), and kernel flows (`vecT`–`vecTW`). |
| `Papers/arxiv_2607_02534/SymmetryCases.lean` | 1,229 | Determining-equation verification and finite one-parameter PDE invariance for exponential (`expGroup_preserves_solvesThermoelastic`), two-parameter and specialized power-law (`powerGenGroup_preserves_solvesThermoelastic`, `powerGroup_preserves_solvesThermoelastic`), `de8` counterexample (`de8_counterexample_solvesThermoelastic`), and shifted power-law + `q → 0` limit (`shiftedPowerGroup_preserves_solvesThermoelastic`, `vecX3_exp_limit_preserves_solvesThermoelastic`). |
| `Papers/arxiv_2607_02534/LieAlgebras.lean` | 575 | Smooth vector fields `vfT`–`vfX3` on `ℝ⁴`, exact Lie bracket tables (`lie_vfZ_vfZW`), subalgebras `algG1_1`–`algG23`, `algG2_3_eq_lieSpan_four`, bases `basisG1_1`–`basisG23`, and dimensions `finrank_algG1_1`–`finrank_algG2_3`. |
| `Papers/arxiv_2607_02534/GroupClassificationKernel.lean` | 465 | `SolvesDetSystemOn`, linearity and domain congruence (`solvesDetSystemOn_{zero,add,smul,congr}`), `lieSpan` closure, and bidirectional kernel classifications (`solvesDetSystemOn_kernel_nu_{nonzero,nonzero_pos,zero}_iff`). |
| `Papers/arxiv_2607_02534/DeterminingSystemReduction.lean` | 532 | Open connected product-domain reduction predicate `ReducedDeterminingSystem`, existence (`exists_reducedDeterminingSystem`), and shared linearity/affine helpers (`reduced_tau_linear`, `reduced_xi_radial_const`, `reduced_B_affine_of_eta_const_zt`). |
| `Papers/arxiv_2607_02534/GroupClassificationExp.lean` | 319 | Case 1 exponential-class exponent necessity (`exp_solvesDetSystemOn_exponent_necessity`) and bidirectional classifications (`exp_solvesDetSystemOn_nu_{nonzero,nonzero_pos,zero}_iff`). |
| `Papers/arxiv_2607_02534/GroupClassificationPower.lean` | 651 | Case 2 power-law classification (`power_solvesDetSystemOn_classification`, `power_de8Printed_forces_r_zero`, `algG12WithZW`, `algG22WithZW`, `power_r_zero_solvesDetSystemOn_nu_{nonzero,zero}_iff`, `vfZW_not_eq_on_power_algG1_2`) and Case 3 constant-elasticity & shifted power-law classification (`constE_K_sq_classification`, `shiftedPower_solvesDetSystemOn_nu_{nonzero,zero}_iff`). |
| `Papers/arxiv_2607_02534/InnerAutomorphisms.lean` | 403 | Real inner automorphisms `expAdReal` via `TauCeti.expAd`, diagonal scaling automorphisms `scaleAut`, `innerAutGroup`, and abelian nilradical elimination `kill_nilradical_abelian`. |
| `Papers/arxiv_2607_02534/OptimalSystemSolvers.lean` | 856 | Generic conjugacy classification and `LieAlgebra.IsOptimalOneDimSystem` theorems for 3D, 4D (distinct and equal weights), and 5D metabelian Lie algebras. |
| `Papers/arxiv_2607_02534/OptimalSystems.lean` | 776 | Complete optimal systems (`isOptimalOneDim_G1_1`–`isOptimalOneDim_G2_3`, `isOptimalSubalgebra_G1_1`–`isOptimalSubalgebra_G2_3`) and seven formalization notes counterexamples (`not_isOptimal_printedO*`, `printedO2_2_alpha_zero_redundant`). |
| `Papers/arxiv_2607_02534/SimilarityReductionsExp.lean` | 665 | Characteristic invariance (`IsInvariantUnder`, `ansatzX1_invariant`, `ansatzTw_invariant`) and bidirectional ODE-PDE equivalences (`solvesThermoelastic{Div,}_iff_redOde{X1,Tw,TwExp}`) for Reductions 1–2. |
| `Papers/arxiv_2607_02534/SimilarityReductions.lean` | 1,017 | Characteristic invariance (`ansatzX2_invariant`, `ansatzX3_invariant`, `ansatzTwZW_invariant`) and bidirectional ODE-PDE equivalences (`solvesThermoelastic{Div,}_iff_redOde{X2,TwPower,X3,TwZW,TwZWExp}`) for Reductions 3–6. |
| `Papers/arxiv_2607_02534/InvariantExpScaling.lean` | 501 | Section 5.1 exponential scaling ODE mismatch (`specializedOdeX1_vs_redOdeX1_param_mismatch`), logarithmic ansatz obstructions (`specializedOdeX1_log_ansatz_iff`), outer profile `expX1OuterG`, boundary limits, ODE non-satisfaction (`expX1OuterG_not_solves_ode1_all`), shift condition (`expX1OuterG_shifted_ode2_iff`), and Conclusion check (`expX1_conclusion_u_mismatch`). |
| `Papers/arxiv_2607_02534/InvariantExpTravellingWave.lean` | 891 | Section 5.2 exponential travelling waves: first integrals `expTwFA`/`expTwFB` and `ν → 1` limit (`expTwPhiA_at_A1_zero_tendsto_PhiB`), general-`r` displacement quadrature `expTwGQuad` (`expTwFA_GQuad_solvesThermoelastic`, `expTwFB_GQuad_solvesThermoelastic`), `Real.artanh` closed form `expTwGA_solvesThermoelastic`, cylindrical quadrature `expTwGBWith_solvesThermoelastic`/`expTwGB_solvesThermoelastic`, and zero obstruction `expTwPhiB_has_zero_of_pos_coeff`. |
| `Papers/arxiv_2607_02534/InvariantPowerScaling.lean` | 701 | Section 5.3 power-law scaling exact solution (`powerX2Repaired_solvesThermoelastic`) and counterexamples for printed `A`, omitted `γ = 0` and `E₀ = 0`, and printed `w(z, t)` exponents (`powerX2_printedA_fails_redOde`, `powerX2_nonzero_gamma_fails_redOde`, `powerX2_nonzero_E0_fails_redOde`, `powerX2_printedW_mode2_fails`, `powerX2_printedW_mode3_fails`). |
| `Papers/arxiv_2607_02534/InvariantPowerTravellingWave.lean` | 899 | Section 5.4 power-law travelling-wave quadratures (`powerTwGAWith_solvesThermoelastic`, `powerTwGBWith_solvesThermoelastic`), Gauss hypergeometric solution (`powerTwGHyp_solvesThermoelastic`), prefactor formalization note (`powerTwGHypPrinted_fails_redOde`), `p = 0` (`powerTwP0_solvesThermoelastic`), `p = 1` (`powerTwG1_hasSum`, `powerTwG1_printed_series_erratum`), and `p → ∞` isothermal limit (`powerTwIsothermalF_tendsto_one`, `powerTwIsothermalG_tendsto_linear`, `powerTwIsothermalLimit_solvesThermoelastic_iff`). |

Companion reusable library module added to `PaperLib/`:

- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/BinomialQuadrature.lean` (356 lines): Gauss hypergeometric evaluation `∫ x in 0..z, (A - λ x²)^α = A^α z ₂F₁(1/2, -α; 3/2; λ z² / A)` on `|λ z² / A| < 1`, odd power series (`Real.hasSum_mul_ordinaryHypergeometric_half_three_halves`), leading coefficients (`Real.ordinaryHypergeometricCoefficient_half_three_halves_{zero,one,two}`), and terminating cubic evaluation at `α = 1` (`Real.hasDerivAt_ordinaryHypergeometric_half_neg_one`).

## Verification

```bash
lake build
lake build PaperLib.Analysis.SpecialFunctions.Hypergeometric.BinomialQuadrature
lake exe module-system 'Papers.arxiv_2607_02534'
lake exe axioms --root Papers
lake exe axioms --module PaperLib.Analysis.SpecialFunctions.Hypergeometric.BinomialQuadrature
```
