# Formalization of `arXiv:2601.07403`: Two-Strain Dengue Host–Vector Epidemics Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to compiled LaTeX material prior to `\end{document}` in `twostrainbg.tex` (`arXiv:2601.07403v1`, submitted 2026-01-12, updated 2026-01-13). Every substantive discrepancy is accompanied by a compiling Lean 4 counterexample satisfying all standing positivity and admissibility hypotheses of the model and a repaired formalization proved under standard Lean axioms.

---

### 1. Five Matrix Entries in the Generic Jacobian (`Section 6 ("Appendix: Linearization")`, lines 921, 958, 960, 972)

#### Source statement (`arXiv:2601.07403`)

In Section 6 ("Appendix: Linearization", `twostrainbg.tex`, lines 882–978, Eqs. (30)–(31)), the linearization $\mathcal{J} = [\mathcal{M}_{14 \times 7}\ \mathcal{N}_{14 \times 7}]$ of `(1a)–(1n)` around a state $E = (S^{**}, I_1^{**}, \dots, V_{12}^{**})$ displays the following five entries in rows 13 and 14 (1-indexed; 0-indexed coordinates `12` and `13` in Lean) and notation on line 972:

1. Entry `(13, 2)` ($\mathcal{M}_{13,2}$, line 921): printed as $-\beta V_1^{**}/N^{**} + A_{UV_2}$.
2. Entry `(13, 10)` ($\mathcal{N}_{13,3}$, line 958): printed as $0$.
3. Entry `(14, 8)` ($\mathcal{N}_{14,1}$, line 960): printed as $\beta V_1^{**}/N^{**} + A_{UV_2}$.
4. Entry `(14, 9)` ($\mathcal{N}_{14,2}$, line 960): printed as $\beta V_2^{**}/N^{**} + A_{UV_2}$.
5. Entry `(14, 10)` ($\mathcal{N}_{14,3}$, line 960): printed as $A_{UV_2}$.
6. Auxiliary definition $A_{UV}$ (line 972): printed as $(V_1^{**} + V_2^{**} + 2U)/(M^{**})^2$ (omitting the `**` superscript on $U$).

#### Exact discrepancy

Differentiating `(1m)` ($\dot{V}_2$) and `(1n)` ($\dot{V}_{12}$) with respect to $I_1, R, I_{12}, I_{21}$ via $N = S + I_1 + I_2 + R_1 + R_2 + S_1 + S_2 + I_{12} + I_{21} + R$ gives:

1. $\partial_{I_1} \dot{V}_2 = -\beta V_2^{**}/N^{**} + A_{UV_2}$ (the printed $V_1^{**}$ should be $V_2^{**}$).
2. $\partial_R \dot{V}_2 = A_{UV_2}$ (the printed $0$ omits the quotient-rule derivative of $1/N$).
3. $\partial_{I_{12}} \dot{V}_{12} = \beta V_1^{**}/N^{**} + A_{VV}$, $\partial_{I_{21}} \dot{V}_{12} = \beta V_2^{**}/N^{**} + A_{VV}$, and $\partial_R \dot{V}_{12} = A_{VV}$, where $A_{VV} = -V_1^{**} A_{I2} - V_2^{**} A_{I1}$ (all three entries print $A_{UV_2}$ instead of $A_{VV}$).

All remaining 191 entries of the printed $14 \times 14$ matrix agree identically with the exact Fréchet Jacobian ([`Papers.arxiv_2601_07403.genericJacobian_eq_printedAppendixJacobian_off_five`](Papers/arxiv_2601_07403/JacobianAppendix.lean) in [`JacobianAppendix.lean`](Papers/arxiv_2601_07403/JacobianAppendix.lean)).

#### Lean counterexample and amended statement

- **Counterexample**: [`Papers.arxiv_2601_07403.printedAppendixJacobian_ne_genericJacobian_all_five`](Papers/arxiv_2601_07403/OneStrainEquilibria.lean) in [`OneStrainEquilibria.lean`](Papers/arxiv_2601_07403/OneStrainEquilibria.lean) instantiates `appendixCounterexampleParams` ($\mathcal{R}_0 = \sqrt{3} > 1$) at the admissible, strictly positive strain-2 equilibrium $E_2 = \mathrm{oneStrainEquilibrium2}\,p$ (`vectorField p e2 = 0`), proving that `printedAppendixJacobian p e2` disagrees simultaneously with `genericJacobian p e2` at all five 0-indexed coordinates `(12, 1)`, `(12, 9)`, `(13, 7)`, `(13, 8)`, and `(13, 9)`.
- **Amended exact formulation**: [`Papers.arxiv_2601_07403.genericJacobian`](Papers/arxiv_2601_07403/JacobianAppendix.lean), [`Papers.arxiv_2601_07403.hasFDerivAt_vectorField_eq_genericJacobian`](Papers/arxiv_2601_07403/JacobianAppendix.lean), and [`Papers.arxiv_2601_07403.fderiv_vectorField_eq_genericJacobian`](Papers/arxiv_2601_07403/JacobianAppendix.lean) prove that `genericJacobianCLM p x` equals `fderiv ℝ (vectorField p) x` for every state with `humanPop x ≠ 0` and `vectorPop x ≠ 0`.

---

### 2. Factor-of-2 Discrepancy and $S^{**}$ Denominator in the Symmetric Two-Strain Equilibrium (`Section 3.4`, lines 651, 654–655, 662)

#### Source statement (`arXiv:2601.07403`)

Under the $\mathbb{Z}_2$-symmetric ansatz $y_k = \frac{\alpha}{M^{**}} V_k^{**}$, $y_1 = y_2 = y$, and $x = y + y_{12}$, Section 3.4 (`twostrainbg.tex`, lines 651–663) writes:
- Line 651: $S^{**} = \frac{\Lambda_N}{\mu + y_1 + y_2 + y_{12}}$,
- Lines 654–655: $I_1^{**} = I_2^{**} = \frac{2 \Lambda_N x}{\bar{\gamma}(\mu + 2x)}$ and $R_1^{**} = R_2^{**} = \frac{2 \gamma \Lambda_N x}{\bar{\nu}\bar{\gamma}(\mu + 2x)}$,
- Line 662: $f(x) = \frac{\Lambda_N x}{\bar{\gamma}(\mu + 2x)} \left[2 + \frac{p q x}{\mu + px}\right]$.

#### Exact discrepancy

1. In Eq. (1a), the force of infection leaving $S$ is $\frac{\alpha}{M}(V_1 + V_2 + 2 V_{12}) = y_1 + y_2 + 2 y_{12} = 2 x$, so $S^{**} = \frac{\Lambda_N}{\mu + y_1 + y_2 + 2 y_{12}} = \frac{\Lambda_N}{\mu + 2x}$ (which is the denominator actually used on lines 654–658). Whenever $V_{12}^{**} > 0$, the expression on line 651 differs from $S^{**}$.
2. In Eq. (1b), $\dot{I}_1 = 0$ gives $\bar{\gamma} I_1^{**} = \frac{\alpha}{M^{**}}(V_1^{**} + V_{12}^{**}) S^{**} = x S^{**} = \frac{\Lambda_N x}{\mu + 2x}$, so $I_1^{**} = I_2^{**} = \frac{\Lambda_N x}{\bar{\gamma}(\mu + 2x)}$ and $R_1^{**} = R_2^{**} = \frac{\gamma \Lambda_N x}{\bar{\nu}\bar{\gamma}(\mu + 2x)}$ without the leading factor of $2$. Consequently, $f(x) = I_1^{**} + I_{21}^{**} = \frac{\Lambda_N x}{\bar{\gamma}(\mu + 2x)} \left[1 + \frac{p q x}{\mu + px}\right]$ (neither $S_1^{**}$ nor $I_{12}^{**}$ has a leading factor of $2$ in its numerator; the factor of $2$ in $R^{**}$ arises from $I_{12}^{**} + I_{21}^{**} = 2 I_{12}^{**}$, and the factors of $2$ in $U^{**}$, $V_{12}^{**}$, and the coupled equations (19)–(20) arise from $I_1^{**} + I_2^{**} + I_{12}^{**} + I_{21}^{**} = 2 f(x)$ and $V_1^{**} + V_2^{**} = 2 V_1^{**}$, while `f(x)` in Eqs. (1l)–(1n) is $I_1^{**} + I_{21}^{**}$).

#### Lean counterexamples and amended statements

- **Counterexamples**:
  - [`Papers.arxiv_2601_07403.printedSymmS_ne_at_backwardBif_equilibrium`](Papers/arxiv_2601_07403/ParameterRegimes.lean) ([`ParameterRegimes.lean`](Papers/arxiv_2601_07403/ParameterRegimes.lean)): produces an admissible, strictly positive $\mathbb{Z}_2$-symmetric equilibrium `E` of `backwardBifParams` where `E 0` differs from $\Lambda_N / (\mu + y_1 + y_2 + y_{12})$.
  - [`Papers.arxiv_2601_07403.printedSymmI1_not_equilibrium`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean) and [`Papers.arxiv_2601_07403.printedSymmF_ne_symmF`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean) ([`SymmetricTwoStrainDefs.lean`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean)): prove for every `p : ModelParams`, every $x > 0$, and every $y_{12} < x$ that a state with $S^{**} = \Lambda_N / (\mu + 2 x - y_{12})$ and the printed factor-2 $I_1^{**}$ cannot satisfy $\dot{I}_1 = 0$, and that `printedSymmF p x ≠ symmF p x`.
- **Amended exact formulation**: [`Papers.arxiv_2601_07403.symmI1`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean), [`Papers.arxiv_2601_07403.symmR1`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean), [`Papers.arxiv_2601_07403.symmF`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean), [`Papers.arxiv_2601_07403.symmTwoStrainState`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean), [`Papers.arxiv_2601_07403.vectorField_symmTwoStrainState_eq_zero`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean), [`Papers.arxiv_2601_07403.eq_symmTwoStrainState_of_symmetric_equilibrium`](Papers/arxiv_2601_07403/SymmetricTwoStrainExistence.lean), and [`Papers.arxiv_2601_07403.exists_positive_symmetric_equilibrium_of_one_lt_R0`](Papers/arxiv_2601_07403/SymmetricTwoStrainExistence.lean) establish the exact parameterization, both coupled equations (19)–(20), uniqueness up to scalar roots $x \in (0, \alpha)$ of `symmResidual p x = 0`, and constructive existence for $\mathcal{R}_0 > 1$.

---

### 3. Center-Manifold Bifurcation Coefficients $a$, $b$ and Line-745 Threshold (`Section 3.5`, lines 726, 731, 735, 739, 743, 745)

#### Source statements (`arXiv:2601.07403`)

With $\alpha^* = \kappa \bar{\gamma} / \beta$, right nullvector $\mathbf{w}$ (Eq. (21)), left nullvector $\mathbf{v}$ (Eq. (22)), and $A_1 = \frac{2\bar{\gamma}}{S^*}\left(\frac{\beta}{\kappa} + \frac{\bar{\gamma}}{\mu}\right)$, $A_2 = \frac{2\sigma\gamma\nu\bar{\gamma}^2}{\bar{\nu}\bar{\delta}\mu S^*}$, Section 3.5 (`twostrainbg.tex`, lines 724–745) writes:
- Eqs. (25) and (29) (lines 726, 743): $a|_{E_0} = -A_1 (v_2 \omega_2 + v_3 \omega_3)(\omega_2 + \omega_3) + \frac{A_2}{\alpha^*}(v_2 + v_3)\omega_2\omega_3$.
- Eq. (26) (line 731): $a > 0$ when $\alpha^* < \alpha_c = \frac{A_2 (v_2 + v_3)\omega_2\omega_3}{A_1(v_2\omega_2+v_3\omega_3)(\omega_2+\omega_3)}$.
- Eqs. (27)–(28) (lines 735 and 739): $b = \sum_{k,i=1}^{14} \omega_k \omega_i \frac{\partial^2 f_k}{\partial x_i \partial \alpha}(0,0) = \frac{\bar{\gamma}^2}{\alpha^* \mu}(\omega_2 + \omega_3)^2 + \frac{\bar{\gamma}}{\alpha^*}(\omega_2^2 + \omega_3^2)$.
- Line 745: states that the condition `($a<0$)` for backward bifurcation cannot be satisfied if $\alpha > \frac{A_2}{A_1}$.

#### Exact discrepancies

1. **Cross-term in $a|_{E_0}$ (`printedBifA` vs `exactBifA`)**: Evaluating the exact second-order directional derivative $\left.\frac{d^2}{dt^2}\right|_{t=0} \langle \mathbf{v}, F(\alpha^*, E_0 + t\mathbf{w})\rangle$ along the nullvector $\mathbf{w}$ shows that in $v_{12} F_{12} + v_{13} F_{13} + v_{14} F_{14}$ the vector terms proportional to $(v_2 \omega_3 + v_3 \omega_2)\frac{\omega_{12}\omega_3 + \dots}{S^*}$ vanish except for the diagonal terms $-\frac{2\bar{\gamma}\beta}{\kappa S^*}(v_2 \omega_2^2 + v_3 \omega_3^2)$. Consequently, the cross-term $(v_2 + v_3)\omega_2 \omega_3$ carries only $-\frac{2\bar{\gamma}^2}{\mu S^*}$, and not the extra $-\frac{2\bar{\gamma}\beta}{\kappa S^*}$ introduced by writing $-A_1 (v_2 \omega_2 + v_3 \omega_3)(\omega_2 + \omega_3)$:
   $$a_{\mathrm{exact}} - a|_{\mathrm{printed}} = \frac{2\bar{\gamma}\beta}{\kappa S^*}(v_2 + v_3)\omega_2 \omega_3.$$
   At Table 1 ADE parameter values (`baselineParamsWithMort` with $\sigma = 0.68 \in [0.1, 0.8]$), this shifts the sign of $a$ from positive (backward bifurcation) to negative.
2. **Parameter-derivative coefficient $b$ (`printedBifB` vs `exactBifB`)**: Line 735 (Eq. (27)) replaces the left nullvector components $v_k$ in Castillo-Chavez & Song (2004, Theorem 4.1) with $\omega_k$, evaluating $\langle \mathbf{w}, \mathcal{J}_\alpha|_{E_0} \mathbf{w}\rangle / (\alpha - \alpha^*)$ (`printedBifB`) rather than $\langle \mathbf{v}, \mathcal{J}_\alpha|_{E_0} \mathbf{w}\rangle / (\alpha - \alpha^*) = \frac{\bar{\gamma}}{\alpha^*}(v_2 \omega_2 + v_3 \omega_3)$ (`exactBifB`).
3. **Line 745 threshold remark**: First, `($a<0$)` on line 745 reverses the backward-bifurcation sign `$a>0$` stated on line 729 (Eq. (26)). Second, even under the corrected sign `$a>0$` (and replacing $\alpha$ by $\alpha^*$), the upper bound $\alpha^* \le A_2/A_1$ holds for symmetric weights $\omega_2 = \omega_3$, $v_2 = v_3$, whereas asymmetric positive nullvector weights $(\omega_2, \omega_3, v_2, v_3)$ permitted by Eqs. (21)–(22) allow $0 < a_{\mathrm{exact}}$ even when $A_2 / A_1 < \alpha^*$. (More broadly, backward bifurcation of the full model requires only `0 < exactBifA p 1 1 1 1` along the $\mathbb{Z}_2$-symmetric branch, as proved unconditionally in `backward_bifurcation_of_exactBifA_pos`.)

#### Lean counterexamples and amended statements

- **Counterexamples** ([`BifurcationCoefficients.lean`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean)):
  - [`Papers.arxiv_2601_07403.printedBifA_ne_exactBifA`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean) and [`Papers.arxiv_2601_07403.printedBifA_sign_counterexample`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean): prove discrepancy for all $v_2 + v_3 \ne 0$, $\omega_2, \omega_3 \ne 0$, and exhibit Table 1 parameters `baselineParamsWithMort.withSigma 0.68` where `0 < exactBifA p 1 1 1 1` and `alphaStar p < exactAlphaC p 1 1 1 1` while `printedBifA p 1 1 1 1 < 0` and `printedAlphaC p 1 1 1 1 < alphaStar p`.
  - [`Papers.arxiv_2601_07403.printedBifB_ne_exactBifB`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean): proves `exactBifB p 1 1 1 1 < printedBifB p 1 1` for every `p : ModelParams`.
  - [`Papers.arxiv_2601_07403.line745_threshold_counterexample`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean): refutes line 745 both literally at Table 1 `baselineParams.withSigma 0.2` ($A_2/A_1 < \alpha^* < \alpha$ and `exactBifA < 0`) and under `$a > 0$` with $\alpha^* > A_2/A_1$ at `asymmBifCounterexampleParams` ($\omega_2 = 10, \omega_3 = 1, v_2 = 1/100, v_3 = 1$, where `printedBifA < 0` yet `0 < exactBifA`).
- **Repaired exact formulation** ([`BifurcationCoefficients.lean`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean) and [`BackwardBifurcation.lean`](Papers/arxiv_2601_07403/BackwardBifurcation.lean)): [`Papers.arxiv_2601_07403.exactBifA`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean), [`Papers.arxiv_2601_07403.exactBifB`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean), [`Papers.arxiv_2601_07403.exactAlphaC`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean), [`Papers.arxiv_2601_07403.second_deriv_inner_bifLeftVec_vectorField_bifParams`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean), [`Papers.arxiv_2601_07403.hasDerivAt_exactBifB`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean), [`Papers.arxiv_2601_07403.backward_bifurcation_of_exactBifA_pos`](Papers/arxiv_2601_07403/BackwardBifurcation.lean), and [`Papers.arxiv_2601_07403.isBifurcationPointAlong_dfe_alphaStar`](Papers/arxiv_2601_07403/BackwardBifurcation.lean).

---

### 4. Minor Typographical Notes (Normalized Directly in Lean)

- **Section 3.3 (`twostrainbg.tex`, lines 591, 599, 608)**: Line 591 prints $\lambda_M$ for $\Lambda_M$ in Eq. (16); line 599 prints subscripts $I_2^*, R_2^*, S_2^*$ for $I_1^*, R_1^*, S_1^*$ in the strain-1 equilibrium $E_1$ (Eq. (18)); line 608 refers to "the second dengue strain is absent ($E_2$)" where $E_2$ has the first strain absent. These are normalized in [`Papers.arxiv_2601_07403.oneStrainEquilibrium1`](Papers/arxiv_2601_07403/OneStrainEquilibria.lean) and [`Papers.arxiv_2601_07403.oneStrainEquilibrium2`](Papers/arxiv_2601_07403/OneStrainEquilibria.lean).

## Source & Attribution

- **Title**: *Modeling and analysis of a novel two-strain dengue epidemics model considering secondary infections with increased mortality*
- **Author(s)**: Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz
- **Copyright**: Copyright © 2026 Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2601.07403](https://arxiv.org/abs/2601.07403) (`arXiv:2601.07403v1`, `math.DS` / `q-bio.PE`, submitted 2026-01-12, updated 2026-01-13)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_07403.lean`, `Papers/arxiv_2601_07403/*.lean`) and `README.md` are an AI-generated mathematical formalization adapted and translated in Lean 4 from the compiled LaTeX source of `arXiv:2601.07403v1`. Where the formalization repairs statement discrepancies found in the compiled text, both the repaired theorems and compiling counterexamples to the original printed formulas are documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

The formalization covers all compiled analytical content of `twostrainbg.tex` strictly prior to `\end{document}`:

- **Included**: the 14-compartment host–vector ODE system on `EuclideanSpace ℝ (Fin 14)` and $\mathbb{Z}_2$ strain-exchange symmetry (Section 2); admissible orthant region (`ODE.nonnegOrthant (Fin 14)`), global non-negative existence (`ODE.IsGlobalForwardODESol`), uniqueness, differential inequalities, finite-time boundedness, and asymptotic bounds (Section 3); generic $14 \times 14$ Fréchet Jacobian and comparison with the printed matrix (Section 6, "Appendix: Linearization"); DFE linearization, characteristic polynomial factorization, quadratic roots $\Sigma_{11:14}$, Hurwitz characterization (`Matrix.IsHurwitzStable`), next-generation matrix spectral radius $\mathcal{R}_0$, and full nonlinear local asymptotic stability (`ODE.IsAsympStableOn`) / Lyapunov instability (`¬ ODE.IsLyapunovStableOn`) dichotomy at $E_0$ (Sections 3.1–3.2, Theorem 1); closed-form one-strain equilibria $E_1, E_2$ with converse uniqueness and repaired symmetric two-strain equilibria with converse characterization and constructive existence for $\mathcal{R}_0 > 1$ (Sections 3.3–3.4); center-manifold Taylor bifurcation coefficients $a, b$ at $\mathcal{R}_0 = 1$, canonical branching (`Bifurcation.IsBifurcationPointAlong`) at $\alpha^*$, and rigorous nonlinear backward-bifurcation / subthreshold bistability proof (Section 3.5); and analytical verification of the Table 1 and Section 4 parameter regimes (`baselineParams`, test point `P1`, $\nu$/$\sigma$-invariance of $E_1$, branching point $\alpha^* = 3127 / 9375 \approx 0.33355$, and subthreshold ADE bistability at `backwardBifParams`).
- **Outside scope**: numerical ODE time-series integrations, MATLAB/COCO continuation plots, and the numerical family of periodic orbits born at the Hopf bifurcation near $\alpha \approx 0.50012$ in Section 4 (Figs. 1–3) are computational/graphical studies outside the scope of this formalization, as are `%`-commented draft sections not compiled in `arXiv:2601.07403`.

Discrepancies identified during formalization between the compiled text of `arXiv:2601.07403` and the exact ODE derivations are recorded in `## Formalization Notes`.

## Module Overview

Top-level entry module: [`Papers/arxiv_2601_07403.lean`](Papers/arxiv_2601_07403/) (`namespace Papers.arxiv_2601_07403`).

| Module | Manuscript Section | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2601_07403/Model.lean) | Section 2, Table 1 | `DengueState`, `ModelParams`, `humanPop`, `vectorPop`, `vectorField`, `ModelParams.dfe`, `ModelParams.R0`, `contDiffOn_vectorField`, `z2Swap`, `vectorField_z2Swap`, `baselineParams`, `testPointP1`, `backwardBifParams` |
| [`PopulationBounds.lean`](Papers/arxiv_2601_07403/PopulationBounds.lean) | Section 3 | `IsNonnegState`, `IsAdmissibleState`, `admissibleSet`, `hasDerivAt_humanPop`, `hasDerivAt_vectorPop`, `vectorPop_eq_of_solution`, `humanPop_le_of_solution`, `bddAbove_solution_Icc`, `limsup_humanPop_le`, `tendsto_vectorPop`, `limsup_vectorPop_le` |
| [`PositivityClamp.lean`](Papers/arxiv_2601_07403/PositivityClamp.lean) | Section 3 | `clampNonneg`, `invFloor`, `clampedField`, `exists_lipschitzWith_clampedField`, `clampedField_eq_vectorField`, `clampedField_nonneg_at_zero` |
| [`GlobalWellPosedness.lean`](Papers/arxiv_2601_07403/GlobalWellPosedness.lean) | Section 3 | `exists_nonneg_global_solution`, `exists_globalForwardODESol`, `eq_on_nonneg_of_hasDerivAt` |
| [`JacobianAppendix.lean`](Papers/arxiv_2601_07403/JacobianAppendix.lean) | Section 6 ("Appendix: Linearization", Eqs. (30)–(31)) | `genericJacobian`, `genericJacobianCLM`, `hasFDerivAt_vectorField_eq_genericJacobian`, `fderiv_vectorField_eq_genericJacobian`, `printedAppendixJacobian`, `genericJacobian_eq_printedAppendixJacobian_off_five` |
| [`DFEAndR0.lean`](Papers/arxiv_2601_07403/DFEAndR0.lean) | Sections 3.1–3.2 (Eqs. (2)–(4)) | `dfeJacobian`, `genericJacobian_dfe`, `charpoly_dfeJacobian`, `dfeQuadraticFactor_roots`, `dfe_eigenvalues_neg_re_iff_R0_lt_one`, `isHurwitzStable_dfeJacobian_iff`, `dfe_exists_pos_real_eigenvalue_iff_one_lt_R0`, `ngmF`, `ngmV`, `ngmFVInv`, `ngmF_mul_inv_ngmV`, `charpoly_ngmFVInv`, `spectralRadius_ngmFVInv_eq_R0` |
| [`DFELyapunovEstimate.lean`](Papers/arxiv_2601_07403/DFELyapunovEstimate.lean) | Section 3.2 (Theorem 1, lines 546–552) | `infectionLyapunov`, `hasDerivAt_infectionLyapunov`, `exp_decay_combined`, `first_exit_time_contradiction`, `lyapunov_ineq_at_box` |
| [`DFECompartmentDecay.lean`](Papers/arxiv_2601_07403/DFECompartmentDecay.lean) | Section 3.2 (Theorem 1, lines 546–552) | `dfeS_abs_decay_box`, `dfeU_abs_decay_box`, `secondary_human_decay_box` |
| [`DFEAsymptoticStability.lean`](Papers/arxiv_2601_07403/DFEAsymptoticStability.lean) | Section 3.2 (Theorem 1, lines 546–552) | `dfe_locally_asymptotically_stable_of_R0_lt_one`, `isAsympStableOn_dfe_of_R0_lt_one` |
| [`DFEInstability.lean`](Papers/arxiv_2601_07403/DFEInstability.lean) | Section 3.2 (Theorem 1, lines 546–552) | `dfe_unstable_of_one_lt_R0`, `not_isLyapunovStableOn_dfe_of_one_lt_R0` |
| [`OneStrainEquilibria.lean`](Papers/arxiv_2601_07403/OneStrainEquilibria.lean) | Section 3.3 (Eqs. (5)–(18)), Section 6 counterexample | `oneStrainEquilibrium1`, `oneStrainEquilibrium2`, `vectorField_oneStrainEquilibrium1`, `oneStrainEquilibrium1_pos_iff`, `eq_oneStrainEquilibrium1_of_equilibrium`, `eq_oneStrainEquilibrium2_of_equilibrium`, `printedAppendixJacobian_ne_genericJacobian_all_five` |
| [`SymmetricTwoStrainDefs.lean`](Papers/arxiv_2601_07403/SymmetricTwoStrainDefs.lean) | Section 3.4 (Eqs. (19)–(20)) | `symmTwoStrainState`, `symmResidual`, `vectorField_symmTwoStrainState_eq_zero`, `printedSymmI1_not_equilibrium`, `printedSymmF_ne_symmF` |
| [`SymmetricTwoStrainExistence.lean`](Papers/arxiv_2601_07403/SymmetricTwoStrainExistence.lean) | Section 3.4 (Eqs. (19)–(20)) | `eq_symmTwoStrainState_of_symmetric_equilibrium`, `continuousOn_symmResidual`, `exists_positive_symmetric_equilibrium_of_one_lt_R0` |
| [`BifurcationVectors.lean`](Papers/arxiv_2601_07403/BifurcationVectors.lean) | Section 3.5 (Eqs. (21)–(22)) | `alphaStar`, `bifParams`, `R0_bifParams`, `bifRightVec`, `bifLeftVec`, `dfeJacobian_mulVec_bifRightVec`, `dfeJacobian_transpose_mulVec_bifLeftVec`, `inner_bifLeftVec_bifRightVec` |
| [`BifurcationCoefficients.lean`](Papers/arxiv_2601_07403/BifurcationCoefficients.lean) | Section 3.5 (Eqs. (23)–(29)) | `exactBifA`, `printedBifA`, `exactBifB`, `printedBifB`, `exactAlphaC`, `printedAlphaC`, `second_deriv_inner_bifLeftVec_vectorField_bifParams`, `hasDerivAt_exactBifB`, `printedBifA_sign_counterexample`, `printedBifB_ne_exactBifB`, `line745_threshold_counterexample` |
| [`BackwardBifurcation.lean`](Papers/arxiv_2601_07403/BackwardBifurcation.lean) | Section 3.5 | `hasDerivAt_symmResidual_bifParams_zero`, `backward_bifurcation_of_exactBifA_pos`, `parametricVectorField`, `isBifurcationPointAlong_dfe_alphaStar` |
| [`ParameterRegimes.lean`](Papers/arxiv_2601_07403/ParameterRegimes.lean) | Section 4, Table 1, Section 3.4 line 651 | `alphaStar_baselineParams`, `baselineParams_regime`, `oneStrainEquilibrium1_nu_sigma_indep`, `testPointP1_regime`, `backwardBifParams_bistability`, `printedSymmS_ne_at_backwardBif_equilibrium` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_07403
lake exe axioms --module Papers.arxiv_2601_07403
```
