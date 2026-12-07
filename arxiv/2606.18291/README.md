# A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical and semi-analytical framework of `arXiv:2606.18291`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2606_18291`.

## Formalization Notes

This document records verified mathematical statement discrepancies identified while formalizing compiled source `main.tex` (`arXiv:2606.18291`, Gabriela Lopez, Hector Carmenate, and Jyrko Correa-Morris, *A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics*).

### 1. Local Integrability Hypothesis in the $\mu$-Scaled Exponential-Order Theorem

- **Source location**: Section 5, Theorem (`\label{t:mu_exponential_order}`, `main.tex` lines 960–984) and Appendix A, Subsection (`\label{app:proof_mu_exponential_order}`, `main.tex` lines 3610–3625) in `arXiv:2606.18291`.
- **Note**: Part 1 of `\label{t:mu_exponential_order}` assumes only that $f : [0, \infty) \to \mathbb{R}$ is measurable and locally integrable with respect to Lebesgue measure $dt$, together with an exponential-order bound $|f(t)| \le M E_\alpha(\mu c, t/\mu)$ for $t \ge t_0 \ge 0$, and concludes that $CC_{T,\mu}^\alpha[f](s, \mu)$ exists for $\Re(s) > c$. In the Appendix proof, the local segment on $[0, t_0]$ is justified from the local integrability of $f$ with respect to $dt$ and the finite mass $\int_0^{t_0} dt / T(t/\mu, \alpha) < \infty$. However, $f \in L^1((0, t_0], dt)$ and $T(\cdot/\mu, \alpha)^{-1} \in L^1((0, t_0], dt)$ do not jointly imply integrability of the product $f(t)/T(t/\mu, \alpha)$ when $1/T(\cdot, \alpha)$ is unbounded near $0^+$ (for example, under Khalil's kernel $T(\omega, \alpha) = \omega^{1-\alpha}$ with $0 < \alpha < 1$). Parts 2 and 3 ($t_0 = 0$) of the theorem hold as stated.
- **Compiling counterexample (`Papers/arxiv_2606_18291/NonVacuityAndErrata.lean`)**:
  - Take the Khalil kernel $T(\omega, a) = \omega^{1 - a}$, $\alpha = 1/2$, $\mu = 1$, $M = 1$, $c = 0$, $t_0 = 1$, $s = 1$, and $f(t) = t^{-1/2}$ for $t > 0$ ($0$ otherwise, defined as `invSqrtFun`).
  - `exponentialOrder_part1_counterexample` proves that every stated hypothesis of the theorem holds (`isGenLaplaceKernel_khalil`, `measurable_invSqrtFun`, `locallyIntegrableOn_invSqrtFun`, `integrableOn_invSqrtFun_Ioc`, and `abs_invSqrtFun_le_genEigenfunc`), while `not_hasMuGenLaplace_invSqrtFun` proves `¬ HasMuGenLaplace T (1 / 2) 1 invSqrtFun (1 : ℂ)` because $|e^{-s y_1(t)} f(t) / T(t, 1/2)| = e^{-2\sqrt{t}}\,t^{-1} \ge e^{-2} t^{-1}$ on $(0, 1]$, which is not integrable by `intervalIntegrable_inv_iff`.
- **Amended formalization (`Papers/arxiv_2606_18291/MuScaledTransform.lean`)**:
  - Part 1 is formalized in `IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder` under the weighted local integrability condition `IntegrableOn (fun t ↦ f t * (T (t / μ) α)⁻¹) (Ioc 0 t₀)` (with sufficient local boundedness and continuity criteria in `IsGenLaplaceKernel.integrableOn_mul_inv_of_bddOn_Ioc`, `IsGenLaplaceKernel.integrableOn_mul_inv_of_continuousOn_Ioc`, and `IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder_of_continuousOn`, instantiated in `hasMuGenLaplace_khalil_muEigenfunc_witness` and `hasMuGenLaplace_khalil_quarterInv_witness`).
  - Parts 2 and 3 ($t_0 = 0$) require no additional local hypothesis and are formalized as stated in `IsGenLaplaceKernel.tendsto_cexp_neg_muTimeScale_mul_zero_of_exponentialOrder`, `IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder_zero`, `IsGenLaplaceKernel.norm_muGenLaplace_le_of_exponentialOrder_zero`, and `IsGenLaplaceKernel.hasMuGenLaplace_and_norm_le_of_exponentialOrder_zero`.

## Source & Attribution

- **Title**: *A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics*
- **Author(s)**: Gabriela Lopez, Hector Carmenate, Jyrko Correa-Morris
- **Copyright**: Copyright © 2026 Gabriela Lopez, Hector Carmenate, Jyrko Correa-Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18291 (`arXiv:2606.18291v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Discrepancy (`## Formalization Notes`)**: Part 1 of Theorem `\label{t:mu_exponential_order}` assumes only Lebesgue local integrability on $[0, \infty)$ when $t_0 > 0$, which does not guarantee integrability of $f(t)/T(t/\mu, \alpha)$ near $0^+$ when $1/T(\cdot, \alpha)$ is unbounded at $0^+$. We supply a compiling counterexample (`exponentialOrder_part1_counterexample`) and formalize Part 1 under the repaired weighted integrability hypothesis (`IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder`, with bounded/continuous corollaries); Parts 2 and 3 ($t_0 = 0$) hold as stated.
- **Analytic vs. Numerical Scope**: All definitions, propositions, theorems, corollaries, and Appendix A derivations in the compiled paper (`main.tex` up to `\end{document}`, excluding the uncompiled `\begin{comment}` block in lines 2323–2409) are formalized. The empirical tumor-growth data fits, Maple Chebyshev–Padé rational coefficients, MATLAB `ode45`/RK4 benchmarks, and numeric tables/figures in Sections 4 and 6 are empirical numerical outputs outside the formal theorem scope, while the parametric kernel family, admissibility predicates, critical value $x_{\mathrm{crit}} = y_{\mathrm{crit}}$, and least-squares objective defined in Sections 4 and 6 are formalized in `AdmissibilityOptimality.lean`.

## Module Map

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| [GeneralizedDerivative.lean](Papers/arxiv_2606_18291/GeneralizedDerivative.lean) | Sec. 2 (`d:g0`, `t:comp`, `t:prop`) | Difference quotient `genDiffQuot`, endpoint filter `genDerivFilter`, `HasGenDerivWithinAt`, comparison to ordinary/iterated derivatives, calculus rules, power laws, conformable bridge |
| [GeneralizedLaplace.lean](Papers/arxiv_2606_18291/GeneralizedLaplace.lean) | Sec. 2 (`p:propL`, `t:cv`, `c:cv`, `t:LG`) | `IsGenLaplaceKernel`, `genTimeScale`, `genTimeScaleInv`, `genEigenfunc`, `HasGenLaplace`/`genLaplace`, classical Laplace & Lerch bridges, derivative rule |
| [LogisticAlleeGLAP.lean](Papers/arxiv_2606_18291/LogisticAlleeGLAP.lean) | Sec. 3 (`sec:method`, `invL`) | Logistic–Allee ODE reformulation (`alleeK1`–`alleeK4`), Adomian polynomials `adomianQuad`/`adomianInv`, Bromwich inversion, explicit `N₀`, `A₀`, `B₀`, `N₁`, `S₁` |
| [MuScaledTransform.lean](Papers/arxiv_2606_18291/MuScaledTransform.lean) | Sec. 5, App. A (`NGD`, `t:comp2`, `t:mu_*`, `constant`, `exp`, `invrelat`) | `HasMuGenDerivWithinAt`, `muTimeScale`, `muEigenfunc`, `HasMuGenLaplace`/`muGenLaplace`, repaired `t:mu_exponential_order`, derivative rule, `muConv`/`muConvAlt` |
| [MuScaledCancerModel.lean](Papers/arxiv_2606_18291/MuScaledCancerModel.lean) | Sec. 5 tail, App. A (`app:computation_N1_mu`) | `muGlapN0`, `muGlapA0`, `muGlapB0`, `muGlapI1`, `muGlapI2`, `muGlapN1`, `muGlapS1`, $\mu$-convolution derivations, ODEs, admissibility equivalence |
| [BromwichResidueInversion.lean](Papers/arxiv_2606_18291/BromwichResidueInversion.lean) | Sec. 7–8, App. A (`t:inverse_mu`, `t:residue_*`) | Symmetric `bromwichPV`, left-closing semicircle `bromwichContour`, Jordan-lemma decay, Bromwich & residue inversion formulas, concrete two-pole verification |
| [AdmissibilityOptimality.lean](Papers/arxiv_2606_18291/AdmissibilityOptimality.lean) | Sec. 4, 6, 9, 9.2 (`thm:admissibility_*`, `prop:admissible_*`, `thm:interior_*`) | Parametric kernel `paramKernel` on `Fin 4 → ℝ`, `IsParamAdmissible`, `yCrit`, `dataObjective`, finiteness/continuity, compact minimizer, admissible region, interior optimality |
| [FixedPointAdomian.lean](Papers/arxiv_2606_18291/FixedPointAdomian.lean) | Sec. 9.1 (`thm:fixed_point_*`, `cor:first_order_*`) | Volterra contraction `volterraOp` on `C(↥(Icc 0 r_max), ℝ)`, unique fixed point `U*`, ODE satisfaction, Picard convergence, Adomian limit, first-order truncation error bound |
| [NonVacuityAndErrata.lean](Papers/arxiv_2606_18291/NonVacuityAndErrata.lean) | Sec. 5, 7–9 witnesses | Compiling counterexample for `\label{t:mu_exponential_order}` Part 1 and intended-domain non-vacuity witnesses across parametric admissibility, contraction, ODE, and two-pole residues |
| [../arxiv-2606.18291.lean](Papers/arxiv_2606_18291/) | All | Public umbrella module re-exporting all nine submodules |

## Key Declarations by Source Label

- `\label{d:g0}`: `genDiffQuot`, `genDerivFilter`, `HasGenDerivWithinAt`, `GenDifferentiableWithinAt`, `genDerivWithin`
- `\label{t:comp}` (1)–(2): `hasGenDerivWithinAt_of_hasHigherDerivWithinAt`, `genDerivWithin_eq_mul_iteratedDerivWithin`, `hasGenDerivWithinAt_iff_hasDerivWithinAt`, `genDerivWithin_eq_mul_derivWithin`
- `\label{t:prop}` (1)–(6): `hasGenDerivWithinAt_linear_comb`, `hasGenDerivWithinAt_mul`, `hasGenDerivWithinAt_div`, `hasGenDerivWithinAt_const`, `hasGenDerivWithinAt_rpow`, `hasGenDerivWithinAt_zpow_neg`
- `\label{p:propL}`: `hasGenLaplace_linear_comb`, `genLaplace_linear_comb`, `hasGenLaplace_eigenfunc_mul_iff`, `genLaplace_eigenfunc_mul`
- `\label{t:cv}`, `\label{t:LG}`: `genLaplace_eq_laplaceTransform`, `genLaplace_comp_genTimeScale`, `genLaplace_genDerivWithin`
- Sec. 3 (`\eqref{fequat}`–`\eqref{l2}`): `alleeRhs_eq_alleePolyRhs`, `genLaplace_allee_eq`, `hasSum_adomianQuad`, `cauchyProd_adomianInv`, `hasSum_genLaplace_adomian_eq`, `eqOn_comp_genTimeScale_of_genLaplace_eq_laplaceTransform`, `glapN0`, `glapN1`, `glapS1`, `genLaplace_glapN0`, `genLaplace_glapN1`
- `\label{NGD}`, `\label{t:comp2}`: `HasMuGenDerivWithinAt`, `hasMuGenDerivWithinAt_of_hasHigherDerivWithinAt`, `hasMuGenDerivWithinAt_iff_hasDerivWithinAt`, `muGenDerivWithin_eq_mul_derivWithin`
- `\label{t:mu_exponential_order}` (repaired): `IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder`, `IsGenLaplaceKernel.tendsto_cexp_neg_muTimeScale_mul_zero_of_exponentialOrder`, `IsGenLaplaceKernel.hasMuGenLaplace_and_norm_le_of_exponentialOrder_zero`
- `\label{t:mu_derivative_transform}`, `\label{invrelat}`: `IsGenLaplaceKernel.muGenLaplace_muGenDerivWithin`, `IsGenLaplaceKernel.muGenLaplace_const_one`, `IsGenLaplaceKernel.muGenLaplaceℂ_muEigenfuncℂ`, `IsGenLaplaceKernel.muGenLaplace_eq_mul_laplaceTransform`, `IsGenLaplaceKernel.eqOn_comp_muTimeScale_of_muGenLaplace_eq_laplaceTransform`
- `\label{t:mu_convolution}`, `\label{app:computation_N1_mu}`: `muConv`, `muConvAlt`, `IsGenLaplaceKernel.muGenLaplace_muConv`, `IsGenLaplaceKernel.muGenLaplace_muConvAlt`, `muGlapN0`, `muGlapN1`, `muGlapS1`, `IsGenLaplaceKernel.muConv_eigenfunc_muGlapA0`, `IsGenLaplaceKernel.muConv_eigenfunc_muGlapB0`, `IsGenLaplaceKernel.muGenLaplace_muGlapN1`
- `\label{t:inverse_mu}`, `\label{t:residue_mu_transform}`: `IsGenLaplaceKernel.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace`, `IsGenLaplaceKernel.tendsto_bromwichPV_muGenLaplace`, `IsGenLaplaceKernel.genLaplace_residue_inversion_of_decay`, `IsGenLaplaceKernel.muGenLaplace_residue_inversion_of_decay`
- `\label{thm:admissibility_finiteness_S1}`, `\label{thm:admissible_minimizer}`: `admissibility_finiteness_S1`, `admissibility_finiteness_S1_paramMuTimeScale`, `admissible_minimizer`, `admissible_minimizer_paramMuTimeScale`
- `\label{thm:fixed_point_convergence_transform_adomian}`, `\label{cor:first_order_truncation_estimate}`: `volterraOp_mapsTo_closedBall`, `volterraOp_contractingWith`, `volterraOp_existsUnique_fixedPoint`, `fixedPoint_hasDerivWithinAt_ode`, `tendsto_picardSeq_fixedPoint`, `adomianLimit_eq_fixedPoint`, `first_order_truncation_estimate`
- `\label{prop:admissible_region_parametric_kernel}`, `\label{thm:interior_optimality_transform_region}` & remark: `admissible_region_parametric_kernel`, `isOpen_paramAdmissibleSet`, `interior_optimality_transform_region`, `isLocalMin_dataObjective_iff`, `isMinOn_dataObjective_iff`

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_18291'
lake exe axioms --module 'Papers.arxiv_2606_18291'
```
