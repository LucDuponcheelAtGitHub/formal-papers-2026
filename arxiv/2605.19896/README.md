# Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic Materials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified when formalizing Benedikt Klein, Mario Ohlberger, and
Thomas Schuster, *Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
Materials* (`arXiv:2605.19896v2`, `main.tex`). Each item is
witnessed by a compiling genuine-carrier counterexample in `Papers/arxiv_2605_19896/PlateErrata.lean`
and paired with the exact amended formulation proved in the corresponding module.

### 1. Gårding Coercivity Constant `\alpha_q` and Omitted Korn Constant `c_K` (`main.tex:428, 1018, 1690-1700`)

* **Reported statement (`arXiv:2605.19896v2`, `main.tex:428`)**: Under Assumption 2.1
  (equation (2.7), stating `\kappa_p \|Y\|_F^2 \le \nabla_Y C_p(x, Y) : Y` for symmetric
  matrices `Y^\top = Y`), the paper states `\langle A(q)v, v \rangle_{V', V} + \alpha_q \|v\|_H^2
  \ge \alpha_q \|v\|_V^2` with `\alpha_q = q^\top \kappa`, and in Theorem 3.3 / Appendix A.2
  (`main.tex:1018`, `1690-1700`) states `\|v\|_V^2 \le a_{q_r}^{-1} \langle A(q_r)v, v \rangle`
  with `a_{q_r} = \tilde{\kappa} / C_P^2`.
* **Note**: Assumption 2.1 controls `\nabla_Y C_p(x, Y) : Y` only for symmetric matrices
  `Y = (Jv)_{\mathrm{sym}} = \varepsilon(v)`, whose `L^2`-norm is related to `\|v\|_V` via the
  clamped Korn constant `c_K` (`c_K \|v\|_V^2 \le \|\varepsilon(v)\|_{L^2}^2`) rather than `C_P^{-2}`
  or coefficient `1` in Gårding's inequality. On `unitBox3Config` (`\Omega = (0, 1)^3`, clamped on
  `x_0 = 0`) with isotropic elasticity `(\mu, \lambda) = (1, 1)` (`\alpha = 2`), the pure-shear
  displacement `v(x) = (0, x_0, 0) \in V` has `a(v, v) = 1`, `\|v\|_H^2 = 1/3`,
  `\|\nabla v\|_{L^2}^2 = 1`, and `\|v\|_V^2 = 4/3`, giving
  `a(v, v) + \alpha \|v\|_H^2 = 5/3 < 8/3 = \alpha \|v\|_V^2`, and contradicting
  `a_{q_r} = \tilde{\kappa} / C_P^2` for any Poincaré constant `C_P^2 < 8/3` (e.g., `C_P^2 = 3/2` or
  `2`).
* **Counterexample and formalization**: `erratum_garding_and_poincare_shear_counterexample` (`PlateErrata.lean`)
  constructs the concrete shear witness; `StoredEnergy.lean` (`AffineElasticSystem.coercive_Qad`,
  `affineBilinForm_coercive_Qad`) and `ErrorEstimation.lean` (`objective_apost_error_est`) prove
  global coercivity with the exact Korn-weighted coercivity constant `c_K \alpha_{\min}` (`c_A > 0`).

### 2. Missing `(\Delta t)^2` Factor in Eliminated Block-Step Forcing (`main.tex:675, 731, 744, 752, 843`)

* **Reported statement (`arXiv:2605.19896v2`, `main.tex:675`, `731`, `744`, `752`, `843`)**: The
  eliminated displacement and adjoint equations write `\zeta \Delta t R_{1,h}^{k-1+\zeta}` (and
  analogously `\zeta \Delta t R_{2,h}`, `\zeta \Delta t R_{3,h}`, `\zeta \Delta t R_{4,h}`) on the
  right-hand side when multiplying by `S_h(q_h, \zeta) = \rho M_H + (\Delta t)^2 \zeta^2 A_h(q_h)`.
* **Note**: Substituting the discrete velocity step into `(1 / \Delta t)(u^k - u^{k-1}) =
  \dot{u}^{k-1+\zeta}` multiplies the `\Delta t`-scaled velocity forcing by a second `\Delta t`,
  producing `\zeta (\Delta t)^2 R`. When `\Delta t \ne 1` and `R \ne 0`, `\zeta \Delta t R` does not
  equal the solution of the primal/adjoint first-order `\zeta`-scheme.
* **Counterexample and formalization**: `erratum_blockStep_dtSq_counterexample` (`PlateErrata.lean`) exhibits a
  well-posed scalar FOM (`\Delta t = 2`, `\zeta = 1`, `R = 1`) where `S_h(q, \zeta) u^1 = 4 \ne 2`;
  `DiscreteBochner.lean` (`isPrimalODE_implies_u_step`) proves the exact `\zeta (\Delta t)^2 R`
  identity and uses the consistent first-order block velocity system throughout.

### 3. Terminal-Zero Condition Makes Unshifted Discrete Gradient Vanish (`main.tex:719, 734-738, 784, 880, 932`)

* **Reported statement (`arXiv:2605.19896v2`, `main.tex:719`, `734-738`, `784`, `880`, `932`)**: The
  discrete FOM/ROM objective gradients and Gauss--Newton linearizations evaluate the sum over
  `k = 1, \dots, K` at `p_h^k` (`B_h(u_h^k)^\top p_h^k`) while setting terminal condition
  `p_h^K = \dot{p}_h^K = 0` (`main.tex:734`).
* **Note**: Differentiating the trapezoidal right-endpoint objective
  `J_h(q) = (\Delta t / 2) \sum_{k=1}^K \|C u_h^k(q) - y_h^{\delta,k}\|_{C_h}^2` pairs the
  `\zeta`-weighted primal/adjoint intermediate states `u_h^{k-1+\zeta}` and `p_h^{k+1-\zeta}` using
  `\zeta`-deconvolved endpoint forcing (`adjointEndpointForcing`). For `K = 1`, the paper's sum
  contains only the terminal term `k = 1 = K` with `p_h^1 = 0` and therefore vanishes identically
  even when `D J_h(q) \ne 0`.
* **Counterexample and formalization**: `erratum_discreteGrad_terminal_zero_counterexample` (`PlateErrata.lean`)
  exhibits a well-posed `K = 1` FOM where the paper's formula yields `0` while
  `D J_h(0)[1] = -1/8` and `(\nabla J_h(0))_0 = -1/8`; `FiniteElementModel.lean` (`hasFDerivAt_fomJ`,
  `fderiv_fomJ_apply`, `mInner_fomGradJ_eq_fderiv`) and `ReducedBasisModel.lean` (`hasFDerivAt_romJ`)
  prove the exact discrete Fréchet derivative and `M_Q`-gradient identities.

### 4. Mass Density `\rho`, Initial Error Term, and `\sqrt{\Delta t / \rho}` Scaling in Error Estimators (`main.tex:968-1014, 1528, 1644`)

* **Reported statement (`arXiv:2605.19896v2`, `main.tex:968-1014`, `1528`, `1644`)**: Theorem 3.2
  states `(\sum_{k=1}^K \|e^k\|_E^2)^{1/2} \le \Delta^{\mathrm{pr}}(q_r)` with energy norm
  `(\dot{e}^k)^\top M_H \dot{e}^k + (e^k)^\top A_h(q_r) e^k` omitting `\rho` (likewise in
  equation (A.1) at `main.tex:1528`) and without stating `u_r^0 = u_h^0, \dot{u}_r^0 =
  \dot{u}_h^0` in Theorem 3.2 (relying on `e^0 = \dot{e}^0 = 0` inside the proof at
  `main.tex:1644`). Theorem 3.3 (`main.tex:1014`) further writes `\tilde{\Delta}^{\mathrm{pr}}(q_r) \le
  \Delta^{\mathrm{pr}}(q_r)` for `\tilde{\Delta}^{\mathrm{pr}}(q_r) = (\Delta t \sum_{k=1}^K
  (e^k)^\top A_h(q_r) e^k)^{1/2}`.
* **Note**: Retaining homogeneous physical density `\rho > 0` gives physical energy norm
  `\|(e^k, \dot{e}^k)\|_E^2 = \rho \|\dot{e}^k\|_{M_H}^2 + \|e^k\|_{A_h(q_r)}^2` and scales the
  residual estimator by `1 / \sqrt{\rho}`, plus initial error `\sqrt{K} \|(e^0, \dot{e}^0)\|_E` when
  initial conditions are not reproduced exactly. Without `1 / \sqrt{\rho}` (and when `\rho < 1`),
  both the physical and unweighted energy errors can exceed `\Delta^{\mathrm{pr}}(q_r)`; with
  nonzero initial error `e^0 \ne 0`, `\Delta^{\mathrm{pr}}(q_r) = 0` can occur alongside strictly
  positive trajectory error; and without `\sqrt{\Delta t / \rho}`, `\tilde{\Delta}^{\mathrm{pr}}` can
  exceed `\Delta^{\mathrm{pr}}` whenever `\Delta t > \rho`.
* **Counterexample and formalization**: `erratum_errorEst_rho_init_dt_counterexample` (`PlateErrata.lean`)
  constructs explicit non-degenerate `IsWellPosedFOM` (`N_V = 2`) and `IsOrthonormalRB` (`n_V = 1 <
  N_V`) witnesses violating all three omitted factors (`8 < \sqrt{128}`, `8 < \sqrt{1088}`,
  `8 < 16`, and `0 < \|e^1\|_E`); `ErrorEstimation.lean` proves the exact general estimate
  (`state_apost_error_est_general`), the exact-initial-data bound (`state_apost_error_est`), the
  unit-density specialization (`state_apost_error_est_unit_density`), the exact scaling bound
  `tildeStateErrorEst F R q_r \le \sqrt{F.dt / F.\rho} * stateErrorEst F R q_r`
  (`tildeStateErrorEst_le_stateErrorEst`), and the residual objective bound
  `objective_apost_error_est_residual`.

## Source & Attribution

- **Title**: *Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic Materials*
- **Author(s)**: Benedikt Klein, Mario Ohlberger, Thomas Schuster
- **Copyright**: Copyright © 2026 Benedikt Klein, Mario Ohlberger, Thomas Schuster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19896 (`arXiv:2605.19896v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This folder formalizes `arXiv:2605.19896v2` in Lean 4 (`v4.36.0`, `module` system) under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms. All declarations live strictly inside `namespace Papers.arxiv_2605_19896`.

* **Continuous elastic inverse problem (Section 2)**: Clamped mixed-Dirichlet Sobolev domain
  $V = H^1_{\Gamma_D}(\Omega; \mathbb{R}^3) \hookrightarrow H = L^2(\Omega; \mathbb{R}^3)$,
  clamped Korn and mixed Poincaré inequalities, stored-energy systems and isotropic Hooke--Lamé
  tensors, strong/weak primal and backward adjoint hyperbolic well-posedness, continuous Fréchet
  differentiability of the parameter-to-state and forward observation operators, continuous
  IRGNM quadratic subproblems, and discrepancy stopping (`ElasticDomain.lean`, `StoredEnergy.lean`,
  `ContinuousInverseProblem.lean`).
* **Full-order and reduced-basis $\zeta$-schemes (Sections 3.1--3.2)**: Spatial Galerkin assembly
  from continuous variational forms and observation operators, unconditionally well-posed first-order
  $\zeta$-time-stepping primal and adjoint schemes ($\zeta \in [1/2, 1]$), exact discrete
  Fréchet differentiation via $\zeta$-deconvolved adjoint forcing, $M_Q$-gradients, Galerkin
  Petrov--Galerkin reduced models (`FOMData`, `RBData`, `IsOrthonormalRB`), and first-order
  surrogate consistency (`DiscreteBochner.lean`, `FiniteElementModel.lean`, `GalerkinAssembly.lean`,
  `ReducedBasisModel.lean`).
* **A posteriori error estimation and TR-IRGNM (Sections 3.2.1 & 4)**: Residual-based primal
  state error estimates (`state_apost_error_est_general`, `state_apost_error_est`,
  `tildeStateErrorEst_le_stateErrorEst`), objective error estimates (`objective_apost_error_est`,
  `objective_apost_error_est_residual`), local Lipschitz bounds on compact trust regions, Gram
  basis enrichment, POD snapshot compression (`podBasis_orthonormal_and_residual_le`,
  `mWeightedPod_orthonormal_and_residual_le`), and outer Algorithm 1 monotone descent and stopping
  invariants (`ErrorEstimation.lean`, `TrustRegionIRGNM.lean`).
* **Aluminum thin-plate application and formalization notes witnesses (Section 5)**: Concrete Section 5.1 plate
  geometry, physical constants, trilinear B-spline partition of unity, broadband excitation
  (`figures/excite.tex`), boundary sensor grids (`figures/sensors.tex`), defect parameter vectors,
  the joint non-vacuity theorem `plate_joint_nonvacuity`, and four genuine-carrier counterexamples
  for source discrepancies documented in `## Formalization Notes`
  (`ElasticPlateSetup.lean`, `ElasticPlateExample.lean`, `PlateErrata.lean`).
* **Scope boundary**: Runtime floating-point benchmark runs, timing tables, and visualization plots in
  Sections 5.2--5.5 are computational reporting rather than mathematical theorems and are not
  executed in Lean; the mathematical model geometry, parameters, excitation, sensors, and solver
  properties of Section 5 are formalized in `ElasticPlateSetup.lean` and
  `ElasticPlateExample.lean`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2605_19896.lean` | Umbrella barrel exporting all 12 submodules |
| `ElasticDomain.lean` | Clamped 3D Sobolev Gelfand triple, Korn/Poincaré inequalities, `Qad`, Frobenius calculus |
| `StoredEnergy.lean` | Stored-energy systems, uniform boundedness, Korn coercivity, isotropic Hooke--Lamé tensor |
| `DiscreteBochner.lean` | `FOMData`, `IsWellPosedFOM`, discrete Bochner forms, primal $\zeta$-time-stepping |
| `FiniteElementModel.lean` | Observation operators, `fomJ`, backward adjoint $\zeta$-scheme, `hasFDerivAt_fomJ`, FOM-IRGNM |
| `ReducedBasisModel.lean` | `RBData`, `IsOrthonormalRB`, lifted ROM trajectories, `romJ`, `hasFDerivAt_romJ`, ROM-IRGNM |
| `ErrorEstimation.lean` | Primal residual dual norms, discrete energy error bounds, `objErrorEst`, local Lipschitz control |
| `TrustRegionIRGNM.lean` | Radius trust-region subproblems, discrepancy principles, basis enrichment, POD, Algorithm 1 |
| `ContinuousInverseProblem.lean` | Continuous hyperbolic primal/adjoint solutions, parameter sensitivity, continuous IRGNM |
| `GalerkinAssembly.lean` | Spatial Galerkin assembly from `ElasticBodyConfig`, `AffineElasticSystem`, and `C_op` |
| `ElasticPlateSetup.lean` | Section 5.1 aluminum plate geometry, parameters, trilinear B-spline partition of unity |
| `ElasticPlateExample.lean` | Broadband excitation, sensor arrays, defect parameters, `plate_joint_nonvacuity` |
| `PlateErrata.lean` | Constructive counterexamples witnessing `## Formalization Notes` Items 1--4 |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_19896
lake exe axioms --module Papers.arxiv_2605_19896
```
