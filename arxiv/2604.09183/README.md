# Restoring Convergence Order in Explicit Runge–Kutta Integration of Hyperbolic PDE with Time-Dependent Boundary Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Giorgio Maria Cavallazzi, Miguel Pérez Cuadrado, and Alfredo Pinelli**, *"Restoring Convergence Order in Explicit Runge–Kutta Integration of Hyperbolic PDE with Time-Dependent Boundary Conditions"*, `arXiv:2604.09183v1` (2026).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing **Giorgio Maria Cavallazzi, Miguel Pérez Cuadrado, and Alfredo Pinelli**, *"Restoring Convergence Order in Explicit Runge–Kutta Integration of Hyperbolic PDE with Time-Dependent Boundary Conditions"*, `arXiv:2604.09183v1` (`main.tex`). Each item pairs a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing hypotheses with a sharp amended theorem proved under standard Lean axioms.

---

### 1. Shifted Second-Moment Stencil Formula (Eqs. (2.5), (A.3))

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 2, Eq. (2.5) (`main.tex` line 110) and Appendix A, Eq. (A.3) (`main.tex` line 728).
- **Note**: Equation (2.5) defines the near-boundary second-moment deviation as
  $$\sigma_m = \frac{1}{2}\left[\sum_{j=0}^{4}(j-m)^2 w_j^{(m)} - 1\right],$$
  and Eq. (A.3) includes both `- 1` and an extra factor of $\Delta x$ inside the underbrace defining $\sigma_m$. Expanding $u(x_j, t^n)$ around $x_m = m \Delta x$ under first-derivative consistency $\sum_{j=0}^4 w_j^{(m)} = 0$ and $\sum_{j=0}^4 (j - m) w_j^{(m)} = 1$ yields the quadratic spatial coefficient
  $$\sigma_m = \frac{1}{2}\sum_{j=0}^{4}(j-m)^2 w_j^{(m)}$$
  without `- 1` (agreeing with the numerical value $\sigma_2 = 0.000$ reported for the standard third-order node-2 Taylor closure in Table 6, `main.tex` line 831). Under the printed `- 1` shift, the classical third-order closure $w^{(2)} = (\frac{1}{6}, -1, \frac{1}{2}, \frac{1}{3}, 0)$ evaluates to $-\frac{1}{2} \neq 0$, leaving an uncancelled $\frac{1}{2}\Delta x\, u_{xx}(x_2, t^n)$ term rather than $\mathcal{O}(\Delta x^2)$.
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.paperSigma_counterexample_on_taylor_stencil` (`Papers/arxiv-2604.09183/StencilFramework.lean`).
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.secondMomentCoeff`, `Papers.arxiv_2604_09183.boundaryStencilOp_taylor_at_isBigO`, `Papers.arxiv_2604_09183.boundaryStencilOp_taylor_grid_isBigO`, and `Papers.arxiv_2604_09183.semiDiscreteDeriv_taylor_grid_isBigO` (`Papers/arxiv-2604.09183/StencilFramework.lean`).

---

### 2. General $s$-Stage Runge–Kutta Boundary Truncation Formula (Theorem 2.1)

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 2, Theorem 2.1, Eqs. (2.10)–(2.15) (`main.tex` lines 142–179).
- **Note**: Equations (2.10)–(2.15) write the one-step local truncation error at $m \in \{1, 2\}$ under fixed-CFL refinement $\Delta x = c \Delta t / \lambda = \Theta(\Delta t)$ as
  $$\tau_m = \Delta t^2\bigl[P c^2 u_{xx}(x_m, t^n) + Q g_{tt}(t^n) + R \gamma_m^{(1)} + S \gamma_m^{(2)}\bigr] + \mathcal{O}(\Delta t^3),$$
  with $\gamma_m^{(1)} = -\frac{c w_0^{(m)}}{\Delta x} g_{tt}(t^n)$ and $\gamma_m^{(2)} = -\frac{c w_0^{(1)}}{\Delta x} g_{tt}(t^n)$. Under $\Delta x = \Theta(\Delta t)$, $\Delta t^2 \gamma_m^{(1)} = -\lambda w_0^{(m)} \Delta t\, g_{tt}(t^n)$ is $\Theta(\Delta t)$ rather than $\Theta(\Delta t^2)$, and line 178 states that $S \gamma_1^{(2)} = 0$ at $m = 1$ even when $S$ and $\gamma_1^{(2)}$ are individually nonzero. In the exact stage recursion, the linear part $c_k \Delta t\, g_t(t^n)$ of the stage boundary mismatch cancels against the first-derivative stencil action $-c \Delta t D_m u^n$, spatial second-moment deviations $\sigma_m$ propagate across stages via `betaCoeff`, and stage-order-2 defects propagate across up to $s - 1$ hops via powers $(\mathcal{D}_{\mathrm{int}})^{r+1}\mathbf{1}$ weighted by `alphaCoeff`.
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.thm_general_paper_formula_counterexample` (`Papers/arxiv-2604.09183/GeneralTruncation.lean`), proving on `shuOsherRK3Tableau` with fourth-order Taylor closures `(taylor4Stencil1, taylor4Stencil2)` at $c = 1$, $\lambda = 1 / 2$ ($\Delta x = 2 \Delta t$), and $u(x, t) = \frac{1}{2}(x - t)^2$ at node $m = 2$ that `localTruncationError` minus `paperTauFormula` equals $\frac{1}{144}\Delta t - \frac{707}{4320}\Delta t^2$, which is not $\mathcal{O}(\Delta t^3)$.
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.truncationQuadFactor`, `Papers.arxiv_2604_09183.leadingTruncationCoeff`, and `Papers.arxiv_2604_09183.general_rk_boundary_truncation_isBigO` (`Papers/arxiv-2604.09183/GeneralTruncation.lean`).

---

### 3. Spatial Order-Restoration Solvability When $R = 0$ (Proposition 2.2)

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 2, Proposition 2.2, Eqs. (2.18)–(2.21) and (2.25) (`main.tex` lines 214–251).
- **Note**: Proposition 2.2 states that on the six-dimensional consistency manifold, the order-restoring system (2.18)–(2.21) is solvable if and only if $R(\mathbf{b}, \mathbf{c}, \mathsf{A}) \neq 0$, concluding in the proof that when $R = 0$ no purely spatial closure in this framework can cancel the boundary truncation error. While the literal four-equation system with first equation $R w_0^{(1)} = -Q$ is solvable if and only if $R \neq 0 \vee Q = 0$ (`solvable_paper_affine_system_iff`), true $\mathcal{O}(\Delta t^3)$ spatial order restoration at $m \in \{1, 2\}$ on `consistencyAffineSubspace` holds even when $R = 0$ and $Q \neq 0$: setting $w_0^{(1)} = w_0^{(2)} = 0$ makes $(\mathcal{D}_{\mathrm{int}} \mathbf{1})_1 = (\mathcal{D}_{\mathrm{int}} \mathbf{1})_2 = 0$, decoupling the one-hop mismatch pathway regardless of $R$.
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.heun_order_restoration_solvable_despite_coeffR_zero` and `Papers.arxiv_2604_09183.heun_order_restoration_localTruncationError_isBigO` (`Papers/arxiv-2604.09183/SolvabilityAndWSO.lean`), showing that Heun's 2-stage classical order-2 explicit method (`heunTableau`) has $R = 0$ and $Q = 1 / 4 \neq 0$, yet `(makeConsistentStencil 1 0 0 0, centered2Stencil2) ∈ consistencyAffineSubspace` achieves $\mathcal{O}(\Delta t^3)$ local truncation error at $m \in \{1, 2\}$ for all $\lambda > 0$.
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.solvable_paper_affine_system_iff`, `Papers.arxiv_2604_09183.exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero`, and `Papers.arxiv_2604_09183.universal_order_restoring_closures_threeStage_isBigO` (`Papers/arxiv-2604.09183/SolvabilityAndWSO.lean`).

---

### 4. Tall-Tree Coefficient $R$ on Explicit Order-3 Weak-Stage-Order Schemes (Corollary 2.3)

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 2, Corollary 2.3 (`main.tex` lines 255–262).
- **Note**: Corollary 2.3 states that classical order-3 explicit weak-stage-order (WSO) schemes satisfy $R(\mathbf{b}, \mathbf{c}, \mathsf{A}) = \sum_k b_k \sum_{j < k} a_{kj} c_j = 0$. On any explicit Butcher tableau ($a_{kj} = 0$ for $j \ge k$), $\sum_k b_k \sum_{j < k} a_{kj} c_j = \sum_{k, j} b_k a_{kj} c_j$, which equals $\frac{1}{6} \neq 0$ for every classical order-3 scheme by the cubic tall-tree Butcher order condition (`coeffR_eq_one_sixth_of_isExplicit_isOrderThree`). Weak-stage-order-2 tableaux instead satisfy orthogonality $\mathbf{b}^\top (A_{<})^r \mathbf{d}^{(2)} = 0$ for all $r \ge 0$ (`IsWeakStageOrderTwo`, equivalent to $\forall r,\, \alpha_r(T) = 0$): they automatically achieve $\mathcal{O}(\Delta t^3)$ local truncation error whenever $\sigma_1 = \sigma_2 = 0$, and exhibit $\Theta(\Delta t^2)$ order reduction in numerical tests with `standardStencil1` because $\sigma_1(\texttt{standardStencil1}) = -1 \neq 0$.
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.wsoOrder3Tableau_coeffR_ne_zero` (`Papers/arxiv-2604.09183/SolvabilityAndWSO.lean`), exhibiting a 4-stage explicit classical order-3 WSO-2 tableau (`wsoOrder3Tableau`, with positive weights and distinct nodes) satisfying `coeffR wsoOrder3Tableau = 1 / 6 ≠ 0`.
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.coeffR_eq_one_sixth_of_isExplicit_isOrderThree` (`GeneralTruncation.lean`), `Papers.arxiv_2604_09183.wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero`, `Papers.arxiv_2604_09183.wso2_localTruncationError_isBigO_of_secondMoment_zero`, and `Papers.arxiv_2604_09183.wsoOrder3Tableau_standard_truncation_ne_zero` (`Papers/arxiv-2604.09183/SolvabilityAndWSO.lean`).

---

### 5. Appendix A SSP-RK3 Truncation Expansion and Cancellation Expressions (Eqs. (A.8), (A.10))

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 2, Eqs. (2.22)–(2.24) (`main.tex` lines 229–235), Section 3, Eq. (3.5) (`main.tex` line 300), and Appendix A, Eqs. (A.8)–(A.11) (`main.tex` lines 773–815).
- **Note**: Equations (A.8) and (A.10) write the SSP-RK3 local truncation errors as $\tau_1 = -c \sigma_1 \Delta x \Delta t\, u_{xx} + \Delta t^2 [\frac{1}{6} - \frac{2\lambda}{3} w_0^{(1)}] g_{tt} + \mathcal{O}(\Delta t^3)$ and $\tau_2 = -c \sigma_2 \Delta x \Delta t\, u_{xx} + \Delta t^2 [\frac{1}{6} - \frac{2\lambda}{3} w_0^{(2)} - \frac{\lambda}{3} w_0^{(1)}] g_{tt} + \mathcal{O}(\Delta t^3)$ (and Eq. (3.5) writes $w_0^{(1)} = -1$ when $\sigma_1 = \sigma_2 = 0$, whereas setting Eq. (A.9) to zero at $\sigma_1 = 0$ would give $w_0^{(1)} = \frac{1}{4\lambda}$). Because SSP-RK3 satisfies $Q = R = \frac{1}{6}$ (`alphaCoeff 0 = 0`), the one-hop stage defect cancels identically and the exact quadratic truncation factor is $-\lambda \sigma_m + \frac{1}{2}\lambda^2 (\mathcal{D}_{\mathrm{int}} \boldsymbol{\sigma})_m - \frac{1}{6}\lambda^3 (\mathcal{D}_{\mathrm{int}}^2 \boldsymbol{\sigma})_m - \frac{1}{12}\lambda^4 (\mathcal{D}_{\mathrm{int}}^2 \mathbf{1})_m$.
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.appendix_ssprk3_tau_formula_counterexample` (`Papers/arxiv-2604.09183/SSPRK3Analysis.lean`), proving on `shuOsherRK3Tableau` with `(taylor4Stencil1, taylor4Stencil2)` at $c = 1$, $\lambda = 1 / 2$ ($\Delta x = 2 \Delta t$), and $u(x, t) = \frac{1}{2}(x - t)^2$ that `localTruncationError` differs from `appendixTau1Formula` by $-\frac{233}{960}\Delta t^2$ at $m = 1$ and from `appendixTau2Formula` by $-\frac{767}{4320}\Delta t^2$ at $m = 2$.
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.sspRK3_truncationQuadFactor_eq`, `Papers.arxiv_2604_09183.sspRK3_leadingTruncationCoeff_of_secondMoment_zero`, and `Papers.arxiv_2604_09183.sspRK3_nonzero_w0_family_order_restoration` (`Papers/arxiv-2604.09183/SSPRK3Analysis.lean`, constructing an explicit one-parameter CFL-independent order-restoring family parameterized by arbitrary $w_0^{(1)} \neq 1 / 10$, including $w_0^{(1)} = -1$ and $w_0^{(1)} = -0.3813$).

---

### 6. Single-Node Boundary Optimisation Under Fixed Five-Point Stencils (Proposition 3.1)

- **Compiled source location (`arXiv:2604.09183v1`)**: Section 3, Proposition 3.1 (`main.tex` lines 307–318).
- **Note**: Proposition 3.1 states that if $D_2$ is fixed to a Taylor-derived stencil with CFL-independent boundary weight, then the SSP-RK3 cancellation conditions can hold at most at an isolated CFL value $\lambda$, citing the $\lambda^{-1}$-dependent relation $w_0^{(2)} = \frac{1}{2}(1 + \lambda^{-1})$ from Eq. (2.23) (`main.tex` lines 231, 315). Within the five-point near-boundary framework (2.1), fixing $D_2$ to the Table 1 Taylor closure `standardStencil2` ($w_0^{(2)} = 1 / 6$, $\sigma_2 = 0$) still leaves three parameters $(w_0^{(1)}, \sigma_1, w_4^{(1)})$ in $D_1$, which uniquely solve $\sigma_1 = 0$, $(\mathcal{D}_{\mathrm{int}}^2 \mathbf{1})_2 = 0$, and $(\mathcal{D}_{\mathrm{int}}^2 \mathbf{1})_1 = 0$ via $w^{(1)} = \bigl(\frac{13}{180}, -\frac{1732}{1425}, \frac{1016}{1425}, \frac{3982}{4275}, -\frac{2857}{5700}\bigr)$ independently of $\lambda$. Single-node tuning genuinely fails for all but at most three positive CFL values when $D_1$ is restricted to a compact four-point stencil ($w_4^{(1)} = 0$), when $\sigma_2 \neq 0$, or when $D_1$ is fixed to `standardStencil1` ($\sigma_1 = -1 \neq 0$).
- **Counterexample in Lean**: `Papers.arxiv_2604_09183.prop_single_node_counterexample` (`Papers/arxiv-2604.09183/SSPRK3Analysis.lean`), proving that `(singleNodeTunedStencil1, standardStencil2) ∈ consistencyAffineSubspace` achieves $\mathcal{O}(\Delta t^3)$ local truncation error at both $m = 1$ and $m = 2$ for all $c > 0$, all $\lambda > 0$, and all $C^3$ advection solutions.
- **Amended theorem(s)**: `Papers.arxiv_2604_09183.sspRK3_single_node_fourPoint_insufficient`, `Papers.arxiv_2604_09183.sspRK3_nonzero_sigma2_single_node_insufficient`, `Papers.arxiv_2604_09183.sspRK3_fixed_standardStencil1_insufficient`, and `Papers.arxiv_2604_09183.cfl_inv_relation_injOn` (`Papers/arxiv-2604.09183/SSPRK3Analysis.lean`).

## Source & Attribution

- **Title**: *Restoring Convergence Order in Explicit Runge–Kutta Integration of Hyperbolic PDE with Time-Dependent Boundary Conditions*
- **Author(s)**: Giorgio Maria Cavallazzi, Miguel Pérez Cuadrado, Alfredo Pinelli
- **Copyright**: Copyright © 2026 Giorgio Maria Cavallazzi, Miguel Pérez Cuadrado, Alfredo Pinelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09183 (`arXiv:2604.09183v1`, submitted 2026-04-10; `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every analytical definition, consistency-manifold theorem, general $s$-stage explicit Runge–Kutta boundary truncation expansion, spatial compensation solvability and weak-stage-order criterion, Shu–Osher SSP-RK3 and classical RK4 specialization, Gershgorin spectral stability bound, and coupled 1D supersonic linearised Euler modal decoupling result in `arXiv:2604.09183v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero external axiom assumptions), inside `namespace Papers.arxiv_2604_09183`.

Where compiled equations or theorem statements in `arXiv:2604.09183v1` contain algebraic discrepancies (such as the `- 1` shift in the second-moment definition, omitted multi-hop stencil and second-moment propagation terms in the general and SSP-RK3 truncation formulas, spatial order restoration when $R = 0$, $R = 1 / 6 \neq 0$ on explicit order-3 WSO schemes, and five-point single-node tuning against `standardStencil2`), the formalization provides both a compiling counterexample to the literal printed formula and the sharp amended theorem; see `## Formalization Notes`. Heuristic stochastic differential-evolution searches and empirical grid-refinement convergence plots on manufactured nonlinear Burgers flow and 2D split advection (Sections 4–5) are numerical studies; their exact consistency affine subspace, discrete $L^2$ and stability-augmented cost functionals, Gershgorin eigenvalue enclosures, Table 1 spectral comparisons, coupled supersonic Euler characteristic decoupling, and smooth trigonometric benchmark wave $u(x, t) = \sin(\pi(x - t))$ are formalized directly.

## Module Structure and Source Correspondence

Umbrella export: [`Papers/arxiv-2604.09183.lean`](Papers/arxiv_2604_09183/).

| Paper Section / References (`arXiv:2604.09183v1`) | Lean Module | Key Declarations (`Papers.arxiv_2604_09183`) |
|:--- |:--- |:--- |
| §2 Spatial framework, consistency manifold & Taylor action (Eqs. (2.1)–(2.5), Fig. 1, Table 1, Eq. (A.3)) | [`StencilFramework.lean`](Papers/arxiv_2604_09183/StencilFramework.lean) | `boundaryStencilOp`, `upwind5StencilOp`, `semiDiscreteDeriv`, `interiorStencilOp`, `IsConsistentClosurePair`, `secondMomentCoeff`, `consistencyAffineSubspace`, `finrank_direction_consistencyAffineSubspace`, `surjective_closureMomentMap`, `boundaryStencilOp_taylor_grid_isBigO`, `upwind5StencilOp_taylor_at_isBigO`, `paperSigma_counterexample_on_taylor_stencil` |
| §2 General $s$-stage explicit RK boundary truncation (Eqs. (2.6)–(2.15), Theorem 2.1) | [`GeneralTruncation.lean`](Papers/arxiv_2604_09183/GeneralTruncation.lean) | `rkBoundaryStages`, `rkBoundaryStep`, `localTruncationError`, `stageMismatch_taylor_isBigO`, `coeffP`, `coeffQ`, `coeffR`, `coeffS`, `alphaCoeff`, `betaCoeff`, `coeffR_eq_one_sixth_of_isExplicit_isOrderThree`, `truncationQuadFactor`, `leadingTruncationCoeff`, `eq_travelingWave_of_advection_pde`, `general_rk_boundary_truncation_isBigO`, `thm_general_paper_formula_counterexample` |
| §2 Solvability & weak-stage-order analysis (Eqs. (2.18)–(2.21), Proposition 2.2, Corollary 2.3) | [`SolvabilityAndWSO.lean`](Papers/arxiv_2604_09183/SolvabilityAndWSO.lean) | `solvable_paper_affine_system_iff`, `heun_order_restoration_solvable_despite_coeffR_zero`, `heun_order_restoration_localTruncationError_isBigO`, `universalThreeStageClosure1`, `universalThreeStageClosure2`, `universal_order_restoring_closures_threeStage_isBigO`, `IsWeakStageOrderTwo`, `wsoOrder3Tableau_coeffR_ne_zero`, `wso2_localTruncationError_isBigO_of_secondMoment_zero`, `wsoOrder3Tableau_standard_truncation_ne_zero` |
| §3–§4.1, §4, §5.3, §6.1 RK4 tableau, stability cost, Gershgorin discs & Euler eigenstructure (Eq. (3.1), Eqs. (4.1)–(4.3), §4.1, Eq. (5.1), Eq. (6.1)) | [`StabilityAndEuler.lean`](Papers/arxiv_2604_09183/StabilityAndEuler.lean) | `shuOsherRK3Tableau_stabilityFunction`, `rk4Tableau`, `rk4Tableau_isOrderFour`, `rk4Tableau_stabilityFunction`, `discreteGridL2Error`, `stabilityAugmentedCost`, `semiDiscreteMatrix_eigenvalue_mem_gershgorin_disc`, `spectral_stability_of_gershgorin_cfl`, `table1_row1_gershgorinRadius_strict_comparison`, `table1_row1_spectralExcursion_strict_comparison`, `linearizedEulerMatrix`, `supersonic_eigenvalues_pos`, `eulerModal_diagonalization` |
| §3, §5 (Table 3), §6.2 & Appendix A SSP-RK3 specialisation, single-node classification, coupled Euler RK decoupling & trigonometric benchmark (§3, Proposition 3.1, §6, Appendix A) | [`SSPRK3Analysis.lean`](Papers/arxiv_2604_09183/SSPRK3Analysis.lean) | `shuOsherRK3Tableau_truncation_scalars`, `rk4Tableau_truncation_scalars`, `sspRK3_truncationQuadFactor_eq`, `sspRK3_nonzero_w0_family_order_restoration`, `appendix_ssprk3_tau_formula_counterexample`, `prop_single_node_counterexample`, `sspRK3_single_node_fourPoint_insufficient`, `sspRK3_nonzero_sigma2_single_node_insufficient`, `eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep`, `supersonic_euler_universal_order_restoration_isBigO`, `intended_domain_trigonometric_benchmark` |
