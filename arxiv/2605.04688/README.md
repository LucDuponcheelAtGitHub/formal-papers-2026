# Hamiltonian Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ziqian Li and Enrique Zuazua, *Hamiltonian Interface Dynamics for
Reduced-Order Optimization of Incompressible Mixing* (`arXiv:2605.04688`, dated 2026-05-06).

All formalized theorems and propositions live inside `namespace Papers.arxiv_2605_04688` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external
axioms or `sorry`. Bounded $C^2$ domains and pointwise divergence reuse the canonical `TauCeti`
carriers `TauCeti.IsC2BoundedDomain` and `TauCeti.PDE.pointwiseDiv` /
`TauCeti.PDE.IsClassicalDivergenceFreeOn`.

## Formalization Notes

Source: Ziqian Li, Enrique Zuazua, *Hamiltonian Interface Dynamics for Reduced-Order Optimization
of Incompressible Mixing*, `arXiv:2605.04688` (`main.tex`,
dated 2026-05-06).

### 1. Section 4.2 — Scaling of the Regularization Parameter in the Polyline Quadrature Estimate

- **Source location**: Section 4.2 (*Symplectic ODE solver for the interface*),
  `main.tex`, Eq. (4.3) (`eq:polyline_length`, lines 666–680).
- **Note**: Eq. (4.3) (`eq:polyline_length`) defines the discrete terminal polyline length at
  fixed smoothing parameter $\varepsilon > 0$ by
  $$\mathcal{L}_{h,\varepsilon}(X_M) := \sum_{j=1}^{N_p - 1} \ell_\varepsilon(X_M^{j+1} - X_M^j),
  \qquad \ell_\varepsilon(z) := \sqrt{|z|^2 + \varepsilon^2},$$
  and lines 674–680 state that as $N_p \to \infty$ with uniformly spaced markers
  $s_j = (j - 1)/(N_p - 1)$, $\mathcal{L}_{h,\varepsilon}(X_M)$ converges to
  $\int_0^1 \ell_\varepsilon(\partial_s X(T, s))\,ds$ with the quadrature bound
  $$\Bigl|\mathcal{L}_{h,\varepsilon}(X_M) - \int_0^1 \ell_\varepsilon(\partial_s X(T, s))\,ds\Bigr|
  \le \frac{C}{N_p}\,\|\partial_s^2 X(T, \cdot)\|_{L^\infty([0, 1])}$$
  for $W^{2,\infty}([0, 1]; \overline{\Omega})$ interfaces. Because $\ell_\varepsilon(z) \ge
  \varepsilon$ for every $z \in \mathbb{R}^2$, summing over $m = N_p - 1$ segments yields
  $\mathcal{L}_{h,\varepsilon}(X_M) \ge (N_p - 1)\varepsilon$, which diverges linearly as
  $N_p \to \infty$ whenever $\varepsilon > 0$ is held fixed independently of $N_p$. (In the
  reported numerical experiments, $\varepsilon = 10^{-8}$ and $N_p = 10^5$ yield
  $(N_p - 1)\varepsilon \approx 10^{-3}$, so the bias is numerically small at finite resolution,
  while the asymptotic $N_p \to \infty$ statement at fixed $\varepsilon > 0$ does not hold.)
- **Formalized counterexample**: In
  `Papers/arxiv_2605_04688/DiscreteOptimization.lean`, the unit horizontal segment
  `straightSegment` ($\gamma(s) = (s, 0)$) is a $W^{2,\infty}([0, 1]; \overline{B(0, 2)})$ curve
  (`straightSegment_isW2InfCurve`) with identically vanishing second derivative
  (`curveSecondDerivNorm_straightSegment`). For any $\varepsilon > 0$:
  - `polylineLength_straightSegment_eq` evaluates
    $\mathcal{L}_{h,\varepsilon}(X) = m\sqrt{m^{-2} + \varepsilon^2} \ge m\varepsilon$,
  - `polylineLength_unscaled_diverges_on_segment` shows that
    $|\mathcal{L}_{h,\varepsilon}(X) - \int_0^1 \ell_\varepsilon(\gamma'(s))\,ds|$ exceeds any
    bound $B \in \mathbb{R}$ for sufficiently large $m = N_p - 1$,
  - `not_polylineLength_quadrature_bound` refutes the displayed $O(1/N_p)\|\gamma''\|_{L^\infty}$
    estimate for every constant $C \in \mathbb{R}$.
- **Formalized statement**: Scaling the per-segment smoothing parameter to $\varepsilon / (N_p - 1)$
  equivalently forms the Riemann sum of $\ell_\varepsilon$ applied to finite-difference tangents:
  $$\widetilde{\mathcal{L}}_{h,\varepsilon}(X_M)
  := \frac{1}{N_p - 1} \sum_{j=1}^{N_p - 1} \ell_\varepsilon\!\bigl((N_p - 1)(X_M^{j+1} - X_M^j)\bigr)
  = \mathcal{L}_{h,\varepsilon / (N_p - 1)}(X_M),$$
  formalized as `scaledPolylineLength` (`scaledPolylineLength_eq_polylineLength_div`). Directly on
  any $W^{2,\infty}$ curve (`IsW2InfCurve`), `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`
  proves both quadrature error bounds in terms of `curveSecondDerivNorm`
  ($\|\gamma''\|_{L^\infty([0, 1])}$):
  $$\Bigl|\widetilde{\mathcal{L}}_{h,\varepsilon}(X_M) -
  \int_0^1 \ell_\varepsilon(\gamma'(s))\,ds\Bigr|
  \le \frac{1}{N_p - 1}\,\|\gamma''\|_{L^\infty([0, 1])}
  \le \frac{2}{N_p}\,\|\gamma''\|_{L^\infty([0, 1])}$$
  for all $N_p = m + 1 \ge 2$ and $\varepsilon > 0$ (with `abs_scaledPolylineLength_sub_integral_deriv_le`
  proving the corresponding bounds for any $C^1$ curve with $M_2$-Lipschitz derivative on $[0, 1]$),
  using the global $1$-Lipschitz property of $\ell_\varepsilon$. Moreover,
  `hasFDerivAt_scaledDiscreteCost_midpointTrajectory` verifies that the exact discrete adjoint and
  gradient formula of Remark 4.1 (`rem:discrete_exact`) holds identically for the step-scaled
  objective $\varepsilon \mapsto \varepsilon / (N_p - 1)$.

### 2. Section 4.4 — Active-Boundary Behaviour of the Projected Armijo Line Search

- **Source location**: Section 4.4 (*Optimization algorithm*), `main.tex`, Algorithm 4.1
  (`alg:optimize`), Step (1) on lines 784–788.
- **Note**: Algorithm 4.1 (`alg:optimize`) tests the projected trial point
  $\Pi_{B_{R_u}}(u^{(\ell)} + \eta\, d^{(\ell)})$ against the unprojected directional derivative:
  $$J_h\bigl(\Pi_{B_{R_u}}(u^{(\ell)} + \eta\, d^{(\ell)})\bigr)
  \le J_h(u^{(\ell)}) + c_1\,\eta\,\langle g^{(\ell)}, d^{(\ell)}\rangle.$$
  Whenever $\|u^{(\ell)}\| < R_u$ (or $\|u^{(\ell)}\| = R_u$ with
  $\langle u^{(\ell)}, d^{(\ell)} \rangle \le 0$), this condition holds for all sufficiently small
  $\eta > 0$ (`exists_projected_armijo_step`, `exists_projected_armijo_step_of_inner_nonpos`).
  However, at active boundary points $\|u^{(\ell)}\| = R_u$ where the search direction points
  outward ($\langle u^{(\ell)}, d^{(\ell)} \rangle > 0$), the radial projection collapses or
  contracts the outward component of $d^{(\ell)}$, so the unmodified inequality against
  $c_1 \eta \langle g^{(\ell)}, d^{(\ell)} \rangle$ can fail for every $\eta > 0$—even for
  $d = -g \ne 0$ and even at non-stationary boundary points where the projected tangent direction
  still achieves strict descent.
- **Formalized counterexamples**: In `Papers/arxiv_2605_04688/DiscreteOptimization.lean`:
  - `not_projected_armijo_step_on_boundary` exhibits $J(x) = -x_0$ at $u = (1, 0)$ with
    $\|u\| = R = 1$ and $d = -g = (1, 0)$ ($\langle g, d \rangle = -1 < 0$), where
    $\Pi_{B_1}(u + \eta d) = u$ and hence $J(\Pi_{B_1}(u + \eta d)) > J(u) + c_1 \eta \langle g, d \rangle$
    for all $\eta > 0$ and all $c_1 > 0$.
  - `not_projected_armijo_step_nonstationary_boundary` exhibits a non-stationary boundary point
    $u = (1, 0)$ for $J(x) = -10 x_0 - x_1$ with $d = -g = (10, 1)$, where the projected tangent
    direction $d_{\mathrm{tan}} = (0, 1)$ satisfies $\langle g, d_{\mathrm{tan}} \rangle = -1 < 0$
    yet the unmodified Armijo test with $c_1 = 1/2$ fails for every $\eta > 0$.
- **Formalized statement**: Using the projected tangent-cone direction `projectedTangentDir`
  ($d$ when $\|u\| < R$ or $\langle u, d \rangle \le 0$, and
  $d - \frac{\langle u, d \rangle}{R^2} u$ when $\|u\| = R$ and $\langle u, d \rangle > 0$),
  `tendsto_slope_ballProjection` computes the right-hand derivative of
  $\eta \mapsto \Pi_{B_R}(u + \eta d)$ at $\eta = 0^+$ across the entire closed ball $\|u\| \le R$.
  Whenever $\langle g, \mathrm{projectedTangentDir}\; R\; u\; d \rangle < 0$ and $c_1 < 1$,
  `exists_bertsekas_projected_armijo_step` and `exists_bertsekas_projected_armijo_backtracking`
  prove step-size existence and finite halving-backtracking termination for both the Bertsekas
  projected test $J(\Pi_{B_R}(u + \eta d)) \le J(u) + c_1 \langle g, \Pi_{B_R}(u + \eta d) - u \rangle$
  and the tangent-cone test $J(\Pi_{B_R}(u + \eta d)) \le J(u) + c_1 \eta \langle g, d_{\mathrm{tan}} \rangle$.

## Source & Attribution

- **Title**: *Hamiltonian Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing*
- **Author(s)**: Ziqian Li, Enrique Zuazua
- **Copyright**: Copyright © 2026 Ziqian Li, Enrique Zuazua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04688 (`arXiv:2605.04688v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with the Section 4.2 quadrature discrepancy and Section 4.4 boundary Armijo test documented and repaired in `DiscreteOptimization.lean`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, propositions, lemmas, and theorems in Sections 2, 3,
  and 4 together with Remarks 3.5 (`rem:control_constraints`), 3.6 (`rem:penalty_choice`), 3.9
  (`rem:disc_cont_consistency`), and 4.1 (`rem:discrete_exact`):
  - Hamiltonian velocity representation, incompressibility (`TauCeti.PDE.pointwiseDiv`), boundary
    tangency (`eq:incomp_bc`, Eq. (1.2)), smooth interface variational ODE (Proposition 2.1,
    `prop:interface_ode`), and arc-length variation identity (`eq:length`, Eq. (2.4)).
  - Zero-contour Lagrangian transport (Proposition 3.1, `prop:zero_contour`), Carathéodory flow
    invariance on `TauCeti.IsC2BoundedDomain`, state well-posedness and existence of an optimal
    control in the bounded $L^2$-ball (Theorem 3.3, `prop:H3`), and eigenvalue coercivity lower
    bound (Remark 3.5, `rem:control_constraints`).
  - Well-posedness of the backward linear adjoint system (Lemma 3.7, `lem:adjoint_wp`), Fréchet
    differentiability and explicit $L^2$ reduced gradient (Proposition 3.8, `prop:adjoint`), and
    diagonal Gram specialization (Remark 3.9, `rem:disc_cont_consistency`).
  - Implicit midpoint time-symmetry, equivalence with `implicitMidpointTableau`, Banach fixed-point
    convergence and nonlinear symplecticity, exact discrete adjoint/gradient (Remark 4.1,
    `rem:discrete_exact`, under global $C^2$/Lipschitz velocity and contraction step-size
    hypotheses), closed-ball projection, reset Polak–Ribière conjugate-gradient direction, and
    projected Armijo backtracking (for interior/non-outward directions and across the entire
    closed ball via the Bertsekas projected Armijo condition).
  - Section 5 analytical properties of the cellular-flow basis (`eq:cellular`, $M = \frac{1}{4} I_N$),
    the Doswell frontogenesis field (`eq:v_Doswell`) with global $C^1$ regularity and everywhere
    divergence-freeness (including at the removable vortex center $x = c$), the $C^1$ cubic radial
    cutoff, and the five-cell Doswell superposition $\mathbf{b}_2$ supported on five embedded
    (and pairwise-disjoint for $2 R_c \le d$, $d + R_c \le 1/2$) discs in
    $\Omega = B((1/2, 1/2), 1/2)$ with global $C^1$ regularity, everywhere divergence-freeness,
    and no-penetration on $\partial\Omega$, alongside non-vacuity witnesses on the unit disc
    (`Benchmarks.lean`).
- **Formalization notes (`## Formalization Notes`)**:
  - Section 4.2 (Eq. (4.3), `eq:polyline_length`, `main.tex:666–680`): counterexample
    (`not_polylineLength_quadrature_bound`) and step-scaled repair (`scaledPolylineLength`,
    `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`).
  - Section 4.4 (Algorithm 4.1, `alg:optimize` Step (1), `main.tex:784–788`): active-boundary
    counterexamples (`not_projected_armijo_step_on_boundary`,
    `not_projected_armijo_step_nonstationary_boundary`), inward/tangential boundary extension
    (`exists_projected_armijo_step_of_inner_nonpos`), and Bertsekas projected Armijo repair
    (`exists_bertsekas_projected_armijo_step`, `exists_bertsekas_projected_armijo_backtracking`).
- **Prose / empirical sections without Lean theorem claims**:
  - **Remark 3.2 (`rem:critical_mixnorm`)** (`main.tex:331–346`): the distributional BV
    total-variation and formal Plancherel $\dot{H}^{-1/2}$ asymptotic heuristic discussion.
  - **Section 5 numerical experiments** (`sec:numerics_exp`): the Python/PyTorch ODE/PDE
    simulations, plots, and timing comparisons.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|---|---|---|
| Sec. 2 (Eq. (2.1) `eq:velocity`, incompressibility) & Sec. 3.1 standing hypotheses (Eq. (3.1)–(3.2)) | `Papers/arxiv_2605_04688/Defs.lean` | `symplecticJ`, `streamVelocity`, `pointwiseDiv_streamVelocity_eq_zero`, `isClassicalDivergenceFreeOn_streamVelocity`, `regNorm`, `regNormGrad`, `IsStreamBasis`, `IsW2InfCurve`, `norm_curveDeriv_sub_le` |
| Sec. 3.1 (Eq. (3.4) `eq:basis_constants`–Eq. (3.8) `eq:gram_identity`) | `Papers/arxiv_2605_04688/ControlSpace.lean` | `ControlSpace`, `admissibleControls`, `basisConst`, `norm_iteratedFDeriv_streamFun_le`, `gramMatrix`, `gramMatrix_posDef`, `controlPenalty` |
| Sec. 3.1 (Carathéodory flow setup) | `Papers/arxiv_2605_04688/FlowSetup.lean` | `extBasis`, `extVelocityField`, `hamiltonianFlow`, `hamiltonianFlowInv` |
| Sec. 2 (Eq. (1.2) `eq:incomp_bc`) & Sec. 3.1 (domain invariance of $\Phi_\psi$) | `Papers/arxiv_2605_04688/FlowInvariance.lean` | `inner_streamVelocity_gradient_defining_eq_zero`, `exists_defining_inner_streamVelocity_eq_zero`, `hamiltonianFlow_mem_closure`, `hamiltonianFlow_bijOn_closure` |
| Sec. 2 (Prop. 2.1 `prop:interface_ode`, Eq. (2.4) `eq:length`) & Sec. 3.1 (Prop. 3.1 `prop:zero_contour`) | `Papers/arxiv_2605_04688/InterfaceTransport.lean` | `interface_ode_smooth`, `interface_length_eq_eVariationOn`, `transport_zero_contour` |
| Sec. 3.1 (state ODEs Eq. (2.3a)–(2.3b), Eq. (3.14)–(3.15)) | `Papers/arxiv_2605_04688/StateSystem.lean` | `velJacobian`, `statePos`, `stateTan`, `state_unique`, `norm_stateTan_le`, `norm_stateTan_le_of_admissible` |
| Sec. 3.1 (joint continuity, $\partial_s X = a$, Eq. (3.16) `eq:Map`) | `Papers/arxiv_2605_04688/StateRegularity.lean` | `hasDerivWithinAt_statePos_space`, `statePos_eVariationOn_eq`, `norm_stateTan_sub_space_le`, `continuousOn_statePos`, `continuousOn_stateTan` |
| Sec. 3.1 (Thm. 3.3 `prop:H3`(i), Rem. 3.5 `rem:control_constraints`, Rem. 3.6 `rem:penalty_choice`) | `Papers/arxiv_2605_04688/StateStability.lean` | `gramOp`, `gramMatrixMinEig`, `exists_state_control_lipschitz`, `costFunctional`, `continuous_costFunctional`, `theorem_H3_part_i`, `regInterfaceLength_le`, `costFunctional_ge_eigenvalue` |
| Sec. 3.1 (Thm. 3.3 `prop:H3`(ii) & combined Thm. 3.3) | `Papers/arxiv_2605_04688/Existence.lean` | `theorem_H3_part_ii`, `theorem_H3` |
| Sec. 3.2 (Lem. 3.7 `lem:adjoint_wp`, Eq. (3.18a)–(3.18c)) | `Papers/arxiv_2605_04688/AdjointSystem.lean` | `velThirdOrder`, `adjointP`, `adjointQ`, `adjoint_unique`, `continuousOn_adjointPair`, `adjoint_wellPosed` |
| Sec. 3.2 (Prop. 3.8 `prop:adjoint` Step 1a: Eq. (3.21a)–(3.21c)) | `Papers/arxiv_2605_04688/LinearizedState.lean` | `linStatePos`, `linStateTan`, `linState_unique`, `norm_linStatePos_le`, `norm_linStateTan_le`, `continuousOn_linStatePair` |
| Sec. 3.2 (Prop. 3.8 `prop:adjoint`, Eq. (3.19)–(3.23), Rem. 3.9 `rem:disc_cont_consistency`) | `Papers/arxiv_2605_04688/ReducedGradient.lean` | `hasFDerivAt_statePairMap`, `lagrangian_identity`, `reducedCostGrad`, `hasFDerivAt_costFunctional`, `ae_reducedCostGrad_apply`, `ae_reducedCostGrad_apply_of_diagonal_gram`, `reduced_gradient_via_adjoint` |
| Sec. 4.1–4.3 (midpoint symplecticity, Eq. (4.4) `eq:Jh_impl`–`eq:grad_impl`, Rem. 4.1 `rem:discrete_exact`) | `Papers/arxiv_2605_04688/DiscreteAdjoint.lean` | `midpointStep`, `isMidpointStep_iff_implicitMidpointTableau`, `midpointStep_discreteVelocity_symplectic`, `polylineLength`, `discreteCost`, `discreteAdjoint`, `discreteGrad`, `hasFDerivAt_discreteCost_midpointTrajectory` |
| Sec. 4.2 (quadrature note & repair) & Sec. 4.4 (Algorithm 4.1 `alg:optimize`, `eq:projection`) | `Papers/arxiv_2605_04688/DiscreteOptimization.lean` | `not_polylineLength_quadrature_bound`, `scaledPolylineLength`, `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`, `ballProjection`, `prBeta`, `prSearchDir`, `not_projected_armijo_step_on_boundary`, `exists_bertsekas_projected_armijo_step` |
| Sec. 5 (`eq:cellular`, `eq:v_Doswell`, cutoff $C(r)$, 5-cell $\mathbf{b}_2$) & unit-disc witnesses | `Papers/arxiv_2605_04688/Benchmarks.lean` | `streamVelocity_cellularMode`, `pointwiseDiv_streamVelocity_cellularMode`, `gramMatrix_cellularBasis`, `contDiff_one_doswellVelocity`, `pointwiseDiv_doswellVelocity_eq_zero`, `contDiff_one_doswellCutoff`, `doswellFiveCellVelocity`, `pointwiseDiv_doswellFiveCellVelocity_eq_zero`, `inner_doswellFiveCellVelocity_on_frontier`, `exists_minimizer_unitDisc_example`, `adjoint_and_gradient_unitDisc_example`, `transport_zero_contour_unitDisc_example` |
