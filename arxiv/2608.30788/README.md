# Model Reduction of Port-Hamiltonian Systems via Neural Networks (`arXiv:2608.30788`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical theory and benchmark model
of **Silke Glas, Alexander Heinlein, Harald Monsuur, and Hongliang Mu**, *"Model reduction of
port-Hamiltonian systems via neural networks"* (`arXiv:2608.30788`).

## Formalization Notes

The notes below record statement and typographical discrepancies encountered while formalizing the
compiled LaTeX source `pH_GMG_NN.tex` of Silke Glas, Alexander Heinlein, Harald Monsuur, and
Hongliang Mu, *"Model reduction of port-Hamiltonian systems via neural networks"*
(`arXiv:2608.30788`, <https://arxiv.org/abs/2608.30788>). Each item below cites the exact
compiled location in `arXiv:2608.30788`, explains the mathematical discrepancy under the paper's
standing port-Hamiltonian assumptions, points to a compiling Lean 4 counterexample or witness on
genuine port-Hamiltonian carriers, and identifies the amended statement proved in the modules.

---

### 1. Omitted Inverse-Transpose Exponent in the GMG Nonsingularity Assumption

- **Source location**: `pH_GMG_NN.tex` (`arXiv:2608.30788`), Section 2, Equation (4) (lines 272--283)
  and Theorem 1 (lines 365--371).
- **Note**: Equation (4) states the reduced-pencil nonsingularity assumption as
  $$\det\!\left(D\varphi^\top \bigl(J(\varphi(x_r)) - R(\varphi(x_r))\bigr) D\varphi\right) \neq 0, \qquad \forall\, x_r \in \mathbb{R}^r,$$
  without the inverse-transpose exponent $-\top$ on $J(\varphi(x_r)) - R(\varphi(x_r))$. Immediately
  afterward, Equation (5) (lines 286--292) defines the generalized manifold Galerkin basis via
  $$\mathcal{W}(x_r) = \bigl(J(\varphi(x_r)) - R(\varphi(x_r))\bigr)^{-\top} D\varphi \Bigl(D\varphi^\top \bigl(J(\varphi(x_r)) - R(\varphi(x_r))\bigr)^{-\top} D\varphi\Bigr)^{-1},$$
  which requires nonsingularity of $D\varphi^\top (J(\varphi(x_r)) - R(\varphi(x_r)))^{-\top}
  D\varphi$ rather than $D\varphi^\top (J(\varphi(x_r)) - R(\varphi(x_r))) D\varphi$. For dimensions
  $r < N$, nonsingularity of $V^\top (J - R) V$ does not imply nonsingularity of
  $V^\top (J - R)^{-\top} V$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2608_30788.errata_nonsingular_without_inv_transpose_counterexample` in
  `Papers/arxiv_2608_30788/GMGReduction.lean` constructs a concrete linear port-Hamiltonian system
  on $N = 4$, $r = 2$, $m = 1$ with skew-symmetric $J = \mathrm{diag}(\begin{smallmatrix}0 & 1\\ -1 & 0\end{smallmatrix}, \begin{smallmatrix}0 & 2\\ -2 & 0\end{smallmatrix})$, $R = 0$, $\mathcal{H}(x) = \frac{1}{2}\|x\|_2^2$, $\det(J - R) = 4 \neq 0$, and $\mathrm{span}(B) \subseteq \mathrm{span}(V)$ for which
  $\det(V^\top (J - R) V) = 9 \neq 0$, whereas $V^\top (J - R)^{-\top} V = 0$ identically and every
  matrix of the form $W = (J - R)^{-\top} V G$ gives $W^\top (J - R) W = 0$.
- **Amended statements**: `IsGmgNonsingularAt`, `IsGmgNonsingular`, and `IsLinGmgNonsingular` in
  `Papers/arxiv_2608_30788/GMGReduction.lean` impose
  $\det(D\varphi^\top (J(\varphi(x_r)) - R(\varphi(x_r)))^{-\top} D\varphi) \neq 0$, under which
  `gmgBasis_transpose_mul_jac`, `gmg_reduced_sub_eq_inv_pencil`, `gmg_reduced_sub_det_ne_zero`,
  `linGmg_structure_preservation_bddBelow`, and `linGmg_isBoundedBelowStateDepPH` hold.

---

### 2. Sign of the Port-Input Term in Equation (7) and Output Argument in Equation (8)

- **Source location**: `pH_GMG_NN.tex` (`arXiv:2608.30788`), Section 2, Equation (7) (lines 301--317),
  Equation (8) (line 327), and Theorem 1 (lines 365--371).
- **Note**: With the full-order residual $\mathbf{r}(t) = D\varphi(x_r)\dot{x}_r(t) -
  (J(\tilde{x}(t)) - R(\tilde{x}(t)))\nabla\mathcal{H}(\tilde{x}(t)) - B u(t)$ (lines 255--261)
  and left-inverse property $\mathcal{W}(x_r)^\top D\varphi(x_r) = I_r$, enforcing the
  Petrov--Galerkin orthogonality condition $\mathcal{W}(x_r(t))^\top \mathbf{r}(t) = 0$ in Equation
  (6) (line 297) yields $+\mathcal{W}(x_r(t))^\top B u(t)$ on the right-hand side (consistent with
  the $+\mathbf{B}\mathbf{u}(t)$ port convention of Equation (1) in Section 1 and the reduced
  port-Hamiltonian claim of Theorem 1, lines 365--370). Equation (7) instead prints a minus sign:
  $$\dot{x}_r(t) = \bigl(\check{J}(x_r(t)) - \check{R}(x_r(t))\bigr) D\varphi^\top \nabla\mathcal{H}(\tilde{x}(t)) - \mathcal{W}(x_r(t))^\top B u(t).$$
  With $-\mathcal{W}(x_r(t))^\top B u(t)$ and collocated output $\check{y}(t) = B^\top
  \nabla\mathcal{H}(\tilde{x}(t))$, neither Petrov--Galerkin residual vanishing nor the
  port-Hamiltonian supply-rate balance $\frac{\mathrm{d}}{\mathrm{d}t}\check{\mathcal{H}}(x_r(t)) \le
  \check{y}(t)^\top u(t)$ holds for nonzero inputs. In addition, Equation (8) (line 327) prints
  $\check{y}(t) := B^\top \nabla_{\varphi(x_r)}\mathcal{H}(\varphi(\tilde{x}(t)))$ where
  $\tilde{x}(t) = \varphi(x_r(t)) \in \mathbb{R}^N$ already lies in the full-order state space,
  applying $\varphi : \mathbb{R}^r \to \mathbb{R}^N$ a second time instead of evaluating
  $B^\top \nabla\mathcal{H}(\tilde{x}(t)) = B^\top \nabla\mathcal{H}(\varphi(x_r(t)))$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2608_30788.errata_rom_minus_input_breaks_residual_and_passivity` in
  `Papers/arxiv_2608_30788/GMGReduction.lean` exhibits a port-Hamiltonian system on $N = 2$,
  $r = 2$, $m = 1$ satisfying all full-order hypotheses, $\mathrm{span}(B) \subseteq
  \mathrm{span}(V)$, and both literal and inverse-transpose GMG nonsingularity ($\det = 1$), for
  which the minus-sign vector field violates $\mathcal{W}(x_r)^\top \mathbf{r} = 0$ and satisfies
  $\check{y}^\top u - \nabla\check{\mathcal{H}}^\top \check{R} \nabla\check{\mathcal{H}} <
  \nabla\check{\mathcal{H}}^\top \dot{x}_{r,-}$.
- **Amended statements**: `gmgReducedOutput`, `gmg_residual_vanish_iff`,
  `linGmg_structure_preservation_bddBelow`, and `linGmg_hasDerivAt_hamiltonian` in
  `Papers/arxiv_2608_30788/GMGReduction.lean`, together with `linGmg_isBoundedBelowStateDepPH` and
  `gmgRomVectorField` in `Papers/arxiv_2608_30788/NeuralROM.lean`, use
  $+\mathcal{W}(x_r)^\top B u(t) = +(V^\dagger B) u(t)$ and
  $\check{y}(t) = B^\top \nabla\mathcal{H}(\varphi(x_r(t)))$.

---

### 3. Attained Global Minimum vs. Boundedness Below of the Reduced Hamiltonian

- **Source location**: `pH_GMG_NN.tex` (`arXiv:2608.30788`), Section 1, Equation (2) (line 151)
  together with Section 2, Theorem 1 (lines 365--371).
- **Note**: Section 1 defines a port-Hamiltonian system to include an attained global
  minimizing equilibrium $x_e \in \mathbb{R}^N$ satisfying $\nabla\mathcal{H}(x_e) = 0$ and
  $\mathcal{H}(x) \ge \mathcal{H}(x_e)$ for all $x \in \mathbb{R}^N$. Under a linear approximation
  $\tilde{x} = V x_r$, the reduced Hamiltonian $\check{\mathcal{H}}(x_r) = \mathcal{H}(V x_r)$ is
  unconditionally bounded below by $\mathcal{H}(x_e)$, which already suffices for Willems'
  dissipation and passivity inequalities. However, if $\mathcal{H}$ is non-coercive and
  $x_e \notin \mathrm{range}(V)$, the restriction $\check{\mathcal{H}}$ to $\mathrm{range}(V)$ need
  not attain a global minimum or possess any critical point on $\mathbb{R}^r$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2608_30788.errata_noncoercive_no_reduced_minimizer_counterexample` in
  `Papers/arxiv_2608_30788/GMGReduction.lean` constructs a smooth full-order port-Hamiltonian system
  on $N = 4$, $r = 2$, $m = 1$ with Hamiltonian
  $$\mathcal{H}(x) = (e^{x_0} - x_2)^2 + (x_2 - 1)^2 + \tfrac{1}{2} x_1^2 + \tfrac{1}{2} x_3^2$$
  (attaining its global minimum $0$ at $x_e = (0, 0, 1, 0)^\top$ with $\nabla\mathcal{H}(x_e) = 0$),
  skew-symmetric $J$ with $\det(J - R) = 1$, $\mathrm{span}(B) \subseteq \mathrm{span}(V)$, and both
  GMG nonsingularity conditions ($\det = 1$), whose reduced Hamiltonian
  $\check{\mathcal{H}}(z) = e^{2 z_0} + 1 + \frac{1}{2} z_1^2$ satisfies
  $\nabla\check{\mathcal{H}}(z) \neq 0$ for all $z \in \mathbb{R}^2$ and attains no global minimum
  on $\mathbb{R}^2$.
- **Amended statements**:
  - Unconditional bounded-below preservation (`IsBoundedBelowStateDepPH`) and passivity:
    `linGmg_structure_preservation_bddBelow` (`GMGReduction.lean`),
    `linGmg_isBoundedBelowStateDepPH` and `gmgPodNnRom_isBoundedBelowStateDepPH` (`NeuralROM.lean`),
    and `stateDepPH_dissipation_inequality` (`PortHamiltonian.lean`).
  - Full attained-minimum preservation (`IsStateDepPH`) under either $x_e \in \mathrm{range}(V)$
    (automatic whenever $x_e = 0$, as in the MSD system) or coercivity $\mathcal{H}(x) \to +\infty$:
    `linGmg_hasMinimumCondition_of_mem_range` and `linGmg_hasMinimumCondition_of_coercive`
    (`GMGReduction.lean`), and `linGmg_isStateDepPH_of_mem_range`,
    `linGmg_isStateDepPH_of_coercive`, `gmgPodNnRom_isStateDepPH_of_mem_range`, and
    `gmgPodNnRom_isStateDepPH_of_coercive` (`NeuralROM.lean`).

---

### 4. Typographical Index Repetition in the Displayed Nonlinear MSD Damping Formula

- **Source location**: `pH_GMG_NN.tex` (`arXiv:2608.30788`), Section 4, line 838
  (compared with Figure 1 and lines 782, 785, and 827--836).
- **Note**: Line 782 specifies the physical nonlinear inter-mass damping law between adjacent
  masses as $c_1 + c_2(\dot{\xi}_{i+1} - \dot{\xi}_i)^2$, whereas line 838 prints the matrix entry
  formula for $R_{22}(\mathbf{x})$ with a repeated subscript $n + i$:
  $$d_i(\mathbf{x}) = c_1 + c_2(\mathbf{x}_{n+i} - \mathbf{x}_{n+i})^2 / 4,$$
  in which $\mathbf{x}_{n+i} - \mathbf{x}_{n+i} = 0$ identically so $d_i(\mathbf{x})$ collapses to
  the state-independent constant $c_1$. In addition, line 785 states that mass $n$ is connected to
  a wall with a linear damper $c_1$, whereas the $(n, n)$ entry of $R_{22}(\mathbf{x})$ displayed on
  line 834 prints $d_{n-1}(\mathbf{x})$ without $+ c_1$.
- **Compiling Lean verification and repaired parameterizations**:
  `Papers.arxiv_2608_30788.msdLiteralDamping_eq_const` in
  `Papers/arxiv_2608_30788/PortHamiltonian.lean` records the literal identity
  `msdLiteralDamping n c₁ c₂ x i = c₁`, while `msdRelVelDamping` formalizes the physical
  relative-velocity damping $c_1 + c_2(\dot{\xi}_{i+1} - \dot{\xi}_i)^2$ from line 782 and `msdR22`
  carries an explicit `c_wall : ℝ` parameter covering both `c_wall = 0` (displayed lines 827--836)
  and `c_wall = c₁` (wall damper on line 785). Both parameterizations satisfy positive
  semidefiniteness (`msdR_posSemidef`), $\det(J - R(x)) = 1$ (`msd_det_J_sub_R`), and the closed
  block-inverse formula (`msd_inv_J_sub_R`), and `msd_gmg_pod_nn_joint_nonvacuity` in
  `Papers/arxiv_2608_30788/NeuralROM.lean` verifies genuine state-dependent dissipation under
  `msdRelVelDamping`.

## Source & Attribution

- **Title**: *Model reduction of port-Hamiltonian systems via neural networks*
- **Author(s)**: Silke Glas, Alexander Heinlein, Harald Monsuur, Hongliang Mu
- **Copyright**: Copyright © 2026 Silke Glas, Alexander Heinlein, Harald Monsuur, Hongliang Mu (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.30788v1> (`arXiv:2608.30788v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized scope**:
  - **Section 1 (Introduction & Port-Hamiltonian Formulation)**: State-dependent nonlinear
    port-Hamiltonian ODE systems $\dot{x} = (J(x) - R(x))\nabla\mathcal{H}(x) + B u$,
    $y = B^\top \nabla\mathcal{H}(x)$ (`IsStateDepPH`, `IsBoundedBelowStateDepPH`,
    `IsNonsingularStateDepPH`), instantaneous power balance
    $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t)) = y(t)^\top u(t) -
    \nabla\mathcal{H}(x(t))^\top R(x(t)) \nabla\mathcal{H}(x(t))$, and Willems' integral
    dissipation/passivity inequality $\mathcal{H}(x(t_1)) - \mathcal{H}(x(t_0)) \le
    \int_{t_0}^{t_1} y(t)^\top u(t)\,\mathrm{d}t$ along trajectories.
  - **Section 2 (Structure-Preserving GMG Projection & POD Basis Construction)**: General nonlinear
    and linear generalized manifold Galerkin (GMG) oblique projections
    $\mathcal{W}(x_r) = (J - R)^{-\top} D\varphi (D\varphi^\top (J - R)^{-\top} D\varphi)^{-1}$,
    idempotence, the $N \times N$ inverse-pencil identity
    $\check{J}(x_r) - \check{R}(x_r) = (V^\top (J(V x_r) - R(V x_r))^{-1} V)^{-1}$ motivating
    neural approximation, Petrov--Galerkin residual equivalence, port-matrix simplification
    $\mathcal{W}(x_r)^\top B = V^\dagger B$ under $\mathrm{span}(B) \subseteq \mathrm{span}(V)$,
    collocated output preservation, structure preservation under both bounded-below and
    coercive/minimizer-in-range hypotheses, compactness of the Stiefel manifold
    $\mathrm{St}(N, k)$, existence of global minimizers for the port-deflated POD snapshot
    objective $\min_{A^\top A = I_k} \|(I_N - A A^\top)(X - B B^\dagger X)\|_F$, and rank/orthogonality
    properties of the augmented basis $V = [B, V_{\mathrm{POD}}]$.
  - **Section 3 (`GMG-POD-NN-ROM` Neural Surrogate, Standardization & Composite Loss)**:
    Triangular matrix splitting (`strictUpperTri`, `lowerTri`), feedforward `NeuralNetwork.ANN`
    matrix realization `annThetaJR` with ReLU activation `reluAct`, unconditionally
    structure-preserving parameterizations $\Phi_J(\Theta_J) = \Theta_J - \Theta_J^\top$ and
    $\Phi_R(\Theta_R) = \Theta_R \Theta_R^\top$, exact expressivity over all skew-symmetric/PSD
    matrix pairs via outer Cholesky factorization, nonsingularity criteria for $\Phi_J - \Phi_R$,
    regularized Cholesky dataset targets $\mathrm{chol}(\check{R}_k + 10^{-14} I_r)$ with strictly
    positive diagonal and exact Frobenius perturbation $10^{-14}\sqrt{r}$, Hadamard z-score
    standardization recovery (plus a $2 \times 2$ witness proving that direct elementwise
    destandardization of $\Phi_R$ destroys positive semidefiniteness), Frobenius orthogonality of
    skew-symmetric and symmetric matrices, decoupled loss splitting and zero-loss characterizations
    for $L_{J, R}$ and $L(\theta) = \lambda L_{J, R} + (1 - \lambda) L_{\mathrm{rhs}}$, Cauchy--Schwarz
    dominance $L_{\mathrm{rhs}} \le r B_{dH}^2 L_{J, R}$, online ODE vector-field error bounds,
    end-to-end `GMG-POD-NN-ROM` structure preservation and passivity, and joint non-vacuity
    (`msd_gmg_pod_nn_joint_nonvacuity`) on the concrete $n = 2$ ($N = 4$) nonlinear MSD chain.
  - **Section 4 (Nonlinear Mass-Spring-Damper Benchmark Formulation)**: Arbitrary-$n$ nonlinear
    mass-spring-damper chain with cubic springs and relative-velocity dampers (`msdJ`, `msdR`,
    `msdPortB`, `msdHamiltonian`, `msdGradH`), exact Fréchet derivative of $\mathcal{H}$, explicit
    determinant $\det(J - R(x)) = 1$ and closed $2 \times 2$ block inverse $(J - R(x))^{-1}$,
    sinusoidal excitation $u(t) = 10(\sin t + \sin 2t)$, midpoint/noise extended snapshot matrices,
    and discrete relative state/output error functionals (`romStateRelError`, `romOutputRelError`).
- **Empirical numerical experiments outside formal scope**: The numerical trajectory simulations
  using the 4th-order Gauss--Legendre integrator at $2n = 400$, PyTorch Adam training runs over
  $10^3$ epochs, empirical error curves, and CPU runtime measurements in Section 4 (Figures 2--4)
  are empirical computational experiments rather than formal theorems.
- **Statement discrepancies**: Four minor statement and typographical discrepancies in
  `arXiv:2608.30788` are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`pH_GMG_NN.tex`, `arXiv:2608.30788`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Equations (1)--(2)) | `Papers.arxiv_2608_30788.PortHamiltonian` | `HasMinimumCondition`, `IsStateDepPH`, `IsBoundedBelowStateDepPH`, `IsNonsingularStateDepPH`, `stateDepPHVectorField`, `stateDepPHOutput`, `IsStateDepPHTrajectoryOn`, `hasDerivAt_H_along_stateDepPHTrajectory`, `stateDepPH_dissipation_inequality`, `stateDepPH_dissipation_inequality_of_continuous` |
| Section 2 (Theorem 1, Equation (9)) | `Papers.arxiv_2608_30788.GMGReduction` | `gmgResidual`, `IsGmgNonsingularAt`, `gmgBasis`, `gmg_reduced_sub_eq_inv_pencil`, `gmg_residual_vanish_iff`, `IsLinGmgNonsingular`, `linGmgBasis`, `linGmgReducedJ`, `linGmgReducedR`, `linGmgHamiltonian`, `linGmgGradH`, `linGmgPortB`, `linGmg_structure_preservation_bddBelow`, `linGmg_hasMinimumCondition_of_mem_range`, `linGmg_hasMinimumCondition_of_coercive`, `podDeflatedSnapshots`, `stiefelSet`, `isCompact_stiefelSet`, `exists_podBasisMinimizer`, `choosePodBasis`, `podAugmentedBasis` |
| Section 3 & Sections 1--4 Synthesis | `Papers.arxiv_2608_30788.NeuralROM` | `linGmg_isBoundedBelowStateDepPH`, `gmgPodRom_isBoundedBelowStateDepPH`, `linGmg_sub_eq_inv_pencil_of_stateDepPH`, `strictUpperTri`, `lowerTri`, `reluAct`, `annThetaJR`, `phiJ`, `phiR`, `exists_thetaJR_reconstruct_skewSymm_posSemidef`, `regCholeskyFactor`, `regCholeskyFactor_diag_pos`, `sampleMatrixMean_add_std_hadamard_zScore`, `tildePhiJ`, `tildePhiR`, `direct_standardization_destroys_posSemidef_witness`, `nnLossJR_eq_decoupled_sum`, `nnTotalLoss_eq_zero_iff`, `nnLossRhs_le_mul_nnLossJR`, `norm_nnRomVectorField_sub_gmgRomVectorField_le`, `gmgPodNnRom_isBoundedBelowStateDepPH`, `gmgPodNnRom_dissipation_inequality`, `msd_gmg_pod_nn_joint_nonvacuity` |
| Section 4 (Nonlinear MSD Benchmark) | `Papers.arxiv_2608_30788.PortHamiltonian` & `Papers.arxiv_2608_30788.NeuralROM` | `msdJ`, `msdR22`, `msdR`, `msdPortB`, `msdRelVelDamping`, `msdLiteralDamping`, `msdHamiltonian`, `msdGradH`, `hasFDerivAt_msdHamiltonian`, `msd_isStateDepPH`, `msd_det_J_sub_R`, `msd_inv_J_sub_R`, `msdBenchmarkInput`, `extendedSnapshots`, `romStateRelError`, `romOutputRelError`, `msd_gmg_pod_nn_joint_nonvacuity` |
| Umbrella Export | `Papers.arxiv_2608_30788` (`Papers/arxiv_2608_30788.lean`) | Re-exports `PortHamiltonian`, `GMGReduction`, and `NeuralROM` |

## Reusable `PaperLib` Infrastructure Used

- `PaperLib.Analysis.Matrix.Cholesky`: Lower-triangular outer Cholesky decomposition
  $A = L L^\top$ (`Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self`) for real positive
  semidefinite matrices, including the singular/rank-deficient case.
- `PaperLib.Analysis.Matrix.OperatorNormFrobenius`: Comparison and unitary-invariance identities
  between the $\ell_2$ operator norm and Frobenius norm (`Matrix.frobenius_norm_smul_one`).
- `PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian`: General finite-dimensional
  port-Hamiltonian algebraic and Fréchet-derivative infrastructure (`Dynamics.congruence_skewSymm`,
  `Dynamics.congruence_posSemidef`, `Dynamics.dotProductCLM`, `Dynamics.hasFDerivAt_comp_mulVec`).
- `PaperLib.NumericalAnalysis.NeuralNetwork.Defs`: Compositional feedforward neural network
  architecture (`NeuralNetwork.ANN`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN.realizeAt`,
  `NeuralNetwork.ANN.continuous_realizeAt`).
