# Design of Transit Networks: Global Optimization of Continuous Approximation Models via Geometric Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous Approximation Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Formalization Notes

Formalization notes documenting statement discrepancies identified in the compiled LaTeX source (`IEEE-conference-template-062824.tex`, `arXiv:2603.16710v1`) of Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous Approximation Models via Geometric Programming*. All counterexamples and amended statements below are verified in Lean 4 under standard Lean axioms.

### 1. Section 2.4: Omitted Factor of `2` in Homogeneous Vehicle Time

- **Compiled location**: Section 2.4 (`IEEE-conference-template-062824.tex:242–245`).
- **Note**: For a homogeneous policy with bidirectional symmetry $\delta_E = \delta_W = \delta_{EW}$, $\delta_N = \delta_S = \delta_{NS}$, $h_E = h_W = h_{EW}$, and $h_N = h_S = h_{NS}$, summing the vehicle-time density $q_i (1/v + \tau \delta_{\bar{i}})$ over all four operational directions $i \in \{E, W, N, S\}$ and integrating over $[0, |R|]^2$ yields
  $$N_h = 2 |R|^2 \left[ q_{EW} \left(\frac{1}{v} + \tau \delta_{NS}\right) + q_{NS} \left(\frac{1}{v} + \tau \delta_{EW}\right) \right],$$
  consistent with the heterogeneous formula Eq. (8) (`IEEE-conference-template-062824.tex:220–226`, which carries the factor `2` in front of both directional integrals). Equation (11) omits the leading factor `2`, printing $|R|^2 [\dots]$ instead.
- **Formalization**:
  - Printed expression: `Papers.arxiv_2603_16710.TransitNetwork.printedHomVehTime` (`Papers/arxiv_2603_16710/Homogeneous.lean`).
  - Exact relationship & strict inequality: `vehTime_homPolicy_eq_two_mul_printed` and `printedHomVehTime_lt_vehTime`.
  - Concrete counterexample on `paperBenchmarkParams 25` and `⟨1, 1, 1, 1⟩`: `paperBenchmarkParams_printedHomVehTime_ne` (proving `printedHomVehTime = 29 / 3` versus `vehTime = 58 / 3`).

### 2. Appendix B (Eq. (18b) & Table 3): Coordinate Symbol and Table Header Notation

- **Compiled location**: Appendix B, Eq. (18b) (`IEEE-conference-template-062824.tex:457–462`) and Table 3 (`IEEE-conference-template-062824.tex:471–489`).
- **Note**:
  1. In Eq. (18b), the exponential term is printed as $\exp(-(\alpha_{3\gamma} x_\theta - \beta_{\theta\gamma})^2 - (\alpha_{4\gamma} x_\theta - \bar{\beta}_{\theta\gamma})^2)$ with $x_\theta$ appearing in both squared differences rather than $(x_\theta, y_\theta)$ (compare Ouyang et al., 2014, where $\alpha_{4\gamma}$ and $\bar{\beta}_{\theta\gamma}$ scale and shift the vertical coordinate $y_\theta$).
  2. In the second header row of Table 3, the fifth column is printed as $\bar{\beta}_{2}$ rather than $\bar{\beta}_{o2}$.
- **Formalization**: Both the literal printed kernel (`rawGaussianDemandLiteral`) and the two-dimensional $(x_\theta, y_\theta)$ kernel (`rawGaussianDemand2D`) are formalized in `Papers/arxiv_2603_16710/Demand.lean` and shown to normalize identically to total demand $D$ under Eq. (18d) (`total_scaledDemand_eq_D`).

### 3. Appendix B: Extraneous `(2 - \rho_{H \to H})` Denominator Factor

- **Compiled location**: Appendix B, Eq. (19) and Eq. (20) (`IEEE-conference-template-062824.tex:499–532`).
- **Note**: Solving the linear system Eq. (19) with $R_H, R_L, D > 0$ and $\rho_H \neq 0$ uniquely yields
  $$\lambda_{H \to H} = \frac{D \rho_H \rho_{H \to H}}{R_H^2}, \qquad \lambda_{H \to L} = \lambda_{L \to H} = \frac{D \rho_H (1 - \rho_{H \to H})}{R_H R_L}, \qquad \lambda_{L \to L} = \frac{D (1 - 2\rho_H + \rho_H \rho_{H \to H})}{R_L^2}.$$
  Equation (20) instead prints denominators with an extra factor $(2 - \rho_{H \to H})$, omits $\rho_{H \to H}$ in the numerator of $\lambda_{H \to H}$, and alters the numerator of $\lambda_{L \to L}$ from $D(1 - 2\rho_H + \rho_H \rho_{H \to H})$ to $D(2 - \rho_{H \to H} - 3\rho_H + 2\rho_H \rho_{H \to H})$. While these printed formulas satisfy the first eight equations of Eq. (19), they yield the high-density internal ratio $R_H \lambda_{H \to H} / \lambda_{bo,H} = 1 / (2 - \rho_{H \to H})$, violating the ratio constraint $R_H \lambda_{H \to H} / \lambda_{bo,H} = \rho_{H \to H}$ in Eq. (19h) whenever $\rho_H \neq 0$ and $\rho_{H \to H} \notin \{1, 2\}$ (including the study parameter value $\rho_H = \rho_{H \to H} = 0.9$, where the printed formula gives ratio $1 / (2 - 0.9) = 10 / 11$ instead of $0.9$).
- **Formalization**:
  - Printed solution & repaired solution: `printedChessboardSolution` and `repairedChessboardSolution` (`Papers/arxiv_2603_16710/Demand.lean`).
  - Unique characterization of the repaired solution: `satisfiesSystem_iff_eq_repaired`.
  - Printed ratio & satisfaction of the remaining equations: `printedChessboardSolution_satisfies_other_equations`, `printedChessboardSolution_ratio_eq`, and `paperChessboardParams_printed_ratio` (proving the ratio is `10 / 11` at `paperChessboardParams`).
  - Concrete counterexample at the study parameters (`D = 50,000`, `\rho_H = \rho_{H \to H} = 0.9`): `printedChessboardSolution_not_satisfiesSystem` and `paperChessboardParams_printed_not_satisfiesSystem`.

### 4. Appendix C (Eqs. (21)–(23)): Block Coordinate Descent Update Coefficients, Indices, and Sweep Order

- **Compiled location**: Appendix C, Steps 2–4 (`IEEE-conference-template-062824.tex:576–621`): Eq. (21) (lines 580–593), Eq. (22) (lines 597–612), and Eq. (23) (lines 616–618).
- **Note**: Differentiating the cell-discretized total system cost $Z = Z_A / \mu + Z_P$ with respect to $h_{EW}(y_{n'})$ and $\delta_{EW}(y_{n'})$ reveals the following discrepancies in the printed update formulas:
  1. In Eq. (21), the numerator prints $2 \delta_{EW}^{(m-1)}(y_{n'})$ instead of $4 \delta_{EW}^{(m-1)}(y_{n'})$ (omitting the factor of `2` from summing over both $\{E, W\}$ directions), and the denominator prints the `{E, W}`-only boarding-plus-alighting row sum $\Delta \sum_n (\lambda_{bo}^{EW}(x_n, y_{n'}) + \lambda_{al}^{EW}(x_n, y_{n'}))$ rather than the `{E, W}` boarding-plus-transferring row sum $\Delta \sum_n (\lambda_{bo}^{EW}(x_n, y_{n'}) + \lambda_{tr}^{EW}(x_n, y_{n'}))$ appearing in the waiting-time objective Eq. (4c).
  2. In Eq. (22), the numerator prints $\omega_w$ instead of the perceived walking time factor $\beta_w$; moreover, relative to the exact first-order condition (after cancelling a factor of $\Delta$ between numerator and denominator and factoring out $4 v_w$), the bracket in the denominator omits the bidirectional factor `2` on the agency-cost terms ($\pi_l |R| / \mu$, $(1 / \tilde{h}_{EW}^{(m)}(y_{n'}))(\dots)$, and $(\tau \pi_h / \mu)\Delta \sum_n q_{NS}$) and omits the 4-direction factor `4` on the stop-cost term $(\pi_s / \mu)\Delta \sum_n \delta_{NS}$, while keeping factor `1` on the perpendicular passenger dwell-time flux term $\tau \Delta \sum_n \lambda_{fl}^{NS}(x_n, y_{n'})$.
  3. In Steps 2–4, the Appendix C sweep `cdSweep` executes Step 2 unconstrained headways (`cdCandHeadways`), Step 3 line densities (`cdStepDeltaEW` then `cdStepDeltaNS`), and Step 4 capacity clamping (`cdClampHeadways`, Eq. (23)). This preserves strict positivity (`cdSweep_isPos`) and capacity feasibility (`cdSweep_satisfiesCapacity`), and decreases total cost whenever Step 4 clamping is inactive (`discreteHetTotalCost_cdSweep_le`); when capacity is binding at Step 3, clamping back into the feasible set can increase total cost relative to a binding capacity-feasible iterate (`cdSweep_cost_increase_of_binding_capacity`).
- **Formalization**:
  - Exact block minimizers, capacity projection/clamping, full sweep, & printed formulas: `cdCandHeadwayEW`, `cdFeasibleHeadwayEW`, `cdCandDensityEW`, `cdCandHeadways`, `cdProjectHeadways`, `cdClampHeadways`, `cdSweep`, `printedCdHeadwayEW`, and `printedCdDensityEW` (`Papers/arxiv_2603_16710/CoordinateDescent.lean`).
  - Unconstrained, capacity-constrained, and sweep properties: `cdCandHeadwayEW_isMinOn`, `cdFeasibleHeadwayEW_isMinOn`, `cdCandDensityEW_isMinOn`, `cdProjectHeadways_satisfiesCapacity`, `cdSweep_isPos`, `cdSweep_satisfiesCapacity`, `discreteHetTotalCost_cdUnconstrainedSweep_le`, and `discreteHetTotalCost_cdSweep_le`.
  - Concrete counterexamples on `paperBenchmarkParams 25` / `asymmetricBenchmarkDemand` and binding-capacity sweep witness: `paperBenchmark_printedCdHeadwayEW_suboptimal`, `paperBenchmark_printedCdDensityEW_suboptimal`, and `cdSweep_cost_increase_of_binding_capacity`.

## Source & Attribution

- **Title**: *Design of Transit Networks: Global Optimization of Continuous Approximation Models via Geometric Programming*
- **Author(s)**: Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao
- **Copyright**: Copyright © 2026 Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16710 (`arXiv:2603.16710v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This development formalizes the mathematical modeling, continuous-approximation (CA) network specializations, standard-form geometric programming (GP) convexification, global optimality guarantees, heterogeneous demand generation formulas, and alternating block coordinate descent updates of `arXiv:2603.16710v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unified CA transit network model (Section 2.1–2.3, Appendix A)**: four operational directions $I = \{E, W, N, S\}$ with perpendicular pairing, physical and economic parameters (`TransitParams`) and the paper's benchmark parameter settings (`paperBenchmarkParams`), exogenous passenger demand fields (`DemandField`), decision policies (`TransitPolicy`) with bidirectional symmetry and vehicle flow $q_i(x, y) = \delta_i(x, y) / h_i(x, y)$, capacity and positivity constraints, and two-dimensional spatial integrals for agency cost $Z_A = \pi_l N_l + \pi_s N_s + \pi_k N_k + \pi_h N_h$, passenger cost $Z_P = T_a + T_w + T_r + T_t$, and total system cost $Z = Z_A / \mu + Z_P$.
- **Homogeneous and heterogeneous specializations (Section 2.4)**: exact reduction of the two-dimensional integrals and directional capacity constraints for spatially constant homogeneous policies (`HomPolicy`) and line-direction-invariant heterogeneous policies (`HetPolicy`), plus uniform $N \times N$ cell discretization (`DiscreteHetGrid`, `DiscreteHetPolicy`, `discreteHetTotalCost`).
- **Geometric programming formulation and global optimality (Section 3, Section 4.1)**: exact representation of both the $4$-variable homogeneous optimization problem (`homnetGP`) and the $4N$-variable cell-discretized heterogeneous optimization problem (`hetnetGP`) as standard-form geometric programs (`Optimization.GeometricProgram`), convexity of their log-transformed feasible sets under coordinatewise exponential substitution, proofs that every local minimum on the primal feasible set is globally optimal (`homnet_isOptimal_of_isLocalOptimal`, `homPolicy_isOptimal_of_isLocalOptimal`, `hetnet_isOptimal_of_isLocalOptimal`, `hetPolicy_isOptimal_of_isLocalOptimal`), and concrete benchmark joint-satisfiability witnesses (`homnet_benchmark_joint_satisfiability`, `hetnet_benchmark_joint_satisfiability`).
- **Heterogeneous demand generation and coordinate descent benchmark (Appendices B–C)**: normalization of monocentric and commute Gaussian demand distributions (`total_scaledDemand_eq_D`), algebraic solution and uniqueness for the chessboard demand equation system (`satisfiesSystem_iff_eq_repaired`), and single-coordinate unconstrained and capacity-constrained block optimality plus Appendix C sweep properties (`cdCandHeadwayEW_isMinOn`, `cdFeasibleHeadwayEW_isMinOn`, `cdCandDensityEW_isMinOn`, `cdSweep_satisfiesCapacity`, `discreteHetTotalCost_cdSweep_le`).

Empirical solver experiments and numerical plots comparing MOSEK, coordinate descent, and `fmincon` across the 72 test instances in Section 4.2 are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2603_16710/Defs.lean`: Core grid-based CA transit network definitions, spatial integration API, Section 2.2 cost functionals, Section 2.3 constraints, and Appendix A benchmark parameters.
- `Papers/arxiv_2603_16710/Demand.lean`: Appendix B Gaussian (monocentric/commute) and chessboard demand distribution formulas, uniqueness proofs, and chessboard solution formalization note witness.
- `Papers/arxiv_2603_16710/Homogeneous.lean`: Section 2.4 homogeneous network specialization, closed-form cost metrics, capacity equivalence, and Section 2.4 vehicle-time formalization note witness.
- `Papers/arxiv_2603_16710/HomogeneousGP.lean`: Section 3 homogeneous standard-form geometric program, log-space convexity, global optimality from local optimality, and uniform-demand benchmark witness.
- `Papers/arxiv_2603_16710/Heterogeneous.lean`: Section 2.4 continuous heterogeneous network specialization and Section 4.1 uniform $N \times N$ cell discretization.
- `Papers/arxiv_2603_16710/HeterogeneousGP.lean`: Section 3 cell-discretized heterogeneous standard-form geometric program, log-space convexity, global optimality from local optimality, and asymmetric $N = 2$ benchmark witness.
- `Papers/arxiv_2603_16710/CoordinateDescent.lean`: Appendix C alternating block coordinate descent updates, unconstrained and capacity-constrained block optimality theorems, sweep capacity preservation, and counterexamples for printed update formulas.
