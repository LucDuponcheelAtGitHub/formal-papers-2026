# Generalized Transferable Neural Networks for Steady-State Partial Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tao Cheng, Lili Ju, Zhonghua Qiao, and Xiaoping Zhang, *Generalized Transferable Neural Networks for Steady-State Partial Differential Equations* (`arXiv:2604.03020v1`).

## Formalization Notes

The following three statement discrepancies in `GTransNet.tex` (`arXiv:2604.03020v1`) are accompanied by formal counterexamples and adjusted formulations in the Lean 4 formalization:

1. **Penalty weight exponent mismatch between Eq. (4) and Eq. (6) (Section 2.1, lines 264–286)**
   - **Note**: Eq. (4) defines the residual objective with linear weights $\lambda_1, \lambda_2 > 0$:
     $$\mathcal{F}_{\mathrm{Loss}} = \lambda_1 \sum_{i=1}^{K_{\mathrm{int}}} \|\mathcal{L}(u)(\mathbf{x}_i) - f(\mathbf{x}_i)\|^2 + \lambda_2 \sum_{j=1}^{K_{\mathrm{bdy}}} \|\mathcal{B}(u)(\mathbf{y}_j) - g(\mathbf{y}_j)\|^2,$$
     whereas Eq. (6) forms the linear system $[\lambda_1 \mathbf{F}_{\mathrm{pde}};\, \lambda_2 \mathbf{F}_{\mathrm{bdy}}]\boldsymbol{\alpha} = [\lambda_1 \mathbf{f};\, \lambda_2 \mathbf{g}]$, whose squared Euclidean residual scales the interior and boundary sums by $\lambda_1^2$ and $\lambda_2^2$. When $\lambda_1 \ne \lambda_2$, the two objectives have different minimizers.
   - **Formal counterexample & repair**: `Papers.arxiv_2604_03020.residualLoss_vs_unrooted_ls_counterexample` (`Papers/arxiv_2604_03020/ExperimentsAndErrata.lean`) constructs a two-point collocation problem with $\lambda_1 = 4, \lambda_2 = 1$ where the unique minimizer of `residualLoss` ($\alpha = 4/5$) differs from the minimizer of the un-rooted system ($\alpha = 16/17$). Scaling the block rows by $\sqrt{\lambda_1}$ and $\sqrt{\lambda_2}$ (`residualLoss_eq_norm_weightedLs_sub_sq` and `residualLoss_minimizer_iff_isLeastSquaresSol` in `Papers/arxiv_2604_03020/ShallowSolver.lean`) restores exact equivalence for all $\lambda_1, \lambda_2 \ge 0$.

2. **Omitted nonnegativity condition $\tau \ge 0$ in Theorem 1 (Section 2.2, lines 366–371)**
   - **Note**: Theorem 1 states that $\mathbb{E}[D_M(\mathbf{y})] = \tau$ for every $\mathbf{y} \in B_1(\mathbf{0})$ satisfying $\|\mathbf{y}\|_2 \le 1 - \tau$, without assuming $\tau \ge 0$ (or $M \ge 1$). For $\tau < 0$ (such as $\tau = -1$), $\mathbf{y} = \mathbf{0}$ satisfies $\|\mathbf{0}\|_2 = 0 \le 1 - \tau$, while $D_M(\mathbf{0}) = 0 \ne \tau$ identically because hyperplane distances are nonnegative.
   - **Formal counterexample & repair**: `Papers.arxiv_2604_03020.neuronDensity_neg_threshold_counterexample` (`Papers/arxiv_2604_03020/ExperimentsAndErrata.lean`) proves $D_M(\mathbf{0}) = 0 \ne -1$ for every $M \ge 1$ and every parameter realization. Adding `0 ≤ τ` and `1 ≤ M` (`integral_neuronDensity_eq` in `Papers/arxiv_2604_03020/ShallowSolver.lean`) establishes $\mathbb{E}[D_M(\mathbf{y})] = \tau$ rigorously.

3. **Enclosing ball geometry and divergence-free velocity specification in Section 4 (lines 669, 705, 710–711)**
   - **Discrepancy (a)**: Section 4 (line 669) states that $\Omega_1, \dots, \Omega_7$ are contained in balls $B_{0.8}(\mathbf{x}_c)$ centered at $(0.5, 0.5)$, $(5.5, 6.5)$, $(0, 0)$, $(0, 0)$, $(0.5, 0.5)$, $(0, 0, 0)$, and $(0.5, 0.5, 0.5)$. For $\Omega_2 = (4, 5) \times (7, 8)$, the midpoint $(4.5, 7.5) \in \Omega_2$ lies at distance $\sqrt{2} > 0.8$ from $(5.5, 6.5)$; for the kite domain $\Omega_3$, the interior point $\Phi(-0.45, 0.89) \in \Omega_3$ has norm $\sqrt{0.6454680676} > 0.8$; and for $\Omega_7 = (0, 1)^3$, $(0.99, 0.99, 0.99) \in \Omega_7$ lies at distance $\sqrt{0.7203} > 0.8$ from $(0.5, 0.5, 0.5)$.
   - **Formal counterexamples & repairs (a)**: `not_shiftedSquareDomain_subset_ball_paper`, `not_kiteDomain_subset_ball_paper`, and `not_box3Domain_subset_ball_paper` (`Papers/arxiv_2604_03020/Domains.lean`) formalize these counterexamples, while `shiftedSquareDomain_subset_ball` (center $(4.5, 7.5)$, $R = 0.8$), `kiteDomain_subset_ball` (center $(0, 0)$, $R = 1$), and `box3Domain_subset_ball` (center $(0.5, 0.5, 0.5)$, $R = 0.9$) prove valid enclosing-ball inclusions.
   - **Discrepancy (b)**: In benchmark `(S3)` (Section 4.1, lines 705, 710–711), the prescribed velocity $(u, v) = (e^x \sin(\pi y), e^x \cos(\pi y))$ has divergence $\nabla \cdot \mathbf{u} = (1 - \pi) e^x \sin(\pi y) \ne 0$ on $\Omega_1$.
   - **Formal counterexample & repair (b)**: `not_divEuclid_velNS_zero` (`Papers/arxiv_2604_03020/ExperimentsAndErrata.lean`) proves $\nabla \cdot \mathbf{u}(0.5, 0.5) \ne 0$, and `divEuclid_velNS_repaired` proves that scaling $u$ by $\pi$ (`uNSRepaired (x, y) = π * exp x * sin (π * y)`) yields $\nabla \cdot (u_{\mathrm{rep}}, v) = 0$ identically.

## Source & Attribution

- **Title**: *Generalized Transferable Neural Networks for Steady-State Partial Differential Equations*
- **Author(s)**: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping Zhang
- **Copyright**: Copyright © 2026 Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03020v1 (`arXiv:2604.03020v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

All formalized definitions, theorems, lemmas, remarks, benchmark PDE identities, and formalization notes repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s inside `namespace Papers.arxiv_2604_03020`:

- **Section 2 (Shallow Transferable Neural Networks)**:
  - Steady-state boundary-value problem predicate `IsSteadyPDESol`, collocation residual loss `residualLoss`, adaptive interior/boundary penalty weights (Eq. (8)), and empirical relative $L^2$ error `relativeL2Error`.
  - Equivalence of linear PDE residual minimization over output weights with the row-weighted least-squares problem `Matrix.IsLeastSquaresSol`, normal equations, and Moore–Penrose pseudoinverse optimality (Eqs. (5)–(7)).
  - Reparameterization `TransNet.toShallowNet`, embedding into `NeuralNetwork.ANN`, and $C^\infty$ smoothness for `Real.tanh` activations.
  - Gaussian-to-sphere normalization (Eq. (10), `hasLaw_sphereDirection_stdGaussian`), central symmetry of `TauCeti.Probability.uniformSphereMeasure E` and `TauCeti.Probability.uniformMeasure (-1) 1`, Theorem 1 (`integral_neuronDensity_eq`), ball $B_R(\mathbf{x}_c)$ rescaling (`integral_centeredNeuronDensity_eq`), and symmetric offset sampling (Eq. (12), `integral_neuronDensity_eq_of_uniform_symm`).
- **Section 3 (Generalized Transferable Neural Networks)**:
  - Multi-hidden-layer architecture `GTransNet` (Eq. (15)), recursive pre-activations `layerPreAct`, `Real.tanh` activations `layerAct`, embedding into `NeuralNetwork.ANN`, and $C^\infty$ smoothness (`GTransNet.contDiff_eval`).
  - Lemma 1: central symmetry and zero mean of the first hidden layer (`firstLayerAct_centrallySymmetric`, `firstLayerAct_integral_eq_zero`), plus the unconditional variance bound `firstLayerAct_variance_le_one`.
  - Theorem 2: inductive propagation of central symmetry and zero mean across all subsequent hidden layers (`layerPreAct_integral_eq_zero`, `layerAct_integral_eq_zero`).
  - Theorem 3: controlled variance propagation $\mathrm{Var}[\psi_i^{(l)}] \le \delta^{l-1}\sigma_0^2$ for $0 < \delta \le 1$ (`layerAct_variance_le`), together with a canonical product-measure instantiation (`canonicalGTransNet_satisfies_hypotheses`) verifying joint satisfiability of all hypotheses.
- **Section 4 (Computational Domains, Benchmark PDEs & Formalization Notes Repairs)**:
  - Definitions, boundary parameterizations, and enclosing-ball coverage proofs for $\Omega_1, \dots, \Omega_7$.
  - Exact PDE verification and Picard linearization fixed-point consistency for smooth benchmarks `(S1)`–`(S3)` and high-frequency/multiscale benchmarks (2D/3D Poisson Cases 1–3, Helmholtz, multiscale elliptic, and 3D steady-state Allen–Cahn).
  - Empirical GPU timings, Monte Carlo histogram visualizations, and floating-point convergence plots in Section 4 figures (`fig01`–`fig16`) are experimental numerical artifacts outside the scope of formal theorem proving.
  - Three compiled-source statement discrepancies are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2604_03020.lean` — Root export module importing all submodules below.
- `Papers/arxiv_2604_03020/Defs.lean` — Core PDE residual, adaptive weight, least-squares matrix, `ShallowNet`, `TransNet`, hyperplane density, and `GTransNet` definitions and $C^\infty$ smoothness proofs.
- `Papers/arxiv_2604_03020/Domains.lean` — Seven 2D/3D experimental domains ($\Omega_1, \dots, \Omega_7$), boundary characterizations, and ball-coverage theorems.
- `Papers/arxiv_2604_03020/ShallowSolver.lean` — Least-squares equivalence, adaptive penalty weight bounds, Gaussian-to-sphere normalization, Theorem 1, ball rescaling, and symmetric offset sampling.
- `Papers/arxiv_2604_03020/GTransNetAnalysis.lean` — Lemma 1, Theorem 2, Theorem 3, and canonical `Measure.pi` joint instantiation.
- `Papers/arxiv_2604_03020/ExperimentsAndErrata.lean` — Coordinate differential operators, Section 4 analytical PDE solutions, Picard fixed-point equivalences, and formalization notes counterexamples/repairs.
