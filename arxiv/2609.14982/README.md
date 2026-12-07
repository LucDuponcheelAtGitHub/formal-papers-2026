# Efficient Matrix-Free Gauss-Newton Traveltime Tomography on Full-Metric Deformed Grids (`arXiv:2609.14982v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Efficient Matrix-Free Gauss-Newton Traveltime Tomography on Full-Metric Deformed Grids*
- **Author(s)**: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu
- **Copyright**: Copyright © 2026 Zuwei Huang, Pingchuan Ma, Peng Yu, Takao Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14982 (`arXiv:2609.14982v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`namespace Papers.arxiv_2609_14982`) covers all analytical, graph-theoretic, matrix-analytic, and algorithmic results in Sections 2–4 and the analytical test constructions, diagnostic formulas, and dependency-regime witnesses in Sections 5.1–5.2 of `METRIC_SISC_final_submission.tex` (`arXiv:2609.14982v1`). Empirical benchmark timings and synthetic 3-D visualization plots in Sections 5.3–5.4 are omitted.

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph`, `Digraph.SCC`, `Digraph.condensation`, `Matrix.IsIrreducible`, `Matrix.perronRoot`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsMatrixSplitting`, `Matrix.IsTransposeLU`, `Matrix.PosDef`, `EuclideanSpace ℝ (Fin 3)`).

## Module Overview

- **[`Papers/arxiv_2609_14982.lean`](Papers/arxiv_2609_14982/)**: Umbrella module re-exporting all five components.
- **[`FullMetricEikonal.lean`](Papers/arxiv_2609_14982/FullMetricEikonal.lean)** (Sections 2.1–2.4 & 5.1):
  - Point-source factorization $T_\alpha(\mathbf{x}) = T_{0,\alpha}(\mathbf{x})\tau_\alpha(\mathbf{x})$ with $T_{0,\alpha}(\mathbf{x}) = s_\alpha \|\mathbf{x}-\mathbf{x}_\alpha\|_2$ and homogeneous radial Eikonal verification.
  - Boundary-conforming coordinate map $\mathbf{x}(\boldsymbol{\xi})$, Jacobian $J$, symmetric positive definite full metric $G = J^{-1}J^{-T}$, covariant/reciprocal bases $\mathbf{g}_i, \mathbf{g}^i$, and chain-rule equivalence $(\nabla_{\boldsymbol{\xi}}\tilde{T})^T G \nabla_{\boldsymbol{\xi}}\tilde{T} = \|\nabla_{\mathbf{x}}T\|_2^2$.
  - Fixed-geometry Gateaux/Fréchet first variation of the full-metric Eikonal residual, metric-weighted characteristic vector $\mathbf{a} = G\nabla_{\boldsymbol{\xi}}T$, frozen tangent transport $\mathbf{a}\cdot\nabla_{\boldsymbol{\xi}}\delta T = s\,\delta s$, and slowness-velocity perturbation identities.
  - Strict monotonicity of traveltime along characteristics ($d(T\circ\boldsymbol{\xi})/d\tau = s^2 > 0$, ruling out closed physical characteristic loops), orthogonal componentwise sign consistency $T_i a^i = g^{ii}T_i^2 \ge 0$, and the full-metric coordinate-reversal characterization $T_\xi a^\xi < 0 \iff T_\xi(G_{\xi\eta}T_\eta + G_{\xi\zeta}T_\zeta) < -G_{\xi\xi}T_\xi^2$.
  - Terrain-conforming sinusoidal coordinate map, exact Jacobian determinant $\det J = 1 - h(\xi,\eta)/H > 0$, cross-metric coupling $\mu_G$, and exact manufactured tangent solution $\delta T_{\mathrm{ex}}(\mathbf{x}) = \frac{r}{2}[\delta s(\mathbf{x}_s) + \delta s(\mathbf{x})]$.
- **[`DependencyGraph.lean`](Papers/arxiv_2609_14982/DependencyGraph.lean)** (Sections 3.1–3.6 & 5.2):
  - Face-based upwind normalization $w_{ij} = c_{ij}/d_i$, transport system $A = I - W$, and 3-D hexahedral stencil coupling (`≤ 6` dependencies per interior node).
  - Scale-consistent RHS calibration $c_i^{(s)} = (AT)_i / s_i$ and exact uniform relative velocity scaling $A\,\delta\mathbf{T} = -A\mathbf{T} \iff \delta\mathbf{T} = -\mathbf{T}$.
  - Dependency digraph $\mathcal{G}(A)$ and **Proposition 3.1** (`prop_dag_triangular`): $\mathcal{G}(A)$ is a DAG if and only if $\Pi A \Pi^T$ is triangular for some permutation $\Pi$.
  - Traveltime ordering vs. algebraic causality (`IsTraveltimeOrdered`, `IsTraveltimeOrderViolating`) and strict hierarchy $\text{traveltime-ordered DAG} \subsetneq \text{general DAG} \subsetneq \text{general digraph}$.
  - Kahn topological elimination and **Proposition 3.2** (`prop_kahn_downstream_closure`): exact characterization of the Kahn residual $R$ as the downstream closure of directed cycles, plus an explicit $(m+2)$-vertex downstream amplification family.
  - Directional sweeping matrix splitting $A = M_\sigma - N_\sigma$, one-pass exact convergence for topological orderings ($N_\sigma = 0, G_\sigma = 0$), and non-vanishing defect $N_\sigma \ne 0$ when $\mathcal{G}(A)$ is cyclic.
  - Regime diagnostic fractions $(f_{\mathrm{vio}}, f_{\mathrm{cyc}}, f_{\mathrm{unr}})$ and concrete witnesses for Regimes A, B, and C.
- **[`LocalBlockMMatrix.lean`](Papers/arxiv_2609_14982/LocalBlockMMatrix.lean)** (Sections 4.2, 4.3 & 4.6):
  - Irreducibility and strict sub-stochasticity of nontrivial SCC blocks $W_{CC}$ receiving external incoming weight.
  - **Theorem 4.2** (`thm_local_invertibility`): Perron–Frobenius proof that $\rho(W_{CC}) < 1$, $A_C = I - W_{CC}$ is a nonsingular M-matrix, and $A_C^{-1} = \sum_{n=0}^\infty W_{CC}^n \ge 0$.
  - Reusable pivoted LU block factorization $P_C A_C = L_C U_C$ (`LocalBlockLU`) and paired primal ($U_C^{-1}L_C^{-1}P_C b$) and transpose ($P_C^T L_C^{-T} U_C^{-T} r$) local solves with exact inner-product adjoint pairing.
  - Setup cost $C_{\mathrm{setup}}$, application cost $C_{\mathrm{apply}}$, and amortization crossover threshold against repeated sweeping.
- **[`BlockTriangularTransport.lean`](Papers/arxiv_2609_14982/BlockTriangularTransport.lean)** (Sections 4.1, 4.3 & 5.1–5.2):
  - Condensation DAG topological ordering $\pi_{\mathrm{SCC}}$, block lower-triangular permutation $\widehat{A} = \Pi A \Pi^T$, singleton diagonal identity $[1]$, **Proposition 4.1** (`prop_block_traversal`), and **Corollary 4.3** (`cor_global_invertibility`).
  - Reusable state-dependent setup $\mathcal{S}_\alpha$ (`SourceTransportSetup`) and forward/reverse SCC/BTF traversals $\mathcal{B}_\alpha, \mathcal{B}_\alpha^T$ proving $\mathcal{B}_\alpha q = A_\alpha^{-1}q$, $\mathcal{B}_\alpha^T r = A_\alpha^{-T}r$, and $\langle \mathcal{B}_\alpha q, r\rangle = \langle q, \mathcal{B}_\alpha^T r\rangle$.
  - Discretization and algebraic diagnostics $E_2, E_\infty, p(h_c, h_f), e_{\mathrm{inv}}$ (proving $e_{\mathrm{inv}} = 0$ identically) and an end-to-end cyclic-SCC transport witness.
- **[`MatrixFreeGaussNewton.lean`](Papers/arxiv_2609_14982/MatrixFreeGaussNewton.lean)** (Sections 4.4, 4.5 & 4.7):
  - Single-source and multi-source matrix-free Jacobian actions $J_\alpha \mathbf{p}, J\mathbf{p}$ and transpose actions $J_\alpha^T \mathbf{y}_\alpha, J^T \mathbf{y}$ with exact discrete adjoint pairing.
  - Tikhonov-regularized Gauss-Newton quadratic objective $\Phi_k(\delta\mathbf{v})$, augmented Krylov operators $\mathcal{K}_k, \mathcal{K}_k^T$, normal-equation minimizer characterization, and strict descent direction property under positive regularization.
  - End-to-end outer/inner workflow (**Algorithm 1**, `runGaussNewtonTomography`) with Armijo backtracking line search, monotone weighted data misfit decrease, and a concrete multi-source deformed-grid inversion witness.
