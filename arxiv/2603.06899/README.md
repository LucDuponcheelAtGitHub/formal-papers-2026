# Formalization of *A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation for Large-Scale PDE-Constrained Inverse Problems* (`arXiv:2603.06899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Gradient-Only Gauss–Newton (GOGN) method, its global convergence theory under Wolfe line searches, Tikhonov–Helmholtz smoothing regularizers, $N \times N$ Sherman–Morrison–Woodbury subspace updates, and Gaussian receiver-weighted full-waveform inversion (FWI) data misfits.

## Source & Attribution

- **Title**: *A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation for Large-Scale PDE-Constrained Inverse Problems*
- **Author(s)**: Cash Cherry, Samy Wu Fung, Luis Tenorio, Ebru Bozdağ
- **Copyright**: Copyright © 2026 Cash Cherry, Samy Wu Fung, Luis Tenorio, Ebru Bozdağ (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06899 (`arXiv:2603.06899v1`); arXiv `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Analytical coverage**: Covers all mathematical formulations, calculus and matrix identities, quadratic subproblem characterizations, global convergence theory, discrete Helmholtz–Laplacian smoothing versus singular Neumann Laplacians (`Matrix.neumannLaplacian1D`), Sherman–Morrison–Woodbury $N \times N$ capacitance updates, arbitrary-$N$ rank-one and single-source reductions to scaled gradient descent, and Gaussian receiver-weighted FWI data misfits across Sections 1–5 and Appendix A.1 of `arXiv:2603.06899v1`. All declarations live in `namespace Papers.arxiv_2603_06899` over canonical finite-dimensional real Euclidean spaces `EuclideanSpace ℝ (Fin p)`, `EuclideanSpace ℝ (Fin n)`, and `EuclideanSpace ℝ (Fin N)`.
- **Computational benchmarks**: The empirical 2D scalar acoustic wave-equation simulations (Eq. (21)) executed numerically with the external Python package Deepwave and the resulting empirical convergence and velocity-perturbation reconstruction plots in Section 5 (Figures 1–5) and Appendix A.2 (Figures 6–13) are computational benchmarks rather than analytical theorems and are outside formalization scope. All mathematical components of the experimental design in Sections 3.5, 5.1–5.3, and Appendix A.1 are formalized, and `Witnesses.lean` includes explicit 2D multi-source nonlinear least-squares and non-quadratic empirical convergence witnesses (`lsGogn_nonlinear_twoSource_convergence_witness`, `empirical_gogn_non_ls_convergence_witness`) instantiating every hypothesis of Theorem 3.1 simultaneously.

## Module Structure & Section Mapping

| Paper section (`arXiv:2603.06899v1`) | Mathematical content | Lean module |
| :--- | :--- | :--- |
| §1 Introduction (Eq. (1)) | Empirical-risk PDE-constrained objective $F(m) = \sum_{i=1}^N \phi_i(m) + R(m)$ and gradient additivity | `Papers/arxiv_2603_06899/Defs.lean` |
| §2 & §2.1 Mathematical Background (Eqs. (2)–(7)) | Nonlinear least-squares residuals and misfits, forward sensitivity Jacobians $J_i(m)$, exact Fréchet gradients, gradient descent, Loewner spectral intervals, and standard Gauss–Newton Hessians and quadratic subproblems | `Papers/arxiv_2603_06899/Defs.lean` |
| §3.1–§3.3 Gradient-Only Gauss–Newton (Eqs. (8)–(12)) | Per-source root-misfit reformulation $\Phi(m) = \frac{1}{2}\|\rho(m)\|^2$, gradient-assembled Jacobian $J^{\mathrm{GO}}(m)$, gradient-recovery identity $J^{\mathrm{GO}}(m)^\top \rho(m) = \nabla \Phi(m)$, and regularized GOGN quadratic subproblem and step | `Papers/arxiv_2603_06899/Defs.lean` |
| §3.4 Convergence Analysis (Eq. (13), Theorem 3.1) | Uniform Gram and Hessian spectral bounds, matrix inverse Loewner bounds, strict descent, uniform search-angle cosine lower bound $\cos \theta_k \ge \mu / (M + M_J) > 0$, Zoutendijk summability, Wolfe step existence, and global convergence $\lim_{k \to \infty} \|\nabla F(m_k)\| = 0$ | `Papers/arxiv_2603_06899/Convergence.lean` |
| §3.4 Zero-Misfit Counterexamples & Non-Vacuity Witnesses | Convention-free zero-misfit discontinuity and Gram non-attainment counterexamples, plus 2D multi-source nonlinear least-squares and non-quadratic empirical strong-Wolfe convergence witnesses | `Papers/arxiv_2603_06899/Witnesses.lean` |
| §3.5 & §5.1 Tikhonov–Helmholtz Regularization | Quadratic regularizer $R(m) = \frac{1}{2}\|D(m - m_0)\|^2$, sublevel compactness, invertible Helmholtz smoothing $\lambda(\nu I - \Delta)$ with positive-definite Gram $D^\top D$, versus singular discrete Neumann Laplacian $\Delta$ (`-Matrix.neumannLaplacian1D`) annihilating constant models | `Papers/arxiv_2603_06899/SubspaceUpdate.lean` |
| §4 & §6 Related Work and Conclusion | Narrative literature comparison and concluding discussion (no formal statements) | — |
| §5.2–§5.3 Woodbury Subspace Formula, Rank-One Reduction & Numerical Plots | $N \times N$ capacitance matrix $I + J^{\mathrm{GO}}(D^\top D)^{-1}(J^{\mathrm{GO}})^\top$, Sherman–Morrison–Woodbury step equivalence, inline sign analysis, arbitrary-$N$ rank-one and single-source reductions to scaled gradient descent; empirical Deepwave plots out of scope | `Papers/arxiv_2603_06899/SubspaceUpdate.lean` |
| Appendix A.1 Receiver-Weighted FWI Misfit | Positive Gaussian spatial kernel $k(r)$, receiver-density normalization, source–receiver weights $w_{ij} > 0$, and algebraic reduction of weighted seismogram misfit to `dataMisfit` | `Papers/arxiv_2603_06899/SubspaceUpdate.lean` |
| Appendix A.2 Additional Experiments | Empirical Deepwave figures across noise levels $\sigma \in \{0.01, 1.0\}$ (computational plots, out of scope) | — |

The top-level umbrella module `Papers/arxiv_2603_06899.lean` (`Papers.arxiv_2603_06899`) publicly re-exports `Defs`, `Convergence`, `Witnesses`, and `SubspaceUpdate`.

## Highlights of Main Formalized Results

- **GOGN reformulation and exact gradient assembly (`Defs.lean`)**:
  - `dataMisfit_eq_half_norm_sq_misfitSqrtVec` & `half_norm_sq_misfitSqrtVec`: $\Phi(m) = \sum_{i=1}^N \phi_i(m) = \frac{1}{2}\|\rho(m)\|^2$.
  - `gradient_misfitSqrt_eq_gognRow` & `forwardJacobian_misfitSqrtVec_eq_gognJacobian`: at positive-misfit points $\phi_i(m) > 0$, $\nabla \rho_i(m) = \nabla \phi_i(m)/\sqrt{2\phi_i(m)}$ and the Fréchet Jacobian of $\rho$ equals the gradient-assembled matrix `gognJacobian φ m`.
  - `gognJacobian_transpose_mulVec_misfitSqrtVec` & `lsGognJacobian_transpose_mulVec_misfitSqrtVec`: $J^{\mathrm{GO}}(m)^\top \rho(m) = \sum_{i=1}^N \nabla \phi_i(m)$ unconditionally (requiring only $\phi_i(m) = 0 \implies \nabla \phi_i(m) = 0$ in the general empirical setting, which holds automatically for $C^1$ least squares).
  - `existsUnique_isMinOn_gnQuadSubproblem` & `existsUnique_isMinOn_gognQuadSubproblem`: unique global minimization of the GN and GOGN local quadratic models by `gnStep` and `gognStep` whenever $\mu I \preceq \nabla^2 R(m) \preceq M I$ with $0 < \mu \le M$.
- **Global stationary-point convergence (`Convergence.lean` & `Witnesses.lean`)**:
  - `exists_lsGognGram_inSpectralInterval_of_contDiffOn`, `exists_lsGognGram_inSpectralInterval_of_contDiff`, & `exists_gognGram_inSpectralInterval_of_lipschitzGrad`: finite uniform upper bound $0 \preceq J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) \preceq M_J I$ across the entire compact sublevel set $\mathcal{C}$, including across zero-misfit points $\phi_i(m) = 0$.
  - `inSpectralInterval_inv`, `gognHessian_inv_inSpectralInterval`, `inner_grad_gognStep_le`, `gogn_searchCosine_ge`, & `gogn_summable_searchCosine_sq_mul_grad_norm_sq`: spectral sandwich $(M + M_J)^{-1} I \preceq (H_m^{\mathrm{GO}})^{-1} \preceq \mu^{-1} I$, strict descent $\langle \nabla F(m), p^{\mathrm{GO}}(m) \rangle \le -(M + M_J)^{-1}\|\nabla F(m)\|^2 < 0$, uniform search-angle bound $\cos \theta_k \ge \mu / (M + M_J) > 0$, and Zoutendijk summability $\sum_{k=0}^\infty \cos^2 \theta_k \|\nabla F(m_k)\|^2 < \infty$.
  - `lsGogn_tendsto_grad_norm_zero`, `lsGogn_tendsto_grad_norm_zero_strongWolfe`, `empirical_gogn_tendsto_grad_norm_zero`, & `empirical_gogn_tendsto_grad_norm_zero_strongWolfe`: unconditional global convergence $\lim_{k \to \infty} \|\nabla F(m_k)\| = 0$ under weak or strong Wolfe line searches with local-on-$U$ regularity (covering both eventual finite-step stationarity and non-stationary Zoutendijk trajectories), paired with step-length existence `exists_lsGogn_strongWolfe_step` and concrete 2D multi-source trajectory witnesses (`lsGogn_nonlinear_twoSource_convergence_witness`, `empirical_gogn_non_ls_convergence_witness`).
- **Tikhonov–Helmholtz smoothing, $N \times N$ Woodbury step & FWI receiver weighting (`SubspaceUpdate.lean`)**:
  - `exists_tikhonovRegularizer_inSpectralInterval`, `isCompact_sublevelSet_leastSquaresObjective_tikhonov`, `helmholtzSmoothingOp_discreteNeumannLaplacian_gram_posDef`, & `not_isUnit_discreteNeumannLaplacian`: spectral bounds and sublevel compactness for $R(m) = \frac{1}{2}\|D(m - m_0)\|^2$, and invertibility of $\lambda(\nu I - \Delta)$ contrasted with the singular pure Neumann Laplacian (`-Matrix.neumannLaplacian1D`).
  - `gognWoodburyStep_eq_gognStep` & `lsGognWoodburyStep_eq_lsGognStep`: exact identity between the $p \times p$ GOGN inverse-Hessian step and the $N \times N$ Sherman–Morrison–Woodbury capacitance formula.
  - `gognStep_rank_one_isotropic`, `lsGognStep_rank_one_isotropic`, `gognStep_single_source_isotropic`, & `lsGognStep_single_source_isotropic`: explicit arbitrary-$N$ rank-one and single-source reductions of GOGN with locally isotropic regularization to scaled steepest descent.
  - `weightedSeismogramMisfit_eq_dataMisfit`: exact reformulation of the Gaussian receiver-weighted FWI misfit in Appendix A.1 as an unweighted `dataMisfit` of rescaled forward operators and observations.

## Notes on Statement and Proof Discrepancies

See [Formalization Notes](#formalization-notes) for details and formalized counterexamples regarding:
1. The intermediate continuity and attained-maximum step for $J^{\mathrm{GO}}$ on $\mathcal{C}$ in the proof of Theorem 3.1 (§3.4, lines 315–321) when $\mathcal{C}$ contains zero-misfit points $\phi_i(m) = 0$ (resolved unconditionally via uniform spectral bounds without adding any $\phi_i(m) > 0$ assumption to Theorem 3.1).
2. The omitted minus sign on the right-hand side of the inline equation $((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p_k = \nabla F(m_k)$ in §5.2 (line 498), contrasted with the immediately following displayed Woodbury formula (lines 500–504), which incorporates the minus sign and matches `gognStep`.

## Formalization Notes

### Notes on Statement and Proof Discrepancies (`arXiv:2603.06899v1`)

This section records two localized discrepancies observed while formalizing *A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation for Large-Scale PDE-Constrained Inverse Problems* by Cash Cherry, Samy Wu Fung, Luis Tenorio, and Ebru Bozdağ (`arXiv:2603.06899v1`, <https://arxiv.org/abs/2603.06899>). Neither affects the validity of the main convergence theorem (Theorem 3.1) or the displayed $N \times N$ Woodbury update formula used in the paper's algorithm.

---

### 1. Intermediate Continuity and Attained-Maximum Step for $J^{\mathrm{GO}}$ Across Zero-Misfit Points

- **Compiled source location**: `main.tex` (`arXiv:2603.06899v1`), Section 3.4, Proof of Theorem 3.1, lines 315–321:
  > *"Since the gradients $\nabla \phi_i$, $i=1,\ldots,N$, are continuous on $\mathcal{C}$, so is the GOGN Jacobian $J^{\mathrm{GO}}$ defined in (10), which is therefore bounded on $\mathcal{C}$. This implies in turn that for each $m \in \mathcal{C}$, the matrix $J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)$ is positive semi-definite with bounded eigenvalues $\lambda_i(m)$: $0 \le \lambda_i(m) \le M_J$, where $M_J = \max_{m \in \mathcal{C}} \| J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) \|_2 < \infty$."*

- **Discrepancy**: Each row of $J^{\mathrm{GO}}(m)$ in Eq. (10) (lines 256–269) is defined via $\nabla \phi_i(m) / \sqrt{2 \phi_i(m)}$. Under the hypotheses of Theorem 3.1, the compact sublevel set $\mathcal{C} = \{m \mid F(m) \le F(m_0)\}$ can contain exact-fit points where $\phi_i(m) = \frac{1}{2}\|G_i(m) - d_i\|^2 = 0$ (for example, noiseless observations $d_i = G_i(m_{\mathrm{true}})$ with $m_{\mathrm{true}} \in \mathcal{C}$). At such a zero-misfit point:
  1. **No continuous extension of $J^{\mathrm{GO}}$ on $\mathcal{C}$**: Even for the linear forward map $G_1(m) = m$ on $\mathbb{R}^1$ with $d_1 = 0$, $R(m) = \frac{1}{2} m^2$, and $m_0 = 1$ (so $F(m) = m^2$ and $\mathcal{C} = [-1, 1]$), the positive-misfit quotient equals $\nabla(\frac{1}{2} m^2)/\sqrt{m^2} = m / \lvert m \rvert = \mathrm{sgn}(m)$ for $m \ne 0$. Because $\lim_{m \to 0^+} J^{\mathrm{GO}}(m) = 1$ while $\lim_{m \to 0^-} J^{\mathrm{GO}}(m) = -1$, no matrix-valued function agreeing with $J^{\mathrm{GO}}$ on $\{m \in \mathcal{C} \mid \phi_1(m) > 0\}$ is continuous on $\mathcal{C}$.
  2. **Unattained supremum of $\|J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)\|_2$ on $\mathcal{C}$**: For the smooth cubic forward map $G_1(m) = m - \frac{1}{6} m^3$ on $\mathbb{R}^1$ with $d_1 = 0$, $R(m) = \frac{1}{2} m^2$, and $m_0 = 1$, every standing and Theorem 3.1 assumption holds on $\mathcal{C}$ with $[-1, 1] \subseteq \mathcal{C}$. For $m \in \mathcal{C} \setminus \{0\}$, $G_1(m) \ne 0$ and the scalar Gram entry equals $(G_1'(m))^2 = (1 - \frac{1}{2} m^2)^2 < 1$, whereas at $m = 0$ the residual and gradient both vanish (yielding $0$ under natural zero conventions, and strictly less than $1$ everywhere else on $\mathcal{C}$). Consequently $\sup_{m \in \mathcal{C}} \|J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)\|_2 = 1$, and no point $m^* \in \mathcal{C}$ attains this supremum.

- **Formalized counterexamples**:
  - `Papers.arxiv_2603_06899.not_exists_continuousOn_gognJacobian_on_sublevelSet` (`Papers/arxiv_2603_06899/Witnesses.lean`): verifies $C^\infty$ regularity of $G_0$ and $R$, compactness of $\mathcal{C}$, global Lipschitz continuity of $\nabla F$, uniform regularizer Hessian bounds $\mu = M = 1$, and nonexistence of any continuous matrix function on $\mathcal{C}$ agreeing with `lsGognJacobian G d` on $\{x \in \mathcal{C} \mid 0 < \phi_0(x)\}$.
  - `Papers.arxiv_2603_06899.not_exists_isMaxOn_gognGram_on_sublevelSet` (`Papers/arxiv_2603_06899/Witnesses.lean`): verifies all standing and Theorem 3.1 hypotheses for $G_0(m) = m - \frac{1}{6}m^3$, proves `IsLUB (gram00 '' C) 1` and `¬ ∃ xStar ∈ C, IsMaxOn gram00 C xStar`, and also proves convention-free non-attainment on the strictly positive-misfit locus `Cpos = {x ∈ C | 0 < experimentMisfit G d 0 x}` (`IsLUB (gram00 '' Cpos) 1` and `¬ ∃ xStar ∈ Cpos, IsMaxOn gram00 Cpos xStar`).

- **Resolution and unconditional proof of Theorem 3.1**:
  - On subsets where every $\phi_i$ stays strictly positive, $J^{\mathrm{GO}}$ is continuous and attains its maximum on compact sets (`continuousOn_gognJacobian_of_pos`, `exists_isMaxOn_gognGram_norm_of_pos`).
  - More importantly, all subsequent steps in the proof of Theorem 3.1 (lines 323–360) require only a **finite uniform upper bound** $M_J \ge 0$ with $0 \preceq J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) \preceq M_J I$ for all $m \in \mathcal{C}$, not continuity of $J^{\mathrm{GO}}$ or attainment of the maximum. For $C^1$-on-$U$ least-squares misfits $\phi_i(m) = \frac{1}{2}\|G_i(m) - d_i\|^2$, Cauchy–Schwarz gives $\|\nabla \phi_i(m)\| = \|J_i(m)^\top r_i(m)\| \le \|J_i(m)\|_{\mathrm{op}} \sqrt{2 \phi_i(m)}$, so every row of $J^{\mathrm{GO}}(m)$ is bounded in norm by $\|J_i(m)\|_{\mathrm{op}}$, which is continuous on $U$ and hence bounded on compact $\mathcal{C} \subseteq U$ (`exists_lsGognGram_inSpectralInterval_of_contDiffOn`, `exists_lsGognGram_inSpectralInterval_of_contDiff`). Likewise, for general nonnegative misfits $\phi_i \ge 0$ with $L_i$-Lipschitz gradients on an open neighborhood $U \supseteq \mathcal{C}$, the local self-bounding inequality $\|\nabla \phi_i(m)\|^2 \le 2 L_i \phi_i(m)$ near $\mathcal{C}$ yields a finite uniform bound (`exists_gognGram_inSpectralInterval_of_lipschitzGrad`). Theorem 3.1 therefore holds unconditionally without assuming $\phi_i(m) > 0$ (`lsGogn_tendsto_grad_norm_zero`, `lsGogn_tendsto_grad_norm_zero_strongWolfe`, `empirical_gogn_tendsto_grad_norm_zero`, and `empirical_gogn_tendsto_grad_norm_zero_strongWolfe`).

---

### 2. Omitted Minus Sign in the Inline Linear System Preceding the Woodbury Formula

- **Compiled source location**: `main.tex` (`arXiv:2603.06899v1`), Section 5.2, lines 498–505:
  > *"As the GOGN update is given by the solution to $({J^{\mathrm{GO}}}^\top J^{\mathrm{GO}} + D^\top D) p_k = \nabla F(m_k)$, it is already smooth, and thus does not require any preconditioning or additional smoothing-- it is worth mentioning that we solve the this system with the formula*
  > $$p_k = (D^\top D)^{-1} {J^{\mathrm{GO}}}^\top \bigl(I + J^{\mathrm{GO}} (D^\top D)^{-1} {J^{\mathrm{GO}}}^\top\bigr)^{-1} \bigl(J^{\mathrm{GO}} (m_k - m_0) - \rho_k\bigr) - (m_k - m_0)."$$

- **Discrepancy**: By Eq. (12) (line 286), the GOGN update step is $p_k^{\mathrm{GO}} = -(H_k^{\mathrm{GO}})^{-1} \nabla F(m_k)$, which solves the linear system
  $$\bigl((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D\bigr) p_k = -\nabla F(m_k).$$
  The inline prose on line 498 omits the leading minus sign on the right-hand side and writes $= \nabla F(m_k)$. By contrast, the immediately following displayed Sherman–Morrison–Woodbury formula on lines 500–504 includes the minus sign correctly: expanding $\nabla F(m_k) = (J^{\mathrm{GO}})^\top \rho_k + D^\top D (m_k - m_0)$ shows that the displayed vector $p_k$ satisfies $((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p_k = -\nabla F(m_k)$. At any non-stationary iterate $\nabla F(m_k) \ne 0$, solving the unsigned inline equation $((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p = +\nabla F(m_k)$ produces an ascent vector ($\nabla F(m_k)^\top p > 0$) rather than the displayed Woodbury step.

- **Formalized counterexamples and repaired identity**:
  - `Papers.arxiv_2603_06899.gognHessian_tikhonov_mulVec_ne_pos_grad`, `Papers.arxiv_2603_06899.inner_grad_pos_of_gognHessian_tikhonov_mulVec_eq_pos_grad`, and the concrete multi-parameter counterexample `Papers.arxiv_2603_06899.woodbury_rhs_sign_counterexample` (`Papers/arxiv_2603_06899/SubspaceUpdate.lean`) show that at every non-stationary point $\nabla F(m_k) \ne 0$, the displayed Woodbury vector does not satisfy the unsigned inline equation and any solution of the unsigned equation has strictly positive inner product with $\nabla F(m_k)$.
  - `Papers.arxiv_2603_06899.gognHessian_tikhonov_mulVec_gognWoodburyStep`, `Papers.arxiv_2603_06899.gognWoodburyStep_eq_gognStep`, and `Papers.arxiv_2603_06899.lsGognWoodburyStep_eq_lsGognStep` (`Papers/arxiv_2603_06899/SubspaceUpdate.lean`) prove that the displayed Woodbury formula on lines 500–504 solves $((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p_k = -\nabla F(m_k)$ and coincides with `gognStep` and `lsGognStep`.
