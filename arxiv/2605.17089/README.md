# A Preconditioned Augmented Lagrangian Method for Solving Semidefinite Programming Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Omitted Adjoint Operator $\mathcal{A}^*$ in Assumption 2 (Eq. (23))

- **Source location**: `arXiv:2605.17089v1`, Section 2.4, Assumption 2, Eq. (23) (`SDPF+.tex`, lines 530–538).
- **Note**: The compiled subproblem stationarity condition prints
  $$\mathrm{dist}\Big(\partial_X \delta_{\mathbb{S}^n_+}(X^{k+1}) + \nabla f(X^{k+1}) - \mathcal{A}^*(\lambda^k) + \beta_1 W_k(\mathcal{A}(X^{k+1}) - b) + \beta_2 \mathcal{B}^*\big(\mathcal{B}(X^{k+1}) - \mu^k/\beta_2 - \Pi_{\mathcal{P}}(\mathcal{B}(X^{k+1}) - \mu^k/\beta_2)\big),\, 0\Big) < \epsilon_k,$$
  omitting the adjoint operator $\mathcal{A}^*$ before $W_k(\mathcal{A}(X^{k+1}) - b)$. For general dimensions $(n, m)$, $W_k(\mathcal{A}(X^{k+1}) - b)$ lies in $\mathbb{R}^m$ rather than $\mathbb{S}^n$. Even in the scalar case $n = m = 1$ where $\mathbb{S}^1 \cong \mathbb{R}^1$ so the literal expression is well-typed, omitting $\mathcal{A}^*$ alters the identification with $-\mathcal{A}^*(\lambda^{k+1})$ used in Appendix A (Eq. (43)), so Theorem 1 does not hold without it.
- **Formalized counterexample**: `Papers.arxiv_2605_17089.counterexample_omitted_adjoint_assALMsub` (`Papers/arxiv_2605_17089/Residuals.lean`). For $n = m = p = r = 1$, $f \equiv 0$, $\mathcal{A}(X) = 2 X$, $b = 2$, $\mathcal{B} = 0$, $\mathcal{P} = \{0\}$, $\beta_1 = \beta_2 = \sigma = 1$, $W^k = I_1$, the bounded 2-periodic sequence $X^{2j} = [1/2]$, $X^{2j+1} = [3/2]$, $\lambda^{2j} = [1/2]$, $\lambda^{2j+1} = [-1/2]$, $y^k = \mu^k = [0]$ satisfies Assumption 1 ($X^* = [1]$), Algorithm 2, boundedness, and the literal adjoint-omitted condition in Eq. (23) with exact residual $0 < 2^{-(k+1)}$ for every $k$, yet its KKT residual is at least $1$ for every $k$ and does not converge to $0$.
- **Formalized statement**: Restoring $\mathcal{A}^*$ gives the exact gradient term $+\beta_1 \mathcal{A}^*(W^k(\mathcal{A}(X^{k+1}) - b))$ of the subproblem objective Eq. (18), matching the dual update $\lambda^{k+1} = \lambda^k - \beta_1 W^k(\mathcal{A}(X^{k+1}) - b)$ and Eq. (43) in Appendix A. Under this amended condition (`HasSummableSubproblemAccuracy` in `Papers/arxiv_2605_17089/Defs.lean`), Theorem 1 is proved in full in `Papers.arxiv_2605_17089.palmg_kktResidual_tendsto_zero` (`Papers/arxiv_2605_17089/Convergence.lean`).

### 2. Dimension Typo for the Preconditioning Matrix $V$ in Section 2.2 (Eq. (9))

- **Source location**: `arXiv:2605.17089v1`, Section 2.2, immediately following Eq. (9) (`SDPF+.tex`).
- **Note**: Immediately after Eq. (9), the source text writes $V \in \mathbb{R}^{n \times n}$ satisfying $V^\top V = W$. Since $\mathcal{A}(RR^\top), b \in \mathbb{R}^m$, $W \in \mathbb{S}^m$, and Eqs. (10)–(11) form $V \mathcal{A}(\cdot)$, $V M_R V^\top = I_m$, and $V = L_R^{-1}$, the preconditioning matrix $V$ must have dimensions $m \times m$ ($\mathbb{R}^{m \times m}$).
- **Formalized statement**: In `Papers/arxiv_2605_17089/Preconditioning.lean`, $V$ is formalized as `Matrix κ κ ℝ` ($\mathbb{R}^{m \times m}$), matching $W \in \mathbb{S}^m$ and the congruence $V M_R V^\top = I_m$.

## Source & Attribution

- **Title**: *A preconditioned augmented Lagrangian method for solving semidefinite programming problems*
- **Author(s)**: Tianyun Tang, Kim-Chuan Toh
- **Copyright**: Copyright © 2026 Tianyun Tang, Kim-Chuan Toh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17089v1 (`arXiv:2605.17089v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the complete mathematical theory of `arXiv:2605.17089v1` (Sections 1–3, Appendix A, and the facial-constraint equivalence in Appendix B), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. The empirical benchmarks, MATLAB implementation details, and numerical tables in Section 4 and Appendices B–C are outside the scope of formalization.

All statements are formulated on canonical shared spaces and operators: symmetric matrices with the Frobenius inner product (`Matrix.SymmFrobenius`), the positive semidefinite cone (`ProperCone.psdCone`), Euclidean vector spaces (`EuclideanSpace`), Hilbert product spaces (`WithLp 2`), extended-real indicator functions and convex subdifferentials (`Optimization.erealIndicator`, `Optimization.erealSubdifferential`, `Optimization.normalCone`), metric projections (`Optimization.metricProj`), Burer–Monteiro regularity (`Optimization.bmManifold`, `Optimization.bmGramMatrix`), and Cholesky factorization (`TauCeti.cholesky`).

Two source adjustments—the omitted adjoint operator $\mathcal{A}^*$ in Assumption 2 (Eq. (23)), documented with a compiling Lean counterexample and amended statement, and the $m \times m$ dimension of the preconditioning matrix $V$ in Section 2.2 (Eq. (9))—are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, 2.2–2.4, 3 ((SDP), (SDPR), (SDPG), Algorithm 1, Algorithm 2, Assumption 1, Assumption 2, Eq. (24), Eqs. (25)–(28)) | `Papers/arxiv_2605_17089/Defs.lean` | `factorMatrix`, `sdpConstraintMap`, `weightedNormSq`, `sdpgExtendedObj`, `sdpgLinearOp`, `sdpgRhs`, `palmSubproblemObj`, `sdpgSlackAlmObj`, `sdpgReducedAlmObj`, `palmgSubproblemObj`, `IsPALMSequence`, `IsPALMGSequence`, `HasSDPGFeasible`, `HasSummableSubproblemAccuracy`, `kktResidual`, `dualSlack`, `pfeas`, `dfeas`, `comp`, `pdgap` |
| Section 2.1 (Eqs. (6)–(7)), Section 2.2 (Eqs. (9)–(11)), Section 2.3 (Eqs. (13)–(17)), Appendix B (facial constraints) | `Papers/arxiv_2605_17089/Preconditioning.lean` | `tangSystemOp_ofLp_eq_bmGramMatrix_mulVec`, `bmGramMatrix_posDef_iff_licq`, `bmGramMatrix_posDef_iff_jacobian_surjective`, `bmGramMatrix_eq_zero_of_disjoint_nonzero_rows`, `sdprFeasibleSet_precond_eq`, `palmSubproblemObj_eq_standardAlm_precond`, `isPALMSequence_fixed_iff_standardAlm_precond`, `precond_tangSystemOp_ofLp_eq_mul_bmGramMatrix_mul_transpose`, `cholesky_precond_eq_one`, `cholesky_weight_eq_inv`, `bmGramMatrix_cholesky_precond`, `sdpgSlackAlmObj_metricProj_eq_reduced`, `sdpgReducedAlmObj_le_sdpgSlackAlmObj`, `hasGradientAt_sdpgReducedAlmObj`, `continuous_gradient_sdpgReducedAlmObj`, `zero_mem_normalCone_add_mu_update`, `facial_constraint_iff_mul_eq_zero`, `facial_constraint_iff_transpose_mul_factor_eq_zero` |
| Section 2.4 & Appendix A (Theorem 1, Proof of Theorem 1, Eq. (24), Eq. (43)) | `Papers/arxiv_2605_17089/Convergence.lean` | `convex_hasGradientAt_sub_le`, `mem_erealSubdifferential_sdpgExtendedObj_iff`, `mem_erealSubdifferential_sub_adjoint_iff`, `palmg_y_stationarity`, `palmg_x_stationarity_dist`, `palmg_exists_subdiff_residual`, `palmg_dual_residual_tendsto_zero`, `palmg_lagrangian_step_lower_bound`, `palmg_telescoping_sum_bound`, `palmg_primal_residual_tendsto_zero`, `palmg_kktResidual_tendsto_zero` |
| Section 3 (Eqs. (26)–(28)), Section 2.4 witnesses | `Papers/arxiv_2605_17089/Residuals.lean` | `pfeas_eq_zero_iff`, `dfeas_eq_zero_iff`, `comp_eq_zero_iff`, `zero_mem_normalCone_psdCone_add_iff`, `kktResidual_eq_zero_iff_practical_residuals`, `linear_sdp_weak_duality`, `pdgap_eq_zero_iff_comp_zero`, `exists_nontrivial_palmg_instance`, `counterexample_omitted_adjoint_assALMsub` |
| Umbrella export | `Papers/arxiv_2605_17089.lean` | Re-exports `Defs`, `Preconditioning`, `Convergence`, `Residuals` |
