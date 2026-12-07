# Low-Rank Eigenvalue Solvers for Block-Sparse Matrix Product States (`arXiv:2604.16118v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, algorithms, and theorems of
Markus Bachmayr, Sebastian Krämer, and Max Pfeffer, *Low-rank eigenvalue solvers for block-sparse
matrix product states* (`arXiv:2604.16118v1`).

## Formalization Notes

This document records localized mathematical discrepancies identified in the compiled LaTeX source of Markus Bachmayr, Sebastian Krämer, and Max Pfeffer, *Low-rank eigenvalue solvers for block-sparse matrix product states* (`arXiv:2604.16118v1`, file `BKPsqpinvit.tex`), together with formal counterexample witnesses and amended statements proved under standard Lean axioms.

---

### 1. Banded two-particle MPO rank formula at $\tilde{d} = 0$

- **Location**: Section 2.4, Theorem 2.2 (`thm:opranks`(ii)), `BKPsqpinvit.tex`, lines 733–735.
- **Compiled statement**: For $d, \tilde{d} \in \mathbb{N}_0$, the banded two-particle operator $\mathbf{V}$ is stated to admit an MPO representation with ranks bounded by $\tilde{d}^2 + 3\tilde{d} - 1$ for odd $\tilde{d}$ and $\tilde{d}^2 + 3\tilde{d} - 2$ for even $\tilde{d}$.
- **Note**: For $\tilde{d} = 0$ (which is even and belongs to $\mathbb{N}_0$), the formula evaluates to $0^2 + 3\cdot 0 - 2 = -2 < 0$, which cannot upper-bound any nonnegative MPO rank. Moreover, when $\max(|i-j|,|i-k|,|i-l|,|j-k|,|j-l|,|k-l|) > 0$ implies $v_{ijkl} = 0$, only terms with $i = j = k = l$ survive, and each such term vanishes by fermionic nilpotency ($a_i^\dagger a_i^\dagger = 0$), so $\mathbf{V} = 0$ with exact maximum MPO rank $0$.
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_thm_opranks_d_tilde_zero` (`OperatorRanks.lean`) constructs a $K = 2$ banded coefficient tensor with $\tilde{d} = 0$ satisfying all hypotheses of the theorem and proves $\tilde{d}^2 + 3\tilde{d} - 2 < \mathrm{maxMpoRank}(\mathbf{V}) = 0$.
- **Formalization**: Require $\tilde{d} \ge 1$ for the formulas $\tilde{d}^2 + 3\tilde{d} - 1$ (odd) and $\tilde{d}^2 + 3\tilde{d} - 2$ (even) (`twoParticleOp_banded_hasMpoRep`), and handle $\tilde{d} = 0$ separately via $\mathbf{V} = 0$ of rank $0$ (`twoParticleOp_eq_zero_of_band_zero`, `maxMpoRank_twoParticleOp_band_zero`).

---

### 2. Exponent of $L$ in the Laplacian-preconditioned eigenvalue problem

- **Location**: Section 4.1, `BKPsqpinvit.tex`, line 879.
- **Compiled statement**: Under the substitution $z = L^{1/2} x$ for the shifted eigenvalue problem $(H + \gamma I) x = (\lambda + \gamma) x$, the preconditioned generalized eigenvalue problem is written as
  $$L^{-1/2}(H + \gamma I)L^{-1/2} z = (\lambda + \gamma) L^{-2} z.$$
- **Note**: Substituting $x = L^{-1/2} z$ and left-multiplying by $L^{-1/2}$ produces $L^{-1/2}(H + \gamma I)L^{-1/2} z = (\lambda + \gamma) L^{-1/2} L^{-1/2} z = (\lambda + \gamma) L^{-1} z$, not $L^{-2} z$.
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_shifted_evp_L_inv_sq_false` (`Preconditioning.lean`) exhibits the $K = 1, N = 1$ Fock sector with $H = 0$, $\gamma = 1$, $L = \mathrm{diag}(1, 4)$, and eigenvector $x = e_{![1]}$ (eigenvalue $\mu = 1$), where the $L^{-2}$ equation fails ($1/2 \neq 1/8$).
- **Formalization**: Replace $L^{-2}$ by $L^{-1}$ (`shifted_evp_iff_laplacianPrecond_evp`).

---

### 3. Exponent of $t_{\min}$ in the Kronecker expansion parameter $\beta_m$

- **Location**: Section 4.3, `BKPsqpinvit.tex`, line 1012.
- **Compiled statement**: In the Kronecker-product expansion of the exponential-sum preconditioner $\mathbf{S} = \alpha_0 S(t_{\min}^{-1} \mathbf{D})$ defined in Equation (4.11) (`eq:Sdef`, line 957), the exponential decay parameter is written as $\beta_m = t_{\min}^{-1/2} e^{mh}$.
- **Note**: In Equation (4.11), the argument of $S$ is $t_{\min}^{-1} \mathbf{D}$, so the exponent in $\exp(-e^{mh} t_{\min}^{-1} \mathbf{D})$ has coefficient $\beta_m = t_{\min}^{-1} e^{mh}$, not $t_{\min}^{-1/2} e^{mh}$. Whenever $t_{\min} \neq 1$ and $d_i > 0$, the two operators disagree.
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_beta_m_exponent_false` (`Preconditioning.lean`) verifies strict disagreement at the `![1], ![1]` diagonal entry for $K = 1$, $d = ![4]$, $t_{\min} = t_{\max} = 4$, $C_{\mathrm{lower}} = C_{\mathrm{upper}} = 1$, and $c_0 = 1/2$.
- **Formalization**: Use $\beta_m = t_{\min}^{-1} e^{mh}$ (`sqPrecondBeta`, `sqPrecondOp_eq_sum_kronProdMatrix`).

---

### 4. Inverted norm ratio in the optimal step-size formula

- **Location**: Section 5.2, Remark 5.2 (`omegamin`), `BKPsqpinvit.tex`, line 1151.
- **Compiled statement**: For normalized basis vectors $z_1 = \mathbf{S}\mathbf{x} / \|\mathbf{S}\mathbf{x}\|$ and $z_2 = \mathbf{S}\operatorname{res}(\mathbf{x}) / \|\mathbf{S}\operatorname{res}(\mathbf{x})\|$ and a $2 \times 2$ reduced eigenvector $v = (v_1, v_2)^T$ of the Ritz problem, the optimal step size for $\mathbf{x} - \omega_* \operatorname{res}(\mathbf{x})$ is written as
  $$\omega_* = -\frac{\|\mathbf{S}\operatorname{res}(\mathbf{x})\| v_2}{\|\mathbf{S}\mathbf{x}\| v_1}.$$
- **Note**: Matching $\mathbf{S}(\mathbf{x} - \omega_* \operatorname{res}(\mathbf{x})) \propto v_1 z_1 + v_2 z_2 = \frac{v_1}{\|\mathbf{S}\mathbf{x}\|}\mathbf{S}\mathbf{x} + \frac{v_2}{\|\mathbf{S}\operatorname{res}(\mathbf{x})\|}\mathbf{S}\operatorname{res}(\mathbf{x})$ yields $-\omega_* = \frac{v_2 / \|\mathbf{S}\operatorname{res}(\mathbf{x})\|}{v_1 / \|\mathbf{S}\mathbf{x}\|}$, so the norm ratio is inverted.
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_omegamin_formula_false` (`AdaptiveTruncation.lean`) constructs a $2$-dimensional SPD problem $H = \mathrm{diag}(1, 4)$, $S = I$, $x = (1, 1)$ where the printed formula produces a strictly larger Rayleigh quotient than the lower Ritz eigenvalue.
- **Formalization**: Use $\omega_* = -\frac{\|\mathbf{S}\mathbf{x}\| v_2}{\|\mathbf{S}\operatorname{res}(\mathbf{x})\| v_1}$ (`omegamin_optimal_step`).

---

### 5. Inequality direction and exponent in the proof of Lemma 5.9 (`rankoptaprior`)

- **Location**: Section 5.5, proof of Lemma 5.9 (`rankoptaprior`), `BKPsqpinvit.tex`, line 1458.
- **Compiled statement**: The proof asserts that for $\delta_0 = \lambda_2 / (\lambda_2 - \lambda_1)$, the inequality $\frac{\lambda_1}{\lambda(\mathbf{x})} < 1 - \frac{1}{\delta_0^2}$ is equivalent to $\lambda(\mathbf{x}) < \lambda_2$.
- **Note**: Since $1 - \frac{1}{\delta_0} = \frac{\lambda_1}{\lambda_2}$, the true equivalence is $\frac{\lambda_1}{\lambda(\mathbf{x})} > 1 - \frac{1}{\delta_0} \iff \lambda(\mathbf{x}) < \lambda_2$; both the inequality direction (`<` vs. `>`) and the power on $\delta_0$ ($\delta_0^2$ vs. $\delta_0$) are incorrect. Lemma 5.9 (`rankoptaprior`) itself remains valid because its assumption $\frac{\lambda_1}{\lambda(\mathbf{x})} \ge 1 - \frac{1}{2\delta^2}$ with $\delta \ge \delta_0 > 1$ implies $\frac{\lambda_1}{\lambda(\mathbf{x})} > 1 - \frac{1}{\delta_0} = \frac{\lambda_1}{\lambda_2}$, hence $\lambda(\mathbf{x}) < \lambda_2$.
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_rankoptaprior_proof_equiv_false` (`AposterioriBounds.lean`) refutes the printed equivalence on $\mathbb{R}^2$ with $A = \mathrm{diag}(1, 2)$, $E = I$, and $x = (1, 0)$ ($\lambda_1 = 1$, $\lambda_2 = 2$, $\delta_0 = 2$, $\lambda(x) = 1 < 2$, yet $1/1 < 1 - 1/4$ is false).
- **Formalization**: Use the true equivalence `rayleighLambda_lt_iff_div_gt_one_sub_inv_gapDelta0` and deduce $\lambda(\mathbf{x}) < \lambda_2$ directly from $1 - \frac{1}{2\delta^2} > 1 - \frac{1}{\delta_0}$ (`rankoptaprior_lt`, `rankoptaprior`).

---

### 6. Gap parameter condition in Algorithm 3 (`alg:jointinnerpinvit`)

- **Location**: Section 6.2, Algorithm 3 (`alg:jointinnerpinvit`), `BKPsqpinvit.tex`, line 1829.
- **Compiled statement**: Algorithm 3 specifies the input requirement $\delta \le 1 - \lambda_1/\lambda_2$ (referencing the a posteriori bound of Theorem 5.7, `aposterbound`).
- **Note**: Throughout Sections 5.4–5.5 and Algorithm 2 (`alg:outerpinvit`, line 1588), the spectral gap parameter satisfies $\delta \ge \delta_0 = \frac{\lambda_2}{\lambda_2 - \lambda_1} = (1 - \lambda_1/\lambda_2)^{-1} > 1$. Any $\delta \le 1 - \lambda_1/\lambda_2$ satisfies $\delta < 1 < \delta_0$ and $\delta(1 - \lambda_1/\lambda_2) < 1$, inverting both the value and inequality direction required by Theorem 5.7 (`aposterbound`).
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_jointinnerpinvit_delta_direction_false` (`MultipleEigenvalues.lean`) proves that for every $0 < \lambda_1 < \lambda_2$ and $\delta \le 1 - \lambda_1/\lambda_2$, one has $\delta < 1 < \lambda_2 / (\lambda_2 - \lambda_1)$ and $\delta(1 - \lambda_1/\lambda_2) < 1$.
- **Formalization**: Require $\delta \ge \frac{\lambda_2}{\lambda_2 - \lambda_1}$, matching Section 5.4 and Algorithm 2.

---

### 7. Unsigned equality in Lemma `prop:X` (Appendix A.2)

- **Location**: Appendix A.2, Lemma `prop:X`, `BKPsqpinvit.tex`, lines 2197–2206.
- **Compiled statement**: For nonzero $v, p$ in a two-dimensional subspace $\mathcal{X}$ with Ritz values $a \ge b$ and unsigned acute angle $\beta = \angle_A(v, p) \in [0, \pi/2]$, the lemma states the equality
  $$\kappa - \mu(p) = \kappa - b - \bigl(\sqrt{\kappa - b}\cos\beta - \sqrt{a - \kappa}\sin\beta\bigr)^2, \qquad \kappa = \mu(v).$$
- **Note**: Expanding $p$ in the Ritz eigenbasis of $\mathcal{X}$ introduces a relative sign $\sigma \in \{+1, -1\}$ depending on whether $p$ rotates toward the lower or upper Ritz eigenvector. When $p$ rotates toward the upper Ritz eigenvector ($\sigma = +1$), the minus sign inside the square fails to give equality; the stated right-hand side is instead a sharp upper bound on $\kappa - \mu(p)$ (which is all that Theorem `thm:pertbound` requires).
- **Formal witness**: `Papers.arxiv_2604_16118.erratum_prop_X_unsigned_eq_false` (`RayleighBounds.lean`) verifies on $\mathbb{R}^2$ with symmetric positive definite $B = \mathrm{diag}(3, 1)$ ($a = 3 > b = 1 > 0$), $v = (1, 1)$, and $p = (1, 0)$ ($\kappa = 2$, $\mu(p) = 3$, $\beta = \pi/4$) that $\kappa - \mu(p) = -1 \neq 1 = \kappa - 1 - (\sqrt{1}\cos(\pi/4) - \sqrt{1}\sin(\pi/4))^2$.
- **Formalization**: State the exact identity with a sign $\sigma \in \{+1, -1\}$ (`rayleighMu_twoDim_signed`) and the unsigned upper bound $\mu(v) - \mu(p) \le \mu(v) - b - (\sqrt{\mu(v) - b}\cos\beta - \sqrt{a - \mu(v)}\sin\beta)^2$ (`rayleighMu_sub_twoDim_le`), from which Theorem `thm:pertbound` (`rayleighMu_perturbation_bound`) follows directly.

## Source & Attribution

- **Title**: *Low-rank eigenvalue solvers for block-sparse matrix product states*
- **Author(s)**: Markus Bachmayr, Sebastian Krämer, Max Pfeffer
- **Copyright**: Copyright © 2026 Markus Bachmayr, Sebastian Krämer, Max Pfeffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16118 (`arXiv:2604.16118v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every theorem in `Papers.arxiv_2604_16118` and its supporting `PaperLib` leaves (`PaperLib.NumericalAnalysis.Approximation.SqrtExpSum`, `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Truncation`) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- **Coverage**: All compiled mathematical definitions, constructions, examples, lemmas, propositions, theorems, corollaries, and algorithmic correctness guarantees in Sections 2–6 and Appendix A of `arXiv:2604.16118v1` are formalized inside `namespace Papers.arxiv_2604_16118`. Section 7 reports empirical numerical experiments (timings and plots for molecular benchmarks) and contains no theorems.
- **Formalization notes**: Seven localized discrepancies in the compiled source `arXiv:2604.16118v1` (with compiling counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_16118/SecondQuantization.lean` | Sec. 2.1–2.3 | Fermionic creation/annihilation operators (`creatOp`, `annihOp`), canonical anticommutation relations (CARs), particle-number operator `particleNumOp`, $N$-particle Fock sector `fockSectorSubmodule`, one- and two-particle Hamiltonians (`oneParticleOp`, `twoParticleOp`, `hamiltonianOp`), sector ranges `sectorRange`, and the concrete $(K=5, N=2)$ block-sparse MPS example (`example52TT`). |
| `Papers/arxiv_2604_16118/OperatorRanks.lean` | Sec. 2.4 (Theorem 2.2, `thm:opranks`) | Matrix Product Operator (MPO) unfolding ranks (`mpoRankVec`, `maxMpoRank`, `HasMpoRep`), multiplicative MPO–MPS rank growth (`maxTTRank_mulVec_le`), general one- and two-particle MPO rank bounds (`oneParticleOp_hasMpoRep`, `twoParticleOp_hasMpoRep`), banded MPO rank bounds (`oneParticleOp_banded_hasMpoRep`, `twoParticleOp_banded_hasMpoRep`), and the $\tilde{d}=0$ formalization note witness (`erratum_thm_opranks_d_tilde_zero`). |
| `Papers/arxiv_2604_16118/Preconditioning.lean` | Sec. 4.1–4.3 (Theorem 4.1, Corollary 4.2) | Shifted Hamiltonian `shiftedHamiltonian`, Laplacian spectral equivalence and condition-number bound (`laplacianPrecond_spectral_equiv`, `laplacianPrecond_cond_le`), generalized EVP equivalence (`shifted_evp_iff_laplacianPrecond_evp`), exponential-sum square-root preconditioner `sqPrecondOp`, spectral equivalence and operator-norm contraction (`lrprecond_spectral_equiv`, `lrprecond_opNorm_sub_le`), exact Rayleigh quotient expansion (`exact_rayleigh_sum_formula`), MPS rank growth (`maxTTRank_sqPrecondOp_mulVec_le`), and two Section 4 formalization note witnesses (`erratum_shifted_evp_L_inv_sq_false`, `erratum_beta_m_exponent_false`). |
| `Papers/arxiv_2604_16118/RayleighBounds.lean` | App. A.2–A.3 (`lem:temple`, `prop:X`, `lem:gfun`, `thm:pertbound`, `sinbound`, `qbound`, `gammacoresp`) | Two-dimensional Temple identity (`temple_eq_twoDim`), signed and upper-bound Rayleigh rotation identities (`rayleighMu_twoDim_signed`, `rayleighMu_sub_twoDim_le`, `erratum_prop_X_unsigned_eq_false`), perturbation envelope `pertBoundG`, sharp Rayleigh quotient perturbation theorem (`rayleighMu_perturbation_bound`), residual-to-Rayleigh lower bound (`rayleighMu_div_ge_qLowerBound`), and eigenvector sine bounds (`sin_sq_acuteAngle_le_of_rayleighMu`, `sin_sq_le_inv_one_add_of_rayleighMu_ge`). |
| `Papers/arxiv_2604_16118/PinvitConvergence.lean` | Sec. 3.1, 5.1–5.2, App. A.1 (`perturbedq`, Theorem 5.1) | Generalized SPD inner-product space `AInnerVec`, `aInnerEquiv`, `aAcuteAngle`, `spdInv`, `rayleighLambda`, `resVec`, `relRes`, `pinvitStep`, forward operator `forwardOpA`, perturbed Rayleigh quotient ratio lemma (`rayleigh_ratio_perturbed_le`), and fixed-step and optimal-step PINVIT convergence (`pinvit_conv_fixed_step`, `pinvit_conv_fixed_step_ground`, `pinvit_conv_optimal_step`, `pinvit_optimal_step_exists`). |
| `Papers/arxiv_2604_16118/AdaptiveTruncation.lean` | Sec. 5.2 (Remark 5.2), Sec. 5.3 (Lemmas 5.3–5.4) | Exact $2 \times 2$ reduced generalized eigenvalue problem (`reduced_eigenproblem_iff`, `omegamin_optimal_step`, `erratum_omegamin_formula_false`), residual truncation sufficiency (`truncr_sufficient_for_enumcond`), iterate truncation sufficiency (`trunciter_sufficient_for_modqcond`), adaptive summation error bounds (`adaptive_res_tol_sum_le`, `res_accept_bounds`), and termination of the adaptive residual loop (`adaptive_res_loop_terminates`). |
| `Papers/arxiv_2604_16118/AposterioriBounds.lean` | Sec. 5.4–5.5 (Prop. 5.5, Lemmas 5.6, 5.9, Theorems 5.7, 5.10, `alg:innerpinvit`) | Rayleigh-quotient and chord-length angle bounds (`raylangleb_sin_sq`, `raylangleb_norm_bounds`), auxiliary factor `bFun` and exact correspondence with `qLowerBound`, residual-based Rayleigh and sine bounds (`lambdaqbound`, `rel_eig_err_le`, `sin_sq_le_delta_bFun_mul_sq`, `rel_eig_err_and_sin_linear_approx`), a posteriori eigenvector error bound (`aposterbound`) with 2D sharpness (`aposterbound_sharp_twoDim`), inner PINVIT termination and descent invariants (`innerpinvit_termination_sound`, `innerpinvit_alg_step_satisfies_descent`), a priori error reduction (`rankoptaprior`, `erratum_rankoptaprior_proof_equiv_false`), and $O(\log K)$ inner step bound (`innerpinvit_error_reduction`, `requiredInnerSteps_le_const_mul_log`). |
| `Papers/arxiv_2604_16118/OuterIteration.lean` | Sec. 3.2 (Theorem 3.1), Sec. 5.6 (Theorem 5.11, `alg:outerpinvit`, `rem:intermediateranks`) | Best approximation rank `rBest`, modified quasi-optimality constant `kappaA`, sector $A$-norm truncation `aNormSectorTrunc`, outer iteration error and rank bounds (`quasioptr_bounds`), outer termination soundness (`outerpinvit_termination_sound`), main convergence and rank theorem (`main_convergence_and_rank_bounds`, `main_with_sqPrecondOp`), general and banded intermediate rank growth bounds (`intermediate_rank_bound_general`, `intermediate_rank_bound_banded`), and a non-vacuous $K=2, N=1$ Fock-sector instantiation (`main_nonvacuous_witness`). |
| `Papers/arxiv_2604_16118/MultipleEigenvalues.lean` | Sec. 6, 6.1 (`alg:jointinnerpinvit`) | Multi-vector Gram matrices `gramOp`, diagonal Rayleigh quotients `diagRayleigh`, block residuals `blockResidual`, Kronecker-sum inner-product identities, rescaled $2D \times 2D$ subspace eigenvalue problem (`reducedB`, `reducedM`, `reduced_evp_rescaled_iff`), $A$-orthonormal and $E$-orthogonal subspace updates (`subspaceUpdate_biOrthogonal`, `subspaceUpdate_rescaled_normal`), and the Algorithm 3 gap-parameter formalization note witness (`erratum_jointinnerpinvit_delta_direction_false`). |
| `Papers/arxiv_2604_16118/JointMPS.lean` | Sec. 6.2 (`sec:jointMPS`) | Joint block-sparse MPS carrier `JointMPS`, prefix/suffix unfoldings, left/right orthogonality (`IsLeftOrthogonal`, `IsRightOrthogonal`), core trace reduction of inner products and norms (`inner_eval_eq_trace_mul`, `norm_sq_eval_eq_trace`), sector-graded block decomposition (`IsSectorGraded`, `evCoreBlock`, `inner_eval_eq_sum_sectorRange_trace`), eigenvalue-core basis transformations (`transformEvCore`), and direct-sum concatenation of individual MPS (`ofSectorTTs`). |
| `Papers/arxiv_2604_16118/JointMPSExample.lean` | Sec. 6.2 (Example) | Concrete $(K=4, N=2, D=2)$ orthonormal sector-graded `JointMPS` example (`example42JointMPS`), verifying left/right orthogonality, sector grading, core-trace orthonormality, block-trace unit norm, and linear independence. |

## Supporting Reusable Library Modules

Two paper-independent prerequisite modules were added in `PaperLib/`:

- `PaperLib.NumericalAnalysis.Approximation.SqrtExpSum`: Exponential-sum approximation of $x^{-1/2}$ on $[1, T]$ (Braess–Hackbusch / Stenger quadrature), scalar error bounds, and matrix spectral equivalence / condition-number bounds.
- `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Truncation`: Unfolding ranks (`ttRankVec`, `maxTTRank`), quantum-number sector grading (`InQuantumSector`, `IsSectorGradedTT`), and block-sparse TT-SVD fixed-rank and tolerance-based truncation (`sectorTTTruncRanks`, `sectorTTTruncTol`) with quasi-optimality bounds.
