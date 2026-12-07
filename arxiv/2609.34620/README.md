# Spectral Analysis of a Class of IRK Stage Preconditioners for Linear Wave Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michal Outrata and Aman Rani, *"Spectral analysis of a class of IRK stage preconditioners for linear wave equations"*, `arXiv:2609.34620v1`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`IRK_HyperbTAI.tex`, `arXiv:2609.34620v1`) of Michal Outrata and Aman Rani, *"Spectral analysis of a class of IRK stage preconditioners for linear wave equations"*, `arXiv:2609.34620v1`, together with explicit Lean 4 counterexamples and amended statements in `Papers.arxiv_2609_34620`.

### 1. Left Mass Factor in Section 2 Kronecker Factorization (`IRK_HyperbTAI.tex`, Eq. (10), line 214)

- **Compiled statement**: In Section 2 (Eq. (10)), the factorization of $\mathcal{Z} = B \otimes \mathsf{M} + \Gamma \otimes \mathsf{B}$ is printed with $\operatorname{diag}(\mathsf{M}^{-1}, \dots, \mathsf{M}^{-1})$ as the left block-diagonal factor:
  $$\mathcal{Z} = \operatorname{diag}(\mathsf{M}^{-1}, \dots, \mathsf{M}^{-1}) \left( B \otimes I_{2N} + \Gamma \otimes (\mathsf{M}^{-1} \mathsf{B}) \right).$$
- **Mathematical issue**: Multiplying $\mathcal{Z} = B \otimes \mathsf{M} + \Gamma \otimes \mathsf{B}$ on the left by $(I_s \otimes \mathsf{M})^{-1} = I_s \otimes \mathsf{M}^{-1}$ yields $B \otimes I_{2N} + \Gamma \otimes (\mathsf{M}^{-1}\mathsf{B})$, so the left factor recovering $\mathcal{Z}$ is $I_s \otimes \mathsf{M} = \operatorname{diag}(\mathsf{M}, \dots, \mathsf{M})$ rather than $I_s \otimes \mathsf{M}^{-1}$.
- **Counterexample and formalization**:
  - Counterexample: [`exists_spd_mass_left_inv_factorization_ne`](Papers/arxiv_2609_34620/StageSystem.lean) exhibits a concrete $2 \times 2$ real symmetric positive-definite FEM mass-stiffness pencil ($s = 2$, $B = I_2$, $\Gamma = -I_2$) for which $(I_s \otimes \mathsf{M}^{-1})(B \otimes I_{2N} + \Gamma \otimes (\mathsf{M}^{-1}\mathsf{B})) \neq \mathcal{Z}$.
  - Repair: [`kroneckerWaveBlock_eq_mass_mul`](Papers/arxiv_2609_34620/StageSystem.lean) proves $\mathcal{Z} = (I_s \otimes \mathsf{M})(B \otimes I_{2N} + \Gamma \otimes (\mathsf{M}^{-1}\mathsf{B}))$ for every invertible mass matrix $M$.

### 2. Spurious Inverse Exponent on Modal Mass Eigenvalues (`IRK_HyperbTAI.tex`, Eq. (12), lines 241 & 258)

- **Compiled statement**: In Section 2 (Eq. (12)), the modal block-diagonalization after applying the permutation $\Pi$ is printed with an inverse exponent on the left diagonal factor:
  $$\operatorname{diag}(\Lambda_{\mathsf{M}}^{-1}, \dots, \Lambda_{\mathsf{M}}^{-1})\,\tilde{\mathcal{Z}} \quad \text{and} \quad \operatorname{diag}(\Lambda_1^{(\mathsf{M})}, \dots, \Lambda_N^{(\mathsf{M})})^{-1}\,\operatorname{diag}(\tilde{Z}_{\lambda_1}, \dots, \tilde{Z}_{\lambda_N}).$$
- **Mathematical issue**: Following the corrected Eq. (10), conjugating $I_s \otimes \mathsf{M}$ by $\mathcal{U} = I_s \otimes (I_2 \otimes U)$ and $\mathcal{V} = I_s \otimes (I_2 \otimes V)$ and permuting by $\Pi$ produces $\operatorname{diag}_k(\lambda_k^{(M)} I_{2s})$ without an inverse exponent:
  $$(\mathcal{U}\Pi)^{\top} \mathcal{Z} (\mathcal{V}\Pi) = \operatorname{diag}\!\left(\lambda_1^{(M)} I_{2s}, \dots, \lambda_N^{(M)} I_{2s}\right) \operatorname{diag}\!\left(\tilde{Z}_{\lambda_1}, \dots, \tilde{Z}_{\lambda_N}\right).$$
- **Counterexample and formalization**:
  - Counterexample: [`exists_spd_modePerm_inv_exponent_ne`](Papers/arxiv_2609_34620/StageSystem.lean) exhibits a concrete $2 \times 2$ real symmetric positive-definite pencil ($\lambda_1^{(M)} = 3$, $\lambda_2^{(M)} = 1$) where $\operatorname{diag}_k((\lambda_k^{(M)})^{-1} I_{2s}) \operatorname{diag}_k(\tilde{Z}_{\lambda_k}) \neq (\mathcal{U}\Pi)^{\top} \mathcal{Z} (\mathcal{V}\Pi)$.
  - Repair: [`modePerm_transpose_mul_kroneckerWaveBlock_mul`](Papers/arxiv_2609_34620/StageSystem.lean) establishes $(\mathcal{U}\Pi)^{\top} \mathcal{Z} (\mathcal{V}\Pi) = \operatorname{diag}_k(\lambda_k^{(M)} I_{2s}) \operatorname{diag}_k(\tilde{Z}_{\lambda_k})$.

### 3. Stage-Modal Conjugation Orientation Following Eq. (13) (`IRK_HyperbTAI.tex`, lines 298, 310 (Eq. (14)), and 333)

- **Compiled statement**: With $F_{\lambda} = \begin{bmatrix} \mathrm{i} & \lambda^{-1/2} \\ -\mathrm{i} & \lambda^{-1/2} \end{bmatrix}$ ($\lambda \neq 0$), Eq. (13) (lines 278–294) states
  $$\begin{bmatrix} \beta & \gamma \\ -\gamma \lambda & \beta \end{bmatrix} = F_{\lambda}^{-1} \begin{bmatrix} \beta + \mathrm{i}\gamma\sqrt{\lambda} & 0 \\ 0 & \beta - \mathrm{i}\gamma\sqrt{\lambda} \end{bmatrix} F_{\lambda},$$
  which is mathematically valid as written (proved in [`modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv`](Papers/arxiv_2609_34620/SpectralReduction.lean) and [`scalarWaveBlockTwo_eq_inv_mul_scalarDiagTwo_mul`](Papers/arxiv_2609_34620/SpectralReduction.lean)). However, the subsequent unnumbered display (line 298), Eq. (14) (line 310), and the definition of $\mathcal{F}$ (line 333) write $\tilde{F}_{\lambda_k}^{-1} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k} = \hat{Z}_{\lambda_k}$, $(\tilde{F}_{\lambda_k} \tilde{\Pi})^{-1} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k} \tilde{\Pi} = \operatorname{diag}(Z_{\lambda_k,+}, Z_{\lambda_k,-})$, and $\mathcal{F} := \operatorname{diag}(\tilde{F}_{\lambda_1}\tilde{\Pi}, \dots, \tilde{F}_{\lambda_N}\tilde{\Pi})$ with $\tilde{F}_{\lambda_k} = I_s \otimes F_{\lambda_k}$.
- **Mathematical issue**: Since Eq. (13) yields $\tilde{Z}_{\lambda_k} = \tilde{F}_{\lambda_k}^{-1} \hat{Z}_{\lambda_k} \tilde{F}_{\lambda_k}$, isolating the diagonal blocks requires conjugating with $\tilde{F}_{\lambda_k}$ on the left and $\tilde{F}_{\lambda_k}^{-1}$ on the right:
  $$\tilde{F}_{\lambda_k} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k}^{-1} = \hat{Z}_{\lambda_k} \quad \text{and} \quad \tilde{\Pi}^{\top} \left( \tilde{F}_{\lambda_k} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k}^{-1} \right) \tilde{\Pi} = \operatorname{diag}(Z_{\lambda_k,+}, Z_{\lambda_k,-}),$$
  so the positions of $\tilde{F}_{\lambda_k}$ and $\tilde{F}_{\lambda_k}^{-1}$ are transposed in line 298, Eq. (14) (line 310), and $\mathcal{F} := \operatorname{diag}(\tilde{F}_{\lambda_1}^{-1}\tilde{\Pi}, \dots, \tilde{F}_{\lambda_N}^{-1}\tilde{\Pi})$ (line 333).
- **Counterexample and formalization**:
  - Counterexample: [`exists_tildeZBlock_printed_orientation_ne`](Papers/arxiv_2609_34620/SpectralReduction.lean) constructs a concrete $2$-stage witness ($\sigma = \mathrm{Fin}\,2$, $\lambda = 4$, $B = I_2$, $\Gamma = -I_2$) for which $\tilde{\Pi}^{\top} (\tilde{F}_{\lambda}^{-1} \tilde{Z}_{\lambda} \tilde{F}_{\lambda}) \tilde{\Pi} \neq \operatorname{diag}(Z_{\lambda,+}, Z_{\lambda,-})$.
  - Repair: [`modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv`](Papers/arxiv_2609_34620/SpectralReduction.lean), [`scalarWaveBlockTwo_eq_inv_mul_scalarDiagTwo_mul`](Papers/arxiv_2609_34620/SpectralReduction.lean), [`tildeZBlock_conj_eq_fromBlocks`](Papers/arxiv_2609_34620/SpectralReduction.lean), and [`tildeZBlock_eq_mul_fromBlocks_mul`](Papers/arxiv_2609_34620/SpectralReduction.lean) establish both Eq. (13) as written and the corrected conjugation $\tilde{\Pi}^{\top} (\tilde{F}_{\lambda} \tilde{Z}_{\lambda} \tilde{F}_{\lambda}^{-1}) \tilde{\Pi} = \operatorname{diag}(Z_{\lambda,+}, Z_{\lambda,-})$ (similarity by $\tilde{F}_{\lambda}^{-1}\tilde{\Pi}$).

### 4. Eigenvector Count for Zero Stiffness Modes $\lambda_k = 0$ in Section 2 (`IRK_HyperbTAI.tex`, line 387)

- **Compiled statement**: Following Eq. (17), the text states that a zero stiffness mode $\lambda_k = 0$ produces $2s$ eigenvalues equal to $1$ with "$s + \mathrm{rank}(\tilde{A} - A)$" eigenvectors and $\mathrm{rank}(\tilde{A} - A)$ Jordan chains of length $2$.
- **Mathematical issue**: For $h_t \neq 0$, the $2s \times 2s$ singular-mode block $M_0 = \begin{bmatrix} I_s & h_t(\tilde{A} - A) \\ 0 & I_s \end{bmatrix}$ satisfies $(M_0 - I_{2s})^2 = 0$ and $\mathrm{rank}(M_0 - I_{2s}) = \mathrm{rank}(\tilde{A} - A)$. By the rank-nullity theorem on $\mathbb{C}^{2s}$, the geometric multiplicity of eigenvalue $1$ is
  $$\dim \ker(M_0 - I_{2s}) = 2s - \mathrm{rank}(\tilde{A} - A),$$
  which equals $2s$ when $\tilde{A} = A$ and decreases to $s$ when $\mathrm{rank}(\tilde{A} - A) = s$.
- **Counterexample and formalization**:
  - Counterexample: [`exists_singularModeBlock_eigenspace_dim_ne_printed`](Papers/arxiv_2609_34620/SingularModeJordan.lean) exhibits the $2$-stage Gauss–Legendre Butcher matrix $A$ with $\tilde{A} = 0$ and $h_t = 1$, where $\mathrm{rank}(\tilde{A} - A) = 2$ and $\dim\ker(M_0 - I_4) = 2 \neq 4 = 2 + \mathrm{rank}(\tilde{A} - A)$.
  - Repair: [`finrank_ker_singularModeBlock_sub_one`](Papers/arxiv_2609_34620/SingularModeJordan.lean) and [`exists_isSimilar_jordanNormalMatrix_singularModeBlock`](Papers/arxiv_2609_34620/SingularModeJordan.lean) prove $\dim\ker(M_0 - I_{2s}) = 2s - \mathrm{rank}(\tilde{A} - A)$ and construct the exact Jordan normal form with $\mathrm{rank}(\tilde{A} - A)$ blocks of size $2$ and $2s - 2\,\mathrm{rank}(\tilde{A} - A)$ blocks of size $1$.

### 5. Eigenbasis Condition-Number Bound in Section 2 (`IRK_HyperbTAI.tex`, Eq. (19), lines 396–400)

- **Compiled statement**: Eq. (19) states
  $$\kappa(\mathcal{S}) \le \kappa(V) \cdot \frac{\max_{k=1,\dotsc,N} \|F_{\theta_k}\|}{\min_{k=1,\dotsc,N} \|F_{\theta_k}\|} \cdot \frac{\max_{k=1,\dotsc,N} \|S_{\theta_k}\|}{\min_{k=1,\dotsc,N} \|S_{\theta_k}\|}.$$
- **Mathematical issue**: Submultiplicativity of the spectral norm $\kappa_2(\mathcal{S}) = \|\mathcal{S}\|_2 \|\mathcal{S}^{-1}\|_2$ bounds $\|\mathcal{S}\|_2$ via $\sup_k \|F_{\lambda_k}^{-1}\|_2$ and $\sup_k \max(\|S_{k,+}\|_2, \|S_{k,-}\|_2)$, and $\|\mathcal{S}^{-1}\|_2$ via $\sup_k \|F_{\lambda_k}\|_2$ and $\sup_k \max(\|S_{k,+}^{-1}\|_2, \|S_{k,-}^{-1}\|_2)$. Thus the modal and stage factors are products of suprema over $k$,
  $$\left(\sup_k \|F_{\lambda_k}\|_2\right)\left(\sup_k \|F_{\lambda_k}^{-1}\|_2\right) \quad \text{and} \quad \left(\sup_k \max(\|S_{k,+}\|_2, \|S_{k,-}\|_2)\right)\left(\sup_k \max(\|S_{k,+}^{-1}\|_2, \|S_{k,-}^{-1}\|_2)\right),$$
  rather than ratios $\max_k \|S_{\theta_k}\| / \min_k \|S_{\theta_k}\|$. Whenever all $S_{\theta_k}$ coincide with a single non-unitary matrix $S_0$ ($\kappa_2(S_0) > 1$), the printed ratio $\max_k \|S_{\theta_k}\| / \min_k \|S_{\theta_k}\|$ collapses to $1$ while $\kappa_2(\mathcal{S}) = \kappa_2(S_0) > 1$.
- **Counterexample and formalization**:
  - Counterexample: [`exists_spd_pencil_printed_eigenbasis_bound_false`](Papers/arxiv_2609_34620/PreconditionedGMRES.lean) constructs an SPD diagonal spatial pencil ($\lambda \in \{1, 4\}$, $V = I_2$, $h_t = 1$, $A = \operatorname{diag}(1, 2)$, $\tilde{A} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$) where the printed right-hand side equals $1$ whereas every eigenbasis $\mathcal{S}$ of $\mathcal{P}^{-1}\mathcal{T}$ satisfies $1 < \kappa_2(\mathcal{S})$.
  - Repair: [`l2CondNumber_globalEigenbasisMatrix_le`](Papers/arxiv_2609_34620/PreconditionedGMRES.lean) and [`l2CondNumber_globalEigenbasisMatrix_conj_le`](Papers/arxiv_2609_34620/PreconditionedGMRES.lean) prove the valid product-of-suprema condition-number bounds.

### 6. Inverted $\sqrt{2}$ Prefactors in $\|F_{\theta_k}\|_2$ and $\|F_{\theta_k}^{-1}\|_2$ in Section 2 (`IRK_HyperbTAI.tex`, lines 404–409, preceding Eq. (20))

- **Compiled statement**: In the unnumbered display on lines 404–409 immediately preceding Eq. (20) (line 411), the preprint states
  $$\|F_{\theta_k}\|_2 = \frac{1}{\sqrt{2}\min\{1, |\sqrt{\lambda_k}|\}} \quad \text{and} \quad \|F_{\theta_k}^{-1}\|_2 = \sqrt{2}\max\{1, |\sqrt{\lambda_k}|\}.$$
- **Mathematical issue**: Since $F_{\lambda}^* F_{\lambda} = \operatorname{diag}(2, 2\|\lambda\|^{-1})$ and $(F_{\lambda}^{-1})^* F_{\lambda}^{-1} = \operatorname{diag}(\tfrac{1}{2}, \tfrac{1}{2}\|\lambda\|)$ for $\lambda \neq 0$, the exact Euclidean operator norms have the $\sqrt{2}$ prefactors interchanged:
  $$\|F_{\lambda}\|_2 = \frac{\sqrt{2}}{\min(1, \sqrt{\|\lambda\|})} \quad \text{and} \quad \|F_{\lambda}^{-1}\|_2 = \frac{1}{\sqrt{2}} \max(1, \sqrt{\|\lambda\|}).$$
  Their product cancels $\sqrt{2}$ and preserves the condition-number scaling inequality in Eq. (20) (line 411).
- **Counterexample and formalization**:
  - Counterexample: [`modeTransformTwo_opNorm_ne_printed_of_ne_zero`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean), [`modeTransformTwo_opNorm_ne_printed`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean), and [`exists_spd_pencil_modeTransformTwo_opNorm_ne_printed`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean) prove that both printed operator-norm formulas fail for every $\lambda \neq 0$ (and explicitly at $\lambda \in \{1, 4\}$).
  - Repair: [`l2_opNorm_modeTransformTwo`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean), [`l2_opNorm_inv_modeTransformTwo`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean), and [`l2CondNumber_modeTransformTwo`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean) establish the exact operator norms and spectral condition number of $F_\lambda$.

## Source & Attribution

- **Title**: *Spectral analysis of a class of IRK stage preconditioners for linear wave equations*
- **Author(s)**: Michal Outrata, Aman Rani
- **Copyright**: Copyright © 2026 Michal Outrata, Aman Rani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34620 (`arXiv:2609.34620v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2609_34620` across the modules under [`Papers/arxiv_2609_34620/`](Papers/arxiv_2609_34620/):

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_34620/StageSystem.lean`](Papers/arxiv_2609_34620/StageSystem.lean) | First-order block wave system $\begin{bmatrix} M & 0 \\ 0 & M \end{bmatrix} \dot{w} = \begin{bmatrix} 0 & M \\ -E & 0 \end{bmatrix} w$, Kronecker IRK stage matrix $\mathcal{T}$ and preconditioner $\mathcal{P}$, Butcher-reformulated equivalence, simultaneous diagonalization of $\{M, E\}$, modal permutation $\Pi$, $2 \times 2$ similarity $F_\lambda$, and parametric $s \times s$ matrices $T_\theta, P_\theta, X_\theta = P_\theta^{-1} T_\theta$. |
| [`Papers/arxiv_2609_34620/GMRESMinimax.lean`](Papers/arxiv_2609_34620/GMRESMinimax.lean) | Diagonalizable GMRES residual bounds via eigenbasis condition number $\kappa_2(\mathcal{S})$ and discrete polynomial minimax problem, compact-set minimax reduction to the topological frontier $\partial\Omega$, asymptotic convergence factor $\rho$, and disk-enclosure upper bounds. |
| [`Papers/arxiv_2609_34620/SpectralReduction.lean`](Papers/arxiv_2609_34620/SpectralReduction.lean) | Explicit similarity diagonalization of $2 \times 2$ wave blocks via $F_\lambda$, red-black block decoupling of $\tilde{Z}_\lambda$ into $Z_{\lambda,\pm}$, and global block similarity of $\mathcal{P}^{-1}\mathcal{T}$ to $\operatorname{diag}_k(X_{+\theta_k}, X_{-\theta_k})$ for invertible spatial pencils. |
| [`Papers/arxiv_2609_34620/SingularModeJordan.lean`](Papers/arxiv_2609_34620/SingularModeJordan.lean) | Characteristic polynomial and spectrum of $\mathcal{P}^{-1}\mathcal{T}$, complex-conjugate eigenpair symmetry $X_{\bar{\theta}_k} = \overline{X_{\theta_k}}$ for real pencils and real IRK matrices, Jordan normal form and exact eigenspace dimension $2s - \operatorname{rank}(\tilde{A} - A)$ for zero stiffness modes $\lambda_k = 0$, and non-diagonalizability of $\mathcal{P}^{-1}\mathcal{T}$ whenever $\tilde{A} \neq A$ and $0 \in \sigma(E)$. |
| [`Papers/arxiv_2609_34620/EigenbasisConditioning.lean`](Papers/arxiv_2609_34620/EigenbasisConditioning.lean) | Exact Euclidean operator norms $\Vert F_\lambda \Vert_2$ and $\Vert F_\lambda^{-1} \Vert_2$, spectral condition number $\kappa_2(F_\lambda)$, Kronecker and block-diagonal norm/conditioning identities, and the modal scaling bound $\mathrm{modalScalingFactor}(\lambda)$. |
| [`Papers/arxiv_2609_34620/PreconditionedGMRES.lean`](Papers/arxiv_2609_34620/PreconditionedGMRES.lean) | Global eigenbasis matrix $\mathcal{S}$ when each $X_{\pm\theta_k}$ is diagonalizable, sharp condition-number bounds $\kappa_2(\mathcal{S})$, preconditioned GMRES residual bounds over $\sigma(\mathcal{P}^{-1}\mathcal{T})$ and $\partial\Omega$, and Section 3 deflated regular-mode operator and conditioning bounds. |
| [`Papers/arxiv_2609_34620/DeflatedGMRES.lean`](Papers/arxiv_2609_34620/DeflatedGMRES.lean) | Zero-padded regular-mode embedding `regularModeLift` and Section 3 invariant-subspace deflated GMRES residual bound directly on the full mixed-spectrum operator $\mathcal{P}^{-1}\mathcal{T}$ with general spatial eigenvector matrix $V$. |
| [`Papers/arxiv_2609_34620/ParametricAsymptotics.lean`](Papers/arxiv_2609_34620/ParametricAsymptotics.lean) | Limit behavior of $T_\theta$, $P_\theta$, and $X_\theta$ as $\theta \to 0$ and $|\theta| \to \infty$, invertibility and uniform boundedness of $X_{\mathrm{i}\eta}$ along the imaginary axis $\eta \in \mathbb{R}$, and concrete $2$-stage Gauss–Legendre wave instantiations (block-diagonal, lower-diagonal, and TAI preconditioners on $1$D Dirichlet and Neumann wave discretizations). |

## Scope

- **Scope**: All mathematical definitions, spectral reductions, Jordan-block structure theorems, eigenbasis conditioning bounds, preconditioned GMRES convergence estimates, asymptotic limits, and concrete $2$-stage Gauss–Legendre wave models in `arXiv:2609.34620v1` are formalized. Empirical numerical experiments and timing plots comparing external benchmark runs are outside the scope of formal theorem proving.
- **Formalization notes**: Six minor sign/factor discrepancies in Section 2 of the compiled preprint (`IRK_HyperbTAI.tex`), together with Lean 4 counterexamples and amended theorems, are documented in `## Formalization Notes`.
