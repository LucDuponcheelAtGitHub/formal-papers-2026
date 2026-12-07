# Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery for 3D Quasiperiodic Maxwell's Eigenproblems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems in Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin, and Xing-Long Lyu, *Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery for 3D Quasiperiodic Maxwell's Eigenproblems* (`arXiv:2609.06965`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all mathematical definitions, algebraic identities, spectral reductions, conditioning estimates, perturbation bounds, Yee-grid reconstruction error bounds, and local weighted Rayleigh quotient (LWRQ) theorems in Sections 2–5 of `arXiv:2609.06965` (Section 6 consists of numerical experiments and plots):

1. **6D Projection Formulation & Bloch–Fourier Discretization (`ProjectionGrid.lean`, `DiscreteMaxwell.lean`)**:
   - Full-column-rank projection $P \in \mathbb{R}^{6 \times 3}$, physical-to-6D slice $\mathbf{x} = P\mathbf{r}$, torus periodicity, rational independence of frequency generators, and uniform symmetric positive definiteness of $\mathcal{E}(\mathbf{x})$.
   - Projected gradient $\nabla_P = P^{\mathsf{T}} \nabla_{\mathbf{x}}$, projected curl $\nabla_P \times \cdot$, chain-rule identities along $\mathbf{x} = P\mathbf{r}$, and Bloch-shifted operator $\nabla_{P,\mathbf{k}} = \nabla_P + \imath\mathbf{q}$.
   - Reciprocal Fourier mode grid $\mathcal{J}_v$ of size $N_F = (2N)^6$, effective wave vectors $\mathbf{q}_{\boldsymbol{\xi}} = P^{\mathsf{T}}(\mathbf{k} + \boldsymbol{\xi})$, skew-symmetric curl symbols $Q_{\boldsymbol{\xi}}$, and unitarity of the normalized 6D discrete Fourier transform $\mathscr{F}_N$.
   - Discrete stiffness matrix $K = Q^* Q$, discrete gradient $G$, curl $Q$, and divergence $D = G^*$, positive definiteness of the pseudospectral mass matrix $M$, exactness identities $QG = 0$ (`discreteCurl_mul_discreteGrad`), $DQ^* = 0$ (`discreteDiv_mul_conjTranspose_discreteCurl`), $\ker(K) = \operatorname{range}(G)$ (`ker_stiffnessMatrix_eq_range_discreteGrad`), and **Theorem 2.1** (`thm_discrete_divergence_free`: $DM\mathbf{U} = G^* M\mathbf{U} = 0$ for every nonzero eigenpair $(\widetilde{\lambda}, \mathbf{U})$).

2. **Null-Space-Free Longitudinal–Transverse Reduction (`NullSpaceFree.lean`)**:
   - Standing non-parallelism hypothesis of **Remark 3.1** (`NonParallelAllOnes`: no $\mathbf{q}_{\boldsymbol{\xi}}$ is parallel to $\mathbf{t} = (1, 1, 1)^{\mathsf{T}}$) and strict positivity of $Q_q$, $3Q_q - Q_p$, and $3Q_q^2 - Q_q Q_p$.
   - Explicit orthonormal longitudinal basis $\mathbf{U}_0 = G Q_q^{-1/2}$ and orthonormal transverse bases $\mathbf{U}_1, \mathbf{U}_2, \mathbf{U}_r = [\mathbf{U}_1, \mathbf{U}_2]$.
   - **Theorem 3.2** (`thm_null_space_free_basis`): $[\mathbf{U}_0, \mathbf{U}_1, \mathbf{U}_2]$ is unitary, $Q_r = \operatorname{diag}(Q_q, Q_q) > 0$, $K = \mathbf{U}_r Q_r \mathbf{U}_r^*$, and $\operatorname{range}(\mathbf{U}_r) = \operatorname{range}(K) = \ker(G^*)$.
   - Positive definiteness of the reduced operator $K_r = Q_r^{1/2} \mathbf{U}_r^* M^{-1} \mathbf{U}_r Q_r^{1/2}$ and exact bijection between positive eigenpairs of $K\mathbf{U} = \widetilde{\lambda}M\mathbf{U}$ and eigenpairs of $K_r \mathbf{v} = \widetilde{\lambda}\mathbf{v}$ (`gevp_pos_eigenpair_iff_reduced_eigenpair`).

3. **Inverse Lanczos Method with Orthogonalized Inner Solves (`InverseLanczos.lean`)**:
   - Existence of a modewise row permutation making the top $2N_F \times 2N_F$ block $V_1$ of $V = \mathbf{U}_r Q_r^{1/2}$ invertible (`exists_modewise_perm_top_block_isUnit`), Schur weight $W = V_1^{-*} V_2^*$, positive definiteness of $S_M = M_2 - M_3^* W - W^* M_3 + W^* M_1 W$, and exact explicit inverse formula (`reducedStiffnessMatrix_inv_eq_explicit`).
   - Orthogonalized inner system with upper-triangular Cholesky factor $R_H$ ($R_H^* R_H = I + W^* W$), $\widetilde{Q} = [-W; I] R_H^{-1}$ satisfying $\widetilde{Q}^* \widetilde{Q} = I$, compressed mass matrix $\widehat{M} = \widetilde{Q}^* M \widetilde{Q}$, and $K_r^{-1} = V_1^{-1} M_1 V_1^{-*} - B_r \widehat{M}^{-1} B_r^*$ (`reducedStiffnessMatrix_inv_eq_orthogonalized`).
   - **Theorem 4.1** (`thm_condition_number_Mhat`): eigenvalue interlacing $\varepsilon_{\min,N} = \lambda_{\min}(M) \le \lambda_{\min}(\widehat{M}) \le \lambda_{\max}(\widehat{M}) \le \lambda_{\max}(M) = \varepsilon_{\max,N}$ and condition-number bounds $\kappa_2(\widehat{M}) \le \kappa_2(M) = \varepsilon_{\max,N}/\varepsilon_{\min,N} \le \varepsilon_{\max}/\varepsilon_{\min}$.
   - Inexact CG perturbation bounds, **Theorem 4.2** (`thm_inverse_lanczos_ritz_bound`: $\|K_r^{-1}\mathbf{v} - \theta\mathbf{v}\|_2 \le r_m^{\mathrm{Lan}} + \|C_m\mathbf{s}\|_2 + \sqrt{m}\,\eta$), and **Algorithm 1** (`alg_inverse_lanczos_recovery`).

4. **Physical-Space Yee Reconstruction & Local Rayleigh Quotient Analysis (`YeeReconstruction.lean`, `LocalRayleighQuotient.lean`)**:
   - Staggered 3D Yee grid points $\mathbf{r}_{\boldsymbol{\zeta}}^{(\ell)}$, forward/adjoint difference operators with discrete integration by parts, discrete curl-curl $\mathcal{A} = \mathcal{C}^\sharp \mathcal{C}$, sampling boxes $\Omega_n$ and $\Omega_n^+$, and cropped operators $\widehat{A}$ and $\widehat{B}$.
   - Direct Yee reconstruction, multi-center Taylor expansion, multi-index cardinality $L_p = \binom{p+3}{3}$, and Taylor reconstruction error bound (`taylorYeeField_error_le`).
   - Cropped global Rayleigh quotient $R_{\Omega_n}(\widehat{\mathbf{u}})$, normalized Gaussian partition-of-unity weights, local weighted Rayleigh quotients $\rho_{\boldsymbol{\zeta}}$, **Theorem 5.1** (`thm_weighted_local_RQ_to_global_RQ`: $\widehat{\lambda}_{\mathrm{LWRQ}} = R_{\Omega_n}(\widehat{\mathbf{u}})$), **Theorem 5.2** (`thm_weighted_local_RQ_smoothness`), **Theorem 5.3** (`thm_error_bound_weighted_LRQ`), **Remark 5.4** (`remark_Taylor_error_in_residual`), and **Algorithm 2** (`alg_physical_reconstruction_LWRQ`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2609_06965/ProjectionGrid.lean` | 6D projection operators, Bloch gradient, reciprocal Fourier grid, and 6D DFT unitarity |
| `Papers/arxiv_2609_06965/DiscreteMaxwell.lean` | Discrete Maxwell operators `K, G, Q, D`, pseudospectral mass `M`, and Theorem 2.1 |
| `Papers/arxiv_2609_06965/NullSpaceFree.lean` | Longitudinal/transverse orthonormal bases, Theorem 3.2, and reduced EVP equivalence |
| `Papers/arxiv_2609_06965/InverseLanczos.lean` | Explicit inverse `K_r⁻¹`, orthogonalized inner system `M̂`, Theorems 4.1–4.2, and Algorithm 1 |
| `Papers/arxiv_2609_06965/YeeReconstruction.lean` | Staggered Yee operators, cropped windows `Ω_n, Ω_n^+`, and multi-center Taylor error bound |
| `Papers/arxiv_2609_06965/LocalRayleighQuotient.lean` | Partition-of-unity LWRQs, Theorems 5.1–5.3, Remark 5.4, and Algorithm 2 |

## Formalization Notes

All definitions, algebraic identities, spectral reductions, conditioning estimates, perturbation bounds, Yee-grid reconstruction bounds, and local weighted Rayleigh quotient (LWRQ) theorems in Sections 2–5 of `arXiv:2609.06965` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no mathematical divergences (Section 6 consists of numerical experiments and plots). In `InverseLanczos.lean`, `exists_factor_one_add_conjTranspose_mul_self` establishes existence and uniqueness of the upper-triangular Cholesky factor $R_H$ with positive real diagonal satisfying $R_H^* R_H = I + W^* W$, while the downstream orthogonalized identities (`orthoSchurBasis_conjTranspose_mul_self`, `compressedMass_posDef`, `reducedStiffnessMatrix_inv_eq_orthogonalized`) apply uniformly to any nonsingular factor $R_H$ satisfying $R_H^* R_H = I + W^* W$.

## Source & Attribution

- **Title**: *Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery for 3D Quasiperiodic Maxwell's Eigenproblems*
- **Author(s)**: Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin, Xing-Long Lyu
- **Copyright**: Copyright © 2026 Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin, Xing-Long Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06965 (`arXiv:2609.06965v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
