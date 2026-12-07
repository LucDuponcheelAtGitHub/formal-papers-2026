# A Sketched Generalized Krylov Subspace Method for Large-Scale Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithmic recurrences, structured
regularization operators, and theoretical propositions from Davide Palitta and Mirjeta Pasha,
*A Sketched Generalized Krylov Subspace Method for Large-Scale Regularization* (`arXiv:2606.18073v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Davide Palitta and Mirjeta Pasha, *A Sketched Generalized Krylov Subspace Method for Large-Scale Regularization* (`arXiv:2606.18073v1`, `Current_GKSpreprint.tex`).

### 1. Subspace Embedding Domain and Quasi-Optimality Constant in Proposition 2

- **Source location**: Section 3.1, Proposition 2, `Current_GKSpreprint.tex`, lines 699–725 (`arXiv:2606.18073v1`).
- **Note**: Proposition 2 assumes that $\mathbf{S}_A$ is an $\varepsilon_A$-subspace embedding of $\operatorname{range}(\mathbf{A}\mathbf{W}_k)$ and $\mathbf{S}_L$ is an $\varepsilon_L$-subspace embedding of $\operatorname{range}(\mathbf{L}\mathbf{W}_k)$, and concludes that
  $$\|\mathbf{A}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}} - \mathbf{b}\|_2^2 + \lambda\|\mathbf{L}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}}\|_2^2 \le \frac{1+\gamma}{1-\theta}\left(\|\mathbf{A}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}_0} - \mathbf{b}\|_2^2 + \lambda\|\mathbf{L}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}_0}\|_2^2\right),$$
  where $\theta = \min\{\varepsilon_A, \varepsilon_L\}$ and $\gamma = \max\{\varepsilon_A, \varepsilon_L\}$. Two discrepancies occur in the derivation (lines 710–718):
  1. Lines 710 and 718 apply the two-sided subspace-embedding norm equivalence $(1 - \varepsilon_A)\|\mathbf{x}\|_2^2 \le \|\mathbf{S}_A\mathbf{x}\|_2^2 \le (1 + \varepsilon_A)\|\mathbf{x}\|_2^2$ to the residual vectors $\mathbf{A}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}} - \mathbf{b}$ and $\mathbf{A}\mathbf{W}_k\mathbf{y}_k^{\mathrm{sGKS}_0} - \mathbf{b}$, which lie in $\operatorname{range}(\mathbf{A}\mathbf{W}_k) + \operatorname{span}\{\mathbf{b}\}$ rather than $\operatorname{range}(\mathbf{A}\mathbf{W}_k)$ whenever $\mathbf{b} \notin \operatorname{range}(\mathbf{A}\mathbf{W}_k)$. When $\mathbf{b} \notin \operatorname{range}(\mathbf{A}\mathbf{W}_k)$, the inequality can fail even for exact $0$-subspace embeddings ($\varepsilon_A = \varepsilon_L = 0$).
  2. Line 711 upper-bounds $1/(1 - \varepsilon_A)$ and $1/(1 - \varepsilon_L)$ by $1/(1 - \theta)$ rather than $1/(1 - \gamma)$. Since $\theta \le \varepsilon_A, \varepsilon_L \le \gamma < 1$, we have $1 - \gamma \le 1 - \varepsilon_A, 1 - \varepsilon_L \le 1 - \theta$, so the valid upper bound is $1/(1 - \gamma)$ and the quasi-optimality constant is $(1 + \gamma)/(1 - \gamma)$ (which agrees with $(1 + \gamma)/(1 - \theta)$ whenever $\varepsilon_A = \varepsilon_L$).
- **Counterexample (`Papers/arxiv-2606.18073/TomographyOperators.lean`)**:
  `Papers.arxiv_2606_18073.prop_res_sketching_requires_rhs_in_subspace` constructs
  $$\mathbf{A} = \begin{bmatrix} 1 \\ 0 \end{bmatrix}, \quad \mathbf{W}_k = [1], \quad \mathbf{b} = \begin{bmatrix} 0 \\ 10 \end{bmatrix}, \quad \mathbf{L} = [0], \quad \lambda = 1, \quad \mathbf{S}_A = \begin{bmatrix} 1 & 100 \end{bmatrix}, \quad \mathbf{S}_L = [1].$$
  Here $\mathbf{S}_A$ is an exact $0$-subspace embedding of $\operatorname{range}(\mathbf{A}\mathbf{W}_k) = \operatorname{span}\{(1, 0)^\top\}$ and $\mathbf{S}_L$ is an exact $0$-subspace embedding of $\operatorname{range}(\mathbf{L}\mathbf{W}_k) = \{0\}$, so $\theta = \gamma = 0$ and $(1+\gamma)/(1-\theta) = 1$. Yet $\mathbf{y}_k^{\mathrm{sGKS}} = [1000]$ yields unsketched objective $1{,}000{,}100$, whereas $\mathbf{y}_k^{\mathrm{sGKS}_0} = [0]$ yields $100 < 1{,}000{,}100$.
- **Amended formalization (`Papers/arxiv-2606.18073/SketchedGKS.lean`)**:
  `Papers.arxiv_2606_18073.prop_res_sketching` and `Papers.arxiv_2606_18073.prop_res_sketching_minimizer` assume that $\mathbf{S}_A$ is an $\varepsilon_A$-subspace embedding of $\operatorname{range}(\mathbf{A}\mathbf{W}_k) \sqcup (\mathbb{R} \cdot \mathbf{b})$ with $0 \le \varepsilon_A < 1$ and $\mathbf{S}_L$ is an $\varepsilon_L$-subspace embedding of $\operatorname{range}(\mathbf{L}\mathbf{W}_k)$ with $0 \le \varepsilon_L < 1$, and establish the quasi-optimality constant $(1+\gamma)/(1-\gamma)$ with $\gamma = \max\{\varepsilon_A, \varepsilon_L\}$.

### 2. Minor Dimension & Notation Typographical Slips

- **Row/column dimension in Section 3 (`Current_GKSpreprint.tex`, line 589)**: The text writes $\mathbf{S}_A \in \mathbb{R}^{s_A \times n}$ when sketching $\operatorname{range}(\mathbf{A}\mathbf{W}_k) \subseteq \mathbb{R}^m$ for $\mathbf{A} \in \mathbb{R}^{m \times n}$. In `Papers/arxiv-2606.18073/SketchedGKS.lean`, $\mathbf{S}_A$ is typed as `Matrix s_A m ℝ`.
- **Omitted $\mathbf{L}$ factor in sketched normal equations (`Current_GKSpreprint.tex`, line 680)**: The second term of the normal equations for Eq. (15) is printed as $\lambda\mathbf{W}_k^\top\mathbf{L}^\top\mathbf{S}_L^\top\mathbf{S}_L\mathbf{W}_k\mathbf{y}$ without $\mathbf{L}$ before $\mathbf{W}_k\mathbf{y}$. `Papers.arxiv_2606_18073.sketchedGradDirection` and `Papers.arxiv_2606_18073.isMinOn_sketchedProjectedTikhonovVal_iff_normal` include the full $\mathbf{L}\mathbf{W}_k\mathbf{y}$ factor.

## Source & Attribution

- **Title**: *A Sketched Generalized Krylov Subspace Method for Large-Scale Regularization*
- **Author(s)**: Davide Palitta, Mirjeta Pasha
- **Copyright**: Copyright © 2026 Davide Palitta, Mirjeta Pasha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18073 (`arXiv:2606.18073v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**:
  - General-form Tikhonov variational formulation, stacked least-squares reformulation, half-gradient normal equations, and closed-form minimizer characterization (Section 1 & Section 2.1).
  - Thin QR compression of the projected Tikhonov subproblem, orthogonal complement projector `P_k = I - V_k V_kᵀ` idempotence, exact-arithmetic gradient orthogonality `V_kᵀ r_{k+1} = 0`, MGS reorthogonalization loss ratio, incremental rank-1 thin QR column-append updates, cheap stopping criterion `‖x_{k+1} - x_k‖₂ = ‖y_{k+1} - [y_k; 0]‖₂`, and exact-arithmetic GKS column orthonormality (Section 2.1, Algorithm 1).
  - Deterministic `ε`-subspace embedding distortion bounds, `Sᵀ S`-induced inner product positivity, and Subsampled Randomized Trigonometric Transform (SRTT) tight-frame row orthonormality (Section 2.2, Definition 1).
  - Sketched GKS (sGKS) projected Tikhonov objective, sketched QR compression, sketched normal equations, gradient subspace containment, **Proposition 1** (`prop_equivalent_gks_sgksUnsketched`: exact-arithmetic equivalence between GKS and unsketched `sGKS₀`), and **Proposition 2** (`prop_res_sketching` and `prop_res_sketching_minimizer`: quasi-optimality of the sketched Tikhonov objective, repaired to include the right-hand side `b` in the embedded subspace; see `## Formalization Notes`) (Section 3 & Section 3.1, Algorithm 2).
  - 1D first-difference and 2D Kronecker-sum spatial gradient regularization operators, dynamic CT block-diagonal forward operator and 3D space-time regularization operator, exact constant-array kernel characterizations, reconstruction quality diagnostics (`noiseLevel`, `relativeChange`, `relativeReconError`), and non-vacuity / sharpness witnesses (Section 4).
- **Out of scope**: Floating-point round-off heuristics, empirical runtime benchmarks in MATLAB (`IRtools` / `AIR Tools II`), and probabilistic concentration bounds cited from external randomized numerical linear algebra literature.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Section 2.1 (Algorithm 1) | `Papers/arxiv-2606.18073/TikhonovGKS.lean` | `tikhonovVal`, `gradTikhonov`, `tikhonovMinimizer`, `IsThinQR`, `projected_tikhonovVal_eq_qr`, `orthoProjCompl`, `isThinQR_rankOneUpdate`, `norm_appendCol_sub_eq`, `gksBasis`, `gksBasis_isUnitaryCols_and_grad_orth` |
| Section 2.2 (Definition 1) | `Papers/arxiv-2606.18073/Sketching.lean` | `sketchedInner`, `sketchedNormSq`, `subspaceEmbedding_norm_sq_bounds`, `subspaceEmbedding_inner_distortion`, `sketchedInner_posDef_on_subspace`, `srttMatrix`, `srttMatrix_mul_transpose` |
| Section 3 (Algorithm 2), Section 3.1 (Propositions 1 & 2) | `Papers/arxiv-2606.18073/SketchedGKS.lean` | `sketchedProjectedTikhonovVal`, `sketchedProjectedTikhonovVal_eq_qr`, `sketchedGradDirection`, `sgksUnsketchedBasis`, `prop_equivalent_gks_sgksUnsketched`, `prop_res_sketching`, `prop_res_sketching_minimizer` |
| Section 4, Section 3.1 (Proposition 2 witness) | `Papers/arxiv-2606.18073/TomographyOperators.lean` | `firstDiffMatrix`, `spatialGradient2D`, `hasJointTrivialKernel_spatialGradient2D`, `dynamicForwardOp`, `spaceTimeGradient3D`, `noiseLevel`, `relativeChange`, `relativeReconError`, `exists_hasJointTrivialKernel_spatialGradient2D_two_by_two`, `prop_res_sketching_requires_rhs_in_subspace` |
| Umbrella export | `Papers/arxiv-2606.18073.lean` | Re-exports all four modules in `namespace Papers.arxiv_2606_18073` |
