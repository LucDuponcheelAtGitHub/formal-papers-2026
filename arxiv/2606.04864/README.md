# An algebraic multiscale preconditioner for large sparse SPD matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, and convergence theorems of:

> Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD matrices*, `arXiv:2606.04864v1` (staged 2026-06-03).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yingjie Zhou, Shubin Fu, and Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD matrices* (`arXiv:2606.04864v1`, staged `2026-06-03`).

### 1. Omitted M-Matrix Sign Hypotheses in Section 4, Lemma 3 and Theorem 4

- **Source location**: `main-text.tex`, Section 4, Lemma 3 (`main-text.tex:540–593`) and Theorem 4 (`main-text.tex:596–654`).
- **Note**: Lemma 3 is stated in the paper for an arbitrary vector $x \in \mathbb{R}^n$ and global matrix $\mathsf{A}$ without explicitly listing sign conditions on the entries of $\mathsf{A}$:
  $$\sum_{i=1}^{N} \|x_i\|_{\widehat{\mathsf{A}}_i}^2 \le \|x\|_{\mathsf{A}}^2.$$
  However, in the proof (`main-text.tex:557, 575–577`), the authors invoke nonpositive off-diagonal entries ($-\mathsf{A}_{jk} \ge 0$ for $j \ne k$) and nonnegative row sums ($\sum_{k=1}^n \mathsf{A}_{jk} \ge 0$), which hold for stiffness matrices arising from lowest-order two-point / $P_1$ discretizations (M-matrices) but do **not** follow from symmetric positive definiteness of an elliptic Galerkin stiffness matrix alone. The coarse-space approximation bound (`Papers/arxiv_2606_04864/CoarseSpace.lean`, `exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le`) and Theorem 4 (`Papers/arxiv_2606_04864/Convergence.lean`, `twoLevel_multiscale_convergence`, `twoLevel_multiscale_convergence_minEigenvalue`, `twoLevel_multiscale_convergence_dampedJacobi`) inherit these two hypotheses (`hoff` and `hrow`).
- **Counterexamples (`Papers/arxiv_2606_04864/Errata.lean`)**:
  1. `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_counterexample` constructs a linearly independent four-element polynomial basis on $[0, 1]$ vanishing at $t = 1$ (internally `negRowSumBasis`, tested at $x = (1, 0, 0, 0)^{\intercal}$ to establish `∃ x`) whose $1\mathrm{D}$ elliptic diffusion Galerkin stiffness matrix $\mathsf{A}$ is symmetric positive definite with nonpositive off-diagonal entries, positive semidefinite local Neumann matrices $\widehat{\mathsf{A}}_i$, and positive definite local weight matrices $\mathsf{S}_i$, yet has a negative row sum and violates Lemma 3.
  2. `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_counterexample` constructs a linearly independent four-element polynomial basis on $[0, 1]$ vanishing at $t = 1$ (internally `posOffDiagBasis` with strictly positive row sums, proving `∀ j, 0 ≤ ∑ k, A j k`, and tested at $x = (1, 0, -1, 0)^{\intercal}$ to establish `∃ x`) whose Galerkin stiffness matrix $\mathsf{A}$ is symmetric positive definite with nonnegative row sums, positive semidefinite local Neumann matrices $\widehat{\mathsf{A}}_i$, and positive definite local weight matrices $\mathsf{S}_i$, yet has positive cut off-diagonal entries and violates Lemma 3.
  3. `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_thmConvergence_counterexample` and `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_thmConvergence_counterexample` verify on the same two $1\mathrm{D}$ elliptic Galerkin stiffness matrices (with internal coarse-mode count $m = (1, 1)$ and $\mu_c = 2$ establishing `∃ m` and `0 < μ_c`) and the canonical damped $\mathsf{S}$-Jacobi smoother that omitting either `hrow` or `hoff` also falsifies Theorem 4 (`main-text.tex:596–608`): since $0 < \mu_c < C \le \Lambda$, dividing by $C \le \Lambda$ yields $\|E\|_{\mathsf{A}}^2 > 1 - \mu_c / \Lambda \ge 1 - \mu_c / C$.
- **Amended formalization (`Papers/arxiv_2606_04864/DomainDecomp.lean`, `CoarseSpace.lean`, `Convergence.lean`)**:
  - `Papers.arxiv_2606_04864.energyQuad_eq_sum_localNeumann_add_rowSum_add_cut` proves the exact algebraic identity for every symmetric matrix $\mathsf{A}$.
  - `Papers.arxiv_2606_04864.sum_energyQuad_localNeumannMatrix_le` and `Papers.arxiv_2606_04864.exists_subdomain_decomp_localNeumann_le` formalize Lemma 3 with explicit nonpositive off-diagonal (`hoff : ∀ j k, j ≠ k → A j k ≤ 0`) and nonnegative row-sum (`hrow : ∀ j, 0 ≤ ∑ k, A j k`) hypotheses, which are propagated to `exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le`, `twoLevel_multiscale_convergence`, `twoLevel_multiscale_convergence_minEigenvalue`, and `twoLevel_multiscale_convergence_dampedJacobi`.

### 2. Non-Degeneracy Guards for Excluded Local Modes, Local Weights, and Dimension (`hact`, `0 < μ_c`, `hs`, `[Nonempty I]`)

- **Source location**: `main-text.tex`, Section 4, Theorem 1 (`main-text.tex:459–504`) and Theorem 4 (`main-text.tex:596–654`), plus Section 3.2 (`main-text.tex:509, 611, 696, 918`).
- **Note**: Theorem 4 defines $\mu_c := \min_{1 \le i \le N} \lambda_{m_i+1}^{(i)}$, where $\lambda_{m_i+1}^{(i)}$ is "the first local eigenvalue not included in the coarse space on $\Omega_i$" (`main-text.tex:599–602`), and its corollary (`main-text.tex:653–654`) deduces a finite condition-number bound $\kappa(\mathsf{P}_{\mathrm{TL}}^{-1}\mathsf{A}) \le C / \mu_c$. In 0-based indexing, `twoLevel_multiscale_convergence`, `twoLevel_multiscale_convergence_minEigenvalue`, and `twoLevel_multiscale_convergence_dampedJacobi` explicitly include the active-subdomain guard `hact : ∃ i₀ : ι, m i₀ < (Ω i₀).card` (ensuring the set of excluded eigenvalues is nonempty, preventing vacuous `hμ` or `sInf ∅ = 0`, and implying `Nonempty I`), `0 < μ_c` (guarding division by $\mu_c$ in $C / \mu_c$, discharged on connected subdomains with $m_i \ge 1$ by `coarseMinExcludedEigenvalue_pos_of_connected`), and the positive-definite local weight guard `hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef` (implicitly required by $\mathsf{S}_i^{-1/2}$ and $\|\cdot\|_{\mathsf{S}_i}$ in `main-text.tex:509, 611, 696, 918`, ruling out singleton subdomains and subdomain-isolated vertices). Theorem 1 (`Papers/arxiv_2606_04864/Conditioning.lean`, `precondCondNumber_le_of_energyOpNorm_le` and `exists_pos_scale_energyOpNorm_eq`) assumes `[Nonempty I]` so matrix dimension $n \ge 1$ and $\lambda_{\min}, \lambda_{\max}$ are defined.

## Source & Attribution

- **Title**: *An algebraic multiscale preconditioner for large sparse SPD matrices*
- **Author(s)**: Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung
- **Copyright**: Copyright © 2026 Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04864 (`arXiv:2606.04864v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, intermediate lemmas, and main theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered mathematical content**:
  - **Sections 1 & 2 (Eq. (1) `main-text.tex:160–162`, Eq. (2) `main-text.tex:247–249`)**: SPD linear systems $\mathsf{A}\mathsf{u} = \mathsf{f}$, quadratic energy minimization, Hilbert-space Lax–Milgram elliptic variational problems, Galerkin stiffness matrices, Galerkin orthogonality, Céa's lemma, and heterogeneous steady-state diffusion bilinear forms with contrast sandwich bounds.
  - **Section 3 (Sections 3.1–3.2, Eq. (4) `main-text.tex:414–417`)**: Non-overlapping subdomain partitions $\{\Omega_i\}_{i=1}^N$, Boolean restriction operators $\mathsf{R}_i$, local Neumann zero-row-sum matrices $\widehat{\mathsf{A}}_i$, diagonal local and global weight matrices $\mathsf{S}_i$ and $\mathsf{S}$, sorted local generalized eigenpairs, multiscale prolongation $\mathsf{R}_0^{\intercal}$, restriction $\mathsf{R}_0$, Galerkin coarse system matrix $\mathsf{A}_0 = \mathsf{R}_0 \mathsf{A} \mathsf{R}_0^{\intercal}$, and Moore–Penrose pseudoinverse coarse preconditioner $\mathsf{R}_0^{\intercal} \mathsf{A}_0^{\dagger} \mathsf{R}_0$.
  - **Section 4 (Theorem 1 `main-text.tex:459–504`, Lemma 2 `main-text.tex:512–538`, Lemma 3 `main-text.tex:540–593`, Theorem 4 `main-text.tex:596–654`)**: Equivalence between $\|\mathsf{I} - \mathsf{P}^{-1}\mathsf{A}\|_{\mathsf{A}} \le \delta < 1$ and $\kappa(\mathsf{P}^{-1}\mathsf{A}) \le \frac{1+\delta}{1-\delta}$ (plus optimal positive scaling), block-diagonal $\mathsf{S}$-norm additivity, local-to-global Neumann energy decomposition (with the explicit Z-matrix / nonnegative-row-sum hypotheses required in the proof of Lemma 3; see `## Formalization Notes`), exact Xu–Zikatanov two-level error propagation identity, canonical damped $\mathsf{S}$-Jacobi smoother bounds, main two-level convergence bound $\|E\|_{\mathsf{A}}^2 \le 1 - \mu_c / C$, combined condition number bound $\kappa(\mathsf{P}_{\mathrm{TL}}^{-1}\mathsf{A}) \le C / \mu_c$, and strict positivity $0 < \mu_c$ on connected subdomains.
  - **Section 5 (Eq. (4) GHEP-to-HEP reduction `main-text.tex:912–922` & Darcy flow `main-text.tex:656–678`)**: Mixed saddle-point velocity elimination $\mathsf{A} = \mathsf{B}\mathsf{M}^{-1}\mathsf{B}^{\intercal}$, two-point Darcy conductance M-matrices, and the symmetric rescaling $\mathsf{S}_i^{-1/2}\widehat{\mathsf{A}}_i\mathsf{S}_i^{-1/2}\mathsf{z} = \lambda\mathsf{z}$ with $\boldsymbol{\psi} = \mathsf{S}_i^{-1/2}\mathsf{z}$.
- **Empirical measurements outside theorem scope**: The MPI/METIS/SLEPc/SUPERLU_DIST parallel scaling timings, iteration counts, and parameter trade-off tables in Section 5 (`Tables 1–4` and `Figures 2–5`) report empirical HPC measurements rather than mathematical theorems.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`VariationalModel.lean`](Papers/arxiv_2606_04864/VariationalModel.lean) | SPD linear systems, Lax–Milgram variational problem, Galerkin discretization, heterogeneous diffusion, mixed velocity elimination, and Darcy conductance M-matrices. |
| [`DomainDecomp.lean`](Papers/arxiv_2606_04864/DomainDecomp.lean) | Non-overlapping subdomain partitions, local Neumann operators $\widehat{\mathsf{A}}_i$, diagonal weight matrices $\mathsf{S}_i$ and $\mathsf{S}$, Lemma 2, and amended Lemma 3. |
| [`CoarseSpace.lean`](Papers/arxiv_2606_04864/CoarseSpace.lean) | $\mathsf{S}_i^{-1/2}$ GHEP-to-HEP equivalence, sorted local spectral basis, multiscale prolongation $\mathsf{R}_0^{\intercal}$, pseudoinverse coarse solver, and coarse approximation bound. |
| [`Conditioning.lean`](Papers/arxiv_2606_04864/Conditioning.lean) | $\mathsf{A}$-energy operator norm, $\mathsf{A}$-adjoints, Theorem 1 condition-number bound $\frac{1+\delta}{1-\delta}$, and optimal scaling. |
| [`TwoLevelConvergence.lean`](Papers/arxiv_2606_04864/TwoLevelConvergence.lean) | Symmetrized smoothers, Moore–Penrose $\mathsf{A}$-Ritz projector, exact Xu–Zikatanov two-level identity, and weighted $\mathsf{S}$-metric convergence bounds. |
| [`Convergence.lean`](Papers/arxiv_2606_04864/Convergence.lean) | Canonical damped $\mathsf{S}$-Jacobi smoother, Theorem 4, connected-subdomain positivity of $\mu_c$, and high-contrast Darcy non-vacuity witnesses. |
| [`Errata.lean`](Papers/arxiv_2606_04864/Errata.lean) | Compiling 1D elliptic Galerkin counterexamples to the unguarded statements of Lemma 3 and Theorem 4. |
