# Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear Eigenvector Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2611.22819v1** (`Papers.arxiv_2611_22819`).

## Formalization Notes

1. **Section 4.3, Equation (`eq:spcanepvder`, `local_acceleration_uiNEPv.tex:2734-2741`, `arXiv:2611.22819v1`) — Statement Discrepancy in Sparse PCA Fréchet Derivative**

   - **Compiled source text**: In Section 4.3, the Sparse PCA NEPv (`eq:spcanepv`) defines the smooth Hamiltonian for $X \in \mathbb{R}^{n,k}$, symmetric positive semidefinite $A \in \mathbb{R}^{n,n}$, $\alpha \ge 0$, and smoothing parameter $\varepsilon > 0$ as
     $$H_\varepsilon(X) := -2A + \alpha \cdot \mathrm{Diag}\!\left((\mathrm{diag}(XX^T) + \varepsilon^2 \mathbf{1}_n)^{-1/2}\right),$$
     with unitary-invariant parameterization (`eq:spcanepvuip`) $\rho(X) := (\mathrm{diag}(XX^T) + \varepsilon^2 \mathbf{1}_n)^{1/2} \in \mathbb{R}^n$.
     The displayed Fréchet derivative in `eq:spcanepvder` writes
     $$\mathbf{D}H_\varepsilon(X)[E] = -\alpha\,\mathrm{Diag}\!\left((\mathrm{diag}(X) + \varepsilon^2 \mathbf{1}_n)^{-3/2} \circledast \mathrm{diag}(EX^T)\right).$$
   - **Note**: The argument inside the $(-3/2)$-power prints $\mathrm{diag}(X)$ instead of $\mathrm{diag}(XX^T)$. When $k \neq n$, $\mathrm{diag}(X)$ does not match the row-norm-squared vector in $\mathbb{R}^n$; even when $k = n$ and $X \in \mathbb{R}^{n,n}$ has orthonormal columns, $\mathrm{diag}(X)$ generally differs from $\mathrm{diag}(XX^T) = \mathbf{1}_n$, so the displayed formula does not equal the true Fréchet derivative $\mathbf{D}H_\varepsilon(X)[E]$. Applying the chain rule to $t \mapsto (t + \varepsilon^2)^{-1/2}$ on $t_i(X) = (XX^T)_{ii}$ with $\mathbf{D}((XX^T)_{ii})[E] = 2(EX^T)_{ii}$ gives
     $$\mathbf{D}H_\varepsilon(X)[E] = -\alpha\,\mathrm{Diag}\!\left((\mathrm{diag}(XX^T) + \varepsilon^2 \mathbf{1}_n)^{-3/2} \circledast \mathrm{diag}(EX^T)\right).$$
   - **Formalized counterexample and amended statement (`Papers/arxiv_2611_22819/Examples.lean`)**:
     - `Papers.arxiv_2611_22819.spcaHam_tex_derivative_counterexample` constructs explicit parameters satisfying all assumptions of Section 4.3 ($n = k = 2$, $A = 0$ positive semidefinite, $\alpha = 1 \ge 0$, $\varepsilon = 2 > 0$, $X = -I_2 \in \mathbb{O}^{2,2}$, $E = -I_2$) and proves that the true Fréchet derivative `fderiv ℝ (spcaHam A α ε) X E` differs at entry $(0, 0)$ (where $((X X^T)_{00} + \varepsilon^2)^{-3/2} = 5^{-3/2} \neq 3^{-3/2} = (X_{00} + \varepsilon^2)^{-3/2}$) from the literal formula printed in `eq:spcanepvder`.
     - `Papers.arxiv_2611_22819.spcaHam_hasFDerivAt` and `Papers.arxiv_2611_22819.spcaHam_fderiv_apply` prove the repaired Fréchet derivative identity for all $n, k : \mathbb{N}$, $A$, $\alpha$, $\varepsilon \neq 0$, $X$, and $E$.

## Source & Attribution

- **Title**: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear Eigenvector Problems
- **Authors**: Ding Lu, Tom Werner, and Zhaojun Bai
- **Copyright**: Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
- **Source**: [arXiv:2611.22819v1](https://arxiv.org/abs/2611.22819) (`arXiv:2611.22819v1`, compiled TeX entry `local_acceleration_uiNEPv.tex`)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties (CC BY 4.0 Section 5).
- **Modifications / Adaptation Notice**: This Lean 4 formalization, and `README.md` are an AI-generated adaptation derived from the source preprint.
- **Non-Endorsement Notice**: Neither the authors nor the licensor endorse this formalization.

## Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

### Formalized Content

- **Sections 1–2.1 (NEPv, AA(m), and Parameterized SCF)**: Hermitian-valued and right unitarily invariant Hamiltonians `H(X)`, NEPv solutions and lowest-$k$ eigenbases, NEPv residuals, standard mixed and difference-form Anderson acceleration `AA(m)` (`Alg. 1`) with the exact fixed-point residual expansion, and unitarily invariant parameterizations `IsUIParam` (`def:uiparam`) including local single-valuedness and smoothness of `g_ρ` (`lem:param_scf_smooth`) via the basis-free Bhatia–Bott spectral projection.
- **Section 2.2 (Basis Alignment and Aligned SCF)**: Frobenius Stiefel alignment `basisAlign` (`def:alignment`, `eq:alignment`, `eq:alignX`), its closed-form polar formula on the open locus `det(Mᴴ X) ≠ 0`, `C^∞` smoothness (`lem:alignment_smooth`), and single-valuedness / `C^∞` regularity of the aligned SCF map `g_align` (`lem:aligned_scf_smooth`).
- **Section 2.3 (Grassmannian Geometry and Riemannian AA(m))**: Identification of the finite Grassmannian with rank-$k$ Hermitian orthogonal projections, single-valuedness and `C^∞` smoothness of the Grassmannian SCF map `g_Gr` (`lem:grass_scf_smooth`), Grassmannian exponential `grassExp`, logarithm `grassLog`, parallel transport `grassTrans`, local inverse identity `Log_X(Exp_X(Δ)) = Δ`, Frobenius isometry and horizontality of parallel transport, `C^∞` regularity, and Riemannian `AA(m)` (`eq:raa0`, `eq:diff`, `eq:grassaa:inc`) with Lemma `lem:grass_residual_expansion` (`eq:exprtx`).
- **Section 3.1 & 3.3 (Basis-Aligned Newton Operator and Sylvester Preconditioning)**: Polar orthonormalization `orth`, the unique aligned basis correction characterization (`prop:aligned_correction`), the basis-aligned Newton operator `newtonLinearMap`, non-injectivity of the unaligned standard Newton operator (`rmk:stdnt`), self-adjointness for gradient-type NEPv (`rmk:symnt`), Sylvester preconditioner splitting `newtonOp = sylvesterPrecondOp + ...` (`eq:split`, `eq:precondll`), and Assumption QSPD (`ass:qspd`, `Papers.arxiv_2611_22819.IsQSPD`) with unitary equivariance and concrete non-degenerate instantiations.
- **Section 3.2 (Local Quadratic Convergence of Basis-Aligned Newton Acceleration)**: Canonical-angle Frobenius norm `canonAngleNorm`, two-sided equivalence with the orthogonal projection sine norm, aligned-correction estimates, bijectivity of `newtonLinearMap` at a QSPD solution (`thm:convergence` part 1) and uniform bounded invertibility on an open neighborhood, and local quadratic convergence (`thm:convergence` part 2) in both aligned and general unaligned forms.
- **Section 2.2 Examples & Section 4 (NEPv Model Problems)**: Sparse matrix, Kohn–Sham density, Rayleigh-quotient, and sum-of-trace-ratio `IsUIParam` instances (`rmk:parameterization`); 1D Kohn–Sham Hamiltonian (`eq:1dks`) with tridiagonal Laplacian positive definiteness, Fréchet derivative, and concrete nonlinear `2 × 2` (`k = 1`, `γ = 1`) `IsQSPD` instantiation; Gross–Pitaevskii NEPv (`eq:gpe`, `eq:gperho`, `eq:gpeder`); Sparse PCA NEPv (`eq:spcanepv`, `eq:spcanepvuip`) with repaired Fréchet derivative and explicit counterexample to the literal printed `eq:spcanepvder` formula (see `## Formalization Notes`); and uniform multidimensional scaling NEPv (`eq:umdsnepv`, `eq:umdsdirectional`).

### Out of Scope

- Numerical linear-algebra solver heuristics (`Alg. 4` Arnoldi truncation and preconditioner eigenvalue tuning) and the empirical MATLAB runtime/iteration benchmarks, figures, and tables in Section 4 (`fig:1dks`, `fig:jacsingular`, `fig:gpeN100warmstart`, `tab:gpe`, `fig:pca21`, `tab:pca21data`, `fig:umds`, `tab:umds`) are computational experiments outside the analytical theorems formalized here.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Smooth spectral projection helper (`lem:param_scf_smooth`, `lem:aligned_scf_smooth`, `lem:grass_scf_smooth`) | `Papers/arxiv_2611_22819/EigenprojectionSmooth.lean` | `Papers.arxiv_2611_22819.stiefelSet`, `Papers.arxiv_2611_22819.bhatiaBottProj`, `Papers.arxiv_2611_22819.exists_nhds_contDiff_spectralProjBelow`, `Papers.arxiv_2611_22819.exists_nhds_contDiff_eigenbasis` |
| Sections 1–2.1 (`eq:nepv`–`eq:scfpf`, `def:uiparam`, `lem:param_scf_smooth`, `Alg. 1`–`2`) | `Papers/arxiv_2611_22819/Basic.lean` | `Papers.arxiv_2611_22819.IsHermitianValued`, `Papers.arxiv_2611_22819.IsRightUnitaryInvariant`, `Papers.arxiv_2611_22819.IsLowestNEPvSol`, `Papers.arxiv_2611_22819.aa_residual_expansion`, `Papers.arxiv_2611_22819.IsUIParam`, `Papers.arxiv_2611_22819.param_scf_continuousAt_and_differentiableAt` |
| Section 2.2 (`def:alignment`, `lem:alignment_smooth`, `lem:aligned_scf_smooth`, `Alg. 3`) | `Papers/arxiv_2611_22819/Alignment.lean` | `Papers.arxiv_2611_22819.basisAlign`, `Papers.arxiv_2611_22819.basisAlign_unique_min_of_det_ne_zero`, `Papers.arxiv_2611_22819.basisAlign_contDiffOn`, `Papers.arxiv_2611_22819.aligned_scf_continuousOn_and_differentiableOn` |
| Section 2.3 (`lem:grass_scf_smooth`, `eq:expmapping`, `eq:logmapping`, `eq:paratransport`) | `Papers/arxiv_2611_22819/Grassmann.lean` | `Papers.arxiv_2611_22819.grassmannProjHomeomorph`, `Papers.arxiv_2611_22819.grass_scf_smooth`, `Papers.arxiv_2611_22819.grassExp`, `Papers.arxiv_2611_22819.grassLog`, `Papers.arxiv_2611_22819.grassTrans` |
| Section 2.3 (`eq:paratransport`, `lem:grass_residual_expansion`, `eq:exprtx`, `Alg. 4`) | `Papers/arxiv_2611_22819/GrassmannAA.lean` | `Papers.arxiv_2611_22819.grassLog_grassExp`, `Papers.arxiv_2611_22819.grassTransOfLog_norm`, `Papers.arxiv_2611_22819.grassLog_contDiffAt`, `Papers.arxiv_2611_22819.grassAAMixedStep`, `Papers.arxiv_2611_22819.grass_residual_expansion` |
| Sections 3.1 & 3.3 (`prop:aligned_correction`, `rmk:stdnt`, `rmk:symnt`, `ass:qspd`, `eq:split`) | `Papers/arxiv_2611_22819/Newton.lean` | `Papers.arxiv_2611_22819.orth`, `Papers.arxiv_2611_22819.posDef_conjTranspose_mul_iff_existsUnique_orth`, `Papers.arxiv_2611_22819.newtonLinearMap`, `Papers.arxiv_2611_22819.not_bijective_stdNewtonOp`, `Papers.arxiv_2611_22819.isSelfAdjoint_newtonOp_of_gradient`, `Papers.arxiv_2611_22819.sylvesterPrecondOp`, `Papers.arxiv_2611_22819.IsQSPD` |
| Section 3.2 (`thm:convergence`) | `Papers/arxiv_2611_22819/NewtonConvergence.lean` | `Papers.arxiv_2611_22819.canonAngleNorm`, `Papers.arxiv_2611_22819.newtonOp_bijective_of_isQSPD`, `Papers.arxiv_2611_22819.exists_nhds_bijective_and_norm_le_newtonLinearMap`, `Papers.arxiv_2611_22819.newton_local_quadratic_convergence_aligned`, `Papers.arxiv_2611_22819.newton_local_quadratic_convergence` |
| Section 2.2 (`rmk:parameterization`) & Section 4.1–4.4 (`eq:1dks`, `eq:gpe`, `eq:spcanepv`, `eq:umdsnepv`) | `Papers/arxiv_2611_22819/Examples.lean` | `Papers.arxiv_2611_22819.sparseParam_isUIParam`, `Papers.arxiv_2611_22819.ksGeneral_isUIParam`, `Papers.arxiv_2611_22819.sumTraceRatio_isUIParam`, `Papers.arxiv_2611_22819.ks1dHam_hasFDerivAt`, `Papers.arxiv_2611_22819.ks1d_finTwo_isQSPD`, `Papers.arxiv_2611_22819.gpeHam_hasFDerivAt`, `Papers.arxiv_2611_22819.spcaHam_hasFDerivAt`, `Papers.arxiv_2611_22819.spcaHam_tex_derivative_counterexample`, `Papers.arxiv_2611_22819.umdsHam_hasFDerivAt` |
| Paper umbrella export | `Papers/arxiv_2611_22819.lean` | `public import` re-export of all eight modules |
