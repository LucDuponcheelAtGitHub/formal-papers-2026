# Formalization of `arXiv:2607.14057v1`: Adaptive Local Kernel Methods for the Poisson Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation*
- **Author(s)**: Jonah A. Reeger, Anders R. Johnson, Shelby W. Woodrum
- **Copyright**: Copyright © 2026 Jonah A. Reeger, Anders R. Johnson, Shelby W. Woodrum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14057 (`arXiv:2607.14057v1`, dated `2026-07-15`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 formalization covers the mathematical definitions, theorems, scaling estimates,
adaptive refinement algorithms, and experimental domain/test-function properties from
`main.tex` (`arXiv:2607.14057v1`, Sections 2–8, through
`\end{document}` at line 844), written in English inside `namespace Papers.arxiv_2607_14057`.
Every theorem, lemma, constructive counterexample, and non-vacuity witness across all eight
submodules is completely proved (`0` `sorry`s) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

| File | Paper Section(s) | Core Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2607_14057.lean](Papers/arxiv_2607_14057/) | All | Root barrel module re-exporting all eight submodules |
| [Defs.lean](Papers/arxiv_2607_14057/Defs.lean) | Sec. 2 (`L222–260`) | Multi-indices, $M_{d,m}$ dimension formula, graded lex order, $\partial^{\boldsymbol{\alpha}}$, $\mathcal{L}$, Laplace/Dirichlet/Neumann operators |
| [LocalInterp.lean](Papers/arxiv_2607_14057/LocalInterp.lean) | Sec. 3 (`L261–326`) | Nearest-neighbor stencils, characteristic spacings, Conditions 1–2, shifted saddle matrix $S_{k,n,m}$, `localInterp`, `cardinalBasis`, `cardinalRelationship` |
| [KernelRegularity.lean](Papers/arxiv_2607_14057/KernelRegularity.lean) | Secs. 3–5 (`L295–350`) | Global $C^{\rho-1}$ kernel/cardinal-basis regularity for odd $\rho$; off-node $C^\infty$ regularity |
| [Approx.lean](Papers/arxiv_2607_14057/Approx.lean) | Sec. 4 & Sec. 5.2 (`L327–383, 545–548`) | Multi-index Taylor remainder $R_m[u]$, `eq:interperror`, `thm:Lapprox`, global $D_{n,m}$, `eq:forwarderror`, RBF-FD link, `maxActiveOrder`, $G_n$ |
| [ErrorScaling.lean](Papers/arxiv_2607_14057/ErrorScaling.lean) | Sec. 5 (`L385–558`) | Rescaled stencil scaling, Iske Lemma 3.2 $O(h^{-\lvert\boldsymbol{\alpha}_{k,*}\rvert})$ & $O(h^{m+1-\lvert\boldsymbol{\alpha}_{k,*}\rvert})$, Remark 2 $\tilde{S}_{k,n,m}$, $G_n \mathbf{r}_{n,m} = O(h^{m+1})$ |
| [Estimator.lean](Papers/arxiv_2607_14057/Estimator.lean) | Sec. 6 (`L560–589, 753, 766`) | Error estimator $\mathbf{u}_{\mathrm{est}}$, sign repair & counterexample for `eq:errorestimator`, $\mathbf{u}_{\mathrm{ls}}$ (least-squares plane), $\mathbf{u}_{\mathrm{res}}$, $\mathbf{u}_{\mathrm{fe}}$, `errorRatio` |
| [Adaptive.lean](Papers/arxiv_2607_14057/Adaptive.lean) | Sec. 7 (`L590–670`) | Row-preconditioned solve $(G_n D_{n,m})^{-1}(G_n \mathbf{f})$, adaptive collocation (`alg:akba`), local Delaunay triangle/edge node refinement (`alg:barynodeadd`) |
| [Experiments.lean](Papers/arxiv_2607_14057/Experiments.lean) | Sec. 8 (`L671–819`) | Domains $\Omega_1, \Omega_2$ (exact areas $1$), test functions $u_1\dots u_4$ & regularity/singularity proofs, half-space neighbor separation, parameters, decay normalization, 2D witnesses |

## Key Formalized Results

- **Multi-indices & Operators (`Defs.lean`)**: `multiIndexOrder`, `multiIndexFactorial`,
  `multiIndexCount`, graded lexicographic bijection `gradedMultiIndexEquiv`, `partialDeriv`,
  `sum_partialDeriv_two_eq_laplacian`, `linearDiffOp_laplaceCoeff_eq_laplacian`,
  `linearDiffOp_dirichletCoeff_eq`, and `linearDiffOp_neumannCoeff_eq_inner_gradient`.
- **Shifted Saddle System & Regularity (`LocalInterp.lean`, `KernelRegularity.lean`)**:
  `IsNearestNeighborStencil`, `isUnit_shiftedSaddleMatrix_iff`, `existsUnique_shiftedSaddleMatrix_sol`,
  `localInterp_eq_kernel_add_poly`, `localInterp_eq_sum_cardinalBasis`, `cardinalRelationship`
  (`eq:cardinalrelationship`), `contDiff_polyharmonicKernel_pred`, `contDiff_cardinalBasis_pred`,
  and `contDiffAt_cardinalBasis_of_lt_or_not_mem`.
- **Taylor Remainder & Collocation (`Approx.lean`)**: `sub_taylorPolyWithin_eq_taylorRemainder`,
  `interpError_eq_taylorRemainder_sub` (`eq:interperror`), `thm_Lapprox` (`eq:PDExkreduced`),
  `thm_Lapprox_of_lt`, `globalCollocMatrix_mulVec_eq`, `forwardError_eq_inv_mulVec`
  (`eq:forwarderror`), `globalCollocMatrix_eq_rbfFdGlobalMatrix` (linking to
  `RadialBasis.rbfFdGlobalMatrix`), and `inv_eq_inv_rowScale_mul`.
- **Scaling Analysis (`ErrorScaling.lean`)**: `partialDeriv_cardinalBasis_rescaledStencil`,
  `iske_cardinalBasis_op_isBigO` ($O(h^{-\lvert\boldsymbol{\alpha}_{k,*}\rvert})$),
  `globalTruncationVec_rescaled_isBigO` ($O(h^{m+1-\lvert\boldsymbol{\alpha}_{k,*}\rvert})$),
  Remark 2's $h$-independence `rescaledSaddleMatrix_eq_unscaled` and
  `weightRelationshipScaled_iff` (`eq:weightrelationshipscaled`), `rowScale_truncation_isBigO`,
  `globalCollocMatrix_rescaled_isBigO`, and `rowScale_globalCollocMatrix_isBigO`.
- **Error Estimation & Refinement Indicators (`Estimator.lean`)**: repaired identity
  `errorEstimator_eq` (`eq:errorestimator`), bound `abs_errorEstVec_sub_forwardError_le`,
  Hilbert-projection least-squares optimality `lsPlane_minimizes_sq` for $\mathbf{u}_{\mathrm{ls}}$,
  $\mathbf{u}_{\mathrm{res}}$, $\mathbf{u}_{\mathrm{fe}}$, and `errorRatio_errorEstVec_le`.
- **Preconditioning & Adaptive Refinement (`Adaptive.lean`)**: preconditioned solve invariance
  `preconditionedSolve_eq`, Algorithm 1 weight reuse `akbaReuse_sound` /
  `akbaReuse_sound_of_equiv`, stopping characterization `akbaNextNodes_sdiff_eq_empty_iff`,
  Algorithm 2 Delaunay barycenter/midpoint convex-hull guarantees
  (`perturbedBarycenter_mem_convexHull`, `perturbedEdgeMidpoint_mem_convexHull`), and closest
  frontier-point existence `exists_closest_frontier`.
- **Computational Experiments & Non-Vacuity (`Experiments.lean`)**: exact Lebesgue area proofs
  `volume_omega1_eq_one` and `volume_omega2_eq_one`, rotation orthogonality `rotMatR_mul_transpose`,
  $C^\infty$ smoothness for $u_1, u_2, u_3$ on $\Omega_1$, continuity and failure of
  differentiability of $u_4$ at the origin when $\varrho = 1$ (`not_differentiableAt_testU4_one_zero`)
  versus Fréchet differentiability when $\varrho = 3$ (`differentiableAt_testU4_three_zero`),
  one-sided half-space convex-hull separation on $\Omega_2$
  (`origin_not_mem_interior_convexHull_of_inner_nonneg`), normalized inverse decay bounds
  `normalizedInvEntry_le_one` / `weightedDecayAverage_le_one`, and 2D witnesses
  `isUnit_sixPointCollocMatrix` and `delaunayBoundaryEdgeCond_omega1_witness`.

## Formalization Notes

1. **Multi-index dimension formula (`main.tex:232`, `arXiv:2607.14057v1`)**:
   The source text writes $M_{d,m} \vcentcolon= ((m+d)!)(m!d!)$, omitting the division sign
   between $(m+d)!$ and $m!d!$. At $d = 2, m = 1$, the literal product gives
   $((1 + 2)!)(1!\,2!) = 12$ rather than the cardinality $3$ of
   $\{\boldsymbol{\alpha} \in \mathbb{N}^2 : |\boldsymbol{\alpha}| \le 1\}$
   (`Papers.arxiv_2607_14057.multiIndexCount_product_counterexample`). The sharp formula
   $\binom{m+d}{m} = (m+d)! / (m!\,d!)$ is proved in
   `Papers.arxiv_2607_14057.card_principalLattice_eq_factorial_div` and used throughout all
   downstream modules.
2. **Sign in higher-order error estimator identity (`main.tex:564`, `arXiv:2607.14057v1`)**:
   Since $\mathbf{u} - \mathbf{u}_{n,m+\mu} = D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$ by
   `eq:forwarderror` (`main.tex:382`), substituting $\mathbf{u}_{n,m+\mu} = \mathbf{u} -
   D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$ gives
   $\mathbf{u}_{n,m+\mu} - \mathbf{u}_{n,m} = (\mathbf{u} - \mathbf{u}_{n,m}) -
   D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$ (with a minus sign on
   $D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$ rather than the printed plus sign; note `main.tex:768`
   uses the minus-sign difference $\mathbf{u} - \mathbf{u}_{n,m+\mu}$ when discussing
   `eq:errorratio`). On the 1D 4-node stencil $\{0, 1, -1, 2\}$ with $\varphi(r) = r^3$, $m = 2$,
   $\mu = 1$, and $u(x) = x^4$ (`Papers.arxiv_2607_14057.errorEstimator_plusSign_counterexample`),
   all standing hypotheses hold while the printed `+` equation fails at node `0`. The repaired
   identity and downstream triangle/ratio bounds are proved in
   `Papers.arxiv_2607_14057.errorEstimator_eq`,
   `Papers.arxiv_2607_14057.errorEstimator_colloc_eq`,
   `Papers.arxiv_2607_14057.abs_errorEstVec_sub_forwardError_le`, and
   `Papers.arxiv_2607_14057.errorRatio_errorEstVec_le`.
3. **Section 8 empirical plots (`main.tex:717–818`)**:
   Figures 1–9 present empirical MATLAB timing, node-count, and error-decay plots together with
   numerical evidence for entrywise exponential decay of $(G_n D_{n,m})^{-1}$ (`sec:EntryDecay`,
   left unproved in the paper). All deterministic domain geometries, test-function regularity and
   singularity properties, parameter schedules, row-max decay normalizations, and non-vacuity
   witnesses are formalized in `Experiments.lean`; wall-clock timings and stochastic MATLAB runs
   are empirical plots rather than deterministic theorem statements.
