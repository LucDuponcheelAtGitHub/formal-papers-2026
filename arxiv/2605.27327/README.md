# A collocation scheme that is equivalent to discontinuous Galerkin discretizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jason Hicken, *"A collocation scheme that is equivalent to discontinuous Galerkin discretizations"* (`arXiv:2605.27327`, submitted 2026-05-26), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two minor typographical sign/transpose discrepancies appear in the compiled source `mc-sbp.tex` (`arXiv:2605.27327`, submitted 2026-05-26). Both are documented below together with compiling Lean counterexamples and amended statements.

### 1. Trailing Transpose in Scaled Local-Projection Stabilization (Remark 5, Eq. (27), `mc-sbp.tex:580`)

- **Source statement**: In Remark 5, Equation (27) (`mc-sbp.tex`, line 580) writes the scaled local-projection stabilization operator as
  $$\mat{P} = \big( \mat{I}_{N} - \mat{V} \mat{V}^T \mat{W} \big)^T \mat{W} \mat{\Lambda} \big( \mat{I}_{N} - \mat{V} \mat{V}^T \mat{W} \big)^T,$$
  with a transpose on both projection factors, and states that polynomial exactness ($\mat{P}\mat{V} = \mat{0}$), symmetry, conservation, and stability are maintained.
- **Note**: Because $(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T = \mat{I}_N - \mat{W}\mat{V}\mat{V}^T$ annihilates $\mat{V}$ on the left ($\mat{V}^T(\mat{I}_N - \mat{W}\mat{V}\mat{V}^T) = \mat{0}$ when $\mat{V}^T\mat{W}\mat{V} = \mat{I}_{N_P}$) rather than on the right, applying the trailing transpose $(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T$ on the right instead of $(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})$ breaks polynomial exactness ($\mat{P}\mat{V} \neq \mat{0}$) and symmetry ($\mat{P}^T \neq \mat{P}$).
- **Counterexample and formalization**: In [`Stabilization.lean`](Papers/arxiv_2605_27327/Stabilization.lean), `paperTypoScaledLpsOperator_counterexample` exhibits an explicit 2-node degree-$0$ quadrature $w = (1/3, 2/3)$ with orthonormal constant basis $\mat{V} = [1, 1]^T$ ($\mat{V}^T\mat{W}\mat{V} = 1$) and $\mat{\Lambda} = \mat{I}_2$ where the formula of Eq. (27) (`paperTypoScaledLpsOperator`) satisfies $\mat{P}\mat{V} \neq \mat{0}$ and $\mat{P}^T \neq \mat{P}$. Omitting the trailing transpose gives the symmetric bilinear form
  $$\mat{P} = \big( \mat{I}_{N} - \mat{V} \mat{V}^T \mat{W} \big)^T \mat{W} \mat{\Lambda} \big( \mat{I}_{N} - \mat{V} \mat{V}^T \mat{W} \big)$$
  (`scaledLpsOperator`), which satisfies $\mat{P}\mat{V} = \mat{0}$ (`scaledLpsOperator_mul_V_eq_zero`), symmetry $\mat{P}^T = \mat{P}$ (`scaledLpsOperator_transpose`), conservation $\bm{1}^T \mat{P} = \bm{0}^T$ (`one_vecMul_scaledLpsOperator_eq_zero`), and energy/entropy dissipation $\bm{u}^T \mat{P} \bm{u} \ge 0$ (`dotProduct_scaledLpsOperator_nonneg`).

### 2. Boundary Flux Partition Sign in Constant-Coefficient Advection (Eq. (32), `mc-sbp.tex:736`)

- **Source statement**: In Section 4.2, Equation (32) (`mc-sbp.tex`, lines 734–737) writes
  $$\mat{W}^{-1} \, \mat{R}_{\Gamma}^T \, \mat{W}_{\Gamma} \, \big( \bm{f}_n^*(\mat{R}_\Gamma \bm{u}, \bm{g}_\Gamma) - \bm{f}_n(\bm{u}) \big) = \mat{W}^{-1} \, \mat{R}_{\Gamma}^T \, \mat{W}_{\Gamma} \mat{N}_{-} \bm{g}(t) + \mat{W}^{-1} \, \mat{R}_{\Gamma}^T \, \mat{W}_{\Gamma} \mat{N}_{+} \mat{R}_{\Gamma} \bm{u}(t),$$
  where $[\mat{N}_-]_{mm} = \min(0, \alpha_n(\hat{\bm{x}}_m))$, $[\mat{N}_+]_{mm} = \max(0, \alpha_n(\hat{\bm{x}}_m))$, and $\bm{f}_n(\bm{u}) = (\mat{N}_- + \mat{N}_+)\mat{R}_\Gamma\bm{u}$.
- **Note**: From the upwind flux definition on lines 727–732, $\bm{f}_n^*(\mat{R}_\Gamma\bm{u}, \bm{g}_\Gamma) = \mat{N}_- \bm{g}(t) + \mat{N}_+ \mat{R}_\Gamma\bm{u}(t)$. Subtracting $\bm{f}_n(\bm{u}) = \mat{N}_- \mat{R}_\Gamma\bm{u}(t) + \mat{N}_+ \mat{R}_\Gamma\bm{u}(t)$ cancels $\mat{N}_+ \mat{R}_\Gamma\bm{u}(t)$ and leaves $-\mat{N}_- \mat{R}_\Gamma\bm{u}(t)$ rather than $+\mat{N}_+ \mat{R}_\Gamma\bm{u}(t)$ (for any outflow node with $\alpha_n(\hat{\bm{x}}_m) > 0$, $[\bm{f}_n^* - \bm{f}_n]_m = \alpha_n u_m - \alpha_n u_m = 0$, whereas $[\mat{N}_+ \mat{R}_\Gamma\bm{u}]_m = \alpha_n u_m \neq 0$ whenever $u_m \neq 0$). Substituting the corrected identity into Eq. (31) yields the semi-discrete system Eq. (33) (`mc-sbp.tex:742–743`) with $+\mat{W}^{-1}\mat{R}_\Gamma^T\mat{W}_\Gamma\mat{N}_-\mat{R}_\Gamma\bm{u}$, confirming that $+\mat{N}_+$ in Eq. (32) is a typographical slip.
- **Lean formalization**: In [`Examples.lean`](Papers/arxiv_2605_27327/Examples.lean), `advection_boundary_partition` proves the exact identity with $-\mat{W}^{-1}\mat{R}_\Gamma^T\mat{W}_\Gamma\mat{N}_-\mat{R}_\Gamma\bm{u}(t)$ on the right-hand side, and `advection_rhs_eq_linear` derives Equation (33) from it.

## Source & Attribution

- **Title**: *A collocation scheme that is equivalent to discontinuous Galerkin discretizations*
- **Author(s)**: Jason Hicken
- **Copyright**: Copyright © 2026 Jason Hicken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27327v1 (`arXiv:2605.27327v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified scope**: All definitions, propositions, lemmas, theorems, corollaries, algebraic derivations, and analytical/constructive witnesses from Sections 2–4 of `mc-sbp.tex` (`arXiv:2605.27327`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Empirical / numerical figures and tables**: Time-marching convergence experiments and numerical eigenvalue plots generated by external ODE solvers (Tables 1–3, Figures 1–5) are represented through their underlying analytical/discrete theorems (`advection_rhs_eq_linear`, `advection_charpoly_eq`, `liuVinokur4c_exact_monomials_deg4`, `multiElem_standard_mc_eq_dg`, `multiElem_burgers_ec_entropy_conserved`, `burgers_ec_not_equiv_dg_witness`, and `multiElem_projected_ec_eq_dg`).
- **Source discrepancies**: Two minor typographical discrepancies in `arXiv:2605.27327` (`mc-sbp.tex`, lines 580 and 736) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section (`mc-sbp.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Notation & preliminaries (Section 2.1, Definition 1) | [`Defs.lean`](Papers/arxiv_2605_27327/Defs.lean) | `polySpaceDim`, `finrank_restrictTotalDegree_eq`, `l2InnerOn`, `IsL2OrthonormalOn`, `IsPositiveInterior`, `IsExactOfDegreeOn`, `vandermondeMat`, `derivVandermondeMat`, `weightDiag`, `massMatrix`, `massMatrix_eq_one_of_orthonormal_exact`, `IsDiagonalNormSBP` |
| §2.2 First-derivative MC operator (Definition 2, Theorem 1, Proposition 2) | [`Defs.lean`](Papers/arxiv_2605_27327/Defs.lean), [`Operators.lean`](Papers/arxiv_2605_27327/Operators.lean) | `mcOperator`, `IsModalCollocationOp`, `mcStiffness`, `mcOperator_isDiagonalNormSBP`, `mcOperator_isDiagonalNormSBP_of_exact`, `exists_derivVandermondeMat_eq_mul_of_mem_span`, `project_exact_diff_eq_mcOperator` |
| §2.3 MC boundary operator (Definition 3, Lemma 1) | [`Defs.lean`](Papers/arxiv_2605_27327/Defs.lean), [`Operators.lean`](Papers/arxiv_2605_27327/Operators.lean) | `AreCompatibleQuadratures`, `mcBoundaryProj`, `mcBoundaryOp`, `mcBoundaryOp_eq_proj_mul` |
| §3.1 Equivalence of MC & modal DG (Theorem 3) | [`Operators.lean`](Papers/arxiv_2605_27327/Operators.lean), [`Equivalence.lean`](Papers/arxiv_2605_27327/Equivalence.lean) | `exists_nullspace_complement_of_isUnit_mass`, `exists_weighted_orthonormal_nullspace_basis`, `modalDGRhs`, `IsModalDGSolution`, `isModalDGSolution_of_eigenmode`, `mcNormalFlux`, `mcStrongRhs`, `IsMCSolution`, `mcWeakRhs`, `weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs`, `mc_eq_dg_of_unique`, `dg_lifted_isMCSolution`, `existsUnique_mcSolution_of_existsUnique_dg` |
| §3.2 Spectral equivalence (Corollary 1) | [`Equivalence.lean`](Papers/arxiv_2605_27327/Equivalence.lean) | `genLinearDgMatrix`, `genLinearMcMatrix`, `genLinearMcMatrix_intertwines`, `genMc_linear_charpoly_eq`, `mc_linear_charpoly_eq`, `mc_linear_spectrum_complex_eq` |
| §3.3 Nullspace inconsistency & LPS (Definition 4, Remark 5) | [`Stabilization.lean`](Papers/arxiv_2605_27327/Stabilization.lean) | `IsNullspaceConsistent`, `mcOperator_mul_nullspace_eq_zero`, `not_isNullspaceConsistent_mcOperator_of_const_mem_range`, `not_isNullspaceConsistent_mcOperator_of_add_one_lt`, `mc_nullspace_mode_constant_of_unprojected_ic`, `det_genLinearMcMatrix_eq_zero_of_lt`, `lpsOperator`, `lpsOperator_mul_V_eq_zero`, `lpsOperator_mul_Z_eq_weightDiag_mul_Z`, `dotProduct_lpsOperator_nonneg`, `one_vecMul_lpsOperator_eq_zero`, `mc_linear_lps_charpoly_eq`, `scaledLpsOperator`, `paperTypoScaledLpsOperator_counterexample`, `upwindSbpPlus`, `upwindSbpMinus`, `upwindSbp_boundary_accuracy`, `upwindSbp_dissipation_nonneg` |
| §3.4 Generalizations (Section 3.4) | [`Defs.lean`](Papers/arxiv_2605_27327/Defs.lean), [`Operators.lean`](Papers/arxiv_2605_27327/Operators.lean), [`Equivalence.lean`](Papers/arxiv_2605_27327/Equivalence.lean) | `genMcOperator`, `genMcBoundaryProj`, `genMcOperator_isDiagonalNormSBP`, `project_exact_diff_eq_genMcOperator`, `genMcBoundaryOp_eq_proj_mul`, `exists_cholesky_of_posWeights_rank`, `genMcOperator_eq_mcOperator_of_cholesky`, `genMcBoundaryProj_eq_mcBoundaryProj_of_cholesky`, `genMc_eq_genDg_of_unique`, `existsUnique_genMcSolution_of_existsUnique_genDg` |
| §4.1–§4.3 Reference triangle, advection, negative weights & Burgers' IBVP (Section 4) | [`Examples.lean`](Papers/arxiv_2605_27327/Examples.lean) | `referenceRightTriangle`, `duffyTriangleMap`, `duffyTriangleJacobianDet`, `pkdTriangleP1`, `pkdTriangleP1_orthonormal`, `exists_diagonalNormSBP_not_mcOperator`, `advectionBoundaryFlux`, `advection_boundary_partition`, `advectionMcMatrix`, `advectionDgMatrix`, `advection_rhs_eq_linear`, `advection_charpoly_eq`, `liuVinokur4cNodes`, `liuVinokur4cWeights`, `liuVinokur4c_exact_monomials_deg4`, `multiElem_standard_mc_eq_dg`, `burgersEcFlux`, `burgersEcFlux_entropy_identity`, `skewSbpOp`, `burgers_ec_volume_entropy_balance`, `multiElem_burgers_ec_entropy_conserved`, `burgers_ec_not_equiv_dg_witness`, `multiElem_projected_ec_eq_dg` |
