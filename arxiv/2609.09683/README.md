# Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the theoretical results in *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints* (`arXiv:2609.09683v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints*
- **Author(s)**: Oscar Smee, Fred Roosta
- **Copyright**: Copyright © 2026 Oscar Smee, Fred Roosta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09683 (`arXiv:2609.09683v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered**: Sections 1–4 and Appendices A–B of `arXiv:2609.09683v1`:
  - Problem formulation, $(\varepsilon_c, \varepsilon_p)$-KKT stationarity, KKT system, KKT regularity, and SQP equivalence (Section 1).
  - Least-squares KKT decoupling, projected Conjugate Residual (CR) descent and Limited Positive Curvature (LPC) bounds (Lemma 1 / `lemma:projected CR properties`), and the $\ell_2$ merit function descent lemma (Section 2 and Appendix A, Lemma 2 / `lemma:descent lemma`).
  - Algorithm 1 (`alg:conjugate residual`), Direct and Indirect Termination Blocks (`term:direct`, `term:indirect`), and matrix-free primitive-vector implementation equivalences (Appendix B, `apx:CR algorithm details`).
  - Direct Primal-Dual Inexact Newton-MR (Algorithm 2, `alg:direct primal-dual algorithm`), termination equivalence (Lemma 3 / `lemma:termination condition equivalence`), economy SVD pseudoinverse and normal-step properties (Lemma 4 / `lemma:direct normal component descent and norm properties`), Lemmas 5–8, and global complexity Theorem 1 (`thm:direct case convergence`) with zero-dual and least-squares multiplier instantiations.
  - Indirect Primal-Dual Inexact Newton-MR (Algorithm 4, `alg:indirect primal-dual algorithm`), inexact normal CR/LSMR subproblem (Algorithm 3 and Lemma 9 / `lemma:inexact normal component properties`), inexact LSMR dual multipliers, approximate null-space projectors, Krylov Range-Finder Chebyshev/warm-start convergence and orthonormal basis factorization (`example:Krylov Range-Finder`), Lemmas 10–13, and global complexity Theorem 2 (`thm:indirect case convergence`).
  - Non-vacuity trajectory witnesses `exists_direct_nonconvex_witness_fin3` and `exists_indirect_nonconvex_witness_fin3` on an explicit indefinite quadratic objective with nonlinear equality constraints in $\mathbb{R}^3$.
- **Omitted**: Section 5 (`sec:numerical`: numerical experiments in JAX for constrained nonlinear least squares on MNIST/FashionMNIST and constrained Poisson/Helmholtz PINNs) and Appendix C (`alg:alm-lbfgs`: Augmented Lagrangian L-BFGS baseline pseudocode) are not formalized.

## Module Mapping

| Source Section / Appendix | Module | Main Declarations |
|:--- |:--- |:--- |
| §1, §2.1–§2.3, §3.1–§3.2 (Lemmas 1–3), Appendix A | `Papers/arxiv_2609_09683/Basic.lean` | `lagrangian`, `IsKKTRegular`, `existsUnique_isKKTSol`, `isUniqueSQPMinimizer`, `kktLeastSquares_dual_eliminated`, `projectedCR_sol_descent_and_norm`, `projectedCR_lpc_descent_and_norm`, `l2Merit_add_smul_le`, `IsDirectTerminated`, `norm_kerProjector_grad_le_iff_exists_lagrangianGrad_le`, `IsJacobianRegularOn`, `IsBasicRegularity`, `norm_lagrangianHessian_le`, `exists_intended_domain_regularity_witness` |
| §2.2, §3.1, §4.1–§4.2, Appendix B | `Papers/arxiv_2609_09683/ProjectedCR.lean` | `projCRPrim_inner_r_Hr`, `projCRPrim_toEuclideanLin_d`, `projectedCRDirect`, `projectedCRDirect_spec`, `projectedCRDirect_eq_prim`, `projectedCRIndirect`, `projectedCRIndirect_spec`, `projectedCRIndirect_eq_prim`, `sum_merit_diff_div_ge_telescope`, `fin3Obj`, `fin3Con`, `fin3_isBasicRegularity` |
| §1 (`eqn:SVD of jacobian`), §3.1–§3.2 (Lemma 4) | `Papers/arxiv_2609_09683/DirectSteps.lean` | `directNormalStep`, `pinv_eq_svd`, `kerProjector_eq_one_sub_svd`, `norm_directNormalStep_bounds`, `leastSquaresMultiplier`, `kerBasis`, `projectedCRDirect_lagrangianGrad_eq`, `DirectParams`, `directMeritParam`, `directSearchDir`, `directStepSize`, `directIter`, `directIter_pi_mono` |
| §3.2 (Lemmas 5–8, Theorem 1) | `Papers/arxiv_2609_09683/DirectAlgorithm.lean` | `directTangentStep_spec`, `direct_meritDirUpper_le`, `directMeritParam_le`, `direct_armijo_terminates_and_ge`, `directGammaC`, `directGammaP`, `directIterBound`, `directIter_convergence`, `directIter_convergence_zero_dual`, `directIter_convergence_leastSquares_dual`, `exists_direct_nonconvex_witness_fin3` |
| §4.1–§4.2 (Algorithm 3, Lemma 9, Range-Finder) | `Papers/arxiv_2609_09683/RangeFinder.lean` | `inexactNormalCR`, `inexactNormalCR_spec`, `inexactLSMRMultiplier`, `norm_inexactLSMRMultiplier_le`, `IsApproxNullProjector`, `norm_kerProjector_le_of_ker_le`, `IsIndirectTerminated`, `krylovRangeFinder_chebyshev`, `warmStartKrylov_mem_range_and_orth`, `IsNullGradientProjector`, `krylovNullBasis`, `krylovNullBasis_spec` |
| §4.1 (`example:Krylov Range-Finder`) | `Papers/arxiv_2609_09683/KrylovRangeFinder.lean` | `IsApproxNullProjectorMat`, `norm_kerProjector_le_of_isApproxNullProjectorMat`, `krylovRangeFinderProjector`, `krylovRangeFinderWarmProjector`, `norm_jacobian_krylovRangeFinderWarm_le`, `krylovRangeFinder`, `krylovRangeFinder_spec`, `krylovRangeFinder_factors_isNullGradientProjector` |
| §4.1–§4.2 (Algorithm 4 setup) | `Papers/arxiv_2609_09683/IndirectSteps.lean` | `IndirectParams`, `indirectMeritTrial`, `inner_le_one_sub_mul_norm_of_ge_indirectMeritTrial`, `indirectMeritParam`, `indirectTangentStep`, `indirectSearchDir`, `indirectStepSize`, `indirectIter`, `indirectIter_pi_mono` |
| §4.2 (Lemmas 10–13, Theorem 2) | `Papers/arxiv_2609_09683/IndirectAlgorithm.lean` | `indirectMeritParam_le`, `indirectTangentStep_spec`, `indirect_meritDirUpper_le`, `indirect_armijo_terminates_and_ge`, `indirectGammaC`, `indirectGammaP`, `indirectIterBound`, `indirectIter_convergence`, `indirectIter_convergence_krylov`, `indirectIter_convergence_krylov_lsmr`, `exists_indirect_nonconvex_witness_fin3` |
| Umbrella module | `Papers/arxiv_2609_09683.lean` | Re-exports all eight modules above |
| Formalization notes | `## Formalization Notes` | None (`arXiv:2609.09683v1`) |

## Verification

Run scoped build, linter, module-system, axiom, and static checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_09683'
lake exe axioms --module 'Papers.arxiv_2609_09683'
```
