# Sylvester's Theorem and Reduced Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James M. Hyman, *Sylvester's Theorem and Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models* (`arXiv:2608.00367v1`).

## Source & Attribution

- **Title**: *Sylvester's Theorem and Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models*
- **Author(s)**: James M. Hyman
- **Copyright**: Copyright © 2026 James M. Hyman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00367 (`arXiv:2608.00367v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are placed inside `namespace Papers.arxiv_2608_00367` and exported through `Papers/arxiv_2608_00367.lean`.
- **Coverage**: All formalizable mathematical definitions, theorems, propositions, corollaries, worked examples, analytical cautions, and Exercises 14.1–14.14 from `arXiv:2608.00367v1` are formalized without `sorry`. The illustrative MATLAB and Python scripts in Sections 12.3–12.4 and the open-ended random-matrix numerical benchmarking project in Exercise 14.15 are programming/benchmarking material rather than mathematical theorems and are not formalized.

## Module-to-Section Map

| Module | Paper Sections & Exercises | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_00367/Sylvester.lean` | §§2–3, §13.1, §13.5, Ex 3.5, Ex 14.1–14.3 | Rank/range/null-space bounds (`rank_threeFactor_le_min`, `range_threeFactor_le`, `ker_le_ker_threeFactor`), Schur complement block determinants, Sylvester's determinant identity (`sylvester_determinant_identity`, `sylvester_determinant_identity_via_block_elim`), rectangular product characteristic polynomial (`rectangular_charpoly`), eigenvector and generalized-eigenspace transfer (`eigenspaceMulEquiv`, `genEigenspaceMulEquiv`), and nilpotent zero-mode example (`nilpotentEx_not_similar`). |
| `Papers/arxiv_2608_00367/ThreeFactors.lean` | §§4–5, §12.1, Ex 5.1, Ex 14.4–14.5 | Three-factor spectral reduction (`threeFactor_charpoly`, `threeFactor_rootMultiplicity_of_ne_zero`, `reduced_charpoly_eq`), similarity criteria for `B = (W * T) * S` and `C = S * (W * T)` (`reduced_similar_of_isUnit_or`, `singular_reduced_not_similar`), intertwining identities and invariant lifted subspace (`intertwining_lift`, `intertwining_extract`, `invariant_range_lift`, `reduced_eigenvector_from_C`, `reduced_eigenvector_from_B`, `lifted_eigen_residual_zero`), biorthogonal/orthonormal projections (`biorthogonal_decomp`, `orthonormal_proj_eq_starProjection`), and the 3×3-to-2×2 worked example (`worked_products`, `worked_charpoly_A`, `worked_eigenspaces`). |
| `Papers/arxiv_2608_00367/AlgebraicSystems.lean` | §7, Ex 7.3, Ex 14.6–14.8 | Matrix-vector application without forming `A`, powers and polynomial evaluations (`threeFactor_pow`, `threeFactor_aeval`), reduced resolvent / Woodbury shifted-solve formula (`reduced_resolvent`, `reduced_shifted_solve`), worked shifted solve (`worked_shifted_solve_ex`, `worked_shifted_solve_exercise`), spectral-radius equality (`threeFactor_spectralRadius_eq`), analytic power-series matrix functions (`threeFactor_analytic_matrix_fun`), and the `φ₁` matrix-exponential formula (`exp_threeFactor_eq`, `hasDerivAt_exp_threeFactor`). |
| `Papers/arxiv_2608_00367/SingularValues.lean` | §6, Table 2, Ex 6.1, Rem 6.3, §§13.2/13.4, Ex 14.14 | Orthonormal-basis singular-value preservation (`orthonormal_singular_values`), fixed-spectrum unbounded-norm family (`unboundedA_l2_opNorm`, `unboundedA_l2_opNorm_unbounded`), biorthogonality counterexamples (`biorthogonal_not_enough_drop_pairing`, `biorthogonal_not_enough_drop_orthonormal`), lifting and extraction norm amplification (`lifting_error_amplification`, `extraction_error_amplification`), exact singular values and Table 2 bounds for the worked example (`workedA_singularValues`, `workedB_singularValues`, `workedC_singularValues`, `worked_singularValues_bounds`), determinant-product invariance (`mul_comm_det_and_prod_singularValues`), and 2×2 condition-number separation (`condNumber_separation_mul_comm`, `exists_mul_comm_condNumber_ratio_ge_ten`). |
| `Papers/arxiv_2608_00367/ODEReduction.lean` | §§8–9, Ex 9.1, Ex 14.9–14.11 | Linear matrix ODE existence/uniqueness (`existsUnique_linearODE_sol`), observable reduction and `φ₁` integral reconstruction (`observable_ode_reduction`, `observable_integral_eq_phi1`), lifted-coordinate reduction and full-column-rank necessity (`lifted_coordinate_ode_reduction`, `lifted_coordinate_full_column_rank_needed`), biorthogonal trajectory decomposition (`biorthogonal_ode_decomposition`), and the 3D-to-2D worked ODE example (`odeEx_reduced_solution`, `odeEx_lifted_solution`, `odeEx_general_solution`, `odeEx_exercise_a2_bm1`). |
| `Papers/arxiv_2608_00367/ShiftedStability.lean` | §10, Ex 10.3, §13.3, Ex 14.12 | Non-asymptotic-stability of unshifted rank-deficient `T * S * W` (`unshifted_not_asymptotically_stable`), shifted characteristic polynomial and complex spectrum (`shifted_charpoly`, `shifted_spectrum_toComplex`), necessary and sufficient asymptotic stability criteria (`shifted_stability_criterion`, `shifted_stability_criterion_spectralAbscissa`, `shifted_stability_criterion_real`), stability example and exercise (`worked_shifted_stability_ex`, `shifted_stability_exercise`, `shifted_stability_exercise_witness`), forced-system reductions (`forced_observable_reduction`, `forced_lifted_reduction`), and Hurwitz-stable nonnormal transient growth (`nonnormal_transient_growth_ex`). |
| `Papers/arxiv_2608_00367/ProjectionReduction.lean` | §11, Ex 11.2, Ex 14.13 | Petrov–Galerkin reduced equation (`petrovGalerkin_residual_iff`, `petrovGalerkin_ode_iff`), lifted reduced operator spectrum (`lifted_reduced_charpoly`, `lifted_reduced_rootMultiplicity_of_ne_zero`), exact invariant-subspace reduction (`invariant_subspace_reduction`), invariance residual `R = (I - T * W) * L * T` (`invarianceResidual_eq_zero_iff`, `eigenvector_of_invarianceResidual_zero`, `charpoly_dvd_of_invarianceResidual_zero`), 3×3 projection failure and repair (`projEx_failure`, `projEx_residual_frobenius_norm`, `projEx_repair`), and Exercise 14.13 (`exercise_projection_invariance_part_a/b/c`). |

## Building

```bash
lake build
```
