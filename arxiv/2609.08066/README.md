# Finite-Precision Symmetric Krylov Methods (`arXiv:2609.08066`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohit Sinha**, *"Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige Identities, and a Variable-Block Lanczos Model"* (`arXiv:2609.08066`, `2026-09-08`).

## Formalization Notes

None.

All definitions, assumptions, lemmas, propositions, theorems, corollaries, algorithms, and analytical remarks in the compiled LaTeX source (`main.tex`, `arXiv:2609.08066`, `2026-09-08`) formalized cleanly under their stated mathematical hypotheses with no mathematical discrepancies identified.

## Source & Attribution

- **Title**: *Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige Identities, and a Variable-Block Lanczos Model*
- **Author(s)**: Mohit Sinha
- **Copyright**: Copyright © 2026 Mohit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08066 (`arXiv:2609.08066v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification status**: Every theorem, proposition, lemma, corollary, algorithm, assumption, and remark in the compiled LaTeX source (`main.tex`) compiles with zero `sorry`s and relies strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.
- **Namespace isolation**: All formal definitions, lemmas, theorems, scoped notations, and witnesses reside inside `namespace Papers.arxiv_2609_08066`.
- **Empirical & reproducibility sections**: Numerical convergence experiments (`fig:sd`, `fig:cg-lanczos-strakos`, `fig:bits`, `fig:localorth`, `fig:blockpaige`), the 40,970-parameter matrix-free softmax-Hessian benchmark in Section 6.4 (`sec:hessian-experiment`), and the prose summary of companion proof artifacts in Section 7 (`sec:certificates`) are empirical or descriptive accounts outside the mathematical theorem inventory; all mathematical content from every analytical section and structural diagram (`fig:cg-lanczos`, `fig:block-architecture`) is formally proved.
- **Formalization notes**: None discovered (`## Formalization Notes`).

## Module Map & Source Correspondence

All modules reside under `Papers/arxiv_2609_08066/` and are re-exported by [`Papers/arxiv_2609_08066.lean`](Papers/arxiv_2609_08066/).

### Floating-Point Foundations & Stored Krylov Recurrences (Section 2)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `FloatModel.lean` | Scalar binary round-to-nearest (`rnBinade`), normal-range representability (`IsNormalBinaryFloat`, `InNormalRange`), Higham's $\gamma_s$ constant, and permutation-ordered floating-point summation (`flSumPermOp`). |
| `MatrixNorms.lean` | Entrywise-to-spectral norm ratio $c_A = \Vert \lvert A\rvert\Vert_2 / \Vert A\Vert_2 \in [1, \sqrt{n}]$, relative and matrix-only backward errors (`relBackwardError`, `matrixOnlyBackwardError`), Rigal–Gaches optimality, `invEnergyNorm`, and Kantorovich contraction. |
| `FloatVectorOps.lean` | Concrete permutation-ordered and left-to-right vector inner products (`flDotPermOp`, `flDotOp`), matvecs (`flMulVecPermOp`, `flMulVecOp`), vector updates (`flAxpyOp`, `flSubAxpyOp`), and block matrix operations (`flMatMulPermOp`, `flMatSymAvgOp`, `flMatSubTwoOp`) with Higham forward bounds. |
| `KrylovRecurrences.lean` | Algorithm 1 steepest descent (`sdIter`), Hestenes–Stiefel CG (`hscgIter`), direct scalar Lanczos–Galerkin (`lanczosStep`, `lanczosTridiag`), and $\nu$-pass MGS reorthogonalization (`lanczosMGSReorthStep`). |
| `ScaleInvariance.lean` | Exact dyadic scale invariance of stored CG and steepest-descent residual recurrences (Proposition 1: `hscg_scale_invariance`, `sd_scale_invariance`, `*_rnBinade`), plus a $2\times 2$ witness. |

### Steepest Descent in Finite Precision (Section 3)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `SteepestDescent.lean` | Exact representable period-2 rounding cycle (Theorem 1: `sd_two_cycle`), one-step perturbation error (Lemma 1: `sd_one_step_error`, `sd_one_step_error_inNormalRange`), geometric residual decrease (Theorem 2: `sd_residual_geometric_convergence`, `sd_iter_geometric_convergence_inNormalRange`), sharper positive-diagonal condition (Remark 1: `sd_diagonal_geometric_convergence`), and IEEE-754 binary64 witness (`sd_binary64_nonvacuity_witness`). |

### CG vs. Direct Lanczos–Galerkin & Spectral Convergence Envelopes (Section 4)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `CgLanczosSeparation.lean` | Exact $2 \times 2$ divergence between four-step Hestenes–Stiefel CG (`x_4 = A^{-1} b`) and two-step direct Lanczos–Galerkin (`T_2 y = H e_1` inconsistent; Theorem 3: `cg_lanczos_separation`), one- and two-pass MGS persistence (Corollary 1: `cg_lanczos_reorthogonalization`), Paige step-one local orthogonality (Proposition 2: `paige_step_one_loss_of_orthogonality`), and binary64 witness (`cg_lanczos_separation_binary64_witness`). |
| `SpectralEnvelope.lean` | A posteriori Ritz residual bound and positive definiteness of $T_k$ (Proposition 3: `computed_ritz_residual_bound_and_posDef`), and common Chebyshev enlarged-model convergence envelopes with stored CG/Lanczos transfer (Proposition 4: `enlarged_model_cg_residual_bounds`, `stored_cg_residual_ratio_le_enlarged_model`, `direct_lanczos_true_residual_norm_le_enlarged_model`). |

### Sufficient Precision, Curvature-Loss Obstruction & Spectral Intervals (Section 5)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `CgBitBoundDefs.lean` | Exact CG trajectory equivalence to `Matrix.cgIterate`, error/selector constants, Algorithm 2 (`testedCgRun`), and scaled floating-point range assumption (`CgRangeAssumption`, `cgRangeAssumption_rnBinade`). |
| `CgBitBoundCircuit.lean` | Geometric-sum error propagation (`circuitErr`), step bounds for `+`, `-`, `*`, FMA, `/` (`abs_fl_*_circuit_step`), left-to-right vector circuit error accumulation, and exact CG pre-convergence norm bounds. |
| `CgBitBoundProof.lean` | Finite-precision CG forward perturbation induction (`cg_trajectory_error_before_good`), stopping-test perturbation & acceptance margin (`testedCgPhi_good_margin`), and sufficient-precision backward-error theorem (Theorem 4: `cg_sufficient_precision_backward_error`). |
| `CgBitBoundAsymptotics.lean` | Explicit sufficient bit count (Corollary 2: `cgSufficientPrecision`, `cg_bit_count_backward_error`), $O(n^3 \log(2 + n\kappa_2(A)/\varepsilon))$ asymptotic bound (`cgSufficientPrecision_zero_init_order`), and concrete $2\times 2$ SPD witness (`cg_bit_bound_fin_two_witness`). |
| `CgPrecisionExample.lean` | Exact $2 \times 2$ zero-denominator CG curvature-loss matrix (Proposition 5: `cg_curvature_loss_posDef_and_cond`, `cg_curvature_loss_zero_denom`), worst-case condition-number bit lower bound (Corollary 3: `cg_curvature_bit_lower_bound`), and Lagrange interpolation bound on disjoint spectral intervals (Lemma 2: `uniform_smallness_disjoint_intervals`, `tendsto_intervalLebesgueFactor_two`, `tendsto_first_order_interval_lower_bound`). |

### Variable-Block Lanczos, Enlarged Model, Block Paige & Ritz Ghosts (Section 6)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `BlockLocal.lean` | Finite-precision arithmetic and QR/SVD assumptions (`BlockStepArithmetic`, `BlockStepOrthogonalization`), local arithmetic errors (Lemma 3: `block_arithmetic_errors`), thresholded factorization (Lemma 4: `thresholded_factorization`), current-block coefficient bound (Lemma 5: `current_block_coefficient_bound`), and local variable-block recurrence (Theorem 5: `local_block_recurrence`). |
| `BlockSymmetrisation.lean` | Orthogonal range projectors (`orthProj`) and symmetrization coupling bounds across block update orders (Proposition 6: `block_symmetrisation_*`). |
| `BlockRankSelection.lean` | Numerical rank (`numericalRank`), new/old subspace decomposition and singular-value sandwich bounds (Proposition 7: `prop_rank_selection`, `rank_decision_error_bound`), and affine coupling growth envelope with cumulative-product exponential accumulation (Lemma 6: `coefficient_envelope`, `coefficient_envelope_growth_bound`, `blockCumulativeProd_le_exp_*`). |
| `BlockGlobalDefs.lean` | Variable-width block indexing (`BlockIdx`, `blockInj`, `blockHorizConcat`, `blockVertConcat`, `blockSubmatrix`), block-tridiagonal structure (`IsBlockTridiag`), cross-Gram `U` (`blockStrictUpperGram`), and commutator `M` (`blockGlobalM`). |
| `BlockGlobalNorms.lean` | Spectral norm bounds (`‖M‖_2 ≤ μ`, diagonal maximum `ζ`), polar block normalization (`polarGramSqrt`, `polarNormalizedBlock`, `polarBoundaryH`, `polarTransportedF`), transported adjacent/terminal bounds, and the diagonal maximum bound. |
| `BlockGlobalModel.lean` | Neumann inverse `C = (I + U)^{-1}` and contraction `K = I - C`, exchange identity (`blockNeumann_exchange`), enlarged symmetric model (Theorem 6: `block_global_enlarged_lanczos`), and boundary factorization (Corollary 5: `block_boundary_factorization`, `block_boundary_exact_variable_lanczos`). |
| `BlockExactClusters.lean` | Kronecker characteristic polynomial and root multiplicity (`(J ⊗ I_d).charpoly = J.charpoly ^ d`), spectral probability measure `ν_Q` (`spectralBlockMeasure`), exact-arithmetic block Ritz clusters and Schur-complement deflation (Proposition 8: `exact_clusters_deflation`), and Weyl interval / a posteriori Ritz bound (`weyl_and_posteriori_of_enlarged_lanczos`). |
| `BlockPaigeFreedom.lean` | Exact dimension counts ($m + \binom{m}{2}$ equations vs. $sm + \binom{m}{2}$ unknowns), unique solution for $s = 1$ (`prop_block_paige_dof_unique_one`), and affine solution space of direction dimension $m(s - 1)$ for $1 \le s$ (Proposition 9: `prop_block_paige_dof`). |
| `BlockPaige.lean` | Block Paige identities (Theorem 7: `block_paige_identities`, `paige_system_satisfied_of_block_paige`), residual and orthogonality consequences (Corollary 6: `cor_block_paige_consequences`), inexact operator perturbations (Corollary 4: `inexact_total_error_le`, `cor_inexact_paige`), SPD $M$-preconditioned coordinate reduction (`precond_column_solve_error_le`, `precond_block_solve_error_le`, `precond_inexact_paige`), and joint rational witness (`block_paige_joint_witness`). |
| `RitzOverlap.lean` | Gram commutator (`ritzGramCommutator_eq_residual`), inter-block overlap recurrence (`block_overlap_recurrence`), additional Ritz values via Courant–Fischer on $(T - cI)^2$ (Theorem 8: `additional_ritz_values`), and orthogonal basis equivariance (`thresholdedLeftSingularSubspace_ritzOverlapWZ_mul_orth`). |
| `RitzGhosts.lean` | Chronological overlap accumulation and singular-value monotonicity (`accumulated_ritz_overlap`, `ritzAccumulatedWZ_singularValue_mono`), ghost multiplicity (`ghostMultiplicity`), spectral projector `P_I`, Eckart–Young physical-rank ghost bound (Corollary 7: `physical_rank_ghosts`, `additional_ritz_values_physical_rank_ghosts`), and concrete `q = 2 > r = 1` Ritz ghost witness (`ritz_ghosts_witness`). |

## Verification

On a clean checkout, build and inspect the full formalization and axiom usage via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_08066'
lake exe axioms --module 'Papers.arxiv_2609_08066'
```

## Related formalizations

- **Companion Lean formalization (Mohit Sinha)** ([https://github.com/math-experiments/finite-precision-krylov-lean](https://github.com/math-experiments/finite-precision-krylov-lean)) — Original Lean formalization referenced in arXiv:2609.08066; this Lean 4 package is an independent AI-generated formalization from the paper.
