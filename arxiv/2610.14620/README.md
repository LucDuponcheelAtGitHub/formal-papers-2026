# Dimension-Independent Eigenvalue Approximation for Sparse Matrices (`arXiv:2610.14620`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, convergence theorems, and counterexample in Natalia Hajlasz, Christopher Musco, Jonathan Weare, and Robert J. Webber, *Dimension-independent eigenvalue approximation for sparse matrices* (`arXiv:2610.14620`, v1; compiled TeX source `paper.tex`).

## Scope

Every compiled mathematical definition, algorithm, lemma, proposition, theorem, observation, and counterexample in `paper.tex` is formalized in full under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or literature axioms. Sections 2.1 (SuiteSparse plot `fig:entries_viewed`) and 3.2--3.3 (`sec:neon`, `sec:ozone`) report empirical numerical experiments on benchmark and quantum-chemistry matrices; the accompanying mathematical algorithms (`alg:sparsified`, `alg:sparsified_greedy`), sparsity invariant (`L501`), and optimal spectral shift formula (`L513--530`) in Section 3.1 are formalized in Lean.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Dimension-independent eigenvalue approximation for sparse matrices*
- **Author(s)**: Natalia Hajlasz, Christopher Musco, Jonathan Weare, Robert J. Webber
- **Copyright**: Copyright © 2026 Natalia Hajlasz, Christopher Musco, Jonathan Weare, Robert J. Webber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14620 (`arXiv:2610.14620v1`, v1); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2610_14620/Defs.lean) | Vector supports (`vecSupport`), nonzero counts (`vecNnz`), column/row sparsity (`HasMaxColRowNnz`), coordinate embeddings (`embedVec`), principal submatrices (`Matrix.finsetPrincipalSubmatrix`, `embedPrincipalSubmatrix`), and magnitude-ordered Hermitian eigensystems (`IsEigenpair`, `IsLeadingEigenpair`, `IsEigenSystem`). |
| [Truncation.lean](Papers/arxiv_2610_14620/Truncation.lean) | Hard-thresholding top-`m` truncation (`IsTopKTruncation`, `topKTruncate`), best `k`-term `ℓ²` approximation error (`bestSparseApproxSq`), and minimum compressibility index (`minCompressibilityIndex`). |
| [Algorithms.lean](Papers/arxiv_2610_14620/Algorithms.lean) | Neighbor support expansion (`supportExpandStep`, `greedySupportSeq`), unsparsified submatrix selection (`IsGreedySubmatrixOutput`, `alg:greedy`), truncated/sparsified power methods (`IsTruncatedPowerSeq`, `IsSparsifiedPowerAlgSeq`, `eq:deterministic`, `alg:sparsified`), sparsified submatrix selection (`IsSparsifiedSubmatrixSeq`, `IsTruncatedSubmatrixSeq`, `eq:recursion_1`--`eq:recursion_2`, `alg:sparsified_greedy`), Lanczos (`lanczosEstimate`, `IsLanczosOutput`, `alg:lanczos`), and power method (`powerMethod`, `alg:power`). |
| [Spectrum.lean](Papers/arxiv_2610_14620/Spectrum.lean) | Eigenbasis and polynomial expansions, Rayleigh quotient bounds, scaling lemmas, existence and extension of magnitude-ordered eigensystems, flat-vector overlap bound (Section 2.1, `L208--211`), and optimal spectral shift `(E₁ + E_{n-1}) / 2` (Section 3.1, `L513--530`). |
| [LanczosConvergence.lean](Papers/arxiv_2610_14620/LanczosConvergence.lean) | Fourth-kind Chebyshev `W_q` estimates (`one_sub_mul_W_sq_le_two`, `W_eval_half_add_inv`, `eps_div_mul_W_filter_one_sq_ge`), Krylov variational inequality, gap-independent Lanczos theorem (`thm_gap_indep` / `thm:gap_indep`), sparse runtime & access bound (`prop_informal_introduction` / `prop:informal_introduction`), and unsparsified Krylov containment (`krylovSubspace_subset_support_greedySupportSeq`, `abs_lanczos_le_greedySubmatrix`, `abs_greedySubmatrix_le`, `abs_sub_abs_greedySubmatrix_le_lanczos`). |
| [PowerMethod.lean](Papers/arxiv_2610_14620/PowerMethod.lean) | Breakdown-free `Matrix.powerIter` equivalence (`powerMethodLoop_eq_powerIter`) and classical power method convergence (`prop_gapped_power_gapless`, `prop_gapped_power_gapped`, `prop_gapped_power` / `prop:gapped_power`). |
| [SparsifiedPowerSteps.lean](Papers/arxiv_2610_14620/SparsifiedPowerSteps.lean) | Scalar-sign symmetry (`IsTruncatedPowerSeq.smul_real`) and Steps 1--3 of `thm:main_thm`: `truncation_overlap_lower_bound` (`eq:normalized_truncation`), `sparsifiedPower_oneStep_progress` (`eq:spm_overlap_recursion`), and `sparsifiedPower_reach_and_preserve` (`eq:spm_overlap_growth`). |
| [SparsifiedPower.lean](Papers/arxiv_2610_14620/SparsifiedPower.lean) | Step 4 and main convergence theorems `thm_main_thm` (`thm:main_thm`, `eq:deterministic`) and `thm_main_thm_alg` (`alg:sparsified`), projection-error equivalence (`overlap_sq_ge_iff_norm_sub_proj_sq_le`), sparsity invariants (`isSparsifiedPowerAlgSeq_vecNnz_le`, `isTruncatedSubmatrixSeq_vecNnz_le`), and non-diagonal `Fin 20` (`m = 17`) joint non-vacuity witnesses (`exists_nonvacuous_main_thm_witness`, `exists_nonvacuous_main_thm_alg_witness`). |
| [SparsifiedSubmatrix.lean](Papers/arxiv_2610_14620/SparsifiedSubmatrix.lean) | Variational monotonicity (`isSparsifiedSubmatrixStep_variational`, `sparsifiedSubmatrix_rayleigh_mono`), trajectory existence (`exists_isSparsifiedSubmatrixSeq`, `exists_isTruncatedSubmatrixSeq`), and threshold overlap converse (`sparsifiedSubmatrix_above_threshold_nonzero_overlap`). |
| [SubmatrixCounterexample.lean](Papers/arxiv_2610_14620/SubmatrixCounterexample.lean) | `4 × 4` symmetric tridiagonal counterexample (`prop_greedy_negative_thm` / `prop:greedy_negative_thm`) showing complete loss of leading-eigenvector overlap after one iteration when initial squared overlap lies below threshold, plus joint non-vacuity witnesses (`exists_nonvacuous_greedy_negative_witness`, `exists_nonvacuous_above_threshold_witness`). |

## Source Correspondence

| Source Label / Location (`paper.tex`) | Lean Declaration(s) in `Papers.arxiv_2610_14620` |
| :--- | :--- |
| Section 1.1 (`L125--137`) | `vecSupport`, `vecNnz`, `HasMaxColRowNnz`, `subvec`, `embedVec`, `embedColsMat`, `Matrix.finsetPrincipalSubmatrix`, `embedPrincipalSubmatrix`, `IsEigenpair`, `IsLeadingEigenpair`, `IsEigenSystem` |
| Proposition `prop:informal_introduction` (`L151--160`, `L679`) | `prop_informal_introduction`, `vecSupport_lanczosVec_subset` |
| Algorithm `alg:greedy` (`L175--198`) | `supportExpandStep`, `greedySupportSeq`, `IsGreedySubmatrixOutput`, `krylovSubspace_subset_support_greedySupportSeq`, `abs_lanczos_le_greedySubmatrix`, `abs_greedySubmatrix_le` |
| Flat-vector overlap bound (`L208--211`) | `norm_inner_le_sqrt_vecNnz_div_of_abs_eq` |
| Theorem `thm:main_thm` (`L265--294`, `eq:deterministic`, `eq:the_guarantee`, `L308--311`) | `thm_main_thm`, `overlap_sq_ge_iff_norm_sub_proj_sq_le`, `truncation_overlap_lower_bound`, `sparsifiedPower_oneStep_progress`, `sparsifiedPower_reach_and_preserve`, `exists_nonvacuous_main_thm_witness` |
| Sparsified submatrix monotonicity (`eq:recursion_1`--`eq:recursion_2`, `L325--345`) | `IsSparsifiedSubmatrixStep`, `IsSparsifiedSubmatrixSeq`, `isSparsifiedSubmatrixStep_variational`, `sparsifiedSubmatrix_rayleigh_mono`, `exists_isSparsifiedSubmatrixSeq` |
| Proposition `prop:greedy_negative_thm` (`L350--371`, `L1106--1209`) | `prop_greedy_negative_thm`, `exists_nonvacuous_greedy_negative_witness` |
| Threshold converse (`L384--405`) | `sparsifiedSubmatrix_above_threshold_nonzero_overlap`, `exists_nonvacuous_above_threshold_witness` |
| Algorithms `alg:sparsified` (`L460--476`), `alg:sparsified_greedy` (`L478--501`) | `IsSparsifiedPowerAlgSeq`, `IsTruncatedSubmatrixSeq`, `thm_main_thm_alg`, `isSparsifiedPowerAlgSeq_vecNnz_le`, `isTruncatedSubmatrixSeq_vecNnz_le`, `exists_isTruncatedSubmatrixSeq`, `exists_nonvacuous_main_thm_alg_witness` |
| Optimal spectral shift (`L513--530`) | `optimal_shift_maximizes_relative_gap`, `optimal_shift_hermitian_maximizes_relative_gap` |
| Algorithm `alg:lanczos`, Theorem `thm:gap_indep` (`L659--779`) | `lanczosEffDim`, `lanczosMatrixQ`, `lanczosMatrixT`, `IsLanczosOutput`, `lanczosEstimate`, `isLanczosOutput_lanczosEstimate`, `one_sub_mul_W_sq_le_two`, `W_eval_half_add_inv`, `eps_div_mul_W_filter_one_sq_ge`, `abs_lanczosOutput_le`, `lanczosOutput_variational_bound`, `thm_gap_indep` |
| Algorithm `alg:power`, Proposition `prop:gapped_power` (`L788--862`) | `powerMethodLoop`, `powerMethod`, `powerMethodLoop_eq_powerIter`, `prop_gapped_power_gapless`, `prop_gapped_power_gapped`, `prop_gapped_power` |
