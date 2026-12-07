# Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiale Tang and Bin Zhu, *"Line Spectral Estimation Using a G-Filter:
Atomic Norm Minimization with Multiple Output Vectors"* (`arXiv:2601.18279v1`, compiled source
`G-filter-MOV-v1.tex`).

All definitions, intermediate lemmas, propositions, examples, and main theorems are formalized
completely and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2601_18279`.

## Formalization Notes

Formalized source: Jiale Tang and Bin Zhu, *"Line Spectral Estimation Using a G-Filter: Atomic
Norm Minimization with Multiple Output Vectors"*, `arXiv:2601.18279v1`
(`G-filter-MOV-v1.tex`).

### Summary

All compiled definitions, examples, propositions, and theorems of `arXiv:2601.18279v1` are
formalized faithfully as stated, with one implicit side condition made explicit below:

- **Section 2**: The state-space G-filter transfer function (3), reachability rank criterion,
  Jordan and two-pole filter bank formulas (Examples 1 and 2), Hermitian square-root normalization
  (Remark 1), and transient decay bound (Remark 2) hold as stated.
- **Section 3.2**: The spectral measure covariance operator (14), linear subspace characterization
  (16) (Ferrante–Ramponi–Ticozzi 2012, Prop. 3.2), Carathéodory–Fejér-type decomposition
  (Theorem 1, unique up to permutation of the frequency–weight pairs), and eigenvector nullspace
  root localization (18) hold as stated.
- **Sections 3.1 & 3.3**: The MOV atomic norm (13), exact SDP reformulation (Theorem 2,
  Equation (19)), and noisy ANM–SDP equivalence (Equations (20) and (21)) hold as stated.

### Implicit Side Condition Made Explicit

- **Nullspace polynomial global-minimum formulation (Section 3.2, Equation (18))**:
  In `Papers/arxiv_2601_18279/CovarianceDecomposition.lean`, the zero-set characterization
  `gFilterNullPolyEval_eq_zero_iff` proves that the frequencies $\{\theta_k\}_{k=1}^r$ are
  precisely the roots of the nonnegative function $d(e^{i\theta}, e^{-i\theta})$ in Equation (18)
  on $[0, 2\pi)$ for all $r < n$, including the degenerate case $r = 0$ (where the set of roots is
  empty and $d$ is strictly positive). The global-minimum formulation
  `isMinOn_gFilterNullPolyEval_iff` makes explicit the implicit side condition `0 < r` so that
  the global minimum value on $[0, 2\pi)$ is $0$ and is attained precisely at
  $\{\theta_k\}_{k=1}^r$ (whereas for $r = 0$, $d$ still attains a positive global minimum on
  $[0, 2\pi)$ outside the empty frequency set).

## Source & Attribution

- **Title**: *Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors*
- **Author(s)**: Jiale Tang, Bin Zhu
- **Copyright**: Copyright © 2026 Jiale Tang, Bin Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18279 (`arXiv:2601.18279v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

1. `Papers/arxiv_2601_18279/SignalModel.lean` — Section 2:
   - Cisoidal signal model (Equation (1)): `cisoidSignal`, `noisyCisoidSignal`,
     `cisoidAmpVec`, `cisoidAmpMatrix`.
   - Discrete-time Schur-stable reachable state-space G-filters (Equations (2)–(3)):
     `IsComplexSchurStable`, `IsReachablePair`, `IsGFilter`, `gFilterTransfer`, `gFilterFreqVec`,
     `gFilterMatrix`.
   - Full column rank and invertibility of `gFilterMatrix` for distinct frequencies in
     $[0, 2\pi)$ (`card_zeros_gFilterFreqVec_lt`, `mulVec_injective_gFilterMatrix`,
     `rank_gFilterMatrix`, `isUnit_gFilterMatrix`).
   - Steady-state and zero-initial-state multi-snapshot filtering (Equations (7)–(9), Remark 2):
     `gFilterSteadyState`, `gFilterSteadyStateMatrix`, `gFilterZeroInitState`,
     `IsComplexSchurStable.exists_pow_norm_lt`,
     `IsComplexSchurStable.gFilterZeroInitState_sub_cisoid`.
2. `Papers/arxiv_2601_18279/JordanExamples.lean` — Section 2 Examples & Remark 1:
   - Single-pole Jordan bandpass filter bank (Example 1, Equation (4)) and delay filter
     specialization ($p_1 = 0$):
     `jordanFilterMatrix`, `jordanFilterVec`, `isReachablePair_jordanFilterMatrix`,
     `isComplexSchurStable_jordanFilterMatrix`, `isGFilter_jordanFilterMatrix`,
     `gFilterTransfer_jordanFilterMatrix`, `gFilterTransfer_jordanFilterMatrix_zero`,
     `gFilterZeroInitState_jordanFilterMatrix_zero`,
     `norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt`,
     `isMaxOn_norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq`.
   - Two-pole block-diagonal multi-passband G-filter (Example 2):
     `twoPoleFilterMatrix`, `twoPoleFilterVec`, `isGFilter_twoPoleFilterMatrix`,
     `gFilterTransfer_twoPoleFilterMatrix_inl`, `gFilterTransfer_twoPoleFilterMatrix_inr`,
     `norm_toLp_gFilterFreqVec_twoPoleFilterMatrix_sq`.
3. `Papers/arxiv_2601_18279/MatrixFactorization.lean` — Matrix-analytic prerequisites for
   Remark 1 and Section 3:
   - Discrete-time Stein/Lyapunov series and Hermitian square-root filter normalization
     $A A^* + \mathbf{b}\mathbf{b}^* = I$ (Remark 1): `complexSteinSeries`,
     `existsUnique_sub_mul_conjTranspose_eq`, `exists_hermitian_sqrt_normalization`.
   - Rank-one orthogonal projection $\Pi_{\mathbf{b}} = \mathbf{b}\mathbf{b}^*/(\mathbf{b}^*\mathbf{b})$,
     unitary Gram equivalence, unitary diagonalization on $\mathbb{T}$, Pisarenko rank-one drop,
     and complex block-PSD generalized Schur factorization:
     `rankOneProj`, `mul_conjTranspose_eq_iff_exists_unitary`,
     `exists_unitary_mul_diagonal_exp_of_mem_unitaryGroup`,
     `exists_pos_posSemidef_rank_lt_of_posDef`, `posSemidef_fromBlocks_mul_conjTranspose`,
     `exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks`.
4. `Papers/arxiv_2601_18279/CovarianceSubspace.lean` — Section 3.2:
   - Spectral measure covariance operator $\Gamma$ (Equation (14)), signed covariance
     operator, spectral density covariance operator, positive semidefiniteness, and discrete
     Dirac evaluation: `gFilterCovarianceOp`, `gFilterSignedCovarianceOp`,
     `gFilterDensityCovarianceOp`, `posSemidef_gFilterCovarianceOp`,
     `gFilterCovarianceOp_sum_dirac`,
     `exists_finite_measures_gFilterDensityCovarianceOp_eq_signed`.
   - Linear subspace characterization (Equation (16), forward direction of
     Ferrante–Ramponi–Ticozzi 2012 Prop. 3.2): `IsGFilterCovarianceSubspace`,
     `gFilterFreqVec_mul_conjTranspose_sub_conj`,
     `isGFilterCovarianceSubspace_gFilterCovarianceOp`,
     `isGFilterCovarianceSubspace_gFilterSignedCovarianceOp`.
5. `Papers/arxiv_2601_18279/CovarianceDensityConverse.lean` — Section 3.2:
   - Converse direction of Ferrante–Ramponi–Ticozzi (2012, Prop. 3.2): realization of every
     matrix in `IsGFilterCovarianceSubspace` by a continuous real-valued power spectral density
     and finite signed spectral measures:
     `exists_continuous_density_gFilterCovarianceOp_of_isGFilterCovarianceSubspace`,
     `isGFilterCovarianceSubspace_iff_exists_finite_measures`.
6. `Papers/arxiv_2601_18279/CovarianceDecomposition.lean` — Section 3.2:
   - Carathéodory–Fejér-type decomposition (Theorem 1, Equation (17)): existence
     (`exists_cf_decomp_of_isGFilterCovarianceSubspace`,
     `exists_cf_decomp_of_gFilterCovarianceOp`), uniqueness up to permutation (`unique_cf_decomp`),
     combined existence and uniqueness (`existsUnique_cf_decomp_of_gFilterCovarianceOp`), and
     Pisarenko full-rank reduction (`exists_cf_decomp_of_posSemidef`).
   - Eigenvector nullspace polynomial root characterization (Equation (18), Georgiou
     2000 Prop. 2): `gFilterNullPolyEval`, `gFilterNullPolyEval_nonneg`,
     `gFilterNullPolyEval_eq_zero_iff`, `isMinOn_gFilterNullPolyEval_iff`,
     `exists_isometry_nullspace_of_cf_decomp`.
7. `Papers/arxiv_2601_18279/AtomicNormSDP.lean` — Sections 3.1, 3.3, and 4:
   - G-filter MOV atomic set (Equation (12)) and weighted atomic norm
     (Equation (13)): `gFilterAtom`, `isGFilterAtom`, `gFilterAtomicSet`,
     `gFilterAtomicNorm`, `gFilterAtomicNorm_nonneg`, `gFilterAtomicNorm_zero`,
     `gFilterAtomicNorm_smul`, `gFilterAtomicNorm_add_le`, `gFilterMatrix_mul_le`.
   - Theorem 2: exact equivalence between the MOV atomic norm and
     the semidefinite program (19) (`gFilterAtomicNorm_eq_noiselessSDPOptVal`,
     `gFilterAtomicNorm_eq_noiselessSDPOptVal_of_cisoidSignal`) and noisy denoising SDP equivalence
     (20) / (21) (`inf_noisyANMObj_eq_inf_noisySDPObj`).
   - Section 4 simulation hyperparameter definitions (Equation (22), Sections
     4.1–4.2): `fftResolution`, `regParamAlpha`, `regParamBeta`, `heuristicRegParamLambda`,
     `IsNumericalRankIndex` (empirical Monte Carlo MATLAB/CVX plots in Figs. 1–6 are simulation
     experiments; theoretical passband gain properties for Figs. 1–2 are proved in
     `JordanExamples.lean`).
8. `Papers/arxiv_2601_18279.lean` — Root export module re-exporting all seven submodules.
