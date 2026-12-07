# Formalization of `arXiv:2604.24362`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, linear-system reformulations,
spectral conditioning identities, and practical quantum advantage exclusion pipeline in Lennart
Binkowski's preprint *Practical lower bounds for hybrid quantum interior point methods in linear
programming* (`arXiv:2604.24362`). All declarations live in `namespace Papers.arxiv_2604_24362`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Practical lower bounds for hybrid quantum interior point methods in linear programming*
- **Author(s)**: Lennart Binkowski
- **Copyright**: Copyright © 2026 Lennart Binkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24362 (`arXiv:2604.24362v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algebraic and spectral derivations,
monotonicity properties, and the end-to-end benevolent-assumption lower-bound pipeline from
Sections 3–6 of `arXiv:2604.24362`, reusing canonical carriers from `Mathlib`, `TauCeti`, and
`CslibFrontier` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`,
`CslibFrontier.Foundations.Quantum.{Measurement,Bipartite}`, `TauCeti.Analysis.Normed.Ring.StableSequence`,
`TauCeti.Analysis.InnerProductSpace.{CourantFischer,SingularValues}`,
`TauCeti.Analysis.Matrix.EuclideanLin`, `Mathlib.Analysis.Matrix.Spectrum`,
`Mathlib.Analysis.CStarAlgebra.Matrix`, `Mathlib.RingTheory.Polynomial.Chebyshev`, and
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`).

Two cited external quantum resource bounds enter the paper's pipeline without proof in
`arXiv:2604.24362`: the Chebyshev QLSA oracle-query lower bound (Lemma 1,
`main.tex:422-433`, citing Lefterovici et al. Lemma 5) and the copy-access state-tomography sample
lower bound `(d - 1) / ε²` (`main.tex:442`, citing Haah et al. 2017). Rather than introducing
axioms, the end-to-end exclusion theorems take these two quantitative inequalities explicitly as
hypotheses (`chebyshevQueryCount s κ ε nQAA ≤ Qactual` and `((d : ℝ) - 1) / ε ^ 2 ≤ Ttomo`) and
deduce the complete runtime exclusion conclusion under standard Lean axioms. Monotonicity and
antitonicity of `chebyshevQueryCount` and `quantumCycleLowerBound` are proved under the explicit
logarithm domain conditions `0 < ε < γ` and `ε < 4` (satisfied throughout the paper's `ε₀ = 10⁻¹`,
`s ≥ 1`, `κ ≥ 1` benchmark regime); OSS basic-row sparsity is proved for the exact `m × (n - m)`
block `F̄ = A_B⁻¹ A_N` (`main.tex:242`, `ossMatrix_basic_rowSparsity_eq`); and MNES conditioning
handles both the `n - m ≥ m` and rank-deficient `n - m < m` regimes
(`mnesCanonical_condNumber_eq_of_le`, `mnesCanonical_condNumber_eq_of_lt`). Section 5's empirical
benchmark measurements against HiGHS across the eight LP instance families (Figures 2–3) are
experimental evaluations outside deductive formalization.

## Module Map & Source Correspondence

| Module | Source section (`main.tex`) | Main declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2604_24362.Defs` | §§3.1–3.2, 4.1–4.3 | `PrimalFeasible`, `DualFeasible`, `NewtonSystem`, `nesMatrix`, `mnesMatrix`, `nullSpaceMatrix`, `ossMatrix`, `ossSquareMatrix`, `matrixSparsity`, `hermitianDilation`, `matrixSigmaMax`, `matrixSigmaMin`, `matrixCondNumber`, `amplitudeState`, `flagSuccessState`, `sparseEntryOracle`, `sparseIndexOracle`, `chebyshevQueryCount`, `quantumCycleLowerBound` |
| `Papers.arxiv_2604_24362.LinearProgramming` | §§3.1, 4.3 (`main.tex:161-218, 481`) | `weak_duality`, `duality_gap_eq_dotProduct`, `complementary_slackness_iff`, `strong_duality`, `standardFormReduction_feasible_iff`, `twoSidedBound_slack_iff`, `exists_invertible_column_basis`, `nesMatrix_isHermitian`, `nesMatrix_posDef`, `nesMatrix_isUnit`, `nes_inexact_residual_propagation`, `nes_exact_iff_newtonSystem` |
| `Papers.arxiv_2604_24362.NewtonSystems` | §§3.1, 4.3 (`main.tex:220-263, 467, 492-502, 524`) | `mnesMatrix_eq_reduced`, `mnesRhs_eq_expanded`, `mnesMatrix_posDef`, `mnes_inexact_residual_transfer` (Mohammadisiahroudi et al. Lemma 4.1), `mnesMatrix_canonicalInit_eq_one_add_mul_transpose`, `mul_nullSpaceMatrix_eq_zero`, `nullSpaceMatrix_col_linearIndependent`, `mem_ker_iff_exists_nullSpaceMatrix_mulVec` (Mohammadisiahroudi et al. Lemma 2.1), `ossSquareMatrix_isUnit`, `oss_inexact_feasibility_preservation`, `oss_exact_iff_newtonSystem`, `mnesMatrix_sparsity_le`, `ossMatrix_left_colSparsity_eq`, `ossMatrix_right_colSparsity_eq`, `ossMatrix_basic_rowSparsity_eq`, `ossMatrix_nonbasic_rowSparsity_eq`, `matrixSparsity_pos_of_isUnit` |
| `Papers.arxiv_2604_24362.SpectralConditioning` | Footnote 2 (`main.tex:423`), §4.3 (`main.tex:522-537`) | `toEuclideanCLM_norm_eq_matrixSigmaMax`, `matrixCondNumber_eq_sigmaMax_div_sigmaMin`, `one_le_matrixCondNumber`, `matrixCondNumber_eq_eigMax_div_eigMin_of_posDef`, `hermitianDilation_isHermitian`, `hermitianDilation_isUnit_iff`, `hermitianDilation_sparsity_eq`, `hermitianDilation_sigmaMax_eq`, `hermitianDilation_sigmaMin_eq`, `hermitianDilation_condNumber_eq`, `one_add_mul_transpose_eigenvalues_eq`, `mnesCanonical_condNumber_eq_of_le`, `mnesCanonical_condNumber_eq_of_lt`, `ritz_le_matrixSigmaMax`, `matrixSigmaMin_le_ritz`, `matrixSigmaMin_le_finset_inf_unit_sample`, `condNumber_lower_bound_of_sigma_bounds`, `mnesCanonical_condNumber_lower_bound`, `mnesCanonical_condNumber_lower_bound_of_lt` |
| `Papers.arxiv_2604_24362.QuantumLowerBound` | §§3.2, 4.1–4.2, 5, 6 (`main.tex:288-305, 371-465, 551-588`) | `amplitudeState_norm_eq_one`, `flagSuccessState_condState_one`, `flagSuccessState_prob_eq_norm_sq`, `chebyshevT_recurrence`, `chebyshevT_unique_of_eval_cos`, `iterativeRefinement_exact_correction`, `iterativeRefinement_inexact_residual`, `sparseEntryOracle_involutive`, `sparseIndexOracle_bijective`, `quantumCycleLowerBound_eq_tomography_mul_qlsa`, `chebyshevInnerCeil_pos`, `chebyshevOuterCeil_ge_two`, `chebyshevQueryCount_mono_nQAA`, `chebyshevQueryCount_mono_kappa`, `chebyshevQueryCount_antitone_eps`, `quantumCycleLowerBound_mono_dim`, `quantumCycleLowerBound_mono_gamma`, `quantumCycleLowerBound_antitone_eps`, `tomography_irreducible_floor`, `benevolent_pipeline_cycle_lower_bound`, `practical_quantum_advantage_excluded`, `mnes_practical_advantage_excluded_of_le`, `mnes_practical_advantage_excluded_of_lt`, `oss_practical_advantage_excluded` |
| `Papers.arxiv_2604_24362.Witnesses` | Non-degenerate joint witnesses | `witnessLP1_joint_nonvacuity` (`2 × 3`, `n - m < m`), `witnessLP2_joint_nonvacuity` (`2 × 4`, `n - m ≥ m`, MNES & OSS + Hermitian dilation) |
