# Primary decompositions via exponent matrices (`arXiv:2609.25409`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `Primary_decompositions_via_exponent_matrices.tex` (`arXiv:2609.25409`, version of 2026-09-21).

All items below concern statements in the compiled preprint and include compiling Lean counterexamples satisfying the standing hypotheses of the surrounding sections together with the corresponding amended theorems in `namespace Papers.arxiv_2609_25409`.

### 1. Uniqueness of minimal irreducible decompositions in Noetherian rings

- **Source location**: Section 2.1 (`Primary_decompositions_via_exponent_matrices.tex:100-101`, `arXiv:2609.25409`).
- **Note**: The text states: *"By [AtMa, Exercise 7.19], any minimal irreducible decomposition is unique up to permuting its irreducible factors."* In an arbitrary commutative Noetherian ring (even `ℚ[x, y]`), Exercise 7.19 of Atiyah and Macdonald establishes uniqueness of the *number* of irreducible components (and of their associated primes), whereas the irreducible ideals themselves need not be unique when non-monomial irreducible ideals are allowed.
- **Counterexample (`Papers/arxiv_2609_25409/IrreducibleDecomposition.lean`)**: `irred_decomp_not_unique_counterexample` exhibits the proper nonzero monomial ideal `I = ⟨x^2, x y, y^2⟩` in `ℚ[x, y]` (`MvPolynomial (Fin 2) ℚ`) together with two distinct minimal irreducible decompositions `{⟨x^2, y⟩, ⟨x, y^2⟩}` and `{⟨x^2, x + y⟩, ⟨x, y^2⟩}`.
- **Amended statement (`Papers/arxiv_2609_25409/MaximalStandardMonomials.lean`)**: Uniqueness up to set equality (i.e. up to permuting the finite list of factors) holds when the irreducible components are monomial ideals (equivalently pure variable-power ideals `purePowerIdeal K a`): `irredPurePowerDecomp_eq_irreduciblePureFactors` and `monomial_isMinimalIrreducibleDecomposition_unique` show that the underlying set of any such minimal irreducible decomposition of `I` equals `IrreduciblePureFactors I`.

### 2. Subscript index in the Alexander difference formula

- **Source location**: Section 2.1.2 (`Primary_decompositions_via_exponent_matrices.tex:118-121`, `arXiv:2609.25409`).
- **Note**: The displayed definition of `a \ b` prints `a_i \ b_i := a_1 + 1 - b_1` in the `b_i > 0` branch (with fixed subscript `1` instead of `i`), whereas the subsequent calculation in Example `\ref{exm-alexanderduality}` (`lines 133-135`) evaluates `a_i + 1 - b_i` coordinatewise.
- **Counterexample (`Papers/arxiv_2609_25409/AlexanderDuality.lean`)**: `literalAlexDiff_counterexample` defines `literalAlexDiff` and `literalAlexDual` using the literal `a_1 + 1 - b_1` branch and proves on Example `\ref{exm-alexanderduality}` (`I = ⟨x^2 y, y z^2⟩` in `ℚ[x, y, z]`, `a = (2, 1, 2)`) that every minimal generator of `I` divides `x^2 y z^2`, yet `(I^{[a]})^{[a]} ≠ I`.
- **Amended statement (`Papers/arxiv_2609_25409/AlexanderDuality.lean`)**: Using the coordinatewise branch `a i + 1 - b i` (`alexDiff` and `alexDual`) restores the involution `alexDual_alexDual` and the resulting decomposition theorems `eq_iInf_alexDual_purePowerIdeal`, `alexDual_irreducible_primary_decomposition`, and `exists_isMinimalIrreducibleDecomposition_alexDual`, matching `exm_alexanderduality`.

### 3. Pairwise subset filtering in the Appendix Macaulay2 procedure

- **Source location**: Section 4 / Appendix (`Primary_decompositions_via_exponent_matrices.tex:512-527`, `arXiv:2609.25409`).
- **Note**: The Macaulay2 helper `irredundantIdeals = L -> (select(L, J -> not any(L, I -> I != J and isSubset(I, J))))` is documented as reducing `L` *"to a minimal intersection"*, and `computeIntersection` applies it to the `2^n - 1` ideals from Algorithm `\ref{alg-exp}`. Filtering pairwise strict inclusions removes `⊤` (when the intersection is proper) and preserves both the intersection and pairwise-distinct radicals (`pairwiseIrredundantFinset_algComponentFinset`), yielding a finite primary decomposition; however, it need not remove an ideal `J` that contains the intersection of two or more remaining components without containing any single remaining component individually.
- **Counterexample (`Papers/arxiv_2609_25409/ExponentMatrix.lean`)**: `pairwiseIrredundant_not_minimal_counterexample` constructs the nonzero proper monomial ideal `I = ⟨x^2 y, y^2 z, z^2 x, x y z⟩` in `ℚ[x, y, z]` together with its `4 × 3` exponent matrix `E`, verifies `IsExponentMatrixOf E I`, proves that `pairwiseIrredundantFinset (algComponentFinset ℚ E)` retains all four ideals `Q₀ = ⟨x^2, y^2, z^2, x y z⟩`, `Q₁ = ⟨y, z^2⟩`, `Q₂ = ⟨x^2, z⟩`, and `Q₃ = ⟨x, y^2⟩`, and proves `¬ I.IsMinimalPrimaryDecomposition (pairwiseIrredundantFinset (algComponentFinset ℚ E))` because `Q₁ ⊓ Q₂ ⊓ Q₃ ≤ Q₀`.
- **Amended statement (`Papers/arxiv_2609_25409/ExponentMatrix.lean`)**: Iteratively removing ideals containing the intersection of the remaining factors (`alg_exponent_matrix_minimal_decomposition` and `exists_subset_properSubsets_isMinimalPrimaryDecomposition`, via `exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal` in `ExponentDecomposition.lean`) always produces a genuine minimal primary decomposition of `I`.

## Source & Attribution

- **Title**: *Primary decompositions via exponent matrices*
- **Author(s)**: Jacob Miller
- **Copyright**: Copyright © 2026 Jacob Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25409 (`arXiv:2609.25409v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, algorithms, worked examples, and the Appendix Macaulay2 construction from `Primary_decompositions_via_exponent_matrices.tex` (`arXiv:2609.25409`). All declarations reside in `namespace Papers.arxiv_2609_25409` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conjectures.

Mathematical objects are stated directly on canonical `Mathlib` and `PaperLib` carriers, including `MvPolynomial`, `Ideal.IsPrimary`, `Ideal.IsPPrimary`, `Ideal.IsMinimalPrimaryDecomposition`, `Ideal.associatedPrimes`, `InfIrred`, `Matrix`, and the monomial ideal API (`IsMonomialIdeal`, `minimalMonomialExponents`, `minimalMonomialFinset`, `purePowerIdeal`, `coordVarIdeal`, `iDegree`) from `PaperLib.RingTheory.MvPolynomial.AssociatedPrimes`.

Three mathematical discrepancies noted in the compiled source text are documented in `## Formalization Notes` alongside compiling Lean counterexamples and amended theorems.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (`Irreducible decompositions`) & Section 2.1.1 (`Splitting algorithm`, Example 2.1) | [IrreducibleDecomposition.lean](Papers/arxiv_2609_25409/IrreducibleDecomposition.lean) | `IsMinimalIrreducibleDecomposition`, `exists_isMinimalIrreducibleDecomposition`, `infIrred_purePowerIdeal`, `isMonomialIdeal_infIrred_iff_exists_purePowerIdeal`, `primary_not_infIrred_example`, `irred_decomp_not_unique_counterexample`, `splitting_eq_inf`, `exm_splitting` |
| Section 2.1.2 (`Alexander duality`, Example 2.2) | [AlexanderDuality.lean](Papers/arxiv_2609_25409/AlexanderDuality.lean) | `alexDiff`, `alexDual`, `alexDual_alexDual`, `eq_iInf_alexDual_purePowerIdeal`, `alexDual_irreducible_primary_decomposition`, `exists_isMinimalIrreducibleDecomposition_alexDual`, `literalAlexDiff_counterexample`, `exm_alexanderduality` |
| Section 2.1.3 (`Slice algorithm`, Example 2.3) | [MaximalStandardMonomials.lean](Papers/arxiv_2609_25409/MaximalStandardMonomials.lean) | `msm`, `IrreduciblePureFactors`, `irreduciblePureFactors_eq_minimal_infIrred`, `irredPurePowerDecomp_eq_irreduciblePureFactors`, `monomial_isMinimalIrreducibleDecomposition_unique`, `exists_irredundant_purePower_decomposition`, `bijOn_msmToPureIdeal_msm`, `eq_iInf_msmToPureIdeal_msm`, `msm_bijection`, `msm_bijection_of_iDegree_lt`, `exm_msm` |
| Section 2.2 (`Quotient algorithm`, Example 2.4) | [QuotientDecomposition.lean](Papers/arxiv_2609_25409/QuotientDecomposition.lean) | `isPPrimary_of_forall_exists_X_pow_mem`, `isPrimary_of_forall_exists_X_pow_mem`, `isPrimary_isMonomialIdeal_iff`, `isPrimary_isMonomialIdeal_iff_iDegree`, `quotient_step_eq_inf`, `quotient_step_eq_inf_iDegree`, `iDegree_colon_X_pow_eq_zero`, `exists_primaryDecomposition_via_quotient`, `exm_quotient` |
| Section 3, Theorem 3.1 (`thm-exponent`) | [ExponentDecomposition.lean](Papers/arxiv_2609_25409/ExponentDecomposition.lean) | `maskedDegree`, `componentIdeal`, `componentIdeal_eq_top_iff`, `radical_componentIdeal_of_ne_top`, `componentIdeal_isPPrimary_of_ne_top`, `componentIdeal_isPrimary_or_eq_top`, `eq_iInf_componentIdeal`, `properComponentFinset`, `exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal`, `exists_componentIdeal_ne_top`, `associatedPrimes_subset_coordVarIdeal_compl`, `witnessIdeal_fin3_rat_isMinimalPrimaryDecomposition` |
| Section 3 (`E(I)`, Algorithm 3.4) & Appendix (`computeIntersection`, `irredundantIdeals`) | [ExponentMatrix.lean](Papers/arxiv_2609_25409/ExponentMatrix.lean) | `rowExponent`, `idealOfExponentMatrix`, `IsExponentMatrixOf`, `exists_isExponentMatrixOf`, `isExponentMatrixOf_unique_perm`, `colMax`, `diagColMax`, `oneS`, `diagOneS`, `algComponentMatrix`, `algComponentMatrixFin`, `idealOfExponentMatrix_algComponentMatrix_eq_componentIdeal`, `card_properSubsets_eq`, `alg_exponent_matrix_decomposition`, `alg_exponent_matrix_minimal_decomposition`, `pairwiseIrredundantFinset`, `algComponentFinset`, `pairwiseIrredundantFinset_algComponentFinset`, `pairwiseIrredundant_not_minimal_counterexample` |
| Section 3, Examples 3.2, 3.3, 3.5 | [MatrixExamples.lean](Papers/arxiv_2609_25409/MatrixExamples.lean) | `exm_exponent`, `witnessMatrix_fin3`, `isExponentMatrixOf_witnessMatrix_fin3`, `exm_exponentmatrix`, `algExampleIdeal`, `algExampleMatrix`, `isExponentMatrixOf_algExampleMatrix`, `exm_algorithm` |
| Root export | [../arxiv-2609.25409.lean](Papers/arxiv_2609_25409/) | Public re-export of all seven modules |
