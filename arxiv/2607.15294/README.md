# Sharp Exponential Asymptotics for Normal Sign Matrices (`arXiv:2607.15294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sharp exponential asymptotics for normal sign matrices* by Caden Young (`arXiv:2607.15294v1`).

## Source & Attribution

- **Title**: *Sharp Exponential Asymptotics for Normal Sign Matrices*
- **Author(s)**: Caden Young
- **Copyright**: Copyright © 2026 Caden Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15294 (`arXiv:2607.15294v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and the `2 × 2` remark counterexample in `normal_sign_matrices_arxiv_zero_one.tex` (`arXiv:2607.15294v1`) are formalized unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Main formalized results:
- **Theorem 1.1** (`thm:main`): `Papers.arxiv_2607_15294.normalSignProb_bounds`, `normalSignProb_eq_two_rpow_add_bigO`, `normalSignProb_eq_two_rpow_quadratic`, and the Rademacher-measure statements `rademacherNormalProb_bounds`, `rademacherNormalProb_eq_two_rpow_add_bigO`, `rademacherNormalProb_eq_two_rpow_quadratic` (via `rademacherMatrixMeasure_eq_uniformSignMatrixMeasure`), establishing `2^(-N) ≤ P(M_n M_nᵀ = M_nᵀ M_n) ≤ 2^(-N + O(n))` and `P(M_n M_nᵀ = M_nᵀ M_n) = 2^(-N + O(n)) = 2^(-(1/2 + o(1)) n^2)` for `N = n.choose 2`.
- **Lemma 3.1** (`lem:linear-filter`, eq. (3.4)): `card_normalSignMatrix_filter_typePattern_le` and `card_normalSignMatrixFinset_le_sum_filterRank`.
- **Lemma 4.1 & Corollary 4.2** (`lem:rank-duality`, `cor:commuting-pairs-reduction`): `vecMul_filterMatrix_eq_zero_iff` and `card_normalSignMatrixFinset_le_two_pow_mul_commutingSymmPairsCount`.
- **Proposition 5.1** (`prop:commuting-pairs`): `commutingSymmPairsCount_eq_sum_types`, `commutingSymmPairsCount_le_exp_mul`, `commutingSymmPairsCount_le_two_pow`, and `commutingSymmPairsCount_le_two_rpow_add_bigO` (`C_n ≤ 2^(N + O(n))`).
- **Centralizer & Balanced Form Lemmas** (`eq:centralizer-dimension-lambda`, `eq:gl-centralizer-formula`, `lem:balanced-dimension-lambda`, `lem:symmetric-type-bound`): `finrank_matrixCentralizerSubmodule`, `natCard_glCentralizer_eq`, `finrank_symmBalancedSubmodule`, `finrank_symmCentralizerSubmodule`, `card_symm_commuting_eq_two_pow`, `natCard_orthogonalGroup_zmod2_le`, `card_symmConjFinset_eq`, `card_symmConjFinset_le`, `two_zpow_sub_le_natCard_glCentralizer`, `symmTypeCount_le_two_zpow`, and the rational canonical type enumeration bound `rationalCanonicalTypeCount_le_exp_mul_four_pow` with Euler product `tsum_rationalCanonicalTypeCount_eq_tprod_deg`.
- **Corollary 7.1 & Remark 7.2** (`cor:zero-one`): `isNormalMatrix_zeroOneToSign_of_isZeroOneMatrix`, `normalZeroOneProb_bounds`, `normalZeroOneProb_eq_two_rpow_add_bigO`, `normalZeroOneProb_eq_two_rpow_quadratic`, `counterexampleZeroOneMatrix`, and `remark_zeroOne_converse_false` (`U = [[0, 0], [1, 0]]` is not normal while `2U - J` is normal).

## Module Map

- `Papers/arxiv-2607.15294.lean`: Top-level module re-exporting the formalization.
- `Papers/arxiv-2607.15294/Defs.lean`: Core matrix, sign, zero-one, Rademacher/uniform measure, binary encoding, and commuting symmetric pair definitions.
- `Papers/arxiv-2607.15294/LinearFilter.lean`: Symmetric-skew decomposition, `(t, x, z)` encoding bijection, integer normality equation, and modulo-4 linear filter bound.
- `Papers/arxiv-2607.15294/RankDuality.lean`: Left-nullspace rank-nullity, symmetric/Laplacian matrix interpretation, and reduction to commuting symmetric `𝔽₂`-pairs.
- `Papers/arxiv-2607.15294/RationalCanonicalModel.lean`: Rational canonical types, model modules, centralizer and balanced-form dimensions, and centralizer submodules.
- `Papers/arxiv-2607.15294/RationalCanonicalTypes.lean`: Module intertwiners, `GL_n(𝔽₂)`-similarity characterization, and existence/uniqueness of rational canonical types.
- `Papers/arxiv-2607.15294/CentralizerFormula.lean`: Exact `𝔽₂`-dimension `c(Λ)` and `GL_n(𝔽₂)`-centralizer cardinality formula with `2^(c(Λ) - n)` lower bound.
- `Papers/arxiv-2607.15294/BalancedForms.lean`: Dimension `s(Λ) = (n + c(Λ)) / 2` of symmetric balanced forms, orthogonal group bound `|O_n(𝔽₂)| ≤ 2^N`, and conjugation fiber bounds.
- `Papers/arxiv-2607.15294/TypeEnumeration.lean`: Finiteness, similarity class bijection, Euler product identity, and `exp(8 / 3) * 4^n` upper bound on rational canonical types.
- `Papers/arxiv-2607.15294/NormalityAsymptotics.lean`: Symmetric type bound `S(Λ)`, commuting pair sum bound `C_n`, Rademacher-uniform measure identity, main theorem `thm:main`, zero-one corollary `cor:zero-one`, remark counterexample, and non-vacuity checks.
