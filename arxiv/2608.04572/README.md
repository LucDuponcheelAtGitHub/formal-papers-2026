# Formalization of `arXiv:2608.04572`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancy identified while formalizing Keshab Chandra Bakshi, Indrajit Ghosh, and Sumit Kumar, *"A Complete Characterization of Regular Inclusions of Finite Dimensional $C^*$-algebras"* (`arXiv:2608.04572`, submitted 2026-08-05).

### 1. Unitary conjugation in Proposition 5.1

- **Source location**: `sections/char_reg_sub_gen.tex`, lines 46–63 (Proposition 5.1).
- **Source statement**: For $\vec{n} = (n_1, \dots, n_l) \in \mathbb{N}^l$, a subset $\mathcal{B} \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is stated to be a unital $C^*$-subalgebra if and only if there exist $k \in \mathbb{N}$, $\vec{d} \in \mathbb{N}^k$, and $\Lambda \in \mathrm{M}_{l \times k}(\mathbb{N} \cup \{0\})$ satisfying $\Lambda \vec{d} = \vec{n}$ such that
  $$\mathcal{B} = \mathcal{B}(\vec{d}, \Lambda).$$
- **Note**: Literally, $\mathcal{B}(\vec{d}, \Lambda)$ only comprises block-diagonal matrices in the standard basis of each $\mathrm{M}_{n_i}(\mathbb{C})$, whereas general unital $C^*$-subalgebras of $\mathrm{M}_{\vec{n}}(\mathbb{C})$ need only be *unitarily conjugate* to a subalgebra of the form $\mathcal{B}(\vec{d}, \Lambda)$ (as explicitly included in Proposition 2.4 / Proposition 2.6 in Section 2).
- **Lean counterexample**: In `Papers/arxiv_2608_04572/MultiMatrixInclusions.lean`, `hadamardDiagSubalgebra` defines the closed unital abelian $\ast$-subalgebra
  $$D = \{a I_2 + b(E_{01} + E_{10}) : a, b \in \mathbb{C}\} \subseteq \mathrm{M}_{(2)}(\mathbb{C}),$$
  obtained by conjugating the standard diagonal matrices by the Hadamard unitary, and
  - `not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra` (and `not_exists_pos_eq_inclusionSubalgebra_hadamardDiagSubalgebra`) proves in Lean under standard Lean axioms that no $k, \vec{d}, \Lambda$ satisfy `hadamardDiagSubalgebra = inclusionSubalgebra d Λ hΛ`.
- **Formalization**: The repaired unitary-conjugacy characterization is proved in `Papers/arxiv_2608_04572/MultiMatrixInclusions.lean` and `Papers/arxiv_2608_04572/AbstractCharacterization.lean`:
  - `exists_unitary_conj_inclusionSubalgebra` and `subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra` prove that for $l > 0$ and $n_i > 0$, a subset $S \subseteq \mathrm{M}_{\vec{n}}(\mathbb{C})$ is the carrier of a closed unital $\ast$-subalgebra if and only if $S = u \mathcal{B}(\vec{d}, \Lambda) u^*$ for some $k > 0$, $d_j > 0$, inclusion matrix $\Lambda$ ($\Lambda \vec{d} = \vec{n}$), and unitary $u \in \mathcal{U}(\mathrm{M}_{\vec{n}}(\mathbb{C}))$.
  - `exists_unitary_conj_inclusionSubalgebra_pos_col` further ensures every column of $\Lambda$ has at least one positive entry (equivalently, $\Phi_\Lambda$ is injective).
  - Downstream characterizations (`isRegular_subalgebra_multiMatrix_iff`, `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal`, `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos`, and `isUnitaryRegular_subalgebra_multiMatrix_iff`) incorporate this unitary conjugacy explicitly.

## Source & Attribution

- **Title**: *A Complete Characterization of Regular Inclusions of Finite Dimensional $C^*$-algebras*
- **Author(s)**: Keshab Chandra Bakshi, Indrajit Ghosh, Sumit Kumar
- **Copyright**: Copyright © 2026 Keshab Chandra Bakshi, Indrajit Ghosh, Sumit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04572 (`arXiv:2608.04572v1`, submitted 2026-08-05); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry provides a complete Lean 4 formalization of the compiled definitions, propositions, lemmas, theorems, corollaries, examples, and counting tables in the source archive (repaired in Proposition 5.1 to incorporate unitary conjugacy; see `## Formalization Notes`). Every declaration is isolated inside `namespace Papers.arxiv_2608_04572`, depends on zero `sorry`s, zero open-conjecture hypotheses, and zero external megatheorems, and compiles strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Modules & Main Declarations

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `RegularMatrix.lean` | §1 & §2 (Prop. 2.9, Table 1) | `rowSupport`, `IsRegularMatrix`, `IsNormalizerMatrix`, `isRegularMatrix_iff_isNormalizerMatrix`, `exists_perm_blockDiagonal_pos_of_isRegularMatrix`, `isRegularMatrix_iff_exists_perm_blockDiagonal`, `card_regularTuplePairSet_eq` (`A034729`), `card_unitaryRegularTuplePairSet_eq` (`A007425`), `table1_formula_values` |
| `Preliminaries.lean` | §2.1–2.2 (Prop. 2.1–2.6, Thm. 2.2) | `tensorIdHom`, `tensorIdEquiv`, `blockDiagHom`, `blockDiagEquiv`, `blockCentralProj`, `artin_wedderburn_cstar`, `faithful_rep_cstarMatrix`, `concrete_inclusion_multiMatrix`, `spatial_inclusion_subalgebra`, `spatial_inclusion_hom`, `spatial_inclusion_finiteDimensional`, `exists_unital_embedding_cstarMatrix`, `spatial_inclusion_unique` |
| `IrreducibleReps.lean` | §2.3 (Prop. 2.7) | `IsUnitarilyEquivalent`, `coordIrredRep`, `isIrreducible_coordIrredRep`, `not_isUnitarilyEquivalent_coordIrredRep_of_ne`, `existsUnique_coordIrredRep_of_isIrreducible` |
| `Regularities.lean` | §3 (Defs 3.1–3.7, Rems 3.3 & 3.8, Props 3.5–3.6 & 3.9, Thm 3.10, Cor 3.11) | `normalizer`, `groupoidNormalizer`, `unitaryNormalizer`, `existsUnique_generalizedInverse_groupoidNormalizer_of_isAbelianSubalgebra`, `span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian` (and non-unital version), `polar_mem_normalizer_and_cstarAbs_mem`, `IsRegular`, `IsUnitaryRegular`, `IsGroupoidRegular`, `isRegular_map_starAlgEquiv_iff`, `isRegular_iff_isGroupoidRegular`, `abelian_regularity_tfae` |
| `MatrixCharacterization.lean` | §3 Ex. 3.12 & §4 (Props 4.1–4.5, Thms 4.6–4.7 = Thm A, Rem. 4.8, Table 2) | `deltaSubalgebra`, `isUnitaryRegular_deltaSubalgebra`, `not_isUnitaryRegular_blockDiagSubalgebra_of_ne_dim`, `eq_dim_of_isUnitaryRegular_blockDiagSubalgebra`, `not_isRegular_blockDiagSubalgebra_of_ne_mult_gen`, `isRegular_blockDiagSubalgebra_of_eq_mult`, `isRegular_blockDiagSubalgebra_iff`, `isUnitaryRegular_blockDiagSubalgebra_iff`, `isRegular_subalgebra_cstarMatrix_iff`, `isUnitaryRegular_subalgebra_cstarMatrix_iff`, `example_3_12_i`, `example_3_12_ii`, `example_3_12_iii`, `remark_4_8_representation_dependence`, `table2_tuple_pairs` |
| `HomogeneousSubalgebras.lean` | §4 (Cor. 4.9, Def. 4.10, Props 4.11–4.12, Cor. 4.13) | `IsMASA`, `isMASA_iff_centralizer_eq`, `abelianDeltaSubalgebra`, `isRegular_abelian_subalgebra_cstarMatrix_iff`, `isMASA_abelianDeltaSubalgebra_iff`, `isMASA_and_isRegular_cstarMatrix_iff`, `IsDHomogeneous`, `IsHomogeneousCStarAlgebra`, `isHomogeneousCStarAlgebra_finiteDimensional_iff`, `isHomogeneousCStarAlgebra_blockDiagSubalgebra_iff`, `isHomogeneousCStarAlgebra_subalgebra_cstarMatrix_iff`, `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra`, `homogeneous_subalgebra_regularity_tfae` |
| `MultiMatrixInclusions.lean` | §5 Part 1 (Prop. 5.1, Def. 5.2, Ex. 5.3, Lems 5.4 & 5.6, Rems 5.5 & 5.8, Props 5.7, 5.9, 5.10) | `IsInclusionMatrix`, `inclusionHom`, `inclusionSubalgebra`, `hadamardDiagSubalgebra`, `not_exists_eq_inclusionSubalgebra_hadamardDiagSubalgebra`, `exists_unitary_conj_inclusionSubalgebra`, `subalgebra_multiMatrix_iff_exists_unitary_conj_inclusionSubalgebra`, `piStarSubalgebra`, `isRegular_piStarSubalgebra`, `isUnitaryRegular_piStarSubalgebra`, `remark_5_5_not_direct_sum`, `centralCutDownHom`, `cutDownSubalgebra`, `isRegular_cutDownSubalgebra`, `eq_col_of_isRegular_inclusionSubalgebra`, `not_isRegular_example53`, `remark_5_8_not_regular`, `isRegular_inclusionSubalgebra_of_identical_pos_cols`, `isUnitaryRegular_inclusionSubalgebra_of_identical_pos_cols` |
| `GeneralCharacterization.lean` | §5 Part 2 (Thm B / 5.11, Cor. 5.12, Thm C / 5.13) | `isRegular_inclusionSubalgebra_iff`, `isGroupoidRegular_inclusionSubalgebra_iff`, `inclusionSubalgebra_regular_tfae`, `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal`, `isRegular_inclusionSubalgebra_iff_exists_perm_blockDiagonal_pos`, `isUnitaryRegular_inclusionSubalgebra_iff`, `isRegular_subalgebra_multiMatrix_iff`, `isUnitaryRegular_subalgebra_multiMatrix_iff`, `inclusionEquiv`, `isHomogeneousCStarAlgebra_inclusionSubalgebra_iff`, `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_multiMatrix`, `regular_not_unitaryRegular_multiMatrix_witness`, `unitaryRegular_nonHomogeneous_multiMatrix_witness` |
| `AbstractCharacterization.lean` | §5 Part 3 (Abstract finite-dimensional Thm B / 5.11, Cor. 5.12, Thm C / 5.13, Cor. 4.13) | `exists_unitary_conj_inclusionSubalgebra_pos_col`, `isRegular_subalgebra_multiMatrix_iff_exists_perm_blockDiagonal_pos`, `exists_starAlgEquiv_inclusionSubalgebra_of_finiteDimensional`, `isRegular_of_finiteDimensional_iff`, `isRegular_of_finiteDimensional_iff_exists_perm_blockDiagonal_pos`, `isUnitaryRegular_of_finiteDimensional_iff`, `isHomogeneousCStarAlgebra_of_inclusion_map_eq`, `isRegular_iff_isUnitaryRegular_of_isHomogeneousCStarAlgebra_of_finiteDimensional` |
