# Formalization of `arXiv:2601.04295`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An explicit family of 30 blocks meeting every 6-set of [60] in at least two points*
- **Author(s)**: Paulo Henrique Cunha Gomes
- **Copyright**: Copyright © 2026 Paulo Henrique Cunha Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04295 (`arXiv:2601.04295v1`, submitted 2026-01-07); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, main theorems, explicit roster verifications, Johnson-space interpretations, and non-vacuity/sharpness witnesses from `main.tex` (`arXiv:2601.04295`) are formalized unconditionally inside `namespace Papers.arxiv_2601_04295` with zero `sorry`s.

## Module Structure

- [Papers/arxiv_2601_04295.lean](Papers/arxiv_2601_04295/): Top-level import module re-exporting all submodules.
- [Construction.lean](Papers/arxiv_2601_04295/Construction.lean):
  - General paired-partition recombination (`partitionedBlocks`) of `2 * m` disjoint base blocks split into `r`-element halves, proving `(2 * r)`-uniformity, exact cardinality `6 * m`, `TauCeti.UniformHypergraph (2 * r) V` packaging (`partitionedHypergraph`), and the `BlockDesign.IsParallelClass` bridge (`isParallelClass_baseBlockFamily`).
  - Concrete `[60]` construction (`groundSet`, `baseBlock`, `baseBlockOneBased`, `baseHalf`, `recombinedExplicitBlock`, `explicitBlocks`), proving `#explicitBlocks = 30`, `6`-uniformity, and containment in `[60]`.
  - Exact Section 4 roster (`sectionFourBaseList`, `sectionFourRecombinedList`, `sectionFourBlocks`) and proof `explicitBlocks_eq_sectionFourBlocks`.
- [MainTheorem.lean](Papers/arxiv_2601_04295/MainTheorem.lean):
  - Two-case pigeonhole covering proof (`hitBaseIndices`, `card_hitBaseIndices_eq_card`, `exists_pair_hit_of_le_one`, `partitionedBlocks_covers_of_le_one_case`, `partitionedBlocks_covers`).
  - Equivalence between `2 ≤ #(S ∩ B)` and containing a `2`-element subset of `S` inside some block (`exists_card_inter_ge_two_iff_exists_pair`, `exists_card_inter_ge_two_iff_exists_mem_ne`).
  - General 60-point partition theorem (`exists_thirty_blocks_of_partition`) extending any `BlockDesign.IsParallelClass` `P` of size-`6` blocks to a `30`-block covering family `ℬ` with `P ⊆ ℬ`.
  - Main theorem (`thm_main`, `thm_main_inter`, `thm_main_pair`, `thm_main_sectionFour`).
  - Section 5 Johnson-space `J(60, 6)` and `TauCeti.UniformHypergraph` theorems (`GroundPoint`, `explicitHypergraph`, `explicitJohnsonBlocks`, `explicitJohnsonBlocks_covers`, `exists_thirty_blocks_johnson_covering`), connecting `2 ≤ #(S.1 ∩ B.1)` to both `Finset.johnsonDist S.1 B.1 ≤ 4` and the canonical Johnson graph metric `(SimpleGraph.johnsonGraph _ 6).dist S B ≤ 4`.
- [Witnesses.lean](Papers/arxiv_2601_04295/Witnesses.lean):
  - Non-vacuity of `6`-subsets of `[60]` (`exists_six_subset_groundSet`) and of size-`6` parallel classes on `GroundPoint` (`exists_isParallelClass_six_groundPoint`).
  - Sharpness of `#S = 6` (`sharpness_five_subset_not_covered`, showing `{1, 13, 25, 37, 49}` meets every block in at most `1` point).
  - Essentiality of all `30` blocks (`explicitBlocks_essential`), showing no proper subfamily of `explicitBlocks` satisfies the covering theorem.

## Formalization Notes

### Statement & Formalization Notes for `arXiv:2601.04295`

Source examined: `main.tex` (`arXiv:2601.04295`, submitted `2026-01-07`, 174 compiled lines).

### Summary

All definitions, explicit blocks, and theorems in the compiled source verify cleanly in Lean 4 with **no mathematical errata**.

### Formalization Clarifications

1. **General 10-block partition remark (Section 2, `main.tex:57-58, 67-72`)**:
   Section 2 notes that any partition of `[60]` into ten disjoint base blocks of size `6` can replace the explicit interval blocks $G_i = \{6(i-1)+1, \dots, 6i\}$, and specifies splitting each $G_i$ into two triples $G_i^{(1)}, G_i^{(2)}$. In `partitionedBlocks` and `exists_thirty_blocks_of_partition`, this split is recorded explicitly as a disjoint partition `H i 0 ∪ H i 1 = G i` with `Disjoint (H i 0) (H i 1)` and `#(H i u) = 3`, yielding a `30`-block family `ℬ` extending the given parallel class (`P ⊆ ℬ`) with `6`-uniformity and distinctness (`#ℬ = 30`).
2. **Pair wording in Theorem 1 (Section 3, `main.tex:87-88`)**:
   The equivalent condition *"every $6$-subset $S$ contains a pair $\{x, y\} \subset S$ that is contained in at least one block $B \in \mathcal{B}$"* refers to an unordered $2$-element subset (`x ≠ y`, `#P = 2`). Both the subset form (`∃ P ⊆ S, #P = 2 ∧ ...`) and the distinct-elements form (`∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ...`) are formalized and proved equivalent to `∃ B ∈ ℬ, 2 ≤ #(S ∩ B)` in `exists_card_inter_ge_two_iff_exists_pair` and `exists_card_inter_ge_two_iff_exists_mem_ne`.
