# New Upper bounds on the Mondrian Art Problem (`arXiv:2609.01998`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *New Upper bounds on the Mondrian Art Problem* by Thomas Garrison, Chris
Seiler, and Aliaksei Semchankau (`arXiv:2609.01998`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New Upper bounds on the Mondrian Art Problem*
- **Author(s)**: Thomas Garrison, Chris Seiler, Aliaksei Semchankau
- **Copyright**: Copyright © 2026 Thomas Garrison, Chris Seiler, Aliaksei Semchankau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01998 (`arXiv:2609.01998v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The Mondrian Art Problem seeks a nontrivial partition of an $n \times n$ square into
non-overlapping, integer-coordinate, axis-aligned rectangles whose unordered integer dimensions
$\{w, h\}$ are pairwise distinct, minimizing the *defect* (the difference between the largest and
smallest rectangle areas). Every definition, lemma, corollary, claim, algorithm, and theorem in
`arXiv:2609.01998` is formalized unconditionally under standard Lean axioms, with no external
megatheorems or unproven assumptions:

1. **Mondrian partitions, geometric equivalences, benchmarks, and strip tilings**:
   axis-aligned integer-vertex rectangles (`PlacedRect`), exact square tilings (`IsSquareTiling`)
   with proved equivalences both to lattice `Finpartition` rectangle tilings and to decompositions
   of the Euclidean square $[0, n] \times [0, n] \subseteq \mathbb{R}^2$ into closed rectangles with
   pairwise disjoint open interiors (`isSquareTiling_iff_realRect`), `MondrianPartition` and its
   `defect`, nonexistence for $n \in \{0, 1, 2\}$, an optimal $3 \times 3$ partition of defect $2$,
   an explicit $15 \times 15$ partition of defect $32 - 24 = 8$, the zero-defect shared-dimension
   obstruction, and the general vertical strip-tiling constructor (`stripMondrianPartition`).
2. **Subset-sum lemmas and constructive centered-interval algorithms**:
   the descending greedy procedure `basicSubsetSum` (`BasicSubsetSum`), triangular-number subset
   sums (`exists_subset_Icc_sum_eq`), the least positive triangular bound (`minTriangleBound`),
   residue-and-multiples subset sums in $[m - \ell, m + \ell]$ (`exists_subset_Icc_sum_eq_mul_add`),
   centered-interval subset sums (`exists_subset_Icc_sum_eq_of_mem_range`), and the constructive
   `rangeSubsetSum` algorithm (`RangeSubsetSum`).
3. **Main $O(n^{5/6})$ upper bound and `PartitionSquare`**:
   verification of the strip-tiling constant inequalities for $(c, c_1, c_2, C) = (1, 2, 5/2, 5)$
   (`strip_constants_paper`, `exists_strip_constants`), the existential centered-range strip
   construction (`exists_mondrianPartition_via_cor_range`), the explicit `partitionSquare` algorithm
   (`PartitionSquare`) achieving defect at most $10 n^{5/6}$ and using $\Theta(n^{5/6})$ tiles
   (`defect_partitionSquareMondrian_le`, `partitionSquareDefect_isBigO`,
   `card_partitionSquare_isTheta`), the main upper-bound theorem
   (`exists_mondrianPartition_defect_le`), and uniform $O(n^{5/6})$ existence across all $n \ge 3$
   (`nonempty_mondrianPartition_iff`, `exists_const_mondrianPartition_defect_le`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_01998`) |
|:--- |:--- |:--- |
| Section 1, Figure 1 & small-$n$ remarks | `Papers/arxiv_2609_01998/MondrianPartition.lean` | `isEmpty_mondrianPartition_zero`, `isEmpty_mondrianPartition_one`, `isEmpty_mondrianPartition_two`, `mondrianPartitionThree`, `two_le_defect_of_mondrianPartition_three`, `mondrianPartitionFifteen`, `defect_mondrianPartitionFifteen` |
| Section 2, Definition 2.1 & Figure 2 (strip tilings) | `Papers/arxiv_2609_01998/MondrianPartition.lean` | `PlacedRect`, `IsSquareTiling`, `isSquareTiling_iff_realRect`, `MondrianPartition`, `MondrianPartition.defect`, `stripTiling`, `stripMondrianPartition` |
| Section 2, Lemma 2.3 (`lem:triangle`), Lemma 2.4 (`lem:subset`), Corollary 2.5 (`cor:range`) | `Papers/arxiv_2609_01998/SubsetSum.lean` | `exists_subset_Icc_sum_eq`, `minTriangleBound`, `exists_subset_Icc_sum_eq_mul_add`, `exists_subset_Icc_sum_eq_of_mem_range` |
| Section 2, Theorem 2.2 (`thm:main`), Claim 2.6 (`clm:constants`), $\Theta(n^{5/6})$ tile count | `Papers/arxiv_2609_01998/UpperBound.lean` | `strip_constants_paper`, `exists_strip_constants`, `exists_mondrianPartition_via_cor_range`, `exists_mondrianPartition_defect_le`, `card_partitionSquare_isTheta`, `exists_const_mondrianPartition_defect_le` |
| Section 3, Algorithm 1 (`PartitionSquare`) | `Papers/arxiv_2609_01998/UpperBound.lean` | `partitionSquare`, `partitionSquareMondrian`, `corners_le_of_mem_partitionSquare`, `abs_area_sub_le_of_mem_partitionSquare`, `defect_partitionSquareMondrian_le`, `partitionSquareDefect_isBigO` |
| Section 4, Zero-defect shared-side observation | `Papers/arxiv_2609_01998/MondrianPartition.lean` | `MondrianPartition.width_ne_width_of_defect_eq_zero`, `MondrianPartition.height_ne_height_of_defect_eq_zero` |
| Appendix A, Algorithms 2 & 3 (`BasicSubsetSum`, `RangeSubsetSum`) | `Papers/arxiv_2609_01998/SubsetSum.lean` | `basicSubsetSum`, `sum_basicSubsetSum`, `rangeSubsetSum`, `rangeSubsetSum_subset_Icc`, `sum_rangeSubsetSum`, `card_rangeSubsetSum` |
| Paper umbrella | `Papers/arxiv_2609_01998.lean` | Re-exports all modules above |
