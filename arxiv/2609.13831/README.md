# Formalization of *A Bound Below 2.8 for Tuza's Conjecture* (`arXiv:2609.13831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sichen Wang, *A Bound Below 2.8 for Tuza's Conjecture* (`arXiv:2609.13831`), proving that every finite simple graph $G$ satisfies
$$\tau(G) \le \frac{165}{59}\nu(G),$$
where $\nu(G)$ (`SimpleGraph.maxEdgeDisjointTriangles`) is the maximum size of a family of pairwise edge-disjoint triangles in $G$ and $\tau(G)$ (`SimpleGraph.minTriangleTransversal`) is the minimum size of an edge set meeting every triangle of $G$.

## Scope

Every definition, lemma, inequality, theorem, and remark in the compiled LaTeX source (`Tuza.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_13831`, on the canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib.Combinatorics.TrianglePacking.{Basic,Transversal}`.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2609_13831/Defs.lean` | §1–§2 setup | `triEdges`, `packingEdges`, `IsFamilyPacking`, `IsMaxFamilyPacking`, `IsFamilyTransversal`, `familyTransversalNumber`, `coloredTriangles`, `redEdges`, `blueEdges`, `survivingTriangles`, `IsPrivateEdge`, `privateRedCount`, `Book`, `bookCore`, `Book.IsOppositeEdge` |
| `Papers/arxiv_2609_13831/ColoredFamilies.lean` | §2 (`lem:unique`, `lem:books`, `lem:colored`) | `lemma_unique`, `lemma_books_avoiding`, `lemma_books`, `pairedBooks`, `pairedBooks_props`, `lemma_colored_first_bound`, `lemma_colored_second_bound`, `lemma_colored_bound_nat`, `lemma_colored_refined_nat`, `lemma_colored` |
| `Papers/arxiv_2609_13831/RandomBipartition.lean` | §3 (`eq:I2` random bipartition) | `isNonCrossing`, `two_mul_card_nonCrossing`, `eight_mul_card_book_event`, `IsBookActivated`, `eight_mul_card_isBookActivated`, `exists_bipartition_transversal`, `bipartition_transversal_bound` |
| `Papers/arxiv_2609_13831/MainTheorem.lean` | §3 (`thm:main`, `eq:I1`–`eq:I4`, Remark, $K_4$/$K_5$) | `typeTriangles`, `inequality_I1`, `inequality_I3_sub`, `inequality_I4_sub`, `tuza_bound_nat`, `theorem_main`, `remark_weights_optimal_witness`, `remark_weights_optimal`, `witness_K4`, `maxEdgeDisjointTriangles_top_fin_five`, `minTriangleTransversal_top_fin_five`, `witness_K5` |
| `Papers/arxiv_2609_13831.lean` | Umbrella export | Public re-export of all four modules |

## Source & Attribution

- **Title**: *A Bound Below 2.8 for Tuza's Conjecture*
- **Author(s)**: Sichen Wang
- **Copyright**: Copyright © 2026 Sichen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13831 (`arXiv:2609.13831v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- **Companion Lean formalization (Sichen Wang)** ([https://github.com/sichen-wang/tuza-lean](https://github.com/sichen-wang/tuza-lean)) — Original Lean formalization referenced in arXiv:2609.13831; this Lean 4 package is an independent AI-generated formalization from the paper.
