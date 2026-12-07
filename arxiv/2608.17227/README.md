# Formalization of `arXiv:2608.17227v1` (`arXiv:2608.17227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Roozbeh Pournader**, *"Completing the Boundary Case of the Mahmoodian–Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions of Complete Tripartite Graphs"*, `arXiv:2608.17227v1` (`arXiv:2608.17227v1`, https://arxiv.org/abs/2608.17227), inside `namespace Papers.arxiv_2608_17227`.

## Formalization Notes

**Paper**: Roozbeh Pournader, *Completing the Boundary Case of the Mahmoodian–Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions of Complete Tripartite Graphs*, `arXiv:2608.17227v1` (https://arxiv.org/abs/2608.17227).

None.

## Source & Attribution

- **Title**: *Completing the Boundary Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions of Complete Tripartite Graphs*
- **Author(s)**: Roozbeh Pournader
- **Copyright**: Copyright © 2026 Roozbeh Pournader (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17227 (`arXiv:2608.17227v1`, `arXiv:2608.17227v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Even-boundary literature citation proved constructively**: Section 4 cites Cavenagh (*Discrete Math.* 256, 2002) for sufficiency on the all-even boundary $t = 4rs / (r + s)$ when deriving Corollary 4.2. Rather than axiomatizing that external result, this formalization proves the all-even boundary case constructively under standard Lean axioms (`Param.lean`, `Scaling.lean`, `EvenCaseA2.lean`, `EvenCaseA3.lean`, `EvenCaseOddSum.lean`).
- **Informal survey boundary**: All mathematical definitions, lemmas, propositions, theorems, corollaries, worked examples, and computational certificates in Sections 1–6 and Appendices A–C are formalized. The prose bibliographic survey discussion in Section 5.3 noting how prior families cover odd admissible triples outside Table 1 with fewer than `4400` edges is an informal literature comparison rather than a theorem statement.

## Mathematical Overview & Main Declarations

Complete tripartite graphs $K_{r,s,t}$ are modeled as `completeTripartiteGraph r s t`, an abbreviation for the canonical shared carrier `SimpleGraph.completeMultipartiteGraphFin ![r, s, t]`, and $5$-cycle decompositions (`HasFiveCycleDecomposition`) are bridged directly to `SimpleGraph.Walk.IsCycle` and `SimpleGraph.HasCycleDecomposition`.

| Source item (`tripartite_5_cycle.tex`) | Module | Primary Lean declarations (`Papers.arxiv_2608_17227`) |
|:--- |:--- |:--- |
| Section 1 `(1)`–`(3)`, `(5)`–`(6)`: Mahmoodian–Mirzakhani conditions & forced singleton counts | `Defs.lean`, `NecessaryConditions.lean` | `HasFiveCycleDecomposition`, `IsFiveCycleDecomp`, `IsMahmoodianMirzakhaniAdmissible`, `forcedSingletonA`, `forcedSingletonB`, `forcedSingletonC`, `mahmoodianMirzakhani_necessary_conditions`, `decompCountC_eq_zero_of_boundary` |
| Section 1 (MM95 Theorem 4.1, Corollaries 4.3–4.4): blow-up scaling & base cases $K_{2,2,4}, K_{1,3,3}$ | `Scaling.lean` | `completeTripartiteGraph_scaling`, `hasFiveCycleDecomposition_completeTripartite_two_mul_four`, `hasFiveCycleDecomposition_completeTripartite_mul_three` |
| Section 2, Lemma 2.1 & `(11)`–`(14)`: odd & even boundary parametrization | `Param.lean` | `oddBoundary_param`, `oddBoundary_uv_identities`, `oddBoundary_equal_right_endpoint`, `evenBoundary_classification` |
| Section 3, Lemma 3.1 & `(18)`–`(20)`: $\mathbb{Z}_m$-cyclic difference construction | `Cyclic.lean` | `familyICycle`, `familyIICycle`, `cyclicGraph_edge_existsUnique`, `cyclic_hasFiveCycleDecomposition`, `cyclic_decomp_counts` |
| Section 1, Theorem 1.1: odd boundary sufficiency | `BoundaryTheorems.lean` | `oddBoundary_hasFiveCycleDecomposition`, `oddBoundary_hasFiveCycleDecomposition_of_mul_eq` |
| Section 4, Corollary 4.1: odd boundary admissibility equivalence | `BoundaryTheorems.lean` | `oddBoundary_isMahmoodianMirzakhaniAdmissible`, `oddBoundary_hasFiveCycleDecomposition_iff_admissible` |
| Section 4, Corollary 4.2: full same-parity boundary equivalence | `EvenCaseA2.lean`, `EvenCaseA3.lean`, `EvenCaseOddSum.lean`, `BoundaryTheorems.lean` | `evenBoundary_hasFiveCycleDecomposition`, `fullBoundary_hasFiveCycleDecomposition`, `fullBoundary_hasFiveCycleDecomposition_iff_admissible` |
| Section 4 worked example: $K_{35,65,91}$ ($455$ Family I + $1820$ Family II = $2275$ cycles) | `Cyclic.lean` | `example_K35_65_91`, `example_K35_65_91_counts` |
| Section 5.2 & Appendix C: verified certificate & matrix checkers | `CertVerifier.lean` | `BatchTree`, `checkTree`, `isFiveCycleDecomp_of_checkTree`, `hasFiveCycleDecomposition_of_checkTree`, `checkEdgeLabelMatrices` |
| Section 5.4 & Appendices A–B: $K_{9,19,23}$ matrices & 163 canonical cycles | `CertK9.lean` | `certK_9_19_23`, `matrixK9_AB`, `matrixK9_AC`, `matrixK9_BC`, `checkEdgeLabelMatrices_K_9_19_23`, `certK_9_19_23_dihedral_canonical`, `certK_9_19_23_lex_sorted`, `hasFiveCycleDecomposition_K_9_19_23`, `k9_19_23_decomp_counts` |
| Section 5.3, Proposition 5.1 & Table 1: 117 computational triples | `CertBatch01.lean`–`CertBatch40.lean`, `Computational.lean` | `computationalTableEntries`, `computationalTableTriples`, `computationalTableTriples_nodup`, `computationalTableEntries_admissible_and_counts`, `computational_table_hasFiveCycleDecomposition`, `computational_table_exists_decomp_with_counts` |

## Module Map

- `Papers/arxiv_2608_17227.lean`: Top-level umbrella re-exporting all modules in `Papers/arxiv_2608_17227/`.
- `Papers/arxiv_2608_17227/Defs.lean`: Core definitions, tripartite graph equivalences, degree/edge-count identities, Mahmoodian–Mirzakhani admissibility, and forced singleton formulas.
- `Papers/arxiv_2608_17227/Param.lean`: Odd and even Diophantine boundary parametrizations.
- `Papers/arxiv_2608_17227/NecessaryConditions.lean`: Proof of all Mahmoodian–Mirzakhani necessary conditions `(1)`–`(3)` and forced singleton counts `(5)`–`(6)`.
- `Papers/arxiv_2608_17227/Scaling.lean`: Tripartite graph blow-up functor and base decompositions of $K_{2,2,4}$ and $K_{1,3,3}$.
- `Papers/arxiv_2608_17227/Cyclic.lean`: Difference-method $\mathbb{Z}_m$-orbit $5$-cycle decomposition (Lemma 3.1) and $K_{35,65,91}$ example.
- `Papers/arxiv_2608_17227/EvenCaseA2.lean`, `EvenCaseA3.lean`, `EvenCaseOddSum.lean`: Explicit $5$-cycle decompositions for the positive even boundary families.
- `Papers/arxiv_2608_17227/BoundaryTheorems.lean`: Theorem 1.1, Corollaries 4.1 and 4.2, and concrete non-degenerate boundary witnesses.
- `Papers/arxiv_2608_17227/CertVerifier.lean`: Soundness of packed `BatchTree` bitmask certificates and edge-label matrices.
- `Papers/arxiv_2608_17227/CertK9.lean`: Complete Appendix A edge-label matrices and Appendix B canonical $5$-cycle list for $K_{9,19,23}$.
- `Papers/arxiv_2608_17227/CertBatch01.lean`–`CertBatch40.lean`: Verified $5$-cycle decomposition certificates for the remaining 116 triples of Table 1.
- `Papers/arxiv_2608_17227/Computational.lean`: Table 1 dataset, admissibility/count checks, and Proposition 5.1 across all 117 triples.
