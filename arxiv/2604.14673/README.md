# Formalization of `arXiv:2604.14673`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the paper *Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral radius*.

## Formalization Notes

Source verified: `signedbi-8.tex` (lines 1–1321 up to `\end{document}`).

None.

## Source & Attribution

- **Title**: *Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral radius*
- **Author(s)**: Yiting Cai, Hongying Lin, Bo Zhou
- **Copyright**: Copyright © 2026 Yiting Cai, Hongying Lin, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.14673 (`arXiv:2604.14673v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `signedbi-8.tex` (lines 1–1321 up to `\end{document}`).
- **Completeness**: All formalizable definitions, preliminaries (Lemmas 2.1–2.7), structural claims (Claims 3.1–3.12), figures ($\Gamma_{r,s}$ and the 6-cycle block partition), and main results (Theorem 1.1 and Theorem 1.2) are formalized inside `namespace Papers.arxiv_2604_14673` with complete proofs.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_14673.lean` | Root entry module exporting all ten paper modules |
| `Papers/arxiv_2604_14673/Defs.lean` | Signed graphs, adjacency matrix, spectral radius, switching, balance, $C_4^-$-freeness, chordlessness |
| `Papers/arxiv_2604_14673/OpsAndExtremal.lean` | Graph operations, bipartite sizes, minimum orders, $\Gamma_{r,s}$, bound functions `extremalBound` and `orderExtremalBound` |
| `Papers/arxiv_2604_14673/Spectrum.lean` | Equitable quotients, moments, switching invariance, bipartite spectrum, Lemmas 2.1–2.6, Nosal bound, maximizer existence |
| `Papers/arxiv_2604_14673/ExtremalFormula.lean` | Lemma 2.7(i)–(iii) for $\Gamma_{r,s}$ and $f(r, s)$, plus order-6 ($r = s = 3$) classification |
| `Papers/arxiv_2604_14673/SignedCycleClaims.lean` | Section 3 Claims 3.1–3.5 (zero entries on outside negative edges, at most two zeros, connectivity) |
| `Papers/arxiv_2604_14673/UniqueNegEdge.lean` | Section 3 Claims 3.6–3.7 (no $C_4$ on outside negative edges, unique negative edge on cycle $C$) |
| `Papers/arxiv_2604_14673/CyclePerturbations.lean` | Walk slicing, edge-swap Rayleigh rigidity, and cycle perturbation helpers for Claim 3.8 |
| `Papers/arxiv_2604_14673/NoOutsideNegEdge.lean` | Section 3 Claim 3.8 (no negative edge outside shortest chordless negative cycle) |
| `Papers/arxiv_2604_14673/ExtremalStructure.lean` | Section 3 Claims 3.9–3.12 (strict positivity, $t = 6$ reduction, 5-by-5 block constancy, $X_1 = Y_1 = \emptyset$) |
| `Papers/arxiv_2604_14673/MainTheorems.lean` | Isomorphism $\Gamma^* \cong \Gamma_{r,s}$, Theorems 1.1 and 1.2, and intended-domain non-vacuity witnesses |

## Source Correspondence

| Source item (`signedbi-8.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Fig. 1 | `extremalGraph`, `isUnbalanced_extremalGraph`, `hasBipartiteSizes_extremalGraph`, `isNegC4Free_extremalGraph` |
| Section 1, $r \ge 3$ and $n \ge 6$ | `SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free`, `SignedSimpleGraph.six_le_card_of_unbalanced_bipartite_negC4Free` |
| Theorem 1.1 | `spectralRadius_le_extremalBound`, `spectralRadius_eq_extremalBound_iff` |
| Theorem 1.2 | `spectralRadius_le_orderExtremalBound`, `spectralRadius_eq_orderExtremalBound_iff` |
| Lemma 2.1 | `equitableQuotientMatrix_setOf_isRoot_subset`, `equitableQuotientMatrix_charpoly_dvd` |
| Lemma 2.2 | `SignedSimpleGraph.index_le_adjSpectralRadius`, `SignedSimpleGraph.Connected.index_eq_adjSpectralRadius_iff_isBalanced` |
| Lemma 2.3 | `SignedSimpleGraph.isSwitchingEquiv_iff_same_isPosCycle` |
| Lemma 2.4 | `SignedSimpleGraph.IsSwitchingEquiv.eigenvalues_eq`, `.spectralRadius_eq` |
| Lemma 2.5 | `SignedSimpleGraph.exists_isSwitchingEquiv_nonneg_unit_eigenvector` |
| Lemma 2.6 | `SignedSimpleGraph.index_lt_addPosEdge`, `.index_lt_deleteEdge_of_isNegEdge`, `.index_lt_flipEdge_of_isNegEdge` |
| Lemma 2.7 | `index_extremalGraph`, `spectralRadius_extremalGraph`, `sqrt_lt_extremalBound`, `extremalBound_strictMono_of_add_eq` |
| Claims 3.1–3.5 | `zero_of_isNegEdge_outside_cycle`, `exists_three_zero_verts_edge_bound`, `ncard_zero_le_two`, `at_most_one_negEdge_outside_cycle`, `connected_of_maximizer` |
| Claims 3.6–3.7 | `not_mem_four_cycle_of_isNegEdge_outside_cycle`, `unique_negEdge_on_cycle` |
| Claim 3.8 | `not_isNegEdge_outside_shortest_cycle`, `maximizer_unique_negEdge_on_shortest_cycle`, `not_isNegEdge_outside_cycle` |
| Claims 3.9–3.12 | `pos_outside_unique_negEdge`, `length_eq_six_of_unique_negEdge`, `card_parts_le_of_unique_negEdge`, `eigenvector_endpoints_le_of_unique_negEdge`, `parts_eq_empty_of_unique_negEdge`, `isIso_extremalGraph_of_unique_negEdge_maximizer`, `isSwitchingIso_extremalGraph_of_unique_negEdge_maximizer` |

## Shared Mathematical Libraries Used

- `PaperLib.Combinatorics.SimpleGraph.ParitySigned`: `SimpleGraph.EdgeLabeling`, `SimpleGraph.allPositiveSignature`, `SimpleGraph.switchSet`, `SimpleGraph.Walk.sign`, `SimpleGraph.IsBalanced`.
- `PaperLib.Combinatorics.SpectralGraph.SpectralRadius`: `Matrix.realSpectralRadius`, `SimpleGraph.adjSpectralRadius`.
- `PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum`: `eigenvalues₀_conj_diagonal_sign`, `eigenvalues₀_neg`.
- `PaperLib.Combinatorics.SpectralGraph.Nosal`: `CliqueFree.adjSpectralRadius_le_sqrt_card_edgeFinset`.
- `PaperLib.LinearAlgebra.Matrix.EquitablePartition`: `Matrix.IsEquitablePartition`, `charpoly_dvd`, `splits_charpoly`.
