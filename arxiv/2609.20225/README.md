# The Spectral Erdős Book Theorem: Sharp Bounds and Stability (`arXiv:2609.20225`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yongtao Li, Lele Liu, and Bo Ning,
*The spectral Erdős book theorem: sharp bounds and stability* (`arXiv:2609.20225`,
`Sharp_spectral_booksize-9-16.tex`).

## Formalization Notes

None.

All formalizable definitions, lemmas, propositions, theorems, and extremal constructions in
`Sharp_spectral_booksize-9-16.tex` hold verbatim as stated under
the paper's standing conventions. In particular, in the edge-spectral setting the paper states
explicitly in Subsection 1.3 that graphs are assumed to contain no isolated vertices (since adding
isolated vertices preserves both $\lambda(G)$ and $\mathrm{bk}(G)$ while altering the classification
of extremal graphs), and our edge-spectral equality characterizations and
`\label{thm:edge-spectral-intro}` formalize both the explicit no-isolated-vertex statements and
the general isolated-vertex-insensitive forms on the positive-degree induced subgraph.

## Source & Attribution

- **Title**: The spectral Erdős book theorem: sharp bounds and stability
- **Authors**: Yongtao Li, Lele Liu, Bo Ning
- **Copyright**: Copyright © 2026 Yongtao Li, Lele Liu, Bo Ning (retained under the source license)
- **Source**: [https://arxiv.org/abs/2609.20225](https://arxiv.org/abs/2609.20225) (`arXiv:2609.20225v2`, 2026-09-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at the legal code URL above).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules and accompanying
  documentation (`README.md`) are an AI-generated adaptation translating and
  formalizing the mathematical definitions, statements, and proofs of the source preprint into
  Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Coverage**: All formalizable theorems, propositions, lemmas, definitions, and extremal graph
  constructions in Sections 1–5 and Appendix A of `Sharp_spectral_booksize-9-16.tex` are proved,
  including a complete self-contained proof of the cited Bollobás–Nikiforov stability theorem and `⌊n / 24⌋ + 3` (`≥ n / 24 + 2`) pairwise non-isomorphic tight
  graphs on `n` vertices whenever `12 ∣ n` (`many_tight_graphs`). Two scope boundaries are left
  unformalized by design:
  - The open spectral Conlon–Fox–Sudakov problem (`\label{prob:spectral-CFS}`, Section 5.1) is a
    research question and is not formalized as a theorem.
  - `tight_small_orders_witnesses` certifies tightness for all `15` small graphs listed in Table
    `\label{tab:tight-small}` (`n ≤ 42`), while the Figure 2 caption remark that these graphs
    exhaustively generate every tight graph on at most `42` vertices via computer search is not
    formalized as an exhaustiveness claim.
- **Standing conventions**: Under Subsection 1.3 (*"In the edge-spectral setting, we assume that
  $G$ contains no isolated vertex, and extremal graphs are described accordingly"*), the
  edge-spectral equality characterizations and `\label{thm:edge-spectral-intro}` include
  `∀ v, 0 < G.degree v`, alongside strictly more general isolated-vertex-insensitive versions on
  the induced subgraph `G.induce {v | 0 < G.degree v}`.
- **Formalization notes**: `None.` (see `## Formalization Notes`).

## Section-to-Module Mapping

All paper-specific declarations live in `namespace SimpleGraph.SpectralBook` and are re-exported
through the umbrella module [`Papers/arxiv_2609_20225.lean`](Papers/arxiv_2609_20225/)
(`'Papers.arxiv_2609_20225'`).

| Module | Source sections | Key Lean declarations |
|:--- |:--- |:--- |
| [`PerronCounting.lean`](Papers/arxiv_2609_20225/PerronCounting.lean) | Section 2.1 | `exists_connectedComponent_adjSpectralRadius_eq`, `adjSpectralRadius_turanGraph_two`, `edgeTriangleCount`, `vertexTriangleCount`, `outsideEdgeCount`, `weightedTriangles`, `weightedOutsideEdges`, `sum_neighborFinset_degree_eq`, `weightedTriangles_sub_weightedOutsideEdges`, `sum_neighborFinset_vertexTriangleCount_le`, `adjSpectralRadius_mul_weightedTriangles_le`, `weightedTriangles_le_half_bookSize_mul_adjSpectralRadius`, `weightedTriangles_pos_of_card_edgeFinset_le_sq`, `spectral_bollobas_nikiforov` |
| [`SpectralBounds.lean`](Papers/arxiv_2609_20225/SpectralBounds.lean) | Sections 1, 2.2–2.4, 5.2 | `bookSize_ge_edgeSpectral`, `bookSize_eq_edgeSpectral_iff`, `IsRegularCompleteMultipartite`, `bookSize_ge_two_lambda`, `bookSize_eq_two_lambda_iff`, `three_mul_card_cliqueFinset_three_ge_refined`, `three_mul_card_cliqueFinset_three_eq_refined_iff`, `bookSize_ge_third_adjSpectralRadius`, `bookSize_ge_floor_sixth_add_one`, `bookSize_eq_third_adjSpectralRadius_iff`, `adjSpectralRadius_eq_of_bookSize_eq_third`, `bookSize_ge_fixedOrder`, `bookSize_eq_two_lambda_sub_card_iff`, `bookSize_eq_lambda_sub_third_card_iff`, `adjSpectralRadius_turanGraph_ge`, `spectral_khadziivanov` |
| [`TightCore.lean`](Papers/arxiv_2609_20225/TightCore.lean) | Sections 3.1, 3.3 | `blowUp`, `balancedBlowUp`, `IsTight`, `card_le_two_mul_sum_triangle_codegree`, `six_mul_bookSize_eq_card_iff_isTight`, `IsTight.cliqueFree_four`, `IsTight.commonNeighbors_and_nonNeighbors`, `IsTight.twelve_dvd_card_of_forall_edge_triangle`, `triangleLiftWeight`, `triangleLift`, `triangleLift_properties` |
| [`ExtremalFamilies.lean`](Papers/arxiv_2609_20225/ExtremalFamilies.lean) | Sections 3.2, 3.4 | `k3TensorKs`, `efrGraph`, `bookSize_efrGraph_eq_edgeSpectral`, `isTight_efrGraph_four`, `joinEmpty`, `adjSpectralRadius_joinEmpty_eq`, `bookSize_joinEmpty_eq_edgeSpectral`, `prismBase`, `prismBlowUp`, `isTight_prismBlowUp_self`, `icosaComplement`, `icosaComplementBlowUp`, `isTight_icosaComplement`, `jBase`, `jGraph`, `isTight_jGraph`, `not_iso_jGraph`, `exists_tight_of_six_dvd`, `many_tight_graphs`, `tight_small_orders_witnesses` |
| [`Appendix.lean`](Papers/arxiv_2609_20225/Appendix.lean) | Appendix A & Section 4.1 | `sameSideFinset`, `card_sameSideFinset_eq`, `exists_mem_sameSideFinset_of_triangle`, `card_le_sum_sameSideFinset_triangle`, `bookSize_mul_sum_sq_degree_sub_le`, `bollobas_nikiforov_book_stability` |
| [`BipartiteCompletion.lean`](Papers/arxiv_2609_20225/BipartiteCompletion.lean) | Section 4.2 | `completeBipartiteOn`, `iso_turanGraph_two_of_completeBipartiteOn`, `edgeEditDist`, `bipartite_completion_of_edge`, `bipartite_completion`, `adjSpectralRadius_sub_le_sqrt_two_mul_card_sdiff` |
| [`Stability.lean`](Papers/arxiv_2609_20225/Stability.lean) | Section 4 | `spectral_book_or_induced_bipartite`, `vertex_spectral_book_stability_explicit`, `vertex_spectral_book_stability`, `exists_vertex_cut_edges_le_of_three_mul_bookSize_lt`, `edge_spectral_book_stability_explicit`, `edge_spectral_book_stability` |
| [`Witnesses.lean`](Papers/arxiv_2609_20225/Witnesses.lean) | Sections 1.1, 1.3 & intended-domain witnesses | `bookSize_gt_sixth_card_of_adjSpectralRadius_gt`, `bookSize_gt_third_sqrt_edges_of_nosal`, `witness_efrGraph_five_one`, `witness_turanGraph_nine_three`, `witness_completeGraph_four_BN_refined`, `witness_efrGraph_four_one_tight`, `witness_triangleLift_icosaComplement`, `witness_stability_efrGraph_four_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_20225'
```
