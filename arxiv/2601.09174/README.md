# Line Multigraphs of General Hypergraphs (`arXiv:2601.09174v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kauê Cardoso, *"Line Multigraphs of General Hypergraphs"*
(`arXiv:2601.09174v2`, `2026-07-27`), inside `namespace Papers.arxiv_2601_09174` and exported via
`Papers/arxiv_2601_09174.lean`.

## Source & Attribution

- **Title**: *Line Multigraphs of General Hypergraphs*
- **Author(s)**: Kauê Cardoso
- **Copyright**: Copyright © 2026 Kauê Cardoso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09174 (`arXiv:2601.09174v2`, updated `2026-07-27`);
  arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

Every definition, example, lemma, proposition, theorem, corollary, remark, and TikZ figure
construction in `Line_Arxiv.tex` (`arXiv:2601.09174v2`, Sections 2–5)
is formalized on Mathlib's set-based `Hypergraph V` and `Graph α β` carriers (`SimpleGraph V` for
`2`-uniform simple graphs, `Matrix` and `Polynomial` for incidence, adjacency, and signless
Laplacian spectra) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorems and zero open-conjecture hypotheses.

## Module Map

| Lean Module | Source Section (`Line_Arxiv.tex`) | Highlights |
| :--- | :--- | :--- |
| `GraphMatrixSupport.lean` | Foundational Support | `graphLinkEdgeSet`, `graphEdgeMultiplicity`, `graphDegree`, `IsSemiRegularBipartite` (via `SimpleGraph.IsBipartiteWith`), `realSpectralRadius`, symmetric max-eigenvalue bridges (wrapping `Matrix.IsSymm.maxEigenvalue`), `matrix_charpoly_smul` |
| `Preliminaries.lean` | Section 2 (, lines 105–188) | `coRank`, `IsSimpleHypergraph`, `lineMultigraph`, `exampleFigureOne`, `hypergraphAvgDegree`, `isConnected_lineMultigraph_iff`, `simple_lineMultigraph_iff_isLinear` |
| `MultigraphAdj.lean` | Section 2 (lines 153–156) & Section 4 (lines 383–385) | `graphMaxDegree`, `graphMinDegree`, `graphAvgDegree`, `IsRegularGraph`, `graphAdjMatrix`, row-sum & `Graph.Iso` invariance |
| `MultigraphSpectrum.lean` | Section 5 | `graphAdjSpectralRadius`, Perron–Frobenius irreducibility & positivity, Stevanović bounds $\delta \le d \le \rho \le \Delta$ & regularity equality criteria |
| `RegularityAndCollars.lean` | Section 3 (, lines 193–308) | `degree_lineMultigraph_eq_sum_sub_ncard`, `IsEdgeRegular`, `IsSkewEdgeRegular`, `isEdgeRegular_toHypergraph_iff`, `isRegularGraph_lineMultigraph_iff`, `IsCollar`, `isCollar_toHypergraph_iff_even_cycle`, `isBipartite_lineMultigraph_of_isCollar` |
| `HypergraphRepresentations.lean` | Section 3 (lines 310–345) | `dualHypergraph` & `prop_all_multigraphs`, `paddedDualHypergraph`, `removeVertex`, `uniformizeTo`, `padSingleEdge` |
| `LineEquivalenceAndReduction.lean` | Section 3 (lines 349–366) | `LineEquivalent`, `lineEquivalent_iff_exists_equiv_ncard`, `lineEquiv_diag_counterexample`, `IsReducedHypergraph`, `exists_reduced_lineEquivalent`, `exampleFigureOne_reduced_witness` |
| `IncidenceMatrix.lean` | Section 4 & Section 5 | `hypergraphIncidenceMatrix`, `hypergraphCardMatrix`, `transpose_mul_incidenceMatrix_eq`, `maxRank_neg_le_of_isRoot_charpoly`, `neg_maxRank_isRoot_charpoly_lineMultigraph_iff`, `uniformCore`, `neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar`, `signlessLaplacian` |
| `EssentialCore.lean` | Section 4 (lines 482–518) | `IsDoublyCovering` & `essentialCore`, order-independent peeling, `coreNullspaceEquivEigenspace` & `rootMultiplicity_neg_maxRank_eq`, `collar_family_le_rootMultiplicity_neg_maxRank` |
| `EssentialCoreGraphs.lean` | Section 4 (, lines 520–526) | `essentialCore_toHypergraph_eq_bot_iff_isTree`, `rootMultiplicity_neg_two_toHypergraph_eq_zero_iff`, `rootMultiplicity_neg_two_toHypergraph_eq_zero_iff_isTree_or_unicyclic_odd`, `two_neg_lt_eigenvalues_toHypergraph_iff_isTree_or_unicyclic_odd` |
| `SignlessLaplacianBounds.lean` | Section 5 (, lines 535–597) | `realSpectralRadius_mul_transpose_eq_transpose_mul`, `signlessLapSpectralRadius_sub_le_lineMultigraph`, `eq_sub_rank_or_coRank_iff_isUniform`, `teo_qcotas_equality_iff` |
| `PowerHypergraph.lean` | Section 5 (lines 599–683) | `powerHypergraph`, `powerHypergraphIsoPaddedExpanded`, `scaledMultigraph`, `lineMultigraphPowerIsoScaled`, `eval_charpoly_lineMultigraph_power`, `rank_signlessLaplacian_eq_card_pos_eigs`, `charpoly_signlessLaplacian_power_pos` ( for $k > rt$) & `charpoly_signlessLaplacian_power_zero` (`v2` Remark, $k = rt$) |
| `Witnesses.lean` | Figures & Witnesses | `figureCollar` (, 21 vertices) & `figureCollar_essentialCore_spec`, `figurePowerP4` ($(P_4)^5_2$), `sharpness_prop_all_multigraphs_K2`/`B22`/`P3` & `witness_prop_all_multigraphs_K3`, `power_zero_padding_K4_witness`, `nonUniformWitness` |

## Formalization Notes

### 1. Diagonal vs. Distinct-Hyperedge Intersection in Line-Equivalence (`Line_Arxiv.tex:350`, `arXiv:2601.09174v2`)

In `Line_Arxiv.tex` (, line 350), two hypergraphs $\mathcal{H}_1$ and
$\mathcal{H}_2$ are defined to be *line-equivalent* if there exists a bijection
$\varphi : E(\mathcal{H}_1) \to E(\mathcal{H}_2)$ such that $|e \cap f| = |\varphi(e) \cap
\varphi(f)|$ for all $e, f \in E(\mathcal{H}_1)$, followed immediately by "Equivalently, $\varphi$
extends to an isomorphism of the multigraphs $\mathcal{L}(\mathcal{H}_1)$ and
$\mathcal{L}(\mathcal{H}_2)$."

When $e = f$, the literal condition $|e \cap e| = |\varphi(e) \cap \varphi(e)|$ forces
$|e| = |\varphi(e)|$, which prevents any hyperedge-cardinality-changing padding or degree-one
reduction (including `Corollary \ref{cor:uniform_representation}`, `Remark \ref{rem:redundancy}`,
and `Theorem \ref{teo:reduced_exists}`) from preserving line-equivalence. Restricting the
intersection condition to distinct hyperedges $e \neq f$ reconciles both clauses of
 with the remainder of Section 3:
- `Papers.arxiv_2601_09174.LineEquivalent` defines $\mathcal{H}_1 \sim \mathcal{H}_2$ via
  `Nonempty ((lineMultigraph H₁).Iso (lineMultigraph H₂))`.
- `Papers.arxiv_2601_09174.lineEquivalent_iff_exists_equiv_ncard` proves equivalence with the
  off-diagonal cardinality condition `∀ e f : E(H₁), e ≠ f → (e ∩ f).ncard = (φ e ∩ φ f).ncard`.
- `Papers.arxiv_2601_09174.lineEquiv_diag_counterexample` exhibits a concrete witness on $P_3$
  and a single-edge padding showing that the off-diagonal guard $e \neq f$ is necessary.

### 2. Revision `v2` Alignment & Supplementary Results Retained

- Both boundary-case restrictions addressed by the authors in `arXiv:2601.09174v2`—the hypothesis
  that every vertex has at least two distinct neighbors in Proposition 
  (`Line_Arxiv.tex:310–317`, formalized in `prop_all_multigraphs` with sharpness witnesses
  `sharpness_prop_all_multigraphs_K2`/`B22`/`P3`) and the $k > rt$ condition in Theorem
   alongside the $k = rt$ Remark (`Line_Arxiv.tex:657–683`, formalized
  in `charpoly_signlessLaplacian_power_pos` and `charpoly_signlessLaplacian_power_zero` with
  witness `power_zero_padding_K4_witness`)—are verified directly on the `v2` statements.
- Supplementary results retained from the earlier draft alongside the `v2` text: the Zagreb-index
  edge-count formulas (`zagrebIndex`, `two_mul_ncard_edgeSet_lineMultigraph` in
  `RegularityAndCollars.lean`), the padded uniform incidence dual (`paddedDualHypergraph` in
  `HypergraphRepresentations.lean`) realizing connected loopless multigraphs on $\ge 3$ vertices,
  and the $(P_4)^5_2$ witness (`figurePowerP4` in `Witnesses.lean`).
