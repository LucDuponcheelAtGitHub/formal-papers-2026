# Formalization of arXiv:2610.24448 — *A Crawling Metric on the Space of Subtrees of a Tree*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, propositions, theorems, corollaries, and worked examples in the paper are formalized faithfully without substantive mathematical changes. A few routine formalization conventions are worth noting:

- **Finite metric tree representation**: Finite trees with positive edge lengths are modeled as metric multigraphs `G : MetricGraph V BEdge Ray` satisfying `[Fact G.IsMetricTree]`, with shortest-path metric `dist` on `G.Point` and canonical one-dimensional Borel length measure `G.lengthMeasure`.
- **Nonempty-edge hypothesis in Proposition 2.6**: The sharpness characterization `Papers.arxiv_2610_24448.crawlingDistLambda_isMetric_iff` includes `[Nonempty BEdge]` to make explicit the paper's standing assumption (Section 2) that the ambient tree $T$ has at least one edge.
- **Domain extension in Theorem 4.1**: To interface with `TauCeti.IsGeodesicSegment` on $\mathbb{R}$, `Papers.arxiv_2610_24448.simultaneousCrawl` is defined on all of $\mathbb{R}$ by clamping the time parameter to $[0, 1]$ via `Set.projIcc`; on $[0, 1]$ it agrees identically with $H(t) = F_{mt}$.

## Source & Attribution

- **Title**: *A Crawling Metric on the Space of Subtrees of a Tree*
- **Authors**: Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, and Kien Trung Nguyen
- **Copyright**: Copyright © 2026 Thu-Le Tran, Cao Minh Quang, Nguyen Chi Tam, and Kien Trung Nguyen (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2610.24448](https://arxiv.org/abs/2610.24448) (`arXiv:2610.24448v1`, submitted 2026-10-17, updated 2026-10-20, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_24448.lean` and `Papers/arxiv_2610_24448/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, theorem statements, examples, and proofs have been translated into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every mathematical definition, lemma, proposition, theorem, corollary, and worked example in `arXiv:2610.24448v1`. No custom axioms or unproven assumptions are used anywhere in the formalization.

Finite trees whose edges carry positive lengths are modeled directly on canonical metric multigraphs `G : MetricGraph V BEdge Ray` satisfying `[Fact G.IsMetricTree]`, equipped with their intrinsic shortest-path metric on `G.Point` (`Metric.IsRealTree G.Point`) and canonical one-dimensional Borel length measure `G.lengthMeasure` (`PaperLib.Analysis.MetricGraph.{BorelMeasure,MetricTree,TreeConvexity,TreeMeasure}`). Geodesic segments and geodesic metric spaces use `TauCeti.IsGeodesicSegment` and `TauCeti.IsGeodesicSpace` (`TauCeti.Topology.MetricSpace.Length`).

## Mathematical Overview & Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2610_24448`.

| Paper Section / Item | Lean Module | Key Declarations (in `Papers.arxiv_2610_24448`) |
|:--- |:--- |:--- |
| Sec. 2, subtrees $\mathcal{S}$, length $\mu(X)$, gap distance $d_T(X,Y)$, join $X \vee Y$, fixed-length subspace $\mathcal{S}_L$ | `Defs.lean` | `Subtree`, `Subtree.singleton`, `Subtree.top`, `Subtree.inter`, `Subtree.bridge`, `Subtree.join`, `Subtree.instSemilatticeSup`, `Subtree.len`, `Subtree.gapDist`, `SubtreeOfLen` |
| Sec. 2, Figure 1: 5-vertex, 4-edge tree with edge lengths $3, 2, 4, 1.5$ and subtree of length $7$ | `Defs.lean` | `fig1Tree`, `instFactIsMetricTreeFig1Tree`, `fig1Subtree`, `fig1Subtree_len` |
| Sec. 2, Lemma 2.1 (Bridge) & Equation (1) (join-length identity) | `Defs.lean`, `Metric.lean` | `Subtree.existsUnique_bridge`, `Subtree.eq_bridgeEndpoints_of_inter_eq`, `Subtree.bridge_subset_metricSegment`, `Subtree.bridge_subset_range_path`, `Subtree.bridge_len_eq`, `Subtree.bridge_len_pos`, `Subtree.sup_len_eq` |
| Sec. 2, Definition 2.2 (Crawling metric): $d(X,Y) = \tfrac{1}{2}\mu(X \triangle Y) + d_T(X,Y)$ | `Defs.lean`, `Metric.lean` | `crawlingDist`, `crawlingDistLambda`, `Subtree.dist_eq_crawlingDist` |
| Sec. 2, Example 2.3: disjoint and overlapping translations on a segment | `Metric.lean` | `Subtree.ofSegmentGraphIcc`, `crawlingDist_segmentGraph_disjoint_translate`, `crawlingDist_segmentGraph_overlap_translate` |
| Sec. 2, Lemma 2.4 (Bridge covering): $P^{\circ} \subseteq Y \cup P_{XY} \cup P_{YZ}$ | `Metric.lean` | `Subtree.bridge_covering`, `fig1Subtree_metric_bridge_witness` |
| Sec. 2, Theorem 2.5: $d$ is a metric on $\mathcal{S}$ | `Metric.lean` | `eq_of_crawlingDist_eq_zero`, `crawlingDist_triangle`, `Subtree.instMetricSpace` |
| Sec. 2, Proposition 2.6: $d_\lambda$ ($\lambda > 0$) is a metric on $\mathcal{S}$ iff $\lambda \ge \tfrac{1}{2}$ (under `[Nonempty BEdge]`, matching the standing assumption that $T$ has at least one edge) | `Metric.lean` | `crawlingDistLambda_isMetric_iff` |
| Sec. 2, Proposition 2.7: $x \mapsto \{x\}$ is an isometric embedding $(T, d_T) \hookrightarrow (\mathcal{S}, d)$ | `Metric.lean` | `Subtree.isometry_singleton`, `Subtree.dist_singleton` |
| Sec. 3, Definition 3.1 (Crawl): crawls and crawl cost | `Crawl.lean` | `Crawl`, `crawlCostList`, `crawlSymmDiffCostList`, `Crawl.cost`, `Crawl.cost_eq_symmDiff`, `Crawl.dist_le_cost` |
| Sec. 3, Proposition 3.2: $d(X,Y) = \mu(X \vee Y) - \tfrac{1}{2}(\mu(X) + \mu(Y))$ | `Crawl.lean` | `crawlingDist_eq_sup_len_sub_half_add`, `dist_eq_sup_len_sub_half_add` |
| Sec. 3, Proposition 3.3 (Inflate, then deflate): crawl $X \to X \vee Y \to Y$ | `Crawl.lean` | `inflateDeflateCrawl`, `cost_inflateDeflateCrawl` |
| Sec. 3, Proposition 3.4 (Deflate, then inflate): crawl $X \to X \cap Y \to Y$ when $X \cap Y \neq \emptyset$ | `Crawl.lean` | `deflateInflateCrawl`, `cost_deflateInflateCrawl` |
| Sec. 3, Theorem 3.5: $d(X,Y) = \min_\gamma \mathrm{cost}(\gamma)$ | `Crawl.lean` | `isLeast_range_crawl_cost`, `sInf_range_crawl_cost_eq`, `fig1_crawl_witness` |
| Sec. 4, tubular neighborhoods $G(r), S(s)$, synchronized radii $r(a), s(a)$, positions $F_a$, and continuous crawl $H(t) = F_{mt}$ | `Geodesic.lean` | `SubtreeOfLen.dist_eq_sdiff_add_gapDist`, `SubtreeOfLen.sup_len_sub_eq_dist`, `Subtree.growInSup`, `crawlGrowRadius`, `crawlShrinkRadius`, `crawlPosition`, `simultaneousCrawl` |
| Sec. 4, Theorem 4.1: $H$ is a constant-speed geodesic segment in $\mathcal{S}_L$ from $X$ to $Y$ | `Geodesic.lean` | `simultaneousCrawl_isGeodesicSegment`, `simultaneousCrawl_spec`, `fig1_geodesic_length_two_witness` |
| Sec. 4, Corollary 4.2: for $0 < L \le \mu(T)$, $(\mathcal{S}_L, d)$ is a nonempty geodesic metric space | `Geodesic.lean` | `nonempty_subtreeOfLen`, `instIsGeodesicSpaceSubtreeOfLen`, `isGeodesicSpace_subtreeOfLen`, `subtreeOfLen_nonempty_and_isGeodesicSpace` |

## Module Summary

- `Papers/arxiv_2610_24448/Defs.lean`: Subtree carrier, bridges, join-semilattice, length, gap distance, crawling distance, fixed-length subspace, and Figure 1 witness.
- `Papers/arxiv_2610_24448/Metric.lean`: Bridge uniqueness, join length, segment translation examples, bridge covering, metric space axioms, sharpness of $\tfrac{1}{2}$, and isometric singleton embedding.
- `Papers/arxiv_2610_24448/Crawl.lean`: Join-length distance formula, overlapping crawls, inflate-then-deflate and deflate-then-inflate optimal crawls, and variational minimum-cost theorem.
- `Papers/arxiv_2610_24448/Geodesic.lean`: Tubular subtrees inside $X \vee Y$, synchronized growth/shrinkage radii, constant-speed geodesics in $\mathcal{S}_L$, and geodesic-space structure.
- `Papers/arxiv_2610_24448.lean`: Top-level umbrella module (`Papers.arxiv_2610_24448`).
