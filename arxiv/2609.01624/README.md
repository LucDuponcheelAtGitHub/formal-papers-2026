# Higher-Order Rich Clubs and Configuration Models on General Directed Hypergraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
Jason P. Smith, Celia Hacker, Jānis Lazovskis, Florian Unger, Keith M. Smith, and
Daniela Egas Santander,
*Higher-order rich clubs and configuration models on general directed hypergraphs*,
`arXiv:2609.01624v2` (2026).

## Source & Attribution

- **Title**: *Higher-order rich clubs and configuration models on general directed hypergraphs*
- **Author(s)**: Jason P. Smith, Celia Hacker, Jānis Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander
- **Copyright**: Copyright © 2026 Jason P. Smith, Celia Hacker, Jānis Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01624 (`arXiv:2609.01624v2`); arXiv cs.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all mathematical definitions, constructions, lemmas, propositions,
theorems, corollaries, algorithms, worked diagrammatic/tabular examples, and statistical
permutation-test results in `arXiv:2609.01624v2`, inside
`namespace Papers.arxiv_2609_01624`. Section 4.7 empirical dataset figures and plots
(connectome biological analyses on C. elegans, Drosophila larva, MICrONS; Whitman/Burns/Shakespeare
poetry corpora; infectious exhibition contact data; XGI database benchmarks) and Section 6
conclusions are outside formal theorem proving, while every mathematical model, similarity
metric, and structural example underlying them (maximal-clique connectome hypergraphs, Jaccard
index, walk hypergraphs with repeated vertices and Whitman's cropped multiplicities, temporal
causal-chain TO-hypergraphs, and general configuration model specializations) is formalized in full.

## Module Map

- [Papers/arxiv_2609_01624.lean](Papers/arxiv_2609_01624/) — Root umbrella module importing all
  16 paper submodules.
- [TOHypergraph.lean](Papers/arxiv_2609_01624/TOHypergraph.lean) — Section 2.1 (`preliminaries.tex:4-162`): totally ordered
  hypergraphs (`TOHypergraph`), simple/reduced/`k`-regular classes, positional/tiered/`I`/combined
  degrees and handshaking formulas, strict/cropped/cropped-simple/edge-induced subhypergraphs, and
  embeddings of `Digraph` and `SimpleGraph`.
- [SimplicialBridge.lean](Papers/arxiv_2609_01624/SimplicialBridge.lean) — Section 2.2 part 1 (`preliminaries.tex:164-183`):
  undirected hypergraphs (`UndirectedHypergraph`), hereditary closure/core Galois adjunctions,
  equivalence with `AbstractSimplicialComplex`, directed simplicial complexes, closure/core
  adjunctions with `TOHypergraph`, and directed flag complexes `directedFlagComplex`.
- [Symmetrization.lean](Papers/arxiv_2609_01624/Symmetrization.lean) — Section 2.2 part 2 (`preliminaries.tex:181-242`):
  hereditary TO-hypergraphs, symmetrization functors (`symmUndirectedHypergraph`,
  `symmSimplicialComplex`), 6-category morphisms including vertex collapse, naturality diagrams,
  filtration commutation, maximal-simplex reduced hypergraphs (`maximalFacesHypergraph`,
  `maximalSimplicesTOHypergraph`), non-functoriality witnesses, and Figure 3 (`fig3Graph`).
- [Density.lean](Papers/arxiv_2609_01624/Density.lean) — Sections 3.1 and 4.2 (`preliminaries.tex:250-262`,
  `to_richclub.tex:117-184`): `maxKEdges`, `subedgeCount`, `iDensity`, `combinedDensity`,
  `reducedKDensity`, `simpleKDensity`, `simpleGraphDensity`, `digraphDensity`, ordered LYM
  inequality, Proposition `prop:hrc density values`, and sharp formalization-note repairs.
- [ConfigurationModel.lean](Papers/arxiv_2609_01624/ConfigurationModel.lean) — Sections 3.1, 4.3, and 4.6
  (`preliminaries.tex:292-315`, `to_richclub.tex:283-346, 476-487`): directed-graph and TO
  configuration models (`DigraphCMShuffleSpace`, `TOCMShuffleSpace`), stub-pairing equivalence and
  non-uniformity witness, Algorithm 1 (`algorithm1Tier`), `Figure 8` worked example
  (`exampleCM_H`), uniform shuffle expectation, and `I`-combined configuration model
  (`ICMShuffleSpace`, `toICombinedConfigurationModel`) with `{2}` counterexample.
- [ErdosRenyiDegenerates.lean](Papers/arxiv_2609_01624/ErdosRenyiDegenerates.lean) — Sections 4.2 and 4.4
  (`to_richclub.tex:265-267`, `degenerates.tex:1-40`): Bernoulli `H(N, p)` and fixed-count
  `H(N, L)` Erdős–Rényi TO-hypergraphs, exact and birthday-exponential bounds, and asymptotic
  vanishing of degenerate edges (`erDegenerateEdges_tendsto_zero`,
  `cmErDegenerateEdges_tendsto_zero`, `cmErDistinctDegenerateEdges_tendsto_zero`).
- [PermutationStats.lean](Papers/arxiv_2609_01624/PermutationStats.lean) — Appendix A (`stats_V2.tex:1-46`): one-sample
  upper-tail p-value (`oneSamplePValue`), two-sample permutation test (`twoSamplePermPValue`)
  bridged to `ProbabilityTheory.randomizationPValue` and `monteCarloPValue`, exact `(1, n₂)`
  collapse, Fisher sign-flip non-equivalence, and `O(1 / (n₂ + 1))` convergence.
- [RichClub.lean](Papers/arxiv_2609_01624/RichClub.lean) — Sections 3, 4.1, 4.3, and 4.6 (`preliminaries.tex:264-288`,
  `to_richclub.tex:6-22, 189-251, 364-379, 463-474`): centrality filtrations, unnormalized graph
  and digraph rich club curves, abstract framework (`abstractRichClubCurve` and
  `abstractNormalizedRichClubCurve` with hypergraph-dependent centrality), tiered/positional/
  combined hyper-rich club curves, `k = 2` recovery + `ℓ = 0` isolated-vertex counterexample, and
  `Figure 9` pipeline worked table (`pipelineExampleH`).
- [NormalizedRichClub.lean](Papers/arxiv_2609_01624/NormalizedRichClub.lean) — Sections 3.1, 4.5, and 4.6
  (`preliminaries.tex:322-353`, `to_richclub.tex:353-496`): normalized digraph and TO-hypergraph
  rich club curves, instantiations of `abstractNormalizedRichClubCurve`, `k = 2` recovery +
  `ℓ = 0` counterexample, Proposition `prop:edge_count_functions` (`edgeCountRichClubApprox`),
  support/rich-club region thresholds, degree bands, ensemble normalization ratio, and normalized
  combined curves.
- [TemporalPoetic.lean](Papers/arxiv_2609_01624/TemporalPoetic.lean) — Section 4.7 (`to_richclub.tex:503-592`):
  connectome maximal-clique hypergraphs (`connectomeTOHypergraph`), `jaccardIndex`, walk
  hypergraphs (`WalkHypergraph`), Whitman cropped multiplicity theorem
  (`whitman_cropped_multiplicities`), and multiedge `TemporalGraph` / temporal causal-chain
  TO-hypergraphs (`temporalTOHypergraph`, `maximalTemporalTOHypergraph`).
- [GeneralHypergraph.lean](Papers/arxiv_2609_01624/GeneralHypergraph.lean) — Section 5.1 (`generalized_richclub.tex:8-98`):
  `GeneralDirectedHypergraph`, `HTHypergraph`, ordered-partition characterization, equivalences
  for HT, undirected, simple-graph, and TO hypergraphs, positional/tiered/`I`/combined degrees,
  cropped and strict subhypergraphs, multinomial counting lemma for `\hat{\cP}^k(V)`
  (`card_validSimpleGenKEdges`), and general densities.
- [GeneralRichClub.lean](Papers/arxiv_2609_01624/GeneralRichClub.lean) — Section 5.1–5.2
  (`generalized_richclub.tex:54-100, 150`): generalized filtrations and unnormalized tiered,
  positional, and `I`-combined rich club curves with TO-compatibility.
- [GeneralConfigurationModel.lean](Papers/arxiv_2609_01624/GeneralConfigurationModel.lean) — Section 5.2
  (`generalized_richclub.tex:102-117`): general configuration model `H^{GCM}`
  (`toGeneralConfigurationModel`, `GenCMShuffleSpace`, `genCMExpectation`), `Nodup`-guarded
  degenerate row detection (`isDegenerateGenRow`, `mem_nonDegenerateGenRows_iff`), reroll
  invariance, and degree preservation without degenerates.
- [GeneralConfigurationModelSpecializations.lean](Papers/arxiv_2609_01624/GeneralConfigurationModelSpecializations.lean) —
  Section 5.2 (`generalized_richclub.tex:109-135`): `Figure 14` (`fig:general_CM`) worked
  example (`figGenOrigH` / `figGenShufH`) and pool/size specializations for TO, undirected, and HT
  hypergraphs.
- [GeneralNormalizedRichClub.lean](Papers/arxiv_2609_01624/GeneralNormalizedRichClub.lean) — Section 5.2
  (`generalized_richclub.tex:80-86, 138-150`): general normalized tiered, positional, and
  `H^{GCM}`-normalized combined `I`-curves, HT `k = 2` coincidence, breadth-`1` regular density
  (`genRegularKDensity`), and the verbatim pooled general `I`-combined configuration model
  `H^{GICM}` (`toGenICombinedConfigurationModel`, `genPooledNormalizedCombinedRichClub`).
- [SimpleGraphConfigurationModel.lean](Papers/arxiv_2609_01624/SimpleGraphConfigurationModel.lean) — Sections 3.1 and 5.2
  (`preliminaries.tex:292-353`, `generalized_richclub.tex:126-127`): undirected simple-graph
  configuration model `G^{CM}` (`SimpleGraphCMShuffleSpace`), bridge to `GenCMShuffleSpace`, and
  edge-count ratio equality (`simpleGraphNormalizedRichClub_eq_edgeCountRatio`).

## Formalization Notes

The following minor mathematical discrepancies and source-ambiguity resolutions were identified
while formalizing *Higher-order rich clubs and configuration models on general directed
hypergraphs* (`arXiv:2609.01624v2`); none invalidate the main framework or core theorems:

1. **Typo in Proposition 4.5 upper bound (`to_richclub.tex:173`, `prop:hrc density values`)**:
   For a reduced `i`-regular TO-hypergraph `H` (`2 ≤ i ≤ k`), the paper writes
   `δ_r^k(H) ≤ ((2^i - 2 - 1) / (2^k - 2 - 1)) * ((n - k)! / (n - i)!) ≤ 1`,
   printing `- 2 - 1` instead of `- i - 1` and `- k - 1` from `β^m = 2^m - m - 1`.
   On `V = Fin 3` with `i = 2`, `k = 3`, and the complete `2`-regular simple TO-hypergraph,
   `δ_r^3(H) = 1 / 4` whereas the literal expression gives `1 / 5`
   (`Papers.arxiv_2609_01624.reducedKDensity_literal_bound_counterexample`). Replacing `2^m - 2 - 1`
   with `2^m - m - 1` restores the sharp bound
   (`Papers.arxiv_2609_01624.reducedKDensity_le_of_isReduced_isKRegular`).

2. **`k`-regular simplification of `δ_s^k(H)` (`to_richclub.tex:164`, `def:k_density`)**:
   The remark after `def:k_density` states that when `H` is `k`-regular, both `δ_r^k(H)` and
   `δ_s^k(H)` reduce to `|E^k| / P^k(V)`. While exact for `δ_r^k(H)` (and `δ_s^2(H)`), for `k ≥ 3`
   and `E^k ≠ 0` the denominator of `δ_s^k(H)` retains the positive lower-tier terms
   `∑_{i=2}^{k-1} β^i P^i(V)`, giving `(β^k |E^k|) / (∑_{i=2}^k β^i P^i(V))`
   (`Papers.arxiv_2609_01624.simpleKDensity_eq_of_isKRegular`) rather than `|E^k| / P^k(V)`
   (`Papers.arxiv_2609_01624.exists_isKRegular_simpleKDensity_ne`).

3. **Boundary case `ℓ = 0` in unnormalized `k = 2` digraph recovery (`to_richclub.tex:204-208`,
   `def:tiered_unnormalized_curves`)**:
   Because `H^2 = (V^2, E^2)` is edge-induced (`preliminaries.tex:146-151`, `def:edge_subhyper`),
   `V^2` omits isolated vertices of `D` (`d^2(v) = 0`), whereas at `ℓ = 0` the graph degree
   filtration retains `W_0 = V`. On `Fin 3` with the single arc `(0, 1)`, the digraph rich club
   curve at `ℓ = 0` is `1 / 6`, while `φ^2(0) = 1 / 2` across all modes
   (`Papers.arxiv_2609_01624.tieredRichClubCurve_two_zero_isolated_counterexample`). Exact
   recovery holds for all `ℓ ≥ 1`, and at `ℓ = 0` whenever `D` has no isolated vertices
   (`Papers.arxiv_2609_01624.tieredRichClubCurve_two_ofDigraph`,
   `Papers.arxiv_2609_01624.tieredRichClubCurve_two_zero_ofDigraph_of_noIsolated`).

4. **Boundary case `ℓ = 0` in normalized `k = 2` digraph recovery (`to_richclub.tex:361-362`,
   `def:normalized_tiered_curves`)**:
   Even when `D` has no isolated vertices, loop deletion in a configuration-model draw `D^{CM}`
   can create an isolated vertex omitted from `(H^{CM})^2` while retained in `W_0 = V`. On `Fin 3`
   with arcs `(0, 2)` and `(2, 1)`, `digraphTotalNormalizedRichClub` at `ℓ = 0` is `4 / 3` whereas
   `normalizedTieredRichClub` at `k = 2, ℓ = 0` is `4 / 5`
   (`Papers.arxiv_2609_01624.normalizedTieredRichClub_two_zero_counterexample`). Exact recovery
   holds for all `1 ≤ ℓ` with `2 ≤ |W_ℓ|`
   (`Papers.arxiv_2609_01624.normalizedTieredRichClub_two_ofDigraph`).

5. **Breadth `k = 1` under literal `Icc 2 k` weights (`generalized_richclub.tex:84-86, 147, 150`)**:
   Carrying over `∑_{i=2}^k β^i |E^i|` literally to general directed hypergraphs makes both the
   numerator (`Papers.arxiv_2609_01624.genWeightedKEdgeCount_one_eq_zero`) and denominator
   (`Papers.arxiv_2609_01624.genKDensityNormalizer_one_eq_zero`) vanish at breadth `k = 1`
   (indeterminate `0 / 0`). Using the regular `k`-breadth density
   `genRegularKDensity H k := genIDensity H {k}` agrees with `genReducedKDensity` on
   `k`-breadth-regular hypergraphs for `k ≥ 2` and at `k = 1` recovers Nakajima's undirected
   density `|E| / (2^|V| - |V| - 1)` (`Papers.arxiv_2609_01624.genRegularKDensity_one_undirected`).

6. **Breadth lower bound `2 ≤ k` vs. `1 ≤ k` in Definition 5.5 (`generalized_richclub.tex:106,
   126-127`, `def:shuffle-model-general`)**:
   Definition 5.5 writes "For each `2 ≤ k ≤ bmax(H)`", whereas the immediately following remark
   (`generalized_richclub.tex:126-127`) applies `H^{GCM}` to breadth-`1` undirected hypergraphs
   (and simple graphs). `Papers.arxiv_2609_01624.toGeneralConfigurationModel` indexes over all
   breadths `1 ≤ k ≤ H.bmax` (`b : Fin H.bmax` with `b.1 + 1`), repairing the `2 ≤ k` typo so that
   both breadth-`1` undirected hypergraphs and breadth-`≥ 2` directed hypergraphs are handled
   uniformly.

7. **Index typos in `Figure 9` (`to_richclub.tex:366`, `fig:pipeline`, asset `figures/pipeline.pdf`)
   and `Figure 14` (`generalized_richclub.tex:111`, `fig:general_CM`, asset
   `figures/general_configuration_model.pdf`)**:
   In `figures/pipeline.pdf`, the formula for `Φ^k` prints `∑_{i=1}^k` instead of `∑_{i=2}^k`
   (while the worked table values `Φ^3(ℓ)` use `i = 2, 3`, verified in
   `Papers.arxiv_2609_01624.tieredWeightedEdgeCurve_pipelineExampleH`). In
   `figures/general_configuration_model.pdf`, the third size vector label prints
   `p_2^3 = (3, 3, 2)` instead of `p_3^3 = (3, 3, 2)` (verified in
   `Papers.arxiv_2609_01624.figGenWorkedExample_properties`).

8. **Cross-reference typo in `stats_V2.tex:22` (`app:stats`)**:
   The text mentions recovering equation `(1)` as the special case with sample sizes `(n_ℓ, 1)`,
   meaning `(n_1, n_2) = (1, n_ℓ)` as used in `stats_V2.tex:36-45` and formalized in
   `Papers.arxiv_2609_01624.twoSamplePermPValue_one_left`.

9. **Formalization design choices resolving source ambiguities**:
   - **Section 5.2 combined normalization (`H^{GCM}` vs. pooled `H^{GICM}`,
     `generalized_richclub.tex:150` vs. `to_richclub.tex:476-487`)**: Section 5.2 states both that
     the `I`-combined hyper-rich club "carries over verbatim" and that tiered and combined notions
     coincide for HT-hypergraphs (breadth `2`, two distinct parts), while defining only `H^{GCM}`.
     `GeneralNormalizedRichClub.lean` formalizes both readings:
     `Papers.arxiv_2609_01624.genNormalizedCombinedRichClub` normalizes via `H^{GCM}`
     (independent per-breadth, per-position shuffling), matching the HT-hypergraph coincidence
     remark (`Papers.arxiv_2609_01624.genNormalizedCombinedRichClub_ht_bmax_eq`,
     `genNormalizedCombinedRichClub_two_eq`); and
     `Papers.arxiv_2609_01624.toGenICombinedConfigurationModel` /
     `genPooledNormalizedCombinedRichClub` formalizes the verbatim pooled general `I`-combined
     model `H^{GICM}`, recovering `iCombinedPool` on TO-hypergraphs (`genICombinedPool_toGeneral`),
     matching `H^{GCM}`'s single-part pool on breadth-`1` undirected hypergraphs
     (`genICombinedRawRows_undirected_preserves_pool`), and witnessing that `H^{GICM}` differs from
     `H^{GCM}` on breadth-`2` HT-hypergraphs
     (`exists_ht_genICombined_not_preserving_posDegree`), consistent with `to_richclub.tex:486`.
   - **Temporal causal-chain deduplication (`to_richclub.tex:571-579`, `sec:temporal`)**:
     `TemporalGraph.edges` is a `Multiset (TemporalEdge V)` supporting parallel interactions with
     identical endpoints and timestamps (`temporalGraph_same_timestamp_multiedge`), while
     `temporalTOHypergraph` and `maximalTemporalTOHypergraph` return simple TO-hypergraphs
     following the standing simplicity convention of Section 2.1 (deduplicating distinct timestamped
     chains that trace the same duplicate-free vertex tuple).
