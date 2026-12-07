# Formalization of *Two counterexamples to a conjecture about even cycles* (`arXiv:2603.24515v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Conlon, Eion Mulrenin, and Cosmin Pohoata's paper
*"Two counterexamples to a conjecture about even cycles"* (`arXiv:2603.24515v1`), proved entirely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero external axiomatized theorems.

## Formalization Notes

The notes below record discrepancies encountered when formalizing David Conlon, Eion Mulrenin,
and Cosmin Pohoata, *"Two counterexamples to a conjecture about even cycles"* (`arXiv:2603.24515v1`,
`cycles.tex`).

### 1. Missing `"1-"` Qualifier in Section 4 Subdivision Remark (`cycles.tex:448-452`)

- **Source location**: `cycles.tex:448-452` (`arXiv:2603.24515v1`, Section 4, *Concluding remarks*).
- **Note**: The concluding remark states that for any integer $k \ge 2$, the incidence graph
  $G_{\mathscr{L}}(q)$ between the points of $\mathbb{F}_q^k$ and $q$ parallel classes of lines
  satisfies
  $$\mathrm{ex}(G_{\mathscr{L}}(q), H) = o(e(G_{\mathscr{L}}(q)))$$
  *"for every fixed graph $H$ that is a subdivision of a bipartite graph."* Literally interpreted
  for arbitrary edge subdivisions (even restricting to bipartite proper subdivisions in which every
  edge is subdivided at least once), this statement is false: the Section 3 lifting lemma
  (`lem: no-rectangles`) relies specifically on each edge of a bipartite host graph being
  subdivided **once** (`1`-subdivision).
- **Lean counterexample** ([`MainResults.lean`](Papers/arxiv_2603_24515/MainResults.lean)):
  - `edgeSubdivision` defines the general subdivision of a simple graph replacing each edge $e$ by
    a path with $m(e)$ internal vertices (agreeing with `SimpleGraph.oneSubdivision` when
    $m \equiv 1$, proved in `edgeSubdivision_ones_iso_oneSubdivision`).
  - `exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten` constructs a proper
    edge subdivision of the bipartite graph `SimpleGraph.cycleGraph 4` (with $(1, 1, 1, 3)$
    internal subdivision vertices, hence odd $\ge 1$ on every edge) that is isomorphic to the
    bipartite cycle `SimpleGraph.cycleGraph 10`.
  - In dimension $k = 5 \ge 2$, taking $\mathscr{L}$ to be the $q$ Wenger parallel classes of lines
    in $\mathbb{F}_q^5$ yields $G_{\mathscr{L}}(q) = W_5(q)$, which is $C_{10}$-free for every
    finite field $F$ (`free_cycleGraph_ten_wengerGraph_five`). Hence
    `wengerGraph_fin_five_subdivision_sharpness` proves
    $$\mathrm{ex}(W_5(F), C_{10}) = |E(W_5(F))| = q^6,$$
    showing that $\mathrm{ex}(G_{\mathscr{L}}(q), C_{10}) = e(G_{\mathscr{L}}(q)) \neq o(e(G_{\mathscr{L}}(q)))$.
- **Formalized repair** ([`PlanarAuxCherry.lean`](Papers/arxiv_2603_24515/PlanarAuxCherry.lean) and [`MainResults.lean`](Papers/arxiv_2603_24515/MainResults.lean)):
  - Restricting $H$ to the **$1$-subdivision** `B.oneSubdivision` of any finite bipartite graph `B`
    gives the intended bound in `card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph`,
    `relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le`,
    `pointLineIncidenceGraph_oneSubdivision_threshold`, and
    `isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph`, together with the specialization
    to $H = C_{4k} \simeq (C_{2k})'$ in $W_{2k}(q)$ (`cycleGraph_two_mul_oneSubdivisionIso`,
    `wengerGraph_two_mul_c_four_mul_free_bound`, `wengerGraph_two_mul_c_four_mul_threshold`).

## Source & Attribution

- **Title**: *Two counterexamples to a conjecture about even cycles*
- **Author(s)**: David Conlon, Eion Mulrenin, Cosmin Pohoata
- **Copyright**: Copyright © 2026 David Conlon, Eion Mulrenin, Cosmin Pohoata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24515 (`arXiv:2603.24515v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every formalizable mathematical definition, conjecture, lemma, theorem,
  and Section 4 generalization in `cycles.tex` (`arXiv:2603.24515v1`)
  is proved in `Papers.arxiv_2603_24515`. Background historical citations in Section 1
  (Erdős–Simonovits compactness, Bondy–Simonovits, generalized polygons, Győri, Kühn–Osthus)
  and heuristic expectations in Section 4 concerning general pairs $(C_{4k}, C_{4k+2})$ for
  $k \ge 3$ are prose motivation rather than claims proved in the paper.
- **Note**: In Section 4 (`cycles.tex:448-452`), the concluding remark writes
  *"a subdivision of a bipartite graph"* where the proof requires the **$1$-subdivision**. We
  formalize both the true $1$-subdivision theorem (`B.oneSubdivision`) and an explicit
  counterexample for general subdivisions (`cycleGraph 10` as a $(1,1,1,3)$-subdivision of
  `cycleGraph 4` on `wengerGraph F 5`); see `## Formalization Notes`.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2603_24515.lean`](Papers/arxiv_2603_24515/) | Root module re-exporting all formalization leaves |
| [`HypercubeLayerBasis.lean`](Papers/arxiv_2603_24515/HypercubeLayerBasis.lean) | Hypercube odd layers $L_r(Q_n)$, $\mathbb{F}_2^r$-basis layer subgraphs $G_r(v_0, \omega)$, and deterministic $C_6$-freeness |
| [`GrebennikovMarciano.lean`](Papers/arxiv_2603_24515/GrebennikovMarciano.lean) | First-moment averaging bound ($\ge 4725 / 32768$ per layer) and $C_6^-$-free odd-layer union ($\ge 4725 / 65536$ of $E(Q_n)$) |
| [`PrefixColoring.lean`](Papers/arxiv_2603_24515/PrefixColoring.lean) | Axenovich–Martin–Winter modulo-3 prefix-weight coloring, $1/3$ pigeonhole bound, and $C_{10}$-elimination |
| [`ChungHypercube.lean`](Papers/arxiv_2603_24515/ChungHypercube.lean) | Host extremal number $\mathrm{ex}(G, H)$, Verstraëte's conjecture, and Chung's $\mathrm{ex}(Q_n, C_8) = O(n^{-1/4}|E(Q_n)|) = o(|E(Q_n)|)$ theorem |
| [`AffineIncidence.lean`](Papers/arxiv_2603_24515/AffineIncidence.lean) | Affine lines/planes/parallel classes over $\mathbb{F}_q^k$, $G_{\mathscr{L}}(q)$, and the $K_{q,q}$ planar intersection decomposition |
| [`PlanarAuxCherry.lean`](Papers/arxiv_2603_24515/PlanarAuxCherry.lean) | Planar auxiliary graphs $G_\Pi^{i,j}(H)$, $1$-subdivision lifting, $C_4$-freeness from $C_8$-freeness, and cherry double-counting |
| [`WengerGraphs.lean`](Papers/arxiv_2603_24515/WengerGraphs.lean) | Wenger graphs $W_k(F)$, Vandermonde linear independence, $C_4, C_6, C_{10}$-freeness, and Theorem 3.1 ($O(q^{23/4})$ & thresholds) |
| [`MainResults.lean`](Papers/arxiv_2603_24515/MainResults.lean) | Grebennikov–Marciano's theorem, Theorems 1.2 & 1.3, refutation of Conjecture 1.1, Section 4 $1$-subdivisions & $W_{2k}(q)$, and subdivision sharpness |

## Paper-to-Lean Correspondence

| Paper Location (`cycles.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_24515`) |
|:--- |:--- |
| Conjecture 1.1 | `VerstraeteEvenCyclePairProp`, `VerstraeteEvenCycleConjecture`, disproved by `not_verstraeteEvenCyclePairProp_four_five`, `not_verstraeteEvenCycleConjecture` |
| Theorem 1.2 | `hypercube_counterexample` |
| Theorem 1.3 | `wenger_counterexample_prime_witness`, `wenger_counterexample` |
| Theorem 2.1 | `exists_free_cycleGraph_ten_le_hypercubeGraph_density`, `exists_free_cycleGraph_ten_le_hypercubeGraph` |
| Theorem 2.2 | `card_edgeFinset_le_chung_of_free_cycleGraph_eight`, `isBigO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight`, `isLittleO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight` |
| Axenovich–Martin–Winter reduction (`cycles.tex:263-269`) | `exists_prefixColorSubgraph_three_mul_ge`, `free_cycleGraph_ten_prefixColorSubgraph_of_layer`, `free_cycleGraph_ten_prefixColorSubgraph_gmOddUnion` |
| Grebennikov–Marciano construction (`cycles.tex:270-281`) | `gmLayerGraph`, `free_cycleGraph_six_gmLayerGraph`, `exists_gmLayerGraph_card_edgeFinset_ge`, `gmOddUnion`, `not_isCubeSixCycleMinus_gmOddUnion`, `exists_gmOddUnion_card_edgeFinset_ge` |
| Wenger graphs $W_k(q)$ and $C_4, C_6, C_{10}$-freeness (`cycles.tex:296-311`) | `wengerGraph`, `card_edgeFinset_wengerGraph`, `wengerDirection_linearIndependent`, `free_cycleGraph_four_wengerGraph`, `free_cycleGraph_six_wengerGraph`, `free_cycleGraph_ten_wengerGraph`, `free_cycleGraph_ten_wengerGraph_five` |
| Theorem 3.1 | `pointLineIncidenceGraph_fin_five_c8_bound`, `pointLineIncidenceGraph_fin_five_c8_threshold`, `pointLineIncidenceGraph_fin_five_primePow_threshold`, `isBigO_sup_c8_free_pointLineIncidenceGraph_fin_five` |
| Lemma 3.2 | `lineIntersectionGraphIsoSigma`, `lineIntersectionGraphIsoFinFive` |
| Lemma 3.3 | `planarAuxGraph`, `oneSubdivision_isContained_of_planarAuxGraph`, `free_cycleGraph_four_planarAuxGraph` |
| Equations `(1)`–`(2)` | `sum_choose_two_degree_inl_eq_sum_planarAuxGraph`, `choose_two_degree_inl_lower_bound`, `card_edgeFinset_le_of_free_cycleGraph_eight_fin_five` |
| Section 4 $1$-subdivision bound (`cycles.tex:448-452`) | `relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le`, `pointLineIncidenceGraph_oneSubdivision_threshold`, `isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph` |
| Section 4 $W_{2k}(q)$ corollary (`cycles.tex:453`) | `cycleGraph_two_mul_oneSubdivisionIso`, `wengerGraph_two_mul_c_four_mul_free_bound`, `wengerGraph_two_mul_c_four_mul_threshold` |
| Section 4 subdivision sharpness witness | `edgeSubdivision`, `exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten`, `wengerGraph_fin_five_subdivision_sharpness` |
