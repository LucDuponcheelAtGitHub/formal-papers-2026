# An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Gutin, Y. Hao, and Y. Zhou, *An $O(k\log(n/k))$ Bound on Spanning
Bipartite Connectivity* (`arXiv:2609.23262`), verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity*
- **Author(s)**: G. Gutin, Y. Hao, Y. Zhou
- **Copyright**: Copyright © 2026 G. Gutin, Y. Hao, Y. Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23262 (`arXiv:2609.23262v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations reside in `namespace Papers.arxiv_2609_23262` and are proved under standard Lean
axioms, built on `Mathlib` simple-graph/partition/measure infrastructure and `TauCeti`
`SimpleGraph.IsVertexConnected` and finite uniform measure utilities:

- **Main Theorem (Theorem 1.1, eq. (1))**:
  `spanningBipartiteConnectivity_le_main` establishes
  $$f(k, n) \le \min\left\{n - 1,\; \left\lfloor 6(k - 1)\log_2\frac{n}{k - 1} \right\rfloor\right\}$$
  for all integers $2 \le k \le n / 2$, where $f(k, n)$ (`spanningBipartiteConnectivity`) is the
  least $s \in \mathbb{N}$ such that every $s$-vertex-connected simple graph on $n$ vertices
  contains a spanning bipartite $k$-vertex-connected subgraph.
- **Asymptotic Bound (Abstract & Section 5)**:
  `spanningBipartiteConnectivity_le_twelve_mul_logb`,
  `spanningBipartiteConnectivity_le_mul_log`, and `spanningBipartiteConnectivity_isBigO` prove
  $f(k, n) \le 12 k \log_2(n / k)$ and $f(k, n) = O(k \log(n / k))$ uniformly over
  $2 \le k \le n / 2$.
- **Quantitative Threshold (Theorem 4.1, eqs. (7)--(8)) & Moments (Claim 4.2, eq. (9))**:
  `spanningBipartiteConnectivity_le_quantitativeThreshold` proves $f(k, n) \le \min\{n - 1, s(k, n, d)\}$
  for any $d \ge 2k$ with $d(4/3)^{d/(k - 1)} > n$, via the conditional product moment estimate
  (`cond_integral_bichrom_le`, `integral_bichrom_le`) and expected potential bound
  (`integral_potential_lt_one_of_decay`).
- **Elementary Bounds & Extraction Infrastructure**:
  `spanningBipartiteConnectivity_le_sub_one` ($f(k, n) \le n - 1$),
  `spanningBipartiteConnectivity_one` ($f(1, n) = 1$), Propositions 2.1--2.2
  (`hasSpanningBipartiteKConnected_finset_union_of_matching`,
  `hasSpanningBipartiteKConnected_finset_insert_of_neighbors`), Lemmas 3.1--3.6, Observation 3.3,
  and Claim 3.7.
- **Source Notes**: All compiled definitions, propositions, lemmas, claims, and theorems in
  `arXiv:2609.23262` are formalized. Section 5 of the preprint consists of concluding remarks
  summarizing the existential nature of the proof and open directions toward Thomassen's
  conjecture.

## Module Map

- [Papers/arxiv_2609_23262.lean](Papers/arxiv_2609_23262/): root module re-exporting all five
  modules below.
- [Preliminaries.lean](Papers/arxiv_2609_23262/Preliminaries.lean): Sections 1--2 (`HasSpanningBipartiteKConnected`,
  `spanningBipartiteConnectivity`, elementary bounds, merging/absorbing propositions, and König
  boundary matching/cover alternative).
- [BipartiteBarrier.lean](Papers/arxiv_2609_23262/BipartiteBarrier.lean): Section 3 & 4 real-analytic and extremal-graph
  lemmas (`singletonWeight`, bipartite degree-potential barrier, separator component-order bound,
  singleton-pruning inequality, two-point dyadic moment bound, and threshold estimates).
- [AdmissiblePartition.lean](Papers/arxiv_2609_23262/AdmissiblePartition.lean): Section 3 minimum admissible partitions,
  part replacement, boundary matchings (Lemma 3.1), initial attachment edge sets $S_i$, and
  compatibility bounds $p_{ij}, q_{ij} \le k - 1$ (Lemma 3.2).
- [PotentialExtraction.lean](Papers/arxiv_2609_23262/PotentialExtraction.lean): Section 3 induced vertex colourings,
  bichromatic attachment sets $F_i$, merger graphs $J(W)$, potential function $\Phi(W)$,
  minimum-degree pruning invariant (Claim 3.7), and $k$-connected extraction (Lemma 3.6).
- [MainTheorem.lean](Papers/arxiv_2609_23262/MainTheorem.lean): Section 4 uniform colouring probability space, conditional
  independence and moment bound (eq. (9)), Claim 4.2, Theorem 4.1, Theorem 1.1,
  $O(k \log(n / k))$ corollary, and concrete non-vacuity checks
  (`nonvacuity_quantitative_witness`, `nonvacuity_graph_witness`).
