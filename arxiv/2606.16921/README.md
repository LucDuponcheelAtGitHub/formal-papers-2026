# A Sharp Bound on the Integrality Gap in the $3$-Set Cover Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eli Berger and Ron Holzman, *A sharp bound on the integrality gap in the $3$-set cover problem* (`arXiv:2606.16921`, v1).

## Formalization Notes

None. All 28 theorems, propositions, lemmas, corollaries, and claims—together with all 4 sharpness examples and the cited classical background theorems—are formalized faithfully without substantive divergences, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A sharp bound on the integrality gap in the $3$-set cover problem*
- **Author(s)**: Eli Berger, Ron Holzman
- **Copyright**: Copyright © 2026 Eli Berger, Ron Holzman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16921 (`arXiv:2606.16921v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every compiled theorem, proposition, lemma, corollary, claim, and sharpness example in `3_cover.tex` (`arXiv:2606.16921`, v1) inside `namespace Papers.arxiv_2606_16921`, including self-contained proofs of the cited classical theorems used in the paper (Lovász's harmonic bound, the Gallai–Edmonds decomposition and matching characterization, Ore's deficiency theorem, Mendelsohn–Dulmage, and the Aharoni–Fleiner stable fractional matching theorem via Scarf's lemma).

All declarations are stated on canonical shared carriers (`Hypergraph` from `PaperLib.Combinatorics.Hypergraph.Defs`, `SimpleGraph` and `SimpleGraph.Subgraph.IsMatching` / `IsPerfectMatching` from `Mathlib.Combinatorics.SimpleGraph`, and `SimpleGraph.IsFactorCritical` / `SimpleGraph.gallaiEdmondsD` / `gallaiEdmondsA` / `gallaiEdmondsComps` from `PaperLib.Combinatorics.SimpleGraph.{FactorCritical,GallaiEdmonds}`).

## Module Map

- [`Papers/arxiv_2606_16921.lean`](Papers/arxiv_2606_16921/) — Umbrella re-export of all paper modules.
- [`Papers/arxiv_2606_16921/Defs.lean`](Papers/arxiv_2606_16921/Defs.lean) — Hypergraph rank, regularity, edge covers, fractional edge covers, exact fractional covers, shadow graph $G_H$, $3$-shadow $\partial E_3$, low-rank weight $|f|_-$ and excess $|f|_+$, subtype restriction $H_{D_i}$ and $f_i$, $G!H$-coverability, fractional matchings, and vertex preference stability.
- [`Papers/arxiv_2606_16921/GraphPrelims.lean`](Papers/arxiv_2606_16921/GraphPrelims.lean) — Vertex-subset contraction $G/X$, factor-critical bridges, Gallai–Edmonds decomposition (Theorem 2.4, Corollaries 2.5–2.7), and contraction preservation of factor-criticality (Lemma 2.8).
- [`Papers/arxiv_2606_16921/BipartiteMatching.lean`](Papers/arxiv_2606_16921/BipartiteMatching.lean) — Bipartite matchability, Ore's deficiency theorem (Theorem 2.9), and the Mendelsohn–Dulmage theorem (Theorem 2.10).
- [`Papers/arxiv_2606_16921/FractionalStability.lean`](Papers/arxiv_2606_16921/FractionalStability.lean) — Lovász's harmonic bound (Theorem 1.1) and the Aharoni–Fleiner stable fractional matching theorem (Theorem 4.1) proved via Scarf's lemma.
- [`Papers/arxiv_2606_16921/Examples.lean`](Papers/arxiv_2606_16921/Examples.lean) — Sharpness examples: $K_4^{(3)}$ (Example 1.5), truncated projective plane $TPP(2)$ (Example 1.6), cyclic pair-triple family (Example 1.7), and $K_4^{(3)}$ with cyclic preferences and $k$ disjoint copies (Example 4.4).
- [`Papers/arxiv_2606_16921/OddCycleShortening.lean`](Papers/arxiv_2606_16921/OddCycleShortening.lean) — Odd cycles, induced odd cycles, and odd shortening (Lemma 2.1).
- [`Papers/arxiv_2606_16921/FactorCriticalPartition.lean`](Papers/arxiv_2606_16921/FactorCriticalPartition.lean) — Odd ear decompositions of factor-critical graphs, existence of contractible induced odd cycles (Lemma 2.2), and odd-cycle partitions of factor-critical graphs (Lemma 2.3).
- [`Papers/arxiv_2606_16921/MinimalCounterexample.lean`](Papers/arxiv_2606_16921/MinimalCounterexample.lean) — Structure of a vertex-minimal counterexample to Proposition 3.1: Lemma 3.2 and Claims 3.3–3.9.
- [`Papers/arxiv_2606_16921/CoverabilityOut.lean`](Papers/arxiv_2606_16921/CoverabilityOut.lean) — Edge-ordered preceding subgraphs $G^{(e)}$, two-edge hyperedge containment, $G!H$-cover assembly helpers, and Claim 3.11.
- [`Papers/arxiv_2606_16921/CoverabilityOrder.lean`](Papers/arxiv_2606_16921/CoverabilityOrder.lean) — Contracted hypergraph $H'$, induced edge order on $G/X$, commutativity $G'^{(e')} = G^{(e)}/X$, and lifting of $G'!H'$ covers to $G!H$ covers.
- [`Papers/arxiv_2606_16921/CoverabilityShortening.lean`](Papers/arxiv_2606_16921/CoverabilityShortening.lean) — Gallai–Edmonds component persistence under edge additions and subgraph-preserving odd-cycle shortening.
- [`Papers/arxiv_2606_16921/CoverabilityGallai.lean`](Papers/arxiv_2606_16921/CoverabilityGallai.lean) — Gallai–Edmonds decomposition invariance under contracting a subset of a factor-critical component whose complement admits a perfect matching.
- [`Papers/arxiv_2606_16921/Coverability.lean`](Papers/arxiv_2606_16921/Coverability.lean) — Inductive proof of Lemma 3.10: $G!H$-coverability of factor-critical edge-ordered graphs.
- [`Papers/arxiv_2606_16921/RankThreeReduction.lean`](Papers/arxiv_2606_16921/RankThreeReduction.lean) — Reduction from Proposition 3.1 to its relaxed `(b')` form, Theorem 1.2 for $3$-uniform and general rank-$3$ hypergraphs, Corollary 1.3, and Corollary 1.4.
- [`Papers/arxiv_2606_16921/GaleShapleyTriples.lean`](Papers/arxiv_2606_16921/GaleShapleyTriples.lean) — Reduction from Proposition 3.1 and Theorem 4.1 to Proposition 4.2 and Theorem 4.3.
- [`Papers/arxiv_2606_16921/MainTheorem.lean`](Papers/arxiv_2606_16921/MainTheorem.lean) — Unconditional proof of Proposition 3.1 from Lemmas 3.2 and 3.10, discharging Theorem 1.2, Corollary 1.3, Corollary 1.4, Proposition 4.2, and Theorem 4.3.
