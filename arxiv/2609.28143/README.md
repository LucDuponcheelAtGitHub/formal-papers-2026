# Sharp Bounds for Kulli-Basava Indices of Graphs (`arXiv:2609.28143`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Sanju Vaidya and Jeff Chang**, *Sharp Bounds for Kulli-Basava
Indices of Graphs* (`arXiv:2609.28143`), verified solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Scope & Verification Summary

Every compiled definition, lemma, theorem, corollary, equality characterization, and extremal
figure example in `BoundsForKulliBasavaIndicesofgraphs.tex` is
formalized faithfully on canonical shared graph-theoretic carriers (`SimpleGraph`,
`SimpleGraph.Connected`, `SimpleGraph.firstZagrebIndex`, `SimpleGraph.genZerothOrderRandicIndex`,
`SimpleGraph.CliqueFree 3`, `(SimpleGraph.cycleGraph 4).Free`, `SimpleGraph.cliqueNum`,
`SimpleGraph.starGraph`, and the reusable Kulli-Basava index library in
`PaperLib.Combinatorics.TopologicalIndex.KulliBasava`).

All compiled claims are mathematically sound (see `## Formalization Notes`).

## Module Map

- **`PaperLib/Combinatorics/TopologicalIndex/KulliBasava.lean`** (reusable library leaf):
  canonical definitions of `SimpleGraph.edgeNeighborhoodDegree` ($S_e(v)$),
  `SimpleGraph.minEdgeNeighborhoodDegree` ($\delta$), `SimpleGraph.maxEdgeNeighborhoodDegree`
  ($\Delta$), `SimpleGraph.edgeNeighborhoodDegreeCount` ($n_i$),
  `SimpleGraph.modifiedFirstKulliBasavaIndex` ($KB_1^*(G)$),
  `SimpleGraph.generalKulliBasavaIndex` ($KB^a(G)$), and
  `SimpleGraph.generalMulKulliBasavaIndex` ($KB^a\Pi(G)$), together with the
  Basavanagoud--Jakkannavar (2019) sum identity $\sum_v S_e(v) = 2M_1(G) - 4m$, Zhou's (2006)
  upper bound for $\{C_3, C_4\}$-free graphs, and Filipovski's (2021) clique-number lower bound
  and equality characterization.
- **`Papers/arxiv_2609_28143/Preliminaries.lean`**:
  Section 2 theorems (Theorem 2.6 Jensen's inequality and equality characterization, Theorem 2.7
  Zhou's bound, Theorem 2.8 Filipovski's bound and equality iff), Section 3 analytic lemmas
  (Lemma 3.1 power secant/step inequalities, Lemma 3.2 logarithmic secant/step inequalities via
  strict anti-monotonicity of $(\ln x - \ln p)/(x - p)$), and the Vaidya--Chang (2024) secant
  upper bound on the general Zagreb index $M_1^a(G)$.
- **`Papers/arxiv_2609_28143/MainBounds.lean`**:
  Theorem 3.3 (`Theorem1`, parts (1)--(2) and coefficient signs), Corollary 3.4 (`Cor1`, parts
  (1)--(3) and bi-edge-neighborhood-degree equality), Corollary 3.6 ($\{C_3, C_4\}$-free upper
  bound and star graph equality), Theorem 3.7 (`Theorem2`, parts (1)--(2) and coefficient signs),
  Corollary 3.8 (parts (1)--(3) and regular graph equality), Corollary 3.9 (clique-number lower
  bound and regular equality), Theorem 3.10 (Jensen bounds and constant-$S_e$ equality), and
  Corollary 3.11 (triangle-free upper bound in terms of $d, D$ and star graph equality).
- **`Papers/arxiv_2609_28143/ModularBoundsAndExamples.lean`**:
  Theorem 3.12 (`Theorem3`, parts (1)--(5) and three-value equality characterization),
  Example 3.5 (explicit 12-vertex graph `fig1Graph` of Figure 1 verifying all invariants and
  equality in Corollary 3.4 parts (1)--(3)), and Example 3.13 (explicit 5-vertex house graph
  `fig2Graph` of Figure 2 verifying all invariants and equality in Theorem 3.12 parts (3)--(5)).
- **`Papers/arxiv_2609_28143.lean`**: umbrella module exporting all paper modules.

## Source & Attribution

- **Title**: *Sharp Bounds for Kulli-Basava Indices of Graphs*
- **Author(s)**: Sanju Vaidya, Jeff Chang
- **Copyright**: Copyright © 2026 Sanju Vaidya, Jeff Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28143 (`arXiv:2609.28143v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
