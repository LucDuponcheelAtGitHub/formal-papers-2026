# Embedding Equitable `(s, p)`-Edge-Colorings of `K_n`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Stacie Baumann, Mika Olufemi, and Stafford Yerger,
*"Embedding equitable $(s,p)$-edge-colorings of $K_n$"* (`arXiv:2610.07546v1`, 2026-10-06; `Paper-Arxiv.tex`).

## Scope & Main Results

All definitions, constructions, decompositions ($2K_n$ cycle double cover, $1$-factorization of $K_{2k}$, Petersen's $2$-factorization theorem), balanced multigraph detachments (`Graph.bahmanianRodger_detachment`), general sufficiency embeddings, equitable chromatic index characterizations, diagrammed coloring witnesses (`H₁`/`H₂` on `K₄ → K₅`, `K₁₃ → K₁₅` color-vector examples, `K₇ → K₁₃`), necessity bounds, parity obstructions, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_07546`.

Open research problems stated in Sections 1 and 5 (Questions 1, 3, and 4) are unproved future directions in the source preprint and are not claimed as theorems.

## Source & Attribution

- **Title**: *Embedding equitable $(s,p)$-edge-colorings of $K_n$*
- **Author(s)**: Stacie Baumann, Mika Olufemi, Stafford Yerger
- **Copyright**: Copyright © 2026 Stacie Baumann, Mika Olufemi, Stafford Yerger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07546 (`arXiv:2610.07546v1`, 2026-10-06); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2610_07546.Defs` | Core definitions (`colorIncidence`, `IsSPEdgeColoring`, `IsEquitableSPEdgeColoring`, `equitableChromaticIndex`, `IsMissingColor`, `missingColorOf`, `colorVertexCount`, `colorVector`, `IsColoringEmbedding`, `EmbedsInto`, `CanEmbedTopEquitable`), Observation 2, Observation 1 + `K_7` counterexamples, Lemma 1, Observation 5. |
| `Papers.arxiv_2610_07546.Necessity` | Cross-cut new-color edge counts (Equations (1)–(2)), Lemma 2, Corollary 1, Corollary 2, and Subsection 3.4 single-method obstructions (Observation 3). |
| `Papers.arxiv_2610_07546.SingleAmalgamation` | Single-vertex amalgamation multigraph `amalgGraph`, color-degree formulas, `exists_extending_of_amalg`, and pure-bouquet detachment `exists_topEdgeLabeling_of_bouquet`. |
| `Papers.arxiv_2610_07546.UnitIncidence` | `b = 1` necessity/sufficiency (Lemma 3) and explicit `K₅ → K₇` modular counterexample `counterexample_b_eq_one_literal_bound`. |
| `Papers.arxiv_2610_07546.OldColorMethod` | Sufficiency when `t₂ = 2t₁` (Lemma 4), `canEmbed_example_K7_K13` (Example 1), and explicit diagrammed witnesses (`figExpicK7`, `figExpicK13`, Figure 1). |
| `Papers.arxiv_2610_07546.NewColorBipartite` | Background decomposition theorems (Lemma 5, Lemma 6, Theorem 3), Euclidean division bounds (Equations (3)–(4)), and bipartite block `G₂`. |
| `Papers.arxiv_2610_07546.NewColorParity` | Parity-dependent degree-equalizing block `G₃` (`B_p` and `B_p ∪ D_p`) and combined `G₂ + G₃` degree identity. |
| `Papers.arxiv_2610_07546.NewColorBlocks` | Cycle-cover block `G₄`, `1`-factor block `G₅`, and combined `G₂ + G₃ + G₄` new-color degree identity. |
| `Papers.arxiv_2610_07546.NewColorMethod` | Complementary `2`-factor block `G₆` and full new-color amalgamation sufficiency for `2t₁ < t₂ < 4t₁`, odd `b ≥ 3` (Lemma 7). |
| `Papers.arxiv_2610_07546.ChromaticIndex` | Base `(3, 2)` coloring `baseThreeTwoColoring` on `K_{2b+1}`, lower bounds, `(p, p)` impossibility in the parity regime, and bouquet construction for `equitableChromaticIndex`. |
| `Papers.arxiv_2610_07546.MainTheorem` | Main theorem `canEmbed_iff` (Theorem 4) and arbitrary-carrier `exists_embedsInto_iff`, `exists_isEquitableSPEdgeColoring_two_mul_add_one`, `equitableChromaticIndex_eq` (Theorem 1), and Section 1 conference-schedule results. |
| `Papers.arxiv_2610_07546.BoundaryExamples` | Coloring-dependent examples from Section 5: `H₁`/`H₂` on `K₄ → K₅` (Figure 4) and `K₁₃ → K₁₅` color vectors `(10, 10, 10, 10, 12)` vs `(4, 12, 12, 12, 12)`. |

## Reusable `PaperLib` Modules Added

- `PaperLib.Combinatorics.SimpleGraph.WaleckiCycleDecomp`: Walecki cycle decomposition of `2K_n` into `n` cycles of length `n - 1` (`n ≥ 3` multigraph, `n ≥ 4` simple cycles) and `n = 2` counterexample, proved under standard Lean axioms.
- `PaperLib.Combinatorics.SimpleGraph.AmalgamationDetachment`: near-integer division `Graph.ApproxDiv`, color-subgraph union additivity, `Graph.IsBalancedDetachment`, `Graph.bahmanianRodger_detachment` (proved via iterated single-vertex detachments), `Graph.exists_topEdgeLabeling_of_amalgamation`, and three base/sharpness witnesses, all proved under standard Lean axioms.

Also reuses `PaperLib.Combinatorics.GraphFactor.Multigraph` (`Graph.IsKFactorable`, `Graph.isKFactorable_two_of_degree_eq_two_mul`) for Petersen's `2`-factorability theorem.

## Formalization Notes

Three minor statement discrepancies were observed in the compiled text of `Paper-Arxiv.tex` (`arXiv:2610.07546v1`). Each is repaired with exact hypotheses in Lean 4 while preserving all downstream proofs, and each literal statement is refuted by an explicit counterexample theorem under standard Lean axioms:

1. **Hypotheses in Observation 1 (`Paper-Arxiv.tex:199-203`, `arXiv:2610.07546v1`)**:
   - *Compiled statement*: Let `W` be a `(2t + 1, 2t)`-edge-coloring of `K_n` with colors in `C` for `n = 4tx + 2t + 1`. Then `b(n, W, u, i) = (n - 1)/(2t) = 2x + 1` for all `u ∈ V(K_n)` and `i ∈ C`.
   - *Note*: Two tacit hypotheses from the surrounding exposition are required for the equality to hold literally: (i) `W` must be **equitable** (`IsEquitableSPEdgeColoring`), as non-equitable `(3, 2)`-edge-colorings of `K_7` can have unequal incidences at a vertex; and (ii) `i` must belong to the vertex's incident color set `W.incidentColorSet u`, since in any `(2t + 1, 2t)`-edge-coloring each vertex misses a unique color `c₀` with incidence `0 ≠ 2x + 1`.
   - *Lean formalization*: `Papers.arxiv_2610_07546.colorIncidence_eq_of_isEquitableSPEdgeColoring` and `Papers.arxiv_2610_07546.colorIncidence_eq_b_of_isEquitableSPEdgeColoring` incorporate `IsEquitableSPEdgeColoring` and `i ∈ W.incidentColorSet u` (see also `Papers.arxiv_2610_07546.colorIncidence_eq_ite_isMissingColor`), and explicit `K_7` (`t = 1`, `x = 1`, `n = 7`) counterexamples are proved in `Papers.arxiv_2610_07546.counterexample_bobservation_not_equitable` and `Papers.arxiv_2610_07546.counterexample_bobservation_missing_color`.

2. **Transposed inequality in Lemma 3 (`Paper-Arxiv.tex:414-418`, `arXiv:2610.07546v1`)**:
   - *Compiled statement*: Lemma 3 writes `t₁ ≤ 2t₂` in place of `t₂ ≥ 2t₁`.
   - *Note*: Under the standing assumption `1 ≤ t₁ < t₂`, `t₁ ≤ 2t₂` holds automatically for every pair `(t₁, t₂)`, whereas embedding requires `2t₁ ≤ t₂` (matching Corollary 1 and Theorem 4). At `t₁ = 2`, `t₂ = 3`, `b = 1`, `t₁ = 2 ≤ 6 = 2t₂` holds, yet the modular `(5, 4)`-edge-coloring of `K_5` cannot embed into any equitable `(7, 6)`-edge-coloring of `K_7`.
   - *Lean formalization*: `Papers.arxiv_2610_07546.canEmbed_iff_of_b_eq_one` proves the intended equivalence `2 * t₁ ≤ t₂`, and `Papers.arxiv_2610_07546.counterexample_b_eq_one_literal_bound` refutes the literal `t₁ ≤ 2 * t₂` condition at `(t₁, t₂) = (2, 3)` via `Papers.arxiv_2610_07546.k5ModColoring`.

3. **Order bound `n ≥ 3` in Lemma 5 (`Paper-Arxiv.tex:1078-1080`, `arXiv:2610.07546v1`)**:
   - *Compiled statement*: "`2K_n` can be decomposed into `n` cycles of length `n - 1`."
   - *Note*: For `n = 2`, `n - 1 = 1` would require cycles of length `1` (self-loops), whereas `2K_2` is loopless (and for simple-graph decompositions one requires `n ≥ 4`, since simple cycles have length at least `3`). In all downstream applications in Subsection 3.3, the lemma is applied to `m = 2t₂ - 2t₁ ≥ 4`.
   - *Lean formalization*: `Papers.arxiv_2610_07546.twoCompleteGraph_cycleDecomposition` assumes `3 ≤ n` (`Papers.arxiv_2610_07546.doubleComplete_simpleCycleDecomposition` assumes `4 ≤ n`), and `Papers.arxiv_2610_07546.counterexample_kdecomp_fin_two` certifies that no such decomposition exists at `n = 2`.
