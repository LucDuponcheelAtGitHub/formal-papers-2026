# The Erdős–Faudree Problems and the Isolate-Free Core

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free Core*
(`arXiv:2604.16012v1`, dated `2026-04-20`; submitted `2026-04-17`).

## Formalization Notes

Notes recorded while formalizing Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free Core*
(`Erdos_faudree_minimal_problem.tex`, `arXiv:2604.16012v1`, dated `2026-04-20`; submitted
`2026-04-17`).

### 1. Isolate-Free Hypothesis in Lemma 3.1 (Vertex Deletion)

- **Source location**: Section 3, Lemma 3.1 (`Erdos_faudree_minimal_problem.tex`,
  lines 386–399, `arXiv:2604.16012v1`, 2026-04-20).
- **Note**: The lemma states that for every nonempty graph $G$, integer $s \ge 1$,
  host $F \to (s K_2, G)$, and vertex $v \in V(F)$, one has $F - v \to ((s - 1) K_2, G)$. The proof
  extends a red–blue coloring of $F - v$ avoiding a blue $G$ to $F$ by coloring all edges incident
  to $v$ red, asserting that no blue copy of $G$ is created because all newly colored edges are
  red. When $G$ contains isolated vertices, however, $v$ can be used as the image of an isolated
  vertex of $G$ even when no blue edge is incident to $v$.
- **Compiling counterexample (`ConnectedClassification.lean`)**:
  `Papers.arxiv_2604_16012.exists_not_isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton` takes
  the connected host $F = P_6$, the nonempty target $G = K_2 \cup 4 K_1$, $s = 2$, and $v = 0$.
  Every 2-coloring of $P_6$ contains either two disjoint red edges ($2 K_2$) or at least one blue
  edge whose endpoints together with the four remaining vertices form a blue $K_2 \cup 4 K_1$, so
  $P_6 \to (2 K_2, G)$. Yet $P_6 - 0 \cong P_5$ has only $5 < 6 = |V(G)|$ vertices and therefore
  satisfies $P_6 - 0 \not\to (K_2, G)$.
- **Formalized statement**: Adding the isolate-free hypothesis `G.support = Set.univ` makes the lemma
  hold unconditionally (`Papers.arxiv_2604_16012.isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`).
  Because Proposition 3.2 depends on $G$ only through $\hat{r}(t K_2, G)$ and
  $\Delta(G), |E(G)|$, which are preserved under passing to $\mathrm{core}(G)$ (Corollary 2.6),
  Proposition 3.2 remains unconditionally valid for all nonempty finite $G$.

### 2. Quantitative Exponent for Non-Integer $c > 1$ in Core Growth (Theorem 1.3(c), Theorem 4.3)

- **Source location**: Introduction, Theorem 1.3(c) (line 194), and Section 4,
  Theorem 4.3 (lines 708–712) of `Erdos_faudree_minimal_problem.tex`
  (`arXiv:2604.16012v1`, 2026-04-20).
- **Note**:
  1. In Theorem 4.3 (line 710), the displayed exponent `^{1/c-1}` omits grouping
     braces around `c - 1` (intended `1/(c - 1)` as written in Theorem 1.3(c), line 747
     of the proof, and Corollary 4.4).
  2. With the intended exponent $1/(c - 1)$ over arbitrary real $c > 1$, the quantitative bound in
     Theorem 1.3(c) and Theorem 4.3 does not hold for $1 < c < 2$.
     Specifically, taking $c = 3/2 > 1$ and $G_N = \lfloor N/2 \rfloor K_2 \cup (N \bmod 2) K_1$
     ($N \ge 2$) satisfies $|V(G_N)| = N$, $\Delta(G_N) = 1 < 3/2$, and
     $M_N = |V(\mathrm{core}(G_N))| = 2\lfloor N/2 \rfloor \to \infty$, while
     $\hat{r}_{\infty}(G_N) = 1 / \lfloor N/2 \rfloor = 2 / M_N$, which exceeds every constant
     multiple of $(\log M_N / M_N)^{1/(c - 1)} = (\log M_N / M_N)^2$ for large $N$. In the proof of
     Theorem 4.3, the deduction $\Delta(H_N) \le c - 1$ from $\Delta(G_N) < c$ relies
     on $c$ being an integer $\ge 2$ (and Proposition 4.2 applies directly for $\Delta \ge 2$).
- **Compiling counterexample (`CoreGrowth.lean`)**:
  `Papers.arxiv_2604_16012.errata_core_growth_counterexample_three_halves` constructs
  `Papers.arxiv_2604_16012.coreGrowthCounterexample N` ($N \ge 2$) on `Fin N`, verifies every
  standing and local hypothesis for $c = 3/2$, computes
  `matchingSizeRamseyRatio (coreGrowthCounterexample N) = 1 / (N / 2)`, and provides a
  counterexample to the literal bound for every constant $K > 0$.
- **Amended statements**:
  - For arbitrary real $c > 1$, $\Delta(G_N) < c$ yields $\Delta(H_N) \le \lceil c \rceil - 1$, giving
    the amended exponent $1 / (\lceil c \rceil - 1)$ (`Papers.arxiv_2604_16012.thm_core_growth`,
    with the $1 < c \le 2$ case proved directly under standard Lean axioms from the matching
    classification, and $\hat{r}_{\infty}(G_N) \to 0$ holding for all real $c > 1$).
  - When $c \ge 2$ is an integer, $\lceil c \rceil - 1 = c - 1$, recovering the exact $1 / (c - 1)$
    exponent (`Papers.arxiv_2604_16012.thm_core_growth_nat`,
    `Papers.arxiv_2604_16012.cor_connected_two_nat`).

### 3. Formalization Notes on Section 3 (Theorem 3.4)

- In Case 1 of the proof of Theorem 3.4 (lines 539–542), choosing $k \ge 2$
  with equality $k \alpha = 1$ (e.g., $\alpha = 1/2$, $k = 2$) gives $k \lfloor \alpha s_N \rfloor < s_N$
  whenever $k \nmid s_N$, so $\sum_{i=1}^k \ell_i = s_N$ cannot hold with $\ell_i \le \lfloor \alpha s_N \rfloor$.
  Choosing $k \ge 2$ with strict inequality $k \alpha > 1$ (for instance `k = Nat.ceil (1 / α) + 2`)
  resolves this boundary case; the theorem statement itself is unaffected.
- Part (ii) of Theorem 3.4 (line 521) contains the stray phrase
  "and $t$ is sufficiently large", which is unused in the construction and estimates.

## Source & Attribution

- **Title**: The Erdős–Faudree Problems and the Isolate-Free Core
- **Author**: Yaping Mao
- **Copyright**: Copyright © 2026 Yaping Mao (retained by the author under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2604.16012 (`arXiv:2604.16012v1`, `math.CO`, 2026-04-20; submitted 2026-04-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2604_16012/Umbrella.lean`,
  `Papers/arxiv_2604_16012/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint. Mathematical definitions, statements,
  and proofs have been translated into Lean 4 and adjusted only where required for rigorous validity
  as documented in `## Formalization Notes`. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, and corollaries in the compiled LaTeX
source `Erdos_faudree_minimal_problem.tex` are formalized strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 1–3 (`Defs.lean`, `ConnectedClassification.lean`) and the `1 < c ≤ 2` case of
  Section 4**: proved directly in this paper's modules under standard Lean axioms.
- **Section 4 (`CoreGrowth.lean`, for `2 < c`) and Summary/Final Corollaries (`thm_summary`,
  `cor_final`)**: use the Kohayakawa–Rödl–Schacht–Szemerédi (2011, Theorem 1) sparse
  partition-universal graph theorem (`SimpleGraph.exists_isPartitionUniversal_maxDegree_le`), which
  is proved in `PaperLib.Combinatorics.Ramsey.PartitionUniversal` under standard Lean axioms (not
  assumed as an external axiom).

Two statement discrepancies identified during formalization (the isolate-free requirement on the
target graph in Lemma 3.1, and the real-parameter exponent in Theorem 1.3(c) and Theorem 4.3) are
documented with compiling Lean counterexamples and sharp repairs in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| Sections 1–2 (Core reduction & literal answers) | [`Papers/arxiv_2604_16012/Defs.lean`](Papers/arxiv_2604_16012/Defs.lean) | `matchingSizeRamseyRatio`, `sizeRamseyNumber₂_cliqueUnion_two_one_left`, `sizeRamseyNumber₂_cliqueUnion_two_add_le`, `tendsto_div_eq_iInf_of_posSubadditive`, `matchingSizeRamseyRatio_eq_sInf`, `matchingSizeRamseyRatio_sum_bot`, `matchingSizeRamseyRatio_induce_support`, `cor_literal`, `erdosFaudreeProblem1`, `not_erdosFaudreeProblem2`, `finite_image_matchingSizeRamseyRatio_of_bddAbove_card_support` |
| Section 3 (Connected bipartite limit classification) | [`Papers/arxiv_2604_16012/ConnectedClassification.lean`](Papers/arxiv_2604_16012/ConnectedClassification.lean) | `isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`, `exists_not_isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`, `mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂`, `maxDegree_div_card_edgeFinset_le_matchingSizeRamseyRatio`, `bundledBipartiteGraph`, `bundledBipartiteGraph_sizeRamsey_bounds`, `thm_connected_classification`, `cor_connected_one` |
| Section 4 (Core-growth convergence & KRSS bound) | [`Papers/arxiv_2604_16012/CoreGrowth.lean`](Papers/arxiv_2604_16012/CoreGrowth.lean) | `sizeRamseyNumber₂_cliqueUnion_two_matchingNumber_le`, `matchingSizeRamseyRatio_le_div_matchingNumber`, `krss_sizeRamsey_bound`, `matchingSizeRamseyRatio_le_of_maxDegree_lt`, `thm_core_growth`, `thm_core_growth_nat`, `cor_connected_two`, `cor_connected_two_nat`, `errata_core_growth_counterexample_three_halves` |
| Summary & Final Resolution | [`Papers/arxiv_2604_16012/Umbrella.lean`](Papers/arxiv_2604_16012/Umbrella.lean) | `thm_summary`, `cor_final` |
