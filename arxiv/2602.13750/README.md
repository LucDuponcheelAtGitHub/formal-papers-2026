# The bipartite analogue of a classical spanning tree enumeration formula, Boolean functions, and their applications to counting odd spanning trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Jun Ge and Yamin Yu, *The bipartite analogue of a classical spanning tree enumeration formula,
> Boolean functions, and their applications to counting odd spanning trees*,
> `arXiv:2602.13750` (`odd_spanning_tree.tex`).

## Formalization Notes

Source: `odd_spanning_tree.tex`.

None.

## Source & Attribution

- **Title**: The bipartite analogue of a classical spanning tree enumeration formula, Boolean
  functions, and their applications to counting odd spanning trees
- **Authors**: Jun Ge and Yamin Yu
- **Copyright**: Copyright © 2026 Jun Ge and Yamin Yu (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2602.13750v1> (`arXiv:2602.13750v1`, math.CO, 2026-02-14;
  staged TeX source in `odd_spanning_tree.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of
  CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules together with `README.md` and
  `## Formalization Notes` are an AI-generated formalization adapted from the source preprint by translating its
  mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, theorems, and remarks in Sections 1–4 of
`odd_spanning_tree.tex` are formalized unconditionally in
`namespace Papers.arxiv_2602_13750` with zero `sorry`s.

The formalization models graphs directly on Mathlib's `SimpleGraph`, complete graphs
`completeGraph V`, and complete bipartite graphs `completeBipartiteGraph A B`, building on Moon's
degree-sequence formula and Cayley's labeled tree theorem from
`PaperLib.Combinatorics.LabeledTree.Cayley`. In Theorem 1.1, the exponent
$n - 2$ is formalized as an integer power `(n : ℤ) - 2` over `ℝ` so that the identity holds
verbatim for every positive integer $n \ge 1$ (including $n = 1$, where $\tau_o(K_1) = 0$ and
$\frac{1}{2}((-1)^{-1} + 1^{-1}) = 0$), while the natural-exponent form is also provided for
$n \ge 2$.

## Module Overview

Entry point: `Papers.arxiv_2602_13750` (`Papers/arxiv-2602.13750.lean`).

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`BooleanMoments.lean`](Papers/arxiv_2602_13750/BooleanMoments.lean) | Section 2 (and Section 1 note) | Sign hypercube `Papers.arxiv_2602_13750.signCube`, uniform expectation `Papers.arxiv_2602_13750.signExpectation`, even-moment multinomial expansion (Lemma 1), and the binomial sign-sum bridge with odd-parity vanishing. |
| [`SpanningTreeDegrees.lean`](Papers/arxiv_2602_13750/SpanningTreeDegrees.lean) | Sections 1 & 3 | Spanning tree count `Papers.arxiv_2602_13750.spanningTreeCount`, Cayley's formula for $K_n$, Moon's degree-sequence formula for $K_n$ (Theorem 3.1), and bipartite tree degree-sum identities. |
| [`BipartiteSpanningTrees.lean`](Papers/arxiv_2602_13750/BipartiteSpanningTrees.lean) | Section 3 | Bipartite degree-sequence formula for $K_{m,n}$ (Theorem 3.2), the Fiedler–Sedláček formula $\tau(K_{m,n}) = m^{n-1} n^{m-1}$, and concrete small-graph witnesses. |
| [`OddSpanningTrees.lean`](Papers/arxiv_2602_13750/OddSpanningTrees.lean) | Sections 1 & 4 | Odd spanning tree predicate `Papers.arxiv_2602_13750.IsOddSpanningTree`, count `Papers.arxiv_2602_13750.oddSpanningTreeCount`, handshaking vanishing, binomial formulas for $\tau_o(K_n)$ (Theorem 1.1) and $\tau_o(K_{m,n})$ (Theorem 4.1), even-part vanishing, and concrete witnesses. |

## Source Correspondence

| Source Item (`odd_spanning_tree.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1 (`lines 88–89`) | `Papers.arxiv_2602_13750.spanningTreeCount`, `Papers.arxiv_2602_13750.spanningTreeCount_eq_ncard` | Number of spanning trees $\tau(G)$. |
| Section 1 (`lines 100–101`, `104`) | `Papers.arxiv_2602_13750.IsOddSpanningTree`, `Papers.arxiv_2602_13750.oddSpanningTreeCount`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_eq_ncard` | Odd spanning trees and $\tau_o(G)$. |
| Section 1, Cayley's formula (`line 103`) | `Papers.arxiv_2602_13750.spanningTreeCount_completeGraph` | $\tau(K_n) = n^{n-2}$ via `SimpleGraph.natCard_isTree`. |
| Section 1, Theorem 1.1 (`lines 107–110`) & Section 4 proof (`lines 234–251`) | `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph_eq_sum_multinomial`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph_fin`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph_fin_of_two_le` | Both integer-exponent (`n ≥ 1`) and natural-exponent (`n ≥ 2`) forms. |
| Section 1, Note (`lines 112–120`) | `Papers.arxiv_2602_13750.oddSpanningTreeCount_eq_zero_of_odd_card`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph_of_odd`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeGraph_fin_piecewise`, `Papers.arxiv_2602_13750.sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd` | Equivalence with the piecewise odd/even formulation of Feng–Chen–Wu. |
| Section 2 (`lines 130–137`) | `Papers.arxiv_2602_13750.signCube`, `Papers.arxiv_2602_13750.card_signCube`, `Papers.arxiv_2602_13750.signExpectation`, `Papers.arxiv_2602_13750.signExpectation_sum`, `Papers.arxiv_2602_13750.signExpectation_prod`, `Papers.arxiv_2602_13750.signExpectation_coord_pow_even`, `Papers.arxiv_2602_13750.signExpectation_coord_pow_odd` | Uniform expectation on $\{\pm 1\}^n$ and moment vanishing. |
| Section 2, Lemma 1 (`lines 138–158`) | `Papers.arxiv_2602_13750.signExpectation_sum_mul_pow`, `Papers.arxiv_2602_13750.sum_signCube_sum_mul_pow`, `Papers.arxiv_2602_13750.sum_signCube_sum_mul_pow_div_factorial`, `Papers.arxiv_2602_13750.sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial` | Generalized to arbitrary `m : ℕ` and arbitrary finite index types. |
| Section 3, Theorem 3.1 (`lines 177–180`) | `Papers.arxiv_2602_13750.natCard_spanningTree_completeGraph_degree_eq`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeGraph_degree_eq_div`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeGraph_fin_degree_eq`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeGraph_fin_degree_eq_div` | Derived from Moon's formula (`SimpleGraph.natCard_isTree_ncard_neighborSet_eq`). |
| Section 3, Theorem 3.2 (`lines 184–206`) | `Papers.arxiv_2602_13750.natCard_spanningTree_completeBipartiteGraph_degree_eq_succ`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeBipartiteGraph_degree_eq`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeBipartiteGraph_degree_eq_div`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeBipartiteGraph_fin_degree_eq`, `Papers.arxiv_2602_13750.natCard_spanningTree_completeBipartiteGraph_fin_degree_eq_div` | Bipartite degree-sequence enumeration by induction on `|A| + |B|`. |
| Section 3, Theorem 3.3 (`lines 210–228`) | `Papers.arxiv_2602_13750.spanningTreeCount_completeBipartiteGraph`, `Papers.arxiv_2602_13750.spanningTreeCount_completeBipartiteGraph_fin` | Fiedler–Sedláček formula $\tau(K_{m,n}) = m^{n-1} n^{m-1}$. |
| Section 4, Theorem 4.1 (`lines 255–289`) | `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeBipartiteGraph_eq_sum_multinomial`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeBipartiteGraph`, `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeBipartiteGraph_fin` | Exact binomial formula for $\tau_o(K_{m,n})$ for all $m, n \ge 1$. |
| Section 4, Remark (`line 291`) | `Papers.arxiv_2602_13750.oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even` | Handshaking proof that $\tau_o(K_{m,n}) = 0$ whenever $m$ or $n$ is even. |
