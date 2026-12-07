# A Linear Upper Bound on Zero-Sum Ramsey Numbers of $d$-Degenerate Graphs in $\mathbb{Z}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Shapiro's paper (`arXiv:2604.10864`, submitted 2026-04-13), verified
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
axioms or unproved hypotheses.

## Formalization Notes

Source version: Andrey Shapiro, *"A linear upper bound on zero-sum Ramsey numbers of
$d$-degenerate graphs in $\mathbb{Z}_p$"*, `arXiv:2604.10864` (2026-04-13),
`main.tex`.

### Section 3.1, Lemma 3.1 `\ref{lem:mono}` (`main.tex`, lines 352–355)

#### Source Statement

Lines 352–355 state:

> Let $G$ be a $d$-degenerate graph on $n$ vertices, and $H$ a graph such that for any collection
> of $d$ vertices $Y \subset V(H)$, their joint neighborhood $N(Y) \coloneqq \bigcap_{y \in Y} N(y)$
> satisfies $|N(Y)| \ge n - |Y|$. Then there exists a subgraph $H' \subset H$ that is isomorphic to
> $G$.

#### Boundary Case $d = n$

In the inductive step of the proof (`main.tex`, lines 361–363), the forward-neighbor image $Y_i$ has
cardinality $|Y_i| \le d$ (for instance $Y_n = \emptyset$ at the initial step $i = n$). When
$d = n$, quantifying the joint-neighborhood bound only over subsets $Y \subseteq V(H)$ of exact
cardinality $|Y| = d$ reduces $n - |Y| = n - d = 0$ to $0 \le |N_H(Y)|$, which imposes no adjacency
requirement on $H$:

- **Counterexample (`exists_counterexample_mono_lemma_literal` in
  `Papers/arxiv_2604_10864/Errata.lean`)**: Let $d = n = 2$, let
  $G = K_2 = \mathrm{completeGraph}(\mathrm{Fin}\,2)$ (which is $1$-degenerate and hence
  $2$-degenerate), and let $H = (\bot : \mathrm{SimpleGraph}(\mathrm{Fin}\,2))$ be the edgeless
  graph on $2$ vertices. Here $|V(H)| = 2 = d$, so $Y = V(H)$ is a $d$-element subset of $V(H)$ and
  every $2$-element subset $Y \subseteq V(H)$ satisfies $|N_H(Y)| = 0 \ge 2 - 2 = n - |Y|$ (without
  natural-number subtraction truncation), yet $G$ has an edge and does not embed into $H$.

#### Amended Formulations and Impact on Theorem 1.3 (`\ref{mainT}`)

`Papers/arxiv_2604_10864/Blueprint.lean` proves both sharp formulations:

- `exists_copy_of_isDegenerate_of_card_le_jointNeighbor`, assuming $|N_H(Y)| \ge n - |Y|$ for all
  $Y \subseteq V(H)$ with $|Y| \le d$ (which holds directly at the call site in Section 3.2, line
  479, where $|V(H)| \ge n + d k'$ and every $y \in V(H)$ has at least $|V(H)| - (k' + 1)$ neighbors
  in $H$).
- `exists_copy_of_isDegenerate_of_card_eq_jointNeighbor`, deducing the $|Y| \le d$ condition from
  the exact-$d$ hypothesis $|Y| = d \implies |N_H(Y)| \ge n - d$ under the boundary condition
  $d = 0 \lor (d = 1 \land V(H) \neq \emptyset) \lor (d < n \land d \le |V(H)|)$ (which also holds
  in the regime of Theorem 1.3, where $n \ge 2(d + 1)^2 p > d$ and $|V(H)| \ge n > d$).

Consequently, Lemma 2.3 (`\ref{lem:embedding}`) and Theorem 1.3 (`\ref{mainT}`) hold as stated
without any additional hypotheses.

## Source & Attribution

- **Title**: *A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$*
- **Author(s)**: Andrey Shapiro
- **Copyright**: Copyright © 2026 Andrey Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10864 (`arXiv:2604.10864v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $G$ be a finite $d$-degenerate simple graph on $n = |V(G)|$ vertices and $m = |E(G)|$ edges,
and let $p$ be a prime dividing $m$ with $2d < p$ and $2 p d (d + 1)^2 \le m$ (equivalently
$p \le m / (2 d (d + 1)^2)$ when $d \ge 1$). The paper proves the linear upper bound

$$R(G, \mathbb{Z}_p) \le n + (3 + 3d)p$$

on the zero-sum Ramsey number `SimpleGraph.zeroSumRamseyNumber G (ZMod p)`.

All definitions, intermediate claims, remarks, lemmas, and theorems in
`main.tex` are formalized inside `namespace Papers.arxiv_2604_10864`
under standard Lean axioms, building on shared canonical carriers in
`PaperLib.Combinatorics.SimpleGraph.Degeneracy` (`SimpleGraph.IsDegenerate`) and
`PaperLib.Combinatorics.Ramsey.ZeroSumRamsey` (`SimpleGraph.IsZeroSumEmbedding`,
`SimpleGraph.IsZeroSumRamsey`, `SimpleGraph.zeroSumRamseyNumber`, and the iterated $s$-fold
Cauchy–Davenport sumset bound `ZMod.cauchy_davenport_sum_finset`).

## Module Map

- `Papers/arxiv_2604_10864/Defs.lean` — Edge colors `edgeColor`, star color sums `starColorSum`,
  vertex color sums `vertexColorSum`, relative degrees `relDegree`, neighborhood images
  `neighborImage`, joint neighborhoods `jointNeighborFinset`, and forward $d$-degeneracy orderings
  `IsForwardDegeneracyOrdering` (Section 1 Definition 1.2 and Section 2.1 Terminology).
- `Papers/arxiv_2604_10864/Blueprint.lean` — Blueprint extraction of an independent set $J$ of
  non-isolated vertices of degree at most $2d$ (`exists_isIndepSet_degree_le_of_isDegenerate`,
  `exists_isIndepSet_rat_div_le_of_isDegenerate`, Lemma 2.2), repaired joint-neighborhood embedding
  of $d$-degenerate graphs (`exists_copy_of_isDegenerate_of_card_le_jointNeighbor`,
  `exists_copy_of_isDegenerate_of_card_eq_jointNeighbor`, Lemma 3.1), and the $d = 1$ forest
  specialization (`exists_copy_of_isAcyclic_of_minDegree`, Remark 3.2).
- `Papers/arxiv_2604_10864/Errata.lean` — Compiling counterexample on finite `SimpleGraph`
  carriers illustrating the $d = |V(G)|$ boundary case of Lemma 3.1 (documented in `## Formalization Notes`).
- `Papers/arxiv_2604_10864/ProcessOne.lean` — First embedding process (`processOne_dichotomy`),
  residual vertex bound $|R(\tau)| \ge n + p + (2 + 3d)k'$ (`processOne_remaining_card_ge`,
  Claim 3.3), color-difference invariance (`remark_color_diff_eq`, Remark 3.4), and greedy majority
  bound $|I_u| > k / 2$ (`exists_regular_index_set_of_blocked`, Claim 3.5).
- `Papers/arxiv_2604_10864/ProcessTwo.lean` — Second embedding process (`claim_R_star`, Claim 3.6),
  color-partition minority bound $|D'| \le 2k'$ (`card_minority_le_two_mul_of_color_partition`,
  `exists_majority_color_class`), and two-round monochromatic subgraph extraction
  (`processTwo_dichotomy`).
- `Papers/arxiv_2604_10864/Main.lean` — Main embedding lemma (`embedding_lemma`, Lemma 2.3), main
  theorem $R(G, \mathbb{Z}_p) \le n + (3 + 3d)p$ (`isZeroSumRamsey_of_isDegenerate`,
  `zeroSumRamseyNumber_le_of_isDegenerate`, `zeroSumRamseyNumber_le_of_isDegenerate_rat`,
  Theorem 1.3), and concrete non-vacuity check on `pathGraph 25` over `ZMod 3`
  (`main_theorem_witness_pathGraph_25`).
- `Papers/arxiv_2604_10864.lean` — Top-level umbrella module re-exporting all modules of the paper.
