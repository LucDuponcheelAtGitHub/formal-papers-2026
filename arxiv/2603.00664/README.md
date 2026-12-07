# On the Transversal Coalition in $r$-Uniform Hypergraphs (`arXiv:2603.00664v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vrushali Shinde and Lata Kadam, *On the Transversal Coalition in
$r$-Uniform Hypergraphs* (`arXiv:2603.00664`, `arXiv:2603.00664v2`).

All definitions, intermediate lemmas, theorems, corollaries, and counterexample witnesses are
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorems and zero open-conjecture assumptions.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Vrushali Shinde and Lata Kadam, *On the Transversal Coalition in $r$-Uniform Hypergraphs*
(`arXiv:2603.00664`, `arXiv:2603.00664v2`). Note that in the compiled paper, Henning's existence
characterization is **Theorem 1** (followed by **Corollary 1**), and the authors' six main
theorems are numbered **Theorem 2** through **Theorem 7**; the Lean declaration prefixes
`theorem1_*` through `theorem6_*` correspond respectively to compiled **Theorem 2** through
**Theorem 7**.

### 1. Introductory Prose on Complete Graphs $K_n$ (Section 1)

- **Source statement** (`arXiv:2603.00664v2`, Section 1): *"In graph theory, the complete graph
  $K_n$ admits the singleton vertex partition as its transversal coalition partition. Therefore,
  each part of the partition consists of exactly one vertex. Hence, $C_\tau(K_n) = n$."*
- **Mathematical observation**: While Haynes et al. obtain the singleton domination coalition
  partition of size $n$ for $K_n$ under graph domination (where every singleton is a dominating
  set), in hypergraph transversal coalitions a vertex cover of the $2$-uniform complete graph
  $K_n = K_n^2$ requires at least $n - 1$ vertices. For $n \ge 4$, the union of any two singletons
  has cardinality $2 < n - 1$ and misses every edge among the remaining $n - 2 \ge 2$ vertices; in
  fact $C_\tau(K_n^2) = 3$ for all $n \ge 4$ (matching the formula $r + 1$ of Theorem 2(ii) at
  $r = 2$).
- **Formalized declarations** (`Papers/arxiv_2603_00664/CompleteAndStar.lean`):
  - Counterexample at $n = 4$: `transversalCoalitionNumber_K4_ne_four` proves
    $C_\tau(K_4^2) = 3 \ne 4$ on `(TauCeti.UniformHypergraph.complete 2 (Fin 4)).toHypergraph`.
  - General formula: `theorem1_part2` proves $C_\tau(K_n^r) = r + 1$ for all $r \ge 2$ and
    $n > r + 1$.

### 2. Theorem 6 (Section 2): Linear Paths for $r \ge 4$

- **Source statement** (`arXiv:2603.00664v2`, Theorem 6): *"For a linear path $P_n$ of length $n$
  in an $r$-uniform hypergraph, $C_\tau(P_n) = 2r$, $n > 2$."*
- **Mathematical observation**: The explicit partition constructed in the proof of Theorem 6 is a
  valid transversal coalition partition of $P_n$ of cardinality $2r$ for every $r \ge 2$ and
  $n > 2$, establishing the general lower bound $C_\tau(P_n) \ge 2r$. Combined with the Henning–Yeo
  upper bounds $C_\tau(H) \le 4$ ($r = 2$) and $C_\tau(H) \le 6$ ($r = 3$), this yields the exact
  equality $C_\tau(P_n) = 2r$ for $r \in \{2, 3\}$. However, for $r \ge 4$ and $n \ge 3$, grouping
  both the spine vertices $u_k$ and the degree-$1$ edge vertices $x_{i, j}$ ($1 \le j \le r - 2$)
  by residue modulo $3$ produces a valid transversal coalition partition with
  $3 + 3(r - 2) = 3r - 3 > 2r$ parts (in particular, $C_\tau(P_3) \ge 9 > 8$ at $r = 4$). The
  maximality step at the end of the proof considers only refinements of the specific $2r$-part
  partition rather than arbitrary partitions of $V(P_n)$.
- **Formalized declarations** (`Papers/arxiv_2603_00664/PathsAndCycles.lean`):
  - General lower bound from the source construction: `theorem5_lower_bound` proves
    $2r \le C_\tau(H)$ for all $r \ge 2$, $n \ge 3$, and `IsLinearPathHypergraph H r n`.
  - Repaired exact formulas for $r \in \{2, 3\}$: `theorem5_eq_of_r_eq_two` ($C_\tau(H) = 4$) and
    `theorem5_eq_of_r_eq_three` ($C_\tau(H) = 6$).
  - Counterexamples for $r \ge 4$: `theorem5_lower_bound_of_four_le` proves
    $3r - 3 \le C_\tau(H)$ for all $r \ge 4$ and $n \ge 3$, and `theorem5_counterexample_P3_r4`
    exhibits $9 \le C_\tau(P_3)$ and $C_\tau(P_3) \ne 8$ on `linearPathHypergraph 4 3`.

### 3. Theorem 7 (Section 2): Linear Cycles for $r \ge 4$

- **Source statement** (`arXiv:2603.00664v2`, Theorem 7): *"For a linear cycle $C_n$ in an
  $r$-uniform hypergraph of length $n$ where $n > 2$, $C_\tau(C_n) = 3(r - 1)$, if $n$-odd and
  $C_\tau(C_n) = 2r$, if $n$-even."*
- **Mathematical observation**:
  1. The explicit partitions constructed in Case 1 (written for even $n \ge 6$ where
     $P_4 = \{u_6, u_8, \ldots, u_n\}$ is nonempty, and extending to $n = 4$ by taking the four
     spine singletons $\{u_1\}, \{u_2\}, \{u_3\}, \{u_4\}$ modulo $4$) and Case 2 (odd $n \ge 3$)
     of the proof of Theorem 7 are valid transversal coalition partitions of orders $2r$ and
     $3(r - 1)$, respectively, establishing $C_\tau(C_n) \ge 2r$ (even $n \ge 4$) and
     $C_\tau(C_n) \ge 3(r - 1)$ (odd $n \ge 3$) for all $r \ge 2$.
  2. Equality holds in three natural regimes:
     - For $r = 2$: $C_\tau(C_n) = 4 = 2r$ when $n \ge 4$ is even, and $C_\tau(C_n) = 3 = 3(r - 1)$
       when $n \ge 3$ is odd (any $4$-part transversal coalition partition of a $2$-uniform cycle
       induces a bipartition into two disjoint vertex covers, which is impossible on an odd cycle).
     - For $r = 3$: both formulas evaluate to $6$, and the Henning–Yeo $3$-uniform upper bound
       $C_\tau(H) \le 6$ together with the $n \equiv 0, 1, 2 \pmod 3$ / parity constructions gives
       $C_\tau(C_n) = 6$ for all $n \ge 3$ (both odd and even).
     - For $n = 3$ and all $r \ge 2$: $|V(C_3)| = 3 + 3(r - 2) = 3(r - 1)$, so the order upper
       bound $C_\tau(C_3) \le |V(C_3)|$ gives $C_\tau(C_3) = 3(r - 1)$.
  3. However, equality fails in general once $r \ge 4$:
     - Even length ($n = 4$, $r \ge 4$): partitioning `linearCycleHypergraph r 4` into
       $P_0 = \{u_0, u_1\} \cup \{x_{0, j} \mid j \ge 2\}$, $P_1 = \{u_2, x_{0, 0}\}$,
       $P_2 = \{u_3, x_{0, 1}\}$, and the $3(r - 2)$ singletons $\{x_{i, j}\}$ for $i \in \{1, 2,
       3\}$ yields a transversal coalition partition of size $3r - 3 > 2r$ (for $r = 4$,
       $C_\tau(C_4) \ge 9 \ne 8$).
     - Odd length ($n = 5$, $r = 6$): partitioning `linearCycleHypergraph 6 5` into $4$ composite
       non-transversal sets (missing edges $e_0, e_1, e_2, e_3$ respectively) and $12$ singletons
       ($3$ degree-$1$ vertices on each of $e_0, e_1, e_2, e_3$) yields a transversal coalition
       partition of size $16 > 15 = 3(6 - 1)$.
- **Formalized declarations** (`Papers/arxiv_2603_00664/PathsAndCycles.lean`):
  - General lower bounds: `theorem6_lower_bound_odd` ($3(r - 1) \le C_\tau(H)$ for odd $n \ge 3$)
    and `theorem6_lower_bound_even` ($2r \le C_\tau(H)$ for even $n \ge 4$).
  - Repaired exact formulas: `theorem6_eq_of_r_eq_two_even` ($C_\tau(H) = 4$),
    `theorem6_eq_of_r_eq_two_odd` ($C_\tau(H) = 3$), `theorem6_eq_of_r_eq_three` ($C_\tau(H) = 6$
    for all $n \ge 3$), and `theorem6_eq_of_n_eq_three` ($C_\tau(H) = 3(r - 1)$ for $n = 3$ and all
    $r \ge 2$).
  - Counterexamples: `theorem6_counterexample_C4` ($3r - 3 \le C_\tau(C_4)$ for all $r \ge 4$),
    `theorem6_counterexample_C4_r4` ($9 \le C_\tau(C_4)$ and $C_\tau(C_4) \ne 8$ at $r = 4$), and
    `theorem6_counterexample_C5_r6` ($16 \le C_\tau(C_5)$ and $C_\tau(C_5) \ne 15$ at $r = 6$).

## Source & Attribution

- **Title**: *On the Transversal Coalition in $r$-Uniform Hypergraphs*
- **Author(s)**: Vrushali Shinde, Lata Kadam
- **Copyright**: Copyright © 2026 Vrushali Shinde, Lata Kadam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00664 (`arXiv:2603.00664`, `arXiv:2603.00664v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

### Shared Hypergraph Transversal Coalition Prerequisites (`PaperLib/`)

- `PaperLib.Combinatorics.Hypergraph.TransversalCoalition`: defines transversal coalitions
  (`Hypergraph.IsTransversalCoalition`), transversal coalition partitions
  (`Hypergraph.IsTransversalCoalitionPartition`), the transversal coalition number
  (`Hypergraph.transversalCoalitionNumber`), and the transversal coalition graph
  (`Hypergraph.transversalCoalitionGraph`), and proves **Theorem 1** (Henning's existence
  characterization, `Hypergraph.exists_isTransversalCoalitionPartition_iff`) and **Corollary 1**
  (Henning's $\tau(H) \ge 2$ corollary,
  `Hypergraph.exists_isTransversalCoalitionPartition_of_two_le_vertexCoverNum`), order bounds, and
  hypergraph isomorphism invariance.
- `PaperLib.Combinatorics.Hypergraph.TransversalCoalitionBound`: proves the Henning–Yeo sharp
  upper bounds $C_\tau(H) \le 4$ for $2$-uniform hypergraphs
  (`Hypergraph.transversalCoalitionNumber_le_four_of_two_uniform`) and $C_\tau(H) \le 6$ for
  $3$-uniform hypergraphs (`Hypergraph.transversalCoalitionNumber_le_six_of_three_uniform`), used to
  establish exactness for $2$- and $3$-uniform linear paths and cycles.

### Paper Modules (`Papers/arxiv_2603_00664/`, `namespace Papers.arxiv_2603_00664`)

- `Papers/arxiv_2603_00664/Defs.lean`:
  - Vertex-cover and edge characterizations for `TauCeti.UniformHypergraph.complete r V` ($K_n^r$)
    and `TauCeti.UniformHypergraph.completeMultipartite s` ($K_{n_1,\dots,n_r}^r$).
  - Complete bipartite `r`-uniform hypergraphs `completeBipartiteUniform r U W` ($K_{m,n}^r$), its
    part-swap isomorphism, and `r`-uniform stars `completeBipartiteUniform r Unit W` ($K_{1,n}^r$).
  - General abstract predicates `IsLinearPathHypergraph` and `IsLinearCycleHypergraph` on
    `Hypergraph V`, together with canonical models `linearPathHypergraph r n` and
    `linearCycleHypergraph r n`.
- `Papers/arxiv_2603_00664/CompleteAndStar.lean`:
  - Concrete Section 1 `3`-uniform examples: `exampleP3Hypergraph` ($C_\tau = 5$),
    `exampleC3Hypergraph` ($C_\tau = 4$), `exampleSelfCompHypergraph` ($C_\tau = 5$), and $K_4^4$
    ($C_\tau = 4$).
  - **Remark 1** bounds (`remark1_bounds`, `transversalCoalitionNumber_eq_one_iff_card_eq_one`),
    $C_\tau(K_2^2) = 2$, and the counterexample $C_\tau(K_4^2) = 3 \ne 4$
    (`transversalCoalitionNumber_K4_ne_four`) to the introductory remark on $K_n$.
  - **Theorem 2** ($K_n^r$): `theorem1_part1_eq` ($n = r \implies C_\tau = r$),
    `theorem1_part1_succ` ($n = r + 1 \implies C_\tau = r + 1$), and `theorem1_part2`
    ($r \ge 2, n > r + 1 \implies C_\tau = r + 1$, generalizing $r \ge 3$ to $r \ge 2$).
  - **Theorem 3** ($K_{1,n}^r$): `theorem2_part1` ($n = r - 1 \implies C_\tau = r$) and
    `theorem2_part2` ($n \ge r \implies C_\tau = r + 1$), plus symmetric $K_{n,1}^r$ corollaries.
- `Papers/arxiv_2603_00664/BipartiteAndPartite.lean`:
  - **Theorem 4** ($K_{m,n}^r$ for $r \ge 3$ and $m, n > 1$): `theorem3_part1`
    ($m + n = r \implies C_\tau = r$), `theorem3_part2` ($m + n = r + 1 \implies C_\tau = r + 1$),
    and `theorem3_part3` ($m + n > r + 1$ with $m = r - 1$ or $n = r - 1 \implies C_\tau = r + 1$).
  - **Theorem 5** ($K_{n_1,\dots,n_r}^r$ for $n_i \ge 1$): `theorem4_exact`
    ($C_\tau = |\{i \mid n_i = 1\}| + 2 |\{i \mid n_i \ge 2\}|$) and `theorem4_bounds`
    ($r \le C_\tau \le 2r$).
- `Papers/arxiv_2603_00664/PathsAndCycles.lean`:
  - Isomorphism universality (`iso_linearPathHypergraph`, `iso_linearCycleHypergraph`), transferring
    coalition numbers between arbitrary `IsLinearPathHypergraph` / `IsLinearCycleHypergraph`
    instances and the canonical models.
  - **Theorem 6** (linear paths $P_n$, $n > 2$): general lower bound $C_\tau(P_n) \ge 2r$ for all
    $r \ge 2$ (`theorem5_lower_bound`), exact equalities $C_\tau(P_n) = 4$ for $r = 2$
    (`theorem5_eq_of_r_eq_two`) and $C_\tau(P_n) = 6$ for $r = 3$ (`theorem5_eq_of_r_eq_three`), and
    for $r \ge 4$ the sharper lower bound $C_\tau(P_n) \ge 3r - 3 > 2r$
    (`theorem5_lower_bound_of_four_le`, with $C_\tau(P_3) \ge 9 \ne 8$ at $r = 4$ in
    `theorem5_counterexample_P3_r4`).
  - **Theorem 7** (linear cycles $C_n$, $n > 2$): general lower bounds $C_\tau(C_n) \ge 3(r - 1)$
    for odd $n$ (`theorem6_lower_bound_odd`) and $C_\tau(C_n) \ge 2r$ for even $n$
    (`theorem6_lower_bound_even`), exact equalities $C_\tau(C_n) = 4$ for $r = 2$ even $n$
    (`theorem6_eq_of_r_eq_two_even`), $C_\tau(C_n) = 3$ for $r = 2$ odd $n$
    (`theorem6_eq_of_r_eq_two_odd`), $C_\tau(C_n) = 6$ for $r = 3$ and all $n > 2$
    (`theorem6_eq_of_r_eq_three`), and $C_\tau(C_3) = 3(r - 1)$ for all $r \ge 2$
    (`theorem6_eq_of_n_eq_three`), alongside explicit $r \ge 4$ counterexamples
    (`theorem6_counterexample_C4`, `theorem6_counterexample_C4_r4`,
    `theorem6_counterexample_C5_r6`; see `## Formalization Notes`).
