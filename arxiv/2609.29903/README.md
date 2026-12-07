# On the Exact Turán Number of $F^-_{4,3}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunqiu Fang, *On the Exact Turán Number of $F^-_{4,3}$*
(`arXiv:2609.29903v1`).

## Source & Attribution

- **Title**: *On the Exact Turán Number of $F^-_{4,3}$*
- **Author / Creator**: Chunqiu Fang (Chun-Qiu Fang)
- **Source Preprint**: `arXiv:2609.29903v1` (2026-09-24), https://arxiv.org/abs/2609.29903
- **Copyright**: Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0
  International (CC BY 4.0).
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_29903.lean` and
  `Papers/arxiv_2609_29903/` together with `README.md` constitute an AI-generated
  formalization adapted from the `arXiv:2609.29903v1` LaTeX preprint.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original author.

## Mathematical Scope

Every definition, observation, lemma, theorem, corollary, remark, and resolved conjecture in
`arXiv:2609.29903v1` is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). No external pillar axioms, open-conjecture hypotheses, or scoped
omissions are used.

Let $F_{s,t}$ denote the core-outer $3$-uniform hypergraph on $s$ core vertices and $t$ outer
vertices whose hyperedges are all core triples together with all triples meeting the core in
exactly one vertex and the outer set in two vertices, and let $F^-_{4,3}$ be obtained from
$F_{4,3}$ by deleting one core-outer triple. Let $B_n$ be the balanced complete bipartite
$3$-uniform hypergraph on $n$ vertices with edge count
$$b(n) = \binom{n}{3} - \binom{\lfloor n/2 \rfloor}{3} - \binom{\lceil n/2 \rceil}{3}.$$

The formalization establishes:

1. **Exact Turán number and unique extremal configuration for $F^-_{4,3}$ ($n \ge 8$)**:
   Every $n$-vertex $F^-_{4,3}$-free $3$-uniform hypergraph $H$ with $n \ge 8$ satisfies
   $e(H) \le b(n)$, with equality if and only if $H \cong B_n$
   (`card_edges_le_balancedBipartiteCount`, `card_edges_eq_balancedBipartiteCount_iff`,
   `singleTuranNumber_f43Minus`).
2. **All-order Turán numbers and Turán density**:
   $\mathrm{ex}(n, F^-_{4,3}) = \binom{n}{3}$ for $n \le 6$, $\mathrm{ex}(7, F^-_{4,3}) = 31$ with
   unique extremal $3$-graph $K_7^{(3)} \setminus K_4^{(3)}$, $\mathrm{ex}(n, F^-_{4,3}) = b(n)$
   for $n \ge 8$ (`singleTuranNumber_f43Minus_eq`), and $\pi(F^-_{4,3}) = 3 / 4$
   (`singleTuranDensity_f43Minus`).
3. **Resolution of the Frankl–Huang–Rödl conjecture**:
   For the two $13$-edge subhypergraphs $R_1 = F_{4,3} \setminus \{156, 257, 367\}$ and
   $R_2 = F_{4,3} \setminus \{156, 157, 367\}$ of $F^-_{4,3}$, every $n \ge 8$ satisfies
   $\mathrm{ex}(n, \{R_1, R_2\}) = b(n)$ with unique extremal $3$-graph $B_n$
   (`turanNumber_fhrFamily`, `card_edges_eq_balancedBipartiteCount_iff_of_isFree_fhrFamily`), so
   $\mathrm{ex}(2m, \{R_1, R_2\}) = \binom{2m}{3} - 2\binom{m}{3}$ holds for all $m > m_0 = 3$
   (`turanNumber_fhrFamily_two_mul`, `exists_threshold_turanNumber_fhrFamily_two_mul`), and $m_0 =
   3$ is sharp since $\mathrm{ex}(6, \{R_1, R_2\}) = 20 \ne 18$ (`turanNumber_fhrFamily_six`).

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (`sec:introduction`) & Section 2 (`sec:prelim`, `obs:four-set-incidence`) | `Papers/arxiv_2609_29903/ForbiddenGraphs.lean` | Core-outer `3`-graphs $F_{s,t}$, $F_{4,3}$, $F^-_{4,3}$, deleted-triple symmetry, $R_1, R_2$, slice/link/core-weight identities, and complete `4`-set existence above density $3/4$. |
| Section 1 (`sec:introduction`) & Section 2 (`sec:prelim`, `eq:b-inc`, `eq:g-two`, `eq:g-one`, `lem:sparse-cut`) | `Papers/arxiv_2609_29903/BipartiteBounds.lean` | Two-colorable `3`-graphs, $B_n$ and $b(n)$, uniqueness of $B_n$ among two-colorable `3`-graphs, asymptotic density $3/4$, $\gamma(m)$ recurrences, and `6`-vertex sparse cuts. |
| Section 1 (`sec:introduction`) & Section 2 (`lem:link`, `lem:K5-pair`) | `Papers/arxiv_2609_29903/CliqueLinks.lean` | Non-two-colorability of $R_1, R_2, F^-_{4,3}$, freeness of $B_n$, the complete `4`-set link-weight bound $\sum \omega_S \le \gamma(m)$, and the `5`-clique pair codegree bound $\le 3$. |
| Section 2 (`lem:six-links`, `eq:equality-link`) | `Papers/arxiv_2609_29903/SixVertexLinks.lean` | Classification of `6`-vertex `≥ 19`-edge `3`-graphs and link/codegree bounds around $K_6^{(3)}$ and $K_6^{(3)} \setminus \{A\}$. |
| Section 2 (`lem:seven`, `eq:transversal`, Remark 2.7) | `Papers/arxiv_2609_29903/SevenVertices.lean` | Missing-triple transversal inequality, $e(H) \le 31$ on `7` vertices with unique extremal $K_7^{(3)} \setminus K_4^{(3)}$, $K_5^{(3)}$-free `30`-edge characterization of $B_7$, and $\mathrm{ex}(n, F^-_{4,3})$ for $n \le 7$. |
| Section 3 (`sec:proof`, `lem:engine` upper bound & $K_5^{(3)}$-exclusion) | `Papers/arxiv_2609_29903/CliqueExclusion.lean` | Complete `4`-set deletion upper bound $e(H) \le b(n)$ and $K_5^{(3)}$-freeness at equality for $n \ge 8$. |
| Section 3 (`sec:proof`, `lem:engine` equality case) | `Papers/arxiv_2609_29903/EqualityBipartition.lean` | Unique missing link pairs $\mu(x)$, missing-extension structure $D(x,y)$, induced two-coloring $P \cup U_P$ vs $Q \cup U_Q$, and isomorphism $H \cong B_n$ at equality. |
| Section 3 (`sec:proof`, `lem:bases` for $n \in \{8,9,11\}$) | `Papers/arxiv_2609_29903/BaseOrders.lean` | Six-set $\le 18$-edge bound, $K_5^{(3)}$-freeness, and `4`-set deletion bounds for orders $8$, $9$, and $11$. |
| Section 1 (`thm:main`, `conj:FHR`, `cor:R`) & Section 3 (`lem:engine`, `lem:bases`, `thm:main`) | `Papers/arxiv_2609_29903/MainTheorem.lean` | Combined deletion lemma, order-$10$ vertex-deletion argument and base orders $8 \le n \le 11$, four-step induction for $n \ge 8$, all-order $\mathrm{ex}(n, F^-_{4,3})$, $\pi(F^-_{4,3}) = 3/4$, Frankl–Huang–Rödl corollary and sharp $m_0 = 3$ threshold, and joint non-vacuity checks. |
| Umbrella | `Papers/arxiv_2609_29903.lean` | Top-level module re-exporting all formalization modules. |
