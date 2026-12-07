# The exact generalized Turán number for $C_6$ in $C_8$-free graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zian Chen and Jinghua Deng, *"The exact generalized Turán number for $C_6$ in $C_8$-free graphs"* (`arXiv:2607.03856`).

## Source & Attribution

- **Title**: *The exact generalized Turán number for \(C_6\) in \(C_8\)-free graphs*
- **Author(s)**: Zian Chen, Jinghua Deng
- **Copyright**: Copyright © 2026 Zian Chen, Jinghua Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03856 (`arXiv:2607.03856v1`, compiled source `Count_C6_full_rewrite_v8.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, and proofs from `Count_C6_full_rewrite_v8.tex` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Main Theorem (`thm:main`)**: For all sufficiently large $n$,
  $$\mathrm{ex}(n, C_6, C_8) = 6\binom{n - 3}{3} + 12(n - 5),$$
  and every $n$-vertex $C_8$-free graph achieving this maximum number of unlabelled $C_6$ copies is isomorphic to $H_n = K_3 \vee (K_2 \cup I_{n - 5})$.

## Module Map

### Paper Modules (`Papers/arxiv_2607_03856/`)

- [`ExtremalGraph.lean`](Papers/arxiv_2607_03856/ExtremalGraph.lean): Extremal host graph $H_n = K_3 \vee (K_2 \cup I_{n - 5})$ (`extremalC6Graph`, `extremalC6FinGraph`), benchmark count $R(n) = 6\binom{n - 3}{3} + 12(n - 5)$ (`benchmarkC6Count`), degree/edge counts, and proof that $H_n$ is $C_8$-free (`free_cycleGraph_eight_extremalC6Graph`).
- [`CodegreeDecomposition.lean`](Papers/arxiv_2607_03856/CodegreeDecomposition.lean): Pair codegrees $d(u, v)$, threshold codegree graphs $\tilde{G}_L$, unconditional basic $C_8$-free estimates (`lem:basic`: `card_edgeFinset_le_of_free_cycleGraph_eight`, `exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight`, `exists_sum_lt_sq_pairCodegree_le_of_free_cycleGraph_eight`, `exists_copyCount_cycleGraph_six_le_of_free_cycleGraph_eight`, `free_cycleGraph_four_fatGraph_of_eight_le`, `exists_free_cycleGraph_four_fatGraph_linear`, `exists_card_edgeFinset_fatGraph_linear_le`, `card_commonNeighbors_four_le_three`), canonical charging of six-cycles to alternating triples (`eq:charge`), and $i$-fat triple classification ($i \in \{0, 1, 2, 3\}$).
- [`FatTriangles.lean`](Papers/arxiv_2607_03856/FatTriangles.lean): Common-neighborhood packing bound for fat triangles (`lem:packing`, `exists_sum_card_trianglePairNeighborhood_le`) and cubic upper bound for $3$-fat triples (`eq:fat-triangles`, `exists_sum_three_fat_chargedCount_le`).
- [`OneTwoFatTriples.lean`](Papers/arxiv_2607_03856/OneTwoFatTriples.lean): Linear codegree budget over fat edges (`lem:linear-budget`, `exists_sum_fat_edge_codegree_le`) and $O(\rho n^3) + O_{K,\rho}(n^2)$ bounds for $2$-fat and $1$-fat triples (`lem:one-two-fat`, `exists_sum_two_fat_chargedCount_le`, `sum_mul_pairCodegree_lt_le`, `exists_sum_one_fat_chargedCount_le`).
- [`ZeroFatTriples.lean`](Papers/arxiv_2607_03856/ZeroFatTriples.lean): Dyadic large-codegree sum (`lem:all-large`, `exists_sum_tripleProdCodegree_ge_lt_le`), $O_K(n^{5/2})$ bound for $K$-thin six-cycles (`lem:thin`, `exists_card_thin_cycleGraph_six_le`), and $0$-fat triple contribution (`lem:zero-fat`, `exists_sum_zero_fat_chargedCount_le`).
- [`GlobalAndStability.lean`](Papers/arxiv_2607_03856/GlobalAndStability.lean): Global upper bound (`lem:global`, `exists_copyCount_cycleGraph_six_le_global`), asymptotic $\mathrm{ex}(n, C_6, C_8) = (1 + o(1))n^3$ (`tendsto_generalizedExtremalNumber_cycleGraph_six_eight_div_cube`), and stability (`lem:stability`, `exists_rho_triple_card_commonNeighbors_ge`).
- [`TerminalCount.lean`](Papers/arxiv_2607_03856/TerminalCount.lean): Vertex partition $V(G) = A \dot\cup M \dot\cup Q$, terminal structure and exact $C_6$ count on $A \cup M$ (`lem:terminal`, `copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors`), and exact count $\mathrm{N}(C_6, H_n) = R(n)$ (`copyCount_cycleGraph_six_extremalC6Graph`).
- [`DefectAbsorption.lean`](Papers/arxiv_2607_03856/DefectAbsorption.lean): Single-defect and multi-defect six-cycle bounds (`lem:one-defect`, `one_defect_cycleGraph_six_le`; `lem:several-defects`, `exists_several_defects_cycleGraph_six_le`) and defect absorption $\mathrm{N}(C_6, G) < R(n)$ for $1 \le |Q| \le \delta_0 |M|$ (`lem:absorption`, `exists_defect_absorption_lt_benchmarkC6Count`).
- [`MainTheorem.lean`](Papers/arxiv_2607_03856/MainTheorem.lean): Exact value $\mathrm{ex}(n, C_6, C_8) = 6\binom{n - 3}{3} + 12(n - 5)$ (`exists_threshold_generalizedExtremalNumber_cycleGraph_six_eight`, `eventually_generalizedExtremalNumber_cycleGraph_six_eight`) and uniqueness of $H_n$ up to isomorphism (`exists_threshold_unique_extremal_cycleGraph_six_eight`, `eventually_unique_extremal_cycleGraph_six_eight`) (`thm:main`).

### Supporting General Extremal Graph Theory Modules (`PaperLib/`)

- `PaperLib/Combinatorics/ExtremalGraphTheory/BondySimonovits.lean`: Bondy--Simonovits even-cycle edge bound (`thm:bondy-simonovits`, `SimpleGraph.card_edgeFinset_le_of_free_cycleGraph_two_mul`).
- `PaperLib/Combinatorics/ExtremalGraphTheory/CodegreeGraph.lean`: Codegree threshold graphs `SimpleGraph.codegreeGraph`, $C_4$-freeness for threshold $t \ge 8$ in $C_8$-free hosts, local $P_4$-freeness in vertex neighborhoods, and the linear codegree edge budget.
- `PaperLib/Combinatorics/ExtremalGraphTheory/OctagonFourCycle.lean`: Proof of the Gerbner--Győri--Methuku--Vizer bound $\mathrm{ex}(n, C_4, C_8) = O(n^2)$ (`thm:ggmv-c4`, `SimpleGraph.exists_copyCount_cycleGraph_four_le_of_free_cycleGraph_eight`, `SimpleGraph.generalizedExtremalNumber_cycleGraph_four_eight_le`) and quadratic bounds on $\sum_v d_G(v)^2$ and $\sum_{u \ne v} |N_G(u) \cap N_G(v)|^2$ in $C_8$-free graphs.
