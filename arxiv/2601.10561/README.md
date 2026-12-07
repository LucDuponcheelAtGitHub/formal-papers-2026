# `(a,b)`-Fibonacci-Legendre Cordial Graphs and `k`-Pisano-Legendre Primes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jason D. Andoyo, *"(a,b)-Fibonacci-Legendre Cordial Graphs and k-Pisano-Legendre Primes"* (`arXiv:2601.10561v1`).

## Formalization Notes

The notes below record compiled mathematical statement discrepancies encountered while formalizing J. D. Andoyo, *"(a,b)-Fibonacci-Legendre Cordial Graphs and k-Pisano-Legendre Primes"* (`arXiv:2601.10561v1`, `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2601_10561`.

### 1. Section 3, Theorem 3.4(iii) (lines 668 and 673) — Bipartiteness and Connectivity of Tensor Products $C_{q\pi_p(a,b)} \times G$

- **Compiled statement**: Assume $0 \in \chi(a, b)$ ($(a, b) \neq (0, 0)$), let $G$ be a connected simple graph, let $q \ge 1$ be an integer, and let $p$ be a $0$-Pisano-Legendre prime relative to $(a, b)$. Part (iii) asserts (without any congruence condition on $p$) that the tensor product $C_{q\pi_p(a,b)} \times G$ is an $(a, b)$-Fibonacci-Legendre cordial graph modulo $p$.
- **Note**: Definition 2.8 (lines 471–478) defines $(a, b)$-Fibonacci-Legendre cordiality on connected simple graphs (`G.Connected`). Whenever the cycle length $q\pi_p(a, b)$ is even (which holds for every $0$-Pisano-Legendre prime $p$, since $\pi_p(a, b) \equiv 0 \pmod{2}$ and $\pi_p(a, b) \ge 4$) and $G$ is bipartite, every walk in $C_{q\pi_p(a, b)} \times G$ preserves the relative parity of the cycle coordinate and the bipartition of $G$, so $C_{q\pi_p(a, b)} \times G$ is disconnected (`not_connected_cycleGraph_tensorProd_of_isBipartite`). Concretely, at $(a, b) = (0, 1) \neq (0, 0)$, $p = 11$ (a $0$-PL prime relative to $(0, 1)$ with $\pi_{11}(0, 1) = 10$), $q = 1$, and the connected bipartite graph $G = P_2$, all hypotheses of Theorem 3.4(iii) hold while $C_{10} \times P_2$ is disconnected and therefore not a $(0, 1)$-FLC graph modulo $11$ (`counterexample_cycleGraph_tensorProd_pathGraph_two`).
- **Formalization and repair**:
  - Unconditional cordial labeling: `exists_isFibLegendreCordialLabeling_cycleGraph_tensorProd` proves that the paper's explicit bijection always satisfies $|e_{f_p^*}(0) - e_{f_p^*}(1)| \le 1$ without assuming non-bipartiteness.
  - Connectivity characterization and amended theorem: `connected_cycleGraph_tensorProd_iff_not_isBipartite` proves for even cycle lengths that $(C_\ell \times G).\mathrm{Connected} \leftrightarrow \neg G.\mathrm{IsBipartite}$ whenever $G$ is connected, and `isFibLegendreCordialGraph_cycleGraph_tensorProd` establishes the full cordial-graph conclusion under the sharp hypothesis $\neg G.\mathrm{IsBipartite}$.

### 2. Section 3, Theorem 3.6 (lines 833–836) — Simple-Graph Size and Connectivity Obstruction for $G + (G_1 \cup \cdots \cup G_r)$

- **Compiled statement**: Let $p$ be an odd $k$-Pisano-Legendre prime relative to $(0, b)$ ($(0, b) \neq (0, 0)$), let $r = \pi_p(0, b) - 1$, let $G_1, \dots, G_r$ be simple graphs each of order $r$ and size $m$, and let $G$ be a simple graph of order $r$ and size $(k + 1)(m + r^2) + \epsilon$ with $\epsilon \in \{-1, 0, 1\}$. If $p \equiv \pm 1 \pmod{8}$ or $m = 0$, Theorem 3.6 asserts that the join $G + (G_1 \cup \cdots \cup G_r)$ is a $(0, b)$-Fibonacci-Legendre cordial graph modulo $p$.
- **Note**: Although the proof's edge-count calculation $e_{f_p^*}(0) - e_{f_p^*}(1) = |E(G)| - (k + 1)(m + r^2)$ is algebraically exact, no connected simple graph realizes the hypotheses of Theorem 3.6:
  1. If $p \nmid b$, then $\pi_p(0, b) = \pi_p(0, 1) \ge 4$ is even, so $k$ is even ($k \neq -1$) and $r \ge 3$. For $k \ge 0$, $(k + 1)(m + r^2) + \epsilon \ge r^2 - 1 > \binom{r}{2}$, exceeding the maximum number of edges of any simple graph on $r$ vertices; for $k \le -2$, $(k + 1)(m + r^2) + \epsilon \le -r^2 + 1 < 0$ (`not_exists_simpleGraph_join_size_of_not_dvd`).
  2. If $p \mid b$ (for example $(a, b) = (0, 7) \neq (0, 0)$, $p = 7 \equiv -1 \pmod{8}$, $k = -1$, $m = 0$, $\epsilon = 0$), then $\pi_7(0, 7) = 1$ and $r = 0$, so $G = \bot$ on $\mathrm{Fin}\,0$ satisfies both order and size hypotheses, but the join graph has $0$ vertices, is disconnected, and therefore is not a $(0, 7)$-FLC graph (`counterexample_join_disjointUnion_dvd_not_connected`, `not_exists_join_disjointUnion_cordial_witness`).
- **Formalization and repair**: `edgeLabelCount_join_disjointUnion_sub` and `exists_edgeLabelCount_join_disjointUnion_sub` formalize the exact edge-imbalance identity $e_{f_p^*}(0) - e_{f_p^*}(1) = |E(G)| - (k + 1)(m + (\pi_p(0, b) - 1)^2)$ proved in lines 838–874 (instantiated on $K_{29} + 29 P_{29}$ modulo $p = 31$ in `edgeLabelCount_join_disjointUnion_sub_thirty_one`), alongside the complete simple-graph non-existence theorems above.

### 3. Section 4, Corollary 4.4 (lines 974–978) and Corollary 4.5 (lines 1120–1122) — Linking $\epsilon$ to $|\Lambda_0^p(0, 1)|$

- **Compiled statements**: Corollary 4.4 states that an odd prime $p$ is a $k$-Pisano-Legendre prime relative to $(0, 1)$ if and only if $|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - k - 2\epsilon)/2$ where $\epsilon \in \{1, 2, 4\}$. Corollary 4.5 applies this characterization at $k = 0$ to state that $|\vartheta_{(0, 1)}(0)| = \aleph_0$ if and only if there are infinitely many odd primes $p$ satisfying $|\Lambda_{-1}^p(0, 1)| = (\pi_p(0, 1) - 2\epsilon)/2$ for $\epsilon \in \{1, 2, 4\}$.
- **Note**: In Proposition 4.2, the specific zero-residue count $\epsilon_p = |\Lambda_0^p(0, 1)| = \pi_p(0, 1)/z(p)$ lies in $\{1, 2, 4\}$, whereas quantifying over an unlinked $\epsilon \in \{1, 2, 4\}$ breaks the converse direction. At $(a, b) = (0, 1)$, $p = 3$, and $k = 0$, one has $\pi_3(0, 1) = 8$, $|\Lambda_0^3(0, 1)| = 2$, and $|\Lambda_{-1}^3(0, 1)| = 3$: choosing $\epsilon = 1 \in \{1, 2, 4\}$ gives $(\pi_3(0, 1) - 0 - 2 \cdot 1)/2 = 3 = |\Lambda_{-1}^3(0, 1)|$, even though $3$ is a $(-2)$-PL prime rather than a $0$-PL prime (`counterexample_isPisanoLegendrePrime_zero_one_unlinked`). Consequently, $3 \notin \vartheta_{(0, 1)}(0)$ belongs to the unlinked prime set of Corollary 4.5 (`counterexample_pisanoLegendrePrimes_zero_unlinked_set`).
- **Formalization and repair**: Both forward implications are proved unconditionally (`exists_mem_card_neg_one_of_isPisanoLegendrePrime_zero_one`, `infinite_unlinked_of_card_pisanoLegendrePrimes_zero_eq_aleph0`), and linking $\epsilon = |\Lambda_0^p(0, 1)| \in \{1, 2, 4\}$ restores the exact biconditionals in Corollary 4.4 (`isPisanoLegendrePrime_zero_one_iff_exists_card_zero`) and Corollary 4.5 (`card_pisanoLegendrePrimes_zero_eq_aleph0_iff` and its fixed-$\epsilon$ pigeonhole form `card_pisanoLegendrePrimes_zero_eq_aleph0_iff_exists_mem`).

### 4. Section 4, Table 2 (line 993) — Least $(-2)$-Pisano-Legendre Prime $\zeta_{(0, 1)}(-2)$

- **Compiled table entry**: Table 2 lists $\zeta_{(0, 1)}(-2) = 7$ for the least $(-2)$-Pisano-Legendre prime relative to $(0, 1)$, matching the plot range $3 < \zeta_{(0, 1)}(k) < 25000$ noted at line 1008.
- **Note**: Definition 2.7 (lines 450–452) quantifies over all odd primes $p$ ($p \ge 3$), and the worked example in Section 2 (lines 454–469) verifies that $p = 3$ is a $(-2)$-Pisano-Legendre prime relative to $(0, 1)$. Hence the minimum over all odd primes is $\zeta_{(0, 1)}(-2) = 3$, whereas $7$ is the least $(-2)$-Pisano-Legendre prime strictly greater than $3$.
- **Formalization and repair**: `leastPisanoLegendrePrime_zero_one_neg_two` proves `leastPisanoLegendrePrime 0 1 (-2) = 3`, while `least_gt_three_isPisanoLegendrePrime_zero_one_neg_two` proves that $p = 7$ is the least prime $p > 3$ satisfying `IsPisanoLegendrePrime 0 1 p (-2)`.

## Source & Attribution

- **Title**: *(a,b)-Fibonacci-Legendre Cordial Graphs and k-Pisano-Legendre Primes*
- **Author(s)**: J. D. Andoyo
- **Copyright**: Copyright © 2026 J. D. Andoyo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10561 (`arXiv:2601.10561v1`, `arXiv:2601.10561`); DOI: https://doi.org/10.62072/acm.2026.09011; Published (math.CO, DOI 10.62072/acm.2026.09011)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, corollaries, concrete examples, and statement repairs in `Papers/arxiv_2601_10561/` are proved inside `namespace Papers.arxiv_2601_10561` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems.

- **Unproved conjectures and open questions**: Section 4's three conjectures (Conjectures 4.1–4.3) and Section 5's five open questions (Questions 5.1–5.5) are formalized faithfully as explicit `Prop` definitions (`QuadraticLowerBoundConjecture`, `InfinitePisanoSetConjecture`, `InfiniteZeroPisanoLegendrePrimesConjecture`, `ConstantRangeQuestion`, `AllPisanoLegendreFibersInfiniteQuestion`, `EqualPisanoSetsQuestion`, `EqualPisanoLegendrePrimeSetsQuestion`, and `EqualBoundedPisanoLegendrePrimeSetsQuestion`). Note that Question 5.1 in the LaTeX source cites the label of Conjecture 4.2 when referring to the quadratic lower-bound constant $c$ of Conjecture 4.1; `ConstantRangeQuestion` formalizes the intended refinement $c \in [0.01, 0.1]$ of Conjecture 4.1 (`QuadraticLowerBoundConjecture.of_constantRangeQuestion`). Moreover, Questions 5.3–5.5 are resolved affirmatively under standard Lean axioms via the Horadam shift $(a, b) \mapsto (b, a + b)$ (`equalPisanoSetsQuestion_holds`, `equalPisanoLegendrePrimeSetsQuestion_holds`, `equalBoundedPisanoLegendrePrimeSetsQuestion_holds`).
- **Numerical plots vs. mathematical claims**: Empirical scatter plots and histograms in Section 4 (Figures 11–26) are computational illustrations rather than mathematical theorems; the underlying prime-fiber sets $\vartheta_{(a,b)}(k)$, least primes $\zeta_{(a,b)}(k)$, bounded sets $\varpi_{(a,b)}^n(k)$, counting function $\omega_{(a,b)}^n(k)$, monotone limit $\lim_{n \to \infty} \omega_{(a,b)}^n(k) = |\vartheta_{(a,b)}(k)|$, and concrete benchmark entries in Tables 1–2 and Figure 10 are formalized directly.
- **Source discrepancies**: Four statement discrepancies in `arXiv:2601.10561v1` (Theorem 3.4(iii) bipartite tensor-product connectivity, Theorem 3.6 simple-graph join infeasibility, Corollaries 4.4–4.5 unlinked $\epsilon \in \{1, 2, 4\}$ parameter, and Table 2's $\zeta_{(0, 1)}(-2)$ entry) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Canonical Carriers & Shared Prerequisites

- **Horadam sequences and Pisano periods**: `(a, b)`-Fibonacci sequences are represented by `LinearRecurrence.horadam a b 1 1 : ℕ → ℤ` (`PaperLib.Algebra.LinearRecurrence.Horadam`), with generalized Pisano period `Int.pisanoHoradam`, classical Pisano period `Nat.pisanoFib`, Lucas Pisano period `Nat.pisanoLucas`, and Fibonacci order of apparition `Nat.fibApparition` provided by `PaperLib.NumberTheory.PisanoPeriod.Basic` and `PaperLib.NumberTheory.PisanoPeriod.General`.
- **Legendre symbols**: `legendreSym p x` from `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`.
- **Graph families and operations**: `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`) together with `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.wheelGraph`, `SimpleGraph.lexProd`, `SimpleGraph.boxProd`, `SimpleGraph.tensorProd`, `SimpleGraph.strongProd`, `SimpleGraph.corona`, `SimpleGraph.join`, and `SimpleGraph.disjointUnion`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_10561.lean` | Umbrella export of the complete formalization |
| `Papers/arxiv_2601_10561/Defs.lean` | Section 2: `(a, b)`-Fibonacci numbers, $\Lambda_j^p(a, b)$, `k`-Pisano-Legendre primes, $\chi(a, b)$, `(a, b)`-FLC labelings and graphs, Table 1 & Figure 10 witnesses, Theorems 2.1–2.2, periodic block sums |
| `Papers/arxiv_2601_10561/BasicFamilies.lean` | Section 3, Theorems 3.1–3.3: `(a, b)`- and `(0, b)`-FLC labelings of path graphs $P_{q\pi_p(a,b)+1}$, star graphs $S_{q\pi_p(0,b)+1}$, and wheel graphs $W_{q\pi_p(0,b)+1}$ (`pathGraph (q * π + 1)`, `starGraph (Fin (q * π))`, `wheelGraph (q * π)`) |
| `Papers/arxiv_2601_10561/ProductGraphs.lean` | Section 3, Theorem 3.4: lexicographic, Cartesian, tensor, and strong products $C_{q\pi_p(a,b)} \star G$, including the bipartite connectivity characterization for tensor products |
| `Papers/arxiv_2601_10561/CoronaGraphs.lean` | Section 3, Theorems 3.5 & 3.7: corona graphs $G \circ P_{\pi_p(0, b) - 1}$ and $G \circ H$ with complete and non-complete intended-domain witnesses |
| `Papers/arxiv_2601_10561/JoinGraph.lean` | Section 3, Theorem 3.6: exact edge-imbalance formula for $G + (G_1 \cup \cdots \cup G_r)$ and complete simple-graph size/connectivity obstruction analysis |
| `Papers/arxiv_2601_10561/PisanoLegendrePrimes.lean` | Sections 4–5: Propositions 4.1–4.2, Corollaries 4.1–4.5, Table 2 benchmarks, $\vartheta_{(a,b)}(k)$, $\zeta_{(a,b)}(k)$, $\varpi_{(a,b)}^n(k)$, $\omega_{(a,b)}^n(k)$ limit, Conjectures 4.1–4.3, Questions 5.1–5.5, and shift-invariance resolutions of Questions 5.3–5.5 |
