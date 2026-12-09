# The density of graphs with no $\ell$-path connecting equal-degree vertices: a short proof (`arXiv:2605.09798`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a complete Lean 4 formalization of the preprint:

- **Title**: *The density of graphs with no $\ell$-path connecting equal-degree vertices: a short proof*
- **Authors**: Yamaan Attwa, Matías Azócar Carvajal, Simona Boyadzhiyska, Théo Pierron, Anusch Taraz
- **Identifier**: `arXiv:2605.09798` ([abstract](https://arxiv.org/abs/2605.09798))
- **Namespace**: `Papers.arxiv_2605_09798`

All formalizable definitions, theorems, lemmas, claims, and constructions proved in the compiled source are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two local proof discrepancies in Section 2 (relating to neighborhood-pair edges in Lemma 2.1 and Case 1b of Section 2.2) are documented with explicit machine-checked finite graph counterexamples and repaired proofs in `## Formalization Notes`, leaving Theorem 1.4 (`thm:asymptotic`) intact and unconditional.

## Main Results

* **Equal-degree $\ell$-path avoidance and extremal function** ([`HasEqualDegreePath`](Papers/arxiv_2605_09798/Defs.lean), [`extremalEqualDegreePathEdges`](Papers/arxiv_2605_09798/Defs.lean)): defines when a simple graph $G$ has two distinct vertices of equal degree connected by a simple path of length $\ell$, and the extremal function $p_\ell(n)$.
* **Introductory problems, background uniqueness properties, and conjectures** ([`ErdosHajnalProblem`](Papers/arxiv_2605_09798/Defs.lean), [`IsOddP3UniqueExtremal`](Papers/arxiv_2605_09798/Defs.lean), [`IsEvenP3UniqueExtremal`](Papers/arxiv_2605_09798/Defs.lean), [`chenMaTheorem_implies_extremal_values`](Papers/arxiv_2605_09798/Defs.lean), [`ChenMaOddPathConjecture`](Papers/arxiv_2605_09798/Defs.lean), [`EvenPathAsymptoticQuestion`](Papers/arxiv_2605_09798/Defs.lean)): formalizes the Erdős–Hajnal problem for paths of length $3$, the extremal-uniqueness properties quoted in Theorem 1.2 (`thm:chen-ma`) and their exact extremal-value consequences $p_3(2n+1) = n^2 + n$ and $p_3(2n) = n^2 - 1$, and the open conjectures for general odd and even lengths.
* **Lower-bound constructions** ([`odd_lower_bound_extremalEqualDegreePathEdges`](Papers/arxiv_2605_09798/Defs.lean), [`halfGraph`](Papers/arxiv_2605_09798/Defs.lean), [`even_lower_bound_extremalEqualDegreePathEdges`](Papers/arxiv_2605_09798/Defs.lean)): proves $p_\ell(2n+1) \ge n^2 + n$ and $p_\ell(2n) \ge n^2 - 1$ for odd $\ell \ge 3$ via complete bipartite graphs, and $p_\ell(2n) \ge \frac{n(n+1)}{2}$ for even $\ell \ge 2$ via half-graphs.
* **Alternating paths between high-degree vertices** ([`large_vertices_path_even`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean), [`large_vertices_path_odd_sub`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean), [`large_vertices_path_odd_add`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean), [`erratum1_counterexample`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean)): formalizes Lemma 2.1, together with a 14-vertex counterexample to the unmodified neighborhood-edge condition in part `(c)` and its adjusted formulation.
* **Even-length upper bound** ([`card_edgeFinset_le_of_not_hasEqualDegreePath_even`](Papers/arxiv_2605_09798/EvenPaths.lean), [`extremalEqualDegreePathEdges_even_le`](Papers/arxiv_2605_09798/EvenPaths.lean)): proves $4 p_{2k}(n) \le n^2 + (4k + 4)n$ for all $k \ge 3$ and $n \ge 0$ (Section 2.1).
* **Odd-length upper bound and Claim 2.2** ([`claim_sizeofX`](Papers/arxiv_2605_09798/OddPaths.lean), [`card_edgeFinset_le_of_not_hasEqualDegreePath_odd`](Papers/arxiv_2605_09798/OddPaths.lean), [`extremalEqualDegreePathEdges_odd_le`](Papers/arxiv_2605_09798/OddPaths.lean), [`erratum2_counterexample`](Papers/arxiv_2605_09798/OddPaths.lean)): proves Claim 2.2 (`cl:sizeofX`), establishes $4 p_{2k+1}(n) \le n^2 + 2(3\sqrt{n} + 3k + 10)n$ for all $k \ge 3$, and provides a 64-vertex counterexample to the intermediate claim in Case 1b of Section 2.2.
* **Main asymptotic theorem and odd-length tightness** ([`theorem_asymptotic`](Papers/arxiv_2605_09798/Main.lean), [`tendsto_extremalEqualDegreePathEdges_div_sq_odd`](Papers/arxiv_2605_09798/Main.lean)): proves Theorem 1.4 (`thm:asymptotic`), showing $p_\ell(n) \le (\frac{1}{4} + o(1)) n^2$ for all $\ell \ge 6$ and $\lim_{n \to \infty} p_\ell(n) / n^2 = \frac{1}{4}$ for odd $\ell \ge 7$.

## File Structure

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`mydef`, `prob`, `thm:chen-ma`, `conj:chen-ma`, `ques`) | [`Papers/arxiv_2605_09798/Defs.lean`](Papers/arxiv_2605_09798/Defs.lean) | `HasEqualDegreePath`, `extremalEqualDegreePathEdges`, `IsOddP3UniqueExtremal`, `IsEvenP3UniqueExtremal`, `chenMaTheorem_implies_extremal_values`, `ChenMaOddPathConjecture`, `halfGraph`, `odd_lower_bound_extremalEqualDegreePathEdges`, `even_lower_bound_extremalEqualDegreePathEdges` |
| Section 2 (`lem:large-vertices-paths`) | [`Papers/arxiv_2605_09798/LargeVerticesPaths.lean`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean) | `large_vertices_path_even`, `large_vertices_path_odd_sub`, `large_vertices_path_odd_add`, `erratum1_counterexample`, `exists_top_degree_subset`, `four_mul_card_edgeFinset_le_of_injOn_high` |
| Section 2.1 (Even-length paths) | [`Papers/arxiv_2605_09798/EvenPaths.lean`](Papers/arxiv_2605_09798/EvenPaths.lean) | `card_edgeFinset_le_of_not_hasEqualDegreePath_even`, `extremalEqualDegreePathEdges_even_le` |
| Section 2.2 (`cl:sizeofX`, Odd-length paths) | [`Papers/arxiv_2605_09798/OddPaths.lean`](Papers/arxiv_2605_09798/OddPaths.lean) | `claim_sizeofX`, `card_edgeFinset_le_of_not_hasEqualDegreePath_odd`, `extremalEqualDegreePathEdges_odd_le`, `erratum2_counterexample` |
| Section 1 & Section 2 (`thm:asymptotic`) | [`Papers/arxiv_2605_09798/Main.lean`](Papers/arxiv_2605_09798/Main.lean) | `extremalEqualDegreePathEdges_le_subquadratic`, `theorem_asymptotic`, `odd_asymptotic_lower_bound`, `tendsto_extremalEqualDegreePathEdges_div_sq_odd`, `nonvacuity_intended_domain` |
| Umbrella re-export | [`Papers/arxiv_2605_09798.lean`](Papers/arxiv_2605_09798/) | Re-exports all modules under `Papers.arxiv_2605_09798` |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2605.09798v1`, submitted 2026-05-10). Both discrepancies occur in local intermediate steps of Section 2 and have direct mathematical repairs that preserve Theorem 1.4 (`thm:asymptotic`) without change.

---

### 1. Neighborhood-pair edge condition in Lemma 2.1(c) (`lem:large-vertices-paths`, `main.tex` lines 203 & 214)

- **Source statement**: In Lemma 2.1 (`lem:large-vertices-paths`), for $D \ge \frac{n}{2} + k + 1$, a $t$-element vertex set $B = \{b_1, \dots, b_t\}$ ($2 \le t \le k$) of degree at least $D$, and distinct vertices $x, y \notin B$ of degree at least $n - D + t + 4$, part `(c)` (`lvp:independent-neighborhoods`) asserts that if $E(N(b_i), N(b_j)) \neq \emptyset$ for some $i \neq j$, then $G$ contains an $xy$-path of length $2t + 3$. In the proof (`main.tex` line 214), an edge $a_2 a_2'$ is chosen with $a_2 \in N(b_1)$ and $a_2' \in N(b_2)$ and spliced into a path $x a_1 b_1 a_2 a_2' b_2 a_3 \dots a_t b_t a_{t+1} y$, which requires $a_2, a_2' \notin B \cup \{x, y\}$.
- **Note**: Because $B$ is not assumed to be independent and $x, y$ may have neighbors in $B$, the condition $E(N(b_i), N(b_j)) \neq \emptyset$ allows every edge between $N(b_i)$ and $N(b_j)$ to have an endpoint inside $B \cup \{x, y\}$.
- **Lean counterexample**: [`erratum1Graph`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean) and [`erratum1_counterexample`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean) construct a 14-vertex simple graph with $k = 2$, $t = 2$, $D = 10$, $B = \{2, 3\}$, $x = 0$, $y = 1$:
  - $n + 2k + 2 = 20 \le 2D = 20$;
  - every vertex in $B = \{2, 3\}$ has degree $\ge 10$;
  - $x = 0$ and $y = 1$ lie outside $B$ and have degree $\ge 10 = n - D + t + 4$;
  - $0 \in N(2)$, $4 \in N(3)$, and $0 \sim 4$, so $E(N(2), N(3)) \neq \emptyset$;
  - every simple path between any two vertices of $\{0, 1, 2, 3\}$ has length at most $6$, so no simple $0$-$1$ path of length $2t + 3 = 7$ exists.
- **Formalized statement**: [`large_vertices_path_odd_add`](Papers/arxiv_2605_09798/LargeVerticesPaths.lean) strengthens the hypothesis $E(N(b_i), N(b_j)) \neq \emptyset$ to the existence of an edge $a_2 a_2'$ with $a_2 \in N(b_i) \setminus (B \cup \{x, y\})$ and $a_2' \in N(b_j) \setminus (B \cup \{x, y\})$.

---

### 2. Degree threshold of $B_0 \subseteq B$ in Case 1b of Section 2.2 (`main.tex` lines 251–264)

- **Source statement**: In Section 2.2 (`main.tex` line 251), $B = \{v \in V(G) : \deg(v) \ge D\}$ is defined using $D = \frac{n}{2} + k + 1$ (which may be strictly smaller than $\Delta_k = \deg(v_k)$). In Case 1 (`main.tex` lines 254–264), it is claimed that if $G[B]$ contains an edge or $E(N(u), N(w)) \neq \emptyset$ for distinct $u, w \in B$, then for any two distinct vertices $x, y \notin B$ with $\deg(x), \deg(y) \ge n - \Delta_k + k + 4$, choosing $k - 2$ (respectively $k - 3$) further vertices from $B$ and applying Lemma 2.1(`lvp:b-independent`) (respectively `lvp:independent-neighborhoods`) yields an $xy$-path of length $2k + 1$.
- **Note**: Even when the cross-edge avoids $B \cup \{x, y\}$, the selected subset $B_0 \subseteq B$ contains $u$ and $w$, whose degrees are only assumed to be at least $D = \frac{n}{2} + k + 1$, whereas $x$ and $y$ only have degrees at least $n - \Delta_k + k + 4$. When $D < \Delta_k$, Lemma 2.1 requires $\deg(x), \deg(y) \ge n - D + |B_0| + 4$, which need not hold when $\deg(x) = \deg(y) = n - \Delta_k + k + 4$.
- **Lean counterexample**: [`erratum2Graph`](Papers/arxiv_2605_09798/OddPaths.lean) and [`erratum2_counterexample`](Papers/arxiv_2605_09798/OddPaths.lean) construct a 64-vertex simple graph with $k = 3$ ($\ell = 7$, $n = 64$, $\Delta_3 = 55$, $D = 36$):
  - the top $k = 3$ vertices $\{2, 3, 4\}$ have degree $55 = \Delta_3$, and every vertex outside $\{2, 3, 4\}$ has degree at most $36$;
  - $B = \{v : \deg(v) \ge 36\} = \{2, 3, 4, 5, 6\}$ has size $5$, with $u = 5 \in B$ and $w = 6 \in B$ distinct;
  - $7 \in N(5)$, $8 \in N(6)$, and $7 \sim 8$, so $E(N(5), N(6)) \neq \emptyset$;
  - $x = 0$ and $y = 1$ lie outside $B$ and satisfy $\deg(0) = \deg(1) = 16 = n - \Delta_3 + k + 4$;
  - every walk in `erratum2Graph` from $0$ to $1$ either avoids $\{7, 8\}$ (forcing even length) or visits $\{7, 8\}$ (forcing length at least $8$), so no $0$-$1$ path of length $7$ exists.
- **Amended proof**: Instead of partitioning at the fixed threshold $D = \frac{n}{2} + k + 1$, [`card_edgeFinset_le_of_not_hasEqualDegreePath_odd`](Papers/arxiv_2605_09798/OddPaths.lean) and [`extremalEqualDegreePathEdges_odd_le`](Papers/arxiv_2605_09798/OddPaths.lean) select the top $m = \lfloor \sqrt{n} \rfloor + k + 1$ vertices $B$ with cutoff $\Delta = \min_{v \in B} \deg(v)$. Every vertex in $B$ then has degree at least $\Delta$ (matching the lower bound $\deg(x), \deg(y) \ge n - \Delta + |B_0| + 4$ in Case 1a and Case 1b upon excluding $\{a_2, a_2'\}$), while in Case 2 (when $B$ is independent and no cross-edge leaves $B$), [`claim_sizeofX`](Papers/arxiv_2605_09798/OddPaths.lean) bounds $4 e(G)$ by $n^2 + O(n^{3/2})$, preserving $p_{2k+1}(n) \le (\frac{1}{4} + o(1)) n^2$.

---

### 3. Quoted external background result Theorem 1.2 (`thm:chen-ma`, Section 1)

- **Context**: Theorem 1.2 (`thm:chen-ma`) quotes the external $\ell = 3$ uniqueness result of Chen and Ma (together with the improved thresholds of Liu and Zeng) for introductory motivation only; it is not proved in `arXiv:2605.09798` and is not used in the proof of Theorem 1.4 (`thm:asymptotic`).
- **Formalization**: Without introducing any custom axioms, [`Defs.lean`](Papers/arxiv_2605_09798/Defs.lean) defines the parameterized uniqueness predicates [`IsOddP3UniqueExtremal`](Papers/arxiv_2605_09798/Defs.lean) and [`IsEvenP3UniqueExtremal`](Papers/arxiv_2605_09798/Defs.lean) and proves unconditionally that they imply the exact extremal edge counts $p_3(2n+1) = n^2 + n$ and $p_3(2n) = n^2 - 1$ ([`extremalEqualDegreePathEdges_three_odd_eq_of_unique`](Papers/arxiv_2605_09798/Defs.lean), [`extremalEqualDegreePathEdges_three_even_eq_of_unique`](Papers/arxiv_2605_09798/Defs.lean), and [`chenMaTheorem_implies_extremal_values`](Papers/arxiv_2605_09798/Defs.lean)).

## Source & Attribution

- **Title**: *The density of graphs with no $\ell$-path connecting equal-degree vertices: a short proof*
- **Author(s)**: Yamaan Attwa, Matías Azócar Carvajal, Simona Boyadzhiyska, Théo Pierron, Anusch Taraz
- **Copyright**: Copyright © 2026 Yamaan Attwa, Matías Azócar Carvajal, Simona Boyadzhiyska, Théo Pierron, Anusch Taraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09798 (`arXiv:2605.09798`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- [https://github.com/yooeonwoo/chen-ma-equal-deg-path-lean](https://github.com/yooeonwoo/chen-ma-equal-deg-path-lean) — Independent Lean 4 formalization referencing arXiv:2605.09798.
