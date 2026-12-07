# MAD Phase Transitions in the Oriented Chromatic Number (`arXiv:2607.22915`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Clow, *MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *MAD Phase Transitions in the Oriented Chromatic Number*
- **Author(s)**: Alexander Clow
- **Copyright**: Copyright © 2026 Alexander Clow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22915 (`arXiv:2607.22915v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, corollaries, and the concluding open conjecture from `paper.tex` (`arXiv:2607.22915`):

1. **Main Oriented Chromatic Bound (`Theorem: main`)**: For every integer $d \ge 2$ and every finite $d$-degenerate simple graph $G$ on $n = |V|$ vertices,
   $$\chi_o(G) \le 6 \sqrt{1 + \frac{9 d^2}{4}} \, d \cdot 8^d \sqrt{n}.$$
2. **Tight $\Theta(\sqrt{n})$ Scaling Below Fixed MAD Threshold (`Corollary`)**: For every constant $r \ge 4$, the maximum oriented chromatic number $f(n, r)$ among $n$-vertex simple graphs with $\mathrm{mad}(G) < r$ satisfies $f(n, r) = \Theta(\sqrt{n})$, established by combining the main upper bound with $1$-subdivisions of cliques $K_m$ (which satisfy $\mathrm{mad}(G_n) < 4$ and $\chi_o(G_n) \ge \sqrt{2n} - 1$).
3. **MAD Phase Transition (`Corollary: Phase`)**: For every $0 < \varepsilon \le \frac{1}{2}$ and every finite simple graph $G$ on $n \ge 2$ vertices with $\chi_o(G) \ge n^{1/2 + \varepsilon}$,
   $$\mathrm{mad}(G) \ge \frac{\varepsilon}{3} \log_2 n - \frac{2}{3} \log_2 \log_2 n - \frac{\log_2 13}{3}.$$
4. **Concluding Conjecture (`Conjecture`)**: Formal statement `ClowDegenerateOrientedChromaticConjecture` asserting the existence of a constant $c > 0$ such that for every $d \ge 2$, there exist infinitely many $d$-degenerate graphs on $n$ vertices with $\chi_o(G) \ge c \cdot 2^d \sqrt{n}$.

## Module & Source Mapping

All declarations live inside `namespace Papers.arxiv_2607_22915` across the modules under [`Papers/arxiv_2607_22915/`](Papers/arxiv_2607_22915/).

| Module | Paper Section & Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_22915/Defs.lean) | Preliminaries & Introduction (`Lemma: comp->`, `Lemma: MAD`, $1$-subdivision construction) | `digraphTotalDegree`, `OrientedColorable`, `digraphOrientedChromaticNumber`, `simpleOrientedChromaticNumber`, `DigraphIsOrientedClique`, `IsComprehensive`, `isComprehensive_iff_digraphIsComprehensive`, `IsRealComprehensive`, `comp_step`, `mad_lt_two_mul_of_isDegenerate`, `oneSubdivisionCliqueGraph`, `maxAverageDegree_oneSubdivisionCliqueGraph_lt_four`, `le_simpleOrientedChromaticNumber_oneSubdivisionCliqueGraph` |
| [`SmallestCounterexample.lean`](Papers/arxiv_2607_22915/SmallestCounterexample.lean) | Minimum Counterexample Setup (`Lemma: counter-no-oneway`, `Lemma: counter-low-neighbours`) | `coeffD`, `IsCriticalTarget`, `IsCounterexample`, `IsSmallestCounterexample`, `extend_hom_of_comprehensive_avoid`, `counter_no_oneway`, `counter_low_neighbours` |
| [`ComprehensiveExistence.lean`](Papers/arxiv_2607_22915/ComprehensiveExistence.lean) | Existence of Comprehensive Tournaments (`Lemma: Chernoff's Bound`, `Lemma: exists comprehensive`) | `exists_comprehensive`, `exists_real_comprehensive` |
| [`ExtendedGraph.lean`](Papers/arxiv_2607_22915/ExtendedGraph.lean) | Extended Digraph $\mathrm{ex}_d(G, \sigma)$ (`Lemma: extendedEquiv`) | `IsLowElimVertex`, `exDigraph`, `exDigraphSeq`, `exDigraphSeq_iso_exDigraph`, `exDigraph_card_le`, `exDigraph_isSubgraphDegenerate`, `extendedEquiv` |
| [`UniversalTarget.lean`](Papers/arxiv_2607_22915/UniversalTarget.lean) | Universal Target Homomorphism (`Lemma: The Fun Bit`, `Theorem: Critical Upper`) | `ExHighVert`, `ExLowVert`, `exLowVertInHigh`, `exLowVertOutHigh`, `the_fun_bit`, `critical_upper` |
| [`MainResults.lean`](Papers/arxiv_2607_22915/MainResults.lean) | Main Results & Open Conjecture (`Theorem: main`, `Corollary`, `Corollary: Phase`, `Conjecture`) | `main_oriented_chromatic_bound`, `maxOrientedChromaticNumberBelowMAD`, `mad_lt_oriented_chromatic_theta`, `mad_phase_transition`, `ClowDegenerateOrientedChromaticConjecture` |

## Formalization Notes

- **`Lemma: MAD` domain guards (`Defs.lean`)**: `mad_lt_two_mul_of_isDegenerate` includes `[Nonempty V]` and `1 ≤ d` (consistent with Section 3.1 of the paper, where $d \ge 2$ and $n \ge 1$), avoiding the degenerate $d = 0$ or $V = \emptyset$ edge case where $\mathrm{mad}(G) = 0 \not< 2 \cdot 0$.
- **Extended digraph equivalence (`ExtendedGraph.lean`)**: Both the canonical order-independent extended digraph `exDigraph D d` and the iterative vertex-elimination process `exDigraphSeq D d ord` (tracking all active vertices and incident arcs, including previously added subdividing vertices, along vertex ordering `ord`) are formalized and proved isomorphic (`exDigraphSeq_iso_exDigraph`) in the independent-set and no-source/sink regime.
- **Small-$n$ completeness and $\log_2\log_2(n)$ domain guard (`MainResults.lean`)**: `main_oriented_chromatic_bound` (`Theorem: main`) is proved for all finite graphs ($n = |V| \ge 0$), explicitly discharging $n < 196$. `mad_phase_transition` (`Corollary: Phase`) carries the domain guard $2 \le |V|$ (so $\log_2 n \ge 1 > 0$ and $\log_2(\log_2 n)$ stays inside its positive domain $(0, \infty)$, avoiding $n \in \{0, 1\}$ where $\log_2(\log_2 n)$ is undefined) and explicitly discharges $2 \le n \le 9$. In `mad_lt_oriented_chromatic_theta`, the $\Theta(\sqrt{n})$ bounds are stated for $n \ge 1$.
- **Section 4 open prompts**: `Question 4.1` (`Q: c_r`) and `Problem 4.2` in Section 4 are non-assertive open research questions rather than propositional claims and are therefore not formalized as theorem statements; `Conjecture 4.3` (`Conjecture`) is formalized as the `: Prop` predicate `ClowDegenerateOrientedChromaticConjecture`.
