# Counts of Hamiltonian Paths and Cycles for Complete Multipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Counts of Hamiltonian Paths and Cycles for Complete Multipartite Graphs* by Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington. All theorems are proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on two minor discrepancies identified while formalizing the compiled source `HPCwithCMG.tex` (`arXiv:2610.06644v1`, `2026-10-05` source snapshot). Machine-checked counterexamples and sharp amended statements are proved in [Errata.lean](Papers/arxiv_2610_06644/Errata.lean).

### 1. Sign-exponent typographical slip in the proof of Theorem 2 (`HPCwithCMG.tex`, line 399)

- **Source location**: `HPCwithCMG.tex`, Section 3, proof of Theorem 2, line 399 (`arXiv:2610.06644v1`, `2026-10-05` snapshot).
- **Note**: In the preceding line (line 391), expanding the multivariate exponential generating product correctly produces the coefficient sum
  $$\sum_{0_m \le l \le k} (-1)^{|l|} \frac{k!}{l!(k-l)!} \tilde E_{1_m + k - l}.$$
  However, the final readout display on line 399 writes $(-1)^{|k|}$ in place of $(-1)^{|l|}$:
  $$\tilde e_{1_m + k} = \sum_{0_m \le l \le k} (-1)^{|k|} \binom{k}{l} \tilde E_{1_m + k - l}.$$
  Note that the statement of Theorem 2 itself (line 346) uses the summation index $k$ and is unaffected.
- **Counterexamples**: Modeling the literal line-399 expression as `Papers.arxiv_2610_06644.tildeSmirnovLine399Misprinted`:
  - At $m = 2$ and $k = (1, 0)$ (so $1_2 + k = (2, 1)$), the literal line-399 sum evaluates to $-4$, whereas $\tilde e_{(2, 1)} = 0$ (`Papers.arxiv_2610_06644.tildeSmirnovLine399_counterexample`).
  - At $m = 3$ and $k = (1, 1, 1)$ (so $1_3 + k = (2, 2, 2)$, where every color multiplicity is at least $2$ and $\tilde e_{(2,2,2)} > 0$), the literal line-399 sum evaluates to $-180$, whereas $\tilde e_{(2, 2, 2)} = 24$ (`Papers.arxiv_2610_06644.tildeSmirnovLine399_counterexample_two_le`).
- **Formalization**: Replacing $(-1)^{|k|}$ by $(-1)^{|l|}$ restores exact equality for all $k : \iota \to \mathbb{N}$ whenever $|\iota| \ge 2$ (`Papers.arxiv_2610_06644.tildeSmirnovLine399_repaired`).

### 2. Two-vertex boundary $K_{1,1}$ (`|V| = 2`) in Theorem 3 and Remark 3 (`HPCwithCMG.tex`, lines 414–420 and line 441)

- **Source location**: `HPCwithCMG.tex`, Section 3, Theorem 3 (lines 414–420) and Remark 3 (line 441) (`arXiv:2610.06644v1`, `2026-10-05` snapshot).
- **Note**: Earlier in Section 3, Counting Problem CP2 (lines 281–282) assumes $m \ge 2$ and $n_1, \dots, n_m \ge 2$ (which gives $|V| \ge 4$), whereas Lemma 1 (line 310) and Theorem 2 (line 344) relax the multiplicity condition to $m \ge 2$ and $n \in \mathbb{N}^m$ ($n_j \ge 1$). Theorem 3 then states without a vertex-count lower bound that the number of directed Hamiltonian cycles in $K_{V_1, \dots, V_m}$ equals
  $$\tilde e_{(|V_1|, \dots, |V_m|)} \frac{\prod_{j=1}^m |V_j|!}{|V|},$$
  and Remark 3 (line 441) states that this count is always an even integer because every directed Hamiltonian cycle is paired with its reverse.
  For the complete bipartite graph $K_{1, 1}$ ($m = 2$, $|V_1| = |V_2| = 1$, $|V| = 2$), which satisfies $m \ge 2$ and $|V_j| \ge 1$:
  1. Under Definition 1 (a Hamiltonian cycle is a cycle-graph subgraph traversing all vertices), simple cycles require at least $3$ vertices, so $K_{1, 1}$ is not Hamiltonian and has $0$ simple-graph directed Hamiltonian cycles, whereas the right-hand side evaluates to $\tilde e_{(1,1)} \cdot (1!\, 1!) / 2 = 2 \cdot (1 / 2) = 1$.
  2. Under the cyclic vertex-order model `Papers.arxiv_2610_06644.DirectedHamiltonianCycleOrder` (where $(v_1, v_2)$ and $(v_2, v_1)$ are cyclically equivalent as a directed $2$-cycle), the count equals $1$, which is odd because cycle reversal fixes a $2$-cycle rather than pairing two distinct orientations (`Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_counterexample`).
- **Formalization**: Requiring $|V| \ge 3$ (which holds automatically under CP2's $|V_j| \ge 2$ hypothesis, or whenever $m \ge 3$ or some $|V_j| \ge 2$) ensures that simple-graph directed Hamiltonian cycles and cyclic-order representatives coincide in cardinality, that the common count is even, and that the rational enumeration formula holds identically (`Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_repaired_of_three_le`, `Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_repaired_formula_of_three_le`, and `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_of_two_le` in [HamiltonianCycles.lean](Papers/arxiv_2610_06644/HamiltonianCycles.lean)).

### Standing Notation Conventions Made Explicit

In `HPCwithCMG.tex`, $\mathbb{N}$ denotes $\{1, 2, \dots\}$ (contrasted with $\mathbb{N}_0 = \{0, 1, \dots\}$ on lines 122, 128, and 377), and the partite subsets $V_1, \dots, V_m$ of $K_{V_1, \dots, V_m}$ are nonempty finite sets. These routine standing assumptions are recorded explicitly in the formalization via `1 ≤ n i` and `[∀ i, Nonempty (V i)]`.

## Source & Attribution

- **Title**: Counts of Hamiltonian Paths and Cycles for Complete Multipartite Graphs *(listed in arXiv metadata as "Enumerating Hamiltonian Paths and Cycles")*
- **Authors**: Harry Hylock, Karl Michael Schmidt, Matthew C. Lettington
- **Copyright**: Copyright © 2026 Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington *(no explicit copyright notice appears in `HPCwithCMG.tex`; copyright is retained by the authors under the license below)*
- **Source**: [https://arxiv.org/abs/2610.06644](https://arxiv.org/abs/2610.06644) (`arXiv:2610.06644v1`, `2026-10-05` source snapshot; `arXiv math.CO (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2610_06644.lean`, `Papers/arxiv_2610_06644/*.lean`, and supporting general word-combinatorics definitions in `PaperLib/Combinatorics/Words/Smirnov.lean`) and accompanying `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every compiled theorem, lemma, remark formula, generating-function identity, and concrete example in `HPCwithCMG.tex` strictly preceding `\end{document}` (Sections 1–3). The cited Lettington–Schmidt Smirnov word enumeration identity (`[1, Theorem 3]`, Eq. (1)) is also proved unconditionally in `PaperLib.Combinatorics.Words.Smirnov`.
- **Discrepancies**: Two minor statement discrepancies in `HPCwithCMG.tex` (a sign-exponent typo in the generating-function readout on line 399, and the small-graph boundary `|V| = 2` for `K_{1,1}` in Theorem 3 and Remark 3 on line 441) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes` and [Errata.lean](Papers/arxiv_2610_06644/Errata.lean).

## Overview of Modules

All paper-specific declarations live inside `namespace Papers.arxiv_2610_06644`.

- [Papers/arxiv_2610_06644.lean](Papers/arxiv_2610_06644/) — Umbrella module re-exporting all formalization modules.
- [Defs.lean](Papers/arxiv_2610_06644/Defs.lean) — Canonical types and APIs for `DirectedHamiltonianPath`, `DirectedHamiltonianCycleOrder`, `DirectedHamiltonianCycle`, `boundaryDistinctWords`, `circularSmirnovWords`, and the closed-form expressions `smirnovFormula`, `tildeEFormula`, `tildeEQuadFormula`, `tildeSmirnovFormula`, `tildeSmirnovAltFormula`, and `hamiltonianCycleExpandedFormula`.
- [HamiltonianPaths.lean](Papers/arxiv_2610_06644/HamiltonianPaths.lean) — Canonical bijection between directed Hamiltonian paths in `completeMultipartiteGraph V` and Smirnov words paired with per-part vertex orderings, proving Theorem 1 (Eq. (2)), the `SimpleGraph.IsCompleteMultipartite` transfer, and the `K_{1, 2, 1}` (`12` paths) benchmark.
- [BoundaryDistinctWords.lean](Papers/arxiv_2610_06644/BoundaryDistinctWords.lean) — Proof of Lemma 1, Remark 1 (quadratic-ratio form), the boundary-preserving collapsing relation (Eq. (3)), Theorem 2, the multivariate exponential generating-function identity via `MvPowerSeries.formalExp`, and concrete benchmarks (`tildeE ![1, 2, 1] = 10`, `tildeSmirnov ![1, 2, 1] = 4`, `tildeSmirnov ![1, 1] = 2`, `tildeSmirnov ![2, 1] = 0`, `tildeSmirnov ![3, 2, 2] = 28`).
- [HamiltonianCycles.lean](Papers/arxiv_2610_06644/HamiltonianCycles.lean) — Proof of Theorem 3 for both cyclic-order and simple-graph directed Hamiltonian cycles (`3 ≤ |V|`), Remark 3 (expanded multinomial form, cycle-reversal parity, and `K_{3, 2, 2}` cancellation), the `SimpleGraph.IsCompleteMultipartite` transfer, and the `K_{1, 2, 1}` (`2` cycles) and `K_{3, 2, 2}` (`96` cycles) benchmarks.
- [Errata.lean](Papers/arxiv_2610_06644/Errata.lean) — Machine-checked counterexamples and sharp amended statements for the two discrepancies listed in `## Formalization Notes`.
- Supporting general infrastructure in [PaperLib/Combinatorics/Words/Smirnov.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/Smirnov.lean): consecutive-run collapsing (`List.collapse`), run-length fibers (`List.expandRuns`, `List.collapseFiberEquiv`), colored/Smirnov word sets, multivariate binomial inversion (`Combinatorics.mv_binomial_inversion`), and the Lettington–Schmidt Smirnov word enumeration formula (`List.card_smirnovWords_eq`).

## Source-to-Lean Correspondence

Unless prefixed with `List.`, declarations below live in `namespace Papers.arxiv_2610_06644`.

| Paper item (`HPCwithCMG.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Definition 1 (directed paths & cycles) | `DirectedHamiltonianPath`, `DirectedHamiltonianCycle`, `DirectedHamiltonianCycleOrder` | `Defs.lean` |
| Section 1, Eq. (1) | `List.card_smirnovWords_eq`, `card_smirnovWords_eq_smirnovFormula` | `Smirnov.lean`, `Defs.lean` |
| Section 2, Theorem 1, Eq. (2) | `completeMultipartiteGraph.card_directedHamiltonianPath`, `completeMultipartiteGraph.card_directedHamiltonianPath_eq_smirnovFormula`, `IsCompleteMultipartite.card_directedHamiltonianPath` | `HamiltonianPaths.lean` |
| Section 1–2 example `K_{\{v_1\},\{v_2,v_3\},\{v_4\}}` | `completeMultipartiteGraph.card_directedHamiltonianPath_witness_121`, `completeMultipartiteGraph.card_directedHamiltonianCycle_witness_121` | `HamiltonianPaths.lean`, `HamiltonianCycles.lean` |
| Section 3, Lemma 1 | `mul_tildeE_eq_nat`, `tildeE_eq_tildeEFormula`, `tildeE_eq_tildeEFormula_real` | `BoundaryDistinctWords.lean` |
| Section 3, Remark 1 (after Lemma 1) | `tildeEFormula_eq_tildeEQuadFormula`, `tildeE_eq_tildeEQuadFormula` | `BoundaryDistinctWords.lean` |
| Section 3, Eq. (3) | `tildeE_eq_sum_tildeSmirnov` | `BoundaryDistinctWords.lean` |
| Section 3, Theorem 2 & EGF proof | `tildeSmirnov_eq_tildeSmirnovAltFormula`, `tildeSmirnov_eq_tildeSmirnovFormula`, `mvPowerSeries_egf_tildeSmirnov_eq` | `BoundaryDistinctWords.lean` |
| Section 3, Theorem 3 | `completeMultipartiteGraph.card_directedHamiltonianCycleOrder`, `completeMultipartiteGraph.card_directedHamiltonianCycle`, `completeMultipartiteGraph.card_directedHamiltonianCycle_eq_tildeSmirnovFormula`, `IsCompleteMultipartite.card_directedHamiltonianCycle` | `HamiltonianCycles.lean` |
| Section 3, Remark 3 (parity, `K_{3,2,2}`, expanded form) | `completeMultipartiteGraph.even_card_directedHamiltonianCycle`, `completeMultipartiteGraph.card_directedHamiltonianCycle_witness_322`, `completeMultipartiteGraph.card_directedHamiltonianCycle_eq_expanded` | `HamiltonianCycles.lean` |
