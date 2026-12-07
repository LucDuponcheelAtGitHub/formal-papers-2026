# Small and Large Quasi-Kernels in General Digraphs (`arXiv:2610.29659v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, corollaries, and theorems in Daniel Rutschmann's preprint *"Small and Large Quasi-Kernels in General Digraphs"* (`arXiv:2610.29659v1`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external pillar axioms or unproved assumptions.

## Formalization Notes

The notes below record statements in the compiled LaTeX source of Daniel Rutschmann, *"Small and Large Quasi-Kernels in General Digraphs"*, `arXiv:2610.29659v1` (`arxiv.tex`), whose literal printed phrasing differs from the mathematically valid statement established by the paper's proof.

### 1. Proposition 1: Extendable Out-Neighbors vs. In-Neighbors in the Definition of `g(n)`

- **Source location**: `arXiv:2610.29659v1`, Section 3.1 (`arxiv.tex`, Proposition 1).
- **Printed statement**: In the bulleted definition introducing $g(n)$ in Proposition 1, the printed text writes "an extendable vertices with at least $g(n)$ extendable in-neighbors."
- **Note**: In the paper's own proof of Proposition 1, both part (3) ("let $u$ be an extendable vertex in $D$ with at least $g(n)$ extendable out-neighbors") and part (5) ("one vertex in $Y$ has at least $\frac{1}{2} \cdot \frac{n}{A \ln n} \cdot k$ extendable out-neighbors") use **extendable out-neighbors**, matching Lemma 6 as well as the CL-step argument in part (3) (a CL step at $u$ deletes $N^+[u]$, removing the extendable out-neighbors of $u$).
- **Lean formalization**: The formalization defines $g(n)$ using extendable out-neighbors via `Papers.arxiv_2610_29659.extendableOutDegBound` in `Papers/arxiv_2610_29659/RecursiveBounds.lean` and proves all parts (1)–(6) of Proposition 1 in `Papers.arxiv_2610_29659.recursive_bounds` (`Papers/arxiv_2610_29659/LargeQuasiKernel.lean`).

### 2. Lemma 8: Reversed Inequality Direction

- **Source location**: `arXiv:2610.29659v1`, Section 4 (`arxiv.tex`, line 558, and repeated when quoting Lemma 8 on lines 561 and 569).
- **Printed statement**: Under the assumption that $g : \mathbb{N} \to [0, \infty)$ is non-decreasing and every $n'$-vertex digraph $D$, for every $B \subseteq V(D)$ with $|B| \ge \frac{1}{2} n'$, has a quasi-kernel $Q$ with $|N^+[Q] \cap B| \ge g(n')$, line 558 writes:
  > Then every source-free $n$-vertex digraph has a quasikernel $Q$ with $|Q| \ge n - \frac{1}{3} g(2n)$.
- **Note**: The inequality direction in the conclusion of Lemma 8 is reversed ($\ge$ printed in place of $\le$). Both the proof of Lemma 8 on line 634,
  $$|Q| \le |V(M)| + \bigl(n - |N^+_{D'}[Q'] \cap B|\bigr) \le 2|M| + n - g(2n) \le n - \frac{1}{3} g(2n),$$
  and the main reduction theorem deduced immediately from it (Theorem 2, lines 194 and 538) establish and use the **upper bound** $|Q| \le n - \frac{1}{3} g(2n)$. Under the literal lower bound $|Q| \ge n - \frac{1}{3} g(2n)$, taking the concrete non-decreasing function
  $$g(m) = \left(1 - \sqrt{\frac{1}{2}}\right) \sqrt{\left\lceil \left(1 - \sqrt{\frac{1}{2}}\right) m \right\rceil}$$
  (which satisfies the blue-vertex hypothesis of Lemma 8 by combining Lemma 1 `large_root_n` with Lemma 7 `blue_reduction` at $\beta = \frac{1}{2}$, and satisfies $0 < g(6) \le 3$) on the source-free loopless directed $3$-cycle $C_3$ (`Digraph.cycleFinThree`, $n = 3$) requires a quasi-kernel $Q$ of cardinality $|Q| \ge 3 - \frac{1}{3} g(6) \ge 2$, whereas every independent set in $C_3$ has cardinality at most $1$.
- **Lean counterexample**: `Papers.arxiv_2610_29659.not_small_reduction_ge_literal` in `Papers/arxiv_2610_29659/SmallReduction.lean`.
- **Amended Lean theorem**: `Papers.arxiv_2610_29659.small_reduction` in `Papers/arxiv_2610_29659/SmallReduction.lean` proves the sharp upper bound $|Q| \le n - \frac{1}{3} g(2n)$ (more generally without needing monotonicity or non-negativity of $g$).

## Source & Attribution

- **Title**: *Small and Large Quasi-Kernels in General Digraphs*
- **Author(s)**: Daniel Rutschmann
- **Copyright**: Copyright © 2026 Daniel Rutschmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29659 (`arXiv:2610.29659v1`, `arXiv:2610.29659`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a finite loopless digraph $D = (V, E)$ (`D : Digraph V`, `[Finite V]`, `D.IsLoopless`) on $n = |V|$ (`Nat.card V`) vertices, a **quasi-kernel** (`D.IsStepKernel 2 Q`) is an independent set $Q \subseteq V$ such that $N^+[N^+[Q]] = V$, where $N^+[Q]$ is the closed out-neighborhood (`D.closedOutImage Q`).

- **Large Quasi-Kernel Bound (Theorem 1)**: For $n \ge 2$, every $n$-vertex finite loopless digraph admits a quasi-kernel $Q$ satisfying
  $$|N^+[Q]| \ge 0.2917 \, \frac{n^{2/3}}{\ln^{2/3} n}.$$
- **Sublinear Large-to-Small Reduction (Theorem 2)**: For any non-decreasing function $f : \mathbb{N} \to \mathbb{R}$ such that every $m$-vertex loopless digraph has a quasi-kernel $Q$ with $|N^+[Q]| \ge f(m)$, every source-free $n$-vertex loopless digraph admits a quasi-kernel $Q$ satisfying
  $$|Q| \le n - \frac{\sqrt{2} - 1}{3 \sqrt{2}} \, f\!\left(\left\lceil (2 - \sqrt{2}) \, n \right\rceil\right).$$
- **Small Quasi-Kernel Bound (Theorem 3)**: Every source-free $n$-vertex finite loopless digraph admits a quasi-kernel $Q$ satisfying
  $$|Q| \le n - \frac{n^{2/3}}{51 \, \ln^{2/3} n}.$$

The open conjectures stated as motivation in Section 1 — the Erdős–Székely Small Quasi-Kernel Conjecture and Spiro's Large Quasi-Kernel Conjecture, along with Spiro's reduction between them — are imported directly from `PaperLib.Combinatorics.Digraph.Kernel` (`Digraph.SmallQuasiKernelConjecture`, `Digraph.LargeClosedQuasiKernelConjecture`, `Digraph.SmallQuasiKernelConjecture.largeClosedQuasiKernelConjecture`).

## Section-to-Module Mapping

| Paper section | Module | Main Lean declarations (`namespace Papers.arxiv_2610_29659`) |
|:--- |:--- |:--- |
| Sections 1–2: Preliminaries, Chvátal–Lovász steps, $\sqrt{n}$ baselines, extendable sets, CL subgraphs | `Papers/arxiv_2610_29659/Preliminaries.lean` | `clStepSet`, `clUnstepSet`, `isStepKernel_two_clUnstepSet`, `large_root_n`, `small_root_n`, `IsExtendableSet`, `IsExtendableVert`, `extendableVertSet`, `IsCLSubset` |
| Section 3: In-neighborhoods of maximal quasi-kernels, disjoint extendable sets, weak $n^{3/5}$ bound | `Papers/arxiv_2610_29659/WeakLargeBound.lean` | `out_edges`, `lemma_one`, `weak_extendable_vertices`, `exists_extendableVert_outDeg_of_iterated_cl`, `weak_extendable_out`, `three_fifths_large_bound`, `exists_isStepKernel_two_three_fifths` |
| Section 3.1: Extremal extendability functions $f, g : \mathbb{N} \to \mathbb{N}_0 \cup \{\infty\}$ and Proposition 1 (1)–(5) | `Papers/arxiv_2610_29659/RecursiveBounds.lean` | `extendableVertBound`, `extendableOutDegBound`, `extendableInDegBound`, `extendableVertBound_mono`, `extendableOutDegBound_mono`, `extendableVertBound_one`, `extendableOutDegBound_one`, `extendableVertBound_ge_quadratic`, `extendableVertBound_ge_add_outDegBound`, `extendableVertBound_ge_log_outDegBound`, `extendableOutDegBound_ge_log_vertBound` |
| Section 3.1: Proposition 1 (6) and Theorem 1 | `Papers/arxiv_2610_29659/LargeQuasiKernel.lean` | `extendableVertBound_ge_iterated`, `recursive_bounds`, `main_large` |
| Sections 4.1–4.2: Blue-vertex reduction, matching bound, unbalanced blowup reduction, and Theorem 2 | `Papers/arxiv_2610_29659/SmallReduction.lean` | `blue_reduction`, `big_matching`, `big_matching_real`, `small_reduction`, `not_small_reduction_ge_literal`, `main_reduction` |
| Section 4.3: Truncated monotone bound, Theorem 3, and directed-cycle benchmarks | `Papers/arxiv_2610_29659/SmallQuasiKernel.lean` | `largeQuasiKernelBoundFn`, `largeQuasiKernelBoundFn_mono`, `main_small`, `directedCycle`, `directedCycle_exists_small_and_large_quasiKernel` |
