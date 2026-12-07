# Maker-Breaker Sabotage Game (`arXiv:2606.27120`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, and
sharpness constructions from *Maker-Breaker Sabotage Game*, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source
`maker-breaker-sabotage-game.tex` of Marko Jakovac, Sandi Klavžar,
Mirjana Mikalački, and Andrej Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`,
2026-06-25).

### 1. Proposition `\label{prp:path-cycle-complete}` (Section 2, lines 108–117): $K_2$ boundary case

- **Compiled statement**: The third branch of the piecewise display states $\mathrm{sab}(G) = n - 1$
  when $G$ is a complete graph on $n \ge 2$ vertices.
- **Note**: For $n = 2$, $K_2 \cong P_2$ has $\mathrm{sab}(K_2) = 2 \ne 2 - 1 = 1$, as the
  paper itself observes on the first line of the proof (line 120: "giving $\mathrm{sab}(K_2) = 2$
  and $\mathrm{sab}(K_3) = 2$"). In addition, the lower-bound backtracking proof for $K_n$
  ($n \ge 4$, lines 124–128) selects an arbitrary available backtracking edge, whereas an arbitrary
  backtracking choice can visit a previously exhausted vertex; choosing a backtracking neighbor that
  maximizes remaining edges to unvisited vertices closes the argument cleanly.
- **Counterexample witness**: `Papers.arxiv_2606_27120.sabotageNumber_completeGraph_two_ne_sub_one`
  (`BasicClasses.lean`) proves `sabotageNumber (completeGraph (Fin 2)) ≠ 2 - 1` (via
  `sabotageNumber_completeGraph_two : sabotageNumber (completeGraph (Fin 2)) = 2`).
- **Formalization**: `Papers.arxiv_2606_27120.sabotageNumber_completeGraph` proves
  $\mathrm{sab}(K_n) = n - 1$ for all $n \ge 3$, and
  `Papers.arxiv_2606_27120.sabotageNumber_completeGraph_of_two_le` proves
  $\mathrm{sab}(K_n) = \max(2, n - 1)$ for all $n \ge 2$.

### 2. Theorem `\label{thm:sierpinski}` and Proposition `\label{prp:generalized-sierpinski-bounds}` (Subsection 5.2, lines 727–757): $S_3^k$ ($k \ge 3$) and $S_p^2$ ($p \ge 4$)

- **Compiled statement**: Theorem `\label{thm:sierpinski}` (lines 730–739) asserts that
  $\mathrm{sab}(S_p^k) = p + 1$ whenever ($k = 2$ and $p \ge 4$) or ($k \ge 3$ and $p \ge 3$).
  The proof of Proposition `\label{prp:generalized-sierpinski-bounds}` (line 727) likewise cites
  $S_p^k$ for $k, p \ge 3$ as upper-bound sharpness examples.
- **Note**:
  1. **Case $p = 3, k \ge 3$**: In $S_3^k$, after Runner enters a $K_3$-copy $C$ along a linking
     edge to $v_1 \in C$, Blocker deletes the unique internal edge of $C$ opposite $v_1$ (between
     the two remaining vertices $w_1, w_2 \in C \setminus \{v_1\}$). Runner can then step to one of
     $w_1, w_2$, after which Blocker deletes its unique outgoing linking edge (if any); from that
     vertex no remaining edge leads to an unvisited vertex, so Runner is restricted to $3$ vertices
     total. Thus $\mathrm{sab}(S_3^k) = 3 \ne 4$ for every $k \ge 2$. (In the preprint's proof at
     lines 753–755, if Blocker deletes the linking edge incident with Runner's second vertex in
     $K = 0^{k-2}1K_3$ or cuts the internal edge of $K$ opposite the entry vertex, Runner cannot
     reach both remaining vertices of $K$ and also exit.)
  2. **Case $k = 2, p \ge 4$**: In $S_p^2$, every $K_p$-copy $C = iK_p$ contains the extreme vertex
     $ii$, which is incident with no linking edge, so at most $p - 1$ vertices of $C$ have outgoing
     linking edges. After Runner's first move (whether internal to $C$ or along a linking edge into
     $C$), the sum of visited vertices inside $C$ and remaining active linking edges out of $C$ is
     at most $p - 1$. Whenever Runner is inside $C$ and an active linking edge out of $C$ remains,
     Blocker deletes the linking edge at Runner's current vertex (if present) or any remaining
     active linking edge out of $C$; this prevents Runner from ever leaving $C$ while preserving
     the invariant $|\mathrm{vis} \cap C| + |L| \le p - 1$. Once all linking edges out of $C$ are
     removed, at least one vertex $z \in C$ remains unvisited, and Blocker protects $z$ on every
     subsequent turn inside $C$ by deleting the edge from Runner's current vertex to $z$. Hence
     Runner visits at most $(p - 1) + 1 = p$ vertices in total, giving $\mathrm{sab}(S_p^2) = p$ for
     all $p \ge 4$. (In the preprint's proof at lines 750–751, Blocker can delete an internal edge
     of $K = 0K_p$ or drain linking edges preemptively rather than waiting until Runner arrives at
     each linking vertex, preventing Runner from visiting all $p$ vertices of $K$ including $00$.)
- **Counterexample witnesses**:
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_three_three_ne_four`
    (`SierpinskiLoop.lean`) proves `sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph 3) ≠ 3 + 1`.
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_four_two_ne_five`
    (`Sierpinski.lean`) proves `sabotageNumber ((completeGraph (Fin 4)).sierpinskiGraph 2) ≠ 4 + 1`.
- **Adjusted formulations**:
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_three` proves
    $\mathrm{sab}(S_3^k) = 3$ for all $k \ge 2$.
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_two_ge_four` proves
    $\mathrm{sab}(S_p^2) = p$ for all $p \ge 4$.
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_ge_three_ge_four` proves
    $\mathrm{sab}(S_p^k) = p + 1$ for all $k \ge 3$ and $p \ge 4$ (also witnessing upper-bound
    sharpness in Proposition `\label{prp:generalized-sierpinski-bounds}`).
  - `Papers.arxiv_2606_27120.sabotageNumber_sierpinskiGraph_completeGraph` combines all cases
    into the sharp classification for every $k \ge 1, p \ge 1$:
    $$
    \mathrm{sab}(S_p^k) =
    \begin{cases}
      p - 1, & k = 1 \text{ and } p \ge 3, \\
      p, & p \le 2 \text{ or } k = 2 \text{ or } (k \ge 2 \text{ and } p = 3), \\
      p + 1, & k \ge 3 \text{ and } p \ge 4.
    \end{cases}
    $$

## Source & Attribution

- **Title**: *Maker-Breaker Sabotage Game*
- **Author(s)**: Marko Jakovac, Sandi Klavžar, Mirjana Mikalački, Andrej Taranenko
- **Copyright**: Copyright © 2026 Marko Jakovac, Sandi Klavžar, Mirjana Mikalački, Andrej Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27120 (`arXiv:2606.27120v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 14 numbered propositions, lemmas, theorems, and corollaries of `arXiv:2606.27120` (together
with the three inline TikZ graph constructions `fig:forbidden`, `fig:p2-4-subgraph`, and
`fig:subcubic`, and all sharpness claims) are formalized in `namespace Papers.arxiv_2606_27120`
using canonical `SimpleGraph` carriers from Mathlib, TauCeti, and PaperLib (`SierpinskiGraph`,
`CoTreeBridge`, `PendantPruning`, `RootedTree`). No external axioms or megatheorems are used.
Section 6 poses three open problems (not theorems), which are left open as in the paper. Two
statement discrepancies in the preprint are documented with counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Source section / results | Key declarations |
| --- | --- | --- |
| `Game.lean` | §1–2, Lemma `lem:subgraph` | `sabotageRunnerVal`, `sabotageBlockerVal`, `sabotageNumber`, `sabotageNumber_le_of_isContained`, `iso_sabotageNumber_eq` |
| `BasicClasses.lean` | §2, Prop. `prp:path-cycle-complete`, Cor. `cor:sab-versus-sab-minus` | `sabotageNumber_pathGraph`, `sabotageNumber_cycleGraph`, `sabotageNumber_completeGraph`, `sabotageNumber_completeGraph_of_two_le`, `sabotageNumber_eq_two_iff_iso_pathGraph_or_cycleGraph`, `lowerSabotageNumber`, `lowerSabotageNumber_le_sabotageNumber` |
| `TriangleFree.lean` | §2, Fig. `fig:forbidden`, Prop. `prp:delta=3-triangle-free` | `forbiddenSubgraph1`, `forbiddenSubgraph2`, `forbiddenSubgraph3`, `sabotageNumber_eq_three_iff_of_cliqueFree_three` |
| `Trees.lean` | §3, Thm. `thm:trees`, Prop. `prp:complete-graphs-lower` | `IsCompleteBinarySubtree`, `treeSabotageFormula`, `sabotageNumber_eq_of_isTree`, `lowerSabotageNumber_completeGraph` |
| `Unicyclic.lean` | §3, Thm. `thm:unicyclic` | `sabotageNumber_unicyclic_bounds`, `isUnicyclic_cycleGraph`, `unicyclicSharpGraph`, `isUnicyclic_unicyclicSharpGraph`, `sabotageNumber_unicyclicSharpGraph`, `lowerSabotageNumber_unicyclicSharpGraph` |
| `Subcubic.lean` | §4, Thm. `thm:subcubic`, Fig. `fig:p2-4-subgraph`, Fig. `fig:subcubic`, Prop. `prp:Gm` | `edgeGirth`, `maxEdgeGirth`, `sabotageNumber_le_maxEdgeGirth`, `sabotageNumber_pathGraph_two_boxProd_pathGraph`, `subcubicGadgetCycle`, `maxEdgeGirth_subcubicGadgetCycle_sub_sabotageNumber_ge` |
| `Bipartite.lean` | §5.1, Thm. `thm:complete_bipartite`, Thm. `thm:complete_bipartite_new`, Cor. `cor:complete_bipartite_both` | `sabotageNumber_completeBipartiteGraph_le_one`, `sabotageNumber_completeBipartiteGraph_two`, `sabotageNumber_completeBipartiteGraph_le_two`, `sabotageNumber_completeBipartiteGraph_le` |
| `SierpinskiBounds.lean` | §5.2, Prop. `prp:generalized-sierpinski-bounds` | `sameSierpinskiCopy`, `sierpinskiCopyEmb`, `sierpinskiCopyFinset`, `sabotageNumber_sierpinskiGraph_bounds`, `sabotageNumber_sierpinskiGraph_starGraph` |
| `SierpinskiLoop.lean` | §5.2, Thm. `thm:sierpinski` ($p \le 3$ and Runner loop) | `complete_clique_blockerVal_ge_sub_two`, `sabotageNumber_sierpinskiGraph_completeGraph_le_two`, `sabotageNumber_sierpinskiGraph_three`, `sabotageNumber_sierpinskiGraph_three_three_ne_four`, `sierpinski_clique_exit_runner_loop` |
| `Sierpinski.lean` | §5.2, Thm. `thm:sierpinski` ($p \ge 4$ and combined sharp formula) | `sabotageNumber_sierpinskiGraph_two_ge_four`, `sabotageNumber_sierpinskiGraph_four_two_ne_five`, `sabotageNumber_sierpinskiGraph_ge_three_ge_four`, `sabotageNumber_sierpinskiGraph_completeGraph` |

## Verification

Build and check under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_27120'
lake exe axioms --module 'Papers.arxiv_2606_27120'
```
