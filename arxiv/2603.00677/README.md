# Graph Multivector Persistence: A Unified Framework for Dynamic Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Donald Woukeng, *Graph Multivector Persistence: A Unified Framework for
Dynamic Systems* (`arXiv:2603.00677v1`, submitted 2026-02-28).

## Formalization Notes

Source: Donald Woukeng, *Graph Multivector Persistence: A Unified Framework for Dynamic Systems*,
`arXiv:2603.00677v1` (`main.tex`).

All items below concern explicit statements in the compiled manuscript under its standing
assumptions and are accompanied by compiling counterexamples and sharp characterizations in
`Papers/arxiv_2603_00677/Errata.lean` under standard Lean axioms.

### 1. Combinatorial Characterization in Definition "Local closedness in graphs" (`main.tex`, lines 633–646)

- **Source statement**: After defining a subset $A \subseteq X_G$ of the graph incidence poset
  $(X_G, \le)$ to be locally closed when it is order-convex ($x, z \in A$ and $x \le y \le z$
  imply $y \in A$), lines 636–645 state that $A$ is locally closed if and only if:
  1. whenever an edge $(v_i, v_j) \in A$, its incident vertices $v_i, v_j$ also belong to $A$; and
  2. whenever $v_i \in A$ and an edge $e = (v_i, v_j)$ shares $v_i$ with another vertex
     $v_j \in A$, the edge $e$ also belongs to $A$.
- **Note**: Because the face order on $X_G = V \cup E$ has height at most $1$ (its only
  strict comparabilities are $v_i < e$ and $v_j < e$), no strict three-element chain
  $x < y < z$ exists in $X_G$. Consequently, every subset $A \subseteq X_G$ is order-convex and
  locally closed in the upper Alexandroff topology `Topology.upperSet (GraphPoset D)` (consistent
  with Proposition `prop:connected-implies-locallyclosed` on lines 1267–1315 and with Example 1 on
  line 1598, where the singleton edge $A_4 = \{e_{13}\}$ and vertex-edge pair
  $A_1 = \{v_1, e_{12}\}$ serve as locally closed multivectors). Neither itemized condition holds
  for general locally closed subsets:
  - On the three-vertex directed graph `upperTriangularDigraph (Fin 3)` of Example 1, both
    $A_4 = \{e_{13}\}$ and $A_1 = \{v_1, e_{12}\}$ are locally closed and order-convex, yet fail
    condition (1) (`exampleBlockA₄_locallyClosed_not_isEdgeEndpointClosed`,
    `exampleBlockA₁_locallyClosed_not_isEdgeEndpointClosed`).
  - On the same graph, the two-vertex set $\{v_1, v_2\}$ is closed, locally closed, and
    order-convex and satisfies condition (1), yet fails condition (2) because $e_{12} \notin
    \{v_1, v_2\}$ (`vertexPair_closed_not_isSharedEdgeClosed`,
    `not_forall_isLocallyClosed_iff_combinatorial`).
- **Sharp characterization in Lean**: Condition (1) (`IsEdgeEndpointClosed`) characterizes
  **closed** subsets of `Topology.upperSet (GraphPoset D)`
  (`isClosed_upperSet_graphPoset_iff_isEdgeEndpointClosed`, matching lines 626–627 of `main.tex`),
  while local closedness and order-convexity hold for every subset $A \subseteq X_G$
  (`isLocallyClosed_and_ordConnected_graphPoset`).

### 2. Outgoing Arrow from $A_4$ in Figure 1 (`\label{fig:Mgraph-example}`, `main.tex`, line 1705 vs. lines 1640–1646)

- **Source statement**: In Example 1, lines 1627–1646 compute
  $\mathrm{mo}(A_4) = \{v_1, v_3\}$ for $A_4 = \{e_{13}\}$ and list the four Conley–Morse directed
  edges determined by $\mathrm{mo}(A_i) \cap A_j \neq \varnothing$ as
  $A_1 \to A_2$, $A_2 \to A_3$, $A_4 \to A_1$, and $A_4 \to A_3$. In Figure 1, whose caption (line 1712) states that edges are drawn whenever
  $\mathrm{mo}(A_i) \cap A_j \neq \varnothing$, line 1705 of the TikZ figure draws `(A4) -> (A2)`
  in place of `(A4) -> (A3)`.
- **Discrepancy and verification in Lean**: Since $A_2 = \{v_2, e_{23}\}$ and $A_3 = \{v_3\}$, we
  have $\mathrm{mo}(A_4) \cap A_2 = \{v_1, v_3\} \cap \{v_2, e_{23}\} = \varnothing$ whereas
  $\mathrm{mo}(A_4) \cap A_3 = \{v_3\}$. The theorems
  `posetMouth_exampleBlockA₄_inter_exampleBlockA₂`,
  `posetMouth_exampleBlockA₄_inter_exampleBlockA₃`, and `conleyMorseGraph_example_A₄_targets` in
  `Errata.lean` (together with `conleyMorseGraph_example_adj_iff` in `ExampleConstruction.lean`)
  confirm the main-text edge list $\{A_1 \to A_2,\ A_2 \to A_3,\ A_4 \to A_1,\ A_4 \to A_3\}$.

## Source & Attribution

- **Title**: *Graph Multivector Persistence: A Unified Framework for Dynamic Systems*
- **Author(s)**: Donald Woukeng
- **Copyright**: Copyright © 2026 Donald Woukeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00677 (`arXiv:2603.00677v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_00677.lean` and
  `Papers/arxiv_2603_00677/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2603.00677v1`,
  translating and formalizing its mathematical definitions, constructions, examples, and proofs in
  Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2603_00677` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
open-conjecture or preprint hypotheses.

Every definition, theorem, proposition, lemma, corollary, algorithm, mathematical remark, and
worked example from Sections 2–4 of `arXiv:2603.00677v1` is formalized on shared upstream
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph`, `SimpleGraph`, `Finpartition`,
`Topology.upperSet`, `ChainComplex (ModuleCat R) ℕ`, `Matrix.Norms.Elementwise`, and
`AlgebraicTopology.IsDiagBottleneckMatched` / `offDiagMultiset`). Two minor statement discrepancies
in the source (`main.tex` lines 633–646 and Figure 1 line 1705) are documented with compiling
counterexamples and sharp characterizations in `## Formalization Notes` and `Errata.lean`.

## Module Map

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| `PosetTopology.lean` | Poset closure $\mathrm{cl}(A)$ and mouth $\mathrm{mo}(A)$, upper Alexandroff topology, local closedness $\leftrightarrow$ `OrdConnected`, and finite $T_0$ duality (`thm:finite_top`). | §2.1.1 (lines 398–438) |
| `ConleyHomology.lean` | Order-complex relative chains $C_*(Z, Y; R)$, short exact sequence, relative homology, Conley index $CH_k(M)$, Conley Betti numbers $\beta_k$, and motif Betti evaluations. | §2.1.1–2.1.2, §3.4 (lines 486, 562–570, 1666–1688) |
| `MultivectorField.lean` | Combinatorial multivector fields, $\Pi_{\mathcal{V}}$, $M$-graph, Conley–Morse digraph, SCC Morse partition, local closedness of Morse sets, and coarsening monotonicity (`prop:morse-coarsening`). | §2.1.1–2.1.2, §2.4 (lines 440–458, 518–555, 768–810) |
| `PosetDynamics.lean` | Regular/critical multivectors, partial/full/essential solutions, $\mathrm{Inv}(A)$, isolating sets, $\mathcal{V}$-hull, $\alpha/\omega$-limit sets, dynamical Morse decompositions, and the SCC dual bridge. | §2.1.1–2.1.2 (lines 462–555) |
| `GraphPoset.lean` | Graph incidence poset $X_G = V \cup E$, graph multivector fields, trivial existence (`prop:existence`), block coarsening (`prop:coarsening-lc-fixed`), graph inclusion (`def:graph-inclusion`), local closedness (`prop:connected-implies-locallyclosed`), and degree-$>1$ Conley vanishing (`prop:homology-lc`). | §2.2–2.4, §3.1, §3.4 (lines 608–767, 849–862, 1267–1315, 1490–1502) |
| `ThresholdMultivector.lean` | Upper-triangular complete digraph, thresholded relation matrix $w_\lambda$, active merge graph, iterative Algorithm 1 (`alg:graph-multivector-field`), connectedness (`rem:multivectors-connected`), termination (`prop:termination-lc-final`), filtration monotonicity (`prop:filtration-monotonic`), and critical values (`prop:critical-lc`). | §3.1–3.4 (lines 864–1486) |
| `ExampleConstruction.lean` | Full verification of Example 1 (`ex:construction`) at $\lambda = 3/5$ on $V = \mathrm{Fin}\,3$: threshold matrix, blocks $A_1, \dots, A_4$, mouths, Conley–Morse edges, singleton SCCs, and all 8 Conley Betti numbers. | §3.4 (lines 1534–1718) |
| `BottleneckMetric.lean` | Diagonal-padded planar $L^\infty$ bottleneck distance `diagBottleneckDist`, pseudometric laws, off-diagonal multiset zero-distance theorem, and self-indexed / label-fibered matching bounds. | §4.2.1, §4.2.3 (lines 2023–2037, 2174–2298) |
| `ExtendedBottleneck.lean` | Elementwise relation-matrix supremum distance `relMatrixSupDist` (`‖W - W'‖`) and extended bottleneck matching `IsExtendedBottleneckMatched` across finite bars and $\pm\infty$ rays. | §4.2.1, §4.2.3 (lines 2011–2037, 2174–2298) |
| `IntervalSandwich.lean` | Order-convex interval and semi-infinite ray $\varepsilon$-sandwich theorems on $\mathbb{R}$ and `intervalPoint` bottleneck bounds. | §4.2.3 (lines 2188–2298) |
| `MorsePersistence.lean` | Parameterized Morse births/deaths (`birth-death`), active lifespan intervals $[d, b)$, Morse and Conley-enriched persistence diagrams, finiteness and critical-value localization (`prop:finite-diagram`), filtration stability (`lem:filtration_stability`), and Morse refinement (`lem:morse_refinement`). | §4.1–4.2.2 (lines 1807–2172) |
| `DiagramStability.lean` | Bottleneck stability of finite, windowed, and extended Morse persistence diagrams (`thm:diagram_stability`), Conley-enriched stability (`cor:conley_stability`), and a $3 \times 3$ sharpness witness. | §4.2.3 (lines 2174–2331) |
| `Errata.lean` | Compiling counterexamples and sharp characterizations for Definition "Local closedness in graphs" and the Figure 1 arrow $A_4 \to A_3$ vs. $A_4 \to A_2$. | §2.2, §3.4 (lines 633–646, 1640–1716) |
