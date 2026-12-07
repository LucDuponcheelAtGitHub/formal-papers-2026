# Computing Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph (`arXiv:2605.13074`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, structural equivalences, reduction theorems,
and linear-time Word-RAM algorithms in `arXiv:2605.13074` (compiled TeX title: *The Power of Graph
Doubling: Computing Ultrabubbles in a Bidirected Graph by Reducing to Weak Superbubbles*) by
Sebastian Schmidt, Juha Harviainen, Corentin Moumard, Aleksandr Politov, Francisco Sena, and
Alexandru I. Tomescu. All theorems—including the cited linear-time weak superbubble algorithm of
Gärtner et al. (`lem:linear-superbubbles`) and the final `O(n + m)` ultrabubble enumeration
theorem—are proved completely and unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computing Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph*
- **Author(s)**: Sebastian Schmidt, Juha Harviainen, Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu
- **Copyright**: Copyright © 2026 Sebastian Schmidt, Juha Harviainen, Corentin Moumard, Aleksandr Politov, Francisco Sena and Alexandru Ioan Tomescu
- **Source**: https://arxiv.org/abs/2605.13074 (`arXiv:2605.13074`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Modules

All declarations live in `namespace Papers.arxiv_2605_13074`, exported via
`Papers/arxiv-2605.13074.lean`:

- **`Papers/arxiv-2605.13074/Defs.lean`**: Orientation signs (`Sign`), signed nodes (`SignedNode`),
  directed walks/cycles/tips on Mathlib `Digraph` and `CslibFrontier` `Digraph.IsDipath`,
  bidirected graphs (`BidirectedGraph`), sign-alternating walks/paths/cycloids, node splitting
  (`BidirectedGraph.splitPair`), the double covering digraph (`BidirectedGraph.double`), and
  Lemma `lem:connectivity`.
- **`Papers/arxiv-2605.13074/Ultrabubbles.lean`**: Paten–Sena splitting-based ultrabubbles
  (`def:ultrabubble-complex`), simplified path-based ultrabubbles (`def:ultrabubble`), component
  and definition equivalences (`lem:ultrabubble-component`, `thm:ultrabubble-definition-equivalence`),
  the reachability counterexample (`not_ultrabubble_equiv_literal`), and a non-degenerate 4-vertex
  diamond witness (`ultrabubble_diamond_witness`).
- **`Papers/arxiv-2605.13074/WeakSuperbubbles.lean`**: Gärtner et al.'s original
  (`def:superbubble-original`), less redundant (`def:superbubble-complex`), and simplified
  (`def:superbubble`) weak superbubble definitions, equivalence of definitions (`lem:acyclicity`,
  `lem:superbubble-component`, `thm:superbubble-definition-equivalence`), entrance/exit uniqueness,
  the reachability counterexample (`not_weakSuperbubble_equiv_literal`), and a 4-vertex diamond
  back-arc witness (`weakSuperbubble_diamond_with_backArc_witness`).
- **`Papers/arxiv-2605.13074/Reduction.lean`**: Skew-symmetry of `G.double`, sign-disjointness of
  minimal weak superbubble components (`double_weakSuperbubble_disjoint_flip`), Theorem
  `thm:equivalence` under both simplified and original definitions, and the canonical filtering
  and sign-flip translation bijection (`ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble`).
- **`Papers/arxiv-2605.13074/MemUtils.lean`**: Shared Word-RAM (`Cslib.WordRAM`) array operations
  (`fillRange`, `copyRange`, `prefixSum`, `buildCSRFromPairs`) and `exists_standard_list_program`.
- **`Papers/arxiv-2605.13074/DoublingRAM.lean`**: Concrete bidirected graph instances
  (`BidirectedInstance`), Observation `obs:doubling` (`exists_double_program`), exact isomorphism
  between `toDigraph G.doubleGraph` and `G.toBidirectedGraph.double`, and linear-time pair
  filtering/translation (`filterTranslateProg`).
- **`Papers/arxiv-2605.13074/LinearSuperbubbles.lean`** (with submodules in
  `Papers/arxiv-2605.13074/LinearSuperbubbles/`): Self-contained `O(|V| + |E|)` Word-RAM algorithm
  proving Lemma `lem:linear-superbubbles` (`exists_weakSuperbubbles_program`):
  - *Engine 1 (DAGs)*: `DAGSpec`, `DFSProg`, `DAGOrderProg`, `DAGBoundsProg`, `DAGProg` —
    topological ordering and interval stack scan in `O(n + m)`.
  - *Engine 2 (SCC condensation & non-isolated SCCs)*: `SCCSpec`, `KosarajuPasses`, `KosarajuProg`,
    `CrossSCCSteps`, `CrossSCCProg`, `SCCExtractSteps`, `SCCExtractProg`, `SungSpec`,
    `SungCorrectness`, `SungSteps`, `SungDecodeSteps`, `SungProg`, `SCCLoopProg` — Kosaraju SCC
    decomposition, cross-SCC DAG condensation, Sung's cut-vertex DAG transformation, and the
    per-SCC dispatch loop in `O(n + m)`.
  - *Engine 3 (Isolated SCCs)*: `FeedbackArcSpec`, `FeedbackArcPure`, `FeedbackArcCycleSteps`,
    `FeedbackArcDPSteps`, `FeedbackArcSweepSteps`, `FeedbackArcKahnSteps`, `FeedbackArcProg`, `ThreeECCSpec`, `TsinSpec`,
    `TsinStep`, `TsinCorrectness`, `UndirIncProg`, `UndirDFSPure`, `UndirDFSProg`,
    `ThreeECCListSteps`, `ThreeECCAbsorbSteps`, `ThreeECCFoldSteps`, `ThreeECCLoop`,
    `ThreeECCProg`, `SplitCactusSpec`, `LocalShortcutSpec`, `IsolatedSCCBase`, `IsolatedSCCSpec`,
    `IsolatedSCCSteps`, `IsolatedSCCCactusSteps`, `IsolatedSCCBucketSteps`,
    `IsolatedSCCLocalSteps`, `IsolatedSCCLoop`, `IsolatedSCCPhases`, `IsolatedSCCSolvePhase`,
    `IsolatedSCCProg` — finding a non-interior witness vertex in any isolated nontrivial SCC in
    `O(|C| + |E(C)|)` via feedback-arc splitting, Tsin's linear-time 3-edge-connected component
    decomposition, and cactus-tree shortcutting.
- **`Papers/arxiv-2605.13074/LinearUltrabubbles.lean`**: Composes graph doubling, linear-time weak
  superbubble enumeration, and filtering/sign-flip translation to prove the Main Theorem
  (`exists_ultrabubbles_program` and `exists_ultrabubbles_program_original`, `main.tex:709-719`).

## Source-to-Lean Correspondence

| Compiled item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_13074` | Module |
| :--- | :--- | :--- |
| Lemma `lem:connectivity` (`L316-320`, `L735-748`) | `BidirectedGraph.isWalk_iff_double_isWalk` | `Defs.lean` |
| Observation `obs:doubling` (`L322-325`) | `exists_double_program`, `BidirectedInstance.doubleGraph_adj_iff` | `DoublingRAM.lean` |
| Definition `def:ultrabubble-complex` (`L362-377`) | `IsSeparableComplex`, `ultrabubbleComponentComplex`, `IsUltrabubbleComplex` | `Ultrabubbles.lean` |
| Definition `def:ultrabubble` (`L392-405`) | `ultrabubbleComponent`, `IsUltrabubbleSimplifiedLiteral`, `IsUltrabubbleSimplified` | `Ultrabubbles.lean` |
| Lemma `lem:ultrabubble-component` (`L410-442`) | `ultrabubbleComponentComplex_eq_ultrabubbleComponent` | `Ultrabubbles.lean` |
| Theorem `thm:ultrabubble-definition-equivalence` (`L444-499`) | `isUltrabubbleComplex_iff_isUltrabubbleSimplified`, `not_ultrabubble_equiv_literal` | `Ultrabubbles.lean` |
| Definition `def:superbubble-original` (`L508-521`) | `reachAvoiding`, `reachesAvoiding`, `IsWeakSuperbubbleOriginalWith`, `IsWeakSuperbubbleOriginal` | `WeakSuperbubbles.lean` |
| Definition `def:superbubble-complex` (`L526-539`) | `IsWeakSuperbubbleComplexWith`, `IsWeakSuperbubbleComplex` | `WeakSuperbubbles.lean` |
| Lemma `lemequivalencelessredundant` (`L543-548`, `L750-764`) | `isWeakSuperbubbleOriginal_iff_complex` | `WeakSuperbubbles.lean` |
| Definition `def:superbubble` (`L553-565`) | `weakSuperbubbleComponent`, `IsWeakSuperbubbleSimplifiedLiteral`, `IsWeakSuperbubbleSimplified` | `WeakSuperbubbles.lean` |
| Lemma `lem:acyclicity` (`L571-575`, `L766-794`) | `isAcyclic_induced_deleteArc` | `WeakSuperbubbles.lean` |
| Lemma `lem:superbubble-component` (`L582-609`) | `induced_deleteArc_eq_weakSuperbubbleComponent` | `WeakSuperbubbles.lean` |
| Theorem `thm:superbubble-definition-equivalence` (`L611-681`) | `isWeakSuperbubbleComplex_iff_simplified`, `not_weakSuperbubble_equiv_literal` | `WeakSuperbubbles.lean` |
| Theorem `thm:equivalence` (`L695-699`, `L796-858`) | `isUltrabubbleSimplified_iff_double_weakSuperbubble`, `isUltrabubbleComplex_iff_double_weakSuperbubbleOriginal` | `Reduction.lean` |
| Lemma `lem:linear-superbubbles` (`L704-707`) | `exists_weakSuperbubbles_program` | `LinearSuperbubbles.lean` |
| Main Theorem (`L709-719`) | `exists_ultrabubbles_program`, `exists_ultrabubbles_program_original` | `LinearUltrabubbles.lean` |

## Formalization Notes

1. **Implicit reachability condition in the simplified ultrabubble definition (`def:ultrabubble`,
   `main.tex:392-405`, `arXiv:2605.13074`):**
   In the literal text of `def:ultrabubble`, the simplified ultrabubble component `B` is defined as
   the union of `{u, v}` and all bidirected paths between `uα` and `v\hat{β}`, and conditions
   (a)–(c) require separability, acyclicity, and minimality without explicitly stating that at
   least one bidirected path between `uα` and `v\hat{β}` exists. Without this reachability
   condition, a pair `{uα, vβ}` with no `uα`–`v\hat{β}` path has edgeless component `V(B) = {u, v}`
   and can satisfy literal `def:ultrabubble` while failing `def:ultrabubble-complex` (whose
   condition (a) requires `u` and `v` to lie in the same connected component after splitting).
   - **Witness:** `Papers.arxiv_2605_13074.not_ultrabubble_equiv_literal`
     (`Papers/arxiv-2605.13074/Ultrabubbles.lean`) exhibits a connected 3-vertex bidirected graph
     (`disconnectedPairCounterexampleGraph`, edges `{0-, 2+}` and `{2-, 1+}`) where `{0+, 1-}`
     satisfies `IsUltrabubbleSimplifiedLiteral` yet fails `IsUltrabubbleComplex`.
   - **Clarified definition & full downstream proofs:** `IsUltrabubbleSimplified` adds the natural
     reachability requirement `∃ p, G.IsPath ua vb.flip p` (explicitly present in
     `def:ultrabubble-complex`). Under this clarified definition, both `lem:ultrabubble-component`
     (`ultrabubbleComponentComplex_eq_ultrabubbleComponent`) and
     `thm:ultrabubble-definition-equivalence` (`isUltrabubbleComplex_iff_isUltrabubbleSimplified`)
     as well as `thm:equivalence` and the linear-time enumeration theorem hold in full.

2. **Implicit reachability condition in the simplified weak superbubble definition
   (`def:superbubble`, `main.tex:553-565`, `arXiv:2605.13074`):**
   Analogously, the literal text of `def:superbubble` defines `B` as the union of `{u, v}` and all
   simple directed `u`–`v` paths, and states separability, acyclicity, and minimality without
   explicitly requiring existence of a `u`–`v` path. In the proof of
   `thm:superbubble-definition-equivalence` (`main.tex:669-672`), the paper treats reachability of
   `v` from `u` as given.
   - **Witness:** `Papers.arxiv_2605_13074.not_weakSuperbubble_equiv_literal`
     (`Papers/arxiv-2605.13074/WeakSuperbubbles.lean`) exhibits the connected 2-vertex digraph
     `({0, 1}, {(1, 0)})` (`reverseArcCounterexampleDigraph`), where `(0, 1)` satisfies
     `IsWeakSuperbubbleSimplifiedLiteral` yet fails `IsWeakSuperbubbleComplex` (and
     `IsWeakSuperbubbleOriginal`).
   - **Clarified definition & full downstream proofs:** `IsWeakSuperbubbleSimplified` includes the
     explicit reachability condition `∃ p, G.IsDipath u v p`, under which
     `isWeakSuperbubbleComplex_iff_simplified`, `thm:equivalence`, `exists_weakSuperbubbles_program`,
     and `exists_ultrabubbles_program` all hold unconditionally.

3. **Word-RAM computational model (`obs:doubling`, `lem:linear-superbubbles`, `main.tex:709-719`):**
   All three linear-time algorithmic claims are formalized on the uniform, width-blind, rand-free
   standard-basis Word-RAM model (`Cslib.WordRAM.Program .standard r`, `ExecutesList`) from `Cslib`
   and `CslibFrontier`, with linear word-width envelopes (`doubleWordBound`,
   `weakSuperbubblesWordBound`, `ultrabubblesWordBound`) ensuring every address and index fits in a
   machine word (`Fits w _`, corresponding to the standard `w = Ω(log(n + m))` Word-RAM assumption).
   Because `lem:linear-superbubbles` (`gärtner-revisited`, Corollary 7) is proved completely from
   first principles inside `Papers/arxiv-2605.13074/LinearSuperbubbles/`, the entire formalization
   depends only on standard Lean axioms.
