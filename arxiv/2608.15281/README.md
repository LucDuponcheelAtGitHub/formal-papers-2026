# A Ten-Vertex Counterexample to a Conjecture on Unstable Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prateek R. Srivastava, *A Ten-Vertex Counterexample to a Conjecture on
Unstable Graphs* (`arXiv:2608.15281`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Source & Attribution

- **Title**: *A Ten-Vertex Counterexample to a Conjecture on Unstable Graphs*
- **Author(s)**: Prateek R. Srivastava
- **Copyright**: Copyright © 2026 Prateek R. Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15281 (`arXiv:2608.15281v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate arguments, and the main theorem of `arXiv:2608.15281` are formalized
inside `namespace Papers.arxiv_2608_15281` on canonical `SimpleGraph` carriers (`SimpleGraph`,
`SimpleGraph.bipartiteDoubleCover`, `SimpleGraph.canonicalDoubleCoverAut`, `SimpleGraph.IsStable`,
`SimpleGraph.IsTwinFree`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsDoubleCoverPairAut`,
`SimpleGraph.cycleGraph`, and `SimpleGraph.SimpleCycle`) under standard Lean axioms:

- **Two-fold automorphisms and canonical double cover instability** (`Defs.lean`): equivalence
  between `G.IsDoubleCoverPairAut α β` and the open-neighborhood identity `β(N(v)) = N(α(v))`,
  and proof that any nontrivial two-fold automorphism (`α ≠ β`) induces an automorphism of
  `G.bipartiteDoubleCover` outside `G.canonicalDoubleCoverAut`, certifying `¬ G.IsStable`.
- **The ten-vertex graph on `Fin 10` and `{1, ..., 10}`** (`Defs.lean`): construction of
  `tenVertexGraph : SimpleGraph (Fin 10)` and its `1`-based counterpart
  `tenVertexGraphIcc : SimpleGraph (Finset.Icc (1 : ℕ) 10)` from the `11` edges
  `{12, 1 10, 24, 34, 36, 45, 57, 5 10, 6 10, 79, 8 10}`, their explicit graph isomorphism
  `tenVertexGraphIsoIcc`, the exact open neighborhood table `N(1), ..., N(10)`, and the
  transpositions `α = (1 6)` and `β = (2 3)`.
- **Nontrivial instability** (`Instability.lean`): pairwise distinctness of open neighborhoods
  (`tenVertexGraph.IsTwinFree`), connectedness (`tenVertexGraph.Connected`), nonbipartiteness via
  the `5`-cycle `1, 2, 4, 5, 10, 1`, ten-case verification of `β(N(v)) = N(α(v))`, and proof that
  `tenVertexGraph` and `tenVertexGraphIcc` are nontrivially unstable.
- **Complete simple-cycle enumeration** (`CycleEnumeration.lean`): elimination of leaves `8, 9` and
  pendant path `5, 7, 9`, decomposition of the remaining edges into three internally disjoint paths
  between `4` and `10` of lengths `3, 3, 2`, and proof that `tenVertexGraph.allSimpleCycles`
  consists of exactly three simple cycles of lengths `{5, 5, 6}`.
- **Main counterexample theorem** (`MainTheorem.lean`): odd-`k` case split (`k = 3`, `k = 5`, and
  odd `k ≥ 7`), proving that `tenVertexGraph` and `tenVertexGraphIcc` are connected and
  nontrivially unstable yet contain no odd-double cycle pair `(C_k, C_{2k})`
  (`tenVertexGraph_main`, `tenVertexGraph_main_cycleGraph`, `tenVertexGraphIcc_main`,
  `tenVertexGraphIcc_main_cycleGraph`), refuting Mizzi's cycle-pair assertion for nontrivially
  unstable graphs (`not_forall_isNontriviallyUnstable_hasOddCycleAndDouble`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_15281.lean` | Top-level umbrella module |
| `Papers/arxiv_2608_15281/Defs.lean` | Two-fold automorphism API, `IsNontriviallyUnstable`, `HasCycleOfLength`, `tenVertexGraph`, `tenVertexGraphIcc`, `tenVertexGraphIsoIcc`, neighborhood table, `alphaPerm`, `betaPerm` |
| `Papers/arxiv_2608_15281/Instability.lean` | Twin-freeness, connectedness, `5`-cycle nonbipartiteness, canonical double cover instability |
| `Papers/arxiv_2608_15281/CycleEnumeration.lean` | Pendant pruning, theta-graph paths of lengths `3, 3, 2`, complete simple-cycle enumeration `{5, 5, 6}` |
| `Papers/arxiv_2608_15281/MainTheorem.lean` | Cycle-length characterization, odd-`k` case split, main theorem, and refutation of Mizzi's cycle-pair assertion |
| `## Formalization Notes` | Formalization notes and source discrepancies (`None.`) |
