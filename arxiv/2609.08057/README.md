# Chains and unique transitive orientations of prime graphs (`arXiv:2609.08057`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Chains and unique transitive orientations of prime graphs* (`arXiv:2609.08057`, compiled TeX in `Gallai-chains.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external postulates.

## Source & Attribution

- **Title**: *Chains and unique transitive orientations of prime graphs*
- **Author(s)**: Robert Brignall, Sean Mandrick, and Vincent Vatter
- **Copyright / Dedication**: Public domain dedication under CC0 1.0 Universal (no copyright notice is claimed in `Gallai-chains.tex`).
- **Source**: [https://arxiv.org/abs/2609.08057](https://arxiv.org/abs/2609.08057) (`arXiv:2609.08057v1`, submitted 2026-09-07, updated 2026-09-09; `Gallai-chains.tex`).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of CC0 1.0 Universal ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), the source work is offered as-is and as-available without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_08057.lean`, `Papers/arxiv_2609_08057/Chains.lean`, `Papers/arxiv_2609_08057/Gallai.lean`) together with `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its definitions, propositions, lemmas, theorem statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors (Robert Brignall, Sean Mandrick, and Vincent Vatter) is implied.

## Scope & Generality

The formalization covers 100% of the compiled mathematical content of `Gallai-chains.tex` (`sec:intro`, `sec:chains`, and `sec:the_proof`), built atop canonical `SimpleGraph` / `Digraph` representations in `Mathlib` and reusable graph-decomposition and forcing modules in `PaperLib.Combinatorics.StructuralDecomposition.Modular` and `PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation`.

Although the source paper imposes the standing assumption that all graphs are finite and nonempty, the Lean proofs of chains (`IsChain`), the Chudnovsky–Kim–Oum–Seymour chain characterization (`prop:chains-exist`), the edge-class propagation lemmas (`lemma:p1p2_pspm_same_edge_class`, `lemma:final`), and Gallai's theorem (`thm:gallai`) hold for arbitrary (possibly infinite) simple graphs `G : SimpleGraph V`. Finite specializations (`IsPrimeGraph.fintype_card_transitiveOrientation_le_two`, `edgeless_isPrimeGraph_iff_fintype_card`) and the `[Nonempty V]` hypothesis for the edgeless prime-graph classification (`edgeless_isPrimeGraph_iff`, where the empty-vertex graph would otherwise be vacuously prime) are stated explicitly alongside the general theorems.

## Module & Section Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2609_08057`.

| Paper Section / Result | Label | Lean Module & Declarations |
|:--- |:--- |:--- |
| Root umbrella | — | `Papers/arxiv_2609_08057.lean` (`Papers.arxiv_2609_08057`) |
| Sec. 1: Agreement & disagreement on vertex subsets | `sec:intro` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.AgreesOn`, `Papers.arxiv_2609_08057.DisagreesOn`, `Papers.arxiv_2609_08057.isModule_iff_forall_agreesOn` |
| Sec. 1: Modules, trivial modules, prime graphs | `sec:intro` | `PaperLib/Combinatorics/StructuralDecomposition/Modular.lean`: `SimpleGraph.IsModule`, `SimpleGraph.IsTrivialModule`, `SimpleGraph.IsPrimeGraph` |
| Sec. 1: Transitive orientations, $P_3$-forcing, edge classes | `sec:intro` | `PaperLib/Combinatorics/SimpleGraph/TransitiveOrientation.lean`: `Digraph.IsTransitive`, `Digraph.IsTransitiveOrientationOf`, `SimpleGraph.TransitiveOrientation`, `SimpleGraph.ForcingAdj`, `SimpleGraph.SameEdgeClass`, `SimpleGraph.EdgeClass` |
| Sec. 1: Gallai's theorem (`thm:gallai`) | `thm:gallai` | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.IsPrimeGraph.sameEdgeClass`, `IsPrimeGraph.isTransitiveOrientationOf_eq_or_eq_reverse`, `IsPrimeGraph.transitiveOrientation_eq_or_eq_reverse`, `IsPrimeGraph.card_transitiveOrientation_le_two`, `IsPrimeGraph.fintype_card_transitiveOrientation_le_two` |
| Sec. 1: Edgeless & non-edgeless prime-graph classification | `sec:intro` | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff`, `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff_fintype_card`, `Papers.arxiv_2609_08057.card_transitiveOrientation_bot`, `Papers.arxiv_2609_08057.IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot`, `Papers.arxiv_2609_08057.IsPrimeGraph.isEmpty_or_card_eq_two_of_not_iso` |
| Sec. 2: Chains, pendant & co-pendant indices | `sec:chains` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.IsPendantAt`, `Papers.arxiv_2609_08057.IsCoPendantAt`, `Papers.arxiv_2609_08057.IsChain`, `Papers.arxiv_2609_08057.IsChain.disagreesOn_prefix`, `Papers.arxiv_2609_08057.IsChain.take`, `Papers.arxiv_2609_08057.IsChain.concat_of_agreesOn_init` |
| Prop. 2.1: Swapping first two elements of a chain | `prop:chains-swap-first-two-elements` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.isChain_swap_first_two`, `Papers.arxiv_2609_08057.isChain_swap_first_two_iff` |
| Prop. 2.2: Chains in the complement graph | `prop:chains-in-complement` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.IsChain.compl`, `Papers.arxiv_2609_08057.isChain_compl_iff` |
| Prop. 2.3: Connectedness or $P_1 \cup P_{m-1}$ dichotomy | `prop:disconnected_chains` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.IsChain.connected_or_iso_sum_pathGraph`, `Papers.arxiv_2609_08057.IsChain.connected_or_isolated` |
| Prop. 2.4: Chain characterization of prime graphs | `prop:chains-exist` | `Papers/arxiv_2609_08057/Chains.lean`: `Papers.arxiv_2609_08057.isPrimeGraph_iff_forall_exists_chain` |
| Lemma 3.1: Last adjacent step edge class along a chain | `lemma:p1p2_pspm_same_edge_class` | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.exists_isGreatest_adjIndex_of_isChain`, `Papers.arxiv_2609_08057.sameEdgeClass_lastAdj_getLast_of_isChain` |
| Lemma 3.2: Triangle edge class at chain end | `lemma:final` | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.sameEdgeClass_triangle_of_isChain` |
| Sec. 3: Connectedness of prime graphs on $\ge 3$ vertices | `sec:the_proof` | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.not_isPrimeGraph_of_not_connected_of_three_distinct`, `Papers.arxiv_2609_08057.IsPrimeGraph.connected_of_three_distinct`, `Papers.arxiv_2609_08057.IsPrimeGraph.connected_of_three_le_card`, `Papers.arxiv_2609_08057.IsPrimeGraph.sameEdgeClass_of_adj_adj` |
| Concrete prime-graph witnesses | — | `Papers/arxiv_2609_08057/Gallai.lean`: `Papers.arxiv_2609_08057.witness_k1_prime_unique`, `Papers.arxiv_2609_08057.witness_k2_bar_prime_unique`, `Papers.arxiv_2609_08057.witness_k2_prime_two`, `Papers.arxiv_2609_08057.witness_p4_prime_two`, `Papers.arxiv_2609_08057.witness_c5_prime_none` |
