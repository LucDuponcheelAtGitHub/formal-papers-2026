# Two Types of Cards in the Kelly–Ulam Conjecture (`arXiv:2611.13728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Max Zinchenko, *Two Types of Cards in Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`).

## Scope

This is a full formalization of every definition, lemma, proposition, theorem, and corollary in Sections 1.2–9 of `arXiv:2611.13728v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), culminating in:

```lean
Papers.arxiv_2611_13728.reconstructible_of_cardTypeCount_eq_two
  {V : Type*} [Fintype V] {G H : SimpleGraph V}
  (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2) (hsim : SameDeck G H) :
  Nonempty (G ≃g H)
```

All results are stated on Mathlib's `SimpleGraph`, `SimpleGraph.Iso` (`≃g`), `SimpleGraph.Embedding` (`↪g`), `SimpleGraph.adjMatrix`, `Matrix`, and `PaperLib`'s `SimpleGraph.IsModule` (`PaperLib/Combinatorics/StructuralDecomposition/Modular.lean`). Sections 7–9 are parameterized explicitly by `ce.theta ≤ 0` and combined unconditionally via complement duality (`ce.compl_theta`) in `no_counterexample` and the Main Theorem.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| §1.2 Preliminaries, §2 Reducing to main case (`l2.1`–`l2.5`, `p2.3`) | `Papers/arxiv_2611_13728/Reduction.lean` | `card`, `SameDeck`, `cardTypeCount`, `kelly_card_edgeFinset_eq`, `iso_of_sameDeck_of_card_degree_const`, `reduction_of_counterexample`, `card_iso_of_same_degree`, `sameDeck_parameters`, `Counterexample`, `Counterexample.compl` |
| §3 Card extensions, §4 Two extensions (`l3.1`–`c3.5`, `l4.1`–`c4.5`) | `Papers/arxiv_2611_13728/Extensions.lean` | `deckClass`, `cardExtensions`, `chiVec`, `zVec`, `kCount`, `adjMatrix_mulVec_chiVec`, `exists_unique_alt_extension`, `Counterexample.alt`, `alt_iso_H`, `aut_transitive_low`, `aut_transitive_high`, `zVec_alt_map` |
| §6.1 Module decomposition & §9.2 Regular cards (`l6.1`–`t6.4`, `l9.2`) | `Papers/arxiv_2611_13728/Modules.lean` | `embCount`, `embInCount`, `outCount`, `embCount_eq_of_sameDeck`, `embCount_eq_sum_embInCount_mul_outCount`, `isModule_and_outCount_eq`, `embInCount_eq_of_sameDeck_of_isModule`, `iso_of_sameDeck_of_isModule`, `card_iso_of_regular_of_cards_iso` |
| §5 Main identities (`l5.1`–`p5.3`) | `Papers/arxiv_2611_13728/Identities.lean` | `Counterexample.S0`, `R0`, `R1`, `S1`, `R0Mat`, `R1Mat`, `D0Mat`–`D3Mat`, `E0Mat`, `E1Mat`, `lemma5_1_b_mat`, `lemma5_2`, `prop5_3_a`, `prop5_3_b` |
| §6.2 Switching graph, §7 Eigenvalue `θ` (`l6.5`–`t6.8`, `l7.1`–`t7.2`) | `Papers/arxiv_2611_13728/Switching.lean` | `lemma6_5`, `lemma6_6_a`, `lemma6_6_b`, `Counterexample.switchingGraph`, `lemma6_7`, `switchingGraph_connected`, `lemma7_1`, `theta_not_eigenvalue` |
| §8 `R₁` connectivity, §9 Contradiction, Main Theorem (`l8.1`–`t9.1`) | `Papers/arxiv_2611_13728/Contradiction.lean` | `lemma8_1`, `Counterexample.R1Graph`, `R1Graph_connected`, `Counterexample.R0Graph`, `exists_S0_mem_of_R0Component`, `D2Mat_eq_zero_and_D3Mat_eq_zero`, `Counterexample.augmentedGraph`, `no_counterexample`, `reconstructible_of_cardTypeCount_eq_two` |

## Source & Attribution

- **Title**: *Two Types of Cards in Kelly-Ulam Conjecture*
- **Author(s)**: Max Zinchenko
- **Copyright**: Copyright © 2026 Max Zinchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.13728 (`arXiv:2611.13728v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
