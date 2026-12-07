# The Markov Accessibility Topology and its Probabilistic Structure (`arXiv:2610.10591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lourival Lima and Jorge Vielma, *The Markov Accessibility Topology and its Probabilistic Structure* (`arXiv:2610.10591v1`).

## Formalization Notes

The following discrepancies were identified while formalizing Lourival Lima and Jorge Vielma, *The Markov Accessibility Topology and its Probabilistic Structure* (`arXiv:2610.10591v1`).

### 1. Specialization Preorder Formula for Singleton Closures (Section 2.2, Proposition 2.9)

- **Source location (`arXiv:2610.10591v1`)**: Section 2.2 (*Alexandroff spaces*), Definition 2.8 and Proposition 2.9 (`main.tex`, lines 269–283).
- **Note**: Definition 2.8 defines the specialization preorder on an Alexandroff space $(X, \tau)$ by
  $$x \le_\tau y \iff \forall U \in \tau,\ (x \in U \implies y \in U),$$
  equivalently $U_y \subseteq U_x$ where $U_x$ is the minimal open neighborhood of $x$. Under this convention, $y \in \overline{\{x\}}$ holds iff every open set containing $y$ meets $\{x\}$ (i.e. contains $x$), which is $y \le_\tau x$, so $\overline{\{x\}} = \{y \in X : y \le_\tau x\}$, whereas $\{y \in X : x \le_\tau y\} = U_x$. Proposition 2.9 states $\overline{\{x\}} = \{y \in X : x \le_\tau y\}$, reversing the inequality. (In Section 3, Theorem 3.5 correctly identifies closed sets as upward-closed / absorbing sets under reachability, matching $\overline{\{x\}} = \{y \in X : y \le_\tau x\}$.)
- **Formal counterexample**: `Papers.arxiv_2610_10591.not_closure_singleton_eq_specLe_setOf` in [`AlexandroffPrelims.lean`](Papers/arxiv_2610_10591/AlexandroffPrelims.lean) exhibits the two-point Alexandroff space `Fin 2` with topology `Topology.lowerSet` where `0 ≤ 1`, for which $\overline{\{0\}} = \{0, 1\}$ while $\{y : 0 \le_\tau y\} = \{0\}$.
- **Formalized statement**: `Papers.arxiv_2610_10591.closure_singleton_eq_specLe_setOf` (`closure {x} = {y | specLe τ y x}`) and `Papers.arxiv_2610_10591.minimalAlexandroffOpen_eq_specLe_setOf` (`minimalAlexandroffOpen τ x = {y | specLe τ x y}`) in [`AlexandroffPrelims.lean`](Papers/arxiv_2610_10591/AlexandroffPrelims.lean).

### 2. Communication Lumpability of the 7-State Transition Matrix (Section 5, Example 4)

- **Source location (`arXiv:2610.10591v1`)**: Section 5 (*Communication Quotients and Canonical $T_0$ Representations*), Example 4 (`main.tex`, lines 1388–1490).
- **Note**: Example 4 defines a $7 \times 7$ stochastic matrix $P$ on $\{1, \dots, 7\}$ (indexed `0..6` in Lean) with rows
  $$(\tfrac{1}{2}, \tfrac{1}{2}, 0, 0, 0, 0, 0),\quad (\tfrac{1}{3}, \tfrac{1}{3}, \tfrac{1}{3}, 0, 0, 0, 0),\quad (0, 0, \tfrac{1}{2}, \tfrac{1}{2}, 0, 0, 0),$$
  $$(0, 0, 0, \tfrac{1}{2}, \tfrac{1}{2}, 0, 0),\quad (0, 0, 0, \tfrac{1}{4}, \tfrac{1}{4}, \tfrac{1}{2}, 0),\quad (0, 0, 0, 0, 0, \tfrac{1}{2}, \tfrac{1}{2}),\quad (0, 0, 0, 0, 0, \tfrac{1}{2}, \tfrac{1}{2}).$$
  All structural claims of Example 4 regarding communication classes ($C_1 = \{1,2\}$, $C_2 = \{3\}$, $C_3 = \{4,5\}$, $C_4 = \{6,7\}$), the induced quotient partial order ($C_1 \preceq_q C_2 \preceq_q C_3 \preceq_q C_4$), minimal open sets, accessibility topology $\tau_P$, and closed sets hold as stated. However, the example states that $P$ is communication lumpable (`IsCommunicationLumpable`) so that Theorem 5.6 applies directly to $P$: within $C_1$, $P(1, C_1) = 1 \neq \tfrac{2}{3} = P(2, C_1)$ (and $P(1, C_2) = 0 \neq \tfrac{1}{3} = P(2, C_2)$), and within $C_3$, $P(4, C_3) = 1 \neq \tfrac{1}{2} = P(5, C_3)$ (and $P(4, C_4) = 0 \neq \tfrac{1}{2} = P(5, C_4)$).
- **Formal counterexample**: `Papers.arxiv_2610_10591.not_isCommunicationLumpable_exampleSevenState` in [`CommunicationQuotient.lean`](Papers/arxiv_2610_10591/CommunicationQuotient.lean) proves `¬ IsCommunicationLumpable (Matrix.rowStochastic.toKernel exampleSevenStateMatrix)`.
- **Formalized statement**: `Papers.arxiv_2610_10591.exampleSevenLumpableMatrix` and `Papers.arxiv_2610_10591.isCommunicationLumpable_exampleSevenLumpable` in [`CommunicationQuotient.lean`](Papers/arxiv_2610_10591/CommunicationQuotient.lean) provide the perturbed $7 \times 7$ stochastic matrix having the same communication classes, quotient partial order, and accessibility topology $\tau_P$ while satisfying `IsCommunicationLumpable` (replacing row 1 by $(\tfrac{1}{3}, \tfrac{1}{3}, \tfrac{1}{3}, 0, 0, 0, 0)$ and row 4 by $(0, 0, 0, \tfrac{1}{4}, \tfrac{1}{4}, \tfrac{1}{2}, 0)$).

## Source & Attribution

- **Title**: *The Markov Accessibility Topology and its Probabilistic Structure*
- **Author(s)**: Lourival Lima, Jorge Vielma
- **Copyright**: Copyright © 2026 Lourival Lima, Jorge Vielma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10591 (`arXiv:2610.10591v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, corollaries, and concrete matrix examples across Sections 2–5 of `arXiv:2610.10591v1` are formalized inside `namespace Papers.arxiv_2610_10591` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), directly on canonical `Mathlib` and `TauCeti` carriers (`ProbabilityTheory.Kernel`, `TauCeti.Probability.markovChainLaw`, `MeasureTheory.hittingAfter`, `AlexandrovDiscrete`, `Topology.lowerSet`, `Specializes`, and `Matrix.rowStochastic`).

Two minor mathematical discrepancies identified in the source preprint (Proposition 2.9 on specialization closures and Example 4 on communication lumpability of a 7-state matrix) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2610.10591v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | [`AlexandroffPrelims.lean`](Papers/arxiv_2610_10591/AlexandroffPrelims.lean) | `reachesPreorder` (Def. 2.1), `communicatesSetoid` (Def. 2.2), `IsAbsorbingState` (Def. 2.4), `IsAbsorbingSet` (Def. 2.5), `isAbsorbingSet_iff_isClosedSet`, `minimalAlexandroffOpen`, `isTopologicalBasis_minimalAlexandroffOpen` (Prop. 2.7), `specPreorder` (Def. 2.8), `closure_singleton_eq_specLe_setOf` (Prop. 2.9 repair), `alexandroffPreorderEquiv` (Thm. 2.10) |
| Section 3 (Markov Accessibility Topology) | [`AccessibilityTopology.lean`](Papers/arxiv_2610_10591/AccessibilityTopology.lean) | `preimageStar`, `markovAccessibilityTopology`, `alexandrovDiscrete_markovAccessibilityTopology` (Thm. 3.1), `markovAccessibilityTopology_eq_lowerSet` (Thm. 3.2), `connectedSpace_markovAccessibilityTopology_of_isIrreducible` (Thm. 3.3), `tfae_irreducible_markovAccessibilityTopology` (Thm. 3.4), `isClosed_markovAccessibilityTopology_iff_isAbsorbingSet` (Thm. 3.5), `isClosed_singleton_markovAccessibilityTopology_iff` (Cor. 3.7), `eq_empty_or_univ_of_isClosed_of_isIrreducible` (Cor. 3.8) |
| Section 4 (Local Probabilistic Structure) | [`LocalProbabilisticStructure.lean`](Papers/arxiv_2610_10591/LocalProbabilisticStructure.lean) | `minimalOpenSet` (Def. 4.1), `isOpen_minimalOpenSet`, `minimalOpenSet_subset_of_isOpen` (Thm. 4.2), `isTopologicalBasis_minimalOpenSet`, `biUnion_minimalOpenSet_eq_of_isOpen` (Cor. 4.3), `reaches_iff_minimalOpenSet_subset` (Prop. 4.4), `minimalOpenSet_eq_iff_communicates` (Prop. 4.5), `isOpen_markovAccessibilityTopology_iff_hittingAfter_eq_zero` (Thm. 4.6), `tfae_isOpen_pathwise` (Thm. 4.7), `minimalOpenSet_eq_setOf_hittingAfter_pos` (Cor. 4.8) |
| Section 5 (Communication Quotient & Examples) | [`CommunicationQuotient.lean`](Papers/arxiv_2610_10591/CommunicationQuotient.lean) | `CommunicationQuotient` (Def. 5.1), `quotientReaches` (Prop. 5.2), `quotientPartialOrder` (Thm. 5.3), `t0Space_communicationQuotient` (Cor. 5.4), `IsCommunicationLumpable` (Def. 5.5), `quotientKernel`, `markovChainLaw_map_communicationProj`, `quotientKernel_reaches_iff`, `markovAccessibilityTopology_quotientKernel_eq_lowerSet` (Thm. 5.6), Examples 1–4 (`exampleTwoStateMatrix`, `exampleThreeCycleMatrix`, `exampleSevenStateMatrix`, `exampleSevenLumpableMatrix`) |
