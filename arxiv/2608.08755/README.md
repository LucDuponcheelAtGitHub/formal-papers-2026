# A Lindström Theorem for Fitting's Modal Logic over a Finite Heyting Algebra

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Litan Kumar Das, *"A Lindström Theorem for Fitting's Modal Logic over a Finite Heyting Algebra"* (`arXiv:2608.08755`).

All results of the paper are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a self-contained ultraproduct proof of compactness for the base logic `FML_L`.

## Source & Attribution

- **Title**: *A Lindström Theorem for Fitting's Modal Logic over a Finite Heyting Algebra*
- **Author(s)**: Litan Kumar Das
- **Copyright**: Copyright © 2026 Litan Kumar Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08755 (`arXiv:2608.08755`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Fix a finite Heyting algebra $\mathcal{L} = (L, \wedge, \vee, \to, 0, 1)$, with no linearity or Booleanity assumption on its lattice order. Maruyama's exact-truth-test presentation $\mathsf{FML}_{\mathcal{L}}$ equips propositional intuitionistic connectives and the necessity modality $\Box$ with unary exact truth tests $T_\ell$ ($\ell \in L$) interpreted over crisp $\mathcal{L}$-valued Kripke models $(W, R, V)$.

The derived Boolean-valued tests $D\varphi := T_1\varphi$ and $N\varphi := T_0(T_1\varphi)$ separate designated from non-designated truth values without relying on a linear order or a unique coatom, and yield a derived existential modality $\Diamond_1\varphi := T_0(\Box N\varphi)$. Using these exact-test constructions, we prove that every abstract extension $\mathscr{L}$ of $\mathsf{FML}_{\mathcal{L}}$ satisfying compactness, the Tarski Union Property, and strong invariance under bisimulation is $1$-expressively equivalent to $\mathsf{FML}_{\mathcal{L}}$, and consequently every exact-value fibre of an $\mathscr{L}$-formula is definable in $\mathsf{FML}_{\mathcal{L}}$.

## Modules

- [`Papers/arxiv_2608_08755.lean`](Papers/arxiv_2608_08755/): Top-level entry point exporting all four submodules.
- [`Papers/arxiv_2608_08755/BaseLogic.lean`](Papers/arxiv_2608_08755/BaseLogic.lean): Section 2 (`sec:base`) — `exactTest`, `KripkeModel`, `boxVal`, `Formula`, `Formula.eval`, `Formula.boolD`, `Formula.boolN`, `Formula.diamond1`, bisimulation, ultraproduct compactness, and the Tarski Union Property for `FML_L`.
- [`Papers/arxiv_2608_08755/AbstractExtension.lean`](Papers/arxiv_2608_08755/AbstractExtension.lean): Section 3 (`sec:abstract`) — `AbstractExtension`, `fmlExtension`, `OneEquiv`, `OneExpressiveLe`, `OneExpressiveEquiv`, exact-value recovery, successor types, saturation, saturation transfer to `FML_L`, and the Hennessy–Milner property.
- [`Papers/arxiv_2608_08755/SaturatedExtension.lean`](Papers/arxiv_2608_08755/SaturatedExtension.lean): Section 4 (`sec:saturated`) — tree unravellings (`unravelling`), iterated accessibility (`RelIter`), countable chains of Kripke embeddings (`KripkeChain`, `KripkeChain.union`), realization extensions, and saturated elementary extensions.
- [`Papers/arxiv_2608_08755/Lindstrom.lean`](Papers/arxiv_2608_08755/Lindstrom.lean): Section 5 (`sec:lindstrom`) — Boolean decision lemma, Lindström maximality theorem, exact-value fibre definability corollary, and non-degenerate witnesses on the 6-element non-linear, non-Boolean finite Heyting algebra `ThreeChain × Bool`.

## Correspondence with the Source Paper

All declarations live in `namespace Papers.arxiv_2608_08755`.

| Paper Item (`main.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| §2 Syntax & semantics (`L414-444`) | `exactTest`, `KripkeModel`, `boxVal`, `Formula`, `Formula.eval`, `KripkeModel.Models` | `BaseLogic.lean` |
| Lemma 1 (`lem:boolean`, `L449-475`) | `boolean_tests` (`eval_boolD`, `eval_boolN`) | `BaseLogic.lean` |
| Lemma 2 (`lem:diamond`, `L481-492`) | `models_diamond1_iff` | `BaseLogic.lean` |
| Proposition 1 (`prop:base-bisim`, `L514-531`) | `fml_bisimulation_invariant` | `BaseLogic.lean` |
| Proposition 2 (`prop:base-compact`, `L535-538`) | `fml_compact`, `fmlExtension_isCompact` | `BaseLogic.lean`, `AbstractExtension.lean` |
| Proposition 3 (`prop:base-tup`, `L550-608`) | `fml_tarski_union_property`, `fmlExtension_hasTarskiUnionProperty` | `BaseLogic.lean`, `AbstractExtension.lean` |
| Definition 1 (`L624-670`) | `AbstractExtension`, `OneEquiv`, `OneExpressiveLe`, `OneExpressiveEquiv` | `AbstractExtension.lean` |
| Lemma 3 (`lem:recovery`, `L718-735`) | `exact_value_recovery` | `AbstractExtension.lean` |
| Definition 2 (`L739-771`) | `AbstractExtension.IsSuccessorType`, `AbstractExtension.IsSaturated`, `isSuccessorType_iff_diamond1_bigAnd` | `AbstractExtension.lean` |
| Proposition 4 (`prop:hm`, `L772-832`) | `hennessy_milner_property` | `AbstractExtension.lean` |
| §4 Unravelling (`L849-853`) | `unravelling`, `endpoint_isBisimulation`, `unravelling_bisimilar` | `SaturatedExtension.lean` |
| Proposition 5 (`prop:realization`, `L854-1084`) | `realization_extension` | `SaturatedExtension.lean` |
| Proposition 6 (`prop:saturated`, `L1087-1169`) | `saturated_elementary_extension` | `SaturatedExtension.lean` |
| Saturation note (`L1170-1176`) | `AbstractExtension.IsSaturated.toFML` | `AbstractExtension.lean` |
| Lemma 4 (`lem:decision`, `L1188-1261`) | `decision_lemma` | `Lindstrom.lean` |
| Theorem 1 (`thm:lindstrom`, `L1262-1470`) | `lindstrom_maximality` | `Lindstrom.lean` |
| Corollary 1 (`cor:value-fibres`, `L1473-1500`) | `exact_value_definability` | `Lindstrom.lean` |
| Non-vacuity witnesses | `nonLinearNonBoolean_joint_witness`, `concrete_kripke_model_witness` | `Lindstrom.lean` |
