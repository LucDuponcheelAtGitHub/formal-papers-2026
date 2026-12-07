# Preservation and definability for the fluted fragment (`arXiv:2607.12970`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Preservation and definability for the fluted fragment*
- **Author(s)**: Yiwen Ding
- **Copyright**: Copyright © 2026 Yiwen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12970 (`arXiv:2607.12970v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes all definitions, lemmas, propositions, theorems, and corollaries of Yiwen Ding, *"Preservation and definability for the fluted fragment"* (`arXiv:2607.12970`), over canonical `FirstOrder.Language` and `FirstOrder.Language.Structure` carriers, completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The three main results established both over all non-empty structures and over finite non-empty structures (for any universe level `w`) are:

1. **Equirank Homomorphism Preservation** (`homomorphism_preservation`, `forest_normal_form`, `finite_homomorphism_preservation`): every homomorphism-preserved equality-free fluted sentence over a finite positive-arity relational signature has an existential-positive fluted equivalent of no greater quantifier rank (and, for rank `≥ 1` and satisfiable sentences, a finite disjunction of primitive-positive canonical forest queries).
2. **Failure of Łoś–Tarski Preservation** (`phi_extension_preserved`, `los_tarski_failure`, `finite_los_tarski_failure`): a concrete quantifier-rank-three fluted sentence `Φ` over a single binary relation symbol is preserved under extensions (proved via a three-valued row-label matrix characterization) yet has no existential fluted equivalent over all structures or over finite structures (witnessed by a three-element and two-element structure linked by rank-`k` fluted simulations for every `k`).
3. **Failure of Weak and Ordinary Beth Definability** (`unique_expansion`, `last_coordinate_invariance`, `wbdp_no_explicit_def`, `beth_definability_failures`): a two-variable fluted sentence `Σ(P, R)` of quantifier rank two gives a strong implicit definition of a binary relation `R = P × P` over the unary base signature `{P}`, while every level-`m` fluted formula over a unary signature depends only on its last coordinate, giving a counterexample to both weak and ordinary Beth definability over all structures and over finite structures.

## Module Map

- `Papers/arxiv_2607_12970.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv_2607_12970/Defs.lean`: fluted syntax (`FlutedFormula`, `FlutedSentence`), satisfaction, canonical embedding `toBoundedFormula` into `FirstOrder.Language.BoundedFormula` preserving semantics and quantifier rank, subfragments (`IsPrimitivePositive`, `IsExistentialPositive`, `IsExistential`), disjoint unions (`DisjointUnion`, `CopyUnion`, `SumStruct`), homomorphism preservation of existential-positive formulas, and rank-bounded fluted bisimulations and simulations.
- `Papers/arxiv_2607_12970/TypesAndForest.lean`: atomic types, rank-bounded type codes, finiteness of type codes, positive characteristic formulas, canonical forest structures `ForestNode` / `CanonicalForestIn`, canonical-query property, local exactness, and relation breaking in disjoint copies.
- `Papers/arxiv_2607_12970/ResetAndHPT.lean`: disjoint-copy reset lemma, canonical forest membership, characteristic sentence entailment, equirank homomorphism preservation over all structures, forest-query normal form, and finite homomorphism preservation.
- `Papers/arxiv_2607_12970/LosTarski.lean`: binary signature `BinRelLang`, row labels and profiles, sentence `Φ`, quantifier rank and variable count, counterexample showing `Split` alone fails extension preservation, label-matrix characterization, hereditary closure of `¬ Φ`, extension preservation, separating finite structures, transition table, rank-`k` simulations, and failure of Łoś–Tarski preservation.
- `Papers/arxiv_2607_12970/BethDefinability.lean`: single-relation language extensions, weak/strong implicit and explicit fluted definability, ordinary and weak Beth properties (all and finite structures), `Σ(P, R)`, unique expansion `P × P`, last-coordinate invariance via self-bisimulation, and refutation of weak and ordinary Beth definability.
- `## Formalization Notes`: formalization notes notes (none).
