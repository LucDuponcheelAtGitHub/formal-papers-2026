# Finite identity bases for flat semirings of linear words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *"Finite identity bases for flat semirings of linear words"* by Aifa Wang and Lili Wang (`arXiv:2609.14349`).

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (*"Finite identity bases for flat semirings of linear words"*, Aifa Wang and Lili Wang, `arXiv:2609.14349`) were formalized and verified as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no mathematical discrepancies identified.

## Source & Attribution

- **Title**: *Finite identity bases for flat semirings of linear words*
- **Author(s)**: Aifa Wang, Lili Wang
- **Copyright**: Copyright © 2026 Aifa Wang and Lili Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14349 (`arXiv:2609.14349v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Namespace & axioms**: All declarations live in `namespace Papers.arxiv_2609_14349` (exported by [Papers/arxiv-2609.14349.lean](Papers/arxiv_2609_14349/)) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or `sorry`s.
- **Canonical carriers**: Statements are formulated directly over the shared additively idempotent semiring language `FirstOrder.Language.addIdempSemiring`, `AddIdempSemiring`, `IsFlatSemiring`, `FlatWordSemiring W` (for $S(W)$), `FirstOrder.Language.Derives`, `FirstOrder.Language.IsBasisFor`, and `FirstOrder.Language.IsFinitelyBased`.
- **Mathematical scope**: Every definition, lemma, proposition, theorem, corollary, and proof in `main.tex` (Sections 1–7) is formalized, including the expanded-signature bases $\mathcal{B}_m$ and $\mathcal{B}_\infty$ (Theorem 2.1), endpoint-graph evaluation and splicing (Definition 3.1, Lemma 3.2, Corollary 3.3, Lemma 3.4, Corollary 3.5), forced equalities and mixing (Lemma 4.1, Lemma 4.2), constant removal (Proposition 6.1), varietal join and classification (Lemma 6.2, Eq. (1.2)), finite basability of $S(W)$ for arbitrary nonempty sets $W$ of nonempty linear words (Theorem 1.1), the eleven-element noncommutative counterexample $S(abcd)$ (Corollary 6.3), the strictly increasing chain of finitely based varieties $\mathrm{Var}(A_m)$ with finitely based join $\mathrm{Var}(A_\infty)$ (the final corollary of Section 6), and the equational characterization $S(W) \models xy + zx \approx 0$ (Proposition 7.1). Appendix A (`Reproducible checks`, lines 418–424) describes optional finite computational sanity checks explicitly noted by the authors as unused in the proofs and is outside the theorem scope.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [DagPaths.lean](Papers/arxiv_2609_14349/DagPaths.lean) | Sections 3.1, 4.1, 5 (DAG path preliminaries) | `HasDirectedCycle`, `IsSimplePath`, `IsStrictlyIncreasing`, `IsAdmissibleMap`, `exists_injective_strictlyIncreasing_of_not_hasDirectedCycle` |
| [ForcedEqualities.lean](Papers/arxiv_2609_14349/ForcedEqualities.lean) | Section 4.1 (Lemma 4.1) | `dagSourceRank`, `dagSinkDist`, `IsCriticalVertex`, `forall_isAdmissibleMap_eq_iff`, `forcedEqRel`, `forcedEqSetoid` |
| [IntervalSemirings.lean](Papers/arxiv_2609_14349/IntervalSemirings.lean) | Sections 1, 2.1, 6.2 (Eq. (2.1)) | `IntervalSemiringInf`, `IntervalSemiringFin`, `card_intervalSemiringFin`, `IsLinearWord`, `linearWordEquivInterval` |
| [ExpandedSignature.lean](Papers/arxiv_2609_14349/ExpandedSignature.lean) | Section 2.1 (`(+, *, 0)` normal forms) | `aiZeroLang`, `CompatibleAiZero`, `polyZeroTerm`, `exists_polyZeroTerm_of_not_hasZeroSym`, `derives_polyZeroTerm_eq_of_forall_absorb` |
| [FiniteBases.lean](Papers/arxiv_2609_14349/FiniteBases.lean) | Section 2.2 (Lemma 2.2) | `basisC`, `basisFin`, `basisInf`, `derives_basisFin_poly_absorb_H`, `derives_basisInf_word_zero_of_repeat`, `satisfies_basisFin_intervalFin`, `satisfies_basisInf_intervalInf` |
| [EndpointGraph.lean](Papers/arxiv_2609_14349/EndpointGraph.lean) | Section 3.1 (Definition 3.1, Lemma 3.2, Corollary 3.3) | `EndpointGraph`, `nonzeroEvalFinEquiv`, `nonzeroEvalInfEquiv`, `satisfies_polyZero_intervalFin_iff`, `satisfies_polyZero_intervalInf_iff` |
| [WordVarieties.lean](Papers/arxiv_2609_14349/WordVarieties.lean) | Sections 1, 6.2, 7 (Eq. (1.2), Lemma 6.2, Proposition 7.1) | `variety_flatWordSemiring_eq_classHSP_biUnion`, `variety_intervalSemiringFin_strictMono`, `variety_flatWordSemiring_classification`, `satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord` |
| [Splicing.lean](Papers/arxiv_2609_14349/Splicing.lean) | Section 3.2 (Lemma 3.4, Corollary 3.5) | `NoBoundaryConflict`, `derives_basisC_zero_or_forall_stWalk_absorb`, `derives_basisFin_zero_of_satisfies_zero` |
| [ConstantRemoval.lean](Papers/arxiv_2609_14349/ConstantRemoval.lean) | Section 6.1 (Proposition 6.1, syntactic `0`-elimination) | `elimZeroTerm`, `binBasisFin`, `binBasisInf`, `isBasisFor_binBasisFin_of_isBasisFor`, `isBasisFor_binBasisInf_of_isBasisFor` |
| [Completeness.lean](Papers/arxiv_2609_14349/Completeness.lean) | Sections 4.1, 4.2, 5 (Theorem 2.1, Lemma 4.2) | `exists_mixing_poly_of_not_satisfies_zero`, `isBasisFor_basisFin_intervalFin`, `isFinitelyBased_aiZero_intervalFin`, `isBasisFor_basisInf_intervalInf`, `isFinitelyBased_aiZero_intervalInf` |
| [MainTheorems.lean](Papers/arxiv_2609_14349/MainTheorems.lean) | Sections 1, 6 (Theorem 1.1, Proposition 6.1, Corollary 6.3, and the final corollary of Section 6) | `isFinitelyBased_intervalFin`, `isFinitelyBased_intervalInf`, `isFinitelyBased_flatWordSemiring_of_forall_isLinearWord`, `flatWordSemiring_four_distinct_counterexample`, `strictMono_varietyClosed_intervalSemiringFin_and_finitelyBased` |
