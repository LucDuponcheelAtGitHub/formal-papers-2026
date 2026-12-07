# Support is Search (`arXiv:2603.13018v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander V. Gheorghiu, *"Support is Search"* (`arXiv:2603.13018v2`), proving the local correspondence between Sandqvist's base-extension semantics and proof-search in hereditary Harrop programs with an atomic quantifier (`Supports B φ ↔ SearchDerives B.clauses (encode φ)` and `OpDerives B.clauses (encode φ)`), the intuitionistic validity corollary (`IntProvable ∅ φ ↔ SearchDerives ∅ (encode φ)`), Sandqvist's global completeness theorem, and the higher-level atomic systems / rules-as-clauses correspondence.

## Source & Attribution

- **Title**: *Support is Search*
- **Author(s)**: Alexander V. Gheorghiu
- **Copyright**: Copyright © 2026 Alexander V. Gheorghiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13018 (`arXiv:2603.13018v2`); Journal of Logic and Computation 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every mathematical definition, example, lemma, proposition, corollary, and theorem in compiled `support-is-search.tex` (`arXiv:2603.13018v2`, Sections 1–4; Section 5 contains philosophical discussion and an open question on the classical/Horn fragment) is formalized `sorry`-free inside `namespace Papers.arxiv_2603_13018` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Shared Mathematical Foundations Reused

- `IntFormula`, `IntProvable`, `IntFormula.varSet`, `IntFormula.map`, `IntProvable.eval_eq_top`, `IntProvable.imp_refl`, `IntProvable.insert_iff`, `IntProvable.mono` from `PaperLib.Logic.Intuitionistic.Lindenbaum`.
- `BaseExtension.AtomicPremise`, `BaseExtension.AtomicRule`, `BaseExtension.AtomicRule.ofAtom`, `BaseExtension.AtomicDerives` from `PaperLib.Logic.BaseExtension.Defs`.

## Module Map

| File | Coverage (`support-is-search.tex`) | Key Declarations (`Papers.arxiv_2603_13018`) |
| :--- | :--- | :--- |
| [`../arxiv-2603.13018.lean`](Papers/arxiv_2603_13018/) | Root export umbrella | Re-exports all twelve formalization modules |
| [`LPFormula.lean`](Papers/arxiv_2603_13018/LPFormula.lean) | Sec. 2 (Hereditary Harrop syntax & binding) | `LPFormula`, `LPFormula.size`, `LPFormula.atoms`, `LPFormula.atomsSet`, `LPFormula.exists_fresh_atom`, `LPFormula.openBVar`, `LPFormula.openAtom`, `LPFormula.map`, `LPFormula.substAtom` |
| [`LPFormulaClasses.lean`](Papers/arxiv_2603_13018/LPFormulaClasses.lean) | Sec. 2 & Sec. 4 (`def:neutral`, `lem:neutral` (i)) | `LPFormula.IsClosedAt`, `LPFormula.IsClosed`, `LPFormula.HasNoOr`, `LPFormula.IsDefinite`, `LPFormula.IsGoal`, `LPFormula.IsNeutral`, `LPFormula.Neutral`, `LPFormula.isNeutral_iff_hasNoOr`, `LPFormula.neutral_iff_isNeutral`, `LPFormula.neutral_isDefinite_and_isGoal`, `LPFormula.IsQuantifierFree`, `LPFormula.IsAtomic` |
| [`OperationalSemantics.lean`](Papers/arxiv_2603_13018/OperationalSemantics.lean) | Sec. 2 (`fig:op-sem`, `def:op-prov`, `def:atomic-quant`, `ex:rules-as-clauses`) | `Elaboration`, `IsResolvedClause`, `ResolvedClauses`, `SearchDerives`, `OpDerives`, `Focus`, `searchDerives_iff_opDerives`, `example_atomic_rules_as_clauses`, `example_atomic_rules_as_clauses_search` |
| [`OperationalStructural.lean`](Papers/arxiv_2603_13018/OperationalStructural.lean) | Sec. 2 & Sec. 4 (`lem:rename`, `lem:mono-op`, `lem:inv`, `lem:cut`) | `OpDerives.instance_atom`, `opDerives_map`, `searchDerives_map`, `opDerives_replace_fresh_atom`, `searchDerives_mono_resolved`, `opDerives_mono_resolved`, `opDerives_mono`, `searchDerives_insert_and_iff`, `opDerives_all_elim_any`, `searchDerives_all_elim_any`, `opDerives_cut`, `opDerives_cut_atom`, `searchDerives_cut`, `searchDerives_cut_atom` |
| [`HigherAtomicSystems.lean`](Papers/arxiv_2603_13018/HigherAtomicSystems.lean) | Sec. 2.1 (Def. 1–2, `ex:third-level`) | `IsFirstLevelRule`, `mkFirstLevelRule`, `FirstLevelDerives`, `firstLevelDerives_iff_atomicDerives`, `HigherRule`, `HigherRule.ofAtom`, `HigherRule.hasLevelAtMost`, `HigherRule.exists_hasLevelAtMost`, `HigherRule.ofAtomicRule`, `HigherRule.ofAtomicRule_hasLevelAtMost_two`, `HasBoundedLevel`, `exists_hasBoundedLevel_of_finite`, `HigherDerives`, `higherDerives_mono`, `higherDerives_ofAtomicRule_iff`, `example_third_level_rule`, `example_third_level_rule_level` |
| [`RulesAsClauses.lean`](Papers/arxiv_2603_13018/RulesAsClauses.lean) | Sec. 2.2 ("Rules as clauses", `ex:rules-as-clauses`) | `premToGoal`, `HigherRule.toLPFormula`, `higherDerives_iff_opDerives`, `higherDerives_iff_searchDerives`, `example_higherRule_toLPFormula`, `example_higherRule_derives_iff`, `example_higherRule_searchDerives_iff` |
| [`BaseExtensionSemantics.lean`](Papers/arxiv_2603_13018/BaseExtensionSemantics.lean) | Sec. 3 (`def:base`, `def:support`, `fig:support`, `rem:foundational`, `prop:mono`, `prop:cons`, `lem:elim`, `cor:elim`, soundness) | `Base`, `Supports`, `SupportsCtx`, `BaseDerives`, `supportsCtx_apply`, `supports_bot_iff_exists_fresh`, `supports_bot_iff_exists_fresh_search`, `supports_mono`, `supportsCtx_atom_iff_baseDerives_of_finite`, `supportsCtx_atom_iff_searchDerives_of_finite`, `not_supportsCtx_atom_iff_baseDerives_infinite`, `supports_iff_elim`, `supports_and_iff_elim`, `supports_imp_iff_elim`, `supportsCtx_of_intProvable` |
| [`SandqvistCompleteness.lean`](Papers/arxiv_2603_13018/SandqvistCompleteness.lean) | Sec. 3 (`thm:Sandqvist`, `(†)`, `(††)`) | `subformulas`, `sandqvistBase`, `sandqvist_bridge`, `sandqvist_bridge_search`, `tr`, `SoundClause`, `sandqvist_extract`, `sandqvist_extract_search`, `intProvable_of_forall_supports`, `sandqvist_soundness_completeness`, `sandqvist_base_iff_intProvable`, `sandqvist_base_search_iff_intProvable` |
| [`GenInitAndCPS.lean`](Papers/arxiv_2603_13018/GenInitAndCPS.lean) | Sec. 4 (`lem:id`, `lem:elab`, CPS continuation extraction) | `opDerives_of_focus_all`, `opDerives_of_elaboration`, `searchDerives_of_elaboration`, `opDerives_gen_init`, `searchDerives_gen_init`, `opDerives_gen_init_finite`, `elaboration_singleton_spec`, `elaboration_singleton_search_spec`, `opDerives_mp_neutral`, `opDerives_and_left_neutral`, `opDerives_and_right_neutral`, `opDerives_all_inst_neutral`, `opDerives_of_cps_continuation` |
| [`Substitution.lean`](Papers/arxiv_2603_13018/Substitution.lean) | Sec. 2 (`lem:rename`) & Sec. 4 (`rem:nosubst`) | `LPFormula.substAtom_openBVar`, `not_opDerives_substAtom_compound`, `not_searchDerives_substAtom_compound`, `not_opDerives_substAtom_compound_nat`, `opDerives_substAtom_atomic`, `searchDerives_substAtom_atomic`, `opDerives_substAtom_of_quantifierFree`, `searchDerives_substAtom_of_quantifierFree`, `opDerives_substAtom_of_quantifierFree_finite` |
| [`NeutralSemantics.lean`](Papers/arxiv_2603_13018/NeutralSemantics.lean) | Sec. 4 (`rem:nosubst` neutral-instantiation strengthening) | `OpDerivesNeutral`, `FocusNeutral`, `OpDerives.toNeutral`, `SearchDerives.toNeutral`, `opDerivesNeutral_mono`, `opDerivesNeutral_substAtom`, `opDerivesNeutral_substAtom_finite` |
| [`SoundnessCompleteness.lean`](Papers/arxiv_2603_13018/SoundnessCompleteness.lean) | Sec. 1 & Sec. 4 (`def:encoding`, `def:neutral`, `lem:neutral` (ii), `thm:snc`, `cor:validity`) | `encode`, `encode_atoms`, `encode_isClosed`, `encode_hasNoOr`, `encode_neutral`, `encode_isNeutral`, `encode_isDefinite`, `encode_isGoal`, `support_iff_opDerives`, `support_iff_searchDerives`, `supportsCtx_iff_opDerives_of_finite`, `supportsCtx_iff_searchDerives_of_finite`, `intProvable_iff_empty_opDerives`, `intProvable_iff_empty_searchDerives`, `sandqvistRBase_disjunction_example`, `exists_supports_or_not_left_not_right` |

## Formalization Notes

None.
