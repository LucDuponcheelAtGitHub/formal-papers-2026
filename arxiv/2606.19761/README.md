# Finishing Oltean's Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Finishing Oltean's Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$* by Lars Warren Ericson (`arXiv:2606.19761v1`).

## Source & Attribution

- **Title**: *Finishing Oltean's Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$*
- **Author(s)**: Lars Warren Ericson
- **Copyright**: Copyright © 2026 Lars Warren Ericson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19761 (`arXiv:2606.19761v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2606.19761v1` (`cs.LO`, `math.LO`; compiled source `arxiv_with_code.tex` and bundled listings in `lean-listings/`).
- **Verification scope**: Complete, `sorry`-free formalization of the hybrid logic $L(\forall)$ syntax, Kripke semantics, Hilbert-style proof system, soundness, formula countability, bound-variable α-renaming, odd-nominal structural freshness, regular/witnessed/extended Lindenbaum lemmas, language extension and backward syntactic conservativity via alien-nominal elimination, existence-lemma witness accumulation (`wcond` / `succ_seed`), completed canonical model and truth lemma, model existence, and strong completeness (`Completeness` for nonempty nominal index sets `N : Set ℕ`). All declarations live inside `namespace Papers.arxiv_2606_19761`.

## Architecture & Module Mapping

All modules import concrete dependencies directly under the root module [`Papers/arxiv_2606_19761.lean`](Papers/arxiv_2606_19761/):

| Formalization module | Source correspondence (`arxiv_with_code.tex` & `lean-listings/`) | Key declarations |
| :--- | :--- | :--- |
| `Util.lean` | §6, Appendix A (`Hybrid-Util.lean`) | `TypeIff` (`⇔`), `choice_intro` |
| `Form.lean` | §2, §6, Appendix A (`Hybrid-Form.lean` L1–308, L340–425) | `TotalSet`, `PROP`, `SVAR`, `NOM`, `Form`, connectives, `conjunction`, `new_var`, `new_nom`, substitutions, `list_noms`, `iterate_nec`, `iterate_pos`, `ex_depth` |
| `Tautology.lean` | §1.6 Step B, §2 (`Hybrid-Tautology.lean`) | `Eval`, `Tautology`, `tautology_nom_subst`, classical tautology library |
| `Proof.lean` | §2, §3 (`Hybrid-Proof.lean`) | `Proof` (`⊢`), `SyntacticConsequence`, `consistent`, `MCS`, `witnessed`, `SourceErrata` |
| `VarSubstitutions.lean` | §2 (`Hybrid-Substitutions.lean` L1–538) | `subst_depth*`, `new_var_*`, `is_substable`, `rereplacement`, `Form.new_var_properties` |
| `ListUtils.lean` | §2 (`Hybrid-ListUtils.lean`) | `List.max_form`, `List.max_is_max`, `filter'`, `elem'`, `list_convert*`, `conj_incl*`, `deduction_helper` |
| `FormCountable.lean` | §1.6 Step C, §6 (`Hybrid-FormCountable.lean`) | `Form.encode`, `prime_2_3`, `squash_inj`, `Inject_Form`, `instCountableForm` |
| `Truth.lean` | §2 (`Hybrid-Truth.lean` L1–221) | `Model`, `I`, `path`, `is_variant`, `Sat`, `Valid`, `Entails`, `satisfiable`, `bind_comm`, `SemanticDeduction` |
| `NomSubstitutions.lean` | §2 (`Hybrid-Substitutions.lean` L540–780, L858–987, L1045–1071) | `nom_svar_subst_symm`, `nom_nom_subst_symm`, `nom_subst_nocc`, `occurs_list_noms`, `occ_bulk`, `nocc_bulk`, `dbl_subst_nom` |
| `ProofDeduction.lean` | §2 (`Hybrid-ProofUtils.lean` L6–267) | `Proof.iff_mp`, `Proof.hs`, `Proof.rename_bound*`, `Proof.Deduction`, `Proof.increasing_consequence`, `Proof.Γ_*`, `Proof.dn_equiv_premise` |
| `Soundness.lean` | §1.2, §2 (`Hybrid-Soundness.lean`) | `generalize_not_free`, `svar_substitution`, `nom_substitution`, `WeakSoundness`, `Soundness`, `Consistency` |
| `OddNoms.lean` | §1.3, §1.6 Step E, §4 (`Hybrid-Form.lean` L309–339, `Hybrid-Substitutions.lean` L781–857, L988–1043, L1073–1229, `Hybrid-Truth.lean` L223–293) | `Form.odd_list_noms`, `Form.odd_noms`, `Set.odd_noms`, `nocc_bulk_property`, `descending*`, `Form.odd_map`, `odd_impl`, `odd_conj*`, `Model.odd_noms*`, `sat_odd_noms*` |
| `ProofRules.lean` | §1.6 Step B, §2–§3 (`Hybrid-ProofUtils.lean` L542–962) | `Proof.ax_nom_instance*`, `Proof.b361`–`b363`, `Proof.dn_*`, `Proof.bind_dual`, `Proof.nec_dual`, `Proof.MCS_*`, `Proof.iff_subst` |
| `NominalProofRules.lean` | §1.6 Step B, §4 (`Hybrid-ProofUtils.lean` L268–540) | `Proof.generalize_constants*`, `Proof.rename_constants*`, `Proof.proof_sketch`, `Proof.pf_odd_noms*`, `Proof.odd_noms_set_cons` |
| `RenameBound.lean` | §1.6 Step D, §3 (`Hybrid-RenameBound.lean`) | `Form.replace_bound`, `Form.no_bind`, `substable_after_replace`, `rename_all_bound*`, `exists_replace` |
| `ExistenceLemma.lean` | §1.6 Step H, §1.7 §TL-fix (`Hybrid-ExistenceLemma.lean`) | `conjunction'`, `l313`, `l313'`, `wcond_step`, `wcond`, `wcond_mono`, `wcond_step_mem`, `succ_seed`, `seed_list_bound` |
| `Lindenbaum.lean` | §1.6 Steps C/E/G, §3–§4 (`Hybrid-Lindenbaum.lean`) | `lindenbaum_next`, `lindenbaum_family`, `LindenbaumMCS`, `RegularLindenbaumLemma`, `enough_noms`, `LindenbaumWitnessed`, `ExtendedLindenbaumLemma`, `WitnessedLindenbaumLemma` |
| `LanguageExtension.lean` | §1.6 Step A, §2, §4 (`Hybrid-LanguageExtension.lean` L1–454) | `Form.total`, `Form.inv_t`, `Set.total`, `Model.ofTotal`, `sat_total`, `total_tautology`, `l416`, `NOM.toTotal`/`fromTotal`, `nom_in_base`, `form_noms_in_base` |
| `Conservativity.lean` | §1.6 Step A/F, §4 (`Hybrid-LanguageExtension.lean` L455–976) | `Proof.all_noms_in_base`, `Proof.eliminate_one_alien`, `Proof.eliminate_aliens`, `in_range_proof_back`, `pf_extended`, `base_conjunction`, `syntactic_conservativity` |
| `CanonicalModel.lean` | §1.6 Step F, §3–§4 (`Hybrid-CompletedModel.lean` L1–445) | `restrict_by`, `GeneralModel`, `Canonical`, `Set.GeneratedSubmodel`, `WitnessedModel`, `CompletedModel`, `subsingleton_*`, `Set.MCS_in`, `needs_dummy`, `StandardCompletedModel`, `coe`, `statement` |
| `TruthLemma.lean` | §1.6 Steps F–H, §1.7 §TL-fix (`Hybrid-CompletedModel.lean` L447–955) | `truth_{bttm,prop,nom,svar,impl,ex}`, `has_state_symbol`, `diamond_extension_consistent`, `succ_seed_consistent`, `diamond_succ_mcs`, `truth_box`, `truth_all`, `TruthLemma` |
| `Completeness.lean` | §1.6 Step I, §4, §9 (`Hybrid-Completeness.lean`) | `ModelExistence`, `consistent_total`, `cons_sat`, `Completeness`, multi-world non-vacuity checks |

## Formalization Notes

- **Recursive query parameter in `Proof.contains` (`arxiv_with_code.tex:827`, `lean-listings/Hybrid-Proof.lean:65-73`, `lean-listings/Hybrid-LanguageExtension.lean:329`, §9 line 626, `arXiv:2606.19761v1`)**:
  In the compiled listing `Hybrid-Proof.lean` (lines 65–71), `Proof.contains` passes the root formula `φ` rather than the query formula `ψ` in all three recursive calls (`pf'.contains φ` in `.general` and `.necess`, and `pf1.contains φ || pf2.contains φ` in `.mp`). Because `Proof.fresh_var` is defined via `∀ ψ, pf.contains ψ → x ≥ ψ.new_var`, passing `φ` alters both predicates in two ways:
  1. When a subproof has a different root formula containing a higher-indexed variable than the conclusion (for instance `SourceErrata.pfOne : Proof (⊥ ⟶ ⊥)` derived by modus ponens from `x₁₀₀ ⟶ x₁₀₀`), the literal recursive check overlooks the premise formula (`SourceErrata.pfOne_containsSrc_premise`), so `SourceErrata.freshVarSrc pfOne ⟨0⟩` holds even though `x₁₀₀` occurs in the derivation (`SourceErrata.pfOne_fresh_var_divergence`).
  2. Conversely, whenever an immediate subproof shares the same root formula `φ` as the conclusion (for instance `SourceErrata.pfTwo : Proof (⊥ ⟶ ⊥)` derived by modus ponens from `⊥ ⟶ ⊥`), the recursive check evaluates `φ == φ`, returning `true` for every query formula `ψ` (`SourceErrata.pfTwo_containsSrc_all`), which makes `SourceErrata.freshVarSrc pfTwo x` false for every state variable `x : SVAR` (`SourceErrata.pfTwo_fresh_var_vacuous`).
  - **Repaired formalization and dependents**: `Papers.arxiv_2606_19761.Proof.contains` in [`Proof.lean`](Papers/arxiv_2606_19761/Proof.lean) passes the query formula `ψ` recursively (`pf'.contains ψ`, `pf1.contains ψ || pf2.contains ψ`), preserving `Proof.contains_self` and non-vacuity of `Proof.fresh_var` (`SourceErrata.pfTwo_fresh_var_vacuous`) and proving the dependent lemma `Papers.arxiv_2606_19761.l416` in [`LanguageExtension.lean`](Papers/arxiv_2606_19761/LanguageExtension.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Downstream completeness (`cons_sat`, `Completeness`) does not depend on `Proof.contains` or `l416`.

## Related formalizations

- **Companion Lean/Isabelle/AFP formalization (Lars Warren Ericson)** ([https://github.com/alexoltean61/hybrid_logic_lean](https://github.com/alexoltean61/hybrid_logic_lean)) — Original Lean/Isabelle/AFP formalization referenced in arXiv:2606.19761; this Lean 4 package is an independent AI-generated formalization from the paper.
