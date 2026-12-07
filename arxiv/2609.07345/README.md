# Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended Preprint)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Christoph Benzmüller, Daniel Kirchner
- **Source**: `arXiv:2609.07345v3` (https://arxiv.org/abs/2609.07345)

## Source & Attribution

- **Title**: *Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended Preprint)*
- **Author(s)**: Christoph Benzmueller, Daniel Kirchner
- **Copyright**: Copyright © 2026 Christoph Benzmueller, Daniel Kirchner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07345 (`arXiv:2609.07345v3`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of `arXiv:2609.07345v3`. It covers the three embeddings of
equality-free binary-relational monadic second-order logic (MSO) in classical higher-order logic
(deep, maximal-shallow, and locale-based minimal-shallow), the two-sorted capture-avoiding
substitution apparatus, the mutual faithfulness theorems, the two-sorted downward
Löwenheim–Skolem theorem and its surjectivity dichotomy between general (Henkin-style) and
standard (full-domain) MSO validity, the elementary-substructure characterization of standard MSO
validity, the general monadic comprehension schema, and all nine classical MSO landmarks (Table 1)
across all five semantic readings (including native minimal-shallow formulations and normal-form
translation identities).

## Section-to-Module Mapping

| Paper section / Appendix (`arXiv:2609.07345v3`) | Lean module | Content |
|:--- |:--- |:--- |
| §3, §4.1 (`sec:mso`, `sec:prelim`, `MSOinHOL_preliminaries.thy`) | `Papers/arxiv_2609_07345/Preliminaries.lean` | Variable and relation namespaces (`RelSym`, `FoVar`, `SoVar`), interpretations, assignments, domain predicates, assignment update operators `foUpdate` (`L1`–`L4`) and `soUpdate` (`M1`–`M4`), and polymorphic set-as-predicate operations (`BAll`, `BEx`, `Bimp`, `Subpred`, `UnionPred`, `RangePred`, `UnivPred`, `IntoPred`, `OntoPred`, `onto_univPred`). |
| §3, §4.2–§4.4 (`sec:deep`, `sec:maxshallow`, `sec:minshallow`) | `Papers/arxiv_2609_07345/Embeddings.lean` | Deep syntax datatype `Formula`, `RelativeTruthD`, `RelativeTruthD'`, `ValD`, `ValD'`, `valD_imp_valD'`; maximal-shallow type `ShallowForm`, primitives, derived connectives, `ValS`, `ValS'`; minimal-shallow locale `MinS`, native HOL binders `exM`, `exM2`, `allM`, `allM2`, and `ValM`. |
| §5 Part A (`sec:subst`, `MSOinHOL_deep_subst_lemma.thy`, `MSOinHOL_subst_extras.thy`) | `Papers/arxiv_2609_07345/SubstitutionFO.lean` | Formula size and induction rules `Formula.sInduct` and `Formula.qInduct`; first-order occurrence predicates and `fresh` (`L5`–`L11`), irrelevance `fo_irrelevance` (`L12`), `subst`, `substitutable`, `substitutionLemma`, `rename_eval` (`L13`–`L19`, `L23`–`L26`), alphabetic renaming `renForSubst`, safe substitution `renSubst`, `renSubst_eval` (`L27`), `size_renSubst` (`L28`), and `exD_onto_iff` / `exD_range_iff` (`L29`). |
| §5 Part B, Appendix A (`MSOinHOL_deep_subst_lemma.thy`, `MSOinHOL_subst_extras.thy`, `MSOinHOL_lowenheim_skolem_lemmas.thy`) | `Papers/arxiv_2609_07345/SubstitutionSO.lean` | Second-order occurrence predicates and `fresh2` (`N5`–`N11`), irrelevance `so_irrelevance` (`N12`), `subst2`, `substitutable2`, `substitutionLemma2`, `rename_eval2` (`N13`–`N19`), `renForSubst2`, `renSubst2`, `renSubst2_eval` (`N27`), `size_renSubst2` (`N28`), `exD2_onto_iff` / `exD2_range_iff` (`N29`), derived quantifier rules (`subst2_allD2`, `renForSubst2_allD2`), and two-sorted `coincidence`. |
| §6 (`sec:faithful`, `MSOinHOL_faithfulness_locale.thy`, `MSOinHOL_faithfulness.thy`) | `Papers/arxiv_2609_07345/Faithfulness.lean` | Translations `dpToShS` ($\llbracket\cdot\rrbracket$) and `dpToShM` ($(\!\lvert\cdot\rvert\!)$), pointwise and validity-level faithfulness (`faithfulSDlem`, `faithfulSD`, `faithfulSD'`, `faithfulMDlem`, `faithfulMSlem`, `faithfulMD`, `faithfulMS`), all-interpretations faithfulness `faithfulMS_all`, and directional bridges `deep_to_MinS` and `minS_to_Deep`. |
| Appendix A (`app:proof`, `MSOinHOL_lowenheim_skolem_lemmas.thy`) | `Papers/arxiv_2609_07345/LowenheimSkolemLemmas.lean` | Countability of `Formula`, index-prefix padding (`padA`, `padB`, `pad_truth_eq_FO`, `pad_truth_eq_SO`), Skolem witness selectors (`wF`, `wS`, `wF_realizes`, `wS_realizes`), $\omega$-stage Skolem hull (`stage`, `common_stage_lifted`, `stage_TV_FO`, `stage_TV_SO`, `cntDE_step`, `stage_countable`, `stage_omega_countable`), and surjective reindexing (`reindex_one`, `reindex`, `reindex_coincide`). |
| §7, Appendix A (`sec:surj`, `thm:rangehenkin`, `MSOinHOL_lowenheim_skolem.thy`, `MSOinHOL_comprehension.thy`, `MSOinHOL_shallow_minimal_elementary.thy`) | `Papers/arxiv_2609_07345/LowenheimSkolem.lean` | Two-sorted `ElementarySubstructure`, locales `MinS_ES` (`n_valid_ES`) and `MinS_ES_Univ` (`n_valid_ES_Univ`), `IsTarskiVaughtClosed`, `truth_pres`, `skolem_hull`, `downwardLowenheimSkolem`, `ls_hull`, `range_reduction`, Theorem 1 (`rangeValid_iff_valD`, `faithful_to_Henkin`), elementary-substructure characterization of standard validity (`deep'_to_MinS`, `faithful_to_Standard`, `exists_minS_ES_Univ`, `faithfulMD_ES`, `validM_if_validD'`), `comprehension_schema`, `comprehension_atom`, and strict separation $\models^d \subsetneq \models^{d'}$ (`standard_strictly_stronger`). |
| §8.1 (`sec:exp`, `MSOinHOL_experiments.thy`, `MSOinHOL_experiments_locale.thy`) | `Papers/arxiv_2609_07345/Experiments.lean` | Shallow and elementary comprehension instances, propositional/first-order/predication tautologies across all three embeddings, locale-based transfer via `minS_to_Deep` (`mem_MinS`, `mem_rangeValid`, `pred_taut_rangeValid`), countermodel disproofs under $\models^{d'}$, and explicit non-vacuity witness `boolMinSESUniv : MinS_ES_Univ Bool`. |
| §8.2 (`sec:exp-classic`, Table 1 `tab:classic`, `MSOinHOL_experiments_classic.thy`, `MSOinHOL_experiments_classic_elementary.thy`) | `Papers/arxiv_2609_07345/ClassicLandmarks.lean` | Minimal-shallow congruence helpers (`all_m_eqI`, `dpToSh_alleqI`) and all nine Table 1 classical MSO landmarks (closed Boolean complement, intersection, union; monadic separation, $P$-image, $P$-preimage; curried reachability, reflexive reachability, and $2$-colorability) across all five semantic readings, including native minimal-shallow formulations and `*_m_DpToSh` normal-form bridges. |
