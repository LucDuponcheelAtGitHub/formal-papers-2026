# A Catalogue of Properties of Binary Relations: Entailments, Incompatibilities, and Independence Results (`arXiv:2609.13317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Catalogue of Properties of Binary Relations: Entailments, Incompatibilities, and Independence Results*
- **Author(s)**: Magnus Boman
- **Copyright**: Copyright © 2026 Magnus Boman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13317 (`arXiv:2609.13317v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the complete mathematical content of Magnus Boman's paper (`arXiv:2609.13317v1`, `binary_relations_catalogue_Final.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All fifteen relational properties $\mathbf{P1}$--$\mathbf{P15}$, their relation-algebraic translations, universe reflection, solo/compound entailments, incompatibilities, finite strict-order degeneracies (plus Remark 6.9), pairwise independence and compound non-entailment witnesses (plus Remark 7.4), Figure 1 named relation clusters, modal frame correspondences ($\mathsf{T}$, $\mathsf{D}$, $\mathsf{B}$, $\mathsf{4}$, $\mathsf{5}$, $\mathsf{K4De}$, $\mathsf{S4.2}$, and $\mathsf{S5}$), the 38-rule Table 1 Horn basis, all 37 certified witness profiles, the kernel-checked completeness theorem (`thm:catalogue-complete`) across all $2^{15} = 32{,}768$ antecedent subsets, the 6 maximal consistent sets `M1`--`M6`, the 17 minimal inconsistent sets, Corollary 11.1 (`cor:axiom-bases`), Hodkinson's boundary classification theorem (Remark 11.2), and the exact Horn-closed subset counts (`358` total, `357` consistent) are verified across arbitrary Lean universes `Type u`.

## Section-to-Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Sections 2--4 (`def:properties`, `sec:algebra`, `prop:empty`) | `Papers/arxiv_2609_13317/Defs.lean` | `relField`, $\mathbf{P1}$--$\mathbf{P15}$, 15 relation-algebraic equivalences, `empty_relation_profile`, `RelProperty`, `SatisfiesTheory` |
| Sections 4 & 7 (`prop:monotonicity`, `rem:entailment-notation`, `rem:logical-independence`) | `Papers/arxiv_2609_13317/Semantics.lean` | `relUlift`, downward Skolem reflection (`exists_type_zero_eq_relTheory`), `Entails`, `IsConsistent`, `Independent`, monotonicity |
| Section 5 (`sec:entailments`) | `Papers/arxiv_2609_13317/Entailments.lean` | All solo (`prop:solo`, `cor:p11closure`), two-premise, and compound entailments (`prop:p1p12p11`--`prop:closure-entailments`, `thm:s5`, `prop:complete`) |
| Section 6 (`sec:incompat`, `subsec:finite`) | `Papers/arxiv_2609_13317/Incompatibilities.lean` | Unsatisfiable combinations (`prop:unsat`), empty-relation forcing (`prop:forceempty`, `prop:nocomp-conv`, `cor:empty-characterisations`), `prop:p7p8`, Example 6.4, `cor:p3p7p8`, `prop:finite-strict` |
| Section 7 (`prop:independence`, `prop:compound-nonent`, Remarks 6.9 & 7.4) | `Papers/arxiv_2609_13317/Independence.lean` | All 8 pairwise independence results, 6 compound non-entailments including $(\mathbb{Q} \times \mathbb{Q}, <_{\times})$, and finite-domain necessity remarks |
| Section 10.3 (`sec:verification`) | `Papers/arxiv_2609_13317/CertifiedModels.lean` | `ofPairList`, `pullbackLt`, decidable evaluation, profiles `wProfile01`--`wProfile37`, `wCritNeg01`--`wCritNeg37`, infinite/6-point witnesses |
| Sections 8--9 (`sec:clusters`, `fig:clusters`, `sec:modal`) | `Papers/arxiv_2609_13317/ClustersAndModal.lean` | All 9 named classes, all Figure 1 inclusions, Remark 8.1 closure/strict part inverses, $\mathsf{K4De}$, $\mathsf{S4.2}$, and $\mathsf{S5}$ correspondences, `IsGloballyDirected` vs `IsConvergent` |
| Section 10.3 | `Papers/arxiv_2609_13317/WitnessProfiles.lean` | Universe-polymorphic model existence `exists_model_wProfile01`--`exists_model_wProfile37` and unified `exists_model_wProfile` |
| Sections 10.4 & 12 (`sec:table`, `tab:basis`) | `Papers/arxiv_2609_13317/HornClosure.lean` | Inductive 38-rule `HornProvable`, `HornProvable.sound`, bitmask closure `hornClosureMask`, equivalence `hornProvable_iff_testBit_hornClosureMask` |
| Sections 10.4 & 11 (`subsec:kernel-coverage`, `thm:catalogue-complete`, `cor:axiom-bases`) | `Papers/arxiv_2609_13317/CatalogueCompleteness.lean` | Global coverage over all $32{,}768$ masks, `catalogue_complete`, `mcs1`--`mcs6`, `mis01`--`mis17`, `not_exists_finite_model_mcs4`, `irredundantAxiomBasis_iff_mem_misList`, `minCard_irredundantAxiomBasis_eq_two` |
| Sections 11--12 (Remark 11.2, `sec:global-summaries`, `sec:table`) | `Papers/arxiv_2609_13317/GlobalSummaries.lean` | `hodkinson_mcs_mis_classification`, `p3_p13_subset_mcs1_not_entails_p7`, `card_consistent_hornClosed_eq` (`357`), `card_hornClosed_eq` (`358`), basis remarks |
| Umbrella export | `Papers/arxiv_2609_13317.lean` | Re-exports all 11 modules |
