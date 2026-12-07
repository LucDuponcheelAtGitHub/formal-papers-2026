# Formalization of *Birnbaum's principles in Venn diagrams: Extended version with Lean verification*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization of Jaime Enrique Lincovil Curivil and Alexandre Galvão Patriota, *Birnbaum's principles in Venn diagrams: Extended version with Lean verification* (`arXiv:2609.26776v1`).

None.

## Source & Attribution

- **Title**: *Birnbaum's principles in Venn diagrams: Extended version with Lean verification*
- **Author(s)**: Jaime Enrique Lincovil Curivil, Alexandre Galvão Patriota
- **Copyright**: Copyright © 2026 Jaime Enrique Lincovil Curivil, Alexandre Galvão Patriota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26776v1 (`arXiv:2609.26776v1`; arXiv math.ST, stat.TH, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples in `arXiv:2609.26776v1` (Sections 1–4 and Appendix A) within the paper's finite effective-support framework:

- **Models & Inference Bases**: Finite nonempty effective sample spaces equipped with injective `ℕ`-valued outcome codes (`StatisticalModel`) and parameter-indexed probability mass functions over a common nonempty finite parameter space `Θ`.

## Module Structure

- [Papers/arxiv_2609_26776.lean](Papers/arxiv_2609_26776/): Top-level umbrella module re-exporting all submodules.
- [Relations.lean](Papers/arxiv_2609_26776/Relations.lean): Abstract set-valued statistical procedures `Ev ⊆ ι × α`, output sets `outputSet`, graph procedures, product procedures, equivalence closures, and Appendix A lemmas (`bl:1`, `bl:3`, `lemma-a`, `lemma-b`, `FT`).
- [Models.lean](Papers/arxiv_2609_26776/Models.lean): Finite effective coded statistical models, inference bases, induced models with canonical fiber-minimum codes, ancillarity, sufficiency (conditional-PMF and Neyman–Fisher characterizations), and minimal sufficiency.
- [StatisticalRelations.lean](Papers/arxiv_2609_26776/StatisticalRelations.lean): Likelihood (`L`), sufficiency (`S`), and symmetrized conditionality (`C`) relations; finite closure theorem `\overline{C} = L = \overline{C ∪ S}`.
- [Separations.lean](Papers/arxiv_2609_26776/Separations.lean): Universal separations (`C ⊂ L`, `S ⊂ L ↔ Nontrivial Θ`, `S ⊈ C`, `L \ (S ∪ C) ≠ ∅`), universal non-transitivity of `C`, and reduced stable conditionality (`SC_red`).
- [Birnbaum.lean](Papers/arxiv_2609_26776/Birnbaum.lean): Theorem `BT1` (`G_L = G_C`, `G_L ⊆ G_S` with strictness iff `Nontrivial Θ ∧ Nonempty α`, and `G_L = G_C ∩ G_S`), Corollary `BT2`, and Corollary `BT3`.
- [Procedures.lean](Papers/arxiv_2609_26776/Procedures.lean): Canonical procedure families (`evMLSet`, `evMLReal`, `evUMVUE`, `evPValue`, `evPosterior`, `evRelL`, `evRelS`, `evRelC`, `evBayes`, `evFrequentist`) and their invariance proofs.
- [Examples.lean](Papers/arxiv_2609_26776/Examples.lean): Worked Examples 1.1, 2.1–2.5, and 3.7 (Tables 1–8), including non-transitivity of `C`, `p_A ∈ S \ C`, `p_B ∈ C \ S`, `evPValue ∈ G_S \ G_L`, and concrete instantiations of `BT2` and `BT3`.

## Source-to-Lean Correspondence

| Source Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2, `L` | Likelihood proportionality relation | [`relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`equivalence_relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean) |
| Section 2, `S` | Sufficiency relation via minimal sufficient bijections | [`relS`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relS_iff_likClass`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`equivalence_relS`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relS_subset_relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean) |
| Section 2, `C` | Symmetrized finite conditionality relation | [`CondStep`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relC`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relC_refl`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relC_symm`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`relC_subset_relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean) |
| Section 3, Def. `procedure` | Statistical procedures, output sets, function characterization | [`Procedure`](Papers/arxiv_2609_26776/Relations.lean), [`outputSet`](Papers/arxiv_2609_26776/Relations.lean), [`graphProcedure`](Papers/arxiv_2609_26776/Relations.lean), [`IsFunctionProcedure`](Papers/arxiv_2609_26776/Relations.lean), [`isFunctionProcedure_iff_exists_fun`](Papers/arxiv_2609_26776/Relations.lean) |
| Section 3, Defs. `preserving` / `joint-preserving` | Relation preservation and preservation classes | [`PreservesRel`](Papers/arxiv_2609_26776/Relations.lean), [`preservesClass`](Papers/arxiv_2609_26776/Relations.lean) |
| Section 3, Thm. `BT1` | Procedure-level Birnbaum theorem `(a)`, `(b)`, `(c)` | [`bt1_preservesClass_relL_eq_relC`](Papers/arxiv_2609_26776/Birnbaum.lean), [`bt1_preservesClass_relL_subset_relS`](Papers/arxiv_2609_26776/Birnbaum.lean), [`bt1_preservesClass_relL_ssubset_relS_iff`](Papers/arxiv_2609_26776/Birnbaum.lean), [`bt1_preservesClass_relL_eq_inter`](Papers/arxiv_2609_26776/Birnbaum.lean), [`birnbaum_BT1`](Papers/arxiv_2609_26776/Birnbaum.lean) |
| Section 3, Cor. `BT2` | Pointwise propagation of `C`-preservation to `L \ C` | [`corollary_BT2`](Papers/arxiv_2609_26776/Birnbaum.lean), [`witness_corollary_BT2`](Papers/arxiv_2609_26776/Examples.lean) |
| Section 3, Cor. `BT3` | Pointwise propagation of `(S ∪ C)`-preservation to `L \ (S ∪ C)` | [`corollary_BT3`](Papers/arxiv_2609_26776/Birnbaum.lean), [`witness_corollary_BT3`](Papers/arxiv_2609_26776/Examples.lean) |
| Section 3, Ex. `thetaprocedure_estimatives` | MLE set estimator and UMVUE procedures | [`evMLSet`](Papers/arxiv_2609_26776/Procedures.lean), [`evMLReal`](Papers/arxiv_2609_26776/Procedures.lean), [`evMLSet_mem_preservesClass_relL`](Papers/arxiv_2609_26776/Procedures.lean), [`IsUMVUE`](Papers/arxiv_2609_26776/Procedures.lean), [`evUMVUE`](Papers/arxiv_2609_26776/Procedures.lean) |
| Section 3, Exs. `pvalue_and_posterior`, `preservs_S` | Lower-tail LR `p`-value and `G_S \ G_L` membership | [`likelihoodRatio`](Papers/arxiv_2609_26776/Procedures.lean), [`pValueReal`](Papers/arxiv_2609_26776/Procedures.lean), [`evPValue`](Papers/arxiv_2609_26776/Procedures.lean), [`evPValue_mem_preservesClass_relS`](Papers/arxiv_2609_26776/Procedures.lean), [`exPValue_mem_S_diff_L`](Papers/arxiv_2609_26776/Examples.lean) |
| Section 3, Ex. `posterior-procedure` | Bayesian posterior probability procedure | [`posteriorDenom`](Papers/arxiv_2609_26776/Procedures.lean), [`posteriorPMF`](Papers/arxiv_2609_26776/Procedures.lean), [`sum_posteriorMass_eq_one`](Papers/arxiv_2609_26776/Procedures.lean), [`evPosterior`](Papers/arxiv_2609_26776/Procedures.lean), [`evPosterior_mem_preservesClass_relL`](Papers/arxiv_2609_26776/Procedures.lean) |
| Section 3, Exs. `Evans_proc`, `bayes-procedure`, `frequentist-procedure` | Evans relations, Bayesian inference information, `1 - α` confidence regions | [`evRelL`](Papers/arxiv_2609_26776/Procedures.lean), [`evRelS`](Papers/arxiv_2609_26776/Procedures.lean), [`evRelC`](Papers/arxiv_2609_26776/Procedures.lean), [`evBayes`](Papers/arxiv_2609_26776/Procedures.lean), [`evBayes_mem_preservesClass_relL`](Papers/arxiv_2609_26776/Procedures.lean), [`evFrequentist`](Papers/arxiv_2609_26776/Procedures.lean) |
| Section 4 | Composite product reports | [`prodProcedure`](Papers/arxiv_2609_26776/Relations.lean), [`preservesRel_prodProcedure_of`](Papers/arxiv_2609_26776/Relations.lean), [`preservesRel_prodProcedure_iff`](Papers/arxiv_2609_26776/Relations.lean) |
| Appendix A, Lemmas `bl:1`, `bl:3` | Undirected chain and disjoint-class equivalence closure criteria | [`eqvGen_iff_eqvChain`](Papers/arxiv_2609_26776/Relations.lean), [`not_eqvGen_iff_disjoint_eqvClass`](Papers/arxiv_2609_26776/Relations.lean) |
| Appendix A, Lemmas `lemma-a`, `lemma-b`, `FT` | Preservation-class inclusions, strictness, and closure invariance | [`preservesClass_antitone`](Papers/arxiv_2609_26776/Relations.lean), [`preservesClass_union`](Papers/arxiv_2609_26776/Relations.lean), [`preservesClass_ssubset_of_ssubset`](Papers/arxiv_2609_26776/Relations.lean), [`preservesClass_eqvGen_eq`](Papers/arxiv_2609_26776/Relations.lean) |
| Appendix A, Finite closure & separations | `\overline{C} = L`, `\overline{C ∪ S} = L`, universal separations, non-transitivity of `C` | [`eqvGen_relC_eq_relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`eqvGen_relC_or_relS_eq_relL`](Papers/arxiv_2609_26776/StatisticalRelations.lean), [`exists_relL_not_relS_not_relC_of_nontrivial`](Papers/arxiv_2609_26776/Separations.lean), [`relS_ssubset_relL_iff_nontrivial`](Papers/arxiv_2609_26776/Separations.lean), [`exists_relC_relC_not_relC`](Papers/arxiv_2609_26776/Separations.lean), [`not_transitive_relC`](Papers/arxiv_2609_26776/Separations.lean) |
| Appendix A, Reduced stable conditionality | Laminal ancillary algebra `Γ₀` and `S ⊆ SC_red ⊈ C` | [`IsStableAncillary`](Papers/arxiv_2609_26776/Separations.lean), [`laminalCell`](Papers/arxiv_2609_26776/Separations.lean), [`relSCRed`](Papers/arxiv_2609_26776/Separations.lean), [`relS_subset_relSCRed`](Papers/arxiv_2609_26776/Separations.lean), [`exists_relSCRed_not_relC`](Papers/arxiv_2609_26776/Separations.lean) |
| Examples 1.1, 2.1–2.5 | Worked finite tables, non-transitivity of `C`, `S`/`C` incomparability | [`ex_mle_values`](Papers/arxiv_2609_26776/Examples.lean), [`ex_evMLReal_values`](Papers/arxiv_2609_26776/Examples.lean), [`ex_pairs_in_S`](Papers/arxiv_2609_26776/Examples.lean), [`ex_condStep_V1`](Papers/arxiv_2609_26776/Examples.lean), [`exCond_not_transitive`](Papers/arxiv_2609_26776/Examples.lean), [`exHierarchical_relC`](Papers/arxiv_2609_26776/Examples.lean), [`exPairA_mem_S_diff_C`](Papers/arxiv_2609_26776/Examples.lean), [`exPairB_mem_C_diff_S`](Papers/arxiv_2609_26776/Examples.lean) |

## Verification

Build, lint, module-system compliance, and axiom checks can be run via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_26776
lake exe axioms --module Papers.arxiv_2609_26776
```
