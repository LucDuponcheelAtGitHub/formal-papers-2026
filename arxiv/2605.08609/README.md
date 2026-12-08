# Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Josh Gibson, *"Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering"* (`arXiv:2605.08609v1`; the accompanying LaTeX source file `sheaves_paper__1_.tex` uses the title *"Sheaves as a Means to Maintaining Consistency in Model-based Systems Engineering"*).

- **Proposition 7.1 (Pairwise sufficiency for global consistency)**: In the source preprint, Proposition 7.1 is stated for a design presheaf $\mathcal{F}$ and a finite open cover $\{U_1, \ldots, U_n\}$ of an open view $U$, asserting an equivalence between (i) *"Every compatible family $(s_i \in \mathcal{F}(U_i))_i$ glues to a unique section $s \in \mathcal{F}(U)$"* and (ii) *"For every pair $i, j$, the restrictions $s_i|_{U_i \cap U_j}$ and $s_j|_{U_i \cap U_j}$ agree"*. Because $(s_i)$ is bound inside (i) yet referenced in (ii), and because family-level unique gluing is equivalent to pairwise compatibility for a *sheaf* (such as the bundle-section design presheaf of Definition 3.2) whereas for an *arbitrary* presheaf universal unique gluing over a fixed cover is equivalent to the pairwise-intersection limit cone condition, the formalization in `Papers/arxiv_2605_08609/ArchitectureVerification.lean` disambiguates and proves both valid statements:
  1. **Sheaf-level section-gluing equivalence** (`sheaf_unique_gluing_iff_pairwise`, `sheaf_unique_gluing_iff_pairwise_lt`, and the Definition 3.2 specialization `sectionDesignPresheaf_unique_gluing_iff_pairwise`): for any sheaf of designs `F` (and in particular `sectionDesignPresheaf X P`), a family `(s_i)` of local designs over a finite open cover `{U_1, ..., U_n}` of `U` glues to a unique section in `F(U)` if and only if the family is pairwise compatible—equivalently, agrees on all $\binom{n}{2}$ strict pairs $i < j$ (with the strict-pair count established in `card_strict_interface_pairs`).
  2. **Fixed-cover arbitrary-presheaf limit equivalence** (`presheaf_fixed_cover_sheaf_iff_pairwise`, `presheaf_fixed_cover_unique_gluing_iff_pairwise`): for an arbitrary design presheaf `F` and a fixed finite cover `{U_1, ..., U_n}` of `U`, universal unique gluing of all compatible families over `{U_1, ..., U_n}` holds if and only if `F` sends the pairwise intersection diagram of `{U_1, ..., U_n}` to a limit cone.

## Source & Attribution

- **Title**: *Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering*
- **Author(s)**: Josh Gibson
- **Copyright**: Copyright © 2026 Josh Gibson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08609 (`arXiv:2605.08609v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

This formalization covers Josh Gibson's preprint *"Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering"* (`arXiv:2605.08609v1`, source file `sheaves_paper__1_.tex`) inside `namespace Papers.arxiv_2605_08609`.

- **Axiom footprint**: Every theorem and definition is proved in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` axioms.
- **Included mathematical content**: All formal definitions, theorems, propositions, remarks, and worked examples in Sections 1, 3.1–3.2, 4, 5, and 7 of `arXiv:2605.08609v1` are formalized. (Section 2 reviews standard sheaf background and Section 6 surveys related work.)
- **Deferred structures**: Section 3.3 and Appendix A of the preprint mention additional categorical structures (`DesignCategory.lean`), which are not included in the `arXiv:2605.08609v1` source distribution and are explicitly deferred to future work by the author; those deferred constructions are not formalized here.

## Module Overview

1. **`Papers.arxiv_2605_08609.ArchitecturalSite`** (`Papers/arxiv_2605_08609/ArchitecturalSite.lean`):
   - `ArchitecturalSite`, `discreteSite`, `InterfacePoint`, `interfaceSite`, and `viewOpen` formalize the interface-primitive discrete topological site of a finite view interaction graph `G`.
   - `viewOpen_covers`, `existsUnique_pair_mem_viewOpen`, `card_views_of_interface`, `viewOpen_inf_subsingleton`, `viewOpen_inf_eq_singleton_of_adj`, `card_viewOpen_inf_of_adj`, `viewOpen_inf_eq_bot_of_not_adj`, and `card_interfacePoint_complete` establish covering, two-view incidence per interface, singleton pairwise overlaps, and the $\binom{n}{2}$ interface count on complete graphs.
   - `DesignPresheaf`, `sectionDesignPresheaf`, `sectionDesignPresheaf_isSheaf`, `sectionDesignPresheaf_isSheafPairwise`, `sectionDesignPresheaf_unique_gluing`, and `sectionDesignSheaf` construct the dependent-product presheaf of coupling parameters and verify that it is a sheaf.
2. **`Papers.arxiv_2605_08609.SheafConsistency`** (`Papers/arxiv_2605_08609/SheafConsistency.lean`):
   - `sheaf_consistency` proves the equivalence `F.IsSheaf ↔ F.IsSheafPairwiseIntersections` for any category-valued design presheaf `F`.
   - `sheaf_consistency_preserves_limits`, `sheaf_consistency_opens_le_cover`, and `sheaf_consistency_tfae` establish the equivalent limit-preservation and opens-le-cover formulations.
   - `compositionality_sheaf`, `compositionality_sheaf_of_preservesLimits`, `compositionality_pairwise`, and `compositionalitySheaf` prove that postcomposing a sheaf of designs with a limit-preserving property functor preserves the sheaf and pairwise-intersection conditions.
3. **`Papers.arxiv_2605_08609.ThreeViewExample`** (`Papers/arxiv_2605_08609/ThreeViewExample.lean`):
   - `Site`, `electricalView`, `thermalView`, `mechanicalView`, `electrical_thermal_overlap`, `electrical_mechanical_overlap`, `thermal_mechanical_overlap`, and `views_cover` formalize the three-view architectural site and its singleton overlaps.
   - `threeViewInterfaceEquiv`, `threeViewInterfaceHomeo`, and `siteIsoInterfaceSite` identify `Site` with `interfaceSite (⊤ : SimpleGraph (Fin 3))`.
   - `DesignParams`, `designPresheaf`, `designPresheaf_isSheaf`, `designSheaf`, `global_iff_pairwise`, `pairwise_consistency_holds`, `ViewIndex`, `viewFamily`, `unique_gluing`, `concrete_three_view_gluing`, `concrete_three_view_witness`, and `three_view_main` formalize the coupling parameter presheaf, explicit product-type coordinates, non-vacuity witness, and main three-view consistency theorem.
4. **`Papers.arxiv_2605_08609.ArchitectureVerification`** (`Papers/arxiv_2605_08609/ArchitectureVerification.lean`):
   - `pairwise_compatibility_iff_lt`, `strictInterfacePairEquiv`, `card_strict_interface_pairs`, `sheaf_unique_gluing_iff_pairwise`, `sheaf_unique_gluing_iff_pairwise_lt`, `sectionDesignPresheaf_unique_gluing_iff_pairwise`, `presheaf_fixed_cover_sheaf_iff_pairwise`, and `presheaf_fixed_cover_unique_gluing_iff_pairwise` formalize Proposition 7.1 in both section-level sheaf form and fixed-cover presheaf limit form, together with the $\binom{n}{2}$ reduction count.
   - `unique_global_design`, `unique_global_design_types`, and `sectionDesignPresheaf_unique_global_design` formalize Proposition 7.2.
   - `functorial_inheritance_of_consistency` and `functorial_inheritance_unique_global_design` formalize Proposition 7.3.
   - `machine_checkable_consistency_certification`, `threeView_unique_global_design_witness`, and `threeView_functorial_inheritance_witness` formalize Proposition 7.4 and concrete intended-domain instantiations.

## Source Correspondence

| Source Reference (`arXiv:2605.08609v1`) | Description | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | Sheaf condition iff pairwise intersection condition | `sheaf_consistency` |
| Section 3.1, Definition 3.1 | Interface-primitive topological site and view open sets | `ArchitecturalSite`, `discreteSite`, `InterfacePoint`, `interfaceSite`, `viewOpen`, `viewOpen_covers`, `card_views_of_interface`, `card_viewOpen_inf_of_adj`, `card_interfacePoint_complete` |
| Section 3.2, Definition 3.2 | Design presheaf of coupling parameters and sheaf property | `DesignPresheaf`, `sectionDesignPresheaf`, `sectionDesignPresheaf_isSheaf`, `sectionDesignSheaf` |
| Section 3.3 | Additional categorical structures (`DesignCategory.lean`) | Deferred to future work by the paper (not in `arXiv:2605.08609v1`) |
| Section 4.1, Theorem 4.1 | Sheaf Consistency Theorem | `sheaf_consistency` |
| Section 4.4 | Limit-preservation and opens-le-cover equivalences | `sheaf_consistency_preserves_limits`, `sheaf_consistency_opens_le_cover`, `sheaf_consistency_tfae` |
| Section 4.4, Remark 4.2 | Compositionality under limit-preserving property functors | `compositionality_sheaf`, `compositionality_sheaf_of_preservesLimits`, `compositionality_pairwise`, `compositionalitySheaf` |
| Section 5 (`three_view_main`) | Concrete three-view site, presheaf, gluing, and main theorem | `Site`, `siteIsoInterfaceSite`, `DesignParams`, `designPresheaf`, `designPresheaf_isSheaf`, `designSheaf`, `viewFamily`, `unique_gluing`, `concrete_three_view_gluing`, `concrete_three_view_witness`, `three_view_main` |
| Section 7, Proposition 7.1 | Pairwise sufficiency for global consistency and $\binom{n}{2}$ check count | `pairwise_compatibility_iff_lt`, `card_strict_interface_pairs`, `sheaf_unique_gluing_iff_pairwise`, `sheaf_unique_gluing_iff_pairwise_lt`, `sectionDesignPresheaf_unique_gluing_iff_pairwise`, `presheaf_fixed_cover_sheaf_iff_pairwise`, `presheaf_fixed_cover_unique_gluing_iff_pairwise` |
| Section 7, Proposition 7.2 | Unique determination of global designs over covers of `X` | `unique_global_design`, `unique_global_design_types`, `sectionDesignPresheaf_unique_global_design` |
| Section 7, Proposition 7.3 | Functorial inheritance of consistency along limit-preserving functors | `functorial_inheritance_of_consistency`, `functorial_inheritance_unique_global_design` |
| Section 7, Proposition 7.4 | Bundled machine-checkable consistency certification | `machine_checkable_consistency_certification`, `threeView_unique_global_design_witness`, `threeView_functorial_inheritance_witness` |

## Related formalizations

- **Companion Lean 4 formalization (Josh Gibson)** — Authors' companion Lean 4 formalization described in arXiv:2605.08609 (no separate public repository URL); this Lean 4 package is an independent AI-generated formalization from the paper.
