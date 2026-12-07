# Effective codescent morphisms of Hausdorff topological spaces (`arXiv:2607.22395`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dali Zangurashvili, *"Effective codescent morphisms of Hausdorff topological spaces"* (`arXiv:2607.22395`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axiom or conjecture hypotheses.

## Formalization Notes

None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Effective codescent morphisms of Hausdorff topological spaces*
- **Author(s)**: Dali Zangurashvili
- **Copyright**: Copyright © 2026 Dali Zangurashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22395 (`arXiv:2607.22395v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

Every definition, lemma, theorem, and corollary in the compiled source `Hausdorff_spaces.tex` (`arXiv:2607.22395`, Sections 1–2) is formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2607_22395`:

- **Categorical codescent theory (Section 1)**: Precomonadic functors (`IsPrecomonadic`), codescent morphisms (`IsCodescent`), effective codescent morphisms (`IsEffectiveCodescent`) defined via the coslice cobase-change adjunction `Under.pushout p ⊣ Under.map p`, universal regular monomorphisms (`IsUniversalRegularMono`), the Janelidze–Tholen equivalence between codescent morphisms and universal regular monomorphisms in categories with equalizers (`isCodescent_iff_isUniversalRegularMono`), and coalgebra comparison criteria upgrading codescent morphisms to effective codescent morphisms (`isEffectiveCodescent_of_isCodescent_of_forall_isIso_coalgebraDesc`).
- **Category of Hausdorff spaces and reflection (Sections 1–2, Theorem 2.1, Diagram 2.2)**: The full reflective subcategory `HausCat` of `TopCat` with left-adjoint reflector `topToHaus` constructed via `T2Quotient` (`hausReflectorAdj`), reflection of `TopCat` pushouts to `HausCat` pushouts (`isPushout_hausCat_of_isPushout_topCat`, `isPushout_hausCat_of_t2Space_topCat`), characterizations of monomorphisms (`HausCat.mono_iff_injective`), epimorphisms (`HausCat.epi_iff_denseRange`), and regular monomorphisms as closed embeddings (`HausCat.isRegularMono_iff_isClosedEmbedding`), and Theorem 2.1 proving that every codescent morphism in `HausCat` is effective (`HausCat.isEffectiveCodescent_of_isCodescent`).
- **Complete separability and pushouts in `TopCat` (Section 2, Lemmas 2.2–2.5, 2.8)**: Complete separability of subsets by continuous maps into `unitInterval` (`AreCompletelySeparable`) and its Urysohn equivalence with disjoint closures in normal spaces (`areCompletelySeparable_iff_disjoint_closure`); explicit `A ∪ (E \ B)` subset decomposition and open-set characterization for pushouts along injective maps in `TopCat` (`existsUnique_union_image_of_isPushout`, `isOpen_union_image_iff_of_isPushout`); neighborhood-separation criteria for pushouts along closed embeddings (`exists_disjoint_isOpen_pushout_inl`, `exists_disjoint_isOpen_of_isPushout_cases`, `t2Space_of_isPushout_of_isClosedEmbedding`); and extension of completely separable open sets along closed embeddings into normal spaces (`extendsCompletelySeparableOpens_of_normalSpace`).
- **Main characterizations, sufficient conditions, and benchmarks (Abstract, Section 1, Theorem 2.6, Corollaries 2.7, 2.9, 2.10)**:
  - General implications `(iv) ⇒ (i) ⇒ (ii) ⇐ (iii)` for closed embeddings in `HausCat`, `(iii) ⇒ (iv)` when `E` is regular (`HausCat.preservesHausdorffPushouts_of_extendsDisjointOpens`), and the full equivalence of universal regular monomorphicity, extending completely separable open subsets, preserving Hausdorff pushouts in `TopCat`, codescent, and effective codescent when `B` is compact (`HausCat.tfae_universalRegularMono_of_compactSpace`, `HausCat.tfae_of_compactSpace`), proved via compact-range factorization and pushout pasting as in Diagram (2.4).
  - Effective codescent for clopen embeddings when `B` is compact or `E` is regular (`HausCat.isEffectiveCodescent_of_isClopenEmbedding`, `HausCat.isEffectiveCodescent_subtypeVal_of_isClopen`), for closed or arbitrary topological embeddings with compact `B` and normal `E` (`HausCat.isEffectiveCodescent_of_compactSpace_of_normalSpace`, `HausCat.isEffectiveCodescent_of_isEmbedding_of_compactSpace_of_normalSpace`), and for closed embeddings into compact Hausdorff spaces (`HausCat.isEffectiveCodescent_of_compactSpace`).
  - Concrete non-vacuity and sharpness witnesses in `HausCat`: `[0, 1] ↪ ℝ` as a non-clopen effective codescent morphism into a non-compact normal Hausdorff space (`HausCat.isEffectiveCodescent_unitIntervalInclusion`), and the closed embedding of the discrete horizontal axis into the Niemytzki tangent-disc upper half-plane as a regular monomorphism in `HausCat` that is not a codescent morphism (`HausCat.exists_isRegularMono_not_isCodescent`).

## Section-to-Module Mapping

| Paper section / result (`arXiv:2607.22395`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: coslice cobase-change adjunction, codescent, effective codescent, universal regular monomorphisms | `Papers/arxiv_2607_22395/Codescent.lean` | `IsPrecomonadic`, `IsCodescent`, `IsEffectiveCodescent`, `IsUniversalRegularMono`, `isCodescent_iff_isUniversalRegularMono` |
| Section 1 & Section 2 (Theorem 2.1, Diagram 2.2): `HausCat` reflection, regular monomorphisms, effective codescent | `Papers/arxiv_2607_22395/HausdorffCategory.lean` | `HausCat`, `hausReflectorAdj`, `isPushout_hausCat_of_isPushout_topCat`, `HausCat.isRegularMono_iff_isClosedEmbedding`, `HausCat.isEffectiveCodescent_of_isCodescent` |
| Section 2 (Lemmas 2.2–2.5, Diagram 2.1, Lemma 2.8): complete separability and `TopCat` pushout separation | `Papers/arxiv_2607_22395/Pushouts.lean` | `AreCompletelySeparable`, `areCompletelySeparable_iff_disjoint_closure`, `isOpen_union_image_iff_of_isPushout`, `exists_disjoint_isOpen_pushout_inl`, `exists_disjoint_isOpen_of_isPushout_cases`, `t2Space_of_isPushout_of_isClosedEmbedding`, `extendsCompletelySeparableOpens_of_normalSpace` |
| Abstract, Section 1 counterexample, Section 2 (Theorem 2.6, Diagram 2.4, Corollaries 2.7, 2.9, 2.10) | `Papers/arxiv_2607_22395/MainResults.lean` | `HausCat.PreservesHausdorffPushouts`, `HausCat.tfae_universalRegularMono_of_compactSpace`, `HausCat.tfae_of_compactSpace`, `HausCat.isEffectiveCodescent_of_isClopenEmbedding`, `HausCat.isEffectiveCodescent_of_compactSpace_of_normalSpace`, `HausCat.isEffectiveCodescent_of_isEmbedding_of_compactSpace_of_normalSpace`, `HausCat.isEffectiveCodescent_of_compactSpace`, `HausCat.exists_isRegularMono_not_isCodescent` |
| Paper umbrella | `Papers/arxiv_2607_22395.lean` | Re-exports all four submodules |
