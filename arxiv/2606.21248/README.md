# Formalization of *Some Remarks about Integral Categories* (`arXiv:2606.21248`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yaroslav Kopylov and Max Zinchenko, *Some Remarks about Integral Categories* (`arXiv:2606.21248`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some remarks about integral categories*
- **Author(s)**: Yaroslav Kopylov, Max Zinchenko
- **Copyright**: Copyright © 2026 Yaroslav Kopylov, Max Zinchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21248 (`arXiv:2606.21248v1`); DOI: https://doi.org/10.1016/j.jalgebra.2026.08.014; Journal of Algebra (Rank #77)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of the compiled mathematical definitions, constructions, lemmas, propositions, theorems, and examples in `integral_cat.tex` (Sections 2–5, up to `\end{document}` at line 584).
- **Canonical carriers**: Built on `CategoryTheory.Preabelian` (`IsPreabelian`, `IsLeftSemiAbelian`, `IsRightSemiAbelian`, `IsSemiAbelian`, `IsLeftIntegral`, `IsRightIntegral`, `IsIntegral`, `IsLeftQuasiAbelian`, `IsRightQuasiAbelian`, `IsQuasiAbelian`), `CategoryTheory.BornLCSCat` ($\mathbf{BOR}$), `Mathlib`'s `ModuleCat`, `ComposableArrows`, `Limits`, and `MorphismProperty` calculus of fractions, and `TauCeti`'s preadditive product and full subcategory kernel/quotient infrastructure.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2606_21248`)

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2606_21248.lean` | Umbrella | Public re-export of all paper modules |
| `Papers/arxiv_2606_21248/IntegralityCriteria.lean` | Sections 2–3 | Lemma 2.1 (`lemma_2_1_i`, `lemma_2_1_ii`, `lemma_2_1_ii_unique`, `lemma_2_1_iii_pullback`, `lemma_2_1_iii_pushout`), Proposition 3.1 (`prop_3_1`), Proposition 3.2 (`prop_3_2`), Proposition 3.3 (`prop_3_3_right`, `prop_3_3_left`) |
| `Papers/arxiv_2606_21248/ExactCoupleDefs.lean` | Section 4 (setup) | `ExactCouple`, left/right cohomology $H^\mp(E, \partial)$ (`leftCohomology`, `rightCohomology`, `cohomologyComparison`), Eckmann–Hilton left/right derived diagrams, duality isomorphisms (`D₁OpIso`, `EρOpIso`, `E₁LeftOpIso`), cohomology identifications, canonical bimorphism $\omega$ (`ExactCouple.derivedComparison`) |
| `Papers/arxiv_2606_21248/ExactCoupleTheorems.lean` | Section 4 (Thms 4.1, 4.3, 4.4; Lem 4.5) | Lemma 4.5 (`lemma_4_5_left`, `lemma_4_5_right`), derived exact couples (`leftDerived`, `rightDerived`, `leftDerivedOfIntegral`, `rightDerivedOfIntegral`), Theorem 4.1 (`thm_4_1`), Theorem 4.3 (`thm_4_3`), Theorem 4.4 (`thm_4_4`) |
| `Papers/arxiv_2606_21248/IteratedExactCouples.lean` | Section 4 (Thm 4.2) | `FullBinaryTree`, `ExactCouple.IsIterablyDerivable`, `ExactCouple.derivedCoupleTree`, Theorem 4.2 (`thm_4_2`), non-vacuity witnesses on `TorsionFreeAb` (`torsionFreeStrictCouple`, `torsionFreeNonStrictCouple`) |
| `Papers/arxiv_2606_21248/RickardCategory.lean` | Section 5 (Part 1) | Ambient abelian category $\mathcal{C}$ (`TwoStepDiagram`), Rickard's subcategory $\mathcal{D}$ (`isRickardObj`, `RickardCat`), quotient/biproduct closure, explicit kernels, monomorphism reflection, right integrality, and right quasi-abelianity |
| `Papers/arxiv_2606_21248/OneSidedCounterexample.lean` | Section 5 (Part 2) | Non-left-semi-abelian witness morphism in $\mathcal{D}$ (`rickardWitnessHom`, `rickardCat_profile`), exactness profile of $\mathbf{BOR}$ (`bornLCSCat_profile`), and product counterexample $\mathcal{D} \times \mathbf{BOR}$ (`RickardProdBor`, `rickardProdBor_profile`, `exists_rightIntegral_not_rightQuasiAbelian_not_leftSemiAbelian`) |

### Shared Library Additions (`PaperLib/`)

| Module | Contents |
| --- | --- |
| `PaperLib/CategoryTheory/Preabelian/Strictness.lean` | Opposite duality for kernels/cokernels/images/coimages, `IsStrictMorphism`, `IsSemiStableKernel`, `IsSemiStableCokernel`, Rump semi-abelian equivalences, Kopylov–Wegner permanence lemmas |
| `PaperLib/CategoryTheory/Preabelian/Exactness.lean` | Induced maps on kernels/cokernels of commutative squares, `IsPreabelianExact`/`IsPreabelianCoexact` (Yakovlev equivalence), `[KW2, Lemmas 3 & 4]`, `bimorphisms` and calculi of left/right fractions |
| `PaperLib/CategoryTheory/Preabelian/Product.lean` | Componentwise inheritance of preabelian, semi-abelian, integral, and quasi-abelian properties on product categories `C × D` (`[HSW2021, Theorem 3.8]`) |
| `PaperLib/Analysis/LocallyConvex/BornologicalCategory.lean` | Category `CategoryTheory.BornLCSCat` ($\mathbf{BOR}$) of bornological locally convex real vector spaces, its preabelian and integral structure, and the Köthe counterexample showing it is not right quasi-abelian |

## Formalization Notes

Source: `integral_cat.tex` (`arXiv:2606.21248`, compiled up to `\end{document}` at line 584).
