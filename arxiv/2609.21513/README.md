# Continuous Comparison of Free Simplicial Prounipotent and Pro-$p$ Resolutions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Mikhovich, *Continuous Comparison of Free Simplicial Prounipotent and Pro-$p$ Resolutions* (`arXiv:2609.21513v2`).

## Source & Attribution

- **Title**: *Continuous Comparison of Free Simplicial Prounipotent and Pro-$p$ Resolutions*
- **Author(s)**: Andrey Mikhovich
- **Copyright**: Copyright © 2026 Andrey Mikhovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21513 (`arXiv:2609.21513`, `arXiv:2609.21513v2`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of every compiled definition, construction, intermediate lemma, proposition, theorem, and corollary in `Continuous_Comparison_revised4.tex` (Sections 1–5).
- **Axioms**: Every theorem is proved using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Namespace & Carriers**: Every declaration in `Papers/arxiv_2609_21513/*.lean` is enclosed in `namespace Papers.arxiv_2609_21513` and stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProfiniteGrp`, `TauCeti.IsProP`, `TauCeti.freeProCPointed`, `OnePoint`, `FreeLieAlgebra`, `LieModule.lowerCentralSeries`, `TauCeti.NilpotentBCHGroup`, `SimplicialObject.Augmented`, `SimplexCategory`).

## Module & Section Map

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 ($\mathcal{C}_p$, $F_p(S)$, Eq. (1)) | `Papers/arxiv_2609_21513/ProPCoproduct.lean` | `ProPGrpCat`, `freeProPObj`, `proPCoprod`, `finProPCoprod`, `freeProPObj.sumIso`, `freeProPObj.sigmaIso` |
| Sec. 1 ($\mathcal{C}_k$, $F_k(S)$, Eq. (1)) | `Papers/arxiv_2609_21513/ProunipotentCategory.lean`, `Papers/arxiv_2609_21513/Instantiations.lean` | `ProunipotentGrpCat`, `prounipotentCoprodObj`, `freeProunipotentObj`, `freeProunipotentObjSumIso`, `freeProunipotentObjSigmaIso` |
| Sec. 2 (Lemma 2.1) | `Papers/arxiv_2609_21513/LinearlyCompact.lean` | `IsLinearlyCompact`, `continuous_linear_section_of_surjective` |
| Sec. 2 (Lemma 2.2, Prop. 2.3) | `Papers/arxiv_2609_21513/CompletedFreeLie.lean` | `IsPronilpotentLieAlg`, `CompletedFreeLie`, `CompletedFreeLie.existsUnique_lift`, `ProunipotentExp`, `ProunipotentExp.exists_lift_of_surjective` |
| Sec. 2 (Prop. 2.3, Cor. 2.4) | `Papers/arxiv_2609_21513/ProPCoproduct.lean`, `Papers/arxiv_2609_21513/FreeSimplicial.lean`, `Papers/arxiv_2609_21513/Instantiations.lean` | `freeProPObj.exists_lift_of_surjective`, `freeProunipotentObj_projective`, `relative_lifting` |
| Sec. 3 (Eq. (3), Prop. 3.1) | `Papers/arxiv_2609_21513/SimplicialKernel.lean` | `matchingMap`, `simplicialKernelObj`, `simplicialKernelMap`, `IsResolution`, `simplicialKernel_eq_gammaHom_mul_range`, `keuneEquiv`, `surjective_simplicialKernelMap_iff_subsingleton_mooreHomotopy`, `isClosed_simplicialKernelRange_of_compactSpace`, `isClosed_range_of_isLinearlyCompact` |
| Sec. 3 (Def. 3.2, Eq. (4), Lemma 3.3) | `Papers/arxiv_2609_21513/FreeSimplicial.lean` | `ContinuousResolutionCat`, `BasedFreeSimplicialObj`, `RelativeFreeExtension`, `simplicial_extension` |
| Sec. 4 (Eq. (5), Lemma 4.1) | `Papers/arxiv_2609_21513/SimplicialCylinder.lean` | `cylinderObj`, `cylinderInl`, `cylinderInr`, `cylinderEndpoints`, `cylinderFold`, `cylinderAug`, `cylinderRelativeFreeExtension` |
| Sec. 4 (Theorem 4.2) | `Papers/arxiv_2609_21513/ComparisonTheorem.lean` | `continuous_comparison_exists`, `continuous_comparison_cylinder_homotopy`, `simplicialHomotopyOp`, `continuous_comparison_homotopy`, `continuous_comparison_equiv` |
| Sec. 5 (Cor. 5.1, projective covers, cogroup, kernel, witnesses) | `Papers/arxiv_2609_21513/ComparisonTheorem.lean`, `Papers/arxiv_2609_21513/ProPCoproduct.lean`, `Papers/arxiv_2609_21513/Instantiations.lean`, `Papers/arxiv_2609_21513/CogroupInstantiations.lean` | `basedFree_resolution_homotopy_equiv_const`, `exists_surjective_freeProPObj`, `exists_surjective_freeProunipotentObj`, `FreeObjCogroup`, `FreeObjCogroup.homGroup`, `freeProPObjCogroup`, `freeProPObjHomGroup`, `freeProunipotentObjCogroup`, `freeProunipotentObjHomGroup`, `ker_matchingMap_succ`, `prounipotent_comparison_const_bool`, `proP_comparison_const_bool` |
