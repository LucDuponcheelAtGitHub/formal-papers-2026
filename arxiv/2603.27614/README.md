# Unitary, Inner Product, and Dagger Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unitary, Inner product, and Dagger categories*
- **Author(s)**: Robin Cockett, Durgesh Kumar, and Priyaa Varshinee Srinivasan
- **Source**: https://arxiv.org/abs/2603.27614
- **Source Paper License**: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Copyright**: Copyright © 2026 Robin Cockett, Durgesh Kumar, and Priyaa Varshinee Srinivasan (retained under CC-BY-4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Lean 4 formalization of *Unitary, Inner product, and Dagger categories* (`arXiv:2603.27614v1`) by
Robin Cockett, Durgesh Kumar, and Priyaa Varshinee Srinivasan.

## Source Attribution and Licensing

Adapted (AI-generated Lean 4 formalization) from:

- **Title**: *Unitary, Inner product, and Dagger categories*
- **Authors**: Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan
- **Source**: `arXiv:2603.27614v1` (<https://arxiv.org/abs/2603.27614>), submitted 2026-03-29
- **Original Copyright and License**: Copyright (c) 2026 Robin Cockett, Durgesh Kumar, Priyaa
  Varshinee Srinivasan (the author(s)). Licensed under the Creative Commons Attribution 4.0
  International License (`CC-BY-4.0`, <https://creativecommons.org/licenses/by/4.0/>), provided
  without warranties of any kind (see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications**: Mathematical definitions, examples, lemmas, propositions, theorems, and proofs
  from `ACT2026-main.tex` have been translated, adapted, and mechanized in Lean 4 on top of Mathlib,
  TauCeti, and PaperLib, together with shared-carrier counterexamples and repaired formulations
  where source statements require adjustment; no endorsement by the original authors is implied.
- **Formalization License**: The Lean 4 formalization files in this repository are licensed under
  `Apache-2.0` (see `formalization.yaml`).

## Overview and Module Architecture

The paper studies non-strict contravariant involutions (*achiral involutive categories*)
$(\mathbb{X}, (-)^\dagger, \iota)$, *unitary categories* $(\mathbb{X}, (-)^\dagger, \iota, \varphi)$,
and *inner product categories* $(\mathbb{X}, (-)^\dagger, \iota, \langle - \mid - \rangle)$,
showing that unitary structures and inner product combinators determine one another bijectively,
that every inner product category induces a strict $\dagger$-category via its unique inner adjoint
$f^* := \varphi_B f^\dagger \varphi_A^{-1}$, that unitary categories are biequivalent as a
2-category to strict $\dagger$-categories, and that isometries, unitary maps, Hermitian maps,
positive maps, and normal maps admit uniform inner-product characterizations.

The formalization is built on seven reusable library modules in
`PaperLib.CategoryTheory.Dagger.*` and three standalone paper modules under
`Papers/arxiv_2603_27614/`:

- `PaperLib.CategoryTheory.Dagger.Involutive`: achiral involutive categories
  (`CategoryTheory.InvolutiveCategory`), `daggerObj`, `daggerMap`, `involutorIso`, derived duality
  identities, strict involutive categories (`CategoryTheory.IsStrictInvolutive`), and the canonical
  bridge from `CategoryTheory.DaggerCategory`.
- `PaperLib.CategoryTheory.Dagger.InvolutiveFunctor`: coherent involutive functors
  (`CategoryTheory.InvolutiveFunctor`), identity, composition, equivalences, strict
  `DaggerFunctor` embedding, and achiral transformations (`CategoryTheory.AchiralTrans`) with cube
  tethering, split-monicity (`AchiralTrans.isSplitMono_app`), dual-tether invertibility criteria, and
  left/right whiskering.
- `PaperLib.CategoryTheory.Dagger.InvolutiveTwoCat`: strict 2-categories
  `CategoryTheory.InvolutiveCat` (all achiral transformations) and
  `CategoryTheory.InvolutiveIsoCat` (invertible/dual-tethered achiral transformations, locally
  groupoidal), plus the involutor 2-isomorphism `InvolutiveCategory.involutorTrans`.
- `PaperLib.CategoryTheory.Dagger.Unitary`: `CategoryTheory.UnitaryCategory`, unitary structure
  identities, `CategoryTheory.UnitaryFunctor`, strict 2-category `CategoryTheory.UnitaryCat`,
  pre-unitary objects `CategoryTheory.PreUnitaryObj`, the hom-category 2-adjunction
  `UnitaryCat.adjunctionHomCatEquiv`, `UnitaryCat.forgetUnitEquivalence`, and the sharp
  2-coreflection criteria `UnitaryCat.nonempty_unitEquivalence_iff` and
  `UnitaryCat.unitEquivalenceOfThin`.
- `PaperLib.CategoryTheory.Dagger.InnerProduct`: `CategoryTheory.InnerProductCategory`,
  `innerProd`, `dualInnerProd`, `[IP.2]` equivalence with double-dagger compatibility, dual inner
  product identities, redundancy of `[IP.2](b)` (`InnerProductCategory.ofIP2a`), the bijection
  `CategoryTheory.unitaryEquivInnerProduct`, and `InvolutiveFunctor.PreservesInnerProduct`.
- `PaperLib.CategoryTheory.Dagger.InnerAdjoint`: `CategoryTheory.IsInnerAdjoint`, unique inner
  adjoint `CategoryTheory.innerAdjoint`, strictification `CategoryTheory.AdjointDagger`, strict
  2-category `CategoryTheory.DaggerTwoCat`, 1-categorical equivalence
  `UnitaryCat.catEquivDaggerTwoCat`, and full 2-categorical biequivalence
  `UnitaryCat.biequivalenceDaggerTwoCat`.
- `PaperLib.CategoryTheory.Dagger.InnerSpecialMaps`: `CategoryTheory.IsInnerIsometry`,
  `CategoryTheory.IsInnerUnitary`, `CategoryTheory.IsInnerHermitian`,
  `CategoryTheory.IsInnerPositive`, `CategoryTheory.IsInnerNormal`, their `TFAE` characterizations,
  strict-dagger specializations, and normality containments.
- `Papers.arxiv_2603_27614.BasicExamples`: Section 2 and Appendix A concrete models and witnesses
  (`InverseCategory`, `Groupoid`, `PInjCat`, `RelCat`, `MatObj R`, `MatObj ℝ`, `MatObj ℂ`,
  `pivotalToInvolutiveCategory`, `compactClosedInvolutiveCategory`, `FGModuleCat K`,
  `StarAutonomousCategory`, `BooleanPoset α`, `SRGraph`, `(ℤ, ≤)`, `(Fin n, ≤)`, Remark 2.4(3),
  Remark 2.7(1), and Lemma 2.9 / Lemma A.1).
- `Papers.arxiv_2603_27614.UnitaryAndInnerProduct`: Section 3, Section 4, and Appendix B
  paper-facing theorems, `BasedFGModuleCat K` and `FGModuleCat.unitaryCategoryOfAcyclic`,
  basis-induced pre-unitary structures and basis dependence on `FGModuleCat K`, `SRGraph` and
  `ℤ` / `NonZeroInt` pre-unitary classifications, and strict separation witnesses among special maps
  in `MatObj ℂ`.
- `Papers.arxiv_2603_27614.Counterexamples`: shared-carrier counterexamples and sharp repaired
  theorems for the three mathematical slips in `ACT2026-main.tex`.

## Source-to-Lean Correspondence

| Paper item | Source location | Lean declarations |
| --- | --- | --- |
| Section 2: Achiral & strict involutive categories | `ACT2026-main.tex:L189-L200` | `CategoryTheory.InvolutiveCategory`, `CategoryTheory.IsStrictInvolutive`, `CategoryTheory.DaggerCategory.toInvolutiveCategory` |
| Example 2.1 (1a): Groupoids & inverse categories | `ACT2026-main.tex:L202-L208` | `Papers.arxiv_2603_27614.InverseCategory`, `Papers.arxiv_2603_27614.InverseCategory.instDaggerCategory`, `Papers.arxiv_2603_27614.Groupoid.ofGroupoid_eq_inverseCategory`, `Papers.arxiv_2603_27614.PInjCat` |
| Example 2.1 (1b): Category of relations | `ACT2026-main.tex:L209` | `CategoryTheory.RelCat.instDaggerCategory`, `Papers.arxiv_2603_27614.relCat_dagger_eq_unopFunctor` |
| Example 2.1 (1c): Matrices over involutive rigs & $\mathbb{C}$ | `ACT2026-main.tex:L211-L214` | `Papers.arxiv_2603_27614.MatObj`, `Papers.arxiv_2603_27614.MatObj.instDaggerCategory`, `Papers.arxiv_2603_27614.MatObj.commDaggerCategory`, `Papers.arxiv_2603_27614.MatObj.complex_dagger_ne_transpose` |
| Example 2.1 (2): $*$-autonomous & compact closed categories | `ACT2026-main.tex:L216` | `Papers.arxiv_2603_27614.pivotalToInvolutiveCategory`, `Papers.arxiv_2603_27614.compactClosedInvolutiveCategory`, `Papers.arxiv_2603_27614.FGModuleCat.involutiveCategory`, `Papers.arxiv_2603_27614.StarAutonomousCategory.toInvolutiveCategory` |
| Example 2.1 (3): Symmetric reflexive graphs ${\sf SRGraph}$ | `ACT2026-main.tex:L217-L219` | `Papers.arxiv_2603_27614.SRGraph`, `Papers.arxiv_2603_27614.SRGraph.instInvolutiveCategory`, `Papers.arxiv_2603_27614.SRGraph.daggerObj_eq_self_iff_subsingleton`, `Papers.arxiv_2603_27614.SRGraph.not_isStrictInvolutive` |
| Example 2.1 (4): $(\mathbb{Z}, \le)$ & finite ordinals | `ACT2026-main.tex:L220-L223` | `Papers.arxiv_2603_27614.Preorder.involutiveCategoryOfAntitone`, `Papers.arxiv_2603_27614.Int.instInvolutiveCategory`, `Papers.arxiv_2603_27614.Int.not_isStrictInvolutive`, `Papers.arxiv_2603_27614.Fin.instInvolutiveCategory`, `Papers.arxiv_2603_27614.Fin.isStrictInvolutive_iff` |
| Remark 2.2: Adjoint equivalence $\mathbb{X} \simeq \mathbb{X}^{\mathrm{op}}$ | `ACT2026-main.tex:L227-L231` | `Papers.arxiv_2603_27614.remark22DualityEquivalenceSymm`, `Papers.arxiv_2603_27614.remark22RightOpAdjunction`, `CategoryTheory.InvolutiveCategory.dualityEquivalenceSymm` |
| Definition 2.3: Achiral involutive functors & composition | `ACT2026-main.tex:L233-L242` | `CategoryTheory.InvolutiveFunctor`, `CategoryTheory.InvolutiveFunctor.id`, `CategoryTheory.InvolutiveFunctor.comp` |
| Remark 2.4: Preservator coherence & non-invertibility witness | `ACT2026-main.tex:L244-L252` | `CategoryTheory.DaggerFunctor.toInvolutiveFunctor`, `Papers.arxiv_2603_27614.remark24EmptyPreservatorNatTrans`, `Papers.arxiv_2603_27614.remark2_4_nonIso_preservator_coherent` |
| Definition 2.5: Achiral transformations & cube tethering | `ACT2026-main.tex:L254-L261` | `CategoryTheory.AchiralTrans`, `CategoryTheory.AchiralTrans.ofTether`, `Papers.arxiv_2603_27614.def2_5_achiralTrans_tether_cube` |
| Lemma 2.6: Tethering & split-monicity (with counterexamples & repair) | `ACT2026-main.tex:L265-L273` | `CategoryTheory.AchiralTrans.isSplitMono_app`, `CategoryTheory.AchiralTrans.isIso_iff_dualTether`, `Papers.arxiv_2603_27614.erratum_lemma2_6_tether_not_iso_relCat`, `Papers.arxiv_2603_27614.erratum_lemma2_6_tether_not_iso_matObj`, `Papers.arxiv_2603_27614.repaired_lemma2_6_and_prop2_8` |
| Remark 2.7: Dagger tethering & unitary natural isomorphisms | `ACT2026-main.tex:L276-L285` | `CategoryTheory.achiralTrans_dagger_isometry`, `Papers.arxiv_2603_27614.remark2_7_invertible_achiral_dagger_iff`, `Papers.arxiv_2603_27614.erratum_lemma2_6_tether_not_iso_relCat` |
| Proposition 2.8: 2-categories `InvolutiveCat` & `InvolutiveIsoCat` | `ACT2026-main.tex:L292-L294` | `CategoryTheory.InvolutiveCat`, `CategoryTheory.InvolutiveIsoCat`, `CategoryTheory.InvolutiveIsoCat.isLocallyGroupoid`, `Papers.arxiv_2603_27614.erratum_prop2_8_not_isLocallyGroupoid`, `Papers.arxiv_2603_27614.repaired_lemma2_6_and_prop2_8` |
| Lemma 2.9: Involutor is an achiral transformation | `ACT2026-main.tex:L298-L300` | `CategoryTheory.InvolutiveCategory.involutorTrans`, `CategoryTheory.InvolutiveCategory.isIso_involutorTrans`, `Papers.arxiv_2603_27614.lemma2_9_involutor_achiral_iso` |
| Section 3: Unitary categories (`[U.1]`, `[U.2]`) | `ACT2026-main.tex:L311-L318` | `CategoryTheory.UnitaryCategory`, `CategoryTheory.unitaryIso`, `Papers.arxiv_2603_27614.sec3_unitaryCategory_axioms` |
| Lemma 3.1: Unitary structure map identities (i)–(iv) | `ACT2026-main.tex:L319-L323` | `Papers.arxiv_2603_27614.lemma3_1_unitary_identities`, `CategoryTheory.UnitaryCategory.daggerMap_unitaryIso_hom` |
| Example 3.2: Dagger categories, `FGModuleCat K`, and $(\mathbb{Z}, \le)$ | `ACT2026-main.tex:L325-L333` | `Papers.arxiv_2603_27614.example3_2_1_dagger_unitaryIso_eq_refl`, `Papers.arxiv_2603_27614.BasedFGModuleCat`, `Papers.arxiv_2603_27614.example322BasedFGModuleCatUnitaryCategory`, `Papers.arxiv_2603_27614.FGModuleCat.unitaryCategoryOfAcyclic`, `Papers.arxiv_2603_27614.FGModuleCat.basisPreUnitaryObj`, `Papers.arxiv_2603_27614.example322FGModuleCatPreUnitaryEquiv`, `Papers.arxiv_2603_27614.example3_2_2_fgModuleCat_basis_dependence`, `Papers.arxiv_2603_27614.example3_2_3_int_isEmpty_unitaryCategory` |
| Definition 3.3: Unitary functors | `ACT2026-main.tex:L335-L339` | `CategoryTheory.InvolutiveFunctor.IsUnitary`, `CategoryTheory.UnitaryFunctor` |
| Remark 3.4: Preservator determination & strict-dagger preservation | `ACT2026-main.tex:L341-L347` | `Papers.arxiv_2603_27614.remark3_4_1_preservator_eq_of_isUnitary`, `Papers.arxiv_2603_27614.remark3_4_2_dagger_preservator_eq_id` |
| Lemma 3.5: Unitary functors on $\dagger$-categories & preservator uniqueness | `ACT2026-main.tex:L349-L357` | `Papers.arxiv_2603_27614.lemma3_5_unitaryFunctor_properties`, `Papers.arxiv_2603_27614.lemma35DaggerFunctorEquivUnitaryFunctor`, `CategoryTheory.UnitaryFunctor.equivDaggerFunctor`, `CategoryTheory.UnitaryFunctor.ext_toFunctor` |
| Lemma 3.6: Strict 2-category ${\sf UNITARY}$ | `ACT2026-main.tex:L360-L369` | `CategoryTheory.UnitaryCat`, `Papers.arxiv_2603_27614.lemma3_6_unitaryCat_strictTwoCategory` |
| Construction ${\sf Unitary}(\mathbb{X})$ of pre-unitary objects | `ACT2026-main.tex:L373-L397` | `CategoryTheory.PreUnitaryObj`, `CategoryTheory.PreUnitaryObj.instUnitaryCategory`, `CategoryTheory.InvolutiveFunctor.mapPreUnitary`, `CategoryTheory.UnitaryFunctor.mapPreUnitary` |
| Example 3.7: Pre-unitary objects in $\dagger$-categories, ${\sf SRGraph}$, and $\mathbb{Z}$ | `ACT2026-main.tex:L382-L388` | `Papers.arxiv_2603_27614.example3_7_1_dagger_preUnitary_iff_hermitian`, `Papers.arxiv_2603_27614.example371DaggerEmbedding`, `Papers.arxiv_2603_27614.example3_7_1_dagger_full_embedding`, `Papers.arxiv_2603_27614.example3_7_2_srGraph_preUnitary_iff_subsingleton`, `Papers.arxiv_2603_27614.example373IntPreUnitaryUnique`, `Papers.arxiv_2603_27614.example3_7_3_nonZeroInt_preUnitary_isEmpty` |
| Proposition 3.8: 2-adjunction & coreflection analysis | `ACT2026-main.tex:L399-L403` | `CategoryTheory.UnitaryCat.adjunctionHomCatEquiv`, `CategoryTheory.UnitaryCat.forgetUnitEquivalence`, `CategoryTheory.UnitaryCat.nonempty_unitEquivalence_iff`, `CategoryTheory.UnitaryCat.unitEquivalenceOfThin`, `Papers.arxiv_2603_27614.erratum_prop3_8_unit_not_equivalence_relCat`, `Papers.arxiv_2603_27614.erratum_prop3_8_no_unitary_equivalence_twoGroupoid`, `Papers.arxiv_2603_27614.repairedProp38AdjunctionAndCoreflectionCriteria`, `Papers.arxiv_2603_27614.repairedProp38UnitaryCat` |
| Definition 4.1: Inner product category & dual inner product | `ACT2026-main.tex:L410-L432` | `CategoryTheory.InnerProductCategory`, `CategoryTheory.innerProd`, `CategoryTheory.dualInnerProd`, `Papers.arxiv_2603_27614.def4_1_innerProduct_axioms`, `Papers.arxiv_2603_27614.erratum_def4_1_ip2b_literal_false_relCat`, `Papers.arxiv_2603_27614.erratum_def4_1_ip2b_literal_false_matObj`, `Papers.arxiv_2603_27614.repaired_def4_1_ip2b_swapped` |
| Lemma 4.2: Equivalence of `[IP.2]` with double-dagger law `[IP.2](c)` | `ACT2026-main.tex:L435-L442` | `CategoryTheory.ip2_equiv_double_dagger`, `Papers.arxiv_2603_27614.lemma4_2_double_dagger_inner_product_iff` |
| Lemma 4.3: Dual inner product identities (i)–(iii) | `ACT2026-main.tex:L446-L453` | `CategoryTheory.dualInnerProd_precomp`, `CategoryTheory.innerProd_dagger_dagger`, `CategoryTheory.daggerMap_innerProd`, `Papers.arxiv_2603_27614.lemma4_3_inner_identities` |
| Definition 4.4: Inner-product-preserving involutive functors | `ACT2026-main.tex:L455-L458` | `CategoryTheory.InvolutiveFunctor.PreservesInnerProduct`, `CategoryTheory.InnerProductFunctor` |
| Lemma 4.5: Every unitary category is an inner product category | `ACT2026-main.tex:L464-L491` | `CategoryTheory.UnitaryCategory.toInnerProductCategory`, `CategoryTheory.UnitaryCategory.dualInnerProd_eq`, `Papers.arxiv_2603_27614.lemma4_5_unitary_to_innerProduct` |
| Proposition 4.6: Inner product induces unitary structure & `[IP.2](b)` redundancy | `ACT2026-main.tex:L495-L517` | `CategoryTheory.InnerProductCategory.toUnitaryCategory`, `CategoryTheory.InnerProductCategory.ofIP2a`, `Papers.arxiv_2603_27614.prop4_6_innerProduct_to_unitary`, `Papers.arxiv_2603_27614.prop46IP2bRedundantOfIP2a` |
| Theorem 4.7: Bijection between unitary and inner product structures | `ACT2026-main.tex:L519-L524` | `CategoryTheory.unitaryEquivInnerProduct`, `Papers.arxiv_2603_27614.thm47UnitaryEquivInnerProduct` |
| Lemma 4.8: Functorial equivalence & groupoid/`RelCat` inner products | `ACT2026-main.tex:L528-L535` | `CategoryTheory.InvolutiveFunctor.preservesInnerProduct_iff_isUnitary`, `Papers.arxiv_2603_27614.lemma4_8_innerProductPreserving_iff_isUnitary`, `Papers.arxiv_2603_27614.sec4_groupoid_innerProd_eq_comp_inv`, `Papers.arxiv_2603_27614.sec4_relCat_innerProd_eq_comp_dagger` |
| Definition 4.9: Inner adjoint of a morphism | `ACT2026-main.tex:L541-L544` | `CategoryTheory.IsInnerAdjoint`, `CategoryTheory.innerAdjoint` |
| Lemma 4.10: Existence, uniqueness, and laws (i)–(iv) of inner adjoints | `ACT2026-main.tex:L548-L594` | `CategoryTheory.existsUnique_isInnerAdjoint`, `Papers.arxiv_2603_27614.lemma4_10_innerAdjoint_existsUnique_and_laws` |
| Proposition 4.11: Induced adjoint $\dagger$-category & isomorphism $V_{\mathbb{X}}$ | `ACT2026-main.tex:L601-L622` | `CategoryTheory.AdjointDagger`, `CategoryTheory.InnerProductCategory.toAdjointDagger`, `Papers.arxiv_2603_27614.prop4_11_adjointDagger_category` |
| Proposition 4.12: Biequivalence between `UnitaryCat` and `DaggerTwoCat` | `ACT2026-main.tex:L625-L630` | `CategoryTheory.DaggerTwoCat`, `CategoryTheory.UnitaryCat.catEquivDaggerTwoCat`, `CategoryTheory.UnitaryCat.biequivalenceDaggerTwoCat`, `Papers.arxiv_2603_27614.prop412UnitaryBiequivalenceDaggerTwoCat` |
| Definition 4.13: Isometries in an inner product category | `ACT2026-main.tex:L638-L642` | `CategoryTheory.IsInnerIsometry`, `CategoryTheory.IsInnerIsometry.comp` |
| Lemma 4.14: Equivalent characterizations (i)–(iii) of isometries | `ACT2026-main.tex:L644-L661` | `CategoryTheory.isInnerIsometry_iff_conj_unitaryIso`, `CategoryTheory.isInnerIsometry_iff_comp_innerAdjoint`, `Papers.arxiv_2603_27614.lemma4_14_isometry_tfae` |
| Lemma 4.15: Equivalent characterizations (i)–(iv) of unitary isomorphisms | `ACT2026-main.tex:L665-L690` | `CategoryTheory.isInnerIsometry_iso_tfae`, `Papers.arxiv_2603_27614.lemma4_15_unitary_iso_tfae` |
| Definition 4.16: Unitary maps in an inner product category | `ACT2026-main.tex:L691-L693` | `CategoryTheory.IsInnerUnitary`, `Papers.arxiv_2603_27614.matObj_isometry_not_unitary` |
| Lemma 4.17: Unitarity under dagger, and unitarity of $\varphi_A$ and $\iota_A$ | `ACT2026-main.tex:L695-L728` | `CategoryTheory.isInnerUnitary_daggerMap_iff`, `CategoryTheory.isInnerIsometry_ipUnitaryIso`, `CategoryTheory.isInnerIsometry_involutorIso`, `Papers.arxiv_2603_27614.lemma4_17_unitary_map_properties` |
| Definition 4.18: Hermitian endomorphisms | `ACT2026-main.tex:L731-L734` | `CategoryTheory.IsInnerHermitian`, `Papers.arxiv_2603_27614.matObj_unitary_not_hermitian` |
| Lemma 4.19: Equivalent characterizations (i)–(iii) of Hermitian maps | `ACT2026-main.tex:L736-L749` | `CategoryTheory.isInnerHermitian_iff_comm_unitaryIso`, `CategoryTheory.isInnerHermitian_iff_eq_innerAdjoint`, `Papers.arxiv_2603_27614.lemma4_19_hermitian_tfae` |
| Definition 4.20: Positive and normal maps | `ACT2026-main.tex:L751-L757` | `CategoryTheory.IsInnerPositive`, `CategoryTheory.IsInnerNormal`, `Papers.arxiv_2603_27614.matObj_hermitian_not_positive_not_unitary`, `Papers.arxiv_2603_27614.matObj_normal_strict_containment` |
| Remark 4.21: Positive maps in strict $\dagger$-categories | `ACT2026-main.tex:L759-L760` | `CategoryTheory.isInnerPositive_dagger_iff`, `Papers.arxiv_2603_27614.remark4_21_positive_in_daggerCategory` |
| Lemma 4.22: Hermitian and unitary endomorphisms are normal | `ACT2026-main.tex:L762-L769` | `CategoryTheory.IsInnerHermitian.isInnerNormal`, `CategoryTheory.IsInnerUnitary.isInnerNormal`, `Papers.arxiv_2603_27614.lemma4_22_hermitian_and_unitary_imp_normal` |
| Appendix A, Figure 1 & Lemma A.1 (`5.1`): Right whiskering & involutor 2-cell | `ACT2026-main.tex:L795-L834` | `CategoryTheory.AchiralTrans.whiskerRight`, `CategoryTheory.InvolutiveCategory.involutorTrans`, `Papers.arxiv_2603_27614.lemma2_9_involutor_achiral_iso` |
| Appendix B, Definition B.1 (`6.1`): Typed diagrams for `[IP.1]`–`[IP.4]` | `ACT2026-main.tex:L839-L917` | `CategoryTheory.InnerProductCategory`, `Papers.arxiv_2603_27614.def4_1_innerProduct_axioms`, `Papers.arxiv_2603_27614.repaired_def4_1_ip2b_swapped` |
| Appendix B, Lemma B.2 (`6.2`): Proof of dual inner product identities | `ACT2026-main.tex:L919-L948` | `Papers.arxiv_2603_27614.lemma4_3_inner_identities` |
| Appendix B, Lemma B.3 (`6.3`): Proof of `[IP.2]` double-dagger equivalence | `ACT2026-main.tex:L951-L987` | `CategoryTheory.ip2_equiv_double_dagger`, `Papers.arxiv_2603_27614.lemma4_2_double_dagger_inner_product_iff` |
| Appendix B, Lemma B.4 (`6.4`): Proof of functorial equivalence | `ACT2026-main.tex:L989-L1010` | `Papers.arxiv_2603_27614.lemma4_8_innerProductPreserving_iff_isUnitary` |
| Appendix B, Lemma B.5 (`6.5`): Proof of normality containments | `ACT2026-main.tex:L1015-L1039` | `Papers.arxiv_2603_27614.lemma4_22_hermitian_and_unitary_imp_normal` |

## Formalization Notes

### Lemma 2.6, Remark 2.7(1), and Proposition 2.8: Tethering Forces Split Monomorphisms, Not Isomorphisms

In Lemma 2.6 (`ACT2026-main.tex:L265-L273`), Remark 2.7(1) (`ACT2026-main.tex:L280-L281`), and
Proposition 2.8 (`ACT2026-main.tex:L292-L294`), the paper claims that the cube tethering equations
of Definition 2.5 (`ACT2026-main.tex:L254-L261`) force every achiral transformation
$\alpha : (F, \gamma) \Rightarrow (G, \gamma')$ to be a natural isomorphism (and a unitary natural
isomorphism on $\dagger$-categories), so that ${\sf aChiral}$ has only invertible 2-cells. In the
proof of Lemma 2.6 (`ACT2026-main.tex:L272`), both the bottom square and the right-hand square of
the cube are conjugate to the *same* one-sided equation $\alpha_X \alpha_X^\dagger = 1_{F(X)}$
(in diagrammatic composition order), making $\alpha_X$ a split monomorphism (a dagger isometry on
strict $\dagger$-categories) rather than a two-sided isomorphism.

- **Shared-carrier counterexamples** (`Papers/arxiv_2603_27614/Counterexamples.lean`):
  `Papers.arxiv_2603_27614.erratum_lemma2_6_tether_not_iso_relCat` constructs an achiral
  transformation between constant $\dagger$-functors into `RelCat.{0}` via the inclusion
  `Fin 2 ↪ Fin 3` that satisfies all cube tethering squares (`IsIsometry`), yet is neither unitary
  nor invertible (`¬ IsIso α`). `Papers.arxiv_2603_27614.erratum_lemma2_6_tether_not_iso_matObj`
  constructs an analogous non-invertible achiral transformation $[1, 0] : \langle 1 \rangle \to
  \langle 2 \rangle$ in the complex matrix category `MatObj ℂ`, and
  `Papers.arxiv_2603_27614.erratum_prop2_8_not_isLocallyGroupoid` proves
  `¬ Bicategory.IsLocallyGroupoid InvolutiveCat.{0, 1}`.
- **Sharp repaired theorems**: `Papers.arxiv_2603_27614.repaired_lemma2_6_and_prop2_8` proves
  that every achiral transformation is componentwise `IsSplitMono`, characterizes invertibility by
  either the dual tether (`AchiralTrans.isIso_iff_dualTether`) or componentwise epimorphism
  (`AchiralTrans.isIso_iff_forall_epi`), and shows that restricting 2-cells to dual-tethered achiral
  transformations yields the locally groupoidal strict $(2,1)$-category
  `CategoryTheory.InvolutiveIsoCat` (`InvolutiveIsoCat.isLocallyGroupoid`). Similarly,
  `Papers.arxiv_2603_27614.remark2_7_invertible_achiral_dagger_iff` characterizes invertible
  achiral transformations between $\dagger$-functors by componentwise unitarity.

### Example 3.2(2): Direct Unitary Structure on Finite-Dimensional Vector Spaces

In Example 3.2(2) (`ACT2026-main.tex:L328`), choosing bases gives isomorphisms $V \cong V^*$ that
assemble into a unitary structure. In dependent type theory without set-theoretic foundation on
`Type u`, equality $V = V^*$ cannot be ruled out (`FGModuleCat K` admits non-well-founded models
with $V = V^*$ where $\iota_V$ has no square root, so no unconditional `UnitaryCategory`
instance on `FGModuleCat.involutiveCategory K` is provable under standard Lean axioms alone).
We formalize Example 3.2(2) in three complementary ways in
`Papers/arxiv_2603_27614/UnitaryAndInnerProduct.lean`:

- `Papers.arxiv_2603_27614.BasedFGModuleCat` (`example322BasedFGModuleCatUnitaryCategory`)
  equips finite-dimensional vector spaces with chosen finite bases (`(V, n, b)` with dual basis
  on `daggerObj`), carrying an unconditional `UnitaryCategory` instance directly via
  `FGModuleCat.basisDualIso b` and an equivalence `BasedFGModuleCat.equivFGModuleCat` to
  `FGModuleCat K`.
- `Papers.arxiv_2603_27614.FGModuleCat.unitaryCategoryOfAcyclic` constructs a direct
  `UnitaryCategory` instance on `(FGModuleCat K, FGModuleCat.involutiveCategory K)` itself under
  the ZFC-foundation acyclicity hypothesis `(daggerObj^[n] V) ≠ V` for `0 < n`.
- `Papers.arxiv_2603_27614.example322FGModuleCatPreUnitaryEquiv` and
  `example3_2_2_fgModuleCat_basis_dependence` exhibit the equivalence
  `PreUnitaryObj (FGModuleCat K) ≌ FGModuleCat K` and basis-dependence on `ℚ¹`.

### Proposition 3.8: 2-Adjunction Versus 2-Coreflection Equivalence in `UnitaryCat`

In Proposition 3.8 (`ACT2026-main.tex:L399-L403`), the paper states the 2-adjunction
${\sf UNITARY}(\mathbb{U}, {\sf Unitary}(\mathbb{X})) \simeq {\sf aChiral}(\mathcal{I}(\mathbb{U}),
\mathbb{X})$ together with ${\sf Unitary}(\mathcal{I}(\mathbb{U})) \simeq \mathbb{U}$, concluding
that ${\sf Unitary}$ is a 2-coreflection. While the hom-category 2-adjunction holds strictly and
the underlying involutive unit $\mathcal{I}(\eta_{\mathbb{U}})$ is always an equivalence in
`InvolutiveCat`, an equivalence ${\sf Unitary}(\mathcal{I}(\mathbb{U})) \simeq \mathbb{U}$ inside
${\sf UNITARY}$ requires pre-unitary structures $(X, h)$ to be connected to $(Y, \varphi_Y)$ by
achiral (hence isometric/unitary) 2-cells satisfying $u \varphi_Y u^\dagger = h$.

- **Shared-carrier counterexamples** (`Papers/arxiv_2603_27614/Counterexamples.lean`):
  `Papers.arxiv_2603_27614.erratum_prop3_8_unit_not_equivalence_relCat` proves that on
  `U = UnitaryCat.of RelCat.{0}`, the swap involution on `ULift Bool` defines a pre-unitary object
  that is not unitarily congruent to $(Y, 1_Y)$ for any $Y$, refuting invertibility of the unit in
  `UnitaryCat`. Stronger still,
  `Papers.arxiv_2603_27614.erratum_prop3_8_no_unitary_equivalence_twoGroupoid` proves that for
  the two-element groupoid `TwoGroupoid`, `Bicategory.Equivalence (Unitary(ℐ(U))) U` is `IsEmpty`
  (no equivalence in `UnitaryCat` exists at all, even ignoring the unit).
- **Sharp repaired theorems**:
  `Papers.arxiv_2603_27614.repairedProp38AdjunctionAndCoreflectionCriteria` establishes all
  four components in arbitrary object/morphism universes `(U : UnitaryCat.{v₁, u₁})` and
  `(X : InvolutiveCat.{v₂, u₂})`:
  (1) the hom-category 2-adjunction equivalence,
  (2) the unconditional underlying involutive equivalence,
  (3) the necessary and sufficient unitary-congruence orbit criterion, and
  (4) unconditional coreflection for thin unitary categories (`[Quiver.IsThin U.carrier]`).
  `Papers.arxiv_2603_27614.repairedProp38UnitaryCat` provides the corresponding bundled
  `UnitaryCat.{u, u}` specialization using `UnitaryCat.adjunctionHomCatEquiv`,
  `UnitaryCat.forgetUnitEquivalence`, `UnitaryCat.nonempty_unitEquivalence_iff`, and
  `UnitaryCat.unitEquivalenceOfThin`.

### Definition 4.1 and Definition B.1: Argument Swap in Axiom `[IP.2](b)`

In Definition 4.1 (`ACT2026-main.tex:L417`) and the prose line of Definition B.1
(`ACT2026-main.tex:L860`), axiom `[IP.2](b)` is printed without swapping $f$ and $g$ as
$\iota \langle f \mid g \rangle^\dagger = \langle f \mid g \rangle$. For general cospans
$f : A \to X$ and $g : B \to X$, the left-hand side has type $B \to A^\dagger$ while the
right-hand side has type $A \to B^\dagger$; moreover, the paper's own commutative diagram in
Definition B.1 (`ACT2026-main.tex:L873-L879`), the proof of Lemma 4.5 (`ACT2026-main.tex:L483`),
the proof of Lemma B.2(iii) (`ACT2026-main.tex:L946`), and the proof of Lemma B.3
(`ACT2026-main.tex:L964`) all state and use the swapped equation
$\iota_B \langle f \mid g \rangle^\dagger = \langle g \mid f \rangle$.

- **Shared-carrier counterexamples** (`Papers/arxiv_2603_27614/Counterexamples.lean`): even when
  restricted to parallel maps $f, g : A \to X$ (where $A = B$ makes the literal equation
  well-typed), `Papers.arxiv_2603_27614.erratum_def4_1_ip2b_literal_false_relCat` and
  `Papers.arxiv_2603_27614.erratum_def4_1_ip2b_literal_false_matObj` refute
  $\iota_A \langle f \mid g \rangle^\dagger = \langle f \mid g \rangle$ in `RelCat.{0}` and
  `MatObj ℂ`, respectively.
- **Sharp repaired theorems**: `CategoryTheory.InnerProductCategory` and
  `Papers.arxiv_2603_27614.repaired_def4_1_ip2b_swapped` formalize the swapped identity
  `(involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f`, characterize when the
  unswapped parallel identity holds (`innerProd f₂ f₁ = innerProd f₁ f₂`), and prove in
  `Papers.arxiv_2603_27614.prop46IP2bRedundantOfIP2a` (`InnerProductCategory.ofIP2a`,
  corresponding to `ACT2026-main.tex:L515-L517`) that `[IP.2](b)` is derivable from `[IP.1]`,
  `[IP.2](a)`, `[IP.3]`, and `[IP.4]`.

### Definition 4.4 and Lemma 4.8: Parallel Versus General Cospan Inner-Product Preservation

Definition 4.4 (`ACT2026-main.tex:L455-L458`) and the proof of Lemma B.4
(`ACT2026-main.tex:L995-L1003`) write inner-product preservation on parallel morphisms
$f, g : A \to X$ as $\langle F(f) \mid F(g) \rangle = F(\langle f \mid g \rangle) \gamma_A$,
whereas general cospans $f : A \to X, g : B \to X$ have $\gamma_B$ on the right. In
`CategoryTheory.InvolutiveFunctor.PreservesInnerProduct` we state the general cospan equation
`innerProd (F.map f) (F.map g) = F.map (innerProd f g) ≫ (F.preservatorIso B).hom`, and in
`Papers.arxiv_2603_27614.lemma4_8_innerProductPreserving_iff_isUnitary` we prove via `List.TFAE`
that general cospan preservation, parallel-map preservation, and unitarity `F.IsUnitary` are all
equivalent.
