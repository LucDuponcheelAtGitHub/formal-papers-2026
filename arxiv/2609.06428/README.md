# Formalization of *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every definition, lemma, proposition, theorem,
corollary, and concrete model/counterexample in *A two-categorical Snake Lemma* by Elena Caviglia,
Luca Mesiti, and Tim Van der Linden (`arXiv:2609.06428v1`, 2026).

All declarations live inside `namespace Papers.arxiv_2609_06428` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Scope

1. **Bicategorical Z-Exactness, Normality, and Exactness (Sections 2–5)**:
   - Bizero and strong bizero objects (`IsBizero`, `IsStrongBizero`), essentially null 1-cells
     (`IsEssNull`), 2-monomorphisms (`IsTwoMono`), 2-epimorphisms (`IsTwoEpi`), 2-kernels
     (`IsTwoKernel`), and 2-cokernels (`IsTwoCokernel`), together with 1-cell duality via `Bᵒᵖ`
     and discretisation bridges for `LocallyDiscrete C`.
   - 2-z-exact bicategories (`IsTwoZExact`), normal 2-monomorphisms/2-epimorphisms, normal and
     antinormal 1-cells, short 2-exact sequences (`IsShortTwoExact`), normal image factorizations,
     the Normal Short Five Lemma, and the group-theoretic reflective example (`LAdjCat`) comparing
     abelianization and hypoabelianization (`Group.IsHypoabelian`, `Group.IsPerfect`).
   - 2-exact pairs and sequences (`IsTwoExactPair`, `IsTwoExactSeq`), dinversion (`dinversion`),
     normal chain complexes, pure configurations (`PureConfiguration`), homological self-duality
     (`IsHomologicallySelfDual`), the Third Isomorphism Theorem, homology characterizations of
     2-exactness, the Pure Snake Lemma, 2-di-exactness (`IsTwoDiExact`), bipullbacks
     (`IsBipullback`), and bipushouts (`IsBipushout`).

2. **Two-Categorical Snake Lemma, 2-Naturality, and Non-Self-Dual Generalizations (Sections 6, 7, 9.1–9.5)**:
   - Reduction of general snake ladders (`SnakeLadder`) to short-row ladders (`reducedShortLadder`),
     construction of the connecting 1-cell (`SnakeLadder.connecting`), and exactness of the
     six-term sequence (`SnakeLadder.snake_lemma_twoDiExact`), together with 1-categorical
     specializations (`snake_lemma_locallyDiscrete`, `snake_lemma_locallyDiscrete_abelian`).
   - Morphisms of pure configurations (`PureConfigurationMorphism`) and snake ladders
     (`SnakeLadderMorphism`), 2-naturality of the pure snake comparison in 2-z-exact strict
     bicategories (`existsUnique_naturalComparisonIso`), and five-square 2-naturality of the
     connecting 1-cell and six-term sequence (`SnakeLadderMorphism.naturality_snake`).
   - Non-self-dual generalizations under dinversion preservation of normality (`DinversionPreservesNormality`)
     paired with normal 2-epi closure (`SnakeLadder.snake_lemma_of_dpn_of_nec`) or normal 2-mono
     closure (`SnakeLadder.snake_lemma_of_dpn_of_nmc`).

3. **2-Categories of Abelian Categories and Saturated Models (Sections 8.1–8.5, 9.6)**:
   - Serre subcategories (`ObjectProperty.IsSerreClass`), Serre quotients (`SerreQuotient`),
     Gabriel's order isomorphism (`gabrielSerreQuotientOrderIso`), Serre saturation
     (`serreSaturation`), saturated abelian categories (`IsSaturatedAbelian`), and subobject
     detection (`IsSerreDetectedBySubobjects`).
   - Concrete saturation proofs for finitely generated modules (`FGModuleCat R`) over commutative
     Noetherian rings and coherent sheaves (`TauCeti.AlgebraicGeometry.CoherentSheaf X`) on
     Noetherian schemes via associated points and Gabriel's specialization-closed classification.
   - Explicit 5-vertex quiver-algebra counterexample (`quiverAlgR5`) refuting saturation, `(AS)`,
     and `(DPN)` symmetry on `AbCat`.
   - Strict 2-categories `AbCat` and `SatCat`, proving `IsTwoDiExact SatCat` (`instIsTwoDiExactSatCat`),
     populated non-bizero models (`SatCat.ofFGModuleCat`, `SatCat.ofCoherentSheaf`), and strictness
     of the homological hierarchy on `AbCat` (`hsd_strict_abCat`).

4. **2-Categories of Sup-Lattices, Modular Lattices, and Hilbert Subspaces (Sections 8.6, 9.7)**:
   - Complete lattices and sup-preserving maps (`SupCat`), closed lattice classes (`SupClassCat`),
     Birkhoff's pentagon (`PentagonN5`) and transposition-map modularity theorems, and the
     2-di-exact modular lattice model `SupModCat` (`instIsTwoDiExactSupModCat`), together with the
     3-element chain sharpness counterexample (`not_exists_connecting_sharpCounterexampleLadder`).
   - Closed subspaces (`ClosedSubmodule ℂ H`) of complex Hilbert spaces, Mackey's dual-modularity
     theorem (`ClosedSubmodule.isTranspositionSymmetric`), non-modularity of closed subspaces of
     `ℓ²(ℕ, ℂ)` (`ClosedSubmodule.not_isModularLattice_lp`), the non-2-di-exact Hilbert subspace
     model `SupHilCat` satisfying `DinversionPreservesNormality` (`snake_lemma_supHilCat`), and
     the finite-length Jordan–Dedekind collapse (`dinversionPreservesNormality_supClassCat_iff_isTwoDiExact`).

## Section-to-Module Mapping

| Paper Section | Module(s) | Main Contents |
|:--- |:--- |:--- |
| §2 Preliminaries | `Preliminaries.lean` | Strong bizero objects, null 1-cells, 2-monos/2-epis, 2-kernels/2-cokernels, `Bᵒᵖ`, `LocallyDiscrete` |
| §3 Normality & Short 2-Exactness | `Normality.lean`, `Hypoabelianisation.lean` | `IsTwoZExact`, normal/antinormal 1-cells, `IsShortTwoExact`, Normal Short Five Lemma, `LAdjCat` hypoabelianization example |
| §4 Exactness, Pure Snake & Di-Exactness | `Exactness.lean` | `IsTwoExactSeq`, `dinversion`, `PureConfiguration`, `IsHomologicallySelfDual`, Pure Snake Lemma, `IsTwoDiExact` |
| §5 Bipullbacks & Bipushouts | `Bipullbacks.lean` | `IsBipullback`, `IsBipushout`, normal 2-mono pullback stability, short 2-exact morphism squares |
| §6 The Two-Categorical Snake Lemma | `SnakeReduction.lean`, `SnakeLemma.lean` | Short-row reduction, `SnakeLadder.connecting`, `snake_lemma_twoDiExact`, 1-categorical specializations |
| §7 2-Naturality | `Naturality.lean` | `PureConfigurationMorphism`, `existsUnique_naturalComparisonIso`, `SnakeLadderMorphism`, `naturality_snake` |
| §8.1–8.5 & §9.6 Abelian Categories | `AbelianCategories.lean`, `QuiverCounterexamples.lean`, `CoherentAssociatedPoints.lean`, `CoherentSaturation.lean`, `AbelianModels.lean` | Serre saturation, `(AS)`, `FGModuleCat R`, `CoherentSheaf X`, `quiverAlgR5`, `AbCat`, `SatCat`, `hsd_strict_abCat` |
| §8.6 & §9.7 Sup-Lattices & Hilbert Spaces | `LatticeFoundations.lean`, `HilbertLattice.lean`, `LatticeModels.lean` | `SupCat`, `SupClassCat`, `SupModCat`, `Fin 3` sharpness counterexample, `ClosedSubmodule ℂ H`, `SupHilCat`, finite-length collapse |
| §9.1–9.5 Non-Self-Dual Snake Lemma | `Exactness.lean`, `NonSelfDualSnake.lean` | `DinversionPreservesNormality`, `IsNormalTwoEpiClosed`, `IsNormalTwoMonoClosed`, `snake_lemma_of_dpn_of_nec`, `snake_lemma_of_dpn_of_nmc` |

## Source & Attribution

- **Title**: *A two-categorical Snake Lemma*
- **Author(s)**: Elena Caviglia, Luca Mesiti, Tim Van der Linden
- **Copyright**: Copyright © 2026 Elena Caviglia, Luca Mesiti, Tim Van der Linden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06428v1 (`arXiv:2609.06428v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- **Companion Lean formalization (Elena Caviglia, Luca Mesiti, Tim Van der Linden)** ([https://github.com/tvdlinde/snake-lean](https://github.com/tvdlinde/snake-lean)) — Original Lean formalization referenced in arXiv:2609.06428; this Lean 4 package is an independent AI-generated formalization from the paper.
- [https://doi.org/10.5281/zenodo.24742089](https://doi.org/10.5281/zenodo.24742089) — Independent Lean artifact on Zenodo (A two-categorical Snake Lemma: Lean 4 formalisation) related to arXiv:2609.06428.
