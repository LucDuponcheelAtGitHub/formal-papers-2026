# The Auslander–Reiten Conjecture for Quantum Complete Intersections

Lean 4 formalization of Weiheng Xia, *"The Auslander--Reiten conjecture for quantum complete intersections"*, `arXiv:2609.24007v1` (`arXiv:2609.24007`, `math.RA`, 2026-09-21).

## Source & Attribution

- **Title**: *The Auslander--Reiten conjecture for quantum complete intersections*
- **Author(s)**: Weiheng Xia
- **Copyright**: Copyright © 2026 Weiheng Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24007 (`arXiv:2609.24007`, formalized version `arXiv:2609.24007v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, numbered equation, and explicit calculation in `arXiv:2609.24007v1` is formalized in `namespace Papers.arxiv_2609_24007` (including the rigid-module gradability theorem of C. Amiot and S. Oppermann, *Int. Math. Res. Not.* **2013**, no. 4, Corollary 4.5, proved in `PaperLib/RingTheory/GradedAlgebra/GradedArtinAlgebra/RigidGradability.lean`).

## Module Map & Source Correspondence

| Module | Source Reference | Key Declarations (`Papers.arxiv_2609_24007.*`) |
|:--- |:--- |:--- |
| `Defs.lean` | §1 `(1.1)` (`eq:QCI`), §2.1 `(2.1)` (`eq:PBWproduct`) | `QCIAlg`, `qciGen`, `qciLift`, `QCIExp`, `qciKappa`, `qciMonomial`, `qciMonomial_mul` |
| `PBWBasis.lean` | §2.1 Lemma 2.1 (`lem:structure`, basis & dimension) | `span_qciMonomial_eq_top`, `linearIndependent_qciMonomial`, `qciBasis`, `finiteDimensional_qciAlg`, `finrank_qciAlg` |
| `Structure.lean` | §2.1 Lemma 2.1 (`lem:structure`, local, Frobenius, gradings, diagonal automorphisms) | `isLocalRing_qciAlg`, `qciFrobeniusFunctional`, `isFrobeniusFunctional_qciFrobeniusFunctional`, `isQuasiFrobenius_qciAlg`, `isSelfInjective_qciAlg`, `qciCoordPiece`, `qciCoordGradedAlgebra`, `qciDiagAut`, `qciDiagAut_mem_coordPiece` |
| `GradedAndBaseChange.lean` | §2.2 Lemma 2.2 (`lem:graded-facts`, `(2.2)` `eq:Ext-decomp`) & Lemma 2.3 (`lem:base-change`, `(2.3)` `eq:base-Ext`) | `paperShift`, `homPaperShiftDirectSumEquiv`, `enoughProjectives_graded`, `projective_iff_underlying`, `exists_finiteDimensional_gradedProjectiveResolution`, `extPaperShiftDirectSumEquiv`, `scalarExtFunctor`, `extBaseChangeEquiv`, `projective_scalarExt_iff` |
| `LeftZhangTwist.lean` | §3 Theorem 3.1 (`thm:AO`), Prop. 3.2 (`prop:diagonal`), Lemma 3.3 (`lem:twist-equivalence`), Lemma 3.4 (`lem:shift-twist`), Prop. 3.5 (`prop:twisted-Ext`, `(3.1)`), Prop. 3.6 (`prop:transport`) | `IsRigidModule`, `exists_compatible_grading_of_isRigid`, `rigid_qciDiagAut_twist_iso`, `LeftZhangTwist`, `leftZhangTwistEquivalence`, `projective_toModuleCat_leftZhangTwist_iff`, `leftZhangTwistFunctor_obj_gradedAutTwistObj_shift`, `extLeftZhangTwistSelfEquiv`, `transport_leftZhangTwist_ext_and_projective` |
| `IntermediateTwist.lean` | §4.1 Lemma 4.1 (`lem:commutative`), intermediate algebras $B_j, \sigma_j, \phi_j$, `(4.1)` (`eq:induction-invariants`), scalar extension $A_K$ | `TruncPoly`, `qciOneEquivTruncPoly`, `free_of_ext_two_zero_truncPoly`, `QCIStepAlg`, `stepDiagAut`, `stepTwistAlgEquiv`, `stepTwistAlgHom_monomial`, `stepMod_gen_smul_of_lt`, `stepMod_gen_smul_of_le`, `stepMod_monomial_smul`, `exists_step_module_transport`, `qciBaseChangeAlgEquiv` |
| `Main.lean` | §1 Theorem A, §4.1 Theorem 4.2 (`thm:main`), Cor. 4.3 (`cor:ARC`), Cor. 4.4 (`cor:LS`) | `projective_of_ext_one_two_zero`, `free_of_ext_one_two_zero`, `qci_tachikawaSecondConjecture` (`PaperLib.Algebra.TachikawaSecondConjectureFor`), `qci_auslanderReitenConjectureFor` (`PaperLib.Algebra.AuslanderReitenConjectureFor`), `LiuSchulzAlg`, `liuSchulzEquivQCI`, `finrank_liuSchulzAlg`, `isLocalRing_liuSchulzAlg`, `isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional`, `liuSchulz_projective_of_ext_one_two_zero`, `liuSchulz_rat_two_nonvacuity_witness`, `liuSchulz_rat_two_augmentation_nonprojective_witness` |
| `FourGenerator.lean` | §4.2 (`subsec:four`, $c = 4$ explicit calculation) | `FourGenB4`, `FourGenB3`, `FourGenB2`, `FourGenB1`, `fourGenSigma4`, `fourGenSigma3`, `fourGenSigma2`, `fourGenPhi4_monomial`, `fourGenPhi3_monomial`, `fourGenPhi2_monomial`, `exists_fourGen_projectivity_chain`, `fourGen_projective_of_ext_one_two_zero` |
