# Metric Completion of the Bender–Brody–Müller Hamiltonian (`arXiv:2607.19067v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kejun Liu, *"Metric completion of the Bender--Brody--Müller Hamiltonian:
dilation spectrum and missing eigenstates"*, `arXiv:2607.19067v1` (2026), covering both `main.tex`
and `supp.tex` (and Figure 1).

## Source & Attribution

- **Title**: *Metric completion of the Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates*
- **Author(s)**: Kejun Liu
- **Copyright**: Copyright © 2026 Kejun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19067 (`arXiv:2607.19067v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of compiled definitions, constructions, lemmas, propositions, theorems, and
  corollaries in `main.tex`, `supp.tex`, and Figure 1 are formalized with complete proofs.

## Module Structure & Source Correspondence

| Module | Source Items | Main Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | `main.tex` eqs. `(2)`–`(3)`, `supp.tex` Lemma S1 (`lem:S-delta-domain`) | `HalfLineL2`, `TestDomain`, `rightShift`, `shiftDiff`, `bbmMetricOp`, `bbmCandidateMetric`, `testShiftDiff` |
| `MetricCompletion.lean` | `main.tex` eqs. `(13)`–`(16)`, `supp.tex` Lemma S5 (`lem:S-density`), Theorem S6 (`thm:S-completion`) | `ae_zero_of_ae_periodic_one`, `ker_shiftDiff_adjoint`, `dense_deltaTestSubmodule`, `BbmCompletion`, `completedShiftDiff` |
| `HardyPaleyWiener.lean` | `main.tex` eqs. `(4)`–`(5)`, L132; `supp.tex` eqs. `(S2)`–`(S3)`, Remark at L164 | `LowerHalfPlaneHardySpace`, `paleyWienerLowerEquiv`, `lowerToRightHardyEquiv`, `bbmBoundarySymbol`, `boundaryMetricForm`, `ker_ambientSymbolMultiplier` |
| `FormDegeneracy.lean` | `main.tex` Figure 1, eqs. `(6)`–`(8)`; `supp.tex` Theorem S2 (`thm:S-form-degeneracy`) | `cauchyHardyProbe`, `boundaryMetricForm_cauchyHardyProbe`, `integral_one_sub_cos_div_sq_add_sq`, `sInf_hardyUnitSphereFormValues`, `sInf_testDomainUnitSphereFormValues`, `not_coercive_bbmMetricOp` |
| `MellinDilation.lean` | `main.tex` L58, eqs. `(11)`, `(144)`; `supp.tex` L70, L97–103, L282–285 | `testDilation`, `testMomentum`, `commutator_testDilation_testMomentum`, `dilationCore`, `inner_shiftDiff_testDilation_eq`, `mellinUnitary`, `twoTauMulOp` |
| `Dilation.lean` | `main.tex` eqs. `(17)`–`(20)`, L236; `supp.tex` Proposition S7 (`prop:S-compat`), Theorem S8 (`thm:S-main`) | `isEssentiallySelfAdjoint_dilationCore`, `dilationClosure`, `freeBbmRealization`, `completedShiftDiff_freeBbmRealization_coe`, `spectrum_freeBbmRealization`, `pointSpectrum_freeBbmRealization`, `isPurelyAbsolutelyContinuousOn_freeBbmRealization`, `exists_isCyclicVector_freeBbmRealization`, `transportedMinimalOp`, `formalBbmCoreOp` |
| `BoundedSandwich.lean` | `main.tex` eqs. `(9)`–`(12)`, L169–173; `supp.tex` Theorem S3 (`thm:S-sandwich`), Corollary S4 (`cor:S-indefinite`) | `dilationFunctionalCalculus`, `etaSandwich`, `not_bddBelow_unitSphere_etaSandwich`, `not_isUnit_etaSandwich`, `etaSgn`, `indefinite_etaSgn`, `zero_mem_continuousSpectrum_etaSgn` |
| `DeficiencyCriterion.lean` | `supp.tex` eq. `(S14)`, Lemma S9 (`lem:S-annihilator`), Lemma S10 (`lem:S-defcriterion`) | `IsPeriodOneDistribution`, `forall_complexPairing_testShiftDiff_eq_zero_iff`, `weakDilationSub`, `mem_deficiencySubspace_transportedMinimalOp_iff`, `formalBbmCoreOpDeficiencyEquiv` |
| `Deficiency.lean` | `main.tex` L236, L251; `supp.tex` Theorem S11 (`thm:S-deficiency`), Corollary S12 (`cor:S-nonunique`) | `deficiencyPlusMode`, `deficiencyMinusMode`, `aleph0_le_deficiencyIndices_transportedMinimalOp`, `aleph0_le_deficiencyIndices_formalBbmCoreOp`, `infinite_selfAdjointRealizations_formalBbmCoreOp`, `not_isEssentiallySelfAdjoint_formalBbmCoreOp` |
| `AdjointRealSpectrum.lean` | `main.tex` L236; `supp.tex` Theorem S13 (`thm:S-realspec`) | `realForcingHarmonic`, `realAdjointEigenmode`, `aleph0_le_rank_adjoint_eigenspace_real`, `realPointSpectrum_adjoint_transportedMinimalOp`, `realPointSpectrum_adjoint_formalBbmCoreOp` |
| `MissingEigenstates.lean` | `main.tex` eq. `(21)`, L239–248; `supp.tex` Theorem S14 (`thm:S-eigenstates`), Corollary S15 (`cor:S-kill`), Section 8 | `bbmEigenfunction`, `bbmEigenfunction_zero_eq_zero_iff`, `shiftDiffFun_bbmEigenfunction_of_gt_one`, `not_exists_definesCompletedState_bbmEigenfunction`, `no_selfAdjointBbmRealization_has_bbmEigenstate`, `deBrangesXiCandidate`, `hermiteBiehlerConj_deBrangesXiCandidate`, `not_isStrictHermiteBiehler_deBrangesXiCandidate` |

Reusable unbounded-operator theory on Cayley transforms, deficiency subspaces, self-adjoint
extensions, and real-multiplication spectral PVMs was added in
`PaperLib/Analysis/UnboundedOperator/SelfAdjointExtensions.lean`.
