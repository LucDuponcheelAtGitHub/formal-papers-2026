# A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem (`arXiv:2607.27213`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem* (`arXiv:2607.27213`) by Michael Souza, Wagner da Rocha, and Carlile Lavor.

## Source & Attribution

- **Title**: *A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem*
- **Author(s)**: Michael Souza, Wagner da Rocha, Carlile Lavor
- **Copyright**: Copyright © 2026 Michael Souza, Wagner da Rocha, Carlile Lavor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27213 (`arXiv:2607.27213v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification & Scope

- **Axiom basis**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external or paper-specific axioms.
- **Scope**: Formalizes all compiled mathematical definitions, lemmas, Remark 1 (, proved via real-analyticity of nondegenerate lateration and Lebesgue nullity of nonzero real-analytic zero sets on open parameter loci in `EuclideanSpace ℝ (Fin p)`), the Rank-Count Theorem, and the full seven-vertex planar worked example across Sections 3–7 of the source preprint (`subproblems.tex`, `generators.tex`, `violations.tex`, `results.tex`, `example.tex`). Survey/motivational prose in `introduction.tex`, `related_works.tex`, and `conclusion.tex` contains no mathematical theorems.

## Formalization Notes

None.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2607_27213` and are built directly on canonical `Mathlib` carriers (`SimpleGraph`, `Sym2`, `ZMod 2`, `Matrix`, `EuclideanSpace ℝ (Fin K)`, `EuclideanGeometry.reflection`, `MeasureTheory.Measure`, `AnalyticOnNhd`):

| Module | Paper Source | Key Declarations |
|---|---|---|
| [`Papers/arxiv_2607_27213.lean`](Papers/arxiv_2607_27213/) | Root export | Exports all eight submodules |
| [`Defs.lean`](Papers/arxiv_2607_27213/Defs.lean) | Section 3 (`subproblems.tex`) | `IsCombinatorialDDGPOrder`, `fixingSet`, `dependencyCone`, `discretizationEdges`, `pruningEdges`, `relevantVertices`, `constrainedBranches`, `freeBranches`, `freeBranchCount`, `activeEdges` |
| [`GeneratorsAndViolations.lean`](Papers/arxiv_2607_27213/GeneratorsAndViolations.lean) | Sections 4–6 (`generators.tex`, `violations.tex`, `results.tex`) | `predecessorCliques`, `generatorRoots`, `GenIndex`, `genMask`, `maskMatrix`, `GenViolates`, `labeledViolations`, `violationMatrix`, `feasibleShiftSpace`, `branchShiftSpace_finrank_eq`, `IsMirrorCompatible`, `kernel_induced_mirrorCompatible` |
| [`Lateration.lean`](Papers/arxiv_2607_27213/Lateration.lean) | Sections 3 & 5 (`subproblems.tex`, `results.tex`) | `sphereInter`, `orientationDet`, `orientationBit`, `laterate`, `branchEmbedding`, `IsNondegenerateParams`, `fullSolutionSet`, `constrainedSolutionSet`, `natCard_fullSolutionSet` |
| [`AnalyticZeroNull.lean`](Papers/arxiv_2607_27213/AnalyticZeroNull.lean) | Section 6 (`results.tex`, Remark 1) | `volume_zeroSet_eq_zero_of_analyticOnNhd` |
| [`AnalyticLateration.lean`](Papers/arxiv_2607_27213/AnalyticLateration.lean) | Section 6 (`results.tex`, Remark 1) | `analyticOnNhd_laterate`, `analyticOnNhd_branchEmbedding` |
| [`Results.lean`](Papers/arxiv_2607_27213/Results.lean) | Section 6 (`results.tex`) | `block_admissibility`, `zero_violation_preservation`, `IsMirrorSeparated`, `mirrorDiscrepancy`, `analyticOnNhd_mirrorDiscrepancy`, `mirrorSeparation_failureSet_subset_iUnion`, `measure_mirrorSeparation_failureSet_eq_zero`, `measure_mirrorSeparation_failureSet_eq_zero_of_isOpen`, `measure_mirrorSeparation_failureSet_eq_zero_linear`, `constrainedSolutionSet_eq_coset`, `rank_count_theorem` |
| [`WorkedExampleCombo.lean`](Papers/arxiv_2607_27213/WorkedExampleCombo.lean) | Section 7.1 (`example.tex`) | `exG`, `exU`, `exOrder`, `exFreeBranchCount`, `exMaskMatrix_eq`, `exViolationMatrix_eq`, `exMem_feasibleShiftSpace`, `exRank_violationMatrix`, `exRank_fromRows` |
| [`WorkedExample.lean`](Papers/arxiv_2607_27213/WorkedExample.lean) | Section 7.2 (`example.tex`) | `exRefPos`, `exX0`, `exD`, `exD_values`, `exPos`, `exNondegenerate`, `exMirrorSeparated`, `exDeform_g5_violates`, `exDeform_g4_violates`, `exDeform_g6_violates`, `exKernelShift_c1_feasible`, `exFullSolutionSet_natCard` |
