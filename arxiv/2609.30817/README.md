# Quadratic bounds for uncompletable words and matrix mortality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Quadratic bounds for uncompletable words and matrix mortality*
- **Author(s)**: Rahul Chandelkar, Samrath Singh Chadha
- **Copyright**: Copyright © 2026 Rahul Chandelkar, Samrath Singh Chadha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30817 (`arXiv:2609.30817v2`); arXiv cs.FL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems, propositions, lemmas, corollaries, and algorithmic register-work guarantees from `code-bounds-proof.tex` (`arXiv:2609.30817v2`, Sections 1–5 and Appendices A–C) are formalized in Lean 4 inside `namespace Papers.arxiv_2609_30817` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Uncompletable words (`4k^2 - 3k` upper bound)**: Proved in full generality for finite nonempty incomplete uniquely decipherable codes over arbitrary finite alphabets (`Target.quadraticBoundForGeneralCodes`, `Target.uncompletableMinLen_le_quadratic`), via both the finite-state suffix quotient (`CodeAutomaton`) and the literal flower automaton (`FlowerAutomaton`) with explicit path-deletion bijection (`FlowerPaths.deletionInsertionEquiv`) and finite Kraft completeness proof (`CodeAutomaton.kraft_eq_one_complete`).
- **Polynomial-time constructive solver (`4174 * (L + d + 1)^14`)**: Executable solver `CostFinal.solveW` certified against literal flower completeness/uncompletability and explicit register-work bounds (`CostFinal.fully_verified_construction`), plus exact output identity between the flower and quotient solvers (`FlowerAutomaton.solve_word_eq_suffix`). Compiler codegen and hardware wall-clock measurements (`app:pilot`, Table 1) lie outside the mathematical theorem scope and are not formalized.
- **Matrix mortality (`4n^2 - 3n` upper bound and `n^2 / 4` lower bound)**: Formulated directly on canonical `Matrix.jointSpectralRadius` (`PaperLib.LinearAlgebra.Matrix.JointSpectralRadius`) and `Digraph` / `Digraph.SCC` / `Digraph.IsAcyclic` (`PaperLib.Combinatorics.Digraph.*`), establishing the `4n^2 - 3n` mortality bound (`Hub.mortality_quadratic_jsr`, `HubLower.mortality_upper_and_lower`), componentwise first-return bound (`Hub.spectral_componentwise_jsr`), finite-monoid corollary (`Hub.mortality_finset_finite_monoid_quadratic`), and matching quadratic lower bounds (`HubLower.exact_omitted_code`, `HubLower.all_dimensions_quadratic_lower`) for all dimensions `n ≥ 3`.

## Canonical Shared Carriers

- `PaperLib.LinearAlgebra.Matrix.JointSpectralRadius`: `Matrix.jointSpectralRadius`, `Matrix.tendsto_jointSpectralRadius_entryL1Norm`, `Matrix.jointProductEntryL1Sup`, and `Matrix.entryL1Norm_list_prod_le_jointProductEntryL1Sup` bridged unconditionally to `Hub.SpectralAtMostOne` via `Hub.jointSpectralRadius_realMatrixSet_le_one_iff`.
- `PaperLib.Combinatorics.Digraph.Basic`, `Acyclic`, `Components`: `Digraph`, `Digraph.induce`, `Digraph.IsAcyclic`, `Digraph.SCC`, and `Digraph.toSCC` bridged via `Hub.supportDigraph`, `Hub.sameComponent_iff_toSCC_eq`, and `Hub.cycleHubProperty_iff_scc_isAcyclic`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module(s) | Key Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (, `\eqref{eq:quadratic}`) | `Statement.lean`, `QuadraticBound.lean` | `Target.IsCode`, `Target.Completable`, `Target.uncompletableMinLen`, `Target.quadraticBoundForGeneralCodes`, `Target.uncompletableMinLen_le_quadratic` |
| Section 1 & Section 4 (, `\eqref{eq:componentwise}`) | `HubPaths.lean`, `HubCode.lean`, `MatrixGrowth.lean`, `HubAssembly.lean`, `HubGraph.lean`, `HubSpectral.lean`, `HubRefined.lean`, `MortalityBridge.lean`, `Mortality.lean` | `Hub.IsHubRank`, `Hub.returnCode`, `Hub.returnCode_isCode`, `Hub.mortality_quadratic_jsr`, `Hub.mortality_finset_finite_monoid_quadratic`, `Hub.spectral_componentwise_jsr`, `HubLower.mortality_upper_and_lower` |
| Section 2.1 (, , `\eqref{eq:absence}`) | `CodeAutomaton.lean`, `FlowerAutomaton.lean`, `FlowerPaths.lean` | `CodeAutomaton.transition_binary`, `CodeAutomaton.transition_zero_iff`, `FlowerAutomaton.transition_binary`, `FlowerAutomaton.transition_zero_iff` |
| Section 2.2 (, , , , Figure 1) | `PurePowers.lean`, `CycleCompression.lean`, `FlowerCompression.lean`, `CycleCertificate.lean` | `CodeAutomaton.missing_pure_power`, `CodeAutomaton.compressed_padding`, `CodeAutomaton.compressed_mul`, `CodeAutomaton.compressed_power_eq_pow`, `CodeAutomaton.cycle_certificate` |
| Section 2.3–2.4 (, , , Figure 2, ) | `MatrixCore.lean`, `FlowerPaths.lean`, `FlowerRenewal.lean`, `KraftDeficiency.lean`, `CodeDeficiency.lean` | `sum_rotated_masses`, `CodeAutomaton.compressed_mass_le`, `FlowerPaths.deletionInsertionEquiv`, `FlowerAutomaton.adjacency_renewal`, `CodeAutomaton.short_deficient_code_word`, `CodeAutomaton.complete_of_no_deficient_length` |
| Section 2.5 (, `\eqref{eq:killed-product}`, `\eqref{eq:output-word}`) | `ExtractionDescent.lean`, `QuadraticBound.lean`, `Concrete.lean` | `CodeAutomaton.paddedWord`, `CodeAutomaton.quadratic_bound`, `Concrete.minimum_is_five`, `Concrete.T11_mul_P_mul_T11`, `Concrete.BWord_constructed_eq_zero` |
| Section 3 (, , , `\eqref{eq:bits}`) | `FiniteCache.lean`, `CachedLinearAlgebra.lean`, `CachedCodeData.lean`, `CachedDescent.lean`, `ExecutableSolver.lean`, `ExecutableExamples.lean`, `FlowerSolver.lean`, `FlowerRefinement.lean`, `InputBounds.lean`, `AlgorithmBounds.lean`, `GlobalNumericBounds.lean` | `PrefixExtraction.extractFromRange`, `CodeAutomaton.solve`, `FlowerAutomaton.solve_word_eq_suffix`, `AlgorithmBounds.prefix_scalar_bits`, `AlgorithmBounds.uniform_bits` |
| Section 3 & Appendix C (`\eqref{eq:formal-cost}`, ) | `CostModel.lean`, `CostMatrix.lean`, `CostCodeData.lean`, `CostOutput.lean`, `CostPrefix.lean`, `CostPrefixMatrix.lean`, `CostPrefixBounds.lean`, `CostPrefixPolynomial.lean`, `CostCompression.lean`, `CostDescent.lean`, `CostDescentMatrix.lean`, `CostPreprocess.lean`, `StoredCodeBridge.lean`, `CostCycleSolver.lean`, `CostInitial.lean`, `CostTotalBounds.lean`, `ConcreteCycle.lean`, `CostFinal.lean`, `CostExamples.lean` | `CostModel.Work`, `CostFinal.solveW`, `CostFinal.solveW_polynomial`, `CostFinal.fully_verified_construction`, `CostExamples.completeRun_value`, `CostExamples.cycleRun_value`, `CostExamples.missingPureRun_eq` |
| Section 5 (, , Figure 4) | `HubPaddingStates.lean`, `HubLowerMachine.lean`, `HubLowerPacking.lean`, `HubLowerWitness.lean`, `HubLowerMatrices.lean`, `HubLowerCode.lean`, `Mortality.lean` | `HubLower.exact_omitted_code`, `HubLower.sharp_binary_family`, `HubLower.padded_binary_family`, `HubLower.all_dimensions_quadratic_lower` |
| Appendix A | `MatrixCore.lean`, `QuadraticBound.lean` | `killing_rotations_product_of_power`, `four_rotations_of_mass_le_eight`, `forty_two_rotations_of_mass_le_fifteen`, `equality_threshold_counterexample`, `CodeAutomaton.uncompletable_of_mass_power` |
| Appendix B | `KraftCompleteness.lean` | `CodeAutomaton.kraft_eq_one_complete` |

## Related formalizations

- **Companion Lean 4 formalization (Rahul Chandelkar, Samrath Singh Chadha, arXiv ancillary files)** ([https://arxiv.org/src/2609.30817v2/anc](https://arxiv.org/src/2609.30817v2/anc)) — Authors' original Lean 4 formalization bundled as arXiv ancillary files with arXiv:2609.30817v2; this Lean 4 package is an independent AI-generated formalization from the paper.
