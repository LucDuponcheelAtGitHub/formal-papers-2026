# Triviality of promise polymorphisms (`arXiv:2607.27057v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuval Filmus, *"Triviality of promise polymorphisms"* (`arXiv:2607.27057v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Author**: Yuval Filmus
- **Source**: `arXiv:2607.27057v1` (https://arxiv.org/abs/2607.27057)

None.

## Source & Attribution

- **Title**: *Triviality of promise polymorphisms*
- **Author(s)**: Yuval Filmus
- **Copyright**: Copyright © 2026 Yuval Filmus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27057 (`arXiv:2607.27057v1`, `arXiv:2607.27057v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2607_27057` and are proved under standard Lean axioms with no external megatheorems or unproved hypotheses. Coordinate index sets are formalized over an arbitrary type `ι` with arbitrary (possibly infinite) coordinate alphabets `S D : ι → Type*`, using `ENat.card` for alphabet cardinalities.

- **Core notions and preliminary lemmas** (`Papers/arxiv_2607_27057/Defs.lean`):
  - Multi-sorted $n$-ary and unary polymorphisms of relation pairs (`IsPolymorphism`, `IsUnaryPolymorphism`) and row/coordinate restrictions (`restFirst`, `restSecond`, `restLast`, `swapBinary`).
  - Dictator type, box type, $\Phi$-box-triviality (`IsDictatorType`, `IsBoxType`, `IsUnaryBoxType`, `IsBoxTrivial`, `IsBoxTrivialFor`), certificate type, and $\Phi$-certificate-triviality (`IsCertificateType`, `IsCertificateTrivial`, `IsCertificateTrivialFor`).
  - Full projections (`HasFullProjections`), synchronicity (`IsSynchronous`), and the unit witness and generalized upset obstructions (`HasUnitWitnessObstruction`, `HasGenUpsetObstruction`, `hasGenUpsetObstruction_iff_compl`).
  - Downward arity closure (`\label{lem:downwards}` → `isBoxTrivialFor_of_le`) and restriction of $\Phi$ to unary polymorphisms (`\label{lem:Phi}` → `isBoxTrivialFor_iff_inter_polymorphisms`).
- **Reduction to binary arity and certificate version** (`Papers/arxiv_2607_27057/BinaryReduction.lean`):
  - Inductive arity step (`\label{lem:main-binary}` → `isBoxTrivialFor_succ_of_two`).
  - Main binary reduction for $\Phi$-box-triviality (`\label{thm:main-binary}` → `isBoxTrivialFor_forall_iff_two`).
  - Certificate-triviality binary reduction (`\label{cor:main-binary}` → `isCertificateTrivialFor_forall_iff_two`).
- **Obstruction necessity and uniform-row binary cases** (`Papers/arxiv_2607_27057/UnarySliceCases.lean`):
  - Necessity of avoiding the unit witness and generalized upset obstructions (`not_isBoxTrivialFor_two_of_unitWitness`, `not_isBoxTrivialFor_two_of_genUpset`).
  - All-dictator row restrictions (`\label{lem:all-dictator}` → `hasGenUpsetObstruction_of_all_dictator`).
  - All-box row restrictions (`\label{lem:all-box}` → `isBoxTrivial_or_unitWitness_of_all_box_restFirst`, `isBoxTrivial_or_unitWitness_of_all_box_restSecond`).
- **Mixed-row cases and main unary reduction** (`Papers/arxiv_2607_27057/UnaryReduction.lean`):
  - Mixed dictator/box row case with a non-Boolean alphabet (`\label{lem:some-non-boolean}` → `isBoxType_or_unitWitness_of_some_non_boolean`).
  - Mixed dictator/box row case with all Boolean alphabets (`\label{lem:all-boolean}` → `isBoxTrivial_or_obstruction_of_all_boolean`).
  - Main unary reduction theorem for promise polymorphisms and its obstruction-free specialization when all alphabets have size at least $3$ (`\label{thm:main-unary}` → `isBoxTrivialFor_forall_iff_one_and_no_obstruction`, `isBoxTrivialFor_forall_iff_one_of_three_le`).
- **Examples, separations, and counterexamples** (`Papers/arxiv_2607_27057/Examples.lean`):
  - Synchronicity of diagonal families (`diagonalFamily`, `isSynchronous_diagonalFamily`) and monotone-upset characterization on Boolean alphabets.
  - Ternary predicate separating $\Phi$-box-triviality for all arities from $\Phi$-certificate-triviality at arity $1$ (`boxVsCertRel`, `isBoxTrivialFor_boxVsCertRel`, `not_isCertificateTrivialFor_boxVsCertRel_one`).
  - Counterexample to unary reduction in the injective non-surjective promise setting (`injPromiseP`, `injPromiseQ`, `injPromisePhi`, `isBoxTrivialFor_injPromise_one`, `not_isBoxTrivialFor_injPromise_two`).
- **Umbrella export** (`Papers/arxiv_2607_27057.lean`): re-exports all five modules above.
