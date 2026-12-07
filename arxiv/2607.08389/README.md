# On $q$-Pre-Lie Algebras (`arXiv:2607.08389v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chengyang Lu and Yanyong Hong, *"On $q$-pre-Lie algebras"* (`arXiv:2607.08389v3`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

All definitions, constructions, lemmas, propositions, theorems, corollaries, and examples of the compiled preprint (`arXiv:2607.08389v3`) are formalized in `Papers/arxiv_2607_08389/` (with Section 4.1's vanishing theorem for commutative $2$-cocycles on simple Lie algebras not isomorphic to $\mathfrak{sl}_2$ formalized in `PaperLib.Algebra.Lie.Cohomology.CommutativeTwoCocycle`).

## Source & Attribution

- **Title**: *On $q$-pre-Lie algebras*
- **Author(s)**: Chengyang Lu, Yanyong Hong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.08389 (`arXiv:2607.08389v3`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Module Overview

| Module | Paper Section | Summary of Formalized Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_08389` | All | Root umbrella re-exporting all 15 modules |
| `Papers.arxiv_2607_08389.Defs` | §2.1 | `IsQPreLie` (`q ≠ 0`), `IsCompatibleQPreLie`, `IsInvariantBilinearForm`, commutative characterization (Prop. 2.3), Props. 2.4 & 2.7, `IsQPreLieAlgEquiv` |
| `Papers.arxiv_2607_08389.Constructions` | §2.1 | `halfBracketMul` (Remark 2.2(5), Eq. (4)), `fgMul` (Prop. 2.8, Cor. 2.9), `qInvDerivationMul` (Prop. 2.10), `symmFormMul` (Prop. 2.11), Prop. 2.12 (`derivationEltMul`, `derivationScalarMul`) |
| `Papers.arxiv_2607_08389.OOperators` | §2.2 | `IsQOOperator`, `IsStrongQOOperator`, Prop. 2.15, Lem. 2.16, Prop. 2.17 |
| `Papers.arxiv_2607_08389.QNovikov` | §2.3 | `IsQNovikov`, Prop. 2.20, $p$-algebras, Props. 2.23, 2.24, 2.27, Cor. 2.28, Props. 2.29 & 2.31, sharpness witnesses |
| `Papers.arxiv_2607_08389.WittAlgebra` | §3.1 | `WittAlgebra`, `W`, `IsWittWeightRep`, `IsIndecomposableLieModule`, `WittVAlpha`, `WittVBeta`, `WittVAlphaBeta`, `witt_lieEquiv_classification` |
| `Papers.arxiv_2607_08389.KaplanskySantharoubaneRays` | §3.1 | Ray rescaling & normal-form lemmas for Kaplansky–Santharoubane weight modules |
| `Papers.arxiv_2607_08389.KaplanskySantharoubane` | §3.1 | Theorem 3.1 (`witt_indecomposable_weight_rep_classification`) |
| `Papers.arxiv_2607_08389.WittModuleStructure` | §3.1 | `wittGradedMul`, Lem. 3.2, Prop. 3.3, Lem. 3.4, Prop. 3.5 |
| `Papers.arxiv_2607_08389.WittClassification` | §3.1 | Lem. 3.6, Thm. 3.7 (`wittParamMul`), Prop. 3.9, Thm. 3.10 |
| `Papers.arxiv_2607_08389.VirasoroClassification` | §3.2 | `virasoroGradedMul` on `LieAlgebra.Virasoro ℂ`, Prop. 3.11, Lem. 3.12, Thm. 3.13 (`q ≠ 2` nonexistence & `q = 2` uniqueness `halfBracketMul`) |
| `Papers.arxiv_2607_08389.SimpleLie` | §4.1 | Helmstetter's obstruction (`not_exists_isCompatibleQPreLie_one_of_isKilling`), Thm. 4.1 via `PaperLib.Algebra.Lie.Cohomology.CommutativeTwoCocycle`, `SpecialLinear.sl (Fin 3) ℂ` non-vacuity |
| `Papers.arxiv_2607_08389.Sl2RootGraded` | §4.2 | `IsRootGradedQPreLie`, `TauCeti.slTwoDiagonalCartan` root-space helpers, `halfBracketMul` & `sl2NegOneMul` examples, `sl2_adjoint_isIrreducible`, `sl2_irreducible_iso_sl2Std` |
| `Papers.arxiv_2607_08389.Sl2Derivations` | §4.2 | `sl2ParamMap`, Lem. 4.5, `sl2NegOneDetPoly`, Prop. 4.6 |
| `Papers.arxiv_2607_08389.Sl2Parametrization` | §4.2 | `sl2QDerivMul`, Prop. 4.3, Prop. 4.4, isomorphism criterion (Prop. 4.9), `sl2NonRootGradedMul` example |
| `Papers.arxiv_2607_08389.Sl2Classification` | §4 | `sl2NegOneParamEquiv`, Thm. 4.7, arbitrary-Cartan non-root-gradedness `not_isRootGradedQPreLie_of_isCartanSubalgebra_sl2NonRootGradedMul`, `exists_isCompatibleQPreLie_of_isSimple_iff`, `nonvacuity_sl2_compatible` |
