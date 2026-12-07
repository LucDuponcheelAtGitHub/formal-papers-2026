# Compositions of $n$-Homomorphisms (`arXiv:2604.13619v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg, *Compositions of $n$-homomorphisms* (`arXiv:2604.13619v1`,
version dated 14 April 2026; `nfrobe.tex`).

## Source & Attribution

- **Title**: *Compositions of $n$-homomorphisms*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/2604.13619](https://arxiv.org/abs/2604.13619) (`arXiv:2604.13619v1`, `arXiv math.RA (2026)`, submitted `2026-04-15`, preprint dated 14 April 2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2604.13619.lean`, `Papers/arxiv-2604.13619/*.lean`, `PaperLib/GroupTheory/Perm/FullCycle.lean`, `PaperLib/LinearAlgebra/Matrix/FundamentalTraceIdentity.lean`, and `README.md`) are an AI-generated mathematical formalization adapted from `nfrobe.tex`. No endorsement by or affiliation with the original author is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no `megatheorem` axioms, and no unproven conjectures.
- **Generality**: All results are formalized for arbitrary unital associative rings $A$ (not assumed commutative) and arbitrary commutative rings $B, C$, with no invertibility assumption on $n!$.
- **Frobenius's fundamental trace identity**: The introductory example proves Frobenius's fundamental trace identity in full generality over arbitrary commutative rings $R$ (`PaperLib/LinearAlgebra/Matrix/FundamentalTraceIdentity.lean`), yielding `isFrobeniusHom_matrixTrace` and `isFrobeniusHom_finMatrixTrace` for all matrix sizes $n$, degree sharpness (`not_isFrobeniusHom_pred_finMatrixTrace`), and non-decomposability of $\mathrm{Tr}$ on $M_n(R)$ ($|n| \ge 2$, $R$ reduced and nontrivial) as any finite sum of non-unital ring homomorphisms (`not_exists_sum_nonUnitalRingHom_eq_matrixTrace`).
- **Formalization notes**: None.

## Section-to-Module Mapping

All declarations of the paper reside in `namespace Papers.arxiv_2604_13619` across five paper modules and the umbrella module [`Papers/arxiv-2604.13619.lean`](Papers/arxiv_2604_13619/Umbrella.lean), built on two general library modules:

| Source Section / Item | `nfrobe.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Full cycle decomposition of permutations | Prerequisite | `PaperLib.GroupTheory.Perm.FullCycle` | `Equiv.Perm.fullCycleOf`, `Equiv.Perm.allCycles`, `Equiv.Perm.decomposePermOption`, `Equiv.Perm.allCycles_optionSwap`, `Equiv.Perm.allCycles_sumCongr` |
| Frobenius's fundamental trace identity | Prerequisite | `PaperLib.LinearAlgebra.Matrix.FundamentalTraceIdentity` | `Matrix.cycleTrace`, `Matrix.sum_sign_prod_allCycles_cycleTrace_eq_zero`, `Matrix.sum_sign_prod_allCycles_cycleTrace_single_diag`, `Matrix.nonUnitalRingHom_eq_zero` |
| Cycle convention on $[7]$ & Definition 1 | Lines 195–288 | `Papers.arxiv_2604_13619.Defs` | `reflectionPerm7`, `reflectionPerm7_allCycles`, `IsCentral`, `evalCycle`, `permCycleProd`, `frobeniusMapOn`, `frobeniusMap`, `frobeniusMultilinearMap`, `frobeniusMapFinset`, `IsFrobeniusHom` |
| Proposition 1 (recursion), low-degree examples, Propositions 2–3 (symmetry), Lemma 1 (monotonicity) | Lines 234–300, 395–831 | `Papers.arxiv_2604_13619.RecursionSymmetry` | `frobeniusMap_succ`, `frobeniusMapRec`, `frobeniusMap_iff_rec`, `frobeniusMapFinset_insert`, `frobeniusMap_two`, `frobeniusMap_three`, `isFrobeniusHom_zero_iff`, `isFrobeniusHom_one_iff`, `frobHomOneEquivNonUnitalRingHom`, `isFrobeniusHom_two_iff`, `frobeniusMap_comp_perm`, `frobeniusMap_fin_equiv`, `frobeniusMap_intFinset_equiv`, `frobeniusMap_eq_zero_of_le`, `IsFrobeniusHom.mono` |
| Lemma 2 (sum formula), Theorem 1, Remark 1 sums | Lines 348–353, 383–388, 833–1177 | `Papers.arxiv_2604_13619.Sums` | `frobeniusMapOn_add`, `frobeniusMap_add`, `frobeniusMap_add_bipartition`, `frobeniusMapFinset_add`, `IsFrobeniusHom.add`, `IsFrobeniusHom.sum`, `isFrobeniusHom_sum_nonUnitalRingHom` |
| Theorem 3 (composition formula), $n = 3$ example, Theorem 2 | Lines 361–366, 1179–1736 | `Papers.arxiv_2604_13619.Composition` | `frobeniusMapFinset_comp`, `frobeniusMapOn_comp`, `frobeniusMap_comp`, `frobeniusMap_comp_two`, `frobeniusMap_comp_three`, `IsFrobeniusHom.comp` |
| Matrix trace, pseudocharacter bridge, representation characters, unit/sharpness checks | Lines 303–335, 376–393 | `Papers.arxiv_2604_13619.Examples` | `isFrobeniusHom_matrixTrace`, `isFrobeniusHom_finMatrixTrace`, `not_isFrobeniusHom_pred_finMatrixTrace`, `not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace`, `isFrobeniusHom_repTrace`, `IsAlgebraPseudocharacter`, `tensorLift`, `isFrobeniusHom_tensorLift_iff`, `isAlgebraPseudocharacter_tensorLift_iff`, `frobeniusMap_const_one`, `isFrobeniusHom_nsmul_id`, `not_isFrobeniusHom_nsmul_id_pred`, `not_isFrobeniusHom_neg_id` |
| Umbrella export, Remark 1 ring-hom composition, joint witness | Entire note | `Papers.arxiv_2604_13619` | `frobeniusMap_nonUnitalRingHom_comp`, `isFrobeniusHom_nonUnitalRingHom_comp`, `isFrobeniusHom_sum_nonUnitalRingHom_comp`, `frobeniusHom_noncomm_sum_comp_witness` |
