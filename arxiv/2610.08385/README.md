# Formalization of `arXiv:2610.08385`: *Cayley graph diameters for fixed cycle types are eventually quasipolynomial*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Andrei Smolensky, *Cayley graph diameters for fixed cycle types are eventually quasipolynomial* (`arXiv:2610.08385`, `conjugacy_diameter_porc.tex`).

None.

## Source & Attribution

- **Title**: *Cayley graph diameters for fixed cycle types are eventually quasipolynomial*
- **Author(s)**: Andrei Smolensky
- **Copyright**: Copyright © 2026 Andrei Smolensky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08385v1 (`arXiv:2610.08385v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, remarks, and constructions in the **Introduction**, **Section 1**, and **Section 2** of `conjugacy_diameter_porc.tex` (653 compiled lines), including Theorem 1 (eventual affine PORC behavior of diameters for fixed cycle types), Lemmas 1–8, Corollary 1 (extension to finite unions of conjugacy classes), and the conjugation-invariant union counterexample (Section 2, item 3).

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no custom axioms or external axiomatized theorems, and all declarations live strictly inside `namespace Papers.arxiv_2610_08385`.

Scope notes:
- The Introduction also surveys previously published diameter formulas for specific cycle types; Section 2 items 1–2 briefly outline two additional (non-conjugation-invariant) union counterexamples citing external token-swapping tree diameter asymptotics; and Section 3 presents character-theoretic tables (`table:diameters`, `table:diameters-unions`) and empirical/conjectural small-$n$ formulas. Those literature citations, heuristic outlines, and empirical tables are outside the proven theorems formalized here.

## Mathematical Summary & Module Map

| Module | Source reference | Main formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.08385.lean` | Root export | Re-exports all 11 submodules |
| [`Basic.lean`](Papers/arxiv_2610_08385/Basic.lean) | Introduction, §1 (L65–136, L325) | `EventuallyAffinePorc`, `EventuallyAffinePorcWithSlope`, residue-affine equivalence, `EventuallyIsQuasiPolynomial` bridge, `IsNontrivialCycleType`, `cycleClass`, `unionCycleClass`, `G_n = A_n` or `S_n`, `cayleyGraph`, `wordLength`, `cayleyDiam`, `permTranspositionLength`, cycle swap-pair expansion |
| [`ConstituentWords.lean`](Papers/arxiv_2610_08385/ConstituentWords.lean) | §1 (L140–149, L177) | `ConstituentWord`, `resourceVec`, `delta`, `HasTargetType`, `supportGraph`, `IsConnected`, generator-list conversion |
| [`BaselineWords.lean`](Papers/arxiv_2610_08385/BaselineWords.lean) | §1 Lemma 1 (`lemma:baseline_word`, L152–175) | `baselineWord`, `baselineWord_hasTargetType`, `baselineWord_target_eq_delta` |
| [`WordDefect.lean`](Papers/arxiv_2610_08385/WordDefect.lean) | §1 Def 2, Lemma 2 (`def:ecs`, `lemma:connected-word-defect`, L177–207) | `restrictToSupport`, `wordDefect`, `connected_word_defect` (`E(c, s) ≥ 2f ≥ 0`), `exists_connected_decomposition` |
| [`CyclicRotation.lean`](Papers/arxiv_2610_08385/CyclicRotation.lean) | §1 Lemma 5 proof (L293–316, L405, L458–459) | `cyclic_rotation_factorization`, `exists_factorization_of_cycleType_replicate` |
| [`Dictionary.lean`](Papers/arxiv_2610_08385/Dictionary.lean) | §1 Lemmas 3–4 (`lemma:dickson`, `lemma:finite-domination`, L211–250) | `dickson_finite_pi`, `dickson_pair`, `residueRealizableSet`, `dictionary`, `finite_domination_multiplicities`, `finite_domination` |
| [`SharpBound.lean`](Papers/arxiv_2610_08385/SharpBound.lean) | §1 `eq:gamma-r`, `rmk:gamma-r-positive-rational`, Lemma 5 (`lemma:sharp-bound`) & §2 `eq:gamma-r-union` (L252–316, L451–459) | `gammaClass`, `gammaUnion`, rational LP strong duality (`union_lp_strong_duality`), positivity/rationality, `cycleClass_sharp_bound_le`, `cycleClass_sharp_bound_attained`, `union_sharp_bound_le`, `union_sharp_bound_attained` |
| [`LongCyclePeeling.lean`](Papers/arxiv_2610_08385/LongCyclePeeling.lean) | §1 Lemma 7, Remark 2, witnesses & stabilization (L339–439) | `long_cycle_peeling`, `peelCount`, `totalPeelCount`, `consecutive_long_cycle_peeling`, `card_eq_fixedPoints_add_short_add_long`, `wordLength_le_cayleyDiam_sub_of_fixedPoints`, `eventuallyAffinePorcWithSlope_of_recurrence_and_lower_bound` |
| [`Counterexample.lean`](Papers/arxiv_2610_08385/Counterexample.lean) | §2 item 3 (L481–486) | `complTranspositions`, `complThreeCycles`, `unionCounterexampleX`, `unionCounterexampleY`, `exists_conjInvariant_union_not_eventuallyIsQuasiPolynomial` |
| [`MainTheorem.lean`](Papers/arxiv_2610_08385/MainTheorem.lean) | §1 `eq:common-slope`, Lemmas 6 & 8, Theorem 1 (`thm:diameters-affine-porc`, L318–439) | `commonSlope`, `uniform_lower_certificate`, `uniform_upper_recurrence`, `diameters_eventuallyAffinePorcWithSlope`, `diameters_eventuallyAffinePorc`, `eventuallyIsQuasiPolynomial_cayleyDiam`, non-vacuity checks for `{2}`, `{3}`, `{3, 2}` |
| [`UnionClasses.lean`](Papers/arxiv_2610_08385/UnionClasses.lean) | §2 `eq:common-slope-union`, Corollary 1 (`cor:classes-unions`, L441–470) | `unionCycleLengths`, `unionSupportSize`, `unionDefect`, `commonSlopeUnion`, `union_uniform_lower_certificate`, `union_uniform_upper_recurrence`, `union_diameters_eventuallyAffinePorc`, `indexed_union_diameters_eventuallyAffinePorc`, non-vacuity checks for `{{2}, {3}}` and `{{3}, {4, 2}}` |

## Canonical Upstream Reuse

- [`PaperLib.Combinatorics.Enumerative.QuasiPolynomial`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/QuasiPolynomial.lean): `EventuallyIsQuasiPolynomial`, `EventuallyIsQuasiPolynomialOfPeriod`
- [`PaperLib.Geometry.Group.WordMetric`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Group/WordMetric.lean): `SimpleGraph.mulCayley`, `SimpleGraph.mulCayleyLeftIso`, `SimpleGraph.mulCayley_connected_iff`
- [`PaperLib.Optimization.LinearProgramming.StrongDuality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/StrongDuality.lean): `LinearProgramming.IsPrimalFeasible`, `IsDualFeasible`, `weak_duality`, `exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow`
- `TauCeti.GroupTheory.Perm.{SwapFactors,SumCongr,Partition}` and Mathlib permutation cycle / well-quasi-order libraries (`Mathlib.GroupTheory.Perm.Cycle.*`, `Mathlib.GroupTheory.SpecificGroups.Alternating`, `Mathlib.Order.WellQuasiOrder`)

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_08385'`, and `lake exe axioms --module 'Papers.arxiv_2610_08385'`.

## Related formalizations

- **Companion Lean formalization (Andrei Smolensky)** ([https://github.com/special-linear/conjugacy_diameters_porc_lean](https://github.com/special-linear/conjugacy_diameters_porc_lean)) — Original Lean formalization referenced in arXiv:2610.08385; this Lean 4 package is an independent AI-generated formalization from the paper.
