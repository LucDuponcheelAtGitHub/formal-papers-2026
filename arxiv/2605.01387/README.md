# Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Małgorzata Nowak-Kępczyk's preprint *Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras* (`arXiv:2605.01387v4`, `Stack_simplified.tex`).

## Source & Attribution

- **Title**: *Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
- **Author(s)**: Małgorzata Nowak-Kępczyk
- **Copyright**: Copyright © 2026 Małgorzata Nowak-Kępczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01387 (`arXiv:2605.01387v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2605_01387/Preliminaries.lean`](Papers/arxiv_2605_01387/Preliminaries.lean) | Maximal commutative subalgebras, Courter-like subalgebras, conjugation invariance, local Artinian structure, and primary decomposition into local maximal commutative blocks |
| [`Papers/arxiv_2605_01387/LoewyForm.lean`](Papers/arxiv_2605_01387/LoewyForm.lean) | Loewy filtration $J^k K^n$, nilpotency degree, Loewy signature, adapted-basis lower block triangularity, and `\label{prop:full-bottom-left-block}` |
| [`Papers/arxiv_2605_01387/LocalBounds.lean`](Papers/arxiv_2605_01387/LocalBounds.lean) | Combinatorial bounds $F_r$ and $D_r(n)$, Laffey signature bound `\label{prop:laffey-signature}`, numerical profile `L_3(n)`, and $n \le 13$ vs. `L_3(14) = 13` |
| [`Papers/arxiv_2605_01387/StackAlgebra.lean`](Papers/arxiv_2605_01387/StackAlgebra.lean) | Three-layer block matrix calculus, generated three-layer algebras, and binary stack `A_1 ⋆ A_2` |
| [`Papers/arxiv_2605_01387/ReducedCentralizer.lean`](Papers/arxiv_2605_01387/ReducedCentralizer.lean) | Reduced centralizer criterion, surjectivity criterion, realizable parameter types, unimodular integer certificates, and 1D middle extension |
| [`Papers/arxiv_2605_01387/MultiStack.lean`](Papers/arxiv_2605_01387/MultiStack.lean) | Multi-algebra stacking theorem, parameter-type additivity, and associativity |
| [`Papers/arxiv_2605_01387/StandardBricks.lean`](Papers/arxiv_2605_01387/StandardBricks.lean) | Standard bricks $B_{a,c}$, relation to $C_1$, sharp/exact equality types, minimal equality bricks, and balanced / nearly balanced arithmetic |
| [`Papers/arxiv_2605_01387/SmallEqualityBricks.lean`](Papers/arxiv_2605_01387/SmallEqualityBricks.lean) | Characteristic-independent integral certificates for `F = (2, 4, 3; 3)`, `C_4 = (3, 4, 3; 3)`, and `C_8 = (3, 8, 3; 5)` |
| [`Papers/arxiv_2605_01387/NearlyBalancedSeeds.lean`](Papers/arxiv_2605_01387/NearlyBalancedSeeds.lean) | Characteristic-independent integral certificates for the four `(4, 5)` seeds and remaining modulo-7 residue representatives |
| [`Papers/arxiv_2605_01387/BalancedSystem.lean`](Papers/arxiv_2605_01387/BalancedSystem.lean) | Rigid balanced matrix systems, transverse certificates, and initial brick `E_{3,3}` |
| [`Papers/arxiv_2605_01387/BalancedExtension.lean`](Papers/arxiv_2605_01387/BalancedExtension.lean) | Two-variable block extension and conditional extension rigidity |
| [`Papers/arxiv_2605_01387/BalancedBricks.lean`](Papers/arxiv_2605_01387/BalancedBricks.lean) | Persistence of transversality and existence of all balanced minimal equality bricks |
| [`Papers/arxiv_2605_01387/NearlyBalancedSector.lean`](Papers/arxiv_2605_01387/NearlyBalancedSector.lean) | Sharpness of `(4, 5)` seeds, modulo-7 residue table, and complete `(4, 5)`-sector |
| [`Papers/arxiv_2605_01387/OuterEnvelope.lean`](Papers/arxiv_2605_01387/OuterEnvelope.lean) | Outer-pair envelope `\label{thm:outer-envelope}`, rounding ties, and sharp stacking criterion |
| [`Papers/arxiv_2605_01387/Attainment.lean`](Papers/arxiv_2605_01387/Attainment.lean) | Attainment intervals `14 ≤ n ≤ 52` and `93 ≤ n ≤ 114` and five infinite attainment families |

## Correspondence with `Stack_simplified.tex`

| Paper Reference (`Stack_simplified.tex`) | Lean Declaration (`Papers.arxiv_2605_01387.*`) |
|:--- |:--- |
| §1–2 Maximal commutative & block-diagonal decomposition (`lines 137--280`) | `Subalgebra.IsMaximalCommutative`, `AlgEquiv.isMaximalCommutative_map_iff`, `Matrix.exists_blockDiagSubalgebra_of_isMaximalCommutative` |
| §2.1 Loewy filtration & Loewy signature (`lines 283--326`) | `Subalgebra.loewySubmodule`, `Subalgebra.nilpotencyDegree`, `Subalgebra.loewySig`, `Subalgebra.exists_linearEquiv_isInLoewyForm`, `Subalgebra.IsInLoewyForm` |
| Proposition `\label{prop:full-bottom-left-block}` (`lines 330--370`) | `Subalgebra.socleBlockSubmodule_le_map_jacobson`, `Subalgebra.loewyForm_decomposition_of_isCompl`, `Subalgebra.exists_loewyForm_decomposition`, `Subalgebra.loewyForm_decomposition_of_isCompl_of_isAlgClosed`, `Subalgebra.exists_loewyForm_decomposition_of_isAlgClosed` |
| §2.2 Cube-zero parameter types (`lines 373--461`) | `IsCubeZeroThreeLayer`, `IsRealizableParamType`, `isRealizableParamType_of_threeLayerGen` |
| §2.3 Definition `\label{def:reduced-centralizer}` & Proposition `\label{prop:reduced-centralizer}` (`lines 469--575`) | `reducedCentralizerMap`, `reducedCentralizer`, `finrank_centralizer_threeLayerGen`, `isMaximalCommutative_threeLayerGen_iff` |
| §2.4 Proposition `\label{prop:laffey-signature}` & `L_3(n)` (`lines 584--674`) | `Subalgebra.laffeyExpr`, `Subalgebra.laffeyExpr_eq_ceil`, `Subalgebra.laffeyProfile`, `Subalgebra.laffeyProfile_le_finrank_of_nilpotencyDegree_three`, `Subalgebra.laffeyProfile_le_finrank_of_jacobson_cube_eq_bot`, `Subalgebra.laffeyProfile_eq_self_of_le_thirteen`, `Subalgebra.laffeyProfile_fourteen` |
| §3 Definitions `\label{def:compatible-algebras}`, `\label{def:stack-algebra}` & Theorem `\label{thm:stack}` (`lines 735--924`) | `IsCompatibleThreeLayer`, `Matrix.stackSubalgebra`, `multiStackSubalgebra`, `isCubeZeroThreeLayer_multiStackSubalgebra`, `finrank_multiStackSubalgebra_eq` |
| §3 Corollary `\label{cor:stack-parameters}` & Remark `\label{rem:stack-associative}` (`lines 926--964`) | `IsRealizableParamType.stack_fin`, `IsRealizableParamType.stack`, `IsRealizableParamType.pow_stack`, `stackSubalgebraAssocAlgEquiv` |
| §4.1 Theorem `\label{thm:standard-brick}` & Remark `\label{rem:C1}` (`lines 1020--1218`) | `standardBrick`, `standardBrickStack`, `isRealizableParamType_standardBrick`, `isRealizableParamType_standardBrick_stack`, `c1AlgEquivStandardBrickStack`, `c1_p_eq_one_equiv_standardBrick` |
| §4.2 Definitions `\label{def:sharp-exact}`, `\label{def:minimal-equality-brick}` (`lines 1229--1295`) | `IsSharpType`, `IsExactEqualityType`, `minBrickGcd`, `minBrickB0`, `minBrickD0`, `IsMinimalEqualityBrick` |
| §4.2 Proposition `\label{prop:surjectivity-equality}` (`lines 1303--1353`) | `isMaximalCommutative_threeLayerGen_iff_surjective` |
| §4.2 Proposition `\label{prop:balanced-nearly-balanced-arithmetic}` (`lines 1359--1442`) | `minBrickGcd_balanced`, `minBrickB0_balanced`, `minBrickD0_balanced`, `minBrickGcd_nearlyBalanced`, `minBrickB0_nearlyBalanced`, `minBrickD0_nearlyBalanced` |
| §4.3.1–4.3.2 Balanced systems `\label{oldrig}`, `\label{trans}` & `E_{3,3}` (`lines 1468--1559`) | `BalancedMatrixSystem`, `TransverseCertificate`, `E33_sys`, `isRealizableParamType_3_5_3_3`, `E33_cert` |
| §4.3.3 Proposition `\label{prop:certified-extension}` (`lines 1562--1672`) | `extendBalancedSystem`, `certified_extension`, `extendBalancedSystem_A_mulVec_*`, `extendBalancedSystem_Cmat_*` |
| §4.3.3 Proposition `\label{prop:transversality-persistence}` (`lines 1677--1770`) | `transversality_persistence`, `exists_transverseCertificate_extendBalancedSystem` |
| §4.3.4 Theorem `\label{thm:balanced-minimal-bricks}` (`lines 1774--1801`) | `exists_balancedMatrixSystem_odd`, `isMinimalEqualityBrick_balanced_odd`, `balanced_minimal_bricks` |
| §5.1 Proposition `\label{prop:E45}` (`lines 1853--1927`) | `isSharpType_4_4_5_2`, `isSharpType_4_6_5_3`, `isSharpType_4_7_5_3`, `isSharpType_4_9_5_4`, `isMinimalEqualityBrick_4_5`, `prop_E45` |
| §5.2 Lemma `\label{lem:middle-extension}` (`lines 1928--2009`) | `middle_extension` |
| §5.3 Corollary `\label{cor:45-residues}` & Theorem `\label{thm:45-complete-ray}` (`lines 2013--2075`) | `cor_45_residues`, `isSharpType_45_sector`, `thm_45_complete_ray` |
| §6 Theorem `\label{thm:outer-envelope}` (`lines 2082--2280`) | `betaRatio`, `gammaOuter`, `laffeyProfile_eq_sub_floor_sup`, `gammaOuter_balanced_max`, `gammaOuter_nearlyBalanced_max`, `exists_outerEnvelope_interval`, `laffeyProfile_balanced_reduction` |
| §6 Remark `\label{rem:envelope-ties}` (`lines 2282--2296`) | `laffeyExpr_eq_laffeyProfile_of_floor_eq`, `envelope_tie_sixteen_witness` |
| §6.1 Proposition `\label{prop:sharp-stacking}` (`lines 2304--2432`) | `phiFrac`, `isSharpType_iff_floor_betaRatio`, `isSharpType_stack_iff`, `minBrickB0_least_pos_period`, `IsSharpType.stack_exact` |
| §6.1 Theorem `\label{thm:attainment-intervals}` (`lines 2439--2626`) | `AttainsLaffeyProfile`, `attainsLaffeyProfile_fourteen_to_twentyTwo`, `attainsLaffeyProfile_twentyThree`, `attainsLaffeyProfile_twentyFour_to_fiftyTwo`, `attainsLaffeyProfile_ninetyThree_to_oneHundredFourteen`, `thm_attainment_intervals` |
| §6.2 Theorem `\label{thm:infinite-attainment}` & Table `\label{tab:infinite-attainment}` (`lines 2639--2743`) | `thm_infinite_attainment` |

## Scope & Notes

- **Scope**: Every definition, lemma, proposition, theorem, corollary, equation, and table in `Stack_simplified.tex` (`arXiv:2605.01387v4`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Characteristic-independent generalizations**: In `Stack_simplified.tex`, `thm:45-complete-ray` (`lines 2036--2075`) and `thm:attainment-intervals` (`lines 2439--2626`) are stated over fields of characteristic zero (while §5 lines 1842--1847 and §6.1 line 2625 note characteristic-independent realizations via Supplementary Material certificates). Using explicit unimodular integer certificates in `SmallEqualityBricks.lean`, `NearlyBalancedSeeds.lean`, and `BalancedSystem.lean`, our Lean formalization establishes `prop_E45`, `cor_45_residues`, `thm_45_complete_ray`, `thm_attainment_intervals`, and `thm_infinite_attainment` over **arbitrary** fields `[Field K]` (which in particular specialize to `[CharZero K]`). Meanwhile, `prop:transversality-persistence` (`transversality_persistence`) and the general odd-`k` balanced brick induction (`balanced_minimal_bricks`) genuinely assume `[CharZero K]` as in the paper.
- **Rounding ties in §6.1 (`thm:attainment-intervals`)**: For `n = 20, 21, 22` (`(2, n-4, 2)` vs. continuous maximizer `(2, 3)`) and `47 ≤ n ≤ 52` (`(3, n-6, 3)` vs. continuous maximizer `(3, 4)`), as well as `n = 24, 25` explicitly noted in the proof, the chosen outer pairs attain `L_3(n)` via integer-floor ties, formally verified via `laffeyExpr_eq_laffeyProfile_of_floor_eq`.
- **Supplementary Material remarks**: Remark `\label{rem:E55-all-characteristic}` (`lines 1803--1809`) points to an external integral model for `E_{5,5}` in the paper's Supplementary Material rather than inside `Stack_simplified.tex`.

## Formalization Notes

None.
