# Fixed-density profiles for the semi-induced 4-vertex star (`arXiv:2606.23351`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Fixed-density profiles for the semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou (`arXiv:2606.23351`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_23351`.

## Source & Attribution

- **Title**: *Fixed-density profiles for the semi-induced 4-vertex star*
- **Author(s)**: Jinghua Deng, Jianfeng Hou
- **Copyright**: Copyright © 2026 Jinghua Deng, Jianfeng Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23351 (`arXiv:2606.23351v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers.arxiv_2606_23351` relies strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, no `sorry`, and no megatheorem axioms are used; Theorem 1.1 (`thm:dense-upper-profile`, cited from Balogh–Lidický–Mubayi–Pfender–Volec) is also proved directly under standard Lean axioms (`upper_profile_dense`).
- **Source scope**: All compiled definitions, facts, observations, claims, lemmas, propositions, theorems, and conjectures from `main.tex` are formalized. The source contains no mathematical figures; the unnumbered prose section *Declaration on the use of AI* makes no mathematical claims.

## Shared Library Foundations

The formalization builds on `Mathlib` together with three paper-independent shared modules:

- `PaperLib.Combinatorics.FlagAlgebra.SemiInducibility`: general `SimpleGraph.RedBlueGraph`, `semiInducedCount`, `semiInducedDensity`, `edgeDensityNormalized`, `upperSemiInducibility`, `lowerSemiInducibility`, and the exact $S_{2,1}$ vertex-degree identity `semiInducedCount_star21_eq_sum`.
- `PaperLib.Combinatorics.SimpleGraph.ThresholdDomination`: `SimpleGraph.IsThresholdGraph`, `SimpleGraph.Dominates`, active twin-class partitions (`numActiveClasses`, `activeClass`, `activeClassPartialSum`), clique/independent-set class characterizations, and exact degree formulas.
- `PaperLib.Analysis.Calculus.ImplicitFunction2D`: `ContDiff.exists_implicitFunction_r2`, proving the planar $C^1$ implicit function theorem at $(0, 0)$ used for first-variation staircase analysis.

## Module Structure & Paper Correspondence

| Module | Source Correspondence (`main.tex`) | Key Declarations (`Papers.arxiv_2606_23351`) |
| --- | --- | --- |
| `Defs.lean` | §1, §2, §3, §4 | `s21Star`, `s21Count`, `s21Density`, `upperProfile`, `lowerProfile`, `phiNat`, `phiInt`, `mInt`, `IsChosenUpperExtremal`, `IsChosenLowerExtremal`, `psi`, `secantA`, `quasiCliqueProfile`, `quasiStarProfile`, `splitObj`, `splitFeasibleSet`, `splitProfile`, `switchingPoly`, `tStar`, `betaStar`, `jBeta`, `hBeta`, `cBeta`, `mBeta`, `sigmaStar`, `IsWeakStaircase`, `IsStrictStaircase`, `staircaseBeta`, `staircaseF` |
| `Preliminary.lean` | §2 (`fact:ift`, `fact:qs-endpoint`, `fact:cc-square-bound`, `fact:qc-endpoint`, `lem:transfer`, `prop:threshold-equal-degree`, `prop:threshold-classes`) | `exists_mem_splitFeasibleSet_eq_splitProfile`, `fact_ift`, `fact_qs_endpoint`, `mBeta_le_quasiStarProfile`, `quasiStarProfile_le_sq_div_four`, `fact_qc_endpoint`, `mBeta_le_quasiCliqueProfile`, `continuousOn_mBeta`, `swapEdge`, `lemma_transfer`, `threshold_equal_degree_twins`, `threshold_classes_decomposition`, `thresholdEndpoint`, `abs_two_edges_div_sq_sub_staircaseBeta_le`, `abs_s21Density_sub_staircaseF_le` |
| `SwitchingTransition.lean` | §1 Prop. 1.2 (`lem:split-quasiclique-comparison`), Appendix A | `betaStar_mem_Ioo`, `existsUnique_transitionH_root`, `transitionG_lambda0_eq_tStar`, `splitProfile_gt_quasiCliqueProfile`, `splitProfile_eq_quasiCliqueProfile`, `split_quasiclique_comparison`, `splitProfile_eq_ite_on_low` |
| `UpperDichotomyCore.lean` | §3 Lemma 3.1 (`prop:upper-dichotomy`), Lemma 3.2 (`lem:upper-core`), §3.1 (`lem:upper-transfer`, `claim-G-threshold-R-nonemptyset`) | `IsAlmostRegularPlusIsolated`, `lemma_upper_transfer`, `upper_noncore_degree_bounds`, `upper_dichotomy`, `s21Density_le_quasiCliqueProfile_add`, `upper_core_limsup_le`, `upper_core_limit_le` |
| `UpperThresholdSplit.lean` | §3.3 Claim 3.6 (`fact:threshold-exact-count`), continuity of $s(\beta)$ | `continuousOn_splitProfile`, `thresholdCliqueSize`, `thresholdTailSize`, `thresholdTailDeg`, `threshold_exact_s21Count`, `threshold_twice_edge_card` |
| `UpperThresholdCappedSimplex.lean` | §3.3 Claim 3.7 (`lem:capped-simplex`) | `cappedSimplex`, `IsThreeBlockExtreme`, `cappedSimplex_not_midpoint_iff`, `exists_isThreeBlockExtreme_maximizer` |
| `UpperThresholdFourClass.lean` | §3.3 four-class & mixed-face Lagrange certificate | `upperFourClassF`, `upperMixedR`, `upperMixedP`, `upperMixedP_certificate`, `upperFourClassF_le_splitProfile` |
| `UpperThresholdBranch.lean` | §3 Lemma 3.3 (`lem:upper-threshold-branch`), §3.3 | `thresholdTailObj`, `psi_le_linear_add_sq`, `threshold_s21Density_le_splitProfile_add_err`, `upper_threshold_branch_limsup_le`, `upper_threshold_branch_limit_le` |
| `UpperProfile.lean` | §1 Thm. 1.1 (`thm:dense-upper-profile`), Conj. 1.3 (`conj:upper-profile`), Thm. 1.4 (`thm:upper-profile`), §3 | `splitGraph`, `splitProfile_le_upperProfile`, `limsup_s21Density_le_splitProfile`, `upper_profile_low_density`, `upper_profile_low_density_rpow`, `partialCirculantGraph`, `upper_profile_dense`, `upper_profile_full`, `blmpvUpperConjecture`, `blmpvUpperConjecture_true` |
| `LowerDichotomyCauchy.lean` | §4 Lemma 4.1 (`prop:lower-dichotomy`), Lemma 4.2 (`lem:cauchy-branch`), §4.1 (`lem:lower-transfer`), §4.2 (`lem:cauchy`) | `lowerLowSet`, `lowerHighSet`, `lemma_lower_transfer`, `lower_dichotomy`, `s21Density_ge_cauchy_sub`, `lemma_cauchy`, `mBeta_sub_three_div_le_s21Density`, `cauchy_branch_liminf_ge` |
| `LowerStaircaseFirstVar.lean` | §4.3 Lemma 4.6 (`lem:zero-gap`), Remark, Lemma 4.7 (`lem:first-variation`) | `isCompact_weakStaircaseSet`, `deleteZeroGap`, `zero_gap_endpoint_deletion`, `first_variation_interior`, `first_variation_boundary` |
| `LowerStaircaseSmall.lean` | §4.3 Lemma 4.8 (`lem:one-two-gaps`), Lemma 4.9 (`lem:three-gaps`), $r \le 3$ boundary | `staircaseBeta_mem_Icc`, `twoGapF`, `mBeta_le_staircaseF_of_le_two`, `mBeta_le_staircaseF_three_of_lt_one`, `mBeta_le_staircaseF_of_le_three` |
| `LowerStaircaseLarge.lean` | §4.3 Lemma 4.10 (`lem:no-interior-xrless1`), Lemma 4.11 (`lem:no-interior-xreq1`), finite-dimensional staircase inequality | `no_interior_min_xr_lt_one`, `no_interior_min_xr_eq_one`, `mBeta_le_staircaseF` |
| `LowerProfile.lean` | §1 Conj. 1.5 (`conj:lower-profile`), Thm. 1.6 (`thm:lower`), §4 Lemma 4.3 (`prop:threshold-lower`), §4.2 | `threshold_s21Density_ge_mBeta_sub_err`, `threshold_lower_liminf_ge`, `mBeta_le_liminf_s21Density`, `mBeta_le_lowerProfile`, `threeClassGraph`, `lowerProfile_le_mBeta`, `lower_profile_theorem`, `blmpvLowerCrossingEq`, `existsUnique_blmpvLowerCrossing`, `blmpvLowerConjecture`, `lowerProfile_nine_tenths_lt_min`, `blmpvLowerConjecture_false` |

## Formalization Notes

All compiled mathematical definitions, lemmas, propositions, theorems, and conjectures in `main.tex` (`arXiv:2606.23351`) are formalized and proved in `Papers/arxiv_2606_23351/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Conjecture 1.5 (`\label{conj:lower-profile}`, attributed to Balogh–Lidický–Mubayi–Pfender–Volec) is refuted by the source paper itself using the three-class complement-split construction at $\beta = 9/10$, $z = 47/50$, $h = 41/300$, and that refutation is formalized in `Papers.arxiv_2606_23351.lowerProfile_nine_tenths_lt_min` and `Papers.arxiv_2606_23351.blmpvLowerConjecture_false`.
