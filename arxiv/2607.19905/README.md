# Duality and Reverse Self-Dual Constructions for Hyperderivative Reed–Solomon Codes (`arXiv:2607.19905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Duality and Reverse Self-Dual Constructions for Hyperderivative Reed–Solomon Codes** by Hongchang Li, Zhihao Zhu, Weijun Fang, Jun Zhang, and Sihuang Hu (`arXiv:2607.19905v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

* [`Papers/arxiv_2607_19905.lean`](Papers/arxiv_2607_19905/) — Root umbrella re-exporting all modules in `namespace Papers.arxiv_2607_19905`.
* [`Papers/arxiv_2607_19905/NRTMetric.lean`](Papers/arxiv_2607_19905/NRTMetric.lean) — Section II.A: the NRT chain partial order `nrtPartialOrder` on `Fin s × Fin r` built on `PaperLib.InformationTheory.Coding.PosetCode` and `PaperLib.InformationTheory.Coding.ArrayCode`, single-chain and matrix NRT weights and distances (`nrtColumnWeight`, `nrtWeight`, `nrtDist`), minimum NRT distance (`nrtMinDist`), the Hyun–Kim NRT-metric Singleton bound (`nrt_singleton_bound`, `nrt_linear_singleton_bound`), MDS NRT-metric codes (`IsMDSNRTCode`, `isMDSNRTCode_iff_isMDSPosetCode`), and Example 1 (`example1_nrtColumnWeight`, `example1_nrtPartialOrder_chain`).
* [`Papers/arxiv_2607_19905/HRSCode.lean`](Papers/arxiv_2607_19905/HRSCode.lean) — Section II.B: hyperderivatives `hyperderiv` (Definition 3) and Hasse–Taylor expansion (`eq_sum_hyperderiv_mul_X_sub_C_pow`), the multi-factor Hasse derivative product rule (Lemma 4), Hyperderivative Reed–Solomon (HRS) codes `HRS_k(A, V, s, r)` (Definition 5), NRT Reed–Solomon specialization (`nrtRSCode`), `s = 1` Generalized Reed–Solomon equivalence (`TauCeti.grsCode`), and the MDS NRT optimality theorem (Theorem 6).
* [`Papers/arxiv_2607_19905/Residues.lean`](Papers/arxiv_2607_19905/Residues.lean) — Section II.C: local Laurent and power-series expansions (`laurentAt`, `regularSeriesAt`) and formal residues (`resAt`, `resInfty`) built on `TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Residue` (`TauCeti.Place.laurentSeriesExpansion`, `TauCeti.Place.powerSeriesExpansion`, `TauCeti.Place.residue`), rational Hasse derivatives `ratHasseDerivAt`, the local pole residue formula, and the Residue Theorem on `ℙ¹` derived from `TauCeti.finsum_residue_adicOfIrreducible_X_sub_C` (Theorem 7).
* [`Papers/arxiv_2607_19905/HRSDuality.lean`](Papers/arxiv_2607_19905/HRSDuality.lean) — Section III: Euclidean inner product and dual `C^⊥` bridged to `Submodule.euclideanDual`, the explicit rational-Hasse-derivative dual formula (Theorem 8), blockwise invertible upper-triangular equivalence with reverse-order HRS evaluation codes (Remark 1), `s = 1` GRS duality (Remark 2), the `𝔽_5` counterexample showing that the Euclidean dual of an HRS code need not be an HRS code together with explicit primal and dual generator matrices (Example 2), and the full-field expansion and low-multiplicity (`s < q`) row-reversed HRS dual formula (Corollary 9 and Example 3).
* [`Papers/arxiv_2607_19905/ReverseSelfDual.lean`](Papers/arxiv_2607_19905/ReverseSelfDual.lean) — Section IV.A: reverse bilinear form `[A, B]_rev = ⟨A, Rev(B)⟩`, reverse dual `C^{⊥_rev} = Rev(C^⊥)`, reverse self-orthogonality and reverse self-duality, the `s = 2` moment criterion (Theorem 10), Lagrange-interpolation weighted moment identities and recurrence (Lemma 11), the additive subfield-coset construction and explicit `𝔽_{16}` verification (Theorem 12 and Example 4), the multiplicative subgroup-coset construction (`p ∣ r - 1`) and explicit `𝔽_4` verification (Theorem 13 and Example 5), and the multiplicative subgroup with zero construction (`p ∣ r`) and explicit `𝔽_4` verification (Theorem 14 and Example 6).
* [`Papers/arxiv_2607_19905/ReverseSelfDualGeneral.lean`](Papers/arxiv_2607_19905/ReverseSelfDualGeneral.lean) — Section IV.B (Part 1): Lucas' Theorem in prime characteristic `p` (Theorem 15), the general-multiplicity symmetric-multiplier moment criterion (Theorem 16), existence of symmetric multiplier matrices (`exists_symmetricMultiplierMatrix`, `exists_symmetricMultiplierMatrix_fun`), the `s = 2^u` affine `𝔽_2`-subspace construction and `𝔽_8` verification (Theorem 17 and Example 7), the affine `𝔽_p`-subspace weighted moment vanishing lemma via `p`-linearized polynomials and residues on `ℙ¹` (Lemma 18), and the affine additive coset construction for `s = p^u t` and explicit `𝔽_{25}` verification (Theorem 19 and Example 8).
* [`Papers/arxiv_2607_19905/ReverseSelfDualPullback.lean`](Papers/arxiv_2607_19905/ReverseSelfDualPullback.lean) — Section IV.B (Part 2): the pullback evaluation set `pullbackSet = {α ∈ 𝔽_q^* : α^{r_0} ∈ ξ + W}` and its coset decomposition (`range_pullbackCosetEvalPoints_eq`, `natCard_pullbackSet_eq`), the pullback union of multiplicative subgroup cosets for `2 ≤ s ≤ p` (Theorem 20: `isReverseSelfDual_hrsCode_multPullback_equiv`, `isReverseSelfDual_hrsCode_multPullback_of_dvd`, `exists_isReverseSelfDual_hrsCode_multPullback`), and its `𝔽_9` verification including the explicit `3 × 4` primitive-element matrix (Example 9).

## Source Correspondence

| Paper Result | TeX Label | Lean Declaration | Module | Axioms |
| :--- | :--- | :--- | :--- | :--- |
| Theorem 1 & Definition 2 | `SecII` | `nrtPartialOrder`, `nrtColumnWeight`, `nrtWeight`, `nrtDist`, `nrt_singleton_bound`, `nrt_linear_singleton_bound`, `IsMDSNRTCode`, `isMDSNRTCode_iff_isMDSPosetCode` | `NRTMetric.lean` | Standard Lean axioms |
| Example 1 & Figure 1 | `fig:hasse_c41` | `example1_nrtColumnWeight`, `example1_nrtPartialOrder_chain` | `NRTMetric.lean` | Standard Lean axioms |
| Definition 3 & Lemma 4 | `product-rule` | `hyperderiv`, `eq_sum_hyperderiv_mul_X_sub_C_pow`, `hyperderiv_prod`, `hyperderiv_fin_prod` | `HRSCode.lean` | Standard Lean axioms |
| Definition 5 & Theorem 6 | `HRS-def` | `hrsCode`, `nrtRSCode`, `hrsCode_one_eq_comap_grsCode`, `isMDSNRTCode_hrsCode`, `isMDSNRTCode_hrsCode_zmod5_witness` | `HRSCode.lean` | Standard Lean axioms |
| Theorem 7 | `resthm` | `resAt`, `resInfty`, `residue_sum_eq_zero`, `residue_sum_eq_zero_of_deg_le`, `residue_sum_eq_zero_of_splits`, `residue_sum_eq_zero_of_splits_of_deg_le` | `Residues.lean` | Standard Lean axioms |
| Theorem 8 & Remarks 1–2 | `duality-thm`, `rem1` | `matrixEuclideanDual_hrsCode`, `hrsDualEvalLinearMap_eq_blockDiag_mulVec_upperTri`, `dualBlockLinearEquiv`, `matrixEuclideanDual_hrsCode_eq_map_reverseOrderHRSCode`, `isUnit_dualBlockUpperTri`, `matrixEuclideanDual_hrsCode_one` | `HRSDuality.lean` | Standard Lean axioms |
| Example 2 | `example-dual` | `example2_not_hrsCode`, `example2_dual_generators`, `example2_primal_and_dual_span` | `HRSDuality.lean` | Standard Lean axioms |
| Corollary 9 & Example 3 | `Full-Evaluation-Points` | `hrsDualEvalLinearMap_fullField_apply`, `matrixEuclideanDual_hrsCode_fullField`, `matrixEuclideanDual_hrsCode_fullField_of_lt`, `example3_fullFieldDual_zmod3` | `HRSDuality.lean` | Standard Lean axioms |
| Theorem 10 | `thm:criterion` | `isReverseSelfDual_hrsCode_two_iff` | `ReverseSelfDual.lean` | Standard Lean axioms |
| Lemma 11 | `lem:moment` | `lagrangeWeightedMoment_eq_zero_of_lt`, `lagrangeWeightedMoment_sub_one`, `lagrangeWeightedMoment_recurrence` | `ReverseSelfDual.lean` | Standard Lean axioms |
| Theorem 12 & Example 4 | `thm:additive-single` | `isReverseSelfDual_hrsCode_additiveCoset`, `example4_additiveCoset_gf16`, `exists_example4_additiveCoset_gf16`, `exists_example4_additiveCoset_gf16_explicit` | `ReverseSelfDual.lean` | Standard Lean axioms |
| Theorem 13 & Example 5 | `thm:mult-single` | `isReverseSelfDual_hrsCode_multCoset`, `example5_multCoset_gf4`, `example5_multCoset_gf4_concrete`, `exists_example5_multCoset_gf4_explicit` | `ReverseSelfDual.lean` | Standard Lean axioms |
| Theorem 14 & Example 6 | `thm:mult-s=2` | `isReverseSelfDual_hrsCode_multCosetWithZero`, `example6_multCosetWithZero_gf4`, `example6_multCosetWithZero_gf4_concrete` | `ReverseSelfDual.lean` | Standard Lean axioms |
| Theorem 15 (Lucas' Theorem) & Theorem 16 | `thm:general_criterion` | `lucas_natCast_choose_step`, `lucas_natCast_choose_iter`, `lucas_natCast_choose_prod`, `isReverseSelfDual_hrsCode_iff`, `exists_symmetricMultiplierMatrix_fun` | `ReverseSelfDualGeneral.lean` | Standard Lean axioms |
| Theorem 17 & Example 7 | `thm:additive-p-power` | `isReverseSelfDual_hrsCode_twoPowAdditive`, `example7_twoPowAdditive_gf8`, `example7_twoPowAdditive_gf8_concrete` | `ReverseSelfDualGeneral.lean` | Standard Lean axioms |
| Lemma 18 | `lem:affine-moment` | `affineSubspace_choose_mul_sum_pow_eq_zero` | `ReverseSelfDualGeneral.lean` | Standard Lean axioms |
| Theorem 19 & Example 8 | `thm:affine-additive-construction` | `isReverseSelfDual_hrsCode_affineAdditive`, `exists_isReverseSelfDual_hrsCode_affineAdditive`, `example8_affineAdditive_gf25`, `example8_affineAdditive_gf25_concrete`, `example8_affineAdditive_gf25_explicitMatrix` | `ReverseSelfDualGeneral.lean` | Standard Lean axioms |
| Theorem 20 & Example 9 | `mul--pullback-general` | `pullbackSet`, `range_pullbackCosetEvalPoints_eq`, `natCard_pullbackSet_eq`, `isReverseSelfDual_hrsCode_multPullback_equiv`, `isReverseSelfDual_hrsCode_multPullback_of_dvd`, `exists_isReverseSelfDual_hrsCode_multPullback`, `example9_multPullback_gf9`, `exists_example9_multPullback_gf9`, `example9_multPullback_gf9_explicitMatrix` | `ReverseSelfDualPullback.lean` | Standard Lean axioms |

## Formalization Notes

None.

## Scope

Every numbered definition, lemma, proposition, theorem, corollary, remark, and worked example in Sections II–IV of `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

* **Title**: Duality and Reverse Self-Dual Constructions for Hyperderivative Reed–Solomon Codes
* **Authors**: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun Zhang, Sihuang Hu
* **Source**: `arXiv:2607.19905` (`arXiv:2607.19905v1`), https://arxiv.org/abs/2607.19905
* **License / Public Domain Dedication**: CC0 1.0 Universal (`CC0-1.0`), https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode). Provided without warranties of any kind (see CC0 1.0 §4).
* **Adaptation & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `arXiv:2607.19905v1`. No endorsement by the original authors is implied.
