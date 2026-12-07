# Two-Cut Coherence of Quintic Forms: Lifting Separations and Second-Derivative Completeness (`arXiv:2608.07611`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions, theorems, and
corollaries of Karthik Sheshadri's paper *Two-Cut Coherence of Quintic Forms: Lifting Separations
and Second-Derivative Completeness* (`arXiv:2608.07611`).

All declarations reside in `namespace Papers.arxiv_2608_07611` and are exported through the root
module [`Papers/arxiv_2608_07611.lean`](Papers/arxiv_2608_07611/).

## Source & Attribution

- **Title**: *Two-Cut Coherence of Quintic Forms: Lifting Separations and Second-Derivative Completeness*
- **Author(s)**: Karthik Sheshadri
- **Copyright**: Copyright © 2026 Karthik Sheshadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07611 (`arXiv:2608.07611v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2608_07611/Defs.lean) | One-cut complexity `C_k`, two-cut complexity `C_{k,l}`, genuine affine & projective Zariski closures, border complexities `\underline{C}_k` and `\underline{C}_{k,l}`, directional derivatives `∂_u` and `∂_u^2`, and second-derivative slice maximum `Δ_2(f)`. |
| [`Prelims.lean`](Papers/arxiv_2608_07611/Prelims.lean) | Endpoint-subspace characterizations (Prop. 2.2), vanishing-subspace slice-rank equivalence (Prop. 2.3 Part 1), and `Δ_2(f) ≥ 1` (Lem. 2.4). |
| [`ZariskiClosed.lean`](Papers/arxiv_2608_07611/ZariskiClosed.lean) | Scheme-theoretic Grassmannian proper-projection proofs of Zariski closedness of `{C_1(g) ≤ r}`, border stability `\underline{C}_1 = C_1` (Prop. 2.3 Part 2), and Zariski closedness of `{C_k(f) ≤ 1}` using `TauCeti.AlgebraicGeometry.Grassmannian` and `TauCeti.AlgebraicGeometry.RationalPoint.Image`. |
| [`ComputationalModel.lean`](Papers/arxiv_2608_07611/ComputationalModel.lean) | Compressed transfer networks (Def. 3.1, Thm. 3.2), three-factor fiber tensor-train rank (Thm. 3.3), homogeneous ABP width lower bound (Thm. 3.4), quintic ABP compilation (Prop. 3.5), and three-factor product rank sandwich (Prop. 8.1). |
| [`TransferAndCompleteness.lean`](Papers/arxiv_2608_07611/TransferAndCompleteness.lean) | Three-group Leibniz transfer `C_1(∂_u^2 H) ≤ 3 r` (Lem. 4.1), border-stable lower bound (Cor. 4.2), quadratic evaluation duality (Lem. 6.1), exact second-derivative completeness (Thms. 1.1 & 6.2), bounded local-width equivalence (Cor. 6.3), and nonexistence of extraction-invisible families (Cor. 6.4). |
| [`LiftingSeparation.lean`](Papers/arxiv_2608_07611/LiftingSeparation.lean) | Cubic lifting theorem & irreducibility (Thm. 5.1), Fermat cubic slice rank `⌈n/2⌉` (Prop. 5.2), and border-stable lifting separation with `n ≥ 25` threshold and ABP lower bound (Cor. 5.3). |
| [`TorObstruction.lean`](Papers/arxiv_2608_07611/TorObstruction.lean) | Fixed-endpoint ideal identities `I_d ∩ J_d` and `(I J)_d = P R_{l-k} Q`, natural graded isomorphism `(I ∩ J) / (I J) ≅ Tor_1^R(R/I, R/J)` (Prop. 7.1), and internal direct-sum gradings on both sides. |
| [`Sharpness.lean`](Papers/arxiv_2608_07611/Sharpness.lean) | Disjoint-monomial cubic slice rank `C_1(G_m) = m` via Krull's height theorem (Lem. A.1), explicit sharpness quintics `H_r` achieving `3 r - 1` (Prop. A.2), and asymptotic optimality of the factor `3`. |
| [`Witnesses.lean`](Papers/arxiv_2608_07611/Witnesses.lean) | Concrete non-degenerate intended-domain witnesses over `AlgebraicClosure ℚ` jointly inhabiting the main theorems. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_07611.*`) | Module |
| :--- | :--- | :--- |
| **Theorem 1.1** (`thm:main-intro`) | `second_derivative_completeness` | `TransferAndCompleteness.lean` |
| **Definition 2.1** (`def:complexities`) | `HasOneCutWidth`, `oneCutComplexity`, `HasTwoCutWidth`, `twoCutComplexity`, `HasBorderOneCutWidth`, `borderOneCutComplexity`, `HasBorderTwoCutWidth`, `borderTwoCutComplexity` | `Defs.lean` |
| **Proposition 2.2** (`prop:endpoint-subspace`) | `hasOneCutWidth_iff_exists_subspace`, `oneCutComplexity_eq_min_finrank_subspace`, `hasTwoCutWidth_iff_exists_subspaces`, `twoCutComplexity_eq_min_max_finrank_subspace`, `max_oneCutComplexity_le_twoCutComplexity` | `Prelims.lean` |
| **Proposition 2.3** (`prop:slice-geometry`) | `hasOneCutWidth_one_iff_exists_vanishingSubspace`, `sliceRank_eq_min_codim_vanishingSubspace` (`Prelims.lean`); `isZariskiClosed_sliceRank_le`, `isProjZariskiClosed_sliceRank_le`, `borderOneCutComplexity_one_eq_oneCutComplexity` (`ZariskiClosed.lean`) | `Prelims.lean`, `ZariskiClosed.lean` |
| **Lemma 2.4** (`lem:Delta-positive`) | `one_le_secondDerivSliceMax` | `Prelims.lean` |
| **Definition 3.1** (`def:ctn`) | `CompressedTransferNetwork`, `CompressedTransferNetwork.compute`, `CompressedTransferNetwork.interfaceWidth` | `ComputationalModel.lean` |
| **Theorem 3.2** (`thm:ctn-equivalence`) | `twoCutComplexity_eq_min_ctn_width` | `ComputationalModel.lean` |
| **Theorem 3.3** (`thm:fiber-tt`) | `threeFactorMult`, `leftFlatteningRank`, `rightFlatteningRank`, `twoCutComplexity_eq_min_fiber_ttRank` | `ComputationalModel.lean` |
| **Theorem 3.4** (`thm:abp-lower`) | `HomogeneousABP`, `minABPWidth`, `twoCutComplexity_le_max_abp_layer_widths`, `twoCutComplexity_le_minABPWidth` | `ComputationalModel.lean` |
| **Proposition 3.5** (`prop:quintic-compile`) | `exists_abp_of_hasTwoCutWidth_quintic`, `quintic_abp_compilation`, `quintic_abp_compilation_fullWidth` | `ComputationalModel.lean` |
| **Lemma 4.1** (`lem:three-group`) | `three_group_leibniz_identity`, `oneCutComplexity_three_group_lines_le`, `oneCutComplexity_dirDerivSq_le_three_mul` | `TransferAndCompleteness.lean` |
| **Corollary 4.2** (`cor:border-transfer`) | `secondDerivSliceMax_le_three_mul_borderTwoCutComplexity`, `ceil_div_three_secondDerivSliceMax_le_borderTwoCutComplexity` | `TransferAndCompleteness.lean` |
| **Theorem 5.1** (`thm:lifting`) | `cubicLift`, `irreducible_cubicLift`, `cubic_lifting_local_values`, `cubic_lifting_theorem` (with `isZariskiClosed_oneCutComplexity_le_one` in `ZariskiClosed.lean`) | `LiftingSeparation.lean`, `ZariskiClosed.lean` |
| **Proposition 5.2** (`prop:Fermat-slice`) | `fermatCubic`, `sliceRank_fermatCubic`, `sliceRank_fermatCubic_eq_ceil` | `LiftingSeparation.lean` |
| **Corollary 5.3** (`cor:Fermat-lift`) | `fermatLift`, `fermat_lift_separation`, `fermat_lift_ratio_tendsto_atTop`, `fermat_lift_gt_sum_local_of_ge_25`, `fermat_lift_abp_lower` | `LiftingSeparation.lean` |
| **Lemma 6.1** (`lem:eval-dual`) | `quadEvalDual`, `span_quadEvalDual_eq_top` | `TransferAndCompleteness.lean` |
| **Theorem 6.2** (`thm:completeness`) | `twoCutComplexity_le_completeness_bound`, `second_derivative_completeness` | `TransferAndCompleteness.lean` |
| **Corollary 6.3** (`cor:bounded-equivalence`) | `bounded_local_width_equivalence` | `TransferAndCompleteness.lean` |
| **Corollary 6.4** (`cor:no-intrinsic`) | `no_extraction_invisible_family`, `no_extraction_invisible_family_bounded_C1` | `TransferAndCompleteness.lean` |
| **Section 7 & Proposition 7.1** (`prop:tor`) | `endpointIdeal`, `mem_endpointIdeal_iff_mem_oneCutEndpointSpan`, `mem_endpointIdeal_inf_iff`, `mem_endpointIdeal_mul_iff_mem_twoCutEndpointSpan`, `IdealObstruction`, `idealObstructionIsoTorOne`, `idealObstructionIsoTorOne_natural`, `isInternal_idealObstructionDeg`, `idealObstructionIsoTorOne_graded`, `isInternal_torOneDeg`, `fixedEndpointObstruction_eq_zero_iff` | `TorObstruction.lean` |
| **Proposition 8.1** (`prop:lambda-strength`) | `threeFactorProductRank`, `twoCutComplexity_le_threeFactorProductRank_le_sq` | `ComputationalModel.lean` |
| **Lemma A.1** (`lem:disjoint-cubic`) | `disjointCubic`, `sliceRank_disjointCubic` | `Sharpness.lean` |
| **Proposition A.2** (`prop:sharpness`) | `SharpVar`, `sharpPoly`, `hasTwoCutWidth_sharpPoly`, `half_dirDerivSq_tau_eval_zero`, `sharpness_sliceRank`, `sharpness_dirDerivSq_bounds`, `no_universal_transfer_constant_lt_three` | `Sharpness.lean` |
| **Non-vacuity witnesses** | `witness_fermatLift_25`, `witness_sharpPoly_2`, `witness_torObstruction_quintic` | `Witnesses.lean` |

## Upstream Libraries Reused

- **Mathlib**: multivariate polynomials and homogeneous components (`MvPolynomial.homogeneousSubmodule`, `MvPolynomial.pderiv`, `Derivation`), linear algebra and dual spaces, Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`), `CategoryTheory.Tor` and projective resolutions, and algebraic closures.
- **TauCeti**: scheme-theoretic Grassmannian properness and closedness of rational-point images (`TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus`, `TauCeti.AlgebraicGeometry.Grassmannian.Proper`, `TauCeti.AlgebraicGeometry.RationalPoint.Image`) used in `ZariskiClosed.lean`.
