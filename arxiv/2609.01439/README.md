# Box-Delaunay Graphs of Large Chromatic Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of István Tomon, *Box-Delaunay graphs of large chromatic number* (`arXiv:2609.01439v1`).

## Source & Attribution

- **Title**: *Box-Delaunay graphs of large chromatic number*
- **Author(s)**: István Tomon
- **Copyright**: Copyright © 2026 István Tomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01439 (`arXiv:2609.01439v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, constructions, and main theorems of `arXiv:2609.01439v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, under the namespace `Papers.arxiv_2609_01439`.

Specifically, for every positive integer $n$, the formalization constructs with explicit absolute constant $c = 1/20 > 0$:
1. An $n$-element permutation $\pi \in S_n$ whose Hasse diagram $G$ satisfies $\alpha(G) \le n \, 2^{-c\sqrt{\log n}}$ and $\chi(G) \ge 2^{c\sqrt{\log n}}$ (`exists_permHasseGraph_indepNum_and_chromaticNumber`, together with base-$2$ logarithm and natural-exponential formulations).
2. A finite two-dimensional poset $P$ of cardinality $n$ whose Hasse diagram satisfies the same bounds (`exists_twoDimensionalPoset_hasse_indepNum_and_chromaticNumber`).
3. An $n$-point planar set $P \subset \mathbb{R}^2$ (both in `ℝ × ℝ` and in `EuclideanSpace ℝ (Fin 2)`) whose box-Delaunay (rectangle-visibility) graph $G = D_{\mathrm{box}}(P)$ satisfies $\alpha(G) \le n \, 2^{-c\sqrt{\log n}}$ and $\chi(G) \ge 2^{c\sqrt{\log n}}$ (`exists_boxDelaunayGraph_indepNum_and_chromaticNumber` and `exists_boxDelaunayGraphEucl_indepNum_and_chromaticNumber`).

## Module Map

| Source section (`delaunay.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (`thm:main1`, `thm:main`, Hasse decomposition) & Section 2 (slice isolation, direct-sum truncation) | [`BoxDelaunay.lean`](Papers/arxiv_2609_01439/BoxDelaunay.lean) | Planar coordinate orders `PlanarSecond`, `IsTwoDimensionalPoset`, `boxDelaunayGraph`, `boxDelaunayGraphEucl`, decomposition `boxDelaunayGraph_eq_hasse_sup`, `DominancePoset`, `permHasseGraph`, `permHasseGraphInduceSliceIso`, `directSumTrunc` |
| Section 1 ($\chi \ge n/\alpha$) & Section 2 (AM-GM, binary-log decay, Stirling union bound, dyadic padding) | [`AnalyticBounds.lean`](Papers/arxiv_2609_01439/AnalyticBounds.lean) | `prod_card_inter_add_one_le`, `logb_two_add_one_div_le_half`, `two_rpow_neg_mul_add_one_rpow_le`, `choose_mul_two_rpow_neg_half_lt`, `boxDelaunayExpConst`, `exists_even_dyadic_boxDelaunay_bound` |
| Section 2 (Noise gadget, Figure 1, `lemma:gadget`) | [`NoiseGadget.lean`](Papers/arxiv_2609_01439/NoiseGadget.lean) | `gadgetPerm`, unique order characterization `eq_gadgetPerm_of_spec`, bipartite Hasse graph `permHasseGraph_gadgetPerm_adj`, and subset-independence probability `prob_isIndepSet_permHasseGraph_gadgetPerm` |
| Section 2 (Interval partitions, $\pi_0,\dots,\pi_k$, Figure 2, slice Hasse isomorphism) | [`MultiLevelHasse.lean`](Papers/arxiv_2609_01439/MultiLevelHasse.lean) | `levelInterval`, `multiLevelFun`, invariants (a) and (b), `finalMultiLevelPerm`, `levelSlice`, and `finalMultiLevelPerm_slice_hasse_iso` |
| Section 2 (Conditioning bound, union bound) & Section 1 (`thm:main`, Abstract, `thm:main1`) | [`Main.lean`](Papers/arxiv_2609_01439/Main.lean) | `prob_isIndepSet_samplePerm_le`, `exists_dyadic_permHasseGraph_indepNum_le`, `exists_permHasseGraph_indepNum_and_chromaticNumber`, `exists_twoDimensionalPoset_hasse_indepNum_and_chromaticNumber`, `exists_boxDelaunayGraph_indepNum_and_chromaticNumber` |
| Umbrella export | [`Papers/arxiv_2609_01439.lean`](Papers/arxiv_2609_01439/) | Publicly re-exports all modules of the formalization |
