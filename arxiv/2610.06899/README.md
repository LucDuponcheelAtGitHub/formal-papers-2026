# Formalization of `arXiv:2610.06899v1`: *The number of Laplacian eigenvalues of trees less than one*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The number of Laplacian eigenvalues of trees less than one*
- **Author(s)**: Jiaxin Guo, Tao Hu, Quanyu Tang
- **Copyright**: Copyright © 2026 Jiaxin Guo, Tao Hu, Quanyu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06899 (`arXiv:2610.06899v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), in Lean 4 inside `namespace Papers.arxiv_2610_06899`. Every original theorem, lemma, and corollary of the paper — including the complete structural classification of extremal trees attaining $m_T[0,1) = \lceil(d(T)+1)/3\rceil$ (Theorem 1.4), its equivalence with $\gamma(T) = \lceil(d(T)+1)/3\rceil$ (Corollary 4.2), the counting upper bound $|\mathcal{T}_n^*| \le (n+2)2^{n-3}$ (Lemma 5.1), and the asymptotic theorems $\lim_{n\to\infty} |\mathcal{T}_n^*|/|\mathcal{T}_n| = 0$ (Theorem 1.5, solving the Guo–Xue–Liu conjecture) and almost-all bound $m_T[0,1) \ge \lceil(d(T)+1)/3\rceil + 1$ (Corollary 5.3) — is proved unconditionally under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2610_06899.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2610_06899/GraphOps.lean` — Self-contained graph and Laplacian operations (`ascLapEigenvalue`, `IsPendant`, `bridgeJoin`, `attachPendants`) built on canonical `SimpleGraph`, `SimpleGraph.lapMatrix`, and `Matrix.IsHermitian.eigenvaluesInc`.
- `Papers/arxiv_2610_06899/Defs.lean` — Spectral counts (`lapCountIn`, `lapCountLtOne`, `lapMultOne`, `lapCountGtOne`), `IsNonzeroEigenvalueOneVertex`, `IsDiametralPath`, `ceilDivThree`, `admissibleSetD1`, `modThreeLabel`, `distToSet`, `HasMaxDistFromPathTwo`, Class (i) and Class (ii) extremal tree families (`IsClassOneExtremalTree`, `classTwoStarTree`, `IsClassTwoExtremalTree`), forbidden patterns `forbiddenF1`–`forbiddenF4` and `forbiddenC1`–`forbiddenC3`, `treeT6`, `IsExtremalLapTree`, and unlabeled tree counts (`unlabeledTreeCount`, `unlabeledExtremalTreeCount`).
- `Papers/arxiv_2610_06899/Preliminaries.lean` — Isomorphism invariance of diameter and spectral counts, small graphs ($P_1, P_2, T_6$), periodic eigenvalue-$1$ eigenvectors on $P_{3k}$, and admissibility of $V_s$ for $d = 3k + 1$.
- `Papers/arxiv_2610_06899/Section2_Spectral.lean` — Theorem 1.1 (`thm:HJT`), Lemma 2.1 (`lem:dom-lower`), Lemma 2.2 (`lem:contraction`), Corollary 2.3 (`cor:contraction`), path spectrum and Lemma 2.4 (`lem:spectral-lower`), Lemma 2.5 (`lem:joining-eigenvalue-one`), Lemma 2.6 (`lem:cut-additivity`), Lemma 2.7 (`lem:depth-three`) + $T \cup P_3$ remark, and Corollary 2.8 (`cor:distance-two`).
- `Papers/arxiv_2610_06899/Section3A_Base.lean` — Lemma 3.1 (`lem:pendant-monotonicity`), Lemma 3.2 nonzero endpoints, Lemma 3.4 (`lem:nonzero-tail`), characteristic polynomial and spectral count $m_{T_6}[0,1) = 3$ for $T_6$, and Lemma 3.6 (`lem:F-structure`).
- `Papers/arxiv_2610_06899/Section3_Splits.lean` — Cut-additivity spectral bounds for `(F1)`, `(F4)`, `(C2)`, and length-$2$ pendant paths in the $d \equiv 2 \pmod 3$ case.
- `Papers/arxiv_2610_06899/Section3A_Lemmas.lean` — Lemma 3.7 (`lem:F-spectral`) cases `(F2)` and `(F3)`, Corollary 3.8 (`cor:d-one`), and the $d \equiv 2 \pmod 3$ necessity classification.
- `Papers/arxiv_2610_06899/Section3B_Structure.lean` — Path reversal symmetries, minimum dominating set characterizations on paths for $d \equiv 0, 1, 2 \pmod 3$, distance-$\le 2$ star-component decomposition, subtree pendant-restoration monotonicity, and `(C1)`–`(C3)` containment characterizations.
- `Papers/arxiv_2610_06899/Section3B_CSpectral.lean` — Lemma 3.10 (`lem:C-spectral`) cases `(C1)` and `(C3)`.
- `Papers/arxiv_2610_06899/Section3B_CLemma.lean` — Lemma 3.9 (`lem:C-structure`) equivalence.
- `Papers/arxiv_2610_06899/Section4_Sufficiency.lean` — Lemma 3.3 (`lem:caterpillar-equality`), Lemma 3.5 (`lem:wrong-leaf`), sufficiency direction of Theorem 1.4 for Classes (i) and (ii), and non-degenerate witnesses (`witness_isClassOneExtremalTree`, `witness_isClassTwoExtremalTree`).
- `Papers/arxiv_2610_06899/Section4_SmallDiam.lean` — Spectral avoidance of `(C1)`–`(C3)` and small-diameter cases ($d = 0, 1, 3$) of Theorem 1.4.
- `Papers/arxiv_2610_06899/Section4_Characterization.lean` — Corollary 3.11 (`cor:d-zero`), Theorem 1.4 (`thm:classification-intro`), Corollary 4.1 (`cor:d-mod-2`), and Corollary 4.2 (`cor:domination-equivalence`).
- `Papers/arxiv_2610_06899/Section5_CountingBase.lean` — Unlabeled counting bounds for Class (i) ($\le 2^{n-1}$) and Class (ii) ($\le (n-2)2^{n-3}$), plus ratio convergence from exponential bounds.
- `Papers/arxiv_2610_06899/Section5_TreeLowerBound.lean` — Unconditional elementary exponential lower bound $|\mathcal{T}_n| \ge \frac{1}{10}(21/10)^{n-6}$ ($n \ge 6$) via 7 pairwise non-isomorphic depth-$\le 2$ spine gadgets.
- `Papers/arxiv_2610_06899/Section5_Counting.lean` — Lemma 5.1 (`lem:counting`), Theorem 1.5 (`thm:asymptotic-intro`), and Corollary 5.3 (`cor:almost-all-plus-one`).

## Paper-to-Lean Declaration Map

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2610_06899.*`) |
| --- | --- | --- |
| Theorem 1.1 (`thm:HJT`) | `...:122-125` | `lapCountLtOne_le_dominationNumber` |
| Problem 1.2 & Theorem 1.4 (`thm:classification-intro`) | `...:139-141, 156-178` | `lapCountLtOne_eq_ceilDivThree_diam_iff`, `isExtremalLapTree_iff_isClassOne_or_isClassTwo` |
| Conjecture 1.3 & Theorem 1.5 (`thm:asymptotic-intro`) | `...:146-149, 228-234` | `tendsto_unlabeledExtremalTreeCount_div_unlabeledTreeCount` |
| Lemma 2.1 (`lem:dom-lower`) | `...:248-251` | `ceilDivThree_diam_le_dominationNumber` |
| Lemma 2.2 (`lem:contraction`) | `...:255-260` | `ascLapEigenvalue_le_contractEdge`, `ascLapEigenvalue_le_contractCompl` |
| Corollary 2.3 (`cor:contraction`) | `...:262-267` | `isTree_quotientByPartition`, `lapCountLtOne_quotientByPartition_le` |
| Lemma 2.4 (`lem:spectral-lower`) | `...:279-282` | `ceilDivThree_diam_le_lapCountLtOne` |
| Lemma 2.5 (`lem:joining-eigenvalue-one`) | `...:288-301` | `lapMultOne_bridgeJoin_of_isNonzero`, `lapMultOne_bridgeJoin_of_not_isNonzero` |
| Lemma 2.6 (`lem:cut-additivity`) | `...:303-308` | `lapCountLtOne_bridgeJoin_of_isNonzero` |
| Lemma 2.7 (`lem:depth-three`) & $T \cup P_3$ remark | `...:333-369` | `ceilDivThree_diam_add_one_le_lapCountLtOne_of_exists_dist_ge_three`, `lapCountLtOne_bridgeJoin_pathGraph_three` |
| Corollary 2.8 (`cor:distance-two`) | `...:370-373` | `hasMaxDistFromPathTwo_of_isExtremalLapTree`, `exists_diametralPath_hasMaxDistFromPathTwo_of_isExtremalLapTree` |
| Lemma 3.1 (`lem:pendant-monotonicity`) | `...:390-394` | `lapCountLtOne_deleteVertex_le_of_isPendant`, `lapCountLtOne_le_adjoinLeaf` |
| Lemma 3.2 (`lem:path-count`) | `...:398-403` | `lapCountLtOne_pathGraph`, `isNonzeroEigenvalueOneVertex_pathGraph_zero`, `isNonzeroEigenvalueOneVertex_pathGraph_last` |
| Lemma 3.3 (`lem:caterpillar-equality`) | `...:417-422` | `lapCountLtOne_caterpillar_of_isMinDominatingSet`, `lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree` |
| Lemma 3.4 (`lem:nonzero-tail`) | `...:430-436` | `isNonzeroEigenvalueOneVertex_attachPendants_last`, `isNonzeroEigenvalueOneVertex_attachPendants_zero` |
| Lemma 3.5 (`lem:wrong-leaf`) | `...:448-453` | `lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos` |
| $T_6$ charpoly & count (Fig. 4) | `...:473-477` | `charpoly_lapMatrix_treeT6`, `lapCountLtOne_treeT6` |
| Lemma 3.6 (`lem:F-structure`) | `...:497-501` | `isAdmissibleD1CaterpillarOverPath_iff_not_containsForbiddenF` |
| Lemma 3.7 (`lem:F-spectral`) | `...:515-519` | `lapCountLtOne_forbiddenF1`, `lapCountLtOne_forbiddenF2`, `lapCountLtOne_forbiddenF3`, `lapCountLtOne_forbiddenF4` |
| Corollary 3.8 (`cor:d-one`) | `...:560-564` | `isClassOneExtremalTree_of_diam_mod_three_eq_one` |
| Lemma 3.9 (`lem:C-structure`) | `...:587-591` | `isClassOne_or_isClassTwo_iff_avoidsForbiddenC` |
| Lemma 3.10 (`lem:C-spectral`) | `...:615-619` | `ceilDivThree_add_one_le_lapCountLtOne_forbiddenC1`, `lapCountLtOne_forbiddenC2`, `lapCountLtOne_forbiddenC3` |
| Corollary 3.11 (`cor:d-zero`) | `...:673-677` | `isClassOne_or_isClassTwo_of_diam_mod_three_eq_zero` |
| Corollary 4.1 (`cor:d-mod-2`) | `...:746-749` | `lapCountLtOne_eq_ceilDivThree_diam_iff_mod_three_eq_two` |
| Corollary 4.2 (`cor:domination-equivalence`) | `...:758-761` | `lapCountLtOne_eq_ceilDivThree_diam_iff_dominationNumber_eq` |
| Lemma 5.1 (`lem:counting`) | `...:777-781` | `unlabeledExtremalTreeCount_le` |
| Lemma 5.2 (`lem:Otter`, cited) | `...:812-818` | Bypassed for Theorem 1.5 / Corollary 5.3 via the elementary unconditional lower bound `unlabeledTreeCount_ge_exp` ($|\mathcal{T}_n| \ge \frac{1}{10}(21/10)^{n-6}$ for $n \ge 6$). |
| Corollary 5.3 (`cor:almost-all-plus-one`) | `...:830-835` | `tendsto_almostAll_lapCountLtOne_ge_ceilDivThree_add_one`, `almostAllUnlabeledIn_isUnlabeledTree_plus_one` |

## Proof Notes

- To keep the entire formalization unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms, the cited asymptotic of Otter (1948) (Lemma 5.2, `lem:Otter`, lines 812–818, which is invoked solely to supply $|\mathcal{T}_n| \gg n 2^n$ in the proof of Theorem 1.5) is replaced by an elementary self-contained lower bound `unlabeledTreeCount_ge_exp` proving $|\mathcal{T}_n| \ge \frac{1}{10}(21/10)^{n-6}$ for all $n \ge 6$ via 7 pairwise non-isomorphic depth-$\le 2$ rooted gadgets attached along a diametral spine.
- In the necessity proof of Theorem 1.4 for $d \equiv 2 \pmod 3$ (line 734, where the source cites Guo–Xue–Liu), `exists_attachPendants_mod_three_eq_one_of_diam_mod_three_eq_two` proves the characterization directly from Lemma 3.5 (`lem:wrong-leaf`), Lemma 2.4 (`lem:spectral-lower`), Lemma 2.6 (`lem:cut-additivity`), and Lemma 3.1 (`lem:pendant-monotonicity`).

## Formalization Notes

None.
