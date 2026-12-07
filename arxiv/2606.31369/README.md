# Constant-Factor Approximation of Maximum Distance-2 Independent Set in Graphs of Bounded Merge-Width

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Maël Dumas, *"Constant-factor approximation of maximum distance-2 independent set in graphs of bounded merge-width"* (`arXiv:2606.31369`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Constant-factor approximation of maximum distance-2 independent set in graphs of bounded merge-width*
- **Author(s)**: Maël Dumas
- **Copyright**: Copyright © 2026 Maël Dumas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31369 (`arXiv:2606.31369v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Modules

Every compiled definition, lemma, theorem, corollary, and remark in `main.tex` is formalized in `namespace Papers.arxiv_2606_31369`, including both the combinatorial integrality-gap theorems and machine-certified Turing-machine polynomial-time approximation algorithms (`Turing.MultiTapeTM.ComputableInPolyTime` and `Cslib.Probability.IsPPTOn`) that do not require a merge sequence or contraction sequence as input:

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2606_31369/Defs.lean) | Distance-$d$ independent/dominating sets, graph powers (`§4`), VC-dimension, neighborhood complexity $\pi_G$, duality order, fractional LP relaxations, and exact LP duality $\gamma^*(G) = \alpha_2^*(G)$. |
| [MergeWidth.lean](Papers/arxiv_2606_31369/MergeWidth.lean) | Merge sequences, radius-$r$ merge-width $\mathrm{mw}_r(G)$ (Definition 2.1), radius monotonicity, maximal contraction chains, induced-subgraph monotonicity, and isomorphism invariance. |
| [NbdComplexity.lean](Papers/arxiv_2606_31369/NbdComplexity.lean) | Sauer–Shelah lemma (Lemma 2.2), linear neighborhood complexity $\pi_G(m) \le k \cdot 2^{k+2} \cdot m$ (Theorem 2.3), and the Section 4 degeneracy bound $\mathrm{mw}_1(G) \le \mathrm{degen}(G) + 2$. |
| [VCDuality.lean](Papers/arxiv_2606_31369/VCDuality.lean) | Linear VC-dimension bound $\mathrm{VC}(G) \le 30 \cdot \mathrm{mw}_1(G)$ (Theorem 2.4) and duality order $80 \cdot \mathrm{VC}(G) + 40$ via LP minimax and $\varepsilon$-nets (Theorem 2.5). |
| [SetCoverGap.lean](Papers/arxiv_2606_31369/SetCoverGap.lean) | Multi-round randomized halving via Hoeffding's inequality and Minimum Dominating Set integrality gaps (Theorems 2.6 and 2.7). |
| [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean) | Low-weight radius-$2$ ball bounds for radius-$2$ merge-width (Lemma 3.1), radius-$3$ merge-width (Lemma 3.2), and twin-width (Corollary 3.5), greedy rounding, Theorem 3.3, Corollary 3.4, Corollary 3.5, and non-vacuity/source-note witnesses. |
| [GargKonemann.lean](Papers/arxiv_2606_31369/GargKonemann.lean) | Deterministic polynomial-time doubling-weight Garg–Könemann primal-dual $3$-approximation LP solver on `Cslib.Complexity.Graph`. |
| [MIISApprox.lean](Papers/arxiv_2606_31369/MIISApprox.lean) | Deterministic polynomial-time Turing-machine MIIS algorithm (`miisApproxAlg`) establishing Theorems 1.1, 3.3, and Corollary 3.5 without requiring a decomposition sequence. |
| [MDSApproxCore.lean](Papers/arxiv_2606_31369/MDSApproxCore.lean) | Strict probabilistic polynomial-time Turing-machine MDS algorithm core (`mdsApproxAlg`, `isPPTOn_mdsApproxAlg`) and exact integer halving thresholds. |
| [MDSApprox.lean](Papers/arxiv_2606_31369/MDSApprox.lean) | Deterministic validity, expected-size coupling, and high-probability approximation guarantees for `mdsApproxAlg` establishing Theorems 2.6 and 2.7. |

### Upstream Reuse

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`:
- `SimpleGraph.IsDominatingSet` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`)
- `SimpleGraph.metricBall` (`PaperLib.Combinatorics.SimpleGraph.MetricBall`)
- `SimpleGraph.degeneracy` (`PaperLib.Combinatorics.SimpleGraph.Degeneracy`)
- `SimpleGraph.twinWidth`, `SimpleGraph.IsFinsetPartition`, `SimpleGraph.IsContractionStep`, `SimpleGraph.twinWidth_pathGraph_four` (`PaperLib.Combinatorics.StructuralDecomposition.TwinWidth`)
- `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`)
- `Cslib.MachineLearning.PACLearning.growthFunction_le_sum_choose`, `growthFunction_le_add_one_pow`, `measure_pi_not_isEpsNet_le_of_vcSampleSize_le` (`Cslib.MachineLearning.PACLearning.*`)
- `Cslib.BitString.card_filter_le_card_filter_sub_half_le` (`CslibFrontier.Foundations.Combinatorics.Hoeffding`)
- `Cslib.Complexity.Graph`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Probability.IsPPTOn`, `Cslib.BitString.sampleList` (`CslibFrontier.Computability.*`)

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Graph & LP defs (`main.tex:283-391`) | `IsDistIndepSet`, `IsDist2IndepSet`, `dist2IndepNum`, `dominationNum`, `IsDistDominatingSet`, `vcDim`, `neighborhoodComplexity`, `IsDualPair`, `HasDualityOrder`, `IsFracDom`, `IsFracDist2Indep`, `fracDomNum`, `fracDist2IndepNum`, `fracDomNum_eq_fracDist2IndepNum` | [Defs.lean](Papers/arxiv_2606_31369/Defs.lean) |
| Definition 2.1 (`def:mw`, `main.tex:304-322`) | `IsMergeSeq`, `mergeSeqRadiusWidth`, `HasMergeWidthLe`, `mergeWidth`, `mergeWidth_mono_radius`, `mergeWidth_induce_le`, `Iso.mergeWidth_eq` | [MergeWidth.lean](Papers/arxiv_2606_31369/MergeWidth.lean) |
| Lemma 2.2 (`main.tex:337-339`, Sauer–Shelah) | `neighborhoodComplexity_le_sum_choose`, `neighborhoodComplexity_le_add_one_pow`, `sauer_shelah_lemma` | [NbdComplexity.lean](Papers/arxiv_2606_31369/NbdComplexity.lean) |
| Theorem 2.3 (`thm:nbd_complexity`, `main.tex:344-347`) | `neighborhoodComplexity_le_of_mergeWidth_two`, `neighborhoodComplexity_le_of_mergeWidth_two_eq` | [NbdComplexity.lean](Papers/arxiv_2606_31369/NbdComplexity.lean) |
| Theorem 2.4 (`thm:vc_mw1`, `main.tex:351-353`) | `vcDim_le_of_mergeWidth_one` | [VCDuality.lean](Papers/arxiv_2606_31369/VCDuality.lean) |
| Theorem 2.5 (`thm:dual_vc`, `main.tex:364-366`) | `hasDualityOrder_of_vcDim`, `hasDualityOrder_of_mergeWidth_one` | [VCDuality.lean](Papers/arxiv_2606_31369/VCDuality.lean) |
| Theorem 2.6 (`thm:approx_mds`, `main.tex:397-400`) | `dominationNum_le_of_neighborhoodComplexity` (integrality gap); `mdsApproxAlg`, `isPPTOn_mdsApproxAlg`, `thm_approx_mds` (strict PPT algorithm) | [SetCoverGap.lean](Papers/arxiv_2606_31369/SetCoverGap.lean), [MDSApproxCore.lean](Papers/arxiv_2606_31369/MDSApproxCore.lean), [MDSApprox.lean](Papers/arxiv_2606_31369/MDSApprox.lean) |
| Theorem 2.7 (`thm:mds_gap`, `main.tex:405-408`) | `dominationNum_le_of_mergeWidth_two` (integrality gap); `thm_mds_approx_mergeWidth_two` (strict PPT algorithm) | [SetCoverGap.lean](Papers/arxiv_2606_31369/SetCoverGap.lean), [MDSApproxCore.lean](Papers/arxiv_2606_31369/MDSApproxCore.lean), [MDSApprox.lean](Papers/arxiv_2606_31369/MDSApprox.lean) |
| Lemma 3.1 (`lem:mw_ball`, `main.tex:419-456`) | `exists_ball_two_weight_le_of_mergeWidth_two`, `exists_pos_ball_two_weight_le_of_mergeWidth_two` | [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean) |
| Lemma 3.2 (`lem:mw3_ball`, `main.tex:460-469`) | `exists_ball_two_weight_le_of_mergeWidth_three` | [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean) |
| Theorem 3.3 (`thm:miis_approx`, `main.tex:475-477`) | `miis_integrality_gap_mergeWidth` (LP rounding); `miisApproxAlg`, `computableInPolyTime_miisApproxAlg`, `thm_miis_approx` (deterministic polytime) | [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean), [MIISApprox.lean](Papers/arxiv_2606_31369/MIISApprox.lean) |
| Theorem 1.1 (`thm:main`, `main.tex:251-254`) | `thm_main`, `computableInPolyTime_miisApproxAlg` | [MIISApprox.lean](Papers/arxiv_2606_31369/MIISApprox.lean) |
| Corollary 3.4 (`main.tex:497-499`) | `dominationNum_le_dist2IndepNum_of_mergeWidth_two` | [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean) |
| Corollary 3.5 (`main.tex:508-520`) | `exists_ball_two_weight_le_of_twinWidth`, `miis_integrality_gap_twinWidth`; `cor_twinWidth_approx` (deterministic polytime without contraction sequence) | [BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean), [MIISApprox.lean](Papers/arxiv_2606_31369/MIISApprox.lean) |
| §4 Graph-power reduction (`main.tex:524-527`) | `graphPower`, `isDominatingSet_graphPower_iff`, `isDist2IndepSet_graphPower_iff` | [Defs.lean](Papers/arxiv_2606_31369/Defs.lean) |
| §4 Degeneracy remark (`main.tex:534`) | `mergeWidth_one_le_degeneracy_add_two` | [NbdComplexity.lean](Papers/arxiv_2606_31369/NbdComplexity.lean) |
| §4 Open questions (`main.tex:536-548`) | Open research questions (no theorem claimed in source). | — |

## Formalization Notes

During formalization of `arXiv:2606.31369`, we recorded four minor boundary clarifications relative to the prose statements in `main.tex`, each verified with a compiling witness under standard Lean axioms:

1. **Duality on overlapping sets (`main.tex:357-362`, `arXiv:2606.31369`):** The prose writes the duality condition as $X \subseteq N_G(S)$ or $X \subseteq N_{\overline{G}}(S)$ for subsets $X, Y \subseteq V(G)$. When $X$ and $Y$ are not disjoint (for example $X = Y = \{v\}$), loopless open neighborhoods exclude $v$ from both $N_G(\{v\})$ and $N_{\overline{G}}(\{v\})$, so no subset $S \subseteq \{v\}$ satisfies either inclusion; see `Papers.arxiv_2606_31369.not_exists_literal_openNeighbor_dual_singleton` ([Defs.lean](Papers/arxiv_2606_31369/Defs.lean)). Using the standard relational phrasing `IsDualPair` ($\forall x \in X, \exists y \in S, G.\mathrm{Adj}\,x\,y$ or $\forall x \in X, \exists y \in S, \neg G.\mathrm{Adj}\,x\,y$) holds for all pairs $X, Y \subseteq V(G)$ and agrees identically with the open-neighborhood phrasing on all disjoint pairs (`Papers.arxiv_2606_31369.isDualPair_iff_openNeighborSet_of_disjoint`), which covers every application in Lemma 3.1 ($X_B \cap X = \emptyset$).
2. **Boundary case $m = 0$ in neighborhood complexity (`main.tex:338, 346`, `arXiv:2606.31369`):** For any nonempty graph $G$, the empty subset $A = \emptyset$ admits one trace ($\emptyset$), giving $\pi_G(0) = 1$, whereas $k \cdot 2^{k+2} \cdot 0 = 0$; see `Papers.arxiv_2606_31369.neighborhoodComplexity_zero_gt_mul_zero` ([BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean)). Accordingly, Lemma 2.2 (`sauer_shelah_lemma`), Theorem 2.3 (`neighborhoodComplexity_le_of_mergeWidth_two`), and Theorem 2.6 (`dominationNum_le_of_neighborhoodComplexity`, `thm_approx_mds`) state the hypothesis/conclusion for $1 \le m$.
3. **Nonzero weight hypothesis in Lemma 3.2 (`main.tex:460-469`, `arXiv:2606.31369`):** The statement asks for a vertex $x$ with $w^*(x) > 0$ and $w^*(\mathrm{Ball}_G^2(x)) = O(k)$ for any fractional $2$-independence weight function $w^*$. For the identically zero weight function $w^* \equiv 0$, no vertex satisfies $w^*(x) > 0$; see `Papers.arxiv_2606_31369.not_exists_pos_of_zero_fracDist2Indep` ([BallBounds.lean](Papers/arxiv_2606_31369/BallBounds.lean)). Adding the hypothesis `∃ v, 0 < w v` yields the exact bound `8 * k` (`exists_ball_two_weight_le_of_mergeWidth_three`), noting also that the merged part $X$ at the first step exceeding $2$ satisfies $w^*(X) \le 4$ (with equality possible when both merged parts have weight $2$), which is absorbed seamlessly into the $8k$ bound.
4. **Non-asymptotic bounds at parameter value $0$ (`main.tex:365, 508`, `arXiv:2606.31369`):** For graphs with $\mathrm{VC}(G) = 0$ (e.g., edgeless or complete graphs) or $\mathrm{tww}(G) = 0$ (cographs), the asymptotic bounds $O(\mathrm{VC}(G))$ and $O(k^2)$ are stated with explicit additive constants $80 \cdot \mathrm{VC}(G) + 40$ (`hasDualityOrder_of_vcDim`) and $k^2 + 2k + 2$ (`exists_ball_two_weight_le_of_twinWidth`, `miis_integrality_gap_twinWidth`, `cor_twinWidth_approx`).
