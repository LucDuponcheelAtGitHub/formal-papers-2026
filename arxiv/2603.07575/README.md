# Formalization of *Topological, metric and fractal properties of one family of self-similar sets* (`arXiv:2603.07575v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Topological, metric and fractal properties of one family of self-similar sets*
- **Author**: Dmytro Karvatskyi
- **Copyright**: Copyright © 2026 Dmytro Karvatskyi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2603.07575 (`arXiv:2603.07575v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2603.07575v2`, translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope & Verification

This directory and the umbrella module `Papers/arxiv_2603_07575.lean` formalize all mathematical definitions, background theorems, lemmas, main theorem, corollaries, and final observations in Sections 1–4 of `arXiv:2603.07575v2` (`OPSSS.tex`):

- **Axiomatic foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars. Both the Section 1–2 background theorems (Kakeya's perfectness theorem, the Kakeya–Hornich–Menon theorem, the Guthrie–Nymann–Sáenz topological classification of achievement sets, Hutchinson's attractor theorem, Moran's countable/finite similarity Hausdorff dimension theorem, and Schief's one-dimensional positive-measure OSC theorem) and the Section 3–4 main results are proved from Mathlib foundations.
- **Indexing and parameter conventions**: In `OPSSS.tex`, $\mathbb{N}$ denotes $\{1, 2, \dots\}$ (contrasted with $\mathbb{N}_0 = \{0, 1, \dots\}$ in the proof of Lemma 3), whereas Lean's `ℕ` starts at `0`. Results that depend on having at least $2l \ge 2$ outer branches (such as M-Cantorval topology and positive boundary Hausdorff dimension; at $l = 0$ one has $K_0 = [0, 1]$) carry the explicit hypothesis `(hl : 1 ≤ l)`. Sequence and digit indices are $0$-based in Lean, with explicit $1$-based index formulas proved alongside for direct comparison with the paper.
- **Excluded material**: The concluding open questions at the end of Section 4 are informal expository remarks rather than theorem statements.

## Module Structure

| Module | Mathematical contents |
| :--- | :--- |
| `PaperLib/Analysis/AchievementSet/Basic.lean` | Series tails, binary subsum maps, achievement sets, perfectness, and midpoint symmetry (Section 1). |
| `PaperLib/Analysis/AchievementSet/Cantorval.lean` | Model M-Cantorval construction, regularity, and topological characterization (Section 1). |
| `PaperLib/Analysis/AchievementSet/Kakeya.lean` | Kakeya's condition and the Kakeya–Hornich–Menon interval/Cantor-set characterizations (Section 1). |
| `PaperLib/Analysis/AchievementSet/Trichotomy.lean` | Guthrie–Nymann–Sáenz topological classification of achievement sets (Section 1). |
| `PaperLib/Dynamics/IteratedFunctionSystem/OpenSetCondition/SchiefMeasure.lean` | 1D contracting-similarity IFSs, symbolic coding, Moran similarity dimension, and Schief's positive-measure theorem (Section 2). |
| `PaperLib/Dynamics/ConformalIFS/HausdorffDim.lean` | Countable conformal iterated function systems (`Dynamics.IsConformalIFS`), topological pressure, Mauldin–Urbański Theorem 3.15, and Moran's countable similarity dimension formula. |
| `Papers/arxiv_2603_07575/Defs.lean` | Digit set $T_l$, homogeneous IFS $\Psi_l$, $(2l + 2)$-adic set $K_l$, multigeometric series $\sum z_n$, attractor equivalence, hull $H_l$, and core interval $I_l$ (Section 3). |
| `Papers/arxiv_2603_07575/BasicProperties.lean` | Multigeometric subsum equivalence, convex hull $\mathrm{conv}(K_l) = H_l$, midpoint symmetry, and branch extrema (Section 3, Lemma 1). |
| `Papers/arxiv_2603_07575/IntervalContainment.lean` | Backward $(2l + 2)$-adic carry-redistribution algorithm, density in $[(2l + 1)/(2l + 2), 1]$, central interval containment $I_l \subseteq K_l$, and block-tail Kakeya inequalities (Section 3, Lemma 2). |
| `Papers/arxiv_2603_07575/OuterSeparation.lean` | Central branch iterates, countable outer piece indexing `OuterPieceIndex`, outer similarity maps $\phi_p$, and ambient open separation $V_l$ (Section 3). |
| `Papers/arxiv_2603_07575/Decomposition.lean` | Disjoint affine decomposition of $K_l \setminus I_l$, monotone endpoint limits, and interior/frontier decompositions (Section 3, Lemma 3). |
| `Papers/arxiv_2603_07575/MeasureAndDimension.lean` | M-Cantorval corollary, exact Lebesgue measure $\mathcal{L}^1(K_l) = \mathcal{L}^1(\mathrm{int}(K_l)) = 1$, countable open-interval decomposition of $\mathrm{int}(K_l)$, countable CIFS instantiation, and boundary Hausdorff dimension $\dim_{\mathrm{H}}(\mathrm{fr}(K_l)) = \frac{\log(2l + 1)}{\log(2l + 2)}$ (Section 3, Theorem D). |
| `Papers/arxiv_2603_07575/MainResults.lean` | 1-to-1 recalls for Section 1–2 background theorems (Theorems A, B, C, Corollary 1, Hutchinson), unified Section 3 statements, Guthrie–Nymann Cantorval ($l = 1$), Section 4 OSC/interior witness analysis, and concrete $l = 1$ non-vacuity witness. |
| `Papers/arxiv_2603_07575.lean` | Top-level paper umbrella re-exporting all modules above. |

## Section-by-Section Correspondence with `arXiv:2603.07575v2`

| Source item (`OPSSS.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, series tails $U_n$ and achievement set $E(u_n)$ | `Real.seriesTail`, `Real.achievementMap`, `Real.achievementSet` |
| Section 1, $E(u_n) \subseteq [0, \sum u_n]$ perfect and midpoint-symmetric | `Real.achievementSet_subset_Icc`, `Real.perfect_achievementSet`, `Real.sub_mem_achievementSet_iff` |
| Section 1, Theorem A & Kakeya's condition | `Papers.arxiv_2603_07575.theoremA_kakeyaHornichMenon`, `Real.SatisfiesKakeyaCondition` |
| Section 1, Theorem B | `Papers.arxiv_2603_07575.theoremB_guthrieNymannSaenz`, `Real.modelCantorval`, `Real.IsMCantorval` |
| Section 1, Corollary 1 | `Papers.arxiv_2603_07575.corollary1_nonKakeya` |
| Section 2, 1D similarity IFS, Hutchinson attractor, coding map, OSC, similarity dimension | `Dynamics.affineSimIFS`, `Dynamics.IsContractingSimilarity`, `Papers.arxiv_2603_07575.hutchinson_attractor_unique`, `Dynamics.simCodingMap`, `Dynamics.SatisfiesOSC`, `Dynamics.similarityDim` |
| Section 2, Theorem C | `Papers.arxiv_2603_07575.theoremC_schief` |
| Section 3, $T_l$, $\Psi_l$, $K_l$, $\sum z_n$, attractor & subsum representations | `Papers.arxiv_2603_07575.cantorvalDigit`, `Papers.arxiv_2603_07575.cantorvalDigitFinset`, `Papers.arxiv_2603_07575.cantorvalIFS`, `Papers.arxiv_2603_07575.cantorvalSet`, `Papers.arxiv_2603_07575.cantorvalSeries`, `Papers.arxiv_2603_07575.cantorvalSet_eq_attractor`, `Papers.arxiv_2603_07575.cantorvalSet_eq_range_subsum`, `Papers.arxiv_2603_07575.cantorvalSet_eq_achievementSet` |
| Section 3, Lemma 1 | `Papers.arxiv_2603_07575.lemma1_basic_properties`, `Papers.arxiv_2603_07575.convexHull_cantorvalSet`, `Papers.arxiv_2603_07575.two_mul_midpoint_sub_mem_cantorvalSet_iff`, `Papers.arxiv_2603_07575.isLeast_image_cantorvalIFS_cantorvalHull_of_le`, `Papers.arxiv_2603_07575.isLeast_image_cantorvalIFS_cantorvalHull_of_ge`, `Papers.arxiv_2603_07575.isGreatest_image_cantorvalIFS_cantorvalHull_of_le`, `Papers.arxiv_2603_07575.isGreatest_image_cantorvalIFS_cantorvalHull_of_ge` |
| Section 3, Lemma 2 & Equation (2) | `Papers.arxiv_2603_07575.cantorvalRedistribute`, `Papers.arxiv_2603_07575.exists_fin_mem_cantorvalDigitFinset_sum_eq`, `Papers.arxiv_2603_07575.exists_mem_cantorvalSet_abs_sub_lt`, `Papers.arxiv_2603_07575.Icc_two_mul_add_one_div_subset`, `Papers.arxiv_2603_07575.cantorvalCoreInterval_subset_cantorvalSet`, `Papers.arxiv_2603_07575.lemma2_coreInterval_subset` |
| Section 3, Corollary 2 ($K_l$ is a Cantorval) | `Papers.arxiv_2603_07575.cantorvalSeriesTail_lt_iff`, `Papers.arxiv_2603_07575.cantorvalSeries_lt_tail_iff`, `Papers.arxiv_2603_07575.not_satisfiesKakeyaCondition_cantorvalSeries`, `Papers.arxiv_2603_07575.isMCantorval_cantorvalSet`, `Papers.arxiv_2603_07575.corollary2_cantorval` |
| Section 3, Lemma 3 | `Papers.arxiv_2603_07575.cantorvalOuterMap`, `Papers.arxiv_2603_07575.pairwise_disjoint_image_cantorvalSet`, `Papers.arxiv_2603_07575.cantorvalSet_diff_coreInterval`, `Papers.arxiv_2603_07575.card_outerSlice`, `Papers.arxiv_2603_07575.lemma3_cantorvalSet_diff_coreInterval`, `Papers.arxiv_2603_07575.strictMono_cantorvalOuterMap_inl`, `Papers.arxiv_2603_07575.tendsto_cantorvalOuterMap_inl`, `Papers.arxiv_2603_07575.strictAnti_cantorvalOuterMap_inr`, `Papers.arxiv_2603_07575.tendsto_cantorvalOuterMap_inr` |
| Section 3, Theorem D | `Papers.arxiv_2603_07575.theorem1_measure_and_boundary_dimH`, `Papers.arxiv_2603_07575.volume_cantorvalSet`, `Papers.arxiv_2603_07575.volume_interior_cantorvalSet`, `Papers.arxiv_2603_07575.volume_frontier_cantorvalSet`, `Papers.arxiv_2603_07575.interior_cantorvalSet_eq_iUnion_openIntervals`, `Papers.arxiv_2603_07575.add_tsum_cantorvalInteriorLayerLength`, `Papers.arxiv_2603_07575.isConformalIFS_cantorvalOuter`, `Papers.arxiv_2603_07575.dimH_frontier_cantorvalSet`, `Papers.arxiv_2603_07575.toReal_dimH_frontier_cantorvalSet_ne_intCast`, `Papers.arxiv_2603_07575.dimH_frontier_cantorvalSet_ne_natCast` |
| Section 3, Corollary 3 (Guthrie–Nymann Cantorval $K_1$) | `Papers.arxiv_2603_07575.guthrieNymannCantorval`, `Papers.arxiv_2603_07575.guthrieNymannCantorval_eq`, `Papers.arxiv_2603_07575.corollary3_guthrieNymannCantorval`, `Papers.arxiv_2603_07575.guthrieNymann_nonvacuity_witness` |
| Section 4, Similarity dimension $1$, OSC via Schief, and $\mathrm{int}(K_l)$ as OSC witness | `Papers.arxiv_2603_07575.similarityDim_cantorvalIFS`, `Papers.arxiv_2603_07575.satisfiesOSC_cantorvalIFS`, `Papers.arxiv_2603_07575.satisfiesSOSC_cantorvalIFS`, `Papers.arxiv_2603_07575.cantorvalIFS_image_interior_subset`, `Papers.arxiv_2603_07575.pairwise_disjoint_cantorvalIFS_image_interior`, `Papers.arxiv_2603_07575.isOSCWitness_interior_cantorvalSet`, `Papers.arxiv_2603_07575.section4_osc_observations` |

## Formalization Notes

Every theorem, lemma, and corollary statement in `arXiv:2603.07575v2` (`OPSSS.tex`) holds verbatim under the paper's standing parameter convention $l \ge 1$, with no mathematical divergences from the pinned `v2` manuscript. For Lean convenience, the main theorem (compiled as Theorem D in `OPSSS.tex`) is named `Papers.arxiv_2603_07575.theorem1_measure_and_boundary_dimH`, sequences and digit sets are $0$-indexed, and statements requiring at least two outer branches carry the explicit hypothesis `(hl : 1 ≤ l)` matching the paper's convention $\mathbb{N} = \{1, 2, \dots\}$.
