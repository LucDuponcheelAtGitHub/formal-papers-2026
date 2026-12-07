# The Moran--Hutchinson Formula in Semimetric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kazuki Okamura, *The Moran--Hutchinson formula in semimetric spaces*, `arXiv:2608.16817v1` (compiled LaTeX source in `semimetric-Hutchinson-arXiv-v1.tex`).

## Source & Attribution

- **Title**: *The Moran--Hutchinson formula in semimetric spaces*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2026 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16817 (`arXiv:2608.16817v1`, formalized from `arXiv:2608.16817v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in Sections 1–6 of `semimetric-Hutchinson-arXiv-v1.tex` (`arXiv:2608.16817v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or imported megatheorems. All cited structural prerequisites (the Bessenyei–Páles fixed-point theorem, Kocsis–Páles / Bessenyei–Pénzes attractor existence, Borel Carathéodory measurability for semimetric Hausdorff outer measures, and Schief's separation / hyperspace argument via Bishop–Peres) are proved directly in Lean.

Paper-independent semimetric carriers and dimension theory used by this formalization live in `PaperLib`:

- `PaperLib.Topology.MetricSpace.RegularSemimetric` — semimetric spaces, regularity, two-step triangle modulus, Chittenden–Frink metrization, Cauchy sequences, completeness, and uniform equivalence.
- `PaperLib.Topology.MetricSpace.NormalSemimetric` — semimetric balls, interior, extended-real diameter, sequential closure and compactness, normality, boundedness and Heine–Borel characterizations, right-continuous comparison functions, and the Bessenyei–Páles fixed-point theorem.
- `PaperLib.Topology.MetricSpace.SemimetricDimension` — strong regularity, quasi-metric permanence, geometric doubling, semimetric and open-cover Hausdorff outer measures, Borel Carathéodory measurability, similitude scaling, Hausdorff dimension, and lower/upper Minkowski dimensions.

## Module Overview

Entry point: `Papers.arxiv_2608_16817` (`Papers/arxiv_2608_16817.lean`).

| Module | Paper Section | Key Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_16817/Attractor.lean` | Section 2 | Hausdorff semimetric $d_H$ on nonempty compacts, completeness/regularity/normality of $d_H$, Hutchinson operator $F$, supremum comparison function, unique attractor `attractor_existsUnique`. |
| `Papers/arxiv_2608_16817/InvariantMeasure.lean` | Section 3 | Word compositions, singleton intersection (`iInter_prefixWord_image_eq_singleton`), continuous surjective coding map $\Psi$ (`codingMap_continuous_and_surjective`), invariant Borel probability measure $\mu_{\mathbf{p}}$ (`exists_invariant_borel_probMeasure`). |
| `Papers/arxiv_2608_16817/SimilitudesAndCutSets.lean` | Sections 4–5 (shared) | Local doubling (`IsLocallySemimetricDoubling`, Remark 4.3), disjoint ball-sandwiched cardinality bound, open set condition and contracting surjective similitudes, $K \subseteq \overline{V}$, ball surjectivity, word homeomorphisms, minimal cut-sets, and scale cut-sets $\Pi_\rho$. |
| `Papers/arxiv_2608_16817/MoranHutchinson.lean` | Section 4 | Similarity dimension existence/uniqueness, small-scale open-set mass bound (`exists_invariantMeasure_open_bound`), non-atomicity, linear-diameter open supersets, Moran–Hutchinson formula (`moran_hutchinson_formula`), and Remark 4.11 converse inequalities. |
| `Papers/arxiv_2608_16817/OpenHausdorffSeparation.lean` | Section 5 (part 1) | Open Hausdorff outer measure $\mathcal{H}^\alpha_o$ on $K$ and disjointness on incomparable cylinders, set-to-set distance, Hausdorff cylinder separation, compactness of ball closures, and regularity/total boundedness of hyperspace $\mathbf{C}(E)$. |
| `Papers/arxiv_2608_16817/OpenSetNecessity.lean` | Section 5 (part 2) | $\varepsilon$-neighborhoods $G_\varepsilon$, diameter cut-sets $\Pi_b$, overlapping cut-sets $\Gamma_\varepsilon(v)$, uniform preimage containment, uniform bound on $|\Gamma_\varepsilon(v)|$ (Proposition 5.7), maximizer separation, and necessity/equivalence of the open set condition (`openSetCondition_of_semimetricHausdorffMeasure_pos`). |
| `Papers/arxiv_2608_16817/PowerSemimetrics.lean` | Section 6 (infrastructure) | One-dimensional power semimetric $|x - y|^\beta$ (`realPowerSemimetric`), Euclidean Hausdorff measure/dimension scaling, two-map IFS `realTwoMapIFS` (OSC and $[0, 1]$ overlap regimes), planar anisotropic semimetric `planarAnisotropicSemimetric`, and four-map IFS `planarFourMapIFS`. |
| `Papers/arxiv_2608_16817/Examples.lean` | Section 6 | End-to-end verification of Examples 6.1 and 6.2 (`realTwoMapIFS_moran_hutchinson`, `realTwoMapIFS_overlap_failure`, `planarFourMapIFS_moran_hutchinson`) plus concrete non-metric witnesses (`realTwoMapIFS_nonmetric_witness`, `planarFourMapIFS_nonmetric_witness`). |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
| :--- | :--- |
| Section 2, framework & definitions (`\label{sec:frame}`, lines 103–134) | `Metric.IsSemimetric`, `Metric.semimetricBall`, `Metric.semimetricTopology`, `Metric.IsSemimetricComplete`, `Metric.semimetricTriangleModulus`, `Metric.IsRegularSemimetric`, `Metric.IsNormalSemimetric`, `Metric.semimetricInterior` (`NormalSemimetric`) |
| Section 2, Lemma 2.1 (`\label{lem:interior-open}`, lines 136–140) & Hausdorff remark (line 158) | `Metric.isOpen_semimetricInterior`, `Metric.exists_semimetricBall_subset_semimetricInterior` (`NormalSemimetric`); `Metric.t2Space_semimetricTopology` (`RegularSemimetric`) |
| Section 2, Lemma 2.2 (`\label{lem:seq-closure}`, lines 162–193) | `Metric.mem_closure_semimetricTopology_iff_seq`, `Metric.isClosed_semimetricTopology_iff_seq`, `Metric.isCompact_semimetricTopology_iff_isSeqCompact` (`NormalSemimetric`) |
| Section 2, Lemma 2.3 (`\label{lem:bounded-basic}`, lines 197–209) | `Metric.IsSemimetricBounded`, `Metric.semimetricDiam`, `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top`, `Metric.IsSemimetricTotallyBounded`, `Metric.isCompact_iff_isClosed_and_isSemimetricTotallyBounded` (`NormalSemimetric`) |
| Section 2, Lemma 2.4 (`\label{lem:comparison-basic}`, lines 226–229) | `IsComparisonFunction.map_zero`, `IsComparisonFunction.apply_lt_self`, `Metric.IsRightContinuousComparisonFunction.max`, `Metric.isRightContinuousComparisonFunction_sup`, `supComparisonFunction`, `isRightContinuousComparisonFunction_supComparisonFunction` |
| Section 2, Theorem 2.5 (`\label{thm:Bessenyei-Pales-FP}`, lines 233–236) | `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction` (`NormalSemimetric`) |
| Section 2, Theorem 2.6 (`\label{thm:attractor}`, lines 240–245) | `hausdorffSemimetric`, `isSemimetric_hausdorffSemimetric`, `isRegularSemimetric_hausdorffSemimetric`, `isNormalSemimetric_hausdorffSemimetric`, `isSemimetricComplete_hausdorffSemimetric`, `hutchinsonOperator`, `attractor_existsUnique` (`Attractor`) |
| Section 2, Remark 2.7 (quasi-metric / $b$-metric, lines 250–255) | `Metric.isNormalSemimetric_of_quasiMetric`, `Metric.isStronglyRegularSemimetric_of_quasiMetric`, `Metric.IsStronglyRegularSemimetric.isRegularSemimetric` (`SemimetricDimension`) |
| Section 2, Hausdorff and Minkowski dimensions (lines 260–279) | `Metric.semimetricHausdorffMeasure`, `Metric.semimetricHausdorffDim`, `Metric.semimetricCoveringNumber`, `Metric.semimetricLowerMinkowskiDim`, `Metric.semimetricUpperMinkowskiDim`, `Metric.semimetricHausdorffMeasure_eq_zero_of_lt`, `Metric.semimetricHausdorffDim_le_semimetricLowerMinkowskiDim`, `Metric.semimetricLowerMinkowskiDim_le_semimetricUpperMinkowskiDim` (`SemimetricDimension`) |
| Section 3, Proposition 3.1 (`\label{prop:exist-inv-measure}`, lines 286–295) | `invariantMeasure`, `exists_invariant_borel_probMeasure` (`InvariantMeasure`) |
| Section 3, Lemma 3.2 (lines 300–302) | `iInter_prefixWord_image_eq_singleton` (`InvariantMeasure`) |
| Section 3, Lemma 3.3 (`\label{lem:conti-surj}`, lines 326–328) & Remark 3.4 (lines 374–376) | `codingMap`, `codingMap_continuous_and_surjective` (`InvariantMeasure`); non-uniqueness remark reflected in existence statement `exists_invariant_borel_probMeasure` |
| Section 4, Assumption 4.1 (`\label{ass:two-additional-metric}`, lines 387–392) | `Metric.IsStronglyRegularSemimetric`, `Metric.IsSemimetricDoubling` (`SemimetricDimension`) |
| Section 4, Lemma 4.2 (`\label{lem:number-disjoint}`, lines 397–405) | `exists_disjoint_sandwiched_card_bound` (`SimilitudesAndCutSets`) |
| Section 4, Remark 4.3 (local doubling, lines 435–438) | `IsLocallySemimetricDoubling`, `exists_ball_cover_pow_of_local_doubling`, `exists_disjoint_sandwiched_card_bound_of_local_doubling` (`SimilitudesAndCutSets`), `exists_invariantMeasure_open_bound_of_local_doubling` (`MoranHutchinson`) |
| Section 4, Assumption 4.4 (`\label{ass:additional-f}`, lines 442–447) | `OpenSetCondition`, `IsContractingSimilitudeSystem` (`SimilitudesAndCutSets`) |
| Section 4, Lemma 4.5 (`\label{lem:K-included}`, lines 453–455) | `attractor_subset_closure_openSet`, `attractor_subset_closure_of_similitude` (`SimilitudesAndCutSets`) |
| Section 4, Lemma 4.6 (`\label{lem:ball-surjection}`, lines 477–483) | `semimetricBall_wordMap_eq`, `wordMap_isOpenMap`, `wordMap_homeomorph`, `similitude_isOpenMap`, `similitude_homeomorph` (`SimilitudesAndCutSets`) |
| Section 4, minimal cut-sets & `\label{eq:invariance-min-cutset}`, `\label{eq:def-cutset-1}` (lines 497–520) | `WordsIncomparable`, `IsCutSet`, `IsMinimalCutSet`, `IsMinimalCutSet.finite`, `invariantMeasure_minimalCutSet`, `scaleCutSet`, `isMinimalCutSet_scaleCutSet` (`SimilitudesAndCutSets`) |
| Section 4, Proposition 4.7 (`\label{prop:mass-dist}`, lines 525–531) | `exists_invariantMeasure_open_bound`, `exists_invariantMeasure_open_bound_of_local_doubling` (`MoranHutchinson`) |
| Section 4, Corollary 4.8 (`\label{cor:non-atomic}`, lines 556–558) | `invariantMeasure_singleton_eq_zero`, `nullSingletonClass_invariantMeasure` (`MoranHutchinson`) |
| Section 4, Lemma 4.9 (`\label{lem:large-open}`, lines 576–579) | `exists_open_superset_diam_le` (`MoranHutchinson`) |
| Section 4, Theorem 4.10 (`\label{thm:main}`, lines 596–601) | `existsUnique_similarityDim`, `semimetricUpperMinkowskiDim_attractor_le`, `semimetricHausdorffMeasure_attractor_lt_top`, `semimetricHausdorffMeasure_attractor_pos`, `moran_hutchinson_formula` (`MoranHutchinson`) |
| Section 4, Remark 4.11 (lines 630–635) | `one_le_sum_rpow_of_hausdorffMeasure_pos_lt_top`, `sum_rpow_eq_one_of_hausdorffMeasure_inter_eq_zero` (`MoranHutchinson`) |
| Section 5, Theorem 5.1 (`\label{thm:osc-necessary}`, lines 643–648) | `openSetCondition_of_semimetricHausdorffMeasure_pos`, `openSetCondition_iff_semimetricHausdorffMeasure_pos` (`OpenSetNecessity`) |
| Section 5, open Hausdorff outer measure (lines 657–664) | `Metric.semimetricOpenHausdorffPremeasure`, `Metric.semimetricOpenHausdorffMeasure`, `Metric.semimetricHausdorffMeasure_le_semimetricOpenHausdorffMeasure`, `Metric.borel_le_caratheodory_semimetricOpenHausdorff` (`SemimetricDimension`) |
| Section 5, Lemma 5.2 (`\label{lem:open-Haus-basic}`, lines 668–674) | `semimetricOpenHausdorffMeasure_attractor_eq_premeasure_top`, `semimetricOpenHausdorffMeasure_attractor_lt_top`, `semimetricOpenHausdorffPremeasure_top_eq_of_isCaratheodory`, `semimetricOpenHausdorffPremeasure_top_eq_of_measurableSet`, `semimetricOpenHausdorffMeasure_wordMap_inter_eq_zero` (`OpenHausdorffSeparation`) |
| Section 5, Lemma 5.3 (`\label{lem:sep-dist-Haus}`, lines 732–736) | `exists_pos_hausdorffSemimetric_wordMap_sep` (`OpenHausdorffSeparation`) |
| Section 5, cut-sets $\Pi_b$, $G_\varepsilon$, $\Gamma_\varepsilon(v)$ (`\label{eq:def-cutset-2}`, lines 763–774) | `diamCutSet`, `isMinimalCutSet_diamCutSet`, `diamCutSet_nonempty_iff`, `epsNeighborhood`, `overlapCutSet`, `overlapCutFinset` (`OpenSetNecessity`) |
| Section 5, Lemma 5.4 (`\label{lem:doubling-closure-ball-cpt}`, lines 777–780) | `isCompact_closure_semimetricBall_of_doubling` (`OpenHausdorffSeparation`) |
| Section 5, Lemma 5.5 (`\label{lem:set-of-closed-is-cpt-wrt-Haus-dist}`, lines 796–800) | `NonemptyClosedSubsets`, `hausdorffSemimetricOnClosed`, `isRegularSemimetric_hausdorffSemimetricOnClosed`, `isSemimetricTotallyBounded_hausdorffSemimetricOnClosed`, `nonemptyClosedSubsets_regular_and_totallyBounded` (`OpenHausdorffSeparation`) |
| Section 5, Lemma 5.6 (`\label{lem:inverse-contained}`, lines 819–822) | `exists_ball_contains_preimage_overlapCutSet` (`OpenSetNecessity`) |
| Section 5, Proposition 5.7 (lines 839–841) | `overlapCutFinset_card_bounded`, `bddAbove_range_overlapCutFinset_card` (`OpenSetNecessity`) |
| Section 5, maximizer separation (`\label{eq:separation-set-dist}`, lines 870–902) & Remark 5.8 (lines 936–940) | `exists_maximizer_overlapCutFinset_card`, `overlapCutFinset_append_eq_image_of_max`, `semimetricSetDist`, `semimetricSetDist_wordMap_attractor_ge_of_max` (`OpenHausdorffSeparation`, `OpenSetNecessity`); uniform $\Pi_b$ design realized in `diamCutSet` |
| Section 6, Example 6.1 (power semimetric on $\mathbb{R}$, lines 945–973) | `realPowerSemimetric`, `realPowerSemimetric_triangle`, `semimetricBall_realPowerSemimetric`, `isSemimetricDoubling_realPowerSemimetric`, `semimetricHausdorffMeasure_realPowerSemimetric`, `semimetricHausdorffDim_realPowerSemimetric`, `add_rpow_le_max_mul_rpow_add`, `realPowerSemimetric_quasiMetric`, `realTwoMapIFS`, `realTwoMapIFS_openSetCondition`, `realTwoMapIFS_moran_hutchinson`, `realTwoMapIFS_overlap_failure`, `realTwoMapIFS_nonmetric_witness` (`PowerSemimetrics`, `Examples`) |
| Section 6, Example 6.2 (planar anisotropic semimetric, lines 975–997) | `planarAnisotropicSemimetric`, `semimetricBall_planarAnisotropicSemimetric`, `isSemimetricDoubling_planarAnisotropicSemimetric`, `planarAnisotropicSemimetric_quasiMetric`, `planarFourMapIFS`, `planarFourMapRect`, `planarFourMapIFS_openSetCondition`, `planarFourMapIFS_moran_hutchinson`, `planarFourMapIFS_nonmetric_witness` (`PowerSemimetrics`, `Examples`) |

## Formalization Notes

See `README.md#formalization-notes` (`None.`).
