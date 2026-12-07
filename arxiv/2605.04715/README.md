# On the Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean and Ultrametric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean
and Ultrametric Spaces* by Michael T. M. Emmerich, Ksenia Pereverdieva, and André Deutz
(`arXiv:2605.04715`). Every theorem, proposition, lemma, corollary, and dynamic-programming
algorithm in the paper is formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including the constant-factor clarification for Appendix B's
annular packing estimate (Lemma 5 and Remark 10) noted under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *On the Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean and Ultrametric Spaces*
- **Author(s)**: Michael T. M. Emmerich, Ksenia Pereverdieva, André Deutz
- **Copyright**: Copyright © 2026 Michael T. M. Emmerich, Ksenia Pereverdieva, André Deutz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04715 (`arXiv:2605.04715v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure and Source Correspondence

All paper declarations live inside `namespace Papers.arxiv_2605_04715` and are exported via
`Papers/arxiv_2605_04715.lean`, building on general discrete Riesz-energy and Euclidean
far-field packing results in `PaperLib.Geometry.Metric.DiscreteRieszEnergy` and
`PaperLib.Geometry.Euclidean.SeparatedRieszSum` and the multi-tape Turing-machine complexity
framework of `CslibFrontier`.

| Module | Source items (`Emmerich2026RieszEuclideanAndUltrametric.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2 Definitions 1–2, `RSSP-Decision`, `MPD`; §6 Proposition 1; §7 1D MPD recurrence & greedy scan | `rieszEnergy`, `IsMinRieszEnergySubset`, `RSSPDecision`, `minPairwiseDist`, `IsUltrametric`, `isUltrametric_iff_two_largest_eq`, `eventual_mpd_equivalence`, `lineMPDEndingAt_recurrence`, `exists_line_subset_mpd_ge_iff_greedy` |
| `MetricHardness.lean` | §3 Definition 3 (`k`-Clique), Lemma 1, Theorem 1 | `HasKClique`, `graphMetricSpace`, `graphMetric_rieszEnergy_bounds`, `hasKClique_iff_rsspDecision`, `finiteMetricRSSPDecision_npHard`, `finiteMetricRSSPRatDecision_npHard` |
| `GeometricIndependentSet.lean` (+ `GeometricIndependentSet/{Gadgets,WireChain,GadgetSeparation}.lean`) | §4 NP-completeness of planar Geometric Independent Set (Clark–Colbourn–Johnson 1990; Fowler–Paterson–Tanimoto 1981) | `GeometricIndependentSetInstance`, `GeometricIndependentSet`, `threeSATToGeometricIndependentSet`, `computableInPolyTime_threeSATToGIS`, `geometricIndependentSet_mem_NP`, `geometricIndependentSet_npHard`, `geometricIndependentSet_npComplete` |
| `EuclideanHardness.lean` | §4 Definition 4, Lemma 2, Lemma 3, Remark 2, Theorem 2, Remarks 4–7 | `IsDeltaIndependent`, `HasGeometricIndependentSet`, `dmin_dmax_monotone`, `aux_exponent_choice`, `gis_to_planar_rssp_exact`, `planarRSSPDecision_npHard`, `euclideanRSSPDecision_npHard`, `scaling_homogeneity_and_obstruction`, `broadcast_amplification_factorization` |
| `UltrametricDP.lean` | §5 & Appendix A Theorem 3, Corollary 1, Algorithm 1, worked 6-taxon example | `BinaryUltrametricTree`, `ultrametric_cross_subtree_rieszEnergy`, `ultrametric_recurrence_leaf`, `ultrametric_recurrence_node`, `ultrametricDP`, `ultrametricDP_eq_subtreeMinEnergy`, `ultrametric_dp_exact_and_complexity`, `sixTaxon_worked_example` |
| `FowlerAppendix.lean` | Appendix B Lemma 4, Lemma 5, Remark 10, Corollary 2, Proposition 2 | `local_overlap_gap`, `not_annulus_card_le_six_mul`, `not_pointwise_far_field_budget_six`, `pointwise_far_field_budget`, `basel_pointwise_budget`, `linear_admissible_energy_budget`, `fowler_fixed_s_obstruction` |

The prose-only computational validation remark in Appendix A.4 (`L867–870`, referencing an
external Python script) makes no additional mathematical theorem claim beyond the proved
exactness of Algorithm 1 (`ultrametricDP_eq_subtreeMinEnergy`).

## Formalization Notes

- **Pointwise far-field packing constant in Appendix B (Lemma 5, `Emmerich2026RieszEuclideanAndUltrametric.tex:965-996`, and Remark 10, `Emmerich2026RieszEuclideanAndUltrametric.tex:998-1011`, `arXiv:2605.04715`)**:
  In Lemma 5, the concentric annuli are defined by
  $A_i(p) = \{x \in \mathbb{R}^2 : 2 i r \le \lVert x - p \rVert < 2 (i + 1) r\}$ for $i \ge 1$,
  with radial width $2 r$. While the $i$-th combinatorial shell of the planar hexagonal disc
  packing contains $6 i$ discs, successive hexagonal shells have radial spacing $\sqrt{3}\,r < 2 r$,
  so a single Euclidean annulus $A_i(p)$ accommodates strictly more than $6 i$ non-overlapping
  equal-radius discs (asymptotically $\frac{4 \pi}{\sqrt{3}}\,i \approx 7.255\,i$). For every
  disc radius $r > 0$, slightly dilating a finite patch of the hexagonal lattice by a factor of
  $1001 / 1000$ produces a finite configuration $S \subset \mathbb{R}^2$ whose closed radius-$r$
  discs are pairwise disjoint, for which $A_1(p)$ contains $12 > 6$ centres of $S \setminus \{p\}$
  (`Papers.arxiv_2605_04715.not_annulus_card_le_six_mul`) and at $s = 3$
  \[
    \sum_{q \in S \setminus \{p\}} \lVert p - q \rVert^{-3}
    > 6 (2 r)^{-3} \sum_{i \ge 1} i^{-2}
    = 6 (2 r)^{-3} \zeta(2)
    = 6 (2 r)^{-3} \frac{\pi^2}{6}
  \]
  (`Papers.arxiv_2605_04715.not_pointwise_far_field_budget_six`). Comparing Lebesgue area in the
  thickened annulus $\{x \in \mathbb{R}^2 : (2 i - 1) r < \lVert x - p \rVert < (2 i + 3) r\}$
  yields the universal upper bound $\lvert (S \setminus \{p\}) \cap A_i(p) \rvert \le 16 i + 8 \le 24 i$
  (`PaperLib.EuclideanGeometry.card_filter_mem_separatedAnnulus_le`), restoring Lemma 5 and
  Remark 10 in full generality with prefactor $24$ in place of $6$
  (`Papers.arxiv_2605_04715.pointwise_far_field_budget`,
  `Papers.arxiv_2605_04715.basel_pointwise_budget`), as well as the sharper bound
  $(2 r)^{-s}\bigl(16 \zeta(s - 1) + 8 \zeta(s)\bigr)$
  (`PaperLib.EuclideanGeometry.sum_dist_rpow_neg_le_sixteen_zeta_add_eight_zeta`). Consequently,
  both downstream statements — Corollary 2
  (`Papers.arxiv_2605_04715.linear_admissible_energy_budget`, with explicit constant
  $C_s = 12 (2 r)^{-s} \zeta(s - 1) > 0$) and Proposition 2
  (`Papers.arxiv_2605_04715.fowler_fixed_s_obstruction`) —
  hold verbatim without change.
