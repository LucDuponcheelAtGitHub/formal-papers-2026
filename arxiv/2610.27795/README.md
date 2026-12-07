# Metrization of the Fell Topology and the Wijsman Topology for the Box Metric on Closed Downward Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shigeaki Yokota, *"Metrization of the Fell Topology and the Wijsman Topology for the Box Metric on Closed Downward Families"* (`arXiv:2610.27795v1`). Every compiled definition, construction, proposition, theorem, corollary, and remark in `pyramid-hyperspace-topology_en.tex` is formalized in `namespace Papers.arxiv_2610_27795` (exported from root module `Papers.arxiv_2610_27795`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric on Closed Downward Families*
- **Author(s)**: Shigeaki Yokota
- **Copyright**: Copyright © 2026 Shigeaki Yokota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27795 (`arXiv:2610.27795v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2610_27795.lean` | Root export importing all four modules of the formalization. |
| [Defs.lean](Papers/arxiv_2610_27795/Defs.lean) | Compact cube classes `cubeClassOf`, weight `#T + diam T`, metric `dFin`, initial/relative Fell/restricted Wijsman topologies, and pullback carriers `PullbackMMClass` and `PyramidDFin`. |
| [FiniteMetric.lean](Papers/arxiv_2610_27795/FiniteMetric.lean) | Finite realization (`exists_finite_realization_maps`, `thm_finite_realization`), coordinate formula (`prop_finite_coordinate`), compact attainment (`thm_compact_attainment`), weak convergence by finite coordinates (`thm_coordinates_weak`), tail estimate (`metric_tail`), and metrization (`prop_metric_topology`, `thm_intro_metric`). |
| [Hyperspace.lean](Papers/arxiv_2610_27795/Hyperspace.lean) | Coincidence of relative Fell, restricted Wijsman, and `dFin` topologies (`thm_hyperspace_topologies`), embeddings of pyramids (`cor_hyperspace_embedding`), closedness in ambient hyperspaces (`thm_downward_fell_closed`), Painlevé–Kuratowski net convergence (`cor_downward_kp`), $\tau_K$ closedness and subspace coincidence (`isClosed_range_toCloseds_tauK`, `tauK_induced_eq_relFellTop`), and metric completion (`prop_associated_completion`). |
| [Concentration.lean](Papers/arxiv_2610_27795/Concentration.lean) | Concentration equivalence (`cor_associated_concentration`), quantitative gluing bound with observable distance (`prop_forward_finite`), and refutation of a uniform converse modulus via high-dimensional spheres (`rem_no_uniform_converse`). |

Shared metric measure spaces, Box distance, Lipschitz order, compactness of bounded finite classes, coupling representation of observable distance, Fell/Wijsman/$\tau_K$ hypertopologies, compact metrizable pyramids, and Shioya's concentration and sphere convergence theorems are formalized in reusable `PaperLib` modules imported (directly or transitively) by this paper under standard Lean axioms:
- `PaperLib.Topology.Hyperspace.Wijsman`
- `PaperLib.MeasureTheory.OptimalTransport.BoxDistance`
- `PaperLib.MeasureTheory.OptimalTransport.BoxOrder`
- `PaperLib.MeasureTheory.OptimalTransport.BoxCompactness`
- `PaperLib.MeasureTheory.OptimalTransport.Concentration.CouplingDistance`
- `PaperLib.MeasureTheory.OptimalTransport.Concentration.SphereConcentration`
- `PaperLib.MeasureTheory.OptimalTransport.Concentration.PyramidSpace`
- `PaperLib.MeasureTheory.OptimalTransport.Concentration.PyramidConcentration`

## Source-to-Lean Correspondence

| Compiled Source Statement / Equation | Lean Declaration(s) in `Papers.arxiv_2610_27795` |
| :--- | :--- |
| Equation (1.1), Definition 3.5 | `dFin`, `dFinMetricSpace`, `dFinTop` |
| Theorem 1.1, Proposition 3.6 | `dFinTop_eq_finiteCoordTop`, `pyramidDFinMetricSpace_top_eq_weakTop`, `prop_metric_topology`, `thm_intro_metric` |
| Theorem 1.2, Theorem 4.4 | `relFellTop_eq_restrWijsmanTop`, `restrWijsmanTop_eq_finiteCoordTop`, `relFellTop_eq_dFinTop`, `restrWijsmanTop_eq_dFinTop`, `thm_hyperspace_topologies`, `thm_intro_hyperspace` |
| Corollary 1.3, Corollary 4.5 | `isEmbedding_toCloseds_fell`, `isEmbedding_toCloseds_wijsman`, `cor_hyperspace_embedding`, `cor_intro_hyperspace_embedding` |
| Equation (4.2), Proposition 1.4, Proposition 4.11 | `mmDFin`, `PullbackMMClass`, `PyramidDFin`, `associatedEmbedding`, `isometry_associatedEmbedding`, `denseRange_associatedEmbedding`, `completeSpace_pyramidDFin`, `prop_associated_completion`, `prop_intro_associated_completion` |
| Theorem 3.1 | `exists_finite_realization_maps`, `thm_finite_realization` |
| Proposition 3.2, Equation (3.5) | `prop_finite_coordinate` |
| Theorem 3.3, Equation (3.6) | `thm_compact_attainment`, `isLeast_cubeClassOf_boxInfDist` |
| Theorem 3.4 | `thm_coordinates_weak`, `isWeakLimit_iff_tendsto_finite_coords`, `tendsto_weakTop_iff_tendsto_finite_coords` |
| Equation (3.8) | `metric_tail`, `sSup_metric_tail_le` |
| Theorem 4.6 | `isClosed_range_toCloseds_fell`, `isClosed_range_toCloseds_wijsman`, `thm_downward_fell_closed` |
| Definition 4.7, Corollary 4.8 | `liNet`, `lsNet`, `IsPKNetLimit`, `isPKNetLimit_iff_isPainleveKuratowskiLimit`, `cor_downward_kp` |
| Corollary 4.9 | `isClosed_range_toCloseds_tauK` |
| Corollary 4.10 | `tauK_induced_eq_relFellTop` |
| Corollary 4.12 | `cor_associated_concentration` |
| Proposition 5.1, Equation (5.1) | `prop_forward_finite_oriented`, `mmDFin_le_obsDist`, `prop_forward_finite` |
| Remark 5.2 | `rem_no_uniform_converse`, `rem_no_uniform_converse_Icc` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2610_27795`
- `lake exe axioms --module Papers.arxiv_2610_27795`

## Formalization Notes

All compiled definitions, theorems, propositions, corollaries, and remarks in `pyramid-hyperspace-topology_en.tex` (`arXiv:2610.27795v1`) were formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no statement discrepancies required.
