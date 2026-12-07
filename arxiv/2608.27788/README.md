# Default-Distance Entropy and Metric Dimension in Finite Geometries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries* (`arXiv:2608.27788`).

## Formalization Notes

See `## Formalization Notes`. No discrepancies between the compiled source preprint and the formalization were identified.

## Source & Attribution

- **Title**: *Default-Distance Entropy and Metric Dimension in Finite Geometries*
- **Author(s)**: Maximiliano Vazquez
- **Copyright**: Copyright © 2026 Maximiliano Vazquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27788 (`arXiv:2608.27788v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `default_distance.tex` (`arXiv:2608.27788`, compiled lines 1–1824) are formalized `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero open-conjecture hypotheses.

In particular, the cited incidence upper bounds used for comparison—Bailey–Meagher Theorem 5 (`metricDim_grassmannGraph_le_qBinom_one`), Feng–Wang and Guo–Li–Wang for bilinear forms graphs (`SimpleGraph.metricDim_bilinearFormsGraph_le`), Guo–Li–Wang for attenuated-space schemes (`AssociationScheme.classDim_attenuatedSchemeRel_le`), and Witt transitivity, distance-regularity, and residue enumerations for all six classical polar families across all characteristics (`PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace` and `PaperLib.Combinatorics.SimpleGraph.DualPolarGraph`)—are all proved unconditionally under standard Lean axioms.

## Module Structure & Source Correspondence

| Source Section / Label | Module | Key Lean Declarations (`Papers.arxiv_2608_27788.*`) |
|:--- |:--- |:--- |
| §2  | `EntropyCodes.lean` | `vt_entropy_metricDim_ge_of_law`, `vt_entropy_metricDim_ge`, `shannonEntropyBaseTwo_le_sum_of_injective_code` |
| §2  | `EntropyCodes.lean` (+ `ClassDimension`) | `AssociationScheme.IsClassResolving`, `AssociationScheme.classDim`, `isClassResolving_iff_injective_relIndex`, `classDim_distanceScheme_eq_metricDim` |
| §2  | `EntropyCodes.lean` | `default_value_entropy_le`, `default_value_entropy_le_explicit`, `default_value_entropy_le_bigO`, `default_value_entropy_le_nat_le` |
| §3  | `GrassmannMetricDim.lean` | `grassmannGraphFin`, `isVertexTransitive_grassmannGraph`, `metricDim_grassmannGraph_le_qBinom_one`, `grassmann_metricDim_lower_asymptotic`, `grassmann_metricDim_isTheta`, `thm_grassmann` |
| §4  | `BilinearMetricDim.lean` | `bilinearFormsGraphFin`, `uniformMatrixRankEntropy`, `prob_rank_eq_full`, `prob_rank_lt_full`, `bilinear_metricDim_lower_asymptotic`, `bilinear_metricDim_le_of_le`, `thm_bilinear` |
| §5  | `AttenuatedClassDim.lean` | `attenuatedSubspaceFin`, `attenuatedSchemeFin`, `grassmannInterProb`, `attenuatedFiberDenom`, `thm_attenuated_fiber`, `thm_attenuated_fiber_fin` |
| §5  | `AttenuatedClassDim.lean` | `attenuated_classDim_lower_asymptotic`, `attenuated_classDim_le`, `attenuated_classDim_isTheta`, `cor_attenuated_fixedrank` |
| §5  | `AttenuatedClassDim.lean` | `obs_rank_one_subspace`, `obs_rank_one`, `obs_rank_one_real`, `tendsto_classDim_attenuatedSchemeFin_one_div_pow` |
| §6.1–6.2  | `DualPolarLower.lean` | `dualPolarExpA`, `dualPolarAlpha`, `dualPolarPencilCount`, `AdmissiblePolarOrder`, `dualPolarMetricDim`, `dualPolarOppProb`, `dualPolarNonOppProb`, `prob_opp_dualPolarGraph`, `abs_dualPolarNonOppProb_sub_rpow_le`, `thm_dual_lower_uniform`, `thm_dual_lower` |
| §6.3  | `DualPolarUpper.lean` | `both_nonOpp_card_le`, `lem_dual_both_uniform`, `lem_dual_both` |
| §6.4 ,  | `DualPolarUpper.lean` | `lem_dual_pencil_meets`, `IsBadPanel`, `dualPolarGate`, `dist_ne_dualPolarGate`, `isBadPanel_iff_gate`, `rem_dual_gates` |
| §6.4  | `DualPolarUpper.lean` | `bad_panel_card_div_le`, `lem_dual_bad_panel_uniform`, `lem_dual_bad_panel`, `lem_dual_bad_panel_isBigO` |
| §6.4  | `DualPolarUpper.lean` | `thm_dual_upper_prob_le`, `thm_dual_upper_prob_lt_one`, `thm_dual_upper_uniform`, `thm_dual_upper` |
| §6  | `DualPolarUpper.lean` | `thm_dual_main_uniform`, `thm_dual_main_of_family`, `thm_dual_main`, `thm_dual_main_symplectic_parabolic` |

### Reusable Upstream Modules Added in `PaperLib`

- `PaperLib.Combinatorics.AssociationScheme.ClassDimension` — class dimension `classDim` of relation families/association schemes, complete multipartite metric dimension formula, fiber-partition class dimension, and equivalence with distance-scheme metric dimension.
- `PaperLib.Combinatorics.SimpleGraph.BilinearFormsGraph` — rank-metric graph `bilinearFormsGraph`, geodesic distance formula, connectedness, vertex transitivity, and the L-shaped resolving set upper bound `metricDim_bilinearFormsGraph_le`.
- `PaperLib.Combinatorics.AssociationScheme.AttenuatedSpace` — attenuated subspaces `AttenuatedSubspace`, graph-of-a-map equivalence, symmetric association scheme structure, and Guo–Li–Wang incidence upper bound `classDim_attenuatedSchemeRel_le`.
- `PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace` — unified, characteristic-free ambient model across all six finite classical polar families, polarity rank-nullity, and Witt transitivity.
- `PaperLib.Combinatorics.SimpleGraph.DualPolarGraph` — dual polar graphs `dualPolarGraph`, panel pencils, connectedness and distance formula, distance-regularity, and residue generator counts.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_27788'
lake exe axioms --module 'Papers.arxiv_2608_27788'
```
