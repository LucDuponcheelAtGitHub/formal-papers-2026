# A $2/3$ Bound for Vizing's Conjecture (`arXiv:2607.01109`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohsen Aliabadi and Elliot Krop, *A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`).

## Formalization Notes

Source: Mohsen Aliabadi and Elliot Krop, *A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`, `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex`).

None.

## Source & Attribution

- **Title**: *A $2/3$ Bound for Vizing's Conjecture*
- **Author(s)**: Mohsen Aliabadi, Elliot Krop
- **Copyright**: Copyright © 2026 Mohsen Aliabadi, Elliot Krop (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01109 (`arXiv:2607.01109v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, aggregate linear-program characterization, and counterexample in `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex` (`arXiv:2607.01109`) is formalized in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, Lemma 2.3 (Steiner's `2`-packing function subset domination bound $3\gamma_G(S) \le |S| + \rho^{\{2\}}(G)$) is proved unconditionally via the Gallai–Edmonds structure theorem.

All results are stated on canonical shared graph carriers: `SimpleGraph`, `SimpleGraph.boxProd` ($G \mathbin{\square} H$), `SimpleGraph.dominationNumber`, `SimpleGraph.subsetDominationNumber`, `SimpleGraph.packingNumber`, `SimpleGraph.subsetPackingNumber`, and `SimpleGraph.kPackingNumber`.

## Module Map

- `PaperLib.Combinatorics.SimpleGraph.PackingFunction`: reusable graph theory for closed-neighborhood `k`-packing functions (`SimpleGraph.IsKPackingFunction`), the `k`-packing function number (`SimpleGraph.kPackingNumber`), subadditivity of subset domination, the Brešar–Steiner subset bound, and Steiner's `2`-packing function subset bound.
- `Papers.arxiv_2607_01109.Prelims`: Section 2 preliminaries (`packing_upper_bound`, `subset_domination_bresar_steiner`, `subset_domination_steiner`, `closedNeighborSet_boxProd`, `dominationNumber_boxProd_comm`, `layer_projection_isDominatingSet`, `card_layer_ge_dominationNumber`).
- `Papers.arxiv_2607_01109.Partition`: Section 3 partition framework (`leftoverRegion`, `IsLeftoverPartition`, `exists_isLeftoverPartition`, `partDomSet`, `IsVerticallyDominated`, `verticallyDominatedSet`, `packingLayerCard`, `packingNeighborLayerCard`, `leftoverLayerCard`, `horizontal_domination`, `verticallyDominatedSet_closedNeighbor_eq_empty`, `sum_card_verticallyDominatedSet_le`, `packing_blocks_bound`, `second_count_packing`, `second_count_packing_function`, `leftover_parts_packing`, `leftover_parts_packing_function`).
- `Papers.arxiv_2607_01109.MainTheorems`: Sections 1, 4, and 5 (`main_packing_bound`, `asymmetric_bound`, `symmetric_bound`, `two_thirds_vizing_bound`, `packing_function_bound`, `packing_function_global_bound`, `bresar_bound`, `steiner_packing_bound`, `classical_packing_bound`, `nonvacuity_witness_cycleGraph_four`).
- `Papers.arxiv_2607_01109.Limits`: Section 6 and Concluding Remarks (`ParameterBox`, `normalized_params_mem_parameterBox`, `boundEnvelope`, `limits_envelope_min`, `IsFullLPFeasible`, `limits_lp_optimal_value`, `IsAggregateLPFeasible`, `aggregate_lp_exact_value`, `natural_strengthening_counterexample`).
- `Papers.arxiv_2607_01109`: top-level umbrella importing all four paper modules.
