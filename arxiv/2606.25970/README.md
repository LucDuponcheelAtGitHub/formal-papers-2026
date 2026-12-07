# Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems (`arXiv:2606.25970`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siqiao Li, Mahnam Saeednia, and Patrick Stokkink, *Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems*.

## Source & Attribution

- **Title**: Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems
- **Authors**: Siqiao Li, Mahnam Saeednia, Patrick Stokkink
- **Source**: [arXiv:2606.25970v1](https://arxiv.org/abs/2606.25970) (math.OC, dated 2026-06-24; no separate version suffix is recorded in the staged license metadata)
- **Copyright**: Copyright © 2026 Siqiao Li, Mahnam Saeednia, Patrick Stokkink (retained under the license)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (Section 5 of CC BY 4.0)
- **Adaptation notice**: The Lean 4 modules under `Papers/arxiv_2606_25970/` (and `Papers/arxiv_2606_25970.lean`, `README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-endorsement**: No endorsement by the original authors or licensors is implied.

## Scope

All formalized theorems compile cleanly in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Formalized**: Complete mathematical definitions, characterizations, invariants, pruning rules, and analytic formulas in Sections 3–5, Sections 6.1.1–6.1.3, Appendices A–B, and Electronic Companion EC.1, together with non-vacuity and separation witnesses instantiating every core structure on concrete 2P-PDP routes and 2D packing plans.
- **Outside formal scope**: Empirical computational experiments, heuristic LNS+SA destroy/repair parameter tuning (Appendix C), and CP-SAT benchmark runtime plots/tables reported in Section 6.

## Module Map

| Module | Summary | Source Sections |
|:--- |:--- |:--- |
| `PaperLib.Order.Monotone.OrderPreservingCount` | General OPM adjacent characterization, stars-and-bars cardinality `C(n + m - 1, m)`, prefix extensions, closed-target invariance, and fiber obstructions | Preliminaries for §4.2.1–4.2.3 |
| `Papers.arxiv_2606_25970.Defs` | `RectItem`, `RectBin`, `Placement`, CP feasibility (P1)–(P3), `PDPInstance`, routing (R1)–(R3), SOPPs, NDPAs, and concrete 3-request route witness | §3, §4.1.1, Appendix A |
| `Papers.arxiv_2606_25970.Acceleration` | Descriptor bucketing (`A`, `S`, `M`), retrieval filtering, `μ^candi` / `μ^entry` thresholds, hot-store distribution and recency bias, scaling/regularization/burden formulas | §5.1–5.3, §6.1.1–6.1.3, EC.1 |
| `Papers.arxiv_2606_25970.RouteFeasibility` | NDPA coverage lemmas, `route_packing_feasible_iff_sopp`, fleet feasibility and total cost, conservative MOS heuristic free-space carving and soundness | §3, §4.1.1 (`prop:route_feasibility`, Remark 1), Appendix B (`alg:mos_heuristic`) |
| `Papers.arxiv_2606_25970.Dominance` | Order-preserving mappings, within-bin packing, partial & full sequence-aware dominance, descriptor necessary conditions, and partial-vs-full separation witnesses | §4.2.1 (`def:opm`, `lemma:dom_d`, `prop:domi`, `fig:dom_pd`), §5.1, EC.1 |
| `Papers.arxiv_2606_25970.SearchTree` | `OPMTree` depth/leaf cardinality, open & closed bins, closed-bin infeasibility pruning, monotonicity pruning, consistency pruning, sibling-node dominance, admissible bin precomputation | §4.2.2–4.2.3 (`def:partial_opm`–`prop:sibling`, `remark:sibling`) |
| `Papers.arxiv_2606_25970.Hierarchical` | Verified SOPP repository & `admittedToRepo` gating, search-tree-to-dominance bridge, single-SOPP soundness/exactness, dynamic Algorithm 1 trace soundness, end-to-end Stage 2 witnesses | §4.1.2 (`alg:feasibility_check`), §5.2 |
| `Papers.arxiv_2606_25970` | Umbrella module re-exporting all six paper modules | All |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_25970'
```
