# GraphBU: MILP Instance Generation with Graph-Native Block Units

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and structural propositions
from **arXiv:2607.06532v1** under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *GraphBU: MILP Instance Generation with Graph-Native Block Units*
- **Author(s)**: Xiaolei Guo, Chenyu Zhou, Jianghao Lin, Dongdong Ge
- **Copyright**: Copyright © 2026 Xiaolei Guo, Chenyu Zhou, Jianghao Lin, Dongdong Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06532 (`arXiv:2607.06532v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formal mathematical definition, construction, and proposition in `arXiv:2607.06532v1` (main
text and appendix) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems:

- **Section 3 (Preliminaries) & Appendix A.1–A.3**:
  Mixed-integer linear programming instances (`MILPInstance`, Eq. (1) `\label{eq:milp}`), linear
  constraint senses $\bowtie_i \in \{\le, =, \ge\}$ (`ConstraintSense`), feasibility and
  $\le$-normal form (`MILPInstance.IsFeasible`, `MILPInstance.IsLeForm`), the weighted
  constraint-variable bipartite graph $G = (C \cup V, E)$ (`MILPInstance.bipartiteGraph`), and
  symmetric constraint-side and variable-side interface coupling scores $(\mathrm{span},
  \mathrm{ent}, \mathrm{deg})$ under node groupings $g_C : C \to \mathcal{R}_C$ and
  $g_V : V \to \mathcal{R}_V$ (Eqs. (4)–(8) and Appendix A.2 Eqs. (21)–(24)).
- **Section 4.2 (Graph-Native Decomposition), Proposition 1, & Appendix B.2**:
  Residual bipartite graphs $G_{\mathrm{res}} = G[(C \setminus M) \cup (V \setminus B)]$
  (`MILPInstance.residualGraph`, `MILPInstance.inducedResidualGraph`, Eq. (2)), block-local master
  and boundary interfaces $M_k, B_k$ (`localMasterInterface`, `localBoundaryInterface`,
  Eqs. (3)–(4)), the three coefficient slices $\mathcal{A}_k = (A_{C_k, V_k}, A_{M_k, V_k},
  A_{C_k, B_k})$ (`localSlice`, `masterSlice`, `boundarySlice`, Eq. (4)), cross-block violated edges
  $E_\times$ (`violatedEdgeSet`, `violatedEdges`, Eq. (9) / Eq. (26)), score-based and general
  promotion trajectories (`promoteStepM`, `promoteStepB`, `promoteIter`,
  `IsValidPromotionTrajectory`), finite-step termination in at most $|C| + |V|$ steps, and
  **Proposition 1 (Interface separation)** (`HasInterfaceSeparation`,
  `interface_separation_iff_violatedEdges_eq_empty`,
  `interface_separation_of_isValidPromotionTrajectory`,
  `exists_hasInterfaceSeparation_promoteIter`).
- **Sections 4.3–4.4 (Graph-Native BU Library & Compatible Generation), Proposition 2, & Appendix A.4, B.3**:
  Block-unit structure $\mathrm{BU}_k = (C_k, V_k, M_k, B_k, \mathcal{A}_k, \theta_k)$
  (`BlockUnit`, `MILPInstance.extractBlockUnit`, Eq. (12)), three-slice shape signature
  $\Phi(\mathrm{BU})$ (`BlockUnit.shapeSignature`, Eq. (13)), compatibility checks and slice
  replacement (`BlockUnit.IsCompatibleWith`, `MILPInstance.replaceBlockSlices`,
  `MILPInstance.replaceBlockUnit`, Table 1 `\label{tab:replacement_policy}`), residual master
  capacity $\rho_{M_k}$ (`residualMasterCapacity`), master slack $s_{M_k}$ (`masterSlack`),
  **Proposition 2 (Feasible replacement under interface slack)** (`\label{prop:feasible_replacement}`,
  `MILPInstance.feasible_replacement_of_interface_slack`), the equivalent Appendix B.3 master-slack
  formulation (`MILPInstance.feasible_replacement_of_master_slack`), and the end-to-end pipeline
  bridge (`MILPInstance.isFeasible_replaceBlockSlices_of_interface_slack`).
- **Section 4.5 (Structural Properties — Proposition 3) & Section 5.1 (Evaluation Metrics)**:
  Row-column permutations (`MILPInstance.reindex`, `MILPInstance.IsPermEquivalent`), induced
  bipartite graph isomorphisms (`MILPInstance.bipartiteGraphIso`), equivariant groupings
  (`IsEquivariantGrouping`, Eq. (20)), **Proposition 3 (Permutation invariance)**
  (`MILPInstance.permutation_invariance`), replacement budget $q = \lfloor \eta |\mathcal{T}| \rfloor$
  (`replacementBudget`), graph-statistical similarity $\mathrm{Similarity} = |\mathcal{Z}|^{-1}
  \sum_{z \in \mathcal{Z}} (1 - d_z)$ (`graphStatSimilarity`, Eq. (20)), and joint non-vacuity
  verification (`joint_graphbu_pipeline_verification`).

Empirical Gurobi solve-time, HDBSCAN clustering, and Predict-and-Search benchmark tables in
Section 5 and Appendix Sections C–E report numerical experiments; their mathematical evaluation
metrics (`replacementBudget` and `graphStatSimilarity`) are formalized in
`Papers/arxiv_2607_06532/Invariance.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3 (`preliminaries.tex`), Section 4.2 ("Interface detection"), Appendix A.1–A.3 | `Papers/arxiv_2607_06532/Preliminaries.lean` | `ConstraintSense`, `MILPInstance`, `MILPInstance.IsFeasible`, `MILPInstance.IsLeForm`, `MILPInstance.bipartiteGraph`, `MILPInstance.constraintNeighborProb`, `MILPInstance.constraintSpan`, `MILPInstance.constraintEnt`, `MILPInstance.constraintDeg`, `MILPInstance.constraintScore`, `MILPInstance.variableNeighborProb`, `MILPInstance.variableSpan`, `MILPInstance.variableEnt`, `MILPInstance.variableDeg`, `MILPInstance.variableScore` |
| Sections 4.2–4.4 (`method.tex`), Propositions 1 & 2, Table 1, Appendix A.4, B.2–B.3 | `Papers/arxiv_2607_06532/Decomposition.lean` | `MILPInstance.residualGraph`, `MILPInstance.inducedResidualGraph`, `MILPInstance.localMasterInterface`, `MILPInstance.localBoundaryInterface`, `MILPInstance.violatedEdges`, `MILPInstance.promoteStepM`, `MILPInstance.promoteStepB`, `MILPInstance.promoteIter`, `MILPInstance.IsValidPromotionTrajectory`, `MILPInstance.HasInterfaceSeparation`, `MILPInstance.interface_separation_of_isValidPromotionTrajectory`, `BlockUnit`, `MILPInstance.extractBlockUnit`, `BlockUnit.shapeSignature`, `BlockUnit.IsCompatibleWith`, `MILPInstance.replaceBlockSlices`, `MILPInstance.residualMasterCapacity`, `MILPInstance.masterSlack`, `MILPInstance.feasible_replacement_of_interface_slack`, `MILPInstance.feasible_replacement_of_master_slack`, `MILPInstance.isFeasible_replaceBlockSlices_of_interface_slack` |
| Section 3.2, Section 4.4 (budget), Section 4.5 (Proposition 3), Section 5.1 (`experiments.tex`) | `Papers/arxiv_2607_06532/Invariance.lean` | `MILPInstance.reindex`, `MILPInstance.IsPermEquivalent`, `MILPInstance.bipartiteGraphIso`, `IsEquivariantGrouping`, `MILPInstance.residualGraphIso`, `MILPInstance.promoteStepM_reindex`, `MILPInstance.promoteStepB_reindex`, `MILPInstance.extractBlockUnit_reindex`, `MILPInstance.permutation_invariance`, `replacementBudget`, `graphStatSimilarity`, `joint_graphbu_pipeline_verification` |
| Top-level umbrella | `Papers/arxiv_2607_06532.lean` | Re-exports `Preliminaries`, `Decomposition`, and `Invariance` |
