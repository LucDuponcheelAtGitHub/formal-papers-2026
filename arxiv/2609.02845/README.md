# Degeneracy Bounds, Stability, and a Sharp Gap for $B$-Colorings (`arXiv:2609.02845`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for $B$-colorings* (`arXiv:2609.02845v1`, `arXiv:2609.02845`).

## Formalization Notes

**Paper**: Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for $B$-colorings*, `arXiv:2609.02845v1` (`arXiv:2609.02845`).

None.

## Source & Attribution

- **Title**: *Degeneracy bounds, stability, and a sharp gap for $B$-colorings*
- **Author(s)**: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang
- **Copyright**: Copyright © 2026 Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02845 (`arXiv:2609.02845v1`, `arXiv:2609.02845`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems, propositions, lemmas, claims, and corollaries are proved inside `namespace Papers.arxiv_2609_02845` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses:

- **Degeneracy–codegree bounds & stability (Section 1 & Section 2)**:
  - Later-$B$-conflict estimate along a degeneracy edge ordering (`lem_later_conflict`), the general degeneracy–codegree bound $q_B(G) \le \Delta + (d - 1)\Delta_2(G) \le d\Delta$ (`thm_deg_codeg`), near-core stability (`thm_near_core`, `cor_false_twin_stability`, `thm_near_core_intro`), the three-way equality characterization at $d\Delta$ (`cor_deg_equality`, `cor_deg_equality_attainment`), the one-defect structure at $d\Delta - 1$ (`cor_one_defect`), the $K_{d,t}$-free bound (`cor_Kdt_free`), the sharp $K_{2,\Delta}$-free $2$-degenerate bound $2\Delta - 1$ (`cor_two_degenerate_second`, `twoDegSharpGraph_spec`), the improved $K_{3,\Delta}$-free $3$-degenerate bound $3\Delta - 2$ (`thm_three_degenerate_second`, `three_degenerate_tightness_completeBipartite`), and the dense-endpoint $d = \Delta$ characterization (`rem_dense_endpoint`, `rem_dense_endpoint_no_component`).
- **Sharp gap theorem for finite loopless multigraphs (Section 1 & Section 3)**:
  - Parallel-edge reduction (`lem_parallel_edge`), Hall-list star extensions (`lem_star_recoloring`, `lem_low_degree_star`, `lem_clean_extension`), the bipartite bound via Kőnig matchings and Brooks' theorem for $\Delta \ge 4$ (`thm_bipartite`) together with sharpness at $K_{\Delta,\Delta-1}$ and $K_{\Delta,\Delta} - e$ (`rem_bipartite_sharp_completeBipartite`, `rem_bipartite_sharp_deleteEdge`), the local deficit identity and weighted false-twin quotient $(Q, w)$ (`lem_local_identity`, `lem_quotient_properties`, `lem_quotient_formula`, `R_formula`), tight singleton propagation and the nonbipartite $\Delta$-regular clean-endpoint theorem (`cl_propagation`, `thm_clean_endpoint`), a direct self-contained proof of the $\Delta = 3$ simple bipartite case (`thm_bipartite_three`, bypassing the external subcubic preprint cited in the manuscript for $\Delta = 3$), and the full loopless-multigraph Sharp Gap Theorem $q_B(G) \le \Delta(\Delta - 1)$ (`thm_main`, `thm_sharp_gap_dichotomy`, `no_bChromaticNumber_in_gap`).
- **Second-level extremal function $M_d(\Delta)$ (Section 4)**:
  - Definition and attainment of $M_d(\Delta)$ (`secondMaxBChromatic`, `secondMaxBChromatic_mem`), general bounds $d(\Delta - 1) \le M_d(\Delta) \le d\Delta - 1$ (`secondMaxBChromatic_bounds`), exact values $M_1(\Delta) = \Delta - 1$, $M_2(\Delta) = 2\Delta - 1$, and $M_\Delta(\Delta) = \Delta(\Delta - 1)$ including $M_3(3) = 6$ (`secondMaxBChromatic_one`, `secondMaxBChromatic_two`, `secondMaxBChromatic_self`, `secondMaxBChromatic_three_three`), the two-value interval $3\Delta - 3 \le M_3(\Delta) \le 3\Delta - 2$ (`secondMaxBChromatic_three_bounds`), and dual core containment for graphs attaining $d\Delta - 1$ when $4 \le d < \Delta$ (`secondMaxBChromatic_attaining_cores`). Problems 4.1 and 4.2 in Section 4 are open extremal/characterization questions posed for future work rather than theorems proved in the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2609.02845/Defs.lean` | Simple-graph $B$-colorings, $\Gamma_B(G)$, $q_B(G)$, $\Delta_2(G)$, $\gamma_G(uv)$, $\kappa_G(uv)$, $D(uv)$, false twins, and $K_{d,t}$ invariants |
| `Papers/arxiv-2609.02845/Multigraph.lean` | Multigraph $B$-colorings on `Graph α β`, `Graph.ofSimpleGraph` bridge, component decomposition, and `HasNoKDeltaDeltaComponent` |
| `Papers/arxiv-2609.02845/Degeneracy.lean` | Section 2 degeneracy-codegree bounds, near-equality stability, one-defect structure, $K_{d,t}$-free and sharp $2$-degenerate bounds |
| `Papers/arxiv-2609.02845/ThreeDegenerate.lean` | Theorem 2.8 ($K_{3,\Delta}$-free $3$-degenerate bound $3\Delta - 2$), $K_{3,\Delta-1}$ tightness, and Remark 2.9 ($d = \Delta$ endpoint) |
| `Papers/arxiv-2609.02845/StarAndBipartite.lean` | Section 3.1 parallel-edge and star-extension lemmas; Section 3.2 bipartite bound ($\Delta \ge 4$) and sharpness witnesses |
| `Papers/arxiv-2609.02845/QuotientDeficit.lean` | Section 3.3 local deficit identity, weighted false-twin quotient $(Q, w)$, quotient deficit formula, and remainder identity |
| `Papers/arxiv-2609.02845/CleanEndpoint.lean` | Section 3.3 tight singleton propagation claim and clean-endpoint theorem for connected nonbipartite $\Delta$-regular simple graphs |
| `Papers/arxiv-2609.02845/SubcubicBipartite.lean` | Self-contained $\Delta = 3$ simple bipartite $B$-coloring bound and unified $\Delta \ge 3$ bipartite theorem |
| `Papers/arxiv-2609.02845/SharpGap.lean` | Section 3.4 Sharp Gap Theorem (`thm_main`), dichotomy between $\Delta(\Delta - 1)$ and $\Delta^2$, and forbidden open interval |
| `Papers/arxiv-2609.02845/SecondExtremal.lean` | Section 4 second-level extremal parameter $M_d(\Delta)$ bounds/values and intended-domain non-vacuity checks |
| `Papers/arxiv-2609.02845.lean` | Top-level umbrella module re-exporting all submodules |
