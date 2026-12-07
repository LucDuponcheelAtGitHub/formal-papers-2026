# Excluding paths and bicliques (`arXiv:2607.13995`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Excluding paths and bicliques* by Maria Chudnovsky, Julien Codsi, Matjaž Krnc, and Martin Milanič (`arXiv:2607.13995`).

## Formalization Notes

* **Index shift in the binary-tree tightness observations (`main.tex`, Section 4, lines 460–462; Section 5, line 496)**:
  Under `main.tex` line 237 and Proposition 8 (`\label{prop:dense-trees}`, lines 298–300), for every positive integer $k \ge 1$, the transitive closure $T^+_k$ of the complete binary tree of depth $k$ has order $|V(T^+_k)| = 2^k - 1$, path number $\mathrm{pn}(T^+_k) = 2^k - 1$, clique number $\omega(T^+_k) = k$, and pathwidth $\mathrm{pw}(T^+_k) = k - 1$ (e.g., at $k = 1$, $\mathrm{pw}(T^+_1) = 0$ and $\mathrm{pn}(T^+_1) = 1$; at $k = 4$, as shown in Figure 1, $\mathrm{pw}(T^+_4) = 3$ and $\mathrm{pn}(T^+_4) = 15$).
  - In Section 4 (`main.tex` lines 461–462), the tightness observation writes $\mathrm{pw}(T^+_k) = k$ and $\mathrm{pn}(T^+_k) = 2^{k+1} - 1$ for every positive integer $k$ while citing Proposition 8.
  - In Section 5 (`main.tex` line 496), the tightness observation writes $\omega(T^+_k) = k$ while $\mathrm{pn}(T^+_k) = 2^{k+1} - 1$ for $\{T^+_k\}_{k>0}$ while citing Proposition 8.

  Both sentences reflect a one-step indexing offset between $T^+_k$ and $T^+_{k+1}$: shifting to $T^+_{k+1}$ gives $\mathrm{pw}(T^+_{k+1}) = k$ and $\mathrm{pn}(T^+_{k+1}) = 2^{k+1} - 1$ (with $\omega(T^+_{k+1}) = k + 1$). In the Lean 4 formalization:
  - `pwtopn_tight_binary_trees_counterexample` (`Papers/arxiv_2607_13995/PathDecompositions.lean`) disproves the unshifted assertion $\mathrm{pw}(T^+_k) = k \land \mathrm{pn}(T^+_k) = 2^{k+1} - 1$ at $k = 1$, `pwtopn_tight_binary_trees` records the exact parameters `pathwidth = k - 1` and `pathNumber = 2 ^ k - 1` for `denseBinaryTree k hk`, and `pwtopn_tight_binary_trees_shifted` gives the $T^+_{k+1}$ version (`pathwidth = k`, `pathNumber = 2 ^ (k + 1) - 1`).
  - `thm_single_exp_tight_binary_trees_counterexample` (`Papers/arxiv_2607_13995/CliqueBounds.lean`) disproves the unshifted pair $\omega(T^+_k) = k \land \mathrm{pn}(T^+_k) = 2^{k+1} - 1$ at $k = 1$, `thm_single_exp_tight_binary_trees` records `cliqueNum = k` and `pathNumber = 2 ^ k - 1` for `denseBinaryTree k hk`, and `thm_single_exp_tight_binary_trees_shifted` states the $T^+_{k+1}$ version (`cliqueNum = k + 1`, `pathNumber = 2 ^ (k + 1) - 1`).

## Source & Attribution

- **Title**: *Excluding paths and bicliques*
- **Author(s)**: Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič
- **Copyright**: Copyright © 2026 Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13995 (`arXiv:2607.13995v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

Every compiled definition, structural fact, proposition, theorem, corollary, remark, and tightness construction of `arXiv:2607.13995` is formalized inside `namespace Papers.arxiv_2607_13995` on canonical `SimpleGraph` carriers (including unconditional proofs of Galvin–Rival–Sands Theorem 1, the Chudnovsky–Hajebi–Spirkl pathwidth bound Theorem 5, and Section 3's comparison Theorems 9–10 with Hunter–Milojević–Sudakov–Tomon 2026):

- **Explicit preprint hypothesis (`arXiv:2510.19120`)**: Theorem 6 cites Sepehr Hajebi's unrefereed preprint *Polynomial bounds for pathwidth* (`arXiv:2510.19120`, 2025), asserting that pathwidth is clique-polynomial on hereditary graph classes. This statement is defined as `SimpleGraph.HajebiPolynomialPathwidthHypothesis : Prop` in `PaperLib.Combinatorics.HereditaryGraph.CliquePolynomial` and passed as an explicit `(hHajebi : HajebiPolynomialPathwidthHypothesis)` hypothesis binder in `thm_hajebi_poly_pathwidth`, `thm_hajebi_isCliquePolynomial`, `cor_poly_pathwidth`, `thm_single_exp_pathNumber_bound` (Theorem 2), `thm_treedepth_poly_cliqueNum` (Theorem 3), and `thm_treedepth_isCliquePolynomial` (Theorem 4).

## Module Map & Result Correspondence

| Module | Paper Section / Labels | Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_13995/Defs.lean` | Sections 1 & 2.1 | `IsPathBicliqueFree`, `IsPathCliqueBicliqueFree`, `pathBicliqueFreeClass`, `isHereditaryGraphClass_pathBicliqueFreeClass`, `nonIsolatedSubgraph`, `fact1_components`, `fact2_monotone_le`, `fact2_monotone_copy`, `fact3_ignoreIsolates`, `fact4_subgraph_interval`, `fact5_clique_in_bag`, `fact6_parameter_chain`, `fact6_treedepth_le_pathNumber_le_two_pow`, `thm_galvin_rival_sands` (Theorem 1), `thm_chs_pathwidth_bound` (Theorem 5), `thm_hajebi_poly_pathwidth` & `thm_hajebi_isCliquePolynomial` (Theorem 6), `cor_poly_pathwidth` (Corollary 7) |
| `Papers/arxiv_2607_13995/DenseBinaryTree.lean` | Subsection 2.2 | `BinTreeVert`, `completeBinaryTree`, `denseBinaryTree`, `universalJoin`, `denseBinaryTree_inductiveIso`, `prop8a_inductive_def`, `prop8b_traceable_pathNumber`, `prop8c_path4_biclique22_free`, `prop8d_parameters` (Proposition 8(a)–(d)), `fig1_dense_tree_four` (Figure 1) |
| `Papers/arxiv_2607_13995/HunterComparison.lean` | Section 3 | `thm_hunter_induced_path` (Theorem 9), `thm_doubly_exp_pathNumber_bound` (Theorem 10) |
| `Papers/arxiv_2607_13995/PathDecompositions.lean` | Section 4 | `thm_treedepth_le_of_pathGraph_free` (Theorem 11), `thm_pathNumber_le_of_pathGraph_free` (Theorem 12), `pwtopn_tight_binary_trees`, `pwtopn_tight_binary_trees_shifted`, `pwtopn_tight_binary_trees_counterexample`, `rem_inducedPath_of_pathwidth_lt` |
| `Papers/arxiv_2607_13995/CliqueBounds.lean` | Sections 5 & 6 | `thm_single_exp_pathNumber_bound` (Theorem 2), `thm_single_exp_tight_binary_trees`, `thm_single_exp_tight_binary_trees_shifted`, `thm_single_exp_tight_binary_trees_counterexample`, `thm_constant_depends_on_s_t`, `thm_treedepth_poly_cliqueNum` (Theorem 3), `thm_treedepth_isCliquePolynomial` (Theorem 4), `nonvacuity_dense_binary_tree_four`, `nonvacuity_completeBipartite_two_two` |
| `Papers/arxiv_2607_13995.lean` | Umbrella export | Re-exports all five modules under `Papers.arxiv_2607_13995` |

## Companion `PaperLib/` Modules

- `PaperLib/Combinatorics/StructuralDecomposition/PathNumber.lean`: Traceability (`SimpleGraph.IsTraceable`), path number (`SimpleGraph.pathNumber`), component/isolate invariance, vertex-deletion inequalities, acyclic `P_s`-free path bounds, and interval/bag intersection properties of path decompositions.
- `PaperLib/Combinatorics/StructuralDecomposition/Treedepth.lean`: Forest ancestor relation (`SimpleGraph.IsForestAncestor`), rooted-forest closure (`SimpleGraph.rootedForestClosure`), treedepth decompositions and depth (`SimpleGraph.treedepth`), and the parameter inequality chain `ω(G) ≤ pw(G) + 1 ≤ td(G) ≤ pn(G) ≤ 2^{td(G)} - 1`.
- `PaperLib/Combinatorics/HereditaryGraph/CliquePolynomial.lean`: Monomial domination of real polynomials, integer-valued graph parameters, functional and polynomial clique-number bounds (`SimpleGraph.IsBoundedByCliqueNumOn`, `SimpleGraph.IsPolyBoundedByCliqueNumOn`, `SimpleGraph.IsCliquePolynomial`), `SimpleGraph.HajebiPolynomialPathwidthHypothesis`, `pw(K_{m,m}) = m`, `pw(G) ≤ ω(G)` for `P_3`-free graphs, and non-hereditary sharpness.
- `PaperLib/Combinatorics/HereditaryGraph/GalvinRivalSands.lean`: Unconditional hypergraph/diagonal Ramsey proof of the Galvin–Rival–Sands theorem (`SimpleGraph.galvin_rival_sands` and `SimpleGraph.exists_pathNumber_le_of_pathGraph_completeGraph_biclique_free`) plus sharpness witnesses.
- `PaperLib/Combinatorics/ExtremalGraphTheory/BicliqueInducedPath.lean`: Erdős–Szekeres binomial power bound, induced-to-subgraph biclique exclusion via Ramsey numbers, and the Hunter–Milojević–Sudakov–Tomon induced-path theorem (`SimpleGraph.exists_inducedPath_of_completeBipartiteGraph_free`) with `0.99`-exponent and `{K_s, K_{t,t}}`-free corollaries.
