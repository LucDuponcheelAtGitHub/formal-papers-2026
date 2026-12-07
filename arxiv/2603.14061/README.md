# Induced Paths and Cycles in Factor Graphs of Split Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Victor N. Schvöllner** and **Adrián Pastine**, *Induced paths and cycles in factor graphs of split graphs* (`arXiv:2603.14061`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex` (`arXiv:2603.14061`).

### 1. Edge-multiplicity index bounds in the sharpness family (`Section 4`, items (1)--(4))

- **Source location**: `Section 4` (`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`, lines 472--495, `arXiv:2603.14061`), conditions (1)--(4) for the sharpness split graph family $S_n$ ($n \ge 1$).
- **Note**: In item (1), the factor graph $\Phi_n = \Phi(S_n)$ is a path of length $k = \lceil (n + 1)/2 \rceil$ on the vertex set $I_n = \{y_1, \dots, y_{k+1}\}$ (as explicitly written in the inductive construction on lines 487 and 492, where $n = 2k - 2$ or $n = 2k - 1$). Thus $\Phi_n$ has $k + 1$ vertices and $k$ edges $y_i y_{i+1}$ indexed by $1 \le i \le k$, where $k = (n + 2)/2$ for even $n \ge 2$ and $k = (n + 1)/2$ for odd $n \ge 1$. Items (2)--(4) refer to edge and vertex indices using $n$ in place of $k + 1$:
  1. Item (2) states $\sigma_{i, i+1} = 2$ for $2 \le i \le n - 2$. For even $n \ge 6$, we have $n - 2 \ge k = (n + 2)/2$: at $i = k$, the edge $y_k y_{k+1}$ is the final edge of $\Phi_n$, whose multiplicity is $\sigma_{k, k+1} = 1 \ne 2$ (specifically, at $n = 6$, $k = 4 = n - 2$ and $\sigma_{4,5} = 1$), while for even $n \ge 8$ the indices $k + 1 \le i \le n - 2$ exceed the largest edge index $k$. For odd $n \ge 1$: at $n = 1, 3$ the range $2 \le i \le n - 2$ is empty (whereas at $n = 3$, $k = 2$ and the second edge $y_2 y_3$ has $\sigma_{2,3} = 2$), at $n = 5$ we have $k = 3 = n - 2$ (covering the final edge $y_3 y_4$ as well, where $\sigma_{3,4} = 2$), and for odd $n \ge 7$ we have $k < n - 2$, so the indices $k + 1 \le i \le n - 2$ refer to nonexistent edges beyond $y_k y_{k+1}$.
  2. Items (3) and (4) refer to the final edge of $\Phi_n$ as $\sigma_{n-1, n}$, whereas $I_n = \{y_1, \dots, y_{k+1}\}$ has $k + 1 = \lceil (n + 1)/2 \rceil + 1$ vertices and $k$ edges $y_1 y_2, \dots, y_k y_{k+1}$. Both $k + 1 = n$ and $n - 1 = k$ hold only at $n = 3$ ($k = 2$) and $n = 4$ ($k = 3$). At $n = 2$ ($k = 2$, $k + 1 = 3$), we have $n - 1 = 1 \ne 2 = k$, so $\sigma_{n-1,n} = \sigma_{1,2}$ refers to the initial edge while leaving the second edge $\sigma_{2,3} = 1$ unspecified. At $n = 1$ ($k = 1$), $n - 1 = 0$ is out of range, and for all $n \ge 5$ we have $k + 1 < n$ and $n - 1 > k$ (at $n = 5$, $k + 1 = 4$ so $y_5 \notin I_5$; at $n = 6$, $k + 1 = 5$ so $y_6 \notin I_6$; and for all $n \ge 7$, $k + 1 \le n - 2$ so neither $y_{n-1}$ nor $y_n$ belongs to $I_n$).
  3. Item (3) states $\sigma_{12} = 1$ and $\sigma_{n-1,n} = 2$ whenever $n$ is odd; at $n = 1$, $k = 1$ and $\Phi(S_1) \cong P_2$ has only a single edge $y_1 y_2$, whose multiplicity is $\sigma_{1,2} = 1 \ne 2$.
- **Counterexamples**:
  - `Papers.arxiv_2603_14061.sharpGraph_six_erratum_counterexample` in `Papers/arxiv_2603_14061/Sharpness.lean`: constructs the split graph `sharpGraph 6` ($n = 6$, even, $k = 4$) satisfying every standing assumption (`twoSwitchDegree (sharpGraph 6) = 6`, `Φ(S_6) ≃g pathGraph 5` of diameter $4$), proves `Fintype.card ↑(sharpI 6) = 5 < 6` (so $y_6 \notin I_6$), and proves that the final edge at 1-indexed $i = 4 = 6 - 2 = k$ (`Fin 5` indices $3$ and $4$) has multiplicity `sigma = 1 ≠ 2`.
  - `Papers.arxiv_2603_14061.sharpGraph_one_erratum_counterexample` in `Papers/arxiv_2603_14061/Sharpness.lean`: constructs `sharpGraph 1` ($n = 1$, odd, $k = 1$) satisfying `twoSwitchDegree (sharpGraph 1) = 1` and `Φ(S_1) ≃g pathGraph 2`, and proves that its unique edge has multiplicity `sigma = 1 ≠ 2`.
- **Formalized statement**: Writing $k = \lceil (n + 1)/2 \rceil$ for the path length so that $V(\Phi(S_n)) = \{y_1, \dots, y_{k+1}\}$ and edges are indexed by $1 \le i \le k$:
  - $\sigma_{1,2} = 1$,
  - $\sigma_{i, i+1} = 2$ for all internal edges $2 \le i \le k - 1$,
  - if $n \ge 2$ is even, then $\sigma_{k, k+1} = 1$, and
  - if $n \ge 3$ is odd, then $\sigma_{k, k+1} = 2$.
  Formalized and proved in `Papers.arxiv_2603_14061.diam_deg_bound_sharp` (`Papers/arxiv_2603_14061/Sharpness.lean`).

## Source & Attribution

- **Title**: *Induced paths and cycles in factor graphs of split graphs*
- **Author(s)**: Victor N. Schvöllner, Adrián Pastine
- **Copyright**: Copyright © 2026 Victor N. Schvöllner, Adrián Pastine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14061 (`arXiv:2603.14061v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- Every definition, lemma, proposition, theorem, corollary, realizability example, and inductive sharpness construction in the compiled source `Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex` (`arXiv:2603.14061`) is formalized on canonical finite `SimpleGraph` and multigraph (`Graph`) carriers, with all proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The factor graph $\Phi(S)$ of a split graph $(S, K, I)$ is modeled directly as a loopless multigraph `factorGraph S K I hKI : Graph V (TwoSwitch V)` whose edges are the valid 2-switches of $S$, together with its underlying simple graph `factorSimpleGraph S K I hKI : SimpleGraph ↑I` for induced paths, induced cycles, and path-metric diameter.
- Two index-range misstatements in the multiplicity conditions of the sharpness family $S_n$ at the end of Section 4 are documented with compiling counterexamples (`sharpGraph_six_erratum_counterexample` and `sharpGraph_one_erratum_counterexample`) and repaired in `diam_deg_bound_sharp`; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1--2 (`prop.basicas.sigma_uv`) | [`FactorGraph.lean`](Papers/arxiv_2603_14061/FactorGraph.lean) | `TwoSwitch`, `TwoSwitch.IsValid`, `twoSwitchDegree`, `factorGraph`, `factorSimpleGraph`, `sigma`, `eta`, `sigma_eq_ncard_sdiff_mul`, `sigma_eq_degree_sub_eta_mul`, `sigma_eq_zero_and_degree_le_iff`, `sigma_eq_zero_and_degree_eq_iff`, `factorSimpleGraph_neighborSet_eq_of_neighborSet_eq`, `degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one`, `sum_sigma_le_twoSwitchDegree`, `twoSwitchDegree_pathGraph_four` |
| Section 2 (`lema.camino.inducido.en.Phi` -- `K-d_max.divide.sigma`) | [`InducedPaths.lean`](Papers/arxiv_2603_14061/InducedPaths.lean) | `inducedPath_degree_ge_and_neighborSet_subset`, `not_exists_inducedPath_five_max_center`, `inducedPath_max_degree_mem_endpoints`, `inducedPath_iUnion_neighborSet_subset`, `inducedPath_iUnion_neighborSet_eq_two`, `inducedPath_degree_parity_antitone`, `inducedPath_min_degree_mem_end`, `ncard_iUnion_neighborSet_sub_degree_dvd_sigma`, `ncard_iUnion_neighborSet_le_degree_add_sqrt_sigma`, `ncard_clique_sub_degree_dvd_sigma`, `ncard_clique_le_degree_add_sqrt_sigma` |
| Section 3 (`no.hay.C_5.en.Phi.con.\|C\|<6` -- `ciclos.inducidos.en.Phi`) | [`InducedCycles.lean`](Papers/arxiv_2603_14061/InducedCycles.lean) | `hasInducedCycle_le_five`, `not_hasInducedCycle_five`, `hasInducedCycle_le_four`, `isCycle_isChordless_length_le_four`, `exists_factorSimpleGraph_hasInducedCycle_three`, `exists_factorSimpleGraph_hasInducedCycle_four` |
| Section 4 (`prohibido.P_4.sigma_23=1` -- `diam_deg_bound`) | [`DiameterBound.lean`](Papers/arxiv_2603_14061/DiameterBound.lean) | `not_inducedPath_four_sigma_one_of_le_ge`, `not_inducedPath_four_sigma_one_of_ge_le`, `inducedPath_three_sigma_one_props`, `not_inducedPath_four_sigma_one_of_le_le`, `not_inducedPath_four_sigma_one`, `exists_factorSimpleGraph_iso_pathGraph_four_sigma`, `inducedPath_sigma_eq_one_endpoints`, `isInducedPath_sigma_eq_one_endpoints`, `isInducedPath_length_le_diam_bound`, `factorSimpleGraph_diam_le_ceil` |
| Section 4 (Sharpness family $S_n$ & formalization notes) | [`Sharpness.lean`](Papers/arxiv_2603_14061/Sharpness.lean) | `sharpGraph`, `sharpFactorIso`, `sharpGraph_factor_diam_ceil`, `sharpGraph_twoSwitchDegree`, `sharpGraph_inductive_step_even`, `sharpGraph_inductive_step_odd`, `diam_deg_bound_sharp`, `sharpGraph_six_erratum_counterexample`, `sharpGraph_one_erratum_counterexample` |
| Umbrella module | [`../arxiv-2603.14061.lean`](Papers/arxiv_2603_14061/) | Re-exports all paper modules under `Papers.arxiv_2603_14061` |

## Verification

Verified with `lake build`, `lake exe runLinter`, `lake exe module-system`, `lake exe axioms --module`, and static source/documentation hygiene checks with zero `sorry`s and standard Lean axioms only.
