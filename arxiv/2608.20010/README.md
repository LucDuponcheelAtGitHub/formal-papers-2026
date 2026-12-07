# Graphs with connectivity $3/4 - \varepsilon$ are globally synchronizing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saba Lepsveridze and Sam Zhang, *Graphs with connectivity $3/4 - \varepsilon$ are globally synchronizing* (`arXiv:2608.20010`).

## Formalization Notes

Source formalized: Saba Lepsveridze and Sam Zhang, *Graphs with connectivity $3/4 - \varepsilon$ are globally synchronizing*, `arXiv:2608.20010` (`main.tex`).

All statements in the paper hold under its standing hypotheses. The following notes record minor explicit hypotheses surfaced during formalization:

1. **Standing Section 4 equilibrium and small-parameter hypotheses**:
   - In `main.tex` (Section 4 introductory paragraph, line 566), $(G, \theta)$ is fixed as an $(h, \rho, \alpha, \beta)$-clustered nontrivial local minimum. In the Lean formalization, `first_order_condition_bulk`, `q_b_b_bound_step_1`, `bulk_bound_main`, and `exceptional_vertex_main` take `IsEquilibrium G θ` explicitly rather than assuming it from section context.
   - `q_b_b_bound_step_2` and `bulk_bound_main` take `0 ≤ η` explicitly (matching the intended nonnegative connectivity slack below $3/4$; note that `α ≤ h / 2` used at line 782 of `main.tex` is not needed in the Lean statements because $|t_v| \le 2h$ holds unconditionally from $|x_v| \le h$ and $|\bar{t}| \le h$).
   - `exceptional_vertex_main` explicitly assumes $q_0 \in (1/\sqrt{2}, 3/4)$ (needed so that $3/4 - \eta - \beta - K(\rho + \alpha + \beta) \ge q_0$ holds for sufficiently small tolerances) and $h \in (0, \pi / 4)$.
   - `eliminate_exceptional_vtx_and_perturbation` explicitly quantifies `∃ h₀ > 0, h₀ ≤ π / 4 ∧ ∀ h ∈ (0, h₀), ∃ τ > 0, ...`, reflecting the choice of $h \in (0, h_0]$ fixed at line 802 of `main.tex`.

2. **Nonempty vertex set in `\label{lem:exact-four-cluster-final-step}`**:
   - The inequality $\min_{v \in V} \deg(v) \le \max_{0 \le j \le 3}(|B_j| - 1)$ assumes $V$ is nonempty (so that $\min_{v \in V} \deg(v)$ and $\max_j (|B_j| - 1)$ are taken over nonempty finite sets), recorded as `[Nonempty V]` in `exact_four_cluster_final_step` and `exact_four_cluster_exists_card_ge`.

3. **Generalized bounds in `main_rho1_rho2_bound` and `q_b_b_bound_step_1`**:
   - Proposition `\label{prop:main-rho1-rho2-bound}` (`main_rho1_rho2_bound`) is proved without requiring $\mu \in [0, 1]$ (since $\mu \le \mu(G) \le 1$ holds automatically on nonempty graphs and $\mu < 0$ only increases $(1 - \mu)^2$).
   - Lemma `\label{lem:q-b-b-bound-step-1}` (`q_b_b_bound_step_1`) is proved without requiring $\alpha \le h$.

## Source & Attribution

- **Title**: *Graphs with connectivity $3/4 - \varepsilon$ are globally synchronizing*
- **Author(s)**: Saba Lepsveridze, Sam Zhang
- **Copyright**: Copyright © 2026 Saba Lepsveridze, Sam Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20010 (`arXiv:2608.20010v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, propositions, corollaries, and main theorems from `main.tex` (`arXiv:2608.20010`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Notes on explicit formalization scope:
- Phase configurations are modeled on canonical `Real.Angle` (`ℝ / 2πℤ`) over `SimpleGraph V` for any `[Fintype V]` in an arbitrary universe `Type u`.
- The Section 4 bulk lemmas (`first_order_condition_bulk`, `q_b_b_bound_step_1`, `q_b_b_bound_step_2`, `bulk_bound_main`) and `exceptional_vertex_main` explicitly record the standing Section 4 equilibrium hypothesis `IsEquilibrium G θ`, `bulk_bound_main` and `q_b_b_bound_step_2` explicitly take `0 ≤ η`, and `exceptional_vertex_main` explicitly records `q₀ ∈ (1 / √2, 3 / 4)` and `h ∈ (0, π / 4)`.
- The informal discussion in Remark `\label{rem:final-remark}` (regarding the dynamical negative-gradient-flow definition of global synchronization left for future work) contains no theorem statement and is not formalized.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2608_20010/Defs.lean) | Quarter-turn maps (`quarterTurn`, `iPow`), `phaseVec`, `kuramotoEnergy`, `IsSynchronized`, `IsEquilibrium`, `IsSecondOrderStable`, `IsGloballySynchronizing`, `connectivity`, `criticalConnectivity`, `orderParam1`, `orderParam2`, `cFunc`, `quadForm`, first/second-order optimality conditions, connectivity criterion, and isomorphism invariance |
| [OrderParameters.lean](Papers/arxiv_2608_20010/OrderParameters.lean) | Global identity `sum_cFunc_eq`, complement upper bound `global_complement_c_sum_ub`, connectivity/order-parameter inequality `main_rho1_rho2_bound`, `half_circle_lemma`, `rho1_connectivity_bound`, and smallness `rho1_rho2_ub_main` |
| [Clustering.lean](Papers/arxiv_2608_20010/Clustering.lean) | Quantitative clustering `clustering_part_1`, cluster partition/offset API (`clusterSet`, `bulkSet`, `exceptionalSet`, `clusterOffset`, `bulkMeanOffset`, `centeredOffset`, `IsClustered`), and main clustering theorem `clustering_main` |
| [BulkEstimate.lean](Papers/arxiv_2608_20010/BulkEstimate.lean) | Bulk test function `bulkTestFunc`, RMS offset `bulkSigma`, cluster sums, `first_order_condition_bulk`, `q_b_b_bound_step_1`, `q_b_b_bound_step_2`, and `bulk_bound_main` |
| [ExceptionalIdeal.lean](Papers/arxiv_2608_20010/ExceptionalIdeal.lean) | Trigonometric inequality `trig_ineq`, idealized single-vertex estimate `exceptional_ideal_case`, and uniform gap constant `idealKappa` |
| [ExceptionalVertices.lean](Papers/arxiv_2608_20010/ExceptionalVertices.lean) | Perturbative exceptional-vertex estimate `exceptional_vertex_main` and elimination theorem `eliminate_exceptional_vtx_and_perturbation` |
| [ExactFourCluster.lean](Papers/arxiv_2608_20010/ExactFourCluster.lean) | Exact quarter-turn cross-edge elimination (`exact_four_cluster_final_step`, `exact_four_cluster_exists_card_ge`) via cubic energy variation |
| [MainTheorem.lean](Papers/arxiv_2608_20010/MainTheorem.lean) | `globallySynchronizing_of_connectivity_ge`, `main_theorem` (`thm:main`), `criticalConnectivity_nonneg`, `criticalConnectivity_lt_three_fourths`, and intended-domain non-vacuity witnesses (`completeGraph_four_isGloballySynchronizing`, `fourK2_nontrivial_localMin_clustered`) |
| [../arxiv-2608.20010.lean](Papers/arxiv_2608_20010/) | Root export module importing all paper submodules |

## Source-to-Lean Correspondence

| Source Label (`main.tex`) | Lean Declaration |
|:--- |:--- |
| `\label{eq:energy}` | `kuramotoEnergy` |
| `\label{thm:main}` | `main_theorem`, `globallySynchronizing_of_connectivity_ge`, `criticalConnectivity_lt_three_fourths` |
| `\label{eq:first-order-condition-statement}` | `IsEquilibrium`, `isEquilibrium_of_isLocalMin` |
| `\label{eq:second-order-condition-statement}` | `IsSecondOrderStable`, `isSecondOrderStable_of_isLocalMin`, `quadForm` |
| `\label{eq:order-parameters}` | `orderParam1`, `orderParam2` |
| `\label{lem:global-complement-c-sum-ub}` | `global_complement_c_sum_ub` |
| `\label{eq:global-cos-cos2-sum}` | `sum_cFunc_eq` |
| `\label{prop:main-rho1-rho2-bound}` | `main_rho1_rho2_bound` |
| `\label{lem:half-circle-lemma}` | `half_circle_lemma` |
| `\label{eq:rho1-connectivity-bound}` | `rho1_connectivity_bound` |
| `\label{lem:rho1-rho2-ub-main}` | `rho1_rho2_ub_main` |
| `\label{lem:clustering-part-1}` | `clustering_part_1` |
| `\label{def:clustering-definition}` | `clusterSet`, `bulkSet`, `exceptionalSet`, `clusterOffset`, `bulkMeanOffset`, `centeredOffset`, `IsClustered` |
| `\label{thm:clustering-main}` | `clustering_main` |
| `\label{eq:test-function-bulk}` | `bulkTestFunc` |
| `\label{lem:first-order-condition}` | `first_order_condition_bulk` |
| `\label{eq:sigma-definition}` | `bulkSigma` |
| `\label{lem:q-b-b-bound-step-1}` | `q_b_b_bound_step_1` |
| `\label{lem:q-b-b-bound-step-2}` | `q_b_b_bound_step_2` |
| `\label{cor:bulk-bound-main}` | `bulk_bound_main` |
| `\label{lem:trig-ineq}` | `trig_ineq` |
| `\label{lem:exceptional-ideal-case}` | `exceptional_ideal_case`, `idealKappa` |
| `\label{lem:exceptional-vertex-main}` | `exceptional_vertex_main` |
| `\label{prop:eliminate-exceptional-vtx-and-perturbation}` | `eliminate_exceptional_vtx_and_perturbation` |
| `\label{lem:exact-four-cluster-final-step}` | `exact_four_cluster_final_step`, `exact_four_cluster_exists_card_ge` |
