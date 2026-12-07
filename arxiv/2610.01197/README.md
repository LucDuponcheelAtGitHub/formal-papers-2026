# Integer Bilevel Optimization with a Non-Convex Quadratic Follower Objective via Disjunctive Cuts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, cutting-plane formulations, redundancy reductions, improving-direction generation strategies, and branch-and-cut global convergence analysis in **Kübra Tanınmış, Elisabeth Gaar, Jon Lee, Ivana Ljubić, and Markus Sinnl**, *"On solving integer bilevel optimization problems with a non-convex quadratic follower objective function using disjunctive cuts"* (`arXiv:2610.01197v1`).

## Formalization Notes

- **Paper**: Kübra Tanınmış, Elisabeth Gaar, Jon Lee, Ivana Ljubić, and Markus Sinnl, *"On solving integer bilevel optimization problems with a non-convex quadratic follower objective function using disjunctive cuts"*, `arXiv:2610.01197v1` (2026-10-01).

### 1. Degenerate Zero-Row Boundary Case in Corollary 4 (`arxiv.tex:357-387`)

- **Compiled statement (`arxiv.tex` lines 357–363)**: For any $\Delta\hat{y} \in \mathbb{Z}^{n_2}$ with $R\Delta\hat{y} \neq \mathbf{0}$ or $g^\top\Delta\hat{y} < 0$, the extended set
  $$T^+(\Delta\hat{y}) = \{(x, y) \in \mathbb{R}^n : Ax + B(y + \Delta\hat{y}) \ge f - \mathbf{1},\ \ell - \mathbf{1} \le y + \Delta\hat{y} \le u + \mathbf{1},\ q(y + \Delta\hat{y}) \le q(y)\}$$
  is a polyhedron, contains no bilevel-feasible solution in its interior $\mathrm{int}(T^+(\Delta\hat{y}))$, and satisfies $\mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^n = T(\Delta\hat{y}) \cap \mathbb{Z}^n$.
- **Observation**: Polyhedrality of $T^+(\Delta\hat{y})$ (`ILPQILP.isConvexPolyhedron_tPlus`), bilevel-freeness of $\mathrm{int}(T^+(\Delta\hat{y}))$ (`ILPQILP.isBilevelFree_interior_tPlus`), and the inclusion $T(\Delta\hat{y}) \cap \mathbb{Z}^n \subseteq \mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^n$ (`ILPQILP.tSet_inter_int_subset_interior_tPlus`) hold unconditionally as stated. In the proof of the reverse inclusion (`arxiv.tex` lines 374–381), membership of an integer point $(x, y)$ in $\mathrm{int}(T^+(\Delta\hat{y}))$ is rewritten as the strict inequalities $Ax + B(y + \Delta\hat{y}) > f - \mathbf{1}$. For a half-space $\{z \in \mathbb{R}^n : a^\top z \ge b\}$, the interior equals $\{z \in \mathbb{R}^n : a^\top z > b\}$ whenever $a \neq \mathbf{0}$, whereas for $a = \mathbf{0}$ and $b = 0$ the set $\{z \in \mathbb{R}^n : 0 \ge 0\} = \mathbb{R}^n$ has interior $\mathbb{R}^n$. Consequently, if a lower-level constraint row has $(A_i, B_i, f_i) = (\mathbf{0}, \mathbf{0}, 1)$ (so $\overline{\mathrm{SLR}} = \emptyset$, which is vacuously a bounded polyhedron under Assumption 1), row $i$ of $T^+(\Delta\hat{y})$ becomes $0 \ge 0$ while row $i$ of $T(\Delta\hat{y})$ is $0 \ge 1$, making $\mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^n$ nonempty while $T(\Delta\hat{y}) = \emptyset$.
- **Counterexample & sharp condition in `Papers/arxiv_2610_01197/BilevelFreeSets.lean`**:
  - `Papers.arxiv_2610_01197.cor_Xdelta_zero_row_counterexample`: exhibits an explicit `ILPQILP 1 1 2 1` instance ($n_1 = 1$, $n_2 = 1$) satisfying `IsBoundedSLR`, $R\Delta\hat{y} \neq \mathbf{0}$, and $g^\top\Delta\hat{y} < 0$ for which $\mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^2 \neq T(\Delta\hat{y}) \cap \mathbb{Z}^2$.
  - `Papers.arxiv_2610_01197.ILPQILP.interior_tPlus_inter_int_eq` and `Papers.arxiv_2610_01197.ILPQILP.interior_tPlus_inter_int_eq_of_slrRel_nonempty`: prove the exact lattice-point equality $\mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^n = T(\Delta\hat{y}) \cap \mathbb{Z}^n$ whenever no row has $(A_i, B_i, f_i) = (\mathbf{0}, \mathbf{0}, 1)$ — in particular whenever the LP relaxation $\overline{\mathrm{SLR}}$ is nonempty (`P.slrRel.Nonempty`).

## Source & Attribution

- **Title**: *On solving integer bilevel optimization problems with a non-convex quadratic follower objective function using disjunctive cuts*
- **Author(s)**: Kübra Tanınmış, Elisabeth Gaar, Jon Lee, Ivana Ljubić, Markus Sinnl
- **Copyright**: Copyright © 2026 Kübra Tanınmış, Elisabeth Gaar, Jon Lee, Ivana Ljubić, Markus Sinnl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01197 (`arXiv:2610.01197v1`, submitted 2026-10-01); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, corollaries, and theorems in `Papers.arxiv_2610_01197` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

- **Formalized mathematical content (Sections 1–4 & BNQKP instance family)**:
  - Optimistic integer linear–quadratic bilevel optimization problem (`ILPQILP`), symmetric quadratic increment identities, value function reformulation (`VFR`), continuous and integer single-level relaxations (`ccrSLR` and `SLR`), bilevel-infeasibility, bilevel-freeness, polyhedrality of `ccrSLR`, and compactness / integer finiteness under Assumption 1 (`IsBoundedSLR`).
  - Improving-solution sets $S(\hat{y})$ and $S^+(\hat{y})$ with quadratic/linear disjuncts, emptiness of non-linking disjuncts, convexity under positive semidefinite $R$, linear-follower improving-direction polyhedron $\bar{T}(\Delta\hat{y})$ (Proposition 2), general quadratic-follower set $T(\Delta\hat{y})$ (Theorem 3), polyhedral extension $T^+(\Delta\hat{y})$ with bilevel-free interior and lattice-point equality $\mathrm{int}(T^+(\Delta\hat{y})) \cap \mathbb{Z}^n = T(\Delta\hat{y}) \cap \mathbb{Z}^n$ (Corollary 4; see `## Formalization Notes` for the degenerate $(A_i, B_i, f_i) = (\mathbf{0}, \mathbf{0}, 1)$ zero-row boundary note), and existence of an improving direction placing any bilevel-infeasible solution in $\mathrm{int}(T^+(\Delta\hat{y}))$ (Theorem 5).
  - Unified $m_2 + 2n_2 + 1$ linear disjunct family $G_k x + H_k y - s_k \ge 0$, node relaxations $\mathcal{P} \subseteq \overline{\mathrm{SLR}}$, primal perspective LP and unnormalized / $L_1$-normalized dual CGLP, weak and strong LP duality via Farkas's lemma, primal convex-hull equivalence under `IsBoundedSLR`, extreme-point primal infeasibility without boundedness, and optimal separation of violated disjunctive cuts (Theorem 6).
  - Incumbent-relative disjunct redundancy, LP/IP/bilevel emptiness hierarchy (Lemma 8), closed-form lower-level redundancy $B_i \Delta\hat{y} \ge 0$ (Lemma 9), unified variable-bound redundancy checks (Lemma 10), incumbent optimality-based redundancy (Lemma 11), CGLP-bypass special cases (`active = ∅` and `active = {.obj}`), and extreme-point automatically holding for integer points on binary problems.
  - Redundancy-violation vector $v(\Delta y)$, Slack-MINLP and Binary-MINLP improving-direction generation formulations (soundness, completeness, and global optimal attainment minimizing $\|v(\Delta y)\|_1$ and $\|v(\Delta y)\|_0$), follower-solution IDG, and pool-based heuristic IDG.
  - Finite-iteration global convergence and exactness of both standard and redundancy-aware branch-and-cut under Assumption 1 (Theorem 7), together with a concrete indefinite non-convex quadratic 0–1 knapsack benchmark instance (`bnqkpBenchmark`) jointly satisfying all main-theorem hypotheses.
- **Computational benchmarks outside theorem scope (Section 5)**:
  - Empirical C++ / CPLEX 22.1 runtime, node-count, and optimality-gap comparisons over the 640 test instances reported in Tables 2–5 and Figure 1.

## Module Map

| Paper Section (`arXiv:2610.01197v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 & §2.1 Problem formulation, VFR, SLR, Assumption 1 (Problems (1)–(3), `arxiv.tex:168-287`) | `Papers/arxiv_2610_01197/Basic.lean` | `ILPQILP`, `ILPQILP.q_add_sub_q`, `ILPQILP.followerFeasible`, `ILPQILP.followerOpt`, `ILPQILP.valueFun`, `ILPQILP.vfrFeasibleSet_eq_feasibleSet`, `ILPQILP.slrRel`, `ILPQILP.slr`, `ILPQILP.IsBilevelInfeasible`, `ILPQILP.IsBoundedSLR`, `ILPQILP.finite_slr` |
| §2.2 & §2.3 Bilevel-free sets (Proposition 2, Theorem 3, Corollary 4, Theorem 5, `arxiv.tex:291-405`) | `Papers/arxiv_2610_01197/BilevelFreeSets.lean` | `ILPQILP.improvingSolSet`, `ILPQILP.prop_wxBODY_old`, `ILPQILP.thm_wxBODY`, `ILPQILP.tPlus`, `ILPQILP.isConvexPolyhedron_tPlus`, `ILPQILP.isBilevelFree_interior_tPlus`, `ILPQILP.interior_tPlus_inter_int_eq`, `ILPQILP.thm_existence` |
| §2.4 & §2.5 Disjuncts, node relaxations & CGLP (Eq. (5), Table 1, Primal CGLP (6), CGLP, `arxiv.tex:411-551`) | `Papers/arxiv_2610_01197/DisjunctiveCuts.lean` | `DisjunctIdx`, `card_disjunctIdx`, `ILPQILP.disjunct`, `ILPQILP.feasibleSet_subset_iUnion_disjunct`, `NodeRelaxation`, `NodeRelaxation.IsCGLPPrimalFeasibleOn`, `NodeRelaxation.IsCGLPDualFeasibleOn`, `NodeRelaxation.IsCGLPNormFeasibleOn`, `NodeRelaxation.cglp_weak_duality_on` |
| §2.4 & §2.5 CGLP strong duality & Theorem 6 (`arxiv.tex:464-558`) | `Papers/arxiv_2610_01197/CGLPSeparation.lean` | `NodeRelaxation.exists_primal_iff_mem_convexHull`, `NodeRelaxation.not_exists_primal_of_extremePoint_on`, `NodeRelaxation.cglp_farkas_on`, `NodeRelaxation.cglp_norm_attains_pos_max_of_infeasible_on`, `NodeRelaxation.thm_separation`, `NodeRelaxation.exists_violated_cglp_cut_of_bilevelInfeasible` |
| §3.1, §4.2 & §4.3 Redundant disjuncts (Lemmas 8–11, `arxiv.tex:587-668, 797-842`) | `Papers/arxiv_2610_01197/RedundantDisjuncts.lean` | `NodeRelaxation.IsRedundantDisjunct`, `NodeRelaxation.lemma_generalRedundancy`, `NodeRelaxation.lemma_Fischetti17redundant`, `NodeRelaxation.lemma_unifiedRedundancy_gen`, `NodeRelaxation.lemma_RO`, `NodeRelaxation.objDisjunctCut_valid_on_improving_feasible`, `NodeRelaxation.mem_extremePoints_of_binary_intProd` |
| §3.2, §4.1 & §4.4 Improving-direction generation (Slack-MINLP (8), Binary-MINLP (9), Eqs. (10)–(11), `arxiv.tex:671-793, 847-863`) | `Papers/arxiv_2610_01197/ImprovingDirections.lean` | `ILPQILP.redundancyViolationVec`, `ILPQILP.exists_slackMINLPFeasible_iff_isBilevelInfeasible`, `ILPQILP.exists_slackMINLPOptimal_of_isBilevelInfeasible`, `ILPQILP.exists_binaryMINLPFeasible_iff_isBilevelInfeasible`, `ILPQILP.IsBinaryMINLPOptimal.indicators_and_obj`, `ILPQILP.IsValidPoolDirection.soundness` |
| §2.5, §3.1 & §5.1 Branch-and-cut convergence (Theorem 7, `arxiv.tex:556-576`) & BNQKP benchmark (`arxiv.tex:907-916`) | `Papers/arxiv_2610_01197/BranchAndCut.lean` | `ILPQILP.bilevelBranchAndCut`, `ILPQILP.thm_convergence`, `ILPQILP.bilevelBranchAndCutRedundant`, `ILPQILP.thm_convergence_with_redundancy`, `bnqkpBenchmark`, `bnqkpBenchmark_joint_nonvacuity` |

See `## Formalization Notes` for the degenerate zero-row boundary note on Corollary 4.
