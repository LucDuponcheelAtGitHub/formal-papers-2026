# Formalization of *A Numerically-safe Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Numerically-safe Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*
- **Author(s)**: Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam
- **Copyright**: Copyright © 2026 Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15837 (`arXiv:2607.15837v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of the mathematical theory, algorithms, examples, and structural properties from Sections 1–6 and the theoretical round-up observation in the Conclusion of `arXiv:2607.15837v1`, together with supporting complexity-theoretic foundations in `PaperLib/Computability/Complexity/`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 7–8 and Appendix A of the source paper report empirical Rust/SCIP/Gurobi computational benchmarks and per-instance timing tables on the 84-instance literature testbed; those empirical benchmark measurements and hardware tables are outside the scope of mathematical proof formalization, while the theoretical observation in the Conclusion (`main.tex:1116–1120`) that the set-partitioning LP relaxation does not satisfy the round-up property in general is formally verified via an explicit 6-node metric counterexample.

Nine localized discrepancies in the source preprint's literal statements are documented with formal counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Module Map

### Paper Modules (`Papers.arxiv_2607_15837`)

- **`Papers/arxiv_2607_15837.lean`**: Root umbrella module re-exporting all 14 paper submodules.
- **`Papers/arxiv_2607_15837/Defs.lean`**: Rooted (`PreCycle`) and dihedral-quotiented (`ElementaryCycle`) undirected elementary cycles (including singleton loops and 2-cycles), length feasibility (`eq:lc`), `FeasibleCycle`, cycle partitions (`IsCyclePartition`), and pricing reduced cost (`reducedCost`, `IsPricingOptimal`).
- **`Papers/arxiv_2607_15837/ExampleInstance.lean`**: Motivating 5-node LCCP instance (Figure 1 `\label{fig:example-instance}`, Example 1 `\label{ex:lccp-instance}`): uniqueness and infeasibility of the Hamiltonian cycle `(a, b, d, e, c, a)` (`7 > 4`), lower bound `2 ≤ P.card`, and optimality of `{(a, b, c, a), (d, e, d)}`.
- **`Papers/arxiv_2607_15837/MasterProblem.lean`**: Set-partitioning master problem `(MP)` (`prob:imp`) and restricted master problem `(RMP)` on canonical `LinearProgramming` carriers, redundancy of `λ_C ≤ 1`, weak and strong LP duality, and column-generation optimality certificates.
- **`Papers/arxiv_2607_15837/Complexity.lean`**: Strong NP-hardness of LCPCCP in the metric, constant-critical-time case (Theorem 1 `\label{thm:nphard}`) via polynomial-time many-one reduction from undirected Hamiltonian Cycle under unary encoding, plus the `K₂` boundary theorem `k2_unitConstruction_boundary`.
- **`Papers/arxiv_2607_15837/Labeling.lean`**: Label-setting dynamic programming (`PathLabel`, `ValidLabel`, cycle equivalence), feasibility pruning (`feasibility_pruning`), exact dominance (Lemma 1 `\label{lemma:dominate}`, `dominate_sound`), and unreachable-node enrichment (`enriched_dominate_sound` under `PathLowerBound`, plus non-metric counterexample `nonMetric_enrichment_blocks_optimal`).
- **`Papers/arxiv_2607_15837/BidirectionalLabeling.lean`**: Bidirectional label merging (`CanMerge`, `mergeLabels`, merged travel time / critical time / reduced cost identities) and Theorem 2 in both strict (`bidirectional_search_complete_of_pos` for positive travel times) and non-strict (`bidirectional_search_complete_le` for general nonnegative travel times) forms, together with `bidir_strict_lt_unsound_of_zero_edge` and `singleton_cannot_merge`.
- **`Papers/arxiv_2607_15837/PricingExamples.lean`**: Worked Examples 2–4 on the 5-node instance: Example 2 (`\label{ex:labeling}`, extension, feasibility pruning, and cycle completion), Example 3 (`\label{ex:dominance}`, non-dominance vs. zero-dual dominance), and Example 4 (`\label{ex:bidir}` and Figure 2 `\label{fig:merge}`, bidirectional generation, merge into `C₁`, and global pricing optimality).
- **`Papers/arxiv_2607_15837/Relaxation.lean`**: Non-elementary cycle `ng`-path relaxation: Baldacci–Mingozzi–Roberti `ng`-walk transition (`IsNgValidWalk`), counterexample to the literal entry rule (`exists_counterexample_literal_ng_entry_rule`), subcycle detection, monotonic neighborhood expansion with strict potential increase, bidirectional `ng` merge compatibility, Lagrangian lower bounds (`lagrangianLowerBound_le_mp_obj_of_relaxation`, `ceil_lagrangianLowerBound_le_card_of_isCyclePartition`), and the greedy pricing heuristic.
- **`Papers/arxiv_2607_15837/TriangleInequality.lean`**: Per-node triangle inequality (`SatisfiesTriangleIneqAt`, `trieqNodes`), node removal preserving length feasibility, counterexample (`exists_counterexample_lemma_triEq`) and sharp repairs (`exists_isPricingOptimal_notMem_of_trieq`, `exists_isPricingOptimal_notMem_of_trieq_nonneg`) for Lemma 2, preemptive pruning (`no_feasible_completion_of_preemptive_pruning`) with sharpness witnesses, mixed set-covering/set-partitioning LP duality, and post-processing deduplication (`recoverCyclePartition_of_mixedCoverPartPrimalFeasible`).
- **`Papers/arxiv_2607_15837/CuttingPlanes.lean`**: Subset row cuts (`src_valid_of_isCyclePartition`, `src_valid_of_isSPBinaryFeasible`, fractional violation witness, literal Eq. 4 counterexample `exists_counterexample_literal_eq4_src`, raw SRC dominance counterexample `exists_counterexample_raw_src_dominance`, Jepsen and modular-remainder dominance repairs `src_dominate_sound_jepsen` / `src_dominate_sound_of_mod_le`), clique cuts (`cliqueCut_valid_of_isCyclePartition`, 4-cycle fractional violation), cut lifting, cut inheritance, and cut-strengthened LP duality.
- **`Papers/arxiv_2607_15837/SafeDualBounds.lean`**: Approximate dual feasibility and unsafe bound counterexample (`exists_unsafe_approx_dual_exceeds_opt`), integer dual scaling and repair algorithm (`dualRepair`, `dualRepair_sound`, `safe_dual_bound_of_intPricing`), covering-dual clamping, cut-dual zeroing counterexample (`exists_counterexample_cut_dual_zeroing`), and ceiling-scaled integer cut-dual repair (`safe_cut_dual_bound_of_intPricing`).
- **`Papers/arxiv_2607_15837/Branching.lean`**: Implicit edge and node-pair variables, binary partitioning of cycle partitions under edge branching (`edgeBranch_partition_binary`) and Ryan–Foster branching (`rfBranch_partition_binary`), fractional pair existence (`exists_fractional_pair_of_distinct_nodes`), and critical-time symmetry breaking (`symmetryBreaking_partition`, `skip_pricing_of_fixed_edge`, `skip_pricing_of_rf_must`).
- **`Papers/arxiv_2607_15837/RyanFosterPricing.lean`**: Ryan–Foster label must/cannot resources, counterexample to omitting `{s}` in bidirectional merging (`exists_counterexample_rf_merge_missing_start`) and repaired merge characterization (`canMergeRF_iff_respectsRFBranch`), plus counterexample to literal Ryan–Foster dominance (`exists_counterexample_rf_dominance_unsound`) and repaired dominance soundness (`soundRFDominates_sound`).
- **`Papers/arxiv_2607_15837/BranchAndPrice.lean`**: Smoothed dual stabilization (`smoothedDual`), column-generation loop (`alg:cg-loop`) fathoming and safe integer Lagrangian bounds, early branching (`early_branching_no_bound_improvement`), root RMP feasibility via singletons, Farkas pricing (`rmp_infeasible_iff_exists_isFarkasRay`, `farkas_pricing_proves_subproblem_infeasible`), heuristic dominance counterexample (`exists_counterexample_heuristic_dominance`), and failure of the round-up property on a 6-node metric instance (`exists_counterexample_roundUp_property`).

### Supporting `PaperLib` Modules

To prove Theorem 1 from first principles without external axioms, four reusable complexity-theory modules were added under `PaperLib/Computability/Complexity/`:

- `PaperLib/Computability/Complexity/DirectedHamiltonian.lean`
- `PaperLib/Computability/Complexity/DirectedHamiltonian/Construction.lean`
- `PaperLib/Computability/Complexity/DirectedHamiltonianReduction.lean`
- `PaperLib/Computability/Complexity/HamiltonianCycle.lean`

These establish the polynomial-time many-one reduction chain `3-SAT ≤_p Directed Hamiltonian Cycle ≤_p Undirected Hamiltonian Cycle`, yielding strong NP-completeness of undirected Hamiltonian Cycle under standard Lean axioms.

## Formalization Notes

Every item below records a localized repairable discrepancy found in the compiled LaTeX source `main.tex` of `arXiv:2607.15837v1`, paired with both a formal counterexample and a sharp repaired theorem proved under standard Lean axioms inside `Papers.arxiv_2607_15837`.

1. **Unreachable-node visited-set enrichment without metricity (`main.tex:370–373`, `arXiv:2607.15837v1`)**:
   In Section 2.1.2, where travel times are permitted to be non-metric (`main.tex:194, 562`), a neighbor $u$ of the current endpoint $v(\ell)$ is declared unreachable when $t(\ell) + t_{v(\ell), u} > q(\ell)$ and added to the visited set. Without a path lower bound (such as metricity), an expensive direct edge $\{v(\ell), u\}$ can exceed the remaining critical time while a multi-hop path remains feasible. `Papers.arxiv_2607_15837.nonMetric_enrichment_blocks_optimal` (`Labeling.lean`) exhibits a 4-node counterexample; `direct_step_unreachable_infeasible`, `unreachable_notMem_feasible_suffix`, and `enriched_dominate_sound` establish exact soundness under `PathLowerBound G t`.
2. **Strict halfway threshold $t(\ell) < q(\ell)/2$ in bidirectional search with zero-time edges (`main.tex:387–388`, Theorem 2 `\label{lemma:merge}` at `main.tex:451–481`, `arXiv:2607.15837v1`)**:
   Because nonnegative travel times $t_{i,j} \ge 0$ are permitted (`main.tex:92, 188, 562`), zero-time edges can halt both sides at $t = q/2$ before they meet. `Papers.arxiv_2607_15837.bidir_strict_lt_unsound_of_zero_edge` (`BidirectionalLabeling.lean`) gives a $C_4$ counterexample. Two sharp versions of Theorem 2 are proved: `bidirectional_search_complete_of_pos` (strict `< q(ℓ)/2` under $t_{i,j} > 0$) and `bidirectional_search_complete_le` (non-strict `≤ q(ℓ)/2` for all $t_{i,j} \ge 0$), alongside `singleton_cannot_merge` for singleton loops.
3. **Literal `ng`-path entry rule fails to block closed subcycles (`main.tex:504, 519–523`, `arXiv:2607.15837v1`)**:
   Section 2.2 records a visit to $j$ only if $j \in \mathcal{N}(v)$ or $v \in \mathcal{N}(j)$, so entering a closed neighborhood $S$ from an external node $v \notin S$ fails to mark the entry vertex $j \in S$. `Papers.arxiv_2607_15837.exists_counterexample_literal_ng_entry_rule` (`Relaxation.lean`) demonstrates this on a 4-node graph. Under the standard Baldacci–Mingozzi–Roberti transition $M' = (M \cap \mathcal{N}(j)) \cup \{j\}$ (`IsNgValidWalk`), `not_isNgValidWalk_revisit_within` and `ngNeighborhoodPotential_lt_expand_of_isNgValidWalk` establish subcycle elimination and finite convergence.
4. **Singleton edge case in Lemma 2 (`\label{lemma:tri-eq}`, `main.tex:581–596`, `arXiv:2607.15837v1`)**:
   Lemma 2 allows arbitrary $\pi \in \mathbb{R}^V$ with $\pi_i = 0$ and feasible singleton cycles (`main.tex:298–299`). When $\pi_j < 0$ for every $j \ne i$, the singleton cycle $(i)$ is uniquely optimal and has no distinct neighbor to shortcut (`Papers.arxiv_2607_15837.exists_counterexample_lemma_triEq` in `TriangleInequality.lean`). `exists_isPricingOptimal_notMem_of_trieq` (assuming an optimal cycle of length $\ge 2$ or some $j \ne i$ with $\pi_j \ge 0$) and `exists_isPricingOptimal_notMem_of_trieq_nonneg` (for $|V| \ge 2$ and $\pi_j \ge 0$ for all $j \ne i$) provide the sharp repairs.
5. **Summation index typo in printed subset row cut Eq. 4 (`main.tex:620`, `arXiv:2607.15837v1`)**:
   Equation 4 prints $\sum_{i \in C} a_i^C$ instead of $\sum_{i \in R} a_i^C$, yielding $\lfloor |C|/k \rfloor$ regardless of $R$. `Papers.arxiv_2607_15837.exists_counterexample_literal_eq4_src` (`CuttingPlanes.lean`) exhibits a $K_4$ counterexample; `src_valid_of_isCyclePartition` and `src_valid_of_isSPBinaryFeasible` prove validity for $\sum_{i \in R} a_i^C = |R \cap C|$.
6. **Raw visit-count dominance condition for subset row cuts (`main.tex:634–636`, `arXiv:2607.15837v1`)**:
   Comparing raw counts $\rho_r(\ell) = |R_r \cap \mathscr{N}(\ell)|$ does not track the modular remainder mod $k_r$ governing Chvátal–Gomory penalty increments. `Papers.arxiv_2607_15837.exists_counterexample_raw_src_dominance` (`CuttingPlanes.lean`) gives a $K_4$ counterexample; `src_dominate_sound_jepsen` and `src_dominate_sound_of_mod_le` prove the Jepsen et al. (2008) and modular-remainder dominance repairs.
7. **Sign error in setting cut duals to zero during safe dual repair (`main.tex:746–748`, `arXiv:2607.15837v1`)**:
   Valid cutting planes $\sum_{C} \gamma_{r,C} \lambda_C \le \beta_r$ ($\gamma_{r,C} \ge 0$) enter the dual constraint as $\sum_{i \in C} \pi_i - \sum_r \gamma_{r,C} \mu_r \le 1$ with $\mu_r \ge 0$, so setting $\mu_r = 0$ can violate dual feasibility (`Papers.arxiv_2607_15837.exists_counterexample_cut_dual_zeroing` in `SafeDualBounds.lean`). Floor-scaling vertex duals while ceiling-scaling cut penalties preserves dual feasibility (`repairedCutPenalty`, `isIntCutMPDualFeasible_scaled_of_exact`, `safe_cut_dual_bound_of_intPricing`).
8. **Omitted start vertex $s$ in Ryan–Foster bidirectional merge (`main.tex:790`, `arXiv:2607.15837v1`)**:
   Because $s \notin \mathscr{N}(\ell_a) \cup \mathscr{N}(\ell_b)$ prior to cycle closure (`main.tex:285`), requiring $m(\ell_a) \cup m(\ell_b) \subseteq \mathscr{N}(\ell_a) \cup \mathscr{N}(\ell_b)$ rejects valid cycles whenever a visited node requires $s$ (`Papers.arxiv_2607_15837.exists_counterexample_rf_merge_missing_start` in `RyanFosterPricing.lean`). Including $\{s\}$ yields the exact equivalence `canMergeRF_iff_respectsRFBranch`.
9. **Literal Ryan–Foster dominance rule (`main.tex:789`, `arXiv:2607.15837v1`)**:
   Requiring only $m(\ell') \subseteq m(\ell)$ and $c(\ell') \subseteq c(\ell)$ in addition to Lemma 1 allows $\ell'$ to omit a vertex $u \in \mathscr{N}(\ell) \setminus \mathscr{N}(\ell')$ required in $M_w$ by a later suffix vertex $w$ (`Papers.arxiv_2607_15837.exists_counterexample_rf_dominance_unsound` in `RyanFosterPricing.lean`). Requiring that no vertex in $\mathscr{N}(\ell_b) \setminus \mathscr{N}(\ell_a)$ is required by any unvisited vertex $w \notin \mathscr{N}(\ell_b)$ (`SoundRFDominates`) restores exact dominance soundness (`soundRFDominates_sound`).

## Verification

Build and check the paper umbrella and supporting modules with:

```bash
lake build
lake exe runLinter --no-build
```
