# Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems Management

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework and theoretical properties in Daniel Mastropietro and Vyacheslav Kungurtsev, *"Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems Management"* (`arXiv:2603.04734v2`; compiled source `main_withbib.tex`).

## Formalization Notes

All items below refer strictly to the compiled text of Daniel Mastropietro and Vyacheslav Kungurtsev, *"Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems Management"* (`arXiv:2603.04734v2`; `main_withbib.tex`). Every discrepancy is accompanied by a formal Lean counterexample or disambiguation on canonical mathematical objects satisfying the paper's assumptions and a formalized repair where applicable.

### 1. Sub-interval endpoint ordering in Section 4.1 (`main_withbib.tex`, lines 338–340)

- **Source location**: Section 4.1, Step 2 (`main_withbib.tex`, lines 338–340).
- **Note**: Having partitioned $\mathcal{C} := (-\infty, -3.0)$ into $I_1 := [-9.0, -3.0)$ and $I_2 := (-\infty, -9.0)$ with $\Delta := (\log_{10}(9.0) - \log_{10}(3.0))/5$, line 340 writes
  $$\mathcal{C}_k := [-9.0 \times 10^{-(6-k)\Delta}, -9.0 \times 10^{-(5-k)\Delta}) \quad (k = 1, \dots, 5), \qquad \mathcal{C}_6 := (-\infty, -9.0).$$
  Because $-(6-k)\Delta < -(5-k)\Delta$ and $10^x$ is strictly increasing, we have $9.0 \times 10^{-(6-k)\Delta} < 9.0 \times 10^{-(5-k)\Delta}$. Multiplying by $-1$ reverses the inequality: $-9.0 \times 10^{-(5-k)\Delta} < -9.0 \times 10^{-(6-k)\Delta}$. Consequently, every literal bin $\mathcal{C}_1, \dots, \mathcal{C}_5$ has its left endpoint strictly greater than its right endpoint (for instance, $\mathcal{C}_1 = [-3.0, -3.737) = \emptyset$), so $\mathcal{C}_k = \emptyset$ for all $k = 1, \dots, 5$. While $\mathcal{C}_1, \dots, \mathcal{C}_5$ are thereby vacuously disjoint from $\mathcal{C}_6$, the union $\bigcup_{k=1}^6 \mathcal{C}_k$ collapses to $\mathcal{C}_6 = (-\infty, -9.0)$ and leaves the entire sub-interval $I_1 = [-9.0, -3.0)$ uncovered.
- **Lean formalization** (`Papers/arxiv_2603_04734/FlemingViotRegeneration.lean`):
  - `paperLiteralSubInterval_eq_empty`: proves `paperLiteralSubInterval k = ∅` for all `k.1 < 5`.
  - `iUnion_paperLiteralSubInterval_eq`: proves `(⋃ k : Fin 6, paperLiteralSubInterval k) = Set.Iio (-9)`.
  - `neg_four_mem_rareSetExp` and `neg_four_notMem_iUnion_paperLiteral`: proves `-4 ∈ (-∞, -3)` yet `-4 ∉ ⋃ k : Fin 6, paperLiteralSubInterval k`.
- **Formalized repair**: Swapping the two endpoints of each bin — equivalently $\mathcal{C}_k := [-3.0 \times 10^{k\Delta}, -3.0 \times 10^{(k-1)\Delta})$ (`correctedSubInterval`, proved equal to the swapped-endpoint v2 formula in `correctedSubInterval_eq_swapped_paperLiteral`, matching Figures 1–2) — yields a pairwise disjoint partition of $(-\infty, -3)$ (`correctedSubInterval_pairwiseDisjoint`, `iUnion_correctedSubInterval_eq`).

### 2. Constraint matrix column count in Section 4.2 (`637,684` vs. `673,684`)

- **Source location**: Section 4.2 (`main_withbib.tex`, lines 354–355).
- **Note**: Line 354 states that the $5$-stage, $20$-branch scenario-tree optimization problem has $V = 168{,}421$ nodes and $4V = 673{,}684$ binary variables (one $4$-vector $\mathbf{x}_n \in \{0, 1\}^4$ per tree node $n$). Line 355 then states that the constraints are represented by a sparse matrix with $637{,}684$ columns, transposing the digits `73` and `37`.
- **Lean formalization** (`Papers/arxiv_2603_04734/ScenarioTreeOptimization.lean`):
  - `paper_tree_card`: `Fintype.card (TreeNode 5 20) = 168421`.
  - `paper_tree_variable_count`: proves `4 * Fintype.card (TreeNode 5 20) = 673684 ∧ 4 * Fintype.card (TreeNode 5 20) ≠ 637684`.
- **Clarification**: The constraint matrix associated with the $4V$ decision variables has `673,684` columns.

### 3. AR(2) noise independence wording in Section 4.1 (`ε_h` vs. `Z_h`)

- **Source location**: Section 4.1 (`\label{sec:scenario_generation}`, `main_withbib.tex`, line 313).
- **Note**: The stationary AR(2) equation is written as
  $$Z_h = 0.90\, Z_{h-1} + 0.05\, Z_{h-2} + \epsilon_h,$$
  where $\epsilon_h$ is described as *"a zero-mean Gaussian random process with unit variance, independent of $Z_h$."* In a causal stationary AR(2) process, the innovation $\epsilon_h$ contributes directly with coefficient $1$ to $Z_h$ ($Z_h = \sum_{j=0}^\infty h_j \epsilon_{h-j}$ with $h_0 = 1$), so $\mathrm{Cov}(Z_h, \epsilon_h) = \mathrm{Var}(\epsilon_h) = 1 \neq 0$, meaning $\epsilon_h$ cannot be independent of the contemporaneous value $Z_h$.
- **Lean formalization** (`Papers/arxiv_2603_04734/ScenarioTreeOptimization.lean`):
  - `cov_ar2WindDiffProcess_innovation`: constructs the genuine stationary causal Gaussian AR(2) process `ar2WindDiffProcess` satisfying `Z_t = 0.90 Z_{t-1} + 0.05 Z_{t-2} + ε_t` almost surely (`ar2WindDiffProcess_recurrence_ae`) with unit-variance i.i.d. standard Gaussian innovations, and proves `cov[ar2WindDiffProcess t, fun ω ↦ ω t; stdGaussianSeqMeasure] = 1`.
- **Clarification**: The innovation $\epsilon_h$ is independent of the past history $\{Z_s : s < h\}$ (in particular of $(Z_{h-1}, Z_{h-2})$), proved in `ar2Innovation_indepFun_past`.

### 4. Table 1 row 3 vs. row 5 unsatisfied demand percentages in Section 4.4

- **Source location**: Section 4.4 (`\label{tab:results}`, `main_withbib.tex`, Table 1, lines 490–541, and observation 3, line 429).
- **Note**: For $n = 100$ realizations with constant stage demand $D_h = 6\text{ GW}$ (so total demand per realization is identical across all $n = 100$ realizations), Table 1 reports for the Benchmark (`BM`) strategy:
  - at $q = 5\%$ ($n_r = 19$ rare realizations): row 2 (`% Realizations with some unsatisfied demand`) $= 6.0\%$, row 4 (`% Rare realizations with some unsatisfied demand`) $= 31.6\%$, row 3 (`% Unsatisfied power demand in all realizations`) $= 23.7\%$, and row 5 (`% Unsatisfied power demand in rare realizations`) $= 24.6\%$;
  - at $q = 10\%$ ($n_r = 36$ rare realizations): row 2 $= 13.0\%$, row 4 $= 36.1\%$, row 3 $= 30.4\%$, and row 5 $= 30.6\%$.

  Rows 2 and 4 uniquely force the integer counts of unsatisfied realizations to satisfy $k_{\mathrm{all}} = k_{\mathrm{rare}}$ ($6$ at $q = 5\%$ since $6/100 = 6.0\%$ and $6/19 \approx 31.58\%$; $13$ at $q = 10\%$ since $13/100 = 13.0\%$ and $13/36 \approx 36.11\%$), so **no normal realization experiences unsatisfied demand**. Consequently, if rows 3 and 5 denote the percentage of total demand unsatisfied across *all* $n = 100$ realizations (respectively *all* $n_r$ rare realizations), they share the exact same numerator $\sum_i \mathrm{unsat}_i$ and satisfy $\mathrm{row}_3 = (n_r / n)\,\mathrm{row}_5$, yielding $\approx 4.7\%$ at $q = 5\%$ and $\approx 11.0\%$ at $q = 10\%$ rather than `23.7%` and `30.4%`. (The near-equality `row 3 ≈ row 5` noted on line 429 instead matches averaging the per-realization shortfall ratio conditioned on the subset of realizations—or rare realizations—having strictly positive shortfall, i.e., $k_{\mathrm{all}} = k_{\mathrm{rare}}$.)
- **Lean formalization** (`Papers/arxiv_2603_04734/EvaluationAndWitness.lean`):
  - `table1_q5_unique_counts` and `table1_q10_unique_counts`: prove `k_all = k_rare` ($= 6$ and $= 13$, respectively) uniquely from rows 2 and 4.
  - `table1_unconditional_ratio_of_no_normal_shortfall`: proves the exact identity `evalUnsatisfiedDemandRatio unsat (fun _ ↦ D_tot) = (n_r / n) * evalRareUnsatisfiedDemandRatio isRare unsat (fun _ ↦ D_tot)` whenever normal realizations have zero shortfall and `D_tot > 0`.
  - `table1_discrepancy`: proves that under those exact conditions, the reported `(row 3, row 5)` pairs `(23.7%, 24.6%)` at $n_r = 19$ and `(30.4%, 30.6%)` at $n_r = 36$ cannot both hold simultaneously.
- **Clarification**: Either the denominator in rows 3 and 5 restricts to realizations exhibiting unsatisfied demand (making rows 3 and 5 equal since $k_{\mathrm{all}} = k_{\mathrm{rare}}$), or the unconditional row 3 percentage over all $100$ realizations scales by $n_r / 100$.

## Source & Attribution

- **Title**: *Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems Management*
- **Author(s)**: Daniel Mastropietro, Vyacheslav Kungurtsev
- **Copyright**: Copyright © 2026 Daniel Mastropietro, Vyacheslav Kungurtsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04734 (`arXiv:2603.04734v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, structural equivalences, regenerative occupation identities, Fleming-Viot particle kernel properties, scenario-tree combinatorics and concentration bounds, stationary Gaussian AR(2) properties, evaluation metrics, counterexamples, and concrete witnesses are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

The formalization covers the mathematical models and analytical claims across Sections 2–4 of the preprint. The following empirical and external background components are outside the scope of formal proof:

1. **Empirical MILP execution and synthetic simulation runs**: solving the `673,684`-variable mixed-integer linear program numerically with Python `scipy.optimize.milp` and generating the specific `n = 100` Monte Carlo trajectories underlying Table 1 and Figure 3 (the repository instead formalizes the MILP decision space, evaluation formulas, exact count/metric consistency theorems, and a concrete 5-stage Benchmark vs. Biased witness).
2. **Background Fleming-Viot QSD convergence**: Section 3 cites Asselah–Ferrari–Groisman (`[AFG]`) and Mastropietro–Ayesta–Jonckheere–Majewski (`[mastropietro2025questa]`) as motivation for continuous-time quasi-stationary convergence as `N → ∞`; here we formalize the regenerative characterization (Eq. (5)), the finite-particle asynchronous single-particle discrete-time Fleming-Viot transition kernel (`fvStepKernel`), its unconditional survival invariance and exact transition law, and the rare-change sampling law.

## Module Structure

- `Papers/arxiv_2603_04734.lean` — Umbrella module re-exporting all four formalization modules.
- `Papers/arxiv_2603_04734/ProblemFormulation.lean` — Section 2:
  - Coal plant discrete states (`CoalState`), one-hot indicators, transition relation (`CanStep`), valid trajectories (`IsValidCoalTrajectory`), and equivalence with the linear binary/single-state/temporal constraints of Eq. (1d)–(1i) (`isFeasiblePlan_iff_exists_isValidCoalTrajectory`).
  - Preemptive startup and shutdown lead-time lemmas (`operating_succ_implies_starting_or_operating`, `idle_succ_implies_idle_or_stopping`).
  - Dispatch power (`coalPower`), stage cost Eq. (2) (`stageCost`), non-anticipativity (`IsNonAnticipative`), joint chance constraint (`SatisfiesChanceConstraint`, bridged to `ChanceConstrained.IsMeasureJCCFeasible`), and stochastic feasibility (`IsStochasticFeasiblePolicy`).
  - Capacity necessity/sufficiency and preemptive-startup necessity theorems, plus an explicit 5-stage filtered probability space witness on `Fin 5 → Bool` (`witnessPolicy_isStochasticFeasible`).
- `Papers/arxiv_2603_04734/FlemingViotRegeneration.lean` — Sections 3 and 4.1 (`\label{sec:scenario_generation}`, steps 1–3):
  - Continuous-time regenerative occupation times (`occupationTime`, `cycleOccupation`), sandwich bounds, almost-sure and expected long-run limits (`ae_tendsto_occupationTime_div`, `tendsto_integral_occupationTime_div`), and the regenerative stationary probability formula Eq. (5) (`\label{equ:proba_stationary}`, `stationaryProb_eq_expectedCycleOccupation_div`, `stationaryProb_eq_expectedCycleOccupation_div_of_stationary_marginal`).
  - Asynchronous single-particle discrete-time `(N + 1)`-particle Fleming-Viot kernel (`fvSingleProposalKernel`, `fvRestartAtKernel`, `fvSingleStepKernel`, `fvStepKernel`), exact survival invariance (`fvStepKernel_surviving_ae`, `prob_all_surviving_eq_one_fvStepKernel`), and explicit single-step transition formula (`fvSingleStepKernel_apply_of_all_surviving`).
  - Experimental absorption set `[-2, +∞)`, rare set `(-∞, -3)`, literal v2 vs. endpoint-swapped logarithmic sub-interval partition (`paperLiteralSubInterval`, `paperLiteralSubInterval_eq_empty`, `correctedSubInterval`, `correctedSubInterval_eq_swapped_paperLiteral`), uniform and tail exponential branch laws (`subIntervalLaw`, `tailExponentialLaw`), and the normalized mixture sampling law (`rareChangeLaw`), plus non-vacuity witnesses for all three constructions.
- `Papers/arxiv_2603_04734/ScenarioTreeOptimization.lean` — Sections 3, 4.1, and 4.2:
  - Scenario tree combinatorics (`TreeNode`, `Scenario`, `treeFiltration`), exact cardinalities (`card_treeNode`, `card_treeNode_mul_one_sub`, `card_scenario`), and the `H = 5, B = 20` instance counts (`V = 168421`, `S = 160000`, `4V = 673684`).
  - Eq. (3)–(4) hard-constrained scenario-tree reformulation (`IsTreeFeasible`, `tree_operational_iff_forall_scenario`, `treeEmpiricalCost_eq_saaIndexedObjective`, `treeEmpiricalCost_eq_expectedTotalCost`, `isStochasticFeasiblePolicy_of_isTreeFeasible`) and finite-sample concentration guarantees (`iid_all_scenarios_satisfy_le_exp`, `iid_finite_policy_class_chance_guarantee`).
  - Stationary causal Gaussian AR(2) wind-power difference process `Z_t = 0.90 Z_{t-1} + 0.05 Z_{t-2} + ε_t` (`ar2Companion`, `isExpStableMatrix_ar2Companion`, `ar2TransferCoeff`, `tsum_ar2TransferCoeff`, `ar2WindDiffProcess_recurrence_ae`, `ar2Innovation_indepFun_past`, `cov_ar2WindDiffProcess_innovation`).
- `Papers/arxiv_2603_04734/EvaluationAndWitness.lean` — Sections 4.1, 4.3, and 4.4:
  - Node-dependent 50/50 branch-splitting wind trees (`treeWindOfIncrements`, `splitBranchTree`, `rareIncrement_ae_mem_rareSetExp`), Eq. (6) mixture realization model (`realizedWind`, `IsRareRealization`, `prob_isRareRealization_bernoulli`), and greedy closest-scenario tree tracking (`trackedNode`, `trackedScenario`, `trackedNode_optimal_step`, `trackedPlan_isFeasiblePlan`).
  - Realized dispatch and Table 1 evaluation metrics (`realizedDispatchPower`, `evalAvgCost`, `evalFracUnsatisfied`, `evalUnsatisfiedDemandRatio`, `evalRareFracUnsatisfied`, `evalRareUnsatisfiedDemandRatio`), Table 1 uniqueness/consistency theorems (`table1_q5_unique_counts`, `table1_q10_unique_counts`, `table1_discrepancy`), and an explicit 5-stage Benchmark vs. Biased witness (`bm_fails_on_rare`, `biased_satisfies_both`, `bm_cheaper_than_biased_on_normal`).

## Verification

Build, lint, and verify module system and standard Lean axioms for the umbrella target using:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2603_04734'
```
