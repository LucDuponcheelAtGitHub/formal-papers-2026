# Age of Information Optimization for Status Updates in Integrated Sensing and Communication Systems (`arXiv:2605.24714v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Age of Information Optimization for Status Updates in Integrated Sensing and Communication Systems*
- **Author(s)**: Marco Zanni, Mohamad Assaad, Touraj Soleymani
- **Copyright**: Copyright © 2026 Marco Zanni, Mohamad Assaad, Touraj Soleymani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24714 (`arXiv:2605.24714v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, lemmas, and algorithmic correctness/error bounds from Sections 2–4 and Appendices A–G of `Journal.tex` (`arXiv:2605.24714v1`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s. Specifically:

- **Single process-monitor MDP (Sections 2–3, Appendices A–G)**: the three-action ISAC model (`ISACAction`), standing ordering (`0 ≤ c₀ ≤ c₁ ≤ c₂`, `0 < λ₂ ≤ λ₀ ≤ λ₁ < 1`, `0 < γ < 1`), discounted infinite-horizon trajectory rollouts on `slotProb^⊗ℕ`, weighted supremum-norm Banach contraction (`WeightedSupFun`), invariant class `ℱ` (Lemmas 1–3), marginal increment bounds (Lemmas 4–8), action-difference monotonicity/antitonicity (Lemmas 9–10), the ordered two-threshold policy theorem (`sense → joint → comm` with monotone lower boundary `τ₁`, Theorem 1), discounted occupancy measure bound (Lemma 11), finite truncated MDP (`BellmanDuality`), pathwise coupling truncation error `γ^A / (1 - γ)²` (Theorem 2 of Section 3.3), and closed-form truncation criteria (eqs. (21)–(22)).
- **Multiple process-monitor RMAB (Section 4)**: the `N`-arm constrained RMAB, Lagrangian relaxation and duality lower bound, relaxed single-arm contraction and subsidy sensitivity (`|V(s, W) - V(s, W')| ≤ |W - W'| / (1 - γ)`), sufficient indexability condition `γ ≤ 1 / (1 + λ₁)` (Theorem 3 of Section 4.2), Whittle index definition and Bellman equation, bisection convergence (Algorithm 1), online activation-feasible ranking rule (Algorithm 2), rowwise boundary interpolation and one-step Bellman update (Algorithm 3), approximation error bound (Theorem 4 of Section 4.4), and discrete curvature bound (Remark eq. (32)).
- **Numerical Section 5 scope**: The Section 5.1/Table 1 and Section 5.2 parameter configurations (`sec51Params`, `sec52Class1Params`, `sec52Class2Params`) are formalized and verified to satisfy all theorem hypotheses (`sec51Params_threshold_structure`, `sec51_normalized_ceil_log_eq`, `sec51_truncationError_le`, `sec52TwoArmSystem_indexable_and_feasible`). Empirical Monte Carlo curves, value/policy heatmaps, and CPU timing tables (Figures 2–5, Tables 2–3) are outside the mathematical theorem scope.

## Module & Section Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Assumption 1, Sec. 3.1 (eq. (6)), Sec. 5 params | [Model.lean](Papers/arxiv_2605_24714/Model.lean) | `ISACAction`, `ISACParams`, `IsOrderedISAC`, `IsAdmissibleGamma`, `ReachableState`, `stepState`, `stageCost`, `sec51Params`, `sec52Class1Params`, `sec52Class2Params` |
| Sec. 2.3 (eq. (4)), i.i.d. rollouts & Bellman recursion | [DiscountedMDP.lean](Papers/arxiv_2605_24714/DiscountedMDP.lean) | `slotProb`, `unitIntervalProb`, `CausalPolicy`, `StationaryPolicy`, `rolloutState`, `expectedStepCost`, `expectedDiscountedCost`, `stationaryExpectedCost_eq_bellman` |
| Sec. 3.2 contraction, optimality, Lemmas 1–3 | [BellmanOperators.lean](Papers/arxiv_2605_24714/BellmanOperators.lean) | `aoiWeight`, `bellmanFun`, `bellmanWeightedOp`, `optVal`, `optQ`, `optPolicy`, `optPolicy_isOptimal`, `InClassF`, `bellmanFun_isCoordNondecreasing`, `bellmanFun_isRowwiseDiscretelyConcave`, `optVal_inClassF` |
| Sec. 3.2.1, eq. (16), Lemmas 4–8 (Appendices A–E) | [MarginalIncrements.lean](Papers/arxiv_2605_24714/MarginalIncrements.lean) | `horizIncA`, `diagIncB`, `vertIncC`, `optVal_horizontal_lower_bound`, `optVal_local_upper_bound`, `optQ_diagonal_le`, `diagIncB_eq_recursion`, `diagIncB_sub_horizIncA_le`, `vertIncC_le_diagIncB` |
| Sec. 3.2.2–3.2.3, Lemmas 9–10, Theorem 1 | [ThresholdStructure.lean](Papers/arxiv_2605_24714/ThresholdStructure.lean) | `delta01`, `delta02`, `delta21`, `deltas_nondecreasing_am`, `delta01_nonincreasing_ab`, `delta02_nonincreasing_ab`, `threshold1`, `threshold2`, `policy_threshold_structure`, `sec51Params_threshold_structure` |
| Sec. 3.3, Lemma 11, Theorem 2, Table 1 witness | [StateTruncation.lean](Papers/arxiv_2605_24714/StateTruncation.lean) | `TruncatedState`, `clipState`, `truncKernel`, `truncOptVal`, `discountedOccupancy`, `outerRegionOccupancy_le`, `truncationError_le`, `truncationError_le_of_ceil_log`, `sec51_normalized_ceil_log_eq` |
| Sec. 4, Theorem 3 (indexability), Algs. 1–3, Theorem 4 (approximation error), Remark eq. (32) | [MultiSourceWhittle.lean](Papers/arxiv_2605_24714/MultiSourceWhittle.lean) | `RelaxedAction`, `MultiSourceSystem`, `SatisfiesActivationConstraint`, `lagrangianRelaxedCost`, `relaxedOptVal`, `activeIdleDiff`, `passiveSet`, `IsWhittleIndexable`, `whittleIndexable_of_gamma_le`, `whittleIndex`, `whittleIndex_eq_bellman`, `whittleBisection_error_le`, `whittleOnlinePolicy_satisfiesActivationConstraint`, `approxWhittle_error_bound`, `approxWhittle_curvature_bound`, `sec52TwoArmSystem_indexable_and_feasible` |
| Umbrella re-export | [`Papers.arxiv_2605_24714`](Papers/arxiv_2605_24714/) | Publicly imports all seven modules |
