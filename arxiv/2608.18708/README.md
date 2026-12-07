# Modeling Network Congestion under Demand Uncertainty Using Wardrop Principles (`arXiv:2608.18708`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, single-level KKT and Big-$M$ MINLP reformulations,
block-cut graph-partitioning strengthenings, latency/cost/uncertainty models, and worked network
examples from `arXiv:2608.18708`.

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing
`arXiv:2608.18708` (*"Modeling Network Congestion under Demand Uncertainty Using Wardrop
Principles"*, Yasmine Beck, Francesca Giancola, Ivana Ljubić, and Sara Mattia, 2026-08-19,
unversioned archive metadata), together with two minor typographical/convention notes on worked
examples. None of these items affect the main reformulation, existence, bound-tightening, or
cycle-elimination results of the paper.

---

### 1. Note

#### 1.1 Unreachable Directed Circulations in `lem:fix-vars-unreachable` (`tightening.tex:210-226`, `arXiv:2608.18708`)

- **Source statement**: For an arbitrary demand `d ∈ 𝒰` and origin `s ∈ S`, let `V_s` denote the
  set of vertices reachable from `s` by a directed path in `G`. Lemma `\label{lem:fix-vars-unreachable}`
  states that for any nonnegative `(f, x) ≥ 0` satisfying only the flow-aggregation equation
  `eq:comflow-to-flow` and flow conservation `eq:flow-conservation`, one has `x^s_a = 0` for every
  arc `a = (i, j) ∈ A` with `i ∉ V_s`.
- **Observation**: Because flow conservation at `v ∉ V_s` requires only zero net excess
  (`outFlow - inFlow = 0`), a directed cycle contained entirely inside `V \ V_s` can carry a
  strictly positive circulation in `x^s` while still satisfying `(f, x) ≥ 0`,
  `eq:comflow-to-flow`, and `eq:flow-conservation`.
- **Compiling counterexample**: `Papers.arxiv_2608_18708.counterexample_lem_fix_vars_unreachable`
  (`Papers/arxiv_2608_18708/CycleElimination.lean`) exhibits a `4`-vertex network (`0 → 1` together
  with an unreachable `2`-cycle `2 ↔ 3`) satisfying all four standing assumptions
  (`IsCommodityConnected`, `HasUncertaintyAssumptions`, `HasContinuousLatency`, `HasRegularCosts`),
  a demand `d ∈ 𝒰`, and a nonnegative feasible flow `(f, x)` with `2 ∉ V_0` and `x^0_{(2,3)} = 1`.
- **Formalized statements**:
  - `Papers.arxiv_2608_18708.fix_comFlow_unreachable_incoming` (`Tightening.lean`) proves without
    extra hypotheses that `x^s_a = 0` holds for every arc `a = (i, j)` entering `V_s` from `V \ V_s`
    (`i ∉ V_s`, `j ∈ V_s`).
  - `Papers.arxiv_2608_18708.fix_comFlow_unreachable_of_isAcyclic` and
    `Papers.arxiv_2608_18708.fix_comFlow_unreachable_of_minlp` (`Tightening.lean`) prove the full
    conclusion `x^s_a = 0` for all `a = (i, j)` with `i ∉ V_s` whenever `x^s` is acyclic — in
    particular, unconditionally for every UE/SO equilibrium and every feasible UE or SO Big-$M$
    MINLP solution under `HasRegularCosts`.

#### 1.2 Unconstrained Binary Indicators at Zero Reduced Cost in `cor:fix-vars-outside-blocks-path` (`tightening.tex:181-203`) and `cor:fix-vars-unreachable` (`tightening.tex:233-242`, `arXiv:2608.18708`)

- **Source statements**: Corollary `\label{cor:fix-vars-outside-blocks-path}` asserts that every
  optimal solution `(d, f, x, τ, y)` to the UE or SO Big-$M$ MINLP satisfies both `x^s_a = 0` and
  `y^s_a = 0` for all `a ∉ A_{\mathcal{B}_s}`. Similarly, Corollary `\label{cor:fix-vars-unreachable}`
  asserts that every feasible solution `(d, f, x, τ, y)` satisfies `y^s_a = 0` for all `a = (i, j)`
  with `i ∉ V_s`.
- **Observation**: While `x^s_a = 0` holds for every feasible (and hence every optimal) UE or SO
  MINLP solution on those arcs, the binary indicator `y^s_a ∈ {0, 1}` does not appear in the
  upper-level objective `L(f)` and enters the MINLP constraints only through
  `0 ≤ r^s_a ≤ M^s_a (1 - y^s_a)` and `0 ≤ x^s_a ≤ N^s_a y^s_a`. Whenever the KKT reduced cost
  `r^s_a` equals `0` on an unused arc `a` (for instance, along a zero-flow branch whose dual
  potentials match travel cost at zero flow), setting `y^s_a = 1` satisfies
  `0 ≤ 0 ≤ M^s_a (1 - 1)` and `0 ≤ N^s_a · 1`, yielding a feasible and optimal MINLP solution with
  `y^s_a = 1`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2608_18708.counterexample_fix_y_outside_blocks_path`
    (`Papers/arxiv_2608_18708/CycleElimination.lean`): on the `3`-vertex directed path `0 → 1 → 2`
    with commodity `(0, 1)` and unit costs, satisfying all four standing assumptions and using the
    canonical bounds `ueBigM`/`soBigM` and `comFlowBound`, exhibits a tuple simultaneously optimal
    for both the UE and SO MINLPs with `(1, 2) ∉ A_{\mathcal{B}_0}` and `y^0_{(1,2)} = 1`.
  - `Papers.arxiv_2608_18708.counterexample_fix_y_unreachable`
    (`Papers/arxiv_2608_18708/CycleElimination.lean`): on a `4`-vertex network satisfying all four
    standing assumptions under `ueBigM`/`soBigM` and `comFlowBound`, exhibits a tuple simultaneously
    optimal for both the UE and SO MINLPs with `i ∉ V_s` and `y^s_a = 1`.
- **Formalized statements**: `Papers.arxiv_2608_18708.fix_comFlow_outside_blocks_path` and
  `Papers.arxiv_2608_18708.fix_comFlow_unreachable_of_minlp` (`Tightening.lean`) prove
  `x^s_a = 0` for all feasible MINLP solutions, and
  `Papers.arxiv_2608_18708.zeroOutsideBlocks_preserves_ueMinlpOptimal`,
  `Papers.arxiv_2608_18708.zeroOutsideBlocks_preserves_soMinlpOptimal`,
  `Papers.arxiv_2608_18708.zeroUnreachable_preserves_ueMinlpOptimal`, and
  `Papers.arxiv_2608_18708.zeroUnreachable_preserves_soMinlpOptimal` (`Tightening.lean`) prove the
  intended preprocessing property: fixing `y^s_a = 0` (along with `x^s_a = 0`) on all such arcs
  preserves both MINLP feasibility and upper-level optimality without cutting off any optimal flow
  value.

#### 1.3 Inscribed Ellipsoid Radius under Box Truncation in Section 5.3.2 Item `(ii)` (`modeling-details.tex:330-337`, `arXiv:2608.18708`)

- **Source statement**: Summarizing the comparison of `\ell_1` and `\ell_2` uncertainty balls from
  Li, Ding, and Floudas (2011), Section 5.3.2 states that (i) for `\rho = \Gamma`,
  `\mathcal{U}_{\text{ellipsoid}}` is the smallest ellipsoid containing `\mathcal{U}_{\text{budget}}`,
  and (ii) for `\rho = \Gamma / \sqrt{|K|}`, `\mathcal{U}_{\text{ellipsoid}}` is contained in
  `\mathcal{U}_{\text{budget}}` (`\Gamma \in \{0, \ldots, |K|\}`).
- **Observation**: Because `\mathcal{U}_{\text{budget}}` (`eq:budget-uncertainty`,
  `modeling-details.tex:291-293`) intersects the `\ell_1` ball `\sum_{k \in K} |z_k| \le \Gamma`
  with the unit hypercube `z_k \in [-1, 1]`, the inclusion
  `\mathcal{U}_{\text{ellipsoid}}(\Gamma / \sqrt{|K|}) \subseteq \mathcal{U}_{\text{budget}}(\Gamma)`
  holds when `0 \le \Gamma \le \sqrt{|K|}`, whereas for `\sqrt{|K|} < \Gamma \le |K|` a coordinate-axis
  perturbation of length `\Gamma / \sqrt{|K|} > 1` satisfies `\|z\|_2 \le \rho` and
  `\sum_k |z_k| \le \Gamma` but exceeds `z_k \in [-1, 1]` (similarly, in Item `(i)` the containment
  `\mathcal{U}_{\text{budget}}(\Gamma) \subseteq \mathcal{U}_{\text{ellipsoid}}(\Gamma)` holds for
  all `\Gamma`, while its minimality applies to `0 \le \Gamma \le 1` since `\sqrt{\Gamma} < \Gamma`
  already contains `\mathcal{U}_{\text{budget}}(\Gamma)` for `\Gamma > 1`).
- **Compiling counterexample**:
  `Papers.arxiv_2608_18708.ellipsoidal_not_subset_budgetedUncertainty_of_gt_sqrt`
  (`Papers/arxiv_2608_18708/UncertaintySets.lean`) shows on `K = Fin 4` with `\Gamma = 3`
  (`\sqrt{|K|} = 2 < 3 \le 4`), `\bar{d}_k = 2`, `\delta_k = 1`, and `\rho = 3 / 2` (satisfying
  `0 < \delta_k \le \bar{d}_k` and `\rho \delta_k \le \bar{d}_k`) that `d = (7/2, 2, 2, 2)` via
  `z = (3/2, 0, 0, 0)` belongs to `\mathcal{U}_{\text{ellipsoid}}(\Gamma / \sqrt{|K|})` but not to
  `\mathcal{U}_{\text{budget}}(\Gamma)`.
- **Formalized statements**:
  `Papers.arxiv_2608_18708.ellipsoidalUncertainty_subset_budgetedUncertainty` and
  `Papers.arxiv_2608_18708.ellipsoidalUncertainty_min_subset_budgetedUncertainty`
  (`UncertaintySets.lean`) prove
  `\mathcal{U}_{\text{ellipsoid}}(\Gamma / \sqrt{|K|}) \subseteq \mathcal{U}_{\text{budget}}(\Gamma)`
  for `0 \le \Gamma \le \sqrt{|K|}` and
  `\mathcal{U}_{\text{ellipsoid}}(\min(1, \Gamma / \sqrt{|K|})) \subseteq \mathcal{U}_{\text{budget}}(\Gamma)`
  across all `0 \le \Gamma`.

#### 1.4 Radius Scaling in Ellipsoidal Demand Nonnegativity (`modeling-details.tex:348-350`, `arXiv:2608.18708`)

- **Source statement**: For `\mathcal{U}_{\text{ellipsoid}} = {d | d_k = \bar{d}_k + δ_k z_k, ‖z‖_2 ≤ ρ}`
  (`eq:ellipsoid-uncertainty`, `ρ > 0`), lines `348-350` state that assuming `δ_k ≤ \bar{d}_k` for
  all `k ∈ K` ensures that `\mathcal{U}_{\text{ellipsoid}}` satisfies Assumption `as:uncertainty-set`
  (in particular, `d ∈ ℝ^{|K|}_{≥ 0}`).
- **Observation**: Unlike the budgeted model where `z_k ∈ [-1, 1]` is enforced directly, the
  Euclidean ball `‖z‖_2 ≤ ρ` permits coordinate perturbations down to `z_k = -ρ`. When `ρ > 1` (for
  example under the paper's choices `ρ = Γ` or `ρ = √Γ` when `Γ > 1`), `δ_k ≤ \bar{d}_k` does not
  prevent `\bar{d}_k - ρ δ_k < 0`.
- **Compiling counterexample**: `Papers.arxiv_2608_18708.ellipsoidal_delta_le_dBar_not_nonneg`
  (`Papers/arxiv_2608_18708/UncertaintySets.lean`) shows on `K = Fin 2` with `\bar{d} = (1, 1)`,
  `δ = (1, 1)` (`0 ≤ δ_k ≤ \bar{d}_k`), and `ρ = 2` that `d = (-1, 1) ∈ \mathcal{U}_{\text{ellipsoid}}`
  via `z = (-2, 0)` has `d_0 = -1 < 0`.
- **Formalized statements**: `Papers.arxiv_2608_18708.mem_ellipsoidalUncertainty_nonneg_iff`
  (`UncertaintySets.lean`) proves that for `ρ ≥ 0` and `δ ≥ 0`, coordinatewise nonnegativity of
  `\mathcal{U}_{\text{ellipsoid}}` holds if and only if `∀ k, ρ * δ_k ≤ \bar{d}_k`, under which
  `Papers.arxiv_2608_18708.hasUncertaintyAssumptions_ellipsoidalUncertainty` establishes
  Assumption `as:uncertainty-set`.

---

### 2. Minor Formalization Notes

- **Typographical slip in Example `ex:cr-less-than-one` (`problem-statement.tex:288`, `arXiv:2608.18708`)**:
  Line `288` writes `L(f^{UE}) = 33.2` in prose (repeating `f_{a_1}^{UE} = 33.2`), whereas the
  displayed congestion ratio on line `298` uses the intended value
  `L(f^{UE}) = (33.2 + 16.8 + 16.8) / 20 = 3.34`, giving `CR = 3.34 / 3.58 ≈ 0.93 < 1`. In
  `Papers.arxiv_2608_18708.ex_cr_less_than_one` (`Examples.lean`), exact equilibrium existence and
  `congestionRatio crNetwork fUE fSO < 1` are proved using rigorous interval enclosures around the
  exact quartic roots.
- **Boundary positivity at zero flow in Example `ex:paradox` (`modeling-details.tex:221-246`, `arXiv:2608.18708`)**:
  Example `ex:paradox` (adapted from Cominetti et al., 2024, Example 3) uses linear travel costs
  `c_{(1,2)}(z) = z` and `c_{(2,3)}(z) = z`, which vanish at `z = 0` rather than taking strictly
  positive values `c_a(0) > 0` as written in `as:cont-cost` (`problem-statement.tex:162`). The
  Beckmann UE variational formulation (`eq:user-equi`) depends only on continuity and monotonicity of
  `c_a` on `[0, ∞)` and is formalized directly on `paradoxNetwork` in
  `Papers.arxiv_2608_18708.CongestionParadox`.

## Source & Attribution

- **Title**: *Modeling Network Congestion under Demand Uncertainty Using Wardrop Principles*
- **Author(s)**: Yasmine Beck, Francesca Giancola, Ivana Ljubić, Sara Mattia
- **Copyright**: Copyright © 2026 Yasmine Beck, Francesca Giancola, Ivana Ljubić, Sara Mattia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18708 (`arXiv:2608.18708v1`, dated 2026-08-19; unversioned archive metadata); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized sections**: Sections 2–5 of `arXiv:2608.18708` (`problem-statement.tex`,
  `formulations.tex`, `tightening.tex`, `modeling-details.tex`) together with all three mathematical
  TikZ network figures (`Tikz-figures/ex-CR_lower_than_1.tex`,
  `Tikz-figures/ex-articulation-nodes.tex`, `Tikz-figures/paradox.tex`).
- **Excluded empirical/narrative sections**: Sections 6–7 (`computational-results.tex`, reporting
  numerical experiments on benchmark transportation instances) and Section 8 (`conclusion.tex`,
  concluding prose summary) contain no mathematical definitions, propositions, or proofs and are
  outside the scope of this formalization.

## Mathematical Overview & Module Structure

All declarations reside in `namespace Papers.arxiv_2608_18708` and are exported through
`Papers/arxiv_2608_18708.lean`:

1. **`Basic.lean` — Network Carrier, Standing Assumptions, and Flow Conservation (Section 2)**
   - Defines `Arc` and `TrafficNetwork V` over `Digraph V`, encoding origin/destination sets
     `S, T`, commodity set `K ⊆ S × T`, demand uncertainty set `𝒰`, congestion measure `L`, and
     separable arc travel cost functions `c_a`.
   - Formalizes the four standing assumptions: commodity reachability `IsCommodityConnected`
     (`as:graph`), nonempty compact convex nonnegative uncertainty `HasUncertaintyAssumptions`
     (`as:uncertainty-set`), continuous nonnegative latency `HasContinuousLatency`
     (`as:latency-fun`), and positive convex nondecreasing `C^1` travel costs `HasRegularCosts`
     (`as:cont-cost`).
   - Bridges origin-aggregated flows `x^s` to `TauCeti.Assignment` (`toAssignment`, `outFlow`,
     `inFlow`, `netDemand`, `IsFeasibleFlow`).

2. **`Wardrop.lean` — Wardrop Equilibria, Congestion Ratio, KKT, and Big-$M$ MINLPs (Sections 2–3)**
   - Defines the Beckmann User Equilibrium objective `ueObjective` (`eq:user-equi`), System Optimum
     total-cost objective `soObjective` (`eq:system-opt`), equilibrium solution sets `ueFlowSet` and
     `soFlowSet`, worst-case upper-level optimality `IsUpperOptimal` (`eq:upper-level-problem`), and
     the congestion ratio `congestionRatio`.
   - Defines the UE and SO KKT systems (`IsUeKkt`, `IsSoKkt`) and single-level Big-$M$ MINLP
     formulations (`IsUeMinlp`, `IsSoMinlp`, `IsUeMinlpOptimal`, `IsSoMinlpOptimal`).

3. **`FlowBounds.lean` — Flow Feasibility, Acyclicity, and Bounded Equilibria (Section 3)**
   - Proves multi-commodity flow feasibility (`exists_feasibleFlow_of_isCommodityConnected`),
     path–cycle decomposition bounds for acyclic flows (`comFlow_le_sum_demand_of_isAcyclic`,
     `arcFlow_le_sum_demand_of_isAcyclic`), acyclicity of every optimal UE and SO flow under
     positive costs (`isAcyclic_of_isUserEquilibrium`, `isAcyclic_of_isSystemOptimum`), and
     Proposition `prop:existence-flow-bounds` (`exists_userEquilibrium_bounded`,
     `exists_systemOptimum_bounded`, `IsUserEquilibrium.arcFlow_le`,
     `IsSystemOptimum.arcFlow_le`).

4. **`Reformulations.lean`, `BigM.lean`, and `Existence.lean` — Single-Level Equivalences and Existence (Section 3)**
   - Proves convexity and first-order optimality inequalities for UE and SO objectives, KKT
     sufficiency and necessity via linear-programming strong duality, and potential shifting to
     nonnegative bounded multipliers (`mem_ueFlowSet_iff_exists_isUeKkt`,
     `mem_soFlowSet_iff_exists_isSoKkt`, Proposition `prop:bound-tau`).
   - Constructs uniform demand, cost, multiplier, and Big-$M$ bounds (`totalDemandBound`,
     `comFlowBound`, `ueTauBound`, `soTauBound`, `ueBigM`, `soBigM`) and proves exact equivalence
     between upper-level worst-case congestion and the Big-$M$ MINLP formulations
     (`isUpperOptimal_ue_iff_exists_isUeMinlpOptimal`,
     `isUpperOptimal_so_iff_exists_isSoMinlpOptimal`).
   - Proves compactness of the demand–equilibrium solution graph and Theorem `thm:existence-of-sols`
     (`exists_isUpperOptimal_ue`, `exists_isUpperOptimal_so`).

5. **`GraphPartitioning.lean`, `BlockCutPaths.lean`, `Tightening.lean`, and `CycleElimination.lean` — Block-Cut Preprocessing, Bound Tightening, and Valid Inequalities (Section 4)**
   - Connects the undirected projection `underlyingSimpleGraph` (`N.graph.toSimpleGraphInclusive`)
     and `def:connected-component`–`def:block-cut-tree` to `SimpleGraph.ConnectedComponent`,
     `SimpleGraph.IsCutVertex`, `SimpleGraph.IsBridge`, `SimpleGraph.IsVertexConnected`,
     `SimpleGraph.IsBlock`, and `SimpleGraph.blockCutGraph`.
   - Proves Proposition `prop:partitions-paths` (`partitions_paths_isPath`, `partitions_paths_ue`,
     `partitions_paths_so`), block-cut path localization (`BlockCutPaths.lean`), variable fixing
     outside active block paths (`fix_comFlow_outside_blocks_path`,
     `zeroOutsideBlocks_preserves_ueMinlpOptimal`, `zeroOutsideBlocks_preserves_soMinlpOptimal`)
     and on unreachable vertices (`fix_comFlow_unreachable_incoming`,
     `fix_comFlow_unreachable_of_minlp`, `zeroUnreachable_preserves_ueMinlpOptimal`,
     `zeroUnreachable_preserves_soMinlpOptimal`), tightened flow bounds `prop:tightened-flow-bounds`
     (`tightened_flow_bounds_ue`, `tightened_flow_bounds_so`), and partitioned cycle-elimination
     inequalities (`cycle_elimination_partitioned_ueMinlp`,
     `cycle_elimination_partitioned_soMinlp`).

6. **`ModelingDetails.lean` and `UncertaintySets.lean` — Congestion Measures, BPR Costs, and Demand Uncertainty Sets (Section 5)**
   - Formalizes maximum-utilization (`maxRatioLatency`), sum-utilization (`sumRatioLatency`), and
     BPR (`bprLatency`) congestion functions, the MILP epigraph reformulation (`eq:epi-ref`:
     `maxRatioEpiOptimal_iff_isUpperOptimal`), the quadratic $\phi_a = f_a^2$ substitution for
     degree-`4` BPR terms (`bprLatency_four_eq_quad`), BPR cost regularity
     (`hasRegularCosts_bprNatFun`), and polynomial degree invariance (`rem:structural-properties`:
     `bprPoly_add_X_mul_deriv_natDegree`).
   - Formalizes budgeted (`budgetedUncertainty`), ellipsoidal (`ellipsoidalUncertainty`), and
     symmetric hose (`hoseUncertainty`) demand sets, proving nonemptiness, convexity, compactness,
     nonnegativity (`hasUncertaintyAssumptions_*`, `mem_ellipsoidalUncertainty_nonneg_iff`), and the
     inclusions `budgetedUncertainty ⊆ ellipsoidalUncertainty` (`ρ = Γ` and `ρ = √Γ`),
     `ellipsoidalUncertainty ⊆ budgetedUncertainty` (`min 1 (Γ / √|K|)` and `ρ = Γ / √|K|` for
     `0 ≤ Γ ≤ √|K|`), and `budgetedUncertainty ⊆ hoseUncertainty`.

7. **`Examples.lean` and `CongestionParadox.lean` — Worked Examples and Joint Witness**
   - Formalizes Example `ex:cr-less-than-one` (`ex_cr_less_than_one`, proving `CR < 1` on the
     `3`-node BPR network), Example `ex:articulation-nodes` (`anGraph_isArticulationNode_iff`,
     `anGraph_isBlock_iff`, `anGraph_blockCutTree_isTree` on the `11`-vertex graph), and Example
     `ex:paradox` (`ex_paradox_latency_decreases`, showing higher demand strictly lowers unique UE
     maximum-utilization congestion from `103` to `102`).
   - Instantiates a non-degenerate `4`-vertex, `2`-block, `3`-commodity network (`witnessNetwork`
     in `CongestionParadox.lean`, plus `tightening_joint_witness` in `CycleElimination.lean`)
     verifying all standing assumptions, equilibrium existence, MINLP equivalence, and nontrivial
     block-cut bound tightening simultaneously.
