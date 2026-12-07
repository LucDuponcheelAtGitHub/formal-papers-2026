# Global Optimization of Flexible District Heating Networks (`arXiv:2608.18046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, physical laws, valid cuts, symmetry and
branching theory, evaluation metrics, and two-stage parallel-storage decomposition theory from
*Global Optimization of Flexible District Heating Networks* (`arXiv:2608.18046`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies observed while formalizing
Marc E. Pfetsch, Lea Rehlich, Florian Steinke, and Stefan Ulbrich, *Global Optimization of
Flexible District Heating Networks* (`arXiv:2608.18046`, source file
`heatnetpaper.tex`). All environment numbers below follow the
compiled LaTeX shared `[theorem]` counter (`heatnetpaper.tex:127-136`). Every item cites the
compiled source location, explains the missing condition or sign/index discrepancy, points to a
compiling Lean counterexample on physical network instances, and identifies the repaired Lean
declaration.

### 1. Ambient-Temperature Boundary Case in Remark 2 (Section 2.3)

- **Source location:** `heatnetpaper.tex:582-589` (`arXiv:2608.18046`).
- **Discrepancy:** Remark 2 states that under `T^+_a \ge \tau` and `T^-_a \ge \tau`, the linearized
  thermal pipe equation `(eq:TempApprox)` yields `|m_a| \ge \mu_a \ell_a / c_p`. When
  `T^+_a = \tau` (for example `T^+_a = T^-_a = \tau` with any `0 \le |m_a| < \mu_a \ell_a / c_p`),
  both `(eq:TempApprox1)` and `(eq:TempApprox)` hold identically (`\tau = \tau`) without
  constraining `|m_a|`; deriving the lower bound requires strict `T^+_a > \tau`.
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.tempApprox_flow_bound_fails_at_ambient` in
  [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) exhibits positive physical parameters
  (`\tau = T^+_a = T^-_a = 20`, `\mu = 1`, `\ell = 1`, `c_p = 4`, `m = 1/8 > 0`) satisfying both
  `(eq:TempApprox1)` and `(eq:TempApprox)` while `\mu \ell / c_p = 1/4 > 1/8 = |m|`.
- **Repaired declaration:**
  `Papers.arxiv_2608_18046.DistrictHeating.abs_flow_ge_of_tempApprox` in [Defs.lean](Papers/arxiv_2608_18046/Defs.lean).

### 2. Binary Flow-Conservation Inequalities (`eq:BinaryFlowConservation`, Section 3.1)

- **Source location:** `heatnetpaper.tex:769-774` (`arXiv:2608.18046`).
- **Discrepancy:** Equation `(eq:BinaryFlowConservation)` has two discrepancies:
  1. The second displayed inequality duplicates the incoming-flow sum
     `\sum_{a \in \delta^+(v)} b^-_a + \sum_{a \in \delta^-(v)} b^+_a \ge 1` instead of the
     outgoing-flow sum `\sum_{a \in \delta^+(v)} b^+_a + \sum_{a \in \delta^-(v)} b^-_a \ge 1`.
  2. Both inequalities require at least one arc incident to `v` to carry nonzero mass flow; when all
     incident arcs carry `0` flow, a feasible state can orient every incoming arc outward
     (`b^+_a = 0, b^-_a = 1`) and every outgoing arc inward (`b^+_a = 1, b^-_a = 0`), making the
     incoming binary sum equal to `0 < 1` (and similarly for the corrected outgoing sum).
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.cycNetZeroBinState_feasible_and_violates_binaryFlow` in
  [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) exhibits a physical zero-flow feasible
  state on the 6-node, 9-arc network `cycNet` where both the incoming sum at node `1` and the
  outgoing sum at node `0` equal `0`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_inflow_ge_one`,
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_outflow_ge_one`,
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_inflow_ge_one_of_heating`, and
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_outflow_ge_one_of_demand` in
  [StationaryProperties.lean](Papers/arxiv_2608_18046/StationaryProperties.lean).

### 3. Valid Cycle Cuts (`eq:CycleConstraints`, Section 3.1)

- **Source location:** `heatnetpaper.tex:865-870` (`arXiv:2608.18046`).
- **Discrepancy:** Both valid inequalities for a pipe cycle `C` require at least one arc of `C` to
  carry nonzero flow. If `m_a = 0` on every pipe of `C`, the binary indicators `b^+_a = 1`,
  `b^-_a = 0` are feasible and make `\sum_{a \in C^+} b^+_a + \sum_{a \in C^-} b^-_a = |C| > |C| - 1`.
  Positive pipe heat losses `\mu_a \ell_a > 0` together with endpoint node temperatures strictly
  above ambient temperature `\tau` suffice to enforce `m_a \ne 0`.
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.cycNetZeroCycState_feasible_and_violates_cycleCut` in
  [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) exhibits a physical feasible state on
  `cycNet` whose supply 3-cycle has forward binary sum `3 > 2`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.cycle_bin_forward_le`, `Papers.arxiv_2608_18046.DistrictHeating.cycle_bin_backward_le`, and
  `Papers.arxiv_2608_18046.DistrictHeating.flow_ne_zero_of_nodeTemp_gt_ambient` in
  [StationaryProperties.lean](Papers/arxiv_2608_18046/StationaryProperties.lean).

### 4. Return Pressure Differences Under Non-Constant Elevations (Section 3.2)

- **Source location:** `heatnetpaper.tex:979-980` (`arXiv:2608.18046`).
- **Discrepancy:** Following Theorem 6 (`thm:SupRetEqual`), the text states that return pressure
  differences equal the negatives of supply pressure differences. By the pipe momentum equation
  `eq:ppipe`, the exact identity includes the sum of the supply and return elevation drops:
  `p_{u^R} - p_{v^R} = -(p_{u^S} - p_{v^S}) - \rho g ((h_{u^S} - h_{v^S}) + (h_{u^R} - h_{v^R}))`.
  Even when paired supply and return nodes sit at identical geographic elevations (`h(v^R) = h(v^S)`),
  the elevation terms reinforce rather than cancel, differing from `-(p_{u^S} - p_{v^S})` by
  `2 \rho g (h_{u^S} - h_{v^S})` whenever `h_{u^S} \ne h_{v^S}`.
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.cycNetUnequalElevState_pressure_diff_ne_neg` in
  [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) exhibits a positive-demand physical feasible
  state on `cycNet` with `h(mirrorNode v) = h v` (`1` m at nodes `1, 4` and `0` m elsewhere) where
  `p_3 - p_4 = 9984 \ne -10016 = -(p_0 - p_1)`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.pressure_diff_mirror_eq` and `Papers.arxiv_2608_18046.DistrictHeating.pressure_diff_mirror_eq_neg` in
  [StationaryProperties.lean](Papers/arxiv_2608_18046/StationaryProperties.lean).

### 5. Storage Start-Temperature Notation and Appendix B Subscripts (`opt:optModel`, Section 6.2 & Appendix B)

- **Source location:** `heatnetpaper.tex:1643, 2277, 2280, 2285, 2296` (`arXiv:2608.18046`).
- **Discrepancy:** In `opt:optModel` (`1643`, repeated in Appendix B at `2285`), the storage
  start-temperature constraint for an arc `a = (u, v) \in A^C` writes
  `T^+_{a,t} - T_{a,t} b^+_{a,t} - T_{a,t} b^-_{a,t} = 0` with arc subscript `a` instead of the
  endpoint node temperatures `T_{u,t} b^+_{a,t} + T_{v,t} b^-_{a,t}` (as defined at `596` and used in
  `opt:decomp2` at `1685`). In addition, Appendix B (`sec:ImplementedModelSto`) omits the time
  subscript `t` on `p_v` (`2277`), `\mu_a` (`2280`), and `Q_a` (`2296`), and carries over the
  `+ m^-_{a,t} T_{v,t}` sign at `2280` (see Item 10).
- **Repaired declaration:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.IsStepFeasible` (`startTempEq`, `demandPressure`, `pipeTemp`,
  `heatingHeatNonpos`) in [StorageModel.lean](Papers/arxiv_2608_18046/StorageModel.lean).

### 6. Second-Stage Model `(D'')` and Lemma 8 (`opt:decomp2`, `lem:feasibilityParallel`, Section 6.2–6.3)

- **Source location:** `heatnetpaper.tex:1675-1692, 1735-1754` (`arXiv:2608.18046`).
- **Discrepancy:** The displayed formulation `opt:decomp2` includes only the summed pump-power
  equation `P_{a,t} + P_{h(a),t} = (1 / (\eta \rho)) (p'_{s(a),t} - p'_{r(a),t}) (m_{a,t} + m_{h(a),t})`
  and omits the individual pump equations for `a` and `h(a)`, the heating start-temperature
  identification `T^+_{h(a),t} = T''_{r(a),t}`, supply-node temperature matching
  `T''_{s(a),t} = T'_{s(a),t}`, and the variable bounds (`m_{h(a),t} \ge 0`, `Q_{h(a),t} \le 0`,
  `P_{h(a),t} \ge 0`, `T \ge \tau`, and `T^-_{h(a),t} \le \overline{T}_{h(a)}`). Without these
  constraints, a state satisfying the displayed `opt:decomp2` equations need not merge with `D'` to
  a full-model feasible state as asserted in Lemma 8.
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.decomp2Literal_mergeSolution_not_fullFeasible` in
  [StorageBenchmarks.lean](Papers/arxiv_2608_18046/StorageBenchmarks.lean) constructs a state satisfying every literal
  constraint of `IsDecomp2LiteralFeasible` whose merged state violates `IsStepFeasible.pumpPowerEq`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.IsDecomp2BoundedFeasible` and
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.isFullFeasible_mergeSolution` in
  [StorageModel.lean](Papers/arxiv_2608_18046/StorageModel.lean).

### 7. First-Stage Solution Transfer (Lemma 9, `lem:SolutionTransferD1`, Section 6.3)

- **Source location:** `heatnetpaper.tex:1760-1879` (`arXiv:2608.18046`).
- **Discrepancy:** When folding storage `a` into its parallel heating arc `h(a)`, the constructed
  first-stage solution sets `T'_{r(a),t} = T^{-,*}_{R(a),t}`, `T'^-_{h(a),t} = T^*_{s(a),t}`,
  `Q'_{h(a),t} = S^*_{a,t} + Q^*_{h(a),t}`, and `P'_{h(a),t} = P^*_{a,t} + P^*_{h(a),t}`. Satisfying
  `Q'_{h(a),t} \le 0`, `P'_{h(a),t} \ge 0`, and `T'^-_{h(a),t} \le \overline{T}_{h(a)}` requires the
  three boundary inequalities `T^{-,*}_{R(a),t} \le T^*_{s(a),t}`, `p^*_{r(a),t} \le p^*_{s(a),t}`,
  and `T^*_{s(a),t} \le \overline{T}_{h(a)}`.
- **Lean counterexamples:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD1_no_solution_without_retLeSup`,
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD1_no_solution_without_pressRise`, and
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferToDecomp1_fails_without_tempLe` in
  [StorageBenchmarks.lean](Papers/arxiv_2608_18046/StorageBenchmarks.lean) show that each of the three inequalities is
  necessary.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.isDecomp1Feasible_transferToDecomp1` and
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.exists_decomp1_of_fullFeasible` in
  [StorageDecomp.lean](Papers/arxiv_2608_18046/StorageDecomp.lean).

### 8. Second-Stage Solution Transfer (Lemma 11, `lem:SolutionTransferD2`, Section 6.3)

- **Source location:** `heatnetpaper.tex:1896-2039` (`arXiv:2608.18046`).
- **Discrepancy:** Given feasible solutions `D^*` and `D'` of the **same** network and parameter
  instance, the discharging proof branch `m''_{h(a)} = 0` (when `m^*_a \ge m'_{h(a)}`) writes
  `S^*_a = Q'_{h(a)}` (`heatnetpaper.tex:1975-1981`), which need not hold for independent feasible
  solutions. Choosing an interior discharging split `decomp2StorageFlow` repairs the transfer:
  1. For literal `(D'')` feasibility together with nonnegative heating flow (`m''_{h(a),t} \ge 0`),
     discharging steps (`S^*_{a,t} < 0`) require positive first-stage heating flow
     `0 < m'_{h(a),t}` (since `IsDecomp2LiteralFeasible` itself leaves negative `m''_{h(a)}`
     unconstrained, whereas nonnegative heating flow forces `m''_{a,t} \le m'_{h(a),t}`).
  2. For bound-complete `(D'')` feasibility (`IsDecomp2BoundedFeasible`), satisfying
     `Q''_{h(a),t} \le 0`, charging capacity and temperature bounds, and `P''_{h(a),t} \ge 0`
     requires the discharging bound `Q'_{h(a),t} \le S^*_{a,t}` (for `S^*_{a,t} < 0`), charging
     bounds `S^*_{a,t} \le c_p \overline{m}_{a,t} (T'_{s(a),t} - \tau)` and
     `T'_{s(a),t} \le \overline{T}_{h(a)}` (for `S^*_{a,t} > 0`), and pressure rise
     `p'_{r(a),t} \le p'_{s(a),t}`. (Note that `0 < \overline{m}_{a,t}` when `S^*_{a,t} < 0`
     follows automatically from full feasibility of `D^*`.)
- **Lean counterexamples:**
  All four counterexamples in [StorageBenchmarks.lean](Papers/arxiv_2608_18046/StorageBenchmarks.lean) construct `D^*` and
  `D'` on a **single** physical `(G, P)` instance:
  - `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD2_no_bounded_solution_without_discharging_bound` (`twoPairNet`,
    `m'_{5,0} = m^*_{6,0} = 1`, `S^*_{6,0} = -40 \ne -20 = Q'_{5,0}`),
  - `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD2_no_bounded_solution_without_charging_bound` (`storageExNet`,
    charging capacity bound violated),
  - `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD2_no_bounded_solution_without_pressRise` (`storageExNet`,
    `p'_{r(a),1} > p'_{s(a),1}`), and
  - `Papers.arxiv_2608_18046.DistrictHeating.Storage.transferD2_no_literal_solution_without_pos_heating_flow`
    (`storageExNet`, `m'_{h(a),0} = 0` with `S^*_{a,0} = -80 < 0`).
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.decomp2StorageFlow`,
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.exists_decomp2Literal_of_fullFeasible`, and
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.exists_decomp2Bounded_of_fullFeasible` in
  [StorageDecomp.lean](Papers/arxiv_2608_18046/StorageDecomp.lean).

### 9. Second-Stage Domination and Decomposition Optimality (Lemma 12 & Corollary 13, `lem:DecompOptimal`, `cor:DecompOptimal`, Section 6.3)

- **Source location:** `heatnetpaper.tex:2041-2123` (`arXiv:2608.18046`).
- **Discrepancy:** Lemma 12 (`lem:DecompOptimal`) and Corollary 13 (`cor:DecompOptimal`) assert that
  under Assumption 7 (`ass:Storage`), for any full-feasible `D^*` and optimal first-stage solution
  `D'`, there exists a feasible second-stage solution `D''` with objective at most that of `D^*`, so
  the merged solution `(D' \cup D'')` is globally optimal over all full-feasible states. Because the
  proofs apply Lemma 9 to `D^*` and Lemma 11 to `(D^*, D')`, both claims fail under Assumption 7
  alone when `D^*` lies outside the valid transfer regime — for example, when a storage discharges
  at `70` °C while `\overline{T}_{h(a)} = 60` °C, lowering the mass flow and pump power below the
  minimum achievable by any storage-free `(D')` state and any `(D'')` state built over `D'`.
- **Lean counterexample:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.decompOptimal_fails_without_tempLe` in
  [StorageBenchmarks.lean](Papers/arxiv_2608_18046/StorageBenchmarks.lean) exhibits a physical instance on `storageExNet`
  (`n = 1`, `\overline{T}_3 = 60`) with a full-feasible state `x` (`fullObjective = 34/27000`) and a
  globally optimal `(D')` state `x'` such that **every** `z` satisfying `IsDecomp2LiteralFeasible`
  (and hence every `IsDecomp2BoundedFeasible` state and its merged full state) has objective at
  least `3/1000 > 34/27000`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.exists_decomp2Literal_obj_le`,
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.exists_decomp2Bounded_obj_le`, and
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.StorageAssumption.isOptimal_mergeSolution` in
  [StorageDecomp.lean](Papers/arxiv_2608_18046/StorageDecomp.lean) establish objective domination and merged global
  optimality relative to full-feasible states satisfying the transfer conditions (instantiated
  jointly on a 3-step discharge–charge–discharge cycle in
  `Papers.arxiv_2608_18046.DistrictHeating.Storage.storageEx_isOptimal_mergeSolution`).

### 10. Pipe Momentum Gravity Sign and Expanded Thermal Sign (`sec:ImplementedModel`, Appendix A)

- **Source location:** `heatnetpaper.tex:2243, 2246-2247` (`arXiv:2608.18046`).
- **Discrepancy:** Appendix A contains two sign discrepancies relative to Sections 2.2–2.6:
  1. Line `2243` writes the pipe pressure equation as
     `p_u - p_v = \zeta_a m_a |m_a| + \rho g (h_u - h_v)` with `+ \rho g (h_u - h_v)` on the
     right-hand side, whereas `(eq:ppipe)` (`412`), `690`, `1634`, and `2276` have
     `p_u - p_v - \zeta_a m_a |m_a| + \rho g (h_u - h_v) = 0`, i.e., `- \rho g (h_u - h_v)` on the
     right-hand side.
  2. Lines `2246-2247` (and `2280` in Appendix B) write `+ m^-_a T_v` instead of `- m^-_a T_v` on
     the right-hand side of the expanded polynomial pipe thermal loss equation. Since
     `m^-_a = m_a b^-_a` with `b^+_a = 0, b^-_a = 1` when `m_a < 0`, `+ m^-_a T_v` reverses the
     sign of `m_a T_v` whenever `m_a < 0` and `T_v \ne 0`.
- **Lean counterexamples:**
  - `Papers.arxiv_2608_18046.DistrictHeating.implemented_ppipe_gravity_sign_counterexample` in
    [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) evaluates pipe `0` of the elevated
    feasible state on `cycNet` (`h_0 = 0`, `h_1 = 1` m), where `p_0 - p_1 = 10016` matches
    `- \rho g (h_0 - h_1)` while `+ \rho g (h_0 - h_1)` gives `-9984`.
  - `Papers.arxiv_2608_18046.DistrictHeating.implemented_tpipe_sign_counterexample` in
    [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) evaluates pipe `2` of
    `cycNetPosDemandState` (`m_2 = -5 < 0`, `T^{end}_2 = 58`, `T_0 = 60`), where the corrected
    identity holds (`290 = 290`) and `+ m^-_a T_v` yields `290 \ne -310`.
- **Repaired declarations:**
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.pipe_pressure` and
  `Papers.arxiv_2608_18046.DistrictHeating.implemented_tpipe_corrected` in [Defs.lean](Papers/arxiv_2608_18046/Defs.lean).

## Source & Attribution

- **Title:** Global Optimization of Flexible District Heating Networks
- **Authors:** Marc E. Pfetsch, Lea Rehlich, Florian Steinke, Stefan Ulbrich
- **Source:** [https://arxiv.org/abs/2608.18046](https://arxiv.org/abs/2608.18046) (`arXiv:2608.18046v1`, arXiv submitted 2026-08-18, updated 2026-08-19; manuscript dated July 2025, `arXiv math.OC`)
- **Copyright:** Copyright © 2026 Marc E. Pfetsch, Lea Rehlich, Florian Steinke, Stefan Ulbrich (retained under the source license)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this adaptation are provided as-is, without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2608_18046/`, `Papers/arxiv_2608_18046.lean`, and `README.md` are an AI-generated formalization adapted from the source LaTeX preprint (`heatnetpaper.tex`). Mathematical statements, proofs, and repaired side conditions were translated and verified in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material:**
  - **Sections 2.1–2.6 & Appendix A:** Network bipartition and arc classification, weak connectivity and mass-balance rank `|V| - 1`, degree-of-freedom count `2 |A^H|`, Nikuradse friction and Darcy–Weisbach momentum bridge (`PipeFlow.pipeDropRate`), exact exponential and first-order thermal loss laws (including Remark 2), stationary MINLP formulation, binary direction algebra, and corrected Appendix A polynomial pipe thermal identity.
  - **Sections 3.1–3.2:** Binary flow-conservation cuts, no-cycle lemma (Lemma 4, `lem:NoCycle`), valid cycle cuts (`eq:CycleConstraints`), node flow symmetry (Lemma 5, `lem:NodeFlowSupRet`), supply–return mass-flow equality (Theorem 6, `thm:SupRetEqual`), and exact supply–return pressure difference relations.
  - **Sections 4.2, 4.4–4.5 (metrics):** Root-node pressure branching (`BranchAll`, `BranchTree`), shifted geometric mean (Section 4.4 Footnote 1) with AM–GM bound, and relative primal–dual gap `relGap` (Section 4.5).
  - **Sections 5.1, 6.1–6.3 & Appendix B:** Time-dependent optimization model with thermal storages, storage-free first-stage problem `(D')` and its exact time-step decoupling, Assumption 7 (`ass:Storage`, `StorageAssumption`), literal and bound-complete second-stage problems `(D'')`, solution merging (Lemma 8, `lem:feasibilityParallel`), first- and second-stage solution transfers (Lemma 9 `lem:SolutionTransferD1`, Remark 10, Lemma 11 `lem:SolutionTransferD2`), and second-stage objective domination and merged decomposition optimality (Lemma 12 `lem:DecompOptimal`, Corollary 13 `cor:DecompOptimal`), together with concrete non-vacuity/optimality witnesses and compiling counterexamples for omitted side conditions (documented in `## Formalization Notes`).
- **Decomposition optimality scope:** Because unguarded Lemma 12 and Corollary 13 fail under Assumption 7 alone when first- or second-stage transfer bounds are violated (for example when a storage discharges above `maxTemp (h(a))`, proved in `decompOptimal_fails_without_tempLe`), `StorageAssumption.exists_decomp2Bounded_obj_le` and `StorageAssumption.isOptimal_mergeSolution` establish global optimality relative to full-feasible states in the valid-transfer regime.
- **Out of scope:** Test-network generation heuristics, solver/hardware configurations, and empirical runtime/gap tables (Sections 4.1, 4.3, 4.4–4.5 benchmark tables, Section 5 introductory prose, Section 6.4, and Section 7).

## Module Map

| Source Section / Content | Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.6, Appendix A (`tab:sets`–`eq:binary`, Remark 2, `sec:ImplementedModel`) | [Defs.lean](Papers/arxiv_2608_18046/Defs.lean) | `HeatingNetwork`, `HeatingNetwork.finrank_range_massBalanceMap`, `stationaryDegreesOfFreedom`, `dhnNikuradseFriction`, `pipeResistance_mul_flow_eq_pipeDropRate_mul_length`, `exactPipeEndTemp`, `approxPipeEndTemp`, `abs_flow_ge_of_tempApprox`, `IsStationaryFeasible`, `implemented_tpipe_corrected` |
| Sections 3.1–3.2, 4.2 (`eq:BinaryFlowConservation`, `lem:NoCycle` [Lemma 4], `eq:CycleConstraints`, `lem:NodeFlowSupRet` [Lemma 5], `thm:SupRetEqual` [Theorem 6], `BranchAll`, `BranchTree`) | [StationaryProperties.lean](Papers/arxiv_2608_18046/StationaryProperties.lean) | `IsStationaryFeasible.binary_inflow_ge_one`, `IsStationaryFeasible.binary_outflow_ge_one`, `no_nonzero_cycle_flow`, `cycle_bin_forward_le`, `cycle_bin_backward_le`, `SupplyReturnSymmetry`, `supply_return_flow_eq`, `pressure_diff_mirror_eq`, `exists_demand_pressure_tight_of_optimal_symmetric`, `not_tight_demand_of_branch_pos_demand` |
| Sections 2.3, 3.1–3.2, 4.2, 4.4–4.5, Appendix A witnesses & metrics (`shiftedGeometricMean`, `relGap`) | [StationaryBenchmarks.lean](Papers/arxiv_2608_18046/StationaryBenchmarks.lean) | `cycNet`, `cycNetPosDemandState_feasible`, `tempApprox_flow_bound_fails_at_ambient`, `cycNetZeroBinState_feasible_and_violates_binaryFlow`, `cycNetZeroCycState_feasible_and_violates_cycleCut`, `cycNetUnequalElevState_pressure_diff_ne_neg`, `implemented_ppipe_gravity_sign_counterexample`, `implemented_tpipe_sign_counterexample`, `shiftedGeometricMean_le_arithMean`, `relGap` |
| Sections 5.1, 6.1–6.3, Appendix B (`opt:optModel`, `opt:decomp1`, `opt:decomp2`, `ass:Storage` [Assumption 7], `lem:feasibilityParallel` [Lemma 8]) | [StorageModel.lean](Papers/arxiv_2608_18046/StorageModel.lean) | `StorageNetwork`, `StorageParams`, `IsFullFeasible`, `IsDecomp1Feasible`, `isDecomp1Feasible_iff_forall_step`, `StorageAssumption`, `IsDecomp2LiteralFeasible`, `IsDecomp2BoundedFeasible`, `isFullFeasible_mergeSolution` |
| Section 6.3 (`lem:SolutionTransferD1` [Lemma 9], Remark 10, `lem:SolutionTransferD2` [Lemma 11], `lem:DecompOptimal` [Lemma 12], `cor:DecompOptimal` [Corollary 13]) | [StorageDecomp.lean](Papers/arxiv_2608_18046/StorageDecomp.lean) | `transferToDecomp1`, `decomp1Objective_transfer_eq`, `exists_decomp1_of_fullFeasible`, `decomp2StorageFlow`, `transferToDecomp2`, `exists_decomp2Literal_of_fullFeasible`, `exists_decomp2Bounded_of_fullFeasible`, `exists_decomp2Literal_obj_le`, `exists_decomp2Bounded_obj_le`, `isOptimal_mergeSolution` |
| Section 6.2–6.3 witnesses & counterexamples | [StorageBenchmarks.lean](Papers/arxiv_2608_18046/StorageBenchmarks.lean) | `storageExNet`, `storageExD1_optimal`, `storageExD2_optimal`, `storageEx_isOptimal_mergeSolution`, `decomp2Literal_mergeSolution_not_fullFeasible`, `transferD1_no_solution_without_retLeSup`, `transferD1_no_solution_without_pressRise`, `transferToDecomp1_fails_without_tempLe`, `transferD2_no_bounded_solution_without_discharging_bound`, `transferD2_no_bounded_solution_without_charging_bound`, `transferD2_no_bounded_solution_without_pressRise`, `transferD2_no_literal_solution_without_pos_heating_flow`, `decompOptimal_fails_without_tempLe` |
| Umbrella export | [../arxiv_2608_18046.lean](Papers/arxiv_2608_18046/) | Re-exports all six submodules |
