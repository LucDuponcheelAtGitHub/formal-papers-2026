# Provably Safe Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear Multi-agent Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.30874` in `namespace Papers.arxiv_2608_30874`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Max Studt and Georg
Schildbach, *"Provably Safe Decentralized Contingency MPC under State-Only Information and Limited
Sensing for Nonlinear Multi-agent Systems"*, `arXiv:2608.30874` (`root.tex`).

---

### 1. Initialization of Pairwise Restrictions under Initial Generated-Set Overlap at `t = 0`

- **Source location**: `root.tex` (`arXiv:2608.30874`): Section IV, Equations (8) and (10)
  (separator update and active safe-set update, together with the bootstrap rule); Section V.A,
  Assumption 5 (initial feasibility and separation); and Section V.B, Lemma 1 (safe-set containment
  and separation), Theorem 2 (collision avoidance), and Corollary 1 (plug-and-play operation).
- **Note**:
  Assumption 5 requires at `t = 0` that each local MPC problem is feasible and that
  `𝒮_i(0) ⊆ 𝒢_i(0)` and `𝒮_i(0) ∩ 𝒮_j(0) = ∅` for `i ≠ j`, without requiring the generated safe
  sets `𝒢_i(0)` and `𝒢_j(0)` themselves to be disjoint at `t = 0`. Meanwhile, Section IV updates
  regular separators `ℋ_{ij}(t)` in Equation (8) only when `𝒢_i(t) ∩ 𝒢_j(t) = ∅` (retaining a prior
  separator otherwise, "whenever a valid previous separator exists") and initializes bootstrap
  restrictions `ℬ_{ij} := 𝒢_i(t)` at step `t → t^+` only when an overlapping neighbor was unsensed
  at step `t` (`j ∉ 𝒩_i(t)` and `j ∈ 𝒩_i^{\mathrm{ov}}(t^+)`; cf. the proof of Lemma 1).

  If two agents start at `t = 0` with overlapping generated safe sets `𝒢_i(0) ∩ 𝒢_j(0) ≠ ∅` while
  satisfying Assumption 5 via disjoint initial active safe sets `𝒮_i(0) ∩ 𝒮_j(0) = ∅`, then by
  Assumption 6 (sensing completeness) they already sense each other at `t = 0`
  (`j ∈ 𝒩_i(0)` and `i ∈ 𝒩_j(0)`), and under Assumption 3 (state-only information) neither agent
  observes the other's `𝒮_j(0)`. Consequently, at `t^+ = 1`, neither a pre-`0` stored separator
  nor an unsensed-prior-step bootstrap restriction exists under the literal Section IV rule
  (`literalActiveSafeSet`). When `𝒢_i(1) ∩ 𝒢_j(1) ≠ ∅`, Equation (10) then leaves
  `𝒮_i(1) = 𝒢_i(1)` and `𝒮_j(1) = 𝒢_j(1)` unrestricted, so `𝒮_i(1) ∩ 𝒮_j(1) ≠ ∅` at `t = 1`
  and optimal closed-loop trajectories can intersect at `t = 2`.
- **Compiling Lean counterexample on genuine carriers**:
  `Papers.arxiv_2608_30874.literal_initial_overlap_discrepancy` in
  `Papers/arxiv_2608_30874/SafeSetUpdate.lean` constructs a two-agent planar ensemble (`I = Fin 2`,
  `n_p = n_i = m_i = 2`, horizons `N_n = N_c = 1`) on `EuclideanSpace ℝ (Fin 2)` with exact
  translation-invariant dynamics `f_i(x, u) = x + u`, physical body radius `r_i = 2 / 5 > 0`,
  closed-ball safe-set generators `Γ_i(x) = 𝔹(x, 2)` (`R_{\max} = 2`), finite sensing range
  `R_{\mathrm{sense}} = 4 = 2 R_{\max}`, and strictly convex quadratic costs satisfying
  `ℓ_i^{\mathrm{c}}(0, 0) = 0`. Starting from `x_0(0) = (-1, 0)` and `x_1(0) = (1, 0)` with
  disjoint initial active safe sets `𝒮_0(0) = 𝔹((-1, 0), 2) ∩ {p | p_0 ≤ -1/10}` and
  `𝒮_1(0) = 𝔹((1, 0), 2) ∩ {p | 1/10 ≤ p_0}`, all standing and local assumptions (Assumptions 1–6)
  hold and each agent executes a globally optimal local MPC plan (`IsOptimalLocalMPC`) at `t = 0`
  and `t = 1`, yet `literalActiveSafeSet` overlaps at `t = 1` and the physical body balls
  `𝔹(p_0(2), 2/5)` and `𝔹(p_1(2), 2/5)` collide at the origin at `t = 2`.
- **Sharp amended formulations**:
  1. **Local initial-safe-set bootstrap (`activeSafeSet`)**: Recording each agent's own initial
     active safe set `ℬ_{ij}(0) := 𝒮_i(0)` locally at `t = 0` (and `ℬ_{ki}(t^+) := 𝒮_k(t^+)` at
     join events in plug-and-play operation) whenever a sensed neighbor already has overlapping
     generated safe sets requires zero inter-agent communication or neighbor safe-set knowledge,
     coincides identically with `literalActiveSafeSet` whenever initial generated safe sets are
     disjoint (`Papers.arxiv_2608_30874.activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint`),
     and yields Lemma 1 (`Papers.arxiv_2608_30874.safe_set_containment_and_separation`),
     Theorem 1 (`Papers.arxiv_2608_30874.recursive_feasibility_step`,
     `Papers.arxiv_2608_30874.recursive_feasibility`),
     Theorem 2 (`Papers.arxiv_2608_30874.collision_avoidance`), and
     Corollary 1 (`Papers.arxiv_2608_30874.plug_and_play_recursive_feasibility_and_collision_avoidance`)
     directly under Assumptions 1, 5, and 6 as stated.
  2. **Initial generated-set disjointness under the unamended rule (`literalActiveSafeSet`)**:
     When initial generated safe sets are pairwise disjoint (`𝒢_i(0) ∩ 𝒢_j(0) = ∅` for `i ≠ j`),
     the unamended Section IV rule satisfies safe-set containment, separation, and recursive
     feasibility directly (`Papers.arxiv_2608_30874.literal_safe_set_containment_and_separation_of_initial_gen_disjoint`,
     `Papers.arxiv_2608_30874.literal_recursive_feasibility_step`).

## Source & Attribution

- **Title**: *Provably Safe Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear Multi-agent Systems*
- **Author(s)**: Max Studt, Georg Schildbach
- **Copyright**: Copyright © 2026 Max Studt, Georg Schildbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30874 (`arXiv:2608.30874v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, theorems, and corollaries in this directory are formalized and proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms:

- **Sections II–V (Analytical Theory)**: Every definition, standing assumption, safe-set update
  rule, remark, lemma, theorem, corollary, and Lyapunov convergence statement is formalized on
  Euclidean state, input, and position spaces (`EuclideanSpace ℝ (Fin d)`). Safe-set generators
  `Γ_i(x_i)` are modeled as nonempty compact convex subsets of `ℝ^{n_p}` (`SafeSetGenerator`), so
  that extreme projections in Section IV are attained and Hilbert projection onto the Minkowski
  difference `𝒢_j - 𝒢_i` provides a canonical communication-free antisymmetric separating unit
  direction `n_{ij} = -n_{ji}` whenever `𝒢_i ∩ 𝒢_j = ∅`.
- **Section VI (Nonlinear Kinematic Bicycle & Intersection Study)**: The continuous-time nonlinear
  kinematic bicycle ODE, classical fourth-order Runge--Kutta (RK4) discretization, position
  translation invariance, steering-independent arc-length displacement bound, stopping-distance
  closed-ball safe-set generator, exact parameter identities ($R_{\max} = 3.25\,\mathrm{m}$,
  $R_{\mathrm{sense}} = 6.5\,\mathrm{m}$, $N_n = 10$, $N_c = 9$, $d_{\mathrm{col}} = 0.8\,\mathrm{m}$),
  and closed-loop four-vehicle four-way intersection and five-vehicle plug-and-play join/leave
  executions with positive initial vehicle speeds ($v_i(0) = 1\,\mathrm{m/s}$) are formalized. The
  50-vehicle trajectory plots in Section VI.B generated numerically with CasADi and IPOPT are
  empirical simulation results rather than analytical statements and are outside formal proof scope.
- **Source Discrepancy Note**: See `## Formalization Notes` for the `t = 0` generated-set overlap
  initialization note (`literal_initial_overlap_discrepancy`) and both proved formulations
  (`activeSafeSet` using local `𝒮_i(0)` bootstrap initialization, and `literalActiveSafeSet` under
  pairwise disjoint initial generated safe sets).

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Declarations |
|:--- |:--- |:--- |
| Section II.A, II.C, IV (Euclidean balls & halfspace separators) | `Papers/arxiv_2608_30874/Geometry.lean` | `disjoint_closedBall_iff`, `minNormDisplacement`, `separatingUnitNormal`, `sepMaxProj`, `sepMinProj`, `sepThreshold`, `newSeparator`, `subset_newSeparator_left`, `disjoint_newSeparator`, `separatingUnitNormal_closedBall` |
| Section II.A–C, Section III, Section V.B Remark 1 | `Papers/arxiv_2608_30874/Model.lean` | `DiscreteAgent`, `DiscreteAgent.IsAdmissibleSafeEquilibrium`, `DiscreteAgent.IsExactTrajectory`, `DiscreteAgent.HasPositionInvariance`, `SensingGraph`, `SafeSetGenerator`, `AgentCosts`, `ContingencyPlan`, `ContingencyMPCPlan`, `localObjective`, `contingencyCost`, `nextLyapunovBound`, `IsFeasibleContingencyPlan`, `IsFeasibleLocalMPC`, `IsOptimalLocalMPC`, `nominalCompletion`, `isFeasibleLocalMPC_nominalCompletion` |
| Section IV, Section V.A, Section V.B Lemma 1 | `Papers/arxiv_2608_30874/SafeSetUpdate.lean` | `MultiAgentEnsemble`, `generatedSafeSet`, `overlappingNeighbors`, `rangeSensingGraph`, `HasSensingCompleteness`, `hasSensingCompleteness_rangeSensingGraph`, `PairMemory`, `stepPairMemory`, `stepActiveSafeSet`, `activeSafeSet`, `literalActiveSafeSet`, `activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint`, `HasInitialFeasibilityAndSeparation`, `safe_set_containment_and_separation`, `literal_safe_set_containment_and_separation_of_initial_gen_disjoint`, `subset_activeSafeSet_succ`, `literal_initial_overlap_discrepancy` |
| Section V.B Theorems 1–2, Corollary 1, Section V.C | `Papers/arxiv_2608_30874/Guarantees.lean` | `shiftedContingencyPlan`, `contingencyCost_shiftedContingencyPlan`, `isFeasibleLocalMPC_shiftedMPCPlan`, `ClosedLoopTrajectory`, `IsClosedLoopMPCExecution`, `recursive_feasibility_step`, `recursive_feasibility`, `exists_closedLoopMPCExecution`, `exists_closedLoopMPCExecution_rangeSensing`, `literal_recursive_feasibility_step`, `collision_avoidance`, `collision_avoidance_dist_gt`, `pnp_safe_set_containment_and_separation`, `plug_and_play_recursive_feasibility_and_collision_avoidance`, `contingencyCost_succ_le`, `summable_contingencyStageCost`, `tendsto_contingencyStageCost_zero`, `tendsto_state_and_input_offset_zero` |
| Section VI.A–B (Kinematic bicycle model & stopping safe set) | `Papers/arxiv_2608_30874/KinematicBicycle.lean` | `kinematicBicycleODE`, `rk4Step`, `kinematicBicycleRK4`, `kinematicBicycleAgent`, `hasPositionInvariance_kinematicBicycleAgent`, `cos_pos_of_mem_bicycleInputSet`, `norm_kinematicBicycle_displacement_le_integral_speed`, `bicycleStoppingRadius`, `bicycleSafeSetGenerator`, `hasRadiusBound_bicycleSafeSetGenerator`, `bicycleStoppingRadius_vmax`, `bicycleContingencyHorizon_eq`, `movingBicycleMPCPlan`, `isFeasibleLocalMPC_movingBicycleMPCPlan` |
| Sections V & VI (Multi-vehicle intersection & plug-and-play synthesis) | `Papers/arxiv_2608_30874/IntersectionStudy.lean` | `fourWayIntersectionEnsemble`, `hasInitialFeasibilityAndSeparation_fourWay`, `fourWayIntersection_closedLoop_guarantees`, `pnpIntersectionEnsemble`, `pnpIntersection_closedLoop_guarantees` |
| Top-level paper umbrella | `Papers/arxiv_2608_30874.lean` | Re-exports all six paper modules |
