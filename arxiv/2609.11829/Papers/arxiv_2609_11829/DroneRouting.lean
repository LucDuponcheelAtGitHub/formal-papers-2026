module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Puech, Joseph Ye, Danique de Moor,
   Ana Trišović, and Dimitris Bertsimas, "WFDroneBench: A Benchmark for Sensor Placement and
   Drone Routing for Wildfire Detection", arXiv:2609.11829 (v3),
   https://arxiv.org/abs/2609.11829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11829.GridEnvironment

import Mathlib.Tactic

/-!
# Rolling-Horizon Maximum-Coverage Drone Routing and Dispersion Linearization

This module formalizes the mixed-integer linear programming (MILP) formulations, structural
integrality and battery theorems, rolling-horizon execution splicing, partial neighbor-sensing
and pairwise $\ell_\infty$ dispersion extensions, and constraint-safe stochastic routing baselines
for multi-drone wildfire surveillance from `arXiv:2609.11829v3` (Section 5.1 and Appendix E.2).

## Main declarations

- **Maximum-coverage objective, literal vs. repaired MILP, and statement discrepancies**:
  `Papers.arxiv_2609_11829.maxCovRoutingObj`, `Papers.arxiv_2609_11829.IsLiteralEq2Routing`,
  `Papers.arxiv_2609_11829.table5SensorWitness`, `Papers.arxiv_2609_11829.table5ChargerWitness`,
  `Papers.arxiv_2609_11829.discrepancy3a_literal_unvisited_full_coverage`,
  `Papers.arxiv_2609_11829.discrepancy3b_literal_station_departure_blocked`,
  `Papers.arxiv_2609_11829.IsDroneTrajectoryFeasible`,
  `Papers.arxiv_2609_11829.IsRepairedMaxCovRouting`.
- **Exact cumulative-visit integrality, summation by parts, and `UniCov` specialization**:
  `Papers.arxiv_2609_11829.cumulDroneVisited`,
  `Papers.arxiv_2609_11829.covered_eq_cumulDroneVisited_of_repaired`,
  `Papers.arxiv_2609_11829.covered_binary_of_repaired`,
  `Papers.arxiv_2609_11829.repairedCoverage_binary_eq_cumulDroneVisited`,
  `Papers.arxiv_2609_11829.maxCovRoutingObj_summation_by_parts`,
  `Papers.arxiv_2609_11829.maxCovRoutingObj_static_telescopes`,
  `Papers.arxiv_2609_11829.maxCovRoutingObj_mono_covered_of_antitone_risk`,
  `Papers.arxiv_2609_11829.lp_integrality_of_antitone_risk`,
  `Papers.arxiv_2609_11829.maxCovRoutingObj_uniform_eq_card_visited`.
- **Battery dynamics, endurance bound, no-suicide return trajectories, and Table 6 witness**:
  `Papers.arxiv_2609_11829.battery_eq_maxBattery_of_charging`,
  `Papers.arxiv_2609_11829.consecutive_flight_battery_le`,
  `Papers.arxiv_2609_11829.consecutive_flight_steps_le_maxBattery`,
  `Papers.arxiv_2609_11829.exists_noSuicide_return_path`,
  `Papers.arxiv_2609_11829.exists_nontrivial_repairedMaxCovRouting_table5`.
- **Rolling-horizon execution, neighbor sensing, Big-$M$ dispersion, and `Brownian` kernel**:
  `Papers.arxiv_2609_11829.spliceRollingWindow`,
  `Papers.arxiv_2609_11829.spliceRollingWindow_preserves_dynamics`,
  `Papers.arxiv_2609_11829.IsPartialNeighborCoverage`, `Papers.arxiv_2609_11829.dronePos`,
  `Papers.arxiv_2609_11829.dronePos_eq_of_fly`, `Papers.arxiv_2609_11829.dronePos_eq_of_charge`,
  `Papers.arxiv_2609_11829.dispRegularizedObj`, `Papers.arxiv_2609_11829.dispBranch`,
  `Papers.arxiv_2609_11829.IsDispersionBigMFeasible`,
  `Papers.arxiv_2609_11829.exists_dispersionBigM_iff_le_intLInfDist`,
  `Papers.arxiv_2609_11829.batterySafeNeighbors`,
  `Papers.arxiv_2609_11829.batterySafeNeighbors_nonempty_of_rect`.

## Source correspondence

- `neurips_2026.tex` (`arXiv:2609.11829v3`):
  - Section 5.1 (`Drone Routing Baselines`, lines 609–620):
    `Papers.arxiv_2609_11829.maxCovRoutingObj`,
    `Papers.arxiv_2609_11829.maxCovRoutingObj_uniform_eq_card_visited`,
    `Papers.arxiv_2609_11829.batterySafeNeighbors`,
    `Papers.arxiv_2609_11829.batterySafeNeighbors_nonempty_of_rect`.
  - Appendix E.2 (`\label{appendix:max coverage drones}`, `\label{eq:maxcov}`,
    `\label{eq:maxcov_a}`–`\label{eq:maxcov_p}`,
    `\label{eq:maxcov_b_init}`–`\label{eq:maxcov_h_init}`, lines 1408–1471):
    `Papers.arxiv_2609_11829.IsLiteralEq2Routing`,
    `Papers.arxiv_2609_11829.IsDroneTrajectoryFeasible`,
    `Papers.arxiv_2609_11829.IsRepairedMaxCovRouting`,
    `Papers.arxiv_2609_11829.cumulDroneVisited`,
    `Papers.arxiv_2609_11829.covered_eq_cumulDroneVisited_of_repaired`,
    `Papers.arxiv_2609_11829.battery_eq_maxBattery_of_charging`,
    `Papers.arxiv_2609_11829.consecutive_flight_steps_le_maxBattery`,
    `Papers.arxiv_2609_11829.exists_noSuicide_return_path`,
    `Papers.arxiv_2609_11829.exists_nontrivial_repairedMaxCovRouting_table5`.
  - Appendix E.2 (`\label{fig:rollinghorizon}`, lines 1446–1453):
    `Papers.arxiv_2609_11829.spliceRollingWindow`,
    `Papers.arxiv_2609_11829.spliceRollingWindow_preserves_dynamics`.
  - Appendix E.2 (`Extensions`, `\label{eq:maxcov_a_reg}`, lines 1472–1485):
    `Papers.arxiv_2609_11829.IsPartialNeighborCoverage`, `Papers.arxiv_2609_11829.dronePos`,
    `Papers.arxiv_2609_11829.dispRegularizedObj`, `Papers.arxiv_2609_11829.dispBranch`,
    `Papers.arxiv_2609_11829.IsDispersionBigMFeasible`,
    `Papers.arxiv_2609_11829.exists_dispersionBigM_iff_le_intLInfDist`.

## Formalization notes

Two statement discrepancies in the literal transcription of the maximum-coverage drone routing
constraints in `arXiv:2609.11829v3`, Appendix E.2 (`\label{eq:maxcov}`, lines 1411–1470), are
documented with concrete counterexamples on `Papers.arxiv_2609_11829.table5Layout` and resolved in
`Papers.arxiv_2609_11829.IsRepairedMaxCovRouting`:

1. **Initial coverage upper bound restricted to a single index (`\label{eq:maxcov_n}`,
   `\label{eq:maxcov_o}`)**: `\label{eq:maxcov_n}` writes $\theta_{1t} \le \sum_s a_{1ts}$ at a
   single cell $i_{\mathrm{ref}}$ while `\label{eq:maxcov_o}` only applies for $t \ge 2$. Setting
   $\theta_{it} = 1$ on $\mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C} \cup
   \{i_{\mathrm{ref}}\})$ with $a \equiv 0$ satisfies every literal constraint and earns positive
   objective (`Papers.arxiv_2609_11829.discrepancy3a_literal_unvisited_full_coverage`). Replacing
   `\label{eq:maxcov_n}` by $\theta_{i1} \le \sum_s a_{i1s}$ for all $i \in \mathcal{I}_d$
   restores cumulative-visit forcing.
2. **Station flight forcing and missing charger-departure term (`\label{eq:maxcov_e}`,
   `\label{eq:maxcov_l}`, `\label{eq:maxcov_m}`)**: `\label{eq:maxcov_l}` forces $\theta_{it} = 0$
   on $\mathcal{I}_d \cap (\mathcal{G} \cup \mathcal{C})$ while `\label{eq:maxcov_m}` imposes
   $\theta_{it} \ge a_{its}$ across all $i \in \mathcal{I}_d$, killing $a_{its}$ on $\mathcal{C}$;
   meanwhile `\label{eq:maxcov_e}` omits neighboring $c_{its}$. When all drones start at
   $\mathcal{C} \subseteq \mathcal{I}_d$ (`\label{eq:maxcov_b_init}`), induction forces
   $a_{its} = 0$ everywhere
   (`Papers.arxiv_2609_11829.discrepancy3b_literal_station_departure_blocked`). Restricting
   `\label{eq:maxcov_m}` to $\mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C})$ and adding
   $\sum_{i \in \mathcal{C} \cap \mathcal{A}_1(j)} c_{its}$ to `\label{eq:maxcov_e}` yields the
   non-vacuous MILP `Papers.arxiv_2609_11829.IsRepairedMaxCovRouting`.
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

section MaxCovObjectiveAndMILP

/-- Risk-weighted maximum unique drone coverage objective
$\sum_{i \in \mathcal{I}_d} \bigl(r_{i1}^d \theta_{i1} + \sum_{t=2}^H r_{it}^d (\theta_{it} -
\theta_{i,t-1})\bigr)$ over feasible drone cells $\mathcal{I}_d$ and planning horizon $H$. -/
def maxCovRoutingObj {S : ℕ} (Id : Finset GridPoint) (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    (sched : DroneRoutingSchedule S) : ℝ :=
  ∑ i ∈ Id,
    (rd i 1 * sched.covered i 1 +
      ∑ t ∈ Finset.Icc 2 H, rd i t * (sched.covered i t - sched.covered i (t - 1)))

/-- Definitional unfolding of `WildfireDetection.maxCovRoutingObj`. -/
lemma maxCovRoutingObj_def {S : ℕ} (Id : Finset GridPoint) (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    (sched : DroneRoutingSchedule S) :
    maxCovRoutingObj Id H rd sched =
      ∑ i ∈ Id,
        (rd i 1 * sched.covered i 1 +
          ∑ t ∈ Finset.Icc 2 H, rd i t * (sched.covered i t - sched.covered i (t - 1))) := rfl

/-- Over an empty drone-cell domain, `WildfireDetection.maxCovRoutingObj` vanishes. -/
@[simp, grind =] lemma maxCovRoutingObj_empty {S : ℕ} (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    (sched : DroneRoutingSchedule S) :
    maxCovRoutingObj ∅ H rd sched = 0 := by
  simp [maxCovRoutingObj_def]

/-- At horizon $H = 1$, `WildfireDetection.maxCovRoutingObj` reduces to the step-$1$ weighted
coverage sum $\sum_{i \in \mathcal{I}_d} r_{i1}^d \theta_{i1}$. -/
lemma maxCovRoutingObj_one {S : ℕ} (Id : Finset GridPoint) (rd : GridPoint → ℕ → ℝ)
    (sched : DroneRoutingSchedule S) :
    maxCovRoutingObj Id 1 rd sched = ∑ i ∈ Id, rd i 1 * sched.covered i 1 := by
  simp [maxCovRoutingObj_def]

/-- Literal transcription of the displayed maximum-coverage drone routing constraints and
initialization conditions on domain $\mathcal{I}_d$, placed sensors $\mathcal{G}$, placed chargers
$\mathcal{C}$, planning horizon $H$, total horizon $T$, station capacity $n_d$, maximum endurance
$B_{\max}$, and distinguished cell $i_{\mathrm{ref}}$ representing index $1$ in $\theta_{1t}$. -/
def IsLiteralEq2Routing {S : ℕ} (Id G C : Finset GridPoint) (hC : C.Nonempty)
    (H T nd Bmax : ℕ) (iRef : GridPoint) (sched : DroneRoutingSchedule S) : Prop :=
  IsBinaryRoutingSchedule sched ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1) ∧
    (∀ t ∈ Finset.Icc 2 H, ∀ s, (∑ i ∈ Id, sched.fly i t s) + ∑ i ∈ C, sched.charge i t s = 1) ∧
    (∀ i ∈ C, ∀ t ∈ Finset.Icc 2 H, ∑ s, sched.charge i t s ≤ nd) ∧
    (∀ j ∈ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.charge j (t + 1) s + sched.fly j (t + 1) s ≤
      (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) + sched.charge j t s) ∧
    (∀ j ∈ Id \ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s,
      sched.fly j (t + 1) s ≤ ∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) ∧
    (∀ t ∈ Finset.Icc 1 H, ∀ s, 0 ≤ sched.battery t s ∧ sched.battery t s ≤ (Bmax : ℤ)) ∧
    (∀ t ∈ Finset.Icc 1 H, ∀ s,
      (Bmax : ℤ) * (∑ i ∈ C, (sched.charge i t s : ℤ)) ≤ sched.battery t s) ∧
    (∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.battery (t + 1) s ≤
      sched.battery t s - 1 + ((Bmax : ℤ) + 1) * ∑ j ∈ C, (sched.charge j (t + 1) s : ℤ)) ∧
    (∀ i ∈ Id, ∀ s,
      (nearestChargerLInfDist C hC i : ℤ) * (sched.fly i T s : ℤ) ≤ sched.battery T s) ∧
    (∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 T, ∀ s, (sched.fly i t s : ℝ) ≤ sched.covered i t) ∧
    (∀ t ∈ Finset.Icc 1 H, sched.covered iRef t ≤ ∑ s, (sched.fly iRef t s : ℝ)) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
      sched.covered i t ≤ (∑ s, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H, sched.covered i (t - 1) ≤ sched.covered i t) ∧
    (∀ s, (∑ i ∈ C, sched.fly i 1 s) + ∑ i ∈ C, sched.charge i 1 s = 1) ∧
    (∀ i ∈ C, ∑ s, (sched.fly i 1 s + sched.charge i 1 s) ≤ nd) ∧
    (∀ s, sched.battery 1 s = (Bmax : ℤ))

/-- Characterization of `WildfireDetection.IsLiteralEq2Routing`. -/
@[simp, grind =] lemma isLiteralEq2Routing_iff {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H T nd Bmax : ℕ} {iRef : GridPoint} {sched : DroneRoutingSchedule S} :
    IsLiteralEq2Routing Id G C hC H T nd Bmax iRef sched ↔
      IsBinaryRoutingSchedule sched ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1) ∧
        (∀ t ∈ Finset.Icc 2 H, ∀ s,
          (∑ i ∈ Id, sched.fly i t s) + ∑ i ∈ C, sched.charge i t s = 1) ∧
        (∀ i ∈ C, ∀ t ∈ Finset.Icc 2 H, ∑ s, sched.charge i t s ≤ nd) ∧
        (∀ j ∈ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s,
          sched.charge j (t + 1) s + sched.fly j (t + 1) s ≤
            (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) + sched.charge j t s) ∧
        (∀ j ∈ Id \ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s,
          sched.fly j (t + 1) s ≤ ∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) ∧
        (∀ t ∈ Finset.Icc 1 H, ∀ s, 0 ≤ sched.battery t s ∧ sched.battery t s ≤ (Bmax : ℤ)) ∧
        (∀ t ∈ Finset.Icc 1 H, ∀ s,
          (Bmax : ℤ) * (∑ i ∈ C, (sched.charge i t s : ℤ)) ≤ sched.battery t s) ∧
        (∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.battery (t + 1) s ≤
          sched.battery t s - 1 + ((Bmax : ℤ) + 1) * ∑ j ∈ C, (sched.charge j (t + 1) s : ℤ)) ∧
        (∀ i ∈ Id, ∀ s,
          (nearestChargerLInfDist C hC i : ℤ) * (sched.fly i T s : ℤ) ≤ sched.battery T s) ∧
        (∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 T, ∀ s, (sched.fly i t s : ℝ) ≤ sched.covered i t) ∧
        (∀ t ∈ Finset.Icc 1 H, sched.covered iRef t ≤ ∑ s, (sched.fly iRef t s : ℝ)) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
          sched.covered i t ≤ (∑ s, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H, sched.covered i (t - 1) ≤ sched.covered i t) ∧
        (∀ s, (∑ i ∈ C, sched.fly i 1 s) + ∑ i ∈ C, sched.charge i 1 s = 1) ∧
        (∀ i ∈ C, ∑ s, (sched.fly i 1 s + sched.charge i 1 s) ≤ nd) ∧
        (∀ s, sched.battery 1 s = (Bmax : ℤ)) := Iff.rfl

/-- Concrete $8$-sensor witness set $\{(2m, 11) \mid 0 \le m < 8\} \subseteq [0, 29]^2$ on
`WildfireDetection.table5Layout`. -/
def table5SensorWitness : Finset GridPoint :=
  (Finset.range 8).image (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11)

/-- Definitional unfolding of `WildfireDetection.table5SensorWitness`. -/
lemma table5SensorWitness_def :
    table5SensorWitness =
      (Finset.range 8).image (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11) := rfl

/-- Concrete $2$-charger witness set $\{(0, 0), (29, 29)\} \subseteq [0, 29]^2$ on
`WildfireDetection.table5Layout`. -/
def table5ChargerWitness : Finset GridPoint :=
  {mkGridPoint 0 0, mkGridPoint 29 29}

/-- Definitional unfolding of `WildfireDetection.table5ChargerWitness`. -/
lemma table5ChargerWitness_def :
    table5ChargerWitness = {mkGridPoint 0 0, mkGridPoint 29 29} := rfl

/-- Nonemptiness of `WildfireDetection.table5ChargerWitness`. -/
lemma table5ChargerWitness_nonempty : table5ChargerWitness.Nonempty := by
  rw [table5ChargerWitness_def]; exact Finset.insert_nonempty _ _

/-- Subset and cardinality properties of `WildfireDetection.table5SensorWitness` and
`WildfireDetection.table5ChargerWitness` on `WildfireDetection.table5Layout`. -/
lemma table5Witness_subset_and_card :
    table5SensorWitness ⊆ table5Layout.droneCells ∧
      table5ChargerWitness ⊆ table5Layout.droneCells ∧
      table5SensorWitness.card = table5Layout.maxSensors ∧
      table5ChargerWitness.card = table5Layout.maxChargers := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [table5SensorWitness_def] at hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hm
    rw [table5Layout_droneCells, Combinatorics.Grid.GenIntRect.mem_toFinset]
    intro k
    fin_cases k
    · simp; omega
    · simp
  · intro i hi
    rw [table5ChargerWitness_def, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [table5Layout_droneCells, Combinatorics.Grid.GenIntRect.mem_toFinset]
    rcases hi with rfl | rfl <;> (intro k; fin_cases k <;> simp)
  · rw [table5SensorWitness_def, table5Layout_maxSensors]
    have hinj : Function.Injective (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11) := fun m₁ m₂ h ↦ by
      have h0 := (mkGridPoint_inj.mp h).1; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · rw [table5ChargerWitness_def, table5Layout_maxChargers, Finset.card_pair]
    simp [mkGridPoint_inj]

private lemma notMem_table5Witness_of_coord {x y : ℤ} (hy11 : y ≠ 11)
    (hne0 : x ≠ 0 ∨ y ≠ 0) (hne29 : x ≠ 29 ∨ y ≠ 29) :
    mkGridPoint x y ∉ table5SensorWitness ∪ table5ChargerWitness := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hS | hC
  · rw [table5SensorWitness_def, Finset.mem_image] at hS
    obtain ⟨_, _, heq⟩ := hS; exact hy11 (mkGridPoint_inj.mp heq).2.symm
  · rw [table5ChargerWitness_def, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with h0 | h29
    · have ⟨hx, hy⟩ := mkGridPoint_inj.mp h0; rcases hne0 with h | h <;> exact h (by assumption)
    · have ⟨hx, hy⟩ := mkGridPoint_inj.mp h29; rcases hne29 with h | h <;> exact h (by assumption)

/-- Statement discrepancy 3a on `WildfireDetection.table5Layout` ($S = 2$, $n_d = 2$,
$H = T = 10$, $B_{\max} = 1$, $|\mathcal{G}| = 8$, $|\mathcal{C}| = 2$): for any reference cell
$i_{\mathrm{ref}}$, there exists a routing schedule satisfying
`WildfireDetection.IsLiteralEq2Routing` in which no drone ever flies ($a \equiv 0$), yet every
cell in $\mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C} \cup \{i_{\mathrm{ref}}\})$ is
assigned full coverage $\theta_{it} = 1$ and earns strictly positive coverage objective under unit
risk. -/
theorem discrepancy3a_literal_unvisited_full_coverage (iRef : GridPoint) :
    ∃ sched : DroneRoutingSchedule 2,
      IsLiteralEq2Routing table5Layout.droneCells table5SensorWitness table5ChargerWitness
        table5ChargerWitness_nonempty table5Layout.horizon 10
        table5Layout.maxDronesPerCharger table5Layout.maxBattery iRef sched ∧
      (∀ (i : GridPoint) (t : ℕ) (s : Fin 2), sched.fly i t s = 0) ∧
      (∀ i ∈ table5Layout.droneCells \ (table5SensorWitness ∪ table5ChargerWitness ∪ {iRef}),
        ∀ t ∈ Finset.Icc 1 table5Layout.horizon, sched.covered i t = 1) ∧
      0 < maxCovRoutingObj table5Layout.droneCells table5Layout.horizon (fun _ _ ↦ 1) sched := by
  let unvis := table5Layout.droneCells \ (table5SensorWitness ∪ table5ChargerWitness ∪ {iRef})
  let c₀ := mkGridPoint 0 0
  have hc₀ : c₀ ∈ table5ChargerWitness := by
    rw [table5ChargerWitness_def]; exact Finset.mem_insert_self _ _
  let sched : DroneRoutingSchedule 2 :=
    { fly := fun _ _ _ ↦ 0, charge := fun i _ _ ↦ if i = c₀ then 1 else 0
      battery := fun _ _ ↦ 1, covered := fun i _ ↦ if i ∈ unvis then 1 else 0 }
  have hsumC : ∀ (t : ℕ) (s : Fin 2), ∑ i ∈ table5ChargerWitness, sched.charge i t s = 1 := by
    intro t s; simp [sched, hc₀]
  have hsumCZ : ∀ (t : ℕ) (s : Fin 2),
      ∑ i ∈ table5ChargerWitness, (sched.charge i t s : ℤ) = 1 := fun t s ↦ by
    exact_mod_cast hsumC t s
  refine ⟨sched, ?_, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · rw [isLiteralEq2Routing_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isBinaryRoutingSchedule_iff]
      exact ⟨fun _ _ _ ↦ Or.inl rfl, fun i _ _ ↦ by dsimp [sched]; split_ifs <;> simp⟩
    · intro i _ t _; dsimp [sched]; split_ifs <;> constructor <;> norm_num
    · intro t _ s; simp [sched, hsumC t s]
    · intro i _ t _; rw [table5Layout_maxDronesPerCharger, Fin.sum_univ_two]
      dsimp [sched]; split_ifs <;> omega
    · intro j _ t _ s; simp [sched]
    · intro j _ t _ s; simp [sched]
    · intro t _ s; rw [table5Layout_maxBattery]; dsimp [sched]; omega
    · intro t _ s; rw [table5Layout_maxBattery, hsumCZ t s]; dsimp [sched]; omega
    · intro t _ s; rw [table5Layout_maxBattery, hsumCZ (t + 1) s]; dsimp [sched]; omega
    · intro i _ s; simp [sched]
    · intro i hi t _; rw [Finset.mem_inter] at hi
      have hnot : i ∉ unvis := fun hmem ↦
        (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union.mpr (Or.inl hi.2))
      dsimp [sched]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    · intro i _ t _ s; dsimp [sched]; split_ifs <;> norm_num
    · intro t _
      have hnot : iRef ∉ unvis := fun hmem ↦
        (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _)))
      dsimp [sched]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; norm_num
    · intro i _ t _; dsimp [sched]; split_ifs <;> norm_num
    · intro i _ t _; dsimp [sched]; split_ifs <;> norm_num
    · intro s; simp [sched, hsumC 1 s]
    · intro i _; rw [table5Layout_maxDronesPerCharger, Fin.sum_univ_two]
      dsimp [sched]; split_ifs <;> omega
    · intro s; rw [table5Layout_maxBattery]; rfl
  · intro i hi t _; dsimp [sched]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim
  · rw [maxCovRoutingObj_def]
    have hnonneg : ∀ i ∈ table5Layout.droneCells,
        0 ≤ (1 : ℝ) * sched.covered i 1 +
          ∑ t ∈ Finset.Icc 2 table5Layout.horizon,
            (1 : ℝ) * (sched.covered i t - sched.covered i (t - 1)) := fun i _ ↦ by
      have hcov : 0 ≤ sched.covered i 1 := by dsimp [sched]; split_ifs <;> norm_num
      rw [Finset.sum_eq_zero fun _ _ ↦ by simp [sched]]; linarith
    have hex : ∃ p, p ∈ unvis := by
      by_cases h1 : mkGridPoint 0 1 = iRef
      · refine ⟨mkGridPoint 0 2, Finset.mem_sdiff.mpr ⟨by
          rw [table5Layout_droneCells, Combinatorics.Grid.GenIntRect.mem_toFinset]
          intro k; fin_cases k <;> simp, fun hmem ↦ ?_⟩⟩
        rcases Finset.mem_union.mp hmem with hGC | hsingle
        · exact notMem_table5Witness_of_coord (by omega) (Or.inr (by omega))
            (Or.inl (by omega)) hGC
        · rw [Finset.mem_singleton, ← h1, mkGridPoint_inj] at hsingle; omega
      · refine ⟨mkGridPoint 0 1, Finset.mem_sdiff.mpr ⟨by
          rw [table5Layout_droneCells, Combinatorics.Grid.GenIntRect.mem_toFinset]
          intro k; fin_cases k <;> simp, fun hmem ↦ ?_⟩⟩
        rcases Finset.mem_union.mp hmem with hGC | hsingle
        · exact notMem_table5Witness_of_coord (by omega) (Or.inr (by omega))
            (Or.inl (by omega)) hGC
        · exact h1 (Finset.mem_singleton.mp hsingle)
    obtain ⟨p, hp⟩ := hex
    have hp_val : (1 : ℝ) * sched.covered p 1 +
        ∑ t ∈ Finset.Icc 2 table5Layout.horizon,
          (1 : ℝ) * (sched.covered p t - sched.covered p (t - 1)) = 1 := by
      rw [Finset.sum_eq_zero fun _ _ ↦ by simp [sched]]
      dsimp [sched]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]; ring
    linarith [Finset.single_le_sum hnonneg (Finset.mem_sdiff.mp hp).1]

/-- Statement discrepancy 3b: under `WildfireDetection.IsLiteralEq2Routing` with
$\mathcal{C} \subseteq \mathcal{I}_d$, $1 \le H \le T$, and no initial flight outside
$\mathcal{C}$ at $t = 1$, zero coverage on $\mathcal{C}$ combined with universal flight-to-coverage
forcing and the omission of charger departures in the non-station transition bound forces
$a_{its} = 0$ across all $t \in \{1, \dots, H\}$, $i \in \mathcal{I}_d$, and $s \in \mathcal{S}$. -/
theorem discrepancy3b_literal_station_departure_blocked {S : ℕ}
    {Id G C : Finset GridPoint} {hC : C.Nonempty} {H T nd Bmax : ℕ} {iRef : GridPoint}
    {sched : DroneRoutingSchedule S}
    (hlit : IsLiteralEq2Routing Id G C hC H T nd Bmax iRef sched)
    (hCsub : C ⊆ Id) (hH : 1 ≤ H) (hHT : H ≤ T)
    (hinit : ∀ j ∈ Id \ C, ∀ s : Fin S, sched.fly j 1 s = 0) :
    ∀ t ∈ Finset.Icc 1 H, ∀ i ∈ Id, ∀ s : Fin S, sched.fly i t s = 0 := by
  obtain ⟨_, _, _, _, _, h2e, _, _, _, _, h2l, h2m, _⟩ := isLiteralEq2Routing_iff.mp hlit
  have hflyC : ∀ t ∈ Finset.Icc 1 H, ∀ i ∈ C, ∀ s : Fin S, sched.fly i t s = 0 := by
    intro t ht i hiC s
    have hcov0 := h2l i (Finset.mem_inter.mpr ⟨hCsub hiC, Finset.mem_union_right G hiC⟩) t ht
    have hle : (sched.fly i t s : ℝ) ≤ 0 := by
      simpa [hcov0] using h2m i (hCsub hiC) t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans hHT⟩) s
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  intro t ht; rw [Finset.mem_Icc] at ht; obtain ⟨ht1, htH⟩ := ht
  induction t, ht1 using Nat.le_induction with
  | base =>
    intro i hi s; by_cases hiC : i ∈ C
    · exact hflyC 1 (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩) i hiC s
    · exact hinit i (Finset.mem_sdiff.mpr ⟨hi, hiC⟩) s
  | succ t ht1 ih =>
    intro i hi s; by_cases hiC : i ∈ C
    · exact hflyC (t + 1) (Finset.mem_Icc.mpr ⟨by omega, htH⟩) i hiC s
    · have hstep := h2e i (Finset.mem_sdiff.mpr ⟨hi, hiC⟩) t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩) s
      have hsum0 : ∑ k ∈ Id ∩ Combinatorics.Grid.intLInfBall i 1, sched.fly k t s = 0 :=
        Finset.sum_eq_zero fun k hk ↦ ih (by omega) k (Finset.mem_inter.mp hk).1 s
      rw [hsum0] at hstep; exact Nat.eq_zero_of_le_zero hstep

/-- Window-level operational, single-hop $\ell_\infty$ transition, battery recharge/depletion, and
terminal no-suicide return feasibility on $\{1, \dots, H\}$ over drone cells $\mathcal{I}_d$ and
charging stations $\mathcal{C}$. -/
def IsDroneTrajectoryFeasible {S : ℕ} (Id C : Finset GridPoint) (hC : C.Nonempty)
    (H nd Bmax : ℕ) (sched : DroneRoutingSchedule S) : Prop :=
  IsBinaryRoutingSchedule sched ∧
    (∀ t ∈ Finset.Icc 1 H, ∀ s, (∑ i ∈ Id, sched.fly i t s) + ∑ i ∈ C, sched.charge i t s = 1) ∧
    (∀ i ∈ C, ∀ t ∈ Finset.Icc 2 H, ∑ s, sched.charge i t s ≤ nd) ∧
    (∀ j ∈ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.charge j (t + 1) s + sched.fly j (t + 1) s ≤
      (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) + sched.charge j t s) ∧
    (∀ j ∈ Id \ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.fly j (t + 1) s ≤
      (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) +
        ∑ i ∈ C ∩ Combinatorics.Grid.intLInfBall j 1, sched.charge i t s) ∧
    (∀ t ∈ Finset.Icc 1 H, ∀ s, 0 ≤ sched.battery t s ∧ sched.battery t s ≤ (Bmax : ℤ)) ∧
    (∀ t ∈ Finset.Icc 1 H, ∀ s,
      (Bmax : ℤ) * (∑ i ∈ C, (sched.charge i t s : ℤ)) ≤ sched.battery t s) ∧
    (∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.battery (t + 1) s ≤
      sched.battery t s - 1 + ((Bmax : ℤ) + 1) * ∑ j ∈ C, (sched.charge j (t + 1) s : ℤ)) ∧
    (∀ i ∈ Id, ∀ s,
      (nearestChargerLInfDist C hC i : ℤ) * (sched.fly i H s : ℤ) ≤ sched.battery H s)

/-- Characterization of `WildfireDetection.IsDroneTrajectoryFeasible`. -/
@[simp, grind =] lemma isDroneTrajectoryFeasible_iff {S : ℕ} {Id C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S} :
    IsDroneTrajectoryFeasible Id C hC H nd Bmax sched ↔
      IsBinaryRoutingSchedule sched ∧
        (∀ t ∈ Finset.Icc 1 H, ∀ s,
          (∑ i ∈ Id, sched.fly i t s) + ∑ i ∈ C, sched.charge i t s = 1) ∧
        (∀ i ∈ C, ∀ t ∈ Finset.Icc 2 H, ∑ s, sched.charge i t s ≤ nd) ∧
        (∀ j ∈ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s,
          sched.charge j (t + 1) s + sched.fly j (t + 1) s ≤
            (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) + sched.charge j t s) ∧
        (∀ j ∈ Id \ C, ∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.fly j (t + 1) s ≤
          (∑ i ∈ Id ∩ Combinatorics.Grid.intLInfBall j 1, sched.fly i t s) +
            ∑ i ∈ C ∩ Combinatorics.Grid.intLInfBall j 1, sched.charge i t s) ∧
        (∀ t ∈ Finset.Icc 1 H, ∀ s, 0 ≤ sched.battery t s ∧ sched.battery t s ≤ (Bmax : ℤ)) ∧
        (∀ t ∈ Finset.Icc 1 H, ∀ s,
          (Bmax : ℤ) * (∑ i ∈ C, (sched.charge i t s : ℤ)) ≤ sched.battery t s) ∧
        (∀ t ∈ Finset.Icc 1 (H - 1), ∀ s, sched.battery (t + 1) s ≤
          sched.battery t s - 1 + ((Bmax : ℤ) + 1) * ∑ j ∈ C, (sched.charge j (t + 1) s : ℤ)) ∧
        (∀ i ∈ Id, ∀ s,
          (nearestChargerLInfDist C hC i : ℤ) * (sched.fly i H s : ℤ) ≤ sched.battery H s) :=
  Iff.rfl

/-- Repaired maximum-coverage drone routing MILP feasibility predicate over drone cells
$\mathcal{I}_d$, placed sensors $\mathcal{G}$, placed charging stations $\mathcal{C}$, planning
horizon $H$, station drone capacity $n_d$, and maximum battery endurance $B_{\max}$. -/
def IsRepairedMaxCovRouting {S : ℕ} (Id G C : Finset GridPoint) (hC : C.Nonempty)
    (H nd Bmax : ℕ) (sched : DroneRoutingSchedule S) : Prop :=
  IsDroneTrajectoryFeasible Id C hC H nd Bmax sched ∧
    (∀ s : Fin S, (∑ i ∈ C, sched.fly i 1 s) + ∑ i ∈ C, sched.charge i 1 s = 1) ∧
    (∀ i ∈ C, ∑ s : Fin S, (sched.fly i 1 s + sched.charge i 1 s) ≤ nd) ∧
    (∀ s : Fin S, sched.battery 1 s = (Bmax : ℤ)) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1) ∧
    (∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0) ∧
    (∀ i ∈ Id \ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, ∀ s : Fin S,
      (sched.fly i t s : ℝ) ≤ sched.covered i t) ∧
    (∀ i ∈ Id, sched.covered i 1 ≤ ∑ s : Fin S, (sched.fly i 1 s : ℝ)) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
      sched.covered i t ≤ (∑ s : Fin S, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) ∧
    (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H, sched.covered i (t - 1) ≤ sched.covered i t)

/-- Characterization of `WildfireDetection.IsRepairedMaxCovRouting`. -/
@[simp, grind =] lemma isRepairedMaxCovRouting_iff {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S} :
    IsRepairedMaxCovRouting Id G C hC H nd Bmax sched ↔
      IsDroneTrajectoryFeasible Id C hC H nd Bmax sched ∧
        (∀ s : Fin S, (∑ i ∈ C, sched.fly i 1 s) + ∑ i ∈ C, sched.charge i 1 s = 1) ∧
        (∀ i ∈ C, ∑ s : Fin S, (sched.fly i 1 s + sched.charge i 1 s) ≤ nd) ∧
        (∀ s : Fin S, sched.battery 1 s = (Bmax : ℤ)) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1) ∧
        (∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0) ∧
        (∀ i ∈ Id \ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, ∀ s : Fin S,
          (sched.fly i t s : ℝ) ≤ sched.covered i t) ∧
        (∀ i ∈ Id, sched.covered i 1 ≤ ∑ s : Fin S, (sched.fly i 1 s : ℝ)) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
          sched.covered i t ≤ (∑ s : Fin S, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) ∧
        (∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H, sched.covered i (t - 1) ≤ sched.covered i t) :=
  Iff.rfl

end MaxCovObjectiveAndMILP

section CumulativeVisitAndIntegrality

/-- Decidability of whether at least one drone in `Fin S` flies at cell `i` at step `τ`. -/
instance instDecidableExistsDroneFly {S : ℕ} (fly : GridPoint → ℕ → Fin S → ℕ)
    (i : GridPoint) (τ : ℕ) : Decidable (∃ s : Fin S, fly i τ s = 1) :=
  @Fintype.decidableExistsFintype (Fin S) (fun s ↦ fly i τ s = 1) (fun _ ↦ inferInstance)
    inferInstance

/-- Decidability of whether cell `i` is visited by some drone during `{1, ..., t}`. -/
instance instDecidableExistsStepDroneFly {S : ℕ} (fly : GridPoint → ℕ → Fin S → ℕ)
    (t : ℕ) (i : GridPoint) : Decidable (∃ τ ∈ Finset.Icc 1 t, ∃ s : Fin S, fly i τ s = 1) :=
  Finset.decidableExistsAndFinset

/-- Predicate decidability for filtering cells visited by a drone during `{1, ..., t}`. -/
instance instDecidablePredVisitedByHorizon {S : ℕ} (fly : GridPoint → ℕ → Fin S → ℕ) (t : ℕ) :
    DecidablePred (fun i : GridPoint ↦ ∃ τ ∈ Finset.Icc 1 t, ∃ s : Fin S, fly i τ s = 1) :=
  fun i ↦ instDecidableExistsStepDroneFly fly t i

/-- Predicate decidability for filtering uncovered cells visited during `{1, ..., t}`. -/
instance instDecidablePredUncoveredVisited {S : ℕ} (G C : Finset GridPoint)
    (fly : GridPoint → ℕ → Fin S → ℕ) (t : ℕ) :
    DecidablePred (fun i : GridPoint ↦
      i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 t, ∃ s : Fin S, fly i τ s = 1) :=
  fun _ ↦ inferInstance

/-- Cumulative binary drone-visit indicator at grid cell $i$ and step $t$: equals $1$ if
$i \notin \mathcal{G} \cup \mathcal{C}$ and some drone $s$ flies at cell $i$ at some step
$\tau \in \{1, \dots, t\}$, and $0$ otherwise. -/
def cumulDroneVisited {S : ℕ} (G C : Finset GridPoint) (fly : GridPoint → ℕ → Fin S → ℕ)
    (i : GridPoint) (t : ℕ) : ℝ :=
  if i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 t, ∃ s : Fin S, fly i τ s = 1 then 1 else 0

/-- Definitional unfolding of `WildfireDetection.cumulDroneVisited`. -/
lemma cumulDroneVisited_def {S : ℕ} (G C : Finset GridPoint) (fly : GridPoint → ℕ → Fin S → ℕ)
    (i : GridPoint) (t : ℕ) :
    cumulDroneVisited G C fly i t =
      if i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 t, ∃ s : Fin S, fly i τ s = 1 then 1 else 0 := rfl

/-- `WildfireDetection.cumulDroneVisited` always takes binary values in $\{0, 1\}$. -/
lemma cumulDroneVisited_eq_zero_or_one {S : ℕ} (G C : Finset GridPoint)
    (fly : GridPoint → ℕ → Fin S → ℕ) (i : GridPoint) (t : ℕ) :
    cumulDroneVisited G C fly i t = 0 ∨ cumulDroneVisited G C fly i t = 1 := by
  rw [cumulDroneVisited_def]; split_ifs <;> simp

/-- Unit-interval bounds $0 \le \mathrm{cumulDroneVisited} \le 1$. -/
lemma cumulDroneVisited_mem_Icc {S : ℕ} (G C : Finset GridPoint)
    (fly : GridPoint → ℕ → Fin S → ℕ) (i : GridPoint) (t : ℕ) :
    0 ≤ cumulDroneVisited G C fly i t ∧ cumulDroneVisited G C fly i t ≤ 1 := by
  rcases cumulDroneVisited_eq_zero_or_one G C fly i t with h | h <;> rw [h] <;> norm_num

/-- On $\mathcal{G} \cup \mathcal{C}$, `WildfireDetection.cumulDroneVisited` vanishes. -/
@[simp, grind =] lemma cumulDroneVisited_of_mem_union {S : ℕ} {G C : Finset GridPoint}
    (fly : GridPoint → ℕ → Fin S → ℕ) {i : GridPoint} (hi : i ∈ G ∪ C) (t : ℕ) :
    cumulDroneVisited G C fly i t = 0 := by
  rw [cumulDroneVisited_def, ite_eq_right (fun h ↦ h.1 hi)]

/-- At step $0$, `WildfireDetection.cumulDroneVisited` vanishes because $\{1, \dots, 0\} =
\emptyset$. -/
@[simp, grind =] lemma cumulDroneVisited_zero {S : ℕ} (G C : Finset GridPoint)
    (fly : GridPoint → ℕ → Fin S → ℕ) (i : GridPoint) :
    cumulDroneVisited G C fly i 0 = 0 := by simp [cumulDroneVisited_def]

/-- Temporal monotonicity of `WildfireDetection.cumulDroneVisited`. -/
lemma cumulDroneVisited_mono_time {S : ℕ} (G C : Finset GridPoint)
    (fly : GridPoint → ℕ → Fin S → ℕ) (i : GridPoint) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    cumulDroneVisited G C fly i t₁ ≤ cumulDroneVisited G C fly i t₂ := by
  rw [cumulDroneVisited_def, cumulDroneVisited_def]
  by_cases h1 : i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 t₁, ∃ s : Fin S, fly i τ s = 1
  · obtain ⟨hi, τ, hτ, s, hs⟩ := h1
    have h2 : i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 t₂, ∃ s : Fin S, fly i τ s = 1 :=
      ⟨hi, τ, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2.trans ht⟩,
        s, hs⟩
    rw [ite_eq_left ⟨hi, τ, hτ, s, hs⟩, ite_eq_left h2]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

private lemma covered_le_cumulDroneVisited_aux {S : ℕ} {Id G C : Finset GridPoint} {H : ℕ}
    {sched : DroneRoutingSchedule S} (hbin : IsBinaryRoutingSchedule sched)
    (hbnd : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1)
    (h2l : ∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0)
    (h2n : ∀ i ∈ Id, sched.covered i 1 ≤ ∑ s : Fin S, (sched.fly i 1 s : ℝ))
    (h2o : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
      sched.covered i t ≤ (∑ s : Fin S, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) :
    ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, sched.covered i t ≤ cumulDroneVisited G C sched.fly i t := by
  intro i hi t ht
  by_cases hiGC : i ∈ G ∪ C
  · rw [h2l i (Finset.mem_inter.mpr ⟨hi, hiGC⟩) t ht, cumulDroneVisited_of_mem_union _ hiGC]
  · rw [cumulDroneVisited_def]; split_ifs with hvis
    · exact (hbnd i hi t ht).2
    · push Not at hvis; have hno := hvis hiGC
      have hfly0 : ∀ u, 1 ≤ u → u ≤ t → ∑ s : Fin S, (sched.fly i u s : ℝ) = 0 := fun u hu1 hut ↦
        Finset.sum_eq_zero fun s _ ↦ by
          rcases (isBinaryRoutingSchedule_iff.mp hbin).1 i u s with h0 | h1
          · simp [h0]
          · exact (hno u (Finset.mem_Icc.mpr ⟨hu1, hut⟩) s h1).elim
      have hzero : ∀ u, 1 ≤ u → u ≤ t → sched.covered i u ≤ 0 := fun u hu1 hut ↦ by
        induction u, hu1 using Nat.le_induction with
        | base => linarith [h2n i hi, hfly0 1 le_rfl hut]
        | succ u hu1 ih =>
          have hstep := h2o i hi (u + 1) (Finset.mem_Icc.mpr ⟨by omega,
            hut.trans (Finset.mem_Icc.mp ht).2⟩)
          simp only [Nat.add_sub_cancel] at hstep
          linarith [ih (by omega), hfly0 (u + 1) (by omega) hut]
      exact hzero t (Finset.mem_Icc.mp ht).1 le_rfl

private lemma covered_mono_on_Icc {Id : Finset GridPoint} {H : ℕ} {cov : GridPoint → ℕ → ℝ}
    (h2p : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H, cov i (t - 1) ≤ cov i t)
    {i : GridPoint} (hi : i ∈ Id) {τ t : ℕ} (hτ1 : 1 ≤ τ) (hτt : τ ≤ t) (htH : t ≤ H) :
    cov i τ ≤ cov i t := by
  induction t, hτt using Nat.le_induction with
  | base => exact le_rfl
  | succ t hτt ih =>
    have hstep := h2p i hi (t + 1) (Finset.mem_Icc.mpr ⟨by omega, htH⟩)
    simp only [Nat.add_sub_cancel] at hstep; exact (ih (by omega)).trans hstep

/-- Exact LP-integrality identity for `WildfireDetection.IsRepairedMaxCovRouting`: although the
coverage variables $\theta_{it}$ are only constrained to the continuous interval $[0, 1]$, every
feasible repaired routing schedule satisfies $\theta_{it} = \mathrm{cumulDroneVisited}$ for all
$i \in \mathcal{I}_d$ and $t \in \{1, \dots, H\}$. -/
theorem covered_eq_cumulDroneVisited_of_repaired {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched) :
    ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H,
      sched.covered i t = cumulDroneVisited G C sched.fly i t := by
  rw [isRepairedMaxCovRouting_iff] at hrep
  obtain ⟨htraj, _, _, _, hbnd, h2l, h2m, h2n, h2o, h2p⟩ := hrep
  have hbin := (isDroneTrajectoryFeasible_iff.mp htraj).1
  intro i hi t ht
  apply le_antisymm
  · exact covered_le_cumulDroneVisited_aux hbin hbnd h2l h2n h2o i hi t ht
  · rw [cumulDroneVisited_def]
    split_ifs with hvis
    · obtain ⟨hiGC, τ, hτ, s, hfly1⟩ := hvis
      have hτ1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1
      have hτt : τ ≤ t := (Finset.mem_Icc.mp hτ).2
      have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
      have hτH : τ ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hτ1, hτt.trans htH⟩
      have h1 : (1 : ℝ) ≤ sched.covered i τ := by
        simpa [hfly1] using h2m i (Finset.mem_sdiff.mpr ⟨hi, hiGC⟩) τ hτH s
      exact h1.trans (covered_mono_on_Icc h2p hi hτ1 hτt htH)
    · exact (hbnd i hi t ht).1

/-- Every schedule satisfying `WildfireDetection.IsRepairedMaxCovRouting` automatically has binary
coverage values $\theta_{it} \in \{0, 1\}$ on $\mathcal{I}_d \times \{1, \dots, H\}$. -/
theorem covered_binary_of_repaired {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched) :
    ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0 ∨ sched.covered i t = 1 := by
  intro i hi t ht
  rw [covered_eq_cumulDroneVisited_of_repaired hrep i hi t ht]
  exact cumulDroneVisited_eq_zero_or_one G C sched.fly i t

/-- Joint binary-value and cumulative-visit characterization of $\theta_{it}$ for any schedule
satisfying `WildfireDetection.IsRepairedMaxCovRouting`. -/
theorem repairedCoverage_binary_eq_cumulDroneVisited {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched) :
    ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H,
      (sched.covered i t = 0 ∨ sched.covered i t = 1) ∧
        sched.covered i t = cumulDroneVisited G C sched.fly i t :=
  fun i hi t ht ↦
    ⟨covered_binary_of_repaired hrep i hi t ht,
      covered_eq_cumulDroneVisited_of_repaired hrep i hi t ht⟩

/-- Summation-by-parts (Abel transformation) identity for `WildfireDetection.maxCovRoutingObj`
whenever $1 \le H$. -/
theorem maxCovRoutingObj_summation_by_parts {S : ℕ} (Id : Finset GridPoint) {H : ℕ} (hH : 1 ≤ H)
    (rd : GridPoint → ℕ → ℝ) (sched : DroneRoutingSchedule S) :
    maxCovRoutingObj Id H rd sched =
      ∑ i ∈ Id,
        ((∑ t ∈ Finset.Icc 1 (H - 1), (rd i t - rd i (t + 1)) * sched.covered i t) +
          rd i H * sched.covered i H) := by
  rw [maxCovRoutingObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have hsplit : rd i 1 * sched.covered i 1 +
        ∑ t ∈ Finset.Icc 2 (m + 1), rd i t * (sched.covered i t - sched.covered i (t - 1)) =
        (rd i 1 * sched.covered i 1 +
          ∑ t ∈ Finset.Icc 2 m, rd i t * (sched.covered i t - sched.covered i (t - 1))) +
          rd i (m + 1) * (sched.covered i (m + 1) - sched.covered i m) := by
      rw [hIcc2, Finset.sum_insert hnot2, Nat.add_sub_cancel]; ring
    rw [hsplit, ih, Nat.add_sub_cancel, hIcc1, Finset.sum_insert hnot1]
    ring

/-- Under a temporally static risk map $r_{it}^d = r_i^s$ on $\{1, \dots, H\}$ ($1 \le H$),
`WildfireDetection.maxCovRoutingObj` telescopes to the terminal risk-weighted coverage
$\sum_{i \in \mathcal{I}_d} r_i^s \theta_{iH}$. -/
theorem maxCovRoutingObj_static_telescopes {S : ℕ} (Id : Finset GridPoint) {H : ℕ} (hH : 1 ≤ H)
    (rd : GridPoint → ℕ → ℝ) (rs : GridPoint → ℝ)
    (hstat : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, rd i t = rs i)
    (sched : DroneRoutingSchedule S) :
    maxCovRoutingObj Id H rd sched = ∑ i ∈ Id, rs i * sched.covered i H := by
  rw [maxCovRoutingObj_summation_by_parts Id hH rd sched]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmid : ∑ t ∈ Finset.Icc 1 (H - 1), (rd i t - rd i (t + 1)) * sched.covered i t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht1 : t ∈ Finset.Icc 1 H :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    have ht2 : t + 1 ∈ Finset.Icc 1 H :=
      Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    rw [hstat i hi t ht1, hstat i hi (t + 1) ht2, sub_self, zero_mul]
  rw [hmid, zero_add, hstat i hi H (Finset.mem_Icc.mpr ⟨hH, le_rfl⟩)]

/-- Monotonicity of `WildfireDetection.maxCovRoutingObj` in the coverage profile $\theta$ whenever
$1 \le H$, terminal risk is nonnegative ($r_{iH}^d \ge 0$), and risk is temporally nonincreasing
($r_{i,t+1}^d \le r_{it}^d$). -/
theorem maxCovRoutingObj_mono_covered_of_antitone_risk {S : ℕ} (Id : Finset GridPoint) {H : ℕ}
    (hH : 1 ≤ H) (rd : GridPoint → ℕ → ℝ)
    (hnonneg : ∀ i ∈ Id, 0 ≤ rd i H)
    (hanti : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 (H - 1), rd i (t + 1) ≤ rd i t)
    {sched₁ sched₂ : DroneRoutingSchedule S}
    (hcov : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, sched₁.covered i t ≤ sched₂.covered i t) :
    maxCovRoutingObj Id H rd sched₁ ≤ maxCovRoutingObj Id H rd sched₂ := by
  rw [maxCovRoutingObj_summation_by_parts Id hH rd sched₁,
    maxCovRoutingObj_summation_by_parts Id hH rd sched₂]
  refine Finset.sum_le_sum fun i hi ↦ add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun t ht ↦ ?_
    have hdiff : 0 ≤ rd i t - rd i (t + 1) := sub_nonneg.mpr (hanti i hi t ht)
    have htH : t ∈ Finset.Icc 1 H :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    exact mul_le_mul_of_nonneg_left (hcov i hi t htH) hdiff
  · exact mul_le_mul_of_nonneg_left
      (hcov i hi H (Finset.mem_Icc.mpr ⟨hH, le_rfl⟩)) (hnonneg i hi)

/-- LP-rounding optimality for continuous coverage relaxations under temporally nonincreasing risk:
for any trajectory-feasible, station-initialized schedule whose continuous coverage $\theta \in
[0, 1]$ satisfies the upper-coverage bounds, replacing $\theta$ by the binary cumulative-visit
indicator `WildfireDetection.cumulDroneVisited` achieves full
`WildfireDetection.IsRepairedMaxCovRouting` feasibility and weakly improves
`WildfireDetection.maxCovRoutingObj`. -/
theorem lp_integrality_of_antitone_risk {S : ℕ} {Id G C : Finset GridPoint} {hC : C.Nonempty}
    {H nd Bmax : ℕ} (hH : 1 ≤ H) {rd : GridPoint → ℕ → ℝ}
    (hnonneg : ∀ i ∈ Id, 0 ≤ rd i H)
    (hanti : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 (H - 1), rd i (t + 1) ≤ rd i t)
    {sched : DroneRoutingSchedule S}
    (htraj : IsDroneTrajectoryFeasible Id C hC H nd Bmax sched)
    (h3 : ∀ s : Fin S, (∑ i ∈ C, sched.fly i 1 s) + ∑ i ∈ C, sched.charge i 1 s = 1)
    (h4 : ∀ i ∈ C, ∑ s : Fin S, (sched.fly i 1 s + sched.charge i 1 s) ≤ nd)
    (h5 : ∀ s : Fin S, sched.battery 1 s = (Bmax : ℤ))
    (hbnd : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, 0 ≤ sched.covered i t ∧ sched.covered i t ≤ 1)
    (h2l : ∀ i ∈ Id ∩ (G ∪ C), ∀ t ∈ Finset.Icc 1 H, sched.covered i t = 0)
    (h2n : ∀ i ∈ Id, sched.covered i 1 ≤ ∑ s : Fin S, (sched.fly i 1 s : ℝ))
    (h2o : ∀ i ∈ Id, ∀ t ∈ Finset.Icc 2 H,
      sched.covered i t ≤ (∑ s : Fin S, (sched.fly i t s : ℝ)) + sched.covered i (t - 1)) :
    IsRepairedMaxCovRouting Id G C hC H nd Bmax
        { sched with covered := cumulDroneVisited G C sched.fly } ∧
      maxCovRoutingObj Id H rd sched ≤
        maxCovRoutingObj Id H rd { sched with covered := cumulDroneVisited G C sched.fly } := by
  have hbin := (isDroneTrajectoryFeasible_iff.mp htraj).1
  refine ⟨?_, ?_⟩
  · rw [isRepairedMaxCovRouting_iff]
    refine ⟨?_, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isDroneTrajectoryFeasible_iff] at htraj ⊢
      obtain ⟨hb, h2b, h2c, h2d, h2e, h2f, h2g, h2h, h2i⟩ := htraj
      exact ⟨by rw [isBinaryRoutingSchedule_iff] at hb ⊢; exact hb,
        h2b, h2c, h2d, h2e, h2f, h2g, h2h, h2i⟩
    · intro i _ t _; exact cumulDroneVisited_mem_Icc G C sched.fly i t
    · intro i hi t _; exact cumulDroneVisited_of_mem_union sched.fly (Finset.mem_inter.mp hi).2 t
    · intro i hi t ht s
      dsimp only
      rcases (isBinaryRoutingSchedule_iff.mp hbin).1 i t s with h0 | h1
      · simp only [h0, Nat.cast_zero]; exact (cumulDroneVisited_mem_Icc G C sched.fly i t).1
      · have hmem : i ∉ G ∪ C := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ τ ∈ Finset.Icc 1 t, ∃ s' : Fin S, sched.fly i τ s' = 1 :=
          ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_rfl⟩, s, h1⟩
        rw [cumulDroneVisited_def, ite_eq_left ⟨hmem, hex⟩, h1]; norm_num
    · intro i _; dsimp only; rw [cumulDroneVisited_def]
      split_ifs with hvis
      · obtain ⟨_, τ, hτ, s, hs⟩ := hvis
        have hτ1 : τ = 1 := by have := Finset.mem_Icc.mp hτ; omega
        subst hτ1
        have h1 : (1 : ℝ) ≤ (sched.fly i 1 s : ℝ) := by simp [hs]
        exact h1.trans (Finset.single_le_sum (f := fun s' ↦ (sched.fly i 1 s' : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s))
      · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · intro i _ t ht; dsimp only; rw [cumulDroneVisited_def]
      split_ifs with hvis
      · obtain ⟨hiGC, τ, hτ, s, hs⟩ := hvis
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hτ).2 with rfl | hlt
        · have h1 : (1 : ℝ) ≤ ∑ s' : Fin S, (sched.fly i τ s' : ℝ) := by
            calc (1 : ℝ) = (sched.fly i τ s : ℝ) := by simp [hs]
              _ ≤ _ := Finset.single_le_sum (f := fun s' ↦ (sched.fly i τ s' : ℝ))
                (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s)
          linarith [(cumulDroneVisited_mem_Icc G C sched.fly i (τ - 1)).1]
        · have hprev : cumulDroneVisited G C sched.fly i (t - 1) = 1 := by
            rw [cumulDroneVisited_def, ite_eq_left ⟨hiGC, τ, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hτ).1, by have := (Finset.mem_Icc.mp ht).1; omega⟩, s, hs⟩]
          have hsum_nn : 0 ≤ ∑ s' : Fin S, (sched.fly i t s' : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith
      · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (cumulDroneVisited_mem_Icc G C sched.fly i (t - 1)).1
    · intro i _ t _; exact cumulDroneVisited_mono_time G C sched.fly i (Nat.sub_le t 1)
  · exact maxCovRoutingObj_mono_covered_of_antitone_risk Id hH rd hnonneg hanti
      (covered_le_cumulDroneVisited_aux hbin hbnd h2l h2n h2o)

/-- Uniform-coverage (`UniCov`) specialization: for any constant risk $c \in \mathbb{R}$ and any
schedule satisfying `WildfireDetection.IsRepairedMaxCovRouting` with $1 \le H$,
`WildfireDetection.maxCovRoutingObj` equals $c$ times the cardinality of distinct uncovered cells
in $\mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C})$ visited at least once during
$\{1, \dots, H\}$. -/
theorem maxCovRoutingObj_uniform_eq_card_visited {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} (hH : 1 ≤ H) (c : ℝ)
    {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched) :
    maxCovRoutingObj Id H (fun _ _ ↦ c) sched =
      c * (((Id \ (G ∪ C)).filter
        (fun i ↦ ∃ τ ∈ Finset.Icc 1 H, ∃ s : Fin S, sched.fly i τ s = 1)).card : ℝ) := by
  rw [maxCovRoutingObj_static_telescopes Id hH (fun _ _ ↦ c) (fun _ ↦ c) (fun _ _ _ _ ↦ rfl) sched]
  have hsum : ∑ i ∈ Id, c * sched.covered i H =
      c * ∑ i ∈ Id, cumulDroneVisited G C sched.fly i H := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [covered_eq_cumulDroneVisited_of_repaired hrep i hi H (Finset.mem_Icc.mpr ⟨hH, le_rfl⟩)]
  have heq : (Id \ (G ∪ C)).filter
      (fun i ↦ ∃ τ ∈ Finset.Icc 1 H, ∃ s : Fin S, sched.fly i τ s = 1) =
      Id.filter (fun i ↦ i ∉ G ∪ C ∧ ∃ τ ∈ Finset.Icc 1 H, ∃ s : Fin S, sched.fly i τ s = 1) := by
    ext i; simp [Finset.mem_filter, Finset.mem_sdiff, and_assoc]
  rw [hsum, heq, Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [cumulDroneVisited_def]; split_ifs <;> simp

end CumulativeVisitAndIntegrality

section BatteryDynamicsAndReturnPaths

/-- Whenever drone $s$ charges at some station $i \in \mathcal{C}$ at step
$t \in \{1, \dots, H\}$, the battery constraints of `WildfireDetection.IsRepairedMaxCovRouting`
force $b_{ts} = B_{\max}$ exactly. -/
theorem battery_eq_maxBattery_of_charging {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 H) {s : Fin S}
    (hchg : ∃ i ∈ C, sched.charge i t s = 1) :
    sched.battery t s = (Bmax : ℤ) := by
  have htraj := (isRepairedMaxCovRouting_iff.mp hrep).1
  obtain ⟨_, _, _, _, _, h2f, h2g, _⟩ := isDroneTrajectoryFeasible_iff.mp htraj
  obtain ⟨i₀, hi₀, hc1⟩ := hchg
  apply le_antisymm (h2f t ht s).2
  have hsum1 : (1 : ℤ) ≤ ∑ i ∈ C, (sched.charge i t s : ℤ) := by
    calc (1 : ℤ) = (sched.charge i₀ t s : ℤ) := by simp [hc1]
      _ ≤ ∑ i ∈ C, (sched.charge i t s : ℤ) :=
        Finset.single_le_sum (f := fun i ↦ (sched.charge i t s : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) hi₀
  calc (Bmax : ℤ) = (Bmax : ℤ) * 1 := (mul_one _).symm
    _ ≤ (Bmax : ℤ) * ∑ i ∈ C, (sched.charge i t s : ℤ) :=
      mul_le_mul_of_nonneg_left hsum1 (Nat.cast_nonneg _)
    _ ≤ sched.battery t s := h2g t ht s

/-- Over $k$ consecutive steps without charging inside $\{1, \dots, H\}$, remaining battery
decreases by at least $k$: $b_{t_0 + k, s} \le b_{t_0, s} - k$. -/
theorem consecutive_flight_battery_le {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched)
    {t₀ k : ℕ} (ht₀ : 1 ≤ t₀) (htk : t₀ + k ≤ H) {s : Fin S}
    (hnochg : ∀ τ ∈ Finset.Icc (t₀ + 1) (t₀ + k), ∀ j ∈ C, sched.charge j τ s = 0) :
    sched.battery (t₀ + k) s ≤ sched.battery t₀ s - (k : ℤ) := by
  have htraj := (isRepairedMaxCovRouting_iff.mp hrep).1
  obtain ⟨_, _, _, _, _, _, _, h2h, _⟩ := isDroneTrajectoryFeasible_iff.mp htraj
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) fun τ hτ j hj ↦
      hnochg τ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1, by
        have := (Finset.mem_Icc.mp hτ).2; omega⟩) j hj
    have hstep := h2h (t₀ + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
    have hsum0 : ∑ j ∈ C, (sched.charge j (t₀ + k + 1) s : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hnochg (t₀ + k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j hj]
    rw [hsum0, mul_zero, add_zero] at hstep
    have heq : t₀ + (k + 1) = t₀ + k + 1 := by omega
    rw [heq, Nat.cast_add, Nat.cast_one]; linarith

/-- No drone can fly for more than $B_{\max}$ consecutive steps without recharging inside
$\{1, \dots, H\}$. -/
theorem consecutive_flight_steps_le_maxBattery {S : ℕ} {Id G C : Finset GridPoint}
    {hC : C.Nonempty} {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting Id G C hC H nd Bmax sched)
    {t₀ k : ℕ} (ht₀ : 1 ≤ t₀) (htk : t₀ + k ≤ H) {s : Fin S}
    (hnochg : ∀ τ ∈ Finset.Icc (t₀ + 1) (t₀ + k), ∀ j ∈ C, sched.charge j τ s = 0) :
    k ≤ Bmax := by
  have hdec := consecutive_flight_battery_le hrep ht₀ htk hnochg
  have htraj := (isRepairedMaxCovRouting_iff.mp hrep).1
  obtain ⟨_, _, _, _, _, h2f, _⟩ := isDroneTrajectoryFeasible_iff.mp htraj
  have hb0 := (h2f (t₀ + k) (Finset.mem_Icc.mpr ⟨by omega, htk⟩) s).1
  have hbM := (h2f t₀ (Finset.mem_Icc.mpr ⟨ht₀, by omega⟩) s).2
  omega

/-- Terminal no-suicide return-path theorem: on any rectangular drone domain $R$ containing all
charging stations $\mathcal{C}$, if drone $s$ flies at cell $i \in R$ at terminal step $H$, there
exists a nearest station $c^* \in \mathcal{C}$ whose discrete $\ell_\infty$ geodesic
`WildfireDetection.lInfPathToward` reaches $c^*$ in $D = \|i - c^*\|_\infty \le b_{Hs}$ steps while
remaining inside $R$ with nonnegative remaining battery at every intermediate step. -/
theorem exists_noSuicide_return_path {S : ℕ} {R : Combinatorics.Grid.GenIntRect 2}
    {G C : Finset GridPoint} {hC : C.Nonempty} (hCsub : C ⊆ R.toFinset)
    {H nd Bmax : ℕ} {sched : DroneRoutingSchedule S}
    (hrep : IsRepairedMaxCovRouting R.toFinset G C hC H nd Bmax sched)
    {i : GridPoint} (hi : i ∈ R.toFinset) {s : Fin S} (hfly : sched.fly i H s = 1) :
    ∃ c ∈ C,
      (Combinatorics.Grid.intLInfDist i c : ℤ) ≤ sched.battery H s ∧
      lInfPathToward i c (Combinatorics.Grid.intLInfDist i c) = c ∧
      ∀ k ≤ Combinatorics.Grid.intLInfDist i c,
        lInfPathToward i c k ∈ R.toFinset ∧ (0 : ℤ) ≤ sched.battery H s - (k : ℤ) := by
  have htraj := (isRepairedMaxCovRouting_iff.mp hrep).1
  obtain ⟨_, _, _, _, _, _, _, _, h2i⟩ := isDroneTrajectoryFeasible_iff.mp htraj
  obtain ⟨c, hcC, hdist⟩ := exists_mem_eq_nearestChargerLInfDist C hC i
  have hbat : (Combinatorics.Grid.intLInfDist i c : ℤ) ≤ sched.battery H s := by
    have hterm := h2i i hi s
    rw [hfly, Nat.cast_one, mul_one, ← hdist] at hterm; exact hterm
  refine ⟨c, hcC, hbat, lInfPathToward_at_dist i c, fun k _ ↦ ⟨?_, by omega⟩⟩
  exact lInfPathToward_mem_rect hi (hCsub hcC) k

end BatteryDynamicsAndReturnPaths

section Table5RepairedNonVacuity

private def table5DroneTarget (s : Fin 2) : GridPoint :=
  if s = 0 then mkGridPoint 1 0 else mkGridPoint 28 29

private def table5DroneHome (s : Fin 2) : GridPoint :=
  if s = 0 then mkGridPoint 0 0 else mkGridPoint 29 29

private def table5ActiveFlyStep (t : ℕ) : Bool :=
  decide (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8)

private lemma table5DroneHome_mem (s : Fin 2) : table5DroneHome s ∈ table5ChargerWitness := by
  rw [table5ChargerWitness_def]; fin_cases s <;> simp [table5DroneHome]

private lemma table5DroneTarget_mem (s : Fin 2) :
    table5DroneTarget s ∈
      table5Layout.droneCells \ (table5SensorWitness ∪ table5ChargerWitness) := by
  fin_cases s <;> refine Finset.mem_sdiff.mpr ⟨by
    rw [table5Layout_droneCells, Combinatorics.Grid.GenIntRect.mem_toFinset]
    intro k; fin_cases k <;> simp [table5DroneTarget], ?_⟩
  · simpa [table5DroneTarget] using
      notMem_table5Witness_of_coord (x := 1) (y := 0) (by omega) (Or.inl (by omega))
        (Or.inl (by omega))
  · simpa [table5DroneTarget] using
      notMem_table5Witness_of_coord (x := 28) (y := 29) (by omega) (Or.inl (by omega))
        (Or.inl (by omega))

private lemma table5DroneHome_adj_target (s : Fin 2) :
    table5DroneHome s ∈ Combinatorics.Grid.intLInfBall (table5DroneTarget s) 1 ∧
      table5DroneTarget s ∈ Combinatorics.Grid.intLInfBall (table5DroneHome s) 1 := by
  fin_cases s <;> (simp only [Combinatorics.Grid.mem_intLInfBall, intLInfDist_two_eq_max,
    table5DroneHome, table5DroneTarget]; decide)

private def table5FlyFn (i : GridPoint) (t : ℕ) (s : Fin 2) : ℕ :=
  if table5ActiveFlyStep t = true ∧ i = table5DroneTarget s then 1 else 0
private def table5ChgFn (i : GridPoint) (t : ℕ) (s : Fin 2) : ℕ :=
  if table5ActiveFlyStep t = false ∧ i = table5DroneHome s then 1 else 0
private def table5BatFn (t : ℕ) (_ : Fin 2) : ℤ := if table5ActiveFlyStep t = true then 0 else 1
private def table5ZeroSched : DroneRoutingSchedule 2 :=
  { fly := table5FlyFn, charge := table5ChgFn, battery := table5BatFn, covered := fun _ _ ↦ 0 }

private lemma table5_sum_fly (t : ℕ) (s : Fin 2) :
    ∑ i ∈ table5Layout.droneCells, table5FlyFn i t s =
      if table5ActiveFlyStep t = true then 1 else 0 := by
  by_cases hact : table5ActiveFlyStep t = true
  · simp only [table5FlyFn, hact, true_and, ite_true]
    rw [Finset.sum_ite_eq' table5Layout.droneCells (table5DroneTarget s),
      ite_eq_left (Finset.mem_sdiff.mp (table5DroneTarget_mem s)).1]
  · simp [table5FlyFn, hact]

private lemma table5_sum_chg (t : ℕ) (s : Fin 2) :
    ∑ i ∈ table5ChargerWitness, table5ChgFn i t s =
      if table5ActiveFlyStep t = false then 1 else 0 := by
  by_cases hact : table5ActiveFlyStep t = false <;> simp [table5ChgFn, hact, table5DroneHome_mem s]

private lemma isDroneTrajectoryFeasible_table5ZeroSched :
    IsDroneTrajectoryFeasible table5Layout.droneCells table5ChargerWitness
      table5ChargerWitness_nonempty table5Layout.horizon table5Layout.maxDronesPerCharger
      table5Layout.maxBattery table5ZeroSched := by
  have hTargetId : ∀ s : Fin 2, table5DroneTarget s ∈ table5Layout.droneCells :=
    fun s ↦ (Finset.mem_sdiff.mp (table5DroneTarget_mem s)).1
  have hTargetNotC : ∀ s : Fin 2, table5DroneTarget s ∉ table5ChargerWitness := fun s hc ↦
    (Finset.mem_sdiff.mp (table5DroneTarget_mem s)).2 (Finset.mem_union_right _ hc)
  have hsumChgZ : ∀ (t : ℕ) (s : Fin 2), ∑ i ∈ table5ChargerWitness, (table5ChgFn i t s : ℤ) =
      if table5ActiveFlyStep t = false then 1 else 0 := fun t s ↦ by
    simpa only [Nat.cast_sum] using
      (congr_arg (Nat.cast (R := ℤ)) (table5_sum_chg t s)).trans (by split_ifs <;> simp)
  have hact10 : table5ActiveFlyStep 10 = false := by decide
  have hno_consec : ∀ t ∈ Finset.Icc 1 9,
      ¬ (table5ActiveFlyStep t = true ∧ table5ActiveFlyStep (t + 1) = true) := by
    intro t ht; obtain ⟨ht1, ht9⟩ := Finset.mem_Icc.mp ht; interval_cases t <;> decide
  rw [isDroneTrajectoryFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBinaryRoutingSchedule_iff]
    exact ⟨fun i t s ↦ by dsimp only [table5ZeroSched, table5FlyFn]; split_ifs <;> simp,
      fun i t s ↦ by dsimp only [table5ZeroSched, table5ChgFn]; split_ifs <;> simp⟩
  · intro t _ s; dsimp only [table5ZeroSched]; rw [table5_sum_fly t s, table5_sum_chg t s]
    cases table5ActiveFlyStep t <;> simp
  · intro i _ t _; rw [table5Layout_maxDronesPerCharger, Fin.sum_univ_two]
    dsimp only [table5ZeroSched, table5ChgFn]; split_ifs <;> omega
  · intro j hjC t ht s; rw [table5Layout_horizon] at ht
    have hj_ne : j ≠ table5DroneTarget s := fun heq ↦ hTargetNotC s (heq ▸ hjC)
    dsimp only [table5ZeroSched]
    rw [show table5FlyFn j (t + 1) s = 0 by simp [table5FlyFn, hj_ne], add_zero]
    by_cases hchg_next : table5ChgFn j (t + 1) s = 1
    · rw [hchg_next]; dsimp only [table5ChgFn] at hchg_next; split_ifs at hchg_next with hcond
      obtain ⟨_, rfl⟩ := hcond
      by_cases hact_t : table5ActiveFlyStep t = true
      · have h1 : 1 ≤ ∑ i ∈ table5Layout.droneCells ∩
            Combinatorics.Grid.intLInfBall (table5DroneHome s) 1, table5FlyFn i t s := by
          calc 1 = table5FlyFn (table5DroneTarget s) t s := by simp [table5FlyFn, hact_t]
            _ ≤ _ := Finset.single_le_sum (f := fun i ↦ table5FlyFn i t s) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_inter.mpr ⟨hTargetId s, (table5DroneHome_adj_target s).2⟩)
        omega
      · have hc1 : table5ChgFn (table5DroneHome s) t s = 1 := by
          simp [table5ChgFn, Bool.eq_false_iff.mpr hact_t]
        omega
    · rw [show table5ChgFn j (t + 1) s = 0 by
        dsimp only [table5ChgFn] at hchg_next ⊢; split_ifs at hchg_next ⊢ <;> omega]
      exact Nat.zero_le _
  · intro j _ t ht s; rw [table5Layout_horizon] at ht; dsimp only [table5ZeroSched]
    by_cases hfly_next : table5FlyFn j (t + 1) s = 1
    · dsimp only [table5FlyFn] at hfly_next; split_ifs at hfly_next with hcond
      obtain ⟨hact_next, rfl⟩ := hcond
      have hact_f : table5ActiveFlyStep t = false := by
        cases h : table5ActiveFlyStep t
        · rfl
        · exact (hno_consec t ht ⟨h, hact_next⟩).elim
      have h1 : 1 ≤ ∑ i ∈ table5ChargerWitness ∩
          Combinatorics.Grid.intLInfBall (table5DroneTarget s) 1, table5ChgFn i t s := by
        calc 1 = table5ChgFn (table5DroneHome s) t s := by simp [table5ChgFn, hact_f]
          _ ≤ _ := Finset.single_le_sum (f := fun i ↦ table5ChgFn i t s) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_inter.mpr ⟨table5DroneHome_mem s, (table5DroneHome_adj_target s).1⟩)
      have hfly_eq : table5FlyFn (table5DroneTarget s) (t + 1) s = 1 := by
        simp [table5FlyFn, hact_next]
      omega
    · rw [show table5FlyFn j (t + 1) s = 0 by
        dsimp only [table5FlyFn] at hfly_next ⊢; split_ifs at hfly_next ⊢ <;> omega]
      exact Nat.zero_le _
  · intro t _ s
    rw [table5Layout_maxBattery]; dsimp only [table5ZeroSched, table5BatFn]; split_ifs <;> omega
  · intro t _ s; rw [table5Layout_maxBattery]; dsimp only [table5ZeroSched]
    rw [hsumChgZ t s]; dsimp only [table5BatFn]; cases table5ActiveFlyStep t <;> simp
  · intro t ht s
    rw [table5Layout_horizon] at ht; rw [table5Layout_maxBattery]; dsimp only [table5ZeroSched]
    rw [hsumChgZ (t + 1) s]; dsimp only [table5BatFn]; have hnc := hno_consec t ht
    cases h1 : table5ActiveFlyStep t <;> cases h2 : table5ActiveFlyStep (t + 1) <;>
      first | (simp; done) | exact (hnc ⟨h1, h2⟩).elim
  · intro i _ s; rw [table5Layout_horizon]; simp [table5ZeroSched, table5FlyFn, table5BatFn, hact10]

/-- Intended-domain joint non-vacuity on `WildfireDetection.table5Layout` ($S = 2$, $n_d = 2$,
$H = 10$, $B_{\max} = 1$, $|\mathcal{G}| = 8$, $|\mathcal{C}| = 2$): there exists an explicit
schedule in which drones repeatedly depart their charging stations to adjacent uncovered cells and
return to recharge, satisfying `WildfireDetection.IsRepairedMaxCovRouting` and achieving strictly
positive `WildfireDetection.maxCovRoutingObj` under every positive risk map. -/
theorem exists_nontrivial_repairedMaxCovRouting_table5
    {rd : GridPoint → ℕ → ℝ}
    (hpos : ∀ i ∈ table5Layout.droneCells, ∀ t ∈ Finset.Icc 1 table5Layout.horizon, 0 < rd i t) :
    ∃ sched : DroneRoutingSchedule 2,
      IsRepairedMaxCovRouting table5Layout.droneCells table5SensorWitness table5ChargerWitness
        table5ChargerWitness_nonempty table5Layout.horizon table5Layout.maxDronesPerCharger
        table5Layout.maxBattery sched ∧
      (∃ i ∈ table5Layout.droneCells \ (table5SensorWitness ∪ table5ChargerWitness),
        ∃ t ∈ Finset.Icc 1 table5Layout.horizon, ∃ s : Fin 2, sched.fly i t s = 1) ∧
      0 < maxCovRoutingObj table5Layout.droneCells table5Layout.horizon rd sched := by
  let sched : DroneRoutingSchedule 2 :=
    { fly := table5FlyFn, charge := table5ChgFn, battery := table5BatFn
      covered := cumulDroneVisited table5SensorWitness table5ChargerWitness table5FlyFn }
  have hact1 : table5ActiveFlyStep 1 = false := by decide
  have hcov1 : ∀ i, sched.covered i 1 = 0 := by
    intro i; dsimp only [sched]; rw [cumulDroneVisited_def, ite_eq_right]
    rintro ⟨_, τ, hτ, s, hs⟩
    have hτ1 : τ = 1 := by have := Finset.mem_Icc.mp hτ; omega
    subst hτ1; simp [table5FlyFn, hact1] at hs
  have hrep : IsRepairedMaxCovRouting table5Layout.droneCells table5SensorWitness
      table5ChargerWitness table5ChargerWitness_nonempty table5Layout.horizon
      table5Layout.maxDronesPerCharger table5Layout.maxBattery sched :=
    (lp_integrality_of_antitone_risk
      (Id := table5Layout.droneCells) (G := table5SensorWitness) (C := table5ChargerWitness)
      (hC := table5ChargerWitness_nonempty) (H := table5Layout.horizon)
      (nd := table5Layout.maxDronesPerCharger) (Bmax := table5Layout.maxBattery)
      (rd := fun _ _ ↦ 0) (sched := table5ZeroSched)
      (by rw [table5Layout_horizon]; decide) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
      isDroneTrajectoryFeasible_table5ZeroSched
      (fun s ↦ by
        have hf0 : ∑ i ∈ table5ChargerWitness, table5FlyFn i 1 s = 0 := by
          simp [table5FlyFn, hact1]
        dsimp only [table5ZeroSched]; rw [hf0, table5_sum_chg 1 s, hact1]; simp)
      (fun i _ ↦ by
        rw [table5Layout_maxDronesPerCharger, Fin.sum_univ_two]
        dsimp only [table5ZeroSched, table5FlyFn, table5ChgFn]
        simp only [hact1, Bool.false_eq_true, false_and, ite_false, zero_add, true_and]
        split_ifs <;> omega)
      (fun s ↦ by rw [table5Layout_maxBattery]; simp [table5ZeroSched, table5BatFn, hact1])
      (fun _ _ _ _ ↦ ⟨le_rfl, by dsimp only [table5ZeroSched]; norm_num⟩) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (fun _ _ _ _ ↦ by
        dsimp only [table5ZeroSched]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) le_rfl)).1
  refine ⟨sched, hrep, ⟨table5DroneTarget 0, table5DroneTarget_mem 0, 2,
    by rw [table5Layout_horizon]; decide, 0,
    by simp [sched, table5FlyFn, table5ActiveFlyStep]⟩, ?_⟩
  rw [maxCovRoutingObj_def]
  have hterm_nn : ∀ i ∈ table5Layout.droneCells,
      0 ≤ rd i 1 * sched.covered i 1 +
        ∑ t ∈ Finset.Icc 2 table5Layout.horizon,
          rd i t * (sched.covered i t - sched.covered i (t - 1)) := fun i hi ↦ by
    rw [hcov1 i, mul_zero, zero_add]
    exact Finset.sum_nonneg fun t ht ↦ mul_nonneg
      (hpos i hi t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
        (Finset.mem_Icc.mp ht).2⟩)).le
      (sub_nonneg.mpr (cumulDroneVisited_mono_time table5SensorWitness table5ChargerWitness
        table5FlyFn i (Nat.sub_le t 1)))
  let p₀ := table5DroneTarget 0
  have hp₀_id : p₀ ∈ table5Layout.droneCells := (Finset.mem_sdiff.mp (table5DroneTarget_mem 0)).1
  have hp₀_cov : ∀ t ≥ 2, sched.covered p₀ t = 1 := fun t ht2 ↦ by
    dsimp only [sched]
    have hmem : p₀ ∉ table5SensorWitness ∪ table5ChargerWitness :=
      (Finset.mem_sdiff.mp (table5DroneTarget_mem 0)).2
    have hf2 : table5FlyFn p₀ 2 0 = 1 := by simp [table5FlyFn, table5ActiveFlyStep, p₀]
    rw [cumulDroneVisited_def, ite_eq_left ⟨hmem, 2, Finset.mem_Icc.mpr ⟨by omega, ht2⟩, 0, hf2⟩]
  have hp₀_val : rd p₀ 1 * sched.covered p₀ 1 +
      ∑ t ∈ Finset.Icc 2 table5Layout.horizon,
        rd p₀ t * (sched.covered p₀ t - sched.covered p₀ (t - 1)) = rd p₀ 2 := by
    rw [hcov1 p₀, mul_zero, zero_add, table5Layout_horizon]
    have hIcc : Finset.Icc 2 10 = insert 2 (Finset.Icc 3 10) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by decide : (2 : ℕ) ∉ Finset.Icc 3 10),
      hp₀_cov 2 le_rfl, hcov1 p₀, sub_zero, mul_one,
      Finset.sum_eq_zero fun t ht ↦ by
        have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
        rw [hp₀_cov t (by omega), hp₀_cov (t - 1) (by omega), sub_self, mul_zero], add_zero]
  linarith [Finset.single_le_sum hterm_nn hp₀_id,
    hpos p₀ hp₀_id 2 (by rw [table5Layout_horizon]; decide)]

end Table5RepairedNonVacuity

section RollingHorizonExecution

/-- Splices the executed prefix $\{1, \dots, T_{\mathrm{reev}}\}$ of rolling-horizon window
`sched₁` with a re-solved window `sched₂` shifted forward by $T_{\mathrm{reev}}$ steps. -/
def spliceRollingWindow {S : ℕ} (Treev : ℕ) (sched₁ sched₂ : DroneRoutingSchedule S) :
    DroneRoutingSchedule S where
  fly i t s := if t ≤ Treev then sched₁.fly i t s else sched₂.fly i (t - Treev) s
  charge i t s := if t ≤ Treev then sched₁.charge i t s else sched₂.charge i (t - Treev) s
  battery t s := if t ≤ Treev then sched₁.battery t s else sched₂.battery (t - Treev) s
  covered i t := if t ≤ Treev then sched₁.covered i t else sched₂.covered i (t - Treev)

/-- Definitional unfolding of `WildfireDetection.spliceRollingWindow`. -/
lemma spliceRollingWindow_def {S : ℕ} (Treev : ℕ) (sched₁ sched₂ : DroneRoutingSchedule S) :
    spliceRollingWindow Treev sched₁ sched₂ =
      ⟨fun i t s ↦ if t ≤ Treev then sched₁.fly i t s else sched₂.fly i (t - Treev) s,
       fun i t s ↦ if t ≤ Treev then sched₁.charge i t s else sched₂.charge i (t - Treev) s,
       fun t s ↦ if t ≤ Treev then sched₁.battery t s else sched₂.battery (t - Treev) s,
       fun i t ↦ if t ≤ Treev then sched₁.covered i t else sched₂.covered i (t - Treev)⟩ := rfl

@[simp, grind =] lemma spliceRollingWindow_fly {S : ℕ} (Treev : ℕ)
    (sched₁ sched₂ : DroneRoutingSchedule S) (i : GridPoint) (t : ℕ) (s : Fin S) :
    (spliceRollingWindow Treev sched₁ sched₂).fly i t s =
      if t ≤ Treev then sched₁.fly i t s else sched₂.fly i (t - Treev) s := rfl
@[simp, grind =] lemma spliceRollingWindow_charge {S : ℕ} (Treev : ℕ)
    (sched₁ sched₂ : DroneRoutingSchedule S) (i : GridPoint) (t : ℕ) (s : Fin S) :
    (spliceRollingWindow Treev sched₁ sched₂).charge i t s =
      if t ≤ Treev then sched₁.charge i t s else sched₂.charge i (t - Treev) s := rfl
@[simp, grind =] lemma spliceRollingWindow_battery {S : ℕ} (Treev : ℕ)
    (sched₁ sched₂ : DroneRoutingSchedule S) (t : ℕ) (s : Fin S) :
    (spliceRollingWindow Treev sched₁ sched₂).battery t s =
      if t ≤ Treev then sched₁.battery t s else sched₂.battery (t - Treev) s := rfl
@[simp, grind =] lemma spliceRollingWindow_covered {S : ℕ} (Treev : ℕ)
    (sched₁ sched₂ : DroneRoutingSchedule S) (i : GridPoint) (t : ℕ) :
    (spliceRollingWindow Treev sched₁ sched₂).covered i t =
      if t ≤ Treev then sched₁.covered i t else sched₂.covered i (t - Treev) := rfl

/-- Two-window rolling-horizon execution consistency (`1 ≤ Treev`, `Treev + 1 ≤ H`): when window 1
(`sched₁`) and window 2 (`sched₂`) both satisfy `WildfireDetection.IsDroneTrajectoryFeasible` over
horizon $H$ and window 2 is initialized at window 1's state at step $T_{\mathrm{reev}} + 1$,
`spliceRollingWindow Treev sched₁ sched₂` satisfies `WildfireDetection.IsDroneTrajectoryFeasible`
over the combined horizon $T_{\mathrm{reev}} + H$. -/
theorem spliceRollingWindow_preserves_dynamics {S : ℕ} {Id C : Finset GridPoint}
    {hC : C.Nonempty} {Treev H nd Bmax : ℕ} (hTreev1 : 1 ≤ Treev) (hTreevH : Treev + 1 ≤ H)
    {sched₁ sched₂ : DroneRoutingSchedule S}
    (htraj₁ : IsDroneTrajectoryFeasible Id C hC H nd Bmax sched₁)
    (htraj₂ : IsDroneTrajectoryFeasible Id C hC H nd Bmax sched₂)
    (hhandoff_fly : ∀ (i : GridPoint) (s : Fin S), sched₂.fly i 1 s = sched₁.fly i (Treev + 1) s)
    (hhandoff_chg : ∀ (i : GridPoint) (s : Fin S),
      sched₂.charge i 1 s = sched₁.charge i (Treev + 1) s)
    (hhandoff_bat : ∀ s : Fin S, sched₂.battery 1 s = sched₁.battery (Treev + 1) s) :
    IsDroneTrajectoryFeasible Id C hC (Treev + H) nd Bmax
      (spliceRollingWindow Treev sched₁ sched₂) := by
  obtain ⟨hbin₁, hocc₁, hcap₁, h2d₁, h2e₁, hbat₁, hchgB₁, hstepB₁, _⟩ :=
    isDroneTrajectoryFeasible_iff.mp htraj₁
  obtain ⟨hbin₂, hocc₂, hcap₂, h2d₂, h2e₂, hbat₂, hchgB₂, hstepB₂, hterm₂⟩ :=
    isDroneTrajectoryFeasible_iff.mp htraj₂
  rw [isDroneTrajectoryFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBinaryRoutingSchedule_iff] at hbin₁ hbin₂ ⊢
    refine ⟨fun i t s ↦ ?_, fun i t s ↦ ?_⟩
    · simp only [spliceRollingWindow_fly]; split_ifs
      · exact hbin₁.1 i t s
      · exact hbin₂.1 i (t - Treev) s
    · simp only [spliceRollingWindow_charge]; split_ifs
      · exact hbin₁.2 i t s
      · exact hbin₂.2 i (t - Treev) s
  · intro t ht s; rw [Finset.mem_Icc] at ht; by_cases hle : t ≤ Treev
    · simp only [spliceRollingWindow_fly, spliceRollingWindow_charge, ite_eq_left hle]
      exact hocc₁ t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_fly, spliceRollingWindow_charge, ite_eq_right hle]
      exact hocc₂ (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro i hiC t ht; rw [Finset.mem_Icc] at ht; by_cases hle : t ≤ Treev
    · simp only [spliceRollingWindow_charge, ite_eq_left hle]
      exact hcap₁ i hiC t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩)
    · simp only [spliceRollingWindow_charge, ite_eq_right hle]; by_cases h1 : t = Treev + 1
      · subst h1; simp only [Nat.add_sub_cancel_left, hhandoff_chg]
        exact hcap₁ i hiC (Treev + 1) (Finset.mem_Icc.mpr ⟨by omega, hTreevH⟩)
      · exact hcap₂ i hiC (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro j hjC t ht s; rw [Finset.mem_Icc] at ht; rcases lt_trichotomy t Treev with hlt | rfl | hgt
    · simp only [spliceRollingWindow_charge, spliceRollingWindow_fly, ite_eq_left hlt.le,
        ite_eq_left (show t + 1 ≤ Treev by omega)]
      exact h2d₁ j hjC t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_charge, spliceRollingWindow_fly, ite_eq_left (le_refl t),
        ite_eq_right (show ¬ t + 1 ≤ t by omega), Nat.add_sub_cancel_left, hhandoff_chg,
        hhandoff_fly]
      exact h2d₁ j hjC t (Finset.mem_Icc.mpr ⟨hTreev1, by omega⟩) s
    · simp only [spliceRollingWindow_charge, spliceRollingWindow_fly,
        ite_eq_right (show ¬ t ≤ Treev by omega), ite_eq_right (show ¬ t + 1 ≤ Treev by omega),
        show t + 1 - Treev = t - Treev + 1 by omega]
      exact h2d₂ j hjC (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro j hj t ht s; rw [Finset.mem_Icc] at ht; rcases lt_trichotomy t Treev with hlt | rfl | hgt
    · simp only [spliceRollingWindow_fly, spliceRollingWindow_charge, ite_eq_left hlt.le,
        ite_eq_left (show t + 1 ≤ Treev by omega)]
      exact h2e₁ j hj t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_fly, spliceRollingWindow_charge, ite_eq_left (le_refl t),
        ite_eq_right (show ¬ t + 1 ≤ t by omega), Nat.add_sub_cancel_left, hhandoff_fly]
      exact h2e₁ j hj t (Finset.mem_Icc.mpr ⟨hTreev1, by omega⟩) s
    · simp only [spliceRollingWindow_fly, spliceRollingWindow_charge,
        ite_eq_right (show ¬ t ≤ Treev by omega), ite_eq_right (show ¬ t + 1 ≤ Treev by omega),
        show t + 1 - Treev = t - Treev + 1 by omega]
      exact h2e₂ j hj (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro t ht s; rw [Finset.mem_Icc] at ht; by_cases hle : t ≤ Treev
    · simp only [spliceRollingWindow_battery, ite_eq_left hle]
      exact hbat₁ t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_battery, ite_eq_right hle]
      exact hbat₂ (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro t ht s; rw [Finset.mem_Icc] at ht; by_cases hle : t ≤ Treev
    · simp only [spliceRollingWindow_charge, spliceRollingWindow_battery, ite_eq_left hle]
      exact hchgB₁ t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_charge, spliceRollingWindow_battery, ite_eq_right hle]
      exact hchgB₂ (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro t ht s; rw [Finset.mem_Icc] at ht; rcases lt_trichotomy t Treev with hlt | rfl | hgt
    · simp only [spliceRollingWindow_battery, spliceRollingWindow_charge, ite_eq_left hlt.le,
        ite_eq_left (show t + 1 ≤ Treev by omega)]
      exact hstepB₁ t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) s
    · simp only [spliceRollingWindow_battery, spliceRollingWindow_charge, ite_eq_left (le_refl t),
        ite_eq_right (show ¬ t + 1 ≤ t by omega), Nat.add_sub_cancel_left, hhandoff_bat,
        hhandoff_chg]
      exact hstepB₁ t (Finset.mem_Icc.mpr ⟨hTreev1, by omega⟩) s
    · simp only [spliceRollingWindow_battery, spliceRollingWindow_charge,
        ite_eq_right (show ¬ t ≤ Treev by omega), ite_eq_right (show ¬ t + 1 ≤ Treev by omega),
        show t + 1 - Treev = t - Treev + 1 by omega]
      exact hstepB₂ (t - Treev) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s
  · intro i hi s
    simp only [spliceRollingWindow_fly, spliceRollingWindow_battery,
      ite_eq_right (show ¬ Treev + H ≤ Treev by omega), Nat.add_sub_cancel_left]
    exact hterm₂ i hi s

end RollingHorizonExecution

section ExtensionsAndDispersion

/-- Partial neighbor-sensing drone coverage constraint
$\theta_{it} \le \sum_{s \in \mathcal{S}} \sum_{k \in \mathcal{I}_d \cap \mathcal{A}_d(i)}
\gamma_{ik}^d a_{kts}$ over $\ell_\infty$ sensing radius $d$ and horizon $H$. -/
def IsPartialNeighborCoverage {S : ℕ} (Id : Finset GridPoint) (H d : ℕ)
    (γd : GridPoint → GridPoint → ℝ) (sched : DroneRoutingSchedule S) : Prop :=
  ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H,
    sched.covered i t ≤
      ∑ s : Fin S, ∑ k ∈ Id ∩ Combinatorics.Grid.intLInfBall i d, γd i k * (sched.fly k t s : ℝ)

/-- Characterization of `WildfireDetection.IsPartialNeighborCoverage`. -/
@[simp, grind =] lemma isPartialNeighborCoverage_iff {S : ℕ} {Id : Finset GridPoint} {H d : ℕ}
    {γd : GridPoint → GridPoint → ℝ} {sched : DroneRoutingSchedule S} :
    IsPartialNeighborCoverage Id H d γd sched ↔
      ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H,
        sched.covered i t ≤
          ∑ s : Fin S,
            ∑ k ∈ Id ∩ Combinatorics.Grid.intLInfBall i d, γd i k * (sched.fly k t s : ℝ) :=
  Iff.rfl

/-- At sensing radius $d = 0$ with unit self-weight $\gamma_{ii}^d = 1$,
`WildfireDetection.IsPartialNeighborCoverage` reduces to immediate-cell flight sum upper bounds. -/
theorem isPartialNeighborCoverage_zero_iff {S : ℕ} {Id : Finset GridPoint} {H : ℕ}
    {γd : GridPoint → GridPoint → ℝ} (hdiag : ∀ i ∈ Id, γd i i = 1)
    {sched : DroneRoutingSchedule S} :
    IsPartialNeighborCoverage Id H 0 γd sched ↔
      ∀ i ∈ Id, ∀ t ∈ Finset.Icc 1 H, sched.covered i t ≤ ∑ s : Fin S, (sched.fly i t s : ℝ) := by
  rw [isPartialNeighborCoverage_iff]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun t _ ↦ ?_
  have hball : Id ∩ Combinatorics.Grid.intLInfBall i 0 = {i} := by
    ext k
    simp only [Finset.mem_inter, Combinatorics.Grid.mem_intLInfBall, Nat.le_zero,
      Combinatorics.Grid.intLInfDist_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hik⟩ ↦ hik.symm, fun hki ↦ ⟨hki ▸ hi, hki.symm⟩⟩
  simp [hball, hdiag i hi]

/-- Linear grid-coordinate recovery $\bm p^{s,t} = \sum_{i \in \mathcal{I}_d} i\,a_{its} +
\sum_{i \in \mathcal{C}} i\,c_{its}$ of drone $s$ at step $t$ from its flight and charging
indicators. -/
def dronePos {S : ℕ} (Id C : Finset GridPoint) (sched : DroneRoutingSchedule S)
    (t : ℕ) (s : Fin S) : GridPoint :=
  fun r ↦ (∑ i ∈ Id, i r * (sched.fly i t s : ℤ)) + ∑ i ∈ C, i r * (sched.charge i t s : ℤ)

/-- Definitional unfolding of `WildfireDetection.dronePos`. -/
lemma dronePos_def {S : ℕ} (Id C : Finset GridPoint) (sched : DroneRoutingSchedule S)
    (t : ℕ) (s : Fin S) :
    dronePos Id C sched t s =
      fun r ↦
        (∑ i ∈ Id, i r * (sched.fly i t s : ℤ)) + ∑ i ∈ C, i r * (sched.charge i t s : ℤ) := rfl

@[simp, grind =] lemma dronePos_apply {S : ℕ} (Id C : Finset GridPoint)
    (sched : DroneRoutingSchedule S) (t : ℕ) (s : Fin S) (r : Fin 2) :
    dronePos Id C sched t s r =
      (∑ i ∈ Id, i r * (sched.fly i t s : ℤ)) + ∑ i ∈ C, i r * (sched.charge i t s : ℤ) := rfl

/-- Under single-location occupancy $\sum_{k \in \mathcal{I}_d} a_{kts} + \sum_{k \in \mathcal{C}}
c_{kts} = 1$, if $a_{its} = 1$ at $i \in \mathcal{I}_d$, then `dronePos` recovers $i$ exactly. -/
theorem dronePos_eq_of_fly {S : ℕ} {Id C : Finset GridPoint} {sched : DroneRoutingSchedule S}
    {t : ℕ} {s : Fin S}
    (hocc : (∑ k ∈ Id, sched.fly k t s) + ∑ k ∈ C, sched.charge k t s = 1)
    {i : GridPoint} (hi : i ∈ Id) (hfly : sched.fly i t s = 1) :
    dronePos Id C sched t s = i := by
  have hsplit := Finset.add_sum_erase Id (fun k ↦ sched.fly k t s) hi; rw [hfly] at hsplit
  have herase0 : ∑ k ∈ Id.erase i, sched.fly k t s = 0 := by omega
  have hchg0 : ∑ k ∈ C, sched.charge k t s = 0 := by omega
  ext r; rw [dronePos_apply, ← Finset.add_sum_erase Id _ hi, hfly,
    Finset.sum_eq_zero fun k hk ↦ by simp [Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans herase0.le)],
    Finset.sum_eq_zero fun k hk ↦ by simp [Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans hchg0.le)]]; ring

/-- Under single-location occupancy $\sum_{k \in \mathcal{I}_d} a_{kts} + \sum_{k \in \mathcal{C}}
c_{kts} = 1$, if $c_{its} = 1$ at $i \in \mathcal{C}$, then `dronePos` recovers $i$ exactly. -/
theorem dronePos_eq_of_charge {S : ℕ} {Id C : Finset GridPoint} {sched : DroneRoutingSchedule S}
    {t : ℕ} {s : Fin S}
    (hocc : (∑ k ∈ Id, sched.fly k t s) + ∑ k ∈ C, sched.charge k t s = 1)
    {i : GridPoint} (hi : i ∈ C) (hchg : sched.charge i t s = 1) :
    dronePos Id C sched t s = i := by
  let swapped : DroneRoutingSchedule S := { sched with fly := sched.charge, charge := sched.fly }
  rw [show dronePos Id C sched t s = dronePos C Id swapped t s by
    ext r; simp only [dronePos_apply, swapped]; ring]
  exact dronePos_eq_of_fly (by simpa [swapped, add_comm] using hocc) hi hchg

/-- Spatial-dispersion-regularized drone routing objective combining first-time coverage reward
$\sum_{i \in \mathcal{I}_d} \sum_{t=1}^T r_{it} \phi_{it}$ with $\lambda_{\mathrm{disp}}$-weighted
pairwise $\ell_\infty$ drone separation over $\{1, \dots, T\}$. -/
def dispRegularizedObj {S : ℕ} (Id C : Finset GridPoint) (T : ℕ)
    (r φ : GridPoint → ℕ → ℝ) (dispWeight : ℝ) (sched : DroneRoutingSchedule S) : ℝ :=
  (∑ i ∈ Id, ∑ t ∈ Finset.Icc 1 T, r i t * φ i t) +
    dispWeight * ∑ t ∈ Finset.Icc 1 T, ∑ s₁ : Fin S,
      ∑ s₂ ∈ Finset.univ.filter (· < s₁),
        (Combinatorics.Grid.intLInfDist (dronePos Id C sched t s₁)
          (dronePos Id C sched t s₂) : ℝ)

/-- Definitional unfolding of `WildfireDetection.dispRegularizedObj`. -/
lemma dispRegularizedObj_def {S : ℕ} (Id C : Finset GridPoint) (T : ℕ)
    (r φ : GridPoint → ℕ → ℝ) (dispWeight : ℝ) (sched : DroneRoutingSchedule S) :
    dispRegularizedObj Id C T r φ dispWeight sched =
      (∑ i ∈ Id, ∑ t ∈ Finset.Icc 1 T, r i t * φ i t) +
        dispWeight * ∑ t ∈ Finset.Icc 1 T, ∑ s₁ : Fin S,
          ∑ s₂ ∈ Finset.univ.filter (· < s₁),
            (Combinatorics.Grid.intLInfDist (dronePos Id C sched t s₁)
              (dronePos Id C sched t s₂) : ℝ) := rfl

/-- At zero dispersion weight, `WildfireDetection.dispRegularizedObj` reduces to the unregularized
coverage reward. -/
@[simp, grind =] lemma dispRegularizedObj_zero_weight {S : ℕ} (Id C : Finset GridPoint) (T : ℕ)
    (r φ : GridPoint → ℕ → ℝ) (sched : DroneRoutingSchedule S) :
    dispRegularizedObj Id C T r φ 0 sched = ∑ i ∈ Id, ∑ t ∈ Finset.Icc 1 T, r i t * φ i t := by
  simp [dispRegularizedObj_def]

/-- Four signed coordinate differences $(p_0 - q_0, q_0 - p_0, p_1 - q_1, q_1 - p_1)$ whose maximum
equals $\|p - q\|_\infty = \max(|p_0 - q_0|, |p_1 - q_1|)$ on $\mathbb{Z}^2$. -/
def dispBranch (p q : GridPoint) (b : Fin 4) : ℝ :=
  match b with
  | ⟨0, _⟩ => (p 0 : ℝ) - q 0 | ⟨1, _⟩ => (q 0 : ℝ) - p 0
  | ⟨2, _⟩ => (p 1 : ℝ) - q 1 | ⟨3, _⟩ => (q 1 : ℝ) - p 1

/-- Definitional unfolding of `WildfireDetection.dispBranch`. -/
lemma dispBranch_def (p q : GridPoint) (b : Fin 4) :
    dispBranch p q b =
      match b with
      | ⟨0, _⟩ => (p 0 : ℝ) - q 0 | ⟨1, _⟩ => (q 0 : ℝ) - p 0
      | ⟨2, _⟩ => (p 1 : ℝ) - q 1 | ⟨3, _⟩ => (q 1 : ℝ) - p 1 := rfl

@[simp, grind =] lemma dispBranch_zero (p q : GridPoint) : dispBranch p q 0 = (p 0 : ℝ) - q 0 := rfl
@[simp, grind =] lemma dispBranch_one (p q : GridPoint) : dispBranch p q 1 = (q 0 : ℝ) - p 0 := rfl
@[simp, grind =] lemma dispBranch_two (p q : GridPoint) : dispBranch p q 2 = (p 1 : ℝ) - q 1 := rfl
@[simp, grind =]
lemma dispBranch_three (p q : GridPoint) : dispBranch p q 3 = (q 1 : ℝ) - p 1 := rfl

/-- Four-branch Big-$M$ MILP linearization constraints for upper-bounding an auxiliary scalar $z$
by $\|p - q\|_\infty = \max_{b \in \mathrm{Fin}\,4} \mathrm{dispBranch}(p, q, b)$. -/
def IsDispersionBigMFeasible (M : ℝ) (p q : GridPoint) (z : ℝ) (δ : Fin 4 → ℕ) : Prop :=
  (∀ b : Fin 4, δ b = 0 ∨ δ b = 1) ∧ (∑ b : Fin 4, δ b = 1) ∧
    ∀ b : Fin 4, z ≤ dispBranch p q b + M * (1 - (δ b : ℝ))

/-- Characterization of `WildfireDetection.IsDispersionBigMFeasible`. -/
@[simp, grind =] lemma isDispersionBigMFeasible_iff {M : ℝ} {p q : GridPoint} {z : ℝ}
    {δ : Fin 4 → ℕ} :
    IsDispersionBigMFeasible M p q z δ ↔
      (∀ b : Fin 4, δ b = 0 ∨ δ b = 1) ∧ (∑ b : Fin 4, δ b = 1) ∧
        ∀ b : Fin 4, z ≤ dispBranch p q b + M * (1 - (δ b : ℝ)) := Iff.rfl

private lemma real_natAbs_sub_eq_abs (a c : ℤ) : (((a - c).natAbs : ℕ) : ℝ) = |(a : ℝ) - c| := by
  have hz := congr_arg (Int.cast (R := ℝ)) (Int.natCast_natAbs (a - c))
  simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using hz

private lemma abs_dispBranch_le_intLInfDist (p q : GridPoint) (b : Fin 4) :
    |dispBranch p q b| ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) := by
  rw [intLInfDist_two_eq_max, Nat.cast_max, real_natAbs_sub_eq_abs, real_natAbs_sub_eq_abs]
  fin_cases b
  · exact le_max_left _ _
  · simp [abs_sub_comm]
  · exact le_max_right _ _
  · simp [abs_sub_comm]

private lemma exists_dispBranch_eq_intLInfDist (p q : GridPoint) :
    ∃ b : Fin 4, dispBranch p q b = (Combinatorics.Grid.intLInfDist p q : ℝ) := by
  rw [intLInfDist_two_eq_max, Nat.cast_max, real_natAbs_sub_eq_abs, real_natAbs_sub_eq_abs]
  rcases le_total |(p 0 : ℝ) - q 0| |(p 1 : ℝ) - q 1| with hmax | hmax
  · rw [max_eq_right hmax]
    rcases le_total (q 1 : ℝ) (p 1 : ℝ) with hsign | hsign
    · exact ⟨2, by simp [abs_of_nonneg (sub_nonneg.mpr hsign)]⟩
    · exact ⟨3, by rw [dispBranch_three, abs_of_nonpos (sub_nonpos.mpr hsign)]; ring⟩
  · rw [max_eq_left hmax]
    rcases le_total (q 0 : ℝ) (p 0 : ℝ) with hsign | hsign
    · exact ⟨0, by simp [abs_of_nonneg (sub_nonneg.mpr hsign)]⟩
    · exact ⟨1, by rw [dispBranch_one, abs_of_nonpos (sub_nonpos.mpr hsign)]; ring⟩

/-- Exact Big-$M$ linearization equivalence for pairwise $\ell_\infty$ dispersion: whenever
$2 \|p - q\|_\infty \le M$ (for instance $M = 2\,\mathrm{diam}(\mathcal{I}_d)$), there exists a
binary branch selector $\delta \in \{0, 1\}^4$ satisfying
`WildfireDetection.IsDispersionBigMFeasible` if and only if $z \le \|p - q\|_\infty$, so maximizing
$z$ recovers $\|p - q\|_\infty$ without relaxation gap. -/
theorem exists_dispersionBigM_iff_le_intLInfDist {M : ℝ} {p q : GridPoint}
    (hM : 2 * (Combinatorics.Grid.intLInfDist p q : ℝ) ≤ M) {z : ℝ} :
    (∃ δ : Fin 4 → ℕ, IsDispersionBigMFeasible M p q z δ) ↔
      z ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨δ, hδ⟩
    obtain ⟨hbin, hsum, hbnd⟩ := isDispersionBigMFeasible_iff.mp hδ
    have hex : ∃ b : Fin 4, δ b = 1 := by
      by_contra! hnot
      have hall0 : ∀ b : Fin 4, δ b = 0 := fun b ↦ (hbin b).resolve_right (hnot b)
      simp [hall0] at hsum
    obtain ⟨b₀, hb₀⟩ := hex; have hle := hbnd b₀
    rw [hb₀, Nat.cast_one, sub_self, mul_zero, add_zero] at hle
    exact hle.trans (le_abs_self _ |>.trans (abs_dispBranch_le_intLInfDist p q b₀))
  · obtain ⟨bStar, hbStar⟩ := exists_dispBranch_eq_intLInfDist p q
    refine ⟨fun b ↦ if b = bStar then 1 else 0, isDispersionBigMFeasible_iff.mpr
      ⟨fun b ↦ by split_ifs <;> simp, by simp, fun b ↦ ?_⟩⟩
    by_cases hb : b = bStar
    · subst hb; simp [hbStar, hz]
    · simp only [ite_eq_right hb, Nat.cast_zero, sub_zero, mul_one]
      linarith [(abs_le.mp (abs_dispBranch_le_intLInfDist p q b)).1]

end ExtensionsAndDispersion

section BrownianStepKernel

/-- Constraint-safe single-hop $\ell_\infty$ neighbor finset for the `Brownian` baseline at cell
$i$ with remaining battery $b$: consists of all drone cells $j \in \mathcal{I}_d \cap
\mathcal{A}_1(i)$ from which the nearest charging station remains reachable within $b - 1$ steps. -/
def batterySafeNeighbors (Id C : Finset GridPoint) (hC : C.Nonempty) (i : GridPoint) (b : ℤ) :
    Finset GridPoint :=
  (Id ∩ Combinatorics.Grid.intLInfBall i 1).filter
    (fun j ↦ (nearestChargerLInfDist C hC j : ℤ) ≤ b - 1)

/-- Definitional unfolding of `WildfireDetection.batterySafeNeighbors`. -/
lemma batterySafeNeighbors_def (Id C : Finset GridPoint) (hC : C.Nonempty)
    (i : GridPoint) (b : ℤ) :
    batterySafeNeighbors Id C hC i b =
      (Id ∩ Combinatorics.Grid.intLInfBall i 1).filter
        (fun j ↦ (nearestChargerLInfDist C hC j : ℤ) ≤ b - 1) := rfl

/-- Membership characterization for `WildfireDetection.batterySafeNeighbors`. -/
@[simp, grind =] lemma mem_batterySafeNeighbors {Id C : Finset GridPoint} {hC : C.Nonempty}
    {i j : GridPoint} {b : ℤ} :
    j ∈ batterySafeNeighbors Id C hC i b ↔
      j ∈ Id ∧ j ∈ Combinatorics.Grid.intLInfBall i 1 ∧
        (nearestChargerLInfDist C hC j : ℤ) ≤ b - 1 := by
  rw [batterySafeNeighbors_def, Finset.mem_filter, Finset.mem_inter, and_assoc]

/-- Non-stranding theorem for the constraint-safe `Brownian` baseline: on any rectangular grid $R$
containing all charging stations $\mathcal{C}$, whenever $i \in R$, $1 \le b$, and $D_i \le b$,
`WildfireDetection.batterySafeNeighbors` is nonempty (witnessed by stepping toward a nearest
charging station via `WildfireDetection.lInfStepToward`). -/
theorem batterySafeNeighbors_nonempty_of_rect {R : Combinatorics.Grid.GenIntRect 2}
    {C : Finset GridPoint} {hC : C.Nonempty} (hCsub : C ⊆ R.toFinset)
    {i : GridPoint} (hi : i ∈ R.toFinset) {b : ℤ} (hb1 : 1 ≤ b)
    (hreach : (nearestChargerLInfDist C hC i : ℤ) ≤ b) :
    (batterySafeNeighbors R.toFinset C hC i b).Nonempty := by
  obtain ⟨c, hcC, hdist⟩ := exists_mem_eq_nearestChargerLInfDist C hC i
  refine ⟨lInfStepToward i c, mem_batterySafeNeighbors.mpr
    ⟨lInfStepToward_mem_rect hi (hCsub hcC), lInfStepToward_mem_intLInfBall_one i c, ?_⟩⟩
  have hle_nat : nearestChargerLInfDist C hC (lInfStepToward i c) ≤
      nearestChargerLInfDist C hC i - 1 := by
    calc nearestChargerLInfDist C hC (lInfStepToward i c)
        ≤ Combinatorics.Grid.intLInfDist (lInfStepToward i c) c :=
          nearestChargerLInfDist_le_of_mem hC hcC _
      _ = Combinatorics.Grid.intLInfDist i c - 1 := intLInfDist_lInfStepToward i c
      _ = nearestChargerLInfDist C hC i - 1 := by rw [hdist]
  omega

end BrownianStepKernel

end Papers.arxiv_2609_11829
