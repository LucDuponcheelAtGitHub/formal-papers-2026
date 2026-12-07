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

public import Papers.arxiv_2609_11829.DiffusionKernel
public import Papers.arxiv_2609_11829.GridEnvironment

/-!
# Ground Sensor and Charging-Station Placement Models

This module formalizes the static infrastructure placement models and baselines for ground sensors
and drone charging stations on $\mathbb{Z}^2$ from `arXiv:2609.11829v3`:
direct-coverage static placement (`WildfireDetection.simplePlacementObj`,
`WildfireDetection.IsDomainConstrainedPlacement`, `WildfireDetection.IsLiteralSimplePlacement`,
`WildfireDetection.IsRepairedSimplePlacement`), fixed pre-existing sensor reduction
(`WildfireDetection.IsFixedSensorConsistent`, `WildfireDetection.residualSensorLayout`), the
partial neighbor-coverage LP (`WildfireDetection.partialCoverageRaw`,
`WildfireDetection.IsPartialCoverageLPFeasible`, `WildfireDetection.cappedPartialCoverage`), its
specialization to Gaussian-weighted max-coverage (`WildfireDetection.immediateSensorKernel`,
`WildfireDetection.repairedGaussianCovObj`, `WildfireDetection.literalSec51GaussianObj`), and
dominance over the uniform random placement baseline
(`WildfireDetection.uniformRandomGaussianCovAvg`, `WildfireDetection.fixedCountPlacements`).

## Main declarations

- `WildfireDetection.emptyPlacement`, `WildfireDetection.placementOfSubsets`,
  `WildfireDetection.IsDomainConstrainedPlacement`, `WildfireDetection.simplePlacementObj`,
  `WildfireDetection.IsLiteralSimplePlacement`, `WildfireDetection.IsRepairedSimplePlacement`,
  `WildfireDetection.repairedSimplePlacement_pairwise_sep`,
  `WildfireDetection.isRepairedSimplePlacement_placementOfSubsets_iff`,
  `WildfireDetection.exists_literalSimplePlacement_adjacent_sensors_table5`,
  `WildfireDetection.exists_literalSimplePlacement_adjacent_chargers_table5`,
  `WildfireDetection.isRepairedSimplePlacement_table5_full_witness`,
  `WildfireDetection.exists_optimal_repairedSimplePlacement`.
- `WildfireDetection.IsFixedSensorConsistent`,
  `WildfireDetection.simplePlacementObj_of_isFixedSensorConsistent`,
  `WildfireDetection.sum_sensor_le_iff_sdiff_le_of_isFixedSensorConsistent`,
  `WildfireDetection.residualSensorLayout`, `WildfireDetection.extendWithFixedSensors`,
  `WildfireDetection.fixedSensor_repairedSimplePlacement_opt_equiv`.
- `WildfireDetection.mem_intLInfBall_comm`, `WildfireDetection.partialCoverageRaw`,
  `WildfireDetection.IsPartialCoverageLPFeasible`, `WildfireDetection.cappedPartialCoverage`,
  `WildfireDetection.isPartialCoverageLPFeasible_cappedPartialCoverage`,
  `WildfireDetection.sum_mul_le_sum_mul_cappedPartialCoverage`,
  `WildfireDetection.sum_le_sum_cappedPartialCoverage`,
  `WildfireDetection.isOptimal_cappedPartialCoverage`, `WildfireDetection.immediateSensorKernel`,
  `WildfireDetection.cappedPartialCoverage_immediateSensorKernel_eq`,
  `WildfireDetection.cappedPartialCoverage_appendixConvCoeff_eq`,
  `WildfireDetection.cappedPartialCoverage_uniformWalkKernel_eq`,
  `WildfireDetection.repairedGaussianCovObj`, `WildfireDetection.literalSec51GaussianObj`,
  `WildfireDetection.literalSec51GaussianObj_eq_zero_of_no_sensors`,
  `WildfireDetection.literalSec51GaussianObj_eq_zero_of_le_crossExclRadius`,
  `WildfireDetection.repairedGaussianCovObj_eq_lp_opt`,
  `WildfireDetection.discrepancy2_table5_gaussianCov_counterexample`.
- `WildfireDetection.uniformRandomGaussianCovAvg`,
  `WildfireDetection.uniformRandomGaussianCovAvg_le_sup'`,
  `WildfireDetection.exists_mem_repairedGaussianCovObj_ge_uniformRandomAvg`,
  `WildfireDetection.uniformRandomGaussianCovAvg_lt_sup'_iff`,
  `WildfireDetection.fixedCountPlacements`, `WildfireDetection.localizedRiskOrigin`,
  `WildfireDetection.table5_gaussianCov_strictly_beats_uniformRandom`.

## Source correspondence

- `neurips_2026.tex` (`arXiv:2609.11829v3`):
  - Section 5.1 (`\label{gaussian-coverage}`, lines 601–608):
    `WildfireDetection.IsDomainConstrainedPlacement`, `WildfireDetection.repairedGaussianCovObj`,
    `WildfireDetection.literalSec51GaussianObj`, `WildfireDetection.uniformRandomGaussianCovAvg`,
    `WildfireDetection.fixedCountPlacements`,
    `WildfireDetection.exists_mem_repairedGaussianCovObj_ge_uniformRandomAvg`,
    `WildfireDetection.uniformRandomGaussianCovAvg_lt_sup'_iff`,
    `WildfireDetection.table5_gaussianCov_strictly_beats_uniformRandom`.
  - Appendix D (`\label{appendix:par values}`, Table 6 `\label{tab:parameter_values}`):
    `WildfireDetection.isRepairedSimplePlacement_table5_full_witness`,
    `WildfireDetection.exists_literalSimplePlacement_adjacent_sensors_table5`,
    `WildfireDetection.exists_literalSimplePlacement_adjacent_chargers_table5`,
    `WildfireDetection.discrepancy2_table5_gaussianCov_counterexample`.
  - Appendix E.1 (`\label{appendix:max coverage ground}`, `\label{eq:maxcov_placement}`,
    `\label{eq:maxcov_placement_a}`–`\label{eq:maxcov_placement_g}`, lines 1368–1407):
    `WildfireDetection.simplePlacementObj`, `WildfireDetection.IsLiteralSimplePlacement`,
    `WildfireDetection.IsRepairedSimplePlacement`,
    `WildfireDetection.repairedSimplePlacement_pairwise_sep`,
    `WildfireDetection.exists_optimal_repairedSimplePlacement`,
    `WildfireDetection.IsFixedSensorConsistent`, `WildfireDetection.residualSensorLayout`,
    `WildfireDetection.fixedSensor_repairedSimplePlacement_opt_equiv`,
    `WildfireDetection.partialCoverageRaw`, `WildfireDetection.IsPartialCoverageLPFeasible`,
    `WildfireDetection.cappedPartialCoverage`, `WildfireDetection.isOptimal_cappedPartialCoverage`,
    `WildfireDetection.immediateSensorKernel`,
    `WildfireDetection.cappedPartialCoverage_immediateSensorKernel_eq`,
    `WildfireDetection.repairedGaussianCovObj_eq_lp_opt`.

## Formalization notes

Two statement discrepancies in `neurips_2026.tex`
(`arXiv:2609.11829v3`) are recorded and resolved here:

1. **Spatial exclusion indices and superscripts in `\eqref{eq:maxcov_placement_e}` and
   `\eqref{eq:maxcov_placement_f}` (Appendix E.1, lines 1377–1382)**:
   Line 1382 states that `\eqref{eq:maxcov_placement_e}`–`\eqref{eq:maxcov_placement_g}` enforce
   spatial exclusion between two ground sensors, two charging stations, and a ground sensor and a
   charging station, whereas line 1377 writes $x_i^g + x_i^c \le 1$ on $\mathcal{N}_g$ and line
   1378 writes $x_i^g + x_j^c \le 1$ on $\mathcal{N}_c$. On `WildfireDetection.table5Layout`,
   `WildfireDetection.IsLiteralSimplePlacement` permits adjacent ground sensors at $(0, 0)$ and
   $(1, 0)$ (`WildfireDetection.exists_literalSimplePlacement_adjacent_sensors_table5`) and
   adjacent charging stations at $(0, 0)$ and $(1, 0)$
   (`WildfireDetection.exists_literalSimplePlacement_adjacent_chargers_table5`). Replacing those
   constraints by $x_i^g + x_j^g \le 1$ on $\mathcal{N}_g$ and $x_i^c + x_j^c \le 1$ on
   $\mathcal{N}_c$ yields `WildfireDetection.IsRepairedSimplePlacement`, which enforces strict
   $\ell_\infty$ separation (`WildfireDetection.repairedSimplePlacement_pairwise_sep`) and admits
   full-capacity witnesses (`WildfireDetection.isRepairedSimplePlacement_table5_full_witness`).
2. **Three-way minimum vs. capped additive coverage in Section 5.1 (`\label{gaussian-coverage}`,
   line 604) vs. Appendix E.1 (lines 1387–1406)**:
   Line 604 writes $r_{it}^d \min(1, K_i(x_i^c), x_i^g)$ instead of
   $r_{it}^d \min(1, K_i(\bm{x}^c) + x_i^g)$. Whenever $x_i^g = 0$ and $0 \le \gamma^c$, the
   literal summand vanishes regardless of charger placement
   (`WildfireDetection.literalSec51GaussianObj_eq_zero_of_no_sensors`), and when $m \le \rho_{cg}$
   it vanishes on every domain-constrained placement satisfying
   `WildfireDetection.IsRepairedSimplePlacement`
   (`WildfireDetection.literalSec51GaussianObj_eq_zero_of_le_crossExclRadius`). Appendix E.1
   (lines 1387–1406) instead derives Gaussian coverage from the partial-coverage LP
   $\phi_i \le \sum_k \gamma_{ik}^g x_k^g + \sum_k \gamma_{ik}^c x_k^c$, $0 \le \phi_i \le 1$ with
   $\gamma_{ik}^g = \mathbf{1}_{i=k}$, $d = 0$, whose exact LP optimum is
   $\min(1, K_i(\bm{x}^c) + x_i^g)$
   (`WildfireDetection.cappedPartialCoverage_immediateSensorKernel_eq`,
   `WildfireDetection.repairedGaussianCovObj_eq_lp_opt`), strictly exceeding
   `WildfireDetection.literalSec51GaussianObj` on `WildfireDetection.table5Layout`
   (`WildfireDetection.discrepancy2_table5_gaussianCov_counterexample`). Line 1389 also writes
   $\mathcal{A}_d(k)$ and $\mathcal{A}_{d'}(k)$ with center $k$ rather than $i$;
   `WildfireDetection.partialCoverageRaw` centers the balls at $i$, with ball membership symmetric
   in $(i, k)$ (`WildfireDetection.mem_intLInfBall_comm`).
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

section CanonicalPlacementsAndSimpleModel

/-- The identically zero placement with no ground sensors and no charging stations placed. -/
def emptyPlacement : SensorChargerPlacement := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

lemma emptyPlacement_def : emptyPlacement = ⟨fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

@[simp, grind =] lemma emptyPlacement_sensor (i : GridPoint) : emptyPlacement.sensor i = 0 := rfl
@[simp, grind =] lemma emptyPlacement_charger (i : GridPoint) : emptyPlacement.charger i = 0 := rfl

lemma isBinaryPlacement_emptyPlacement : IsBinaryPlacement emptyPlacement :=
  isBinaryPlacement_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩

@[simp, grind =] lemma placedSensors_emptyPlacement (Ig : Finset GridPoint) :
    placedSensors Ig emptyPlacement = ∅ := by ext i; simp

@[simp, grind =] lemma placedChargers_emptyPlacement (Ic : Finset GridPoint) :
    placedChargers Ic emptyPlacement = ∅ := by ext i; simp

/-- Canonical binary placement placing ground sensors on $S \subseteq \mathbb{Z}^2$ and charging
stations on $C \subseteq \mathbb{Z}^2$ (and $0$ outside $S$ and $C$). -/
def placementOfSubsets (S C : Finset GridPoint) : SensorChargerPlacement :=
  ⟨fun i ↦ if i ∈ S then 1 else 0, fun i ↦ if i ∈ C then 1 else 0⟩

lemma placementOfSubsets_def (S C : Finset GridPoint) :
    placementOfSubsets S C = ⟨fun i ↦ if i ∈ S then 1 else 0, fun i ↦ if i ∈ C then 1 else 0⟩ :=
  rfl

@[simp, grind =] lemma placementOfSubsets_sensor (S C : Finset GridPoint) (i : GridPoint) :
    (placementOfSubsets S C).sensor i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =] lemma placementOfSubsets_charger (S C : Finset GridPoint) (i : GridPoint) :
    (placementOfSubsets S C).charger i = if i ∈ C then 1 else 0 := rfl

lemma placementOfSubsets_empty : placementOfSubsets ∅ ∅ = emptyPlacement := by ext i <;> simp

lemma isBinaryPlacement_placementOfSubsets (S C : Finset GridPoint) :
    IsBinaryPlacement (placementOfSubsets S C) := by
  rw [isBinaryPlacement_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (simp only [placementOfSubsets_sensor, placementOfSubsets_charger]; split_ifs <;> simp)

@[simp, grind =] lemma placedSensors_placementOfSubsets (Ig S C : Finset GridPoint) :
    placedSensors Ig (placementOfSubsets S C) = Ig ∩ S := by ext i; simp

@[simp, grind =] lemma placedChargers_placementOfSubsets (Ic S C : Finset GridPoint) :
    placedChargers Ic (placementOfSubsets S C) = Ic ∩ C := by ext i; simp

lemma placedSensors_placementOfSubsets_of_subset {Ig S : Finset GridPoint} (hS : S ⊆ Ig)
    (C : Finset GridPoint) : placedSensors Ig (placementOfSubsets S C) = S := by
  rw [placedSensors_placementOfSubsets, Finset.inter_eq_right.mpr hS]

lemma placedChargers_placementOfSubsets_of_subset {Ic C : Finset GridPoint} (S : Finset GridPoint)
    (hC : C ⊆ Ic) : placedChargers Ic (placementOfSubsets S C) = C := by
  rw [placedChargers_placementOfSubsets, Finset.inter_eq_right.mpr hC]

private lemma finset_eq_of_ite_one_zero_eq {S₁ S₂ : Finset GridPoint}
    (h : ∀ i : GridPoint, (if i ∈ S₁ then (1 : ℕ) else 0) = if i ∈ S₂ then 1 else 0) :
    S₁ = S₂ := by
  ext i; have hi := h i; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

lemma placementOfSubsets_injective :
    Function.Injective (fun sc : Finset GridPoint × Finset GridPoint ↦
      placementOfSubsets sc.1 sc.2) := by
  rintro ⟨S₁, C₁⟩ ⟨S₂, C₂⟩ h
  exact Prod.ext (finset_eq_of_ite_one_zero_eq fun i ↦ congr_arg (fun P ↦ P.sensor i) h)
    (finset_eq_of_ite_one_zero_eq fun i ↦ congr_arg (fun P ↦ P.charger i) h)

/-- Domain-constrained binary placement predicate $\mathcal{F}_1$: $P$ is binary, places no ground
sensors in $\mathcal{I} \setminus \mathcal{I}_g$, and places no charging stations in
$\mathcal{I} \setminus \mathcal{I}_c$. -/
def IsDomainConstrainedPlacement (I Ig Ic : Finset GridPoint)
    (P : SensorChargerPlacement) : Prop :=
  IsBinaryPlacement P ∧ (∀ i ∈ I \ Ig, P.sensor i = 0) ∧ (∀ i ∈ I \ Ic, P.charger i = 0)

lemma isDomainConstrainedPlacement_def (I Ig Ic : Finset GridPoint) (P : SensorChargerPlacement) :
    IsDomainConstrainedPlacement I Ig Ic P =
      (IsBinaryPlacement P ∧ (∀ i ∈ I \ Ig, P.sensor i = 0) ∧ (∀ i ∈ I \ Ic, P.charger i = 0)) :=
  rfl

@[simp, grind =] lemma isDomainConstrainedPlacement_iff {I Ig Ic : Finset GridPoint}
    {P : SensorChargerPlacement} :
    IsDomainConstrainedPlacement I Ig Ic P ↔
      IsBinaryPlacement P ∧ (∀ i ∈ I \ Ig, P.sensor i = 0) ∧ (∀ i ∈ I \ Ic, P.charger i = 0) :=
  Iff.rfl

lemma isDomainConstrainedPlacement_placementOfSubsets (I : Finset GridPoint)
    {Ig Ic S C : Finset GridPoint} (hS : S ⊆ Ig) (hC : C ⊆ Ic) :
    IsDomainConstrainedPlacement I Ig Ic (placementOfSubsets S C) :=
  ⟨isBinaryPlacement_placementOfSubsets S C,
    fun i hi ↦ by simp [show i ∉ S from fun hs ↦ (Finset.mem_sdiff.mp hi).2 (hS hs)],
    fun i hi ↦ by simp [show i ∉ C from fun hc ↦ (Finset.mem_sdiff.mp hi).2 (hC hc)]⟩

/-- Direct-coverage static wildfire risk objective
$\sum_{i \in \mathcal{I}_g} r_i^s x_i^g + \sum_{i \in \mathcal{I}_c} r_i^s x_i^c$ on layout $L$. -/
noncomputable def simplePlacementObj (L : GridLayout) (rs : GridPoint → ℝ)
    (P : SensorChargerPlacement) : ℝ :=
  (∑ i ∈ L.sensorCells, rs i * (P.sensor i : ℝ)) + ∑ i ∈ L.chargerCells, rs i * (P.charger i : ℝ)

lemma simplePlacementObj_def (L : GridLayout) (rs : GridPoint → ℝ) (P : SensorChargerPlacement) :
    simplePlacementObj L rs P =
      (∑ i ∈ L.sensorCells, rs i * (P.sensor i : ℝ)) +
        ∑ i ∈ L.chargerCells, rs i * (P.charger i : ℝ) := rfl

@[simp, grind =] lemma simplePlacementObj_emptyPlacement (L : GridLayout) (rs : GridPoint → ℝ) :
    simplePlacementObj L rs emptyPlacement = 0 := by simp [simplePlacementObj_def]

private lemma sum_mul_indicator_eq_sum_filter (s : Finset GridPoint) (f : GridPoint → ℝ)
    {x : GridPoint → ℕ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    (∑ i ∈ s, f i * (x i : ℝ)) = ∑ i ∈ s.filter (fun i ↦ x i = 1), f i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h | h <;> simp [h]

/-- For any binary placement $P$, `WildfireDetection.simplePlacementObj` equals the sum of static
risk over placed ground sensors plus the sum of static risk over placed charging stations. -/
theorem simplePlacementObj_eq_sum_placed (L : GridLayout) (rs : GridPoint → ℝ)
    {P : SensorChargerPlacement} (hbin : IsBinaryPlacement P) :
    simplePlacementObj L rs P =
      (∑ i ∈ placedSensors L.sensorCells P, rs i) +
        ∑ i ∈ placedChargers L.chargerCells P, rs i := by
  rw [isBinaryPlacement_iff] at hbin
  rw [simplePlacementObj_def, placedSensors_def, placedChargers_def,
    sum_mul_indicator_eq_sum_filter L.sensorCells rs hbin.1,
    sum_mul_indicator_eq_sum_filter L.chargerCells rs hbin.2]

lemma simplePlacementObj_placementOfSubsets (L : GridLayout) (rs : GridPoint → ℝ)
    {S C : Finset GridPoint} (hS : S ⊆ L.sensorCells) (hC : C ⊆ L.chargerCells) :
    simplePlacementObj L rs (placementOfSubsets S C) = (∑ i ∈ S, rs i) + ∑ i ∈ C, rs i := by
  rw [simplePlacementObj_eq_sum_placed L rs (isBinaryPlacement_placementOfSubsets S C),
    placedSensors_placementOfSubsets_of_subset hS C,
    placedChargers_placementOfSubsets_of_subset S hC]

/-- Direct-coverage placement predicate imposing binary variables, co-location mutual exclusion,
sensor and charger capacity bounds, and the pairwise inequalities $x_i^g + x_i^c \le 1$ on
$\mathcal{N}_g$, $x_i^g + x_j^c \le 1$ on $\mathcal{N}_c$, and $x_j^g + x_i^c \le 1$ on
$\mathcal{N}_{cg}$. -/
def IsLiteralSimplePlacement (L : GridLayout) (P : SensorChargerPlacement) : Prop :=
  IsBinaryPlacement P ∧
    (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
    (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
    (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
    (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.charger p.1 ≤ 1) ∧
    (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius, P.sensor p.1 + P.charger p.2 ≤ 1) ∧
    (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
      P.sensor p.2 + P.charger p.1 ≤ 1)

lemma isLiteralSimplePlacement_def (L : GridLayout) (P : SensorChargerPlacement) :
    IsLiteralSimplePlacement L P = (IsBinaryPlacement P ∧
      (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
      (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
      (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.charger p.1 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius,
        P.sensor p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
        P.sensor p.2 + P.charger p.1 ≤ 1)) := rfl

@[simp, grind =] lemma isLiteralSimplePlacement_iff {L : GridLayout} {P : SensorChargerPlacement} :
    IsLiteralSimplePlacement L P ↔ IsBinaryPlacement P ∧
      (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
      (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
      (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.charger p.1 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius,
        P.sensor p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
        P.sensor p.2 + P.charger p.1 ≤ 1) := Iff.rfl

/-- Repaired feasibility predicate for the direct-coverage placement integer program, enforcing
co-location mutual exclusion, sensor and charger budgets, sensor-sensor exclusion
$x_i^g + x_j^g \le 1$ on $\mathcal{N}_g$, charger-charger exclusion $x_i^c + x_j^c \le 1$ on
$\mathcal{N}_c$, and charger-sensor exclusion $x_j^g + x_i^c \le 1$ on $\mathcal{N}_{cg}$. -/
def IsRepairedSimplePlacement (L : GridLayout) (P : SensorChargerPlacement) : Prop :=
  IsBinaryPlacement P ∧
    (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
    (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
    (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
    (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
    (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius, P.charger p.1 + P.charger p.2 ≤ 1) ∧
    (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
      P.sensor p.2 + P.charger p.1 ≤ 1)

lemma isRepairedSimplePlacement_def (L : GridLayout) (P : SensorChargerPlacement) :
    IsRepairedSimplePlacement L P = (IsBinaryPlacement P ∧
      (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
      (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
      (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius,
        P.charger p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
        P.sensor p.2 + P.charger p.1 ≤ 1)) := rfl

@[simp, grind =] lemma isRepairedSimplePlacement_iff {L : GridLayout} {P : SensorChargerPlacement} :
    IsRepairedSimplePlacement L P ↔ IsBinaryPlacement P ∧
      (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ∧
      (∑ i ∈ L.chargerCells, P.charger i ≤ L.maxChargers) ∧
      (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius,
        P.charger p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
        P.sensor p.2 + P.charger p.1 ≤ 1) := Iff.rfl

lemma isRepairedSimplePlacement_emptyPlacement (L : GridLayout) :
    IsRepairedSimplePlacement L emptyPlacement :=
  ⟨isBinaryPlacement_emptyPlacement, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Exact pairwise $\ell_\infty$ separation and mutual-exclusion guarantees under
`WildfireDetection.IsRepairedSimplePlacement`: distinct placed sensors are separated by strictly
more than $\rho_g$, distinct placed chargers are separated by strictly more than $\rho_c$, every
placed charger and placed sensor are distinct and separated by strictly more than $\rho_{cg}$, and
placed sensors and placed chargers on $\mathcal{I}_g \cap \mathcal{I}_c$ are disjoint. -/
theorem repairedSimplePlacement_pairwise_sep {L : GridLayout} {P : SensorChargerPlacement}
    (hP : IsRepairedSimplePlacement L P) :
    (∀ i ∈ placedSensors L.sensorCells P, ∀ j ∈ placedSensors L.sensorCells P,
      i ≠ j → L.sensorExclRadius < Combinatorics.Grid.intLInfDist i j) ∧
    (∀ i ∈ placedChargers L.chargerCells P, ∀ j ∈ placedChargers L.chargerCells P,
      i ≠ j → L.chargerExclRadius < Combinatorics.Grid.intLInfDist i j) ∧
    (∀ c ∈ placedChargers L.chargerCells P, ∀ s ∈ placedSensors L.sensorCells P,
      c ≠ s ∧ L.crossExclRadius < Combinatorics.Grid.intLInfDist c s) ∧
    Disjoint (placedSensors (L.sensorCells ∩ L.chargerCells) P)
      (placedChargers (L.sensorCells ∩ L.chargerCells) P) := by
  obtain ⟨_, hcoloc, _, _, hsens, hchg, hcross⟩ := isRepairedSimplePlacement_iff.mp hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj hne
    obtain ⟨hiG, hi1⟩ := mem_placedSensors.mp hi; obtain ⟨hjG, hj1⟩ := mem_placedSensors.mp hj
    by_contra! hle
    have hp := hsens (i, j) (mem_sensorExclPairs.mpr ⟨hiG, hjG, hne, hle⟩)
    dsimp only at hp; omega
  · intro i hi j hj hne
    obtain ⟨hiC, hi1⟩ := mem_placedChargers.mp hi; obtain ⟨hjC, hj1⟩ := mem_placedChargers.mp hj
    by_contra! hle
    have hp := hchg (i, j) (mem_chargerExclPairs.mpr ⟨hiC, hjC, hne, hle⟩)
    dsimp only at hp; omega
  · intro c hc s hs
    obtain ⟨hcC, hc1⟩ := mem_placedChargers.mp hc; obtain ⟨hsG, hs1⟩ := mem_placedSensors.mp hs
    have hne : c ≠ s := fun h ↦ by
      subst h; have hle := hcoloc c (Finset.mem_inter.mpr ⟨hsG, hcC⟩); omega
    refine ⟨hne, ?_⟩
    by_contra! hle
    have hp := hcross (c, s) (mem_crossExclPairs.mpr ⟨hcC, hsG, hne, hle⟩)
    dsimp only at hp; omega
  · rw [Finset.disjoint_left]
    intro i hiS hiC
    obtain ⟨hi_inter, hi1⟩ := mem_placedSensors.mp hiS
    obtain ⟨_, hc1⟩ := mem_placedChargers.mp hiC
    have hle := hcoloc i hi_inter; omega

/-- Subset-level characterization of `WildfireDetection.IsRepairedSimplePlacement` for canonical
placements `placementOfSubsets S C` supported on $S \subseteq \mathcal{I}_g$ and
$C \subseteq \mathcal{I}_c$. -/
theorem isRepairedSimplePlacement_placementOfSubsets_iff {L : GridLayout}
    {S C : Finset GridPoint} (hS : S ⊆ L.sensorCells) (hC : C ⊆ L.chargerCells) :
    IsRepairedSimplePlacement L (placementOfSubsets S C) ↔
      Disjoint S C ∧ S.card ≤ L.maxSensors ∧ C.card ≤ L.maxChargers ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → L.sensorExclRadius < Combinatorics.Grid.intLInfDist i j) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → L.chargerExclRadius < Combinatorics.Grid.intLInfDist i j) ∧
      (∀ c ∈ C, ∀ s ∈ S, L.crossExclRadius < Combinatorics.Grid.intLInfDist c s) := by
  have hbin := isBinaryPlacement_placementOfSubsets S C
  have hpS := placedSensors_placementOfSubsets_of_subset hS C
  have hpC := placedChargers_placementOfSubsets_of_subset S hC
  constructor
  · intro hrep
    obtain ⟨hsepS, hsepC, hsepCS, _⟩ := repairedSimplePlacement_pairwise_sep hrep
    obtain ⟨_, _, h1c, h1d, _, _, _⟩ := isRepairedSimplePlacement_iff.mp hrep
    rw [← card_placedSensors_eq_sum _ hbin, hpS] at h1c
    rw [← card_placedChargers_eq_sum _ hbin, hpC] at h1d
    rw [hpS] at hsepS hsepCS; rw [hpC] at hsepC hsepCS
    exact ⟨Finset.disjoint_left.mpr fun i hiS hiC ↦ (hsepCS i hiC i hiS).1 rfl,
      h1c, h1d, hsepS, hsepC, fun c hc s hs ↦ (hsepCS c hc s hs).2⟩
  · rintro ⟨hdisj, hcS, hcC, hsepS, hsepC, hsepCS⟩
    refine isRepairedSimplePlacement_iff.mpr ⟨hbin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; simp only [placementOfSubsets_sensor, placementOfSubsets_charger]
      split_ifs with hiS hiC
      · exact False.elim (Finset.disjoint_left.mp hdisj hiS hiC)
      all_goals omega
    · rwa [← card_placedSensors_eq_sum _ hbin, hpS]
    · rwa [← card_placedChargers_eq_sum _ hbin, hpC]
    · rintro ⟨i, j⟩ hp; obtain ⟨_, _, hne, hd⟩ := mem_sensorExclPairs.mp hp
      dsimp only at hne hd ⊢; simp only [placementOfSubsets_sensor]
      split_ifs with hiS hjS
      · exact False.elim ((hsepS i hiS j hjS hne).not_ge hd)
      all_goals omega
    · rintro ⟨i, j⟩ hp; obtain ⟨_, _, hne, hd⟩ := mem_chargerExclPairs.mp hp
      dsimp only at hne hd ⊢; simp only [placementOfSubsets_charger]
      split_ifs with hiC hjC
      · exact False.elim ((hsepC i hiC j hjC hne).not_ge hd)
      all_goals omega
    · rintro ⟨c, s⟩ hp; obtain ⟨_, _, _, hd⟩ := mem_crossExclPairs.mp hp
      dsimp only at hd ⊢; simp only [placementOfSubsets_sensor, placementOfSubsets_charger]
      split_ifs with hsS hcC
      · exact False.elim ((hsepCS c hcC s hsS).not_ge hd)
      all_goals omega

private lemma exists_literalSimplePlacement_sensor_pair {L : GridLayout} {i j : GridPoint}
    (hi : i ∈ L.sensorCells) (hj : j ∈ L.sensorCells) (hne : i ≠ j)
    (hd : Combinatorics.Grid.intLInfDist i j ≤ L.sensorExclRadius) (hmax : 2 ≤ L.maxSensors) :
    ∃ P : SensorChargerPlacement, IsLiteralSimplePlacement L P ∧
      IsDomainConstrainedPlacement L.rect.toFinset L.sensorCells L.chargerCells P ∧
      P.sensor i = 1 ∧ P.sensor j = 1 ∧
      (i, j) ∈ sensorExclPairs L.sensorCells L.sensorExclRadius ∧
      ¬ IsRepairedSimplePlacement L P := by
  have hS : ({i, j} : Finset GridPoint) ⊆ L.sensorCells :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  let P := placementOfSubsets {i, j} ∅
  have hbin := isBinaryPlacement_placementOfSubsets {i, j} ∅
  have hle1 := (isBinaryPlacement_iff_le_one.mp hbin).1
  have hsum : ∑ x ∈ L.sensorCells, P.sensor x = 2 := by
    rw [← card_placedSensors_eq_sum _ hbin, placedSensors_placementOfSubsets_of_subset hS ∅,
      Finset.card_pair hne]
  have hexcl : (i, j) ∈ sensorExclPairs L.sensorCells L.sensorExclRadius :=
    mem_sensorExclPairs.mpr ⟨hi, hj, hne, hd⟩
  refine ⟨P, isLiteralSimplePlacement_iff.mpr ⟨hbin, fun x _ ↦ by simpa [P] using hle1 x,
    hsum ▸ hmax, by simp [P], fun p _ ↦ by simpa [P] using hle1 p.1,
    fun p _ ↦ by simpa [P] using hle1 p.1, fun p _ ↦ by simpa [P] using hle1 p.2⟩,
    isDomainConstrainedPlacement_placementOfSubsets _ hS (Finset.empty_subset _),
    by simp [P], by simp [P], hexcl, fun hrep ↦ ?_⟩
  have hbad := (isRepairedSimplePlacement_iff.mp hrep).2.2.2.2.1 (i, j) hexcl; simp [P] at hbad

private lemma exists_literalSimplePlacement_charger_pair {L : GridLayout} {i j : GridPoint}
    (hi : i ∈ L.chargerCells) (hj : j ∈ L.chargerCells) (hne : i ≠ j)
    (hd : Combinatorics.Grid.intLInfDist i j ≤ L.chargerExclRadius) (hmax : 2 ≤ L.maxChargers) :
    ∃ P : SensorChargerPlacement, IsLiteralSimplePlacement L P ∧
      IsDomainConstrainedPlacement L.rect.toFinset L.sensorCells L.chargerCells P ∧
      P.charger i = 1 ∧ P.charger j = 1 ∧
      (i, j) ∈ chargerExclPairs L.chargerCells L.chargerExclRadius ∧
      ¬ IsRepairedSimplePlacement L P := by
  have hC : ({i, j} : Finset GridPoint) ⊆ L.chargerCells :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  let P := placementOfSubsets ∅ {i, j}
  have hbin := isBinaryPlacement_placementOfSubsets ∅ {i, j}
  have hle1 := (isBinaryPlacement_iff_le_one.mp hbin).2
  have hsum : ∑ x ∈ L.chargerCells, P.charger x = 2 := by
    rw [← card_placedChargers_eq_sum _ hbin, placedChargers_placementOfSubsets_of_subset ∅ hC,
      Finset.card_pair hne]
  have hexcl : (i, j) ∈ chargerExclPairs L.chargerCells L.chargerExclRadius :=
    mem_chargerExclPairs.mpr ⟨hi, hj, hne, hd⟩
  refine ⟨P, isLiteralSimplePlacement_iff.mpr ⟨hbin, fun x _ ↦ by simpa [P] using hle1 x,
    by simp [P], hsum ▸ hmax, fun p _ ↦ by simpa [P] using hle1 p.1,
    fun p _ ↦ by simpa [P] using hle1 p.2, fun p _ ↦ by simpa [P] using hle1 p.1⟩,
    isDomainConstrainedPlacement_placementOfSubsets _ (Finset.empty_subset _) hC,
    by simp [P], by simp [P], hexcl, fun hrep ↦ ?_⟩
  have hbad := (isRepairedSimplePlacement_iff.mp hrep).2.2.2.2.2.1 (i, j) hexcl; simp [P] at hbad

private lemma mkGridPoint_mem_table5GridRect {x y : ℤ} (h : 0 ≤ x ∧ x ≤ 29 ∧ 0 ≤ y ∧ y ≤ 29) :
    mkGridPoint x y ∈ table5GridRect.toFinset := by
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset]; intro k; fin_cases k <;> simp [h]

private lemma intLInfDist_origin_one_zero :
    Combinatorics.Grid.intLInfDist (mkGridPoint 0 0) (mkGridPoint 1 0) = 1 := by
  rw [intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero, mkGridPoint_one, mkGridPoint_one]
  decide

/-- Counterexample on `WildfireDetection.table5Layout` showing that
`WildfireDetection.IsLiteralSimplePlacement` permits placing two adjacent ground sensors at
$(0, 0)$ and $(1, 0)$ within the ground-sensor exclusion radius $\rho_g = 1$ (violating
`WildfireDetection.IsRepairedSimplePlacement`). -/
theorem exists_literalSimplePlacement_adjacent_sensors_table5 :
    ∃ P : SensorChargerPlacement, IsLiteralSimplePlacement table5Layout P ∧
      IsDomainConstrainedPlacement table5Layout.rect.toFinset
        table5Layout.sensorCells table5Layout.chargerCells P ∧
      P.sensor (mkGridPoint 0 0) = 1 ∧ P.sensor (mkGridPoint 1 0) = 1 ∧
      (mkGridPoint 0 0, mkGridPoint 1 0) ∈
        sensorExclPairs table5Layout.sensorCells table5Layout.sensorExclRadius ∧
      ¬ IsRepairedSimplePlacement table5Layout P :=
  exists_literalSimplePlacement_sensor_pair
    (table5Layout_sensorCells ▸ mkGridPoint_mem_table5GridRect (by omega))
    (table5Layout_sensorCells ▸ mkGridPoint_mem_table5GridRect (by omega)) (by simp)
    (by rw [intLInfDist_origin_one_zero, table5Layout_sensorExclRadius])
    (by rw [table5Layout_maxSensors]; decide)

/-- Counterexample on `WildfireDetection.table5Layout` showing that
`WildfireDetection.IsLiteralSimplePlacement` permits placing two adjacent charging stations at
$(0, 0)$ and $(1, 0)$ within the charger exclusion radius $\rho_c = 10$ (violating
`WildfireDetection.IsRepairedSimplePlacement`). -/
theorem exists_literalSimplePlacement_adjacent_chargers_table5 :
    ∃ P : SensorChargerPlacement, IsLiteralSimplePlacement table5Layout P ∧
      IsDomainConstrainedPlacement table5Layout.rect.toFinset
        table5Layout.sensorCells table5Layout.chargerCells P ∧
      P.charger (mkGridPoint 0 0) = 1 ∧ P.charger (mkGridPoint 1 0) = 1 ∧
      (mkGridPoint 0 0, mkGridPoint 1 0) ∈
        chargerExclPairs table5Layout.chargerCells table5Layout.chargerExclRadius ∧
      ¬ IsRepairedSimplePlacement table5Layout P :=
  exists_literalSimplePlacement_charger_pair
    (table5Layout_chargerCells ▸ mkGridPoint_mem_table5GridRect (by omega))
    (table5Layout_chargerCells ▸ mkGridPoint_mem_table5GridRect (by omega)) (by simp)
    (by rw [intLInfDist_origin_one_zero, table5Layout_chargerExclRadius]; decide)
    (by rw [table5Layout_maxChargers])

private lemma isRepairedSimplePlacement_of_full_witness {L : GridLayout}
    (hex : ∃ P : SensorChargerPlacement, IsBinaryPlacement P ∧
      (placedSensors L.sensorCells P).card = L.maxSensors ∧
      (placedChargers L.chargerCells P).card = L.maxChargers ∧
      (∀ i ∈ L.sensorCells ∩ L.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∀ p ∈ sensorExclPairs L.sensorCells L.sensorExclRadius, P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs L.chargerCells L.chargerExclRadius,
        P.charger p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs L.chargerCells L.sensorCells L.crossExclRadius,
        P.charger p.1 + P.sensor p.2 ≤ 1)) :
    ∃ P : SensorChargerPlacement, IsRepairedSimplePlacement L P ∧
      (placedSensors L.sensorCells P).card = L.maxSensors ∧
      (placedChargers L.chargerCells P).card = L.maxChargers := by
  obtain ⟨P, hbin, hcS, hcC, h1b, h1e, h1f, h1g⟩ := hex
  refine ⟨P, isRepairedSimplePlacement_iff.mpr ⟨hbin, h1b, ?_, ?_, h1e, h1f, ?_⟩, hcS, hcC⟩
  · rw [← card_placedSensors_eq_sum _ hbin, hcS]
  · rw [← card_placedChargers_eq_sum _ hbin, hcC]
  · intro p hp; have h := h1g p hp; omega

/-- Full-capacity feasibility witness for `WildfireDetection.IsRepairedSimplePlacement` on
`WildfireDetection.table5Layout`, placing $8$ ground sensors and $2$ charging stations. -/
theorem isRepairedSimplePlacement_table5_full_witness :
    ∃ P : SensorChargerPlacement, IsRepairedSimplePlacement table5Layout P ∧
      (placedSensors table5Layout.sensorCells P).card = 8 ∧
      (placedChargers table5Layout.chargerCells P).card = 2 :=
  isRepairedSimplePlacement_of_full_witness exists_full_feasible_placement_table5Layout

private lemma isRepairedSimplePlacement_canonicalize {L : GridLayout} {P : SensorChargerPlacement}
    (hP : IsRepairedSimplePlacement L P) :
    IsRepairedSimplePlacement L
        (placementOfSubsets (placedSensors L.sensorCells P) (placedChargers L.chargerCells P)) ∧
      ∀ rs : GridPoint → ℝ,
        simplePlacementObj L rs
          (placementOfSubsets (placedSensors L.sensorCells P) (placedChargers L.chargerCells P)) =
          simplePlacementObj L rs P := by
  obtain ⟨hsepS, hsepC, hsepCS, _⟩ := repairedSimplePlacement_pairwise_sep hP
  obtain ⟨hbin, _, h1c, h1d, _, _, _⟩ := isRepairedSimplePlacement_iff.mp hP
  rw [← card_placedSensors_eq_sum _ hbin] at h1c; rw [← card_placedChargers_eq_sum _ hbin] at h1d
  refine ⟨(isRepairedSimplePlacement_placementOfSubsets_iff
    (placedSensors_subset _ _) (placedChargers_subset _ _)).mpr
      ⟨Finset.disjoint_left.mpr fun i hiS hiC ↦ (hsepCS i hiC i hiS).1 rfl,
        h1c, h1d, hsepS, hsepC, fun c hc s hs ↦ (hsepCS c hc s hs).2⟩, fun rs ↦ ?_⟩
  rw [simplePlacementObj_placementOfSubsets L rs (placedSensors_subset _ _)
      (placedChargers_subset _ _), simplePlacementObj_eq_sum_placed L rs hbin]

/-- Existence of a globally optimal domain-constrained placement maximizing
`WildfireDetection.simplePlacementObj` over all placements satisfying
`WildfireDetection.IsRepairedSimplePlacement` on any layout $L$ and static risk map $r^s$. -/
theorem exists_optimal_repairedSimplePlacement (L : GridLayout) (rs : GridPoint → ℝ) :
    ∃ P_opt : SensorChargerPlacement,
      IsRepairedSimplePlacement L P_opt ∧
      IsDomainConstrainedPlacement L.rect.toFinset L.sensorCells L.chargerCells P_opt ∧
      ∀ P : SensorChargerPlacement,
        IsRepairedSimplePlacement L P →
          simplePlacementObj L rs P ≤ simplePlacementObj L rs P_opt := by
  classical
  let emb : Finset GridPoint × Finset GridPoint ↪ SensorChargerPlacement :=
    ⟨fun sc ↦ placementOfSubsets sc.1 sc.2, placementOfSubsets_injective⟩
  let univCand :=
    ((L.sensorCells.powerset ×ˢ L.chargerCells.powerset).map emb).filter
      (IsRepairedSimplePlacement L)
  have hempty : emptyPlacement ∈ univCand := Finset.mem_filter.mpr
    ⟨Finset.mem_map.mpr ⟨(∅, ∅), by simp, placementOfSubsets_empty⟩,
      isRepairedSimplePlacement_emptyPlacement L⟩
  obtain ⟨P_opt, hmem, hmax⟩ :=
    Finset.exists_max_image univCand (simplePlacementObj L rs) ⟨emptyPlacement, hempty⟩
  obtain ⟨hmap, hrep⟩ := Finset.mem_filter.mp hmem
  obtain ⟨⟨S_opt, C_opt⟩, hSC, rfl⟩ := Finset.mem_map.mp hmap
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hSC
  refine ⟨placementOfSubsets S_opt C_opt, hrep,
    isDomainConstrainedPlacement_placementOfSubsets _ hSC.1 hSC.2, fun P hP ↦ ?_⟩
  obtain ⟨hP'_rep, hP'_obj⟩ := isRepairedSimplePlacement_canonicalize hP
  rw [← hP'_obj rs]
  exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
    ⟨(placedSensors L.sensorCells P, placedChargers L.chargerCells P),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (placedSensors_subset _ _),
        Finset.mem_powerset.mpr (placedChargers_subset _ _)⟩, rfl⟩, hP'_rep⟩)

end CanonicalPlacementsAndSimpleModel

section FixedPreExistingSensors

/-- Consistency predicate requiring $x_i^g = 1$ at every pre-existing ground sensor $i \in
\mathrm{fixedG}$. -/
def IsFixedSensorConsistent (fixedG : Finset GridPoint) (P : SensorChargerPlacement) : Prop :=
  ∀ i ∈ fixedG, P.sensor i = 1

lemma isFixedSensorConsistent_def (fixedG : Finset GridPoint) (P : SensorChargerPlacement) :
    IsFixedSensorConsistent fixedG P = ∀ i ∈ fixedG, P.sensor i = 1 := rfl

@[simp, grind =] lemma isFixedSensorConsistent_iff {fixedG : Finset GridPoint}
    {P : SensorChargerPlacement} :
    IsFixedSensorConsistent fixedG P ↔ ∀ i ∈ fixedG, P.sensor i = 1 := Iff.rfl

@[grind =] lemma isFixedSensorConsistent_empty (P : SensorChargerPlacement) :
    IsFixedSensorConsistent ∅ P := by simp

/-- Additive decomposition of `WildfireDetection.simplePlacementObj` into the constant risk on
$\mathrm{fixedG} \subseteq \mathcal{I}_g$ plus the residual objective on
$\mathcal{I}_g \setminus \mathrm{fixedG}$ and $\mathcal{I}_c$. -/
theorem simplePlacementObj_of_isFixedSensorConsistent {L : GridLayout}
    {fixedG : Finset GridPoint} (hsub : fixedG ⊆ L.sensorCells) (rs : GridPoint → ℝ)
    {P : SensorChargerPlacement} (hfix : IsFixedSensorConsistent fixedG P) :
    simplePlacementObj L rs P =
      (∑ i ∈ fixedG, rs i) + (∑ i ∈ L.sensorCells \ fixedG, rs i * (P.sensor i : ℝ)) +
        ∑ i ∈ L.chargerCells, rs i * (P.charger i : ℝ) := by
  rw [simplePlacementObj_def, ← Finset.sum_sdiff hsub]
  have hsum_fix : (∑ i ∈ fixedG, rs i * (P.sensor i : ℝ)) = ∑ i ∈ fixedG, rs i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hfix i hi, Nat.cast_one, mul_one]
  rw [hsum_fix, add_comm (∑ i ∈ L.sensorCells \ fixedG, _)]

/-- Equivalence between the full ground-sensor capacity bound $\le n_g$ on $\mathcal{I}_g$ and the
residual bound $\le n_g - |\mathrm{fixedG}|$ on $\mathcal{I}_g \setminus \mathrm{fixedG}$ when
$\mathrm{fixedG} \subseteq \mathcal{I}_g$ and $|\mathrm{fixedG}| \le n_g$. -/
theorem sum_sensor_le_iff_sdiff_le_of_isFixedSensorConsistent {L : GridLayout}
    {fixedG : Finset GridPoint} (hsub : fixedG ⊆ L.sensorCells)
    (hcard : fixedG.card ≤ L.maxSensors) {P : SensorChargerPlacement}
    (hfix : IsFixedSensorConsistent fixedG P) :
    (∑ i ∈ L.sensorCells, P.sensor i ≤ L.maxSensors) ↔
      (∑ i ∈ L.sensorCells \ fixedG, P.sensor i ≤ L.maxSensors - fixedG.card) := by
  rw [← Finset.sum_sdiff hsub]
  have hsum_fix : (∑ i ∈ fixedG, P.sensor i) = fixedG.card := by
    rw [Finset.sum_congr rfl fun i hi ↦ hfix i hi, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_fix]; omega

/-- Residual layout obtained after fixing pre-existing ground sensors on $\mathrm{fixedG}$:
removes $\mathrm{fixedG}$ and its $\rho_g$-exclusion neighborhood from $\mathcal{I}_g$, removes
$\mathrm{fixedG}$ and its $\rho_{cg}$-exclusion neighborhood from $\mathcal{I}_c$, and sets
`maxSensors` to $n_g - |\mathrm{fixedG}|$. -/
def residualSensorLayout (L : GridLayout) (fixedG : Finset GridPoint) : GridLayout :=
  { L with
    sensorCells := (L.sensorCells \ fixedG).filter fun j ↦
      ∀ i ∈ fixedG, L.sensorExclRadius < Combinatorics.Grid.intLInfDist i j
    chargerCells := (L.chargerCells \ fixedG).filter fun c ↦
      ∀ i ∈ fixedG, L.crossExclRadius < Combinatorics.Grid.intLInfDist c i
    sensorCells_subset :=
      (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans L.sensorCells_subset)
    chargerCells_subset :=
      (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans L.chargerCells_subset)
    maxSensors := L.maxSensors - fixedG.card }

lemma residualSensorLayout_def (L : GridLayout) (fixedG : Finset GridPoint) :
    residualSensorLayout L fixedG = { L with
      sensorCells := (L.sensorCells \ fixedG).filter fun j ↦
        ∀ i ∈ fixedG, L.sensorExclRadius < Combinatorics.Grid.intLInfDist i j
      chargerCells := (L.chargerCells \ fixedG).filter fun c ↦
        ∀ i ∈ fixedG, L.crossExclRadius < Combinatorics.Grid.intLInfDist c i
      sensorCells_subset :=
        (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans L.sensorCells_subset)
      chargerCells_subset :=
        (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans L.chargerCells_subset)
      maxSensors := L.maxSensors - fixedG.card } := rfl

@[simp, grind =] lemma residualSensorLayout_maxSensors (L : GridLayout)
    (fixedG : Finset GridPoint) :
    (residualSensorLayout L fixedG).maxSensors = L.maxSensors - fixedG.card := rfl

/-- Extends a residual placement $Q$ by setting $x_i^g = 1$ on $i \in \mathrm{fixedG}$ while
retaining $Q$ outside $\mathrm{fixedG}$ and on all charger sites. -/
def extendWithFixedSensors (fixedG : Finset GridPoint)
    (Q : SensorChargerPlacement) : SensorChargerPlacement :=
  ⟨fun i ↦ if i ∈ fixedG then 1 else Q.sensor i, Q.charger⟩

lemma extendWithFixedSensors_def (fixedG : Finset GridPoint) (Q : SensorChargerPlacement) :
    extendWithFixedSensors fixedG Q = ⟨fun i ↦ if i ∈ fixedG then 1 else Q.sensor i, Q.charger⟩ :=
  rfl

@[simp, grind =] lemma extendWithFixedSensors_sensor (fixedG : Finset GridPoint)
    (Q : SensorChargerPlacement) (i : GridPoint) :
    (extendWithFixedSensors fixedG Q).sensor i = if i ∈ fixedG then 1 else Q.sensor i := rfl

@[simp, grind =] lemma extendWithFixedSensors_charger (fixedG : Finset GridPoint)
    (Q : SensorChargerPlacement) (i : GridPoint) :
    (extendWithFixedSensors fixedG Q).charger i = Q.charger i := rfl

lemma isFixedSensorConsistent_extendWithFixedSensors (fixedG : Finset GridPoint)
    (Q : SensorChargerPlacement) :
    IsFixedSensorConsistent fixedG (extendWithFixedSensors fixedG Q) := fun i hi ↦ by simp [hi]

lemma extendWithFixedSensors_placementOfSubsets (fixedG S C : Finset GridPoint) :
    extendWithFixedSensors fixedG (placementOfSubsets S C) = placementOfSubsets (fixedG ∪ S) C := by
  ext i; · by_cases hi : i ∈ fixedG <;> simp [hi]
  · rfl

/-- Exact feasible-value equivalence between optimizing `WildfireDetection.simplePlacementObj` on
$L$ subject to `WildfireDetection.IsRepairedSimplePlacement` and
`WildfireDetection.IsFixedSensorConsistent` on $\mathrm{fixedG} \subseteq \mathcal{I}_g$ versus
optimizing on `WildfireDetection.residualSensorLayout` $L\;\mathrm{fixedG}$ with residual budget
$n_g - |\mathrm{fixedG}|$. -/
theorem fixedSensor_repairedSimplePlacement_opt_equiv {L : GridLayout}
    {fixedG : Finset GridPoint} (hsub : fixedG ⊆ L.sensorCells)
    (hcard : fixedG.card ≤ L.maxSensors)
    (hsep : sensorExclPairs fixedG L.sensorExclRadius = ∅) (rs : GridPoint → ℝ) :
    (∀ P : SensorChargerPlacement, IsRepairedSimplePlacement L P →
      IsFixedSensorConsistent fixedG P → ∃ Q : SensorChargerPlacement,
        IsRepairedSimplePlacement (residualSensorLayout L fixedG) Q ∧
        simplePlacementObj L rs P =
          (∑ i ∈ fixedG, rs i) + simplePlacementObj (residualSensorLayout L fixedG) rs Q) ∧
    (∀ Q : SensorChargerPlacement,
      IsRepairedSimplePlacement (residualSensorLayout L fixedG) Q → ∃ P : SensorChargerPlacement,
        IsRepairedSimplePlacement L P ∧ IsFixedSensorConsistent fixedG P ∧
        simplePlacementObj L rs P =
          (∑ i ∈ fixedG, rs i) + simplePlacementObj (residualSensorLayout L fixedG) rs Q) := by
  let Lr := residualSensorLayout L fixedG
  have hSg_sdiff : Lr.sensorCells ⊆ L.sensorCells \ fixedG := Finset.filter_subset _ _
  have hSc_sdiff : Lr.chargerCells ⊆ L.chargerCells \ fixedG := Finset.filter_subset _ _
  have hSg_L := hSg_sdiff.trans Finset.sdiff_subset
  have hSc_L := hSc_sdiff.trans Finset.sdiff_subset
  constructor
  · intro P hP hfix
    obtain ⟨hsepS, hsepC, hsepCS, _⟩ := repairedSimplePlacement_pairwise_sep hP
    obtain ⟨hbin, _, h1c, h1d, _, _, _⟩ := isRepairedSimplePlacement_iff.mp hP
    have hS_in : placedSensors (L.sensorCells \ fixedG) P ⊆ Lr.sensorCells := fun j hj ↦ by
      obtain ⟨hj_sd, hj1⟩ := mem_placedSensors.mp hj
      obtain ⟨hjG, hj_not⟩ := Finset.mem_sdiff.mp hj_sd
      exact Finset.mem_filter.mpr ⟨hj_sd, fun i hi ↦ hsepS i
        (mem_placedSensors.mpr ⟨hsub hi, hfix i hi⟩) j (mem_placedSensors.mpr ⟨hjG, hj1⟩)
        (fun h ↦ hj_not (h ▸ hi))⟩
    have hC_in : placedChargers L.chargerCells P ⊆ Lr.chargerCells := fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_placedChargers.mp hc).1, fun hc_fix ↦
        (hsepCS c hc c (mem_placedSensors.mpr ⟨hsub hc_fix, hfix c hc_fix⟩)).1 rfl⟩,
        fun i hi ↦ (hsepCS c hc i (mem_placedSensors.mpr ⟨hsub hi, hfix i hi⟩)).2⟩
    have hsubS : placedSensors (L.sensorCells \ fixedG) P ⊆ placedSensors L.sensorCells P :=
      fun _ hj ↦ mem_placedSensors.mpr
        ⟨Finset.sdiff_subset (mem_placedSensors.mp hj).1, (mem_placedSensors.mp hj).2⟩
    refine ⟨placementOfSubsets (placedSensors (L.sensorCells \ fixedG) P)
        (placedChargers L.chargerCells P),
      (isRepairedSimplePlacement_placementOfSubsets_iff hS_in hC_in).mpr
        ⟨Finset.disjoint_left.mpr fun i hiS hiC ↦ (hsepCS i hiC i (hsubS hiS)).1 rfl, ?_, ?_,
          fun i hi j hj hne ↦ hsepS i (hsubS hi) j (hsubS hj) hne, hsepC,
          fun c hc s hs ↦ (hsepCS c hc s (hsubS hs)).2⟩, ?_⟩
    · rw [card_placedSensors_eq_sum _ hbin]
      exact (sum_sensor_le_iff_sdiff_le_of_isFixedSensorConsistent hsub hcard hfix).mp h1c
    · rwa [card_placedChargers_eq_sum _ hbin]
    · rw [simplePlacementObj_of_isFixedSensorConsistent hsub rs hfix,
        simplePlacementObj_placementOfSubsets _ rs hS_in hC_in,
        sum_mul_indicator_eq_sum_filter (L.sensorCells \ fixedG) rs
          (isBinaryPlacement_iff.mp hbin).1,
        sum_mul_indicator_eq_sum_filter L.chargerCells rs (isBinaryPlacement_iff.mp hbin).2,
        ← placedSensors_def, ← placedChargers_def, add_assoc]
  · intro Q hQ
    obtain ⟨hQ'_rep, hQ'_obj⟩ := isRepairedSimplePlacement_canonicalize hQ
    let S_q := placedSensors Lr.sensorCells Q; let C_q := placedChargers Lr.chargerCells Q
    have hSq_Lr : S_q ⊆ Lr.sensorCells := placedSensors_subset _ _
    have hCq_Lr : C_q ⊆ Lr.chargerCells := placedChargers_subset _ _
    obtain ⟨hdisj_SC, hcSq, hcCq, hsepSq, hsepCq, hsepCSq⟩ :=
      (isRepairedSimplePlacement_placementOfSubsets_iff hSq_Lr hCq_Lr).mp hQ'_rep
    have hdisj_fS : Disjoint fixedG S_q := Finset.disjoint_left.mpr fun i hi hSq ↦
      (Finset.mem_sdiff.mp (hSg_sdiff (hSq_Lr hSq))).2 hi
    have hdisj_fC : Disjoint fixedG C_q := Finset.disjoint_left.mpr fun i hi hCq ↦
      (Finset.mem_sdiff.mp (hSc_sdiff (hCq_Lr hCq))).2 hi
    have hfuS_sub : fixedG ∪ S_q ⊆ L.sensorCells := Finset.union_subset hsub (hSq_Lr.trans hSg_L)
    have hCq_sub : C_q ⊆ L.chargerCells := hCq_Lr.trans hSc_L
    refine ⟨extendWithFixedSensors fixedG (placementOfSubsets S_q C_q),
      ?_, isFixedSensorConsistent_extendWithFixedSensors _ _, ?_⟩
    · rw [extendWithFixedSensors_placementOfSubsets,
        isRepairedSimplePlacement_placementOfSubsets_iff hfuS_sub hCq_sub]
      refine ⟨Finset.disjoint_union_left.mpr ⟨hdisj_fC, hdisj_SC⟩, ?_, hcCq, ?_, hsepCq, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj_fS]
        have hcSq' : S_q.card ≤ L.maxSensors - fixedG.card := hcSq; omega
      · intro i hi j hj hne
        rcases Finset.mem_union.mp hi with hif | hiSq <;>
          rcases Finset.mem_union.mp hj with hjf | hjSq
        · by_contra! hd
          have hmem : (i, j) ∈ sensorExclPairs fixedG L.sensorExclRadius :=
            mem_sensorExclPairs.mpr ⟨hif, hjf, hne, hd⟩
          rw [hsep] at hmem; exact Finset.notMem_empty _ hmem
        · exact (Finset.mem_filter.mp (hSq_Lr hjSq)).2 i hif
        · rw [Combinatorics.Grid.intLInfDist_comm]
          exact (Finset.mem_filter.mp (hSq_Lr hiSq)).2 j hjf
        · exact hsepSq i hiSq j hjSq hne
      · intro c hc s hs; rcases Finset.mem_union.mp hs with hsf | hsSq
        · exact (Finset.mem_filter.mp (hCq_Lr hc)).2 s hsf
        · exact hsepCSq c hc s hsSq
    · rw [extendWithFixedSensors_placementOfSubsets,
        simplePlacementObj_placementOfSubsets L rs hfuS_sub hCq_sub,
        Finset.sum_union hdisj_fS, add_assoc,
        ← simplePlacementObj_placementOfSubsets Lr rs hSq_Lr hCq_Lr, hQ'_obj rs]

end FixedPreExistingSensors

section PartialCoverageLPAndGaussianModel

/-- Symmetry of closed $\ell_\infty$ neighborhood membership on $\mathbb{Z}^2$:
$k \in \mathcal{A}_d(i)$ if and only if $i \in \mathcal{A}_d(k)$. -/
theorem mem_intLInfBall_comm {i k : GridPoint} {d : ℕ} :
    k ∈ Combinatorics.Grid.intLInfBall i d ↔ i ∈ Combinatorics.Grid.intLInfBall k d := by
  rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.mem_intLInfBall,
    Combinatorics.Grid.intLInfDist_comm]

/-- Uncapped partial-coverage upper bound
$\sum_{k \in \mathcal{I}_g \cap \mathcal{A}_{d_g}(i)} \gamma_{ik}^g x_k^g +
\sum_{k \in \mathcal{I}_c \cap \mathcal{A}_{d_c}(i)} \gamma_{ik}^c x_k^c$ at grid cell $i$. -/
noncomputable def partialCoverageRaw (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (i : GridPoint) : ℝ :=
  (∑ k ∈ Ig ∩ Combinatorics.Grid.intLInfBall i dg, γg i k * (P.sensor k : ℝ)) +
    ∑ k ∈ Ic ∩ Combinatorics.Grid.intLInfBall i dc, γc i k * (P.charger k : ℝ)

lemma partialCoverageRaw_def (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (i : GridPoint) :
    partialCoverageRaw γg γc Ig Ic dg dc P i =
      (∑ k ∈ Ig ∩ Combinatorics.Grid.intLInfBall i dg, γg i k * (P.sensor k : ℝ)) +
        ∑ k ∈ Ic ∩ Combinatorics.Grid.intLInfBall i dc, γc i k * (P.charger k : ℝ) := rfl

@[simp, grind =] lemma partialCoverageRaw_emptyPlacement (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (i : GridPoint) :
    partialCoverageRaw γg γc Ig Ic dg dc emptyPlacement i = 0 := by simp [partialCoverageRaw_def]

lemma partialCoverageRaw_nonneg {γg γc : GridPoint → GridPoint → ℝ}
    (hγg : 0 ≤ γg) (hγc : 0 ≤ γc) (Ig Ic : Finset GridPoint) (dg dc : ℕ)
    (P : SensorChargerPlacement) (i : GridPoint) :
    0 ≤ partialCoverageRaw γg γc Ig Ic dg dc P i :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγg i k) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγc i k) (Nat.cast_nonneg _))

/-- Feasibility predicate for auxiliary fractional coverage variables $\phi$ in the
partial-coverage linear program over $\mathcal{I}_g \cup \mathcal{I}_c$. -/
def IsPartialCoverageLPFeasible (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement)
    (φ : GridPoint → ℝ) : Prop :=
  ∀ i ∈ Ig ∪ Ic, 0 ≤ φ i ∧ φ i ≤ 1 ∧ φ i ≤ partialCoverageRaw γg γc Ig Ic dg dc P i

lemma isPartialCoverageLPFeasible_def (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (φ : GridPoint → ℝ) :
    IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ =
      (∀ i ∈ Ig ∪ Ic, 0 ≤ φ i ∧ φ i ≤ 1 ∧ φ i ≤ partialCoverageRaw γg γc Ig Ic dg dc P i) := rfl

@[simp, grind =] lemma isPartialCoverageLPFeasible_iff {γg γc : GridPoint → GridPoint → ℝ}
    {Ig Ic : Finset GridPoint} {dg dc : ℕ} {P : SensorChargerPlacement} {φ : GridPoint → ℝ} :
    IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ ↔
      ∀ i ∈ Ig ∪ Ic, 0 ≤ φ i ∧ φ i ≤ 1 ∧ φ i ≤ partialCoverageRaw γg γc Ig Ic dg dc P i :=
  Iff.rfl

/-- Pointwise capped neighbor-coverage function
$\phi_i^* = \min(1, \mathrm{partialCoverageRaw}_i)$. -/
noncomputable def cappedPartialCoverage (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (i : GridPoint) : ℝ :=
  min 1 (partialCoverageRaw γg γc Ig Ic dg dc P i)

lemma cappedPartialCoverage_def (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (i : GridPoint) :
    cappedPartialCoverage γg γc Ig Ic dg dc P i =
      min 1 (partialCoverageRaw γg γc Ig Ic dg dc P i) := rfl

@[simp, grind =] lemma cappedPartialCoverage_emptyPlacement (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (i : GridPoint) :
    cappedPartialCoverage γg γc Ig Ic dg dc emptyPlacement i = 0 := by
  simp [cappedPartialCoverage_def]

lemma cappedPartialCoverage_le_one (γg γc : GridPoint → GridPoint → ℝ)
    (Ig Ic : Finset GridPoint) (dg dc : ℕ) (P : SensorChargerPlacement) (i : GridPoint) :
    cappedPartialCoverage γg γc Ig Ic dg dc P i ≤ 1 := min_le_left 1 _

lemma cappedPartialCoverage_nonneg {γg γc : GridPoint → GridPoint → ℝ}
    (hγg : 0 ≤ γg) (hγc : 0 ≤ γc) (Ig Ic : Finset GridPoint) (dg dc : ℕ)
    (P : SensorChargerPlacement) (i : GridPoint) :
    0 ≤ cappedPartialCoverage γg γc Ig Ic dg dc P i :=
  le_min zero_le_one (partialCoverageRaw_nonneg hγg hγc Ig Ic dg dc P i)

/-- For nonnegative kernels $0 \le \gamma^g, \gamma^c$, `WildfireDetection.cappedPartialCoverage`
satisfies `WildfireDetection.IsPartialCoverageLPFeasible`. -/
theorem isPartialCoverageLPFeasible_cappedPartialCoverage {γg γc : GridPoint → GridPoint → ℝ}
    (hγg : 0 ≤ γg) (hγc : 0 ≤ γc) (Ig Ic : Finset GridPoint) (dg dc : ℕ)
    (P : SensorChargerPlacement) :
    IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P
      (cappedPartialCoverage γg γc Ig Ic dg dc P) :=
  fun i _ ↦ ⟨cappedPartialCoverage_nonneg hγg hγc Ig Ic dg dc P i,
    cappedPartialCoverage_le_one γg γc Ig Ic dg dc P i, min_le_right 1 _⟩

lemma le_cappedPartialCoverage_of_isPartialCoverageLPFeasible
    {γg γc : GridPoint → GridPoint → ℝ} {Ig Ic : Finset GridPoint} {dg dc : ℕ}
    {P : SensorChargerPlacement} {φ : GridPoint → ℝ}
    (hφ : IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ) {i : GridPoint} (hi : i ∈ Ig ∪ Ic) :
    φ i ≤ cappedPartialCoverage γg γc Ig Ic dg dc P i :=
  le_min (hφ i hi).2.1 (hφ i hi).2.2

/-- Exact weighted LP maximization: for any nonnegative cell weights $w$ and LP-feasible $\phi$,
$\sum_{i \in \mathcal{I}_g \cup \mathcal{I}_c} w_i \phi_i$ is bounded above by its value at
`WildfireDetection.cappedPartialCoverage`. -/
theorem sum_mul_le_sum_mul_cappedPartialCoverage {γg γc : GridPoint → GridPoint → ℝ}
    {Ig Ic : Finset GridPoint} {dg dc : ℕ} {P : SensorChargerPlacement}
    {w : GridPoint → ℝ} (hw : ∀ i, 0 ≤ w i) {φ : GridPoint → ℝ}
    (hφ : IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ) :
    (∑ i ∈ Ig ∪ Ic, w i * φ i) ≤
      ∑ i ∈ Ig ∪ Ic, w i * cappedPartialCoverage γg γc Ig Ic dg dc P i :=
  Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (le_cappedPartialCoverage_of_isPartialCoverageLPFeasible hφ hi) (hw i)

/-- Unweighted partial-coverage LP upper bound ($w_i = 1$):
$\sum_{i \in \mathcal{I}_g \cup \mathcal{I}_c} \phi_i \le
\sum_{i \in \mathcal{I}_g \cup \mathcal{I}_c} \phi_i^*$. -/
theorem sum_le_sum_cappedPartialCoverage {γg γc : GridPoint → GridPoint → ℝ}
    {Ig Ic : Finset GridPoint} {dg dc : ℕ} {P : SensorChargerPlacement} {φ : GridPoint → ℝ}
    (hφ : IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ) :
    (∑ i ∈ Ig ∪ Ic, φ i) ≤ ∑ i ∈ Ig ∪ Ic, cappedPartialCoverage γg γc Ig Ic dg dc P i := by
  simpa using sum_mul_le_sum_mul_cappedPartialCoverage (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) hφ

/-- Combined LP attainment and optimality theorem: when $0 \le \gamma^g, \gamma^c$ and $0 \le w$,
`WildfireDetection.cappedPartialCoverage` is feasible and attains the exact maximum of
$\sum_{i \in \mathcal{I}_g \cup \mathcal{I}_c} w_i \phi_i$. -/
theorem isOptimal_cappedPartialCoverage {γg γc : GridPoint → GridPoint → ℝ}
    (hγg : 0 ≤ γg) (hγc : 0 ≤ γc) (Ig Ic : Finset GridPoint) (dg dc : ℕ)
    (P : SensorChargerPlacement) {w : GridPoint → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P
        (cappedPartialCoverage γg γc Ig Ic dg dc P) ∧
      ∀ φ : GridPoint → ℝ,
        IsPartialCoverageLPFeasible γg γc Ig Ic dg dc P φ →
          (∑ i ∈ Ig ∪ Ic, w i * φ i) ≤
            ∑ i ∈ Ig ∪ Ic, w i * cappedPartialCoverage γg γc Ig Ic dg dc P i :=
  ⟨isPartialCoverageLPFeasible_cappedPartialCoverage hγg hγc Ig Ic dg dc P,
    fun _ hφ ↦ sum_mul_le_sum_mul_cappedPartialCoverage hw hφ⟩

/-- Kronecker-delta direct-coverage kernel $\gamma_{ik}^g = \mathbf{1}_{i = k}$ under which a
ground sensor covers only the grid cell it occupies. -/
def immediateSensorKernel (i k : GridPoint) : ℝ := if i = k then 1 else 0

lemma immediateSensorKernel_def (i k : GridPoint) :
    immediateSensorKernel i k = if i = k then 1 else 0 := rfl

@[simp, grind =] lemma immediateSensorKernel_self (i : GridPoint) :
    immediateSensorKernel i i = 1 := by simp [immediateSensorKernel_def]

lemma immediateSensorKernel_nonneg : 0 ≤ immediateSensorKernel := by
  intro i k; rw [immediateSensorKernel_def]; split_ifs <;> norm_num

private lemma min_one_add_eq_min_one_min_add {s A : ℝ} (hs : 0 ≤ s) :
    min 1 (s + A) = min 1 (min 1 A + s) := by
  rcases le_total A 1 with hle | hge
  · rw [min_eq_right hle, add_comm]
  · rw [min_eq_left hge, min_eq_left (by linarith), min_eq_left (by linarith)]

/-- Gaussian-coverage specialization of `WildfireDetection.cappedPartialCoverage`: setting
$\gamma^g = \mathrm{immediateSensorKernel}$ and $d_g = 0$ at $i \in \mathcal{I}_g$ with $\gamma^c$
supported on $\mathcal{A}_m(i)$ yields $\min(1, x_i^g + \sum_{k \in \mathcal{I}_c} \gamma_{ik}^c
x_k^c) = \min(1, K_i(\bm{x}^c) + x_i^g)$. -/
theorem cappedPartialCoverage_immediateSensorKernel_eq
    (γc : GridPoint → GridPoint → ℝ) {Ig : Finset GridPoint} (Ic : Finset GridPoint) (m : ℕ)
    (P : SensorChargerPlacement) {i : GridPoint} (hi : i ∈ Ig)
    (hvanish : ∀ k ∉ Combinatorics.Grid.intLInfBall i m, γc i k = 0) :
    cappedPartialCoverage immediateSensorKernel γc Ig Ic 0 m P i =
        min 1 ((P.sensor i : ℝ) + ∑ k ∈ Ic, γc i k * (P.charger k : ℝ)) ∧
      cappedPartialCoverage immediateSensorKernel γc Ig Ic 0 m P i =
        min 1 (aggregatedChargerKernel γc Ic P.charger i + (P.sensor i : ℝ)) := by
  have hsens : (∑ k ∈ Ig ∩ Combinatorics.Grid.intLInfBall i 0,
      immediateSensorKernel i k * (P.sensor k : ℝ)) = (P.sensor i : ℝ) := by
    rw [Combinatorics.Grid.intLInfBall_zero, Finset.inter_singleton_of_mem hi,
      Finset.sum_singleton, immediateSensorKernel_self, one_mul]
  have hchg : (∑ k ∈ Ic ∩ Combinatorics.Grid.intLInfBall i m, γc i k * (P.charger k : ℝ)) =
      ∑ k ∈ Ic, γc i k * (P.charger k : ℝ) :=
    Finset.sum_subset Finset.inter_subset_left fun k hk hnot ↦ by
      rw [Finset.mem_inter, not_and] at hnot; rw [hvanish k (hnot hk), zero_mul]
  have h1 : cappedPartialCoverage immediateSensorKernel γc Ig Ic 0 m P i =
      min 1 ((P.sensor i : ℝ) + ∑ k ∈ Ic, γc i k * (P.charger k : ℝ)) := by
    rw [cappedPartialCoverage_def, partialCoverageRaw_def, hsens, hchg]
  exact ⟨h1, by rw [h1, aggregatedChargerKernel_def,
    min_one_add_eq_min_one_min_add (Nat.cast_nonneg _)]⟩

/-- Specialization of `WildfireDetection.cappedPartialCoverage` with
`WildfireDetection.immediateSensorKernel` and `WildfireDetection.appendixConvCoeff` $m$. -/
theorem cappedPartialCoverage_appendixConvCoeff_eq {Ig : Finset GridPoint}
    (Ic : Finset GridPoint) (m : ℕ) (P : SensorChargerPlacement) {i : GridPoint} (hi : i ∈ Ig) :
    cappedPartialCoverage immediateSensorKernel (appendixConvCoeff m) Ig Ic 0 m P i =
      min 1 (aggregatedChargerKernel (appendixConvCoeff m) Ic P.charger i + (P.sensor i : ℝ)) :=
  (cappedPartialCoverage_immediateSensorKernel_eq (appendixConvCoeff m) Ic m P hi
    fun _ hk ↦ appendixConvCoeff_eq_zero_of_notMem_ball hk).2

/-- Specialization of `WildfireDetection.cappedPartialCoverage` with
`WildfireDetection.immediateSensorKernel` and `WildfireDetection.uniformWalkKernel` $m$. -/
theorem cappedPartialCoverage_uniformWalkKernel_eq {Ig : Finset GridPoint}
    (Ic : Finset GridPoint) (m : ℕ) (P : SensorChargerPlacement) {i : GridPoint} (hi : i ∈ Ig) :
    cappedPartialCoverage immediateSensorKernel (uniformWalkKernel m) Ig Ic 0 m P i =
      min 1 (aggregatedChargerKernel (uniformWalkKernel m) Ic P.charger i + (P.sensor i : ℝ)) :=
  (cappedPartialCoverage_immediateSensorKernel_eq (uniformWalkKernel m) Ic m P hi
    fun _ hk ↦ uniformWalkKernel_eq_zero_of_notMem_ball hk).2

/-- Repaired Gaussian-weighted maximum-coverage objective
$\sum_{t=1}^H \sum_{i \in \mathcal{I}} r_{it}^d \min(1, K_i(\bm{x}^c) + x_i^g)$. -/
noncomputable def repairedGaussianCovObj (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ I,
    rd i t * min 1 (aggregatedChargerKernel γc Ic P.charger i + (P.sensor i : ℝ))

lemma repairedGaussianCovObj_def (I Ic : Finset GridPoint) (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) :
    repairedGaussianCovObj I Ic H rd γc P = ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ I,
      rd i t * min 1 (aggregatedChargerKernel γc Ic P.charger i + (P.sensor i : ℝ)) := rfl

@[simp, grind =] lemma repairedGaussianCovObj_zero_horizon (I Ic : Finset GridPoint)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) :
    repairedGaussianCovObj I Ic 0 rd γc P = 0 := by simp [repairedGaussianCovObj_def]

/-- Alternative Gaussian-coverage objective
$\sum_{t=1}^H \sum_{i \in \mathcal{I}} r_{it}^d \min(1, \min(K_i(\bm{x}^c), x_i^g))$ taking the
pointwise three-way minimum of $1$, $K_i(\bm{x}^c)$, and $x_i^g$. -/
noncomputable def literalSec51GaussianObj (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ I,
    rd i t * min 1 (min (aggregatedChargerKernel γc Ic P.charger i) (P.sensor i : ℝ))

lemma literalSec51GaussianObj_def (I Ic : Finset GridPoint) (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) :
    literalSec51GaussianObj I Ic H rd γc P = ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ I,
      rd i t * min 1 (min (aggregatedChargerKernel γc Ic P.charger i) (P.sensor i : ℝ)) := rfl

@[simp, grind =] lemma literalSec51GaussianObj_zero_horizon (I Ic : Finset GridPoint)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) :
    literalSec51GaussianObj I Ic 0 rd γc P = 0 := by simp [literalSec51GaussianObj_def]

lemma literalSec51GaussianObj_integrand_eq_zero_of_sensor_zero {γc : GridPoint → GridPoint → ℝ}
    (hγc : 0 ≤ γc) (Ic : Finset GridPoint) {P : SensorChargerPlacement} {i : GridPoint}
    (h0 : P.sensor i = 0) :
    min 1 (min (aggregatedChargerKernel γc Ic P.charger i) (P.sensor i : ℝ)) = 0 := by
  rw [h0, Nat.cast_zero, min_eq_right (aggregatedChargerKernel_nonneg hγc Ic P.charger i),
    min_eq_right zero_le_one]

/-- Whenever no ground sensors are placed on $\mathcal{I}$ ($x_i^g = 0$ for all $i \in \mathcal{I}$)
and $0 \le \gamma^c$, `WildfireDetection.literalSec51GaussianObj` vanishes identically regardless of
charging-station placement. -/
theorem literalSec51GaussianObj_eq_zero_of_no_sensors {I : Finset GridPoint}
    (Ic : Finset GridPoint) (H : ℕ) (rd : GridPoint → ℕ → ℝ) {γc : GridPoint → GridPoint → ℝ}
    (hγc : 0 ≤ γc) {P : SensorChargerPlacement} (hno : ∀ i ∈ I, P.sensor i = 0) :
    literalSec51GaussianObj I Ic H rd γc P = 0 := by
  rw [literalSec51GaussianObj_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i hi ↦ by
    rw [literalSec51GaussianObj_integrand_eq_zero_of_sensor_zero hγc Ic (hno i hi), mul_zero]

/-- Whenever $m \le \rho_{cg}$, `WildfireDetection.literalSec51GaussianObj` vanishes identically on
every domain-constrained placement satisfying `WildfireDetection.IsRepairedSimplePlacement`. -/
theorem literalSec51GaussianObj_eq_zero_of_le_crossExclRadius {L : GridLayout} {m : ℕ}
    (hm : m ≤ L.crossExclRadius) (H : ℕ) (rd : GridPoint → ℕ → ℝ)
    {γc : GridPoint → GridPoint → ℝ} (hγc : 0 ≤ γc)
    (hvanish : ∀ (i k : GridPoint), k ∉ Combinatorics.Grid.intLInfBall i m → γc i k = 0)
    {P : SensorChargerPlacement} (hrep : IsRepairedSimplePlacement L P)
    (hdom : IsDomainConstrainedPlacement L.rect.toFinset L.sensorCells L.chargerCells P) :
    literalSec51GaussianObj L.rect.toFinset L.chargerCells H rd γc P = 0 := by
  obtain ⟨_, _, hsepCS, _⟩ := repairedSimplePlacement_pairwise_sep hrep
  obtain ⟨hbin, hdomG, _⟩ := isDomainConstrainedPlacement_iff.mp hdom
  rw [literalSec51GaussianObj_def]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  rcases (isBinaryPlacement_iff.mp hbin).1 i with h0 | h1
  · rw [literalSec51GaussianObj_integrand_eq_zero_of_sensor_zero hγc L.chargerCells h0, mul_zero]
  · have hiG : i ∈ L.sensorCells := by
      by_contra hni; have hz := hdomG i (Finset.mem_sdiff.mpr ⟨hi, hni⟩); omega
    have hK0 : aggregatedChargerKernel γc L.chargerCells P.charger i = 0 := by
      rw [aggregatedChargerKernel_def, Finset.sum_eq_zero, min_eq_right zero_le_one]
      intro c hc; rcases (isBinaryPlacement_iff.mp hbin).2 c with hc0 | hc1
      · simp [hc0]
      · have hdist := (hsepCS c (mem_placedChargers.mpr ⟨hc, hc1⟩)
          i (mem_placedSensors.mpr ⟨hiG, h1⟩)).2
        have hnot : c ∉ Combinatorics.Grid.intLInfBall i m := by
          rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_comm]; omega
        rw [hvanish i c hnot, zero_mul]
    rw [hK0, min_eq_left (Nat.cast_nonneg _), min_eq_right zero_le_one, mul_zero]

/-- Equivalence between `WildfireDetection.repairedGaussianCovObj` on $\mathcal{I} = \mathcal{I}_g =
\mathcal{I}_c$ and the exact cumulative-risk-weighted LP optimum of
`WildfireDetection.IsPartialCoverageLPFeasible` with `WildfireDetection.immediateSensorKernel`. -/
theorem repairedGaussianCovObj_eq_lp_opt (I : Finset GridPoint) (H m : ℕ)
    {rd : GridPoint → ℕ → ℝ} (hrd : ∀ i t, 0 ≤ rd i t) {γc : GridPoint → GridPoint → ℝ}
    (hγc : 0 ≤ γc) (hvanish : ∀ i ∈ I, ∀ k ∉ Combinatorics.Grid.intLInfBall i m, γc i k = 0)
    (P : SensorChargerPlacement) :
    repairedGaussianCovObj I I H rd γc P = (∑ i ∈ I ∪ I, (∑ t ∈ Finset.Icc 1 H, rd i t) *
        cappedPartialCoverage immediateSensorKernel γc I I 0 m P i) ∧
      IsPartialCoverageLPFeasible immediateSensorKernel γc I I 0 m P
        (cappedPartialCoverage immediateSensorKernel γc I I 0 m P) ∧
      ∀ φ : GridPoint → ℝ, IsPartialCoverageLPFeasible immediateSensorKernel γc I I 0 m P φ →
        (∑ t ∈ Finset.Icc 1 H, ∑ i ∈ I, rd i t * φ i) ≤ repairedGaussianCovObj I I H rd γc P := by
  have hrew : repairedGaussianCovObj I I H rd γc P = ∑ i ∈ I ∪ I, (∑ t ∈ Finset.Icc 1 H, rd i t) *
      cappedPartialCoverage immediateSensorKernel γc I I 0 m P i := by
    rw [Finset.union_idempotent, repairedGaussianCovObj_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.sum_mul, (cappedPartialCoverage_immediateSensorKernel_eq γc I m P hi
        (hvanish i hi)).2]
  refine ⟨hrew,
    isPartialCoverageLPFeasible_cappedPartialCoverage immediateSensorKernel_nonneg hγc I I 0 m P,
    fun φ hφ ↦ ?_⟩
  rw [hrew, Finset.sum_comm]
  simpa only [Finset.union_idempotent, Finset.sum_mul] using
    sum_mul_le_sum_mul_cappedPartialCoverage (fun i ↦ Finset.sum_nonneg fun t _ ↦ hrd i t) hφ

private lemma repairedGaussianCovObj_eq_lp_sum_of_layout {L : GridLayout}
    (hIg : L.sensorCells = L.rect.toFinset) (hIc : L.chargerCells = L.rect.toFinset)
    (P : SensorChargerPlacement) :
    repairedGaussianCovObj L.rect.toFinset L.chargerCells L.horizon (fun _ _ ↦ 1)
        (uniformWalkKernel 1) P =
      ∑ i ∈ L.sensorCells ∪ L.chargerCells, (∑ _t ∈ Finset.Icc 1 L.horizon, (1 : ℝ)) *
        cappedPartialCoverage immediateSensorKernel (uniformWalkKernel 1)
          L.sensorCells L.chargerCells 0 1 P i := by
  rw [hIg, hIc]
  exact (repairedGaussianCovObj_eq_lp_opt L.rect.toFinset L.horizon 1 (fun _ _ ↦ zero_le_one)
    (uniformWalkKernel_nonneg 1) (fun _ _ _ ↦ uniformWalkKernel_eq_zero_of_notMem_ball) P).1

private def table5WitnessSensors : Finset GridPoint :=
  (Finset.range 8).image fun s : ℕ ↦ mkGridPoint (2 * (s : ℤ)) 11

private def table5WitnessChargers : Finset GridPoint := {mkGridPoint 0 0, mkGridPoint 29 29}

private lemma table5Witness_cross_sep {c s : GridPoint} (hc : c ∈ table5WitnessChargers)
    (hs : s ∈ table5WitnessSensors) : 11 ≤ Combinatorics.Grid.intLInfDist c s := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_range] at hm
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · rw [intLInfDist_two_eq_max, mkGridPoint_one, mkGridPoint_one]
    exact le_trans (by decide : 11 ≤ (0 - (11 : ℤ)).natAbs) (le_max_right _ _)
  · rw [Finset.mem_singleton.mp hc', intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero]
    exact le_trans (by omega : 11 ≤ (29 - 2 * (m : ℤ)).natAbs) (le_max_left _ _)

private lemma isRepairedSimplePlacement_table5Witness :
    let P := placementOfSubsets table5WitnessSensors table5WitnessChargers
    IsRepairedSimplePlacement table5Layout P ∧
      IsDomainConstrainedPlacement table5Layout.rect.toFinset
        table5Layout.sensorCells table5Layout.chargerCells P ∧
      (placedSensors table5Layout.sensorCells P).card = 8 ∧
      (placedChargers table5Layout.chargerCells P).card = 2 := by
  have hS : table5WitnessSensors ⊆ table5Layout.sensorCells := fun i hi ↦ by
    rw [table5Layout_sensorCells]; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hs; exact mkGridPoint_mem_table5GridRect (by omega)
  have hC : table5WitnessChargers ⊆ table5Layout.chargerCells := fun i hi ↦ by
    rw [table5Layout_chargerCells]; rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact mkGridPoint_mem_table5GridRect (by omega)
    · rw [Finset.mem_singleton.mp hi']; exact mkGridPoint_mem_table5GridRect (by omega)
  have hcS : table5WitnessSensors.card = 8 := by
    have hinj : Function.Injective (fun s : ℕ ↦ mkGridPoint (2 * (s : ℤ)) 11) := fun s₁ s₂ h ↦ by
      have h0 := (mkGridPoint_inj.mp h).1; omega
    rw [table5WitnessSensors, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcC : table5WitnessChargers.card = 2 := by rw [table5WitnessChargers, Finset.card_pair]; simp
  refine ⟨(isRepairedSimplePlacement_placementOfSubsets_iff hS hC).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    isDomainConstrainedPlacement_placementOfSubsets _ hS hC,
    by rw [placedSensors_placementOfSubsets_of_subset hS, hcS],
    by rw [placedChargers_placementOfSubsets_of_subset _ hC, hcC]⟩
  · refine Finset.disjoint_left.mpr fun i hiS hiC ↦ ?_
    have h11 := table5Witness_cross_sep hiC hiS
    rw [Combinatorics.Grid.intLInfDist_self] at h11; omega
  · rw [hcS, table5Layout_maxSensors]
  · rw [hcC, table5Layout_maxChargers]
  · intro i hi j hj hne
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hj
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (congr_arg (fun s : ℕ ↦ mkGridPoint (2 * (s : ℤ)) 11) h)
    rw [table5Layout_sensorExclRadius, intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero,
      mkGridPoint_one, mkGridPoint_one]; omega
  · intro i hi j hj hne; rw [table5Layout_chargerExclRadius]
    rcases Finset.mem_insert.mp hi with rfl | hi' <;> rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (hne rfl).elim
    · rw [Finset.mem_singleton.mp hj', intLInfDist_two_eq_max]; decide
    · rw [Finset.mem_singleton.mp hi', intLInfDist_two_eq_max]; decide
    · exact (hne ((Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm)).elim
  · intro c hc s hs; rw [table5Layout_crossExclRadius]
    exact Nat.lt_of_lt_of_le (by decide : 10 < 11) (table5Witness_cross_sep hc hs)

private lemma aggregatedChargerKernel_pos_of_mem {I Ic : Finset GridPoint} {H : ℕ} (hH : 1 ≤ H)
    {i₀ c₀ : GridPoint} (hi₀ : i₀ ∈ I) (hc₀ : c₀ ∈ Ic) {P : SensorChargerPlacement}
    (hc1 : P.charger c₀ = 1) {γc : GridPoint → GridPoint → ℝ} (hγc : 0 ≤ γc)
    (hpos : 0 < γc i₀ c₀) :
    0 < aggregatedChargerKernel γc Ic P.charger i₀ ∧
      0 < repairedGaussianCovObj I Ic H (fun _ _ ↦ 1) γc P := by
  have hsingle := Finset.single_le_sum (f := fun k ↦ γc i₀ k * (P.charger k : ℝ))
    (fun k _ ↦ mul_nonneg (hγc _ k) (Nat.cast_nonneg _)) hc₀
  rw [hc1, Nat.cast_one, mul_one] at hsingle
  have hK_pos : 0 < aggregatedChargerKernel γc Ic P.charger i₀ := by
    rw [aggregatedChargerKernel_def]; exact lt_min zero_lt_one (hpos.trans_le hsingle)
  have hnn : ∀ (t : ℕ) (i : GridPoint),
      0 ≤ (1 : ℝ) * min 1 (aggregatedChargerKernel γc Ic P.charger i + (P.sensor i : ℝ)) :=
    fun _ i ↦ mul_nonneg zero_le_one (le_min zero_le_one
      (add_nonneg (aggregatedChargerKernel_nonneg hγc _ _ i) (Nat.cast_nonneg _)))
  refine ⟨hK_pos, ?_⟩; rw [repairedGaussianCovObj_def]
  exact (lt_min zero_lt_one (add_pos_of_pos_of_nonneg hK_pos (Nat.cast_nonneg _))).trans_le
    ((by rw [one_mul] : min 1 _ ≤ (1 : ℝ) * min 1 _).trans
      ((Finset.single_le_sum (fun i _ ↦ hnn 1 i) hi₀).trans
        (Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ hnn t i)
          (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩))))

/-- Full-capacity witness on `WildfireDetection.table5Layout` ($H = 10$, $m = 1$, unit burn risk
$r_{it}^d = 1$) demonstrating the discrepancy between `WildfireDetection.literalSec51GaussianObj`
and `WildfireDetection.repairedGaussianCovObj` under both `WildfireDetection.uniformWalkKernel` $1$
and `WildfireDetection.appendixConvCoeff` $1$: at neighbor cell $(1, 0)$, $x_{(1,0)}^g = 0$ while
$K_{(1,0)}(\bm{x}^c) > 0$, so `literalSec51GaussianObj` vanishes whereas `repairedGaussianCovObj`
is strictly positive and equals the exact LP optimum. -/
theorem discrepancy2_table5_gaussianCov_counterexample :
    ∃ P : SensorChargerPlacement, IsRepairedSimplePlacement table5Layout P ∧
      IsDomainConstrainedPlacement table5Layout.rect.toFinset
        table5Layout.sensorCells table5Layout.chargerCells P ∧
      (placedSensors table5Layout.sensorCells P).card = 8 ∧
      (placedChargers table5Layout.chargerCells P).card = 2 ∧
      P.sensor (mkGridPoint 1 0) = 0 ∧
      0 < aggregatedChargerKernel (uniformWalkKernel 1)
        table5Layout.chargerCells P.charger (mkGridPoint 1 0) ∧
      0 < aggregatedChargerKernel (appendixConvCoeff 1)
        table5Layout.chargerCells P.charger (mkGridPoint 1 0) ∧
      literalSec51GaussianObj table5Layout.rect.toFinset table5Layout.chargerCells
        table5Layout.horizon (fun _ _ ↦ 1) (uniformWalkKernel 1) P <
          repairedGaussianCovObj table5Layout.rect.toFinset table5Layout.chargerCells
            table5Layout.horizon (fun _ _ ↦ 1) (uniformWalkKernel 1) P ∧
      literalSec51GaussianObj table5Layout.rect.toFinset table5Layout.chargerCells
        table5Layout.horizon (fun _ _ ↦ 1) (appendixConvCoeff 1) P <
          repairedGaussianCovObj table5Layout.rect.toFinset table5Layout.chargerCells
            table5Layout.horizon (fun _ _ ↦ 1) (appendixConvCoeff 1) P ∧
      repairedGaussianCovObj table5Layout.rect.toFinset table5Layout.chargerCells
        table5Layout.horizon (fun _ _ ↦ 1) (uniformWalkKernel 1) P =
          ∑ i ∈ table5Layout.sensorCells ∪ table5Layout.chargerCells,
            (∑ _t ∈ Finset.Icc 1 table5Layout.horizon, (1 : ℝ)) *
              cappedPartialCoverage immediateSensorKernel (uniformWalkKernel 1)
                table5Layout.sensorCells table5Layout.chargerCells 0 1 P i := by
  obtain ⟨hrep, hdom, hcS, hcC⟩ := isRepairedSimplePlacement_table5Witness
  have h10_notS : mkGridPoint 1 0 ∉ table5WitnessSensors := fun hmem ↦ by
    obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hmem; have h1 := (mkGridPoint_inj.mp heq).2; omega
  have hball00 : mkGridPoint 0 0 ∈ Combinatorics.Grid.intLInfBall (mkGridPoint 1 0) 1 := by
    rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_comm,
      intLInfDist_origin_one_zero]
  have h10_I : mkGridPoint 1 0 ∈ table5Layout.rect.toFinset := by
    rw [table5Layout_rect]; exact mkGridPoint_mem_table5GridRect (by omega)
  have h00_Ic : mkGridPoint 0 0 ∈ table5Layout.chargerCells := by
    rw [table5Layout_chargerCells]; exact mkGridPoint_mem_table5GridRect (by omega)
  have hc00 : (placementOfSubsets table5WitnessSensors table5WitnessChargers).charger
      (mkGridPoint 0 0) = 1 := by simp [table5WitnessChargers]
  have hH : 1 ≤ table5Layout.horizon := by rw [table5Layout_horizon]; decide
  obtain ⟨hKu_pos, hRepU_pos⟩ := aggregatedChargerKernel_pos_of_mem hH h10_I h00_Ic hc00
    (uniformWalkKernel_nonneg 1) (uniformWalkKernel_pos_of_mem_ball le_rfl hball00)
  obtain ⟨hKa_pos, hRepA_pos⟩ := aggregatedChargerKernel_pos_of_mem hH h10_I h00_Ic hc00
    (appendixConvCoeff_nonneg 1) (appendixConvCoeff_pos_of_mem_ball le_rfl hball00)
  have hm_le : 1 ≤ table5Layout.crossExclRadius := by rw [table5Layout_crossExclRadius]; decide
  have hLitU_zero := literalSec51GaussianObj_eq_zero_of_le_crossExclRadius hm_le
    table5Layout.horizon (fun _ _ ↦ 1) (uniformWalkKernel_nonneg 1)
    (fun _ _ hk ↦ uniformWalkKernel_eq_zero_of_notMem_ball hk) hrep hdom
  have hLitA_zero := literalSec51GaussianObj_eq_zero_of_le_crossExclRadius hm_le
    table5Layout.horizon (fun _ _ ↦ 1) (appendixConvCoeff_nonneg 1)
    (fun _ _ hk ↦ appendixConvCoeff_eq_zero_of_notMem_ball hk) hrep hdom
  exact ⟨placementOfSubsets table5WitnessSensors table5WitnessChargers, hrep, hdom, hcS, hcC,
    by simp [h10_notS], hKu_pos, hKa_pos, hLitU_zero.symm ▸ hRepU_pos,
    hLitA_zero.symm ▸ hRepA_pos,
    repairedGaussianCovObj_eq_lp_sum_of_layout table5Layout_sensorCells
      table5Layout_chargerCells _⟩

end PartialCoverageLPAndGaussianModel

section UniformRandomBaseline

/-- Expected Gaussian-coverage objective
$\frac{1}{|\mathcal{S}|} \sum_{P \in \mathcal{S}} \mathrm{repairedGaussianCovObj}(P)$ of a
placement drawn uniformly at random from a finite family $\mathcal{S}$ ($0$ on $\emptyset$). -/
noncomputable def uniformRandomGaussianCovAvg (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ)
    (𝒮 : Finset SensorChargerPlacement) : ℝ :=
  (1 / (𝒮.card : ℝ)) * ∑ P ∈ 𝒮, repairedGaussianCovObj I Ic H rd γc P

lemma uniformRandomGaussianCovAvg_def (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ)
    (𝒮 : Finset SensorChargerPlacement) :
    uniformRandomGaussianCovAvg I Ic H rd γc 𝒮 =
      (1 / (𝒮.card : ℝ)) * ∑ P ∈ 𝒮, repairedGaussianCovObj I Ic H rd γc P := rfl

@[simp, grind =] lemma uniformRandomGaussianCovAvg_empty (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) :
    uniformRandomGaussianCovAvg I Ic H rd γc ∅ = 0 := by simp [uniformRandomGaussianCovAvg_def]

@[simp, grind =] lemma uniformRandomGaussianCovAvg_singleton (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement) :
    uniformRandomGaussianCovAvg I Ic H rd γc {P} = repairedGaussianCovObj I Ic H rd γc P := by
  simp [uniformRandomGaussianCovAvg_def]

/-- Over any nonempty finite candidate family $\mathcal{S}$, the maximum of
`WildfireDetection.repairedGaussianCovObj` dominates
`WildfireDetection.uniformRandomGaussianCovAvg`. -/
theorem uniformRandomGaussianCovAvg_le_sup' (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ)
    {𝒮 : Finset SensorChargerPlacement} (h𝒮 : 𝒮.Nonempty) :
    uniformRandomGaussianCovAvg I Ic H rd γc 𝒮 ≤
      𝒮.sup' h𝒮 (repairedGaussianCovObj I Ic H rd γc) := by
  have hcard_pos : (0 : ℝ) < (𝒮.card : ℝ) := Nat.cast_pos.mpr h𝒮.card_pos
  rw [uniformRandomGaussianCovAvg_def, one_div_mul_eq_div, div_le_iff₀ hcard_pos, mul_comm]
  exact (Finset.sum_le_sum fun P hP ↦
    Finset.le_sup' (repairedGaussianCovObj I Ic H rd γc) hP).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Every nonempty finite placement family $\mathcal{S}$ contains an optimal placement maximizing
`WildfireDetection.repairedGaussianCovObj` and dominating
`WildfireDetection.uniformRandomGaussianCovAvg`. -/
theorem exists_mem_repairedGaussianCovObj_ge_uniformRandomAvg (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ)
    {𝒮 : Finset SensorChargerPlacement} (h𝒮 : 𝒮.Nonempty) :
    ∃ P_opt ∈ 𝒮,
      (∀ P ∈ 𝒮, repairedGaussianCovObj I Ic H rd γc P ≤
        repairedGaussianCovObj I Ic H rd γc P_opt) ∧
      uniformRandomGaussianCovAvg I Ic H rd γc 𝒮 ≤
        repairedGaussianCovObj I Ic H rd γc P_opt := by
  obtain ⟨P_opt, hP_opt, heq⟩ :=
    Finset.exists_mem_eq_sup' h𝒮 (repairedGaussianCovObj I Ic H rd γc)
  exact ⟨P_opt, hP_opt,
    fun P hP ↦ heq ▸ Finset.le_sup' (repairedGaussianCovObj I Ic H rd γc) hP,
    heq ▸ uniformRandomGaussianCovAvg_le_sup' I Ic H rd γc h𝒮⟩

/-- Exact characterization of strict dominance over the uniform-random placement baseline: the
maximum of `WildfireDetection.repairedGaussianCovObj` over a nonempty finite family $\mathcal{S}$
strictly exceeds `WildfireDetection.uniformRandomGaussianCovAvg` if and only if
`WildfireDetection.repairedGaussianCovObj` is nonconstant on $\mathcal{S}$. -/
theorem uniformRandomGaussianCovAvg_lt_sup'_iff (I Ic : Finset GridPoint) (H : ℕ)
    (rd : GridPoint → ℕ → ℝ) (γc : GridPoint → GridPoint → ℝ)
    {𝒮 : Finset SensorChargerPlacement} (h𝒮 : 𝒮.Nonempty) :
    uniformRandomGaussianCovAvg I Ic H rd γc 𝒮 <
        𝒮.sup' h𝒮 (repairedGaussianCovObj I Ic H rd γc) ↔
      ∃ P₁ ∈ 𝒮, ∃ P₂ ∈ 𝒮,
        repairedGaussianCovObj I Ic H rd γc P₁ ≠ repairedGaussianCovObj I Ic H rd γc P₂ := by
  let f := repairedGaussianCovObj I Ic H rd γc
  have hcard_pos : (0 : ℝ) < (𝒮.card : ℝ) := Nat.cast_pos.mpr h𝒮.card_pos
  constructor
  · intro hlt; by_contra! hconst
    have ⟨P₀, hP₀⟩ := h𝒮
    have hsup : 𝒮.sup' h𝒮 f = f P₀ :=
      le_antisymm (Finset.sup'_le h𝒮 f fun P hP ↦ (hconst P hP P₀ hP₀).le) (Finset.le_sup' f hP₀)
    have havg : uniformRandomGaussianCovAvg I Ic H rd γc 𝒮 = f P₀ := by
      rw [uniformRandomGaussianCovAvg_def,
        Finset.sum_congr rfl (fun P hP ↦ hconst P hP P₀ hP₀), Finset.sum_const, nsmul_eq_mul,
        one_div_mul_eq_div, mul_div_cancel_left₀ _ hcard_pos.ne']
    rw [hsup, havg] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨P₁, hP₁, P₂, hP₂, hne⟩
    have hex_lt : ∃ P ∈ 𝒮, f P < 𝒮.sup' h𝒮 f := by
      by_cases h1 : f P₁ = 𝒮.sup' h𝒮 f
      · exact ⟨P₂, hP₂, lt_of_le_of_ne (Finset.le_sup' f hP₂) fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨P₁, hP₁, lt_of_le_of_ne (Finset.le_sup' f hP₁) h1⟩
    rw [uniformRandomGaussianCovAvg_def, one_div_mul_eq_div, div_lt_iff₀ hcard_pos, mul_comm]
    exact (Finset.sum_lt_sum (fun P hP ↦ Finset.le_sup' f hP) hex_lt).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Finite family of all $\binom{|\mathcal{I}_g|}{n_g} \binom{|\mathcal{I}_c|}{n_c}$ placements
selecting $n_g$ ground-sensor sites from $\mathcal{I}_g$ and $n_c$ charging-station sites from
$\mathcal{I}_c$. -/
def fixedCountPlacements (Ig Ic : Finset GridPoint) (ng nc : ℕ) : Finset SensorChargerPlacement :=
  (Ig.powersetCard ng ×ˢ Ic.powersetCard nc).map
    ⟨fun sc ↦ placementOfSubsets sc.1 sc.2, placementOfSubsets_injective⟩

lemma fixedCountPlacements_def (Ig Ic : Finset GridPoint) (ng nc : ℕ) :
    fixedCountPlacements Ig Ic ng nc = (Ig.powersetCard ng ×ˢ Ic.powersetCard nc).map
      ⟨fun sc ↦ placementOfSubsets sc.1 sc.2, placementOfSubsets_injective⟩ := rfl

lemma fixedCountPlacements_nonempty {Ig Ic : Finset GridPoint} {ng nc : ℕ}
    (hng : ng ≤ Ig.card) (hnc : nc ≤ Ic.card) :
    (fixedCountPlacements Ig Ic ng nc).Nonempty := by
  rw [fixedCountPlacements_def, Finset.map_nonempty]
  exact (Finset.powersetCard_nonempty.mpr hng).product (Finset.powersetCard_nonempty.mpr hnc)

lemma card_fixedCountPlacements (Ig Ic : Finset GridPoint) (ng nc : ℕ) :
    (fixedCountPlacements Ig Ic ng nc).card = Ig.card.choose ng * Ic.card.choose nc := by
  rw [fixedCountPlacements_def, Finset.card_map, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard]

/-- Localized dynamic wildfire risk map assigning unit burn risk $1$ at $(0, 0)$ and $0$
elsewhere. -/
def localizedRiskOrigin (i : GridPoint) (_t : ℕ) : ℝ := if i = mkGridPoint 0 0 then 1 else 0

lemma localizedRiskOrigin_def (i : GridPoint) (t : ℕ) :
    localizedRiskOrigin i t = if i = mkGridPoint 0 0 then 1 else 0 := rfl

@[simp, grind =] lemma localizedRiskOrigin_origin (t : ℕ) :
    localizedRiskOrigin (mkGridPoint 0 0) t = 1 := by simp [localizedRiskOrigin_def]

lemma localizedRiskOrigin_of_ne {i : GridPoint} (hne : i ≠ mkGridPoint 0 0) (t : ℕ) :
    localizedRiskOrigin i t = 0 := by simp [localizedRiskOrigin_def, hne]

private lemma gaussianCov_strictly_beats_uniformRandom_on_fixedCount
    {I Ig Ic : Finset GridPoint} {ng nc H : ℕ} (hH : 1 ≤ H) (h00 : mkGridPoint 0 0 ∈ I)
    (S_hit S_miss C_far : Finset GridPoint) (hShit : S_hit ⊆ Ig) (hcShit : S_hit.card = ng)
    (h00_in : mkGridPoint 0 0 ∈ S_hit) (hSmiss : S_miss ⊆ Ig) (hcSmiss : S_miss.card = ng)
    (h00_not : mkGridPoint 0 0 ∉ S_miss) (hCfar : C_far ⊆ Ic) (hcCfar : C_far.card = nc)
    (hfar_ball : ∀ c ∈ C_far, c ∉ Combinatorics.Grid.intLInfBall (mkGridPoint 0 0) 1) :
    let 𝒮 := fixedCountPlacements Ig Ic ng nc
    ∃ h𝒮 : 𝒮.Nonempty,
      uniformRandomGaussianCovAvg I Ic H localizedRiskOrigin (uniformWalkKernel 1) 𝒮 <
        𝒮.sup' h𝒮 (repairedGaussianCovObj I Ic H localizedRiskOrigin (uniformWalkKernel 1)) ∧
      uniformRandomGaussianCovAvg I Ic H localizedRiskOrigin (appendixConvCoeff 1) 𝒮 <
        𝒮.sup' h𝒮 (repairedGaussianCovObj I Ic H localizedRiskOrigin (appendixConvCoeff 1)) := by
  have hPhit : placementOfSubsets S_hit C_far ∈ fixedCountPlacements Ig Ic ng nc :=
    Finset.mem_map.mpr ⟨(S_hit, C_far), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hShit, hcShit⟩, Finset.mem_powersetCard.mpr ⟨hCfar, hcCfar⟩⟩,
      rfl⟩
  have hPmiss : placementOfSubsets S_miss C_far ∈ fixedCountPlacements Ig Ic ng nc :=
    Finset.mem_map.mpr ⟨(S_miss, C_far), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hSmiss, hcSmiss⟩, Finset.mem_powersetCard.mpr ⟨hCfar, hcCfar⟩⟩,
      rfl⟩
  have h𝒮 : (fixedCountPlacements Ig Ic ng nc).Nonempty := ⟨_, hPhit⟩
  have heval : ∀ (γc : GridPoint → GridPoint → ℝ) (P : SensorChargerPlacement),
      repairedGaussianCovObj I Ic H localizedRiskOrigin γc P = ((Finset.Icc 1 H).card : ℝ) *
        min 1 (aggregatedChargerKernel γc Ic P.charger (mkGridPoint 0 0) +
          (P.sensor (mkGridPoint 0 0) : ℝ)) := fun γc P ↦ by
    rw [repairedGaussianCovObj_def]
    have hstep : ∀ t : ℕ, (∑ i ∈ I, localizedRiskOrigin i t *
        min 1 (aggregatedChargerKernel γc Ic P.charger i + (P.sensor i : ℝ))) =
        min 1 (aggregatedChargerKernel γc Ic P.charger (mkGridPoint 0 0) +
          (P.sensor (mkGridPoint 0 0) : ℝ)) := fun t ↦ by
      rw [Finset.sum_eq_single (mkGridPoint 0 0)]
      · rw [localizedRiskOrigin_origin, one_mul]
      · intro i _ hne; rw [localizedRiskOrigin_of_ne hne, zero_mul]
      · exact fun hnot ↦ False.elim (hnot h00)
    simp_rw [hstep, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < ((Finset.Icc 1 H).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr hH).card_pos
  have hsep : ∀ γc : GridPoint → GridPoint → ℝ, 0 ≤ γc →
      (∀ k ∉ Combinatorics.Grid.intLInfBall (mkGridPoint 0 0) 1, γc (mkGridPoint 0 0) k = 0) →
      repairedGaussianCovObj I Ic H localizedRiskOrigin γc (placementOfSubsets S_hit C_far) ≠
        repairedGaussianCovObj I Ic H localizedRiskOrigin γc (placementOfSubsets S_miss C_far) := by
    intro γc hγc hvan; rw [heval, heval]
    have hK_nn := aggregatedChargerKernel_nonneg hγc Ic
      (placementOfSubsets S_hit C_far).charger (mkGridPoint 0 0)
    have hK0 : aggregatedChargerKernel γc Ic
        (placementOfSubsets S_miss C_far).charger (mkGridPoint 0 0) = 0 := by
      rw [aggregatedChargerKernel_def, Finset.sum_eq_zero, min_eq_right zero_le_one]
      intro k _; by_cases hk : k ∈ C_far <;> [rw [hvan k (hfar_ball k hk), zero_mul]; simp [hk]]
    have hhit1 : (placementOfSubsets S_hit C_far).sensor (mkGridPoint 0 0) = 1 := by simp [h00_in]
    have hmiss0 : (placementOfSubsets S_miss C_far).sensor (mkGridPoint 0 0) = 0 := by
      simp [h00_not]
    have hmin1 : min 1 (aggregatedChargerKernel γc Ic
        (placementOfSubsets S_hit C_far).charger (mkGridPoint 0 0) + 1) = 1 :=
      min_eq_left (by linarith)
    rw [hhit1, hmiss0, Nat.cast_one, Nat.cast_zero, add_zero, hK0, hmin1,
      min_eq_right zero_le_one, mul_one, mul_zero]; exact hcard_pos.ne'
  exact ⟨h𝒮,
    (uniformRandomGaussianCovAvg_lt_sup'_iff I Ic H localizedRiskOrigin _ h𝒮).mpr ⟨_, hPhit, _,
      hPmiss, hsep (uniformWalkKernel 1) (uniformWalkKernel_nonneg 1)
        fun _ ↦ uniformWalkKernel_eq_zero_of_notMem_ball⟩,
    (uniformRandomGaussianCovAvg_lt_sup'_iff I Ic H localizedRiskOrigin _ h𝒮).mpr ⟨_, hPhit, _,
      hPmiss, hsep (appendixConvCoeff 1) (appendixConvCoeff_nonneg 1)
        fun _ ↦ appendixConvCoeff_eq_zero_of_notMem_ball⟩⟩

/-- Concrete strict-dominance witness on `WildfireDetection.table5Layout` under localized risk
`WildfireDetection.localizedRiskOrigin`: over `fixedCountPlacements`, optimal Gaussian-weighted
max-coverage strictly beats the uniform-random placement average for both
`WildfireDetection.uniformWalkKernel` $1$ and `WildfireDetection.appendixConvCoeff` $1$. -/
theorem table5_gaussianCov_strictly_beats_uniformRandom :
    let 𝒮 := fixedCountPlacements table5Layout.sensorCells table5Layout.chargerCells
      table5Layout.maxSensors table5Layout.maxChargers
    ∃ h𝒮 : 𝒮.Nonempty,
      uniformRandomGaussianCovAvg table5Layout.rect.toFinset table5Layout.chargerCells
        table5Layout.horizon localizedRiskOrigin (uniformWalkKernel 1) 𝒮 <
        𝒮.sup' h𝒮 (repairedGaussianCovObj table5Layout.rect.toFinset table5Layout.chargerCells
          table5Layout.horizon localizedRiskOrigin (uniformWalkKernel 1)) ∧
      uniformRandomGaussianCovAvg table5Layout.rect.toFinset table5Layout.chargerCells
        table5Layout.horizon localizedRiskOrigin (appendixConvCoeff 1) 𝒮 <
        𝒮.sup' h𝒮 (repairedGaussianCovObj table5Layout.rect.toFinset table5Layout.chargerCells
          table5Layout.horizon localizedRiskOrigin (appendixConvCoeff 1)) := by
  have hrow : ∀ y : ℤ, 0 ≤ y ∧ y ≤ 29 →
      ((Finset.range 8).image fun s : ℕ ↦ mkGridPoint (s : ℤ) y) ⊆ table5Layout.sensorCells ∧
        ((Finset.range 8).image fun s : ℕ ↦ mkGridPoint (s : ℤ) y).card =
          table5Layout.maxSensors := fun y hy ↦ ⟨fun i hi ↦ by
      rw [table5Layout_sensorCells]; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_range] at hs; exact mkGridPoint_mem_table5GridRect (by omega), by
      have hinj : Function.Injective (fun s : ℕ ↦ mkGridPoint (s : ℤ) y) := fun s₁ s₂ h ↦ by
        have h0 := (mkGridPoint_inj.mp h).1; omega
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range, table5Layout_maxSensors]⟩
  exact gaussianCov_strictly_beats_uniformRandom_on_fixedCount
    (by rw [table5Layout_horizon]; decide)
    (by rw [table5Layout_rect]; exact mkGridPoint_mem_table5GridRect (by omega))
    ((Finset.range 8).image fun s : ℕ ↦ mkGridPoint (s : ℤ) 0)
    ((Finset.range 8).image fun s : ℕ ↦ mkGridPoint (s : ℤ) 11) {mkGridPoint 0 29, mkGridPoint 1 29}
    (hrow 0 (by omega)).1 (hrow 0 (by omega)).2 (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
    (hrow 11 (by omega)).1 (hrow 11 (by omega)).2 (fun hm ↦ by
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm; have h1 := (mkGridPoint_inj.mp h).2; omega)
    (fun i hi ↦ by
      rw [table5Layout_chargerCells]; rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact mkGridPoint_mem_table5GridRect (by omega)
      · rw [Finset.mem_singleton.mp hi']; exact mkGridPoint_mem_table5GridRect (by omega))
    (by rw [Finset.card_pair (by simp), table5Layout_maxChargers]) fun c hc ↦ by
      rw [Combinatorics.Grid.mem_intLInfBall]; rcases Finset.mem_insert.mp hc with rfl | hc' <;>
        [skip; rw [Finset.mem_singleton.mp hc']] <;> (rw [intLInfDist_two_eq_max]; simp)

end UniformRandomBaseline

end Papers.arxiv_2609_11829
