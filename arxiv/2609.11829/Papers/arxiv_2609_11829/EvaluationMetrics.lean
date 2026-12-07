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

public import Papers.arxiv_2609_11829.Decomposition
public import Papers.arxiv_2609_11829.GridEnvironment

/-!
# Standardized Wildfire Detection Evaluation Metrics and Benchmark Leaderboards

This module formalizes the eight standardized evaluation metrics for proactive wildfire detection
and the empirical benchmark leaderboards and secondary performance tables of `arXiv:2609.11829v3`:
Mean Detection Time (`Papers.arxiv_2609_11829.meanDetectionTime`, MDT) and unconditional delay
(`Papers.arxiv_2609_11829.unconditionalMeanDelay`), Scenario Burn Fraction and Mean Fire Size at
Detection (`Papers.arxiv_2609_11829.scenarioBurnFraction`,
`Papers.arxiv_2609_11829.meanFireSizeAtDetection`, MSD), Fire Detection Rate
(`Papers.arxiv_2609_11829.fireDetectionRate`, FDR), Device Detection Share
(`Papers.arxiv_2609_11829.DeviceKind`, `Papers.arxiv_2609_11829.deviceDetectionShare`, DS-$D$), Mean
Map Explored (`Papers.arxiv_2609_11829.isCellExplored`,
`Papers.arxiv_2609_11829.meanMapExplored`, MCE), Mean Drone Distance
(`Papers.arxiv_2609_11829.meanDroneDistance`, MDist), Mean Distance to Nearest Charging Station
(`Papers.arxiv_2609_11829.meanDistToNearestCharger`, DCSD), and Mean Drone Routing Execution Time
(`Papers.arxiv_2609_11829.meanRoutingExecTime`, RTE), together with dataset summary constants and
exact rational transcriptions of the static BP leaderboard
(`Papers.arxiv_2609_11829.bpLeaderboard`), dynamic ground-truth leaderboard
(`Papers.arxiv_2609_11829.groundTruthLeaderboard`), and secondary metrics tables
(`Papers.arxiv_2609_11829.secondaryMetricsBM`, `Papers.arxiv_2609_11829.secondaryMetricsBP`).

## Main declarations

- **Outcomes and monitoring bridge**: `Papers.arxiv_2609_11829.ScenarioOutcome`,
  `Papers.arxiv_2609_11829.evalScenarioOutcome`,
  `Papers.arxiv_2609_11829.evalScenarioOutcome_tDet_le_iff`,
  `Papers.arxiv_2609_11829.evalScenarioOutcome_has_detecting_device`.
- **Evaluation metrics and structural theorems**: `Papers.arxiv_2609_11829.detectedOutcomes`,
  `Papers.arxiv_2609_11829.meanDetectionTime`, `Papers.arxiv_2609_11829.unconditionalMeanDelay`,
  `Papers.arxiv_2609_11829.meanDetectionTime_eq_unconditionalMeanDelay`,
  `Papers.arxiv_2609_11829.scenarioBurnFraction`,
  `Papers.arxiv_2609_11829.meanFireSizeAtDetection`,
  `Papers.arxiv_2609_11829.scenarioBurnFraction_mono_time`,
  `Papers.arxiv_2609_11829.meanFireSizeAtDetection_le_of_faster_detection`,
  `Papers.arxiv_2609_11829.fireDetectionRate`,
  `Papers.arxiv_2609_11829.fireDetectionRate_eq_100_iff`,
  `Papers.arxiv_2609_11829.fireDetectionRate_eq_zero_iff`, `Papers.arxiv_2609_11829.DeviceKind`,
  `Papers.arxiv_2609_11829.detectedByDevice`, `Papers.arxiv_2609_11829.deviceDetectionShare`,
  `Papers.arxiv_2609_11829.one_le_sum_deviceDetectionShare`,
  `Papers.arxiv_2609_11829.deviceDetectionShare_partition_of_unity`,
  `Papers.arxiv_2609_11829.isCellExplored`, `Papers.arxiv_2609_11829.meanMapExplored`,
  `Papers.arxiv_2609_11829.meanMapExplored_mono`,
  `Papers.arxiv_2609_11829.static_infra_le_meanMapExplored`,
  `Papers.arxiv_2609_11829.meanDroneDistance`, `Papers.arxiv_2609_11829.meanDroneDistance_lInf_le`,
  `Papers.arxiv_2609_11829.meanDroneDistance_euclDistZ2_le`,
  `Papers.arxiv_2609_11829.meanDistToNearestCharger`,
  `Papers.arxiv_2609_11829.meanDistToNearestCharger_le_of_comm_range`,
  `Papers.arxiv_2609_11829.meanRoutingExecTime`,
  `Papers.arxiv_2609_11829.meanRoutingExecTime_lt_of_forall_lt`.
- **Dataset constants, leaderboards, and empirical theorems**:
  `Papers.arxiv_2609_11829.totalBenchmarkLayouts`,
  `Papers.arxiv_2609_11829.totalBenchmarkScenarios`,
  `Papers.arxiv_2609_11829.historicalMatchesCount`, `Papers.arxiv_2609_11829.evalSubsetLayouts`,
  `Papers.arxiv_2609_11829.evalSubsetScenarios`, `Papers.arxiv_2609_11829.SensorBaseline`,
  `Papers.arxiv_2609_11829.DroneBaseline`, `Papers.arxiv_2609_11829.FireCategory`,
  `Papers.arxiv_2609_11829.LeaderboardCell`, `Papers.arxiv_2609_11829.bpLeaderboard`,
  `Papers.arxiv_2609_11829.groundTruthLeaderboard`, `Papers.arxiv_2609_11829.SecondaryMetricsRow`,
  `Papers.arxiv_2609_11829.secondaryMetricsBM`, `Papers.arxiv_2609_11829.secondaryMetricsBP`,
  `Papers.arxiv_2609_11829.bp_uniCov_highest_overall_and_perfect_fast`,
  `Papers.arxiv_2609_11829.groundTruth_maxCov_faster_overall_and_fastBig`,
  `Papers.arxiv_2609_11829.gaussianCov_improves_overall_detection_rate`,
  `Papers.arxiv_2609_11829.gaussianCov_reduces_fire_size`,
  `Papers.arxiv_2609_11829.drone_detection_dominates_and_realtime_budget`,
  `Papers.arxiv_2609_11829.brownian_worst_overall_baseline`.

## Source correspondence

- `neurips_2026.tex` (`arXiv:2609.11829v3`):
  - Preamble (`\layoutsNo`, `\scenariosNo`, `\historicalNo`), `\label{subsec:benchmarkdatasets}`,
    `\label{sec:experiments}`: `Papers.arxiv_2609_11829.totalBenchmarkLayouts`,
    `Papers.arxiv_2609_11829.totalBenchmarkScenarios`,
    `Papers.arxiv_2609_11829.historicalMatchesCount`, `Papers.arxiv_2609_11829.evalSubsetLayouts`,
    `Papers.arxiv_2609_11829.evalSubsetScenarios`.
  - `\label{subsec:evaluationmetrics}`, `\label{appendix:sets}` (`\label{tab:overview}`), and
    `\label{appendix:evaluation metrics}` (`\label{tab:evaluation metrics}`):
    `Papers.arxiv_2609_11829.ScenarioOutcome`, `Papers.arxiv_2609_11829.detectedOutcomes`,
    `Papers.arxiv_2609_11829.meanDetectionTime`, `Papers.arxiv_2609_11829.unconditionalMeanDelay`,
    `Papers.arxiv_2609_11829.scenarioBurnFraction`,
    `Papers.arxiv_2609_11829.meanFireSizeAtDetection`,
    `Papers.arxiv_2609_11829.fireDetectionRate`, `Papers.arxiv_2609_11829.DeviceKind`,
    `Papers.arxiv_2609_11829.deviceDetectionShare`, `Papers.arxiv_2609_11829.isCellExplored`,
    `Papers.arxiv_2609_11829.meanMapExplored`, `Papers.arxiv_2609_11829.meanDroneDistance`,
    `Papers.arxiv_2609_11829.meanDistToNearestCharger`,
    `Papers.arxiv_2609_11829.meanRoutingExecTime`.
  - `\label{sec:results}`: `Papers.arxiv_2609_11829.bp_uniCov_highest_overall_and_perfect_fast`,
    `Papers.arxiv_2609_11829.groundTruth_maxCov_faster_overall_and_fastBig`,
    `Papers.arxiv_2609_11829.gaussianCov_improves_overall_detection_rate`,
    `Papers.arxiv_2609_11829.gaussianCov_reduces_fire_size`,
    `Papers.arxiv_2609_11829.drone_detection_dominates_and_realtime_budget`,
    `Papers.arxiv_2609_11829.brownian_worst_overall_baseline`.
- `leaderboardBP.tex` (`\label{tab:bp_results}`):
  `Papers.arxiv_2609_11829.bpLeaderboard`.
- `leaderboardBM.tex` (`\label{tab:ground_truth}`):
  `Papers.arxiv_2609_11829.groundTruthLeaderboard`.
- `additional_metric_bm.tex`
  (`\label{appendix:evaluation metrics results}`, `\label{additional_metrics_bm}`,
  `\label{additional_metrics_bp}`): `Papers.arxiv_2609_11829.SecondaryMetricsRow`,
  `Papers.arxiv_2609_11829.secondaryMetricsBM`, `Papers.arxiv_2609_11829.secondaryMetricsBP`.

## Formalization notes

Two minor notation discrepancies in `arXiv:2609.11829v3` (`\label{subsec:evaluationmetrics}` and
`\label{tab:evaluation metrics}`) are handled explicitly:

1. **Conditional vs. unconditional denominator in Mean Detection Time**:
   `\label{subsec:evaluationmetrics}` writes $\frac{1}{|\mathcal{W}|} \sum (t_d - t_0)$
   (`Papers.arxiv_2609_11829.unconditionalMeanDelay`), whereas `\label{tab:evaluation metrics}`
   averages over detected scenarios $t_{\mathrm{det}}^w \le T$
   (`Papers.arxiv_2609_11829.meanDetectionTime`); both agree whenever every $w \in \mathcal{W}$
   satisfies $t_{\mathrm{det}}^w \le T$
   (`Papers.arxiv_2609_11829.meanDetectionTime_eq_unconditionalMeanDelay`).
2. **Subscript notation in Mean Fire Size at Detection**: `\label{tab:evaluation metrics}` writes
   $\frac{1}{|\mathcal{I}|} \sum_{i \in \mathcal{I}} f_{it}^w$ with $t = t_{\mathrm{exe}}^w$
   (execution runtime in `\label{tab:overview}`) for fire size at detection $t_{\mathrm{det}}^w$.
   We formalize single-scenario burn fraction at step $t$
   (`Papers.arxiv_2609_11829.scenarioBurnFraction`) and average
   `scenarioBurnFraction I w.scenario w.tDet` over `detectedOutcomes W T` in
   `Papers.arxiv_2609_11829.meanFireSizeAtDetection`.
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

section PrivateHelpers

private lemma guarded_filter_ratio_mem_Icc {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    0 ≤ (if s.card = 0 then (0 : ℝ) else ((s.filter p).card : ℝ) / (s.card : ℝ)) ∧
      (if s.card = 0 then (0 : ℝ) else ((s.filter p).card : ℝ) / (s.card : ℝ)) ≤ 1 := by
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    exact_mod_cast Finset.card_filter_le s p

private lemma guarded_filter_ratio_mono {α : Type*} (s : Finset α) (p₁ p₂ : α → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (himp : ∀ x ∈ s, p₁ x → p₂ x) :
    (if s.card = 0 then (0 : ℝ) else ((s.filter p₁).card : ℝ) / (s.card : ℝ)) ≤
      (if s.card = 0 then (0 : ℝ) else ((s.filter p₂).card : ℝ) / (s.card : ℝ)) := by
  split_ifs with h0
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, himp x hx.1 hx.2⟩

private lemma guarded_avg_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ (if s.card = 0 then (0 : ℝ) else (∑ x ∈ s, f x) / (s.card : ℝ)) := by
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

private lemma guarded_avg_le {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ x ∈ s, f x ≤ B) :
    (if s.card = 0 then (0 : ℝ) else (∑ x ∈ s, f x) / (s.card : ℝ)) ≤ B := by
  split_ifs with h0
  · exact hB0
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    calc
      ∑ x ∈ s, f x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum hf
      _ = B * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end PrivateHelpers

section ScenarioOutcomesAndMonitoringBridge

/-- Per-scenario evaluation outcome recording the underlying wildfire scenario $w$, its detection
step $t_{\mathrm{det}}^w$, the drone routing algorithm execution time $t_{\mathrm{exe}}^w$, and
Boolean device-attribution flags for ground sensors, charging stations, and drones. -/
@[ext]
structure ScenarioOutcome where
  /-- Underlying spatiotemporal wildfire scenario $w$. -/
  scenario : WildfireScenario
  /-- Discrete detection step $t_{\mathrm{det}}^w$ (exceeding $T$ when undetected within $T$). -/
  tDet : ℕ
  /-- Wall-clock execution time $t_{\mathrm{exe}}^w$ (in seconds) of the drone routing algorithm. -/
  tExe : ℝ
  /-- Boolean flag indicating detection by a deployed ground sensor. -/
  detectedBySensor : Bool
  /-- Boolean flag indicating detection by a deployed charging station. -/
  detectedByCharger : Bool
  /-- Boolean flag indicating detection by a deployed drone. -/
  detectedByDrone : Bool

/-- Evaluates a wildfire scenario $w$ on grid domain $I$ over horizon $\{1, \dots, T\}$ under
Boolean monitoring maps `monSensor`, `monCharger`, and `monDrone` and routing runtime `tExe`,
assigning `firstDetectionTime` when detected within $T$ and `T + 1` otherwise. -/
def evalScenarioOutcome (I : Finset GridPoint) (T : ℕ)
    (monSensor monCharger monDrone : GridPoint → ℕ → Bool) (tExe : ℝ)
    (w : WildfireScenario) : ScenarioOutcome :=
  let monAny : GridPoint → ℕ → Bool := fun i t ↦ monSensor i t || monCharger i t || monDrone i t
  if h : isDetectedWithinHorizon I monAny w T then
    let t₀ := firstDetectionTime I monAny w T h
    { scenario := w, tDet := t₀, tExe := tExe
      detectedBySensor := decide (isDetectedAtStep I monSensor w t₀)
      detectedByCharger := decide (isDetectedAtStep I monCharger w t₀)
      detectedByDrone := decide (isDetectedAtStep I monDrone w t₀) }
  else
    { scenario := w, tDet := T + 1, tExe := tExe
      detectedBySensor := false, detectedByCharger := false, detectedByDrone := false }

lemma evalScenarioOutcome_def (I : Finset GridPoint) (T : ℕ)
    (monSensor monCharger monDrone : GridPoint → ℕ → Bool) (tExe : ℝ) (w : WildfireScenario) :
    evalScenarioOutcome I T monSensor monCharger monDrone tExe w =
      let monAny : GridPoint → ℕ → Bool :=
        fun i t ↦ monSensor i t || monCharger i t || monDrone i t
      if h : isDetectedWithinHorizon I monAny w T then
        let t₀ := firstDetectionTime I monAny w T h
        { scenario := w, tDet := t₀, tExe := tExe
          detectedBySensor := decide (isDetectedAtStep I monSensor w t₀)
          detectedByCharger := decide (isDetectedAtStep I monCharger w t₀)
          detectedByDrone := decide (isDetectedAtStep I monDrone w t₀) }
      else
        { scenario := w, tDet := T + 1, tExe := tExe
          detectedBySensor := false, detectedByCharger := false, detectedByDrone := false } := rfl

@[simp, grind =] lemma evalScenarioOutcome_scenario (I : Finset GridPoint) (T : ℕ)
    (monSensor monCharger monDrone : GridPoint → ℕ → Bool) (tExe : ℝ) (w : WildfireScenario) :
    (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).scenario = w := by
  rw [evalScenarioOutcome_def]; dsimp only; split_ifs <;> rfl

@[simp, grind =] lemma evalScenarioOutcome_tExe (I : Finset GridPoint) (T : ℕ)
    (monSensor monCharger monDrone : GridPoint → ℕ → Bool) (tExe : ℝ) (w : WildfireScenario) :
    (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).tExe = tExe := by
  rw [evalScenarioOutcome_def]; dsimp only; split_ifs <;> rfl

/-- The detection time of `WildfireDetection.evalScenarioOutcome` is at most $T$ if and only if $w$
is detected within $\{1, \dots, T\}$ under the combined device monitoring map. -/
theorem evalScenarioOutcome_tDet_le_iff (I : Finset GridPoint) (T : ℕ)
    (monSensor monCharger monDrone : GridPoint → ℕ → Bool) (tExe : ℝ) (w : WildfireScenario) :
    (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).tDet ≤ T ↔
      isDetectedWithinHorizon I
        (fun i t ↦ monSensor i t || monCharger i t || monDrone i t) w T := by
  rw [evalScenarioOutcome_def]
  dsimp only
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (firstDetectionTime_spec I _ w T h).2.1⟩
  · change T + 1 ≤ T ↔ _
    exact ⟨fun hle ↦ absurd hle (by omega), fun h' ↦ absurd h' h⟩

/-- Whenever `WildfireDetection.evalScenarioOutcome` detects $w$ within horizon $T$, at least one
device-attribution flag (`detectedBySensor`, `detectedByCharger`, or `detectedByDrone`) is `true`
and consistent ignition metadata implies $t_{\mathrm{ign}}^w \le t_{\mathrm{det}}^w$. -/
theorem evalScenarioOutcome_has_detecting_device {I : Finset GridPoint} {T : ℕ}
    {monSensor monCharger monDrone : GridPoint → ℕ → Bool} {tExe : ℝ} {w : WildfireScenario}
    (hdet : (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).tDet ≤ T) :
    ((evalScenarioOutcome I T monSensor monCharger monDrone tExe w).detectedBySensor = true ∨
      (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).detectedByCharger = true ∨
      (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).detectedByDrone = true) ∧
      (HasConsistentIgnition w →
        w.ignitionTime ≤ (evalScenarioOutcome I T monSensor monCharger monDrone tExe w).tDet) := by
  have h := (evalScenarioOutcome_tDet_le_iff I T monSensor monCharger monDrone tExe w).mp hdet
  rw [evalScenarioOutcome_def]
  dsimp only
  split_ifs
  refine ⟨?_, fun hw ↦ ignitionTime_le_firstDetectionTime hw h⟩
  obtain ⟨_, _, hstep⟩ := firstDetectionTime_spec I
    (fun i t ↦ monSensor i t || monCharger i t || monDrone i t) w T h
  rw [isDetectedAtStep_iff] at hstep
  obtain ⟨i, hi, hburn, hmon⟩ := hstep
  simp only [Bool.or_eq_true] at hmon
  rcases hmon with (hs | hc) | hd
  · left; simp only [decide_eq_true_eq, isDetectedAtStep_iff]; exact ⟨i, hi, hburn, hs⟩
  · right; left; simp only [decide_eq_true_eq, isDetectedAtStep_iff]; exact ⟨i, hi, hburn, hc⟩
  · right; right; simp only [decide_eq_true_eq, isDetectedAtStep_iff]; exact ⟨i, hi, hburn, hd⟩

end ScenarioOutcomesAndMonitoringBridge

section MeanDetectionTime

/-- Subset of scenario outcomes in $W$ detected on or before the evaluation horizon $T$
($t_{\mathrm{det}}^w \le T$). -/
def detectedOutcomes (W : Finset ScenarioOutcome) (T : ℕ) : Finset ScenarioOutcome :=
  W.filter (fun w ↦ w.tDet ≤ T)
lemma detectedOutcomes_def (W : Finset ScenarioOutcome) (T : ℕ) :
    detectedOutcomes W T = W.filter (fun w ↦ w.tDet ≤ T) := rfl
@[simp, grind =] lemma mem_detectedOutcomes {W : Finset ScenarioOutcome} {T : ℕ}
    {w : ScenarioOutcome} :
    w ∈ detectedOutcomes W T ↔ w ∈ W ∧ w.tDet ≤ T := Finset.mem_filter
@[simp, grind =] lemma detectedOutcomes_empty (T : ℕ) : detectedOutcomes ∅ T = ∅ := rfl
lemma detectedOutcomes_subset (W : Finset ScenarioOutcome) (T : ℕ) :
    detectedOutcomes W T ⊆ W := Finset.filter_subset _ W
lemma card_detectedOutcomes_le (W : Finset ScenarioOutcome) (T : ℕ) :
    (detectedOutcomes W T).card ≤ W.card := Finset.card_filter_le W _
lemma detectedOutcomes_mono_horizon (W : Finset ScenarioOutcome) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    detectedOutcomes W T₁ ⊆ detectedOutcomes W T₂ := fun _ hw ↦ by
  rw [mem_detectedOutcomes] at hw ⊢; exact ⟨hw.1, hw.2.trans hT⟩
lemma detectedOutcomes_eq_self_iff {W : Finset ScenarioOutcome} {T : ℕ} :
    detectedOutcomes W T = W ↔ ∀ w ∈ W, w.tDet ≤ T := Finset.filter_eq_self

/-- Conditional Mean Detection Time ($\mathrm{MDT}$) over a finite ensemble $W$ at horizon $T$:
the average detection delay $t_{\mathrm{det}}^w - t_{\mathrm{ign}}^w$ over scenarios detected
within horizon $T$ (taking value $0$ when no scenario is detected within $T$). -/
noncomputable def meanDetectionTime (W : Finset ScenarioOutcome) (T : ℕ) : ℝ :=
  if (detectedOutcomes W T).card = 0 then 0
  else (∑ w ∈ detectedOutcomes W T, ((w.tDet : ℝ) - (w.scenario.ignitionTime : ℝ))) /
    ((detectedOutcomes W T).card : ℝ)
lemma meanDetectionTime_def (W : Finset ScenarioOutcome) (T : ℕ) :
    meanDetectionTime W T =
      if (detectedOutcomes W T).card = 0 then 0
      else (∑ w ∈ detectedOutcomes W T, ((w.tDet : ℝ) - (w.scenario.ignitionTime : ℝ))) /
        ((detectedOutcomes W T).card : ℝ) := rfl
@[simp, grind =] lemma meanDetectionTime_empty (T : ℕ) : meanDetectionTime ∅ T = 0 := by
  simp [meanDetectionTime_def]

lemma meanDetectionTime_of_nonempty {W : Finset ScenarioOutcome} {T : ℕ}
    (h : (detectedOutcomes W T).Nonempty) :
    meanDetectionTime W T =
      (∑ w ∈ detectedOutcomes W T, ((w.tDet : ℝ) - (w.scenario.ignitionTime : ℝ))) /
        ((detectedOutcomes W T).card : ℝ) := by
  rw [meanDetectionTime_def]; split_ifs with h0; · exact absurd h0 h.card_pos.ne'
  · rfl

/-- Nonnegativity of `WildfireDetection.meanDetectionTime` whenever no detected scenario is
recorded prior to its ignition time ($t_{\mathrm{ign}}^w \le t_{\mathrm{det}}^w$). -/
theorem meanDetectionTime_nonneg {W : Finset ScenarioOutcome} {T : ℕ}
    (hign : ∀ w ∈ detectedOutcomes W T, w.scenario.ignitionTime ≤ w.tDet) :
    0 ≤ meanDetectionTime W T := by
  rw [meanDetectionTime_def]
  exact guarded_avg_nonneg (detectedOutcomes W T) _ fun w hw ↦
    sub_nonneg.mpr (by exact_mod_cast hign w hw)

/-- Horizon upper bound $\mathrm{MDT}(W, T) \le T$ on `WildfireDetection.meanDetectionTime`. -/
theorem meanDetectionTime_le_horizon (W : Finset ScenarioOutcome) (T : ℕ) :
    meanDetectionTime W T ≤ (T : ℝ) := by
  rw [meanDetectionTime_def]
  refine guarded_avg_le (detectedOutcomes W T) _ (Nat.cast_nonneg T) fun w hw ↦ ?_
  have ht : (w.tDet : ℝ) ≤ (T : ℝ) := by exact_mod_cast (mem_detectedOutcomes.mp hw).2
  have h0 : (0 : ℝ) ≤ (w.scenario.ignitionTime : ℝ) := Nat.cast_nonneg _
  linarith

/-- Unconditional ensemble mean detection delay
$\frac{1}{|W|} \sum_{w \in W} (t_{\mathrm{det}}^w - t_{\mathrm{ign}}^w)$ (taking value $0$ when
$W = \emptyset$). -/
noncomputable def unconditionalMeanDelay (W : Finset ScenarioOutcome) : ℝ :=
  if W.card = 0 then 0
  else (∑ w ∈ W, ((w.tDet : ℝ) - (w.scenario.ignitionTime : ℝ))) / (W.card : ℝ)
lemma unconditionalMeanDelay_def (W : Finset ScenarioOutcome) :
    unconditionalMeanDelay W =
      if W.card = 0 then 0
      else (∑ w ∈ W, ((w.tDet : ℝ) - (w.scenario.ignitionTime : ℝ))) / (W.card : ℝ) := rfl
@[simp, grind =] lemma unconditionalMeanDelay_empty : unconditionalMeanDelay ∅ = 0 := by
  simp [unconditionalMeanDelay_def]

/-- Nonnegativity of `WildfireDetection.unconditionalMeanDelay` whenever every scenario in $W$
satisfies $t_{\mathrm{ign}}^w \le t_{\mathrm{det}}^w$. -/
theorem unconditionalMeanDelay_nonneg {W : Finset ScenarioOutcome}
    (hign : ∀ w ∈ W, w.scenario.ignitionTime ≤ w.tDet) :
    0 ≤ unconditionalMeanDelay W := by
  rw [unconditionalMeanDelay_def]
  exact guarded_avg_nonneg W _ fun w hw ↦ sub_nonneg.mpr (by exact_mod_cast hign w hw)

/-- Conditional `WildfireDetection.meanDetectionTime` and
`WildfireDetection.unconditionalMeanDelay` coincide whenever every scenario in $W$ is detected
within horizon $T$. -/
theorem meanDetectionTime_eq_unconditionalMeanDelay {W : Finset ScenarioOutcome} {T : ℕ}
    (hall : ∀ w ∈ W, w.tDet ≤ T) :
    meanDetectionTime W T = unconditionalMeanDelay W := by
  rw [meanDetectionTime_def, unconditionalMeanDelay_def, detectedOutcomes_eq_self_iff.mpr hall]

end MeanDetectionTime

section FireSizeAtDetection

/-- Fraction $\frac{1}{|I|} \sum_{i \in I} \mathbf{1}\{f_{it}^w = \mathrm{true}\}$ of grid cells in
$I$ burned in scenario $w$ at discrete step $t$ (taking value $0$ when $I = \emptyset$). -/
noncomputable def scenarioBurnFraction (I : Finset GridPoint) (w : WildfireScenario) (t : ℕ) : ℝ :=
  if I.card = 0 then 0
  else ((I.filter (fun i ↦ w.burned i t = true)).card : ℝ) / (I.card : ℝ)
lemma scenarioBurnFraction_def (I : Finset GridPoint) (w : WildfireScenario) (t : ℕ) :
    scenarioBurnFraction I w t =
      if I.card = 0 then 0
      else ((I.filter (fun i ↦ w.burned i t = true)).card : ℝ) / (I.card : ℝ) := rfl
@[simp, grind =] lemma scenarioBurnFraction_empty (w : WildfireScenario) (t : ℕ) :
    scenarioBurnFraction ∅ w t = 0 := by simp [scenarioBurnFraction_def]

/-- `WildfireDetection.scenarioBurnFraction` always lies in the unit interval $[0, 1]$. -/
theorem scenarioBurnFraction_mem_Icc (I : Finset GridPoint) (w : WildfireScenario) (t : ℕ) :
    0 ≤ scenarioBurnFraction I w t ∧ scenarioBurnFraction I w t ≤ 1 := by
  rw [scenarioBurnFraction_def]; exact guarded_filter_ratio_mem_Icc I (fun i ↦ w.burned i t = true)
lemma scenarioBurnFraction_nonneg (I : Finset GridPoint) (w : WildfireScenario) (t : ℕ) :
    0 ≤ scenarioBurnFraction I w t := (scenarioBurnFraction_mem_Icc I w t).1
lemma scenarioBurnFraction_le_one (I : Finset GridPoint) (w : WildfireScenario) (t : ℕ) :
    scenarioBurnFraction I w t ≤ 1 := (scenarioBurnFraction_mem_Icc I w t).2

/-- Under consistent ignition metadata, `WildfireDetection.scenarioBurnFraction` vanishes strictly
prior to `w.ignitionTime`. -/
theorem scenarioBurnFraction_eq_zero_of_lt_ignitionTime (I : Finset GridPoint)
    {w : WildfireScenario} (hw : HasConsistentIgnition w) {t : ℕ} (ht : t < w.ignitionTime) :
    scenarioBurnFraction I w t = 0 := by
  rw [hasConsistentIgnition_iff] at hw; rw [scenarioBurnFraction_def]
  split_ifs with h0
  · rfl
  · have hemp : I.filter (fun i ↦ w.burned i t = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; simp [hw.2 t ht i]
    simp [hemp]

/-- Under consistent ignition metadata and monotone spread, if `w.ignitionCell ∈ I`, then at every
step $t \ge t_{\mathrm{ign}}^w$ at least $1 / |I|$ of the grid domain $I$ is burned. -/
theorem one_div_card_le_scenarioBurnFraction {I : Finset GridPoint} {w : WildfireScenario}
    (hw : HasConsistentIgnition w) (hmono : IsMonotoneSpread w) (hcell : w.ignitionCell ∈ I)
    {t : ℕ} (ht : w.ignitionTime ≤ t) :
    1 / (I.card : ℝ) ≤ scenarioBurnFraction I w t := by
  have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨w.ignitionCell, hcell⟩
  rw [scenarioBurnFraction_def]
  split_ifs with h0
  · exact absurd h0 hIpos.ne'
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hmem : w.ignitionCell ∈ I.filter (fun i ↦ w.burned i t = true) :=
      Finset.mem_filter.mpr ⟨hcell, isMonotoneSpread_iff.mp hmono w.ignitionCell w.ignitionTime t ht
        (hasConsistentIgnition_iff.mp hw).1⟩
    have h1 : 1 ≤ (I.filter (fun i ↦ w.burned i t = true)).card :=
      Finset.one_le_card.mpr ⟨w.ignitionCell, hmem⟩
    exact_mod_cast h1

/-- Faster-detection smaller-fire monotonicity: for any wildfire scenario $w$ with monotone spread,
earlier detection step $t_1 \le t_2$ yields smaller-or-equal burned grid fraction
`scenarioBurnFraction I w t₁ ≤ scenarioBurnFraction I w t₂`. -/
theorem scenarioBurnFraction_mono_time {w : WildfireScenario} (hmono : IsMonotoneSpread w)
    (I : Finset GridPoint) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    scenarioBurnFraction I w t₁ ≤ scenarioBurnFraction I w t₂ := by
  rw [scenarioBurnFraction_def, scenarioBurnFraction_def]
  exact guarded_filter_ratio_mono I _ _ fun i _ hb ↦ isMonotoneSpread_iff.mp hmono i t₁ t₂ ht hb

/-- Mean Fire Size at Detection ($\mathrm{MSD}$): average burned grid fraction
`scenarioBurnFraction I w.scenario w.tDet` across scenarios in $W$ detected within horizon $T$
(taking value $0$ when no scenario is detected within $T$). -/
noncomputable def meanFireSizeAtDetection (I : Finset GridPoint) (W : Finset ScenarioOutcome)
    (T : ℕ) : ℝ :=
  if (detectedOutcomes W T).card = 0 then 0
  else (∑ w ∈ detectedOutcomes W T, scenarioBurnFraction I w.scenario w.tDet) /
    ((detectedOutcomes W T).card : ℝ)
lemma meanFireSizeAtDetection_def (I : Finset GridPoint) (W : Finset ScenarioOutcome) (T : ℕ) :
    meanFireSizeAtDetection I W T =
      if (detectedOutcomes W T).card = 0 then 0
      else (∑ w ∈ detectedOutcomes W T, scenarioBurnFraction I w.scenario w.tDet) /
        ((detectedOutcomes W T).card : ℝ) := rfl
@[simp, grind =] lemma meanFireSizeAtDetection_empty_outcomes (I : Finset GridPoint) (T : ℕ) :
    meanFireSizeAtDetection I ∅ T = 0 := by simp [meanFireSizeAtDetection_def]
lemma meanFireSizeAtDetection_empty_grid (W : Finset ScenarioOutcome) (T : ℕ) :
    meanFireSizeAtDetection ∅ W T = 0 := by simp [meanFireSizeAtDetection_def]

/-- `WildfireDetection.meanFireSizeAtDetection` always lies in the unit interval $[0, 1]$. -/
theorem meanFireSizeAtDetection_mem_Icc (I : Finset GridPoint) (W : Finset ScenarioOutcome)
    (T : ℕ) :
    0 ≤ meanFireSizeAtDetection I W T ∧ meanFireSizeAtDetection I W T ≤ 1 := by
  rw [meanFireSizeAtDetection_def]
  exact ⟨guarded_avg_nonneg _ _ fun w _ ↦ scenarioBurnFraction_nonneg I w.scenario w.tDet,
    guarded_avg_le _ _ zero_le_one fun w _ ↦ scenarioBurnFraction_le_one I w.scenario w.tDet⟩
lemma meanFireSizeAtDetection_nonneg (I : Finset GridPoint) (W : Finset ScenarioOutcome) (T : ℕ) :
    0 ≤ meanFireSizeAtDetection I W T := (meanFireSizeAtDetection_mem_Icc I W T).1
lemma meanFireSizeAtDetection_le_one (I : Finset GridPoint) (W : Finset ScenarioOutcome) (T : ℕ) :
    meanFireSizeAtDetection I W T ≤ 1 := (meanFireSizeAtDetection_mem_Icc I W T).2

/-- Ensemble faster-detection smaller-fire monotonicity: if strategy $A$'s outcomes `WA` and
strategy $B$'s outcomes `WB` are in bijection via $\varphi$ over identical monotone-spread wildfire
scenarios and strategy $A$ detects every scenario no later than strategy $B$ within horizon $T$
($w_A.\mathrm{tDet} \le (\varphi\,w_A).\mathrm{tDet} \le T$), then strategy $A$ achieves
smaller-or-equal `meanFireSizeAtDetection`. -/
theorem meanFireSizeAtDetection_le_of_faster_detection (I : Finset GridPoint)
    {WA WB : Finset ScenarioOutcome} {T : ℕ} {φ : ScenarioOutcome → ScenarioOutcome}
    (hbij : Set.BijOn φ (WA : Set ScenarioOutcome) (WB : Set ScenarioOutcome))
    (hscen : ∀ w ∈ WA, (φ w).scenario = w.scenario)
    (hmono : ∀ w ∈ WA, IsMonotoneSpread w.scenario)
    (hfast : ∀ w ∈ WA, w.tDet ≤ (φ w).tDet ∧ (φ w).tDet ≤ T) :
    meanFireSizeAtDetection I WA T ≤ meanFireSizeAtDetection I WB T := by
  have hdetA : detectedOutcomes WA T = WA :=
    detectedOutcomes_eq_self_iff.mpr fun w hw ↦ (hfast w hw).1.trans (hfast w hw).2
  have hdetB : detectedOutcomes WB T = WB :=
    detectedOutcomes_eq_self_iff.mpr fun w' hw' ↦ by
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hw'; exact (hfast w hw).2
  have hcard : WA.card = WB.card :=
    Finset.card_bij (fun w _ ↦ φ w) (fun w hw ↦ hbij.mapsTo hw)
      (fun w₁ hw₁ w₂ hw₂ h ↦ hbij.injOn hw₁ hw₂ h)
      (fun w' hw' ↦ let ⟨w, hw, heq⟩ := hbij.surjOn hw'; ⟨w, hw, heq⟩)
  rw [meanFireSizeAtDetection_def, meanFireSizeAtDetection_def, hdetA, hdetB, ← hcard]
  split_ifs with h0
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsumB : ∑ w' ∈ WB, scenarioBurnFraction I w'.scenario w'.tDet =
        ∑ w ∈ WA, scenarioBurnFraction I (φ w).scenario (φ w).tDet :=
      (Finset.sum_bij (fun w _ ↦ φ w) (fun w hw ↦ hbij.mapsTo hw)
        (fun w₁ hw₁ w₂ hw₂ h ↦ hbij.injOn hw₁ hw₂ h)
        (fun w' hw' ↦ let ⟨w, hw, heq⟩ := hbij.surjOn hw'; ⟨w, hw, heq⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hsumB]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [hscen w hw]
    exact scenarioBurnFraction_mono_time (hmono w hw) I (hfast w hw).1

end FireSizeAtDetection

section FireDetectionRate

/-- Fire Detection Rate ($\mathrm{FDR}$), expressed as a percentage in $[0, 100]$, of scenarios in
$W$ detected within horizon $T$ (taking value $0$ when $W = \emptyset$). -/
noncomputable def fireDetectionRate (W : Finset ScenarioOutcome) (T : ℕ) : ℝ :=
  if W.card = 0 then 0 else ((detectedOutcomes W T).card : ℝ) / (W.card : ℝ) * 100
lemma fireDetectionRate_def (W : Finset ScenarioOutcome) (T : ℕ) :
    fireDetectionRate W T =
      if W.card = 0 then 0 else ((detectedOutcomes W T).card : ℝ) / (W.card : ℝ) * 100 := rfl
@[simp, grind =] lemma fireDetectionRate_empty (T : ℕ) : fireDetectionRate ∅ T = 0 := by
  simp [fireDetectionRate_def]
/-- `WildfireDetection.fireDetectionRate` always lies in $[0, 100]$. -/
theorem fireDetectionRate_mem_Icc (W : Finset ScenarioOutcome) (T : ℕ) :
    0 ≤ fireDetectionRate W T ∧ fireDetectionRate W T ≤ 100 := by
  rw [fireDetectionRate_def]
  have h01 := guarded_filter_ratio_mem_Icc W (fun w : ScenarioOutcome ↦ w.tDet ≤ T)
  rw [← detectedOutcomes_def] at h01
  split_ifs with h0
  · norm_num
  · simp only [h0, ↓reduceIte] at h01
    exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
/-- Nonnegativity of `WildfireDetection.fireDetectionRate`. -/
lemma fireDetectionRate_nonneg (W : Finset ScenarioOutcome) (T : ℕ) :
    0 ≤ fireDetectionRate W T := (fireDetectionRate_mem_Icc W T).1
/-- Upper bound $\le 100$ on `WildfireDetection.fireDetectionRate`. -/
lemma fireDetectionRate_le_100 (W : Finset ScenarioOutcome) (T : ℕ) :
    fireDetectionRate W T ≤ 100 := (fireDetectionRate_mem_Icc W T).2
/-- Monotonicity of `WildfireDetection.fireDetectionRate` in the evaluation horizon $T$. -/
lemma fireDetectionRate_mono_horizon (W : Finset ScenarioOutcome) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    fireDetectionRate W T₁ ≤ fireDetectionRate W T₂ := by
  rw [fireDetectionRate_def, fireDetectionRate_def]
  split_ifs with h0
  · exact le_rfl
  · apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (detectedOutcomes_mono_horizon W hT)

/-- For any nonempty ensemble $W$, `WildfireDetection.fireDetectionRate` equals $100$ if and only
if every scenario in $W$ is detected on or before horizon $T$. -/
theorem fireDetectionRate_eq_100_iff {W : Finset ScenarioOutcome} (hW : W.Nonempty) (T : ℕ) :
    fireDetectionRate W T = 100 ↔ ∀ w ∈ W, w.tDet ≤ T := by
  classical
  have hcard_ne : W.card ≠ 0 := hW.card_pos.ne'
  have hcast_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_ne
  rw [fireDetectionRate_def]
  split_ifs with h0
  · exact absurd h0 hcard_ne
  · constructor
    · intro h100
      have hdiv : ((detectedOutcomes W T).card : ℝ) / (W.card : ℝ) = 1 := by linarith
      have heq_nat : (detectedOutcomes W T).card = W.card :=
        Nat.cast_injective ((div_eq_one_iff_eq hcast_ne).mp hdiv)
      exact detectedOutcomes_eq_self_iff.mp
        (Finset.eq_of_subset_of_card_le (detectedOutcomes_subset W T) heq_nat.ge)
    · intro hall
      rw [detectedOutcomes_eq_self_iff.mpr hall, div_self hcast_ne, one_mul]

/-- `WildfireDetection.fireDetectionRate` equals $0$ if and only if no scenario in $W$ is detected
within horizon $T$ ($T < t_{\mathrm{det}}^w$ for all $w \in W$). -/
theorem fireDetectionRate_eq_zero_iff (W : Finset ScenarioOutcome) (T : ℕ) :
    fireDetectionRate W T = 0 ↔ ∀ w ∈ W, T < w.tDet := by
  rw [fireDetectionRate_def]
  split_ifs with h0
  · rw [Finset.card_eq_zero] at h0; simp [h0]
  · have hcast_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    constructor
    · intro hz
      have hdiv0 : ((detectedOutcomes W T).card : ℝ) / (W.card : ℝ) = 0 := by linarith
      have hnum0 : ((detectedOutcomes W T).card : ℝ) = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right hcast_ne
      have hcard0 : (detectedOutcomes W T).card = 0 := Nat.cast_eq_zero.mp hnum0
      rw [Finset.card_eq_zero, detectedOutcomes_def, Finset.filter_eq_empty_iff] at hcard0
      exact fun w hw ↦ Nat.lt_of_not_ge (hcard0 hw)
    · intro hall
      have hemp : detectedOutcomes W T = ∅ := by
        rw [detectedOutcomes_def, Finset.filter_eq_empty_iff]
        exact fun w hw ↦ Nat.not_le_of_gt (hall w hw)
      simp [hemp]

end FireDetectionRate

section DeviceDetectionShare

/-- Categories of deployed wildfire-monitoring devices: static ground sensors, static drone
charging stations, and mobile aerial drones. -/
inductive DeviceKind
  | groundSensor
  | chargingStation
  | drone
  deriving DecidableEq, Repr

/-- Canonical three-element `Fintype` instance for `WildfireDetection.DeviceKind`. -/
instance instFintypeDeviceKind : Fintype DeviceKind where
  elems := {.groundSensor, .chargingStation, .drone}
  complete d := by cases d <;> simp

/-- Explicit enumeration of `Finset.univ` on `WildfireDetection.DeviceKind`. -/
lemma univ_deviceKind :
    (Finset.univ : Finset DeviceKind) = {.groundSensor, .chargingStation, .drone} := rfl

@[simp, grind =] lemma card_deviceKind : Fintype.card DeviceKind = 3 := rfl

/-- Expansion of a finite sum over `WildfireDetection.DeviceKind` into its three device terms. -/
lemma sum_deviceKind {M : Type*} [AddCommMonoid M] (f : DeviceKind → M) :
    ∑ d : DeviceKind, f d = f .groundSensor + f .chargingStation + f .drone := by
  rw [univ_deviceKind]; simp [add_assoc]

/-- Boolean device-attribution selector indicating whether scenario outcome `w` was detected by
device category `d`. -/
def detectedByDevice (w : ScenarioOutcome) : DeviceKind → Bool
  | .groundSensor => w.detectedBySensor
  | .chargingStation => w.detectedByCharger
  | .drone => w.detectedByDrone
lemma detectedByDevice_def (w : ScenarioOutcome) (d : DeviceKind) :
    detectedByDevice w d =
      match d with
      | .groundSensor => w.detectedBySensor
      | .chargingStation => w.detectedByCharger
      | .drone => w.detectedByDrone := by cases d <;> rfl
@[simp, grind =] lemma detectedByDevice_groundSensor (w : ScenarioOutcome) :
    detectedByDevice w .groundSensor = w.detectedBySensor := rfl
@[simp, grind =] lemma detectedByDevice_chargingStation (w : ScenarioOutcome) :
    detectedByDevice w .chargingStation = w.detectedByCharger := rfl
@[simp, grind =] lemma detectedByDevice_drone (w : ScenarioOutcome) :
    detectedByDevice w .drone = w.detectedByDrone := rfl
/-- Proportion $\mathrm{DS}\text{-}D$ of scenarios detected within horizon $T$ that are attributed
to device category `d` (taking value $0$ when no scenarios in $W$ are detected within $T$). -/
noncomputable def deviceDetectionShare (W : Finset ScenarioOutcome) (T : ℕ)
    (d : DeviceKind) : ℝ :=
  if (detectedOutcomes W T).card = 0 then 0
  else (((detectedOutcomes W T).filter (fun w ↦ detectedByDevice w d = true)).card : ℝ) /
    ((detectedOutcomes W T).card : ℝ)
lemma deviceDetectionShare_def (W : Finset ScenarioOutcome) (T : ℕ) (d : DeviceKind) :
    deviceDetectionShare W T d =
      if (detectedOutcomes W T).card = 0 then 0
      else (((detectedOutcomes W T).filter (fun w ↦ detectedByDevice w d = true)).card : ℝ) /
        ((detectedOutcomes W T).card : ℝ) := rfl
@[simp, grind =] lemma deviceDetectionShare_empty (T : ℕ) (d : DeviceKind) :
    deviceDetectionShare ∅ T d = 0 := by simp [deviceDetectionShare_def]
/-- `WildfireDetection.deviceDetectionShare` always lies in the unit interval $[0, 1]$. -/
theorem deviceDetectionShare_mem_Icc (W : Finset ScenarioOutcome) (T : ℕ) (d : DeviceKind) :
    0 ≤ deviceDetectionShare W T d ∧ deviceDetectionShare W T d ≤ 1 := by
  rw [deviceDetectionShare_def]
  exact guarded_filter_ratio_mem_Icc (detectedOutcomes W T) (fun w ↦ detectedByDevice w d = true)
/-- Nonnegativity of `WildfireDetection.deviceDetectionShare`. -/
lemma deviceDetectionShare_nonneg (W : Finset ScenarioOutcome) (T : ℕ) (d : DeviceKind) :
    0 ≤ deviceDetectionShare W T d := (deviceDetectionShare_mem_Icc W T d).1
/-- Upper bound $\le 1$ on `WildfireDetection.deviceDetectionShare`. -/
lemma deviceDetectionShare_le_one (W : Finset ScenarioOutcome) (T : ℕ) (d : DeviceKind) :
    deviceDetectionShare W T d ≤ 1 := (deviceDetectionShare_mem_Icc W T d).2

private lemma sum_deviceDetectionShare_eq_double_sum {W : Finset ScenarioOutcome} {T : ℕ}
    (hne : (detectedOutcomes W T).Nonempty) :
    ∑ d : DeviceKind, deviceDetectionShare W T d =
      (∑ w ∈ detectedOutcomes W T,
        ∑ d : DeviceKind, (if detectedByDevice w d = true then (1 : ℝ) else 0)) /
        ((detectedOutcomes W T).card : ℝ) := by
  have hcard_ne : (detectedOutcomes W T).card ≠ 0 := hne.card_pos.ne'
  have hterm : ∀ d : DeviceKind,
      deviceDetectionShare W T d =
        (∑ w ∈ detectedOutcomes W T, (if detectedByDevice w d = true then (1 : ℝ) else 0)) /
          ((detectedOutcomes W T).card : ℝ) := fun d ↦ by
    rw [deviceDetectionShare_def]
    split_ifs with h0
    · exact absurd h0 hcard_ne
    · rw [Finset.card_filter, Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Covering lower bound on device detection shares: whenever at least one scenario in $W$ is
detected within horizon $T$ and every detected scenario is flagged by at least one device category,
the sum of `deviceDetectionShare` over all three device categories is at least $1$. -/
theorem one_le_sum_deviceDetectionShare {W : Finset ScenarioOutcome} {T : ℕ}
    (hne : (detectedOutcomes W T).Nonempty)
    (hcov : ∀ w ∈ detectedOutcomes W T, ∃ d : DeviceKind, detectedByDevice w d = true) :
    1 ≤ ∑ d : DeviceKind, deviceDetectionShare W T d := by
  rw [sum_deviceDetectionShare_eq_double_sum hne]
  have hpos : (0 : ℝ) < ((detectedOutcomes W T).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [le_div_iff₀ hpos, one_mul]
  calc
    ((detectedOutcomes W T).card : ℝ) = ∑ _w ∈ detectedOutcomes W T, (1 : ℝ) := by simp
    _ ≤ ∑ w ∈ detectedOutcomes W T,
          ∑ d : DeviceKind, (if detectedByDevice w d = true then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨d₀, hd₀⟩ := hcov w hw
      let ind : DeviceKind → ℝ := fun d ↦ if detectedByDevice w d = true then 1 else 0
      have hind_nonneg : ∀ d ∈ (Finset.univ : Finset DeviceKind), 0 ≤ ind d := fun d _ ↦ by
        dsimp only [ind]; split_ifs <;> norm_num
      calc
        (1 : ℝ) = ind d₀ := by simp [ind, hd₀]
        _ ≤ ∑ d : DeviceKind, ind d := Finset.single_le_sum hind_nonneg (Finset.mem_univ d₀)

/-- Exact partition of unity for `WildfireDetection.deviceDetectionShare`: when at least one
scenario in $W$ is detected within horizon $T$ and each detected scenario is attributed to a unique
detecting device category, the three device detection shares sum to $1$. -/
theorem deviceDetectionShare_partition_of_unity {W : Finset ScenarioOutcome} {T : ℕ}
    (hne : (detectedOutcomes W T).Nonempty)
    (huniq : ∀ w ∈ detectedOutcomes W T, ∃! d : DeviceKind, detectedByDevice w d = true) :
    deviceDetectionShare W T .groundSensor +
      deviceDetectionShare W T .chargingStation +
      deviceDetectionShare W T .drone = 1 := by
  rw [← sum_deviceKind, sum_deviceDetectionShare_eq_double_sum hne]
  have hne_real : (((detectedOutcomes W T).card : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hinner : ∀ w ∈ detectedOutcomes W T,
      (∑ d : DeviceKind, (if detectedByDevice w d = true then (1 : ℝ) else 0)) = 1 := by
    intro w hw
    obtain ⟨d₀, hd₀, hun⟩ := huniq w hw
    rw [Finset.sum_eq_single d₀]
    · simp [hd₀]
    · intro d _ hne_d
      have hnot : detectedByDevice w d ≠ true := fun hd ↦ hne_d (hun d hd)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ d₀) hmem
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hne_real]

end DeviceDetectionShare

section MapExplored

/-- Predicate stating that grid cell $i$ is explored over horizon $\{1, \dots, T\}$ under static
placement $P$ and drone routing schedule `sched`: either cumulative drone coverage reaches $1$
($\sum_{t=1}^T \theta_{it} \ge 1$), a ground sensor is placed at $i$ ($x_i^g = 1$), or a charging
station is placed at $i$ ($x_i^c = 1$). -/
def isCellExplored {S : ℕ} (T : ℕ) (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S)
    (i : GridPoint) : Prop :=
  (1 ≤ ∑ t ∈ Finset.Icc 1 T, sched.covered i t) ∨ P.sensor i = 1 ∨ P.charger i = 1

lemma isCellExplored_def {S : ℕ} (T : ℕ) (P : SensorChargerPlacement)
    (sched : DroneRoutingSchedule S) (i : GridPoint) :
    isCellExplored T P sched i =
      ((1 ≤ ∑ t ∈ Finset.Icc 1 T, sched.covered i t) ∨ P.sensor i = 1 ∨ P.charger i = 1) := rfl

@[simp, grind =] lemma isCellExplored_iff {S : ℕ} {T : ℕ} {P : SensorChargerPlacement}
    {sched : DroneRoutingSchedule S} {i : GridPoint} :
    isCellExplored T P sched i ↔
      (1 ≤ ∑ t ∈ Finset.Icc 1 T, sched.covered i t) ∨ P.sensor i = 1 ∨ P.charger i = 1 := Iff.rfl

/-- Decidability of `WildfireDetection.isCellExplored`. -/
noncomputable instance instDecidableIsCellExplored {S : ℕ} (T : ℕ) (P : SensorChargerPlacement)
    (sched : DroneRoutingSchedule S) (i : GridPoint) : Decidable (isCellExplored T P sched i) :=
  decidable_of_iff
    ((1 ≤ ∑ t ∈ Finset.Icc 1 T, sched.covered i t) ∨ P.sensor i = 1 ∨ P.charger i = 1) Iff.rfl

/-- Mean fraction of map explored ($\mathrm{MCE}$): proportion
$\frac{1}{|I|} \sum_{i \in I} \mathbf{1}(\mathrm{isCellExplored}\;T\;P\;\mathrm{sched}\;i)$ of grid
cells in $I$ explored over horizon $\{1, \dots, T\}$ (taking value $0$ when $I = \emptyset$). -/
noncomputable def meanMapExplored {S : ℕ} (I : Finset GridPoint) (T : ℕ)
    (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) : ℝ :=
  if I.card = 0 then 0
  else ((I.filter (fun i ↦ isCellExplored T P sched i)).card : ℝ) / (I.card : ℝ)
lemma meanMapExplored_def {S : ℕ} (I : Finset GridPoint) (T : ℕ) (P : SensorChargerPlacement)
    (sched : DroneRoutingSchedule S) :
    meanMapExplored I T P sched =
      if I.card = 0 then 0
      else ((I.filter (fun i ↦ isCellExplored T P sched i)).card : ℝ) / (I.card : ℝ) := rfl
@[simp, grind =] lemma meanMapExplored_empty {S : ℕ} (T : ℕ) (P : SensorChargerPlacement)
    (sched : DroneRoutingSchedule S) :
    meanMapExplored ∅ T P sched = 0 := by simp [meanMapExplored_def]
/-- Indicator-sum representation
$\mathrm{MCE} = \frac{1}{|I|} \sum_{i \in I} \mathbf{1}(\mathrm{isCellExplored})$ for nonempty grid
domains $I$. -/
theorem meanMapExplored_eq_sum_indicator {S : ℕ} {I : Finset GridPoint} (hI : I.Nonempty) (T : ℕ)
    (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) :
    meanMapExplored I T P sched =
      (∑ i ∈ I, if isCellExplored T P sched i then (1 : ℝ) else 0) / (I.card : ℝ) := by
  rw [meanMapExplored_def]
  split_ifs with h0
  · exact absurd h0 hI.card_pos.ne'
  · rw [Finset.card_filter, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- `WildfireDetection.meanMapExplored` always lies in the unit interval $[0, 1]$. -/
theorem meanMapExplored_mem_Icc {S : ℕ} (I : Finset GridPoint) (T : ℕ)
    (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) :
    0 ≤ meanMapExplored I T P sched ∧ meanMapExplored I T P sched ≤ 1 := by
  rw [meanMapExplored_def]
  exact guarded_filter_ratio_mem_Icc I (fun i ↦ isCellExplored T P sched i)
lemma meanMapExplored_nonneg {S : ℕ} (I : Finset GridPoint) (T : ℕ)
    (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) :
    0 ≤ meanMapExplored I T P sched := (meanMapExplored_mem_Icc I T P sched).1
lemma meanMapExplored_le_one {S : ℕ} (I : Finset GridPoint) (T : ℕ)
    (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) :
    meanMapExplored I T P sched ≤ 1 := (meanMapExplored_mem_Icc I T P sched).2

/-- Monotonicity of `WildfireDetection.meanMapExplored` with respect to static device placement and
pointwise drone coverage over $\{1, \dots, T\}$. -/
theorem meanMapExplored_mono {S₁ S₂ : ℕ} (I : Finset GridPoint) (T : ℕ)
    {P₁ P₂ : SensorChargerPlacement}
    {sched₁ : DroneRoutingSchedule S₁} {sched₂ : DroneRoutingSchedule S₂}
    (hsensor : ∀ i ∈ I, P₁.sensor i = 1 → P₂.sensor i = 1)
    (hcharger : ∀ i ∈ I, P₁.charger i = 1 → P₂.charger i = 1)
    (hcov : ∀ i ∈ I, ∀ t ∈ Finset.Icc 1 T, sched₁.covered i t ≤ sched₂.covered i t) :
    meanMapExplored I T P₁ sched₁ ≤ meanMapExplored I T P₂ sched₂ := by
  rw [meanMapExplored_def, meanMapExplored_def]
  refine guarded_filter_ratio_mono I _ _ fun i hi hexp ↦ ?_
  rw [isCellExplored_iff] at hexp ⊢
  rcases hexp with hθ | hs | hc
  · exact Or.inl (hθ.trans (Finset.sum_le_sum fun t ht ↦ hcov i hi t ht))
  · exact Or.inr (Or.inl (hsensor i hi hs))
  · exact Or.inr (Or.inr (hcharger i hi hc))

/-- Horizon monotonicity of `WildfireDetection.meanMapExplored` when drone coverage variables are
nonnegative. -/
theorem meanMapExplored_mono_horizon {S : ℕ} (I : Finset GridPoint) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (P : SensorChargerPlacement) {sched : DroneRoutingSchedule S}
    (hnonneg : ∀ i ∈ I, ∀ t : ℕ, 0 ≤ sched.covered i t) :
    meanMapExplored I T₁ P sched ≤ meanMapExplored I T₂ P sched := by
  rw [meanMapExplored_def, meanMapExplored_def]
  refine guarded_filter_ratio_mono I _ _ fun i hi hexp ↦ ?_
  rw [isCellExplored_iff] at hexp ⊢
  rcases hexp with hθ | hs | hc
  · left
    refine hθ.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ ↦ hnonneg i hi t)
    intro t ht; rw [Finset.mem_Icc] at ht ⊢; exact ⟨ht.1, ht.2.trans hT⟩
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hc)

/-- Static-infrastructure lower bound on `WildfireDetection.meanMapExplored`: for any nonempty grid
domain $I$, the explored map fraction is at least the fraction of cells in $I$ occupied by placed
ground sensors or charging stations. -/
theorem static_infra_le_meanMapExplored {S : ℕ} {I : Finset GridPoint} (hI : I.Nonempty)
    (T : ℕ) (P : SensorChargerPlacement) (sched : DroneRoutingSchedule S) :
    ((placedSensors I P ∪ placedChargers I P).card : ℝ) / (I.card : ℝ) ≤
      meanMapExplored I T P sched := by
  rw [meanMapExplored_def]
  split_ifs with h0
  · exact absurd h0 hI.card_pos.ne'
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter]
      rw [Finset.mem_union, mem_placedSensors, mem_placedChargers] at hi
      rcases hi with ⟨hiI, hs⟩ | ⟨hiI, hc⟩
      · exact ⟨hiI, isCellExplored_iff.mpr (Or.inr (Or.inl hs))⟩
      · exact ⟨hiI, isCellExplored_iff.mpr (Or.inr (Or.inr hc))⟩

end MapExplored

section DroneDistanceAndNearestCharger

/-- Mean distance traveled by drones ($\mathrm{MDist}$): per-drone average cumulative step distance
$\frac{1}{S} \sum_{s \in \mathcal{S}} \sum_{t=1}^{t_{\mathrm{det}}^s} d(p^{s,t}, p^{s,t+1})$ under
metric `distFn` (taking value $0$ when $S = 0$). -/
noncomputable def meanDroneDistance {S : ℕ} (distFn : GridPoint → GridPoint → ℝ)
    (p : Fin S → ℕ → GridPoint) (tDetDrone : Fin S → ℕ) : ℝ :=
  if S = 0 then 0
  else (∑ s : Fin S, ∑ t ∈ Finset.Icc 1 (tDetDrone s), distFn (p s t) (p s (t + 1))) / (S : ℝ)

lemma meanDroneDistance_def {S : ℕ} (distFn : GridPoint → GridPoint → ℝ)
    (p : Fin S → ℕ → GridPoint) (tDetDrone : Fin S → ℕ) :
    meanDroneDistance distFn p tDetDrone =
      if S = 0 then 0
      else (∑ s : Fin S, ∑ t ∈ Finset.Icc 1 (tDetDrone s), distFn (p s t) (p s (t + 1))) /
        (S : ℝ) := rfl

@[simp, grind =] lemma meanDroneDistance_zero_drones (distFn : GridPoint → GridPoint → ℝ)
    (p : Fin 0 → ℕ → GridPoint) (tDetDrone : Fin 0 → ℕ) :
    meanDroneDistance distFn p tDetDrone = 0 := by simp [meanDroneDistance_def]

/-- Nonnegativity of `WildfireDetection.meanDroneDistance` for any nonnegative pairwise distance
function `distFn`. -/
theorem meanDroneDistance_nonneg {S : ℕ} {distFn : GridPoint → GridPoint → ℝ}
    (hdist : ∀ x y : GridPoint, 0 ≤ distFn x y) (p : Fin S → ℕ → GridPoint)
    (tDetDrone : Fin S → ℕ) :
    0 ≤ meanDroneDistance distFn p tDetDrone := by
  rw [meanDroneDistance_def]
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hdist _ _)
      (Nat.cast_nonneg _)

/-- Exact identity between `WildfireDetection.euclDistZ2` and Euclidean distance on
`WildfireDetection.gridToEuclidean`. -/
lemma euclDistZ2_eq_dist_gridToEuclidean (x y : GridPoint) :
    euclDistZ2 x y = dist (gridToEuclidean x) (gridToEuclidean y) := by
  rw [euclDistZ2_def, ← gridToEuclidean_def, ← gridToEuclidean_def]

/-- Single-hop $\ell_\infty$ kinematic upper bound on `WildfireDetection.meanDroneDistance`: if
every drone moves at most $1$ cell in $\ell_\infty$ per step, then mean $\ell_\infty$ distance
traveled is at most $\frac{1}{S} \sum_{s \in \mathcal{S}} t_{\mathrm{det}}^s$. -/
theorem meanDroneDistance_lInf_le {S : ℕ} {p : Fin S → ℕ → GridPoint}
    (hstep : ∀ (s : Fin S) (t : ℕ), Combinatorics.Grid.intLInfDist (p s t) (p s (t + 1)) ≤ 1)
    (tDetDrone : Fin S → ℕ) :
    meanDroneDistance (fun x y ↦ (Combinatorics.Grid.intLInfDist x y : ℝ)) p tDetDrone ≤
      (∑ s : Fin S, (tDetDrone s : ℝ)) / (S : ℝ) := by
  rw [meanDroneDistance_def]
  split_ifs with hS0
  · subst hS0; simp
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc
      ∑ t ∈ Finset.Icc 1 (tDetDrone s),
          (Combinatorics.Grid.intLInfDist (p s t) (p s (t + 1)) : ℝ) ≤
        ∑ _t ∈ Finset.Icc 1 (tDetDrone s), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ by exact_mod_cast hstep s t
      _ = (tDetDrone s : ℝ) := by simp

/-- Single-hop Euclidean kinematic upper bound on `WildfireDetection.meanDroneDistance`: if every
drone moves at most $1$ cell in $\ell_\infty$ per step, then mean planar Euclidean distance
traveled under `WildfireDetection.euclDistZ2` is at most
$\sqrt{2} \cdot \frac{1}{S} \sum_{s \in \mathcal{S}} t_{\mathrm{det}}^s$. -/
theorem meanDroneDistance_euclDistZ2_le {S : ℕ} {p : Fin S → ℕ → GridPoint}
    (hstep : ∀ (s : Fin S) (t : ℕ), Combinatorics.Grid.intLInfDist (p s t) (p s (t + 1)) ≤ 1)
    (tDetDrone : Fin S → ℕ) :
    meanDroneDistance euclDistZ2 p tDetDrone ≤
      Real.sqrt 2 * ((∑ s : Fin S, (tDetDrone s : ℝ)) / (S : ℝ)) := by
  rw [meanDroneDistance_def]
  split_ifs with hS0
  · subst hS0; simp
  · rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc
      ∑ t ∈ Finset.Icc 1 (tDetDrone s), euclDistZ2 (p s t) (p s (t + 1)) ≤
        ∑ _t ∈ Finset.Icc 1 (tDetDrone s), Real.sqrt 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [euclDistZ2_eq_dist_gridToEuclidean]
          have h1 : (Combinatorics.Grid.intLInfDist (p s t) (p s (t + 1)) : ℝ) ≤ 1 := by
            exact_mod_cast hstep s t
          calc
            dist (gridToEuclidean (p s t)) (gridToEuclidean (p s (t + 1))) ≤
              Real.sqrt 2 * (Combinatorics.Grid.intLInfDist (p s t) (p s (t + 1)) : ℝ) :=
                dist_gridToEuclidean_le_sqrt_two_mul_intLInfDist _ _
            _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
            _ = Real.sqrt 2 := mul_one _
      _ = Real.sqrt 2 * (tDetDrone s : ℝ) := by simp [mul_comm]

/-- Mean distance to nearest charging station ($\mathrm{DCSD}$): spatiotemporal average
$\frac{1}{S T} \sum_{s \in \mathcal{S}} \sum_{t=1}^T \min_{c \in C} d(p^{s,t}, c)$ from drones to
a nonempty station set $C$ (taking value $0$ when $S = 0$ or $T = 0$). -/
noncomputable def meanDistToNearestCharger {S : ℕ} (distFn : GridPoint → GridPoint → ℝ)
    (C : Finset GridPoint) (hC : C.Nonempty) (T : ℕ) (p : Fin S → ℕ → GridPoint) : ℝ :=
  if S = 0 ∨ T = 0 then 0
  else (∑ s : Fin S, ∑ t ∈ Finset.Icc 1 T, C.inf' hC (fun c ↦ distFn (p s t) c)) /
    ((S : ℝ) * (T : ℝ))

lemma meanDistToNearestCharger_def {S : ℕ} (distFn : GridPoint → GridPoint → ℝ)
    (C : Finset GridPoint) (hC : C.Nonempty) (T : ℕ) (p : Fin S → ℕ → GridPoint) :
    meanDistToNearestCharger distFn C hC T p =
      if S = 0 ∨ T = 0 then 0
      else (∑ s : Fin S, ∑ t ∈ Finset.Icc 1 T, C.inf' hC (fun c ↦ distFn (p s t) c)) /
        ((S : ℝ) * (T : ℝ)) := rfl

/-- Nonnegativity of `WildfireDetection.meanDistToNearestCharger` for any nonnegative distance
function `distFn`. -/
theorem meanDistToNearestCharger_nonneg {S : ℕ} {distFn : GridPoint → GridPoint → ℝ}
    (hdist : ∀ x y : GridPoint, 0 ≤ distFn x y) (C : Finset GridPoint) (hC : C.Nonempty)
    (T : ℕ) (p : Fin S → ℕ → GridPoint) :
    0 ≤ meanDistToNearestCharger distFn C hC T p := by
  rw [meanDistToNearestCharger_def]
  split_ifs with h0
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [Finset.le_inf'_iff]; exact fun c _ ↦ hdist (p s t) c

/-- Specialization of `WildfireDetection.meanDistToNearestCharger` under $\ell_\infty$ distance to
`WildfireDetection.nearestChargerLInfDist`. -/
theorem meanDistToNearestCharger_lInf_eq {S : ℕ} (C : Finset GridPoint) (hC : C.Nonempty)
    (T : ℕ) (p : Fin S → ℕ → GridPoint) :
    meanDistToNearestCharger (fun x y ↦ (Combinatorics.Grid.intLInfDist x y : ℝ)) C hC T p =
      if S = 0 ∨ T = 0 then 0
      else (∑ s : Fin S, ∑ t ∈ Finset.Icc 1 T, (nearestChargerLInfDist C hC (p s t) : ℝ)) /
        ((S : ℝ) * (T : ℝ)) := by
  rw [meanDistToNearestCharger_def]
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ le_antisymm ?_ ?_
    · obtain ⟨c, hc, heq⟩ := exists_mem_eq_nearestChargerLInfDist C hC (p s t)
      calc
        C.inf' hC (fun c ↦ (Combinatorics.Grid.intLInfDist (p s t) c : ℝ)) ≤
          (Combinatorics.Grid.intLInfDist (p s t) c : ℝ) :=
            Finset.inf'_le (fun c ↦ (Combinatorics.Grid.intLInfDist (p s t) c : ℝ)) hc
        _ = (nearestChargerLInfDist C hC (p s t) : ℝ) := by rw [heq]
    · rw [Finset.le_inf'_iff]; intro c hc
      exact_mod_cast nearestChargerLInfDist_le_of_mem hC hc (p s t)

/-- Communication-range upper bound on `WildfireDetection.meanDistToNearestCharger`: for any
nonnegative communication radius $R \ge 0$, if every drone position $p^{s,t}$ over
$t \in \{1, \dots, T\}$ lies within distance $R$ of at least one station $c \in C$, then
$\mathrm{DCSD} \le R$. -/
theorem meanDistToNearestCharger_le_of_comm_range {S : ℕ} {distFn : GridPoint → GridPoint → ℝ}
    {C : Finset GridPoint} (hC : C.Nonempty) {T : ℕ} {p : Fin S → ℕ → GridPoint} {R : ℝ}
    (hR : 0 ≤ R)
    (hrange : ∀ (s : Fin S), ∀ t ∈ Finset.Icc 1 T, ∃ c ∈ C, distFn (p s t) c ≤ R) :
    meanDistToNearestCharger distFn C hC T p ≤ R := by
  rw [meanDistToNearestCharger_def]
  split_ifs with h0
  · exact hR
  · push Not at h0
    have hST_pos : (0 : ℝ) < (S : ℝ) * (T : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2))
    rw [div_le_iff₀ hST_pos]
    calc
      ∑ s : Fin S, ∑ t ∈ Finset.Icc 1 T, C.inf' hC (fun c ↦ distFn (p s t) c) ≤
        ∑ _s : Fin S, ∑ _t ∈ Finset.Icc 1 T, R := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨c, hc, hle⟩ := hrange s t ht
          exact (Finset.inf'_le (fun c ↦ distFn (p s t) c) hc).trans hle
      _ = R * ((S : ℝ) * (T : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
        ring

end DroneDistanceAndNearestCharger

section RoutingExecTime

/-- Mean drone routing execution time ($\mathrm{RTE}$): average routing algorithm runtime
$\frac{1}{|W|} \sum_{w \in W} t_{\mathrm{exe}}^w$ across scenarios in $W$ (taking value $0$ when
$W = \emptyset$). -/
noncomputable def meanRoutingExecTime (W : Finset ScenarioOutcome) : ℝ :=
  if W.card = 0 then 0 else (∑ w ∈ W, w.tExe) / (W.card : ℝ)
lemma meanRoutingExecTime_def (W : Finset ScenarioOutcome) :
    meanRoutingExecTime W = if W.card = 0 then 0 else (∑ w ∈ W, w.tExe) / (W.card : ℝ) := rfl
@[simp, grind =] lemma meanRoutingExecTime_empty : meanRoutingExecTime ∅ = 0 := by
  simp [meanRoutingExecTime_def]
/-- Nonnegativity of `WildfireDetection.meanRoutingExecTime` when individual scenario execution
times are nonnegative. -/
theorem meanRoutingExecTime_nonneg {W : Finset ScenarioOutcome} (ht : ∀ w ∈ W, 0 ≤ w.tExe) :
    0 ≤ meanRoutingExecTime W := by
  rw [meanRoutingExecTime_def]
  exact guarded_avg_nonneg W (fun w ↦ w.tExe) ht

/-- Strict real-time budget bound on `WildfireDetection.meanRoutingExecTime`: for any nonempty
ensemble $W$, if every scenario's routing execution time is strictly less than $B$ (e.g., $B = 30$
seconds per operational hour), then $\mathrm{RTE}(W) < B$. -/
theorem meanRoutingExecTime_lt_of_forall_lt {W : Finset ScenarioOutcome} (hW : W.Nonempty)
    {B : ℝ} (hB : ∀ w ∈ W, w.tExe < B) :
    meanRoutingExecTime W < B := by
  rw [meanRoutingExecTime_def]
  split_ifs with h0
  · exact absurd h0 hW.card_pos.ne'
  · have hpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
    rw [div_lt_iff₀ hpos]
    calc
      ∑ w ∈ W, w.tExe < ∑ _w ∈ W, B := Finset.sum_lt_sum_of_nonempty hW hB
      _ = B * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end RoutingExecTime

section DatasetSummaryAndBenchmarkTables

/-- Total number of geographic rectangular layouts (`49`) in the curated benchmark dataset. -/
def totalBenchmarkLayouts : ℕ := 49
lemma totalBenchmarkLayouts_def : totalBenchmarkLayouts = 49 := rfl

/-- Total number of fire-spread scenarios (`7746`) in the curated benchmark dataset. -/
def totalBenchmarkScenarios : ℕ := 7746
lemma totalBenchmarkScenarios_def : totalBenchmarkScenarios = 7746 := rfl

/-- Number of historical ignition matches (`248`) reported in the curated benchmark dataset. -/
def historicalMatchesCount : ℕ := 248
lemma historicalMatchesCount_def : historicalMatchesCount = 248 := rfl

/-- Number of high-match-rate ($\ge 80\%$) layouts (`12`) in the experimental evaluation subset. -/
def evalSubsetLayouts : ℕ := 12
lemma evalSubsetLayouts_def : evalSubsetLayouts = 12 := rfl

/-- Number of wildfire spread scenarios (`474`) across the `12`-layout evaluation subset. -/
def evalSubsetScenarios : ℕ := 474
lemma evalSubsetScenarios_def : evalSubsetScenarios = 474 := rfl

/-- Inclusion sanity bounds between the experimental evaluation subset and the full curated
benchmark dataset. -/
theorem evalSubset_le_totalBenchmark :
    0 < evalSubsetLayouts ∧ evalSubsetLayouts ≤ totalBenchmarkLayouts ∧
      0 < evalSubsetScenarios ∧ evalSubsetScenarios ≤ totalBenchmarkScenarios ∧
      historicalMatchesCount ≤ totalBenchmarkScenarios := by decide

/-- Ground-sensor and charging-station placement baselines evaluated in the benchmark experiments:
uniform random placement (`random`) and Gaussian-weighted maximum-coverage placement
(`gaussianCov`). -/
inductive SensorBaseline | random | gaussianCov deriving DecidableEq, Repr

/-- Canonical two-element `Fintype` instance for `WildfireDetection.SensorBaseline`. -/
instance instFintypeSensorBaseline : Fintype SensorBaseline where
  elems := {.random, .gaussianCov}
  complete s := by cases s <;> simp

/-- Drone routing baselines evaluated in the benchmark experiments: rolling-horizon risk-weighted
Max-Coverage (`maxCov`), Uniform Coverage (`uniCov`), and constrained random walk (`brownian`). -/
inductive DroneBaseline | maxCov | uniCov | brownian deriving DecidableEq, Repr

/-- Canonical three-element `Fintype` instance for `WildfireDetection.DroneBaseline`. -/
instance instFintypeDroneBaseline : Fintype DroneBaseline where
  elems := {.maxCov, .uniCov, .brownian}
  complete d := by cases d <;> simp

/-- Wildfire scenario subgroup categories in the benchmark leaderboards, stratified by propagation
speed (slow vs. fast) and final burn size (small vs. big), alongside `overall`. -/
inductive FireCategory
  | overall | slowSmall | slowBig | fastSmall | fastBig
  deriving DecidableEq, Repr

/-- Canonical five-element `Fintype` instance for `WildfireDetection.FireCategory`. -/
instance instFintypeFireCategory : Fintype FireCategory where
  elems := {.overall, .slowSmall, .slowBig, .fastSmall, .fastBig}
  complete c := by cases c <;> simp

/-- Single cell of a primary wildfire detection leaderboard, recording the integer percentage of
fires detected in under $12$ hours together with the exact rational mean and standard deviation of
detection time (in hours). -/
@[ext]
structure LeaderboardCell where
  /-- Percentage of wildfires detected in under $12$ hours. -/
  detPct : ℕ
  /-- Mean detection time (in hours) among detected wildfires. -/
  meanTime : ℚ
  /-- Standard deviation of detection time (in hours) among detected wildfires. -/
  stdDev : ℚ
  deriving DecidableEq, Repr

/-- Exact rational transcription of all $30$ cells of the static Burn Probability (BP) risk-map
leaderboard across sensor baselines, drone baselines, and fire categories. -/
def bpLeaderboard : SensorBaseline → DroneBaseline → FireCategory → LeaderboardCell
  | .random, .maxCov, .overall => ⟨91, 319 / 100, 442 / 100⟩
  | .random, .maxCov, .slowSmall => ⟨78, 375 / 100, 340 / 100⟩
  | .random, .maxCov, .slowBig => ⟨93, 354 / 100, 440 / 100⟩
  | .random, .maxCov, .fastSmall => ⟨100, 229 / 100, 340 / 100⟩
  | .random, .maxCov, .fastBig => ⟨55, 967 / 100, 963 / 100⟩
  | .random, .uniCov, .overall => ⟨93, 308 / 100, 423 / 100⟩
  | .random, .uniCov, .slowSmall => ⟨88, 397 / 100, 484 / 100⟩
  | .random, .uniCov, .slowBig => ⟨94, 321 / 100, 412 / 100⟩
  | .random, .uniCov, .fastSmall => ⟨100, 300 / 100, 208 / 100⟩
  | .random, .uniCov, .fastBig => ⟨100, 745 / 100, 535 / 100⟩
  | .random, .brownian, .overall => ⟨74, 522 / 100, 671 / 100⟩
  | .random, .brownian, .slowSmall => ⟨46, 537 / 100, 699 / 100⟩
  | .random, .brownian, .slowBig => ⟨77, 766 / 100, 652 / 100⟩
  | .random, .brownian, .fastSmall => ⟨57, 525 / 100, 472 / 100⟩
  | .random, .brownian, .fastBig => ⟨82, 878 / 100, 628 / 100⟩
  | .gaussianCov, .maxCov, .overall => ⟨96, 316 / 100, 424 / 100⟩
  | .gaussianCov, .maxCov, .slowSmall => ⟨90, 511 / 100, 565 / 100⟩
  | .gaussianCov, .maxCov, .slowBig => ⟨97, 323 / 100, 408 / 100⟩
  | .gaussianCov, .maxCov, .fastSmall => ⟨100, 371 / 100, 690 / 100⟩
  | .gaussianCov, .maxCov, .fastBig => ⟨73, 200 / 100, 214 / 100⟩
  | .gaussianCov, .uniCov, .overall => ⟨97, 317 / 100, 417 / 100⟩
  | .gaussianCov, .uniCov, .slowSmall => ⟨93, 505 / 100, 545 / 100⟩
  | .gaussianCov, .uniCov, .slowBig => ⟨97, 318 / 100, 397 / 100⟩
  | .gaussianCov, .uniCov, .fastSmall => ⟨100, 100 / 100, 100 / 100⟩
  | .gaussianCov, .uniCov, .fastBig => ⟨100, 573 / 100, 617 / 100⟩
  | .gaussianCov, .brownian, .overall => ⟨81, 499 / 100, 633 / 100⟩
  | .gaussianCov, .brownian, .slowSmall => ⟨59, 696 / 100, 742 / 100⟩
  | .gaussianCov, .brownian, .slowBig => ⟨83, 634 / 100, 631 / 100⟩
  | .gaussianCov, .brownian, .fastSmall => ⟨86, 800 / 100, 469 / 100⟩
  | .gaussianCov, .brownian, .fastBig => ⟨91, 610 / 100, 351 / 100⟩

lemma bpLeaderboard_def (s : SensorBaseline) (d : DroneBaseline) (c : FireCategory) :
    bpLeaderboard s d c =
      match s, d, c with
      | .random, .maxCov, .overall => ⟨91, 319 / 100, 442 / 100⟩
      | .random, .maxCov, .slowSmall => ⟨78, 375 / 100, 340 / 100⟩
      | .random, .maxCov, .slowBig => ⟨93, 354 / 100, 440 / 100⟩
      | .random, .maxCov, .fastSmall => ⟨100, 229 / 100, 340 / 100⟩
      | .random, .maxCov, .fastBig => ⟨55, 967 / 100, 963 / 100⟩
      | .random, .uniCov, .overall => ⟨93, 308 / 100, 423 / 100⟩
      | .random, .uniCov, .slowSmall => ⟨88, 397 / 100, 484 / 100⟩
      | .random, .uniCov, .slowBig => ⟨94, 321 / 100, 412 / 100⟩
      | .random, .uniCov, .fastSmall => ⟨100, 300 / 100, 208 / 100⟩
      | .random, .uniCov, .fastBig => ⟨100, 745 / 100, 535 / 100⟩
      | .random, .brownian, .overall => ⟨74, 522 / 100, 671 / 100⟩
      | .random, .brownian, .slowSmall => ⟨46, 537 / 100, 699 / 100⟩
      | .random, .brownian, .slowBig => ⟨77, 766 / 100, 652 / 100⟩
      | .random, .brownian, .fastSmall => ⟨57, 525 / 100, 472 / 100⟩
      | .random, .brownian, .fastBig => ⟨82, 878 / 100, 628 / 100⟩
      | .gaussianCov, .maxCov, .overall => ⟨96, 316 / 100, 424 / 100⟩
      | .gaussianCov, .maxCov, .slowSmall => ⟨90, 511 / 100, 565 / 100⟩
      | .gaussianCov, .maxCov, .slowBig => ⟨97, 323 / 100, 408 / 100⟩
      | .gaussianCov, .maxCov, .fastSmall => ⟨100, 371 / 100, 690 / 100⟩
      | .gaussianCov, .maxCov, .fastBig => ⟨73, 200 / 100, 214 / 100⟩
      | .gaussianCov, .uniCov, .overall => ⟨97, 317 / 100, 417 / 100⟩
      | .gaussianCov, .uniCov, .slowSmall => ⟨93, 505 / 100, 545 / 100⟩
      | .gaussianCov, .uniCov, .slowBig => ⟨97, 318 / 100, 397 / 100⟩
      | .gaussianCov, .uniCov, .fastSmall => ⟨100, 100 / 100, 100 / 100⟩
      | .gaussianCov, .uniCov, .fastBig => ⟨100, 573 / 100, 617 / 100⟩
      | .gaussianCov, .brownian, .overall => ⟨81, 499 / 100, 633 / 100⟩
      | .gaussianCov, .brownian, .slowSmall => ⟨59, 696 / 100, 742 / 100⟩
      | .gaussianCov, .brownian, .slowBig => ⟨83, 634 / 100, 631 / 100⟩
      | .gaussianCov, .brownian, .fastSmall => ⟨86, 800 / 100, 469 / 100⟩
      | .gaussianCov, .brownian, .fastBig => ⟨91, 610 / 100, 351 / 100⟩ := by
  cases s <;> cases d <;> cases c <;> rfl

/-- Exact rational transcription of all $30$ cells of the dynamic ground-truth risk-map leaderboard
across sensor baselines, drone baselines, and fire categories. -/
def groundTruthLeaderboard : SensorBaseline → DroneBaseline → FireCategory → LeaderboardCell
  | .random, .maxCov, .overall => ⟨89, 249 / 100, 374 / 100⟩
  | .random, .maxCov, .slowSmall => ⟨78, 372 / 100, 439 / 100⟩
  | .random, .maxCov, .slowBig => ⟨89, 288 / 100, 366 / 100⟩
  | .random, .maxCov, .fastSmall => ⟨100, 214 / 100, 367 / 100⟩
  | .random, .maxCov, .fastBig => ⟨100, 455 / 100, 524 / 100⟩
  | .random, .uniCov, .overall => ⟨92, 374 / 100, 511 / 100⟩
  | .random, .uniCov, .slowSmall => ⟨93, 471 / 100, 504 / 100⟩
  | .random, .uniCov, .slowBig => ⟨92, 419 / 100, 522 / 100⟩
  | .random, .uniCov, .fastSmall => ⟨100, 186 / 100, 406 / 100⟩
  | .random, .uniCov, .fastBig => ⟨91, 420 / 100, 405 / 100⟩
  | .random, .brownian, .overall => ⟨66, 377 / 100, 555 / 100⟩
  | .random, .brownian, .slowSmall => ⟨29, 783 / 100, 473 / 100⟩
  | .random, .brownian, .slowBig => ⟨68, 616 / 100, 538 / 100⟩
  | .random, .brownian, .fastSmall => ⟨43, 767 / 100, 115 / 100⟩
  | .random, .brownian, .fastBig => ⟨91, 540 / 100, 593 / 100⟩
  | .gaussianCov, .maxCov, .overall => ⟨95, 320 / 100, 421 / 100⟩
  | .gaussianCov, .maxCov, .slowSmall => ⟨78, 444 / 100, 616 / 100⟩
  | .gaussianCov, .maxCov, .slowBig => ⟨96, 332 / 100, 401 / 100⟩
  | .gaussianCov, .maxCov, .fastSmall => ⟨100, 357 / 100, 321 / 100⟩
  | .gaussianCov, .maxCov, .fastBig => ⟨100, 573 / 100, 550 / 100⟩
  | .gaussianCov, .uniCov, .overall => ⟨96, 341 / 100, 439 / 100⟩
  | .gaussianCov, .uniCov, .slowSmall => ⟨83, 335 / 100, 360 / 100⟩
  | .gaussianCov, .uniCov, .slowBig => ⟨97, 358 / 100, 440 / 100⟩
  | .gaussianCov, .uniCov, .fastSmall => ⟨100, 214 / 100, 248 / 100⟩
  | .gaussianCov, .uniCov, .fastBig => ⟨82, 822 / 100, 593 / 100⟩
  | .gaussianCov, .brownian, .overall => ⟨73, 511 / 100, 653 / 100⟩
  | .gaussianCov, .brownian, .slowSmall => ⟨63, 792 / 100, 593 / 100⟩
  | .gaussianCov, .brownian, .slowBig => ⟨75, 723 / 100, 634 / 100⟩
  | .gaussianCov, .brownian, .fastSmall => ⟨86, 900 / 100, 713 / 100⟩
  | .gaussianCov, .brownian, .fastBig => ⟨36, 875 / 100, 532 / 100⟩

lemma groundTruthLeaderboard_def (s : SensorBaseline) (d : DroneBaseline) (c : FireCategory) :
    groundTruthLeaderboard s d c =
      match s, d, c with
      | .random, .maxCov, .overall => ⟨89, 249 / 100, 374 / 100⟩
      | .random, .maxCov, .slowSmall => ⟨78, 372 / 100, 439 / 100⟩
      | .random, .maxCov, .slowBig => ⟨89, 288 / 100, 366 / 100⟩
      | .random, .maxCov, .fastSmall => ⟨100, 214 / 100, 367 / 100⟩
      | .random, .maxCov, .fastBig => ⟨100, 455 / 100, 524 / 100⟩
      | .random, .uniCov, .overall => ⟨92, 374 / 100, 511 / 100⟩
      | .random, .uniCov, .slowSmall => ⟨93, 471 / 100, 504 / 100⟩
      | .random, .uniCov, .slowBig => ⟨92, 419 / 100, 522 / 100⟩
      | .random, .uniCov, .fastSmall => ⟨100, 186 / 100, 406 / 100⟩
      | .random, .uniCov, .fastBig => ⟨91, 420 / 100, 405 / 100⟩
      | .random, .brownian, .overall => ⟨66, 377 / 100, 555 / 100⟩
      | .random, .brownian, .slowSmall => ⟨29, 783 / 100, 473 / 100⟩
      | .random, .brownian, .slowBig => ⟨68, 616 / 100, 538 / 100⟩
      | .random, .brownian, .fastSmall => ⟨43, 767 / 100, 115 / 100⟩
      | .random, .brownian, .fastBig => ⟨91, 540 / 100, 593 / 100⟩
      | .gaussianCov, .maxCov, .overall => ⟨95, 320 / 100, 421 / 100⟩
      | .gaussianCov, .maxCov, .slowSmall => ⟨78, 444 / 100, 616 / 100⟩
      | .gaussianCov, .maxCov, .slowBig => ⟨96, 332 / 100, 401 / 100⟩
      | .gaussianCov, .maxCov, .fastSmall => ⟨100, 357 / 100, 321 / 100⟩
      | .gaussianCov, .maxCov, .fastBig => ⟨100, 573 / 100, 550 / 100⟩
      | .gaussianCov, .uniCov, .overall => ⟨96, 341 / 100, 439 / 100⟩
      | .gaussianCov, .uniCov, .slowSmall => ⟨83, 335 / 100, 360 / 100⟩
      | .gaussianCov, .uniCov, .slowBig => ⟨97, 358 / 100, 440 / 100⟩
      | .gaussianCov, .uniCov, .fastSmall => ⟨100, 214 / 100, 248 / 100⟩
      | .gaussianCov, .uniCov, .fastBig => ⟨82, 822 / 100, 593 / 100⟩
      | .gaussianCov, .brownian, .overall => ⟨73, 511 / 100, 653 / 100⟩
      | .gaussianCov, .brownian, .slowSmall => ⟨63, 792 / 100, 593 / 100⟩
      | .gaussianCov, .brownian, .slowBig => ⟨75, 723 / 100, 634 / 100⟩
      | .gaussianCov, .brownian, .fastSmall => ⟨86, 900 / 100, 713 / 100⟩
      | .gaussianCov, .brownian, .fastBig => ⟨36, 875 / 100, 532 / 100⟩ := by
  cases s <;> cases d <;> cases c <;> rfl

/-- Row of secondary evaluation metrics (means and standard deviations as exact rationals) for a
paired `(SensorBaseline, DroneBaseline)` strategy. -/
@[ext]
structure SecondaryMetricsRow where
  /-- Mean drone routing execution time (in seconds). -/
  execTime : ℚ
  /-- Standard deviation of drone routing execution time (in seconds). -/
  execTimeStd : ℚ
  /-- Mean fire size at detection (in burned grid cells). -/
  fireSizeCells : ℚ
  /-- Standard deviation of fire size at detection (in burned grid cells). -/
  fireSizeCellsStd : ℚ
  /-- Mean fire burn percentage at detection. -/
  firePct : ℚ
  /-- Standard deviation of fire burn percentage at detection. -/
  firePctStd : ℚ
  /-- Mean fraction of the map explored. -/
  mapExplored : ℚ
  /-- Standard deviation of the fraction of the map explored. -/
  mapExploredStd : ℚ
  /-- Mean total distance traveled by drones. -/
  totalDist : ℚ
  /-- Standard deviation of total distance traveled by drones. -/
  totalDistStd : ℚ
  /-- Mean percentage ($[0, 100]$) of detected fires attributed to drones. -/
  droneDetPct : ℚ
  /-- Standard deviation of percentage of detected fires attributed to drones. -/
  droneDetPctStd : ℚ
  deriving DecidableEq, Repr

/-- Exact rational transcription of the secondary evaluation metrics table under the dynamic
ground-truth burn map across all six `(SensorBaseline, DroneBaseline)` pairs. -/
def secondaryMetricsBM : SensorBaseline → DroneBaseline → SecondaryMetricsRow
  | .random, .maxCov =>
    ⟨20315 / 1000, 9243 / 1000, 317865 / 1000, 500740 / 1000, 115 / 1000, 162 / 1000,
      89 / 1000, 58 / 1000, 10811368 / 1000, 8586738 / 1000, 997 / 10, 10 / 10⟩
  | .random, .uniCov =>
    ⟨13777 / 1000, 1405 / 1000, 394954 / 1000, 659147 / 1000, 137 / 1000, 220 / 1000,
      133 / 1000, 51 / 1000, 12539380 / 1000, 8558823 / 1000, 1000 / 10, 0⟩
  | .random, .brownian =>
    ⟨668 / 1000, 150 / 1000, 1891451 / 1000, 2025248 / 1000, 818 / 1000, 699 / 1000,
      346 / 1000, 224 / 1000, 40051673 / 1000, 19738856 / 1000, 806 / 10, 379 / 10⟩
  | .gaussianCov, .maxCov =>
    ⟨19748 / 1000, 9022 / 1000, 198689 / 1000, 239398 / 1000, 76 / 1000, 76 / 1000,
      106 / 1000, 58 / 1000, 11170125 / 1000, 6990986 / 1000, 940 / 10, 141 / 10⟩
  | .gaussianCov, .uniCov =>
    ⟨12263 / 1000, 1566 / 1000, 295289 / 1000, 387528 / 1000, 107 / 1000, 127 / 1000,
      120 / 1000, 63 / 1000, 14744375 / 1000, 13057346 / 1000, 952 / 10, 104 / 10⟩
  | .gaussianCov, .brownian =>
    ⟨643 / 1000, 133 / 1000, 2011373 / 1000, 2886966 / 1000, 835 / 1000, 1081 / 1000,
      346 / 1000, 213 / 1000, 39164918 / 1000, 20949228 / 1000, 715 / 10, 402 / 10⟩

lemma secondaryMetricsBM_def (s : SensorBaseline) (d : DroneBaseline) :
    secondaryMetricsBM s d =
      match s, d with
      | .random, .maxCov =>
        ⟨20315 / 1000, 9243 / 1000, 317865 / 1000, 500740 / 1000, 115 / 1000, 162 / 1000,
          89 / 1000, 58 / 1000, 10811368 / 1000, 8586738 / 1000, 997 / 10, 10 / 10⟩
      | .random, .uniCov =>
        ⟨13777 / 1000, 1405 / 1000, 394954 / 1000, 659147 / 1000, 137 / 1000, 220 / 1000,
          133 / 1000, 51 / 1000, 12539380 / 1000, 8558823 / 1000, 1000 / 10, 0⟩
      | .random, .brownian =>
        ⟨668 / 1000, 150 / 1000, 1891451 / 1000, 2025248 / 1000, 818 / 1000, 699 / 1000,
          346 / 1000, 224 / 1000, 40051673 / 1000, 19738856 / 1000, 806 / 10, 379 / 10⟩
      | .gaussianCov, .maxCov =>
        ⟨19748 / 1000, 9022 / 1000, 198689 / 1000, 239398 / 1000, 76 / 1000, 76 / 1000,
          106 / 1000, 58 / 1000, 11170125 / 1000, 6990986 / 1000, 940 / 10, 141 / 10⟩
      | .gaussianCov, .uniCov =>
        ⟨12263 / 1000, 1566 / 1000, 295289 / 1000, 387528 / 1000, 107 / 1000, 127 / 1000,
          120 / 1000, 63 / 1000, 14744375 / 1000, 13057346 / 1000, 952 / 10, 104 / 10⟩
      | .gaussianCov, .brownian =>
        ⟨643 / 1000, 133 / 1000, 2011373 / 1000, 2886966 / 1000, 835 / 1000, 1081 / 1000,
          346 / 1000, 213 / 1000, 39164918 / 1000, 20949228 / 1000, 715 / 10, 402 / 10⟩ := by
  cases s <;> cases d <;> rfl

/-- Exact rational transcription of the secondary evaluation metrics table under the static Burn
Probability (BP) risk map across all six `(SensorBaseline, DroneBaseline)` pairs. -/
def secondaryMetricsBP : SensorBaseline → DroneBaseline → SecondaryMetricsRow
  | .random, .maxCov =>
    ⟨0, 0, 641130 / 1000, 1152963 / 1000, 225 / 1000, 396 / 1000,
      113 / 1000, 60 / 1000, 14930118 / 1000, 12428318 / 1000, 994 / 10, 11 / 10⟩
  | .random, .uniCov =>
    ⟨0, 0, 577594 / 1000, 1180993 / 1000, 204 / 1000, 407 / 1000,
      132 / 1000, 57 / 1000, 14472535 / 1000, 11741451 / 1000, 995 / 10, 10 / 10⟩
  | .random, .brownian =>
    ⟨618 / 1000, 120 / 1000, 1094617 / 1000, 1523182 / 1000, 367 / 1000, 489 / 1000,
      130 / 1000, 70 / 1000, 18401000 / 1000, 16735612 / 1000, 974 / 10, 77 / 10⟩
  | .gaussianCov, .maxCov =>
    ⟨0, 0, 256074 / 1000, 301431 / 1000, 98 / 1000, 98 / 1000,
      123 / 1000, 53 / 1000, 12036871 / 1000, 7137082 / 1000, 997 / 10, 9 / 10⟩
  | .gaussianCov, .uniCov =>
    ⟨0, 0, 237247 / 1000, 299693 / 1000, 86 / 1000, 98 / 1000,
      116 / 1000, 31 / 1000, 10157665 / 1000, 6907177 / 1000, 1000 / 10, 1 / 10⟩
  | .gaussianCov, .brownian =>
    ⟨627 / 1000, 126 / 1000, 1029781 / 1000, 1240544 / 1000, 372 / 1000, 400 / 1000,
      206 / 1000, 130 / 1000, 24515343 / 1000, 15633415 / 1000, 962 / 10, 96 / 10⟩

lemma secondaryMetricsBP_def (s : SensorBaseline) (d : DroneBaseline) :
    secondaryMetricsBP s d =
      match s, d with
      | .random, .maxCov =>
        ⟨0, 0, 641130 / 1000, 1152963 / 1000, 225 / 1000, 396 / 1000,
          113 / 1000, 60 / 1000, 14930118 / 1000, 12428318 / 1000, 994 / 10, 11 / 10⟩
      | .random, .uniCov =>
        ⟨0, 0, 577594 / 1000, 1180993 / 1000, 204 / 1000, 407 / 1000,
          132 / 1000, 57 / 1000, 14472535 / 1000, 11741451 / 1000, 995 / 10, 10 / 10⟩
      | .random, .brownian =>
        ⟨618 / 1000, 120 / 1000, 1094617 / 1000, 1523182 / 1000, 367 / 1000, 489 / 1000,
          130 / 1000, 70 / 1000, 18401000 / 1000, 16735612 / 1000, 974 / 10, 77 / 10⟩
      | .gaussianCov, .maxCov =>
        ⟨0, 0, 256074 / 1000, 301431 / 1000, 98 / 1000, 98 / 1000,
          123 / 1000, 53 / 1000, 12036871 / 1000, 7137082 / 1000, 997 / 10, 9 / 10⟩
      | .gaussianCov, .uniCov =>
        ⟨0, 0, 237247 / 1000, 299693 / 1000, 86 / 1000, 98 / 1000,
          116 / 1000, 31 / 1000, 10157665 / 1000, 6907177 / 1000, 1000 / 10, 1 / 10⟩
      | .gaussianCov, .brownian =>
        ⟨627 / 1000, 126 / 1000, 1029781 / 1000, 1240544 / 1000, 372 / 1000, 400 / 1000,
          206 / 1000, 130 / 1000, 24515343 / 1000, 15633415 / 1000, 962 / 10, 96 / 10⟩ := by
  cases s <;> cases d <;> rfl

/-- Under the static BP risk map (`WildfireDetection.bpLeaderboard`), Uniform Coverage (`uniCov`)
achieves strictly the highest `overall` detection percentage across both sensor baselines and
$100\%$ detection on both `fastSmall` and `fastBig`, while Max-Coverage (`maxCov`) under
`gaussianCov` exhibits a speed-vs.-recall tradeoff on `fastBig` ($2.00 < 5.73$ hours mean detection
time at $73\% < 100\%$ detection rate). -/
theorem bp_uniCov_highest_overall_and_perfect_fast :
    (∀ s : SensorBaseline,
      (bpLeaderboard s .brownian .overall).detPct < (bpLeaderboard s .maxCov .overall).detPct ∧
        (bpLeaderboard s .maxCov .overall).detPct < (bpLeaderboard s .uniCov .overall).detPct ∧
        (bpLeaderboard s .uniCov .fastSmall).detPct = 100 ∧
        (bpLeaderboard s .uniCov .fastBig).detPct = 100) ∧
      (bpLeaderboard .gaussianCov .maxCov .fastBig).detPct <
        (bpLeaderboard .gaussianCov .uniCov .fastBig).detPct ∧
      (bpLeaderboard .gaussianCov .maxCov .fastBig).meanTime <
        (bpLeaderboard .gaussianCov .uniCov .fastBig).meanTime := by
  refine ⟨fun s ↦ ?_, by norm_num [bpLeaderboard], by norm_num [bpLeaderboard]⟩
  cases s <;> norm_num [bpLeaderboard]

/-- Under the dynamic ground-truth risk map (`WildfireDetection.groundTruthLeaderboard`),
Max-Coverage (`maxCov`) achieves strictly faster `overall` and `slowBig` mean detection time than
both Uniform Coverage (`uniCov`) and `brownian` under both sensor baselines, and under `gaussianCov`
on `fastBig` achieves both $100\%$ detection ($100\% > 82\%$) and strictly faster mean detection
time ($5.73 < 8.22$ hours). -/
theorem groundTruth_maxCov_faster_overall_and_fastBig :
    (∀ s : SensorBaseline,
      (groundTruthLeaderboard s .maxCov .overall).meanTime <
          (groundTruthLeaderboard s .uniCov .overall).meanTime ∧
        (groundTruthLeaderboard s .uniCov .overall).meanTime <
          (groundTruthLeaderboard s .brownian .overall).meanTime ∧
        (groundTruthLeaderboard s .maxCov .slowBig).meanTime <
          (groundTruthLeaderboard s .uniCov .slowBig).meanTime ∧
        (groundTruthLeaderboard s .uniCov .slowBig).meanTime <
          (groundTruthLeaderboard s .brownian .slowBig).meanTime) ∧
      (groundTruthLeaderboard .gaussianCov .maxCov .fastBig).detPct = 100 ∧
      (groundTruthLeaderboard .gaussianCov .uniCov .fastBig).detPct <
        (groundTruthLeaderboard .gaussianCov .maxCov .fastBig).detPct ∧
      (groundTruthLeaderboard .gaussianCov .maxCov .fastBig).meanTime <
        (groundTruthLeaderboard .gaussianCov .uniCov .fastBig).meanTime := by
  refine ⟨fun s ↦ ?_, by norm_num [groundTruthLeaderboard], by norm_num [groundTruthLeaderboard],
    by norm_num [groundTruthLeaderboard]⟩
  cases s <;> norm_num [groundTruthLeaderboard]

/-- Risk-aware static infrastructure (`gaussianCov`) strictly improves `overall` wildfire detection
percentage over `random` placement across every drone routing baseline on both the static BP
leaderboard and the dynamic ground-truth leaderboard. -/
theorem gaussianCov_improves_overall_detection_rate (d : DroneBaseline) :
    (bpLeaderboard .random d .overall).detPct <
        (bpLeaderboard .gaussianCov d .overall).detPct ∧
      (groundTruthLeaderboard .random d .overall).detPct <
        (groundTruthLeaderboard .gaussianCov d .overall).detPct := by
  cases d <;> norm_num [bpLeaderboard, groundTruthLeaderboard]

/-- Risk-aware static infrastructure (`gaussianCov`) strictly reduces mean fire size at detection
(both in burned cells and burn percentage) relative to `random` placement for both `maxCov` and
`uniCov` under both the dynamic ground-truth map and the static BP map. -/
theorem gaussianCov_reduces_fire_size (d : DroneBaseline) (hd : d = .maxCov ∨ d = .uniCov) :
    (secondaryMetricsBM .gaussianCov d).fireSizeCells <
        (secondaryMetricsBM .random d).fireSizeCells ∧
      (secondaryMetricsBM .gaussianCov d).firePct <
        (secondaryMetricsBM .random d).firePct ∧
      (secondaryMetricsBP .gaussianCov d).fireSizeCells <
        (secondaryMetricsBP .random d).fireSizeCells ∧
      (secondaryMetricsBP .gaussianCov d).firePct <
        (secondaryMetricsBP .random d).firePct := by
  rcases hd with rfl | rfl <;> norm_num [secondaryMetricsBM, secondaryMetricsBP]

/-- Across every `(SensorBaseline, DroneBaseline)` combination in both secondary metrics tables,
mobile drones account for strictly more than $70\%$ of detections (and at least $94\%$ under
`maxCov` and `uniCov`), while routing execution time remains nonnegative and strictly under the
$30$-second per-hour real-time budget. -/
theorem drone_detection_dominates_and_realtime_budget (s : SensorBaseline) (d : DroneBaseline) :
    70 < (secondaryMetricsBM s d).droneDetPct ∧
      70 < (secondaryMetricsBP s d).droneDetPct ∧
      ((d = .maxCov ∨ d = .uniCov) →
        94 ≤ (secondaryMetricsBM s d).droneDetPct ∧
          94 ≤ (secondaryMetricsBP s d).droneDetPct) ∧
      0 ≤ (secondaryMetricsBM s d).execTime ∧ (secondaryMetricsBM s d).execTime < 30 ∧
      0 ≤ (secondaryMetricsBP s d).execTime ∧ (secondaryMetricsBP s d).execTime < 30 := by
  cases s <;> cases d <;> norm_num [secondaryMetricsBM, secondaryMetricsBP]

/-- Across both leaderboards, both secondary metrics tables, and both sensor baselines, `brownian`
is strictly outperformed on `overall` detection rate, `overall` mean detection time, mean burned
cells at detection, and total distance traveled by every non-Brownian routing baseline. -/
theorem brownian_worst_overall_baseline (s : SensorBaseline) (d : DroneBaseline)
    (hd : d ≠ .brownian) :
    (bpLeaderboard s .brownian .overall).detPct < (bpLeaderboard s d .overall).detPct ∧
      (bpLeaderboard s d .overall).meanTime < (bpLeaderboard s .brownian .overall).meanTime ∧
      (groundTruthLeaderboard s .brownian .overall).detPct <
        (groundTruthLeaderboard s d .overall).detPct ∧
      (groundTruthLeaderboard s d .overall).meanTime <
        (groundTruthLeaderboard s .brownian .overall).meanTime ∧
      (secondaryMetricsBM s d).fireSizeCells < (secondaryMetricsBM s .brownian).fireSizeCells ∧
      (secondaryMetricsBP s d).fireSizeCells < (secondaryMetricsBP s .brownian).fireSizeCells ∧
      (secondaryMetricsBM s d).totalDist < (secondaryMetricsBM s .brownian).totalDist ∧
      (secondaryMetricsBP s d).totalDist < (secondaryMetricsBP s .brownian).totalDist := by
  cases s <;> cases d <;> simp_all [bpLeaderboard, groundTruthLeaderboard,
    secondaryMetricsBM, secondaryMetricsBP] <;> norm_num

end DatasetSummaryAndBenchmarkTables

end Papers.arxiv_2609_11829
