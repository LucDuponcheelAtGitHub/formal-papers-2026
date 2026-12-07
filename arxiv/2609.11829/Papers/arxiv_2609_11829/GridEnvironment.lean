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

public import PaperLib.Combinatorics.Grid.IntRect
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-Dimensional Grid Environment, Operational Layouts, and Wildfire Scenarios

This module formalizes the two-dimensional discrete grid environment $\mathbb{Z}^2$ (`Fin 2 → ℤ`),
its metric bridge to the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, spatial exclusion pair sets,
nearest-charger $\ell_\infty$ distances and discrete $\ell_\infty$ geodesics, operational layout
and decision structures for ground sensors, charging stations, and drones, wildfire spread
scenarios and detection delay, empirical frequentist burn-risk maps, runtime surveillance risk
decay, and the experimental parameters and resolution conversions from `arXiv:2609.11829v3`.

## Main declarations

- **2D grid points, Euclidean bridge, and $\ell_\infty$ balls**:
  `Papers.arxiv_2609_11829.GridPoint`, `Papers.arxiv_2609_11829.mkGridPoint`,
  `Papers.arxiv_2609_11829.gridPoint_ext_iff`, `Papers.arxiv_2609_11829.intLInfDist_two_eq_max`,
  `Papers.arxiv_2609_11829.gridToEuclidean`, `Papers.arxiv_2609_11829.dist_gridToEuclidean_sq`,
  `Papers.arxiv_2609_11829.intLInfDist_le_dist_gridToEuclidean`,
  `Papers.arxiv_2609_11829.dist_gridToEuclidean_le_sqrt_two_mul_intLInfDist`,
  `Papers.arxiv_2609_11829.card_intLInfBall_two`,
  `Papers.arxiv_2609_11829.card_intLInfBall_two_one`.
- **Spatial exclusion pair sets, nearest-charger distance, and $\ell_\infty$ geodesics**:
  `Papers.arxiv_2609_11829.chargerExclPairs`, `Papers.arxiv_2609_11829.sensorExclPairs`,
  `Papers.arxiv_2609_11829.crossExclPairs`, `Papers.arxiv_2609_11829.nearestChargerLInfDist`,
  `Papers.arxiv_2609_11829.nearestChargerLInfDist_le_add_intLInfDist`,
  `Papers.arxiv_2609_11829.lInfStepToward`, `Papers.arxiv_2609_11829.lInfPathToward`,
  `Papers.arxiv_2609_11829.intLInfDist_lInfStepToward_add_one`,
  `Papers.arxiv_2609_11829.intLInfDist_lInfPathToward`,
  `Papers.arxiv_2609_11829.lInfPathToward_at_dist`,
  `Papers.arxiv_2609_11829.lInfPathToward_mem_rect`.
- **Layouts, placement and routing schedules, scenarios, detection delay, and risk maps**:
  `Papers.arxiv_2609_11829.GridLayout`, `Papers.arxiv_2609_11829.SensorChargerPlacement`,
  `Papers.arxiv_2609_11829.IsBinaryPlacement`, `Papers.arxiv_2609_11829.placedSensors`,
  `Papers.arxiv_2609_11829.placedChargers`, `Papers.arxiv_2609_11829.DroneRoutingSchedule`,
  `Papers.arxiv_2609_11829.IsBinaryRoutingSchedule`, `Papers.arxiv_2609_11829.WildfireScenario`,
  `Papers.arxiv_2609_11829.IsMonotoneSpread`, `Papers.arxiv_2609_11829.HasConsistentIgnition`,
  `Papers.arxiv_2609_11829.isDetectedAtStep`, `Papers.arxiv_2609_11829.detectionStepsInHorizon`,
  `Papers.arxiv_2609_11829.isDetectedWithinHorizon`, `Papers.arxiv_2609_11829.firstDetectionTime`,
  `Papers.arxiv_2609_11829.detectionDelay`, `Papers.arxiv_2609_11829.isEarlyDetected`,
  `Papers.arxiv_2609_11829.empiricalBurnRisk`, `Papers.arxiv_2609_11829.surveillanceRiskDecay`.
- **Experimental grid parameters and operational resolution conversions**:
  `Papers.arxiv_2609_11829.table5GridRect`, `Papers.arxiv_2609_11829.card_table5GridRect_toFinset`,
  `Papers.arxiv_2609_11829.table5Layout`, `Papers.arxiv_2609_11829.operationalCellDiameter`,
  `Papers.arxiv_2609_11829.cellsPerRadius`, `Papers.arxiv_2609_11829.distancePerStepMeters`,
  `Papers.arxiv_2609_11829.operationalStepsPerInterval`,
  `Papers.arxiv_2609_11829.speedMpsToMetersPerMin`.

## Source correspondence

- `neurips_2026.tex` & `notation.tex`:
  - `\label{sec:formulation}` and `\label{tab:sets}`: `Papers.arxiv_2609_11829.GridPoint`,
    `Papers.arxiv_2609_11829.GridLayout`, `Papers.arxiv_2609_11829.SensorChargerPlacement`,
    `Papers.arxiv_2609_11829.IsBinaryPlacement`, `Papers.arxiv_2609_11829.placedSensors`,
    `Papers.arxiv_2609_11829.placedChargers`, `Papers.arxiv_2609_11829.DroneRoutingSchedule`,
    `Papers.arxiv_2609_11829.IsBinaryRoutingSchedule`, `Papers.arxiv_2609_11829.WildfireScenario`,
    `Papers.arxiv_2609_11829.detectionDelay`.
  - `\label{terminology}` and Section 5.3: `Papers.arxiv_2609_11829.operationalCellDiameter`,
    `Papers.arxiv_2609_11829.cellsPerRadius`, `Papers.arxiv_2609_11829.distancePerStepMeters`,
    `Papers.arxiv_2609_11829.operationalStepsPerInterval`,
    `Papers.arxiv_2609_11829.speedMpsToMetersPerMin`,
    `Papers.arxiv_2609_11829.surveillanceRiskDecay`.
  - `\label{subsec:evaluationmetrics}` and `\label{tab:evaluation metrics}`:
    `Papers.arxiv_2609_11829.isDetectedAtStep`, `Papers.arxiv_2609_11829.detectionStepsInHorizon`,
    `Papers.arxiv_2609_11829.isDetectedWithinHorizon`,
    `Papers.arxiv_2609_11829.firstDetectionTime`, `Papers.arxiv_2609_11829.detectionDelay`,
    `Papers.arxiv_2609_11829.isEarlyDetected`.
  - `\label{sec:risk_maps}`: `Papers.arxiv_2609_11829.empiricalBurnRisk`,
    `Papers.arxiv_2609_11829.empiricalBurnRisk_mem_Icc`,
    `Papers.arxiv_2609_11829.empiricalBurnRisk_mono_time`.
  - `\label{appendix:sets}` (`\label{tab:overview}`) and `\label{appendix:decomposition alg}`:
    `Papers.arxiv_2609_11829.gridToEuclidean`, `Papers.arxiv_2609_11829.card_intLInfBall_two`,
    `Papers.arxiv_2609_11829.chargerExclPairs`, `Papers.arxiv_2609_11829.sensorExclPairs`,
    `Papers.arxiv_2609_11829.crossExclPairs`, `Papers.arxiv_2609_11829.nearestChargerLInfDist`,
    `Papers.arxiv_2609_11829.lInfStepToward`, `Papers.arxiv_2609_11829.lInfPathToward`.
  - `\label{appendix:par values}` (`\label{tab:parameter_values}`):
    `Papers.arxiv_2609_11829.table5GridRect`, `Papers.arxiv_2609_11829.table5Layout`,
    `Papers.arxiv_2609_11829.exists_full_feasible_placement_table5Layout`.
  - `\label{appendix:additional visualizations}` (`\label{fig:four_images}`):
    `Papers.arxiv_2609_11829.surveillanceRiskDecay`.
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

section GridAndEuclideanBridge

/-- A lattice point in the two-dimensional integer grid $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
abbrev GridPoint : Type := Fin 2 → ℤ

/-- Constructs a two-dimensional integer grid point $(x, y) \in \mathbb{Z}^2$. -/
def mkGridPoint (x y : ℤ) : GridPoint := ![x, y]

/-- Definitional unfolding of `WildfireDetection.mkGridPoint`. -/
lemma mkGridPoint_def (x y : ℤ) : mkGridPoint x y = ![x, y] := rfl

/-- First coordinate of `WildfireDetection.mkGridPoint`. -/
@[simp, grind =] lemma mkGridPoint_zero (x y : ℤ) : mkGridPoint x y 0 = x := rfl

/-- Second coordinate of `WildfireDetection.mkGridPoint`. -/
@[simp, grind =] lemma mkGridPoint_one (x y : ℤ) : mkGridPoint x y 1 = y := rfl

/-- Coordinatewise equality characterization for two-dimensional grid points. -/
lemma gridPoint_ext_iff {p q : GridPoint} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ ?_⟩
  fin_cases k <;> assumption

/-- Two coordinate pairs yield equal grid points if and only if both coordinates agree. -/
@[simp, grind =] lemma mkGridPoint_inj {x₁ y₁ x₂ y₂ : ℤ} :
    mkGridPoint x₁ y₁ = mkGridPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [gridPoint_ext_iff, mkGridPoint_zero, mkGridPoint_zero, mkGridPoint_one, mkGridPoint_one]

/-- Reconstructing a grid point from its two coordinates yields the original grid point. -/
lemma mkGridPoint_eta (p : GridPoint) : mkGridPoint (p 0) (p 1) = p :=
  gridPoint_ext_iff.mpr ⟨rfl, rfl⟩

/-- Explicit two-dimensional $\ell_\infty$ distance formula
$\|p - q\|_\infty = \max(|p_0 - q_0|, |p_1 - q_1|)$ on $\mathbb{Z}^2$. -/
theorem intLInfDist_two_eq_max (p q : GridPoint) :
    Combinatorics.Grid.intLInfDist p q = max (p 0 - q 0).natAbs (p 1 - q 1).natAbs := by
  refine le_antisymm (Combinatorics.Grid.intLInfDist_le_iff.mpr fun k ↦ ?_) (max_le ?_ ?_)
  · fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rw [Combinatorics.Grid.intLInfDist_def]
    exact Combinatorics.Grid.natAbs_le_intLInfNorm (p - q) 0
  · rw [Combinatorics.Grid.intLInfDist_def]
    exact Combinatorics.Grid.natAbs_le_intLInfNorm (p - q) 1

/-- Explicit two-dimensional $\ell_\infty$ norm formula $\|p\|_\infty = \max(|p_0|, |p_1|)$. -/
lemma intLInfNorm_two_eq_max (p : GridPoint) :
    Combinatorics.Grid.intLInfNorm p = max (p 0).natAbs (p 1).natAbs := by
  simpa using intLInfDist_two_eq_max p 0

/-- Canonical embedding of the integer lattice $\mathbb{Z}^2$ into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridToEuclidean (p : GridPoint) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ (p k : ℝ))

/-- Definitional unfolding of `WildfireDetection.gridToEuclidean`. -/
lemma gridToEuclidean_def (p : GridPoint) :
    gridToEuclidean p = WithLp.toLp 2 (fun k : Fin 2 ↦ (p k : ℝ)) := rfl

/-- Coordinate evaluation of `WildfireDetection.gridToEuclidean`. -/
@[simp, grind =] lemma gridToEuclidean_apply (p : GridPoint) (k : Fin 2) :
    gridToEuclidean p k = (p k : ℝ) := rfl

/-- The Euclidean plane embedding `WildfireDetection.gridToEuclidean` is injective. -/
lemma gridToEuclidean_injective : Function.Injective gridToEuclidean := by
  intro p q h
  have h0 : (p 0 : ℝ) = (q 0 : ℝ) := by
    simpa only [gridToEuclidean_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : (p 1 : ℝ) = (q 1 : ℝ) := by
    simpa only [gridToEuclidean_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact gridPoint_ext_iff.mpr ⟨Int.cast_injective h0, Int.cast_injective h1⟩

/-- Squared Euclidean distance between embedded grid points $p, q \in \mathbb{Z}^2$ equals
$(p_0 - q_0)^2 + (p_1 - q_1)^2$. -/
theorem dist_gridToEuclidean_sq (p q : GridPoint) :
    dist (gridToEuclidean p) (gridToEuclidean q) ^ 2 =
      ((p 0 : ℝ) - q 0) ^ 2 + ((p 1 : ℝ) - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [gridToEuclidean_apply, Real.dist_eq, sq_abs]

private lemma real_sq_natAbs_sub (a b : ℤ) :
    (((a - b).natAbs : ℕ) : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
  have hz := congr_arg (Int.cast (R := ℝ)) (Int.natCast_natAbs (a - b))
  simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at hz
  rw [hz, sq_abs]

/-- The $\ell_\infty$ distance between two grid points is bounded above by their Euclidean
distance in $\mathbb{R}^2$. -/
theorem intLInfDist_le_dist_gridToEuclidean (p q : GridPoint) :
    (Combinatorics.Grid.intLInfDist p q : ℝ) ≤
      dist (gridToEuclidean p) (gridToEuclidean q) := by
  rw [← sq_le_sq₀ (Nat.cast_nonneg _) dist_nonneg, dist_gridToEuclidean_sq,
    intLInfDist_two_eq_max]
  rcases le_total (p 0 - q 0).natAbs (p 1 - q 1).natAbs with hle | hle
  · rw [max_eq_right hle, real_sq_natAbs_sub]
    linarith [sq_nonneg ((p 0 : ℝ) - q 0)]
  · rw [max_eq_left hle, real_sq_natAbs_sub]
    linarith [sq_nonneg ((p 1 : ℝ) - q 1)]

/-- The Euclidean distance between two grid points in $\mathbb{R}^2$ is at most $\sqrt{2}$ times
their $\ell_\infty$ distance. -/
theorem dist_gridToEuclidean_le_sqrt_two_mul_intLInfDist (p q : GridPoint) :
    dist (gridToEuclidean p) (gridToEuclidean q) ≤
      Real.sqrt 2 * (Combinatorics.Grid.intLInfDist p q : ℝ) := by
  have hnonneg : 0 ≤ Real.sqrt 2 * (Combinatorics.Grid.intLInfDist p q : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg _)
  rw [← sq_le_sq₀ dist_nonneg hnonneg, dist_gridToEuclidean_sq, mul_pow,
    Real.sq_sqrt (by norm_num)]
  have h0 : ((p 0 - q 0).natAbs : ℝ) ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) := by
    rw [intLInfDist_two_eq_max]; exact_mod_cast le_max_left _ _
  have h1 : ((p 1 - q 1).natAbs : ℝ) ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) := by
    rw [intLInfDist_two_eq_max]; exact_mod_cast le_max_right _ _
  have hsq0 : ((p 0 : ℝ) - q 0) ^ 2 ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) ^ 2 := by
    rw [← real_sq_natAbs_sub]; exact (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr h0
  have hsq1 : ((p 1 : ℝ) - q 1) ^ 2 ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) ^ 2 := by
    rw [← real_sq_natAbs_sub]; exact (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr h1
  linarith

/-- Every closed $\ell_\infty$ ball $\mathcal{A}_d(i)$ of radius $d$ in $\mathbb{Z}^2$ has
cardinality $(2d + 1)^2$. -/
theorem card_intLInfBall_two (i : GridPoint) (d : ℕ) :
    (Combinatorics.Grid.intLInfBall i d).card = (2 * d + 1) ^ 2 := by
  rw [← Combinatorics.Grid.GenIntRect.toFinset_ofLInfBall,
    Combinatorics.Grid.GenIntRect.card_toFinset, Fin.prod_univ_two]
  have hside : ∀ k : Fin 2, (Combinatorics.Grid.GenIntRect.ofLInfBall i d).sideCard k = 2 * d + 1 :=
    fun k ↦ by
      rw [Combinatorics.Grid.GenIntRect.sideCard_def,
        Combinatorics.Grid.GenIntRect.ofLInfBall_upper,
        Combinatorics.Grid.GenIntRect.ofLInfBall_lower]
      omega
  rw [hside 0, hside 1, sq]

/-- The unit $\ell_\infty$ neighborhood $\mathcal{A}_1(i)$ of any grid cell $i \in \mathbb{Z}^2$
consists of $9$ grid cells. -/
theorem card_intLInfBall_two_one (i : GridPoint) :
    (Combinatorics.Grid.intLInfBall i 1).card = 9 := by
  rw [card_intLInfBall_two]; norm_num

end GridAndEuclideanBridge

section ExclusionPairsAndGeodesics

/-- Ordered pairs of distinct candidate charging-station locations in $\mathcal{I}_c$ within
$\ell_\infty$ exclusion radius $\rho_c$. -/
def chargerExclPairs (Ic : Finset GridPoint) (ρc : ℕ) : Finset (GridPoint × GridPoint) :=
  (Ic ×ˢ Ic).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρc

/-- Definitional unfolding of `WildfireDetection.chargerExclPairs`. -/
lemma chargerExclPairs_def (Ic : Finset GridPoint) (ρc : ℕ) :
    chargerExclPairs Ic ρc =
      (Ic ×ˢ Ic).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρc := rfl

/-- Membership characterization for `WildfireDetection.chargerExclPairs`. -/
@[simp, grind =]
lemma mem_chargerExclPairs {Ic : Finset GridPoint} {ρc : ℕ} {p : GridPoint × GridPoint} :
    p ∈ chargerExclPairs Ic ρc ↔
      p.1 ∈ Ic ∧ p.2 ∈ Ic ∧ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρc := by
  rw [chargerExclPairs_def, Finset.mem_filter, Finset.mem_product]; tauto

/-- Ordered pairs of distinct candidate ground-sensor locations in $\mathcal{I}_g$ within
$\ell_\infty$ exclusion radius $\rho_g$. -/
def sensorExclPairs (Ig : Finset GridPoint) (ρg : ℕ) : Finset (GridPoint × GridPoint) :=
  (Ig ×ˢ Ig).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρg

/-- Definitional unfolding of `WildfireDetection.sensorExclPairs`. -/
lemma sensorExclPairs_def (Ig : Finset GridPoint) (ρg : ℕ) :
    sensorExclPairs Ig ρg =
      (Ig ×ˢ Ig).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρg := rfl

/-- Membership characterization for `WildfireDetection.sensorExclPairs`. -/
@[simp, grind =]
lemma mem_sensorExclPairs {Ig : Finset GridPoint} {ρg : ℕ} {p : GridPoint × GridPoint} :
    p ∈ sensorExclPairs Ig ρg ↔
      p.1 ∈ Ig ∧ p.2 ∈ Ig ∧ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρg := by
  rw [sensorExclPairs_def, Finset.mem_filter, Finset.mem_product]; tauto

/-- Ordered pairs of distinct candidate charging-station and ground-sensor locations in
$\mathcal{I}_c \times \mathcal{I}_g$ within cross-exclusion $\ell_\infty$ radius $\rho_{cg}$. -/
def crossExclPairs (Ic Ig : Finset GridPoint) (ρcg : ℕ) : Finset (GridPoint × GridPoint) :=
  (Ic ×ˢ Ig).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρcg

/-- Definitional unfolding of `WildfireDetection.crossExclPairs`. -/
lemma crossExclPairs_def (Ic Ig : Finset GridPoint) (ρcg : ℕ) :
    crossExclPairs Ic Ig ρcg =
      (Ic ×ˢ Ig).filter fun p ↦ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρcg := rfl

/-- Membership characterization for `WildfireDetection.crossExclPairs`. -/
@[simp, grind =]
lemma mem_crossExclPairs {Ic Ig : Finset GridPoint} {ρcg : ℕ} {p : GridPoint × GridPoint} :
    p ∈ crossExclPairs Ic Ig ρcg ↔
      p.1 ∈ Ic ∧ p.2 ∈ Ig ∧ p.1 ≠ p.2 ∧ Combinatorics.Grid.intLInfDist p.1 p.2 ≤ ρcg := by
  rw [crossExclPairs_def, Finset.mem_filter, Finset.mem_product]; tauto

/-- Irreflexivity of `WildfireDetection.chargerExclPairs`. -/
lemma notMem_chargerExclPairs_self (Ic : Finset GridPoint) (ρc : ℕ) (i : GridPoint) :
    (i, i) ∉ chargerExclPairs Ic ρc := by simp

/-- Irreflexivity of `WildfireDetection.sensorExclPairs`. -/
lemma notMem_sensorExclPairs_self (Ig : Finset GridPoint) (ρg : ℕ) (i : GridPoint) :
    (i, i) ∉ sensorExclPairs Ig ρg := by simp

/-- Irreflexivity of `WildfireDetection.crossExclPairs`. -/
lemma notMem_crossExclPairs_self (Ic Ig : Finset GridPoint) (ρcg : ℕ) (i : GridPoint) :
    (i, i) ∉ crossExclPairs Ic Ig ρcg := by simp

/-- At exclusion radius $0$, `WildfireDetection.chargerExclPairs` is empty. -/
@[simp, grind =] lemma chargerExclPairs_zero (Ic : Finset GridPoint) :
    chargerExclPairs Ic 0 = ∅ := by
  ext ⟨i, j⟩; simp [Combinatorics.Grid.intLInfDist_eq_zero_iff]

/-- At exclusion radius $0$, `WildfireDetection.sensorExclPairs` is empty. -/
@[simp, grind =] lemma sensorExclPairs_zero (Ig : Finset GridPoint) :
    sensorExclPairs Ig 0 = ∅ := by
  ext ⟨i, j⟩; simp [Combinatorics.Grid.intLInfDist_eq_zero_iff]

/-- At exclusion radius $0$, `WildfireDetection.crossExclPairs` is empty. -/
@[simp, grind =] lemma crossExclPairs_zero (Ic Ig : Finset GridPoint) :
    crossExclPairs Ic Ig 0 = ∅ := by
  ext ⟨i, j⟩; simp [Combinatorics.Grid.intLInfDist_eq_zero_iff]

/-- Symmetry of `WildfireDetection.chargerExclPairs` under swapping pair entries. -/
lemma mem_chargerExclPairs_comm {Ic : Finset GridPoint} {ρc : ℕ} {i j : GridPoint} :
    (i, j) ∈ chargerExclPairs Ic ρc ↔ (j, i) ∈ chargerExclPairs Ic ρc := by
  simp only [mem_chargerExclPairs]; rw [Combinatorics.Grid.intLInfDist_comm i j, ne_comm]; tauto

/-- Symmetry of `WildfireDetection.sensorExclPairs` under swapping pair entries. -/
lemma mem_sensorExclPairs_comm {Ig : Finset GridPoint} {ρg : ℕ} {i j : GridPoint} :
    (i, j) ∈ sensorExclPairs Ig ρg ↔ (j, i) ∈ sensorExclPairs Ig ρg := by
  simp only [mem_sensorExclPairs]; rw [Combinatorics.Grid.intLInfDist_comm i j, ne_comm]; tauto

/-- Swapping coordinates in `WildfireDetection.crossExclPairs` exchanges the charger and sensor
candidate sets. -/
lemma mem_crossExclPairs_comm {Ic Ig : Finset GridPoint} {ρcg : ℕ} {i j : GridPoint} :
    (i, j) ∈ crossExclPairs Ic Ig ρcg ↔ (j, i) ∈ crossExclPairs Ig Ic ρcg := by
  simp only [mem_crossExclPairs]; rw [Combinatorics.Grid.intLInfDist_comm i j, ne_comm]; tauto

/-- Monotonicity of `WildfireDetection.chargerExclPairs` in the exclusion radius $\rho_c$. -/
lemma chargerExclPairs_mono (Ic : Finset GridPoint) {ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) :
    chargerExclPairs Ic ρ₁ ⊆ chargerExclPairs Ic ρ₂ := fun _ hp ↦ by
  rw [mem_chargerExclPairs] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hρ⟩

/-- Monotonicity of `WildfireDetection.sensorExclPairs` in the exclusion radius $\rho_g$. -/
lemma sensorExclPairs_mono (Ig : Finset GridPoint) {ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) :
    sensorExclPairs Ig ρ₁ ⊆ sensorExclPairs Ig ρ₂ := fun _ hp ↦ by
  rw [mem_sensorExclPairs] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hρ⟩

/-- Monotonicity of `WildfireDetection.crossExclPairs` in the exclusion radius $\rho_{cg}$. -/
lemma crossExclPairs_mono (Ic Ig : Finset GridPoint) {ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) :
    crossExclPairs Ic Ig ρ₁ ⊆ crossExclPairs Ic Ig ρ₂ := fun _ hp ↦ by
  rw [mem_crossExclPairs] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hρ⟩

/-- Minimum $\ell_\infty$ distance $D_i = \min_{c \in C} \|i - c\|_\infty$ from grid point $i$ to
a nonempty finite set $C$ of charging stations. -/
def nearestChargerLInfDist (C : Finset GridPoint) (hC : C.Nonempty) (i : GridPoint) : ℕ :=
  C.inf' hC (fun c ↦ Combinatorics.Grid.intLInfDist i c)

/-- Definitional unfolding of `WildfireDetection.nearestChargerLInfDist`. -/
lemma nearestChargerLInfDist_def (C : Finset GridPoint) (hC : C.Nonempty) (i : GridPoint) :
    nearestChargerLInfDist C hC i = C.inf' hC (fun c ↦ Combinatorics.Grid.intLInfDist i c) := rfl

/-- The nearest-charger $\ell_\infty$ distance is bounded above by the distance to any $c \in C$. -/
lemma nearestChargerLInfDist_le_of_mem {C : Finset GridPoint} (hC : C.Nonempty) {c : GridPoint}
    (hc : c ∈ C) (i : GridPoint) :
    nearestChargerLInfDist C hC i ≤ Combinatorics.Grid.intLInfDist i c :=
  Finset.inf'_le (fun c ↦ Combinatorics.Grid.intLInfDist i c) hc

/-- Lower-bound characterization for `WildfireDetection.nearestChargerLInfDist`. -/
lemma le_nearestChargerLInfDist_iff {C : Finset GridPoint} {hC : C.Nonempty} {i : GridPoint}
    {d : ℕ} :
    d ≤ nearestChargerLInfDist C hC i ↔
      ∀ c ∈ C, d ≤ Combinatorics.Grid.intLInfDist i c := by
  rw [nearestChargerLInfDist_def, Finset.le_inf'_iff]

/-- For any nonempty finite station set $C$, some station $c \in C$ attains
`WildfireDetection.nearestChargerLInfDist`. -/
theorem exists_mem_eq_nearestChargerLInfDist (C : Finset GridPoint) (hC : C.Nonempty)
    (i : GridPoint) :
    ∃ c ∈ C, Combinatorics.Grid.intLInfDist i c = nearestChargerLInfDist C hC i := by
  obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ Combinatorics.Grid.intLInfDist i c)
  exact ⟨c, hc, heq.symm⟩

/-- The nearest-charger $\ell_\infty$ distance vanishes if and only if $i \in C$. -/
@[simp, grind =] theorem nearestChargerLInfDist_eq_zero_iff {C : Finset GridPoint}
    {hC : C.Nonempty} {i : GridPoint} :
    nearestChargerLInfDist C hC i = 0 ↔ i ∈ C := by
  refine ⟨fun h0 ↦ ?_, fun hi ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨c, hc, heq⟩ := exists_mem_eq_nearestChargerLInfDist C hC i
    rw [h0, Combinatorics.Grid.intLInfDist_eq_zero_iff] at heq
    exact heq ▸ hc
  · simpa using nearestChargerLInfDist_le_of_mem hC hi i

/-- Nearest-charger distance to a singleton station set $\{c\}$ equals $\|i - c\|_\infty$. -/
@[simp, grind =] lemma nearestChargerLInfDist_singleton (c : GridPoint)
    (hC : ({c} : Finset GridPoint).Nonempty) (i : GridPoint) :
    nearestChargerLInfDist {c} hC i = Combinatorics.Grid.intLInfDist i c := by
  rw [nearestChargerLInfDist_def, Finset.inf'_singleton]

/-- Enlarging the set of deployed charging stations does not increase nearest-charger distance. -/
lemma nearestChargerLInfDist_anti {C₁ C₂ : Finset GridPoint} (hC₁ : C₁.Nonempty)
    (hC₂ : C₂.Nonempty) (hsub : C₁ ⊆ C₂) (i : GridPoint) :
    nearestChargerLInfDist C₂ hC₂ i ≤ nearestChargerLInfDist C₁ hC₁ i := by
  rw [le_nearestChargerLInfDist_iff]
  intro c hc
  exact nearestChargerLInfDist_le_of_mem hC₂ (hsub hc) i

/-- $1$-Lipschitz triangle inequality for `WildfireDetection.nearestChargerLInfDist`:
$D_i \le D_j + \|i - j\|_\infty$. -/
theorem nearestChargerLInfDist_le_add_intLInfDist (C : Finset GridPoint) (hC : C.Nonempty)
    (i j : GridPoint) :
    nearestChargerLInfDist C hC i ≤
      nearestChargerLInfDist C hC j + Combinatorics.Grid.intLInfDist i j := by
  obtain ⟨c, hc, hcj⟩ := exists_mem_eq_nearestChargerLInfDist C hC j
  calc
    nearestChargerLInfDist C hC i ≤ Combinatorics.Grid.intLInfDist i c :=
      nearestChargerLInfDist_le_of_mem hC hc i
    _ ≤ Combinatorics.Grid.intLInfDist i j + Combinatorics.Grid.intLInfDist j c :=
      Combinatorics.Grid.intLInfDist_triangle i j c
    _ = nearestChargerLInfDist C hC j + Combinatorics.Grid.intLInfDist i j := by
      rw [hcj, add_comm]

/-- Single-hop discrete $\ell_\infty$ geodesic step moving $p \in \mathbb{Z}^2$ coordinatewise by
$\mathrm{sign}(\mathrm{target}_k - p_k) \in \{-1, 0, 1\}$ toward `target`. -/
def lInfStepToward (p target : GridPoint) : GridPoint :=
  fun k ↦ p k + Int.sign (target k - p k)

/-- Definitional unfolding of `WildfireDetection.lInfStepToward`. -/
lemma lInfStepToward_def (p target : GridPoint) :
    lInfStepToward p target = fun k ↦ p k + Int.sign (target k - p k) := rfl

/-- Coordinate evaluation of `WildfireDetection.lInfStepToward`. -/
@[simp, grind =] lemma lInfStepToward_apply (p target : GridPoint) (k : Fin 2) :
    lInfStepToward p target k = p k + Int.sign (target k - p k) := rfl

/-- Stepping from $p$ toward $p$ leaves $p$ fixed. -/
@[simp, grind =] lemma lInfStepToward_self (p : GridPoint) : lInfStepToward p p = p := by
  ext k; simp

private lemma natAbs_sign_le_one (z : ℤ) : z.sign.natAbs ≤ 1 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Int.sign_eq_neg_one_of_neg hz]; decide
  · simp
  · rw [Int.sign_eq_one_of_pos hz]; decide

private lemma natAbs_step_sub_eq_sub_one (a b : ℤ) :
    (a + Int.sign (b - a) - b).natAbs = (a - b).natAbs - 1 := by
  rcases lt_trichotomy (b - a) 0 with hlt | heq | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
  · rw [heq, Int.sign_zero]; omega
  · rw [Int.sign_eq_one_of_pos hgt]; omega

private lemma step_mem_Icc_of_mem_Icc {L U a b : ℤ} (ha : L ≤ a ∧ a ≤ U) (hb : L ≤ b ∧ b ≤ U) :
    L ≤ a + Int.sign (b - a) ∧ a + Int.sign (b - a) ≤ U := by
  rcases lt_trichotomy (b - a) 0 with hlt | heq | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
  · rw [heq, Int.sign_zero]; omega
  · rw [Int.sign_eq_one_of_pos hgt]; omega

/-- Every single-hop geodesic step `lInfStepToward p target` lies in $\mathcal{A}_1(p)$. -/
theorem lInfStepToward_mem_intLInfBall_one (p target : GridPoint) :
    lInfStepToward p target ∈ Combinatorics.Grid.intLInfBall p 1 := by
  rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_le_iff]
  intro k
  have heq : (p k - lInfStepToward p target k).natAbs = (target k - p k).sign.natAbs := by
    rw [lInfStepToward_apply, sub_add_eq_sub_sub, sub_self, zero_sub, Int.natAbs_neg]
  rw [heq]
  exact natAbs_sign_le_one (target k - p k)

/-- One geodesic step reduces the $\ell_\infty$ distance to `target` by $1$ (truncated at $0$). -/
lemma intLInfDist_lInfStepToward (p target : GridPoint) :
    Combinatorics.Grid.intLInfDist (lInfStepToward p target) target =
      Combinatorics.Grid.intLInfDist p target - 1 := by
  rw [intLInfDist_two_eq_max, intLInfDist_two_eq_max, lInfStepToward_apply, lInfStepToward_apply,
    natAbs_step_sub_eq_sub_one, natAbs_step_sub_eq_sub_one]
  omega

/-- Whenever $p \ne \mathrm{target}$, `lInfStepToward p target` strictly decreases the
$\ell_\infty$ distance to `target` by $1$. -/
theorem intLInfDist_lInfStepToward_add_one {p target : GridPoint} (hne : p ≠ target) :
    Combinatorics.Grid.intLInfDist (lInfStepToward p target) target + 1 =
      Combinatorics.Grid.intLInfDist p target := by
  have hpos : 1 ≤ Combinatorics.Grid.intLInfDist p target := by
    by_contra! hlt
    exact hne (Combinatorics.Grid.intLInfDist_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt))
  rw [intLInfDist_lInfStepToward]; omega

/-- Discrete $\ell_\infty$ geodesic trajectory obtained by iterating
`WildfireDetection.lInfStepToward` toward `target` for $t$ steps starting from $p$. -/
def lInfPathToward (p target : GridPoint) (t : ℕ) : GridPoint :=
  (fun q ↦ lInfStepToward q target)^[t] p

/-- Definitional unfolding of `WildfireDetection.lInfPathToward`. -/
lemma lInfPathToward_def (p target : GridPoint) (t : ℕ) :
    lInfPathToward p target t = (fun q ↦ lInfStepToward q target)^[t] p := rfl

/-- At step $0$, `WildfireDetection.lInfPathToward` starts at $p$. -/
@[simp, grind =] lemma lInfPathToward_zero (p target : GridPoint) :
    lInfPathToward p target 0 = p := rfl

/-- One-step recurrence for `WildfireDetection.lInfPathToward` at step $t + 1$. -/
lemma lInfPathToward_succ (p target : GridPoint) (t : ℕ) :
    lInfPathToward p target (t + 1) = lInfStepToward (lInfPathToward p target t) target :=
  Function.iterate_succ_apply' (fun q ↦ lInfStepToward q target) t p

/-- Stationary trajectory when starting at `target`. -/
@[simp, grind =] lemma lInfPathToward_self (p : GridPoint) (t : ℕ) :
    lInfPathToward p p t = p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [lInfPathToward_succ, ih, lInfStepToward_self]

/-- Consecutive points along `WildfireDetection.lInfPathToward` lie within unit $\ell_\infty$
distance. -/
lemma lInfPathToward_succ_mem_intLInfBall_one (p target : GridPoint) (t : ℕ) :
    lInfPathToward p target (t + 1) ∈
      Combinatorics.Grid.intLInfBall (lInfPathToward p target t) 1 := by
  rw [lInfPathToward_succ]; exact lInfStepToward_mem_intLInfBall_one _ target

/-- After $t$ steps along `WildfireDetection.lInfPathToward`, the remaining $\ell_\infty$ distance
to `target` equals $\|p - \mathrm{target}\|_\infty - t$. -/
theorem intLInfDist_lInfPathToward (p target : GridPoint) (t : ℕ) :
    Combinatorics.Grid.intLInfDist (lInfPathToward p target t) target =
      Combinatorics.Grid.intLInfDist p target - t := by
  induction t with
  | zero => simp
  | succ t ih => rw [lInfPathToward_succ, intLInfDist_lInfStepToward, ih]; omega

/-- Whenever $t \ge \|p - \mathrm{target}\|_\infty$, `WildfireDetection.lInfPathToward` has
reached and stays at `target`. -/
lemma lInfPathToward_of_dist_le {p target : GridPoint} {t : ℕ}
    (ht : Combinatorics.Grid.intLInfDist p target ≤ t) :
    lInfPathToward p target t = target := by
  apply Combinatorics.Grid.intLInfDist_eq_zero_iff.mp
  rw [intLInfDist_lInfPathToward]; omega

/-- The geodesic trajectory `WildfireDetection.lInfPathToward` reaches `target` in exactly
$\|p - \mathrm{target}\|_\infty$ steps. -/
@[simp, grind =] theorem lInfPathToward_at_dist (p target : GridPoint) :
    lInfPathToward p target (Combinatorics.Grid.intLInfDist p target) = target :=
  lInfPathToward_of_dist_le le_rfl

/-- Axis-aligned rectangular invariance for `WildfireDetection.lInfStepToward`. -/
lemma lInfStepToward_mem_rect {R : Combinatorics.Grid.GenIntRect 2} {p target : GridPoint}
    (hp : p ∈ R.toFinset) (ht : target ∈ R.toFinset) :
    lInfStepToward p target ∈ R.toFinset := by
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset] at hp ht ⊢
  exact fun k ↦ by simpa only [lInfStepToward_apply] using step_mem_Icc_of_mem_Icc (hp k) (ht k)

/-- Axis-aligned rectangular invariance for `WildfireDetection.lInfPathToward`: if both $p$ and
`target` lie in a generalized rectangle $R \subseteq \mathbb{Z}^2$, then the entire geodesic
trajectory remains inside $R$. -/
theorem lInfPathToward_mem_rect {R : Combinatorics.Grid.GenIntRect 2} {p target : GridPoint}
    (hp : p ∈ R.toFinset) (ht : target ∈ R.toFinset) (t : ℕ) :
    lInfPathToward p target t ∈ R.toFinset := by
  induction t with
  | zero => exact hp
  | succ t ih => rw [lInfPathToward_succ]; exact lInfStepToward_mem_rect ih ht

end ExclusionPairsAndGeodesics

section LayoutsDecisionsAndScenarios

/-- Spatial and operational parameters of a wildfire detection benchmark layout over a rectangular
two-dimensional grid $\mathcal{I} \subseteq \mathbb{Z}^2$. -/
@[ext]
structure GridLayout where
  /-- Underlying nonempty generalized integer rectangle $\mathcal{I} \subseteq \mathbb{Z}^2$. -/
  rect : Combinatorics.Grid.GenIntRect 2
  /-- Feasible grid cells $\mathcal{I}_g$ where ground sensors may be installed. -/
  sensorCells : Finset GridPoint
  /-- Feasible grid cells $\mathcal{I}_c$ where drone charging stations may be installed. -/
  chargerCells : Finset GridPoint
  /-- Feasible grid cells $\mathcal{I}_d$ through which drones may fly. -/
  droneCells : Finset GridPoint
  /-- Inclusion $\mathcal{I}_g \subseteq \mathcal{I}$ of feasible ground-sensor cells. -/
  sensorCells_subset : sensorCells ⊆ rect.toFinset
  /-- Inclusion $\mathcal{I}_c \subseteq \mathcal{I}$ of feasible charging-station cells. -/
  chargerCells_subset : chargerCells ⊆ rect.toFinset
  /-- Inclusion $\mathcal{I}_d \subseteq \mathcal{I}$ of feasible drone flight cells. -/
  droneCells_subset : droneCells ⊆ rect.toFinset
  /-- Capacity limit $n_g$ on placed ground sensors. -/
  maxSensors : ℕ
  /-- Capacity limit $n_c$ on placed charging stations. -/
  maxChargers : ℕ
  /-- Capacity limit $n_d$ on drones simultaneously assignable per charging station. -/
  maxDronesPerCharger : ℕ
  /-- Minimum $\ell_\infty$ spacing parameter $\rho_c$ between distinct charging stations. -/
  chargerExclRadius : ℕ
  /-- Minimum $\ell_\infty$ spacing parameter $\rho_g$ between distinct ground sensors. -/
  sensorExclRadius : ℕ
  /-- Minimum $\ell_\infty$ spacing parameter $\rho_{cg}$ between charging stations and sensors. -/
  crossExclRadius : ℕ
  /-- Maximum continuous flight endurance $B_{\max}$ (in discrete operational steps). -/
  maxBattery : ℕ
  /-- Maximum drone-to-station communication range $R$ (in meters). -/
  commRange : ℕ
  /-- Rolling-horizon optimization window length $H$. -/
  horizon : ℕ
  /-- Rolling-horizon reevaluation step length $T_{\mathrm{reev}}$. -/
  reevalStep : ℕ

/-- Static infrastructure placement assignment $(x^g, x^c)$ on $\mathbb{Z}^2$ for ground sensors
and charging stations. -/
@[ext]
structure SensorChargerPlacement where
  /-- Ground-sensor allocation count $x_i^g$ at grid point $i$. -/
  sensor : GridPoint → ℕ
  /-- Charging-station allocation count $x_i^c$ at grid point $i$. -/
  charger : GridPoint → ℕ

/-- A sensor and charging-station placement is binary if $x_i^g, x_i^c \in \{0, 1\}$ for all $i$. -/
def IsBinaryPlacement (P : SensorChargerPlacement) : Prop :=
  (∀ i : GridPoint, P.sensor i = 0 ∨ P.sensor i = 1) ∧
    (∀ i : GridPoint, P.charger i = 0 ∨ P.charger i = 1)

/-- Definitional unfolding of `WildfireDetection.IsBinaryPlacement`. -/
lemma isBinaryPlacement_def (P : SensorChargerPlacement) :
    IsBinaryPlacement P =
      ((∀ i : GridPoint, P.sensor i = 0 ∨ P.sensor i = 1) ∧
        (∀ i : GridPoint, P.charger i = 0 ∨ P.charger i = 1)) := rfl

/-- Characterization of `WildfireDetection.IsBinaryPlacement`. -/
@[simp, grind =] lemma isBinaryPlacement_iff {P : SensorChargerPlacement} :
    IsBinaryPlacement P ↔
      (∀ i : GridPoint, P.sensor i = 0 ∨ P.sensor i = 1) ∧
        (∀ i : GridPoint, P.charger i = 0 ∨ P.charger i = 1) := Iff.rfl

/-- Equivalent upper-bound characterization $x_i^g \le 1$ and $x_i^c \le 1$ of
`WildfireDetection.IsBinaryPlacement`. -/
lemma isBinaryPlacement_iff_le_one {P : SensorChargerPlacement} :
    IsBinaryPlacement P ↔
      (∀ i : GridPoint, P.sensor i ≤ 1) ∧ (∀ i : GridPoint, P.charger i ≤ 1) := by
  rw [isBinaryPlacement_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_) <;> omega

/-- Finite set $\mathcal{G} = \{i \in \mathcal{I}_g \mid x_i^g = 1\}$ of placed ground sensors. -/
def placedSensors (Ig : Finset GridPoint) (P : SensorChargerPlacement) : Finset GridPoint :=
  Ig.filter (fun i ↦ P.sensor i = 1)

/-- Definitional unfolding of `WildfireDetection.placedSensors`. -/
lemma placedSensors_def (Ig : Finset GridPoint) (P : SensorChargerPlacement) :
    placedSensors Ig P = Ig.filter (fun i ↦ P.sensor i = 1) := rfl

/-- Membership characterization for `WildfireDetection.placedSensors`. -/
@[simp, grind =]
lemma mem_placedSensors {Ig : Finset GridPoint} {P : SensorChargerPlacement} {i : GridPoint} :
    i ∈ placedSensors Ig P ↔ i ∈ Ig ∧ P.sensor i = 1 :=
  Finset.mem_filter

/-- Placed sensors on the empty candidate finset form the empty finset. -/
@[simp, grind =] lemma placedSensors_empty (P : SensorChargerPlacement) :
    placedSensors ∅ P = ∅ := rfl

/-- Every placed sensor belongs to $\mathcal{I}_g$. -/
lemma placedSensors_subset (Ig : Finset GridPoint) (P : SensorChargerPlacement) :
    placedSensors Ig P ⊆ Ig := Finset.filter_subset _ Ig

/-- The number of placed ground sensors in $\mathcal{I}_g$ is at most $|\mathcal{I}_g|$. -/
lemma card_placedSensors_le (Ig : Finset GridPoint) (P : SensorChargerPlacement) :
    (placedSensors Ig P).card ≤ Ig.card := Finset.card_filter_le Ig _

/-- For any binary placement, `(placedSensors Ig P).card` equals
$\sum_{i \in \mathcal{I}_g} x_i^g$. -/
lemma card_placedSensors_eq_sum (Ig : Finset GridPoint) {P : SensorChargerPlacement}
    (hP : IsBinaryPlacement P) :
    (placedSensors Ig P).card = ∑ i ∈ Ig, P.sensor i := by
  rw [placedSensors_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hP.1 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Finite set $\mathcal{C} = \{i \in \mathcal{I}_c \mid x_i^c = 1\}$ of placed charging
stations. -/
def placedChargers (Ic : Finset GridPoint) (P : SensorChargerPlacement) : Finset GridPoint :=
  Ic.filter (fun i ↦ P.charger i = 1)

/-- Definitional unfolding of `WildfireDetection.placedChargers`. -/
lemma placedChargers_def (Ic : Finset GridPoint) (P : SensorChargerPlacement) :
    placedChargers Ic P = Ic.filter (fun i ↦ P.charger i = 1) := rfl

/-- Membership characterization for `WildfireDetection.placedChargers`. -/
@[simp, grind =]
lemma mem_placedChargers {Ic : Finset GridPoint} {P : SensorChargerPlacement} {i : GridPoint} :
    i ∈ placedChargers Ic P ↔ i ∈ Ic ∧ P.charger i = 1 :=
  Finset.mem_filter

/-- Placed charging stations on the empty candidate finset form the empty finset. -/
@[simp, grind =] lemma placedChargers_empty (P : SensorChargerPlacement) :
    placedChargers ∅ P = ∅ := rfl

/-- Every placed charging station belongs to $\mathcal{I}_c$. -/
lemma placedChargers_subset (Ic : Finset GridPoint) (P : SensorChargerPlacement) :
    placedChargers Ic P ⊆ Ic := Finset.filter_subset _ Ic

/-- The number of placed charging stations in $\mathcal{I}_c$ is at most $|\mathcal{I}_c|$. -/
lemma card_placedChargers_le (Ic : Finset GridPoint) (P : SensorChargerPlacement) :
    (placedChargers Ic P).card ≤ Ic.card := Finset.card_filter_le Ic _

/-- For any binary placement, `(placedChargers Ic P).card` equals
$\sum_{i \in \mathcal{I}_c} x_i^c$. -/
lemma card_placedChargers_eq_sum (Ic : Finset GridPoint) {P : SensorChargerPlacement}
    (hP : IsBinaryPlacement P) :
    (placedChargers Ic P).card = ∑ i ∈ Ic, P.charger i := by
  rw [placedChargers_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hP.2 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Spatiotemporal routing, charging, battery, and coverage schedule $(a, c, b, \theta)$ for a
fleet of $S$ drones (`Fin S`). -/
@[ext]
structure DroneRoutingSchedule (S : ℕ) where
  /-- Flight indicator $a_{its}$ for drone $s$ at grid point $i$ and discrete step $t$. -/
  fly : GridPoint → ℕ → Fin S → ℕ
  /-- Charging indicator $c_{its}$ for drone $s$ at grid point $i$ and discrete step $t$. -/
  charge : GridPoint → ℕ → Fin S → ℕ
  /-- Remaining battery duration $b_{ts} \in \mathbb{Z}$ of drone $s$ at step $t$. -/
  battery : ℕ → Fin S → ℤ
  /-- Cumulative or fractional drone coverage variable $\theta_{it} \in \mathbb{R}$ at cell $i$ and
  step $t$. -/
  covered : GridPoint → ℕ → ℝ

/-- A drone routing schedule is binary if both $a_{its} \in \{0, 1\}$ and $c_{its} \in \{0, 1\}$
for all grid points $i$, steps $t$, and drones $s$. -/
def IsBinaryRoutingSchedule {S : ℕ} (R : DroneRoutingSchedule S) : Prop :=
  (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.fly i t s = 0 ∨ R.fly i t s = 1) ∧
    (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.charge i t s = 0 ∨ R.charge i t s = 1)

/-- Definitional unfolding of `WildfireDetection.IsBinaryRoutingSchedule`. -/
lemma isBinaryRoutingSchedule_def {S : ℕ} (R : DroneRoutingSchedule S) :
    IsBinaryRoutingSchedule R =
      ((∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.fly i t s = 0 ∨ R.fly i t s = 1) ∧
        (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.charge i t s = 0 ∨ R.charge i t s = 1)) := rfl

/-- Characterization of `WildfireDetection.IsBinaryRoutingSchedule`. -/
@[simp, grind =] lemma isBinaryRoutingSchedule_iff {S : ℕ} {R : DroneRoutingSchedule S} :
    IsBinaryRoutingSchedule R ↔
      (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.fly i t s = 0 ∨ R.fly i t s = 1) ∧
        (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.charge i t s = 0 ∨ R.charge i t s = 1) :=
  Iff.rfl

/-- Equivalent upper-bound characterization $a_{its} \le 1$ and $c_{its} \le 1$ of
`WildfireDetection.IsBinaryRoutingSchedule`. -/
lemma isBinaryRoutingSchedule_iff_le_one {S : ℕ} {R : DroneRoutingSchedule S} :
    IsBinaryRoutingSchedule R ↔
      (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.fly i t s ≤ 1) ∧
        (∀ (i : GridPoint) (t : ℕ) (s : Fin S), R.charge i t s ≤ 1) := by
  rw [isBinaryRoutingSchedule_iff]
  refine and_congr
    (forall_congr' fun i ↦ forall_congr' fun t ↦ forall_congr' fun s ↦ ?_)
    (forall_congr' fun i ↦ forall_congr' fun t ↦ forall_congr' fun s ↦ ?_) <;> omega

/-- A spatiotemporal wildfire propagation scenario $w$, recording Boolean burn indicators
$f_{it}^w$, ignition cell, and ignition time $t_{\mathrm{ign}}^w$. -/
@[ext]
structure WildfireScenario where
  /-- Boolean burn indicator $f_{it}^w$ specifying whether cell $i$ is burning at step $t$. -/
  burned : GridPoint → ℕ → Bool
  /-- Grid cell at which the wildfire ignites. -/
  ignitionCell : GridPoint
  /-- Discrete time step $t_{\mathrm{ign}}^w$ at which the wildfire ignites. -/
  ignitionTime : ℕ

/-- A wildfire scenario exhibits monotone spread if once cell $i$ is burning at step $t_1$, it
remains burned at all later steps $t_2 \ge t_1$. -/
def IsMonotoneSpread (w : WildfireScenario) : Prop :=
  ∀ (i : GridPoint) (t₁ t₂ : ℕ), t₁ ≤ t₂ → w.burned i t₁ = true → w.burned i t₂ = true

/-- Definitional unfolding of `WildfireDetection.IsMonotoneSpread`. -/
lemma isMonotoneSpread_def (w : WildfireScenario) :
    IsMonotoneSpread w =
      ∀ (i : GridPoint) (t₁ t₂ : ℕ), t₁ ≤ t₂ → w.burned i t₁ = true → w.burned i t₂ = true := rfl

/-- Characterization of `WildfireDetection.IsMonotoneSpread`. -/
@[simp, grind =] lemma isMonotoneSpread_iff {w : WildfireScenario} :
    IsMonotoneSpread w ↔
      ∀ (i : GridPoint) (t₁ t₂ : ℕ), t₁ ≤ t₂ → w.burned i t₁ = true → w.burned i t₂ = true :=
  Iff.rfl

/-- A wildfire scenario has consistent ignition metadata if `ignitionCell` is burning at
`ignitionTime` and no grid cell is burning strictly prior to `ignitionTime`. -/
def HasConsistentIgnition (w : WildfireScenario) : Prop :=
  w.burned w.ignitionCell w.ignitionTime = true ∧
    ∀ t < w.ignitionTime, ∀ i : GridPoint, w.burned i t = false

/-- Definitional unfolding of `WildfireDetection.HasConsistentIgnition`. -/
lemma hasConsistentIgnition_def (w : WildfireScenario) :
    HasConsistentIgnition w =
      (w.burned w.ignitionCell w.ignitionTime = true ∧
        ∀ t < w.ignitionTime, ∀ i : GridPoint, w.burned i t = false) := rfl

/-- Characterization of `WildfireDetection.HasConsistentIgnition`. -/
@[simp, grind =] lemma hasConsistentIgnition_iff {w : WildfireScenario} :
    HasConsistentIgnition w ↔
      w.burned w.ignitionCell w.ignitionTime = true ∧
        ∀ t < w.ignitionTime, ∀ i : GridPoint, w.burned i t = false := Iff.rfl

end LayoutsDecisionsAndScenarios

section DetectionAndRiskMaps

/-- Scenario $w$ is detected at step $t$ on grid domain $I$ under Boolean monitoring map
`monitored` if some cell $i \in I$ is simultaneously burning and monitored at step $t$. -/
def isDetectedAtStep (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (t : ℕ) : Prop :=
  ∃ i ∈ I, w.burned i t = true ∧ monitored i t = true

/-- Definitional unfolding of `WildfireDetection.isDetectedAtStep`. -/
lemma isDetectedAtStep_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (t : ℕ) :
    isDetectedAtStep I monitored w t =
      (∃ i ∈ I, w.burned i t = true ∧ monitored i t = true) := rfl

/-- Characterization of `WildfireDetection.isDetectedAtStep`. -/
@[simp, grind =] lemma isDetectedAtStep_iff {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {t : ℕ} :
    isDetectedAtStep I monitored w t ↔
      ∃ i ∈ I, w.burned i t = true ∧ monitored i t = true := Iff.rfl

/-- Decidability of `WildfireDetection.isDetectedAtStep` over a finite grid `I`. -/
instance instDecidableIsDetectedAtStep (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (t : ℕ) : Decidable (isDetectedAtStep I monitored w t) :=
  decidable_of_iff (∃ i ∈ I, w.burned i t = true ∧ monitored i t = true) Iff.rfl

/-- Subset of discrete horizon steps $t \in \{1, \dots, T\}$ at which scenario $w$ is detected. -/
def detectionStepsInHorizon (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) : Finset ℕ :=
  (Finset.Icc 1 T).filter (fun t ↦ ∃ i ∈ I, w.burned i t = true ∧ monitored i t = true)

/-- Definitional unfolding of `WildfireDetection.detectionStepsInHorizon`. -/
lemma detectionStepsInHorizon_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) :
    detectionStepsInHorizon I monitored w T =
      (Finset.Icc 1 T).filter (fun t ↦ ∃ i ∈ I, w.burned i t = true ∧ monitored i t = true) := rfl

/-- Membership characterization for `WildfireDetection.detectionStepsInHorizon`. -/
@[simp, grind =] lemma mem_detectionStepsInHorizon {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T t : ℕ} :
    t ∈ detectionStepsInHorizon I monitored w T ↔
      1 ≤ t ∧ t ≤ T ∧ isDetectedAtStep I monitored w t := by
  rw [detectionStepsInHorizon_def, Finset.mem_filter, Finset.mem_Icc, isDetectedAtStep_def,
    and_assoc]

/-- Over a zero-step horizon $T = 0$, $\{1, \dots, T\}$ is empty so there are no detection steps. -/
@[simp, grind =] lemma detectionStepsInHorizon_zero (I : Finset GridPoint)
    (monitored : GridPoint → ℕ → Bool) (w : WildfireScenario) :
    detectionStepsInHorizon I monitored w 0 = ∅ := by
  ext t; simp only [mem_detectionStepsInHorizon, Finset.notMem_empty, iff_false]; omega

/-- Monotonicity of `WildfireDetection.detectionStepsInHorizon` in the horizon $T$. -/
lemma detectionStepsInHorizon_mono_horizon (I : Finset GridPoint)
    (monitored : GridPoint → ℕ → Bool) (w : WildfireScenario) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    detectionStepsInHorizon I monitored w T₁ ⊆ detectionStepsInHorizon I monitored w T₂ :=
  fun _ ht ↦ by rw [mem_detectionStepsInHorizon] at ht ⊢; exact ⟨ht.1, ht.2.1.trans hT, ht.2.2⟩

/-- Predicate stating that wildfire scenario $w$ is detected at least once in $\{1, \dots, T\}$. -/
def isDetectedWithinHorizon (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) : Prop :=
  (detectionStepsInHorizon I monitored w T).Nonempty

/-- Definitional unfolding of `WildfireDetection.isDetectedWithinHorizon`. -/
lemma isDetectedWithinHorizon_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) :
    isDetectedWithinHorizon I monitored w T =
      (detectionStepsInHorizon I monitored w T).Nonempty := rfl

/-- Existential characterization of `WildfireDetection.isDetectedWithinHorizon`. -/
lemma isDetectedWithinHorizon_iff {I : Finset GridPoint} {monitored : GridPoint → ℕ → Bool}
    {w : WildfireScenario} {T : ℕ} :
    isDetectedWithinHorizon I monitored w T ↔
      ∃ t, 1 ≤ t ∧ t ≤ T ∧ isDetectedAtStep I monitored w t := by
  simp only [isDetectedWithinHorizon_def, Finset.Nonempty, mem_detectionStepsInHorizon]

/-- Decidability of `WildfireDetection.isDetectedWithinHorizon`. -/
instance instDecidableIsDetectedWithinHorizon (I : Finset GridPoint)
    (monitored : GridPoint → ℕ → Bool) (w : WildfireScenario) (T : ℕ) :
    Decidable (isDetectedWithinHorizon I monitored w T) :=
  decidable_of_iff (detectionStepsInHorizon I monitored w T).Nonempty Iff.rfl

/-- No wildfire is detected within horizon $T = 0$ because $\{1, \dots, 0\} = \emptyset$. -/
@[simp] lemma not_isDetectedWithinHorizon_zero (I : Finset GridPoint)
    (monitored : GridPoint → ℕ → Bool) (w : WildfireScenario) :
    ¬ isDetectedWithinHorizon I monitored w 0 := by
  simp [isDetectedWithinHorizon_def]

/-- Earliest detection time $t_{\mathrm{det}}^w = \min \{t \in \{1, \dots, T\} \mid
\text{$w$ detected at $t$}\}$ of a detected wildfire scenario $w$. -/
def firstDetectionTime (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) : ℕ :=
  (detectionStepsInHorizon I monitored w T).min' h

/-- Definitional unfolding of `WildfireDetection.firstDetectionTime`. -/
lemma firstDetectionTime_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) :
    firstDetectionTime I monitored w T h = (detectionStepsInHorizon I monitored w T).min' h := rfl

/-- `WildfireDetection.firstDetectionTime` belongs to `detectionStepsInHorizon`. -/
lemma firstDetectionTime_mem (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) :
    firstDetectionTime I monitored w T h ∈ detectionStepsInHorizon I monitored w T :=
  Finset.min'_mem _ h

/-- Specification of `WildfireDetection.firstDetectionTime`: it lies in $\{1, \dots, T\}$ and
witnesses detection of $w$. -/
theorem firstDetectionTime_spec (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) :
    1 ≤ firstDetectionTime I monitored w T h ∧
      firstDetectionTime I monitored w T h ≤ T ∧
      isDetectedAtStep I monitored w (firstDetectionTime I monitored w T h) :=
  mem_detectionStepsInHorizon.mp (firstDetectionTime_mem I monitored w T h)

/-- Minimality of `WildfireDetection.firstDetectionTime` among detection steps in
$\{1, \dots, T\}$. -/
lemma firstDetectionTime_le_of_isDetectedAtStep {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T t : ℕ}
    (h : isDetectedWithinHorizon I monitored w T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hdet : isDetectedAtStep I monitored w t) :
    firstDetectionTime I monitored w T h ≤ t :=
  Finset.min'_le _ t (mem_detectionStepsInHorizon.mpr ⟨ht1, htT, hdet⟩)

/-- Under consistent ignition metadata, a wildfire cannot be detected before its ignition time:
$t_{\mathrm{ign}}^w \le t_{\mathrm{det}}^w$. -/
theorem ignitionTime_le_firstDetectionTime {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T : ℕ}
    (hw : HasConsistentIgnition w) (h : isDetectedWithinHorizon I monitored w T) :
    w.ignitionTime ≤ firstDetectionTime I monitored w T h := by
  obtain ⟨_, _, i, _, hburn, _⟩ := firstDetectionTime_spec I monitored w T h
  by_contra! hlt
  have hfalse := hw.2 (firstDetectionTime I monitored w T h) hlt i
  rw [hfalse] at hburn
  exact Bool.false_ne_true hburn

/-- Detection delay $\Delta t = t_{\mathrm{det}}^w - t_{\mathrm{ign}}^w$ of a detected scenario. -/
def detectionDelay (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) : ℕ :=
  firstDetectionTime I monitored w T h - w.ignitionTime

/-- Definitional unfolding of `WildfireDetection.detectionDelay`. -/
lemma detectionDelay_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) (h : isDetectedWithinHorizon I monitored w T) :
    detectionDelay I monitored w T h =
      firstDetectionTime I monitored w T h - w.ignitionTime := rfl

/-- Under consistent ignition metadata, adding `ignitionTime` to `detectionDelay` recovers
`firstDetectionTime` without truncation. -/
theorem detectionDelay_add_ignitionTime {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T : ℕ}
    (hw : HasConsistentIgnition w) (h : isDetectedWithinHorizon I monitored w T) :
    detectionDelay I monitored w T h + w.ignitionTime =
      firstDetectionTime I monitored w T h :=
  Nat.sub_add_cancel (ignitionTime_le_firstDetectionTime hw h)

/-- Twelve-hour early-detection criterion: scenario $w$ is detected within horizon $T$ with
detection delay at most $12$ time steps ($t_{\mathrm{det}}^w - t_{\mathrm{ign}}^w \le 12$). -/
def isEarlyDetected (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) : Prop :=
  ∃ h : isDetectedWithinHorizon I monitored w T, detectionDelay I monitored w T h ≤ 12

/-- Definitional unfolding of `WildfireDetection.isEarlyDetected`. -/
lemma isEarlyDetected_def (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) :
    isEarlyDetected I monitored w T =
      (∃ h : isDetectedWithinHorizon I monitored w T, detectionDelay I monitored w T h ≤ 12) :=
  rfl

/-- Characterization of `WildfireDetection.isEarlyDetected`. -/
lemma isEarlyDetected_iff {I : Finset GridPoint} {monitored : GridPoint → ℕ → Bool}
    {w : WildfireScenario} {T : ℕ} :
    isEarlyDetected I monitored w T ↔
      ∃ h : isDetectedWithinHorizon I monitored w T, detectionDelay I monitored w T h ≤ 12 :=
  Iff.rfl

/-- Given a proof $h$ of detection within horizon $T$, `WildfireDetection.isEarlyDetected` is
equivalent to `detectionDelay I monitored w T h ≤ 12`. -/
@[simp, grind =] lemma isEarlyDetected_iff_detectionDelay_le {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T : ℕ}
    (h : isDetectedWithinHorizon I monitored w T) :
    isEarlyDetected I monitored w T ↔ detectionDelay I monitored w T h ≤ 12 :=
  ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨h, hle⟩⟩

/-- Stepwise characterization of `WildfireDetection.isEarlyDetected`: $w$ is early-detected within
horizon $T$ if and only if some step $t \in \{1, \dots, T\}$ with $t \le t_{\mathrm{ign}}^w + 12$
detects $w$. -/
theorem isEarlyDetected_iff_exists_step {I : Finset GridPoint}
    {monitored : GridPoint → ℕ → Bool} {w : WildfireScenario} {T : ℕ} :
    isEarlyDetected I monitored w T ↔
      ∃ t, 1 ≤ t ∧ t ≤ T ∧ t ≤ w.ignitionTime + 12 ∧ isDetectedAtStep I monitored w t := by
  refine ⟨fun ⟨h, hdelay⟩ ↦ ?_, fun ⟨t, ht1, htT, ht12, hdet⟩ ↦ ?_⟩
  · obtain ⟨h1, hT, hdet⟩ := firstDetectionTime_spec I monitored w T h
    rw [detectionDelay_def] at hdelay
    exact ⟨firstDetectionTime I monitored w T h, h1, hT, by omega, hdet⟩
  · have h : isDetectedWithinHorizon I monitored w T :=
      isDetectedWithinHorizon_iff.mpr ⟨t, ht1, htT, hdet⟩
    refine ⟨h, ?_⟩
    have hmin := firstDetectionTime_le_of_isDetectedAtStep h ht1 htT hdet
    rw [detectionDelay_def]; omega

/-- Decidability of `WildfireDetection.isEarlyDetected`. -/
instance instDecidableIsEarlyDetected (I : Finset GridPoint) (monitored : GridPoint → ℕ → Bool)
    (w : WildfireScenario) (T : ℕ) : Decidable (isEarlyDetected I monitored w T) :=
  if h : isDetectedWithinHorizon I monitored w T then
    decidable_of_iff (detectionDelay I monitored w T h ≤ 12)
      (isEarlyDetected_iff_detectionDelay_le h).symm
  else
    isFalse fun ⟨h', _⟩ ↦ h h'

/-- Frequentist empirical dynamic burn-risk map
$r_{it}^d = \frac{1}{|W|} \sum_{w \in W} \mathbf{1}\{f_{it}^w = \mathrm{true}\}$ over a finite
ensemble $W$ of simulated wildfire scenarios (taking value $0$ when $W = \emptyset$). -/
noncomputable def empiricalBurnRisk (W : Finset WildfireScenario) (i : GridPoint) (t : ℕ) : ℝ :=
  ((W.filter (fun w ↦ w.burned i t = true)).card : ℝ) / (W.card : ℝ)

/-- Definitional unfolding of `WildfireDetection.empiricalBurnRisk`. -/
lemma empiricalBurnRisk_def (W : Finset WildfireScenario) (i : GridPoint) (t : ℕ) :
    empiricalBurnRisk W i t =
      ((W.filter (fun w ↦ w.burned i t = true)).card : ℝ) / (W.card : ℝ) := rfl

/-- Over an empty scenario ensemble, `WildfireDetection.empiricalBurnRisk` evaluates to $0$. -/
@[simp, grind =] lemma empiricalBurnRisk_empty (i : GridPoint) (t : ℕ) :
    empiricalBurnRisk ∅ i t = 0 := by simp [empiricalBurnRisk_def]

/-- Exact clearing-denominators identity $|W| \cdot r_{it}^d = |\{w \in W \mid f_{it}^w\}|$ for
nonempty scenario ensembles $W$. -/
lemma empiricalBurnRisk_mul_card {W : Finset WildfireScenario} (hW : W.Nonempty) (i : GridPoint)
    (t : ℕ) :
    empiricalBurnRisk W i t * (W.card : ℝ) =
      ((W.filter (fun w ↦ w.burned i t = true)).card : ℝ) := by
  have hne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_pos.ne'
  rw [empiricalBurnRisk_def, div_mul_cancel₀ _ hne]

/-- `WildfireDetection.empiricalBurnRisk` always lies in the unit probability interval $[0, 1]$. -/
theorem empiricalBurnRisk_mem_Icc (W : Finset WildfireScenario) (i : GridPoint) (t : ℕ) :
    0 ≤ empiricalBurnRisk W i t ∧ empiricalBurnRisk W i t ≤ 1 := by
  rw [empiricalBurnRisk_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne W.card 0 with h0 | hpos
  · simp [h0]
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_filter_le W _

/-- Nonnegativity of `WildfireDetection.empiricalBurnRisk`. -/
lemma empiricalBurnRisk_nonneg (W : Finset WildfireScenario) (i : GridPoint) (t : ℕ) :
    0 ≤ empiricalBurnRisk W i t := (empiricalBurnRisk_mem_Icc W i t).1

/-- Upper bound $r_{it}^d \le 1$ for `WildfireDetection.empiricalBurnRisk`. -/
lemma empiricalBurnRisk_le_one (W : Finset WildfireScenario) (i : GridPoint) (t : ℕ) :
    empiricalBurnRisk W i t ≤ 1 := (empiricalBurnRisk_mem_Icc W i t).2

/-- Temporal monotonicity of `WildfireDetection.empiricalBurnRisk` whenever every scenario in the
ensemble $W$ has monotone fire spread. -/
theorem empiricalBurnRisk_mono_time {W : Finset WildfireScenario}
    (hmono : ∀ w ∈ W, IsMonotoneSpread w) (i : GridPoint) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    empiricalBurnRisk W i t₁ ≤ empiricalBurnRisk W i t₂ := by
  rw [empiricalBurnRisk_def, empiricalBurnRisk_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hmono w hw.1 i t₁ t₂ ht hw.2⟩

/-- Runtime surveillance risk decay: sets burn risk $r_{it}$ to $0$ on grid cells $i$ currently
monitored/visited by drones while preserving $r_{it}$ on unvisited cells. -/
def surveillanceRiskDecay (r : GridPoint → ℕ → ℝ) (visited : Finset GridPoint)
    (i : GridPoint) (t : ℕ) : ℝ :=
  if i ∈ visited then 0 else r i t

/-- Definitional unfolding of `WildfireDetection.surveillanceRiskDecay`. -/
lemma surveillanceRiskDecay_def (r : GridPoint → ℕ → ℝ) (visited : Finset GridPoint)
    (i : GridPoint) (t : ℕ) :
    surveillanceRiskDecay r visited i t = if i ∈ visited then 0 else r i t := rfl

/-- On any visited cell $i \in \mathrm{visited}$, `WildfireDetection.surveillanceRiskDecay` is
$0$. -/
@[simp, grind =] lemma surveillanceRiskDecay_of_mem (r : GridPoint → ℕ → ℝ)
    {visited : Finset GridPoint} {i : GridPoint} (hi : i ∈ visited) (t : ℕ) :
    surveillanceRiskDecay r visited i t = 0 := by
  simp [surveillanceRiskDecay_def, hi]

/-- On any unvisited cell $i \notin \mathrm{visited}$, `WildfireDetection.surveillanceRiskDecay`
equals $r_{it}$. -/
@[simp, grind =] lemma surveillanceRiskDecay_of_notMem (r : GridPoint → ℕ → ℝ)
    {visited : Finset GridPoint} {i : GridPoint} (hi : i ∉ visited) (t : ℕ) :
    surveillanceRiskDecay r visited i t = r i t := by
  simp [surveillanceRiskDecay_def, hi]

/-- With no visited cells, `WildfireDetection.surveillanceRiskDecay` leaves the risk unchanged. -/
@[grind =] lemma surveillanceRiskDecay_empty (r : GridPoint → ℕ → ℝ) (i : GridPoint)
    (t : ℕ) : surveillanceRiskDecay r ∅ i t = r i t := by simp

/-- For nonnegative risk $0 \le r_{it}$, runtime surveillance decay never increases risk. -/
theorem surveillanceRiskDecay_le {r : GridPoint → ℕ → ℝ} (visited : Finset GridPoint)
    {i : GridPoint} {t : ℕ} (hr : 0 ≤ r i t) :
    surveillanceRiskDecay r visited i t ≤ r i t := by
  by_cases hi : i ∈ visited <;> simp [hi, hr]

/-- Runtime surveillance decay preserves nonnegativity of risk maps. -/
lemma surveillanceRiskDecay_nonneg {r : GridPoint → ℕ → ℝ} (visited : Finset GridPoint)
    {i : GridPoint} {t : ℕ} (hr : 0 ≤ r i t) :
    0 ≤ surveillanceRiskDecay r visited i t := by
  by_cases hi : i ∈ visited <;> simp [hi, hr]

/-- Runtime surveillance decay preserves probability bounds $r_{it} \in [0, 1]$. -/
theorem surveillanceRiskDecay_mem_Icc {r : GridPoint → ℕ → ℝ} (visited : Finset GridPoint)
    {i : GridPoint} {t : ℕ} (hr0 : 0 ≤ r i t) (hr1 : r i t ≤ 1) :
    0 ≤ surveillanceRiskDecay r visited i t ∧ surveillanceRiskDecay r visited i t ≤ 1 :=
  ⟨surveillanceRiskDecay_nonneg visited hr0, (surveillanceRiskDecay_le visited hr0).trans hr1⟩

/-- Enlarging the set of visited cells decreases or preserves nonnegative risk. -/
lemma surveillanceRiskDecay_anti_visited {r : GridPoint → ℕ → ℝ}
    {visited₁ visited₂ : Finset GridPoint} (hsub : visited₁ ⊆ visited₂) {i : GridPoint} {t : ℕ}
    (hr : 0 ≤ r i t) :
    surveillanceRiskDecay r visited₂ i t ≤ surveillanceRiskDecay r visited₁ i t := by
  by_cases hi₁ : i ∈ visited₁
  · simp [hi₁, hsub hi₁]
  · by_cases hi₂ : i ∈ visited₂ <;> simp [hi₁, hi₂, hr]

end DetectionAndRiskMaps

section BenchmarkParametersAndResolution

/-- The $30 \times 30$ benchmark integer rectangle $[0, 29]^2 \subseteq \mathbb{Z}^2$. -/
def table5GridRect : Combinatorics.Grid.GenIntRect 2 where
  lower := fun _ ↦ 0
  upper := fun _ ↦ 29
  le := fun _ ↦ by omega

/-- Definitional unfolding of `WildfireDetection.table5GridRect`. -/
lemma table5GridRect_def :
    table5GridRect =
      { lower := fun _ ↦ 0, upper := fun _ ↦ 29, le := fun _ ↦ by omega } := rfl

/-- Lower corner coordinates of `WildfireDetection.table5GridRect`. -/
@[simp, grind =] lemma table5GridRect_lower (k : Fin 2) : table5GridRect.lower k = 0 := rfl

/-- Upper corner coordinates of `WildfireDetection.table5GridRect`. -/
@[simp, grind =] lemma table5GridRect_upper (k : Fin 2) : table5GridRect.upper k = 29 := rfl

/-- Each coordinate side of `WildfireDetection.table5GridRect` contains $30$ integer points. -/
@[simp, grind =] lemma table5GridRect_sideCard (k : Fin 2) : table5GridRect.sideCard k = 30 := by
  rw [Combinatorics.Grid.GenIntRect.sideCard_def, table5GridRect_upper, table5GridRect_lower]
  decide

/-- `WildfireDetection.table5GridRect` is nondegenerate ($0 < 29$ in both coordinates). -/
lemma isNondegen_table5GridRect : table5GridRect.IsNondegen := by
  rw [Combinatorics.Grid.GenIntRect.isNondegen_iff]; intro k; simp

/-- The $30 \times 30$ benchmark rectangle `WildfireDetection.table5GridRect` contains $900$ grid
points. -/
theorem card_table5GridRect_toFinset : table5GridRect.toFinset.card = 900 := by
  rw [Combinatorics.Grid.GenIntRect.card_toFinset, Fin.prod_univ_two, table5GridRect_sideCard,
    table5GridRect_sideCard]
  norm_num

/-- Standardized experimental benchmark layout over $[0, 29] \times [0, 29]$ with $n_g = 8$,
$n_c = 2$, $n_d = 2$, $\rho_c = 10$, $\rho_g = 1$, $\rho_{cg} = 10$, $B_{\max} = 1$,
$R = 50000$, $H = 10$, and $T_{\mathrm{reev}} = 5$. -/
def table5Layout : GridLayout where
  rect := table5GridRect
  sensorCells := table5GridRect.toFinset
  chargerCells := table5GridRect.toFinset
  droneCells := table5GridRect.toFinset
  sensorCells_subset := Finset.Subset.refl _
  chargerCells_subset := Finset.Subset.refl _
  droneCells_subset := Finset.Subset.refl _
  maxSensors := 8
  maxChargers := 2
  maxDronesPerCharger := 2
  chargerExclRadius := 10
  sensorExclRadius := 1
  crossExclRadius := 10
  maxBattery := 1
  commRange := 50000
  horizon := 10
  reevalStep := 5

lemma table5Layout_def :
    table5Layout =
      { rect := table5GridRect, sensorCells := table5GridRect.toFinset
        chargerCells := table5GridRect.toFinset, droneCells := table5GridRect.toFinset
        sensorCells_subset := Finset.Subset.refl _, chargerCells_subset := Finset.Subset.refl _
        droneCells_subset := Finset.Subset.refl _, maxSensors := 8, maxChargers := 2
        maxDronesPerCharger := 2, chargerExclRadius := 10, sensorExclRadius := 1
        crossExclRadius := 10, maxBattery := 1, commRange := 50000, horizon := 10
        reevalStep := 5 } := rfl

@[simp, grind =] lemma table5Layout_rect : table5Layout.rect = table5GridRect := rfl
@[simp, grind =]
lemma table5Layout_sensorCells : table5Layout.sensorCells = table5GridRect.toFinset := rfl
@[simp, grind =]
lemma table5Layout_chargerCells : table5Layout.chargerCells = table5GridRect.toFinset := rfl
@[simp, grind =]
lemma table5Layout_droneCells : table5Layout.droneCells = table5GridRect.toFinset := rfl
@[simp, grind =] lemma table5Layout_maxSensors : table5Layout.maxSensors = 8 := rfl
@[simp, grind =] lemma table5Layout_maxChargers : table5Layout.maxChargers = 2 := rfl
@[simp, grind =]
lemma table5Layout_maxDronesPerCharger : table5Layout.maxDronesPerCharger = 2 := rfl
@[simp, grind =] lemma table5Layout_chargerExclRadius : table5Layout.chargerExclRadius = 10 := rfl
@[simp, grind =] lemma table5Layout_sensorExclRadius : table5Layout.sensorExclRadius = 1 := rfl
@[simp, grind =] lemma table5Layout_crossExclRadius : table5Layout.crossExclRadius = 10 := rfl
@[simp, grind =] lemma table5Layout_maxBattery : table5Layout.maxBattery = 1 := rfl
@[simp, grind =] lemma table5Layout_commRange : table5Layout.commRange = 50000 := rfl
@[simp, grind =] lemma table5Layout_horizon : table5Layout.horizon = 10 := rfl
@[simp, grind =] lemma table5Layout_reevalStep : table5Layout.reevalStep = 5 := rfl

/-- In `WildfireDetection.table5Layout`, $T_{\mathrm{reev}} = 5 \le 10 = H$. -/
lemma table5Layout_reevalStep_le_horizon : table5Layout.reevalStep ≤ table5Layout.horizon := by
  decide

private def sampleSensorSet : Finset GridPoint :=
  (Finset.range 8).image (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11)

private def sampleChargerSet : Finset GridPoint :=
  {mkGridPoint 0 0, mkGridPoint 29 29}

private def samplePlacement : SensorChargerPlacement where
  sensor i := if i ∈ sampleSensorSet then 1 else 0
  charger i := if i ∈ sampleChargerSet then 1 else 0

private lemma sampleSensorSet_subset : sampleSensorSet ⊆ table5GridRect.toFinset := by
  intro i hi
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
  rw [Finset.mem_range] at hm
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset]
  intro k
  fin_cases k
  · simp; omega
  · simp

private lemma sampleChargerSet_subset : sampleChargerSet ⊆ table5GridRect.toFinset := by
  intro i hi
  simp only [sampleChargerSet, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset]
  rcases hi with rfl | rfl <;> (intro k; fin_cases k <;> simp)

private lemma sampleCharger_sensor_sep {c s : GridPoint} (hc : c ∈ sampleChargerSet)
    (hs : s ∈ sampleSensorSet) : 11 ≤ Combinatorics.Grid.intLInfDist c s := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.mem_range] at hm
  simp only [sampleChargerSet, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · rw [intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero, mkGridPoint_one,
      mkGridPoint_one]
    exact le_trans (by decide : 11 ≤ (0 - (11 : ℤ)).natAbs) (le_max_right _ _)
  · rw [intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero, mkGridPoint_one,
      mkGridPoint_one]
    exact le_trans (by omega : 11 ≤ (29 - 2 * (m : ℤ)).natAbs) (le_max_left _ _)

private lemma exists_samplePlacement_on {Ig Ic : Finset GridPoint}
    (hS : sampleSensorSet ⊆ Ig) (hC : sampleChargerSet ⊆ Ic) :
    ∃ P : SensorChargerPlacement,
      IsBinaryPlacement P ∧
      (placedSensors Ig P).card = 8 ∧
      (placedChargers Ic P).card = 2 ∧
      (∀ i ∈ Ig ∩ Ic, P.sensor i + P.charger i ≤ 1) ∧
      (∀ p ∈ sensorExclPairs Ig 1, P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs Ic 10, P.charger p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs Ic Ig 10, P.charger p.1 + P.sensor p.2 ≤ 1) := by
  have hpS : placedSensors Ig samplePlacement = sampleSensorSet := by
    ext i; simp only [mem_placedSensors, samplePlacement]
    refine ⟨fun ⟨_, hi⟩ ↦ ?_, fun hi ↦ ⟨hS hi, by simp [hi]⟩⟩
    split_ifs at hi with h; exact h
  have hpC : placedChargers Ic samplePlacement = sampleChargerSet := by
    ext i; simp only [mem_placedChargers, samplePlacement]
    refine ⟨fun ⟨_, hi⟩ ↦ ?_, fun hi ↦ ⟨hC hi, by simp [hi]⟩⟩
    split_ifs at hi with h; exact h
  refine ⟨samplePlacement, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBinaryPlacement_iff]
    exact ⟨fun i ↦ by simp only [samplePlacement]; split_ifs <;> simp,
      fun i ↦ by simp only [samplePlacement]; split_ifs <;> simp⟩
  · rw [hpS, sampleSensorSet]
    have hinj : Function.Injective (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11) := fun m₁ m₂ h ↦ by
      have h0 := (mkGridPoint_inj.mp h).1; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · rw [hpC, sampleChargerSet, Finset.card_pair]; simp [mkGridPoint_inj]
  · intro i _
    simp only [samplePlacement]
    split_ifs with hiS hiC
    · have h11 := sampleCharger_sensor_sep hiC hiS
      rw [Combinatorics.Grid.intLInfDist_self] at h11; omega
    · omega
    · omega
    · omega
  · rintro ⟨i, j⟩ hp
    rw [mem_sensorExclPairs] at hp
    obtain ⟨_, _, hne, hdist⟩ := hp
    dsimp only at hne hdist ⊢
    simp only [samplePlacement]
    split_ifs with hi hj
    · obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hj
      have hmne : m₁ ≠ m₂ := fun h ↦ hne (congr_arg (fun m : ℕ ↦ mkGridPoint (2 * (m : ℤ)) 11) h)
      rw [intLInfDist_two_eq_max, mkGridPoint_zero, mkGridPoint_zero, mkGridPoint_one,
        mkGridPoint_one] at hdist
      omega
    · omega
    · omega
    · omega
  · rintro ⟨i, j⟩ hp
    rw [mem_chargerExclPairs] at hp
    obtain ⟨_, _, hne, hdist⟩ := hp
    dsimp only at hne hdist ⊢
    simp only [samplePlacement]
    split_ifs with hi hj
    · simp only [sampleChargerSet, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hne rfl).elim
      · rw [intLInfDist_two_eq_max] at hdist; simp at hdist
      · rw [intLInfDist_two_eq_max] at hdist; simp at hdist
      · exact (hne rfl).elim
    · omega
    · omega
    · omega
  · rintro ⟨i, j⟩ hp
    rw [mem_crossExclPairs] at hp
    obtain ⟨_, _, _, hdist⟩ := hp
    dsimp only at hdist ⊢
    simp only [samplePlacement]
    split_ifs with hi hj
    · have h11 := sampleCharger_sensor_sep hi hj; omega
    · omega
    · omega
    · omega

/-- Non-vacuity of `WildfireDetection.table5Layout`: there exists a binary placement achieving full
sensor capacity ($8$ sensors) and full charger capacity ($2$ stations) while satisfying mutual
exclusivity and all three spatial exclusion constraints ($\rho_c = 10, \rho_g = 1,
\rho_{cg} = 10$). -/
theorem exists_full_feasible_placement_table5Layout :
    ∃ P : SensorChargerPlacement,
      IsBinaryPlacement P ∧
      (placedSensors table5Layout.sensorCells P).card = table5Layout.maxSensors ∧
      (placedChargers table5Layout.chargerCells P).card = table5Layout.maxChargers ∧
      (∀ i ∈ table5Layout.sensorCells ∩ table5Layout.chargerCells, P.sensor i + P.charger i ≤ 1) ∧
      (∀ p ∈ sensorExclPairs table5Layout.sensorCells table5Layout.sensorExclRadius,
        P.sensor p.1 + P.sensor p.2 ≤ 1) ∧
      (∀ p ∈ chargerExclPairs table5Layout.chargerCells table5Layout.chargerExclRadius,
        P.charger p.1 + P.charger p.2 ≤ 1) ∧
      (∀ p ∈ crossExclPairs table5Layout.chargerCells table5Layout.sensorCells
          table5Layout.crossExclRadius,
        P.charger p.1 + P.sensor p.2 ≤ 1) :=
  exists_samplePlacement_on sampleSensorSet_subset sampleChargerSet_subset

/-- Effective drone scanning speed $600\text{ m/min}$ used in the benchmark experiments. -/
def table5DroneSpeedMetersPerMin : ℕ := 600

/-- Definitional unfolding of `WildfireDetection.table5DroneSpeedMetersPerMin`. -/
lemma table5DroneSpeedMetersPerMin_def : table5DroneSpeedMetersPerMin = 600 := rfl

/-- Drone sensing coverage radius $300\text{ m}$ used in the benchmark experiments. -/
def table5CoverageRadiusMeters : ℕ := 300

/-- Definitional unfolding of `WildfireDetection.table5CoverageRadiusMeters`. -/
lemma table5CoverageRadiusMeters_def : table5CoverageRadiusMeters = 300 := rfl

/-- Physical grid cell resolution $30\text{ m}$ of the wildfire dataset and static risk map. -/
def table5CellSizeMeters : ℕ := 30

/-- Definitional unfolding of `WildfireDetection.table5CellSizeMeters`. -/
lemma table5CellSizeMeters_def : table5CellSizeMeters = 30 := rfl

/-- Raw cruising speed $24\text{ m/s}$ of the Mugin EV350 autonomous VTOL platform. -/
def muginEV350CruiseSpeedMps : ℕ := 24

/-- Definitional unfolding of `WildfireDetection.muginEV350CruiseSpeedMps`. -/
lemma muginEV350CruiseSpeedMps_def : muginEV350CruiseSpeedMps = 24 := rfl

/-- Maximum flight endurance $120\text{ min}$ of the Mugin EV350 platform. -/
def muginEV350MaxFlightMinutes : ℕ := 120

/-- Definitional unfolding of `WildfireDetection.muginEV350MaxFlightMinutes`. -/
lemma muginEV350MaxFlightMinutes_def : muginEV350MaxFlightMinutes = 120 := rfl

/-- Maximum flight range $130000\text{ m}$ ($130\text{ km}$) of the Mugin EV350 platform. -/
def muginEV350MaxRangeMeters : ℕ := 130000

/-- Definitional unfolding of `WildfireDetection.muginEV350MaxRangeMeters`. -/
lemma muginEV350MaxRangeMeters_def : muginEV350MaxRangeMeters = 130000 := rfl

/-- Maximum transmission range $80000\text{ m}$ ($80\text{ km}$) of the Mugin EV350 platform. -/
def muginEV350MaxCommRangeMeters : ℕ := 80000

/-- Definitional unfolding of `WildfireDetection.muginEV350MaxCommRangeMeters`. -/
lemma muginEV350MaxCommRangeMeters_def : muginEV350MaxCommRangeMeters = 80000 := rfl

/-- Operational spatial cell diameter $2 r_{\mathrm{cov}}$ spanned by a drone with sensing radius
`coverageRadiusMeters`. -/
def operationalCellDiameter (coverageRadiusMeters : ℕ) : ℕ := 2 * coverageRadiusMeters

/-- Definitional unfolding of `WildfireDetection.operationalCellDiameter`. -/
lemma operationalCellDiameter_def (coverageRadiusMeters : ℕ) :
    operationalCellDiameter coverageRadiusMeters = 2 * coverageRadiusMeters := rfl

/-- Evaluation of `WildfireDetection.operationalCellDiameter` at $300\text{ m}$ gives
$600\text{ m}$. -/
@[simp, grind =] lemma operationalCellDiameter_table5 :
    operationalCellDiameter table5CoverageRadiusMeters = 600 := rfl

/-- Number of fine-resolution grid cells of width `cellSizeMeters` spanned by `radiusMeters`. -/
def cellsPerRadius (radiusMeters cellSizeMeters : ℕ) : ℕ := radiusMeters / cellSizeMeters

/-- Definitional unfolding of `WildfireDetection.cellsPerRadius`. -/
lemma cellsPerRadius_def (radiusMeters cellSizeMeters : ℕ) :
    cellsPerRadius radiusMeters cellSizeMeters = radiusMeters / cellSizeMeters := rfl

/-- Exact reconstruction of `radiusMeters` when `cellSizeMeters` divides `radiusMeters`. -/
lemma cellsPerRadius_mul_eq {radiusMeters cellSizeMeters : ℕ}
    (hdvd : cellSizeMeters ∣ radiusMeters) :
    cellsPerRadius radiusMeters cellSizeMeters * cellSizeMeters = radiusMeters :=
  Nat.div_mul_cancel hdvd

/-- Positivity characterization for `WildfireDetection.cellsPerRadius` when `0 < cellSizeMeters`. -/
lemma cellsPerRadius_pos_iff {radiusMeters cellSizeMeters : ℕ} (hcell : 0 < cellSizeMeters) :
    0 < cellsPerRadius radiusMeters cellSizeMeters ↔ cellSizeMeters ≤ radiusMeters := by
  rw [cellsPerRadius_def, Nat.div_pos_iff, and_iff_right hcell]

/-- A $300\text{ m}$ sensing radius spans exactly $10$ fine-resolution $30\text{ m}$ cells. -/
@[simp, grind =] theorem cellsPerRadius_table5 :
    cellsPerRadius table5CoverageRadiusMeters table5CellSizeMeters = 10 := rfl

/-- Physical distance in meters traversed at effective scan speed `speedMetersPerMin` over
`stepMinutes` minutes. -/
def distancePerStepMeters (speedMetersPerMin stepMinutes : ℕ) : ℕ := speedMetersPerMin * stepMinutes

/-- Definitional unfolding of `WildfireDetection.distancePerStepMeters`. -/
lemma distancePerStepMeters_def (speedMetersPerMin stepMinutes : ℕ) :
    distancePerStepMeters speedMetersPerMin stepMinutes = speedMetersPerMin * stepMinutes := rfl

/-- Number of operational routing cells of size `opCellMeters` traversed at effective speed
`speedMetersPerMin` during `intervalMinutes` minutes. -/
def operationalStepsPerInterval (speedMetersPerMin intervalMinutes opCellMeters : ℕ) : ℕ :=
  distancePerStepMeters speedMetersPerMin intervalMinutes / opCellMeters

/-- Definitional unfolding of `WildfireDetection.operationalStepsPerInterval`. -/
lemma operationalStepsPerInterval_def (speedMetersPerMin intervalMinutes opCellMeters : ℕ) :
    operationalStepsPerInterval speedMetersPerMin intervalMinutes opCellMeters =
      distancePerStepMeters speedMetersPerMin intervalMinutes / opCellMeters := rfl

/-- Exact reconstruction of traversed distance when `opCellMeters` divides total distance. -/
lemma operationalStepsPerInterval_mul_eq {speedMetersPerMin intervalMinutes opCellMeters : ℕ}
    (hdvd : opCellMeters ∣ distancePerStepMeters speedMetersPerMin intervalMinutes) :
    operationalStepsPerInterval speedMetersPerMin intervalMinutes opCellMeters * opCellMeters =
      distancePerStepMeters speedMetersPerMin intervalMinutes :=
  Nat.div_mul_cancel hdvd

/-- Single-hop rescaling identity: at $600\text{ m/min}$ effective speed and $300\text{ m}$
coverage radius ($600\text{ m}$ operational cell diameter), a drone traverses $1$ operational cell
per minute and $60$ operational cells ($36000\text{ m}$) per $60$-minute simulation hour. -/
theorem operationalStepsPerInterval_table5 :
    operationalStepsPerInterval table5DroneSpeedMetersPerMin 1
        (operationalCellDiameter table5CoverageRadiusMeters) = 1 ∧
      operationalStepsPerInterval table5DroneSpeedMetersPerMin 60
        (operationalCellDiameter table5CoverageRadiusMeters) = 60 ∧
      distancePerStepMeters table5DroneSpeedMetersPerMin 60 = 36000 :=
  ⟨rfl, rfl, rfl⟩

/-- Converts speed in meters per second ($\text{m/s}$) to meters per minute ($\text{m/min}$). -/
def speedMpsToMetersPerMin (speedMps : ℕ) : ℕ := 60 * speedMps

/-- Definitional unfolding of `WildfireDetection.speedMpsToMetersPerMin`. -/
lemma speedMpsToMetersPerMin_def (speedMps : ℕ) :
    speedMpsToMetersPerMin speedMps = 60 * speedMps := rfl

/-- Hardware consistency bounds comparing the benchmark operational parameters against the Mugin
EV350 platform specifications ($600\text{ m/min} < 1440\text{ m/min}$ raw cruising speed,
$50000\text{ m} \le 80000\text{ m}$ communication range, and $36000\text{ m} \le 130000\text{ m}$
hourly range). -/
theorem table5_within_muginEV350_envelope :
    speedMpsToMetersPerMin muginEV350CruiseSpeedMps = 1440 ∧
      table5DroneSpeedMetersPerMin < speedMpsToMetersPerMin muginEV350CruiseSpeedMps ∧
      table5Layout.commRange ≤ muginEV350MaxCommRangeMeters ∧
      distancePerStepMeters table5DroneSpeedMetersPerMin 60 ≤ muginEV350MaxRangeMeters := by
  decide

end BenchmarkParametersAndResolution

end Papers.arxiv_2609_11829
