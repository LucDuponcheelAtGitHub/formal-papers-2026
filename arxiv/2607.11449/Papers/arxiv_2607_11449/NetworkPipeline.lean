module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "Robust sensor
   coverage in the presence of spatial obstacles and exclusion zones", arXiv:2607.11449v3,
   https://arxiv.org/abs/2607.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11449.AlgorithmsAndScheduling
public import Papers.arxiv_2607_11449.CameraAndObstacleGeometry
public import Papers.arxiv_2607_11449.RobustFeasibilityModel

/-!
# Integrated PTZ Obstacle-Aware Robust Coverage Pipeline

End-to-end integration of the three components formalized for Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`arXiv:2607.11449v3`, `main.tex`), under standard Lean axioms:

- **PTZ clipped footprint (`ptzClippedFootprint`)**: connects `PTZCamera` range and
  horizontal field-of-view parameters to `clippedSensingRegion` and `sensingRegion2D`, proving
  exact planar Lebesgue area bounds (`ptzClippedFootprint_area_le`) and exact area subtraction
  under `cuboidGroundShadow` (`ptzClippedFootprint_cuboid_area`).
- **End-to-end robust pipeline (`robustPTZPipeline_invariants`)**: combines RRF-shifted
  positions `robustLocation` inside `closedUncertaintySet2D`, PTZ obstacle-clipped footprints, and
  sequential `ragcSweep -> ratcSweep -> ratsSchedule` (`ratsScheduleK` for general `k`), proving
  uncertainty containment, RAGC grid monotonicity, RATC target monotonicity, exact $1$-coverage
  (resp. $k$-coverage) preservation, and active-sensor reduction.
- **Concrete intended-domain deployment (`samplePTZCuboidPipeline_witness`)**:
  instantiates `PTZCamera.samplePTZCamera`, `CuboidObstacle` (`sampleCuboidInFOV`),
  `eucProdClosedBall`, `robustLocation`, `ptzClippedFootprint`, `ragcSweep`, `ratcSweep`, and
  `ratsSchedule` jointly on a three-sensor planar deployment (`pipelineCov`) with an explicit 3D
  cuboid shadow strictly inside sensor `0`'s PTZ sector (`area = 21`, occluding `(15, 1)`),
  positive RRF margin (`1 / 8 ≤ ρ`), strict RAGC/RATC improvements (`0 < 4` and `1 < 2`), and
  active sensor reduction (`3` to `2`).

## Main declarations

- `Papers.arxiv_2607_11449.ptzClippedFootprint`, `Papers.arxiv_2607_11449.ptzClippedFootprint_def`,
  `mem_ptzClippedFootprint_iff`, `ptzClippedFootprint_area_le`,
  `Papers.arxiv_2607_11449.ptzClippedFootprint_cuboid_area`.
- `robustPTZPipeline_invariants`, `robustPTZPipelineK_invariants`.
- `sampleCuboidInFOV`, `sampleCuboidInFOV_isPhysical`,
  `pipelineNomSensors`, `pipelineCov`, `pipelineGrid`,
  `pipelineTargets`, `pipelineRoiA`, `pipelineRoiB`,
  `Papers.arxiv_2607_11449.samplePTZCuboidPipeline_witness`.

## Source correspondence

Integrates Sections 2.1–2.2, 3.1–3.4, and 4.1–4.5 of `main.tex`
(`arXiv:2607.11449v3`).
-/

public section

open EuclideanGeometry MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2607_11449

/-! ### 1. PTZ Clipped Sensor Footprint -/

/-- Effective 2D ground sensing footprint of a `PTZCamera` positioned at `s` with orientation
`o`, clipped by occluded regions `occluded` and exclusion zones `excl`. -/
@[expose] noncomputable def ptzClippedFootprint (cam : PTZCamera) (s : EuclideanSpace ℝ (Fin 2))
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) (o : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  clippedSensingRegion s cam.minRange cam.maxRange o cam.horizFOV occluded excl

/-- Definitional unfolding of `Papers.arxiv_2607_11449.ptzClippedFootprint`. -/
lemma ptzClippedFootprint_def (cam : PTZCamera) (s : EuclideanSpace ℝ (Fin 2))
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) (o : ℝ) :
    ptzClippedFootprint cam s occluded excl o =
      clippedSensingRegion s cam.minRange cam.maxRange o cam.horizFOV occluded excl :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_11449.ptzClippedFootprint`. -/
@[grind =]
lemma mem_ptzClippedFootprint_iff {cam : PTZCamera} {s p : EuclideanSpace ℝ (Fin 2)}
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} {o : ℝ} :
    p ∈ ptzClippedFootprint cam s occluded excl o ↔
      p ∈ sensingRegion2D s cam.minRange cam.maxRange o cam.horizFOV ∧
        p ∉ occluded ∧ p ∉ excl := by
  rw [ptzClippedFootprint_def, mem_clippedSensingRegion_iff, sensingRegion2D_def]

/-- Upper area bound for `ptzClippedFootprint` of a physical PTZ camera satisfying
`cam.minRange ≤ cam.maxRange`. -/
theorem ptzClippedFootprint_area_le {cam : PTZCamera} (hcam : cam.IsPhysical)
    (hrR : cam.minRange ≤ cam.maxRange) (s : EuclideanSpace ℝ (Fin 2))
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) (o : ℝ) :
    volume.real (ptzClippedFootprint cam s occluded excl o) ≤
      cam.horizFOV / 2 * (cam.maxRange ^ 2 - cam.minRange ^ 2) := by
  have hmin_nn : 0 ≤ cam.minRange := by
    rw [PTZCamera.minRange_def]
    linarith [((PTZCamera.isPhysical_iff cam).mp hcam).1]
  have hfov := cam.horizFOV_mem_Ioo hcam
  exact measureReal_clippedSensingRegion_le s hmin_nn hrR hfov.1.le
    (hfov.2.le.trans (by linarith [Real.pi_pos])) occluded excl

/-- Exact visible area of `ptzClippedFootprint` when a physical 3D cuboid's ground shadow lies
inside the nominal PTZ sensing sector. -/
theorem ptzClippedFootprint_cuboid_area {cam : PTZCamera} (hcam : cam.IsPhysical)
    (hrR : cam.minRange ≤ cam.maxRange) (s : EuclideanSpace ℝ (Fin 2)) (o : ℝ)
    {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical) (hh : obs.height < h)
    (hsub : cuboidGroundShadow obs h ⊆ sensingRegion2D s cam.minRange cam.maxRange o cam.horizFOV) :
    volume.real (ptzClippedFootprint cam s (cuboidGroundShadow obs h) ∅ o) =
      cam.horizFOV / 2 * (cam.maxRange ^ 2 - cam.minRange ^ 2) -
        obs.height * (2 * h - obs.height) *
          (obs.lenX * obs.offsetY + obs.lenY * obs.offsetX + 2 * obs.lenX * obs.lenY) /
          (2 * (h - obs.height) ^ 2) := by
  have hmin_nn : 0 ≤ cam.minRange := by
    rw [PTZCamera.minRange_def]
    linarith [((PTZCamera.isPhysical_iff cam).mp hcam).1]
  have hfov := cam.horizFOV_mem_Ioo hcam
  rw [ptzClippedFootprint_def]
  exact measureReal_clippedSensingRegion_cuboid s hmin_nn hrR hfov.1.le
    (hfov.2.le.trans (by linarith [Real.pi_pos])) hobs hh
    (by simpa [sensingRegion2D_def] using hsub)

/-! ### 2. Unified RRF + Clipped PTZ + RAGC/RATC/RATS Pipeline Theorems -/

/-- **Unified end-to-end pipeline invariants ($1$-coverage)**: given nominal positions `s₀`,
perturbation directions `u`, uncertainty radii `ρ ≤ α`, PTZ cameras `cams`, obstacle/exclusion
sets `occl`/`excl`, initial orientations `o₀`, grid `grid`, targets `targets`, and candidate angles
`cands`, deploying sensors at `robustLocation` and executing `ragcSweep -> ratcSweep ->
ratsSchedule` satisfies:
1. every robust sensor location lies in `closedUncertaintySet2D (s₀ i) (α i)`;
2. `ragcSweep` never decreases `gridCovObjective`;
3. `ratcSweep` never decreases `coveredTargetsCount`;
4. whenever all targets are initially covered after `ratcSweep`, `ratsSchedule` preserves exact
   $1$-target coverage while never increasing `activeSensorCount`. -/
theorem robustPTZPipeline_invariants {m t : ℕ}
    (s₀ u : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ α : Fin m → ℝ)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hρα : ∀ i, ρ i ≤ α i)
    (cams : Fin m → PTZCamera)
    (occl excl : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (o₀ : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (cands : List ℝ) :
    (let sρ := fun i ↦ robustLocation (s₀ i) (u i) (ρ i)
    let cov := fun i θ ↦ ptzClippedFootprint (cams i) (sρ i) (occl i) (excl i) θ
    let o₁ := ragcSweep (fun _ ↦ true) cov o₀ grid cands
    let o₂ := ratcSweep (fun _ ↦ true) cov targets o₁ cands
    let G := targetCovMatrix cov targets o₂
    let z := ratsSchedule G (fun _ ↦ true)
    (∀ i, sρ i ∈ closedUncertaintySet2D (s₀ i) (α i)) ∧
      gridCovObjective (fun _ ↦ true) cov o₀ grid ≤
        gridCovObjective (fun _ ↦ true) cov o₁ grid ∧
      coveredTargetsCount (fun _ ↦ true) cov targets o₁ ≤
        coveredTargetsCount (fun _ ↦ true) cov targets o₂ ∧
      activeSensorCount z ≤ m ∧
      (IsKTargetCovered G 1 → IsActiveKTargetCovered G z 1)) := by
  intro sρ cov o₁ o₂ G z
  refine ⟨fun i ↦ robustLocation_mem_closedUncertaintySet2D (hρ_nn i) (hρα i),
    gridCovObjective_le_ragcSweep _ cov o₀ grid cands,
    coveredTargetsCount_le_ratcSweep _ cov targets o₁ cands,
    (activeSensorCount_ratsSchedule_le G _).trans (activeSensorCount_le _), ?_⟩
  intro h1
  exact ratsSchedule_preserves_oneCoverage (targetCovMatrix_zero_or_one cov targets o₂)
    ((isActiveKTargetCovered_const_true_iff G 1).mpr h1)

/-- **Unified end-to-end pipeline invariants ($k$-coverage)**: replaces `ratsSchedule` by the
$k$-backup threshold scheduler `ratsScheduleK` to preserve `IsActiveKTargetCovered G z k` for
every multiplicity threshold `k`. -/
theorem robustPTZPipelineK_invariants {m t : ℕ} (k : ℕ)
    (s₀ u : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ α : Fin m → ℝ)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hρα : ∀ i, ρ i ≤ α i)
    (cams : Fin m → PTZCamera)
    (occl excl : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (o₀ : Fin m → ℝ) (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (targets : Fin t → EuclideanSpace ℝ (Fin 2)) (cands : List ℝ) :
    (let sρ := fun i ↦ robustLocation (s₀ i) (u i) (ρ i)
    let cov := fun i θ ↦ ptzClippedFootprint (cams i) (sρ i) (occl i) (excl i) θ
    let o₁ := ragcSweep (fun _ ↦ true) cov o₀ grid cands
    let o₂ := ratcSweep (fun _ ↦ true) cov targets o₁ cands
    let G := targetCovMatrix cov targets o₂
    let z := ratsScheduleK G k (fun _ ↦ true)
    (∀ i, sρ i ∈ closedUncertaintySet2D (s₀ i) (α i)) ∧
      gridCovObjective (fun _ ↦ true) cov o₀ grid ≤
        gridCovObjective (fun _ ↦ true) cov o₁ grid ∧
      coveredTargetsCount (fun _ ↦ true) cov targets o₁ ≤
        coveredTargetsCount (fun _ ↦ true) cov targets o₂ ∧
      activeSensorCount z ≤ m ∧
      (IsKTargetCovered G k → IsActiveKTargetCovered G z k)) := by
  intro sρ cov o₁ o₂ G z
  refine ⟨fun i ↦ robustLocation_mem_closedUncertaintySet2D (hρ_nn i) (hρα i),
    gridCovObjective_le_ragcSweep _ cov o₀ grid cands,
    coveredTargetsCount_le_ratcSweep _ cov targets o₁ cands,
    (activeSensorCount_ratsScheduleK_le G k _).trans (activeSensorCount_le _), ?_⟩
  intro hk
  exact ratsScheduleK_preserves_kCoverage G k ((isActiveKTargetCovered_const_true_iff G k).mpr hk)

/-! ### 3. Concrete PTZ + Cuboid + RRF + RAGC/RATC/RATS Deployment Witness -/

/-- Concrete physical cuboid obstacle `[10, 12] × [0, 1] × [0, 2]` whose ground shadow from
pole height `h = 4` lies entirely within `[10, 24] × [0, 2]`. -/
def sampleCuboidInFOV : CuboidObstacle where
  offsetX := 10
  offsetY := 0
  lenX := 2
  lenY := 1
  height := 2

/-- `Papers.arxiv_2607_11449.sampleCuboidInFOV` satisfies `CuboidObstacle.IsPhysical`. -/
theorem sampleCuboidInFOV_isPhysical : sampleCuboidInFOV.IsPhysical := by
  simp [CuboidObstacle.isPhysical_iff, sampleCuboidInFOV]

/-- Nominal planar positions of the three PTZ sensors before RRF perturbation. -/
noncomputable def pipelineNomSensors : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint (-(1 / 8)) 0
  | 1 => planarPoint (200 - 1 / 8) 0
  | 2 => planarPoint (200 - 1 / 8) 170

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineNomSensors`. -/
theorem pipelineNomSensors_def : pipelineNomSensors = fun i : Fin 3 ↦ match i with
    | 0 => planarPoint (-(1 / 8)) 0
    | 1 => planarPoint (200 - 1 / 8) 0
    | 2 => planarPoint (200 - 1 / 8) 170 := by
  ext i k; fin_cases i <;> rfl

/-- Perturbation direction `unitDir 0` applied to the three PTZ sensors. -/
@[expose] noncomputable def pipelineShiftDir : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ unitDir 0

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineShiftDir`. -/
theorem pipelineShiftDir_def (i : Fin 3) : pipelineShiftDir i = unitDir 0 := rfl

/-- Obstacle-clipped PTZ footprint family at the RRF-shifted locations
`robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8)` with shadow from
`sampleCuboidInFOV` at pole height `h = 4`. -/
@[expose] noncomputable def pipelineCov (i : Fin 3) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ptzClippedFootprint PTZCamera.samplePTZCamera
    (robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8))
    (cuboidGroundShadow sampleCuboidInFOV 4) ∅ θ

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineCov`. -/
theorem pipelineCov_def (i : Fin 3) (θ : ℝ) :
    pipelineCov i θ = ptzClippedFootprint PTZCamera.samplePTZCamera
      (robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8))
      (cuboidGroundShadow sampleCuboidInFOV 4) ∅ θ := rfl

/-- Four-point monitoring grid in `EuclideanSpace ℝ (Fin 2)` for the integrated PTZ pipeline. -/
@[expose] noncomputable def pipelineGrid : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {planarPoint 8 0, planarPoint 30 0, planarPoint 200 100, planarPoint 200 162}

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineGrid`. -/
theorem pipelineGrid_def : pipelineGrid = by
    classical
    exact {planarPoint 8 0, planarPoint 30 0, planarPoint 200 100, planarPoint 200 162} := rfl

/-- Two monitoring targets in `EuclideanSpace ℝ (Fin 2)`: `(0, 10)` and `(200, 100)`. -/
def pipelineTargets : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint 0 10
  | 1 => planarPoint 200 100

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineTargets`. -/
theorem pipelineTargets_def : pipelineTargets = fun j : Fin 2 ↦ match j with
    | 0 => planarPoint 0 10
    | 1 => planarPoint 200 100 := by
  ext j k; fin_cases j <;> rfl

/-- ROI linear constraint matrix for RRF certification of the three PTZ sensors. -/
def pipelineRoiA : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarPoint (-1) 0 | 1 => planarPoint 1 0
  | 2 => planarPoint 0 (-1) | 3 => planarPoint 0 1

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineRoiA`. -/
theorem pipelineRoiA_def : pipelineRoiA = fun k : Fin 4 ↦ match k with
    | 0 => planarPoint (-1) 0 | 1 => planarPoint 1 0
    | 2 => planarPoint 0 (-1) | 3 => planarPoint 0 1 := by
  ext k i; fin_cases k <;> rfl

/-- ROI linear constraint right-hand sides for the box `-40 ≤ x ≤ 240`, `-40 ≤ y ≤ 210`. -/
def pipelineRoiB : Fin 4 → ℝ
  | 0 => 40 | 1 => 240 | 2 => 40 | 3 => 210

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineRoiB`. -/
theorem pipelineRoiB_def : pipelineRoiB = fun k : Fin 4 ↦ match k with
    | 0 => 40 | 1 => 240 | 2 => 40 | 3 => 210 := by
  ext k; fin_cases k <;> rfl

/-- Candidate orientations `[0, π / 2, π, 3 * π / 2]` for the integrated PTZ pipeline. -/
@[expose] noncomputable def pipelineCands : List ℝ := [0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineCands`. -/
theorem pipelineCands_def : pipelineCands = [0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] := rfl

/-- Initial sensor orientations pointing west (`π`) for the integrated PTZ pipeline. -/
@[expose] noncomputable def pipelineInitOrient : Fin 3 → ℝ := fun _ ↦ Real.pi

/-- Definitional unfolding of `Papers.arxiv_2607_11449.pipelineInitOrient`. -/
theorem pipelineInitOrient_def (i : Fin 3) : pipelineInitOrient i = Real.pi := rfl

private lemma cos_three_pi_div_two_pipe : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add]; simp

private lemma sin_three_pi_div_two_pipe : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp

private lemma samplePTZCamera_minRange_eq : PTZCamera.samplePTZCamera.minRange = 5 := by
  simp [PTZCamera.minRange_def]; norm_num

private lemma samplePTZCamera_maxRange_eq : PTZCamera.samplePTZCamera.maxRange = 160 := by
  simp [PTZCamera.maxRange_def]; norm_num

private lemma samplePTZCamera_cos_half_horizFOV :
    Real.cos (PTZCamera.samplePTZCamera.horizFOV / 2) = 10 / Real.sqrt 109 := by
  rw [PTZCamera.horizFOV_def, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan]
  simp only [PTZCamera.samplePTZCamera_sensorWidth, PTZCamera.samplePTZCamera_focalLength]
  have hsq : (1 : ℝ) + (6 / (2 * 10)) ^ 2 = 109 / 100 := by norm_num
  rw [hsq, Real.sqrt_div (by norm_num),
    show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

private lemma sampleCuboidInFOV_shadow_box {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cuboidGroundShadow sampleCuboidInFOV 4) :
    10 ≤ p 0 ∧ p 0 ≤ 24 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 := by
  rw [cuboidGroundShadow_eq_union_sdiff sampleCuboidInFOV_isPhysical
    (by simp [sampleCuboidInFOV]; norm_num)] at hp
  rcases hp with ⟨hpU, _⟩
  rcases hpU with hp1 | hp2
  · rw [mem_trapezoidO1_iff] at hp1
    simp only [sampleCuboidInFOV] at hp1
    have h0 : 12 ≤ p 0 ∧ p 0 ≤ 24 := ⟨by linarith [hp1.1.1], by linarith [hp1.1.2]⟩
    exact ⟨by linarith [h0.1], h0.2, by linarith [hp1.2.1], by linarith [hp1.2.2, h0.2]⟩
  · rw [mem_trapezoidO2_iff] at hp2
    simp only [sampleCuboidInFOV] at hp2
    have h1 : 1 ≤ p 1 ∧ p 1 ≤ 2 := ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
    exact ⟨by nlinarith [hp2.2.1, h1.1], by nlinarith [hp2.2.2, h1.2], by linarith [h1.1], h1.2⟩

private lemma sampleCuboidInFOV_shadow_subset :
    cuboidGroundShadow sampleCuboidInFOV 4 ⊆
      sensingRegion2D 0 PTZCamera.samplePTZCamera.minRange
        PTZCamera.samplePTZCamera.maxRange 0 PTZCamera.samplePTZCamera.horizFOV := by
  intro p hp
  have hbox := sampleCuboidInFOV_shadow_box hp
  have hdist_sq : dist p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [dist_sq_eq]; simp
  have hdist_lo : 5 ≤ dist p 0 := by
    have hsq : (5 : ℝ) ^ 2 ≤ dist p 0 ^ 2 := by rw [hdist_sq]; nlinarith [hbox.1, hbox.2.2.1]
    nlinarith [dist_nonneg (x := p) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hdist_hi : dist p 0 ≤ 160 := by
    have hsq : dist p 0 ^ 2 ≤ (160 : ℝ) ^ 2 := by
      rw [hdist_sq]; nlinarith [hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2]
    nlinarith [dist_nonneg (x := p) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hinner : ⟪unitDir 0, p - 0⟫_ℝ = p 0 := by
    rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [unitDir_apply_zero, unitDir_apply_one]
  have hang :
      ‖p - 0‖ * Real.cos (PTZCamera.samplePTZCamera.horizFOV / 2) ≤ ⟪unitDir 0, p - 0⟫_ℝ := by
    rw [samplePTZCamera_cos_half_horizFOV, hinner, ← dist_eq_norm]
    have h109_pos : (0 : ℝ) < Real.sqrt 109 := Real.sqrt_pos.mpr (by norm_num)
    rw [mul_div_assoc', div_le_iff₀ h109_pos]
    have hsq : (dist p 0 * 10) ^ 2 ≤ (p 0 * Real.sqrt 109) ^ 2 := by
      rw [mul_pow, mul_pow, hdist_sq, Real.sq_sqrt (by norm_num)]
      nlinarith [hbox.1, hbox.2.2.2]
    have hG10 : (0 : ℝ) ≤ dist p 0 * 10 := by positivity
    have hnn_rhs : 0 ≤ p 0 * Real.sqrt 109 := by nlinarith [hbox.1, h109_pos]
    nlinarith [hG10]
  rw [sensingRegion2D_def, mem_annularSector_iff, samplePTZCamera_minRange_eq,
    samplePTZCamera_maxRange_eq]
  exact ⟨hdist_lo, hdist_hi, hang⟩

private lemma add_smul_unitDir_mem_samplePTZSector_iff {s : EuclideanSpace ℝ (Fin 2)}
    {d φ θ : ℝ} (hd : 0 < d) (h5 : 5 ≤ d) (h160 : d ≤ 160)
    (hφ : φ = 0 ∨ φ = Real.pi / 2 ∨ φ = Real.pi ∨ φ = 3 * Real.pi / 2)
    (hθ : θ ∈ pipelineCands) :
    s + d • unitDir φ ∈ sensingRegion2D s PTZCamera.samplePTZCamera.minRange
      PTZCamera.samplePTZCamera.maxRange θ PTZCamera.samplePTZCamera.horizFOV ↔ θ = φ := by
  have hdist : dist (s + d • unitDir φ) s = d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le, norm_unitDir,
      mul_one]
  rw [mem_sensingRegion2D_iff, samplePTZCamera_minRange_eq, samplePTZCamera_maxRange_eq, hdist,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le, norm_unitDir, mul_one,
    inner_smul_right, inner_unitDir_unitDir, samplePTZCamera_cos_half_horizFOV,
    mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 109))]
  have h109_pos : (0 : ℝ) < Real.sqrt 109 := Real.sqrt_pos.mpr (by norm_num)
  have h10_lt : (10 : ℝ) < Real.sqrt 109 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 109)]
  simp only [h5, h160, true_and]
  have hθc : θ = 0 ∨ θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 3 * Real.pi / 2 := by
    simpa [pipelineCands] using hθ
  constructor
  · intro hcos
    by_contra hne
    have hle0 : Real.cos (θ - φ) ≤ 0 := by
      rw [Real.cos_sub]
      rcases hθc with rfl | rfl | rfl | rfl <;> rcases hφ with rfl | rfl | rfl | rfl <;>
        simp [cos_three_pi_div_two_pipe, sin_three_pi_div_two_pipe] at hne ⊢
    have hrhs : d * Real.cos (θ - φ) * Real.sqrt 109 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le hle0) h109_pos.le
    linarith
  · rintro rfl
    rw [sub_self, Real.cos_zero, mul_one]
    nlinarith

private lemma pipelineRobustSensor_0 :
    robustLocation (pipelineNomSensors 0) (pipelineShiftDir 0) (8 : ℝ)⁻¹ = planarPoint 0 0 := by
  rw [pipelineShiftDir_def, robustLocation_unitDir]
  ext k; fin_cases k <;> simp [pipelineNomSensors]

private lemma pipelineRobustSensor_1 :
    robustLocation (pipelineNomSensors 1) (pipelineShiftDir 1) (8 : ℝ)⁻¹ = planarPoint 200 0 := by
  rw [pipelineShiftDir_def, robustLocation_unitDir]
  ext k; fin_cases k <;> simp [pipelineNomSensors]

private lemma pipelineRobustSensor_2 :
    robustLocation (pipelineNomSensors 2) (pipelineShiftDir 2) (8 : ℝ)⁻¹ = planarPoint 200 170 := by
  rw [pipelineShiftDir_def, robustLocation_unitDir]
  ext k; fin_cases k <;> simp [pipelineNomSensors]

private lemma pipeline_notMem_of_dist_gt {p : EuclideanSpace ℝ (Fin 2)} {i : Fin 3} {θ : ℝ}
    {P : Prop} (h : 160 ^ 2 < (p 0 - robustLocation (pipelineNomSensors i) (pipelineShiftDir i)
        (1 / 8) 0) ^ 2 +
      (p 1 - robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) 1) ^ 2)
    (hP : ¬P) : p ∈ pipelineCov i θ ↔ P :=
  ⟨fun hp ↦ absurd hp (fun hmem ↦ by
    have hd2 : dist p (robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8)) ^ 2 ≤
        (160 : ℝ) ^ 2 := by
      have hle := (mem_sensingRegion2D_iff.mp (mem_ptzClippedFootprint_iff.mp hmem).1).2.1
      rw [samplePTZCamera_maxRange_eq] at hle
      exact pow_le_pow_left₀ dist_nonneg hle 2
    rw [dist_sq_eq] at hd2
    linarith), fun hp ↦ absurd hp hP⟩

private lemma pipeline_pos_cov {p : EuclideanSpace ℝ (Fin 2)} {i : Fin 3} {d φ θ : ℝ}
    (hd : 0 < d) (h5 : 5 ≤ d) (h160 : d ≤ 160)
    (h0 : p 0 = robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) 0 +
      d * Real.cos φ)
    (h1 : p 1 = robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) 1 +
      d * Real.sin φ)
    (hφ : φ = 0 ∨ φ = Real.pi / 2 ∨ φ = Real.pi ∨ φ = 3 * Real.pi / 2)
    (hθ : θ ∈ pipelineCands) (hnshad : p ∉ cuboidGroundShadow sampleCuboidInFOV 4) :
    p ∈ pipelineCov i θ ↔ θ = φ := by
  have hp : p = robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) +
      d • unitDir φ := by
    ext k; fin_cases k <;> simp [h0, h1]
  rw [pipelineCov_def, mem_ptzClippedFootprint_iff, hp]
  refine ⟨fun h ↦ (add_smul_unitDir_mem_samplePTZSector_iff hd h5 h160 hφ hθ).mp h.1, fun h ↦ ?_⟩
  refine ⟨(add_smul_unitDir_mem_samplePTZSector_iff hd h5 h160 hφ hθ).mpr h, ?_, Set.notMem_empty _⟩
  rwa [← hp]

private lemma pipeline_grid0_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    planarPoint 8 0 ∈ pipelineCov i θ ↔ i = 0 ∧ θ = 0 := by
  have hnshad : planarPoint 8 0 ∉ cuboidGroundShadow sampleCuboidInFOV 4 := fun h ↦ by
    have hbox := sampleCuboidInFOV_shadow_box h; simp at hbox; linarith
  fin_cases i <;> dsimp only
  · rw [pipeline_pos_cov (d := 8) (φ := 0) (by norm_num) (by norm_num) (by norm_num)
      (by simp [pipelineRobustSensor_0]) (by simp [pipelineRobustSensor_0])
      (Or.inl rfl) hθ hnshad]
    simp
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_1]; norm_num) (by simp)
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_2]; norm_num) (by simp)

private lemma pipeline_grid1_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    planarPoint 30 0 ∈ pipelineCov i θ ↔ i = 0 ∧ θ = 0 := by
  have hnshad : planarPoint 30 0 ∉ cuboidGroundShadow sampleCuboidInFOV 4 := fun h ↦ by
    have hbox := sampleCuboidInFOV_shadow_box h; simp at hbox; linarith
  fin_cases i <;> dsimp only
  · rw [pipeline_pos_cov (d := 30) (φ := 0) (by norm_num) (by norm_num) (by norm_num)
      (by simp [pipelineRobustSensor_0]) (by simp [pipelineRobustSensor_0])
      (Or.inl rfl) hθ hnshad]
    simp
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_1]; norm_num) (by simp)
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_2]; norm_num) (by simp)

private lemma pipeline_grid2_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    planarPoint 200 100 ∈ pipelineCov i θ ↔
      (i = 1 ∧ θ = Real.pi / 2) ∨ (i = 2 ∧ θ = 3 * Real.pi / 2) := by
  have hnshad : planarPoint 200 100 ∉ cuboidGroundShadow sampleCuboidInFOV 4 := fun h ↦ by
    have hbox := sampleCuboidInFOV_shadow_box h; simp at hbox; linarith
  fin_cases i <;> dsimp only
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_0]; norm_num) (by simp)
  · rw [pipeline_pos_cov (d := 100) (φ := Real.pi / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simp [pipelineRobustSensor_1]) (by simp [pipelineRobustSensor_1])
      (Or.inr (Or.inl rfl)) hθ hnshad]
    simp
  · rw [pipeline_pos_cov (d := 70) (φ := 3 * Real.pi / 2) (by norm_num) (by norm_num)
      (by norm_num) (by simp [pipelineRobustSensor_2, cos_three_pi_div_two_pipe])
      (by simp [pipelineRobustSensor_2, sin_three_pi_div_two_pipe]; norm_num)
      (Or.inr (Or.inr (Or.inr rfl))) hθ hnshad]
    simp

private lemma pipeline_grid3_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    planarPoint 200 162 ∈ pipelineCov i θ ↔ i = 2 ∧ θ = 3 * Real.pi / 2 := by
  have hnshad : planarPoint 200 162 ∉ cuboidGroundShadow sampleCuboidInFOV 4 := fun h ↦ by
    have hbox := sampleCuboidInFOV_shadow_box h; simp at hbox; linarith
  fin_cases i <;> dsimp only
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_0]; norm_num) (by simp)
  · exact pipeline_notMem_of_dist_gt (by simp [pipelineRobustSensor_1]; norm_num) (by simp)
  · rw [pipeline_pos_cov (d := 8) (φ := 3 * Real.pi / 2) (by norm_num) (by norm_num)
      (by norm_num) (by simp [pipelineRobustSensor_2, cos_three_pi_div_two_pipe])
      (by simp [pipelineRobustSensor_2, sin_three_pi_div_two_pipe]; norm_num)
      (Or.inr (Or.inr (Or.inr rfl))) hθ hnshad]
    simp

private lemma pipeline_tgt0_cov {i : Fin 3} {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    pipelineTargets 0 ∈ pipelineCov i θ ↔ i = 0 ∧ θ = Real.pi / 2 := by
  have hnshad : pipelineTargets 0 ∉ cuboidGroundShadow sampleCuboidInFOV 4 := fun h ↦ by
    have hbox := sampleCuboidInFOV_shadow_box h; simp [pipelineTargets] at hbox; linarith
  fin_cases i <;> dsimp only
  · rw [pipeline_pos_cov (d := 10) (φ := Real.pi / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simp [pipelineTargets, pipelineRobustSensor_0])
      (by simp [pipelineTargets, pipelineRobustSensor_0])
      (Or.inr (Or.inl rfl)) hθ hnshad]
    simp
  · exact pipeline_notMem_of_dist_gt
      (by simp [pipelineTargets, pipelineRobustSensor_1]; norm_num) (by simp)
  · exact pipeline_notMem_of_dist_gt
      (by simp [pipelineTargets, pipelineRobustSensor_2]; norm_num) (by simp)

private lemma pipelineGrid_ne :
    planarPoint 8 0 ≠ planarPoint 30 0 ∧ planarPoint 8 0 ≠ planarPoint 200 100 ∧
    planarPoint 8 0 ≠ planarPoint 200 162 ∧ planarPoint 30 0 ≠ planarPoint 200 100 ∧
    planarPoint 30 0 ≠ planarPoint 200 162 ∧ planarPoint 200 100 ≠ planarPoint 200 162 :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun h ↦ by
    have h1 := congrArg (· 1) h; simp at h1⟩

private lemma pipeline_cands_ne :
    (0 : ℝ) ≠ Real.pi / 2 ∧ (0 : ℝ) ≠ Real.pi ∧ (0 : ℝ) ≠ 3 * Real.pi / 2 ∧
    Real.pi / 2 ≠ Real.pi ∧ Real.pi / 2 ≠ 3 * Real.pi / 2 ∧ Real.pi ≠ 3 * Real.pi / 2 := by
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma foldl_best_eq_init (score : ℝ → ℕ) {init : ℝ} {cands : List ℝ}
    (hmax : ∀ β ∈ cands, score β ≤ score init) :
    cands.foldl (fun best β ↦ if score best < score β then β else best) init = init := by
  induction cands with
  | nil => rfl
  | cons β rest ih =>
    simp only [List.foldl_cons]; split_ifs with h
    · exact absurd h (Nat.not_lt.mpr (hmax β List.mem_cons_self))
    · exact ih (fun x hx ↦ hmax x (List.mem_cons_of_mem β hx))

private lemma foldl_best_eq_unique_max (score : ℝ → ℕ) {init c : ℝ} {cands : List ℝ}
    (hc : c ∈ cands) (hinit : score init < score c)
    (huniq : ∀ β ∈ cands, β ≠ c → score β < score c) :
    cands.foldl (fun best β ↦ if score best < score β then β else best) init = c := by
  induction cands generalizing init with
  | nil => cases hc
  | cons β rest ih =>
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hc with hbc | hmem
    · rw [← hbc]; split_ifs
      exact foldl_best_eq_init score fun x hx ↦
        if hxc : x = c then hxc ▸ le_rfl else (huniq x (hbc ▸ List.mem_cons_of_mem β hx) hxc).le
    · have hrest : ∀ x ∈ rest, x ≠ c → score x < score c :=
        fun x hx hne ↦ huniq x (List.mem_cons_of_mem β hx) hne
      split_ifs
      · by_cases hbc : β = c
        · rw [hbc]; exact foldl_best_eq_init score fun x hx ↦
            if hxc : x = c then hxc ▸ le_rfl else (hrest x hx hxc).le
        · exact ih hmem (huniq β List.mem_cons_self hbc) hrest
      · exact ih hmem hinit hrest

private lemma pipeline_gridCovObjective_eval {o : Fin 3 → ℝ}
    (ho : ∀ i : Fin 3, o i ∈ pipelineCands) :
    gridCovObjective (fun _ ↦ true) pipelineCov o pipelineGrid = (if o 0 = 0 then 2 else 0) +
      (if o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2 then 1 else 0) +
      (if o 2 = 3 * Real.pi / 2 then 1 else 0) := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pipelineGrid_ne
  rw [gridCovObjective_def, pipelineGrid_def,
    Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have hind : ∀ p P, ((∃ i : Fin 3, p ∈ pipelineCov i (o i)) ↔ P) →
      gridCovIndicator (fun _ ↦ true) pipelineCov o p = if P then 1 else 0 := fun p P h ↦ by
    by_cases hP : P
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn), gridCovIndicator_eq_one_iff]
      simpa using h.mpr hP
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hP), gridCovIndicator_eq_zero_iff]
      simpa using fun hc ↦ hP (h.mp hc)
  rw [hind (planarPoint 8 0) (o 0 = 0) (by simp [pipeline_grid0_cov (ho _)]),
    hind (planarPoint 30 0) (o 0 = 0) (by simp [pipeline_grid1_cov (ho _)]),
    hind (planarPoint 200 100) (o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2)
      (by simp [pipeline_grid2_cov (ho _), exists_or]),
    hind (planarPoint 200 162) (o 2 = 3 * Real.pi / 2) (by simp [pipeline_grid3_cov (ho _)])]
  split_ifs <;> omega

private lemma pipeline_newlyCovered_eval {o : Fin 3 → ℝ} (ho : ∀ s : Fin 3, o s ∈ pipelineCands)
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    newlyCoveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o i θ = match i with
      | 0 => if θ = Real.pi / 2 then 1 else 0
      | 1 => if θ = Real.pi / 2 ∧ o 2 ≠ 3 * Real.pi / 2 then 1 else 0
      | 2 => if θ = 3 * Real.pi / 2 ∧ o 1 ≠ Real.pi / 2 then 1 else 0 := by
  classical
  have ht1 : pipelineTargets 1 = planarPoint 200 100 := rfl
  have hfor3 : ∀ P : Fin 3 → Prop, (∀ s, P s) ↔ P 0 ∧ P 1 ∧ P 2 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ s ↦ by fin_cases s <;> assumption⟩
  rw [newlyCoveredTargetsCount_def, Finset.card_filter, Fin.sum_univ_two]
  simp only [ht1, pipeline_tgt0_cov hθ, pipeline_tgt0_cov (ho _),
    pipeline_grid2_cov hθ, pipeline_grid2_cov (ho _), hfor3]
  fin_cases i <;> simp

private lemma pipeline_update_mem {o : Fin 3 → ℝ} (ho : ∀ s : Fin 3, o s ∈ pipelineCands)
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ pipelineCands) :
    ∀ s : Fin 3, Function.update o i θ s ∈ pipelineCands := fun s ↦ by
  by_cases h : s = i <;> simp [h, hθ, ho s]

private lemma pipeline_ragcSweep_eval :
    let o₁ := ragcSweep (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid pipelineCands
    o₁ 0 = 0 ∧ o₁ 1 = Real.pi / 2 ∧ o₁ 2 = 3 * Real.pi / 2 ∧
      gridCovObjective (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid = 0 ∧
      gridCovObjective (fun _ ↦ true) pipelineCov o₁ pipelineGrid = 4 := by
  classical
  obtain ⟨_, hne02, _, hne12, _, hne23⟩ := pipeline_cands_ne
  have ⟨hc0, hc1, hc3⟩ : (0 : ℝ) ∈ pipelineCands ∧ Real.pi / 2 ∈ pipelineCands ∧
      3 * Real.pi / 2 ∈ pipelineCands := by simp [pipelineCands]
  have hm0 : ∀ s : Fin 3, pipelineInitOrient s ∈ pipelineCands := by
    simp [pipelineInitOrient, pipelineCands]
  have hobj (o : Fin 3 → ℝ) (ho : ∀ s, o s ∈ pipelineCands) (i : Fin 3) {θ}
      (hθ : θ ∈ pipelineCands) := pipeline_gridCovObjective_eval (pipeline_update_mem ho i hθ)
  have hs0 : ragcBestAngle (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid
      pipelineCands 0 = 0 := by
    rw [ragcBestAngle_def]; refine foldl_best_eq_unique_max _ hc0 ?_ fun β hβ hne ↦ ?_
    · rw [hobj _ hm0 0 (hm0 0), hobj _ hm0 0 hc0]
      simp [pipelineInitOrient, hne02.symm, hne12.symm, hne23]
    · rw [hobj _ hm0 0 hβ, hobj _ hm0 0 hc0]; simp [pipelineInitOrient, hne, hne12.symm, hne23]
  let c1 := Function.update pipelineInitOrient 0 0
  have hm1 : ∀ s : Fin 3, c1 s ∈ pipelineCands := pipeline_update_mem hm0 0 hc0
  have hc1v : c1 0 = 0 ∧ c1 1 = Real.pi ∧ c1 2 = Real.pi := by simp [c1, pipelineInitOrient]
  have hs1 : ragcBestAngle (fun _ ↦ true) pipelineCov c1 pipelineGrid pipelineCands 1 =
      Real.pi / 2 := by
    rw [ragcBestAngle_def]; refine foldl_best_eq_unique_max _ hc1 ?_ fun β hβ hne ↦ ?_
    · rw [hobj c1 hm1 1 (hm1 1), hobj c1 hm1 1 hc1]
      simp [hc1v.1, hc1v.2.1, hc1v.2.2, hne12.symm, hne23]
    · rw [hobj c1 hm1 1 hβ, hobj c1 hm1 1 hc1]; simp [hc1v.1, hc1v.2.2, hne, hne23]
  let c2 := Function.update c1 1 (Real.pi / 2)
  have hm2 : ∀ s : Fin 3, c2 s ∈ pipelineCands := pipeline_update_mem hm1 1 hc1
  have hc2v : c2 0 = 0 ∧ c2 1 = Real.pi / 2 ∧ c2 2 = Real.pi := by simp [c2, hc1v]
  have hs2 : ragcBestAngle (fun _ ↦ true) pipelineCov c2 pipelineGrid pipelineCands 2 =
      3 * Real.pi / 2 := by
    rw [ragcBestAngle_def]; refine foldl_best_eq_unique_max _ hc3 ?_ fun β hβ hne ↦ ?_
    · rw [hobj c2 hm2 2 (hm2 2), hobj c2 hm2 2 hc3]
      simp [hc2v.1, hc2v.2.1, hc2v.2.2, hne23]
    · rw [hobj c2 hm2 2 hβ, hobj c2 hm2 2 hc3]; simp [hc2v.1, hc2v.2.1, hne]
  let o₁ := ragcSweep (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid pipelineCands
  have ho1_eq : o₁ = Function.update c2 2 (3 * Real.pi / 2) := by
    dsimp [o₁]
    rw [ragcSweep_def, show (List.finRange 3 : List (Fin 3)) = [0, 1, 2] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [↓reduceIte]
    rw [show ragcSensorStep (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid
        pipelineCands 0 = c1 by simp [ragcSensorStep_def, hs0, c1],
      show ragcSensorStep (fun _ ↦ true) pipelineCov c1 pipelineGrid pipelineCands 1 = c2 by
        simp [ragcSensorStep_def, hs1, c2],
      show ragcSensorStep (fun _ ↦ true) pipelineCov c2 pipelineGrid pipelineCands 2 =
        Function.update c2 2 (3 * Real.pi / 2) by simp [ragcSensorStep_def, hs2]]
  have ho1_v : o₁ 0 = 0 ∧ o₁ 1 = Real.pi / 2 ∧ o₁ 2 = 3 * Real.pi / 2 := by rw [ho1_eq]; simp [hc2v]
  have hinit0 :
      gridCovObjective (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid = 0 := by
    rw [pipeline_gridCovObjective_eval hm0]
    simp [pipelineInitOrient, hne02.symm, hne12.symm, hne23]
  have hobj4 : gridCovObjective (fun _ ↦ true) pipelineCov o₁ pipelineGrid = 4 := by
    rw [pipeline_gridCovObjective_eval (ho1_eq ▸ pipeline_update_mem hm2 2 hc3)]; simp [ho1_v]
  exact ⟨ho1_v.1, ho1_v.2.1, ho1_v.2.2, hinit0, hobj4⟩

private lemma pipeline_rrf_margin :
    1 / 8 ≤ LinearProgramming.radiusRobustFeas pipelineRoiA pipelineRoiB
      (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) := by
  have fin2_inner : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 :=
    fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial]; ring
  have fin2_nsq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
    fun u ↦ by rw [← real_inner_self_eq_norm_sq, fin2_inner]; ring
  have hmem : ∀ i : Fin 3, pipelineNomSensors i ∈
      LinearProgramming.robustCounterpartFeasible pipelineRoiA pipelineRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) (1 / 8) := by
    intro i
    rw [LinearProgramming.mem_robustCounterpartFeasible_eucProdClosedBall_iff (by norm_num)]
    intro k; rw [fin2_inner, fin2_nsq]
    have hle : (1 / 8 : ℝ) * Real.sqrt (pipelineNomSensors i 0 ^ 2 +
        pipelineNomSensors i 1 ^ 2 + 1) ≤ 33 := by
      have hdot : pipelineNomSensors i 0 ^ 2 + pipelineNomSensors i 1 ^ 2 + 1 ≤ 264 ^ 2 := by
        fin_cases i <;> simp [pipelineNomSensors] <;> norm_num
      linarith [(Real.sqrt_le_sqrt hdot).trans_eq (Real.sqrt_sq (by norm_num))]
    have hbnd : pipelineRoiA k 0 * pipelineNomSensors i 0 +
        pipelineRoiA k 1 * pipelineNomSensors i 1 + 33 ≤ pipelineRoiB k := by
      fin_cases i <;> fin_cases k <;>
        simp [pipelineNomSensors, pipelineRoiA, pipelineRoiB] <;> norm_num
    linarith
  rw [LinearProgramming.radiusRobustFeas_def]
  have hS_bdd : BddAbove {α : ℝ | 0 ≤ α ∧
      (LinearProgramming.robustCounterpartFeasible pipelineRoiA pipelineRoiB
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))) α).Nonempty} := by
    refine ⟨140, fun α ⟨hα, x, hx⟩ ↦ ?_⟩
    rw [LinearProgramming.mem_robustCounterpartFeasible_eucProdClosedBall_iff hα] at hx
    have h0 := hx 0; have h1 := hx 1; rw [fin2_inner, fin2_nsq] at h0 h1
    simp only [pipelineRoiA, pipelineRoiB, planarPoint_apply_zero, planarPoint_apply_one, zero_mul,
      add_zero, neg_mul, one_mul] at h0 h1
    have hsq1 : 1 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1) := (Real.sqrt_sq zero_le_one).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]))
    nlinarith
  exact le_csSup hS_bdd ⟨by norm_num, pipelineNomSensors 0, hmem 0⟩

/-- **Concrete integrated PTZ + cuboid + RRF + RAGC/RATC/RATS witness**:
1. `PTZCamera.samplePTZCamera` is physical (`minRange = 5`, `maxRange = 160`);
2. `sampleCuboidInFOV` casts a 3D ground shadow at `h = 4` of exact area `21`, lying strictly
   inside the PTZ sector at `0` and excluding `(15, 1)` from `pipelineCov 0 0`, so the clipped
   PTZ footprint has exact area `samplePTZCamera.horizFOV / 2 * (160 ^ 2 - 5 ^ 2) - 21`;
3. For the three-sensor PTZ deployment `pipelineNomSensors` under `pipelineRoiA` / `pipelineRoiB`
   and `eucProdClosedBall`, `1 / 8 ≤ rrfOfLinearSystem U`, every `robustLocation` lies inside
   `uncertaintySet2D (pipelineNomSensors i) (1 / 4)`, and running
   `ragcSweep -> ratcSweep -> ratsSchedule` directly on the obstacle-clipped PTZ footprints
   `pipelineCov` strictly improves grid (`0 < 4`) and target (`1 < 2`) coverage, preserves
   $1$-coverage, and reduces active sensors from `3` to `2`. -/
theorem samplePTZCuboidPipeline_witness :
    (let cam := PTZCamera.samplePTZCamera
    let obs := sampleCuboidInFOV
    let U : ℝ → Fin 4 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      fun α k ↦ {(pipelineRoiA k, pipelineRoiB k)} +
        α • LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))
    let o₁ := ragcSweep (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid pipelineCands
    let o₂ := ratcSweep (fun _ ↦ true) pipelineCov pipelineTargets o₁ pipelineCands
    let z := ratsSchedule (targetCovMatrix pipelineCov pipelineTargets o₂) (fun _ ↦ true)
    cam.IsPhysical ∧ obs.IsPhysical ∧
      cam.minRange = 5 ∧ cam.maxRange = 160 ∧
      volume.real (cuboidGroundShadow obs 4) = 21 ∧
      volume.real (ptzClippedFootprint cam 0 (cuboidGroundShadow obs 4) ∅ 0) =
        cam.horizFOV / 2 * (160 ^ 2 - 5 ^ 2) - 21 ∧
      planarPoint 15 1 ∈ sensingRegion2D 0 cam.minRange cam.maxRange 0 cam.horizFOV ∧
      planarPoint 15 1 ∉ pipelineCov 0 0 ∧
      1 / 8 ≤ rrfOfLinearSystem U ∧
      (∀ i : Fin 3,
        robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) ∈
          uncertaintySet2D (pipelineNomSensors i) (1 / 4)) ∧
      gridCovObjective (fun _ ↦ true) pipelineCov pipelineInitOrient pipelineGrid <
        gridCovObjective (fun _ ↦ true) pipelineCov o₁ pipelineGrid ∧
      coveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o₁ <
        coveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o₂ ∧
      IsActiveKTargetCovered (targetCovMatrix pipelineCov pipelineTargets o₂) z 1 ∧
      activeSensorCount z = 2) := by
  classical
  intro cam obs U o₁ o₂ z
  have hshad : volume.real (cuboidGroundShadow obs 4) = 21 := by
    rw [measureReal_cuboidGroundShadow sampleCuboidInFOV_isPhysical
      (by simp [sampleCuboidInFOV]; norm_num)]
    simp only [sampleCuboidInFOV]; norm_num
  have hclip : volume.real (ptzClippedFootprint cam 0 (cuboidGroundShadow obs 4) ∅ 0) =
      cam.horizFOV / 2 * (160 ^ 2 - 5 ^ 2) - 21 := by
    dsimp [cam, obs]
    rw [ptzClippedFootprint_cuboid_area PTZCamera.samplePTZCamera_isPhysical
      (by simp [samplePTZCamera_minRange_eq, samplePTZCamera_maxRange_eq]; norm_num)
      0 0 sampleCuboidInFOV_isPhysical
      (by simp [sampleCuboidInFOV]; norm_num) sampleCuboidInFOV_shadow_subset]
    simpa [PTZCamera.minRange_def, PTZCamera.maxRange_def, sampleCuboidInFOV] using by norm_num
  have hocc_sec :
      planarPoint 15 1 ∈ sensingRegion2D 0 cam.minRange cam.maxRange 0 cam.horizFOV := by
    rw [sensingRegion2D_def, mem_annularSector_iff, samplePTZCamera_minRange_eq,
      samplePTZCamera_maxRange_eq]
    have hnsq : dist (planarPoint 15 1) 0 ^ 2 = 226 := by
      rw [dist_sq_eq]; simp; norm_num
    have hinner : ⟪unitDir 0, planarPoint 15 1 - 0⟫_ℝ = 15 := by
      rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [unitDir_apply_zero, unitDir_apply_one]
    have hd_lo : 5 ≤ dist (planarPoint 15 1) 0 := by
      have hsq : (5 : ℝ) ^ 2 ≤ dist (planarPoint 15 1) 0 ^ 2 := by rw [hnsq]; norm_num
      nlinarith [dist_nonneg (x := planarPoint 15 1) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
    have hd_hi : dist (planarPoint 15 1) 0 ≤ 160 := by
      have hsq : dist (planarPoint 15 1) 0 ^ 2 ≤ (160 : ℝ) ^ 2 := by rw [hnsq]; norm_num
      nlinarith [dist_nonneg (x := planarPoint 15 1) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
    refine ⟨hd_lo, hd_hi, ?_⟩
    rw [samplePTZCamera_cos_half_horizFOV, hinner, ← dist_eq_norm, mul_div_assoc',
      div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 109))]
    have hsq : (dist (planarPoint 15 1) 0 * 10) ^ 2 ≤ (15 * Real.sqrt 109) ^ 2 := by
      rw [mul_pow, mul_pow, hnsq, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ dist (planarPoint 15 1) 0 * 10 := by positivity
    have hnn2 : 0 ≤ 15 * Real.sqrt 109 := by positivity
    nlinarith
  have hocc_shad : planarPoint 15 1 ∈ cuboidGroundShadow obs 4 := by
    rw [cuboidGroundShadow_eq_union_sdiff sampleCuboidInFOV_isPhysical
      (by simp [sampleCuboidInFOV]; norm_num)]
    refine ⟨Or.inl ?_, fun h ↦ by simp [sampleCuboidInFOV] at h; linarith⟩
    rw [mem_trapezoidO1_iff]; simp [sampleCuboidInFOV]; norm_num
  have hocc_not : planarPoint 15 1 ∉ pipelineCov 0 0 := fun h ↦ by
    rw [pipelineCov_def, mem_ptzClippedFootprint_iff] at h; exact h.2.1 hocc_shad
  have hrrf : 1 / 8 ≤ rrfOfLinearSystem U := by
    rw [rrfOfLinearSystem_coupled_eq]; exact pipeline_rrf_margin
  have hunc : ∀ i : Fin 3, robustLocation (pipelineNomSensors i) (pipelineShiftDir i) (1 / 8) ∈
      uncertaintySet2D (pipelineNomSensors i) (1 / 4) := fun i ↦
    robustLocation_mem_uncertaintySet2D (by norm_num) (by norm_num)
  obtain ⟨hne01, _, _, _, _, _⟩ := pipeline_cands_ne
  obtain ⟨ho1_0, ho1_1, ho1_2, hobj0, hobj4⟩ := pipeline_ragcSweep_eval
  have ho1_v : o₁ 0 = 0 ∧ o₁ 1 = Real.pi / 2 ∧ o₁ 2 = 3 * Real.pi / 2 := ⟨ho1_0, ho1_1, ho1_2⟩
  have hc1 : Real.pi / 2 ∈ pipelineCands := by simp [pipelineCands]
  have hm1 : ∀ s : Fin 3, o₁ s ∈ pipelineCands := fun s ↦ by
    fin_cases s
    · simp [ho1_v.1, pipelineCands]
    · simp [ho1_v.2.1, pipelineCands]
    · simp [ho1_v.2.2, pipelineCands]
  have htgt : ∀ {o : Fin 3 → ℝ}, (∀ s : Fin 3, o s ∈ pipelineCands) →
      coveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o =
        (if o 0 = Real.pi / 2 then 1 else 0) +
          (if o 1 = Real.pi / 2 ∨ o 2 = 3 * Real.pi / 2 then 1 else 0) := by
    intro o ho; have ht1 : pipelineTargets 1 = planarPoint 200 100 := rfl
    rw [coveredTargetsCount_def, Finset.card_filter, Fin.sum_univ_two]
    simp [ht1, pipeline_tgt0_cov (ho _), pipeline_grid2_cov (ho _), exists_or]
  have hcov1 : coveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o₁ = 1 := by
    rw [htgt hm1, ho1_v.1, ho1_v.2.1]; simp [hne01]
  have hs0 :
      ratcBestAngle (fun _ ↦ true) pipelineCov pipelineTargets o₁ pipelineCands 0 =
        Real.pi / 2 := by
    rw [ratcBestAngle_def]; refine foldl_best_eq_unique_max _ hc1 ?_ fun β hβ hne ↦ ?_
    · rw [ho1_v.1, pipeline_newlyCovered_eval hm1 0 (by simp [pipelineCands]),
        pipeline_newlyCovered_eval hm1 0 hc1]; simp [hne01]
    · rw [pipeline_newlyCovered_eval hm1 0 hβ, pipeline_newlyCovered_eval hm1 0 hc1]; simp [hne]
  let c1 := Function.update o₁ 0 (Real.pi / 2)
  have hmc1 : ∀ s : Fin 3, c1 s ∈ pipelineCands := pipeline_update_mem hm1 0 hc1
  have hc1v : c1 0 = Real.pi / 2 ∧ c1 1 = Real.pi / 2 ∧ c1 2 = 3 * Real.pi / 2 :=
    ⟨by simp [c1], by simpa [c1] using ho1_v.2.1, by simpa [c1] using ho1_v.2.2⟩
  have hs1 :
      ratcBestAngle (fun _ ↦ true) pipelineCov pipelineTargets c1 pipelineCands 1 =
        Real.pi / 2 := by
    rw [ratcBestAngle_def, ← hc1v.2.1]; refine foldl_best_eq_init _ fun β hβ ↦ ?_
    rw [pipeline_newlyCovered_eval hmc1 1 hβ]; simp [hc1v.2.2]
  have hs2 :
      ratcBestAngle (fun _ ↦ true) pipelineCov pipelineTargets c1 pipelineCands 2 =
        3 * Real.pi / 2 := by
    rw [ratcBestAngle_def, ← hc1v.2.2]; refine foldl_best_eq_init _ fun β hβ ↦ ?_
    rw [pipeline_newlyCovered_eval hmc1 2 hβ]; simp [hc1v.2.1]
  have ho2_eq : o₂ = c1 := by
    dsimp [o₂]
    rw [ratcSweep_def, show (List.finRange 3 : List (Fin 3)) = [0, 1, 2] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [↓reduceIte]
    rw [show ratcSensorStep (fun _ ↦ true) pipelineCov pipelineTargets o₁ pipelineCands 0 = c1 by
        simp [ratcSensorStep_def, hs0, c1],
      show ratcSensorStep (fun _ ↦ true) pipelineCov pipelineTargets c1 pipelineCands 1 = c1 by
        rw [ratcSensorStep_def, hs1, Function.update_eq_self_iff.mpr hc1v.2.1.symm],
      show ratcSensorStep (fun _ ↦ true) pipelineCov pipelineTargets c1 pipelineCands 2 = c1 by
        rw [ratcSensorStep_def, hs2, Function.update_eq_self_iff.mpr hc1v.2.2.symm]]
  have ho2_v : o₂ 0 = Real.pi / 2 ∧ o₂ 1 = Real.pi / 2 ∧ o₂ 2 = 3 * Real.pi / 2 := ho2_eq ▸ hc1v
  have hm2 : ∀ s : Fin 3, o₂ s ∈ pipelineCands := ho2_eq ▸ hmc1
  have hcov2 : coveredTargetsCount (fun _ ↦ true) pipelineCov pipelineTargets o₂ = 2 := by
    rw [htgt hm2]; simp [ho2_v]
  have hone : IsKTargetCovered (targetCovMatrix pipelineCov pipelineTargets o₂) 1 :=
    (isKTargetCovered_one_iff_coveredTargetsCount_eq pipelineCov pipelineTargets o₂).mpr hcov2
  set G := targetCovMatrix pipelineCov pipelineTargets o₂
  have hG00 : G 0 0 = 1 :=
    targetCovMatrix_eq_one_iff.mpr ((pipeline_tgt0_cov (hm2 0)).mpr ⟨rfl, ho2_v.1⟩)
  have hG10 : G 1 0 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h ↦ by
    have := (pipeline_tgt0_cov (hm2 1)).mp h; exact absurd this.1 (by decide))
  have hG20 : G 2 0 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h ↦ by
    have := (pipeline_tgt0_cov (hm2 2)).mp h; exact absurd this.1 (by decide))
  have hG21 : G 2 1 = 1 :=
    targetCovMatrix_eq_one_iff.mpr ((pipeline_grid2_cov (hm2 2)).mpr (Or.inr ⟨rfl, ho2_v.2.2⟩))
  have hz_eq : z = Function.update (fun _ : Fin 3 ↦ true) 1 false := by
    dsimp [z]
    rw [ratsSchedule_def, show (List.finRange 3 : List (Fin 3)) = [0, 1, 2] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rw [show ratsStep G (fun _ ↦ true) 0 = fun _ ↦ true by
        rw [ratsStep_def]; split_ifs with h
        · exfalso; obtain ⟨i', _, _, _⟩ := h.2 0 hG00; fin_cases i' <;> simp_all
        · rfl,
      show ratsStep G (fun _ ↦ true) 1 = Function.update (fun _ ↦ true) 1 false by
        rw [ratsStep_def]; split_ifs with h
        · rfl
        · exfalso; refine h ⟨rfl, fun j hj ↦ ?_⟩; fin_cases j <;> dsimp only at hj
          · exact absurd (hj.symm.trans hG10) (by decide)
          · exact ⟨2, by decide, rfl, hG21⟩,
      show ratsStep G (Function.update (fun _ ↦ true) 1 false) 2 =
          Function.update (fun _ ↦ true) 1 false by
        rw [ratsStep_def]; split_ifs with h
        · exfalso; obtain ⟨i', _, _, _⟩ := h.2 1 hG21
          have hG01 : G 0 1 = 0 := targetCovMatrix_eq_zero_iff.mpr (fun h' ↦ by
            rcases (pipeline_grid2_cov (hm2 0)).mp h' with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
              exact absurd h0 (by decide))
          fin_cases i' <;> simp_all
        · rfl]
  have hz_act : activeSensorCount z = 2 := by
    rw [hz_eq, activeSensorCount_def, Fin.sum_univ_three]; simp
  exact ⟨PTZCamera.samplePTZCamera_isPhysical, sampleCuboidInFOV_isPhysical,
    samplePTZCamera_minRange_eq, samplePTZCamera_maxRange_eq, hshad, hclip, hocc_sec, hocc_not,
    hrrf, hunc, lt_of_eq_of_lt hobj0 (by rw [hobj4]; decide),
    lt_of_eq_of_lt hcov1 (by rw [hcov2]; decide),
    ratsSchedule_preserves_oneCoverage (targetCovMatrix_zero_or_one pipelineCov pipelineTargets o₂)
      ((isActiveKTargetCovered_const_true_iff G 1).mpr hone),
    hz_act⟩

end Papers.arxiv_2607_11449
