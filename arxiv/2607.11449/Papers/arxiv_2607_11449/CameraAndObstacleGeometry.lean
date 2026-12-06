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

public import PaperLib.Geometry.Euclidean.AnnularSector

/-!
# Camera Sensing Geometry, Surveillance Constraints, and 3D Occlusion

Formalization of Sections 3.1, 3.2, and 3.3 of Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`main.tex`, `arXiv:2607.11449v3`).

## Main declarations

* **Section 3.1**: `PTZCamera`, `PTZCamera.IsPhysical`, `PTZCamera.samplePTZCamera`,
  `PTZCamera.horizFOV`, `PTZCamera.vertFOV`, `PTZCamera.tan_half_horizFOV`,
  `PTZCamera.tan_half_vertFOV`, `PTZCamera.minRange`, `PTZCamera.two_mul_minRange`,
  `PTZCamera.horizField`, `PTZCamera.imagingResolution`, `PTZCamera.maxRange`,
  `PTZCamera.horizField_similarTriangle`, `PTZCamera.maxRange_similarTriangle`,
  `PTZCamera.imagingResolution_maxRange`, `PTZCamera.reqResolution_le_imagingResolution_iff`,
  `PTZCamera.horizFOV_anti_focalLength`, `PTZCamera.vertFOV_anti_focalLength`,
  `PTZCamera.imagingResolution_mono_focalLength`, `PTZCamera.maxRange_mono_focalLength`,
  `PTZCamera.adjustOrientation`, `PTZCamera.opticalAxis`, `PTZCamera.horizAxis`,
  `PTZCamera.vertAxis`.
* **Section 3.2**: `relTargetVec`, `dist_eq_sqrt_coords`, `rangeIndicator`, `coneAngleIndicator`,
  `projPlaneVec`, `projConeAngleIndicator`, `inclinationIndicator`, `surveillanceIndicator`,
  `surveillanceIndicator_eq_one_iff`, `ptzSurveillanceIndicator`,
  `ptzSurveillanceIndicator_eq_one_iff`, `ptzSurveillanceIndicator_eq_one_iff_frustum`,
  `ptzSurveillanceIndicator_eq_one_of_minCone`, `ptzSurveillanceIndicator_strict_frustum_witness`,
  `erratum_eqn1_onAxis_false`.
* **Section 3.3**: `CuboidObstacle`, `CuboidObstacle.IsPhysical`, `CuboidObstacle.sampleCuboid`,
  `cuboidBox3D`, `cuboidGroundShadow`, `trapezoidO1`, `trapezoidO2`,
  `cuboidGroundShadow_ae_eq_union`, `measureReal_trapezoidO1`, `measureReal_trapezoidO2`,
  `measureReal_cuboidGroundShadow`, `clippedSensingRegion`, `measurableSet_clippedSensingRegion`,
  `measureReal_clippedSensingRegion_le`, `measureReal_annularSector_sub_le_clippedSensingRegion`,
  `measureReal_clippedSensingRegion_cuboid`.

## Source correspondence

* `main.tex` (`arXiv:2607.11449v3`): Sections 3.1–3.3.
-/

public section

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2607_11449

/-! ### Section 3.1: 3D PTZ Camera Sensing Model -/

/-- Three-dimensional pan-tilt-zoom (PTZ) camera parameters. -/
@[ext]
structure PTZCamera where
  /-- Focal length $f_i$ (zoom parameter). -/
  focalLength : ℝ
  /-- Width $w_i$ of the image sensor. -/
  sensorWidth : ℝ
  /-- Length $l_i$ of the image sensor. -/
  sensorLength : ℝ
  /-- Number of horizontal pixels $n_h$ of the image sensor. -/
  horizPixels : ℝ
  /-- Required minimum imaging resolution $\mathrm{Resolution}$. -/
  reqResolution : ℝ
  /-- Pan orientation angle $\theta_i^H$. -/
  panAngle : ℝ
  /-- Tilt orientation angle $\theta_i^V$. -/
  tiltAngle : ℝ

namespace PTZCamera
/-- Physical admissibility of a PTZ camera: all five optical/resolution parameters are positive. -/
def IsPhysical (cam : PTZCamera) : Prop :=
  0 < cam.focalLength ∧ 0 < cam.sensorWidth ∧ 0 < cam.sensorLength ∧
    0 < cam.horizPixels ∧ 0 < cam.reqResolution
@[grind =]
theorem isPhysical_iff (cam : PTZCamera) : cam.IsPhysical ↔ 0 < cam.focalLength ∧
    0 < cam.sensorWidth ∧ 0 < cam.sensorLength ∧ 0 < cam.horizPixels ∧
    0 < cam.reqResolution := by rfl
/-- Concrete physical PTZ camera witnessing `IsPhysical` and `minRange < maxRange`. -/
@[expose] noncomputable def samplePTZCamera : PTZCamera where
  focalLength := 10; sensorWidth := 6; sensorLength := 4
  horizPixels := 1920; reqResolution := 20; panAngle := 0; tiltAngle := Real.pi / 4
/-- `samplePTZCamera` satisfies `PTZCamera.IsPhysical`. -/
theorem samplePTZCamera_isPhysical : samplePTZCamera.IsPhysical := by
  simp [isPhysical_iff, samplePTZCamera]
/-- Focal length of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_focalLength : samplePTZCamera.focalLength = 10 := rfl
/-- Sensor width of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_sensorWidth : samplePTZCamera.sensorWidth = 6 := rfl
/-- Sensor length of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_sensorLength : samplePTZCamera.sensorLength = 4 := rfl
/-- Horizontal pixel count of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_horizPixels : samplePTZCamera.horizPixels = 1920 := rfl
/-- Required resolution of `PTZCamera.samplePTZCamera`. -/
@[simp, grind =] theorem samplePTZCamera_reqResolution : samplePTZCamera.reqResolution = 20 := rfl

/-- Horizontal field-of-view angle $\theta_i^H = 2 \arctan(w_i / (2 f_i))$. -/
@[expose] noncomputable def horizFOV (cam : PTZCamera) : ℝ :=
  2 * Real.arctan (cam.sensorWidth / (2 * cam.focalLength))
/-- Definitional unfolding of `PTZCamera.horizFOV`. -/
theorem horizFOV_def (cam : PTZCamera) :
    cam.horizFOV = 2 * Real.arctan (cam.sensorWidth / (2 * cam.focalLength)) := rfl
/-- Vertical field-of-view angle $\theta_i^V = 2 \arctan(l_i / (2 f_i))$. -/
@[expose] noncomputable def vertFOV (cam : PTZCamera) : ℝ :=
  2 * Real.arctan (cam.sensorLength / (2 * cam.focalLength))
/-- Definitional unfolding of `PTZCamera.vertFOV`. -/
theorem vertFOV_def (cam : PTZCamera) :
    cam.vertFOV = 2 * Real.arctan (cam.sensorLength / (2 * cam.focalLength)) := rfl
/-- Exact horizontal FOV tangent identity $\tan(\theta_i^H / 2) = w_i / (2 f_i)$. -/
theorem tan_half_horizFOV (cam : PTZCamera) :
    Real.tan (cam.horizFOV / 2) = cam.sensorWidth / (2 * cam.focalLength) := by
  rw [horizFOV_def cam, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
/-- Exact vertical FOV tangent identity $\tan(\theta_i^V / 2) = l_i / (2 f_i)$. -/
theorem tan_half_vertFOV (cam : PTZCamera) :
    Real.tan (cam.vertFOV / 2) = cam.sensorLength / (2 * cam.focalLength) := by
  rw [vertFOV_def cam, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
/-- For a physical PTZ camera, `cam.horizFOV` lies strictly in `(0, π)`. -/
theorem horizFOV_mem_Ioo {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.horizFOV ∈ Set.Ioo 0 Real.pi := by
  rw [horizFOV_def]
  exact ⟨mul_pos zero_lt_two (Real.arctan_pos.mpr (div_pos h.2.1 (by linarith [h.1]))),
    by linarith [Real.arctan_lt_pi_div_two (cam.sensorWidth / (2 * cam.focalLength))]⟩
/-- For a physical PTZ camera, `cam.vertFOV` lies strictly in `(0, π)`. -/
theorem vertFOV_mem_Ioo {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.vertFOV ∈ Set.Ioo 0 Real.pi := by
  rw [vertFOV_def]
  exact ⟨mul_pos zero_lt_two (Real.arctan_pos.mpr (div_pos h.2.2.1 (by linarith [h.1]))),
    by linarith [Real.arctan_lt_pi_div_two (cam.sensorLength / (2 * cam.focalLength))]⟩
/-- Minimum sensing range $r_i = f_i / 2$, half of the focal length. -/
@[expose] noncomputable def minRange (cam : PTZCamera) : ℝ := cam.focalLength / 2
/-- Definitional unfolding of `PTZCamera.minRange`. -/
theorem minRange_def (cam : PTZCamera) : cam.minRange = cam.focalLength / 2 := rfl
/-- Defining relation `2 * r_i = f_i` for the minimum sensing range. -/
theorem two_mul_minRange (cam : PTZCamera) : 2 * cam.minRange = cam.focalLength := by
  rw [minRange_def cam]; ring
/-- Horizontal field width $\mathcal{F}_h = d \cdot (w_i / f_i)$ at distance `d`. -/
@[expose] noncomputable def horizField (cam : PTZCamera) (d : ℝ) : ℝ :=
  d * (cam.sensorWidth / cam.focalLength)
/-- Definitional unfolding of `PTZCamera.horizField`. -/
theorem horizField_def (cam : PTZCamera) (d : ℝ) :
    cam.horizField d = d * (cam.sensorWidth / cam.focalLength) := rfl
/-- Positivity of `cam.horizField d` for a physical camera at distance `d > 0`. -/
theorem horizField_pos {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ} (hd : 0 < d) :
    0 < cam.horizField d := by rw [horizField_def]; exact mul_pos hd (div_pos h.2.1 h.1)
/-- Imaging resolution $\mathrm{Resolution}(d) = n_h / \mathcal{F}_h$ at distance `d`. -/
@[expose] noncomputable def imagingResolution (cam : PTZCamera) (d : ℝ) : ℝ :=
  cam.horizPixels / cam.horizField d
/-- Definitional unfolding of `PTZCamera.imagingResolution`. -/
theorem imagingResolution_def (cam : PTZCamera) (d : ℝ) :
    cam.imagingResolution d = cam.horizPixels / cam.horizField d := rfl
/-- Explicit rational formula for imaging resolution at distance `d`. -/
theorem imagingResolution_eq (cam : PTZCamera) (d : ℝ) :
    cam.imagingResolution d = cam.horizPixels * cam.focalLength / (d * cam.sensorWidth) := by
  rw [imagingResolution_def cam, horizField_def cam]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
/-- Maximum sensing range $R_i = (f_i / w_i) \cdot (n_h / \mathrm{Resolution})$. -/
@[expose] noncomputable def maxRange (cam : PTZCamera) : ℝ :=
  (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.reqResolution)
/-- Definitional unfolding of `PTZCamera.maxRange`. -/
theorem maxRange_def (cam : PTZCamera) :
    cam.maxRange = (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.reqResolution) :=
  rfl
/-- Positivity of `cam.maxRange` for any physical PTZ camera. -/
theorem maxRange_pos {cam : PTZCamera} (h : cam.IsPhysical) : 0 < cam.maxRange := by
  rw [maxRange_def]; exact mul_pos (div_pos h.1 h.2.1) (div_pos h.2.2.2.1 h.2.2.2.2)
/-- Similar-triangle ratio $d / \mathcal{F}_h = f_i / w_i$ for a physical camera at `d > 0`. -/
theorem horizField_similarTriangle {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ} (hd : 0 < d) :
    d / cam.horizField d = cam.focalLength / cam.sensorWidth := by
  rw [horizField_def]; field_simp [hd.ne', h.1.ne', h.2.1.ne']
/-- Similar-triangle derivation of maximum sensing range. -/
theorem maxRange_similarTriangle {cam : PTZCamera} (h : cam.IsPhysical) {d R : ℝ} (hd : 0 < d)
    (hsim : R / cam.horizField d * cam.horizPixels =
      cam.focalLength / cam.sensorWidth * cam.horizPixels) :
    R = (cam.focalLength / cam.sensorWidth) * (cam.horizPixels / cam.imagingResolution d) := by
  have hF := (cam.horizField_pos h hd).ne'; have hpix := h.2.2.2.1.ne'
  rw [imagingResolution_def, ← div_mul_cancel₀ R hF, mul_right_cancel₀ hpix hsim]
  congr 1; field_simp [hpix, hF]
/-- At distance `cam.maxRange`, the achieved imaging resolution equals `cam.reqResolution`. -/
theorem imagingResolution_maxRange {cam : PTZCamera} (h : cam.IsPhysical) :
    cam.imagingResolution cam.maxRange = cam.reqResolution := by
  rw [imagingResolution_eq, maxRange_def]
  field_simp [h.1.ne', h.2.1.ne', h.2.2.2.1.ne', h.2.2.2.2.ne']
/-- For a physical camera and `d > 0`, `cam.reqResolution ≤ cam.imagingResolution d` iff
`d ≤ cam.maxRange`. -/
theorem reqResolution_le_imagingResolution_iff {cam : PTZCamera} (h : cam.IsPhysical) {d : ℝ}
    (hd : 0 < d) : cam.reqResolution ≤ cam.imagingResolution d ↔ d ≤ cam.maxRange := by
  rw [imagingResolution_eq, maxRange_def, le_div_iff₀ (mul_pos hd h.2.1),
    show cam.focalLength / cam.sensorWidth * (cam.horizPixels / cam.reqResolution) =
      cam.focalLength * cam.horizPixels / (cam.sensorWidth * cam.reqResolution) by ring,
    le_div_iff₀ (mul_pos h.2.1 h.2.2.2.2)]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
/-- Non-degenerate range ordering on `samplePTZCamera`: `minRange = 5 < 160 = maxRange`. -/
theorem samplePTZCamera_minRange_lt_maxRange :
    samplePTZCamera.minRange < samplePTZCamera.maxRange := by
  rw [minRange_def, maxRange_def]; simp only [samplePTZCamera]; norm_num
/-- Horizontal FOV is antitone in `focalLength` when `sensorWidth` is held fixed. -/
theorem horizFOV_anti_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (h₂ : cam₂.IsPhysical) (hw : cam₁.sensorWidth = cam₂.sensorWidth)
    (hf : cam₁.focalLength ≤ cam₂.focalLength) : cam₂.horizFOV ≤ cam₁.horizFOV := by
  rw [horizFOV_def, horizFOV_def, hw]
  linarith [Real.arctan_mono (div_le_div_of_nonneg_left h₂.2.1.le (by linarith [h₁.1])
    (by linarith : 2 * cam₁.focalLength ≤ 2 * cam₂.focalLength))]
/-- Vertical FOV is antitone in `focalLength` when `sensorLength` is held fixed. -/
theorem vertFOV_anti_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (h₂ : cam₂.IsPhysical) (hl : cam₁.sensorLength = cam₂.sensorLength)
    (hf : cam₁.focalLength ≤ cam₂.focalLength) : cam₂.vertFOV ≤ cam₁.vertFOV := by
  rw [vertFOV_def, vertFOV_def, hl]
  linarith [Real.arctan_mono (div_le_div_of_nonneg_left h₂.2.2.1.le (by linarith [h₁.1])
    (by linarith : 2 * cam₁.focalLength ≤ 2 * cam₂.focalLength))]
/-- Imaging resolution at `d > 0` is monotone in `focalLength`. -/
theorem imagingResolution_mono_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (hw : cam₁.sensorWidth = cam₂.sensorWidth) (hpix : cam₁.horizPixels = cam₂.horizPixels)
    {d : ℝ} (hd : 0 < d) (hf : cam₁.focalLength ≤ cam₂.focalLength) :
    cam₁.imagingResolution d ≤ cam₂.imagingResolution d := by
  rw [imagingResolution_eq, imagingResolution_eq, hw, hpix]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by linarith [h₁.2.2.2.1, hpix]))
    (mul_pos hd (by linarith [h₁.2.1, hw])).le
/-- Maximum sensing range is monotone in `focalLength`. -/
theorem maxRange_mono_focalLength {cam₁ cam₂ : PTZCamera} (h₁ : cam₁.IsPhysical)
    (hw : cam₁.sensorWidth = cam₂.sensorWidth) (hpix : cam₁.horizPixels = cam₂.horizPixels)
    (hres : cam₁.reqResolution = cam₂.reqResolution) (hf : cam₁.focalLength ≤ cam₂.focalLength) :
    cam₁.maxRange ≤ cam₂.maxRange := by
  rw [maxRange_def, maxRange_def, hw, hpix, hres]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (by linarith [h₁.2.1, hw]))
    (div_nonneg (by linarith [h₁.2.2.2.1, hpix]) (by linarith [h₁.2.2.2.2, hres]))
/-- Adjust the pan and tilt angles of `cam` by `deltaPan` and `deltaTilt`. -/
@[expose] def adjustOrientation (cam : PTZCamera) (deltaPan deltaTilt : ℝ) : PTZCamera :=
  { cam with panAngle := cam.panAngle + deltaPan, tiltAngle := cam.tiltAngle + deltaTilt }
/-- Definitional unfolding of `PTZCamera.adjustOrientation`. -/
theorem adjustOrientation_def (cam : PTZCamera) (deltaPan deltaTilt : ℝ) :
    cam.adjustOrientation deltaPan deltaTilt =
      { cam with panAngle := cam.panAngle + deltaPan, tiltAngle := cam.tiltAngle + deltaTilt } :=
  rfl
@[simp, grind =] theorem adjustOrientation_panAngle (cam : PTZCamera) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).panAngle = cam.panAngle + dp := rfl
@[simp, grind =] theorem adjustOrientation_tiltAngle (cam : PTZCamera) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).tiltAngle = cam.tiltAngle + dt := rfl
/-- Orientation adjustment preserves `PTZCamera.IsPhysical`. -/
theorem adjustOrientation_isPhysical {cam : PTZCamera} (h : cam.IsPhysical) (dp dt : ℝ) :
    (cam.adjustOrientation dp dt).IsPhysical := h
@[simp] theorem adjustOrientation_zero (cam : PTZCamera) : cam.adjustOrientation 0 0 = cam := by
  ext <;> simp [adjustOrientation_def cam]
/-- Sequential pan/tilt adjustments compose additively. -/
theorem adjustOrientation_add (cam : PTZCamera) (dp₁ dt₁ dp₂ dt₂ : ℝ) :
    (cam.adjustOrientation dp₁ dt₁).adjustOrientation dp₂ dt₂ =
      cam.adjustOrientation (dp₁ + dp₂) (dt₁ + dt₂) := by
  rw [adjustOrientation_def cam]
  ext <;> simp [adjustOrientation_def, add_assoc]

/-- Unit optical axis vector $\mathbf{o}_i$ from `cam.panAngle` and `cam.tiltAngle`. -/
@[expose] noncomputable def opticalAxis (cam : PTZCamera) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos cam.panAngle * Real.cos cam.tiltAngle,
    Real.sin cam.panAngle * Real.cos cam.tiltAngle, Real.sin cam.tiltAngle]
/-- Unit horizontal transverse axis orthogonal to `cam.opticalAxis`. -/
@[expose] noncomputable def horizAxis (cam : PTZCamera) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin cam.panAngle, Real.cos cam.panAngle, 0]
/-- Unit vertical transverse axis orthogonal to `cam.opticalAxis` and `cam.horizAxis`. -/
@[expose] noncomputable def vertAxis (cam : PTZCamera) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.cos cam.panAngle * Real.sin cam.tiltAngle,
    -Real.sin cam.panAngle * Real.sin cam.tiltAngle, Real.cos cam.tiltAngle]
theorem norm_opticalAxis (cam : PTZCamera) : ‖cam.opticalAxis‖ = 1 := by
  have hsq : ‖cam.opticalAxis‖ ^ 2 = 1 := by
    simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, opticalAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq cam.panAngle, Real.sin_sq_add_cos_sq cam.tiltAngle]
  nlinarith [norm_nonneg cam.opticalAxis]
theorem norm_horizAxis (cam : PTZCamera) : ‖cam.horizAxis‖ = 1 := by
  have hsq : ‖cam.horizAxis‖ ^ 2 = 1 := by
    simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, horizAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [Real.sin_sq_add_cos_sq cam.panAngle]
  nlinarith [norm_nonneg cam.horizAxis]
theorem norm_vertAxis (cam : PTZCamera) : ‖cam.vertAxis‖ = 1 := by
  have hsq : ‖cam.vertAxis‖ ^ 2 = 1 := by
    simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, vertAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq cam.panAngle, Real.sin_sq_add_cos_sq cam.tiltAngle]
  nlinarith [norm_nonneg cam.vertAxis]
theorem inner_opticalAxis_horizAxis (cam : PTZCamera) : ⟪cam.opticalAxis, cam.horizAxis⟫_ℝ = 0 := by
  calc ⟪cam.opticalAxis, cam.horizAxis⟫_ℝ
      = (-Real.cos cam.panAngle * Real.sin cam.panAngle +
          Real.sin cam.panAngle * Real.cos cam.panAngle) * Real.cos cam.tiltAngle := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          opticalAxis, horizAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
    _ = 0 := by ring
theorem inner_opticalAxis_vertAxis (cam : PTZCamera) : ⟪cam.opticalAxis, cam.vertAxis⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, opticalAxis,
    vertAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc _ = (1 - (Real.cos cam.panAngle ^ 2 + Real.sin cam.panAngle ^ 2)) *
        Real.cos cam.tiltAngle * Real.sin cam.tiltAngle := by ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring
theorem inner_horizAxis_vertAxis (cam : PTZCamera) : ⟪cam.horizAxis, cam.vertAxis⟫_ℝ = 0 := by
  calc ⟪cam.horizAxis, cam.vertAxis⟫_ℝ
      = (Real.sin cam.panAngle * Real.cos cam.panAngle -
          Real.cos cam.panAngle * Real.sin cam.panAngle) * Real.sin cam.tiltAngle := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          horizAxis, vertAxis, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
    _ = 0 := by ring
end PTZCamera

/-! ### Section 3.2: 3D Surveillance Constraints and Angular-Deviation Erratum -/

/-- Relative 3D position vector $\mathbf{r}_{ij} = t_j - s_i$ from sensor `s` to target `t`. -/
@[expose] def relTargetVec (s t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := t - s
/-- Definitional unfolding of `Papers.arxiv_2607_11449.relTargetVec`. -/
theorem relTargetVec_def (s t : EuclideanSpace ℝ (Fin 3)) : relTargetVec s t = t - s := rfl
@[simp, grind =] theorem norm_relTargetVec_eq_dist (s t : EuclideanSpace ℝ (Fin 3)) :
    ‖relTargetVec s t‖ = dist s t := by rw [relTargetVec_def, dist_comm, dist_eq_norm]
/-- Coordinate formula for the 3D Euclidean distance `dist s t`. -/
theorem dist_eq_sqrt_coords (s t : EuclideanSpace ℝ (Fin 3)) :
    dist s t = Real.sqrt ((t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2 + (t 2 - s 2) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, add_assoc]
/-- Range indicator $\tau_{ij} \in \{0, 1\}$, equal to `1` iff `r ≤ dist s t ≤ R`. -/
@[expose] noncomputable def rangeIndicator (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if r ≤ dist s t ∧ dist s t ≤ R then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.rangeIndicator`. -/
theorem rangeIndicator_def (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = if r ≤ dist s t ∧ dist s t ≤ R then 1 else 0 := rfl
/-- `rangeIndicator r R s t` takes values in `{0, 1}`. -/
theorem rangeIndicator_eq_zero_or_one (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = 0 ∨ rangeIndicator r R s t = 1 := by
  rw [rangeIndicator_def]; split_ifs <;> simp
@[grind =] theorem rangeIndicator_eq_one_iff (r R : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    rangeIndicator r R s t = 1 ↔ r ≤ dist s t ∧ dist s t ≤ R := by
  rw [rangeIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Repaired 3D cone-angle indicator $\alpha_{ij} \in \{0, 1\}$. -/
@[expose] noncomputable def coneAngleIndicator (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if o ≠ 0 ∧ s ≠ t ∧
      Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.coneAngleIndicator`. -/
theorem coneAngleIndicator_def (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = if o ≠ 0 ∧ s ≠ t ∧
        Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 then
      1 else 0 := rfl
/-- `coneAngleIndicator o θ s t` takes values in `{0, 1}`. -/
theorem coneAngleIndicator_eq_zero_or_one (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = 0 ∨ coneAngleIndicator o θ s t = 1 := by
  rw [coneAngleIndicator_def]; split_ifs <;> simp
@[grind =] theorem coneAngleIndicator_eq_one_iff (o : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    coneAngleIndicator o θ s t = 1 ↔ o ≠ 0 ∧ s ≠ t ∧
      Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2 := by
  rw [coneAngleIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Inner-product equivalence for `coneAngleIndicator` when `‖o‖ = 1`, `s ≠ t`, and
`0 ≤ θ ≤ 2 * π`. -/
theorem coneAngleIndicator_eq_one_iff_inner {o s t : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (ho : ‖o‖ = 1) (hst : s ≠ t) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    coneAngleIndicator o θ s t = 1 ↔
      ‖relTargetVec s t‖ * Real.cos (θ / 2) ≤ ⟪o, relTargetVec s t⟫_ℝ := by
  have ho_ne : o ≠ 0 := by intro h0; rw [h0, norm_zero] at ho; norm_num at ho
  have hr_pos : 0 < ‖relTargetVec s t‖ := by rw [norm_relTargetVec_eq_dist]; exact dist_pos.mpr hst
  have hden_pos : 0 < ‖o‖ * ‖relTargetVec s t‖ := mul_pos (by rw [ho]; exact zero_lt_one) hr_pos
  have hmem₁ : ⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact abs_real_inner_le_norm o (relTargetVec s t)
  have hmem₂ : Real.cos (θ / 2) ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcos_eq : Real.arccos (Real.cos (θ / 2)) = θ / 2 :=
    Real.arccos_cos (by linarith) (by linarith)
  rw [coneAngleIndicator_eq_one_iff]; conv_lhs => rw [← hcos_eq]
  rw [Real.strictAntiOn_arccos.le_iff_ge hmem₁ hmem₂, ho, one_mul, le_div_iff₀ hr_pos]
  simp only [ho_ne, hst, ne_eq, not_false_eq_true, true_and, mul_comm]
/-- Inclination indicator $\beta_{ij} \in \{0, 1\}$, equal to `1` iff `s ≠ t` and
$\arccos((s_z - t_z) / d(s, t)) \le \beta^{\mathrm{req}}$. -/
@[expose] noncomputable def inclinationIndicator (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    ℝ :=
  if s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq then 1 else 0
/-- Definitional unfolding of `Papers.arxiv_2607_11449.inclinationIndicator`. -/
theorem inclinationIndicator_def (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t =
      if s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq then 1 else 0 := rfl
/-- `inclinationIndicator βReq s t` takes values in `{0, 1}`. -/
theorem inclinationIndicator_eq_zero_or_one (βReq : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t = 0 ∨ inclinationIndicator βReq s t = 1 := by
  rw [inclinationIndicator_def]; split_ifs <;> simp
@[grind =] theorem inclinationIndicator_eq_one_iff (βReq : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    inclinationIndicator βReq s t = 1 ↔ s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq := by
  rw [inclinationIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h
/-- Combined surveillance indicator $\gamma_{ij} = \tau_{ij} \cdot \alpha_{ij} \cdot \beta_{ij}$. -/
@[expose] noncomputable def surveillanceIndicator (r R θ βReq : ℝ)
    (o s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rangeIndicator r R s t * coneAngleIndicator o θ s t * inclinationIndicator βReq s t
/-- Definitional unfolding of `Papers.arxiv_2607_11449.surveillanceIndicator`. -/
theorem surveillanceIndicator_def (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t =
      rangeIndicator r R s t * coneAngleIndicator o θ s t * inclinationIndicator βReq s t := rfl
private lemma zero_or_one_mul_eq_one_iff {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
/-- `surveillanceIndicator r R θ βReq o s t` takes values in `{0, 1}`. -/
theorem surveillanceIndicator_eq_zero_or_one (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t = 0 ∨
      surveillanceIndicator r R θ βReq o s t = 1 := by
  rw [surveillanceIndicator_def]
  rcases rangeIndicator_eq_zero_or_one r R s t with hτ | hτ <;>
    rcases coneAngleIndicator_eq_zero_or_one o θ s t with hα | hα <;>
    rcases inclinationIndicator_eq_zero_or_one βReq s t with hβ | hβ <;> simp [hτ, hα, hβ]
/-- Exact equivalence characterizing when `surveillanceIndicator r R θ βReq o s t = 1`. -/
@[grind =]
theorem surveillanceIndicator_eq_one_iff (r R θ βReq : ℝ) (o s t : EuclideanSpace ℝ (Fin 3)) :
    surveillanceIndicator r R θ βReq o s t = 1 ↔ (r ≤ dist s t ∧ dist s t ≤ R) ∧
      (o ≠ 0 ∧ s ≠ t ∧
        Real.arccos (⟪o, relTargetVec s t⟫_ℝ / (‖o‖ * ‖relTargetVec s t‖)) ≤ θ / 2) ∧
      (s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq) := by
  rw [surveillanceIndicator_def]
  have h12 : rangeIndicator r R s t * coneAngleIndicator o θ s t = 0 ∨
      rangeIndicator r R s t * coneAngleIndicator o θ s t = 1 := by
    rcases rangeIndicator_eq_zero_or_one r R s t with hτ | hτ <;>
      rcases coneAngleIndicator_eq_zero_or_one o θ s t with hα | hα <;> simp [hτ, hα]
  rw [zero_or_one_mul_eq_one_iff h12 (inclinationIndicator_eq_zero_or_one βReq s t),
    zero_or_one_mul_eq_one_iff (rangeIndicator_eq_zero_or_one r R s t)
      (coneAngleIndicator_eq_zero_or_one o θ s t),
    rangeIndicator_eq_one_iff, coneAngleIndicator_eq_one_iff, inclinationIndicator_eq_one_iff]
  tauto
/-- Orthogonal projection of `r` onto the plane spanned by `o` and `u`. -/
@[expose] noncomputable def projPlaneVec (o u r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let uPerp := u - (⟪o, u⟫_ℝ / ‖o‖ ^ 2) • o
  (⟪o, r⟫_ℝ / ‖o‖ ^ 2) • o + (⟪uPerp, r⟫_ℝ / ‖uPerp‖ ^ 2) • uPerp
theorem projPlaneVec_of_orthonormal {o u r : EuclideanSpace ℝ (Fin 3)}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) :
    projPlaneVec o u r = ⟪o, r⟫_ℝ • o + ⟪u, r⟫_ℝ • u := by simp [projPlaneVec, ho, hu, hou]
private lemma projPlaneVec_norm_sq {o u r : EuclideanSpace ℝ (Fin 3)}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) :
    ‖projPlaneVec o u r‖ ^ 2 = ⟪o, r⟫_ℝ ^ 2 + ⟪u, r⟫_ℝ ^ 2 := by
  have huo : ⟪u, o⟫_ℝ = 0 := by rw [real_inner_comm, hou]
  rw [projPlaneVec_of_orthonormal ho hu hou, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, ho, hu, hou, huo]; ring
private lemma inner_projPlaneVec_left {o u r : EuclideanSpace ℝ (Fin 3)}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) : ⟪o, projPlaneVec o u r⟫_ℝ = ⟪o, r⟫_ℝ := by
  rw [projPlaneVec_of_orthonormal ho hu hou, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, ho, hou]; ring
private lemma projPlaneVec_sq_le_norm_sq {o u r : EuclideanSpace ℝ (Fin 3)}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) :
    ⟪o, r⟫_ℝ ^ 2 + ⟪u, r⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 := by
  have huo : ⟪u, o⟫_ℝ = 0 := by rw [real_inner_comm, hou]
  have hro : ⟪r, o⟫_ℝ = ⟪o, r⟫_ℝ := real_inner_comm o r
  have hru : ⟪r, u⟫_ℝ = ⟪u, r⟫_ℝ := real_inner_comm u r
  have hnn : 0 ≤ ‖r - (⟪o, r⟫_ℝ • o + ⟪u, r⟫_ℝ • u)‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hnn
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, ho, hu, hou,
    huo, hro, hru] at hnn
  linarith
/-- Projected 2D cone-angle indicator in the plane spanned by `o` and `u`. -/
@[expose] noncomputable def projConeAngleIndicator (o u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let rProj := projPlaneVec o u (relTargetVec s t)
  if o ≠ 0 ∧ rProj ≠ 0 ∧ Real.arccos (⟪o, rProj⟫_ℝ / (‖o‖ * ‖rProj‖)) ≤ θ / 2 then 1 else 0
theorem projConeAngleIndicator_def (o u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    projConeAngleIndicator o u θ s t = let rProj := projPlaneVec o u (relTargetVec s t)
      if o ≠ 0 ∧ rProj ≠ 0 ∧
          Real.arccos (⟪o, rProj⟫_ℝ / (‖o‖ * ‖rProj‖)) ≤ θ / 2 then 1 else 0 := rfl
theorem projConeAngleIndicator_eq_zero_or_one (o u : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (s t : EuclideanSpace ℝ (Fin 3)) :
    projConeAngleIndicator o u θ s t = 0 ∨ projConeAngleIndicator o u θ s t = 1 := by
  rw [projConeAngleIndicator_def]; dsimp only; split_ifs <;> simp
@[grind =] theorem projConeAngleIndicator_eq_one_iff (o u : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) (s t : EuclideanSpace ℝ (Fin 3)) :
    projConeAngleIndicator o u θ s t = 1 ↔ let rProj := projPlaneVec o u (relTargetVec s t)
      o ≠ 0 ∧ rProj ≠ 0 ∧ Real.arccos (⟪o, rProj⟫_ℝ / (‖o‖ * ‖rProj‖)) ≤ θ / 2 := by
  rw [projConeAngleIndicator_def]; dsimp only
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false zero_ne_one h]
private lemma arccos_proj_le_iff {o rP : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (ho : ‖o‖ = 1) (hrP : rP ≠ 0) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    Real.arccos (⟪o, rP⟫_ℝ / (‖o‖ * ‖rP‖)) ≤ θ / 2 ↔ ‖rP‖ * Real.cos (θ / 2) ≤ ⟪o, rP⟫_ℝ := by
  have hp : 0 < ‖rP‖ := norm_pos_iff.mpr hrP
  have hden : 0 < ‖o‖ * ‖rP‖ := mul_pos (by rw [ho]; exact zero_lt_one) hp
  have hm₁ : ⟪o, rP⟫_ℝ / (‖o‖ * ‖rP‖) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hden, div_le_one hden]
    exact abs_real_inner_le_norm o rP
  have hm₂ : Real.cos (θ / 2) ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcos : Real.arccos (Real.cos (θ / 2)) = θ / 2 := Real.arccos_cos (by linarith) (by linarith)
  conv_lhs => rw [← hcos]
  rw [Real.strictAntiOn_arccos.le_iff_ge hm₁ hm₂, ho, one_mul, le_div_iff₀ hp, mul_comm]
/-- Inner-product equivalence for `projConeAngleIndicator` when `(o, u)` is orthonormal. -/
theorem projConeAngleIndicator_eq_one_iff_inner {o u s t : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    projConeAngleIndicator o u θ s t = 1 ↔
      (⟪o, relTargetVec s t⟫_ℝ ≠ 0 ∨ ⟪u, relTargetVec s t⟫_ℝ ≠ 0) ∧
        ‖projPlaneVec o u (relTargetVec s t)‖ * Real.cos (θ / 2) ≤ ⟪o, relTargetVec s t⟫_ℝ := by
  set r := relTargetVec s t; set rProj := projPlaneVec o u r
  have ho_ne : o ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ho; norm_num at ho
  have hr_ne : rProj ≠ 0 ↔ ⟪o, r⟫_ℝ ≠ 0 ∨ ⟪u, r⟫_ℝ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, ← sq_eq_zero_iff, projPlaneVec_norm_sq ho hu hou]; constructor
    · intro h; by_contra h0; push Not at h0; exact h (by simp [h0.1, h0.2])
    · intro h hsq; rcases h with h1 | h2 <;>
        [exact h1 (by nlinarith [sq_nonneg ⟪u, r⟫_ℝ]); exact h2 (by nlinarith [sq_nonneg ⟪o, r⟫_ℝ])]
  rw [projConeAngleIndicator_eq_one_iff]; dsimp only; constructor
  · rintro ⟨_, hrp, harc⟩; exact ⟨hr_ne.mp hrp, by
      simpa [inner_projPlaneVec_left ho hu hou] using (arccos_proj_le_iff ho hrp hθ0 hθ2).mp harc⟩
  · rintro ⟨hxy, hle⟩; have hrp := hr_ne.mpr hxy
    refine ⟨ho_ne, hrp, (arccos_proj_le_iff ho hrp hθ0 hθ2).mpr ?_⟩
    rwa [inner_projPlaneVec_left ho hu hou]
/-- Tangent-cone equivalence for `projConeAngleIndicator` when `(o, u)` is orthonormal and
`0 < θ < π`. -/
theorem projConeAngleIndicator_eq_one_iff_tan {o u s t : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hou : ⟪o, u⟫_ℝ = 0) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    projConeAngleIndicator o u θ s t = 1 ↔ 0 < ⟪o, relTargetVec s t⟫_ℝ ∧
        |⟪u, relTargetVec s t⟫_ℝ| ≤ ⟪o, relTargetVec s t⟫_ℝ * Real.tan (θ / 2) := by
  rw [projConeAngleIndicator_eq_one_iff_inner ho hu hou hθ0.le (by linarith [Real.pi_pos])]
  set a := ⟪o, relTargetVec s t⟫_ℝ; set b := ⟪u, relTargetVec s t⟫_ℝ
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : ‖projPlaneVec o u (relTargetVec s t)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), projPlaneVec_norm_sq ho hu hou]
  rw [hn, Real.tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hcos]; constructor
  · rintro ⟨hxy, hle⟩
    have hsqp : 0 < a ^ 2 + b ^ 2 := by rcases hxy with h1 | h2 <;> positivity
    have ha : 0 < a := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hsqp) hcos) hle
    have hsq : (a ^ 2 + b ^ 2) * Real.cos (θ / 2) ^ 2 ≤ a ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hle 2; rwa [mul_pow, Real.sq_sqrt hsqp.le] at h1
    have htrig : (|b| * Real.cos (θ / 2)) ^ 2 ≤ (a * Real.sin (θ / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    exact ⟨ha, by nlinarith [htrig, mul_nonneg (abs_nonneg b) hcos.le, mul_nonneg ha.le hsin.le]⟩
  · rintro ⟨ha, hle⟩; refine ⟨Or.inl ha.ne', ?_⟩
    have hsq : (Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (θ / 2)) ^ 2 ≤ a ^ 2 := by
      have h1 : (|b| * Real.cos (θ / 2)) ^ 2 ≤ (a * Real.sin (θ / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      rw [mul_pow, mul_pow, sq_abs] at h1; rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2), hcos]
/-- PTZ-coupled 3D surveillance indicator enforcing `cam.minRange ≤ dist s t ≤ cam.maxRange`,
separate horizontal and vertical projected angular cones (`cam.horizFOV` along `(o, uH)` and
`cam.vertFOV` along `(o, uV)`), and inclination bound `βReq`. -/
@[expose] noncomputable def ptzSurveillanceIndicator (cam : PTZCamera) (βReq : ℝ)
    (o uH uV s t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rangeIndicator cam.minRange cam.maxRange s t * projConeAngleIndicator o uH cam.horizFOV s t *
    projConeAngleIndicator o uV cam.vertFOV s t * inclinationIndicator βReq s t
theorem ptzSurveillanceIndicator_def (cam : PTZCamera) (βReq : ℝ)
    (o uH uV s t : EuclideanSpace ℝ (Fin 3)) :
    ptzSurveillanceIndicator cam βReq o uH uV s t =
      rangeIndicator cam.minRange cam.maxRange s t * projConeAngleIndicator o uH cam.horizFOV s t *
        projConeAngleIndicator o uV cam.vertFOV s t * inclinationIndicator βReq s t := rfl
@[grind =] theorem ptzSurveillanceIndicator_eq_one_iff (cam : PTZCamera) (βReq : ℝ)
    (o uH uV s t : EuclideanSpace ℝ (Fin 3)) :
    ptzSurveillanceIndicator cam βReq o uH uV s t = 1 ↔
      rangeIndicator cam.minRange cam.maxRange s t = 1 ∧
      projConeAngleIndicator o uH cam.horizFOV s t = 1 ∧
      projConeAngleIndicator o uV cam.vertFOV s t = 1 ∧ inclinationIndicator βReq s t = 1 := by
  rw [ptzSurveillanceIndicator_def]
  rcases rangeIndicator_eq_zero_or_one cam.minRange cam.maxRange s t with h1 | h1 <;>
    rcases projConeAngleIndicator_eq_zero_or_one o uH cam.horizFOV s t with h2 | h2 <;>
    rcases projConeAngleIndicator_eq_zero_or_one o uV cam.vertFOV s t with h3 | h3 <;>
    rcases inclinationIndicator_eq_zero_or_one βReq s t with h4 | h4 <;> simp [h1, h2, h3, h4]
/-- Rectangular perspective-frustum characterization of `ptzSurveillanceIndicator`. -/
theorem ptzSurveillanceIndicator_eq_one_iff_frustum {cam : PTZCamera} (hcam : cam.IsPhysical)
    {βReq : ℝ} {o uH uV s t : EuclideanSpace ℝ (Fin 3)} (ho : ‖o‖ = 1) (huH : ‖uH‖ = 1)
    (huV : ‖uV‖ = 1) (hoH : ⟪o, uH⟫_ℝ = 0) (hoV : ⟪o, uV⟫_ℝ = 0) :
    ptzSurveillanceIndicator cam βReq o uH uV s t = 1 ↔
      (cam.minRange ≤ dist s t ∧ dist s t ≤ cam.maxRange) ∧ 0 < ⟪o, relTargetVec s t⟫_ℝ ∧
      |⟪uH, relTargetVec s t⟫_ℝ| ≤
        ⟪o, relTargetVec s t⟫_ℝ * (cam.sensorWidth / (2 * cam.focalLength)) ∧
      |⟪uV, relTargetVec s t⟫_ℝ| ≤
        ⟪o, relTargetVec s t⟫_ℝ * (cam.sensorLength / (2 * cam.focalLength)) ∧
      s ≠ t ∧ Real.arccos ((s 2 - t 2) / dist s t) ≤ βReq := by
  have hfH := cam.horizFOV_mem_Ioo hcam; have hfV := cam.vertFOV_mem_Ioo hcam
  rw [ptzSurveillanceIndicator_eq_one_iff, rangeIndicator_eq_one_iff,
    projConeAngleIndicator_eq_one_iff_tan ho huH hoH hfH.1 hfH.2,
    projConeAngleIndicator_eq_one_iff_tan ho huV hoV hfV.1 hfV.2,
    inclinationIndicator_eq_one_iff, cam.tan_half_horizFOV, cam.tan_half_vertFOV]; tauto
/-- The inscribed isotropic circular cone is contained in `ptzSurveillanceIndicator`. -/
theorem ptzSurveillanceIndicator_eq_one_of_minCone {cam : PTZCamera} (hcam : cam.IsPhysical)
    {βReq : ℝ} {o uH uV s t : EuclideanSpace ℝ (Fin 3)} (ho : ‖o‖ = 1) (huH : ‖uH‖ = 1)
    (huV : ‖uV‖ = 1) (hoH : ⟪o, uH⟫_ℝ = 0) (hoV : ⟪o, uV⟫_ℝ = 0)
    (hcone : surveillanceIndicator cam.minRange cam.maxRange
      (min cam.horizFOV cam.vertFOV) βReq o s t = 1) :
    ptzSurveillanceIndicator cam βReq o uH uV s t = 1 := by
  rw [surveillanceIndicator_eq_one_iff] at hcone; rcases hcone with ⟨hr, ⟨_, hst, harc⟩, hinc⟩
  have hfH := cam.horizFOV_mem_Ioo hcam; have hfV := cam.vertFOV_mem_Ioo hcam
  have hmin0 : 0 ≤ min cam.horizFOV cam.vertFOV := le_min hfH.1.le hfV.1.le
  have hmin_lt : min cam.horizFOV cam.vertFOV < Real.pi := (min_le_left _ _).trans_lt hfH.2
  have hinner : ‖relTargetVec s t‖ * Real.cos (min cam.horizFOV cam.vertFOV / 2) ≤
      ⟪o, relTargetVec s t⟫_ℝ := by
    rw [← coneAngleIndicator_eq_one_iff_inner ho hst hmin0 (by linarith [Real.pi_pos, hmin_lt]),
      coneAngleIndicator_eq_one_iff]
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at ho; norm_num at ho, hst, harc⟩
  have hproj : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ⟪o, u⟫_ℝ = 0 → ∀ θ : ℝ,
      min cam.horizFOV cam.vertFOV ≤ θ → θ < Real.pi → projConeAngleIndicator o u θ s t = 1 := by
    intro u hu hou θ hle hθπ
    rw [projConeAngleIndicator_eq_one_iff_inner ho hu hou (hmin0.trans hle)
      (by linarith [Real.pi_pos, hθπ])]
    have hcos_le : Real.cos (θ / 2) ≤ Real.cos (min cam.horizFOV cam.vertFOV / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos, hθπ]) (by linarith)
    have hp_le : ‖projPlaneVec o u (relTargetVec s t)‖ ≤ ‖relTargetVec s t‖ := by
      have hsq : ‖projPlaneVec o u (relTargetVec s t)‖ ^ 2 ≤ ‖relTargetVec s t‖ ^ 2 := by
        rw [projPlaneVec_norm_sq ho hu hou]; exact projPlaneVec_sq_le_norm_sq ho hu hou
      nlinarith [norm_nonneg (projPlaneVec o u (relTargetVec s t)), norm_nonneg (relTargetVec s t)]
    have hcp : 0 < Real.cos (min cam.horizFOV cam.vertFOV / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [lt_min hfH.1 hfV.1], by linarith [hmin_lt]⟩
    have ha_ne : ⟪o, relTargetVec s t⟫_ℝ ≠ 0 := by
      have hrp : 0 < ‖relTargetVec s t‖ := by rw [norm_relTargetVec_eq_dist]; exact dist_pos.mpr hst
      linarith [mul_pos hrp hcp]
    have hcp2 : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmin0, hle], by linarith [Real.pi_pos, hθπ]⟩
    exact ⟨Or.inl ha_ne, (mul_le_mul hp_le hcos_le hcp2 (norm_nonneg _)).trans hinner⟩
  rw [ptzSurveillanceIndicator_eq_one_iff, rangeIndicator_eq_one_iff,
    inclinationIndicator_eq_one_iff]
  exact ⟨hr, hproj uH huH hoH cam.horizFOV (min_le_left _ _) hfH.2,
    hproj uV huV hoV cam.vertFOV (min_le_right _ _) hfV.2, hinc⟩
/-- Horizontal off-axis witness strictly separating `ptzSurveillanceIndicator` from the
inscribed isotropic cone of aperture `min cam.horizFOV cam.vertFOV`. -/
theorem ptzSurveillanceIndicator_strict_frustum_witness :
    let cam : PTZCamera := { PTZCamera.samplePTZCamera with tiltAngle := 0 }
    let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 10]
    let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 5 / 2, 10]
    ptzSurveillanceIndicator cam (Real.pi / 2) cam.opticalAxis cam.horizAxis cam.vertAxis s t = 1 ∧
      surveillanceIndicator cam.minRange cam.maxRange
        (min cam.horizFOV cam.vertFOV) (Real.pi / 2) cam.opticalAxis s t = 0 := by
  dsimp only; let cam : PTZCamera := { PTZCamera.samplePTZCamera with tiltAngle := 0 }
  let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 10]
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 5 / 2, 10]
  have hcam : cam.IsPhysical := PTZCamera.samplePTZCamera_isPhysical
  have ho : cam.opticalAxis = WithLp.toLp 2 ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [PTZCamera.opticalAxis, cam, PTZCamera.samplePTZCamera]
  have huH : cam.horizAxis = WithLp.toLp 2 ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [PTZCamera.horizAxis, cam, PTZCamera.samplePTZCamera]
  have huV : cam.vertAxis = WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [PTZCamera.vertAxis, cam, PTZCamera.samplePTZCamera]
  have hio : ⟪cam.opticalAxis, relTargetVec s t⟫_ℝ = 10 := by
    simp [ho, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      relTargetVec_def, s, t]
  have hiH : ⟪cam.horizAxis, relTargetVec s t⟫_ℝ = 5 / 2 := by
    simp [huH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      relTargetVec_def, s, t]
  have hiV : ⟪cam.vertAxis, relTargetVec s t⟫_ℝ = 0 := by
    simp [huV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      relTargetVec_def, s, t]
  have hdsq : dist s t ^ 2 = 425 / 4 := by
    rw [dist_eq_sqrt_coords, Real.sq_sqrt (by positivity)]; simp [s, t]; norm_num
  have hst : s ≠ t := fun h ↦ by have := congrArg (· 0) h; simp [s, t] at this
  have hdp : 0 < dist s t := dist_pos.mpr hst
  have hdr : cam.minRange ≤ dist s t ∧ dist s t ≤ cam.maxRange := by
    rw [PTZCamera.minRange_def, PTZCamera.maxRange_def]; simp only [cam, PTZCamera.samplePTZCamera]
    constructor <;> nlinarith
  refine ⟨?_, ?_⟩
  · rw [ptzSurveillanceIndicator_eq_one_iff_frustum hcam cam.norm_opticalAxis cam.norm_horizAxis
      cam.norm_vertAxis cam.inner_opticalAxis_horizAxis cam.inner_opticalAxis_vertAxis]
    refine ⟨hdr, by linarith, ?_, ?_, hst, ?_⟩
    · rw [hio, hiH]; simp [cam, PTZCamera.samplePTZCamera]; norm_num
    · rw [hio, hiV]; simp [cam, PTZCamera.samplePTZCamera]; norm_num
    · simp
  · by_contra hne
    have h1 := (surveillanceIndicator_eq_zero_or_one cam.minRange cam.maxRange
      (min cam.horizFOV cam.vertFOV) (Real.pi / 2) cam.opticalAxis s t).resolve_left hne
    rw [surveillanceIndicator_def] at h1
    have hc1 : coneAngleIndicator cam.opticalAxis (min cam.horizFOV cam.vertFOV) s t = 1 := by
      have hr := rangeIndicator_eq_zero_or_one cam.minRange cam.maxRange s t
      have hc := coneAngleIndicator_eq_zero_or_one cam.opticalAxis
        (min cam.horizFOV cam.vertFOV) s t
      have hi := inclinationIndicator_eq_zero_or_one (Real.pi / 2) s t
      rcases hr with ha | ha <;> rcases hc with hb | hb <;> rcases hi with hc' | hc'
      · simp [ha, hb, hc'] at h1
      · simp [ha, hb, hc'] at h1
      · exact hb
      · exact hb
      · simp [ha, hb, hc'] at h1
      · simp [ha, hb, hc'] at h1
      · exact hb
      · exact hb
    have hfH := cam.horizFOV_mem_Ioo hcam; have hfV := cam.vertFOV_mem_Ioo hcam
    have hmin_in := (coneAngleIndicator_eq_one_iff_inner cam.norm_opticalAxis hst
      (le_min hfH.1.le hfV.1.le)
      ((min_le_left _ _).trans (hfH.2.le.trans (by linarith [Real.pi_pos])))).mp hc1
    have hcos_v : Real.cos (cam.vertFOV / 2) = 1 / Real.sqrt (1 + (1 / 5 : ℝ) ^ 2) := by
      rw [PTZCamera.vertFOV_def, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan]
      simp [cam, PTZCamera.samplePTZCamera]; norm_num
    have hmin_eq : min cam.horizFOV cam.vertFOV = cam.vertFOV := by
      refine min_eq_right ?_; rw [PTZCamera.horizFOV_def, PTZCamera.vertFOV_def]
      exact mul_le_mul_of_nonneg_left
        (Real.arctan_mono (by simp [cam, PTZCamera.samplePTZCamera]; norm_num)) two_pos.le
    rw [hmin_eq, hcos_v, norm_relTargetVec_eq_dist, hio] at hmin_in
    have hsq1 : (dist s t * (1 / Real.sqrt (1 + (1 / 5 : ℝ) ^ 2))) ^ 2 ≤ 10 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmin_in 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), hdsq] at hsq1; norm_num at hsq1
/-- **Surveillance angular-interval counterexample**: at $o = \pi$ and $\theta_H = \pi / 3$, an
on-axis target yields relative angle $\delta = \arccos(1) = 0 \notin [5\pi / 6, 7\pi / 6]$. -/
theorem erratum_eqn1_onAxis_false :
    let oAngle : ℝ := Real.pi; let θH : ℝ := Real.pi / 3
    let oVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.cos oAngle, Real.sin oAngle, 0]
    let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]; let t := s + oVec
    ‖oVec‖ = 1 ∧ Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) = 0 ∧
      ¬ (oAngle - θH / 2 ≤ Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) ∧
          Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) ≤ oAngle + θH / 2) ∧
      coneAngleIndicator oVec θH s t = 1 := by
  dsimp only
  let oVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.cos Real.pi, Real.sin Real.pi, 0]
  let s : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]; let t := s + oVec
  have hnorm_sq : ‖oVec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]; simp only [oVec, Real.cos_pi, Real.sin_pi, star_trivial]; norm_num
  have hnorm : ‖oVec‖ = 1 := by nlinarith [norm_nonneg oVec]
  have hr : relTargetVec s t = oVec := by rw [relTargetVec_def, add_sub_cancel_left]
  have harccos : Real.arccos (⟪oVec, relTargetVec s t⟫_ℝ / ‖relTargetVec s t‖) = 0 := by
    rw [hr, real_inner_self_eq_norm_sq, hnorm, one_pow, div_one, Real.arccos_one]
  have ho_ne : oVec ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hst : s ≠ t := fun h0 ↦
    ho_ne (by rw [← hr, relTargetVec_def, ← h0, sub_self])
  refine ⟨hnorm, harccos, fun ⟨hlo, _⟩ ↦ by rw [harccos] at hlo; linarith [Real.pi_pos], ?_⟩
  rw [coneAngleIndicator_eq_one_iff]; refine ⟨ho_ne, hst, ?_⟩
  rw [hnorm, one_mul, harccos]; linarith [Real.pi_pos]

/-! ### Section 3.3: 3D Cuboid Obstacles, Occluded Shadow Area, and Clipped Sensing Regions -/

/-- Axis-aligned 3D cuboid obstacle with offsets $(l, d)$, extents $(a, b)$, and height $c$. -/
@[ext]
structure CuboidObstacle where
  /-- Horizontal $x$-offset $l$ from the sensor pole. -/
  offsetX : ℝ
  /-- Horizontal $y$-offset $d$ from the sensor pole. -/
  offsetY : ℝ
  /-- Obstacle extent $a$ along the $x$-axis. -/
  lenX : ℝ
  /-- Obstacle extent $b$ along the $y$-axis. -/
  lenY : ℝ
  /-- Obstacle height $c$ along the $z$-axis. -/
  height : ℝ

namespace CuboidObstacle
/-- Physical admissibility of a cuboid obstacle: `l, d ≥ 0` and `a, b, c > 0`. -/
def IsPhysical (obs : CuboidObstacle) : Prop :=
  0 ≤ obs.offsetX ∧ 0 ≤ obs.offsetY ∧ 0 < obs.lenX ∧ 0 < obs.lenY ∧ 0 < obs.height
@[grind =]
theorem isPhysical_iff (obs : CuboidObstacle) : obs.IsPhysical ↔ 0 ≤ obs.offsetX ∧
    0 ≤ obs.offsetY ∧ 0 < obs.lenX ∧ 0 < obs.lenY ∧ 0 < obs.height := by rfl
/-- Concrete cuboid obstacle instance witnessing `CuboidObstacle.IsPhysical`. -/
def sampleCuboid : CuboidObstacle := ⟨2, 3, 4, 5, 2⟩
/-- `sampleCuboid` satisfies `CuboidObstacle.IsPhysical`. -/
theorem sampleCuboid_isPhysical : sampleCuboid.IsPhysical := by simp [isPhysical_iff, sampleCuboid]
end CuboidObstacle

/-- Closed 3D box `[l, l + a] × [d, d + b] × [0, c]` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def cuboidBox3D (obs : CuboidObstacle) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
       q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.cuboidBox3D`. -/
theorem cuboidBox3D_def (obs : CuboidObstacle) :
    cuboidBox3D obs = {q | q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height} := rfl
@[grind =]
theorem mem_cuboidBox3D_iff {obs : CuboidObstacle} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ cuboidBox3D obs ↔ q 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      q 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧ q 2 ∈ Set.Icc 0 obs.height := Iff.rfl
/-- `cuboidBox3D obs` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_cuboidBox3D (obs : CuboidObstacle) : IsClosed (cuboidBox3D obs) := by
  rw [cuboidBox3D_def obs]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)))
/-- `cuboidBox3D obs` is Borel measurable. -/
theorem measurableSet_cuboidBox3D (obs : CuboidObstacle) : MeasurableSet (cuboidBox3D obs) :=
  (isClosed_cuboidBox3D obs).measurableSet
private noncomputable def rayPoint3D (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]
private lemma rayPoint3D_mem_cuboidBox3D_iff {obs : CuboidObstacle} {h t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    rayPoint3D h p t ∈ cuboidBox3D obs ↔
      t * p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
      t * p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) ∧
      (1 - t) * h ∈ Set.Icc 0 obs.height := by
  have h0 : rayPoint3D h p t 0 = t * p 0 := by simp [rayPoint3D]
  have h1 : rayPoint3D h p t 1 = t * p 1 := by simp [rayPoint3D]
  have h2 : rayPoint3D h p t 2 = (1 - t) * h := by simp [rayPoint3D]
  rw [mem_cuboidBox3D_iff, h0, h1, h2]
/-- Ground shadow cast by `obs` from `(0, 0, h)` outside `[l, l + a] × [d, d + b]`. -/
@[expose] noncomputable def cuboidGroundShadow (obs : CuboidObstacle) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
          p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
       ∃ t ∈ Set.Icc (0 : ℝ) 1,
         ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
           cuboidBox3D obs}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.cuboidGroundShadow`. -/
theorem cuboidGroundShadow_def (obs : CuboidObstacle) (h : ℝ) :
    cuboidGroundShadow obs h =
      {p | ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
              p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
           ∃ t ∈ Set.Icc (0 : ℝ) 1,
             ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
               cuboidBox3D obs} := rfl
@[grind =]
theorem mem_cuboidGroundShadow_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cuboidGroundShadow obs h ↔
      ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
         p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) • WithLp.toLp 2 ![0, 0, h] + t • WithLp.toLp 2 ![p 0, p 1, 0]) ∈
          cuboidBox3D obs := Iff.rfl

/-- Unconditional Borel measurability of `cuboidGroundShadow obs h`. -/
theorem measurableSet_cuboidGroundShadow (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (cuboidGroundShadow obs h) := by
  let foot : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
         p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)}
  have hfoot : IsClosed foot :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let rayMap : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ (1 - (q.2 : ℝ)) • WithLp.toLp 2 ![0, 0, h] +
      (q.2 : ℝ) • WithLp.toLp 2 ![q.1 0, q.1 1, 0]
  have hgp : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> [exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0;
      exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1; exact continuous_const]
  have hray_cont : Continuous rayMap :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_snd).smul (hgp.comp continuous_fst))
  have hproj : IsClosed (Prod.fst '' (rayMap ⁻¹' cuboidBox3D obs)) :=
    isClosedMap_fst_of_compactSpace _ ((isClosed_cuboidBox3D obs).preimage hray_cont)
  rw [show cuboidGroundShadow obs h = footᶜ ∩ (Prod.fst '' (rayMap ⁻¹' cuboidBox3D obs)) from by
    ext p; simp only [mem_cuboidGroundShadow_iff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
      mem_image, mem_preimage, rayMap, foot]
    exact and_congr_right fun _ ↦ ⟨fun ⟨t, ht, hb⟩ ↦ ⟨(p, ⟨t, ht⟩), hb, rfl⟩,
      fun ⟨⟨_, ⟨t, ht⟩⟩, hb, rfl⟩ ↦ ⟨t, ht, hb⟩⟩]
  exact hfoot.isOpen_compl.measurableSet.inter hproj.measurableSet

/-- First occluded trapezoidal region $O_1$ cast across the face $x = l + a$. -/
@[expose] def trapezoidO1 (obs : CuboidObstacle) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
       p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
               ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0)}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.trapezoidO1`. -/
theorem trapezoidO1_def (obs : CuboidObstacle) (h : ℝ) : trapezoidO1 obs h =
    {p | p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
      p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
        ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0)} := rfl
@[grind =]
theorem mem_trapezoidO1_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO1 obs h ↔
      p 0 ∈ Set.Icc (obs.offsetX + obs.lenX) (h / (h - obs.height) * (obs.offsetX + obs.lenX)) ∧
      p 1 ∈ Set.Icc (obs.offsetY / (obs.offsetX + obs.lenX) * p 0)
               ((obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * p 0) := Iff.rfl

/-- Second occluded trapezoidal region $O_2$ cast across the face $y = d + b$. -/
@[expose] def trapezoidO2 (obs : CuboidObstacle) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
       p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
               ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1)}
/-- Definitional unfolding of `Papers.arxiv_2607_11449.trapezoidO2`. -/
theorem trapezoidO2_def (obs : CuboidObstacle) (h : ℝ) : trapezoidO2 obs h =
    {p | p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
      p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
        ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1)} := rfl
@[grind =]
theorem mem_trapezoidO2_iff {obs : CuboidObstacle} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO2 obs h ↔
      p 1 ∈ Set.Icc (obs.offsetY + obs.lenY) (h / (h - obs.height) * (obs.offsetY + obs.lenY)) ∧
      p 0 ∈ Set.Icc (obs.offsetX / (obs.offsetY + obs.lenY) * p 1)
               ((obs.offsetX + obs.lenX) / (obs.offsetY + obs.lenY) * p 1) := Iff.rfl

private noncomputable def swapPlanarLI :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPoint (p 1) (p 0); invFun p := planarPoint (p 1) (p 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  left_inv _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  right_inv _ := by ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
  norm_map' v := by
    have hsq : ‖planarPoint (v 1) (v 0)‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarPoint_apply_zero,
        planarPoint_apply_one, add_comm]
    change ‖planarPoint (v 1) (v 0)‖ = ‖v‖
    nlinarith [norm_nonneg (planarPoint (v 1) (v 0)), norm_nonneg v]
@[simp] private lemma swapPlanarLI_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlanarLI p 0 = p 1 := planarPoint_apply_zero _ _
@[simp] private lemma swapPlanarLI_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    swapPlanarLI p 1 = p 0 := planarPoint_apply_one _ _
private def swapObstacle (obs : CuboidObstacle) : CuboidObstacle :=
  ⟨obs.offsetY, obs.offsetX, obs.lenY, obs.lenX, obs.height⟩
private lemma isPhysical_swapObstacle {obs : CuboidObstacle} (hobs : obs.IsPhysical) :
    (swapObstacle obs).IsPhysical := by
  rcases hobs with ⟨hl, hd, ha, hb, hc⟩; exact ⟨hd, hl, hb, ha, hc⟩
private lemma mem_trapezoidO2_iff_swap {obs : CuboidObstacle} {h : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ trapezoidO2 obs h ↔ swapPlanarLI p ∈ trapezoidO1 (swapObstacle obs) h := by
  simp [swapObstacle, mem_trapezoidO2_iff, mem_trapezoidO1_iff]
private lemma swapPlanarLI_rayPoint3D_mem_iff {obs : CuboidObstacle} {h t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    rayPoint3D h (swapPlanarLI p) t ∈ cuboidBox3D (swapObstacle obs) ↔
      rayPoint3D h p t ∈ cuboidBox3D obs := by
  rw [rayPoint3D_mem_cuboidBox3D_iff, rayPoint3D_mem_cuboidBox3D_iff]
  simp only [swapObstacle, swapPlanarLI_apply_zero, swapPlanarLI_apply_one]; tauto
/-- `trapezoidO1 obs h` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_trapezoidO1 (obs : CuboidObstacle) (h : ℝ) : IsClosed (trapezoidO1 obs h) := by
  rw [trapezoidO1_def obs h]
  have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage hc0).inter ((isClosed_le (continuous_const.mul hc0) hc1).inter
    (isClosed_le hc1 (continuous_const.mul hc0)))
/-- `trapezoidO1 obs h` is Borel measurable. -/
theorem measurableSet_trapezoidO1 (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (trapezoidO1 obs h) := (isClosed_trapezoidO1 obs h).measurableSet
/-- `trapezoidO2 obs h` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_trapezoidO2 (obs : CuboidObstacle) (h : ℝ) : IsClosed (trapezoidO2 obs h) := by
  rw [show trapezoidO2 obs h = swapPlanarLI ⁻¹' trapezoidO1 (swapObstacle obs) h from by
    ext p; exact mem_trapezoidO2_iff_swap]
  exact (isClosed_trapezoidO1 (swapObstacle obs) h).preimage swapPlanarLI.continuous
/-- `trapezoidO2 obs h` is Borel measurable. -/
theorem measurableSet_trapezoidO2 (obs : CuboidObstacle) (h : ℝ) :
    MeasurableSet (trapezoidO2 obs h) := (isClosed_trapezoidO2 obs h).measurableSet
private lemma mem_trapezoidO1_ray_hit {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ trapezoidO1 obs h) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, rayPoint3D h p t ∈ cuboidBox3D obs := by
  rcases hobs with ⟨hl_nn, _, ha_pos, _, hc_pos⟩
  have hhc := sub_pos.mpr hh; have hh_pos := hc_pos.trans hh
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  rcases mem_trapezoidO1_iff.mp hp with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
  have hx_pos := lt_of_lt_of_le hla_pos hx_lo
  refine ⟨(obs.offsetX + obs.lenX) / p 0,
    ⟨div_nonneg hla_pos.le hx_pos.le, (div_le_one hx_pos).mpr hx_lo⟩, ?_⟩
  rw [rayPoint3D_mem_cuboidBox3D_iff]
  rw [div_mul_eq_mul_div, div_le_iff₀ hla_pos] at hy_lo
  rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos] at hy_hi
  have ht_lo : (h - obs.height) / h ≤ (obs.offsetX + obs.lenX) / p 0 := by
    rw [div_le_div_iff₀ hh_pos hx_pos]; rw [div_mul_eq_mul_div, le_div_iff₀ hhc] at hx_hi; linarith
  exact ⟨⟨by rw [div_mul_cancel₀ _ hx_pos.ne']; linarith, by rw [div_mul_cancel₀ _ hx_pos.ne']⟩,
    ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos]; linarith,
      by rw [div_mul_eq_mul_div, div_le_iff₀ hx_pos]; linarith⟩,
    ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx_lo)) hh_pos.le,
      by have hmul := (div_le_iff₀ hh_pos).mp ht_lo; linarith⟩⟩
private lemma ray_hit_slope_mem_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) {p : EuclideanSpace ℝ (Fin 2)}
    (hnf : ¬ (p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
        p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)))
    {t : ℝ} (ht_le1 : t ≤ 1) (hbox : rayPoint3D h p t ∈ cuboidBox3D obs)
    (hslope : (obs.offsetX + obs.lenX) * p 1 ≤ (obs.offsetY + obs.lenY) * p 0) :
    p ∈ trapezoidO1 obs h := by
  rcases hobs with ⟨hl_nn, hd_nn, ha_pos, hb_pos, hc_pos⟩
  have hhc := sub_pos.mpr hh; have hh_pos := hc_pos.trans hh
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  have hdb_pos := add_pos_of_nonneg_of_pos hd_nn hb_pos
  rw [rayPoint3D_mem_cuboidBox3D_iff] at hbox
  rcases hbox with ⟨⟨htx_lo, htx_hi⟩, ⟨hty_lo, hty_hi⟩, ⟨_, htz_hi⟩⟩
  have ht_lo : (h - obs.height) / h ≤ t := (div_le_iff₀ hh_pos).mpr (by linarith)
  have ht_pos := lt_of_lt_of_le (div_pos hhc hh_pos) ht_lo
  have hgt : obs.offsetX + obs.lenX < p 0 ∨ obs.offsetY + obs.lenY < p 1 := by
    by_contra hle; push Not at hle
    exact hnf ⟨⟨htx_lo.trans (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right
      (hl_nn.trans htx_lo) ht_pos) ht_le1), hle.1⟩, ⟨hty_lo.trans (mul_le_of_le_one_left
      (nonneg_of_mul_nonneg_right (hd_nn.trans hty_lo) ht_pos) ht_le1), hle.2⟩⟩
  have hx_gt : obs.offsetX + obs.lenX < p 0 := by
    by_contra hx_le; push Not at hx_le; rcases hgt with hlt | hyt
    · linarith
    · linarith [mul_le_mul_of_nonneg_left hx_le hdb_pos.le, mul_lt_mul_of_pos_left hyt hla_pos]
  have hx_le : p 0 ≤ h / (h - obs.height) * (obs.offsetX + obs.lenX) := by
    have h1 := (mul_le_mul_of_nonneg_right ht_lo (hla_pos.le.trans hx_gt.le)).trans htx_hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hh_pos] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hhc]
    linarith
  have hy_lo : obs.offsetY / (obs.offsetX + obs.lenX) * p 0 ≤ p 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hla_pos]
    linarith [mul_le_mul_of_nonneg_right hty_lo (hla_pos.le.trans hx_gt.le),
      mul_le_mul_of_nonneg_right htx_hi (nonneg_of_mul_nonneg_right (hd_nn.trans hty_lo) ht_pos)]
  exact ⟨⟨hx_gt.le, hx_le⟩, ⟨hy_lo, by rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos]; linarith⟩⟩
/-- Exact set characterization of `cuboidGroundShadow obs h`: `(trapezoidO1 ∪ trapezoidO2)`
minus the obstacle footprint `[l, l + a] × [d, d + b]`. -/
theorem cuboidGroundShadow_eq_union_sdiff {obs : CuboidObstacle} {h : ℝ}
    (hobs : obs.IsPhysical) (hh : obs.height < h) :
    cuboidGroundShadow obs h = (trapezoidO1 obs h ∪ trapezoidO2 obs h) \
      {p | p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
           p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY)} := by
  ext p; simp only [mem_cuboidGroundShadow_iff, mem_sdiff, mem_union, mem_ofPred_eq,
    and_comm (a := ¬ _)]
  refine and_congr_left fun hnf ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht01, hbox⟩; change rayPoint3D h p t ∈ cuboidBox3D obs at hbox
    by_cases hslope : (obs.offsetX + obs.lenX) * p 1 ≤ (obs.offsetY + obs.lenY) * p 0
    · exact Or.inl (ray_hit_slope_mem_trapezoidO1 hobs hh hnf ht01.2 hbox hslope)
    · right; rw [mem_trapezoidO2_iff_swap]
      exact ray_hit_slope_mem_trapezoidO1 (isPhysical_swapObstacle hobs) hh (by
        simpa [swapObstacle, and_comm] using hnf) ht01.2 (swapPlanarLI_rayPoint3D_mem_iff.mpr hbox)
        (by simp only [swapObstacle, swapPlanarLI_apply_zero, swapPlanarLI_apply_one]; linarith)
  · rintro (hp1 | hp2)
    · exact mem_trapezoidO1_ray_hit hobs hh hp1
    · obtain ⟨t, ht01, hbox'⟩ := mem_trapezoidO1_ray_hit (isPhysical_swapObstacle hobs) hh
        (mem_trapezoidO2_iff_swap.mp hp2)
      exact ⟨t, ht01, swapPlanarLI_rayPoint3D_mem_iff.mp hbox'⟩
/-- Almost-everywhere equality between `cuboidGroundShadow obs h` and `trapezoidO1 obs h ∪
trapezoidO2 obs h`. -/
theorem cuboidGroundShadow_ae_eq_union {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) :
    (cuboidGroundShadow obs h : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      ↑(trapezoidO1 obs h ∪ trapezoidO2 obs h) := by
  have hsub : cuboidGroundShadow obs h ⊆ trapezoidO1 obs h ∪ trapezoidO2 obs h := by
    rw [cuboidGroundShadow_eq_union_sdiff hobs hh]; exact sdiff_subset
  have hdiff : (trapezoidO1 obs h ∪ trapezoidO2 obs h) \ cuboidGroundShadow obs h ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = obs.offsetX + obs.lenX} ∪
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = obs.offsetY + obs.lenY} := fun p hp ↦ by
    rw [cuboidGroundShadow_eq_union_sdiff hobs hh] at hp
    have hfoot : p 0 ∈ Set.Icc obs.offsetX (obs.offsetX + obs.lenX) ∧
        p 1 ∈ Set.Icc obs.offsetY (obs.offsetY + obs.lenY) := by
      by_contra hnf; exact hp.2 ⟨hp.1, hnf⟩
    rcases hp.1 with hp1 | hp2
    · exact Or.inl (le_antisymm hfoot.1.2 (mem_trapezoidO1_iff.mp hp1).1.1)
    · exact Or.inr (le_antisymm hfoot.2.2 (mem_trapezoidO2_iff.mp hp2).1.1)
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp),
    measure_mono_null hdiff
      (measure_union_null (volume_vertical_line _) (volume_horizontal_line _))⟩
private lemma volume_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume (trapezoidO1 obs h) = ENNReal.ofReal
      (obs.lenY * obs.height * (obs.lenX + obs.offsetX) * (2 * h - obs.height) /
        (2 * (h - obs.height) ^ 2)) := by
  rcases hobs with ⟨hl_nn, _, ha_pos, hb_pos, _⟩
  have hhc := sub_pos.mpr hh; have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  set x₁ := obs.offsetX + obs.lenX; set x₂ := h / (h - obs.height) * x₁
  set m₁ := obs.offsetY / x₁; set m₂ := (obs.offsetY + obs.lenY) / x₁
  have hx₁₂ : x₁ ≤ x₂ := le_mul_of_one_le_left hla_pos.le ((one_le_div hhc).mpr (by linarith))
  let T : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc x₁ x₂ ∧ q.2 ∈ Set.Icc (m₁ * q.1) (m₂ * q.1)}
  have hT_meas : MeasurableSet T := (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (measurable_const.mul measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Set.Icc x₁ x₂).indicator (fun x ↦ ENNReal.ofReal ((obs.lenY / x₁) * x)) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc x₁ x₂
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' T = Set.Icc (m₁ * x) (m₂ * x) from by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, hx, true_and], Real.volume_Icc]
      congr 1; simp only [m₁, m₂]; ring
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' T = ∅ from by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, hx, false_and, mem_empty_iff_false],
        measure_empty]
  rw [show trapezoidO1 obs h = planarMeasurableEquiv ⁻¹' T from by
      ext p; simp [T, mem_trapezoidO1_iff, planarMeasurableEquiv_apply, x₁, x₂, m₁, m₂],
    volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]; simp_rw [hsec]
  have hf_int : IntegrableOn (fun x : ℝ ↦ (obs.lenY / x₁) * x) (Set.Icc x₁ x₂) volume :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  have hf_nn : ∀ᵐ x ∂volume.restrict (Set.Icc x₁ x₂), 0 ≤ (obs.lenY / x₁) * x :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (div_nonneg hb_pos.le hla_pos.le) (hla_pos.le.trans hx.1))
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1; rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₁₂,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [x₂, x₁]; field_simp [hhc.ne', hla_pos.ne']; ring
/-- Exact planar Lebesgue area of the first occluded trapezoid `trapezoidO1 obs h`. -/
theorem measureReal_trapezoidO1 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (trapezoidO1 obs h) = obs.lenY * obs.height *
      (obs.lenX + obs.offsetX) * (2 * h - obs.height) / (2 * (h - obs.height) ^ 2) := by
  rcases hobs with ⟨hl, _, ha, hb, hc⟩
  rw [measureReal_def, volume_trapezoidO1 ⟨hl, by assumption, ha, hb, hc⟩ hh, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.le hc.le) (by linarith))
    (by linarith)) (by positivity)
private lemma volume_trapezoidO2 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume (trapezoidO2 obs h) = ENNReal.ofReal
      (obs.lenX * obs.height * (obs.lenY + obs.offsetY) * (2 * h - obs.height) /
        (2 * (h - obs.height) ^ 2)) := by
  have hpre : swapPlanarLI ⁻¹' trapezoidO2 obs h = trapezoidO1 (swapObstacle obs) h := by
    ext p; rw [Set.mem_preimage]; simp [swapObstacle, mem_trapezoidO2_iff, mem_trapezoidO1_iff]
  rw [← (swapPlanarLI.measurePreserving.measure_preimage
    (measurableSet_trapezoidO2 obs h).nullMeasurableSet), hpre,
    volume_trapezoidO1 (isPhysical_swapObstacle hobs) hh]; rfl
/-- Exact planar Lebesgue area of the second occluded trapezoid `trapezoidO2 obs h`. -/
theorem measureReal_trapezoidO2 {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (trapezoidO2 obs h) = obs.lenX * obs.height *
      (obs.lenY + obs.offsetY) * (2 * h - obs.height) / (2 * (h - obs.height) ^ 2) := by
  rcases hobs with ⟨_, hd, ha, hb, hc⟩
  rw [measureReal_def, volume_trapezoidO2 ⟨by assumption, hd, ha, hb, hc⟩ hh, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le hc.le) (by linarith))
    (by linarith)) (by positivity)
/-- Intersection of `trapezoidO1 obs h` and `trapezoidO2 obs h` lies along a ray and has measure
zero. -/
theorem volume_trapezoidO1_inter_trapezoidO2 {obs : CuboidObstacle} (hobs : obs.IsPhysical)
    (h : ℝ) : volume (trapezoidO1 obs h ∩ trapezoidO2 obs h) = 0 := by
  rcases hobs with ⟨hl_nn, hd_nn, ha_pos, hb_pos, _⟩
  have hla_pos := add_pos_of_nonneg_of_pos hl_nn ha_pos
  have hdb_pos := add_pos_of_nonneg_of_pos hd_nn hb_pos
  let L : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (obs.offsetY + obs.lenY) * p 0 = (obs.offsetX + obs.lenX) * p 1}
  have hsub : trapezoidO1 obs h ∩ trapezoidO2 obs h ⊆ L := fun p ⟨hp1, hp2⟩ ↦ by
    have h1 := (mem_trapezoidO1_iff.mp hp1).2.2; have h2 := (mem_trapezoidO2_iff.mp hp2).2.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hla_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hdb_pos] at h2
    exact le_antisymm (by linarith) (by linarith)
  let Lp : Set (ℝ × ℝ) := {q | (obs.offsetY + obs.lenY) * q.1 = (obs.offsetX + obs.lenX) * q.2}
  have hLp : MeasurableSet Lp := (isClosed_eq (continuous_const.mul continuous_fst)
    (continuous_const.mul continuous_snd)).measurableSet
  have hL0 : volume L = 0 := by
    have hpre : L = planarMeasurableEquiv ⁻¹' Lp := by
      ext p; simp [L, Lp, planarMeasurableEquiv_apply]
    rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage hLp.nullMeasurableSet,
      Measure.prod_apply hLp]
    simp [fun x : ℝ ↦ show volume (Prod.mk x ⁻¹' Lp) = 0 by
      rw [show Prod.mk x ⁻¹' Lp = {(obs.offsetY + obs.lenY) / (obs.offsetX + obs.lenX) * x} from by
        ext y; simp only [mem_preimage, Lp, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun hxy ↦ by field_simp [hla_pos.ne']; linarith,
          fun hxy ↦ by rw [hxy]; field_simp [hla_pos.ne']⟩, Real.volume_singleton]]
  exact measure_mono_null hsub hL0
/-- Exact planar Lebesgue area of `cuboidGroundShadow obs h`. -/
theorem measureReal_cuboidGroundShadow {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical)
    (hh : obs.height < h) : volume.real (cuboidGroundShadow obs h) =
      obs.height * (2 * h - obs.height) *
        (obs.lenX * obs.offsetY + obs.lenY * obs.offsetX + 2 * obs.lenX * obs.lenY) /
        (2 * (h - obs.height) ^ 2) := by
  have hae := measure_congr (cuboidGroundShadow_ae_eq_union hobs hh)
  have hunion := measure_union₀ (measurableSet_trapezoidO2 obs h).nullMeasurableSet
    (volume_trapezoidO1_inter_trapezoidO2 hobs h)
  have hO1 : volume (trapezoidO1 obs h) ≠ ⊤ := by
    rw [volume_trapezoidO1 hobs hh]; exact ENNReal.ofReal_ne_top
  have hO2 : volume (trapezoidO2 obs h) ≠ ⊤ := by
    rw [volume_trapezoidO2 hobs hh]; exact ENNReal.ofReal_ne_top
  rw [measureReal_def, hae, hunion, ENNReal.toReal_add hO1 hO2, ← measureReal_def,
    ← measureReal_def, measureReal_trapezoidO1 hobs hh, measureReal_trapezoidO2 hobs hh]; ring
/-- Concrete ground-shadow area witness on `sampleCuboid` at sensor height `h = 6`. -/
theorem sampleCuboid_shadow_area_witness :
    volume.real (cuboidGroundShadow CuboidObstacle.sampleCuboid 6) = 155 / 4 := by
  rw [measureReal_cuboidGroundShadow CuboidObstacle.sampleCuboid_isPhysical
    (by simp [CuboidObstacle.sampleCuboid]; norm_num)]
  simp only [CuboidObstacle.sampleCuboid]; norm_num
/-- Effective visible sensing region obtained by clipping `annularSector s r R o θ` against
`occluded` and `excl`. -/
@[expose] def clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  annularSector s r R o θ \ (occluded ∪ excl)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.clippedSensingRegion`. -/
theorem clippedSensingRegion_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    clippedSensingRegion s r R o θ occluded excl =
      annularSector s r R o θ \ (occluded ∪ excl) := rfl
@[grind =] theorem mem_clippedSensingRegion_iff {s p : EuclideanSpace ℝ (Fin 2)}
    {r R o θ : ℝ} {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} :
    p ∈ clippedSensingRegion s r R o θ occluded excl ↔
      p ∈ annularSector s r R o θ ∧ p ∉ occluded ∧ p ∉ excl := by
  simp only [clippedSensingRegion_def, mem_sdiff, mem_union, not_or]
/-- `clippedSensingRegion` is always contained in the unclipped `annularSector`. -/
theorem clippedSensingRegion_subset_annularSector (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    clippedSensingRegion s r R o θ occluded excl ⊆ annularSector s r R o θ := sdiff_subset
/-- Borel measurability of `clippedSensingRegion`. -/
theorem measurableSet_clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} (hoccl : MeasurableSet occluded)
    (hexcl : MeasurableSet excl) : MeasurableSet (clippedSensingRegion s r R o θ occluded excl) :=
  (measurableSet_annularSector s r R o θ).diff (hoccl.union hexcl)
/-- Upper area bound: `clippedSensingRegion` has planar area at most `θ / 2 * (R ^ 2 - r ^ 2)`. -/
theorem measureReal_clippedSensingRegion_le (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (occluded excl : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (clippedSensingRegion s r R o θ occluded excl) ≤ θ / 2 * (R ^ 2 - r ^ 2) := by
  have hfin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  rw [← measureReal_annularSector s hr hrR hθ0 hθ2]
  exact measureReal_mono (clippedSensingRegion_subset_annularSector s r R o θ occluded excl) hfin
/-- Lower area bound: removing finite-measure `occluded` and `excl` reduces the annular-sector
area by at most `volume.real occluded + volume.real excl`. -/
theorem measureReal_annularSector_sub_le_clippedSensingRegion (s : EuclideanSpace ℝ (Fin 2))
    {r R o θ : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    {occluded excl : Set (EuclideanSpace ℝ (Fin 2))} (hoccl_fin : volume occluded ≠ ⊤)
    (hexcl_fin : volume excl ≠ ⊤) :
    θ / 2 * (R ^ 2 - r ^ 2) - volume.real occluded - volume.real excl ≤
      volume.real (clippedSensingRegion s r R o θ occluded excl) := by
  have hsub : annularSector s r R o θ ⊆
      clippedSensingRegion s r R o θ occluded excl ∪ (occluded ∪ excl) := fun p hp ↦ by
    by_cases hbad : p ∈ occluded ∪ excl <;> [exact Or.inr hbad; exact Or.inl ⟨hp, hbad⟩]
  have hunion_le : volume (occluded ∪ excl) ≤ volume occluded + volume excl :=
    measure_union_le occluded excl
  have hvol_le : volume (annularSector s r R o θ) ≤
      volume (clippedSensingRegion s r R o θ occluded excl) + volume occluded + volume excl :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [add_assoc]; exact add_le_add_right hunion_le _))
  have hsec_fin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  have hclip_fin := ne_top_of_le_ne_top hsec_fin
    (measure_mono (clippedSensingRegion_subset_annularSector s r R o θ occluded excl))
  have hsum_fin := ENNReal.add_ne_top.mpr ⟨hclip_fin, hoccl_fin⟩
  have hreal : volume.real (annularSector s r R o θ) ≤
      volume.real (clippedSensingRegion s r R o θ occluded excl) +
        volume.real occluded + volume.real excl := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hclip_fin hoccl_fin, ← ENNReal.toReal_add hsum_fin hexcl_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum_fin, hexcl_fin⟩) hvol_le
  rw [measureReal_annularSector s hr hrR hθ0 hθ2] at hreal; linarith
/-- Exact visible area when the cuboid ground shadow lies inside the sensing sector. -/
theorem measureReal_clippedSensingRegion_cuboid (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    {obs : CuboidObstacle} {h : ℝ} (hobs : obs.IsPhysical) (hh : obs.height < h)
    (hsub : cuboidGroundShadow obs h ⊆ annularSector s r R o θ) :
    volume.real (clippedSensingRegion s r R o θ (cuboidGroundShadow obs h) ∅) =
      θ / 2 * (R ^ 2 - r ^ 2) - obs.height * (2 * h - obs.height) *
        (obs.lenX * obs.offsetY + obs.lenY * obs.offsetX + 2 * obs.lenX * obs.lenY) /
        (2 * (h - obs.height) ^ 2) := by
  have hsec_fin : volume (annularSector s r R o θ) ≠ ⊤ := by
    rw [volume_annularSector s hr hrR hθ0 hθ2]; exact ENNReal.ofReal_ne_top
  rw [show clippedSensingRegion s r R o θ (cuboidGroundShadow obs h) ∅ =
        annularSector s r R o θ \ cuboidGroundShadow obs h from by
      rw [clippedSensingRegion_def, union_empty],
    measureReal_sdiff hsub (measurableSet_cuboidGroundShadow obs h) hsec_fin,
    measureReal_annularSector s hr hrR hθ0 hθ2, measureReal_cuboidGroundShadow hobs hh]

end Papers.arxiv_2607_11449
