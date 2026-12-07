module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v2), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.ContinuousInverseProblem
public import Papers.arxiv_2605_19896.ElasticPlateSetup
public import Papers.arxiv_2605_19896.ErrorEstimation
public import Papers.arxiv_2605_19896.GalerkinAssembly
public import Papers.arxiv_2605_19896.TrustRegionIRGNM
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Thin-Plate Excitation, Boundary Sensors, TR-IRGNM & Joint Non-Vacuity (`arXiv:2605.19896v2`)

Formalization of the Section 5.1--5.4 excitation, boundary sensor arrays, Trust-Region/IRGNM
configurations, defect reference parameters, and end-to-end joint non-vacuity theorem from
*Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic Materials*
(`arXiv:2605.19896v2`) under standard Lean axioms:

* Broadband excitation `l(t, x, y, z) = l_t(t) l_y(y) l_z(z) e_0` (`figures/excite.tex`) and
  smooth $H^2(0, 16; H)$ forcing profile `plateSmoothForcingH2`.
* Boundary sensor grids `E_{\mathrm{grid}}` (`N_c = 64`) and `E_{\mathrm{edge}}` (`N_c = 112`)
  (`figures/sensors.tex`) with `plateSensorObsOp`.
* Trust-Region/IRGNM configuration (`plateTRConfig1`, `plateTRConfig2b`) and large-inclusion and
  point-defect reference parameters (`plateLargeInclusionParam`, `platePointDefectParam`).
* Joint end-to-end non-vacuity theorem `plate_joint_nonvacuity` witnessing continuous primal,
  adjoint, and IRGNM well-posedness alongside Galerkin `IsWellPosedFOM`, `IsAdmissibleFOMSet`,
  and reduced trust-region IRGNM invariants on `plateConfig`.

## Main declarations

* `Papers.arxiv_2605_19896.plateExciteY`, `Papers.arxiv_2605_19896.plateExciteZ`,
  `Papers.arxiv_2605_19896.plateExciteT`, `Papers.arxiv_2605_19896.plateExciteSpatial`,
  `Papers.arxiv_2605_19896.plateSmoothForcingH2`.
* `Papers.arxiv_2605_19896.sensorGridPoints`, `Papers.arxiv_2605_19896.sensorEdgePoints`,
  `Papers.arxiv_2605_19896.plateSensorObsOp`, `Papers.arxiv_2605_19896.plateTRConfig1`,
  `Papers.arxiv_2605_19896.plateTRConfig2b`,
  `Papers.arxiv_2605_19896.plateLargeInclusionParam`,
  `Papers.arxiv_2605_19896.platePointDefectParam`.
* `Papers.arxiv_2605_19896.plateBumpState`, `Papers.arxiv_2605_19896.plateGalerkinData`,
  `Papers.arxiv_2605_19896.plate_joint_nonvacuity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v2`), Sections 5.1--5.4
(`main.tex:1199-1491`), `figures/excite.tex`, and `figures/sensors.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Broadband Excitation (`figures/excite.tex`) & Continuous $H^2$ / $L^2$ Forcing -/

section ExcitationAndForcing

/-- Half-width of the spatial excitation spike in `y` and `z` on `[-15, 15]`
(`figures/excite.tex:109-110`: `\xeps / \xtick * 15 = (0.066 / 4) * 15`). -/
def plateExciteHalfWidth : ℝ := (0.066 / 4) * 15

/-- Temporal cut-off time of the broadband pulse on `[0, 16]`
(`figures/excite.tex:162-165`: `(17 / 533) * 16`). -/
def plateExcitePeakTime : ℝ := (17 / 533) * 16

/-- Lateral `y`-factor `l_y(y)` (`figures/excite.tex:131-134`): triangular hat centered at `0`
with half-width `plateExciteHalfWidth` and peak `1`. -/
def plateExciteY (y : ℝ) : ℝ :=
  max 0 (1 - |y| / plateExciteHalfWidth)

/-- Lateral `z`-factor `l_z(z)` (`figures/excite.tex:150-153`). -/
def plateExciteZ (z : ℝ) : ℝ :=
  max 0 (1 - |z| / plateExciteHalfWidth)

/-- Temporal ramp-and-cutoff factor `l_t(t)` (`figures/excite.tex:169-171`): linear ramp from `0`
to `0.5` on `[0, plateExcitePeakTime]` and `0` thereafter. -/
def plateExciteT (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ plateExcitePeakTime then (1 / 2) * (t / plateExcitePeakTime) else 0

/-- Spatial body-force amplitude `x \mapsto l_y(x_1) l_z(x_2) e_0` (`main.tex:1200-1207`). -/
def plateExciteSpatial (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  if i = 0 then plateExciteY (x 1) * plateExciteZ (x 2) else 0

lemma plateExciteSpatial_bounds (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    0 ≤ plateExciteSpatial x i ∧ plateExciteSpatial x i ≤ 1 := by
  have hy0 : 0 ≤ plateExciteY (x 1) := le_max_left _ _
  have hz0 : 0 ≤ plateExciteZ (x 2) := le_max_left _ _
  have hy1 : plateExciteY (x 1) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hh : 0 ≤ |x 1| / plateExciteHalfWidth :=
      div_nonneg (abs_nonneg _) (by norm_num [plateExciteHalfWidth])
    linarith
  have hz1 : plateExciteZ (x 2) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hh : 0 ≤ |x 2| / plateExciteHalfWidth :=
      div_nonneg (abs_nonneg _) (by norm_num [plateExciteHalfWidth])
    linarith
  dsimp [plateExciteSpatial]
  split_ifs
  · exact ⟨mul_nonneg hy0 hz0, (mul_le_mul hy1 hz1 hz0 zero_le_one).trans_eq (one_mul 1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma continuous_plateExciteY : Continuous plateExciteY :=
  continuous_const.max (continuous_const.sub (continuous_id.abs.div_const _))

lemma continuous_plateExciteZ : Continuous plateExciteZ :=
  continuous_const.max (continuous_const.sub (continuous_id.abs.div_const _))

lemma continuous_plateExciteSpatial (i : Fin 3) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ plateExciteSpatial x i) := by
  by_cases hi : i = 0
  · subst hi
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        plateExciteY (x 1) * plateExciteZ (x 2) :=
      (continuous_plateExciteY.comp (PiLp.continuous_apply 2 _ 1)).mul
        (continuous_plateExciteZ.comp (PiLp.continuous_apply 2 _ 2))
    simpa only [plateExciteSpatial, ↓reduceIte] using hcont
  · simpa only [plateExciteSpatial, hi, ↓reduceIte] using continuous_const

/-- Spatial excitation profile `l_{\mathrm{sp}} \in H = L^2(\Omega; \mathbb{R}^3)`. -/
def plateExciteSpatialH : PivotH plateConfig :=
  let _inst : IsFiniteMeasure (volume.restrict (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    plateConfig.isFiniteMeasure
  WithLp.toLp 2 fun i ↦
    (MemLp.of_bound (continuous_plateExciteSpatial i).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (plateExciteSpatial_bounds x i).1]
        exact (plateExciteSpatial_bounds x i).2)).toLp _

lemma plateExciteT_memLp :
    MemLp (fun t ↦ plateExciteT t • plateExciteSpatialH) 2
      (volume.restrict (Ioc 0 plateTimeHorizon)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 plateTimeHorizon)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hmeas_t : Measurable plateExciteT := by
    refine Measurable.ite ?_ ((continuous_const.mul (continuous_id.div_const _)).measurable)
      measurable_const
    exact measurableSet_le measurable_const measurable_id |>.inter
      (measurableSet_le measurable_id measurable_const)
  refine MemLp.of_bound (hmeas_t.aestronglyMeasurable.smul aestronglyMeasurable_const)
    ((1 / 2) * ‖plateExciteSpatialH‖) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have ht_abs : |plateExciteT t| ≤ 1 / 2 := by
    dsimp [plateExciteT]
    split_ifs with ht
    · have hp : 0 < plateExcitePeakTime := by norm_num [plateExcitePeakTime]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * (t / plateExcitePeakTime) :=
        mul_nonneg (by norm_num) (div_nonneg ht.1 hp.le)
      have hle : t / plateExcitePeakTime ≤ 1 := (div_le_one hp).mpr ht.2
      rw [abs_of_nonneg hnonneg]; linarith
    · norm_num
  exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)

/-- Smooth $H^2(0, 16; H)$ body-force second-derivative profile
`t \mapsto (16 - t) • l_{\mathrm{sp}}` generating a smooth $H^2$ force with zero initial data. -/
def plateSmoothForcingH2 (t : ℝ) : PivotH plateConfig :=
  (plateTimeHorizon - t) • plateExciteSpatialH

lemma plateSmoothForcingH2_memLp :
    MemLp plateSmoothForcingH2 2 (volume.restrict (Ioc 0 plateTimeHorizon)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 plateTimeHorizon)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  refine MemLp.of_bound (((continuous_const.sub continuous_id).smul
      continuous_const).aestronglyMeasurable) (plateTimeHorizon * ‖plateExciteSpatialH‖) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  dsimp [plateSmoothForcingH2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
  exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)

end ExcitationAndForcing

/-! ### 2. Boundary Sensor Configurations (`figures/sensors.tex`), TR-IRGNM & Defect Setups -/

section SensorsAndSetups

/-- Uniform 8-point grid coordinate along `[-14, 14]` with step `4`: `{-14, -10, ..., 10, 14}`. -/
def sensorGridCoord (i : Fin 8) : ℤ := -14 + 4 * (i : ℤ)

/-- `N_c = 64` grid sensor locations `E_{\mathrm{grid}}` (`main.tex:1215-1219`,
`figures/sensors.tex:36-45`). -/
def sensorGridPoints (c : Fin 64) : ℤ × ℤ :=
  let p := (finProdFinEquiv (m := 8) (n := 8)).symm c
  (sensorGridCoord p.1, sensorGridCoord p.2)

lemma sensorGridPoints_injective : Function.Injective sensorGridPoints := by
  intro c₁ c₂ h
  simp only [sensorGridPoints, Prod.mk.injEq] at h
  have hc1 : ((finProdFinEquiv (m := 8) (n := 8)).symm c₁).1 =
      ((finProdFinEquiv (m := 8) (n := 8)).symm c₂).1 := by
    apply Fin.ext; dsimp [sensorGridCoord] at h; omega
  have hc2 : ((finProdFinEquiv (m := 8) (n := 8)).symm c₁).2 =
      ((finProdFinEquiv (m := 8) (n := 8)).symm c₂).2 := by
    apply Fin.ext; dsimp [sensorGridCoord] at h; omega
  exact (finProdFinEquiv (m := 8) (n := 8)).symm.injective (Prod.ext hc1 hc2)

/-- `N_c = 112 = 4 \cdot 28` edge-only sensor locations `E_{\mathrm{edge}}` tracing the four edges
of `{-14, \dots, 14}^2` without corner duplication (`main.tex:1221-1229`,
`figures/sensors.tex:58-80`). -/
def sensorEdgePoints (c : Fin 112) : ℤ × ℤ :=
  let q : ℕ := c.1 / 28
  let r : ℤ := ↑(c.1 % 28)
  if q = 0 then (-14, -14 + r)
  else if q = 1 then (-14 + r, 14)
  else if q = 2 then (14, 14 - r)
  else (14 - r, -14)

lemma sensorEdgePoints_mem_edge {c : Fin 112} :
    let pt := sensorEdgePoints c
    pt ∈ {p : ℤ × ℤ | (-14 ≤ p.1 ∧ p.1 ≤ 14) ∧ (-14 ≤ p.2 ∧ p.2 ≤ 14) ∧
      (p.1 = -14 ∨ p.1 = 14 ∨ p.2 = -14 ∨ p.2 = 14)} := by
  dsimp [sensorEdgePoints]
  split_ifs <;> simp <;> omega

lemma sensorEdgePoints_injective : Function.Injective sensorEdgePoints := by
  intro c₁ c₂ h
  apply Fin.ext
  dsimp [sensorEdgePoints] at h
  have h1 : c₁.1 < 112 := c₁.2
  have h2 : c₂.1 < 112 := c₂.2
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- Thin-plate sensor boundary observation operator `\mathcal{C}_{\mathrm{sens}}`
(`\eqref{eq:sensor_data_obs_op}`). -/
def plateSensorObsOp {N_c : ℕ} (g_sens : Fin N_c → BoundarySensorWeight plateConfig) :
    StateV plateConfig →L[ℝ] EuclideanSpace ℝ (Fin N_c) :=
  sensorObsOp plateConfig g_sens

/-- Regularization initial weight `\alpha_0 = 10^{-5}` (`main.tex:1244-1248`). -/
def plateAlpha0 : ℝ := 1e-5

/-- Regularization decay factor `\theta = 0.4` (`main.tex:1244-1248`). -/
def plateTheta : ℝ := 0.4

/-- Regularization growth factor `\Theta = 1.95` (`main.tex:1244-1248`). -/
def plateBigTheta : ℝ := 1.95

/-- State POD basis tolerance `\epsilon_{\mathrm{POD}, V} = 10^{-3}` (`main.tex:1244-1248`). -/
def platePODTol : ℝ := 1e-3

/-- Constant reference initial parameter `q_0 = q_\circ \equiv 1` (`main.tex:1244-1248`). -/
def plateQ0 : ParamQ plateNQ := WithLp.toLp 2 (fun _ ↦ 1)

lemma plateQ0_mem_admissible : plateQ0 ∈ plateAdmissibleSet := by
  rw [mem_plateAdmissibleSet_iff]
  intro _
  exact ⟨by rw [plateQa_def]; norm_num [plateQ0], by rw [plateQb_def]; norm_num [plateQ0]⟩

/-- Trust-region IRGNM config for Experiments 1 and 2(a) (`\tau = 1.1`, `main.tex:1245-1248`,
`1259`). -/
def plateTRConfig1 (δ : ℝ) (hδ : 0 < δ) : TRIRGNMConfig where
  δ := δ
  τ := 1.1
  τ_tilde := 1.1
  β₂ := 0.75
  β₃ := 0.5
  η_max := 2
  hδ := hδ
  hτ := by norm_num
  hτ_tilde := by norm_num
  hβ₂_lo := by norm_num
  hβ₂_hi := by norm_num
  hβ₃_lo := by norm_num
  hβ₃_hi := by norm_num
  hη_max := by norm_num

/-- Trust-region IRGNM config for Experiment 2(b) (`\tau = 2.0`, `main.tex:1245-1248`, `1259`). -/
def plateTRConfig2b (δ : ℝ) (hδ : 0 < δ) : TRIRGNMConfig where
  δ := δ
  τ := 2.0
  τ_tilde := 2.0
  β₂ := 0.75
  β₃ := 0.5
  η_max := 2
  hδ := hδ
  hτ := by norm_num
  hτ_tilde := by norm_num
  hβ₂_lo := by norm_num
  hβ₂_hi := by norm_num
  hβ₃_lo := by norm_num
  hβ₃_hi := by norm_num
  hη_max := by norm_num

/-- `y`-coordinate of parameter mesh node `j` on `[-15, 15]` with spacing `h = 0.5`. -/
def plateNodeY (j : Fin 61) : ℝ := -15 + 0.5 * (j : ℝ)

/-- `z`-coordinate of parameter mesh node `k` on `[-15, 15]` with spacing `h = 0.5`. -/
def plateNodeZ (k : Fin 61) : ℝ := -15 + 0.5 * (k : ℝ)

/-- Large rectangular inclusion reference field `q^{\mathrm{e}}` (`main.tex:1255`,
`fig:q_exact_large_inclusions`): `q_{0jk} = \tilde{q}` when the node's hat-support `[y_j - 0.5,
y_j + 0.5] \times [z_k - 0.5, z_k + 0.5] \subseteq [-10, -5] \times [-10, 10]`, else `1`. -/
def plateLargeInclusionParam (q_tilde : ℝ) : ParamQ plateNQ :=
  WithLp.toLp 2 fun p ↦
    let y := plateNodeY (plateParamEquiv p).1
    let z := plateNodeZ (plateParamEquiv p).2
    if -9.5 ≤ y ∧ y ≤ -5.5 ∧ -9.5 ≤ z ∧ z ≤ 9.5 then q_tilde else 1

lemma plateLargeInclusionParam_mem_admissible {q_tilde : ℝ}
    (hq : q_tilde ∈ Icc plateQa plateQb) :
    plateLargeInclusionParam q_tilde ∈ plateAdmissibleSet := by
  rw [mem_plateAdmissibleSet_iff]
  intro p
  change (if -9.5 ≤ plateNodeY (plateParamEquiv p).1 ∧
    plateNodeY (plateParamEquiv p).1 ≤ -5.5 ∧
    -9.5 ≤ plateNodeZ (plateParamEquiv p).2 ∧
    plateNodeZ (plateParamEquiv p).2 ≤ 9.5
    then q_tilde else 1) ∈ Icc plateQa plateQb
  split_ifs
  · exact hq
  · exact ⟨by rw [plateQa_def]; norm_num, by rw [plateQb_def]; norm_num⟩

/-- Point-defect field built from `(center_y, center_z, value)` triples using the Section 5.4
8-neighbor half-transition rule (`main.tex:1347`, `fig:point_defects_q_exact_and_q_TR`): center node
receives `v`, its 8 `L^∞`-distance-`0.5` neighbors receive `(v + 1) / 2`, and all other nodes `1`.
-/
def platePointDefectParam (centers : List (ℝ × ℝ × ℝ)) : ParamQ plateNQ :=
  WithLp.toLp 2 fun p ↦
    let y := plateNodeY (plateParamEquiv p).1
    let z := plateNodeZ (plateParamEquiv p).2
    centers.foldl (fun acc c ↦
      if y = c.1 ∧ z = c.2.1 then c.2.2
      else if max |y - c.1| |z - c.2.1| ≤ 0.5 then (c.2.2 + 1) / 2
      else acc) 1

/-- Exact point-defect Setup I (`main.tex:1347`): `(5, 0, 3)` and `(-9, -1, 2)`. -/
def platePointDefectSetupI : ParamQ plateNQ :=
  platePointDefectParam [(5, 0, 3), (-9, -1, 2)]

/-- Exact point-defect Setup II (`main.tex:1347`): single defect `(1, -1, 3)`. -/
def platePointDefectSetupII : ParamQ plateNQ :=
  platePointDefectParam [(1, -1, 3)]

/-- Exact point-defect Setup III (`main.tex:1347`): three defects `(1, -10, 3)`, `(-5, 7, 3)`,
`(8, 9, 3)`. -/
def platePointDefectSetupIII : ParamQ plateNQ :=
  platePointDefectParam [(1, -10, 3), (-5, 7, 3), (8, 9, 3)]

end SensorsAndSetups

/-! ### 3. Joint End-to-End Non-Vacuity on the Section 5 Aluminum Plate -/

section PlateJointNonVacuity

/-- Local `InnerProductSpace ℝ (StateV plateConfig)` inherited from `SobolevH1Vec`. -/
local instance instInnerProductSpaceStateVPlate : InnerProductSpace ℝ (StateV plateConfig) :=
  @Submodule.innerProductSpace ℝ (TauCeti.PDE.SobolevH1Vec plateConfig.Ω) _ _ _
    (StateV plateConfig)

/-- Bump center `c_m = (0, -2 + 4m, 0) ∈ (-0.1, 0.1) × (-15, 15)^2` for `m ∈ {0, 1}`. -/
private def plateBumpCenter (m : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -2 + 4 * (m : ℝ), 0]

private lemma plateBumpCenter_coord (m : Fin 2) :
    plateBumpCenter m 0 = 0 ∧
      plateBumpCenter m 1 = -2 + 4 * (m : ℝ) ∧
      plateBumpCenter m 2 = 0 := ⟨rfl, rfl, rfl⟩

private lemma plateBumpCenter_mem_ball (m : Fin 2) :
    Metric.closedBall (plateBumpCenter m) (0.05 : ℝ) ⊆
      (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [plateConfig_Omega, plateOmega_def]
  change x ∈ TauCeti.polyhedronBox plateBoxMin plateBoxMax
  rw [TauCeti.mem_polyhedronBox_iff]
  intro i
  have hi : |x i - plateBumpCenter m i| ≤ 0.05 := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (x - plateBumpCenter m) i).trans hx
  obtain ⟨hc0, hc1, hc2⟩ := plateBumpCenter_coord m
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hc0, sub_zero] at hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi
    exact ⟨by simp [plateBoxMin_def]; linarith, by simp [plateBoxMax_def]; linarith⟩
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hc1] at hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    exact ⟨by simp [plateBoxMin_def]; linarith, by simp [plateBoxMax_def]; linarith⟩
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hc2, sub_zero] at hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi
    exact ⟨by simp [plateBoxMin_def]; linarith, by simp [plateBoxMax_def]; linarith⟩

/-- Smooth radial bump function centered at `plateBumpCenter m` with radii `(0.025, 0.05)`. -/
private def plateBump (m : Fin 2) : ContDiffBump (plateBumpCenter m) where
  rIn := 0.025
  rOut := 0.05
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth compactly supported scalar test function centered at `plateBumpCenter m`
supported inside `plateConfig.Ω`. -/
private def plateBumpTestFn (m : Fin 2) :
    TestFunction plateConfig.Ω ℝ ⊤ where
  toFun := plateBump m
  contDiff' := (plateBump m).contDiff
  hasCompactSupport' := (plateBump m).hasCompactSupport
  tsupport_subset' := by
    rw [(plateBump m).tsupport_eq]
    exact plateBumpCenter_mem_ball m

/-- Clamped finite-element bump state `φ_m ∈ StateV plateConfig` supported around
`plateBumpCenter m` (`m ∈ {0, 1}`). -/
def plateBumpState (m : Fin 2) : StateV plateConfig :=
  let w : TauCeti.W1p0 volume plateConfig.Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume plateConfig.Ω 2 (plateBumpTestFn m),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (plateBumpTestFn m)⟩
  let u0 : TauCeti.PDE.SobolevH10Vec plateConfig.Ω :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then w else 0)
  ⟨TauCeti.PDE.sobolevH10VecInclL u0,
    TauCeti.PDE.sobolevH10VecInclL_mem_mixedDirichletSubmodule
      (by norm_num) plateConfig.hbdd_lipschitz plateConfig.ΓD u0⟩

private lemma plateBumpState_ae_eq (m : Fin 2) :
    (TauCeti.W1p.value ((plateBumpState m : TauCeti.PDE.SobolevH1Vec plateConfig.Ω) 0) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      (plateBump m : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  have h0 : ((plateBumpState m : TauCeti.PDE.SobolevH1Vec plateConfig.Ω) 0) =
      TauCeti.W1p.ofTestFunctionₗ volume plateConfig.Ω 2 (plateBumpTestFn m) := by
    change TauCeti.PDE.sobolevH10VecInclL
      (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then _ else 0)) 0 = _
    rw [TauCeti.PDE.sobolevH10VecInclL_apply]
    rfl
  rw [h0]
  exact TauCeti.W1p.value_ofTestFunctionₗ_ae (plateBumpTestFn m)

private lemma plateBumpCenter_dist_ge (m n : Fin 2) (hmn : m ≠ n)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall (plateBumpCenter m) (0.025 : ℝ)) :
    (0.05 : ℝ) ≤ dist x (plateBumpCenter n) := by
  rw [Metric.mem_closedBall] at hx
  have hdc : (4 : ℝ) ≤ dist (plateBumpCenter m) (plateBumpCenter n) := by
    have h1 : ‖(plateBumpCenter m - plateBumpCenter n) 1‖ ≤
        ‖plateBumpCenter m - plateBumpCenter n‖ :=
      PiLp.norm_apply_le _ 1
    have h4 : ‖(plateBumpCenter m - plateBumpCenter n) 1‖ = 4 := by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      obtain ⟨_, hm1, _⟩ := plateBumpCenter_coord m
      obtain ⟨_, hn1, _⟩ := plateBumpCenter_coord n
      rw [hm1, hn1]
      fin_cases m <;> fin_cases n
      · exact absurd rfl hmn
      · norm_num
      · norm_num
      · exact absurd rfl hmn
    rw [dist_eq_norm]; linarith
  have htri := dist_triangle (plateBumpCenter m) x (plateBumpCenter n)
  rw [dist_comm (plateBumpCenter m) x] at htri
  linarith

private lemma volume_ball_plateBumpCenter_pos (m : Fin 2) :
    0 < volume.restrict (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (Metric.ball (plateBumpCenter m) (0.025 : ℝ)) := by
  have hsub : Metric.ball (plateBumpCenter m) (0.025 : ℝ) ⊆
      (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by norm_num : (0.025 : ℝ) ≤ 0.05)).trans
        (plateBumpCenter_mem_ball m))
  rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub]
  exact Metric.measure_ball_pos volume (plateBumpCenter m) (by norm_num)

private lemma lin_combo_two_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) {φ : Fin 2 → V} {c : Fin 2 → ℝ}
    (hsum : ∑ k : Fin 2, c k • φ k = 0) :
    c 0 • T (φ 0) + c 1 • T (φ 1) = 0 := by
  have hmap : T (∑ k : Fin 2, c k • φ k) = 0 := by rw [hsum, map_zero]
  simpa only [Fin.sum_univ_two, map_add, map_smul] using hmap

private lemma plateBumpState_linearIndependent :
    LinearIndependent ℝ plateBumpState := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum m
  let μ := volume.restrict (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let valFn : Fin 2 → Lp ℝ 2 μ := fun k ↦ pivotMap plateConfig (plateBumpState k) 0
  have h0_piv : c 0 • pivotMap plateConfig (plateBumpState 0) +
      c 1 • pivotMap plateConfig (plateBumpState 1) = 0 :=
    lin_combo_two_apply (pivotMap plateConfig).toLinearMap hsum
  have h0_val : c 0 • valFn 0 + c 1 • valFn 1 = 0 := by
    have h0 := congrArg (fun w : PivotH plateConfig ↦ w 0) h0_piv
    exact h0
  have hae_sum :
      (fun x ↦ ∑ k : Fin 2, c k * (plateBump k : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[μ] 0 := by
    have h0_ae : ((c 0 • valFn 0 + c 1 • valFn 1 : Lp ℝ 2 μ) :
        EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ] 0 := by
      rw [h0_val]; exact Lp.coeFn_zero ℝ 2 μ
    have hval0 : valFn 0 =
        TauCeti.W1p.value ((plateBumpState 0 : TauCeti.PDE.SobolevH1Vec plateConfig.Ω) 0) :=
      pivotMap_apply plateConfig (plateBumpState 0) 0
    have hval1 : valFn 1 =
        TauCeti.W1p.value ((plateBumpState 1 : TauCeti.PDE.SobolevH1Vec plateConfig.Ω) 0) :=
      pivotMap_apply plateConfig (plateBumpState 1) 0
    filter_upwards [h0_ae, Lp.coeFn_add (c 0 • valFn 0) (c 1 • valFn 1),
      Lp.coeFn_smul (c 0) (valFn 0), Lp.coeFn_smul (c 1) (valFn 1),
      plateBumpState_ae_eq 0, plateBumpState_ae_eq 1] with x hx0 hadd hs0 hs1 hae0 hae1
    have hx0' : (c 0 • valFn 0 + c 1 • valFn 1 : Lp ℝ 2 μ) x = 0 := hx0
    have hadd' : (c 0 • valFn 0 + c 1 • valFn 1 : Lp ℝ 2 μ) x =
        (c 0 • valFn 0 : Lp ℝ 2 μ) x + (c 1 • valFn 1 : Lp ℝ 2 μ) x := hadd
    have hs0' : (c 0 • valFn 0 : Lp ℝ 2 μ) x = c 0 * valFn 0 x := hs0
    have hs1' : (c 1 • valFn 1 : Lp ℝ 2 μ) x = c 1 * valFn 1 x := hs1
    rw [Fin.sum_univ_two, ← hae0, ← hae1, ← hval0, ← hval1, ← hs0', ← hs1', ← hadd']
    exact hx0'
  have hpos := volume_ball_plateBumpCenter_pos m
  have hev : ∃ x ∈ Metric.ball (plateBumpCenter m) (0.025 : ℝ),
      ∑ k : Fin 2, c k * (plateBump k : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    by_contra hno
    push Not at hno
    have hnull : μ (Metric.ball (plateBumpCenter m) (0.025 : ℝ)) = 0 :=
      measure_mono_null (fun x hx_ball ↦ hno x hx_ball) (ae_iff.mp hae_sum)
    exact hpos.ne' hnull
  obtain ⟨x, hx_ball, hx_eq⟩ := hev
  have hm_one : (plateBump m : EuclideanSpace ℝ (Fin 3) → ℝ) x = 1 :=
    (plateBump m).one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)
  have hzero_other : ∀ k : Fin 2, k ≠ m →
      (plateBump k : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := fun k hkm ↦
    (plateBump k).zero_of_le_dist
      (plateBumpCenter_dist_ge m k hkm.symm (Metric.ball_subset_closedBall hx_ball))
  rw [Fin.sum_univ_two] at hx_eq
  rcases eq_or_ne m 0 with rfl | hm0
  · have h1 := hzero_other 1 (by decide)
    rw [hm_one, h1, mul_one, mul_zero, add_zero] at hx_eq
    exact hx_eq
  · have hm1 : m = 1 := Fin.ext (by omega)
    subst hm1
    have h0 := hzero_other 0 (by decide)
    rw [h0, hm_one, mul_zero, mul_one, zero_add] at hx_eq
    exact hx_eq

/-- Two-mode spatial Galerkin discretization data on the thin aluminum plate `plateConfig`
assembling `plateAffineSystem`, `fullObsOp plateConfig`, `plateBumpState`, `plateTimeHorizon`,
`plateSteps`, `plateDt`, `plateZeta`, and `plateQ0`. -/
def plateGalerkinData : GalerkinDiscretizationData plateConfig plateNQ (StateV plateConfig) where
  N_V := 2
  N_C := 2
  K := plateSteps
  dt := plateDt
  ζ := plateZeta
  sys := plateAffineSystem
  C_op := fullObsOp plateConfig
  φ := plateBumpState
  hφ_li := plateBumpState_linearIndependent
  c_basis := plateBumpState
  hc_li := plateBumpState_linearIndependent
  hK_pos := by rw [plateSteps_def]; norm_num
  hdt_pos := by rw [plateDt_def]; norm_num
  hζ_mem := ⟨by rw [plateZeta_def], by rw [plateZeta_def]; norm_num⟩
  u₀ := 0
  u₁ := 0
  l_nodal _ _ := 0
  y_obs _ := 0
  q_circ := plateQ0

lemma plateGalerkinData_sys_eq :
    plateGalerkinData.sys = plateAffineSystem := by
  dsimp [plateGalerkinData]

lemma plateQ0_mem_sysQad :
    plateQ0 ∈ Qad plateAffineSystem.qa plateAffineSystem.qb :=
  plateAdmissibleSet_eq_sysQad ▸ plateQ0_mem_admissible

lemma plate_zeroInitCompat :
    ∀ q ∈ Metric.ball plateQ0 (contCoercivityRadius plateAffineSystem),
      ∃ w₀ : PivotH plateConfig,
        ∀ φ : StateV plateConfig,
          (plateAffineSystem.A0 + affineBilinLinear plateAffineSystem q) 0 φ =
            ⟪w₀, pivotMap plateConfig φ⟫_ℝ :=
  zeroInitCompat plateAffineSystem plateQ0

lemma plateForcingDeriv_memLp :
    MemLp (fun t ↦ (0 : PivotH plateConfig) + ∫ r in (0 : ℝ)..t, plateSmoothForcingH2 r) 2
      (volume.restrict (Ioc 0 plateTimeHorizon)) :=
  memLp_forcingDeriv_of_H2 0 plateSmoothForcingH2_memLp

/-- Continuous forward observation `F(q₀)` on `plateConfig` under `plateSmoothForcingH2`. -/
def plateContFVal : ObsTrajectory plateTimeHorizon (StateV plateConfig) :=
  contForwardOp plateAffineSystem plateT_pos plateQ0_mem_sysQad
    0 0 plate_zeroInitCompat 0 plateForcingDeriv_memLp (fullObsOp plateConfig) plateQ0

/-- Continuous linearized observation operator `F'(q₀)` on `plateConfig`. -/
def plateContFOp : ParamQ plateNQ →L[ℝ] ObsTrajectory plateTimeHorizon (StateV plateConfig) :=
  (timeObsCLM plateTimeHorizon (fullObsOp plateConfig)).comp
    (contLinSolMap plateAffineSystem plateT_pos
      plateQ0_mem_sysQad 0 0 plate_zeroInitCompat 0 plateForcingDeriv_memLp)

private lemma plate_joint_cont_irgnm (α : ℝ) (hα : 0 < α) :
    ∃! d : ParamQ plateNQ,
      IsContIRGNMMinimizer (fun _ : Fin plateNQ ↦ plateQa) (fun _ : Fin plateNQ ↦ plateQb)
        plateContFVal plateContFOp 0 plateQ0 plateQ0 α d :=
  existsUnique_contIRGNMMinimizer (fun _ ↦ by rw [plateQa_def, plateQb_def]; norm_num)
    plateContFVal plateContFOp 0 plateQ0 plateQ0 hα

lemma plate_joint_qad_closed : IsClosed plateAdmissibleSet := by
  rw [plateAdmissibleSet_def]
  exact isClosed_Qad _ _

lemma plate_joint_qad_posSemidef (q : ParamQ plateNQ) (hq : q ∈ plateAdmissibleSet) :
    ((A_h (galerkinFOMData plateGalerkinData) q.ofLp)).PosSemidef := by
  have hQ := isAdmissibleFOMSet_galerkin plateGalerkinData
  have hmem : q ∈ Qad plateGalerkinData.sys.qa plateGalerkinData.sys.qb := by
    rw [plateGalerkinData_sys_eq, ← plateAdmissibleSet_eq_sysQad]
    exact hq
  exact (hQ.2.2.2 q hmem).posSemidef

private lemma plate_joint_tr_iter (i : ℕ) :
    let F := galerkinFOMData plateGalerkinData
    let hF := isWellPosedFOM_galerkinFOMData plateGalerkinData
    let st := trIRGNMIter F hF (plateTRConfig1 1e-2 (by norm_num))
      (initTRIRGNMState F hF plateQ0 plateQ0 1)
      (trMinimizerSolver F hF plateAdmissibleSet plate_joint_qad_closed
        plate_joint_qad_posSemidef) i
    st.q ∈ plateAdmissibleSet ∧
    IsOrthonormalRB F st.R ∧
    romJ F st.R st.q_r = fomJ F st.q ∧
    |fomJ F (st.R.liftQ st.q_r) - romJ F st.R st.q_r| ≤
      objErrorEst (‖fullObsOp plateConfig‖) plateAffineSystem.coercivityConst
        (Real.sqrt (F.dt / F.ρ) * stateErrorEst F st.R st.q_r) (romJ F st.R st.q_r) := by
  let F := galerkinFOMData plateGalerkinData
  have hF := isWellPosedFOM_galerkinFOMData plateGalerkinData
  let solve := trMinimizerSolver F hF plateAdmissibleSet plate_joint_qad_closed
    plate_joint_qad_posSemidef
  let cfg := plateTRConfig1 1e-2 (by norm_num)
  let st₀ := initTRIRGNMState F hF plateQ0 plateQ0 1
  have hinv := trIRGNMIter_minimizerSolver_invariant hF cfg plate_joint_qad_closed
    plate_joint_qad_posSemidef plateQ0_mem_admissible plateQ0 one_pos
    (by norm_num [plateTRConfig1, cfg]) i
  have hproj_init : ∀ j : ℕ,
      let stj := trIRGNMIter F hF cfg st₀ solve j
      stj.R.u0_r = projV F stj.R F.u₀ ∧ stj.R.v0_r = projV F stj.R F.v₀ := by
    intro j
    induction j with
    | zero =>
      rw [trIRGNMIter_zero]
      have hR0 : st₀.R = initRBData F hF plateQ0 plateQ0 :=
        initTRIRGNMState_R F hF plateQ0 plateQ0 1
      dsimp only
      rw [hR0]
      exact ⟨initRBData_u0_r F hF plateQ0 plateQ0, initRBData_v0_r F hF plateQ0 plateQ0⟩
    | succ k ih =>
      rw [trIRGNMIter_succ]
      let stk := trIRGNMIter F hF cfg st₀ solve k
      by_cases hstop : fomDiscrepancyHolds F cfg.τ cfg.δ stk.q
      · rw [trIRGNMStep_of_stop F hF cfg hstop]; exact ih
      · by_cases hrej : fomJ F stk.q ≤ fomJ F (stk.R.liftQ (solve stk))
        · rw [trIRGNMStep_of_reject F hF cfg hstop hrej]; exact ih
        · rw [trIRGNMStep_of_accept F hF cfg hstop hrej]
          exact ⟨enrichRBData_u0_r F hF stk.R _, enrichRBData_v0_r F hF stk.R _⟩
  have hFu0 : F.u₀ = 0 := by
    change galerkinU0 plateGalerkinData = 0
    exact galerkinU0_eq_zero_of_eq_zero rfl
  have hFv0 : F.v₀ = 0 := by
    change galerkinV0 plateGalerkinData = 0
    exact galerkinV0_eq_zero_of_eq_zero rfl
  have hu0 : (trIRGNMIter F hF cfg st₀ solve i).R.liftV
      (trIRGNMIter F hF cfg st₀ solve i).R.u0_r = F.u₀ := by
    rw [(hproj_init i).1, hFu0, projV_zero, liftV_zero]
  have hv0 : (trIRGNMIter F hF cfg st₀ solve i).R.liftV
      (trIRGNMIter F hF cfg st₀ solve i).R.v0_r = F.v₀ := by
    rw [(hproj_init i).2, hFv0, projV_zero, liftV_zero]
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.2.2.2.1, ?_⟩
  exact objective_apost_error_est_residual hF hinv.2.1 hu0 hv0
    (norm_nonneg _) plateAffineSystem.hcoercivityConst_pos
    (galerkin_C_mat_bound plateGalerkinData)
    (fun w ↦ by
      have hmem : (trIRGNMIter F hF cfg st₀ solve i).R.liftQ
          (trIRGNMIter F hF cfg st₀ solve i).q_r ∈
            Qad plateGalerkinData.sys.qa plateGalerkinData.sys.qb := by
        rw [plateGalerkinData_sys_eq, ← plateAdmissibleSet_eq_sysQad, hinv.2.2.1]
        exact hinv.1
      exact galerkin_A_h_coercive plateGalerkinData hmem w)

private lemma zero_linear_inner_zero (q : ParamQ plateNQ) :
    ∃ w₀ : PivotH plateConfig,
      ∀ φ : StateV plateConfig, affineBilinForm plateAffineSystem q 0 φ =
        ⟪w₀, pivotMap plateConfig φ⟫_ℝ :=
  ⟨0, fun _ ↦ by
    have h0 : affineBilinForm plateAffineSystem q 0 = 0 :=
      map_zero (affineBilinForm plateAffineSystem q)
    rw [h0, zero_apply, inner_zero_left]⟩

private lemma plate_joint_primal :
    ∃ (u v : ℝ → StateV plateConfig) (aH : ℝ → PivotH plateConfig),
      SecondOrderHyperbolic.IsStrongSolution (pivotMap plateConfig)
        (affineBilinForm plateAffineSystem plateQ0) plateConfig.ρ plateTimeHorizon
        (fun t ↦ ∫ s in (0 : ℝ)..t,
          ((0 : PivotH plateConfig) + ∫ r in (0 : ℝ)..s, plateSmoothForcingH2 r))
        0 0 u v aH := by
  obtain ⟨u, v, aH, hu, _⟩ := existsUnique_contPrimalStrongSol plateAffineSystem plateT_pos
    plateQ0_mem_sysQad 0 0 (zero_linear_inner_zero plateQ0) 0 plateForcingDeriv_memLp
  refine ⟨u, v, aH, ?_⟩
  simpa only [zero_add] using hu

private lemma plate_joint_adjoint :
    ∃ (p : ℝ → StateV plateConfig) (v_p : ℝ → PivotH plateConfig)
      (bDual : ℝ → StrongDual ℝ (StateV plateConfig)),
      SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap plateConfig)
        (affineBilinForm plateAffineSystem plateQ0) plateConfig.ρ plateTimeHorizon
        ((pivotMap plateConfig).gelfandDual ∘ plateSmoothForcingH2) 0 0 p v_p bDual :=
  let res := existsUnique_contAdjointWeakSol_of_L2 plateAffineSystem
    plateT_pos plateQ0_mem_sysQad plateSmoothForcingH2_memLp
  ⟨res.choose, res.choose_spec.choose, res.choose_spec.choose_spec.choose,
    res.choose_spec.choose_spec.choose_spec.1⟩

/-- **Joint end-to-end non-vacuity theorem on the Section 5 aluminum plate (`plateConfig`)**:
simultaneously verifies continuous primal, adjoint, and IRGNM well-posedness (`T = 16`, `q₀ ≡ 1`,
`H²` forcing `plateSmoothForcingH2`), together with assembled Galerkin `IsWellPosedFOM`,
`IsAdmissibleFOMSet` on `plateAdmissibleSet`, discrete observation boundedness, reduced trust-region
IRGNM invariants across all iterations, and residual a posteriori objective error estimation on the
same `plateConfig`, `plateAffineSystem`, `plateGalerkinData`, and `plateAdmissibleSet`. -/
theorem plate_joint_nonvacuity :
    (∃ (u v : ℝ → StateV plateConfig) (aH : ℝ → PivotH plateConfig),
      SecondOrderHyperbolic.IsStrongSolution (pivotMap plateConfig)
        (affineBilinForm plateAffineSystem plateQ0) plateConfig.ρ plateTimeHorizon
        (fun t ↦ ∫ s in (0 : ℝ)..t,
          ((0 : PivotH plateConfig) + ∫ r in (0 : ℝ)..s, plateSmoothForcingH2 r))
        0 0 u v aH) ∧
    (∃ (p : ℝ → StateV plateConfig) (v_p : ℝ → PivotH plateConfig)
      (bDual : ℝ → StrongDual ℝ (StateV plateConfig)),
      SecondOrderHyperbolic.IsBackwardWeakSolution (pivotMap plateConfig)
        (affineBilinForm plateAffineSystem plateQ0) plateConfig.ρ plateTimeHorizon
        ((pivotMap plateConfig).gelfandDual ∘ plateSmoothForcingH2) 0 0 p v_p bDual) ∧
    (∀ α : ℝ, 0 < α →
      ∃! d : ParamQ plateNQ,
        IsContIRGNMMinimizer (fun _ : Fin plateNQ ↦ plateQa) (fun _ : Fin plateNQ ↦ plateQb)
          plateContFVal plateContFOp 0 plateQ0 plateQ0 α d) ∧
    IsWellPosedFOM (galerkinFOMData plateGalerkinData) ∧
    IsAdmissibleFOMSet (galerkinFOMData plateGalerkinData) plateAdmissibleSet ∧
    (∀ w : Fin (galerkinFOMData plateGalerkinData).N_V → ℝ,
      mNormSq (galerkinFOMData plateGalerkinData).M_C
        ((galerkinFOMData plateGalerkinData).C_mat *ᵥ w) ≤
        (‖fullObsOp plateConfig‖) ^ 2 *
          mNormSq (galerkinFOMData plateGalerkinData).M_V w) ∧
    (∀ i : ℕ,
      let F := galerkinFOMData plateGalerkinData
      let hF := isWellPosedFOM_galerkinFOMData plateGalerkinData
      let st := trIRGNMIter F hF (plateTRConfig1 1e-2 (by norm_num))
        (initTRIRGNMState F hF plateQ0 plateQ0 1)
        (trMinimizerSolver F hF plateAdmissibleSet plate_joint_qad_closed
          plate_joint_qad_posSemidef) i
      st.q ∈ plateAdmissibleSet ∧
      IsOrthonormalRB F st.R ∧
      romJ F st.R st.q_r = fomJ F st.q ∧
      |fomJ F (st.R.liftQ st.q_r) - romJ F st.R st.q_r| ≤
        objErrorEst (‖fullObsOp plateConfig‖) plateAffineSystem.coercivityConst
          (Real.sqrt (F.dt / F.ρ) * stateErrorEst F st.R st.q_r) (romJ F st.R st.q_r)) := by
  have hQ : IsAdmissibleFOMSet (galerkinFOMData plateGalerkinData) plateAdmissibleSet := by
    have h := isAdmissibleFOMSet_galerkin plateGalerkinData
    rw [plateGalerkinData_sys_eq] at h
    rw [plateAdmissibleSet_eq_sysQad]
    exact h
  exact ⟨plate_joint_primal, plate_joint_adjoint, plate_joint_cont_irgnm,
    isWellPosedFOM_galerkinFOMData plateGalerkinData, hQ,
    galerkin_C_mat_bound plateGalerkinData, plate_joint_tr_iter⟩

end PlateJointNonVacuity

end Papers.arxiv_2605_19896

end
