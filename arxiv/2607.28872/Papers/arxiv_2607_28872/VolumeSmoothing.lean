module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Representative Volume Smoothing and Stability Threshold

Formalization under standard Lean axioms of the representative particle volume correction,
pairwise reference-Jacobian smoothing update, exact rational-linear equivalence, discrete
minimum/maximum principles, quadratic $L^2$ dissipation, and over-relaxation instability beyond
$C_V > 1$ for dynamic Vertical Coordinate Transformations (VCTs) in $\sigma$-SPH.

## Main declarations

- **Representative volume and pairwise volume update**:
  - `Papers.arxiv_2607_28872.repPhysVolume`, `Papers.arxiv_2607_28872.volSmoothWeight`,
    `Papers.arxiv_2607_28872.deltaJRatio`, `Papers.arxiv_2607_28872.deltaRepVolume`,
    `Papers.arxiv_2607_28872.deltaRepVolume_eq_sub_repPhysVolume`.
  - `Papers.arxiv_2607_28872.smoothedVolumeTarget`,
    `Papers.arxiv_2607_28872.smoothedVolumeNeighbor`,
    `Papers.arxiv_2607_28872.updatedBarJTarget`,
    `Papers.arxiv_2607_28872.updatedBarJNeighbor`.
- **Denominator positivity, positivity preservation, and pairwise conservation**:
  - `Papers.arxiv_2607_28872.updatedBarJTarget_denom_pos`,
    `Papers.arxiv_2607_28872.updatedBarJNeighbor_denom_pos`,
    `Papers.arxiv_2607_28872.updatedBarJTarget_pos`,
    `Papers.arxiv_2607_28872.updatedBarJNeighbor_pos`.
  - `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJTarget`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJNeighbor`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJ_sum_eq`.
- **Discrete min/max principles and pairwise contraction**:
  - `Papers.arxiv_2607_28872.min_le_repPhysVolume_updatedBarJTarget`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJTarget_le_max`,
    `Papers.arxiv_2607_28872.min_le_repPhysVolume_updatedBarJNeighbor`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJNeighbor_le_max`.
  - `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJ_sub_eq`,
    `Papers.arxiv_2607_28872.abs_repPhysVolume_updatedBarJ_sub_le`,
    `Papers.arxiv_2607_28872.abs_repPhysVolume_updatedBarJ_sub_lt`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJ_sq_add_sq_eq`,
    `Papers.arxiv_2607_28872.repPhysVolume_updatedBarJ_sq_add_sq_le`.
- **Over-relaxation instability beyond unit smoothing parameter**:
  - `Papers.arxiv_2607_28872.exists_overRelaxation_instability_of_one_lt`,
    `Papers.arxiv_2607_28872.exists_overRelaxation_instability_paper_test`.

## Source correspondence

- `main.tex` (`arXiv:2607.28872`), Section 3.6 (lines 644–679), and Section 4.4.2 ($C_V$ stability
  study, lines 1105–1115).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28872

/-! ### Representative Particle Volume and Pairwise Volume Smoothing -/

/-- Projected-space representative particle volume `(J / barJ) * V0` (`V_i = (J_i^N / barJ_i) V`
in `main.tex` Sec. 3.6, lines 664–666) associated with current Jacobian determinant `J`, reference
Jacobian `barJ`, and baseline projected volume `V0`. The identifier `repPhysVolume` is preserved
for API compatibility; under constant Lagrangian particle mass `m = ρ0 * V0`, the corresponding
unweighted physical particle volume is `V0 / barJ`. -/
@[expose] def repPhysVolume (J barJ V0 : ℝ) : ℝ :=
  (J / barJ) * V0

theorem repPhysVolume_def (J barJ V0 : ℝ) :
    repPhysVolume J barJ V0 = (J / barJ) * V0 :=
  rfl

@[simp]
theorem repPhysVolume_zero_left (barJ V0 : ℝ) :
    repPhysVolume 0 barJ V0 = 0 := by
  simp [repPhysVolume]

@[simp]
theorem repPhysVolume_zero_right (J barJ : ℝ) :
    repPhysVolume J barJ 0 = 0 := by
  simp [repPhysVolume]

@[simp]
theorem repPhysVolume_self {J : ℝ} (hJ : J ≠ 0) (V0 : ℝ) :
    repPhysVolume J J V0 = V0 := by
  simp [repPhysVolume, hJ]

/-- When the current Jacobian `J`, reference Jacobian `barJ`, and baseline volume `V0` are strictly
positive, `repPhysVolume J barJ V0` is strictly positive. -/
theorem repPhysVolume_pos {J barJ V0 : ℝ} (hJ : 0 < J) (hbarJ : 0 < barJ) (hV0 : 0 < V0) :
    0 < repPhysVolume J barJ V0 := by
  rw [repPhysVolume_def]
  positivity

/-- Dimensionless linear radial weight `C_V * ((r_e - distHat) / r_e)` governing pairwise volume
smoothing at projected inter-particle distance `distHat` within effective radius `r_e`. -/
@[expose] def volSmoothWeight (C_V r_e distHat : ℝ) : ℝ :=
  C_V * ((r_e - distHat) / r_e)

theorem volSmoothWeight_def (C_V r_e distHat : ℝ) :
    volSmoothWeight C_V r_e distHat = C_V * ((r_e - distHat) / r_e) :=
  rfl

@[simp]
theorem volSmoothWeight_zero_left (r_e distHat : ℝ) :
    volSmoothWeight 0 r_e distHat = 0 := by
  simp [volSmoothWeight]

@[simp]
theorem volSmoothWeight_self (C_V r_e : ℝ) :
    volSmoothWeight C_V r_e r_e = 0 := by
  simp [volSmoothWeight]

@[simp]
theorem volSmoothWeight_zero_dist {r_e : ℝ} (hre : r_e ≠ 0) (C_V : ℝ) :
    volSmoothWeight C_V r_e 0 = C_V := by
  simp [volSmoothWeight, hre]

/-- For `0 < r_e`, `distHat ≤ r_e`, and `0 ≤ C_V`, the pairwise smoothing weight is nonnegative. -/
theorem volSmoothWeight_nonneg {C_V r_e distHat : ℝ}
    (hre : 0 < r_e) (hdist : distHat ≤ r_e) (hCV0 : 0 ≤ C_V) :
    0 ≤ volSmoothWeight C_V r_e distHat := by
  rw [volSmoothWeight_def]
  have hsub : 0 ≤ r_e - distHat := sub_nonneg.mpr hdist
  positivity

/-- For `0 < r_e`, `0 ≤ distHat`, and `0 ≤ C_V`, the pairwise smoothing weight is bounded above by
`C_V`. -/
theorem volSmoothWeight_le_param {C_V r_e distHat : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hCV0 : 0 ≤ C_V) :
    volSmoothWeight C_V r_e distHat ≤ C_V := by
  rw [volSmoothWeight_def]
  have hfrac : (r_e - distHat) / r_e ≤ 1 := by
    rw [div_le_one hre]
    linarith
  nlinarith

/-- For `0 < r_e`, `0 ≤ distHat`, and `0 ≤ C_V ≤ 1`, the pairwise smoothing weight is at most `1`.
-/
theorem volSmoothWeight_le_one {C_V r_e distHat : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    volSmoothWeight C_V r_e distHat ≤ 1 :=
  (volSmoothWeight_le_param hre hdist0 hCV0).trans hCV1

/-- For `0 < r_e`, `distHat < r_e`, and `0 < C_V`, the pairwise smoothing weight is strictly
positive. -/
theorem volSmoothWeight_pos {C_V r_e distHat : ℝ}
    (hre : 0 < r_e) (hdist : distHat < r_e) (hCV0 : 0 < C_V) :
    0 < volSmoothWeight C_V r_e distHat := by
  rw [volSmoothWeight_def]
  have hsub : 0 < r_e - distHat := sub_pos.mpr hdist
  positivity

/-- For `0 < r_e`, `0 ≤ distHat`, and `0 < C_V < 1`, the pairwise smoothing weight is strictly less
than `1`. -/
theorem volSmoothWeight_lt_one {C_V r_e distHat : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hCV0 : 0 < C_V) (hCV1 : C_V < 1) :
    volSmoothWeight C_V r_e distHat < 1 :=
  (volSmoothWeight_le_param hre hdist0 hCV0.le).trans_lt hCV1

/-- Pairwise dimensionless Jacobian-ratio increment
`volSmoothWeight C_V r_e distHat * (Jj / barJj - Ji / barJi)` between target particle `i` and
neighbor `j`. -/
@[expose] def deltaJRatio (C_V r_e distHat Ji Jj barJi barJj : ℝ) : ℝ :=
  volSmoothWeight C_V r_e distHat * (Jj / barJj - Ji / barJi)

theorem deltaJRatio_def (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    deltaJRatio C_V r_e distHat Ji Jj barJi barJj =
      volSmoothWeight C_V r_e distHat * (Jj / barJj - Ji / barJi) :=
  rfl

@[simp]
theorem deltaJRatio_zero_param (r_e distHat Ji Jj barJi barJj : ℝ) :
    deltaJRatio 0 r_e distHat Ji Jj barJi barJj = 0 := by
  simp [deltaJRatio]

@[simp]
theorem deltaJRatio_self_dist (C_V r_e Ji Jj barJi barJj : ℝ) :
    deltaJRatio C_V r_e r_e Ji Jj barJi barJj = 0 := by
  simp [deltaJRatio]

@[simp]
theorem deltaJRatio_same (C_V r_e distHat J barJ : ℝ) :
    deltaJRatio C_V r_e distHat J J barJ barJ = 0 := by
  simp [deltaJRatio]

/-- Interchanging target `i` and neighbor `j` negates `deltaJRatio`. -/
theorem deltaJRatio_swap (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    deltaJRatio C_V r_e distHat Jj Ji barJj barJi =
      -deltaJRatio C_V r_e distHat Ji Jj barJi barJj := by
  simp only [deltaJRatio_def]
  ring

/-- Pairwise representative volume increment `deltaJRatio C_V r_e distHat Ji Jj barJi barJj * V0`
transferred from neighbor `j` to target particle `i`. -/
@[expose] def deltaRepVolume (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) : ℝ :=
  deltaJRatio C_V r_e distHat Ji Jj barJi barJj * V0

theorem deltaRepVolume_def (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 =
      deltaJRatio C_V r_e distHat Ji Jj barJi barJj * V0 :=
  rfl

@[simp]
theorem deltaRepVolume_zero_vol (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    deltaRepVolume C_V r_e distHat Ji Jj barJi barJj 0 = 0 := by
  simp [deltaRepVolume]

@[simp]
theorem deltaRepVolume_zero_param (r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    deltaRepVolume 0 r_e distHat Ji Jj barJi barJj V0 = 0 := by
  simp [deltaRepVolume]

@[simp]
theorem deltaRepVolume_self_dist (C_V r_e Ji Jj barJi barJj V0 : ℝ) :
    deltaRepVolume C_V r_e r_e Ji Jj barJi barJj V0 = 0 := by
  simp [deltaRepVolume]

@[simp]
theorem deltaRepVolume_same (C_V r_e distHat J barJ V0 : ℝ) :
    deltaRepVolume C_V r_e distHat J J barJ barJ V0 = 0 := by
  simp [deltaRepVolume]

/-- The volume increment `deltaRepVolume` equals the smoothing weight multiplied by the difference
of representative volumes between neighbor `j` and target `i`. -/
theorem deltaRepVolume_eq_sub_repPhysVolume (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 =
      volSmoothWeight C_V r_e distHat *
        (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) := by
  simp only [deltaRepVolume_def, deltaJRatio_def, repPhysVolume_def]
  ring

/-- Interchanging target `i` and neighbor `j` negates `deltaRepVolume`. -/
theorem deltaRepVolume_swap (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    deltaRepVolume C_V r_e distHat Jj Ji barJj barJi V0 =
      -deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 := by
  rw [deltaRepVolume_def, deltaJRatio_swap, deltaRepVolume_def]
  ring

/-- Smoothed representative volume `V_i + ΔV_{ij}` of the target particle `i` after a pairwise
interaction with neighbor `j`. -/
@[expose] def smoothedVolumeTarget (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) : ℝ :=
  repPhysVolume Ji barJi V0 + deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0

theorem smoothedVolumeTarget_def (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 =
      repPhysVolume Ji barJi V0 + deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 :=
  rfl

/-- Smoothed representative volume `V_j - ΔV_{ij}` of the neighbor particle `j` after a pairwise
interaction with target `i`. -/
@[expose] def smoothedVolumeNeighbor (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) : ℝ :=
  repPhysVolume Jj barJj V0 - deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0

theorem smoothedVolumeNeighbor_def (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 =
      repPhysVolume Jj barJj V0 - deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 :=
  rfl

@[simp]
theorem smoothedVolumeTarget_zero_param (r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget 0 r_e distHat Ji Jj barJi barJj V0 = repPhysVolume Ji barJi V0 := by
  simp [smoothedVolumeTarget]

@[simp]
theorem smoothedVolumeNeighbor_zero_param (r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor 0 r_e distHat Ji Jj barJi barJj V0 = repPhysVolume Jj barJj V0 := by
  simp [smoothedVolumeNeighbor]

@[simp]
theorem smoothedVolumeTarget_self_dist (C_V r_e Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget C_V r_e r_e Ji Jj barJi barJj V0 = repPhysVolume Ji barJi V0 := by
  simp [smoothedVolumeTarget]

@[simp]
theorem smoothedVolumeNeighbor_self_dist (C_V r_e Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor C_V r_e r_e Ji Jj barJi barJj V0 = repPhysVolume Jj barJj V0 := by
  simp [smoothedVolumeNeighbor]

@[simp]
theorem smoothedVolumeTarget_zero_vol (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj 0 = 0 := by
  simp [smoothedVolumeTarget]

@[simp]
theorem smoothedVolumeNeighbor_zero_vol (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj 0 = 0 := by
  simp [smoothedVolumeNeighbor]

/-- Symmetry of the pairwise linear volume update: the updated neighbor volume equals the updated
target volume with indices `i` and `j` swapped. -/
theorem smoothedVolumeNeighbor_eq_target_swap (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 =
      smoothedVolumeTarget C_V r_e distHat Jj Ji barJj barJi V0 := by
  rw [smoothedVolumeNeighbor_def, smoothedVolumeTarget_def, deltaRepVolume_swap]
  ring

/-- Convex-combination representation `V'_i = (1 - θ) V_i + θ V_j` of the smoothed target volume. -/
theorem smoothedVolumeTarget_eq_convex_comb (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 =
      (1 - volSmoothWeight C_V r_e distHat) * repPhysVolume Ji barJi V0 +
        volSmoothWeight C_V r_e distHat * repPhysVolume Jj barJj V0 := by
  rw [smoothedVolumeTarget_def, deltaRepVolume_eq_sub_repPhysVolume]
  ring

/-- Convex-combination representation `V'_j = (1 - θ) V_j + θ V_i` of the smoothed neighbor volume.
-/
theorem smoothedVolumeNeighbor_eq_convex_comb (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 =
      (1 - volSmoothWeight C_V r_e distHat) * repPhysVolume Jj barJj V0 +
        volSmoothWeight C_V r_e distHat * repPhysVolume Ji barJi V0 := by
  rw [smoothedVolumeNeighbor_eq_target_swap, smoothedVolumeTarget_eq_convex_comb]

/-- Exact sum conservation for the linear volume update `V'_i + V'_j = V_i + V_j`. -/
theorem smoothedVolumeTarget_add_smoothedVolumeNeighbor
    (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 +
        smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 =
      repPhysVolume Ji barJi V0 + repPhysVolume Jj barJj V0 := by
  rw [smoothedVolumeTarget_def, smoothedVolumeNeighbor_def]
  ring

/-- Pairwise volume discrepancy formula `V'_j - V'_i = (1 - 2 * θ) * (V_j - V_i)`. -/
theorem smoothedVolumeNeighbor_sub_smoothedVolumeTarget
    (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 -
        smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 =
      (1 - 2 * volSmoothWeight C_V r_e distHat) *
        (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) := by
  rw [smoothedVolumeNeighbor_def, smoothedVolumeTarget_def, deltaRepVolume_eq_sub_repPhysVolume]
  ring

/-- Exact quadratic $L^2$ dissipation identity
`V'_i ^ 2 + V'_j ^ 2 = V_i ^ 2 + V_j ^ 2 - 2 * θ * (1 - θ) * (V_j - V_i) ^ 2` for the linear
volume update. -/
theorem smoothedVolume_sq_add_sq_eq (C_V r_e distHat Ji Jj barJi barJj V0 : ℝ) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 ^ 2 +
        smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 ^ 2 =
      repPhysVolume Ji barJi V0 ^ 2 + repPhysVolume Jj barJj V0 ^ 2 -
        2 * volSmoothWeight C_V r_e distHat * (1 - volSmoothWeight C_V r_e distHat) *
          (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) ^ 2 := by
  rw [smoothedVolumeTarget_eq_convex_comb, smoothedVolumeNeighbor_eq_convex_comb]
  ring

/-- Discrete minimum bound `min V_i V_j ≤ V'_i` for `0 < r_e`, `0 ≤ distHat ≤ r_e`, and
`0 ≤ C_V ≤ 1`. -/
theorem min_le_smoothedVolumeTarget {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 := by
  have hθ0 : 0 ≤ volSmoothWeight C_V r_e distHat := volSmoothWeight_nonneg hre hdist hCV0
  have hθ1 : volSmoothWeight C_V r_e distHat ≤ 1 := volSmoothWeight_le_one hre hdist0 hCV0 hCV1
  have hm1 : min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      repPhysVolume Ji barJi V0 := min_le_left _ _
  have hm2 : min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      repPhysVolume Jj barJj V0 := min_le_right _ _
  rw [smoothedVolumeTarget_eq_convex_comb]
  nlinarith

/-- Discrete maximum bound `V'_i ≤ max V_i V_j` for `0 < r_e`, `0 ≤ distHat ≤ r_e`, and
`0 ≤ C_V ≤ 1`. -/
theorem smoothedVolumeTarget_le_max {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := by
  have hθ0 : 0 ≤ volSmoothWeight C_V r_e distHat := volSmoothWeight_nonneg hre hdist hCV0
  have hθ1 : volSmoothWeight C_V r_e distHat ≤ 1 := volSmoothWeight_le_one hre hdist0 hCV0 hCV1
  have hM1 : repPhysVolume Ji barJi V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := le_max_left _ _
  have hM2 : repPhysVolume Jj barJj V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := le_max_right _ _
  rw [smoothedVolumeTarget_eq_convex_comb]
  nlinarith

/-- Discrete minimum bound `min V_i V_j ≤ V'_j` for `0 < r_e`, `0 ≤ distHat ≤ r_e`, and
`0 ≤ C_V ≤ 1`. -/
theorem min_le_smoothedVolumeNeighbor {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 := by
  rw [min_comm, smoothedVolumeNeighbor_eq_target_swap]
  exact min_le_smoothedVolumeTarget hre hdist0 hdist hCV0 hCV1

/-- Discrete maximum bound `V'_j ≤ max V_i V_j` for `0 < r_e`, `0 ≤ distHat ≤ r_e`, and
`0 ≤ C_V ≤ 1`. -/
theorem smoothedVolumeNeighbor_le_max {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := by
  rw [max_comm, smoothedVolumeNeighbor_eq_target_swap]
  exact smoothedVolumeTarget_le_max hre hdist0 hdist hCV0 hCV1

/-- Non-expansiveness `|V'_j - V'_i| ≤ |V_j - V_i|` of the pairwise volume update for
`0 < r_e`, `0 ≤ distHat ≤ r_e`, and `0 ≤ C_V ≤ 1`. -/
theorem abs_smoothedVolumeNeighbor_sub_le {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    |smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 -
        smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0| ≤
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| := by
  have hθ0 : 0 ≤ volSmoothWeight C_V r_e distHat := volSmoothWeight_nonneg hre hdist hCV0
  have hθ1 : volSmoothWeight C_V r_e distHat ≤ 1 := volSmoothWeight_le_one hre hdist0 hCV0 hCV1
  have habs : |1 - 2 * volSmoothWeight C_V r_e distHat| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [smoothedVolumeNeighbor_sub_smoothedVolumeTarget, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) habs

/-- Strict contraction `|V'_j - V'_i| < |V_j - V_i|` when `0 < r_e`, `0 ≤ distHat < r_e`,
`0 < C_V < 1`, and `V_i ≠ V_j`. -/
theorem abs_smoothedVolumeNeighbor_sub_lt {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat < r_e)
    (hCV0 : 0 < C_V) (hCV1 : C_V < 1)
    (hne : repPhysVolume Ji barJi V0 ≠ repPhysVolume Jj barJj V0) :
    |smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 -
        smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0| <
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| := by
  have hθ0 : 0 < volSmoothWeight C_V r_e distHat := volSmoothWeight_pos hre hdist hCV0
  have hθ1 : volSmoothWeight C_V r_e distHat < 1 := volSmoothWeight_lt_one hre hdist0 hCV0 hCV1
  have habs : |1 - 2 * volSmoothWeight C_V r_e distHat| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiff_pos : 0 < |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| :=
    abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [smoothedVolumeNeighbor_sub_smoothedVolumeTarget, abs_mul]
  exact mul_lt_of_lt_one_left hdiff_pos habs

/-- Quadratic $L^2$ energy dissipation `V'_i ^ 2 + V'_j ^ 2 ≤ V_i ^ 2 + V_j ^ 2` for `0 < r_e`,
`0 ≤ distHat ≤ r_e`, and `0 ≤ C_V ≤ 1`. -/
theorem smoothedVolume_sq_add_sq_le {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1) :
    smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 ^ 2 +
        smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 ^ 2 ≤
      repPhysVolume Ji barJi V0 ^ 2 + repPhysVolume Jj barJj V0 ^ 2 := by
  have hθ0 : 0 ≤ volSmoothWeight C_V r_e distHat := volSmoothWeight_nonneg hre hdist hCV0
  have hθ1 : 0 ≤ 1 - volSmoothWeight C_V r_e distHat :=
    sub_nonneg.mpr (volSmoothWeight_le_one hre hdist0 hCV0 hCV1)
  have hdiss :
      0 ≤ 2 * volSmoothWeight C_V r_e distHat * (1 - volSmoothWeight C_V r_e distHat) *
        (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) ^ 2 := by
    positivity
  rw [smoothedVolume_sq_add_sq_eq]
  linarith

/-! ### Smoothed Reference Jacobians and Exact Rational-Linear Equivalence -/

/-- Updated smoothed reference Jacobian
`(Ji * barJi) / (Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj)` of the target
particle `i` after pairwise volume smoothing with neighbor `j`. -/
@[expose] def updatedBarJTarget (C_V r_e distHat Ji Jj barJi barJj : ℝ) : ℝ :=
  (Ji * barJi) / (Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj)

theorem updatedBarJTarget_def (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj =
      (Ji * barJi) / (Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj) :=
  rfl

/-- Updated smoothed reference Jacobian
`(Jj * barJj) / (Jj - barJj * deltaJRatio C_V r_e distHat Ji Jj barJi barJj)` of the neighbor
particle `j` after pairwise volume smoothing with target `i`. -/
@[expose] def updatedBarJNeighbor (C_V r_e distHat Ji Jj barJi barJj : ℝ) : ℝ :=
  (Jj * barJj) / (Jj - barJj * deltaJRatio C_V r_e distHat Ji Jj barJi barJj)

theorem updatedBarJNeighbor_def (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj =
      (Jj * barJj) / (Jj - barJj * deltaJRatio C_V r_e distHat Ji Jj barJi barJj) :=
  rfl

/-- Index-swap symmetry between `updatedBarJNeighbor` and `updatedBarJTarget`. -/
theorem updatedBarJNeighbor_eq_target_swap (C_V r_e distHat Ji Jj barJi barJj : ℝ) :
    updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj =
      updatedBarJTarget C_V r_e distHat Jj Ji barJj barJi := by
  rw [updatedBarJNeighbor_def, updatedBarJTarget_def, deltaJRatio_swap]
  ring_nf

@[simp]
theorem updatedBarJTarget_zero_param {Ji : ℝ} (hJi : Ji ≠ 0) (r_e distHat Jj barJi barJj : ℝ) :
    updatedBarJTarget 0 r_e distHat Ji Jj barJi barJj = barJi := by
  simp [updatedBarJTarget, mul_div_cancel_left₀ _ hJi]

@[simp]
theorem updatedBarJNeighbor_zero_param {Jj : ℝ} (hJj : Jj ≠ 0) (r_e distHat Ji barJi barJj : ℝ) :
    updatedBarJNeighbor 0 r_e distHat Ji Jj barJi barJj = barJj := by
  simp [updatedBarJNeighbor, mul_div_cancel_left₀ _ hJj]

@[simp]
theorem updatedBarJTarget_self_dist {Ji : ℝ} (hJi : Ji ≠ 0) (C_V r_e Jj barJi barJj : ℝ) :
    updatedBarJTarget C_V r_e r_e Ji Jj barJi barJj = barJi := by
  simp [updatedBarJTarget, mul_div_cancel_left₀ _ hJi]

@[simp]
theorem updatedBarJNeighbor_self_dist {Jj : ℝ} (hJj : Jj ≠ 0) (C_V r_e Ji barJi barJj : ℝ) :
    updatedBarJNeighbor C_V r_e r_e Ji Jj barJi barJj = barJj := by
  simp [updatedBarJNeighbor, mul_div_cancel_left₀ _ hJj]

/-- Convex-combination identity for the denominator of `updatedBarJTarget` whenever `barJi ≠ 0`. -/
theorem updatedBarJTarget_denom_eq {barJi : ℝ} (hbarJi : barJi ≠ 0)
    (C_V r_e distHat Ji Jj barJj : ℝ) :
    Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj =
      (1 - volSmoothWeight C_V r_e distHat) * Ji +
        volSmoothWeight C_V r_e distHat * (barJi * Jj / barJj) := by
  rw [deltaJRatio_def]
  field_simp [hbarJi]
  ring

/-- Convex-combination identity for the denominator of `updatedBarJNeighbor` whenever
`barJj ≠ 0`. -/
theorem updatedBarJNeighbor_denom_eq {barJj : ℝ} (hbarJj : barJj ≠ 0)
    (C_V r_e distHat Ji Jj barJi : ℝ) :
    Jj - barJj * deltaJRatio C_V r_e distHat Ji Jj barJi barJj =
      (1 - volSmoothWeight C_V r_e distHat) * Jj +
        volSmoothWeight C_V r_e distHat * (barJj * Ji / barJi) := by
  have h := updatedBarJTarget_denom_eq hbarJj C_V r_e distHat Jj Ji barJi
  rw [deltaJRatio_swap] at h
  linarith

/-- Strict positivity of the denominator `Ji + barJi * deltaJRatio ...` of `updatedBarJTarget` for
`0 < r_e`, `0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`. -/
theorem updatedBarJTarget_denom_pos {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) :
    0 < Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj := by
  rw [updatedBarJTarget_denom_eq hbarJi.ne']
  have hθ0 : 0 ≤ volSmoothWeight C_V r_e distHat := volSmoothWeight_nonneg hre hdist hCV0
  have hθ1 : volSmoothWeight C_V r_e distHat ≤ 1 := volSmoothWeight_le_one hre hdist0 hCV0 hCV1
  have hterm2 : 0 < barJi * Jj / barJj := by positivity
  rcases eq_or_lt_of_le hθ1 with h_eq | h_lt
  · rw [h_eq]
    linarith
  · have h1 : 0 < (1 - volSmoothWeight C_V r_e distHat) * Ji := mul_pos (sub_pos.mpr h_lt) hJi
    have h2 : 0 ≤ volSmoothWeight C_V r_e distHat * (barJi * Jj / barJj) :=
      mul_nonneg hθ0 hterm2.le
    linarith

/-- Strict positivity of the denominator `Jj - barJj * deltaJRatio ...` of `updatedBarJNeighbor`
for `0 < r_e`, `0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`. -/
theorem updatedBarJNeighbor_denom_pos {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) :
    0 < Jj - barJj * deltaJRatio C_V r_e distHat Ji Jj barJi barJj := by
  have h := updatedBarJTarget_denom_pos hre hdist0 hdist hCV0 hCV1 hJj hJi hbarJj hbarJi
  rw [deltaJRatio_swap] at h
  linarith

/-- Strict positivity of the updated target reference Jacobian `updatedBarJTarget` for `0 < r_e`,
`0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`. -/
theorem updatedBarJTarget_pos {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) :
    0 < updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj := by
  rw [updatedBarJTarget_def]
  exact div_pos (mul_pos hJi hbarJi)
    (updatedBarJTarget_denom_pos hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj)

/-- Strict positivity of the updated neighbor reference Jacobian `updatedBarJNeighbor` for
`0 < r_e`, `0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`. -/
theorem updatedBarJNeighbor_pos {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) :
    0 < updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj := by
  rw [updatedBarJNeighbor_eq_target_swap]
  exact updatedBarJTarget_pos hre hdist0 hdist hCV0 hCV1 hJj hJi hbarJj hbarJi

private lemma updatedBarJTarget_mul_smoothedVolumeTarget_of_ne_zero
    {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hbarJi : barJi ≠ 0)
    (hden : Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj ≠ 0) (V0 : ℝ) :
    updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj *
        smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 =
      Ji * V0 := by
  rw [updatedBarJTarget_def, smoothedVolumeTarget_def, repPhysVolume_def, deltaRepVolume_def]
  field_simp [hbarJi, hden]

private lemma repPhysVolume_updatedBarJTarget_of_ne_zero
    {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hJi : Ji ≠ 0) (hbarJi : barJi ≠ 0)
    (hden : Ji + barJi * deltaJRatio C_V r_e distHat Ji Jj barJi barJj ≠ 0) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 =
      smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 := by
  have hupd_ne : updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj ≠ 0 :=
    div_ne_zero (mul_ne_zero hJi hbarJi) hden
  rw [repPhysVolume_def, div_mul_eq_mul_div, div_eq_iff hupd_ne]
  calc
    Ji * V0 = updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj *
        smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 :=
      (updatedBarJTarget_mul_smoothedVolumeTarget_of_ne_zero hbarJi hden V0).symm
    _ = smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 *
        updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj := mul_comm _ _

/-- Exact rational-linear equivalence for the target particle: under `0 < r_e`,
`0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`, evaluating `repPhysVolume`
at `updatedBarJTarget` yields `smoothedVolumeTarget`. -/
theorem repPhysVolume_updatedBarJTarget {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 =
      smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0 :=
  repPhysVolume_updatedBarJTarget_of_ne_zero hJi.ne' hbarJi.ne'
    (updatedBarJTarget_denom_pos hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj).ne' V0

/-- Exact rational-linear equivalence for the neighbor particle: under `0 < r_e`,
`0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`, evaluating `repPhysVolume`
at `updatedBarJNeighbor` yields `smoothedVolumeNeighbor`. -/
theorem repPhysVolume_updatedBarJNeighbor {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 =
      smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 := by
  rw [updatedBarJNeighbor_eq_target_swap, smoothedVolumeNeighbor_eq_target_swap]
  exact repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJj hJi hbarJj hbarJi V0

/-- Exact pairwise representative volume conservation under the rational `barJ` update for
`0 < r_e`, `0 ≤ distHat ≤ r_e`, `0 ≤ C_V ≤ 1`, and positive `Ji, Jj, barJi, barJj`. -/
theorem repPhysVolume_updatedBarJ_sum_eq {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 +
        repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 =
      repPhysVolume Ji barJi V0 + repPhysVolume Jj barJj V0 := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    smoothedVolumeTarget_add_smoothedVolumeNeighbor]

/-- Convex-combination representation of `repPhysVolume` after `updatedBarJTarget`. -/
theorem repPhysVolume_updatedBarJTarget_eq_convex_comb {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 =
      (1 - volSmoothWeight C_V r_e distHat) * repPhysVolume Ji barJi V0 +
        volSmoothWeight C_V r_e distHat * repPhysVolume Jj barJj V0 := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    smoothedVolumeTarget_eq_convex_comb]

/-- Convex-combination representation of `repPhysVolume` after `updatedBarJNeighbor`. -/
theorem repPhysVolume_updatedBarJNeighbor_eq_convex_comb {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 =
      (1 - volSmoothWeight C_V r_e distHat) * repPhysVolume Jj barJj V0 +
        volSmoothWeight C_V r_e distHat * repPhysVolume Ji barJi V0 := by
  rw [repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    smoothedVolumeNeighbor_eq_convex_comb]

/-- Discrete minimum principle for the target particle's representative volume under
`updatedBarJTarget`. -/
theorem min_le_repPhysVolume_updatedBarJTarget {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact min_le_smoothedVolumeTarget hre hdist0 hdist hCV0 hCV1

/-- Discrete maximum principle for the target particle's representative volume under
`updatedBarJTarget`. -/
theorem repPhysVolume_updatedBarJTarget_le_max {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact smoothedVolumeTarget_le_max hre hdist0 hdist hCV0 hCV1

/-- Discrete minimum principle for the neighbor particle's representative volume under
`updatedBarJNeighbor`. -/
theorem min_le_repPhysVolume_updatedBarJNeighbor {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    min (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) ≤
      repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 := by
  rw [repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact min_le_smoothedVolumeNeighbor hre hdist0 hdist hCV0 hCV1

/-- Discrete maximum principle for the neighbor particle's representative volume under
`updatedBarJNeighbor`. -/
theorem repPhysVolume_updatedBarJNeighbor_le_max {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 ≤
      max (repPhysVolume Ji barJi V0) (repPhysVolume Jj barJj V0) := by
  rw [repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact smoothedVolumeNeighbor_le_max hre hdist0 hdist hCV0 hCV1

/-- Exact pairwise discrepancy identity `V'_j - V'_i = (1 - 2 * θ) * (V_j - V_i)` for
`repPhysVolume` evaluated at `updatedBarJNeighbor` and `updatedBarJTarget`. -/
theorem repPhysVolume_updatedBarJ_sub_eq {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 -
        repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 =
      (1 - 2 * volSmoothWeight C_V r_e distHat) *
        (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    smoothedVolumeNeighbor_sub_smoothedVolumeTarget]

/-- Pairwise non-expansiveness `|V'_j - V'_i| ≤ |V_j - V_i|` under `updatedBarJTarget` and
`updatedBarJNeighbor` for `0 ≤ C_V ≤ 1`. -/
theorem abs_repPhysVolume_updatedBarJ_sub_le {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    |repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 -
        repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0| ≤
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact abs_smoothedVolumeNeighbor_sub_le hre hdist0 hdist hCV0 hCV1

/-- Strict pairwise volume-discrepancy contraction `|V'_j - V'_i| < |V_j - V_i|` under
`updatedBarJTarget` and `updatedBarJNeighbor` when `0 < C_V < 1`, `0 ≤ distHat < r_e`, and
`V_i ≠ V_j`. -/
theorem abs_repPhysVolume_updatedBarJ_sub_lt {C_V r_e distHat Ji Jj barJi barJj V0 : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat < r_e)
    (hCV0 : 0 < C_V) (hCV1 : C_V < 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj)
    (hne : repPhysVolume Ji barJi V0 ≠ repPhysVolume Jj barJj V0) :
    |repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 -
        repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0| <
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist.le hCV0.le hCV1.le hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist.le hCV0.le hCV1.le hJi hJj hbarJi hbarJj]
  exact abs_smoothedVolumeNeighbor_sub_lt hre hdist0 hdist hCV0 hCV1 hne

/-- Exact quadratic $L^2$ dissipation identity
`V'_i ^ 2 + V'_j ^ 2 = V_i ^ 2 + V_j ^ 2 - 2 * θ * (1 - θ) * (V_j - V_i) ^ 2` for `repPhysVolume`
evaluated at `updatedBarJTarget` and `updatedBarJNeighbor`. -/
theorem repPhysVolume_updatedBarJ_sq_add_sq_eq {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 ^ 2 +
        repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 ^ 2 =
      repPhysVolume Ji barJi V0 ^ 2 + repPhysVolume Jj barJj V0 ^ 2 -
        2 * volSmoothWeight C_V r_e distHat * (1 - volSmoothWeight C_V r_e distHat) *
          (repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0) ^ 2 := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    smoothedVolume_sq_add_sq_eq]

/-- Pairwise quadratic $L^2$ energy dissipation `V'_i ^ 2 + V'_j ^ 2 ≤ V_i ^ 2 + V_j ^ 2` under
`updatedBarJTarget` and `updatedBarJNeighbor` for `0 ≤ C_V ≤ 1`. -/
theorem repPhysVolume_updatedBarJ_sq_add_sq_le {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0 ^ 2 +
        repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 ^ 2 ≤
      repPhysVolume Ji barJi V0 ^ 2 + repPhysVolume Jj barJj V0 ^ 2 := by
  rw [repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj,
    repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj]
  exact smoothedVolume_sq_add_sq_le hre hdist0 hdist hCV0 hCV1

/-! ### Over-Relaxation Instability Beyond Unit Smoothing Parameter -/

/-- Whenever the volume-smoothing parameter satisfies `1 < C_V` (with `0 < r_e` and `0 < V0`),
there exist positive Jacobians `Ji, Jj, barJi, barJj > 0` and an interior neighbor distance
`0 < distHat < r_e` for which `updatedBarJNeighbor < 0` (yielding a negative updated neighbor
volume) while the pairwise volume discrepancy strictly expands (`|V'_j - V'_i| > |V_j - V_i|`). -/
theorem exists_overRelaxation_instability_of_one_lt {C_V r_e V0 : ℝ}
    (hCV : 1 < C_V) (hre : 0 < r_e) (hV0 : 0 < V0) :
    ∃ distHat Ji Jj barJi barJj : ℝ,
      0 < distHat ∧ distHat < r_e ∧
      0 < Ji ∧ 0 < Jj ∧ 0 < barJi ∧ 0 < barJj ∧
      updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj < 0 ∧
      repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 < 0 ∧
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| <
        |repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj) V0 -
          repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj) V0| ∧
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| <
        |smoothedVolumeNeighbor C_V r_e distHat Ji Jj barJi barJj V0 -
          smoothedVolumeTarget C_V r_e distHat Ji Jj barJi barJj V0| := by
  let distHat : ℝ := r_e * ((C_V - 1) / (2 * C_V))
  let Ji : ℝ := C_V - 1
  let Jj : ℝ := 2 * (C_V + 1)
  refine ⟨distHat, Ji, Jj, 1, 1, ?_, ?_, ?_, ?_, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · have hsub : 0 < C_V - 1 := by linarith
    have hCV0 : 0 < C_V := by linarith
    positivity
  · have hCV0 : 0 < 2 * C_V := by linarith
    have hfrac : (C_V - 1) / (2 * C_V) < 1 := (div_lt_one hCV0).mpr (by linarith)
    exact mul_lt_of_lt_one_right hre hfrac
  · linarith
  · linarith
  · have hCV0 : 0 < C_V := by linarith
    have hθ : volSmoothWeight C_V r_e distHat = (C_V + 1) / 2 := by
      dsimp [distHat]
      rw [volSmoothWeight_def]
      field_simp [hre.ne', hCV0.ne']
      ring
    have hDJ : deltaJRatio C_V r_e distHat Ji Jj 1 1 = (C_V + 1) * (C_V + 3) / 2 := by
      rw [deltaJRatio_def, hθ]
      dsimp [Ji, Jj]
      ring
    have hden_j : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 = -(C_V ^ 2 - 1) / 2 := by
      rw [hDJ]
      dsimp [Jj]
      ring
    have hden_j_neg : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 < 0 := by
      rw [hden_j]
      nlinarith
    have hJj_pos : 0 < Jj * 1 := by
      dsimp [Jj]
      linarith
    rw [updatedBarJNeighbor_def]
    exact div_neg_of_pos_of_neg hJj_pos hden_j_neg
  · have hCV0 : 0 < C_V := by linarith
    have hθ : volSmoothWeight C_V r_e distHat = (C_V + 1) / 2 := by
      dsimp [distHat]
      rw [volSmoothWeight_def]
      field_simp [hre.ne', hCV0.ne']
      ring
    have hDJ : deltaJRatio C_V r_e distHat Ji Jj 1 1 = (C_V + 1) * (C_V + 3) / 2 := by
      rw [deltaJRatio_def, hθ]
      dsimp [Ji, Jj]
      ring
    have hden_j_neg : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 < 0 := by
      have hden_j : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 = -(C_V ^ 2 - 1) / 2 := by
        rw [hDJ]
        dsimp [Jj]
        ring
      rw [hden_j]
      nlinarith
    have hJj : 0 < Jj := by dsimp [Jj]; linarith
    have hupd_neg : updatedBarJNeighbor C_V r_e distHat Ji Jj 1 1 < 0 := by
      rw [updatedBarJNeighbor_def]
      exact div_neg_of_pos_of_neg (by positivity) hden_j_neg
    rw [repPhysVolume_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hJj hupd_neg) hV0
  · have hCV0 : 0 < C_V := by linarith
    have hθ : volSmoothWeight C_V r_e distHat = (C_V + 1) / 2 := by
      dsimp [distHat]
      rw [volSmoothWeight_def]
      field_simp [hre.ne', hCV0.ne']
      ring
    have hDJ : deltaJRatio C_V r_e distHat Ji Jj 1 1 = (C_V + 1) * (C_V + 3) / 2 := by
      rw [deltaJRatio_def, hθ]
      dsimp [Ji, Jj]
      ring
    have hden_i_pos : 0 < Ji + 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 := by
      have hden_i : Ji + 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 =
          (C_V ^ 2 + 6 * C_V + 1) / 2 := by
        rw [hDJ]
        dsimp [Ji]
        ring
      rw [hden_i]
      positivity
    have hden_j_neg : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 < 0 := by
      have hden_j : Jj - 1 * deltaJRatio C_V r_e distHat Ji Jj 1 1 = -(C_V ^ 2 - 1) / 2 := by
        rw [hDJ]
        dsimp [Jj]
        ring
      rw [hden_j]
      nlinarith
    have hden_j_swap : Jj + 1 * deltaJRatio C_V r_e distHat Jj Ji 1 1 ≠ 0 := by
      rw [deltaJRatio_swap]
      linarith
    have hJi_ne : Ji ≠ 0 := by dsimp [Ji]; linarith
    have hJj_ne : Jj ≠ 0 := by dsimp [Jj]; linarith
    have hVi : repPhysVolume Ji (updatedBarJTarget C_V r_e distHat Ji Jj 1 1) V0 =
        smoothedVolumeTarget C_V r_e distHat Ji Jj 1 1 V0 :=
      repPhysVolume_updatedBarJTarget_of_ne_zero hJi_ne one_ne_zero hden_i_pos.ne' V0
    have hVj : repPhysVolume Jj (updatedBarJNeighbor C_V r_e distHat Ji Jj 1 1) V0 =
        smoothedVolumeNeighbor C_V r_e distHat Ji Jj 1 1 V0 := by
      rw [updatedBarJNeighbor_eq_target_swap, smoothedVolumeNeighbor_eq_target_swap]
      exact repPhysVolume_updatedBarJTarget_of_ne_zero hJj_ne one_ne_zero hden_j_swap V0
    rw [hVi, hVj, smoothedVolumeNeighbor_sub_smoothedVolumeTarget, hθ]
    have hfactor : |(1 - 2 * ((C_V + 1) / 2))| = C_V := by
      have heq : 1 - 2 * ((C_V + 1) / 2) = -C_V := by ring
      rw [heq, abs_neg, abs_of_pos hCV0]
    have hdiff_pos : 0 < |repPhysVolume Jj 1 V0 - repPhysVolume Ji 1 V0| := by
      have hd : repPhysVolume Jj 1 V0 - repPhysVolume Ji 1 V0 = (C_V + 3) * V0 := by
        simp only [repPhysVolume_def, Ji, Jj]
        ring
      rw [hd]
      exact abs_pos.mpr (by positivity)
    rw [abs_mul, hfactor]
    exact lt_mul_of_one_lt_left hdiff_pos hCV
  · have hCV0 : 0 < C_V := by linarith
    have hθ : volSmoothWeight C_V r_e distHat = (C_V + 1) / 2 := by
      dsimp [distHat]
      rw [volSmoothWeight_def]
      field_simp [hre.ne', hCV0.ne']
      ring
    rw [smoothedVolumeNeighbor_sub_smoothedVolumeTarget, hθ]
    have hfactor : |(1 - 2 * ((C_V + 1) / 2))| = C_V := by
      have heq : 1 - 2 * ((C_V + 1) / 2) = -C_V := by ring
      rw [heq, abs_neg, abs_of_pos hCV0]
    have hdiff_pos : 0 < |repPhysVolume Jj 1 V0 - repPhysVolume Ji 1 V0| := by
      have hd : repPhysVolume Jj 1 V0 - repPhysVolume Ji 1 V0 = (C_V + 3) * V0 := by
        simp only [repPhysVolume_def, Ji, Jj]
        ring
      rw [hd]
      exact abs_pos.mpr (by positivity)
    rw [abs_mul, hfactor]
    exact lt_mul_of_one_lt_left hdiff_pos hCV

/-- At the divergent test setting `C_V = 10 ^ 5 * (10 : ℝ) ^ (-4 : ℤ)` (`= 10` for time step
`Δt = 10^{-4}`), there exist positive Jacobians `Ji, Jj, barJi, barJj > 0` and an interior neighbor
distance `0 < distHat < r_e` producing `updatedBarJNeighbor < 0` and strict oscillation
amplification `|V'_j - V'_i| > |V_j - V_i|`. -/
theorem exists_overRelaxation_instability_paper_test {r_e V0 : ℝ}
    (hre : 0 < r_e) (hV0 : 0 < V0) :
    (10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ) = 10 ∧
    ∃ distHat Ji Jj barJi barJj : ℝ,
      0 < distHat ∧ distHat < r_e ∧
      0 < Ji ∧ 0 < Jj ∧ 0 < barJi ∧ 0 < barJj ∧
      updatedBarJNeighbor ((10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ)) r_e distHat Ji Jj barJi barJj < 0 ∧
      |repPhysVolume Jj barJj V0 - repPhysVolume Ji barJi V0| <
        |repPhysVolume Jj
            (updatedBarJNeighbor ((10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ)) r_e distHat Ji Jj barJi barJj)
            V0 -
          repPhysVolume Ji
            (updatedBarJTarget ((10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ)) r_e distHat Ji Jj barJi barJj)
            V0| := by
  have hval : (10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ) = 10 := by norm_num
  refine ⟨hval, ?_⟩
  have hCV : 1 < (10 : ℝ) ^ 5 * (10 : ℝ) ^ (-4 : ℤ) := by linarith
  obtain ⟨d, Ji, Jj, bJi, bJj, hd0, hd1, hJi, hJj, hbJi, hbJj, hneg, _, hamp, _⟩ :=
    exists_overRelaxation_instability_of_one_lt hCV hre hV0
  exact ⟨d, Ji, Jj, bJi, bJj, hd0, hd1, hJi, hJj, hbJi, hbJj, hneg, hamp⟩

end Papers.arxiv_2607_28872
