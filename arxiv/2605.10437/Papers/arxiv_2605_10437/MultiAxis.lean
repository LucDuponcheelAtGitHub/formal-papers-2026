module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for
   Verifying Physical Collisions of CNC Programs", arXiv:2605.10437v1,
   https://arxiv.org/abs/2605.10437. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2605_10437.SpatialHeap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Multi-Axis Kinematics via Dual-Mutable Spatial Resources

This module formalizes Section 9 (Multi-Axis Kinematics via Dual-Mutable Spatial Resources) of
Yeonseok Lee, *"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `rotA`, `rotB`, `rotC`, `RotAxis`, `rotMatrix`, `compositeRot`: fundamental rotation matrices
  `R_A(θ_a)`, `R_B(θ_b)`, `R_C(θ_c)` and composite Table-Table rigid-body rotation
  `R_primary(θ_pri) R_secondary(θ_sec)` (Section 9.1.1, Eq. (17)–(19), `main.tex:1072-1100`).
- `voxelToVec`, `unitVoxel`, `centeredUnitVoxel`, `rotationalStockPath`: discrete voxel projection
  of continuous rotational stock sweeps `Stock_path` (Eq. (20), `main.tex:1105`).
- `cAxisSweepPoint`: continuous `90°` C-axis quarter-circle sweep of `(10, 0, 0)` (Eq. (21),
  `main.tex:1120-1128`).
- `DualMotionCmd`, `G005AxisSafe`, `G015AxisSafe`, `Eval5Axis`, `ValidTriple5Axis`: dual-mutable
  5-axis `G00` and `G01` commands, operational semantics, and Separation Logic triples
  (Sections 9.2–9.3, `main.tex:1141-1205`).

## Main results

- `rotA_mem_SO3`, `rotB_mem_SO3`, `rotC_mem_SO3`, `compositeRot_mem_SO3`: all Table-Table
  rotation matrices belong to `Matrix.specialOrthogonalGroup (Fin 3) ℝ` and preserve Euclidean
  norm (`rot_preserves_normSq`).
- `stockStart_subset_rotationalStockPath`, `rotationalStockPath_finite`: starting stock is
  contained in `Stock_path` (when initial angles are `0`), and every continuous rotational sweep
  of a finite stock grid projects to a **finite** subset of `ℤ³` (`main.tex:1108`).
- `cAxisSweep_formula`, `cAxisSweep_arc`, `cAxisSweep_voxels`: exact verification of the `90°`
  C-axis sweep example (Eq. (21)–(22), `main.tex:1112-1138`), including exact voxel inclusion
  analysis for corner-anchored vs. centered unit voxels.
- `frame_rule_5axis`, `g00_5axis_rule`: soundness of the Frame Rule and the verbatim 5-axis
  dual-motion `G00` inference rule (Section 9.2, `main.tex:1144-1167`).
- `g01_5axis_rule`, `g01_5axis_rule_verbatim_post`: sharp repaired 5-axis material-removal `G01`
  inference rule and verbatim Section 9.3 recovery corollary (`main.tex:1179-1198`).
- `counterexample_g01_5axis_env_collision`, `counterexample_g01_5axis_literal_postcondition`:
  compiling counterexamples to the literal Section 9.3 rule documented in
  `README.md` (`## Formalization Notes`).
- `nonvacuity_5axis_rules`: non-degenerate 3D joint-hypothesis witness for both 5-axis rules.
-/

public section

namespace Papers.arxiv_2605_10437

open scoped Matrix

/-! ### Fundamental Rotation Matrices `R_A, R_B, R_C ∈ SO(3)` (Eq. (17)–(19)) -/

/-- Rotation matrix `R_A(θ)` about the X (A) axis (Eq. (17), `main.tex:1073-1078`). -/
noncomputable def rotA (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

/-- Rotation matrix `R_B(θ)` about the Y (B) axis (Eq. (17), `main.tex:1079-1084`). -/
noncomputable def rotB (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 2 => Real.sin θ
    | 1, 1 => 1
    | 2, 0 => -Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

/-- Rotation matrix `R_C(θ)` about the Z (C) axis (Eq. (18), `main.tex:1088-1093`). -/
noncomputable def rotC (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ
    | 2, 2 => 1
    | _, _ => 0

/-- Rotary axis selector for a 5-axis Table-Table configuration (`A`, `B`, or `C`). -/
inductive RotAxis : Type
  | axisA
  | axisB
  | axisC
  deriving DecidableEq, Repr

/-- Fundamental rotation matrix associated with a rotary axis. -/
noncomputable def rotMatrix : RotAxis → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  | .axisA, θ => rotA θ
  | .axisB, θ => rotB θ
  | .axisC, θ => rotC θ

/-- Composite Table-Table rotation `R_primary(θ_pri) * R_secondary(θ_sec)`
(Eq. (19), `main.tex:1099`). -/
noncomputable def compositeRot (pri sec : RotAxis) (θPri θSec : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  rotMatrix pri θPri * rotMatrix sec θSec

@[simp]
theorem rotA_zero : rotA 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotA]

@[simp]
theorem rotB_zero : rotB 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB]

@[simp]
theorem rotC_zero : rotC 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotC]

@[simp]
theorem rotMatrix_zero (ax : RotAxis) : rotMatrix ax 0 = 1 := by
  cases ax <;> simp [rotMatrix]

@[simp]
theorem compositeRot_zero (pri sec : RotAxis) : compositeRot pri sec 0 0 = 1 := by
  simp [compositeRot]

/-- `R_A(θ) ∈ SO(3)` for all `θ ∈ ℝ`. -/
theorem rotA_mem_SO3 (θ : ℝ) : rotA θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotA, Matrix.mul_apply, Function.swap, Fin.sum_univ_three] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp only [rotA, Matrix.of_apply]
    nlinarith

/-- `R_B(θ) ∈ SO(3)` for all `θ ∈ ℝ`. -/
theorem rotB_mem_SO3 (θ : ℝ) : rotB θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotB, Matrix.mul_apply, Function.swap, Fin.sum_univ_three] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp only [rotB, Matrix.of_apply]
    nlinarith

/-- `R_C(θ) ∈ SO(3)` for all `θ ∈ ℝ`. -/
theorem rotC_mem_SO3 (θ : ℝ) : rotC θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotC, Matrix.mul_apply, Function.swap, Fin.sum_univ_three] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp only [rotC, Matrix.of_apply]
    nlinarith

theorem rotMatrix_mem_SO3 (ax : RotAxis) (θ : ℝ) :
    rotMatrix ax θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  cases ax
  · exact rotA_mem_SO3 θ
  · exact rotB_mem_SO3 θ
  · exact rotC_mem_SO3 θ

/-- Every composite Table-Table rotation belongs to `SO(3)`. -/
theorem compositeRot_mem_SO3 (pri sec : RotAxis) (θPri θSec : ℝ) :
    compositeRot pri sec θPri θSec ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotMatrix_mem_SO3 pri θPri) (rotMatrix_mem_SO3 sec θSec)

/-- Every matrix in `SO(3)` preserves the squared Euclidean norm `‖v‖₂²`. -/
theorem rot_preserves_normSq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (R.mulVec v i) ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  have horth : Rᵀ * R = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hdot : dotProduct (R.mulVec v) (R.mulVec v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  simpa [dotProduct, sq] using hdot

/-! ### Rotational Stock Path `Stock_path` (Eq. (20)) and `90°` C-Axis Example (Eq. (21)–(22)) -/

/-- Embed an integer voxel `v = (x, y, z) ∈ ℤ³` into `ℝ³`. -/
def voxelToVec (v : Voxel) : Fin 3 → ℝ
  | 0 => (v.1 : ℝ)
  | 1 => (v.2.1 : ℝ)
  | 2 => (v.2.2 : ℝ)

/-- Corner-anchored `1 × 1 × 1` unit voxel `[v_x, v_x + 1) × [v_y, v_y + 1) × [v_z, v_z + 1)`
matching floor discretization `S_grid` with `μ = 1`. -/
def unitVoxel (v : Voxel) : Set (Fin 3 → ℝ) :=
  { x | (v.1 : ℝ) ≤ x 0 ∧ x 0 < (v.1 : ℝ) + 1 ∧
        (v.2.1 : ℝ) ≤ x 1 ∧ x 1 < (v.2.1 : ℝ) + 1 ∧
        (v.2.2 : ℝ) ≤ x 2 ∧ x 2 < (v.2.2 : ℝ) + 1 }

/-- Centered closed `1 × 1 × 1` unit voxel `[v_x - 1/2, v_x + 1/2] × ...`. -/
def centeredUnitVoxel (v : Voxel) : Set (Fin 3 → ℝ) :=
  { x | (v.1 : ℝ) - 1 / 2 ≤ x 0 ∧ x 0 ≤ (v.1 : ℝ) + 1 / 2 ∧
        (v.2.1 : ℝ) - 1 / 2 ≤ x 1 ∧ x 1 ≤ (v.2.1 : ℝ) + 1 / 2 ∧
        (v.2.2 : ℝ) - 1 / 2 ≤ x 2 ∧ x 2 ≤ (v.2.2 : ℝ) + 1 / 2 }

/-- Rotational stock path `Stock_path` projected from continuous interpolation `t ∈ [0, 1]`
into the discrete Spatial Heap `ℤ³` (Section 9.1.1, Eq. (20), `main.tex:1105`). -/
def rotationalStockPath (pri sec : RotAxis) (θPri θSec : ℝ → ℝ)
    (stockStart : Finset Voxel) : Set Voxel :=
  { v | ∃ p ∈ stockStart, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((compositeRot pri sec (θPri t) (θSec t)).mulVec (voxelToVec p)) ∈ unitVoxel v }

/-- When initial rotary angles are zero (`θ_pri(0) = 0`, `θ_sec(0) = 0`), every starting stock
voxel belongs to `Stock_path`. -/
theorem stockStart_subset_rotationalStockPath (pri sec : RotAxis)
    {θPri θSec : ℝ → ℝ} (h0Pri : θPri 0 = 0) (h0Sec : θSec 0 = 0)
    (stockStart : Finset Voxel) :
    (stockStart : Set Voxel) ⊆ rotationalStockPath pri sec θPri θSec stockStart := by
  intro p hp
  refine ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [h0Pri, h0Sec, compositeRot_zero, Matrix.one_mulVec]
  exact ⟨le_rfl, lt_add_one _, le_rfl, lt_add_one _, le_rfl, lt_add_one _⟩

/-- **Finiteness of Rotational Stock Projection (`main.tex:1108`)**:
for any finite starting stock `stockStart` and any angle trajectories `θ_pri, θ_sec`, the
continuous rotational sweep projects to a **finite** set of discrete voxels in `ℤ³`. -/
theorem rotationalStockPath_finite (pri sec : RotAxis) (θPri θSec : ℝ → ℝ)
    (stockStart : Finset Voxel) :
    (rotationalStockPath pri sec θPri θSec stockStart).Finite := by
  let M : ℕ := stockStart.sup (fun p ↦ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs) + 1
  refine (safetyBox M).finite_toSet.subset ?_
  intro v hv
  rcases hv with ⟨p, hp, t, _, hmem⟩
  rw [Finset.mem_coe, mem_safetyBox_iff, chebyshevNorm_le_iff]
  set x := (compositeRot pri sec (θPri t) (θSec t)).mulVec (voxelToVec p)
  have hnorm := rot_preserves_normSq (compositeRot_mem_SO3 pri sec (θPri t) (θSec t)) (voxelToVec p)
  simp only [Fin.sum_univ_three, voxelToVec] at hnorm
  have hR : (p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs : ℕ) ≤ M - 1 := by
    have hsup := Finset.le_sup (f := fun q : Voxel ↦ q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs) hp
    omega
  have hp_le : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤ ((M - 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : |(p.1 : ℝ)| = (p.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have h2 : |(p.2.1 : ℝ)| = (p.2.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have h3 : |(p.2.2 : ℝ)| = (p.2.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hsum : |(p.1 : ℝ)| + |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [h1, h2, h3]
      exact_mod_cast hR
    have hsq : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 ≤
        (|(p.1 : ℝ)| + |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)|) ^ 2 := by
      have ha : 0 ≤ |(p.1 : ℝ)| := abs_nonneg _
      have hb : 0 ≤ |(p.2.1 : ℝ)| := abs_nonneg _
      have hc : 0 ≤ |(p.2.2 : ℝ)| := abs_nonneg _
      have ha2 : (p.1 : ℝ) ^ 2 = |(p.1 : ℝ)| ^ 2 := (sq_abs _).symm
      have hb2 : (p.2.1 : ℝ) ^ 2 = |(p.2.1 : ℝ)| ^ 2 := (sq_abs _).symm
      have hc2 : (p.2.2 : ℝ) ^ 2 = |(p.2.2 : ℝ)| ^ 2 := (sq_abs _).symm
      nlinarith
    have hnonneg : 0 ≤ |(p.1 : ℝ)| + |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| := by positivity
    nlinarith
  have hcoord : ∀ i : Fin 3, -((M - 1 : ℕ) : ℝ) ≤ x i ∧ x i ≤ ((M - 1 : ℕ) : ℝ) := by
    intro i
    have hnorm' : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 =
        (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 := hnorm
    have hxi : (x i) ^ 2 ≤ ((M - 1 : ℕ) : ℝ) ^ 2 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hM0 : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hMcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    have hMpos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have : (M - 1 : ℕ) + 1 = M := Nat.sub_add_cancel hMpos
    exact_mod_cast this
  rcases hmem with ⟨hx0lo, hx0hi, hx1lo, hx1hi, hx2lo, hx2hi⟩
  have hb0 := hcoord 0
  have hb1 := hcoord 1
  have hb2 := hcoord 2
  have hcast : ∀ (k : ℤ), (-(M : ℝ) < (k : ℝ) + 1 ∧ (k : ℝ) ≤ (M : ℝ)) →
      (-(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)) := by
    intro k ⟨hlo, hhi⟩
    have hlo' : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hhi' : (k : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast hhi
    have h1 : -(M : ℤ) - 1 < k := Int.cast_lt.mp hlo'
    have h2 : k ≤ (M : ℤ) := Int.cast_le.mp hhi'
    omega
  refine ⟨hcast v.1 ⟨by linarith, by linarith⟩,
    hcast v.2.1 ⟨by linarith, by linarith⟩,
    hcast v.2.2 ⟨by linarith, by linarith⟩⟩

/-- Continuous trajectory `p'(t)` for the `90°` C-axis sweep of `(10, 0, 0)` on a B-C trunnion
(`main.tex:1120-1128`). -/
noncomputable def cAxisSweepPoint (t : ℝ) : Fin 3 → ℝ :=
  (compositeRot .axisB .axisC 0 (t * (Real.pi / 2))).mulVec (voxelToVec (10, 0, 0))

/-- **Exact `90°` C-Axis Sweep Formula** (Section 9.1.1, Eq. (21), `main.tex:1120-1128`):
`p'(t) = (10 cos(t π/2), 10 sin(t π/2), 0)`. -/
theorem cAxisSweep_formula (t : ℝ) :
    cAxisSweepPoint t 0 = 10 * Real.cos (t * (Real.pi / 2)) ∧
    cAxisSweepPoint t 1 = 10 * Real.sin (t * (Real.pi / 2)) ∧
    cAxisSweepPoint t 2 = 0 := by
  unfold cAxisSweepPoint compositeRot
  simp only [rotMatrix, rotB_zero, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rotC, voxelToVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Quarter-circle arc invariant (`main.tex:1130`): radius `10` in the XY plane from
`(10, 0, 0)` at `t = 0` to `(0, 10, 0)` at `t = 1`. -/
theorem cAxisSweep_arc :
    (∀ t, (cAxisSweepPoint t 0) ^ 2 + (cAxisSweepPoint t 1) ^ 2 = 100 ∧
      cAxisSweepPoint t 2 = 0) ∧
    cAxisSweepPoint 0 = voxelToVec (10, 0, 0) ∧
    cAxisSweepPoint 1 = voxelToVec (0, 10, 0) := by
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula t
    rw [hx, hy, hz]
    have hsc := Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
    exact ⟨by nlinarith, rfl⟩
  · ext i
    obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula 0
    fin_cases i
    · simp [hx, voxelToVec]
    · simp [hy, voxelToVec]
    · simp [hz, voxelToVec]
  · ext i
    obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula 1
    fin_cases i
    · simp [hx, voxelToVec]
    · simp [hy, voxelToVec]
    · simp [hz, voxelToVec]

/-- Exact discrete voxel membership along the `90°` C-axis sweep (Eq. (22), `main.tex:1135`):
`(10, 0, 0)`, `(0, 10, 0)`, `(9, 2, 0)`, and `(9, 3, 0)` lie in the corner-anchored sweep
`rotationalStockPath`; `(10, 1, 0)` lies outside corner-anchored `[10, 11) × [1, 2) × [0, 1)`
(since `10² + 1² = 101 > 100`) while intersecting centered
`[9.5, 10.5] × [0.5, 1.5] × [-0.5, 0.5]`. -/
theorem cAxisSweep_voxels :
    let S := rotationalStockPath .axisB .axisC (fun _ ↦ 0) (fun t ↦ t * (Real.pi / 2)) {(10, 0, 0)}
    (10, 0, 0) ∈ S ∧
    (0, 10, 0) ∈ S ∧
    (9, 2, 0) ∈ S ∧
    (9, 3, 0) ∈ S ∧
    (10, 1, 0) ∉ S ∧
    (∃ t ∈ Set.Icc (0 : ℝ) 1, cAxisSweepPoint t ∈ centeredUnitVoxel (10, 1, 0)) := by
  intro S
  have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have harcsin_mem : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      let t := Real.arcsin y / (Real.pi / 2)
      t ∈ Set.Icc (0 : ℝ) 1 ∧ t * (Real.pi / 2) = Real.arcsin y := by
    intro y hy0 hy1 t
    have hmul : t * (Real.pi / 2) = Real.arcsin y := div_mul_cancel₀ _ (ne_of_gt hpi)
    have hlo : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.mpr hy0
    have hhi : Real.arcsin y ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two y
    exact ⟨⟨div_nonneg hlo (le_of_lt hpi), (div_le_one hpi).mpr hhi⟩, hmul⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (10, 0, 0) at t = 0
    refine ⟨(10, 0, 0), Finset.mem_singleton_self _, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    change cAxisSweepPoint 0 ∈ unitVoxel (10, 0, 0)
    rw [cAxisSweep_arc.2.1]
    simp only [unitVoxel, voxelToVec, Set.mem_ofPred_eq]
    norm_num
  · -- (0, 10, 0) at t = 1
    refine ⟨(10, 0, 0), Finset.mem_singleton_self _, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    change cAxisSweepPoint 1 ∈ unitVoxel (0, 10, 0)
    rw [cAxisSweep_arc.2.2]
    simp only [unitVoxel, voxelToVec, Set.mem_ofPred_eq]
    norm_num
  · -- (9, 2, 0) at y = 2.5 / 10 = 1/4: 10 cos = 10 * √(15/16) = √93.75 ∈ [9, 10)
    obtain ⟨htIcc, htmul⟩ := harcsin_mem (1 / 4) (by norm_num) (by norm_num)
    refine ⟨(10, 0, 0), Finset.mem_singleton_self _, Real.arcsin (1 / 4) / (Real.pi / 2), htIcc, ?_⟩
    change cAxisSweepPoint (Real.arcsin (1 / 4) / (Real.pi / 2)) ∈ unitVoxel (9, 2, 0)
    obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula (Real.arcsin (1 / 4) / (Real.pi / 2))
    rw [htmul] at hx hy
    have hsin : Real.sin (Real.arcsin (1 / 4)) = 1 / 4 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_nonneg : 0 ≤ Real.cos (Real.arcsin (1 / 4)) := Real.cos_arcsin_nonneg _
    have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (1 / 4))
    have hcos_sq : Real.cos (Real.arcsin (1 / 4)) ^ 2 = 15 / 16 := by rw [hsin] at hsc; linarith
    simp only [unitVoxel, Set.mem_ofPred_eq]
    rw [hx, hy, hz, hsin]
    refine ⟨by nlinarith, by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- (9, 3, 0) at y = 3 / 10: 10 cos = √91 ∈ [9, 10)
    obtain ⟨htIcc, htmul⟩ := harcsin_mem (3 / 10) (by norm_num) (by norm_num)
    refine ⟨(10, 0, 0), Finset.mem_singleton_self _,
      Real.arcsin (3 / 10) / (Real.pi / 2), htIcc, ?_⟩
    change cAxisSweepPoint (Real.arcsin (3 / 10) / (Real.pi / 2)) ∈ unitVoxel (9, 3, 0)
    obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula (Real.arcsin (3 / 10) / (Real.pi / 2))
    rw [htmul] at hx hy
    have hsin : Real.sin (Real.arcsin (3 / 10)) = 3 / 10 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_nonneg : 0 ≤ Real.cos (Real.arcsin (3 / 10)) := Real.cos_arcsin_nonneg _
    have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (3 / 10))
    have hcos_sq : Real.cos (Real.arcsin (3 / 10)) ^ 2 = 91 / 100 := by rw [hsin] at hsc; linarith
    simp only [unitVoxel, Set.mem_ofPred_eq]
    rw [hx, hy, hz, hsin]
    refine ⟨by nlinarith, by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- (10, 1, 0) ∉ corner-anchored S because x ≥ 10 ∧ y ≥ 1 ⇒ x² + y² ≥ 101 > 100
    rintro ⟨p, hp, t, _, hmem⟩
    rw [Finset.mem_singleton] at hp
    subst hp
    have harc := (cAxisSweep_arc.1 t).1
    change cAxisSweepPoint t ∈ unitVoxel (10, 1, 0) at hmem
    rcases hmem with ⟨hxlo, _, hylo, _, _, _⟩
    norm_num at hxlo hylo
    nlinarith
  · -- (10, 1, 0) IS intersected under centered unit voxels at y = 1 / 10
    obtain ⟨htIcc, htmul⟩ := harcsin_mem (1 / 10) (by norm_num) (by norm_num)
    refine ⟨Real.arcsin (1 / 10) / (Real.pi / 2), htIcc, ?_⟩
    obtain ⟨hx, hy, hz⟩ := cAxisSweep_formula (Real.arcsin (1 / 10) / (Real.pi / 2))
    rw [htmul] at hx hy
    have hsin : Real.sin (Real.arcsin (1 / 10)) = 1 / 10 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_nonneg : 0 ≤ Real.cos (Real.arcsin (1 / 10)) := Real.cos_arcsin_nonneg _
    have hsc := Real.sin_sq_add_cos_sq (Real.arcsin (1 / 10))
    have hcos_sq : Real.cos (Real.arcsin (1 / 10)) ^ 2 = 99 / 100 := by rw [hsin] at hsc; linarith
    simp only [centeredUnitVoxel, Set.mem_ofPred_eq]
    rw [hx, hy, hz, hsin]
    refine ⟨by nlinarith, by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 5-Axis Dual-Motion Commands, Semantics, and Verification Rules (§9.2–§9.3) -/

/-- Dual-mutable 5-axis CNC motion commands (Sections 9.2–9.3, `main.tex:1158, 1189`). -/
inductive DualMotionCmd : Type
  | g00 (vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel)
  | g01 (vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel)

/-- Safety guard for 5-axis dual-motion rapid transit `G00` (Section 9.2, `main.tex:1147`):
tool path and stock path are owned, disjoint from each other, and free of cross-obstacles and
environment fixtures. -/
def G005AxisSafe (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) : Prop :=
  (vPath ∪ stockPath) ⊆ h.keys ∧
  vFinal ⊆ vPath ∧
  stockFinal ⊆ stockPath ∧
  Disjoint vPath stockPath ∧
  (∀ c ∈ vPath, h.lookup c = some .tool ∨ h.lookup c = some .empty) ∧
  (∀ c ∈ stockPath, h.lookup c = some .stock ∨ h.lookup c = some .empty)

theorem g005AxisSafe_iff (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) :
    G005AxisSafe h vFinal vPath stockFinal stockPath ↔
      (vPath ∪ stockPath) ⊆ h.keys ∧
      vFinal ⊆ vPath ∧
      stockFinal ⊆ stockPath ∧
      Disjoint vPath stockPath ∧
      (∀ c ∈ vPath, h.lookup c = some .tool ∨ h.lookup c = some .empty) ∧
      (∀ c ∈ stockPath, h.lookup c = some .stock ∨ h.lookup c = some .empty) := Iff.rfl

/-- Heap transition for 5-axis dual-motion `G00`: maps `vFinal` to `Tool`, `stockFinal` to
`Stock`, trailing `(vPath \ vFinal) ∪ (stockPath \ stockFinal)` to `Empty`, and preserves
voxels outside `vPath ∪ stockPath`. -/
def g005AxisUpdate (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) : SpatialHeap Status :=
  overrideRegion
    (overrideRegion
      (overrideRegion h ((vPath \ vFinal) ∪ (stockPath \ stockFinal)) .empty)
      stockFinal .stock)
    vFinal .tool

/-- Safety guard for 5-axis material removal `G01` (Section 9.3):
both paths are owned and completely disjoint from static environment fixtures. -/
def G015AxisSafe (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) : Prop :=
  (vPath ∪ stockPath) ⊆ h.keys ∧
  vFinal ⊆ vPath ∧
  stockFinal ⊆ stockPath ∧
  ∀ c ∈ vPath ∪ stockPath, h.lookup c ≠ some .environment

theorem g015AxisSafe_iff (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) :
    G015AxisSafe h vFinal vPath stockFinal stockPath ↔
      (vPath ∪ stockPath) ⊆ h.keys ∧
      vFinal ⊆ vPath ∧
      stockFinal ⊆ stockPath ∧
      ∀ c ∈ vPath ∪ stockPath, h.lookup c ≠ some .environment := Iff.rfl

/-- Heap transition for 5-axis material removal `G01`: removes `vCut = vPath ∩ stockPath` from
`stockFinal` (leaving `remStock = stockFinal \ vCut`), maps `vFinal` to `Tool`, `remStock` to
`Stock`, and `(vPath ∪ stockPath) \ (vFinal ∪ remStock)` to `Empty`. -/
def g015AxisUpdate (h : SpatialHeap Status)
    (vFinal vPath stockFinal stockPath : Finset Voxel) : SpatialHeap Status :=
  let vCut := vPath ∩ stockPath
  let remStock := stockFinal \ vCut
  overrideRegion
    (overrideRegion
      (overrideRegion h ((vPath ∪ stockPath) \ (vFinal ∪ remStock)) .empty)
      remStock .stock)
    vFinal .tool

/-- Footprint-local big-step operational semantics for 5-axis dual-motion commands. -/
inductive Eval5Axis : DualMotionCmd → SpatialHeap Status → Option (SpatialHeap Status) → Prop
  | g00_ok {h : SpatialHeap Status}
      {vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel}
      (hsafe : G005AxisSafe h vFinal vPath stockFinal stockPath) :
      Eval5Axis (.g00 vStart vFinal vPath stockStart stockFinal stockPath) h
        (some (g005AxisUpdate h vFinal vPath stockFinal stockPath))
  | g00_fault {h : SpatialHeap Status}
      {vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel}
      (hunsafe : ¬ G005AxisSafe h vFinal vPath stockFinal stockPath) :
      Eval5Axis (.g00 vStart vFinal vPath stockStart stockFinal stockPath) h none
  | g01_ok {h : SpatialHeap Status}
      {vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel}
      (hsafe : G015AxisSafe h vFinal vPath stockFinal stockPath) :
      Eval5Axis (.g01 vStart vFinal vPath stockStart stockFinal stockPath) h
        (some (g015AxisUpdate h vFinal vPath stockFinal stockPath))
  | g01_fault {h : SpatialHeap Status}
      {vStart vFinal vPath stockStart stockFinal stockPath : Finset Voxel}
      (hunsafe : ¬ G015AxisSafe h vFinal vPath stockFinal stockPath) :
      Eval5Axis (.g01 vStart vFinal vPath stockStart stockFinal stockPath) h none

/-- Separation Logic triple validity for 5-axis dual-motion commands. -/
def ValidTriple5Axis (P : Assertion Status) (C : DualMotionCmd) (Q : Assertion Status) : Prop :=
  ∀ h, P h → ¬ Eval5Axis C h none ∧ ∀ h', Eval5Axis C h (some h') → Q h'

theorem validTriple5Axis_iff (P : Assertion Status) (C : DualMotionCmd) (Q : Assertion Status) :
    ValidTriple5Axis P C Q ↔
      ∀ h, P h → ¬ Eval5Axis C h none ∧ ∀ h', Eval5Axis C h (some h') → Q h' := Iff.rfl

theorem eval5Axis_deterministic {C : DualMotionCmd} {h : SpatialHeap Status}
    {r₁ r₂ : Option (SpatialHeap Status)}
    (he₁ : Eval5Axis C h r₁) (he₂ : Eval5Axis C h r₂) : r₁ = r₂ := by
  cases he₁ with
  | g00_ok hsafe => cases he₂ with
    | g00_ok => rfl
    | g00_fault hn => exact absurd hsafe hn
  | g00_fault hunsafe => cases he₂ with
    | g00_ok hs => exact absurd hs hunsafe
    | g00_fault => rfl
  | g01_ok hsafe => cases he₂ with
    | g01_ok => rfl
    | g01_fault hn => exact absurd hsafe hn
  | g01_fault hunsafe => cases he₂ with
    | g01_ok hs => exact absurd hs hunsafe
    | g01_fault => rfl

theorem eval5Axis_total (C : DualMotionCmd) (h : SpatialHeap Status) :
    ∃ r, Eval5Axis C h r := by
  classical
  cases C with
  | g00 vStart vFinal vPath stockStart stockFinal stockPath =>
      by_cases hs : G005AxisSafe h vFinal vPath stockFinal stockPath
      · exact ⟨some _, .g00_ok hs⟩
      · exact ⟨none, .g00_fault hs⟩
  | g01 vStart vFinal vPath stockStart stockFinal stockPath =>
      by_cases hs : G015AxisSafe h vFinal vPath stockFinal stockPath
      · exact ⟨some _, .g01_ok hs⟩
      · exact ⟨none, .g01_fault hs⟩

private lemma overrideRegion_union_local {h₁ h₂ : SpatialHeap Status} {V : Finset Voxel}
    (hV : V ⊆ h₁.keys) (θ : Status) :
    overrideRegion (heapUnion h₁ h₂) V θ = heapUnion (overrideRegion h₁ V θ) h₂ := by
  apply Finmap.ext_lookup
  intro c
  rw [lookup_overrideRegion]
  by_cases hcV : c ∈ V
  · simp only [hcV, ↓reduceIte]
    have hc1 : c ∈ (overrideRegion h₁ V θ).keys := by
      rw [keys_overrideRegion, Finset.mem_union]; exact Or.inl hcV
    rw [heapUnion_lookup_left hc1, lookup_overrideRegion]
    simp only [hcV, ↓reduceIte]
  · simp only [hcV, ↓reduceIte]
    by_cases hc1 : c ∈ h₁.keys
    · have hc1' : c ∈ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]; exact Or.inr hc1
      rw [heapUnion_lookup_left hc1, heapUnion_lookup_left hc1', lookup_overrideRegion]
      simp only [hcV, ↓reduceIte]
    · have hc1' : c ∉ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]
        exact fun h' ↦ hc1 (h'.elim (fun hv ↦ hV hv) id)
      rw [heapUnion_lookup_right hc1, heapUnion_lookup_right hc1']

/-- **Frame Rule for 5-Axis Dual-Motion Commands**:
if `{P} C {Q}`, then `{P ∗ R} C {Q ∗ R}` for any frame `R`. -/
theorem frame_rule_5axis {P Q R : Assertion Status} {C : DualMotionCmd}
    (ht : ValidTriple5Axis P C Q) :
    ValidTriple5Axis (sepConj P R) C (sepConj Q R) := by
  intro h hpr
  rw [sepConj_iff] at hpr
  rcases hpr with ⟨h₁, h₂, hd, rfl, hp, hr⟩
  obtain ⟨hnf, hpost⟩ := ht h₁ hp
  cases C with
  | g00 vStart vFinal vPath stockStart stockFinal stockPath =>
      obtain ⟨r₁, he₁⟩ := eval5Axis_total _ h₁
      cases r₁ with
      | none => exact absurd he₁ hnf
      | some h₁' =>
          cases he₁ with
          | g00_ok hsafe =>
              rcases hsafe with ⟨hdom, hfin, hsfin, hdisj, hvok, hsok⟩
              have hsafe' : G005AxisSafe (heapUnion h₁ h₂) vFinal vPath stockFinal stockPath := by
                refine ⟨by
                  rw [heapUnion_keys]
                  exact Finset.Subset.trans hdom Finset.subset_union_left,
                  hfin, hsfin, hdisj, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
                · rw [heapUnion_lookup_left (hdom (Finset.mem_union_left _ hc))]; exact hvok c hc
                · rw [heapUnion_lookup_left (hdom (Finset.mem_union_right _ hc))]; exact hsok c hc
              set clear0 := (vPath \ vFinal) ∪ (stockPath \ stockFinal)
              have hsub1 : clear0 ⊆ h₁.keys :=
                Finset.Subset.trans
                  (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset) hdom
              have hk1 : (overrideRegion h₁ clear0 .empty).keys = h₁.keys := by
                rw [keys_overrideRegion]; exact Finset.union_eq_right.mpr hsub1
              have hsub2 : stockFinal ⊆ (overrideRegion h₁ clear0 .empty).keys := by
                rw [hk1]
                exact Finset.Subset.trans hsfin
                  (Finset.Subset.trans Finset.subset_union_right hdom)
              have hk2 : (overrideRegion (overrideRegion h₁ clear0 .empty)
                  stockFinal .stock).keys = h₁.keys := by
                rw [keys_overrideRegion, hk1]
                exact Finset.union_eq_right.mpr (by rwa [hk1] at hsub2)
              have hsub3 : vFinal ⊆ (overrideRegion (overrideRegion h₁ clear0 .empty)
                  stockFinal .stock).keys := by
                rw [hk2]
                exact Finset.Subset.trans hfin
                  (Finset.Subset.trans Finset.subset_union_left hdom)
              have hk3 : (g005AxisUpdate h₁ vFinal vPath stockFinal stockPath).keys = h₁.keys := by
                unfold g005AxisUpdate
                rw [keys_overrideRegion, hk2]
                exact Finset.union_eq_right.mpr (by rwa [hk2] at hsub3)
              have heq : g005AxisUpdate (heapUnion h₁ h₂) vFinal vPath stockFinal stockPath =
                  heapUnion (g005AxisUpdate h₁ vFinal vPath stockFinal stockPath) h₂ := by
                unfold g005AxisUpdate
                rw [overrideRegion_union_local hsub1 .empty,
                  overrideRegion_union_local hsub2 .stock,
                  overrideRegion_union_local hsub3 .tool]
              have hd' : heapDisjoint (g005AxisUpdate h₁ vFinal vPath stockFinal stockPath) h₂ := by
                rw [heapDisjoint_iff_keys, hk3]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
              refine ⟨fun hf ↦ by cases hf with | g00_fault hn => exact hn hsafe',
                fun h' hh' ↦ ?_⟩
              cases hh' with
              | g00_ok _ =>
                  rw [heq]
                  exact (sepConj_iff Q R _).mpr ⟨_, h₂, hd', rfl,
                    hpost _ (.g00_ok ⟨hdom, hfin, hsfin, hdisj, hvok, hsok⟩), hr⟩
  | g01 vStart vFinal vPath stockStart stockFinal stockPath =>
      obtain ⟨r₁, he₁⟩ := eval5Axis_total _ h₁
      cases r₁ with
      | none => exact absurd he₁ hnf
      | some h₁' =>
          cases he₁ with
          | g01_ok hsafe =>
              rcases hsafe with ⟨hdom, hfin, hsfin, hnoenv⟩
              have hsafe' : G015AxisSafe (heapUnion h₁ h₂) vFinal vPath stockFinal stockPath := by
                refine ⟨by
                  rw [heapUnion_keys]
                  exact Finset.Subset.trans hdom Finset.subset_union_left,
                  hfin, hsfin, fun c hc ↦ ?_⟩
                rw [heapUnion_lookup_left (hdom hc)]; exact hnoenv c hc
              set vCut := vPath ∩ stockPath
              set remStock := stockFinal \ vCut
              set clear1 := (vPath ∪ stockPath) \ (vFinal ∪ remStock)
              have hsub1 : clear1 ⊆ h₁.keys :=
                Finset.Subset.trans Finset.sdiff_subset hdom
              have hk1 : (overrideRegion h₁ clear1 .empty).keys = h₁.keys := by
                rw [keys_overrideRegion]; exact Finset.union_eq_right.mpr hsub1
              have hsub2 : remStock ⊆ (overrideRegion h₁ clear1 .empty).keys := by
                rw [hk1]
                exact Finset.Subset.trans Finset.sdiff_subset
                  (Finset.Subset.trans hsfin (Finset.Subset.trans Finset.subset_union_right hdom))
              have hk2 : (overrideRegion (overrideRegion h₁ clear1 .empty)
                  remStock .stock).keys = h₁.keys := by
                rw [keys_overrideRegion, hk1]
                exact Finset.union_eq_right.mpr (by rwa [hk1] at hsub2)
              have hsub3 : vFinal ⊆ (overrideRegion (overrideRegion h₁ clear1 .empty)
                  remStock .stock).keys := by
                rw [hk2]
                exact Finset.Subset.trans hfin
                  (Finset.Subset.trans Finset.subset_union_left hdom)
              have hk3 : (g015AxisUpdate h₁ vFinal vPath stockFinal stockPath).keys = h₁.keys := by
                unfold g015AxisUpdate
                rw [keys_overrideRegion, hk2]
                exact Finset.union_eq_right.mpr (by rwa [hk2] at hsub3)
              have heq : g015AxisUpdate (heapUnion h₁ h₂) vFinal vPath stockFinal stockPath =
                  heapUnion (g015AxisUpdate h₁ vFinal vPath stockFinal stockPath) h₂ := by
                unfold g015AxisUpdate
                dsimp only
                rw [overrideRegion_union_local hsub1 .empty,
                  overrideRegion_union_local hsub2 .stock,
                  overrideRegion_union_local hsub3 .tool]
              have hd' : heapDisjoint (g015AxisUpdate h₁ vFinal vPath stockFinal stockPath) h₂ := by
                rw [heapDisjoint_iff_keys, hk3]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
              refine ⟨fun hf ↦ by cases hf with | g01_fault hn => exact hn hsafe',
                fun h' hh' ↦ ?_⟩
              cases hh' with
              | g01_ok _ =>
                  rw [heq]
                  exact (sepConj_iff Q R _).mpr ⟨_, h₂, hd', rfl,
                    hpost _ (.g01_ok ⟨hdom, hfin, hsfin, hnoenv⟩), hr⟩

/-- **5-Axis Dual-Motion Rapid Transit `G00` Rule** (Section 9.2, `main.tex:1144-1167`):
verbatim precondition and postcondition under standing containments
`vStart, vFinal ⊆ vPath`, `stockStart, stockFinal ⊆ stockPath` and the disjointness premise
`vPath ∩ stockPath = ∅`. -/
theorem g00_5axis_rule
    {vStart vFinal vPath stockStart stockFinal stockPath cEnv : Finset Voxel}
    (hvStart : vStart ⊆ vPath) (hvFinal : vFinal ⊆ vPath)
    (hsStart : stockStart ⊆ stockPath) (hsFinal : stockFinal ⊆ stockPath)
    (hdisjVS : Disjoint vPath stockPath) :
    ValidTriple5Axis
      (sepConj
        (sepConj
          (sepConj (region vStart .tool) (region stockStart .stock))
          (region cEnv .environment))
        (region ((vPath \ vStart) ∪ (stockPath \ stockStart)) .empty))
      (.g00 vStart vFinal vPath stockStart stockFinal stockPath)
      (sepConj
        (sepConj
          (sepConj (region vFinal .tool) (region stockFinal .stock))
          (region cEnv .environment))
        (region ((vPath \ vFinal) ∪ (stockPath \ stockFinal)) .empty)) := by
  have hswap3 : ∀ (A B C D : Assertion Status),
      sepConj (sepConj (sepConj A B) C) D = sepConj (sepConj (sepConj A B) D) C := by
    intro A B C D
    rw [sepConj_assoc, sepConj_comm C D, ← sepConj_assoc]
  rw [hswap3 (region vStart _) (region stockStart _),
    hswap3 (region vFinal _) (region stockFinal _)]
  apply frame_rule_5axis
  intro h hpre
  rw [sepConj_iff] at hpre
  rcases hpre with ⟨h12, h3, hd123, rfl, h12s, hr3⟩
  rw [sepConj_iff] at h12s
  rcases h12s with ⟨h1, h2, hd12, rfl, hr1, hr2⟩
  rw [region_iff] at hr1 hr2 hr3
  have hkeys : (heapUnion (heapUnion h1 h2) h3).keys = vPath ∪ stockPath := by
    rw [heapUnion_keys, heapUnion_keys, hr1.1, hr2.1, hr3.1]
    ext c
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hvs | hss) | ⟨hvp, _⟩ | ⟨hsp, _⟩)
      · exact Or.inl (hvStart hvs)
      · exact Or.inr (hsStart hss)
      · exact Or.inl hvp
      · exact Or.inr hsp
    · rintro (hvp | hsp)
      · by_cases hvs : c ∈ vStart
        · exact Or.inl (Or.inl hvs)
        · exact Or.inr (Or.inl ⟨hvp, hvs⟩)
      · by_cases hss : c ∈ stockStart
        · exact Or.inl (Or.inr hss)
        · exact Or.inr (Or.inr ⟨hsp, hss⟩)
  have hsafe :
      G005AxisSafe (heapUnion (heapUnion h1 h2) h3) vFinal vPath stockFinal stockPath := by
    refine ⟨by rw [hkeys], hvFinal, hsFinal, hdisjVS, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · by_cases hvs : c ∈ vStart
      · have h1c : c ∈ h1.keys := by rw [hr1.1]; exact hvs
        have h12c : c ∈ (heapUnion h1 h2).keys := by
          rw [heapUnion_keys]; exact Finset.mem_union_left _ h1c
        exact Or.inl (by
          rw [heapUnion_lookup_left h12c, heapUnion_lookup_left h1c, hr1.2 c hvs])
      · have h3c : c ∈ (vPath \ vStart) ∪ (stockPath \ stockStart) :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvs⟩)
        exact Or.inr (by
          rw [heapUnion_lookup_right_of_disjoint hd123 (by rw [hr3.1]; exact h3c), hr3.2 c h3c])
    · by_cases hss : c ∈ stockStart
      · have h2c : c ∈ h2.keys := by rw [hr2.1]; exact hss
        have h12c : c ∈ (heapUnion h1 h2).keys := by
          rw [heapUnion_keys]; exact Finset.mem_union_right _ h2c
        exact Or.inl (by
          rw [heapUnion_lookup_left h12c, heapUnion_lookup_right_of_disjoint hd12 h2c,
            hr2.2 c hss])
      · have h3c : c ∈ (vPath \ vStart) ∪ (stockPath \ stockStart) :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hss⟩)
        exact Or.inr (by
          rw [heapUnion_lookup_right_of_disjoint hd123 (by rw [hr3.1]; exact h3c), hr3.2 c h3c])
  refine ⟨fun hf ↦ (by cases hf with | g00_fault hn => exact hn hsafe), fun h' hh' ↦ ?_⟩
  cases hh' with
  | g00_ok _ =>
      let ht' := mkRegionHeap vFinal Status.tool
      let hs' := mkRegionHeap stockFinal Status.stock
      let he' := mkRegionHeap ((vPath \ vFinal) ∪ (stockPath \ stockFinal)) Status.empty
      have hd_vf_sf : Disjoint vFinal stockFinal :=
        Disjoint.mono hvFinal hsFinal hdisjVS
      have hd_ts : heapDisjoint ht' hs' := by
        rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hd_vf_sf
      have hd_tse : heapDisjoint (heapUnion ht' hs') he' := by
        rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
          keys_mkRegionHeap, Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_union] at hc1 hc2
        rcases hc1 with hvf | hsf
        · rcases hc2 with hv | hs
          · exact (Finset.mem_sdiff.mp hv).2 hvf
          · exact Finset.disjoint_left.mp hdisjVS (hvFinal hvf) (Finset.mem_sdiff.mp hs).1
        · rcases hc2 with hv | hs
          · exact Finset.disjoint_left.mp hdisjVS (Finset.mem_sdiff.mp hv).1 (hsFinal hsf)
          · exact (Finset.mem_sdiff.mp hs).2 hsf
      refine (sepConj_iff _ _ _).mpr
        ⟨heapUnion ht' hs', he', hd_tse, ?_,
          (sepConj_iff _ _ _).mpr ⟨ht', hs', hd_ts, rfl,
            mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩
      apply Finmap.ext_lookup
      intro c
      simp only [g005AxisUpdate, lookup_overrideRegion]
      by_cases hvf : c ∈ vFinal
      · simp only [hvf, ↓reduceIte]
        have hc1 : c ∈ ht'.keys := by rw [keys_mkRegionHeap]; exact hvf
        have hc12 : c ∈ (heapUnion ht' hs').keys := by
          rw [heapUnion_keys]; exact Finset.mem_union_left _ hc1
        rw [heapUnion_lookup_left hc12, heapUnion_lookup_left hc1, lookup_mkRegionHeap]
        simp only [hvf, ↓reduceIte]
      · simp only [hvf, ↓reduceIte]
        by_cases hsf : c ∈ stockFinal
        · simp only [hsf, ↓reduceIte]
          have hc2 : c ∈ hs'.keys := by rw [keys_mkRegionHeap]; exact hsf
          have hc12 : c ∈ (heapUnion ht' hs').keys := by
            rw [heapUnion_keys]; exact Finset.mem_union_right _ hc2
          rw [heapUnion_lookup_left hc12, heapUnion_lookup_right_of_disjoint hd_ts hc2,
            lookup_mkRegionHeap]
          simp only [hsf, ↓reduceIte]
        · simp only [hsf, ↓reduceIte]
          have hnot12 : c ∉ (heapUnion ht' hs').keys := by
            rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap]; simp [hvf, hsf]
          conv_rhs => rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
          by_cases hmem : c ∈ (vPath \ vFinal) ∪ (stockPath \ stockFinal)
          · simp only [hmem, ↓reduceIte]
          · simp only [hmem, ↓reduceIte]
            have hnot_dom : c ∉ (heapUnion (heapUnion h1 h2) h3).keys := by
              rw [hkeys]
              intro hu
              apply hmem
              rcases Finset.mem_union.mp hu with hvp | hsp
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvp, hvf⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsp, hsf⟩)
            exact Finmap.lookup_eq_none.mpr (fun hm ↦ hnot_dom (Finmap.mem_keys.mpr hm))

/-- **5-Axis Material Removal `G01` Rule (Sharp Repair)** (Section 9.3, `main.tex:1179-1198`):
under standing containments `vStart, vFinal ⊆ vPath`, `stockStart, stockFinal ⊆ stockPath` and
the fixture-free containment premise `vPath ∪ stockPath ⊆ vStart ∪ stockStart ∪ cEmpty`
(which excludes simultaneous tool+stock collisions into `cEnv`), material `vCut = vPath ∩ stockPath`
is removed from `stockFinal` (leaving `remStock = stockFinal \ vCut`), and the post-empty region
is `(cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock)`. -/
theorem g01_5axis_rule
    {vStart vFinal vPath stockStart stockFinal stockPath cEmpty cEnv : Finset Voxel}
    (hvStart : vStart ⊆ vPath) (hvFinal : vFinal ⊆ vPath)
    (hsStart : stockStart ⊆ stockPath) (hsFinal : stockFinal ⊆ stockPath)
    (hprem : vPath ∪ stockPath ⊆ vStart ∪ stockStart ∪ cEmpty) :
    let vCut := vPath ∩ stockPath
    let remStock := stockFinal \ vCut
    ValidTriple5Axis
      (sepConj
        (sepConj
          (sepConj (region vStart .tool) (region stockStart .stock))
          (region cEmpty .empty))
        (region cEnv .environment))
      (.g01 vStart vFinal vPath stockStart stockFinal stockPath)
      (sepConj
        (sepConj
          (sepConj (region vFinal .tool) (region remStock .stock))
          (region cEnv .environment))
        (region ((cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock)) .empty)) := by
  intro vCut remStock
  have hswap3 : ∀ (A B C D : Assertion Status),
      sepConj (sepConj (sepConj A B) C) D = sepConj (sepConj (sepConj A B) D) C := by
    intro A B C D
    rw [sepConj_assoc, sepConj_comm C D, ← sepConj_assoc]
  rw [hswap3 (region vFinal .tool) (region remStock .stock) (region cEnv .environment)]
  apply frame_rule_5axis
  intro h hpre
  rw [sepConj_iff] at hpre
  rcases hpre with ⟨h12, h3, hd123, rfl, h12s, hr3⟩
  rw [sepConj_iff] at h12s
  rcases h12s with ⟨h1, h2, hd12, rfl, hr1, hr2⟩
  rw [region_iff] at hr1 hr2 hr3
  have hkeys : (heapUnion (heapUnion h1 h2) h3).keys = vStart ∪ stockStart ∪ cEmpty := by
    rw [heapUnion_keys, heapUnion_keys, hr1.1, hr2.1, hr3.1]
  have hdom : vPath ∪ stockPath ⊆ (heapUnion (heapUnion h1 h2) h3).keys := by
    rw [hkeys]; exact hprem
  have hsafe :
      G015AxisSafe (heapUnion (heapUnion h1 h2) h3) vFinal vPath stockFinal stockPath := by
    refine ⟨hdom, hvFinal, hsFinal, fun c hc ↦ ?_⟩
    have hm := hprem hc
    simp only [Finset.mem_union] at hm
    rcases hm with (hvs | hss) | hce
    · have h1c : c ∈ h1.keys := by rw [hr1.1]; exact hvs
      have h12c : c ∈ (heapUnion h1 h2).keys := by
        rw [heapUnion_keys]; exact Finset.mem_union_left _ h1c
      rw [heapUnion_lookup_left h12c, heapUnion_lookup_left h1c, hr1.2 c hvs]; simp
    · have h2c : c ∈ h2.keys := by rw [hr2.1]; exact hss
      have h12c : c ∈ (heapUnion h1 h2).keys := by
        rw [heapUnion_keys]; exact Finset.mem_union_right _ h2c
      rw [heapUnion_lookup_left h12c, heapUnion_lookup_right_of_disjoint hd12 h2c,
        hr2.2 c hss]; simp
    · have h3c : c ∈ h3.keys := by rw [hr3.1]; exact hce
      rw [heapUnion_lookup_right_of_disjoint hd123 h3c, hr3.2 c hce]; simp
  refine ⟨fun hf ↦ (by cases hf with | g01_fault hn => exact hn hsafe), fun h' hh' ↦ ?_⟩
  cases hh' with
  | g01_ok _ =>
      have hd_vr : Disjoint vFinal remStock := by
        rw [Finset.disjoint_left]
        intro c hvf hrem
        rcases Finset.mem_sdiff.mp hrem with ⟨hsf, hncut⟩
        exact hncut (Finset.mem_inter.mpr ⟨hvFinal hvf, hsFinal hsf⟩)
      let ht' := mkRegionHeap vFinal Status.tool
      let hs' := mkRegionHeap remStock Status.stock
      let he' := mkRegionHeap ((cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock)) Status.empty
      have hd_ts : heapDisjoint ht' hs' := by
        rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hd_vr
      have hd_tse : heapDisjoint (heapUnion ht' hs') he' := by
        rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
          keys_mkRegionHeap]
        exact Finset.disjoint_sdiff
      have htot : cEmpty ∪ vPath ∪ stockPath = vStart ∪ stockStart ∪ cEmpty := by
        ext c
        simp only [Finset.mem_union]
        constructor
        · rintro ((hce | hvp) | hsp)
          · exact Or.inr hce
          · have := hprem (Finset.mem_union_left _ hvp)
            simpa only [Finset.mem_union] using this
          · have := hprem (Finset.mem_union_right _ hsp)
            simpa only [Finset.mem_union] using this
        · rintro ((hvs | hss) | hce)
          · exact Or.inl (Or.inr (hvStart hvs))
          · exact Or.inr (hsStart hss)
          · exact Or.inl (Or.inl hce)
      refine (sepConj_iff _ _ _).mpr
        ⟨heapUnion ht' hs', he', hd_tse, ?_,
          (sepConj_iff _ _ _).mpr ⟨ht', hs', hd_ts, rfl,
            mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩
      apply Finmap.ext_lookup
      intro c
      unfold g015AxisUpdate
      dsimp only
      simp only [lookup_overrideRegion]
      by_cases hvf : c ∈ vFinal
      · simp only [hvf, ↓reduceIte]
        have hc1 : c ∈ ht'.keys := by rw [keys_mkRegionHeap]; exact hvf
        have hc12 : c ∈ (heapUnion ht' hs').keys := by
          rw [heapUnion_keys]; exact Finset.mem_union_left _ hc1
        rw [heapUnion_lookup_left hc12, heapUnion_lookup_left hc1, lookup_mkRegionHeap]
        simp only [hvf, ↓reduceIte]
      · simp only [hvf, ↓reduceIte]
        by_cases hrf : c ∈ remStock
        · have hrf' : c ∈ stockFinal \ (vPath ∩ stockPath) := hrf
          simp only [hrf', ↓reduceIte]
          have hc2 : c ∈ hs'.keys := by rw [keys_mkRegionHeap]; exact hrf
          have hc12 : c ∈ (heapUnion ht' hs').keys := by
            rw [heapUnion_keys]; exact Finset.mem_union_right _ hc2
          rw [heapUnion_lookup_left hc12, heapUnion_lookup_right_of_disjoint hd_ts hc2,
            lookup_mkRegionHeap]
          simp only [hrf, ↓reduceIte]
        · have hrf' : c ∉ stockFinal \ (vPath ∩ stockPath) := hrf
          simp only [hrf', ↓reduceIte]
          have hnot12 : c ∉ (heapUnion ht' hs').keys := by
            rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap]; simp [hvf, hrf]
          conv_rhs => rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
          by_cases hvp : c ∈ vPath ∪ stockPath
          · have hsd : c ∈ (vPath ∪ stockPath) \ (vFinal ∪ (stockFinal \ (vPath ∩ stockPath))) :=
              Finset.mem_sdiff.mpr ⟨hvp, by simp only [Finset.mem_union, not_or]; exact ⟨hvf, hrf'⟩⟩
            have hsd2 : c ∈ (cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock) := by
              simp only [Finset.mem_sdiff, Finset.mem_union] at hvp ⊢
              tauto
            simp only [hsd, hsd2, ↓reduceIte]
          · have hnsd :
                c ∉ (vPath ∪ stockPath) \ (vFinal ∪ (stockFinal \ (vPath ∩ stockPath))) :=
              fun hm ↦ hvp (Finset.mem_sdiff.mp hm).1
            simp only [hnsd, ↓reduceIte]
            by_cases hce : c ∈ cEmpty
            · have hsd2 : c ∈ (cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock) := by
                simp only [Finset.mem_sdiff, Finset.mem_union]
                tauto
              simp only [hsd2, ↓reduceIte]
              have h3c : c ∈ h3.keys := by rw [hr3.1]; exact hce
              rw [heapUnion_lookup_right_of_disjoint hd123 h3c, hr3.2 c hce]
            · have hnsd2 : c ∉ (cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ remStock) := by
                rw [Finset.mem_sdiff]
                intro ⟨hu, _⟩
                simp only [Finset.mem_union] at hu hvp
                tauto
              simp only [hnsd2, ↓reduceIte]
              have hnot_dom : c ∉ (heapUnion (heapUnion h1 h2) h3).keys := by
                rw [hkeys, ← htot]
                simp only [Finset.mem_union] at hvp ⊢
                tauto
              exact Finmap.lookup_eq_none.mpr (fun hm ↦ hnot_dom (Finmap.mem_keys.mpr hm))

/-- Verbatim Section 9.3 postcondition (`main.tex:1192-1193`) recovered from `g01_5axis_rule`
whenever `stockFinal` is already post-cut (`Disjoint stockFinal vCut`), `vFinal` and `stockFinal`
are disjoint from `cEmpty`, and `vFinal` is disjoint from `vCut`. -/
theorem g01_5axis_rule_verbatim_post
    {vStart vFinal vPath stockStart stockFinal stockPath cEmpty cEnv : Finset Voxel}
    (hvStart : vStart ⊆ vPath) (hvFinal : vFinal ⊆ vPath)
    (hsStart : stockStart ⊆ stockPath) (hsFinal : stockFinal ⊆ stockPath)
    (hprem : vPath ∪ stockPath ⊆ vStart ∪ stockStart ∪ cEmpty)
    (hdisjSC : Disjoint stockFinal (vPath ∩ stockPath))
    (hdisjVE : Disjoint vFinal cEmpty)
    (hdisjVC : Disjoint vFinal (vPath ∩ stockPath))
    (hdisjSE : Disjoint stockFinal cEmpty) :
    let vCut := vPath ∩ stockPath
    ValidTriple5Axis
      (sepConj
        (sepConj
          (sepConj (region vStart .tool) (region stockStart .stock))
          (region cEmpty .empty))
        (region cEnv .environment))
      (.g01 vStart vFinal vPath stockStart stockFinal stockPath)
      (sepConj
        (sepConj
          (sepConj (region vFinal .tool) (region stockFinal .stock))
          (region cEnv .environment))
        (region (cEmpty ∪ (vPath \ vFinal) ∪ (stockPath \ stockFinal) ∪ vCut) .empty)) := by
  intro vCut
  have hrem : stockFinal \ (vPath ∩ stockPath) = stockFinal :=
    Finset.sdiff_eq_self_of_disjoint hdisjSC
  have hemp :
      (cEmpty ∪ vPath ∪ stockPath) \ (vFinal ∪ stockFinal) =
        cEmpty ∪ (vPath \ vFinal) ∪ (stockPath \ stockFinal) ∪ (vPath ∩ stockPath) := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have hvc : c ∈ vPath ∧ c ∈ stockPath → c ∉ vFinal :=
      fun hc ↦ Finset.disjoint_right.mp hdisjVC (Finset.mem_inter.mpr hc)
    have hsc : c ∈ vPath ∧ c ∈ stockPath → c ∉ stockFinal :=
      fun hc ↦ Finset.disjoint_right.mp hdisjSC (Finset.mem_inter.mpr hc)
    have hve : c ∈ cEmpty → c ∉ vFinal := fun hc ↦ Finset.disjoint_right.mp hdisjVE hc
    have hse : c ∈ cEmpty → c ∉ stockFinal := fun hc ↦ Finset.disjoint_right.mp hdisjSE hc
    constructor
    · rintro ⟨(hce | hvp) | hsp, hnf⟩
      · exact Or.inl (Or.inl (Or.inl hce))
      · exact Or.inl (Or.inl (Or.inr ⟨hvp, fun hv ↦ hnf (Or.inl hv)⟩))
      · exact Or.inl (Or.inr ⟨hsp, fun hs ↦ hnf (Or.inr hs)⟩)
    · rintro (((hce | ⟨hvp, hnv⟩) | ⟨hsp, hns⟩) | ⟨hvp, hsp⟩)
      · exact ⟨Or.inl (Or.inl hce), fun h ↦ h.elim (hve hce) (hse hce)⟩
      · exact ⟨Or.inl (Or.inr hvp), fun h ↦ h.elim hnv (fun hs ↦ hsc ⟨hvp, hsFinal hs⟩ hs)⟩
      · exact ⟨Or.inr hsp, fun h ↦ h.elim (fun hv ↦ hvc ⟨hvFinal hv, hsp⟩ hv) hns⟩
      · exact ⟨Or.inl (Or.inr hvp), fun h ↦ h.elim (hvc ⟨hvp, hsp⟩) (hsc ⟨hvp, hsp⟩)⟩
  have h := g01_5axis_rule (cEnv := cEnv) hvStart hvFinal hsStart hsFinal hprem
  dsimp only at h
  rw [hrem, hemp] at h
  exact h

/-! ### Formalization-Note Counterexamples for Section 9.3 & Joint Non-Vacuity Witness -/

/-- **Counterexample 1 to the literal Section 9.3 rule (`main.tex:1179-1198`)**:
When both the tool and stock sweep through the same environment fixture voxel `(2, 0, 0) ∈ C_env`,
`V_cut = V_path ∩ Stock_path = {(2, 0, 0)}` makes BOTH literal premises
`V_path \ V_start ⊆ C_empty ∪ V_cut` and `Stock_path \ Stock_start ⊆ C_empty ∪ V_cut` hold,
and the precondition is inhabited by a concrete heap `h0`, yet `G01` collides with `C_env` and
deterministically faults (`Eval5Axis ... h0 none`). -/
theorem counterexample_g01_5axis_env_collision :
    let vStart : Finset Voxel := {(0, 0, 0)}
    let vFinal : Finset Voxel := {(0, 0, 0)}
    let vPath : Finset Voxel := {(0, 0, 0), (2, 0, 0)}
    let stockStart : Finset Voxel := {(1, 0, 0)}
    let stockFinal : Finset Voxel := {(1, 0, 0)}
    let stockPath : Finset Voxel := {(1, 0, 0), (2, 0, 0)}
    let cEmpty : Finset Voxel := ∅
    let cEnv : Finset Voxel := {(2, 0, 0)}
    let vCut : Finset Voxel := vPath ∩ stockPath
    vStart ⊆ vPath ∧ vFinal ⊆ vPath ∧ stockStart ⊆ stockPath ∧ stockFinal ⊆ stockPath ∧
    vPath \ vStart ⊆ cEmpty ∪ vCut ∧
    stockPath \ stockStart ⊆ cEmpty ∪ vCut ∧
    ∃ h0 : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vStart .tool) (region stockStart .stock))
        (region cEmpty .empty)) (region cEnv .environment) h0 ∧
      Eval5Axis (.g01 vStart vFinal vPath stockStart stockFinal stockPath) h0 none := by
  intro vStart vFinal vPath stockStart stockFinal stockPath cEmpty cEnv vCut
  let h0 : SpatialHeap Status :=
    heapUnion (heapUnion (heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap stockStart .stock))
      (mkRegionHeap cEmpty .empty)) (mkRegionHeap cEnv .environment)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, h0, ?_, ?_⟩
  · refine (sepConj_iff _ _ _).mpr
      ⟨heapUnion (heapUnion (mkRegionHeap vStart Status.tool)
          (mkRegionHeap stockStart Status.stock))
        (mkRegionHeap cEmpty Status.empty), mkRegionHeap cEnv Status.environment, ?_, rfl,
        (sepConj_iff _ _ _).mpr
          ⟨heapUnion (mkRegionHeap vStart Status.tool) (mkRegionHeap stockStart Status.stock),
            mkRegionHeap cEmpty Status.empty, ?_, rfl,
            (sepConj_iff _ _ _).mpr
              ⟨mkRegionHeap vStart Status.tool, mkRegionHeap stockStart Status.stock, ?_, rfl,
                mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
            mkRegionHeap_satisfies_region _ _⟩,
        mkRegionHeap_satisfies_region _ _⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  · refine .g01_fault fun hsafe ↦ ?_
    have hmem : ((2, 0, 0) : Voxel) ∈ vPath ∪ stockPath := by decide
    have hlook : h0.lookup (2, 0, 0) = some .environment := by
      have hd : heapDisjoint
          (heapUnion (heapUnion (mkRegionHeap vStart Status.tool)
            (mkRegionHeap stockStart Status.stock)) (mkRegionHeap cEmpty Status.empty))
          (mkRegionHeap cEnv Status.environment) := by
        rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
          keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
      change (heapUnion _ (mkRegionHeap cEnv Status.environment)).lookup (2, 0, 0) = _
      rw [heapUnion_lookup_right_of_disjoint hd (by rw [keys_mkRegionHeap]; decide),
        lookup_mkRegionHeap]
      decide
    exact hsafe.2.2.2 (2, 0, 0) hmem hlook

/-- **Counterexample 2 to the literal Section 9.3 postcondition (`main.tex:1192-1193`)**:
Even when both paths are completely disjoint from `C_env`, a cutting move in which `V_final`
overlaps `V_cut` (or `C_empty`) makes the literal Section 9.3 postcondition unsatisfiable
(`∀ h', ¬ literalPost h'`), because `V_final` and `C_empty ∪ (V_path \ V_final) ∪
(Stock_path \ Stock_final) ∪ V_cut` share a voxel in `V_cut`. -/
theorem counterexample_g01_5axis_literal_postcondition :
    let vStart : Finset Voxel := {(0, 0, 0)}
    let vFinal : Finset Voxel := {(1, 0, 0)}
    let vPath : Finset Voxel := {(0, 0, 0), (1, 0, 0)}
    let stockStart : Finset Voxel := {(1, 0, 0), (2, 0, 0)}
    let stockFinal : Finset Voxel := {(2, 0, 0)}
    let stockPath : Finset Voxel := {(1, 0, 0), (2, 0, 0)}
    let cEmpty : Finset Voxel := {(3, 0, 0)}
    let cEnv : Finset Voxel := {(9, 0, 0)}
    let vCut : Finset Voxel := vPath ∩ stockPath
    vStart ⊆ vPath ∧ vFinal ⊆ vPath ∧ stockStart ⊆ stockPath ∧ stockFinal ⊆ stockPath ∧
    Disjoint (vPath ∪ stockPath) cEnv ∧
    vPath \ vStart ⊆ cEmpty ∪ vCut ∧
    stockPath \ stockStart ⊆ cEmpty ∪ vCut ∧
    (∃ h0 : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vStart .tool) (region stockStart .stock))
        (region cEmpty .empty)) (region cEnv .environment) h0) ∧
    (∀ h' : SpatialHeap Status,
      ¬ sepConj
          (sepConj
            (sepConj (region vFinal .tool) (region stockFinal .stock))
            (region cEnv .environment))
          (region (cEmpty ∪ (vPath \ vFinal) ∪ (stockPath \ stockFinal) ∪ vCut) .empty) h') := by
  intro vStart vFinal vPath stockStart stockFinal stockPath cEmpty cEnv vCut
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨heapUnion (heapUnion (heapUnion (mkRegionHeap vStart Status.tool)
        (mkRegionHeap stockStart Status.stock)) (mkRegionHeap cEmpty Status.empty))
        (mkRegionHeap cEnv Status.environment),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (heapUnion (mkRegionHeap vStart Status.tool)
          (mkRegionHeap stockStart Status.stock)) (mkRegionHeap cEmpty Status.empty),
          mkRegionHeap cEnv Status.environment, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨heapUnion (mkRegionHeap vStart Status.tool) (mkRegionHeap stockStart Status.stock),
              mkRegionHeap cEmpty Status.empty, ?_, rfl,
              (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap vStart Status.tool, mkRegionHeap stockStart Status.stock, ?_, rfl,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
              mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  · intro h' hsat
    rw [sepConj_iff] at hsat
    rcases hsat with ⟨h123, h4, hd1234, _, h123s, hr4⟩
    rw [sepConj_iff] at h123s
    rcases h123s with ⟨h12, _, _, rfl, h12s, _⟩
    rw [sepConj_iff] at h12s
    rcases h12s with ⟨h1, _, _, rfl, hr1, _⟩
    rw [region_iff] at hr1 hr4
    rw [heapDisjoint_union_left, heapDisjoint_union_left] at hd1234
    have hdisj := (heapDisjoint_iff_keys h1 h4).mp hd1234.1.1
    rw [hr1.1, hr4.1] at hdisj
    exact Finset.disjoint_left.mp hdisj (by decide : ((1, 0, 0) : Voxel) ∈ vFinal)
      (by decide :
        ((1, 0, 0) : Voxel) ∈ cEmpty ∪ (vPath \ vFinal) ∪ (stockPath \ stockFinal) ∪ vCut)

/-- Non-degenerate 3D joint-hypothesis witness for both `g00_5axis_rule` and `g01_5axis_rule`. -/
theorem nonvacuity_5axis_rules :
    -- 5-axis G00 witness (tool translates along X while stock rotates in YZ)
    let vS0 : Finset Voxel := {(0, 0, 0), (0, 0, 1)}
    let vF0 : Finset Voxel := {(2, 0, 0), (2, 0, 1)}
    let vP0 : Finset Voxel := {(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1), (2, 0, 0), (2, 0, 1)}
    let sS0 : Finset Voxel := {(5, 0, 0), (5, 1, 0)}
    let sF0 : Finset Voxel := {(5, 0, 1), (5, 1, 1)}
    let sP0 : Finset Voxel := {(5, 0, 0), (5, 1, 0), (5, 0, 1), (5, 1, 1)}
    let e0 : Finset Voxel := {(10, 10, 10), (10, 11, 10)}
    -- 5-axis G01 witness (tool engages rotating stock on {(2, 0, 0)})
    let vS1 : Finset Voxel := {(0, 0, 0)}
    let vF1 : Finset Voxel := {(2, 0, 0)}
    let vP1 : Finset Voxel := {(0, 0, 0), (1, 0, 0), (2, 0, 0)}
    let sS1 : Finset Voxel := {(3, 0, 0), (3, 1, 0)}
    let sF1 : Finset Voxel := {(2, 0, 0), (2, 1, 0)}
    let sP1 : Finset Voxel := {(3, 0, 0), (3, 1, 0), (2, 0, 0), (2, 1, 0)}
    let em1 : Finset Voxel := {(1, 0, 0), (2, 0, 0), (2, 1, 0)}
    let e1 : Finset Voxel := {(10, 10, 10)}
    vS0 ⊆ vP0 ∧ vF0 ⊆ vP0 ∧ sS0 ⊆ sP0 ∧ sF0 ⊆ sP0 ∧ Disjoint vP0 sP0 ∧
    (∃ h : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vS0 .tool) (region sS0 .stock))
        (region e0 .environment)) (region ((vP0 \ vS0) ∪ (sP0 \ sS0)) .empty) h) ∧
    vS1 ⊆ vP1 ∧ vF1 ⊆ vP1 ∧ sS1 ⊆ sP1 ∧ sF1 ⊆ sP1 ∧ vP1 ∪ sP1 ⊆ vS1 ∪ sS1 ∪ em1 ∧
    (∃ h : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vS1 .tool) (region sS1 .stock))
        (region em1 .empty)) (region e1 .environment) h) := by
  intro vS0 vF0 vP0 sS0 sF0 sP0 e0 vS1 vF1 vP1 sS1 sF1 sP1 em1 e1
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  · refine ⟨heapUnion (heapUnion (heapUnion (mkRegionHeap vS0 Status.tool)
        (mkRegionHeap sS0 Status.stock)) (mkRegionHeap e0 Status.environment))
        (mkRegionHeap ((vP0 \ vS0) ∪ (sP0 \ sS0)) Status.empty),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (heapUnion (mkRegionHeap vS0 Status.tool) (mkRegionHeap sS0 Status.stock))
          (mkRegionHeap e0 Status.environment),
          mkRegionHeap ((vP0 \ vS0) ∪ (sP0 \ sS0)) Status.empty, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨heapUnion (mkRegionHeap vS0 Status.tool) (mkRegionHeap sS0 Status.stock),
              mkRegionHeap e0 Status.environment, ?_, rfl,
              (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap vS0 Status.tool, mkRegionHeap sS0 Status.stock, ?_, rfl,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
              mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  · refine ⟨heapUnion (heapUnion (heapUnion (mkRegionHeap vS1 Status.tool)
        (mkRegionHeap sS1 Status.stock)) (mkRegionHeap em1 Status.empty))
        (mkRegionHeap e1 Status.environment),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (heapUnion (mkRegionHeap vS1 Status.tool) (mkRegionHeap sS1 Status.stock))
          (mkRegionHeap em1 Status.empty), mkRegionHeap e1 Status.environment, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨heapUnion (mkRegionHeap vS1 Status.tool) (mkRegionHeap sS1 Status.stock),
              mkRegionHeap em1 Status.empty, ?_, rfl,
              (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap vS1 Status.tool, mkRegionHeap sS1 Status.stock, ?_, rfl,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
              mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide

attribute [nolint defsWithUnderscore]
  rotA rotB rotC instReprRotAxis instDecidableEqRotAxis instReprRotAxis.repr rotMatrix
  compositeRot voxelToVec unitVoxel centeredUnitVoxel rotationalStockPath cAxisSweepPoint
  G005AxisSafe g005AxisUpdate G015AxisSafe g015AxisUpdate ValidTriple5Axis

end Papers.arxiv_2605_10437
