module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Alexander Shamov, Barak
   Weiss, "Non-colliding billiards in the plane", arXiv:2605.23575v2,
   https://arxiv.org/abs/2605.23575v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23575.WorldlineCylinder
public import Papers.arxiv_2605_23575.LatticeBilliards
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Topology.Hyperspace.Chabauty
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Space-Time Worldline Cylinders, Chabauty–Fell Packings, and Lattice Bridge

Formalization of the space-time cylinder-packing framework (Section 1b) and its joint non-vacuity
bridge with the integer-lattice construction (Section 2) from Itai Benjamini, Alexander Shamov,
and Barak Weiss, "Non-colliding billiards in the plane" (`arXiv:2605.23575`), in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2605.23575».spaceTimePt`, `Papers.«arxiv-2605.23575».spaceTimeDir`,
  `Papers.«arxiv-2605.23575».stdBasis3`, `Papers.«arxiv-2605.23575».worldline`,
  `Papers.«arxiv-2605.23575».verticalDisk`, `Papers.«arxiv-2605.23575».verticalCylinder`,
  `Papers.«arxiv-2605.23575».IsCircularCylinder`,
  `Papers.«arxiv-2605.23575».cylinderAxisSubmodule`,
  `Papers.«arxiv-2605.23575».worldlineCylinder`,
  `Papers.«arxiv-2605.23575».alignVerticalToDir`,
  `Papers.«arxiv-2605.23575».worldlineAlignIso`: space-time embedding, worldlines, circular
  cylinders of radius $\rho$, canonical linear translation-symmetry axis subspace, and explicit
  Householder alignment isometry mapping the vertical cylinder onto any worldline cylinder.
- `Papers.«arxiv-2605.23575».worldline_dist_ge`,
  `Papers.«arxiv-2605.23575».worldline_infDist_ge`,
  `Papers.«arxiv-2605.23575».worldlineCylinder_pairwiseDisjoint_interior`,
  `Papers.«arxiv-2605.23575».worldlineCylinder_pairwise_nonparallel`,
  `Papers.«arxiv-2605.23575».angle_spaceTimeDir_mem_Icc`,
  `Papers.«arxiv-2605.23575».worldline_cylinder_lemma`: separation, disjoint cylinder interiors,
  pairwise nonparallelity, and direction-angle bounds for hard-core worldlines.
- `Papers.«arxiv-2605.23575».cylinderPackingSet`, `Papers.«arxiv-2605.23575».cylSpace`,
  `Papers.«arxiv-2605.23575».worldlinePacking`,
  `Papers.«arxiv-2605.23575».IsNonparallelCylinderPacking`,
  `Papers.«arxiv-2605.23575».OpenProblemTopologicalCylinder`,
  `Papers.«arxiv-2605.23575».OpenProblemTopologicalCylinderIsometry`,
  `Papers.«arxiv-2605.23575».exists_isMinimalSet_cylSpace_translation`,
  `Papers.«arxiv-2605.23575».exists_isMinimalSet_cylSpace_isometry`: Chabauty–Fell hyperspace
  $\mathcal{CYL}_\rho$, compactness and invariance under translations and Euclidean isometries,
  Birkhoff minimal-set existence, closedness of locally finite worldline cylinder packings, and the
  topological cylinder open problems.
- `Papers.«arxiv-2605.23575».exists_nonempty_nonparallel_worldlinePacking_intLattice`: non-vacuity
  bridge constructing a nonempty, nonparallel cylinder packing in $\mathcal{P}_\rho$ from the
  Galilean-shifted integer-lattice billiard solution.

## Source correspondence

- `rods2__1_.tex` (Section 1, lines 78–149):
  - Space-time picture, worldlines, vertical disk/cylinder, and circular cylinders (lines 78–89):
    `spaceTimePt`, `spaceTimeDir`, `stdBasis3`, `worldline`, `verticalDisk`, `verticalCylinder`,
    `IsCircularCylinder`, `cylinderAxisSubmodule`, `worldlineCylinder`, `alignVerticalToDir`,
    `worldlineAlignIso`, `worldlineAlignIso_image_verticalCylinder`,
    `isCircularCylinder_worldlineCylinder`, `cylinderAxisSubmodule_worldlineCylinder`,
    `interior_worldlineCylinder`.
  - Worldline cylinder packing lemma (`\label{lem:worldline-cylinder}`, lines 90–122):
    `worldline_dist_ge`, `worldline_infDist_ge`, `worldlineCylinder_pairwiseDisjoint_interior`,
    `worldlineCylinder_pairwise_nonparallel`, `angle_spaceTimeDir_eq_arctan`,
    `angle_spaceTimeDir_mem_Icc`, `worldline_cylinder_lemma`.
  - Chabauty–Fell cylinder packing space and topological open problem (lines 126–149):
    `instMulActionAffineIsometryEquivChabautyCloseds`,
    `instContinuousConstSMulAffineIsometryEquivChabautyCloseds`,
    `instAddActionSpace3ChabautyCloseds`, `instContinuousConstVAddSpace3ChabautyCloseds`,
    `cylinderPackingSet`, `cylSpace`, `isCompact_cylSpace`, `smul_cylSpace`, `vadd_cylSpace`,
    `bot_mem_cylinderPackingSet`, `bot_mem_cylSpace`, `isMinimalSet_singleton_bot_translation`,
    `isMinimalSet_singleton_bot_isometry`, `exists_isMinimalSet_cylSpace_translation`,
    `exists_isMinimalSet_cylSpace_isometry`, `worldlinePacking`,
    `worldlinePacking_mem_cylinderPackingSet`, `IsNonparallelCylinderPacking`,
    `worldlinePacking_isNonparallelCylinderPacking`, `OpenProblemTopologicalCylinder`,
    `OpenProblemTopologicalCylinderIsometry`, `not_bot_mem_of_isMinimalSet_ne_singleton_bot`,
    `not_bot_mem_of_isMinimalSet_ne_singleton_bot_isometry`.
- Joint bridge with Section 2 (`rods2__1_.tex`, Section 2):
  `exists_nonempty_nonparallel_worldlinePacking_intLattice`.
-/

@[expose] public section

noncomputable section

open Metric Set TopologicalSpace
open scoped InnerProductSpace Pointwise Real

namespace Papers.arxiv_2605_23575

/-! ### Section 1b: Space-Time Worldlines, Circular Cylinders, and Axis Subspaces -/

section SpaceTimeCylinders

/-- Embedding of `(x, t) : Plane × ℝ` into three-dimensional space-time `Space3`. -/
def spaceTimePt (x : Plane) (t : ℝ) : Space3 := WithLp.toLp 2 ![x 0, x 1, t]

/-- Definitional unfolding of `spaceTimePt`. -/
lemma spaceTimePt_def (x : Plane) (t : ℝ) :
    spaceTimePt x t = WithLp.toLp 2 ![x 0, x 1, t] := rfl

@[simp, grind =]
lemma spaceTimePt_apply_zero (x : Plane) (t : ℝ) : spaceTimePt x t 0 = x 0 := by
  simp [spaceTimePt_def]

@[simp, grind =]
lemma spaceTimePt_apply_one (x : Plane) (t : ℝ) : spaceTimePt x t 1 = x 1 := by
  simp [spaceTimePt_def]

@[simp, grind =]
lemma spaceTimePt_apply_two (x : Plane) (t : ℝ) : spaceTimePt x t 2 = t := by
  simp [spaceTimePt_def]

lemma spaceTimePt_add (x y : Plane) (s t : ℝ) :
    spaceTimePt (x + y) (s + t) = spaceTimePt x s + spaceTimePt y t := by
  ext i; fin_cases i <;> simp

lemma spaceTimePt_sub (x y : Plane) (s t : ℝ) :
    spaceTimePt (x - y) (s - t) = spaceTimePt x s - spaceTimePt y t := by
  ext i; fin_cases i <;> simp

lemma spaceTimePt_smul (c : ℝ) (x : Plane) (t : ℝ) :
    spaceTimePt (c • x) (c * t) = c • spaceTimePt x t := by
  ext i; fin_cases i <;> simp

lemma spaceTimePt_eq_iff {x y : Plane} {s t : ℝ} :
    spaceTimePt x s = spaceTimePt y t ↔ x = y ∧ s = t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · simpa using congrArg (fun z : Space3 ↦ z 0) h
      · simpa using congrArg (fun z : Space3 ↦ z 1) h
    · simpa using congrArg (fun z : Space3 ↦ z 2) h
  · rintro ⟨rfl, rfl⟩; rfl

lemma spaceTimePt_injective : Function.Injective (Function.uncurry spaceTimePt) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨rfl, rfl⟩ := spaceTimePt_eq_iff.mp h
  rfl

private lemma space3_inner_eq (u v : Space3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma space3_norm_sq_eq (u : Space3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space3_inner_eq]; ring

private lemma plane_inner_eq' (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma plane_norm_sq_eq' (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq']; ring

/-- Inner product of two space-time points in `Space3`. -/
lemma inner_spaceTimePt (x y : Plane) (s t : ℝ) :
    ⟪spaceTimePt x s, spaceTimePt y t⟫_ℝ = ⟪x, y⟫_ℝ + s * t := by
  rw [space3_inner_eq, plane_inner_eq']; simp

/-- Squared Euclidean norm of `spaceTimePt x t`. -/
lemma norm_sq_spaceTimePt (x : Plane) (t : ℝ) :
    ‖spaceTimePt x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [space3_norm_sq_eq, plane_norm_sq_eq']; simp

/-- Squared Euclidean distance between two space-time points. -/
lemma dist_sq_spaceTimePt (x y : Plane) (s t : ℝ) :
    dist (spaceTimePt x s) (spaceTimePt y t) ^ 2 = ‖x - y‖ ^ 2 + (s - t) ^ 2 := by
  rw [dist_eq_norm, ← spaceTimePt_sub, norm_sq_spaceTimePt]

/-- Space-time direction vector `(v, 1) : Space3` associated to planar velocity `v : Plane`. -/
def spaceTimeDir (v : Plane) : Space3 := spaceTimePt v 1

/-- Definitional unfolding of `spaceTimeDir`. -/
lemma spaceTimeDir_def (v : Plane) : spaceTimeDir v = spaceTimePt v 1 := rfl

@[simp, grind =]
lemma spaceTimeDir_apply_zero (v : Plane) : spaceTimeDir v 0 = v 0 :=
  spaceTimePt_apply_zero v 1

@[simp, grind =]
lemma spaceTimeDir_apply_one (v : Plane) : spaceTimeDir v 1 = v 1 :=
  spaceTimePt_apply_one v 1

@[simp, grind =]
lemma spaceTimeDir_apply_two (v : Plane) : spaceTimeDir v 2 = 1 :=
  spaceTimePt_apply_two v 1

/-- Every space-time direction `(v, 1)` is nonzero. -/
lemma spaceTimeDir_ne_zero (v : Plane) : spaceTimeDir v ≠ 0 := by
  intro h
  have h2 : spaceTimeDir v 2 = (0 : Space3) 2 := congrArg (fun z : Space3 ↦ z 2) h
  simp at h2

/-- Squared norm of `spaceTimeDir v`. -/
lemma norm_sq_spaceTimeDir (v : Plane) : ‖spaceTimeDir v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [spaceTimeDir_def, norm_sq_spaceTimePt, one_pow, add_comm]

/-- Euclidean norm of `spaceTimeDir v`. -/
lemma norm_spaceTimeDir (v : Plane) : ‖spaceTimeDir v‖ = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_spaceTimeDir]

/-- `spaceTimeDir` is injective. -/
lemma spaceTimeDir_injective : Function.Injective spaceTimeDir := fun _ _ h ↦
  (spaceTimePt_eq_iff.mp h).1

/-- Two space-time directions span the same line in `Space3` iff their planar velocities agree. -/
lemma span_spaceTimeDir_eq_iff (u v : Plane) :
    (ℝ ∙ spaceTimeDir u : Submodule ℝ Space3) = (ℝ ∙ spaceTimeDir v) ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : spaceTimeDir u ∈ (ℝ ∙ spaceTimeDir v : Submodule ℝ Space3) := by
    rw [← h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc2 : c * 1 = 1 := by
    have := congrArg (fun z : Space3 ↦ z 2) hc
    simpa using this
  have hc1 : c = 1 := by linarith
  rw [hc1, one_smul] at hc
  exact spaceTimeDir_injective hc.symm

/-- Standard basis vector `eᵢ` in `Space3` (`i : Fin 3`). -/
def stdBasis3 (i : Fin 3) : Space3 := EuclideanSpace.single i 1

/-- Definitional unfolding of `stdBasis3`. -/
lemma stdBasis3_def (i : Fin 3) : stdBasis3 i = EuclideanSpace.single i 1 := rfl

@[simp, grind =]
lemma stdBasis3_apply (i j : Fin 3) : stdBasis3 i j = if j = i then 1 else 0 := by
  simp [stdBasis3_def, PiLp.single_apply]

@[simp, grind =]
lemma norm_stdBasis3 (i : Fin 3) : ‖stdBasis3 i‖ = 1 := by
  rw [stdBasis3_def, PiLp.norm_single, norm_one]

lemma stdBasis3_ne_zero (i : Fin 3) : stdBasis3 i ≠ 0 := by
  intro h
  have := norm_stdBasis3 i
  rw [h, norm_zero] at this
  linarith

lemma stdBasis3_two_eq : stdBasis3 2 = spaceTimePt 0 1 := by
  ext i; fin_cases i <;> simp

lemma inner_stdBasis3_left (z : Space3) (i : Fin 3) : ⟪stdBasis3 i, z⟫_ℝ = z i := by
  simpa [stdBasis3_def] using EuclideanSpace.inner_single_left i (1 : ℝ) z

lemma inner_stdBasis3_right (z : Space3) (i : Fin 3) : ⟪z, stdBasis3 i⟫_ℝ = z i := by
  simpa [stdBasis3_def] using EuclideanSpace.inner_single_right i (1 : ℝ) z

/-- Characterization of the horizontal coordinate plane `span {e₀, e₁}` by vanishing third
coordinate. -/
lemma mem_span_stdBasis3_zero_one_iff {z : Space3} :
    z ∈ Submodule.span ℝ ({stdBasis3 0, stdBasis3 1} : Set Space3) ↔ z 2 = 0 := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro hz2
    have heq : z = z 0 • stdBasis3 0 + z 1 • stdBasis3 1 := by
      ext i; fin_cases i <;> simp [hz2]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Space-time worldline `L_x = {(x + t • v, t) : t ∈ ℝ}` of a particle starting at `x` with
constant velocity `v`. -/
def worldline (x v : Plane) : Set Space3 :=
  Set.range fun t : ℝ ↦ spaceTimePt (x + t • v) t

/-- Definitional unfolding of `worldline`. -/
lemma worldline_def (x v : Plane) :
    worldline x v = Set.range fun t : ℝ ↦ spaceTimePt (x + t • v) t := rfl

/-- Membership characterization for `worldline x v`. -/
lemma mem_worldline_iff {x v : Plane} {z : Space3} :
    z ∈ worldline x v ↔ ∃ t : ℝ, z = spaceTimePt (x + t • v) t := by
  simp only [worldline_def, Set.mem_range, eq_comm]

/-- Decomposition of `(x + t • v, t)` as `(x, 0) + t • (v, 1)`. -/
lemma spaceTimePt_evolve_eq (x v : Plane) (t : ℝ) :
    spaceTimePt (x + t • v) t = spaceTimePt x 0 + t • spaceTimeDir v := by
  ext i; fin_cases i <;> simp

/-- Every worldline is nonempty. -/
lemma worldline_nonempty (x v : Plane) : (worldline x v).Nonempty :=
  ⟨spaceTimePt x 0, 0, by simp⟩

/-- Every worldline `worldline x v` is closed in `Space3`. -/
lemma isClosed_worldline (x v : Plane) : IsClosed (worldline x v) := by
  let f : Space3 → Space3 := fun z ↦ spaceTimePt x 0 + z 2 • spaceTimeDir v
  have hf_cont : Continuous f :=
    continuous_const.add ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).smul continuous_const)
  have heq : worldline x v = {z : Space3 | z = f z} := by
    ext z
    rw [mem_worldline_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz ↦ ⟨z 2, ?_⟩⟩
    · subst ht; simp [f, spaceTimePt_evolve_eq]
    · simpa [f, spaceTimePt_evolve_eq] using hz
  rw [heq]
  exact isClosed_eq continuous_id hf_cont

/-- The vertical axis worldline `worldline 0 0` equals `ℝ • e₂`. -/
lemma worldline_zero_zero :
    worldline (0 : Plane) (0 : Plane) = Set.range fun t : ℝ ↦ t • stdBasis3 2 := by
  ext z
  simp only [worldline_def, Set.mem_range, smul_zero, add_zero]
  refine exists_congr fun t ↦ ?_
  have hpt : spaceTimePt 0 t = t • stdBasis3 2 := by ext i; fin_cases i <;> simp
  rw [hpt]

/-- Closed Euclidean disk `B_ρ` of radius `ρ` in the horizontal coordinate plane `span {e₀, e₁}`. -/
def verticalDisk (ρ : ℝ) : Set Space3 :=
  {z : Space3 | z ∈ Submodule.span ℝ ({stdBasis3 0, stdBasis3 1} : Set Space3) ∧ ‖z‖ ≤ ρ}

/-- Definitional unfolding of `verticalDisk`. -/
lemma verticalDisk_def (ρ : ℝ) :
    verticalDisk ρ =
      {z : Space3 | z ∈ Submodule.span ℝ ({stdBasis3 0, stdBasis3 1} : Set Space3) ∧ ‖z‖ ≤ ρ} :=
  rfl

/-- Membership characterization for `verticalDisk ρ`. -/
lemma mem_verticalDisk_iff {ρ : ℝ} {z : Space3} :
    z ∈ verticalDisk ρ ↔
      z ∈ Submodule.span ℝ ({stdBasis3 0, stdBasis3 1} : Set Space3) ∧ ‖z‖ ≤ ρ :=
  Iff.rfl

/-- Coordinate characterization of `verticalDisk ρ`. -/
lemma mem_verticalDisk_iff_coord {ρ : ℝ} {z : Space3} :
    z ∈ verticalDisk ρ ↔ z 2 = 0 ∧ ‖z‖ ≤ ρ := by
  rw [mem_verticalDisk_iff, mem_span_stdBasis3_zero_one_iff]

/-- Closed vertical circular cylinder `Z_ρ = B_ρ + ℝ e₂` of radius `ρ`. -/
def verticalCylinder (ρ : ℝ) : Set Space3 :=
  {z : Space3 | ∃ b ∈ verticalDisk ρ, ∃ t : ℝ, z = b + t • stdBasis3 2}

/-- Definitional unfolding of `verticalCylinder`. -/
lemma verticalCylinder_def (ρ : ℝ) :
    verticalCylinder ρ = {z : Space3 | ∃ b ∈ verticalDisk ρ, ∃ t : ℝ, z = b + t • stdBasis3 2} :=
  rfl

/-- Membership characterization for `verticalCylinder ρ`. -/
lemma mem_verticalCylinder_iff {ρ : ℝ} {z : Space3} :
    z ∈ verticalCylinder ρ ↔ ∃ b ∈ verticalDisk ρ, ∃ t : ℝ, z = b + t • stdBasis3 2 :=
  Iff.rfl

/-- Norm characterization of `verticalCylinder ρ`: `z ∈ Z_ρ` iff its horizontal projection
`z - z 2 • e₂` has norm at most `ρ`. -/
lemma mem_verticalCylinder_iff_norm {ρ : ℝ} {z : Space3} :
    z ∈ verticalCylinder ρ ↔ ‖z - z 2 • stdBasis3 2‖ ≤ ρ := by
  constructor
  · rintro ⟨b, hb, t, rfl⟩
    rw [mem_verticalDisk_iff_coord] at hb
    have hz2 : (b + t • stdBasis3 2) 2 = t := by simp [hb.1]
    rw [hz2, add_sub_cancel_right]
    exact hb.2
  · intro hnorm
    refine ⟨z - z 2 • stdBasis3 2, ?_, z 2, by simp⟩
    rw [mem_verticalDisk_iff_coord]
    exact ⟨by simp, hnorm⟩

/-- Exact distance from `z : Space3` to the vertical axis `worldline 0 0`. -/
lemma infDist_worldline_zero_zero (z : Space3) :
    Metric.infDist z (worldline 0 0) = ‖z - z 2 • stdBasis3 2‖ := by
  have hne : (worldline (0 : Plane) 0).Nonempty := worldline_nonempty 0 0
  refine le_antisymm ?_ ?_
  · have hmem : z 2 • stdBasis3 2 ∈ worldline (0 : Plane) 0 := by
      rw [worldline_zero_zero]; exact ⟨z 2, rfl⟩
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [worldline_zero_zero] at hy
    obtain ⟨t, rfl⟩ := hy
    have hsq : ‖z - z 2 • stdBasis3 2‖ ^ 2 ≤ dist z (t • stdBasis3 2) ^ 2 := by
      rw [dist_eq_norm, space3_norm_sq_eq, space3_norm_sq_eq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdBasis3_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, mul_one, sub_self, zero_pow two_ne_zero,
        add_zero]
      linarith [sq_nonneg (z 2 - t)]
    nlinarith [norm_nonneg (z - z 2 • stdBasis3 2), dist_nonneg (x := z) (y := t • stdBasis3 2)]

/-- `verticalCylinder ρ` equals `{z : Space3 | Metric.infDist z (worldline 0 0) ≤ ρ}` for all
`ρ : ℝ`. -/
lemma verticalCylinder_eq_infDist (ρ : ℝ) :
    verticalCylinder ρ = {z : Space3 | Metric.infDist z (worldline 0 0) ≤ ρ} := by
  ext z
  rw [mem_verticalCylinder_iff_norm, Set.mem_ofPred_eq, infDist_worldline_zero_zero]

/-- `verticalCylinder ρ` is closed in `Space3`. -/
lemma isClosed_verticalCylinder (ρ : ℝ) : IsClosed (verticalCylinder ρ) := by
  have heq : verticalCylinder ρ = (fun z : Space3 ↦ ‖z - z 2 • stdBasis3 2‖) ⁻¹' Set.Iic ρ := by
    ext z; simp [mem_verticalCylinder_iff_norm]
  rw [heq]
  have hcont : Continuous fun z : Space3 ↦ ‖z - z 2 • stdBasis3 2‖ :=
    (continuous_id.sub
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).smul continuous_const)).norm
  exact isClosed_Iic.preimage hcont

/-- For `0 < ρ`, the interior of `verticalCylinder ρ` consists of points at distance strictly
less than `ρ` from `worldline 0 0`. -/
lemma interior_verticalCylinder {ρ : ℝ} (hρ : 0 < ρ) :
    interior (verticalCylinder ρ) = {z : Space3 | Metric.infDist z (worldline 0 0) < ρ} := by
  let U : Set Space3 := {z : Space3 | Metric.infDist z (worldline 0 0) < ρ}
  have hU_open : IsOpen U :=
    isOpen_lt (Metric.continuous_infDist_pt (worldline 0 0)) continuous_const
  have hU_sub : U ⊆ verticalCylinder ρ := fun z hz ↦ by
    rw [mem_verticalCylinder_iff_norm, ← infDist_worldline_zero_zero]
    exact hz.le
  refine Set.Subset.antisymm ?_ (interior_maximal hU_sub hU_open)
  intro z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let b : Space3 := z - z 2 • stdBasis3 2
  rw [Set.mem_ofPred_eq, infDist_worldline_zero_zero]
  by_cases hb : b = 0
  · change ‖b‖ < ρ; simpa [hb] using hρ
  · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let ε : ℝ := δ / (2 * ‖b‖)
    have hε : 0 < ε := by positivity
    let z' : Space3 := z + ε • b
    have hz'_ball : z' ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, show z' - z = ε • b by simp [z'], norm_smul,
        Real.norm_eq_abs, abs_of_pos hε]
      dsimp [ε]
      calc
        δ / (2 * ‖b‖) * ‖b‖ = δ / 2 := by field_simp [hb_pos.ne']
        _ < δ := half_lt_self hδ
    have hz'_cyl : z' ∈ verticalCylinder ρ := interior_subset (hball hz'_ball)
    rw [mem_verticalCylinder_iff_norm] at hz'_cyl
    have hb2 : b 2 = 0 := by simp [b]
    have hz'2 : z' 2 = z 2 := by simp [z', hb2]
    have hproj : z' - z' 2 • stdBasis3 2 = (1 + ε) • b := by
      rw [hz'2]; dsimp [z', b]; module
    rw [hproj, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hz'_cyl
    exact (lt_mul_of_one_lt_left hb_pos (by linarith)).trans_le hz'_cyl

/-- A subset `C ⊆ Space3` is a circular cylinder of radius `ρ` if it is the image of
`verticalCylinder ρ` under an affine isometry equivalence of `Space3`. -/
def IsCircularCylinder (ρ : ℝ) (C : Set Space3) : Prop :=
  ∃ g : Space3 ≃ᵃⁱ[ℝ] Space3, C = g '' verticalCylinder ρ

/-- Definitional unfolding of `IsCircularCylinder`. -/
lemma isCircularCylinder_def (ρ : ℝ) (C : Set Space3) :
    IsCircularCylinder ρ C = (∃ g : Space3 ≃ᵃⁱ[ℝ] Space3, C = g '' verticalCylinder ρ) := rfl

/-- Characterization of `IsCircularCylinder`. -/
lemma isCircularCylinder_iff {ρ : ℝ} {C : Set Space3} :
    IsCircularCylinder ρ C ↔ ∃ g : Space3 ≃ᵃⁱ[ℝ] Space3, C = g '' verticalCylinder ρ := Iff.rfl

/-- Every circular cylinder of radius `ρ` is closed in `Space3`. -/
lemma IsCircularCylinder.isClosed {ρ : ℝ} {C : Set Space3} (hC : IsCircularCylinder ρ C) :
    IsClosed C := by
  obtain ⟨g, rfl⟩ := hC
  exact g.toHomeomorph.isClosed_image.mpr (isClosed_verticalCylinder ρ)

/-- The image of a circular cylinder under an affine isometry is again a circular cylinder of the
same radius. -/
lemma IsCircularCylinder.image {ρ : ℝ} {C : Set Space3} (hC : IsCircularCylinder ρ C)
    (h : Space3 ≃ᵃⁱ[ℝ] Space3) : IsCircularCylinder ρ (h '' C) := by
  obtain ⟨g, rfl⟩ := hC
  refine ⟨g.trans h, ?_⟩
  rw [← Set.image_comp]; rfl

/-- Canonical linear translation-symmetry subspace of a subset `C ⊆ Space3`:
`{v : Space3 | ∀ t : ℝ, ∀ x ∈ C, x + t • v ∈ C}`. For a circular cylinder of radius `0 ≤ ρ`, this
is its one-dimensional axis line. -/
def cylinderAxisSubmodule (C : Set Space3) : Submodule ℝ Space3 where
  carrier := {v : Space3 | ∀ t : ℝ, ∀ x ∈ C, x + t • v ∈ C}
  zero_mem' t x hx := by simpa using hx
  add_mem' {u v} hu hv t x hx := by
    rw [smul_add, ← add_assoc]
    exact hv t (x + t • u) (hu t x hx)
  smul_mem' c {v} hv t x hx := by
    rw [smul_smul]
    exact hv (t * c) x hx

/-- Membership characterization for `cylinderAxisSubmodule`. -/
lemma mem_cylinderAxisSubmodule_iff {C : Set Space3} {v : Space3} :
    v ∈ cylinderAxisSubmodule C ↔ ∀ t : ℝ, ∀ x ∈ C, x + t • v ∈ C := Iff.rfl

/-- Equivariance of `cylinderAxisSubmodule` under affine isometry equivalences. -/
theorem cylinderAxisSubmodule_image (g : Space3 ≃ᵃⁱ[ℝ] Space3) (C : Set Space3) :
    cylinderAxisSubmodule (g '' C) =
      Submodule.map g.linear.toLinearMap (cylinderAxisSubmodule C) := by
  ext v
  rw [mem_cylinderAxisSubmodule_iff, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨g.linear.symm v, ?_, by simp⟩
    rw [mem_cylinderAxisSubmodule_iff]
    intro t x hx
    have hmem := hv t (g x) ⟨x, hx, rfl⟩
    have heq : g x + t • v = g (x + t • g.linear.symm v) := by
      have hv' := g.map_vadd x (t • g.linear.symm v)
      change g (t • g.linear.symm v + x) =
        g.linearIsometryEquiv (t • g.linear.symm v) + g x at hv'
      rw [map_smul] at hv'
      have hlin : g.linearIsometryEquiv (g.linear.symm v) = v := g.linear.apply_symm_apply v
      rw [hlin] at hv'
      rw [add_comm x (t • g.linear.symm v), hv', add_comm]
    rw [heq] at hmem
    obtain ⟨y, hyC, hy⟩ := hmem
    exact (g.injective hy) ▸ hyC
  · rintro ⟨u, hu, rfl⟩ t _ ⟨x, hx, rfl⟩
    have heq : g x + t • g.linear.toLinearMap u = g (x + t • u) := by
      have hv' := g.map_vadd x (t • u)
      change g (t • u + x) = g.linearIsometryEquiv (t • u) + g x at hv'
      rw [map_smul] at hv'
      rw [add_comm x (t • u), hv', add_comm]
      rfl
    rw [heq]
    exact ⟨x + t • u, (mem_cylinderAxisSubmodule_iff.mp hu) t x hx, rfl⟩

/-- `cylinderAxisSubmodule` is invariant under translations of `Space3`. -/
theorem cylinderAxisSubmodule_vadd (a : Space3) (C : Set Space3) :
    cylinderAxisSubmodule (a +ᵥ C) = cylinderAxisSubmodule C := by
  have heq : (a +ᵥ C : Set Space3) = (AffineIsometryEquiv.constVAdd ℝ Space3 a) '' C := by
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩
  rw [heq, cylinderAxisSubmodule_image]
  have hlin : (AffineIsometryEquiv.constVAdd ℝ Space3 a).linear = LinearEquiv.refl ℝ Space3 := rfl
  rw [hlin]
  ext v; simp

/-- For `0 ≤ ρ`, the axis submodule of `verticalCylinder ρ` is `ℝ ∙ e₂`. -/
theorem cylinderAxisSubmodule_verticalCylinder {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylinderAxisSubmodule (verticalCylinder ρ) = (ℝ ∙ stdBasis3 2 : Submodule ℝ Space3) := by
  ext v
  rw [mem_cylinderAxisSubmodule_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have h0 : (0 : Space3) ∈ verticalCylinder ρ := by
      rw [mem_verticalCylinder_iff_norm]; simpa using hρ
    let b : Space3 := v - v 2 • stdBasis3 2
    have hb : b = 0 := by
      by_contra hne
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hne
      let t : ℝ := (ρ + 1) / ‖b‖
      have ht_pos : 0 < t := by positivity
      have hmem := hv t 0 h0
      rw [zero_add, mem_verticalCylinder_iff_norm] at hmem
      have hproj : t • v - (t • v) 2 • stdBasis3 2 = t • b := by
        ext i; simp [b, smul_sub, smul_smul]
      rw [hproj, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hmem
      have hval : t * ‖b‖ = ρ + 1 := by dsimp [t]; field_simp [hb_pos.ne']
      linarith
    exact ⟨v 2, (sub_eq_zero.mp hb).symm⟩
  · rintro ⟨c, rfl⟩ t z hz
    rw [mem_verticalCylinder_iff] at hz ⊢
    obtain ⟨b, hb, s, rfl⟩ := hz
    refine ⟨b, hb, s + t * c, by module⟩

/-- For `0 ≤ ρ` and any `g : Space3 ≃ᵃⁱ[ℝ] Space3`, the axis submodule of `g '' verticalCylinder ρ`
equals `Submodule.map g.linear.toLinearMap (ℝ ∙ stdBasis3 2)`. -/
theorem cylinderAxisSubmodule_image_verticalCylinder {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : Space3 ≃ᵃⁱ[ℝ] Space3) :
    cylinderAxisSubmodule (g '' verticalCylinder ρ) =
      Submodule.map g.linear.toLinearMap (ℝ ∙ stdBasis3 2) := by
  rw [cylinderAxisSubmodule_image, cylinderAxisSubmodule_verticalCylinder hρ]

/-- Span-singleton formula for `cylinderAxisSubmodule (g '' verticalCylinder ρ)` when `0 ≤ ρ`. -/
theorem cylinderAxisSubmodule_image_verticalCylinder_eq_span {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : Space3 ≃ᵃⁱ[ℝ] Space3) :
    cylinderAxisSubmodule (g '' verticalCylinder ρ) = (ℝ ∙ g.linear (stdBasis3 2)) := by
  rw [cylinderAxisSubmodule_image_verticalCylinder hρ g, Submodule.map_span, Set.image_singleton]
  rfl

/-- Closed circular cylinder of radius `ρ` about the worldline `worldline x v`. -/
def worldlineCylinder (x v : Plane) (ρ : ℝ) : Set Space3 :=
  {z : Space3 | Metric.infDist z (worldline x v) ≤ ρ}

/-- Definitional unfolding of `worldlineCylinder`. -/
lemma worldlineCylinder_def (x v : Plane) (ρ : ℝ) :
    worldlineCylinder x v ρ = {z : Space3 | Metric.infDist z (worldline x v) ≤ ρ} := rfl

/-- Membership characterization for `worldlineCylinder x v ρ`. -/
lemma mem_worldlineCylinder_iff {x v : Plane} {ρ : ℝ} {z : Space3} :
    z ∈ worldlineCylinder x v ρ ↔ Metric.infDist z (worldline x v) ≤ ρ := Iff.rfl

/-- Every `worldlineCylinder x v ρ` is closed in `Space3`. -/
lemma isClosed_worldlineCylinder (x v : Plane) (ρ : ℝ) : IsClosed (worldlineCylinder x v ρ) := by
  rw [worldlineCylinder_def]
  exact isClosed_Iic.preimage (Metric.continuous_infDist_pt (worldline x v))

private lemma align_householder_vec_ne_zero (v : Plane) :
    ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v + stdBasis3 2 ≠ 0 := by
  intro h
  have h2 := congrArg (fun z : Space3 ↦ z 2) h
  have hnorm_pos : 0 < ‖spaceTimeDir v‖ := norm_pos_iff.mpr (spaceTimeDir_ne_zero v)
  have hu2 : 0 < (‖spaceTimeDir v‖⁻¹ • spaceTimeDir v) 2 := by simpa using inv_pos.mpr hnorm_pos
  simp only [PiLp.add_apply, stdBasis3_apply, Fin.isValue, ↓reduceIte, PiLp.zero_apply] at h2
  linarith

/-- Explicit Householder linear isometry equivalence on `Space3` mapping `stdBasis3 2` to the unit
vector `‖spaceTimeDir v‖⁻¹ • spaceTimeDir v`. -/
def alignVerticalToDir (v : Plane) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  let u : Space3 := ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v
  let w : Space3 := u + stdBasis3 2
  let T : Space3 → Space3 := fun z ↦ (2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w - z
  have hw : w ≠ 0 := by
    intro h
    have h2 := congrArg (fun z : Space3 ↦ z 2) h
    have hnorm_pos : 0 < ‖spaceTimeDir v‖ := norm_pos_iff.mpr (spaceTimeDir_ne_zero v)
    have hu2 : 0 < u 2 := by simpa [u] using inv_pos.mpr hnorm_pos
    simp only [w, PiLp.add_apply, stdBasis3_apply, Fin.isValue, ↓reduceIte, PiLp.zero_apply] at h2
    linarith
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  { toFun := T
    invFun := T
    map_add' := fun z₁ z₂ ↦ by dsimp only [T]; rw [inner_add_left]; module
    map_smul' := fun c z ↦ by dsimp only [T]; rw [real_inner_smul_left, RingHom.id_apply]; module
    left_inv := fun z ↦ by
      dsimp only [T]
      have hinner : ⟪(2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w - z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hw_sq]; ring
      rw [hinner]; module
    right_inv := fun z ↦ by
      dsimp only [T]
      have hinner : ⟪(2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w - z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hw_sq]; ring
      rw [hinner]; module
    norm_map' := fun z ↦ by
      dsimp only [T]
      have hsq : ‖(2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w - z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, real_inner_comm w z]
        field_simp [hw_sq]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

lemma alignVerticalToDir_apply (v : Plane) (z : Space3) :
    let w : Space3 := ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v + stdBasis3 2
    alignVerticalToDir v z = (2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w - z := rfl

/-- `alignVerticalToDir v` maps `stdBasis3 2` to `‖spaceTimeDir v‖⁻¹ • spaceTimeDir v`. -/
theorem alignVerticalToDir_apply_stdBasis3_two (v : Plane) :
    alignVerticalToDir v (stdBasis3 2) = ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v := by
  let u : Space3 := ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v
  let w : Space3 := u + stdBasis3 2
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    have hpos : 0 < ‖spaceTimeDir v‖ := norm_pos_iff.mpr (spaceTimeDir_ne_zero v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hw_sq : ‖w‖ ^ 2 = 2 * ⟪stdBasis3 2, w⟫_ℝ := by
    dsimp [w]
    rw [norm_add_sq_real, hu_norm, norm_stdBasis3, one_pow, inner_add_right,
      real_inner_self_eq_norm_sq, norm_stdBasis3, one_pow, real_inner_comm u (stdBasis3 2)]
    ring
  have hw_ne : ‖w‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (align_householder_vec_ne_zero v))).ne'
  rw [alignVerticalToDir_apply]
  change (2 * ⟪stdBasis3 2, w⟫_ℝ / ‖w‖ ^ 2) • w - stdBasis3 2 = u
  rw [← hw_sq, div_self hw_ne, one_smul]
  dsimp [w]; abel

/-- Affine isometry equivalence mapping the vertical axis onto `worldline x v` and
`verticalCylinder ρ` onto `worldlineCylinder x v ρ`. -/
def worldlineAlignIso (x v : Plane) : Space3 ≃ᵃⁱ[ℝ] Space3 :=
  (alignVerticalToDir v).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space3 (spaceTimePt x 0))

lemma worldlineAlignIso_apply (x v : Plane) (z : Space3) :
    worldlineAlignIso x v z = alignVerticalToDir v z + spaceTimePt x 0 := by
  simp [worldlineAlignIso, vadd_eq_add, add_comm]

/-- `worldlineAlignIso x v` maps `worldline 0 0` bijectively onto `worldline x v`. -/
theorem worldlineAlignIso_image_worldline_zero (x v : Plane) :
    worldlineAlignIso x v '' worldline 0 0 = worldline x v := by
  have hnorm_ne : ‖spaceTimeDir v‖ ≠ 0 := norm_ne_zero_iff.mpr (spaceTimeDir_ne_zero v)
  ext z
  simp only [Set.mem_image, worldline_zero_zero, Set.mem_range, mem_worldline_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t * ‖spaceTimeDir v‖⁻¹, ?_⟩
    rw [worldlineAlignIso_apply, map_smul, alignVerticalToDir_apply_stdBasis3_two, smul_smul,
      spaceTimePt_evolve_eq, add_comm]
  · rintro ⟨s, rfl⟩
    refine ⟨(s * ‖spaceTimeDir v‖) • stdBasis3 2, ⟨s * ‖spaceTimeDir v‖, rfl⟩, ?_⟩
    rw [worldlineAlignIso_apply, map_smul, alignVerticalToDir_apply_stdBasis3_two, smul_smul,
      mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one, spaceTimePt_evolve_eq, add_comm]

/-- `worldlineAlignIso x v` maps `verticalCylinder ρ` onto `worldlineCylinder x v ρ` for all
`ρ : ℝ`. -/
theorem worldlineAlignIso_image_verticalCylinder (x v : Plane) (ρ : ℝ) :
    worldlineAlignIso x v '' verticalCylinder ρ = worldlineCylinder x v ρ := by
  rw [verticalCylinder_eq_infDist ρ]
  ext z
  rw [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_ofPred_eq] at hy
    rw [mem_worldlineCylinder_iff, ← worldlineAlignIso_image_worldline_zero x v,
      Metric.infDist_image (worldlineAlignIso x v).isometry]
    exact hy
  · intro hz
    refine ⟨(worldlineAlignIso x v).symm z, ?_, (worldlineAlignIso x v).apply_symm_apply z⟩
    rw [Set.mem_ofPred_eq, ← Metric.infDist_image (worldlineAlignIso x v).isometry,
      worldlineAlignIso_image_worldline_zero x v, (worldlineAlignIso x v).apply_symm_apply z]
    exact hz

/-- `worldlineCylinder x v ρ` is a circular cylinder of radius `ρ` for all `ρ : ℝ`. -/
theorem isCircularCylinder_worldlineCylinder (x v : Plane) (ρ : ℝ) :
    IsCircularCylinder ρ (worldlineCylinder x v ρ) :=
  ⟨worldlineAlignIso x v, (worldlineAlignIso_image_verticalCylinder x v ρ).symm⟩

/-- For `0 ≤ ρ`, the canonical axis submodule of `worldlineCylinder x v ρ` is `ℝ ∙ spaceTimeDir v`.
-/
theorem cylinderAxisSubmodule_worldlineCylinder (x v : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylinderAxisSubmodule (worldlineCylinder x v ρ) =
      (ℝ ∙ spaceTimeDir v : Submodule ℝ Space3) := by
  rw [← worldlineAlignIso_image_verticalCylinder x v ρ,
    cylinderAxisSubmodule_image_verticalCylinder_eq_span hρ]
  have hlin : (worldlineAlignIso x v).linear (stdBasis3 2) =
      ‖spaceTimeDir v‖⁻¹ • spaceTimeDir v := by
    change alignVerticalToDir v (stdBasis3 2) = _
    exact alignVerticalToDir_apply_stdBasis3_two v
  rw [hlin]
  have hinv_ne : (‖spaceTimeDir v‖⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (spaceTimeDir_ne_zero v))
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hinv_ne) (spaceTimeDir v)

/-- For `0 < ρ`, the interior of `worldlineCylinder x v ρ` is
`{z : Space3 | Metric.infDist z (worldline x v) < ρ}`. -/
theorem interior_worldlineCylinder (x v : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    interior (worldlineCylinder x v ρ) = {z : Space3 | Metric.infDist z (worldline x v) < ρ} := by
  rw [← worldlineAlignIso_image_verticalCylinder x v ρ,
    ← (worldlineAlignIso x v).coe_toHomeomorph, ← Homeomorph.image_interior,
    interior_verticalCylinder hρ]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_ofPred_eq] at hy ⊢
    rw [AffineIsometryEquiv.coe_toHomeomorph, ← worldlineAlignIso_image_worldline_zero x v,
      Metric.infDist_image (worldlineAlignIso x v).isometry]
    exact hy
  · intro hz
    refine ⟨(worldlineAlignIso x v).symm z, ?_, (worldlineAlignIso x v).apply_symm_apply z⟩
    rw [Set.mem_ofPred_eq, ← Metric.infDist_image (worldlineAlignIso x v).isometry,
      worldlineAlignIso_image_worldline_zero x v, (worldlineAlignIso x v).apply_symm_apply z]
    exact hz

end SpaceTimeCylinders

/-! ### Worldline Cylinder Packing Lemma -/

section WorldlineCylinderLemma

/-- Any two distinct worldlines under `SatisfiesHardCore S v` with `‖v x‖ ≤ M` (`0 ≤ M`) have
Euclidean distance at least `1 / √(1 + M ^ 2)`. -/
theorem worldline_dist_ge {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) {x y : Plane} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) {p q : Space3} (hp : p ∈ worldline x (v x))
    (hq : q ∈ worldline y (v y)) :
    1 / Real.sqrt (1 + M ^ 2) ≤ dist p q := by
  obtain ⟨t, rfl⟩ := mem_worldline_iff.mp hp
  obtain ⟨s, rfl⟩ := mem_worldline_iff.mp hq
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hvx : v x = 0 := norm_le_zero_iff.mp (hbd x hx)
    have hvy : v y = 0 := norm_le_zero_iff.mp (hbd y hy)
    have h0 := hhard 0 x hx y hy hxy
    simp only [evolvePos_zero] at h0
    have hdist_sq :
        (1 : ℝ) ≤ dist (spaceTimePt (x + t • v x) t) (spaceTimePt (y + s • v y) s) ^ 2 := by
      simp only [dist_sq_spaceTimePt, hvx, hvy, smul_zero, add_zero]
      nlinarith [sq_nonneg (t - s)]
    have hsqrt : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsqrt, div_one]
    nlinarith [dist_nonneg (x := spaceTimePt (x + t • v x) t) (y := spaceTimePt (y + s • v y) s)]
  · let τ : ℝ := s - t
    let h : Plane := evolvePos v t x - evolvePos v t y
    have hh1 : 1 ≤ ‖h‖ := hhard t x hx y hy hxy
    have hdiff : (x + t • v x) - (y + s • v y) = h - τ • v y := by
      simp only [h, τ, evolvePos_def]
      module
    have hdist_sq : dist (spaceTimePt (x + t • v x) t) (spaceTimePt (y + s • v y) s) ^ 2 =
        ‖h - τ • v y‖ ^ 2 + τ ^ 2 := by
      rw [dist_sq_spaceTimePt, hdiff, show (t - s) ^ 2 = τ ^ 2 by dsimp [τ]; ring]
    have h1M_pos : 0 < 1 + M ^ 2 := by positivity
    have hsq_ge : 1 / (1 + M ^ 2) ≤
        dist (spaceTimePt (x + t • v x) t) (spaceTimePt (y + s • v y) s) ^ 2 := by
      rw [hdist_sq]
      rcases le_or_gt (1 / M) |τ| with htau | htau
      · have htau_sq : 1 / M ^ 2 ≤ τ ^ 2 := by
          rw [← sq_abs τ]
          have : (1 / M) ^ 2 ≤ |τ| ^ 2 := by nlinarith [abs_nonneg τ, one_div_pos.mpr hMpos]
          linarith [show (1 / M) ^ 2 = 1 / M ^ 2 by ring]
        have hM2_le : 1 / (1 + M ^ 2) ≤ 1 / M ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hMpos) (by linarith)
        linarith [sq_nonneg ‖h - τ • v y‖]
      · have hnorm_le : ‖τ • v y‖ ≤ M * |τ| := by
          rw [norm_smul, Real.norm_eq_abs]
          linarith [mul_le_mul_of_nonneg_left (hbd y hy) (abs_nonneg τ)]
        have hMtau_le : M * |τ| ≤ 1 := by
          have := mul_lt_mul_of_pos_left htau hMpos
          rw [mul_div_cancel₀ _ hMpos.ne'] at this
          exact this.le
        have hsub : 1 - M * |τ| ≤ ‖h - τ • v y‖ := by
          have htri := norm_sub_norm_le h (τ • v y)
          linarith
        have hsub_sq : (1 - M * |τ|) ^ 2 ≤ ‖h - τ • v y‖ ^ 2 := by
          nlinarith [sub_nonneg.mpr hMtau_le]
        have halg : (1 + M ^ 2) * ((1 - M * |τ|) ^ 2 + |τ| ^ 2) =
            ((1 + M ^ 2) * |τ| - M) ^ 2 + 1 := by ring
        have hmul_ge : 1 ≤ (1 + M ^ 2) * ((1 - M * |τ|) ^ 2 + τ ^ 2) := by
          rw [← sq_abs τ, halg]
          linarith [sq_nonneg ((1 + M ^ 2) * |τ| - M)]
        exact ((div_le_iff₀' h1M_pos).mpr hmul_ge).trans (by linarith)
    have hrhs : (1 / Real.sqrt (1 + M ^ 2)) ^ 2 = 1 / (1 + M ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt h1M_pos.le]
    rw [← hrhs] at hsq_ge
    nlinarith [dist_nonneg (x := spaceTimePt (x + t • v x) t) (y := spaceTimePt (y + s • v y) s),
      one_div_nonneg.mpr (Real.sqrt_nonneg (1 + M ^ 2))]

/-- Any point `p ∈ worldline x (v x)` has distance at least `1 / √(1 + M ^ 2)` to any other
worldline `worldline y (v y)` (`x ≠ y`). -/
theorem worldline_infDist_ge {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) {x y : Plane} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) {p : Space3} (hp : p ∈ worldline x (v x)) :
    1 / Real.sqrt (1 + M ^ 2) ≤ Metric.infDist p (worldline y (v y)) :=
  (Metric.le_infDist (worldline_nonempty y (v y))).mpr fun _ hq ↦
    worldline_dist_ge hM hhard hbd hx hy hxy hp hq

/-- For `0 < ρ ≤ 1 / (2 * √(1 + M ^ 2))`, the worldline cylinders `worldlineCylinder x (v x) ρ`
(`x ∈ S`) have pairwise disjoint interiors. -/
theorem worldlineCylinder_pairwiseDisjoint_interior {S : Set Plane} {v : Plane → Plane} {M ρ : ℝ}
    (hM : 0 ≤ M) (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (hρ₀ : 0 < ρ)
    (hρ : ρ ≤ 1 / (2 * Real.sqrt (1 + M ^ 2))) :
    S.PairwiseDisjoint fun x ↦ interior (worldlineCylinder x (v x) ρ) := by
  intro x hx y hy hxy
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [interior_worldlineCylinder x (v x) hρ₀, Set.mem_ofPred_eq,
    Metric.infDist_lt_iff (worldline_nonempty x (v x))] at hzx
  rw [interior_worldlineCylinder y (v y) hρ₀, Set.mem_ofPred_eq,
    Metric.infDist_lt_iff (worldline_nonempty y (v y))] at hzy
  obtain ⟨p, hp, hzp⟩ := hzx
  obtain ⟨q, hq, hzq⟩ := hzy
  have hpq : dist p q < 2 * ρ := by
    calc
      dist p q ≤ dist p z + dist z q := dist_triangle p z q
      _ = dist z p + dist z q := by rw [dist_comm p z]
      _ < ρ + ρ := add_lt_add hzp hzq
      _ = 2 * ρ := by ring
  have h1M_pos : 0 < Real.sqrt (1 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2ρ : 2 * ρ ≤ 1 / Real.sqrt (1 + M ^ 2) := by
    have := mul_le_mul_of_nonneg_left hρ zero_le_two
    rwa [show 2 * (1 / (2 * Real.sqrt (1 + M ^ 2))) = 1 / Real.sqrt (1 + M ^ 2) by
      field_simp [h1M_pos.ne']] at this
  have hge := worldline_dist_ge hM hhard hbd hx hy hxy hp hq
  linarith

/-- If `v` is injective on `S` and `0 ≤ ρ`, distinct `x, y ∈ S` yield worldline cylinders with
distinct axis lines (pairwise nonparallel cylinders). -/
theorem worldlineCylinder_pairwise_nonparallel {S : Set Plane} {v : Plane → Plane} {ρ : ℝ}
    (hinj : S.InjOn v) (hρ : 0 ≤ ρ) :
    S.Pairwise fun x y ↦
      cylinderAxisSubmodule (worldlineCylinder x (v x) ρ) ≠
        cylinderAxisSubmodule (worldlineCylinder y (v y) ρ) := by
  intro x hx y hy hxy heq
  rw [cylinderAxisSubmodule_worldlineCylinder x (v x) hρ,
    cylinderAxisSubmodule_worldlineCylinder y (v y) hρ, span_spaceTimeDir_eq_iff] at heq
  exact hxy (hinj hx hy heq)

/-- Exact angle formula between `spaceTimeDir u` and `stdBasis3 2`: `angle (u, 1) e₂ = arctan ‖u‖`.
-/
theorem angle_spaceTimeDir_eq_arctan (u : Plane) :
    InnerProductGeometry.angle (spaceTimeDir u) (stdBasis3 2) = Real.arctan ‖u‖ := by
  rw [InnerProductGeometry.angle, inner_stdBasis3_right, spaceTimeDir_apply_two, norm_stdBasis3,
    mul_one, norm_spaceTimeDir, ← Real.cos_arctan ‖u‖, Real.arccos_cos]
  · exact Real.arctan_nonneg.mpr (norm_nonneg u)
  · exact (Real.arctan_lt_pi_div_two ‖u‖).le.trans (by linarith [Real.pi_pos])

/-- If `m ≤ ‖v x‖ ≤ M`, then the angle between `spaceTimeDir (v x)` and `stdBasis3 2` lies in
`[arctan m, arctan M]`. -/
theorem angle_spaceTimeDir_mem_Icc {v : Plane → Plane} {x : Plane} {m M : ℝ}
    (hm : m ≤ ‖v x‖) (hM : ‖v x‖ ≤ M) :
    InnerProductGeometry.angle (spaceTimeDir (v x)) (stdBasis3 2) ∈
      Set.Icc (Real.arctan m) (Real.arctan M) := by
  rw [angle_spaceTimeDir_eq_arctan]
  exact ⟨Real.arctan_mono hm, Real.arctan_mono hM⟩

/-- **Worldlines give cylinder packings**: under `SatisfiesHardCore S v` and `‖v x‖ ≤ M` (`0 ≤ M`),
distinct worldlines stay at distance at least `1 / √(1 + M ^ 2)`, cylinders of radius
`0 < ρ ≤ 1 / (2 * √(1 + M ^ 2))` have pairwise disjoint interiors, injective velocities give
pairwise nonparallel cylinders, and uniform bounds `m ≤ ‖v x‖ ≤ M` place direction angles in
`[arctan m, arctan M]`. -/
theorem worldline_cylinder_lemma {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ p ∈ worldline x (v x), ∀ q ∈ worldline y (v y),
      1 / Real.sqrt (1 + M ^ 2) ≤ dist p q) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / (2 * Real.sqrt (1 + M ^ 2)) →
      S.PairwiseDisjoint fun x ↦ interior (worldlineCylinder x (v x) ρ)) ∧
    (S.InjOn v → ∀ ρ : ℝ, 0 ≤ ρ →
      S.Pairwise fun x y ↦
        cylinderAxisSubmodule (worldlineCylinder x (v x) ρ) ≠
          cylinderAxisSubmodule (worldlineCylinder y (v y) ρ)) ∧
    (∀ m : ℝ, (∀ x ∈ S, m ≤ ‖v x‖) → ∀ x ∈ S,
      InnerProductGeometry.angle (spaceTimeDir (v x)) (stdBasis3 2) ∈
        Set.Icc (Real.arctan m) (Real.arctan M)) := by
  refine ⟨fun x hx y hy hxy p hp q hq ↦ worldline_dist_ge hM hhard hbd hx hy hxy hp hq,
    fun ρ hρ₀ hρ ↦ worldlineCylinder_pairwiseDisjoint_interior hM hhard hbd hρ₀ hρ,
    fun hinj ρ hρ ↦ worldlineCylinder_pairwise_nonparallel hinj hρ,
    fun m hm x hx ↦ angle_spaceTimeDir_mem_Icc (hm x hx) (hbd x hx)⟩

end WorldlineCylinderLemma

/-! ### Chabauty–Fell Cylinder Packing Space and Topological Open Problems -/

section ChabautyCylinderSpace

/-- Left action of the Euclidean isometry group `Space3 ≃ᵃⁱ[ℝ] Space3` on
`ChabautyCloseds Space3` via `g • F = g '' F`. -/
instance instMulActionAffineIsometryEquivChabautyCloseds :
    MulAction (Space3 ≃ᵃⁱ[ℝ] Space3) (ChabautyCloseds Space3) where
  smul g F := ⟨⟨g '' (F : Set Space3), g.toHomeomorph.isClosed_image.mpr F.isClosed⟩⟩
  one_smul F := by
    apply SetLike.coe_injective
    change (1 : Space3 ≃ᵃⁱ[ℝ] Space3) '' (F : Set Space3) = F
    simp
  mul_smul g₁ g₂ F := by
    apply SetLike.coe_injective
    change (g₁ * g₂) '' (F : Set Space3) = g₁ '' (g₂ '' (F : Set Space3))
    rw [← Set.image_comp]; rfl

@[simp, grind =]
lemma coe_smul_chabautyCloseds (g : Space3 ≃ᵃⁱ[ℝ] Space3) (F : ChabautyCloseds Space3) :
    ((g • F : ChabautyCloseds Space3) : Set Space3) = g '' (F : Set Space3) := rfl

lemma mem_smul_chabautyCloseds_iff (g : Space3 ≃ᵃⁱ[ℝ] Space3) (F : ChabautyCloseds Space3)
    (z : Space3) : z ∈ g • F ↔ g.symm z ∈ F := by
  rw [← SetLike.mem_coe, coe_smul_chabautyCloseds, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ by rwa [← hyz, g.symm_apply_apply],
    fun hz ↦ ⟨g.symm z, hz, g.apply_symm_apply z⟩⟩

@[simp]
lemma smul_bot_chabautyCloseds (g : Space3 ≃ᵃⁱ[ℝ] Space3) :
    g • (⊥ : ChabautyCloseds Space3) = ⊥ := by
  apply SetLike.coe_injective; simp

/-- Pointwise continuity of the Euclidean isometry action on `ChabautyCloseds Space3`. -/
instance instContinuousConstSMulAffineIsometryEquivChabautyCloseds :
    ContinuousConstSMul (Space3 ≃ᵃⁱ[ℝ] Space3) (ChabautyCloseds Space3) where
  continuous_const_smul g := by
    rw [continuous_generateFrom_iff]
    rintro S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
    · have hpre : (fun F : ChabautyCloseds Space3 ↦ g • F) ⁻¹' ChabautyCloseds.chabautyMiss K =
          ChabautyCloseds.chabautyMiss (g.symm '' K) := by
        ext F
        simp only [Set.mem_preimage, ChabautyCloseds.mem_chabautyMiss, coe_smul_chabautyCloseds,
          Set.disjoint_left]
        refine ⟨fun h x hx ⟨y, hyK, hyx⟩ ↦
            h (Set.mem_image_of_mem g hx) (by rwa [← hyx, g.apply_symm_apply]),
          fun h y ⟨x, hx, hx_eq⟩ hyK ↦ h hx ⟨y, hyK, by rw [← hx_eq, g.symm_apply_apply]⟩⟩
      rw [hpre]
      exact ChabautyCloseds.isOpen_chabautyMiss (hK.image g.symm.continuous)
    · have hpre : (fun F : ChabautyCloseds Space3 ↦ g • F) ⁻¹' ChabautyCloseds.chabautyHit U =
          ChabautyCloseds.chabautyHit (g.symm '' U) := by
        ext F
        simp only [Set.mem_preimage, ChabautyCloseds.mem_chabautyHit, coe_smul_chabautyCloseds,
          Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
        constructor
        · rintro ⟨z, ⟨y, hyF, rfl⟩, hyU⟩
          exact ⟨y, hyF, g y, hyU, g.symm_apply_apply y⟩
        · rintro ⟨y, hyF, z, hzU, rfl⟩
          exact ⟨z, ⟨g.symm z, hyF, g.apply_symm_apply z⟩, hzU⟩
      rw [hpre]
      exact ChabautyCloseds.isOpen_chabautyHit (g.toHomeomorph.symm.isOpen_image.mpr hU)

/-- Left additive translation action of `Space3` on `ChabautyCloseds Space3`. -/
instance instAddActionSpace3ChabautyCloseds : AddAction Space3 (ChabautyCloseds Space3) where
  vadd a F := ⟨⟨(a + ·) '' (F : Set Space3), (Homeomorph.addLeft a).isClosed_image.mpr F.isClosed⟩⟩
  zero_vadd F := by
    apply SetLike.coe_injective
    change ((0 : Space3) + ·) '' (F : Set Space3) = F; simp
  add_vadd a b F := by
    apply SetLike.coe_injective
    change ((a + b) + ·) '' (F : Set Space3) = (a + ·) '' ((b + ·) '' (F : Set Space3))
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨b + x, ⟨x, hx, rfl⟩, by rw [← h, add_assoc]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, by rw [← h, add_assoc]⟩

@[simp, grind =]
lemma coe_vadd_chabautyCloseds (a : Space3) (F : ChabautyCloseds Space3) :
    ((a +ᵥ F : ChabautyCloseds Space3) : Set Space3) = (a + ·) '' (F : Set Space3) := rfl

lemma mem_vadd_chabautyCloseds_iff (a : Space3) (F : ChabautyCloseds Space3) (z : Space3) :
    z ∈ a +ᵥ F ↔ z - a ∈ F := by
  rw [← SetLike.mem_coe, coe_vadd_chabautyCloseds, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ by rwa [← hyz, add_sub_cancel_left],
    fun hz ↦ ⟨z - a, hz, add_sub_cancel a z⟩⟩

@[simp]
lemma vadd_bot_chabautyCloseds (a : Space3) : a +ᵥ (⊥ : ChabautyCloseds Space3) = ⊥ := by
  apply SetLike.coe_injective; simp

/-- Translation `a +ᵥ F` coincides with scalar action by `AffineIsometryEquiv.constVAdd ℝ Space3 a`.
-/
lemma constVAdd_smul_eq_vadd (a : Space3) (F : ChabautyCloseds Space3) :
    AffineIsometryEquiv.constVAdd ℝ Space3 a • F = a +ᵥ F := by
  apply SetLike.coe_injective; simp

/-- Pointwise continuity of the translation action of `Space3` on `ChabautyCloseds Space3`. -/
instance instContinuousConstVAddSpace3ChabautyCloseds :
    ContinuousConstVAdd Space3 (ChabautyCloseds Space3) where
  continuous_const_vadd a := by
    simpa only [← constVAdd_smul_eq_vadd] using
      continuous_const_smul (AffineIsometryEquiv.constVAdd ℝ Space3 a)

/-- Collection `𝒫_ρ` of closed subsets of `Space3` that are unions of closed circular cylinders
of radius `ρ` with pairwise disjoint interiors. -/
def cylinderPackingSet (ρ : ℝ) : Set (ChabautyCloseds Space3) :=
  {F : ChabautyCloseds Space3 |
    ∃ 𝒞 : Set (Set Space3),
      (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
      𝒞.PairwiseDisjoint interior ∧
      (F : Set Space3) = ⋃₀ 𝒞}

/-- Definitional unfolding of `cylinderPackingSet`. -/
lemma cylinderPackingSet_def (ρ : ℝ) :
    cylinderPackingSet ρ =
      {F : ChabautyCloseds Space3 |
        ∃ 𝒞 : Set (Set Space3),
          (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
          𝒞.PairwiseDisjoint interior ∧
          (F : Set Space3) = ⋃₀ 𝒞} := rfl

/-- Membership characterization for `cylinderPackingSet ρ`. -/
lemma mem_cylinderPackingSet_iff {ρ : ℝ} {F : ChabautyCloseds Space3} :
    F ∈ cylinderPackingSet ρ ↔
      ∃ 𝒞 : Set (Set Space3),
        (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
        𝒞.PairwiseDisjoint interior ∧
        (F : Set Space3) = ⋃₀ 𝒞 := Iff.rfl

/-- Compact Chabauty–Fell cylinder packing space `CYL_ρ = closure 𝒫_ρ` in `ChabautyCloseds Space3`.
-/
def cylSpace (ρ : ℝ) : Set (ChabautyCloseds Space3) := closure (cylinderPackingSet ρ)

/-- Definitional unfolding of `cylSpace`. -/
lemma cylSpace_def (ρ : ℝ) : cylSpace ρ = closure (cylinderPackingSet ρ) := rfl

lemma isClosed_cylSpace (ρ : ℝ) : IsClosed (cylSpace ρ) := isClosed_closure

/-- `cylSpace ρ` is compact in `ChabautyCloseds Space3`. -/
theorem isCompact_cylSpace (ρ : ℝ) : IsCompact (cylSpace ρ) :=
  (isClosed_cylSpace ρ).isCompact

/-- `cylinderPackingSet ρ` is invariant under Euclidean isometries of `Space3`. -/
theorem smul_cylinderPackingSet (ρ : ℝ) (g : Space3 ≃ᵃⁱ[ℝ] Space3) :
    g • cylinderPackingSet ρ ⊆ cylinderPackingSet ρ := by
  rintro _ ⟨F, ⟨𝒞, hcyl, hdisj, hF⟩, rfl⟩
  refine ⟨(fun C ↦ g '' C) '' 𝒞, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩; exact (hcyl C hC).image g
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (congrArg (g '' ·) h)
    dsimp only [Function.onFun]
    rw [← g.coe_toHomeomorph, ← Homeomorph.image_interior, ← Homeomorph.image_interior]
    exact Set.disjoint_left.mpr fun _ ⟨a, ha, ha_eq⟩ ⟨b, hb, hb_eq⟩ ↦
      Set.disjoint_left.mp (hdisj hC₁ hC₂ hne') ha
        (g.toHomeomorph.injective (hb_eq.trans ha_eq.symm) ▸ hb)
  · rw [coe_smul_chabautyCloseds, hF, Set.image_sUnion]

/-- `cylSpace ρ` is invariant under the Euclidean isometry group `Space3 ≃ᵃⁱ[ℝ] Space3`. -/
theorem smul_cylSpace (ρ : ℝ) (g : Space3 ≃ᵃⁱ[ℝ] Space3) : g • cylSpace ρ ⊆ cylSpace ρ := by
  change (g • ·) '' closure (cylinderPackingSet ρ) ⊆ closure (cylinderPackingSet ρ)
  exact (image_closure_subset_closure_image (continuous_const_smul g)).trans
    (closure_mono (smul_cylinderPackingSet ρ g))

/-- `cylSpace ρ` is invariant under translations of `Space3`. -/
theorem vadd_cylSpace (ρ : ℝ) (a : Space3) : a +ᵥ cylSpace ρ ⊆ cylSpace ρ := by
  have heq : a +ᵥ cylSpace ρ = AffineIsometryEquiv.constVAdd ℝ Space3 a • cylSpace ρ := by
    ext F; simp [Set.mem_vadd_set, Set.mem_smul_set, constVAdd_smul_eq_vadd]
  rw [heq]; exact smul_cylSpace ρ _

/-- The empty configuration `⊥` belongs to `cylinderPackingSet ρ`. -/
theorem bot_mem_cylinderPackingSet (ρ : ℝ) : (⊥ : ChabautyCloseds Space3) ∈ cylinderPackingSet ρ :=
  ⟨∅, fun _ h ↦ h.elim, Set.pairwise_empty _, by simp⟩

/-- The empty configuration `⊥` belongs to `cylSpace ρ`. -/
theorem bot_mem_cylSpace (ρ : ℝ) : (⊥ : ChabautyCloseds Space3) ∈ cylSpace ρ :=
  subset_closure (bot_mem_cylinderPackingSet ρ)

/-- The singleton `{⊥}` of the empty configuration is a trivial minimal set for translations. -/
theorem isMinimalSet_singleton_bot_translation :
    AddAction.IsMinimalSet Space3 ({⊥} : Set (ChabautyCloseds Space3)) := by
  refine ⟨Set.singleton_nonempty ⊥, isClosed_singleton, ?_, fun L hL hLne _ _ ↦ ?_⟩
  · rintro a _ ⟨F, rfl, rfl⟩; simp
  · obtain ⟨F, hFL⟩ := hLne
    have hFbot : F = ⊥ := Set.mem_singleton_iff.mp (hL hFL)
    exact Set.Subset.antisymm hL fun G hG ↦ by
      rw [Set.mem_singleton_iff.mp hG, ← hFbot]; exact hFL

/-- The singleton `{⊥}` of the empty configuration is a trivial minimal set for Euclidean
isometries. -/
theorem isMinimalSet_singleton_bot_isometry :
    MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) ({⊥} : Set (ChabautyCloseds Space3)) := by
  refine ⟨Set.singleton_nonempty ⊥, isClosed_singleton, ?_, fun L hL hLne _ _ ↦ ?_⟩
  · rintro g _ ⟨F, rfl, rfl⟩; simp
  · obtain ⟨F, hFL⟩ := hLne
    have hFbot : F = ⊥ := Set.mem_singleton_iff.mp (hL hFL)
    exact Set.Subset.antisymm hL fun G hG ↦ by
      rw [Set.mem_singleton_iff.mp hG, ← hFbot]; exact hFL

/-- Every `cylSpace ρ` contains a minimal translation-invariant closed subset. -/
theorem exists_isMinimalSet_cylSpace_translation (ρ : ℝ) :
    ∃ K ⊆ cylSpace ρ, AddAction.IsMinimalSet Space3 K :=
  AddAction.exists_isMinimalSet_of_isCompact ⟨⊥, bot_mem_cylSpace ρ⟩
    (isCompact_cylSpace ρ) (vadd_cylSpace ρ)

/-- Every `cylSpace ρ` contains a minimal Euclidean-isometry-invariant closed subset. -/
theorem exists_isMinimalSet_cylSpace_isometry (ρ : ℝ) :
    ∃ K ⊆ cylSpace ρ, MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K :=
  MulAction.exists_isMinimalSet_of_isCompact ⟨⊥, bot_mem_cylSpace ρ⟩
    (isCompact_cylSpace ρ) (smul_cylSpace ρ)

private lemma finite_inter_worldlineCylinder_closedBall {S : Set Plane} {v : Plane → Plane}
    {M : ℝ} (hM : 0 ≤ M) (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M)
    (ρ : ℝ) (z : Space3) (R : ℝ) :
    {x ∈ S | (worldlineCylinder x (v x) ρ ∩ Metric.closedBall z R).Nonempty}.Finite := by
  let R₀ : ℝ := (1 + M) * (R + ρ + 1 + ‖z‖)
  refine (isUniformlyDiscreteWith_finite_inter_closedBall hhard.isUniformlyDiscreteWith 0 R₀).subset
    fun x ⟨hx, y, hycyl, hyball⟩ ↦ ⟨hx, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_worldlineCylinder_iff] at hycyl
  rw [Metric.mem_closedBall] at hyball
  have hlt : Metric.infDist y (worldline x (v x)) < ρ + 1 := by linarith
  obtain ⟨p, hp, hyp⟩ := (Metric.infDist_lt_iff (worldline_nonempty x (v x))).mp hlt
  obtain ⟨t, rfl⟩ := mem_worldline_iff.mp hp
  have hpz : dist (spaceTimePt (x + t • v x) t) z ≤ R + ρ + 1 := by
    calc
      dist (spaceTimePt (x + t • v x) t) z
          ≤ dist (spaceTimePt (x + t • v x) t) y + dist y z := dist_triangle _ y z
      _ = dist y (spaceTimePt (x + t • v x) t) + dist y z := by rw [dist_comm]
      _ ≤ (ρ + 1) + R := add_le_add hyp.le hyball
      _ = R + ρ + 1 := by ring
  have hp_norm : ‖spaceTimePt (x + t • v x) t‖ ≤ R + ρ + 1 + ‖z‖ := by
    have htri := norm_le_norm_sub_add (spaceTimePt (x + t • v x) t) z
    rw [← dist_eq_norm] at htri; linarith
  have hxt_norm : ‖x + t • v x‖ ≤ ‖spaceTimePt (x + t • v x) t‖ := by
    have hsq : ‖x + t • v x‖ ^ 2 ≤ ‖spaceTimePt (x + t • v x) t‖ ^ 2 := by
      rw [norm_sq_spaceTimePt]; linarith [sq_nonneg t]
    nlinarith [norm_nonneg (x + t • v x), norm_nonneg (spaceTimePt (x + t • v x) t)]
  have ht_abs : |t| ≤ ‖spaceTimePt (x + t • v x) t‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spaceTimePt (x + t • v x) t) 2
  have hx_norm : ‖x‖ ≤ ‖x + t • v x‖ + |t| * ‖v x‖ := by
    have htri : ‖x‖ ≤ ‖x + t • v x‖ + ‖t • v x‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (x + t • v x) (-(t • v x))
    rwa [norm_smul, Real.norm_eq_abs] at htri
  have htv_le : |t| * ‖v x‖ ≤ ‖spaceTimePt (x + t • v x) t‖ * M :=
    mul_le_mul ht_abs (hbd x hx) (norm_nonneg _) (norm_nonneg _)
  have hsum : ‖x‖ ≤ (1 + M) * ‖spaceTimePt (x + t • v x) t‖ := by linarith
  exact hsum.trans (mul_le_mul_of_nonneg_left hp_norm (by linarith))

/-- Under `SatisfiesHardCore S v` and uniform speed bound `‖v x‖ ≤ M` (`0 ≤ M`), the union
`⋃ x ∈ S, worldlineCylinder x (v x) ρ` is closed in `Space3` by local finiteness. -/
theorem isClosed_iUnion_worldlineCylinder {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (ρ : ℝ) :
    IsClosed (⋃ x ∈ S, worldlineCylinder x (v x) ρ) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hzn
  let F : Set Plane := {x ∈ S | (worldlineCylinder x (v x) ρ ∩ Metric.closedBall z 1).Nonempty}
  have hF_fin : F.Finite := finite_inter_worldlineCylinder_closedBall hM hhard hbd ρ z 1
  have hF_closed : IsClosed (⋃ x ∈ F, worldlineCylinder x (v x) ρ) :=
    hF_fin.isClosed_biUnion fun x _ ↦ isClosed_worldlineCylinder x (v x) ρ
  have hz_not_F : z ∉ ⋃ x ∈ F, worldlineCylinder x (v x) ρ := fun hmem ↦ by
    obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp hmem
    exact hzn (Set.mem_iUnion₂.mpr ⟨x, hxF.1, hzx⟩)
  let W : Set Space3 := Metric.ball z 1 ∩ (⋃ x ∈ F, worldlineCylinder x (v x) ρ)ᶜ
  have hW_open : IsOpen W := Metric.isOpen_ball.inter hF_closed.isOpen_compl
  have hzW : z ∈ W := ⟨Metric.mem_ball_self zero_lt_one, hz_not_F⟩
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp hz W hW_open hzW
  obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp hyU
  have hxF : x ∈ F := ⟨hxS, y, hyx, Metric.ball_subset_closedBall hyW.1⟩
  exact hyW.2 (Set.mem_iUnion₂.mpr ⟨x, hxF, hyx⟩)

/-- Closed worldline cylinder packing `⋃ x ∈ S, worldlineCylinder x (v x) ρ` packaged as an element
of `ChabautyCloseds Space3`. -/
def worldlinePacking {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (ρ : ℝ) :
    ChabautyCloseds Space3 :=
  ⟨⟨⋃ x ∈ S, worldlineCylinder x (v x) ρ, isClosed_iUnion_worldlineCylinder hM hhard hbd ρ⟩⟩

@[simp, grind =]
lemma coe_worldlinePacking {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (ρ : ℝ) :
    (worldlinePacking hM hhard hbd ρ : Set Space3) = ⋃ x ∈ S, worldlineCylinder x (v x) ρ := rfl

lemma mem_worldlinePacking_iff {S : Set Plane} {v : Plane → Plane} {M : ℝ} (hM : 0 ≤ M)
    (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (ρ : ℝ) (z : Space3) :
    z ∈ worldlinePacking hM hhard hbd ρ ↔ ∃ x ∈ S, z ∈ worldlineCylinder x (v x) ρ := by
  rw [← SetLike.mem_coe, coe_worldlinePacking]
  simp only [Set.mem_iUnion, exists_prop]

/-- For `0 < ρ ≤ 1 / (2 * √(1 + M ^ 2))`, `worldlinePacking` belongs to `cylinderPackingSet ρ`.
-/
theorem worldlinePacking_mem_cylinderPackingSet {S : Set Plane} {v : Plane → Plane} {M ρ : ℝ}
    (hM : 0 ≤ M) (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M) (hρ₀ : 0 < ρ)
    (hρ : ρ ≤ 1 / (2 * Real.sqrt (1 + M ^ 2))) :
    worldlinePacking hM hhard hbd ρ ∈ cylinderPackingSet ρ := by
  refine ⟨(fun x ↦ worldlineCylinder x (v x) ρ) '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact isCircularCylinder_worldlineCylinder x (v x) ρ
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    exact worldlineCylinder_pairwiseDisjoint_interior hM hhard hbd hρ₀ hρ hx hy hxy
  · rw [coe_worldlinePacking, Set.sUnion_image]

/-- Predicate on `F : ChabautyCloseds Space3` stating that `F` is a union of closed circular
cylinders of radius `ρ` with pairwise disjoint interiors and no two parallel cylinder axes. -/
def IsNonparallelCylinderPacking (ρ : ℝ) (F : ChabautyCloseds Space3) : Prop :=
  ∃ 𝒞 : Set (Set Space3),
    (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
    𝒞.PairwiseDisjoint interior ∧
    𝒞.Pairwise (fun C₁ C₂ ↦ cylinderAxisSubmodule C₁ ≠ cylinderAxisSubmodule C₂) ∧
    (F : Set Space3) = ⋃₀ 𝒞

/-- Definitional unfolding of `IsNonparallelCylinderPacking`. -/
lemma isNonparallelCylinderPacking_def (ρ : ℝ) (F : ChabautyCloseds Space3) :
    IsNonparallelCylinderPacking ρ F =
      (∃ 𝒞 : Set (Set Space3),
        (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
        𝒞.PairwiseDisjoint interior ∧
        𝒞.Pairwise (fun C₁ C₂ ↦ cylinderAxisSubmodule C₁ ≠ cylinderAxisSubmodule C₂) ∧
        (F : Set Space3) = ⋃₀ 𝒞) := rfl

/-- Characterization of `IsNonparallelCylinderPacking`. -/
lemma isNonparallelCylinderPacking_iff {ρ : ℝ} {F : ChabautyCloseds Space3} :
    IsNonparallelCylinderPacking ρ F ↔
      ∃ 𝒞 : Set (Set Space3),
        (∀ C ∈ 𝒞, IsCircularCylinder ρ C) ∧
        𝒞.PairwiseDisjoint interior ∧
        𝒞.Pairwise (fun C₁ C₂ ↦ cylinderAxisSubmodule C₁ ≠ cylinderAxisSubmodule C₂) ∧
        (F : Set Space3) = ⋃₀ 𝒞 := Iff.rfl

/-- Every nonparallel cylinder packing belongs to `cylinderPackingSet ρ`. -/
lemma IsNonparallelCylinderPacking.mem_cylinderPackingSet {ρ : ℝ} {F : ChabautyCloseds Space3}
    (hF : IsNonparallelCylinderPacking ρ F) : F ∈ cylinderPackingSet ρ := by
  obtain ⟨𝒞, hcyl, hdisj, -, hcov⟩ := hF
  exact ⟨𝒞, hcyl, hdisj, hcov⟩

/-- Euclidean isometries preserve `IsNonparallelCylinderPacking ρ`. -/
lemma IsNonparallelCylinderPacking.smul {ρ : ℝ} {F : ChabautyCloseds Space3}
    (hF : IsNonparallelCylinderPacking ρ F) (g : Space3 ≃ᵃⁱ[ℝ] Space3) :
    IsNonparallelCylinderPacking ρ (g • F) := by
  obtain ⟨𝒞, hcyl, hdisj, hnonpar, hcov⟩ := hF
  refine ⟨(fun C ↦ g '' C) '' 𝒞, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩; exact (hcyl C hC).image g
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (congrArg (g '' ·) h)
    dsimp only [Function.onFun]
    rw [← g.coe_toHomeomorph, ← Homeomorph.image_interior, ← Homeomorph.image_interior]
    exact Set.disjoint_left.mpr fun _ ⟨a, ha, ha_eq⟩ ⟨b, hb, hb_eq⟩ ↦
      Set.disjoint_left.mp (hdisj hC₁ hC₂ hne') ha
        (g.toHomeomorph.injective (hb_eq.trans ha_eq.symm) ▸ hb)
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne heq
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (congrArg (g '' ·) h)
    rw [cylinderAxisSubmodule_image, cylinderAxisSubmodule_image] at heq
    have hinj : Function.Injective (Submodule.map g.linear.toLinearMap) :=
      Submodule.map_injective_of_injective g.linear.injective
    exact hnonpar hC₁ hC₂ hne' (hinj heq)
  · rw [coe_smul_chabautyCloseds, hcov, Set.image_sUnion]

/-- Spatial translations preserve `IsNonparallelCylinderPacking ρ`. -/
lemma IsNonparallelCylinderPacking.vadd {ρ : ℝ} {F : ChabautyCloseds Space3}
    (hF : IsNonparallelCylinderPacking ρ F) (a : Space3) :
    IsNonparallelCylinderPacking ρ (a +ᵥ F) := by
  rw [← constVAdd_smul_eq_vadd]; exact hF.smul _

/-- When `v` is injective on `S` and `0 < ρ ≤ 1 / (2 * √(1 + M ^ 2))`, `worldlinePacking` is a
nonparallel cylinder packing. -/
theorem worldlinePacking_isNonparallelCylinderPacking {S : Set Plane} {v : Plane → Plane}
    {M ρ : ℝ} (hM : 0 ≤ M) (hhard : SatisfiesHardCore S v) (hbd : ∀ x ∈ S, ‖v x‖ ≤ M)
    (hinj : S.InjOn v) (hρ₀ : 0 < ρ) (hρ : ρ ≤ 1 / (2 * Real.sqrt (1 + M ^ 2))) :
    IsNonparallelCylinderPacking ρ (worldlinePacking hM hhard hbd ρ) := by
  refine ⟨(fun x ↦ worldlineCylinder x (v x) ρ) '' S, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact isCircularCylinder_worldlineCylinder x (v x) ρ
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    exact worldlineCylinder_pairwiseDisjoint_interior hM hhard hbd hρ₀ hρ hx hy hxy
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    exact worldlineCylinder_pairwise_nonparallel hinj hρ₀.le hx hy hxy
  · rw [coe_worldlinePacking, Set.sUnion_image]

/-- Characterization of `(F : Set Space3).Nonempty` as `F ≠ ⊥`. -/
lemma coe_nonempty_iff_ne_bot {F : ChabautyCloseds Space3} :
    (F : Set Space3).Nonempty ↔ F ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ne_eq, ← ChabautyCloseds.coe_bot (Y := Space3),
    SetLike.coe_set_eq]

/-- Every element of a nontrivial translation-minimal closed invariant subset `K` of
`ChabautyCloseds Space3` is nonempty (`F ≠ ⊥`). -/
theorem not_bot_mem_of_isMinimalSet_ne_singleton_bot {K : Set (ChabautyCloseds Space3)}
    (hK : AddAction.IsMinimalSet Space3 K) (hne : K ≠ {⊥}) :
    ⊥ ∉ K ∧ ∀ F ∈ K, (F : Set Space3).Nonempty := by
  have hdisj : Disjoint K {⊥} :=
    (hK.eq_or_disjoint isMinimalSet_singleton_bot_translation).resolve_left hne
  have hnot : ⊥ ∉ K := fun h ↦ Set.disjoint_right.mp hdisj rfl h
  exact ⟨hnot, fun F hFK ↦ coe_nonempty_iff_ne_bot.mpr fun hbot ↦ hnot (hbot ▸ hFK)⟩

/-- Every element of a nontrivial isometry-minimal closed invariant subset `K` of
`ChabautyCloseds Space3` is nonempty (`F ≠ ⊥`). -/
theorem not_bot_mem_of_isMinimalSet_ne_singleton_bot_isometry {K : Set (ChabautyCloseds Space3)}
    (hK : MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K) (hne : K ≠ {⊥}) :
    ⊥ ∉ K ∧ ∀ F ∈ K, (F : Set Space3).Nonempty := by
  have hdisj : Disjoint K {⊥} :=
    (hK.eq_or_disjoint isMinimalSet_singleton_bot_isometry).resolve_left hne
  have hnot : ⊥ ∉ K := fun h ↦ Set.disjoint_right.mp hdisj rfl h
  exact ⟨hnot, fun F hFK ↦ coe_nonempty_iff_ne_bot.mpr fun hbot ↦ hnot (hbot ▸ hFK)⟩

/-- **Open problem (topological cylinder version, translation action)**: existence of a nontrivial
minimal closed translation-invariant subset `K ⊆ cylSpace ρ` all of whose nonempty elements are
packings by circular cylinders of radius `ρ` with no two cylinder axes parallel. -/
def OpenProblemTopologicalCylinder (ρ : ℝ) : Prop :=
  ∃ K ⊆ cylSpace ρ,
    AddAction.IsMinimalSet Space3 K ∧
    K ≠ {⊥} ∧
    ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F

/-- Definitional unfolding of `OpenProblemTopologicalCylinder`. -/
lemma openProblemTopologicalCylinder_def (ρ : ℝ) :
    OpenProblemTopologicalCylinder ρ =
      (∃ K ⊆ cylSpace ρ,
        AddAction.IsMinimalSet Space3 K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F) := rfl

/-- Characterization of `OpenProblemTopologicalCylinder`. -/
lemma openProblemTopologicalCylinder_iff {ρ : ℝ} :
    OpenProblemTopologicalCylinder ρ ↔
      ∃ K ⊆ cylSpace ρ,
        AddAction.IsMinimalSet Space3 K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F := Iff.rfl

/-- Equivalent formulation dropping `(F : Set Space3).Nonempty →`, since every element of `K ≠ {⊥}`
is automatically nonempty. -/
theorem openProblemTopologicalCylinder_iff_forall {ρ : ℝ} :
    OpenProblemTopologicalCylinder ρ ↔
      ∃ K ⊆ cylSpace ρ,
        AddAction.IsMinimalSet Space3 K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, IsNonparallelCylinderPacking ρ F := by
  constructor
  · rintro ⟨K, hKc, hKmin, hKne, hpack⟩
    exact ⟨K, hKc, hKmin, hKne, fun F hFK ↦
      hpack F hFK ((not_bot_mem_of_isMinimalSet_ne_singleton_bot hKmin hKne).2 F hFK)⟩
  · rintro ⟨K, hKc, hKmin, hKne, hpack⟩
    exact ⟨K, hKc, hKmin, hKne, fun F hFK _ ↦ hpack F hFK⟩

/-- **Open problem (topological cylinder version, full Euclidean isometry action)**: existence of a
nontrivial minimal closed isometry-invariant subset `K ⊆ cylSpace ρ` all of whose nonempty elements
are packings by circular cylinders of radius `ρ` with no two cylinder axes parallel. -/
def OpenProblemTopologicalCylinderIsometry (ρ : ℝ) : Prop :=
  ∃ K ⊆ cylSpace ρ,
    MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K ∧
    K ≠ {⊥} ∧
    ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F

/-- Definitional unfolding of `OpenProblemTopologicalCylinderIsometry`. -/
lemma openProblemTopologicalCylinderIsometry_def (ρ : ℝ) :
    OpenProblemTopologicalCylinderIsometry ρ =
      (∃ K ⊆ cylSpace ρ,
        MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F) := rfl

/-- Characterization of `OpenProblemTopologicalCylinderIsometry`. -/
lemma openProblemTopologicalCylinderIsometry_iff {ρ : ℝ} :
    OpenProblemTopologicalCylinderIsometry ρ ↔
      ∃ K ⊆ cylSpace ρ,
        MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, (F : Set Space3).Nonempty → IsNonparallelCylinderPacking ρ F := Iff.rfl

/-- Equivalent formulation dropping `(F : Set Space3).Nonempty →` for the Euclidean isometry action.
-/
theorem openProblemTopologicalCylinderIsometry_iff_forall {ρ : ℝ} :
    OpenProblemTopologicalCylinderIsometry ρ ↔
      ∃ K ⊆ cylSpace ρ,
        MulAction.IsMinimalSet (Space3 ≃ᵃⁱ[ℝ] Space3) K ∧
        K ≠ {⊥} ∧
        ∀ F ∈ K, IsNonparallelCylinderPacking ρ F := by
  constructor
  · rintro ⟨K, hKc, hKmin, hKne, hpack⟩
    exact ⟨K, hKc, hKmin, hKne, fun F hFK ↦
      hpack F hFK ((not_bot_mem_of_isMinimalSet_ne_singleton_bot_isometry hKmin hKne).2 F hFK)⟩
  · rintro ⟨K, hKc, hKmin, hKne, hpack⟩
    exact ⟨K, hKc, hKmin, hKne, fun F hFK _ ↦ hpack F hFK⟩

end ChabautyCylinderSpace

/-! ### Section 2 Bridge: Non-Vacuity Witness from the Integer-Lattice Billiard -/

section LatticeCylinderBridge

/-- Joint non-vacuity bridge connecting the Section 1b cylinder-packing construction with the
Section 2 Galilean-shifted integer-lattice billiard solution `(intLatticeSet, explicitShiftedVel)`:
there exist `0 < m ≤ M`, `0 < ρ`, and a nonempty `F ∈ cylinderPackingSet ρ` (hence `F ∈ cylSpace ρ`
and `F ≠ ⊥`) that is a nonparallel cylinder packing whose cylinder axes form angles in
`[arctan m, arctan M]` with `stdBasis3 2`. -/
theorem exists_nonempty_nonparallel_worldlinePacking_intLattice :
    ∃ (m M ρ : ℝ) (F : ChabautyCloseds Space3),
      0 < m ∧ m ≤ M ∧ 0 < ρ ∧
      F ∈ cylinderPackingSet ρ ∧
      F ∈ cylSpace ρ ∧
      (F : Set Space3).Nonempty ∧
      F ≠ ⊥ ∧
      IsNonparallelCylinderPacking ρ F ∧
      (∀ x ∈ intLatticeSet,
        InnerProductGeometry.angle (spaceTimeDir (explicitShiftedVel x)) (stdBasis3 2) ∈
          Set.Icc (Real.arctan m) (Real.arctan M)) := by
  obtain ⟨hm_pos, hm_le_M, hinj, hbounds, hhard, _⟩ := corollary_lattice_billiards_shifted
  let m : ℝ := 4 - Real.pi / Real.sqrt 2
  let M : ℝ := 4 + Real.pi / Real.sqrt 2
  have hM_nonneg : 0 ≤ M := hm_pos.le.trans hm_le_M
  have hhard' : SatisfiesHardCore intLatticeSet explicitShiftedVel := fun t x hx y hy hxy ↦
    hhard t x hx y hy hxy
  have hle : ∀ x ∈ intLatticeSet, ‖explicitShiftedVel x‖ ≤ M := fun x hx ↦ (hbounds x hx).2
  have hm : ∀ x ∈ intLatticeSet, m ≤ ‖explicitShiftedVel x‖ := fun x hx ↦ (hbounds x hx).1
  let ρ : ℝ := 1 / (2 * Real.sqrt (1 + M ^ 2))
  have hρ_pos : 0 < ρ := by positivity
  let F : ChabautyCloseds Space3 := worldlinePacking hM_nonneg hhard' hle ρ
  have hF_pack : F ∈ cylinderPackingSet ρ :=
    worldlinePacking_mem_cylinderPackingSet hM_nonneg hhard' hle hρ_pos le_rfl
  have hF_nonpar : IsNonparallelCylinderPacking ρ F :=
    worldlinePacking_isNonparallelCylinderPacking hM_nonneg hhard' hle hinj hρ_pos le_rfl
  have hF_ne : (F : Set Space3).Nonempty := by
    let x₀ : Plane := intLatticePt (0, 0)
    have hx₀ : x₀ ∈ intLatticeSet := mem_intLatticeSet_iff.mpr ⟨(0, 0), rfl⟩
    refine ⟨spaceTimePt x₀ 0, (mem_worldlinePacking_iff hM_nonneg hhard' hle ρ _).mpr ⟨x₀, hx₀, ?_⟩⟩
    rw [mem_worldlineCylinder_iff, Metric.infDist_zero_of_mem (mem_worldline_iff.mpr ⟨0, by simp⟩)]
    exact hρ_pos.le
  have hangles := (worldline_cylinder_lemma hM_nonneg hhard' hle).2.2.2 m hm
  exact ⟨m, M, ρ, F, hm_pos, hm_le_M, hρ_pos, hF_pack, subset_closure hF_pack, hF_ne,
    coe_nonempty_iff_ne_bot.mp hF_ne, hF_nonpar, hangles⟩

end LatticeCylinderBridge

end Papers.arxiv_2605_23575
