module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander G. Huisman, "The moment of inertia
   tensor of an oloid", arXiv:2603.15145, https://arxiv.org/abs/2603.15145. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Geometric Definition and Symmetry Properties of the Oloid

This module defines the unit oloid and radius-$r$ oloid in $\mathbb{R}^3$ as the convex hull of
two circles of radius $r$ in perpendicular planes, each passing through the center of the other,
and connects the oloid mass/volume, center of mass, and $3 \times 3$ moment of inertia tensor
directly to `Dynamics.setMass`, `Dynamics.setCOM`, and `Dynamics.setInertiaTensor`. We establish
compactness, measurability, reflection symmetries, zero center of mass, vanishing of all
off-diagonal inertia components, equality $I_{yy} = I_{zz}$, and the $r^3 / r^5$ scaling laws.

## Main declarations

* `Papers.arxiv_2603_15145.circle₁`, `Papers.arxiv_2603_15145.circle₂`,
  `Papers.arxiv_2603_15145.center₁`, `Papers.arxiv_2603_15145.center₂`: the two unit circles
  in the $xy$- and $xz$-planes centered at $(-1/2, 0, 0)$ and $(1/2, 0, 0)$.
* `Papers.arxiv_2603_15145.unitOloid`, `Papers.arxiv_2603_15145.oloid`: the unit oloid and
  general radius-$r$ oloid as convex hulls.
* `Papers.arxiv_2603_15145.unitOloidVolume`, `Papers.arxiv_2603_15145.oloidVolume`: 3D
  volume of the unit and radius-$r$ oloids via `Dynamics.setMass 1`.
* `Papers.arxiv_2603_15145.unitOloidInertia`: moment of inertia tensor
  `Dynamics.setInertiaTensor 1 unitOloid`.
* `Papers.arxiv_2603_15145.unitOloid_center_of_mass`,
  `Papers.arxiv_2603_15145.unitOloid_setCOM_zero`: center of mass at the origin via
  `Dynamics.setCOM`.
* `Papers.arxiv_2603_15145.unitOloidInertia_isSymm`,
  `Papers.arxiv_2603_15145.unitOloidInertia_offDiag_zero`,
  `Papers.arxiv_2603_15145.unitOloidInertia_zz_eq_yy`,
  `Papers.arxiv_2603_15145.unitOloidInertia_eq_diagonal`: diagonalization of the inertia tensor
  from reflection symmetries.
* `Papers.arxiv_2603_15145.oloidVolume_eq_rpow_three`,
  `Papers.arxiv_2603_15145.oloidInertia_eq_rpow_five`: $r^3$ and $r^5$ scaling of the volume and
  moment of inertia tensor for an oloid of radius $r > 0$.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\label{fig:OloidGeom}`, lines 22--35): definition of `unitOloid` as the convex
    hull of `circle₁` and `circle₂`, with origin at the midpoint of the two centers.
  - Section 1 (lines 58--80): `unitOloidInertia`, `unitOloid_setCOM_zero`, symmetry vanishing of
    $I_{xy}, I_{yx}, I_{xz}, I_{zx}, I_{yz}, I_{zy}$, and $I_{yy} = I_{zz}$.
  - Section 1 (lines 130--133): radius-$r$ scaling `oloidInertia_eq_rpow_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open MeasureTheory Set
open scoped Matrix

/-- First unit circle in the $xy$-plane ($z = 0$), centered at $(-1/2, 0, 0)$ and passing
through the center $(1/2, 0, 0)$ of the second circle. -/
def circle₁ : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}

/-- Second unit circle in the $xz$-plane ($y = 0$), centered at $(1/2, 0, 0)$ and passing
through the center $(-1/2, 0, 0)$ of the first circle. -/
def circle₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0}

/-- The unit oloid in $\mathbb{R}^3$, defined as the convex hull of the two perpendicular unit
circles `circle₁` and `circle₂`. -/
def unitOloid : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (circle₁ ∪ circle₂)

/-- First circle of radius $r$ in the $xy$-plane centered at $(-r/2, 0, 0)$. -/
def circle₁Radius (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 + r / 2) ^ 2 + p 1 ^ 2 = r ^ 2 ∧ p 2 = 0}

/-- Second circle of radius $r$ in the $xz$-plane centered at $(r/2, 0, 0)$. -/
def circle₂Radius (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 - r / 2) ^ 2 + p 2 ^ 2 = r ^ 2 ∧ p 1 = 0}

/-- The oloid of radius $r$, defined as the convex hull of the two perpendicular circles of
radius $r$ each passing through the center of the other. -/
def oloid (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (circle₁Radius r ∪ circle₂Radius r)

@[simp]
theorem mem_circle₁_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ circle₁ ↔ (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0 := by
  unfold circle₁; rfl

@[simp]
theorem mem_circle₂_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ circle₂ ↔ (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0 := by
  unfold circle₂; rfl

theorem unitOloid_def : unitOloid = convexHull ℝ (circle₁ ∪ circle₂) := by
  unfold unitOloid; rfl

@[simp]
theorem mem_circle₁Radius_iff (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ circle₁Radius r ↔ (p 0 + r / 2) ^ 2 + p 1 ^ 2 = r ^ 2 ∧ p 2 = 0 := by
  unfold circle₁Radius; rfl

@[simp]
theorem mem_circle₂Radius_iff (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ circle₂Radius r ↔ (p 0 - r / 2) ^ 2 + p 2 ^ 2 = r ^ 2 ∧ p 1 = 0 := by
  unfold circle₂Radius; rfl

theorem oloid_def (r : ℝ) : oloid r = convexHull ℝ (circle₁Radius r ∪ circle₂Radius r) := by
  unfold oloid; rfl

/-- Helper constructing a point in `EuclideanSpace ℝ (Fin 3)` from Cartesian coordinates. -/
@[expose] noncomputable def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp]
theorem mkVec3_apply_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl

@[simp]
theorem mkVec3_apply_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl

@[simp]
theorem mkVec3_apply_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

theorem mkVec3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (h : mkVec3 x₁ y₁ z₁ = mkVec3 x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h,
   congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) h,
   congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h⟩

/-- Center $(-1/2, 0, 0)$ of the first unit circle `circle₁`. -/
noncomputable def center₁ : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (-1 / 2) 0 0

/-- Center $(1/2, 0, 0)$ of the second unit circle `circle₂`. -/
noncomputable def center₂ : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (1 / 2) 0 0

theorem center₁_def : center₁ = mkVec3 (-1 / 2) 0 0 := by
  unfold center₁; rfl

theorem center₂_def : center₂ = mkVec3 (1 / 2) 0 0 := by
  unfold center₂; rfl

theorem norm_center₁ : ‖center₁‖ = 1 / 2 := by
  rw [center₁_def, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  norm_num

theorem norm_center₂ : ‖center₂‖ = 1 / 2 := by
  rw [center₂_def, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem center₁_mem_circle₂ : center₁ ∈ circle₂ := by
  rw [mem_circle₂_iff, center₁_def]
  simp
  norm_num

theorem center₂_mem_circle₁ : center₂ ∈ circle₁ := by
  rw [mem_circle₁_iff, center₂_def]
  simp
  norm_num

theorem circle₁_perp_circle₂ :
    inner ℝ (mkVec3 0 0 1) (mkVec3 0 1 0) = (0 : ℝ) ∧
      (∀ p ∈ circle₁, inner ℝ p (mkVec3 0 0 1) = (0 : ℝ)) ∧
      (∀ p ∈ circle₂, inner ℝ p (mkVec3 0 1 0) = (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  · intro p hp
    rw [mem_circle₁_iff] at hp
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, hp.2]
  · intro p hp
    rw [mem_circle₂_iff] at hp
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, hp.2]

theorem circle₁_subset_unitOloid : circle₁ ⊆ unitOloid :=
  Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)

theorem circle₂_subset_unitOloid : circle₂ ⊆ unitOloid :=
  Set.Subset.trans Set.subset_union_right (subset_convexHull ℝ _)

theorem convex_unitOloid : Convex ℝ unitOloid :=
  convex_convexHull ℝ _

theorem unitOloid_nonempty : unitOloid.Nonempty := by
  refine ⟨mkVec3 (1 / 2) 0 0, circle₁_subset_unitOloid ?_⟩
  simp [circle₁]
  norm_num

theorem circle₁_subset_closedBall : circle₁ ⊆ Metric.closedBall 0 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rcases hp with ⟨h1, h2⟩
  have hp0 : (p 0 + 1 / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
  have habs0 : |p 0 + 1 / 2| ≤ 1 := by nlinarith [sq_abs (p 0 + 1 / 2)]
  have hb0 : -3 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 := by
    rcases abs_le.mp habs0 with ⟨ha, hb⟩
    constructor <;> linarith
  have hsq : ‖p‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p 0)]
  nlinarith [norm_nonneg p]

theorem circle₂_subset_closedBall : circle₂ ⊆ Metric.closedBall 0 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rcases hp with ⟨h1, h2⟩
  have hp0 : (p 0 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2)]
  have habs0 : |p 0 - 1 / 2| ≤ 1 := by nlinarith [sq_abs (p 0 - 1 / 2)]
  have hb0 : -1 / 2 ≤ p 0 ∧ p 0 ≤ 3 / 2 := by
    rcases abs_le.mp habs0 with ⟨ha, hb⟩
    constructor <;> linarith
  have hsq : ‖p‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p 0)]
  nlinarith [norm_nonneg p]

theorem isClosed_circle₁ : IsClosed circle₁ := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

theorem isClosed_circle₂ : IsClosed circle₂ := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | (p 0 - 1 / 2) ^ 2 + p 2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

theorem isCompact_circle₁ : IsCompact circle₁ :=
  (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset
    isClosed_circle₁ circle₁_subset_closedBall

theorem isCompact_circle₂ : IsCompact circle₂ :=
  (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset
    isClosed_circle₂ circle₂_subset_closedBall

theorem isCompact_unitOloid : IsCompact unitOloid :=
  (isCompact_circle₁.union isCompact_circle₂).convexHull

theorem measurableSet_unitOloid : MeasurableSet unitOloid :=
  isCompact_unitOloid.measurableSet

theorem unitOloid_subset_closedBall : unitOloid ⊆ Metric.closedBall 0 2 :=
  convexHull_min
    (Set.union_subset circle₁_subset_closedBall circle₂_subset_closedBall)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)

theorem circle₁Radius_eq_smul {r : ℝ} (hr : r ≠ 0) :
    circle₁Radius r = (r • ·) '' circle₁ := by
  ext p
  simp only [circle₁Radius, circle₁, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨r⁻¹ • p, ⟨?_, ?_⟩, smul_inv_smul₀ hr p⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hmul : ((r⁻¹ * p 0 + 1 / 2) ^ 2 + (r⁻¹ * p 1) ^ 2) * r ^ 2 =
          (p 0 + r / 2) ^ 2 + p 1 ^ 2 := by
        field_simp
      rw [← mul_left_inj' (pow_ne_zero 2 hr), hmul, h1, one_mul]
    · simp [h2]
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul, h2, mul_zero, and_true]
    calc
      (r * q 0 + r / 2) ^ 2 + (r * q 1) ^ 2
        = r ^ 2 * ((q 0 + 1 / 2) ^ 2 + q 1 ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [h1]
      _ = r ^ 2 := mul_one _

theorem circle₂Radius_eq_smul {r : ℝ} (hr : r ≠ 0) :
    circle₂Radius r = (r • ·) '' circle₂ := by
  ext p
  simp only [circle₂Radius, circle₂, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨r⁻¹ • p, ⟨?_, ?_⟩, smul_inv_smul₀ hr p⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hmul : ((r⁻¹ * p 0 - 1 / 2) ^ 2 + (r⁻¹ * p 2) ^ 2) * r ^ 2 =
          (p 0 - r / 2) ^ 2 + p 2 ^ 2 := by
        field_simp
      rw [← mul_left_inj' (pow_ne_zero 2 hr), hmul, h1, one_mul]
    · simp [h2]
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul, h2, mul_zero, and_true]
    calc
      (r * q 0 - r / 2) ^ 2 + (r * q 2) ^ 2
        = r ^ 2 * ((q 0 - 1 / 2) ^ 2 + q 2 ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [h1]
      _ = r ^ 2 := mul_one _

theorem oloid_eq_smul_unitOloid {r : ℝ} (hr : r ≠ 0) :
    oloid r = (r • ·) '' unitOloid := by
  unfold oloid unitOloid
  rw [circle₁Radius_eq_smul hr, circle₂Radius_eq_smul hr, ← Set.image_union]
  exact ((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 3)) r).image_convexHull _).symm

/-! ### Reflection symmetries of the unit oloid -/

/-- Orthogonal reflection $(x, y, z) \mapsto (x, -y, z)$ across the $xz$-plane. -/
noncomputable def reflectY : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := mkVec3 (p 0) (-p 1) (p 2)
  invFun p := mkVec3 (p 0) (-p 1) (p 2)
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem reflectY_apply (p : EuclideanSpace ℝ (Fin 3)) :
    reflectY p = mkVec3 (p 0) (-p 1) (p 2) := by
  unfold reflectY; rfl

@[simp]
theorem reflectY_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : reflectY p 0 = p 0 := by
  simp [reflectY_apply]

@[simp]
theorem reflectY_apply_one (p : EuclideanSpace ℝ (Fin 3)) : reflectY p 1 = -p 1 := by
  simp [reflectY_apply]

@[simp]
theorem reflectY_apply_two (p : EuclideanSpace ℝ (Fin 3)) : reflectY p 2 = p 2 := by
  simp [reflectY_apply]

/-- Orthogonal reflection $(x, y, z) \mapsto (x, y, -z)$ across the $xy$-plane. -/
noncomputable def reflectZ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := mkVec3 (p 0) (p 1) (-p 2)
  invFun p := mkVec3 (p 0) (p 1) (-p 2)
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem reflectZ_apply (p : EuclideanSpace ℝ (Fin 3)) :
    reflectZ p = mkVec3 (p 0) (p 1) (-p 2) := by
  unfold reflectZ; rfl

@[simp]
theorem reflectZ_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : reflectZ p 0 = p 0 := by
  simp [reflectZ_apply]

@[simp]
theorem reflectZ_apply_one (p : EuclideanSpace ℝ (Fin 3)) : reflectZ p 1 = p 1 := by
  simp [reflectZ_apply]

@[simp]
theorem reflectZ_apply_two (p : EuclideanSpace ℝ (Fin 3)) : reflectZ p 2 = -p 2 := by
  simp [reflectZ_apply]

/-- Orthogonal isometry $(x, y, z) \mapsto (-x, z, y)$ exchanging the two generating circles. -/
noncomputable def swapCirclesIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := mkVec3 (-p 0) (p 2) (p 1)
  invFun p := mkVec3 (-p 0) (p 2) (p 1)
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    ring

theorem swapCirclesIso_apply (p : EuclideanSpace ℝ (Fin 3)) :
    swapCirclesIso p = mkVec3 (-p 0) (p 2) (p 1) := by
  unfold swapCirclesIso; rfl

@[simp]
theorem swapCirclesIso_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : swapCirclesIso p 0 = -p 0 := by
  simp [swapCirclesIso_apply]

@[simp]
theorem swapCirclesIso_apply_one (p : EuclideanSpace ℝ (Fin 3)) : swapCirclesIso p 1 = p 2 := by
  simp [swapCirclesIso_apply]

@[simp]
theorem swapCirclesIso_apply_two (p : EuclideanSpace ℝ (Fin 3)) : swapCirclesIso p 2 = p 1 := by
  simp [swapCirclesIso_apply]

theorem image_reflectY_unitOloid : reflectY '' unitOloid = unitOloid := by
  have h1 : reflectY '' circle₁ = circle₁ := by
    ext p
    simp only [reflectY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₁, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, neg_sq, hq2, and_true]
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (p 0) (-p 1) (p 2), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_one, neg_sq]
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  have h2 : reflectY '' circle₂ = circle₂ := by
    ext p
    simp only [reflectY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₂, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, hq2, neg_zero, and_true]
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (p 0) (-p 1) (p 2), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_two]
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  unfold unitOloid
  have himg := reflectY.toLinearIsometry.toLinearMap.image_convexHull (circle₁ ∪ circle₂)
  change reflectY '' convexHull ℝ (circle₁ ∪ circle₂) =
      convexHull ℝ (reflectY '' (circle₁ ∪ circle₂)) at himg
  rw [himg, Set.image_union, h1, h2]

theorem image_reflectZ_unitOloid : reflectZ '' unitOloid = unitOloid := by
  have h1 : reflectZ '' circle₁ = circle₁ := by
    ext p
    simp only [reflectZ, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₁, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, hq2, neg_zero, and_true]
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (p 0) (p 1) (-p 2), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_one]
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  have h2 : reflectZ '' circle₂ = circle₂ := by
    ext p
    simp only [reflectZ, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₂, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, neg_sq, hq2, and_true]
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (p 0) (p 1) (-p 2), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_two, neg_sq]
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  unfold unitOloid
  have himg := reflectZ.toLinearIsometry.toLinearMap.image_convexHull (circle₁ ∪ circle₂)
  change reflectZ '' convexHull ℝ (circle₁ ∪ circle₂) =
      convexHull ℝ (reflectZ '' (circle₁ ∪ circle₂)) at himg
  rw [himg, Set.image_union, h1, h2]

theorem image_swapCirclesIso_unitOloid : swapCirclesIso '' unitOloid = unitOloid := by
  have h1 : swapCirclesIso '' circle₁ = circle₂ := by
    ext p
    simp only [swapCirclesIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₁, circle₂, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, hq2, and_true]
      have hsq : (-q 0 - 1 / 2) ^ 2 = (q 0 + 1 / 2) ^ 2 := by ring
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (-p 0) (p 2) (p 1), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_one]
        have hsq : (-p 0 + 1 / 2) ^ 2 = (p 0 - 1 / 2) ^ 2 := by ring
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  have h2 : swapCirclesIso '' circle₂ = circle₁ := by
    ext p
    simp only [swapCirclesIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, circle₁, circle₂, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, hq2, and_true]
      have hsq : (-q 0 + 1 / 2) ^ 2 = (q 0 - 1 / 2) ^ 2 := by ring
      linarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨mkVec3 (-p 0) (p 2) (p 1), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkVec3_apply_zero, mkVec3_apply_two]
        have hsq : (-p 0 - 1 / 2) ^ 2 = (p 0 + 1 / 2) ^ 2 := by ring
        linarith
      · simp [hp2]
      · ext i
        fin_cases i <;> simp
  unfold unitOloid
  have himg := swapCirclesIso.toLinearIsometry.toLinearMap.image_convexHull (circle₁ ∪ circle₂)
  change swapCirclesIso '' convexHull ℝ (circle₁ ∪ circle₂) =
      convexHull ℝ (swapCirclesIso '' (circle₁ ∪ circle₂)) at himg
  rw [himg, Set.image_union, h1, h2, Set.union_comm]

/-! ### Volume and moment of inertia tensor -/

/-- The 3D volume of the unit oloid, expressed via `Dynamics.setMass 1 unitOloid`. -/
noncomputable def unitOloidVolume : ℝ :=
  Dynamics.setMass 1 unitOloid

theorem unitOloidVolume_eq_setMass :
    unitOloidVolume = Dynamics.setMass 1 unitOloid := by
  unfold unitOloidVolume; rfl

theorem unitOloidVolume_def : unitOloidVolume = ∫ _p in unitOloid, (1 : ℝ) := by
  rw [unitOloidVolume_eq_setMass, Dynamics.setMass_def, one_mul, setIntegral_const, smul_eq_mul,
    mul_one]

/-- The moment of inertia tensor of the unit oloid with uniform unit density ($\rho = 1$), defined
via `Dynamics.setInertiaTensor`. -/
noncomputable def unitOloidInertia : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.setInertiaTensor 1 unitOloid

theorem unitOloidInertia_def :
    unitOloidInertia = Dynamics.setInertiaTensor 1 unitOloid := by
  unfold unitOloidInertia; rfl

theorem unitOloidInertia_apply (i j : Fin 3) :
    unitOloidInertia i j =
      ∫ p in unitOloid, (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (if i = j then 1 else 0) - p i * p j := by
  rw [unitOloidInertia_def, Dynamics.setInertiaTensor_apply, one_mul]
  refine setIntegral_congr_fun measurableSet_unitOloid fun p _ ↦ ?_
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  split_ifs <;> ring

theorem unitOloidInertia_isSymm : unitOloidInertia.IsSymm :=
  Dynamics.setInertiaTensor_transpose 1 unitOloid

private lemma setIntegral_unitOloid_comp_isometry
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (he : e '' unitOloid = unitOloid) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ p in unitOloid, f (e p) = ∫ p in unitOloid, f p := by
  have hmp : MeasurePreserving e volume volume :=
    e.measurePreserving
  calc
    ∫ p in unitOloid, f (e p)
      = ∫ p in e ⁻¹' (e '' unitOloid), f (e p) := by
        rw [Set.preimage_image_eq unitOloid e.injective]
    _ = ∫ p in e '' unitOloid, f p :=
        hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f (e '' unitOloid)
    _ = ∫ p in unitOloid, f p := by rw [he]

/-- The center of mass of the unit oloid lies at the origin $(0, 0, 0)$. -/
theorem unitOloid_center_of_mass (i : Fin 3) :
    ∫ p in unitOloid, p i = 0 := by
  fin_cases i
  · simp only [Fin.zero_eta]
    have h := setIntegral_unitOloid_comp_isometry swapCirclesIso image_swapCirclesIso_unitOloid
      (fun p ↦ p 0)
    simp only [swapCirclesIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, mkVec3_apply_zero, integral_neg] at h
    linarith
  · simp only [Fin.mk_one]
    have h := setIntegral_unitOloid_comp_isometry reflectY image_reflectY_unitOloid
      (fun p ↦ p 1)
    simp only [reflectY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, mkVec3_apply_one, integral_neg] at h
    linarith
  · simp only [Fin.reduceFinMk]
    have h := setIntegral_unitOloid_comp_isometry reflectZ image_reflectZ_unitOloid
      (fun p ↦ p 2)
    simp only [reflectZ, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, mkVec3_apply_two, integral_neg] at h
    linarith

/-- Vector-valued first moment $\iiint_{\mathrm{unitOloid}} p\,\mathrm{d}V = 0$. -/
theorem integral_id_unitOloid_eq_zero : (∫ p in unitOloid, p) = 0 := by
  have hInt : IntegrableOn id unitOloid :=
    continuousOn_id.integrableOn_compact isCompact_unitOloid
  ext i
  have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm hInt
  simpa [EuclideanSpace.proj, unitOloid_center_of_mass i] using hproj.symm

/-- The canonical rigid-body center of mass `Dynamics.setCOM unitOloid` is the origin. -/
theorem unitOloid_setCOM_zero : Dynamics.setCOM unitOloid = 0 := by
  rw [Dynamics.setCOM_def, integral_id_unitOloid_eq_zero, smul_zero]

theorem unitOloidInertia_01_zero : unitOloidInertia 0 1 = 0 := by
  rw [unitOloidInertia_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, mul_zero, zero_sub]
  have h := setIntegral_unitOloid_comp_isometry reflectY image_reflectY_unitOloid
    (fun p ↦ -(p 0 * p 1))
  simp only [reflectY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, mkVec3_apply_zero, mkVec3_apply_one, mul_neg, neg_neg] at h
  rw [integral_neg] at h ⊢
  linarith

theorem unitOloidInertia_10_zero : unitOloidInertia 1 0 = 0 := by
  have h : unitOloidInertiaᵀ 1 0 = unitOloidInertia 1 0 :=
    congr_fun (congr_fun unitOloidInertia_isSymm 1) 0
  rw [Matrix.transpose_apply] at h
  rw [← h, unitOloidInertia_01_zero]

theorem unitOloidInertia_02_zero : unitOloidInertia 0 2 = 0 := by
  rw [unitOloidInertia_apply]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [h02, ↓reduceIte, mul_zero, zero_sub]
  have h := setIntegral_unitOloid_comp_isometry reflectZ image_reflectZ_unitOloid
    (fun p ↦ -(p 0 * p 2))
  simp only [reflectZ, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, mkVec3_apply_zero, mkVec3_apply_two, mul_neg, neg_neg] at h
  rw [integral_neg] at h ⊢
  linarith

theorem unitOloidInertia_20_zero : unitOloidInertia 2 0 = 0 := by
  have h : unitOloidInertiaᵀ 2 0 = unitOloidInertia 2 0 :=
    congr_fun (congr_fun unitOloidInertia_isSymm 2) 0
  rw [Matrix.transpose_apply] at h
  rw [← h, unitOloidInertia_02_zero]

theorem unitOloidInertia_12_zero : unitOloidInertia 1 2 = 0 := by
  rw [unitOloidInertia_apply]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [h12, ↓reduceIte, mul_zero, zero_sub]
  have h := setIntegral_unitOloid_comp_isometry reflectZ image_reflectZ_unitOloid
    (fun p ↦ -(p 1 * p 2))
  simp only [reflectZ, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, mkVec3_apply_one, mkVec3_apply_two, mul_neg, neg_neg] at h
  rw [integral_neg] at h ⊢
  linarith

theorem unitOloidInertia_21_zero : unitOloidInertia 2 1 = 0 := by
  have h : unitOloidInertiaᵀ 2 1 = unitOloidInertia 2 1 :=
    congr_fun (congr_fun unitOloidInertia_isSymm 2) 1
  rw [Matrix.transpose_apply] at h
  rw [← h, unitOloidInertia_12_zero]

theorem unitOloidInertia_xx_eq_integral :
    unitOloidInertia 0 0 = ∫ p in unitOloid, (p 1 ^ 2 + p 2 ^ 2) := by
  rw [unitOloidInertia_apply]
  simp only [↓reduceIte, mul_one]
  congr 1
  funext p
  ring

theorem unitOloidInertia_yy_eq_integral :
    unitOloidInertia 1 1 = ∫ p in unitOloid, (p 0 ^ 2 + p 2 ^ 2) := by
  rw [unitOloidInertia_apply]
  simp only [↓reduceIte, mul_one]
  congr 1
  funext p
  ring

theorem unitOloidInertia_zz_eq_integral :
    unitOloidInertia 2 2 = ∫ p in unitOloid, (p 0 ^ 2 + p 1 ^ 2) := by
  rw [unitOloidInertia_apply]
  simp only [↓reduceIte, mul_one]
  congr 1
  funext p
  ring

theorem unitOloidInertia_zz_eq_yy : unitOloidInertia 2 2 = unitOloidInertia 1 1 := by
  rw [unitOloidInertia_zz_eq_integral, unitOloidInertia_yy_eq_integral]
  have h := setIntegral_unitOloid_comp_isometry swapCirclesIso image_swapCirclesIso_unitOloid
    (fun p ↦ p 0 ^ 2 + p 2 ^ 2)
  simpa [swapCirclesIso, even_two.neg_pow] using h

theorem unitOloidInertia_eq_diagonal :
    unitOloidInertia =
      Matrix.diagonal ![unitOloidInertia 0 0, unitOloidInertia 1 1, unitOloidInertia 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, unitOloidInertia_01_zero, unitOloidInertia_10_zero,
      unitOloidInertia_02_zero, unitOloidInertia_20_zero, unitOloidInertia_12_zero,
      unitOloidInertia_21_zero, unitOloidInertia_zz_eq_yy]

/-- For an oloid constructed from circles of radius $r > 0$ and uniform unit density, the moment
of inertia tensor scales as $I(r) = r^5 I(1)$. -/
theorem oloidInertia_eq_rpow_five {r : ℝ} (hr : 0 < r) :
    Dynamics.setInertiaTensor 1 (oloid r) = r ^ 5 • unitOloidInertia := by
  ext i j
  simp only [Dynamics.setInertiaTensor_apply, unitOloidInertia_def, Matrix.smul_apply,
    smul_eq_mul, one_mul]
  rw [oloid_eq_smul_unitOloid hr.ne']
  have hmap : Measure.map (r • ·) (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal (|r ^ 3|⁻¹) • volume := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hr.ne'
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    simpa [hfr] using h
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
    (if i = j then ‖q‖ ^ 2 else 0) - q i * q j
  have hemp : MeasurableEmbedding (r • · : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have hpre : (r • ·) ⁻¹' ((r • ·) '' unitOloid) = unitOloid :=
    Set.preimage_image_eq unitOloid (smul_right_injective _ hr.ne')
  have hset : ∫ p in unitOloid, g (r • p) =
      ∫ y in (r • ·) '' unitOloid, g y ∂(Measure.map (r • ·) volume) := by
    rw [← hpre, ← hemp.setIntegral_map, hpre]
  rw [hmap, Measure.restrict_smul, integral_smul_measure] at hset
  have habs : |r ^ 3| = r ^ 3 := abs_of_pos (pow_pos hr 3)
  rw [habs, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 3)), smul_eq_mul] at hset
  have hcov : ∫ y in (r • ·) '' unitOloid, g y = r ^ 3 * ∫ p in unitOloid, g (r • p) := by
    rw [hset]
    field_simp
  have hg_scale : ∀ p : EuclideanSpace ℝ (Fin 3), g (r • p) = r ^ 2 * g p := by
    intro p
    simp only [g, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    split_ifs <;> ring
  simp_rw [hg_scale, integral_const_mul] at hcov
  change ∫ y in (r • ·) '' unitOloid, g y = r ^ 5 * ∫ p in unitOloid, g p
  rw [hcov]
  ring

theorem oloidInertia_smul_density {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    Dynamics.setInertiaTensor ρ (oloid r) = (ρ * r ^ 5) • unitOloidInertia := by
  have hsmul :
      Dynamics.setInertiaTensor ρ (oloid r) = ρ • Dynamics.setInertiaTensor 1 (oloid r) := by
    ext i j
    simp [Dynamics.setInertiaTensor_apply]
  rw [hsmul, oloidInertia_eq_rpow_five hr, smul_smul]

theorem unitOloidVolume_eq_volume_real : unitOloidVolume = volume.real unitOloid := by
  rw [unitOloidVolume_eq_setMass, Dynamics.setMass_def, one_mul]

/-- All six off-diagonal components of `unitOloidInertia` vanish by reflection symmetry. -/
theorem unitOloidInertia_offDiag_zero {i j : Fin 3} (hij : i ≠ j) :
    unitOloidInertia i j = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact unitOloidInertia_01_zero
  · exact unitOloidInertia_02_zero
  · exact unitOloidInertia_10_zero
  · exact absurd rfl hij
  · exact unitOloidInertia_12_zero
  · exact unitOloidInertia_20_zero
  · exact unitOloidInertia_21_zero
  · exact absurd rfl hij

/-- The integral $\iiint_{\mathrm{unitOloid}} x y\,\mathrm{d}V$ vanishes by the reflection
$y \mapsto -y$, confirming $I_{xy} = 0$ even under the unsigned integrand convention. -/
theorem integral_unitOloid_xy_zero : ∫ p in unitOloid, p 0 * p 1 = 0 := by
  have h := setIntegral_unitOloid_comp_isometry reflectY image_reflectY_unitOloid
    (fun p ↦ p 0 * p 1)
  simp only [reflectY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, mkVec3_apply_zero, mkVec3_apply_one, mul_neg] at h
  rw [integral_neg] at h
  linarith

theorem unitOloidInertia_01_eq_pos_integral :
    unitOloidInertia 0 1 = ∫ p in unitOloid, p 0 * p 1 := by
  rw [unitOloidInertia_01_zero, integral_unitOloid_xy_zero]

/-- The 3D volume of the oloid of radius $r$, expressed via `Dynamics.setMass 1 (oloid r)`. -/
noncomputable def oloidVolume (r : ℝ) : ℝ :=
  Dynamics.setMass 1 (oloid r)

theorem oloidVolume_eq_setMass (r : ℝ) : oloidVolume r = Dynamics.setMass 1 (oloid r) := by
  unfold oloidVolume; rfl

theorem oloidVolume_def (r : ℝ) : oloidVolume r = ∫ _p in oloid r, (1 : ℝ) := by
  rw [oloidVolume_eq_setMass, Dynamics.setMass_def, one_mul, setIntegral_const, smul_eq_mul,
    mul_one]

/-- Volume scaling $V(r) = r^3 V(1)$ for an oloid of radius $r > 0$. -/
theorem oloidVolume_eq_rpow_three {r : ℝ} (hr : 0 < r) :
    oloidVolume r = r ^ 3 * unitOloidVolume := by
  rw [oloidVolume_def, unitOloidVolume_def, oloid_eq_smul_unitOloid hr.ne']
  have hmap : Measure.map (r • ·) (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal (|r ^ 3|⁻¹) • volume := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hr.ne'
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    simpa [hfr] using h
  have hemp : MeasurableEmbedding (r • · : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have hpre : (r • ·) ⁻¹' ((r • ·) '' unitOloid) = unitOloid :=
    Set.preimage_image_eq unitOloid (smul_right_injective _ hr.ne')
  let oneFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  have hset : ∫ p in unitOloid, oneFn (r • p) =
      ∫ y in (r • ·) '' unitOloid, oneFn y ∂(Measure.map (r • ·) volume) := by
    rw [← hpre, ← hemp.setIntegral_map, hpre]
  rw [hmap, Measure.restrict_smul, integral_smul_measure] at hset
  have habs : |r ^ 3| = r ^ 3 := abs_of_pos (pow_pos hr 3)
  rw [habs, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 3)), smul_eq_mul] at hset
  dsimp [oneFn] at hset
  rw [hset]
  field_simp

end Papers.arxiv_2603_15145
