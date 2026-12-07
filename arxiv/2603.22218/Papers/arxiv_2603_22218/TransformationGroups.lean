module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanori Nakazato, "Affine Angles via Area
   Cross Ratio and Isoptic Hyperbolas", arXiv:2603.22218, https://arxiv.org/abs/2603.22218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22218.Defs
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Transformation Groups for Affine Angle Geometry

This module formalizes Section 4 of Masanori Nakazato,
*Affine Angles via Area Cross Ratio and Isoptic Hyperbolas* (`arXiv:2603.22218v2`), determining
the linear and affine automorphism groups preserving `(u, v)`-affine angles.

Three nested linear (and corresponding affine semidirect product) stabilizer groups arise:
1. **Full angle-preserving stabilizer** (`fullLinearAngleStabilizer ≅ ℝˣ × ℝˣ`,
   `fullAffineAngleStabilizer ≅ ℝ² ⋊ (ℝˣ × ℝˣ)`): scalings `u ↦ α • u`, `v ↦ β • v` with
   `α ≠ 0`, `β ≠ 0`. Reflections (`α * β < 0`) swap the two connected components of the regular
   direction domain while preserving `SameComponent` and every `(u, v)`-affine angle.
2. **Component-fixing stabilizer** (`linearAngleStabilizer ≅ SameSignPairs`,
   `affineAngleStabilizer ≅ ℝ² ⋊ SameSignPairs`): the index-2 orientation-preserving subgroup
   with `α * β > 0` fixing each connected component (Proposition 1 of Section 4).
3. **Ray-preserving identity component** (`rayStabilizer ≅ PosPairs ≅ (ℝ_{>0})²`,
   `affineRayStabilizer ≅ ℝ² ⋊ (ℝ_{>0})²`): the subgroup with `α > 0`, `β > 0` preserving
   the positive reference rays `ℝ_{>0} u` and `ℝ_{>0} v` (Proposition 2 of Section 4).

## Main declarations

* `Papers.arxiv_2603_22218.diagLinearEquiv`: diagonal linear equivalence scaling `d.u` by `α`
  and `d.v` by `β`.
* `Papers.arxiv_2603_22218.PreservesAffineAngleOnlyLinear`,
  `Papers.arxiv_2603_22218.preservesAffineAngleOnlyLinear_iff_exists_smul`: un-smuggled
  characterization of linear automorphisms preserving the regular domain, `SameComponent`, and
  `(u, v)`-affine angles as diagonal scalings `u ↦ α • u`, `v ↦ β • v` with `α ≠ 0, β ≠ 0`.
* `Papers.arxiv_2603_22218.PreservesAffineAngleLinear`,
  `Papers.arxiv_2603_22218.preservesAffineAngleLinear_iff_exists_smul`: characterization of
  component-fixing linear angle automorphisms as diagonal scalings with `α * β > 0`
  (`affine-angles-acr.tex:919-993`, Proposition 4).
* `Papers.arxiv_2603_22218.fullLinearAngleStabilizer`,
  `Papers.arxiv_2603_22218.linearAngleStabilizer`,
  `Papers.arxiv_2603_22218.rayStabilizer`,
  `Papers.arxiv_2603_22218.fullAffineAngleStabilizer`,
  `Papers.arxiv_2603_22218.affineAngleStabilizer`,
  `Papers.arxiv_2603_22218.affineRayStabilizer`,
  `Papers.arxiv_2603_22218.unitsPairsMulEquivFullLinearStabilizer`,
  `Papers.arxiv_2603_22218.fullAffineAngleStabilizerMulEquivUnitsSemidirect`,
  `Papers.arxiv_2603_22218.affineAngleStabilizerMulEquivSameSignSemidirect`,
  `Papers.arxiv_2603_22218.affineRayStabilizerMulEquivPosSemidirect`:
  the three nested linear and affine stabilizer groups and their canonical group isomorphisms
  (`affine-angles-acr.tex:996-1017`, Proposition 5).
* `Papers.arxiv_2603_22218.erratum_reflection_preserves_angle_example`: explicit reflection
  `diag(1, -1)` preserving `(u, v)`-affine angles while swapping connected components.
* `Papers.arxiv_2603_22218.transformationGroups_nonvacuity`: unconditional non-vacuity witness
  for all three affine stabilizer groups.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Proposition 4 (Determination of the linear part, `affine-angles-acr.tex:919-993`):
  `PreservesAffineAngleOnlyLinear`, `preservesAffineAngleOnlyLinear_iff_exists_smul`,
  `PreservesAffineAngleLinear`, `preservesAffineAngleLinear_iff_exists_smul`,
  `erratum_reflection_preserves_angle_example`.
* Proposition 5 (Invariant transformation group, `affine-angles-acr.tex:996-1017`):
  `PreservesAffineAngleOnly`, `PreservesAffineAngle`, `fullLinearAngleStabilizer`,
  `linearAngleStabilizer`, `rayStabilizer`, `fullAffineAngleStabilizer`,
  `affineAngleStabilizer`, `affineRayStabilizer`, `unitsPairsMulEquivFullLinearStabilizer`,
  `sameSignPairsMulEquivLinearStabilizer`, `posPairsMulEquivRayStabilizer`,
  `fullAffineAngleStabilizerMulEquivUnitsSemidirect`,
  `affineAngleStabilizerMulEquivSameSignSemidirect`,
  `affineRayStabilizerMulEquivPosSemidirect`.

## Formalization notes

See `README.md` (`## Formalization Notes`, item 3: reflections `α * β < 0` in the full
angle-preserving stabilizer and central inversion `-I` in the component-fixing stabilizer).
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ### Two-dimensional basis expansion and diagonal linear equivalences -/

/-- Cramer's rule expansion `det(u, v) • w = det(w, v) • u + det(u, w) • v` on `Plane`. -/
theorem detFinTwo_cramer (u v w : Plane) :
    (Projectivization.detFinTwo u v) • w =
      (Projectivization.detFinTwo w v) • u + (Projectivization.detFinTwo u w) • v := by
  apply plane_ext <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Projectivization.detFinTwo_def] <;> ring

/-- Left additivity of `Projectivization.detFinTwo` on `Plane`. -/
theorem detFinTwo_add_left (w₁ w₂ z : Plane) :
    Projectivization.detFinTwo (w₁ + w₂) z =
      Projectivization.detFinTwo w₁ z + Projectivization.detFinTwo w₂ z := by
  simp only [Projectivization.detFinTwo_def, Pi.add_apply]; ring

/-- Right additivity of `Projectivization.detFinTwo` on `Plane`. -/
theorem detFinTwo_add_right (z w₁ w₂ : Plane) :
    Projectivization.detFinTwo z (w₁ + w₂) =
      Projectivization.detFinTwo z w₁ + Projectivization.detFinTwo z w₂ := by
  simp only [Projectivization.detFinTwo_def, Pi.add_apply]; ring

private def diagLinearMap (d : RefDirections) (α β : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun w :=
    ((α * Projectivization.detFinTwo w d.v) / Projectivization.detFinTwo d.u d.v) • d.u +
      ((β * Projectivization.detFinTwo d.u w) / Projectivization.detFinTwo d.u d.v) • d.v
  map_add' w₁ w₂ := by
    rw [detFinTwo_add_left, detFinTwo_add_right]
    simp only [mul_add, add_div, add_smul]; abel
  map_smul' c w := by
    rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right,
      RingHom.id_apply]
    have h1 : (α * (c * Projectivization.detFinTwo w d.v)) / Projectivization.detFinTwo d.u d.v =
        c * ((α * Projectivization.detFinTwo w d.v) / Projectivization.detFinTwo d.u d.v) := by ring
    have h2 : (β * (c * Projectivization.detFinTwo d.u w)) / Projectivization.detFinTwo d.u d.v =
        c * ((β * Projectivization.detFinTwo d.u w) / Projectivization.detFinTwo d.u d.v) := by ring
    rw [h1, h2, smul_add, smul_smul, smul_smul]

private theorem diagLinearMap_u (d : RefDirections) (α β : ℝ) :
    diagLinearMap d α β d.u = α • d.u := by
  dsimp [diagLinearMap]
  rw [Projectivization.detFinTwo_self, mul_zero, zero_div, zero_smul, add_zero,
    mul_div_cancel_right₀ _ d.det_ne_zero]

private theorem diagLinearMap_v (d : RefDirections) (α β : ℝ) :
    diagLinearMap d α β d.v = β • d.v := by
  dsimp [diagLinearMap]
  rw [Projectivization.detFinTwo_self, mul_zero, zero_div, zero_smul, zero_add,
    mul_div_cancel_right₀ _ d.det_ne_zero]

private theorem diagLinearMap_inv_left (d : RefDirections) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (w : Plane) :
    diagLinearMap d α⁻¹ β⁻¹ (diagLinearMap d α β w) = w := by
  refine smul_right_injective Plane d.det_ne_zero (by
    dsimp only
    rw [← map_smul, ← map_smul, detFinTwo_cramer d.u d.v w, map_add, map_smul, map_smul,
      diagLinearMap_u, diagLinearMap_v, map_add, map_smul, map_smul, map_smul, map_smul,
      diagLinearMap_u, diagLinearMap_v,
      smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hα, mul_one,
      mul_assoc, mul_inv_cancel₀ hβ, mul_one])

/-- Equivalence `0 < x / y ↔ 0 < x * y` for nonzero `y : ℝ`. -/
theorem div_pos_iff_mul_pos {x y : ℝ} (hy : y ≠ 0) : 0 < x / y ↔ 0 < x * y := by
  have heq : x / y = (x * y) / y ^ 2 := by field_simp [hy]
  rw [heq]; exact div_pos_iff_of_pos_right (sq_pos_of_ne_zero hy)

/-- Equivalence `x / y < 0 ↔ x * y < 0` for nonzero `y : ℝ`. -/
theorem div_neg_iff_mul_neg {x y : ℝ} (hy : y ≠ 0) : x / y < 0 ↔ x * y < 0 := by
  have heq : x / y = (x * y) / y ^ 2 := by field_simp [hy]
  rw [heq, div_neg_iff]
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  exact ⟨fun h => h.elim (fun h1 => (lt_irrefl 0 (lt_trans hy2 h1.2)).elim) And.left,
    fun h => Or.inr ⟨h, hy2⟩⟩

/-- Linear equivalence on `Plane` scaling `d.u` by `α` and `d.v` by `β`. -/
def diagLinearEquiv (d : RefDirections) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Plane ≃ₗ[ℝ] Plane where
  toLinearMap := diagLinearMap d α β
  invFun := diagLinearMap d α⁻¹ β⁻¹
  left_inv w := diagLinearMap_inv_left d hα hβ w
  right_inv w := by
    have h := diagLinearMap_inv_left d (inv_ne_zero hα) (inv_ne_zero hβ) w
    rwa [inv_inv, inv_inv] at h

/-- Action of `diagLinearEquiv` on `d.u`. -/
@[simp] theorem diagLinearEquiv_u (d : RefDirections) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    diagLinearEquiv d hα hβ d.u = α • d.u :=
  diagLinearMap_u d α β

/-- Action of `diagLinearEquiv` on `d.v`. -/
@[simp] theorem diagLinearEquiv_v (d : RefDirections) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    diagLinearEquiv d hα hβ d.v = β • d.v :=
  diagLinearMap_v d α β

/-- Determinant transformation law when `e : Plane ≃ₗ[ℝ] Plane` maps `(d.u, d.v)` to
`(α • d'.u, β • d'.v)`. -/
theorem detFinTwo_map_basis (d d' : RefDirections) (e : Plane ≃ₗ[ℝ] Plane)
    {α β : ℝ} (hu : e d.u = α • d'.u) (hv : e d.v = β • d'.v) (w : Plane) :
    Projectivization.detFinTwo (e w) d'.u =
      (β * (Projectivization.detFinTwo d'.u d'.v / Projectivization.detFinTwo d.u d.v)) *
        Projectivization.detFinTwo w d.u ∧
    Projectivization.detFinTwo (e w) d'.v =
      (α * (Projectivization.detFinTwo d'.u d'.v / Projectivization.detFinTwo d.u d.v)) *
        Projectivization.detFinTwo w d.v := by
  have hew : (Projectivization.detFinTwo d.u d.v) • (e w) =
      (Projectivization.detFinTwo w d.v * α) • d'.u +
        (Projectivization.detFinTwo d.u w * β) • d'.v := by
    rw [← map_smul, detFinTwo_cramer d.u d.v w, map_add, map_smul, map_smul, hu, hv,
      smul_smul, smul_smul]
  have h1 : Projectivization.detFinTwo d.u d.v * Projectivization.detFinTwo (e w) d'.u =
      Projectivization.detFinTwo d.u d.v *
        ((β * (Projectivization.detFinTwo d'.u d'.v / Projectivization.detFinTwo d.u d.v)) *
          Projectivization.detFinTwo w d.u) := by
    rw [← Projectivization.detFinTwo_smul_left, hew, detFinTwo_add_left,
      Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, zero_add,
      Projectivization.detFinTwo_swap d'.v d'.u, Projectivization.detFinTwo_swap d.u w]
    field_simp [d.det_ne_zero]
  have h2 : Projectivization.detFinTwo d.u d.v * Projectivization.detFinTwo (e w) d'.v =
      Projectivization.detFinTwo d.u d.v *
        ((α * (Projectivization.detFinTwo d'.u d'.v / Projectivization.detFinTwo d.u d.v)) *
          Projectivization.detFinTwo w d.v) := by
    rw [← Projectivization.detFinTwo_smul_left, hew, detFinTwo_add_left,
      Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, add_zero]
    field_simp [d.det_ne_zero]
  exact ⟨mul_left_cancel₀ d.det_ne_zero h1, mul_left_cancel₀ d.det_ne_zero h2⟩

/-- Transformation of `canonicalSlopeRatio` under a basis-scaling linear equivalence. -/
theorem canonicalSlopeRatio_map_basis (d d' : RefDirections) (e : Plane ≃ₗ[ℝ] Plane)
    {α β : ℝ} (hα : α ≠ 0) (hu : e d.u = α • d'.u) (hv : e d.v = β • d'.v) (w : Plane) :
    canonicalSlopeRatio d' (e w) = (β / α) * canonicalSlopeRatio d w := by
  obtain ⟨h1, h2⟩ := detFinTwo_map_basis d d' e hu hv w
  rw [canonicalSlopeRatio_def, canonicalSlopeRatio_def, h1, h2]
  field_simp [hα, d.det_ne_zero, d'.det_ne_zero]

/-! ### Section 4: Determination of the linear part -/

/-- Un-smuggled angle-preservation predicate asserting that a linear automorphism `e` preserves the
regular direction domain, `SameComponent`, and `(u, v)`-affine angles on every pair of rays in the
same connected component, without requiring `e` to fix each connected component individually. -/
def PreservesAffineAngleOnlyLinear (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∀ v₁ v₂ : Plane,
    Projectivization.detFinTwo v₁ d.u ≠ 0 → Projectivization.detFinTwo v₁ d.v ≠ 0 →
    Projectivization.detFinTwo v₂ d.u ≠ 0 → Projectivization.detFinTwo v₂ d.v ≠ 0 →
    SameComponent d v₁ v₂ →
    Projectivization.detFinTwo (e v₁) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₁) d.v ≠ 0 ∧
    Projectivization.detFinTwo (e v₂) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₂) d.v ≠ 0 ∧
    SameComponent d (e v₁) (e v₂) ∧ affineAngle d 0 (e v₁) (e v₂) = affineAngle d 0 v₁ v₂

/-- Defining equivalence for `PreservesAffineAngleOnlyLinear`. -/
theorem preservesAffineAngleOnlyLinear_iff (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    PreservesAffineAngleOnlyLinear d e ↔
      (∀ v₁ v₂ : Plane,
        Projectivization.detFinTwo v₁ d.u ≠ 0 → Projectivization.detFinTwo v₁ d.v ≠ 0 →
        Projectivization.detFinTwo v₂ d.u ≠ 0 → Projectivization.detFinTwo v₂ d.v ≠ 0 →
        SameComponent d v₁ v₂ →
        Projectivization.detFinTwo (e v₁) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₁) d.v ≠ 0 ∧
        Projectivization.detFinTwo (e v₂) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₂) d.v ≠ 0 ∧
        SameComponent d (e v₁) (e v₂) ∧ affineAngle d 0 (e v₁) (e v₂) = affineAngle d 0 v₁ v₂) := by
  delta PreservesAffineAngleOnlyLinear; rfl

/-- Predicate asserting that a linear automorphism `e` fixes each connected component of the
regular direction domain and preserves `(u, v)`-affine angles on every pair of rays in the same
connected component. -/
def PreservesAffineAngleLinear (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) : Prop :=
  (∀ w : Plane, Projectivization.detFinTwo w d.u ≠ 0 → Projectivization.detFinTwo w d.v ≠ 0 →
    SameComponent d w (e w)) ∧
  PreservesAffineAngleOnlyLinear d e

/-- Defining equivalence for `PreservesAffineAngleLinear`. -/
theorem preservesAffineAngleLinear_iff (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    PreservesAffineAngleLinear d e ↔
      (∀ w : Plane, Projectivization.detFinTwo w d.u ≠ 0 →
        Projectivization.detFinTwo w d.v ≠ 0 → SameComponent d w (e w)) ∧
      (∀ v₁ v₂ : Plane,
        Projectivization.detFinTwo v₁ d.u ≠ 0 → Projectivization.detFinTwo v₁ d.v ≠ 0 →
        Projectivization.detFinTwo v₂ d.u ≠ 0 → Projectivization.detFinTwo v₂ d.v ≠ 0 →
        SameComponent d v₁ v₂ →
        Projectivization.detFinTwo (e v₁) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₁) d.v ≠ 0 ∧
        Projectivization.detFinTwo (e v₂) d.u ≠ 0 ∧ Projectivization.detFinTwo (e v₂) d.v ≠ 0 ∧
        SameComponent d (e v₁) (e v₂) ∧ affineAngle d 0 (e v₁) (e v₂) = affineAngle d 0 v₁ v₂) := by
  delta PreservesAffineAngleLinear PreservesAffineAngleOnlyLinear; rfl

private theorem canonicalSlopeRatio_linComb_basis (d : RefDirections) {m : ℝ} (hm : m ≠ 0) :
    Projectivization.detFinTwo (m • d.u + d.v) d.u ≠ 0 ∧
    Projectivization.detFinTwo (m • d.u + d.v) d.v ≠ 0 ∧
    canonicalSlopeRatio d (m • d.u + d.v) = -1 / m := by
  have hu :
      Projectivization.detFinTwo (m • d.u + d.v) d.u = -Projectivization.detFinTwo d.u d.v := by
    rw [detFinTwo_add_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, zero_add, Projectivization.detFinTwo_swap]
  have hv : Projectivization.detFinTwo (m • d.u + d.v) d.v =
      m * Projectivization.detFinTwo d.u d.v := by
    rw [detFinTwo_add_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]; exact neg_ne_zero.mpr d.det_ne_zero
  · rw [hv]; exact mul_ne_zero hm d.det_ne_zero
  · rw [canonicalSlopeRatio_def, hu, hv]; field_simp [hm, d.det_ne_zero]

private theorem image_linComb_basis_det (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) (m : ℝ) :
    let a := Projectivization.detFinTwo (e d.u) d.v / Projectivization.detFinTwo d.u d.v
    let c := Projectivization.detFinTwo d.u (e d.u) / Projectivization.detFinTwo d.u d.v
    let b := Projectivization.detFinTwo (e d.v) d.v / Projectivization.detFinTwo d.u d.v
    let d' := Projectivization.detFinTwo d.u (e d.v) / Projectivization.detFinTwo d.u d.v
    Projectivization.detFinTwo (e (m • d.u + d.v)) d.u =
      -(c * m + d') * Projectivization.detFinTwo d.u d.v ∧
    Projectivization.detFinTwo (e (m • d.u + d.v)) d.v =
      (a * m + b) * Projectivization.detFinTwo d.u d.v := by
  dsimp only
  set Δ := Projectivization.detFinTwo d.u d.v
  have hΔ : Δ ≠ 0 := d.det_ne_zero
  have hem : Δ • (e (m • d.u + d.v)) =
      (m * Projectivization.detFinTwo (e d.u) d.v + Projectivization.detFinTwo (e d.v) d.v) • d.u +
        (m * Projectivization.detFinTwo d.u (e d.u) + Projectivization.detFinTwo d.u (e d.v)) •
          d.v := by
    rw [map_add, map_smul, smul_add, smul_comm Δ m (e d.u), detFinTwo_cramer d.u d.v (e d.u),
      detFinTwo_cramer d.u d.v (e d.v), smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  have h1 : Δ * Projectivization.detFinTwo (e (m • d.u + d.v)) d.u =
      Δ * (-((Projectivization.detFinTwo d.u (e d.u) / Δ) * m +
        Projectivization.detFinTwo d.u (e d.v) / Δ) * Δ) := by
    rw [← Projectivization.detFinTwo_smul_left, hem, detFinTwo_add_left,
      Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, zero_add,
      Projectivization.detFinTwo_swap d.u d.v]
    dsimp only [Δ]; field_simp [d.det_ne_zero]
  have h2 : Δ * Projectivization.detFinTwo (e (m • d.u + d.v)) d.v =
      Δ * (((Projectivization.detFinTwo (e d.u) d.v / Δ) * m +
        Projectivization.detFinTwo (e d.v) d.v / Δ) * Δ) := by
    rw [← Projectivization.detFinTwo_smul_left, hem, detFinTwo_add_left,
      Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, add_zero]
    dsimp only [Δ]; field_simp [d.det_ne_zero]
  exact ⟨mul_left_cancel₀ hΔ h1, mul_left_cancel₀ hΔ h2⟩

/-- Full characterization of linear automorphisms preserving `(u, v)`-affine angles without a
component-fixing assumption: `PreservesAffineAngleOnlyLinear d e` holds if and only if
`e u = α • u` and `e v = β • v` for arbitrary nonzero scalars `α, β : ℝ` (including reflections
with `α * β < 0`, which swap the two connected components while preserving `SameComponent` and
`affineAngle`). -/
theorem preservesAffineAngleOnlyLinear_iff_exists_smul (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    PreservesAffineAngleOnlyLinear d e ↔
      ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ e d.u = α • d.u ∧ e d.v = β • d.v := by
  constructor
  · intro hpres
    set Δ := Projectivization.detFinTwo d.u d.v
    have hΔ : Δ ≠ 0 := d.det_ne_zero
    set a := Projectivization.detFinTwo (e d.u) d.v / Δ
    set c := Projectivization.detFinTwo d.u (e d.u) / Δ
    set b := Projectivization.detFinTwo (e d.v) d.v / Δ
    set d' := Projectivization.detFinTwo d.u (e d.v) / Δ
    have hreg_pos : ∀ {m : ℝ}, 0 < m →
        c * m + d' ≠ 0 ∧ a * m + b ≠ 0 ∧
        canonicalSlopeRatio d (e (m • d.u + d.v)) = -(c * m + d') / (a * m + b) := by
      intro m hm
      obtain ⟨hu_m, hv_m, _⟩ := canonicalSlopeRatio_linComb_basis d (ne_of_gt hm)
      obtain ⟨heu_m, hev_m, _, _, _, _⟩ :=
        hpres _ _ hu_m hv_m hu_m hv_m (SameComponent.refl hu_m hv_m)
      obtain ⟨hdet_u, hdet_v⟩ := image_linComb_basis_det d e m
      have hcd : c * m + d' ≠ 0 := fun h0 => by
        rw [h0, neg_zero, zero_mul] at hdet_u; exact heu_m hdet_u
      have hab : a * m + b ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hdet_v; exact hev_m hdet_v
      refine ⟨hcd, hab, ?_⟩
      rw [canonicalSlopeRatio_def, hdet_u, hdet_v]
      change (-(c * m + d') * Δ) / ((a * m + b) * Δ) = -(c * m + d') / (a * m + b)
      field_simp [hab, hΔ]
    have hpoly : ∀ {m₁ m₂ : ℝ}, 0 < m₁ → 0 < m₂ →
        (m₁ - m₂) * (a * c * m₁ * m₂ + b * c * (m₁ + m₂) + b * d') = 0 := by
      intro m₁ m₂ hm₁ hm₂
      obtain ⟨hu₁, hv₁, hσ₁⟩ := canonicalSlopeRatio_linComb_basis d (ne_of_gt hm₁)
      obtain ⟨hu₂, hv₂, hσ₂⟩ := canonicalSlopeRatio_linComb_basis d (ne_of_gt hm₂)
      have hsc : SameComponent d (m₁ • d.u + d.v) (m₂ • d.u + d.v) := by
        rw [sameComponent_iff, hσ₁, hσ₂]
        have hpos : 0 < 1 / (m₁ * m₂) := one_div_pos.mpr (mul_pos hm₁ hm₂)
        convert hpos using 1; field_simp [ne_of_gt hm₁, ne_of_gt hm₂]
      obtain ⟨_, _, _, _, hsc_e, hang⟩ := hpres _ _ hu₁ hv₁ hu₂ hv₂ hsc
      obtain ⟨hcd₁, hab₁, hσe₁⟩ := hreg_pos hm₁
      obtain ⟨hcd₂, hab₂, hσe₂⟩ := hreg_pos hm₂
      have hpos_orig : 0 < canonicalSlopeRatio d (m₁ • d.u + d.v) /
          canonicalSlopeRatio d (m₂ • d.u + d.v) := by
        rw [hσ₁, hσ₂]
        have hpos : 0 < m₂ / m₁ := div_pos hm₂ hm₁
        convert hpos using 1; field_simp [ne_of_gt hm₁, ne_of_gt hm₂]
      have hpos_img : 0 < canonicalSlopeRatio d (e (m₁ • d.u + d.v)) /
          canonicalSlopeRatio d (e (m₂ • d.u + d.v)) := by
        rw [sameComponent_iff] at hsc_e
        have hne2 : canonicalSlopeRatio d (e (m₂ • d.u + d.v)) ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hsc_e; exact lt_irrefl 0 hsc_e
        exact (div_pos_iff_mul_pos hne2).mpr hsc_e
      rw [affineAngle_def, affineAngle_def] at hang; simp only [sub_zero] at hang
      have hlog : Real.log (canonicalSlopeRatio d (e (m₁ • d.u + d.v)) /
          canonicalSlopeRatio d (e (m₂ • d.u + d.v))) =
          Real.log (canonicalSlopeRatio d (m₁ • d.u + d.v) /
            canonicalSlopeRatio d (m₂ • d.u + d.v)) := by linarith
      have hrat := Real.log_injOn_pos hpos_img hpos_orig hlog
      rw [hσe₁, hσe₂, hσ₁, hσ₂] at hrat
      have hab₁' : m₁ * a + b ≠ 0 := by rwa [mul_comm]
      have hab₂' : m₂ * a + b ≠ 0 := by rwa [mul_comm]
      have hcross : m₁ * (c * m₁ + d') * (a * m₂ + b) =
          m₂ * (c * m₂ + d') * (a * m₁ + b) := by
        have hrat' : (-(c * m₁ + d') / (a * m₁ + b)) / (-(c * m₂ + d') / (a * m₂ + b)) =
            (-1 / m₁) / (-1 / m₂) := hrat
        field_simp [hab₁, hab₂, hab₁', hab₂', hcd₁, hcd₂, ne_of_gt hm₁, ne_of_gt hm₂] at hrat'
        linarith
      linear_combination hcross
    have h12 : a * c * 2 + b * c * 3 + b * d' = 0 := by
      rcases mul_eq_zero.mp (hpoly zero_lt_one zero_lt_two) with h | h <;>
        [norm_num at h; linear_combination h]
    have h13 : a * c * 3 + b * c * 4 + b * d' = 0 := by
      have hpos3 : (0 : ℝ) < 3 := by norm_num
      rcases mul_eq_zero.mp (hpoly zero_lt_one hpos3) with h | h <;>
        [norm_num at h; linear_combination h]
    have h23 : a * c * 6 + b * c * 5 + b * d' = 0 := by
      have hpos3 : (0 : ℝ) < 3 := by norm_num
      rcases mul_eq_zero.mp (hpoly zero_lt_two hpos3) with h | h <;>
        [norm_num at h; linear_combination h]
    have hac : a * c = 0 := by linear_combination (h23 - h13 - (h13 - h12)) / 2
    have hbc : b * c = 0 := by linear_combination h13 - h12 - hac
    have hbd : b * d' = 0 := by linear_combination h12 - 2 * hac - 3 * hbc
    obtain ⟨hcd1, hab1, _⟩ := hreg_pos zero_lt_one
    have hc0 : c = 0 := by
      by_contra hc
      apply hab1; rw [(mul_eq_zero.mp hac).resolve_right hc, (mul_eq_zero.mp hbc).resolve_right hc]
      ring
    have hd'0 : d' ≠ 0 := fun hd0 => by apply hcd1; rw [hc0, hd0]; ring
    have hb0 : b = 0 := (mul_eq_zero.mp hbd).resolve_right hd'0
    have ha0 : a ≠ 0 := fun ha => by apply hab1; rw [ha, hb0]; ring
    have heu_eq : e d.u = a • d.u := smul_right_injective Plane hΔ (by
      dsimp only; rw [detFinTwo_cramer d.u d.v (e d.u)]
      have h1 : Projectivization.detFinTwo (e d.u) d.v = Δ * a := by dsimp [a]; field_simp [hΔ]
      have h2 : Projectivization.detFinTwo d.u (e d.u) = 0 := by
        have h2' : Projectivization.detFinTwo d.u (e d.u) = Δ * c := by dsimp [c]; field_simp [hΔ]
        rw [h2', hc0, mul_zero]
      rw [h1, h2, zero_smul, add_zero, smul_smul])
    have hev_eq : e d.v = d' • d.v := smul_right_injective Plane hΔ (by
      dsimp only; rw [detFinTwo_cramer d.u d.v (e d.v)]
      have h1 : Projectivization.detFinTwo (e d.v) d.v = 0 := by
        have h1' : Projectivization.detFinTwo (e d.v) d.v = Δ * b := by dsimp [b]; field_simp [hΔ]
        rw [h1', hb0, mul_zero]
      have h2 : Projectivization.detFinTwo d.u (e d.v) = Δ * d' := by dsimp [d']; field_simp [hΔ]
      rw [h1, h2, zero_smul, zero_add, smul_smul])
    exact ⟨a, d', ha0, hd'0, heu_eq, hev_eq⟩
  · rintro ⟨α, β, hα, hβ, heu, hev⟩ v₁ v₂ hv₁u hv₁v hv₂u hv₂v hsc
    have hdiv : β / α ≠ 0 := div_ne_zero hβ hα
    obtain ⟨h1u, h1v⟩ := detFinTwo_map_basis d d e heu hev v₁
    obtain ⟨h2u, h2v⟩ := detFinTwo_map_basis d d e heu hev v₂
    rw [div_self d.det_ne_zero, mul_one] at h1u h1v h2u h2v
    refine ⟨h1u ▸ mul_ne_zero hβ hv₁u, h1v ▸ mul_ne_zero hα hv₁v,
      h2u ▸ mul_ne_zero hβ hv₂u, h2v ▸ mul_ne_zero hα hv₂v, ?_, ?_⟩
    · rw [sameComponent_iff] at hsc ⊢
      rw [canonicalSlopeRatio_map_basis d d e hα heu hev,
        canonicalSlopeRatio_map_basis d d e hα heu hev]
      have heq : ((β / α) * canonicalSlopeRatio d v₁) * ((β / α) * canonicalSlopeRatio d v₂) =
          (β / α) ^ 2 * (canonicalSlopeRatio d v₁ * canonicalSlopeRatio d v₂) := by ring
      rw [heq]; exact mul_pos (sq_pos_of_ne_zero hdiv) hsc
    · rw [affineAngle_def, affineAngle_def]; simp only [sub_zero]
      rw [canonicalSlopeRatio_map_basis d d e hα heu hev,
        canonicalSlopeRatio_map_basis d d e hα heu hev, mul_div_mul_left _ _ hdiv]

/-- Determination of the component-fixing linear part: a linear automorphism `e` fixes each
connected component and preserves `(u, v)`-affine angles if and only if `e u = α • u` and
`e v = β • v` for scalars `α, β` with `α * β > 0`. -/
theorem preservesAffineAngleLinear_iff_exists_smul (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    PreservesAffineAngleLinear d e ↔
      ∃ α β : ℝ, 0 < α * β ∧ e d.u = α • d.u ∧ e d.v = β • d.v := by
  constructor
  · rintro ⟨hcomp_self, hpres⟩
    obtain ⟨α, β, hα, _, heu, hev⟩ := (preservesAffineAngleOnlyLinear_iff_exists_smul d e).mp hpres
    refine ⟨α, β, ?_, heu, hev⟩
    obtain ⟨hu1, hv1, hσ1⟩ := canonicalSlopeRatio_linComb_basis d one_ne_zero
    have hsc1 := hcomp_self (1 • d.u + d.v) hu1 hv1
    rw [sameComponent_iff, canonicalSlopeRatio_map_basis d d e hα heu hev, hσ1] at hsc1
    rw [mul_comm, ← div_pos_iff_mul_pos hα]; convert hsc1 using 1; ring
  · rintro ⟨α, β, hαβ, heu, hev⟩
    have hα : α ≠ 0 := left_ne_zero_of_mul (ne_of_gt hαβ)
    have hβ : β ≠ 0 := right_ne_zero_of_mul (ne_of_gt hαβ)
    have hpos_div : 0 < β / α := (div_pos_iff_mul_pos hα).mpr (mul_comm α β ▸ hαβ)
    refine ⟨?_, (preservesAffineAngleOnlyLinear_iff_exists_smul d e).mpr ⟨α, β, hα, hβ, heu, hev⟩⟩
    intro w hwu hwv
    rw [sameComponent_iff, canonicalSlopeRatio_map_basis d d e hα heu hev]
    have heq : canonicalSlopeRatio d w * ((β / α) * canonicalSlopeRatio d w) =
        (β / α) * (canonicalSlopeRatio d w) ^ 2 := by ring
    rw [heq]; exact mul_pos hpos_div (sq_pos_of_ne_zero (canonicalSlopeRatio_ne_zero hwu hwv))

/-- Reflection counterexample: for any reference directions `d`, the diagonal reflection
`u ↦ u`, `v ↦ -v` has `α * β = -1 < 0`, preserves the regular domain, `SameComponent`, and all
`(u, v)`-affine angles (`PreservesAffineAngleOnlyLinear`), yet swaps the two connected components
and therefore fails the component-fixing predicate `PreservesAffineAngleLinear`. -/
theorem erratum_reflection_preserves_angle_example (d : RefDirections) :
    let e := diagLinearEquiv d one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)
    e d.u = (1 : ℝ) • d.u ∧
    e d.v = (-1 : ℝ) • d.v ∧
    (1 : ℝ) * (-1 : ℝ) < 0 ∧
    PreservesAffineAngleOnlyLinear d e ∧
    ¬ PreservesAffineAngleLinear d e := by
  dsimp only
  set e := diagLinearEquiv d one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)
  have hu : e d.u = (1 : ℝ) • d.u := diagLinearEquiv_u d one_ne_zero (by norm_num)
  have hv : e d.v = (-1 : ℝ) • d.v := diagLinearEquiv_v d one_ne_zero (by norm_num)
  refine ⟨hu, hv, by norm_num,
    (preservesAffineAngleOnlyLinear_iff_exists_smul d e).mpr
      ⟨1, -1, one_ne_zero, by norm_num, hu, hv⟩, ?_⟩
  intro hlin
  obtain ⟨α, β, hαβ, hαu, hβv⟩ := (preservesAffineAngleLinear_iff_exists_smul d e).mp hlin
  have hα : α = 1 := smul_left_injective ℝ d.u_ne_zero (hαu.symm.trans hu)
  have hβ : β = -1 := smul_left_injective ℝ d.v_ne_zero (hβv.symm.trans hv)
  rw [hα, hβ] at hαβ
  norm_num at hαβ

/-! ### Section 4: Invariant transformation group -/

/-- The linear part of an affine equivalence `T : Plane ≃ᵃ[ℝ] Plane` governs differences
`T P - T Q = T.linear (P - Q)`. -/
theorem affineEquiv_sub (T : Plane ≃ᵃ[ℝ] Plane) (P Q : Plane) :
    T P - T Q = T.linear (P - Q) := by
  have hP : P = (P - Q) +ᵥ Q := (sub_add_cancel P Q).symm
  conv_lhs => rw [hP, T.map_vadd, vadd_eq_add, add_sub_cancel_right]

/-- Translation invariance of the `(u, v)`-affine angle. -/
theorem affineAngle_vadd (d : RefDirections) (O A B b : Plane) :
    affineAngle d (O + b) (A + b) (B + b) = affineAngle d O A B := by
  rw [affineAngle_def, affineAngle_def, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Un-smuggled affine angle-preservation predicate asserting that the linear part of `T`
preserves the regular direction domain, `SameComponent`, and `(u, v)`-affine angles without
requiring each connected component to be fixed individually. -/
def PreservesAffineAngleOnly (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) : Prop :=
  PreservesAffineAngleOnlyLinear d T.linear

/-- Defining equivalence for `PreservesAffineAngleOnly`. -/
theorem preservesAffineAngleOnly_iff (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) :
    PreservesAffineAngleOnly d T ↔ PreservesAffineAngleOnlyLinear d T.linear := by
  delta PreservesAffineAngleOnly; rfl

/-- An affine transformation `T` satisfying `PreservesAffineAngleOnly d T` preserves
`affineAngle d` at arbitrary vertices `O`. -/
theorem affineAngle_preservesAffineAngleOnly (d : RefDirections) {T : Plane ≃ᵃ[ℝ] Plane}
    (hT : PreservesAffineAngleOnly d T) {O A B : Plane}
    (hAu : Projectivization.detFinTwo (A - O) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0)
    (hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0)
    (hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0)
    (hcomp : SameComponent d (A - O) (B - O)) :
    affineAngle d (T O) (T A) (T B) = affineAngle d O A B := by
  rw [affineAngle_def, affineAngle_def, affineEquiv_sub, affineEquiv_sub]
  have hpres := (preservesAffineAngleOnly_iff d T).mp hT
  have h0 := (hpres (A - O) (B - O) hAu hAv hBu hBv hcomp).2.2.2.2.2
  rw [affineAngle_def, affineAngle_def] at h0
  simpa only [sub_zero] using h0

/-- Predicate asserting that an affine equivalence `T : Plane ≃ᵃ[ℝ] Plane` fixes each connected
component and preserves `(u, v)`-affine angles (`PreservesAffineAngleLinear d T.linear`). -/
def PreservesAffineAngle (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) : Prop :=
  PreservesAffineAngleLinear d T.linear

/-- Defining equivalence for `PreservesAffineAngle`. -/
theorem preservesAffineAngle_iff (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) :
    PreservesAffineAngle d T ↔ PreservesAffineAngleLinear d T.linear := by
  delta PreservesAffineAngle; rfl

/-- An affine transformation `T` satisfying `PreservesAffineAngle d T` preserves `affineAngle d`
at arbitrary vertices `O`. -/
theorem affineAngle_preservesAffineAngle (d : RefDirections) {T : Plane ≃ᵃ[ℝ] Plane}
    (hT : PreservesAffineAngle d T) {O A B : Plane}
    (hAu : Projectivization.detFinTwo (A - O) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0)
    (hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0)
    (hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0)
    (hcomp : SameComponent d (A - O) (B - O)) :
    affineAngle d (T O) (T A) (T B) = affineAngle d O A B :=
  affineAngle_preservesAffineAngleOnly d ((preservesAffineAngle_iff d T).mp hT).2
    hAu hAv hBu hBv hcomp

private theorem linear_mul_basis_smul (e₁ e₂ : Plane ≃ₗ[ℝ] Plane) {w : Plane} {c₁ c₂ : ℝ}
    (h₁ : e₁ w = c₁ • w) (h₂ : e₂ w = c₂ • w) : (e₁ * e₂) w = (c₁ * c₂) • w := by
  change e₁ (e₂ w) = (c₁ * c₂) • w
  rw [h₂, map_smul, h₁, smul_smul, mul_comm]

private theorem linear_inv_basis_smul (e : Plane ≃ₗ[ℝ] Plane) {w : Plane} {c : ℝ}
    (hc : c ≠ 0) (h : e w = c • w) : e⁻¹ w = c⁻¹ • w := by
  apply e.injective
  change e (e.symm w) = e (c⁻¹ • w)
  rw [e.apply_symm_apply, map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Full subgroup of linear automorphisms preserving `(u, v)`-affine angles (`≅ ℝˣ × ℝˣ`),
including reflections (`α * β < 0`) that swap the two connected components. -/
def fullLinearAngleStabilizer (d : RefDirections) : Subgroup (Plane ≃ₗ[ℝ] Plane) where
  carrier := {e | PreservesAffineAngleOnlyLinear d e}
  one_mem' := (preservesAffineAngleOnlyLinear_iff_exists_smul d 1).mpr
    ⟨1, 1, one_ne_zero, one_ne_zero, (one_smul _ _).symm, (one_smul _ _).symm⟩
  mul_mem' {e₁ e₂} h₁ h₂ := by
    obtain ⟨α₁, β₁, hα₁, hβ₁, hu₁, hv₁⟩ :=
      (preservesAffineAngleOnlyLinear_iff_exists_smul d e₁).mp h₁
    obtain ⟨α₂, β₂, hα₂, hβ₂, hu₂, hv₂⟩ :=
      (preservesAffineAngleOnlyLinear_iff_exists_smul d e₂).mp h₂
    exact (preservesAffineAngleOnlyLinear_iff_exists_smul d (e₁ * e₂)).mpr
      ⟨α₁ * α₂, β₁ * β₂, mul_ne_zero hα₁ hα₂, mul_ne_zero hβ₁ hβ₂,
        linear_mul_basis_smul e₁ e₂ hu₁ hu₂, linear_mul_basis_smul e₁ e₂ hv₁ hv₂⟩
  inv_mem' {e} h := by
    obtain ⟨α, β, hα, hβ, hu, hv⟩ := (preservesAffineAngleOnlyLinear_iff_exists_smul d e).mp h
    exact (preservesAffineAngleOnlyLinear_iff_exists_smul d e⁻¹).mpr
      ⟨α⁻¹, β⁻¹, inv_ne_zero hα, inv_ne_zero hβ,
        linear_inv_basis_smul e hα hu, linear_inv_basis_smul e hβ hv⟩

/-- Membership characterization for `fullLinearAngleStabilizer`. -/
@[simp] theorem mem_fullLinearAngleStabilizer_iff (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    e ∈ fullLinearAngleStabilizer d ↔ PreservesAffineAngleOnlyLinear d e := by
  have _ := d.u; exact Iff.rfl

/-- Component-fixing (orientation-preserving) subgroup of linear automorphisms preserving the
`(u, v)`-affine angle (`≅ SameSignPairs`, with `α * β > 0`). -/
def linearAngleStabilizer (d : RefDirections) : Subgroup (Plane ≃ₗ[ℝ] Plane) where
  carrier := {e | PreservesAffineAngleLinear d e}
  one_mem' := (preservesAffineAngleLinear_iff_exists_smul d 1).mpr
    ⟨1, 1, by norm_num, (one_smul _ _).symm, (one_smul _ _).symm⟩
  mul_mem' {e₁ e₂} h₁ h₂ := by
    obtain ⟨α₁, β₁, hαβ₁, hu₁, hv₁⟩ := (preservesAffineAngleLinear_iff_exists_smul d e₁).mp h₁
    obtain ⟨α₂, β₂, hαβ₂, hu₂, hv₂⟩ := (preservesAffineAngleLinear_iff_exists_smul d e₂).mp h₂
    refine (preservesAffineAngleLinear_iff_exists_smul d (e₁ * e₂)).mpr
      ⟨α₁ * α₂, β₁ * β₂, ?_, linear_mul_basis_smul e₁ e₂ hu₁ hu₂,
        linear_mul_basis_smul e₁ e₂ hv₁ hv₂⟩
    convert mul_pos hαβ₁ hαβ₂ using 1; ring
  inv_mem' {e} h := by
    obtain ⟨α, β, hαβ, hu, hv⟩ := (preservesAffineAngleLinear_iff_exists_smul d e).mp h
    refine (preservesAffineAngleLinear_iff_exists_smul d e⁻¹).mpr ⟨α⁻¹, β⁻¹, ?_,
      linear_inv_basis_smul e (left_ne_zero_of_mul (ne_of_gt hαβ)) hu,
      linear_inv_basis_smul e (right_ne_zero_of_mul (ne_of_gt hαβ)) hv⟩
    rw [← mul_inv_rev, mul_comm]; exact inv_pos.mpr hαβ

/-- Membership characterization for `linearAngleStabilizer`. -/
@[simp] theorem mem_linearAngleStabilizer_iff (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    e ∈ linearAngleStabilizer d ↔ PreservesAffineAngleLinear d e := by
  have _ := d.u; exact Iff.rfl

/-- Identity component `G_{u,v} ≅ (ℝ_{>0})²` of the linear angle stabilizer, consisting of linear
transformations preserving the positive rays `ℝ_{>0} u` and `ℝ_{>0} v`. -/
def rayStabilizer (d : RefDirections) : Subgroup (Plane ≃ₗ[ℝ] Plane) where
  carrier := {e | ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ e d.u = α • d.u ∧ e d.v = β • d.v}
  one_mem' := ⟨1, 1, zero_lt_one, zero_lt_one, (one_smul _ _).symm, (one_smul _ _).symm⟩
  mul_mem' {e₁ e₂} h₁ h₂ := by
    obtain ⟨α₁, β₁, hα₁, hβ₁, hu₁, hv₁⟩ := h₁
    obtain ⟨α₂, β₂, hα₂, hβ₂, hu₂, hv₂⟩ := h₂
    exact ⟨α₁ * α₂, β₁ * β₂, mul_pos hα₁ hα₂, mul_pos hβ₁ hβ₂,
      linear_mul_basis_smul e₁ e₂ hu₁ hu₂, linear_mul_basis_smul e₁ e₂ hv₁ hv₂⟩
  inv_mem' {e} h := by
    obtain ⟨α, β, hα, hβ, hu, hv⟩ := h
    exact ⟨α⁻¹, β⁻¹, inv_pos.mpr hα, inv_pos.mpr hβ,
      linear_inv_basis_smul e (ne_of_gt hα) hu, linear_inv_basis_smul e (ne_of_gt hβ) hv⟩

/-- Membership characterization for `rayStabilizer`. -/
@[simp] theorem mem_rayStabilizer_iff (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    e ∈ rayStabilizer d ↔ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ e d.u = α • d.u ∧ e d.v = β • d.v := by
  have _ := d.u; exact Iff.rfl

/-- The ray-preserving subgroup lies inside the component-fixing linear angle stabilizer. -/
theorem rayStabilizer_le_linearAngleStabilizer (d : RefDirections) :
    rayStabilizer d ≤ linearAngleStabilizer d := by
  intro e he
  obtain ⟨α, β, hα, hβ, hu, hv⟩ := (mem_rayStabilizer_iff d e).mp he
  exact (preservesAffineAngleLinear_iff_exists_smul d e).mpr ⟨α, β, mul_pos hα hβ, hu, hv⟩

/-- The component-fixing linear angle stabilizer lies inside the full linear angle stabilizer. -/
theorem linearAngleStabilizer_le_fullLinearAngleStabilizer (d : RefDirections) :
    linearAngleStabilizer d ≤ fullLinearAngleStabilizer d :=
  fun _ he => he.2

/-- Full affine transformation subgroup preserving `(u, v)`-affine angles (`≅ ℝ² ⋊ (ℝˣ × ℝˣ)`),
allowing reflections that swap the two connected components. -/
def fullAffineAngleStabilizer (d : RefDirections) : Subgroup (Plane ≃ᵃ[ℝ] Plane) where
  carrier := {T | PreservesAffineAngleOnly d T}
  one_mem' := (fullLinearAngleStabilizer d).one_mem
  mul_mem' h₁ h₂ := (fullLinearAngleStabilizer d).mul_mem h₁ h₂
  inv_mem' h := (fullLinearAngleStabilizer d).inv_mem h

/-- Membership characterization for `fullAffineAngleStabilizer`. -/
@[simp] theorem mem_fullAffineAngleStabilizer_iff (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) :
    T ∈ fullAffineAngleStabilizer d ↔ PreservesAffineAngleOnly d T := by
  have _ := d.u; exact Iff.rfl

/-- Component-fixing (orientation-preserving) affine transformation subgroup preserving
`(u, v)`-affine angles and connected components (`≅ ℝ² ⋊ SameSignPairs`). -/
def affineAngleStabilizer (d : RefDirections) : Subgroup (Plane ≃ᵃ[ℝ] Plane) where
  carrier := {T | PreservesAffineAngle d T}
  one_mem' := (linearAngleStabilizer d).one_mem
  mul_mem' h₁ h₂ := (linearAngleStabilizer d).mul_mem h₁ h₂
  inv_mem' h := (linearAngleStabilizer d).inv_mem h

/-- Membership characterization for `affineAngleStabilizer`. -/
@[simp] theorem mem_affineAngleStabilizer_iff (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) :
    T ∈ affineAngleStabilizer d ↔ PreservesAffineAngle d T := by
  have _ := d.u; exact Iff.rfl

/-- Identity-component affine transformation subgroup `ℝ² ⋊ (ℝ_{>0})²` preserving the positive
reference ray directions `ℝ_{>0} u` and `ℝ_{>0} v`. -/
def affineRayStabilizer (d : RefDirections) : Subgroup (Plane ≃ᵃ[ℝ] Plane) where
  carrier := {T | T.linear ∈ rayStabilizer d}
  one_mem' := (rayStabilizer d).one_mem
  mul_mem' h₁ h₂ := (rayStabilizer d).mul_mem h₁ h₂
  inv_mem' h := (rayStabilizer d).inv_mem h

/-- Membership characterization for `affineRayStabilizer`. -/
@[simp] theorem mem_affineRayStabilizer_iff (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) :
    T ∈ affineRayStabilizer d ↔ T.linear ∈ rayStabilizer d := by
  have _ := d.u; exact Iff.rfl

/-- The affine ray stabilizer lies inside the component-fixing affine angle stabilizer. -/
theorem affineRayStabilizer_le_affineAngleStabilizer (d : RefDirections) :
    affineRayStabilizer d ≤ affineAngleStabilizer d :=
  fun _ hT => rayStabilizer_le_linearAngleStabilizer d hT

/-- The component-fixing affine angle stabilizer lies inside the full affine angle stabilizer. -/
theorem affineAngleStabilizer_le_fullAffineAngleStabilizer (d : RefDirections) :
    affineAngleStabilizer d ≤ fullAffineAngleStabilizer d :=
  fun _ hT => linearAngleStabilizer_le_fullLinearAngleStabilizer d hT

/-- Diagonal scaling pairs `(α, β) ∈ ℝ²` with `α * β > 0`. -/
@[ext] structure SameSignPairs where
  /-- First eigenvalue `α` along `u`. -/ fst : ℝ
  /-- Second eigenvalue `β` along `v`. -/ snd : ℝ
  /-- Positivity of the product `α * β > 0`. -/ prod_pos : 0 < fst * snd

/-- Diagonal scaling pairs `(α, β) ∈ (ℝ_{>0})²`. -/
@[ext] structure PosPairs where
  /-- First positive eigenvalue `α > 0` along `u`. -/ fst : ℝ
  /-- Second positive eigenvalue `β > 0` along `v`. -/ snd : ℝ
  /-- Positivity `α > 0`. -/ fst_pos : 0 < fst
  /-- Positivity `β > 0`. -/ snd_pos : 0 < snd

instance : Group SameSignPairs where
  mul p q := ⟨p.fst * q.fst, p.snd * q.snd, by
    have h : (p.fst * q.fst) * (p.snd * q.snd) = (p.fst * p.snd) * (q.fst * q.snd) := by ring
    rw [h]; exact mul_pos p.prod_pos q.prod_pos⟩
  mul_assoc _ _ _ := SameSignPairs.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one := ⟨1, 1, by norm_num⟩
  one_mul _ := SameSignPairs.ext (one_mul _) (one_mul _)
  mul_one _ := SameSignPairs.ext (mul_one _) (mul_one _)
  inv p := ⟨p.fst⁻¹, p.snd⁻¹, by rw [← mul_inv_rev, mul_comm]; exact inv_pos.mpr p.prod_pos⟩
  inv_mul_cancel p := SameSignPairs.ext
    (inv_mul_cancel₀ (left_ne_zero_of_mul (ne_of_gt p.prod_pos)))
    (inv_mul_cancel₀ (right_ne_zero_of_mul (ne_of_gt p.prod_pos)))

instance : Group PosPairs where
  mul p q :=
    ⟨p.fst * q.fst, p.snd * q.snd, mul_pos p.fst_pos q.fst_pos, mul_pos p.snd_pos q.snd_pos⟩
  mul_assoc _ _ _ := PosPairs.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one := ⟨1, 1, zero_lt_one, zero_lt_one⟩
  one_mul _ := PosPairs.ext (one_mul _) (one_mul _)
  mul_one _ := PosPairs.ext (mul_one _) (mul_one _)
  inv p := ⟨p.fst⁻¹, p.snd⁻¹, inv_pos.mpr p.fst_pos, inv_pos.mpr p.snd_pos⟩
  inv_mul_cancel p := PosPairs.ext
    (inv_mul_cancel₀ (ne_of_gt p.fst_pos)) (inv_mul_cancel₀ (ne_of_gt p.snd_pos))

private theorem linearStabilizer_ext {d : RefDirections} {e₁ e₂ : Plane ≃ₗ[ℝ] Plane}
    (hu : e₁ d.u = e₂ d.u) (hv : e₁ d.v = e₂ d.v) : e₁ = e₂ := by
  ext w
  have heq : e₁ w = e₂ w := smul_right_injective Plane d.det_ne_zero (by
    dsimp only
    rw [← map_smul, ← map_smul, detFinTwo_cramer d.u d.v w, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, hu, hv])
  exact congrFun heq _

private theorem diagLinearEquiv_comp (d : RefDirections) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    (diagLinearEquiv d hα₁ hβ₁) * (diagLinearEquiv d hα₂ hβ₂) =
      diagLinearEquiv d (mul_ne_zero hα₁ hα₂) (mul_ne_zero hβ₁ hβ₂) := by
  apply linearStabilizer_ext (d := d)
  · change diagLinearEquiv d hα₁ hβ₁ (diagLinearEquiv d hα₂ hβ₂ d.u) = _
    rw [diagLinearEquiv_u, map_smul, diagLinearEquiv_u, diagLinearEquiv_u, smul_smul, mul_comm]
  · change diagLinearEquiv d hα₁ hβ₁ (diagLinearEquiv d hα₂ hβ₂ d.v) = _
    rw [diagLinearEquiv_v, map_smul, diagLinearEquiv_v, diagLinearEquiv_v, smul_smul, mul_comm]

private theorem diagLinearEquiv_left_inv_pair (d : RefDirections) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    Projectivization.detFinTwo (diagLinearEquiv d hα hβ d.u) d.v /
        Projectivization.detFinTwo d.u d.v = α ∧
      Projectivization.detFinTwo d.u (diagLinearEquiv d hα hβ d.v) /
        Projectivization.detFinTwo d.u d.v = β := by
  refine ⟨?_, ?_⟩
  · rw [diagLinearEquiv_u, Projectivization.detFinTwo_smul_left,
      mul_div_cancel_right₀ _ d.det_ne_zero]
  · rw [diagLinearEquiv_v, Projectivization.detFinTwo_smul_right,
      mul_div_cancel_right₀ _ d.det_ne_zero]

private theorem diagLinearEquiv_right_inv_eq (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hu : e d.u = α • d.u) (hv : e d.v = β • d.v) :
    ∃ (hα' : Projectivization.detFinTwo (e d.u) d.v / Projectivization.detFinTwo d.u d.v ≠ 0)
      (hβ' : Projectivization.detFinTwo d.u (e d.v) / Projectivization.detFinTwo d.u d.v ≠ 0),
      diagLinearEquiv d hα' hβ' = e := by
  have h1 : Projectivization.detFinTwo (e d.u) d.v / Projectivization.detFinTwo d.u d.v = α := by
    rw [hu, Projectivization.detFinTwo_smul_left, mul_div_cancel_right₀ _ d.det_ne_zero]
  have h2 : Projectivization.detFinTwo d.u (e d.v) / Projectivization.detFinTwo d.u d.v = β := by
    rw [hv, Projectivization.detFinTwo_smul_right, mul_div_cancel_right₀ _ d.det_ne_zero]
  refine ⟨h1 ▸ hα, h2 ▸ hβ, linearStabilizer_ext (d := d) ?_ ?_⟩
  · rw [diagLinearEquiv_u, h1, hu]
  · rw [diagLinearEquiv_v, h2, hv]

/-- Canonical group isomorphism `(ℝˣ × ℝˣ) ≃* fullLinearAngleStabilizer d` for the full linear
angle stabilizer (including reflections `α * β < 0`). -/
def unitsPairsMulEquivFullLinearStabilizer (d : RefDirections) :
    (ℝˣ × ℝˣ) ≃* fullLinearAngleStabilizer d where
  toFun p :=
    ⟨diagLinearEquiv d p.1.ne_zero p.2.ne_zero,
      (preservesAffineAngleOnlyLinear_iff_exists_smul d _).mpr
        ⟨p.1, p.2, p.1.ne_zero, p.2.ne_zero, diagLinearEquiv_u _ _ _, diagLinearEquiv_v _ _ _⟩⟩
  invFun e :=
    (Units.mk0 (Projectivization.detFinTwo (e.1 d.u) d.v / Projectivization.detFinTwo d.u d.v) (by
      obtain ⟨α, β, hα, _, hu, _⟩ := (preservesAffineAngleOnlyLinear_iff_exists_smul d e.1).mp e.2
      rw [hu, Projectivization.detFinTwo_smul_left, mul_div_cancel_right₀ _ d.det_ne_zero]
      exact hα),
    Units.mk0 (Projectivization.detFinTwo d.u (e.1 d.v) / Projectivization.detFinTwo d.u d.v) (by
      obtain ⟨α, β, _, hβ, _, hv⟩ := (preservesAffineAngleOnlyLinear_iff_exists_smul d e.1).mp e.2
      rw [hv, Projectivization.detFinTwo_smul_right, mul_div_cancel_right₀ _ d.det_ne_zero]
      exact hβ))
  left_inv p := by
    obtain ⟨h1, h2⟩ := diagLinearEquiv_left_inv_pair d p.1.ne_zero p.2.ne_zero
    exact Prod.ext (Units.ext h1) (Units.ext h2)
  right_inv e := by
    obtain ⟨α, β, hα, hβ, hu, hv⟩ := (preservesAffineAngleOnlyLinear_iff_exists_smul d e.1).mp e.2
    obtain ⟨_, _, h⟩ := diagLinearEquiv_right_inv_eq d e.1 hα hβ hu hv
    exact Subtype.ext h
  map_mul' p q := by
    apply Subtype.ext; dsimp only [Subgroup.coe_mul]
    exact (diagLinearEquiv_comp d p.1.ne_zero p.2.ne_zero q.1.ne_zero q.2.ne_zero).symm

/-- Group isomorphism `SameSignPairs ≃* linearAngleStabilizer d` for the component-fixing
(orientation-preserving) linear stabilizer. -/
def sameSignPairsMulEquivLinearStabilizer (d : RefDirections) :
    SameSignPairs ≃* linearAngleStabilizer d where
  toFun p :=
    ⟨diagLinearEquiv d (left_ne_zero_of_mul (ne_of_gt p.prod_pos))
        (right_ne_zero_of_mul (ne_of_gt p.prod_pos)),
      (preservesAffineAngleLinear_iff_exists_smul d _).mpr
        ⟨p.fst, p.snd, p.prod_pos, diagLinearEquiv_u _ _ _, diagLinearEquiv_v _ _ _⟩⟩
  invFun e :=
    ⟨Projectivization.detFinTwo (e.1 d.u) d.v / Projectivization.detFinTwo d.u d.v,
      Projectivization.detFinTwo d.u (e.1 d.v) / Projectivization.detFinTwo d.u d.v, by
      obtain ⟨α, β, hαβ, hu, hv⟩ := (preservesAffineAngleLinear_iff_exists_smul d e.1).mp e.2
      rw [hu, Projectivization.detFinTwo_smul_left, mul_div_cancel_right₀ _ d.det_ne_zero,
        hv, Projectivization.detFinTwo_smul_right, mul_div_cancel_right₀ _ d.det_ne_zero]
      exact hαβ⟩
  left_inv p := by
    obtain ⟨h1, h2⟩ := diagLinearEquiv_left_inv_pair d
      (left_ne_zero_of_mul (ne_of_gt p.prod_pos)) (right_ne_zero_of_mul (ne_of_gt p.prod_pos))
    exact SameSignPairs.ext h1 h2
  right_inv e := by
    obtain ⟨α, β, hαβ, hu, hv⟩ := (preservesAffineAngleLinear_iff_exists_smul d e.1).mp e.2
    obtain ⟨_, _, h⟩ := diagLinearEquiv_right_inv_eq d e.1
      (left_ne_zero_of_mul (ne_of_gt hαβ)) (right_ne_zero_of_mul (ne_of_gt hαβ)) hu hv
    exact Subtype.ext h
  map_mul' p q := by
    apply Subtype.ext; dsimp only [Subgroup.coe_mul]
    exact (diagLinearEquiv_comp d _ _ _ _).symm

/-- Group isomorphism `PosPairs ≃* rayStabilizer d` for the ray-preserving identity component. -/
def posPairsMulEquivRayStabilizer (d : RefDirections) :
    PosPairs ≃* rayStabilizer d where
  toFun p :=
    ⟨diagLinearEquiv d (ne_of_gt p.fst_pos) (ne_of_gt p.snd_pos),
      ⟨p.fst, p.snd, p.fst_pos, p.snd_pos, diagLinearEquiv_u _ _ _, diagLinearEquiv_v _ _ _⟩⟩
  invFun e :=
    ⟨Projectivization.detFinTwo (e.1 d.u) d.v / Projectivization.detFinTwo d.u d.v,
      Projectivization.detFinTwo d.u (e.1 d.v) / Projectivization.detFinTwo d.u d.v, by
      obtain ⟨α, β, hα, hβ, hu, hv⟩ := (mem_rayStabilizer_iff d e.1).mp e.2
      rw [hu, Projectivization.detFinTwo_smul_left, mul_div_cancel_right₀ _ d.det_ne_zero]
      exact hα, by
      obtain ⟨α, β, hα, hβ, hu, hv⟩ := (mem_rayStabilizer_iff d e.1).mp e.2
      rw [hv, Projectivization.detFinTwo_smul_right, mul_div_cancel_right₀ _ d.det_ne_zero]
      exact hβ⟩
  left_inv p := by
    obtain ⟨h1, h2⟩ := diagLinearEquiv_left_inv_pair d (ne_of_gt p.fst_pos) (ne_of_gt p.snd_pos)
    exact PosPairs.ext h1 h2
  right_inv e := by
    obtain ⟨α, β, hα, hβ, hu, hv⟩ := (mem_rayStabilizer_iff d e.1).mp e.2
    obtain ⟨_, _, h⟩ := diagLinearEquiv_right_inv_eq d e.1 (ne_of_gt hα) (ne_of_gt hβ) hu hv
    exact Subtype.ext h
  map_mul' p q := by
    apply Subtype.ext; dsimp only [Subgroup.coe_mul]
    exact (diagLinearEquiv_comp d _ _ _ _).symm

/-- Action of `ℝˣ × ℝˣ` on the translation group `Multiplicative Plane`. -/
def unitsPairsAction (d : RefDirections) : (ℝˣ × ℝˣ) →* MulAut (Multiplicative Plane) where
  toFun p := AddEquiv.toMultiplicative ((unitsPairsMulEquivFullLinearStabilizer d p).1.toAddEquiv)
  map_one' := by ext x; simp only [map_one, OneMemClass.coe_one, MulAut.one_apply]; rfl
  map_mul' p q := by ext x; simp only [map_mul, Subgroup.coe_mul, MulAut.mul_apply]; rfl

/-- Action of `SameSignPairs` on the translation group `Multiplicative Plane`. -/
def sameSignPairsAction (d : RefDirections) : SameSignPairs →* MulAut (Multiplicative Plane) where
  toFun p := AddEquiv.toMultiplicative ((sameSignPairsMulEquivLinearStabilizer d p).1.toAddEquiv)
  map_one' := by ext x; simp only [map_one, OneMemClass.coe_one, MulAut.one_apply]; rfl
  map_mul' p q := by ext x; simp only [map_mul, Subgroup.coe_mul, MulAut.mul_apply]; rfl

/-- Action of `PosPairs` on the translation group `Multiplicative Plane`. -/
def posPairsAction (d : RefDirections) : PosPairs →* MulAut (Multiplicative Plane) where
  toFun p := AddEquiv.toMultiplicative ((posPairsMulEquivRayStabilizer d p).1.toAddEquiv)
  map_one' := by ext x; simp only [map_one, OneMemClass.coe_one, MulAut.one_apply]; rfl
  map_mul' p q := by ext x; simp only [map_mul, Subgroup.coe_mul, MulAut.mul_apply]; rfl

private def mkAffineFromLinearAndShift (e : Plane ≃ₗ[ℝ] Plane) (b : Plane) : Plane ≃ᵃ[ℝ] Plane where
  toFun x := e x + b
  invFun y := e.symm (y - b)
  left_inv x := by simp
  right_inv y := by simp
  linear := e
  map_vadd' p v := by
    simp only [vadd_eq_add]
    change e (v + p) + b = e v + (e p + b)
    rw [map_add]; abel

private def affineSubgroupMulEquivSemidirect {G : Type*} [Group G]
    (H : Subgroup (Plane ≃ₗ[ℝ] Plane)) (φ : G ≃* H)
    (act : G →* MulAut (Multiplicative Plane))
    (hact : ∀ g x, act g x =
      Multiplicative.ofAdd ((φ g).1 (Multiplicative.toAdd x)))
    (K : Subgroup (Plane ≃ᵃ[ℝ] Plane))
    (hK : ∀ T : Plane ≃ᵃ[ℝ] Plane, T ∈ K ↔ T.linear ∈ H) :
    (Multiplicative Plane ⋊[act] G) ≃* K where
  toFun s :=
    ⟨mkAffineFromLinearAndShift (φ s.right).1 (Multiplicative.toAdd s.left),
      (hK _).mpr (φ s.right).2⟩
  invFun T := ⟨Multiplicative.ofAdd (T.1 0), φ.symm ⟨T.1.linear, (hK T.1).mp T.2⟩⟩
  left_inv s := by apply SemidirectProduct.ext <;> simp [mkAffineFromLinearAndShift]
  right_inv T := by
    refine Subtype.ext (AffineEquiv.ext fun x => ?_)
    have hlin : (φ (φ.symm ⟨T.1.linear, (hK T.1).mp T.2⟩)).1 = T.1.linear := by simp
    dsimp [mkAffineFromLinearAndShift]; rw [hlin]
    have hx : T.1 x = T.1 (x +ᵥ (0 : Plane)) := by simp
    rw [hx, T.1.map_vadd, vadd_eq_add]
  map_mul' s₁ s₂ := by
    refine Subtype.ext (AffineEquiv.ext fun x => ?_)
    rw [SemidirectProduct.mul_def]; dsimp [mkAffineFromLinearAndShift]; rw [map_mul, hact]
    change (φ s₁.right).1 ((φ s₂.right).1 x) +
      (Multiplicative.toAdd s₁.left + (φ s₁.right).1 (Multiplicative.toAdd s₂.left)) =
      (φ s₁.right).1 ((φ s₂.right).1 x + Multiplicative.toAdd s₂.left) +
        Multiplicative.toAdd s₁.left
    rw [map_add]; abel

/-- Canonical semidirect product isomorphism `ℝ² ⋊ (ℝˣ × ℝˣ) ≃* fullAffineAngleStabilizer d`
for the full affine angle stabilizer (allowing reflections `α * β < 0`). -/
def fullAffineAngleStabilizerMulEquivUnitsSemidirect (d : RefDirections) :
    (Multiplicative Plane ⋊[unitsPairsAction d] (ℝˣ × ℝˣ)) ≃*
      fullAffineAngleStabilizer d :=
  affineSubgroupMulEquivSemidirect (fullLinearAngleStabilizer d)
    (unitsPairsMulEquivFullLinearStabilizer d) (unitsPairsAction d)
    (fun _ _ => rfl) (fullAffineAngleStabilizer d) (fun _ => Iff.rfl)

/-- Semidirect product isomorphism `ℝ² ⋊ SameSignPairs ≃* affineAngleStabilizer d` for the
component-fixing (orientation-preserving) affine angle stabilizer. -/
def affineAngleStabilizerMulEquivSameSignSemidirect (d : RefDirections) :
    (Multiplicative Plane ⋊[sameSignPairsAction d] SameSignPairs) ≃*
      affineAngleStabilizer d :=
  affineSubgroupMulEquivSemidirect (linearAngleStabilizer d)
    (sameSignPairsMulEquivLinearStabilizer d) (sameSignPairsAction d)
    (fun _ _ => rfl) (affineAngleStabilizer d) (fun _ => Iff.rfl)

/-- Semidirect product isomorphism `ℝ² ⋊ PosPairs ≃* affineRayStabilizer d` for the
ray-preserving identity component. -/
def affineRayStabilizerMulEquivPosSemidirect (d : RefDirections) :
    (Multiplicative Plane ⋊[posPairsAction d] PosPairs) ≃*
      affineRayStabilizer d :=
  affineSubgroupMulEquivSemidirect (rayStabilizer d)
    (posPairsMulEquivRayStabilizer d) (posPairsAction d)
    (fun _ _ => rfl) (affineRayStabilizer d) (fun _ => Iff.rfl)

/-- Unconditional non-vacuity witness: the non-identity affine transformation
`x ↦ diag(2, 3) x + (1, -2)` lies in all three nested affine stabilizer groups for
`RefDirections.std` and preserves the `(u, v)`-affine angle on a concrete non-degenerate
configuration of points. -/
theorem transformationGroups_nonvacuity :
    ∃ T : Plane ≃ᵃ[ℝ] Plane,
      T ≠ AffineEquiv.refl ℝ Plane ∧
      T ∈ affineRayStabilizer RefDirections.std ∧
      T ∈ affineAngleStabilizer RefDirections.std ∧
      T ∈ fullAffineAngleStabilizer RefDirections.std ∧
      affineAngle RefDirections.std (T (mkPt 0 0)) (T (mkPt 1 1)) (T (mkPt 1 2)) =
        affineAngle RefDirections.std (mkPt 0 0) (mkPt 1 1) (mkPt 1 2) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  set e := diagLinearEquiv RefDirections.std h2 h3
  set T := mkAffineFromLinearAndShift e (mkPt 1 (-2))
  have hne : T ≠ AffineEquiv.refl ℝ Plane := by
    intro h
    have h0 := congrArg (fun f : Plane ≃ᵃ[ℝ] Plane => f 0 0) h
    have hT0 : T 0 = mkPt 1 (-2) := by
      change e 0 + mkPt 1 (-2) = mkPt 1 (-2); rw [map_zero, zero_add]
    rw [hT0] at h0; simp only [AffineEquiv.refl_apply, Pi.zero_apply, mkPt_zero] at h0
    norm_num at h0
  have hray : T ∈ affineRayStabilizer RefDirections.std :=
    ⟨2, 3, by norm_num, by norm_num,
      diagLinearEquiv_u RefDirections.std h2 h3, diagLinearEquiv_v RefDirections.std h2 h3⟩
  have hang := affineRayStabilizer_le_affineAngleStabilizer RefDirections.std hray
  refine ⟨T, hne, hray, hang,
    affineAngleStabilizer_le_fullAffineAngleStabilizer RefDirections.std hang,
    affineAngle_preservesAffineAngle RefDirections.std hang
      (by simp [Projectivization.detFinTwo_def]) (by simp [Projectivization.detFinTwo_def])
      (by simp [Projectivization.detFinTwo_def]) (by simp [Projectivization.detFinTwo_def]) ?_⟩
  simp [sameComponent_iff, canonicalSlopeRatio_def, Projectivization.detFinTwo_def]

end

end Papers.arxiv_2603_22218
