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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_22218.Defs
public import Papers.arxiv_2603_22218.IsopticHyperbolas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Theorem for Hyperbolas, Radical Axis, and Radical Center

This module formalizes Section 6 of Masanori Nakazato, *Affine Angles via Area Cross Ratio and
Isoptic Hyperbolas* (`arXiv:2603.22218v2`), establishing the hyperbolic power theorem, the three
power conventions, the radical axis and radical center theorems for hyperbolas with parallel
asymptotes, an explicit counterexample for unequal scaling constants `|κ₁| ≠ |κ₂|`, and
unconditional non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_22218.hyperbolicCoreQuantity`, `shiftedHyperbolicCore`:
  the hyperbolic core quantity `p * q - κ` and its shifted-center form `(p - x₀) * (q - y₀) - κ`.
* `Papers.arxiv_2603_22218.normalizeLinearEquiv`, `normalizeToRectangularEquiv`,
  `lem_affine_normalize`, `isopticHyperbola_affine_normalize`:
  explicit affine equivalence normalizing a hyperbola (and in particular an isoptic hyperbola) with
  center `C` and asymptote directions `(d.u, d.v)` to rectangular form `x * y = κ`.
* `Papers.arxiv_2603_22218.parallelogramArea`, `asympProj1`, `asympProj2`, `projectedArea1`,
  `projectedArea2`, `asympSymmetricArea`:
  asymptotic projections and asymptotic symmetric area `S_{P, A}`.
* `Papers.arxiv_2603_22218.prop_one_sided_determinacy`:
  one-sided determinacy `S_{P, A} * S_{P, B} = S(P, A₁) * S(P, B₁) = S(P, A₂) * S(P, B₂)`.
* `Papers.arxiv_2603_22218.hyperbolicPower`, `thm_hyperbolic_power`,
  `thm_hyperbolic_power_of_pos`, `hyperbolicPower_convention_secant_exists`,
  `hyperbolicPower_convention_line_independent`, `hyperbolicPower_convention_sign_classification`,
  `hyperbolicPower_real_tangent_exists`:
  power theorem for hyperbolas `S_{P, A} * S_{P, B} = |κ| * |p * q - κ|`, the three power
  conventions, and real tangent existence.
* `Papers.arxiv_2603_22218.shiftedHyperbolicPower`, `shiftedHyperbolicCore_sub_eq`,
  `thm_hyperbolic_radical_axis`, `thm_hyperbolic_radical_axis_chord`,
  `thm_hyperbolic_radical_center`, `existsUnique_hyperbolic_radical_center`,
  `hyperbolicCoreAlong`, `hyperbolicPowerAlong`, `thm_hyperbolic_radical_axis_refDirections`,
  `thm_hyperbolic_radical_axis_chord_refDirections`, `thm_hyperbolic_radical_center_refDirections`,
  `existsUnique_hyperbolic_radical_center_refDirections`:
  radical axis, common-chord characterization, concurrency, and unique radical center for
  hyperbolas with asymptotes parallel to the coordinate axes or arbitrary `d : RefDirections`.
* `Papers.arxiv_2603_22218.erratum_radical_axis_unequal_kappa_example`:
  concrete witness showing that on the common chord of two intersecting hyperbolas with
  `|κ₁| ≠ |κ₂|`, the core quantities agree while `shiftedHyperbolicPower` disagrees.
* `Papers.arxiv_2603_22218.hyperbolicPower_nonvacuity`,
  `Papers.arxiv_2603_22218.hyperbolicPower_refDirections_nonvacuity`:
  concrete non-degenerate witnesses for affine normalization of isoptic hyperbolas, the hyperbolic
  power theorem, the common-chord radical axis theorem, and the unique radical center theorem.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Convention (`affine-angles-acr.tex:1555-1568`): `hyperbolicPower_convention_secant_exists`,
  `hyperbolicPower_convention_line_independent`, `hyperbolicPower_convention_sign_classification`.
* Definition 7 (Hyperbolic core quantity, `affine-angles-acr.tex:1583-1592`):
  `hyperbolicCoreQuantity`, `shiftedHyperbolicCore`, `hyperbolicCoreAlong`.
* Lemma 5 (Normalization to a rectangular hyperbola, `affine-angles-acr.tex:1594-1604`):
  `normalizeToRectangularEquiv`, `lem_affine_normalize`, `isopticHyperbola_affine_normalize`.
* Definition 8 (Asymptotic symmetric area, `affine-angles-acr.tex:1606-1621`):
  `parallelogramArea`, `asympProj1`, `asympProj2`, `projectedArea1`, `projectedArea2`,
  `asympSymmetricArea`.
* Proposition 9 (One-sided determinacy, `affine-angles-acr.tex:1623-1681`):
  `prop_one_sided_determinacy`.
* Theorem 6.1 & Remark 13 (`affine-angles-acr.tex:1719-1828`): `hyperbolicPower`,
  `thm_hyperbolic_power`, `thm_hyperbolic_power_of_pos`, `hyperbolicPower_real_tangent_exists`.
* Theorem 6.2 (Hyperbolic radical axis, `affine-angles-acr.tex:1831-1857`):
  `shiftedHyperbolicPower`, `thm_hyperbolic_radical_axis`, `thm_hyperbolic_radical_axis_chord`,
  `hyperbolicPowerAlong`, `thm_hyperbolic_radical_axis_refDirections`,
  `thm_hyperbolic_radical_axis_chord_refDirections`.
* Theorem 6.3 (Hyperbolic radical center, `affine-angles-acr.tex:1898-1921`):
  `thm_hyperbolic_radical_center`, `existsUnique_hyperbolic_radical_center`,
  `thm_hyperbolic_radical_center_refDirections`,
  `existsUnique_hyperbolic_radical_center_refDirections`.

## Formalization notes

See `README.md` (`## Formalization Notes`, items 4–5: radical axis and radical center equality
for `shiftedHyperbolicPower` requires `|κ₁| = |κ₂|`, whereas equality of `shiftedHyperbolicCore`
holds unconditionally, witnessed by `erratum_radical_axis_unequal_kappa_example`; `|κ|` factor for
negative `κ` in Theorem 6.1; sharp tangent existence condition `κ * (p * q - κ) < 0`).
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ### Section 6.1: Hyperbolic Core Quantity and Affine Normalization -/

/-- The hyperbolic core quantity `p * q - κ` of a point `P = (p, q)` with respect to the
rectangular hyperbola `x * y = κ`. -/
def hyperbolicCoreQuantity (κ : ℝ) (P : Plane) : ℝ :=
  P 0 * P 1 - κ

/-- Defining formula for `hyperbolicCoreQuantity`. -/
theorem hyperbolicCoreQuantity_def (κ : ℝ) (P : Plane) :
    hyperbolicCoreQuantity κ P = P 0 * P 1 - κ := by
  delta hyperbolicCoreQuantity; rfl

/-- Evaluating `hyperbolicCoreQuantity` at `mkPt p q`. -/
@[simp] theorem hyperbolicCoreQuantity_mkPt (κ p q : ℝ) :
    hyperbolicCoreQuantity κ (mkPt p q) = p * q - κ := by
  simp [hyperbolicCoreQuantity_def]

/-- The shifted hyperbolic core quantity `(p - x₀) * (q - y₀) - κ` for a hyperbola centered at
`(x₀, y₀)` with coordinate asymptotes. -/
def shiftedHyperbolicCore (x₀ y₀ κ : ℝ) (P : Plane) : ℝ :=
  (P 0 - x₀) * (P 1 - y₀) - κ

/-- Defining formula for `shiftedHyperbolicCore`. -/
theorem shiftedHyperbolicCore_def (x₀ y₀ κ : ℝ) (P : Plane) :
    shiftedHyperbolicCore x₀ y₀ κ P = (P 0 - x₀) * (P 1 - y₀) - κ := by
  delta shiftedHyperbolicCore; rfl

/-- Evaluating `shiftedHyperbolicCore` at `mkPt p q`. -/
@[simp] theorem shiftedHyperbolicCore_mkPt (x₀ y₀ κ p q : ℝ) :
    shiftedHyperbolicCore x₀ y₀ κ (mkPt p q) = (p - x₀) * (q - y₀) - κ := by
  simp [shiftedHyperbolicCore_def]

/-- At center `(0, 0)`, `shiftedHyperbolicCore` reduces to `hyperbolicCoreQuantity`. -/
@[simp] theorem shiftedHyperbolicCore_zero (κ : ℝ) (P : Plane) :
    shiftedHyperbolicCore 0 0 κ P = hyperbolicCoreQuantity κ P := by
  simp [shiftedHyperbolicCore_def, hyperbolicCoreQuantity_def]

/-- Linear coordinate equivalence expressing a vector in the basis `(d.u, d.v)`. -/
def normalizeLinearEquiv (d : RefDirections) : Plane ≃ₗ[ℝ] Plane where
  toFun W :=
    mkPt (Projectivization.detFinTwo W d.v / Projectivization.detFinTwo d.u d.v)
      (Projectivization.detFinTwo d.u W / Projectivization.detFinTwo d.u d.v)
  map_add' W₁ W₂ := by
    apply plane_ext <;>
    · simp only [mkPt_zero, mkPt_one, Projectivization.detFinTwo_def, Pi.add_apply]
      ring
  map_smul' c W := by
    apply plane_ext <;>
    · simp only [mkPt_zero, mkPt_one, Projectivization.detFinTwo_def, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring
  invFun Y := Y 0 • d.u + Y 1 • d.v
  left_inv W := by
    have hΔ : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
    rw [Projectivization.detFinTwo_def] at hΔ
    have hΔ' : d.v 1 * d.u 0 - d.v 0 * d.u 1 ≠ 0 := by
      intro h0; apply hΔ; linarith
    apply plane_ext
    · simp only [mkPt_zero, mkPt_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Projectivization.detFinTwo_def]
      field_simp [hΔ, hΔ']
      ring
    · simp only [mkPt_zero, mkPt_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Projectivization.detFinTwo_def]
      field_simp [hΔ, hΔ']
      ring
  right_inv Y := by
    have hΔ : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
    rw [Projectivization.detFinTwo_def] at hΔ
    have hΔ'' : d.u 0 * d.v 1 - d.v 0 * d.u 1 ≠ 0 := by
      intro h0; apply hΔ; linarith
    apply plane_ext
    · simp only [mkPt_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Projectivization.detFinTwo_def]
      field_simp [hΔ, hΔ'']
      ring
    · simp only [mkPt_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Projectivization.detFinTwo_def]
      field_simp [hΔ, hΔ'']
      ring

/-- Explicit affine equivalence normalizing coordinates with origin `C` and asymptote directions
`(d.u, d.v)` to the standard coordinate axes. -/
def normalizeToRectangularEquiv (C : Plane) (d : RefDirections) : Plane ≃ᵃ[ℝ] Plane where
  toFun X := normalizeLinearEquiv d (X - C)
  invFun Y := C + (normalizeLinearEquiv d).symm Y
  left_inv X := by
    dsimp only
    rw [(normalizeLinearEquiv d).symm_apply_apply]
    exact add_sub_cancel C X
  right_inv Y := by
    dsimp only
    rw [add_sub_cancel_left, (normalizeLinearEquiv d).apply_symm_apply]
  linear := normalizeLinearEquiv d
  map_vadd' X v := by
    rw [vadd_eq_add, vadd_eq_add]
    exact (congrArg (normalizeLinearEquiv d) (add_sub_assoc v X C)).trans (map_add _ _ _)

/-- Forward action of `normalizeToRectangularEquiv`. -/
theorem normalizeToRectangularEquiv_apply (C : Plane) (d : RefDirections) (X : Plane) :
    normalizeToRectangularEquiv C d X =
      mkPt (Projectivization.detFinTwo (X - C) d.v / Projectivization.detFinTwo d.u d.v)
        (Projectivization.detFinTwo d.u (X - C) / Projectivization.detFinTwo d.u d.v) := by rfl

/-- Inverse action of `normalizeToRectangularEquiv`. -/
theorem normalizeToRectangularEquiv_symm_apply (C : Plane) (d : RefDirections) (Y : Plane) :
    (normalizeToRectangularEquiv C d).symm Y = C + Y 0 • d.u + Y 1 • d.v := by
  change C + (Y 0 • d.u + Y 1 • d.v) = C + Y 0 • d.u + Y 1 • d.v
  rw [add_assoc]

/-- Lemma 5 (`affine-angles-acr.tex:1594-1604`): `normalizeToRectangularEquiv C d` sends the center
`C` to `(0, 0)`, maps the asymptote lines `C + ℝ • d.u` and `C + ℝ • d.v` to the coordinate axes,
and transforms the hyperbola with center `C` and asymptotes parallel to `(d.u, d.v)` to the
rectangular hyperbola `x * y = κ`. -/
theorem lem_affine_normalize (C : Plane) (d : RefDirections) {κ : ℝ} (hκ : κ ≠ 0) :
    κ ≠ 0 ∧
      normalizeToRectangularEquiv C d C = mkPt 0 0 ∧
      (∀ t : ℝ, normalizeToRectangularEquiv C d (C + t • d.u) = mkPt t 0) ∧
      (∀ t : ℝ, normalizeToRectangularEquiv C d (C + t • d.v) = mkPt 0 t) ∧
      (∀ X : Plane,
        shiftedHyperbolicCore 0 0 κ (normalizeToRectangularEquiv C d X) = 0 ↔
          (Projectivization.detFinTwo (X - C) d.v / Projectivization.detFinTwo d.u d.v) *
            (Projectivization.detFinTwo d.u (X - C) / Projectivization.detFinTwo d.u d.v) = κ) := by
  have hΔ : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
  refine ⟨hκ, ?_, ?_, ?_, ?_⟩
  · rw [normalizeToRectangularEquiv_apply, sub_self, Projectivization.detFinTwo_zero_left,
      Projectivization.detFinTwo_zero_right, zero_div]
  · intro t
    rw [normalizeToRectangularEquiv_apply, add_sub_cancel_left,
      Projectivization.detFinTwo_smul_left, mul_div_cancel_right₀ t hΔ]
    have hself : Projectivization.detFinTwo d.u (t • d.u) = 0 := by
      rw [Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_self, mul_zero]
    rw [hself, zero_div]
  · intro t
    rw [normalizeToRectangularEquiv_apply, add_sub_cancel_left,
      Projectivization.detFinTwo_smul_right, mul_div_cancel_right₀ t hΔ]
    have hself : Projectivization.detFinTwo (t • d.v) d.v = 0 := by
      rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_self, mul_zero]
    rw [hself, zero_div]
  · intro X
    rw [shiftedHyperbolicCore_def, normalizeToRectangularEquiv_apply]
    simp only [mkPt_zero, mkPt_one, sub_zero, sub_eq_zero]

/-- Affine normalization of a non-degenerate isoptic hyperbola: under
`normalizeToRectangularEquiv (isopticCenter d A B θ) d`, the isoptic hyperbola
`isopticHyperbolaEq d A B θ` transforms to the rectangular hyperbola `x * y = κ` with nonzero
constant `κ = -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)`. -/
theorem isopticHyperbola_affine_normalize (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    let C := isopticCenter d A B θ
    let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
    let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
    let κ := -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)
    κ ≠ 0 ∧
      ∀ X : Plane,
        isopticHyperbolaEq d A B θ X ↔
          hyperbolicCoreQuantity κ (normalizeToRectangularEquiv C d X) = 0 := by
  dsimp only
  set C := isopticCenter d A B θ
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  set κ := -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)
  have hκ : κ ≠ 0 := (isopticHyperbola_asymptote_tendsto_zero d hAu hAv hθ).1
  refine ⟨hκ, fun X ↦ ?_⟩
  set Y := normalizeToRectangularEquiv C d X
  have hX : X = C + Y 0 • d.u + Y 1 • d.v := by
    calc
      X = (normalizeToRectangularEquiv C d).symm Y :=
        ((normalizeToRectangularEquiv C d).symm_apply_apply X).symm
      _ = C + Y 0 • d.u + Y 1 • d.v := normalizeToRectangularEquiv_symm_apply C d Y
  conv_lhs => rw [hX]
  have hiff := isopticHyperbolaEq_center_coords_iff d A B θ (Y 0) (Y 1)
  dsimp only at hiff
  rw [hiff, hyperbolicCoreQuantity_def, sub_eq_zero]

/-! ### Section 6.2: Asymptotic Symmetric Area and One-Sided Determinacy -/

/-- Area `|det(A - P, B - P)|` of the parallelogram spanned by `PA` and `PB`. -/
def parallelogramArea (P A B : Plane) : ℝ :=
  |Projectivization.detFinTwo (A - P) (B - P)|

/-- Defining formula for `parallelogramArea`. -/
theorem parallelogramArea_def (P A B : Plane) :
    parallelogramArea P A B = |Projectivization.detFinTwo (A - P) (B - P)| := by
  delta parallelogramArea; rfl

/-- Projection of `A` onto the first coordinate asymptote `y = 0` parallel to `x = 0`. -/
def asympProj1 (A : Plane) : Plane :=
  mkPt (A 0) 0

/-- Defining formula for `asympProj1`. -/
theorem asympProj1_def (A : Plane) : asympProj1 A = mkPt (A 0) 0 := by
  delta asympProj1; rfl

/-- Evaluating `asympProj1` at `mkPt x y`. -/
@[simp] theorem asympProj1_mkPt (x y : ℝ) : asympProj1 (mkPt x y) = mkPt x 0 := by
  simp [asympProj1_def]

/-- Projection of `A` onto the second coordinate asymptote `x = 0` parallel to `y = 0`. -/
def asympProj2 (A : Plane) : Plane :=
  mkPt 0 (A 1)

/-- Defining formula for `asympProj2`. -/
theorem asympProj2_def (A : Plane) : asympProj2 A = mkPt 0 (A 1) := by
  delta asympProj2; rfl

/-- Evaluating `asympProj2` at `mkPt x y`. -/
@[simp] theorem asympProj2_mkPt (x y : ℝ) : asympProj2 (mkPt x y) = mkPt 0 y := by
  simp [asympProj2_def]

/-- Projected area `S(P, A₁)` in the first asymptotic direction. -/
def projectedArea1 (P A : Plane) : ℝ :=
  parallelogramArea P A (asympProj1 A)

/-- Defining formula for `projectedArea1`. -/
theorem projectedArea1_def (P A : Plane) :
    projectedArea1 P A = parallelogramArea P A (asympProj1 A) := by
  delta projectedArea1; rfl

/-- Projected area `S(P, A₂)` in the second asymptotic direction. -/
def projectedArea2 (P A : Plane) : ℝ :=
  parallelogramArea P A (asympProj2 A)

/-- Defining formula for `projectedArea2`. -/
theorem projectedArea2_def (P A : Plane) :
    projectedArea2 P A = parallelogramArea P A (asympProj2 A) := by
  delta projectedArea2; rfl

/-- Asymptotic symmetric area `S_{P, A} = √(S(P, A₁) * S(P, A₂))`. -/
def asympSymmetricArea (P A : Plane) : ℝ :=
  Real.sqrt (projectedArea1 P A * projectedArea2 P A)

/-- Defining formula for `asympSymmetricArea`. -/
theorem asympSymmetricArea_def (P A : Plane) :
    asympSymmetricArea P A = Real.sqrt (projectedArea1 P A * projectedArea2 P A) := by
  delta asympSymmetricArea; rfl

private theorem projectedArea1_hyperbola (κ p q α : ℝ) :
    projectedArea1 (mkPt p q) (mkPt α (κ / α)) = |(κ / α) * (p - α)| := by
  rw [projectedArea1_def, parallelogramArea_def, asympProj1_mkPt, Projectivization.detFinTwo_def]
  simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
  congr 1
  ring

private theorem projectedArea2_hyperbola {κ p q α : ℝ} (hα : α ≠ 0) :
    projectedArea2 (mkPt p q) (mkPt α (κ / α)) = |κ - α * q| := by
  rw [projectedArea2_def, parallelogramArea_def, asympProj2_mkPt, Projectivization.detFinTwo_def]
  simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
  congr 1
  field_simp [hα]
  ring

private theorem projectedArea2_hyperbola_secant {κ α β p q : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : q = κ * (α + β - p) / (α * β)) :
    projectedArea2 (mkPt p q) (mkPt α (κ / α)) = |(κ / β) * (p - α)| := by
  have ha : α * (κ * (α + β - p) / (α * β)) = κ * (α + β - p) / β := by
    field_simp [hα]
  have h1 : κ - α * (κ * (α + β - p) / (α * β)) = (κ / β) * (p - α) := by
    rw [ha]
    field_simp [hβ]
    ring
  rw [projectedArea2_hyperbola hα, hq, h1]

private theorem asympSymmetricArea_hyperbola_secant {κ α β p q : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : q = κ * (α + β - p) / (α * β)) :
    asympSymmetricArea (mkPt p q) (mkPt α (κ / α)) =
      (|κ| / Real.sqrt |α * β|) * |p - α| := by
  rw [asympSymmetricArea_def, projectedArea1_hyperbola,
    projectedArea2_hyperbola_secant hα hβ hq]
  have hprod :
      |(κ / α) * (p - α)| * |(κ / β) * (p - α)| =
        ((|κ| / Real.sqrt |α * β|) * |p - α|) ^ 2 := by
    rw [← abs_mul, mul_pow, div_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, sq_abs]
    have h_eq :
        (κ / α) * (p - α) * ((κ / β) * (p - α)) =
          (κ ^ 2 / (α * β)) * (p - α) ^ 2 := by
      field_simp [hα, hβ]
    rw [h_eq, abs_mul, abs_div, abs_sq, abs_sq]
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- Proposition 9 (`affine-angles-acr.tex:1623-1681`): for any secant through `P` meeting
`x * y = κ` at `A = (α, κ / α)` and `B = (β, κ / β)`, the product of asymptotic symmetric areas
`S_{P, A} * S_{P, B}` is determined by either single asymptotic direction alone. -/
theorem prop_one_sided_determinacy {κ α β p q : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : q = κ * (α + β - p) / (α * β)) :
    let A := mkPt α (κ / α)
    let B := mkPt β (κ / β)
    let P := mkPt p q
    asympSymmetricArea P A * asympSymmetricArea P B = projectedArea1 P A * projectedArea1 P B ∧
      asympSymmetricArea P A * asympSymmetricArea P B =
        projectedArea2 P A * projectedArea2 P B := by
  intro A B P
  have hq' : q = κ * (β + α - p) / (β * α) := by
    rw [hq]; ring
  have hSA : asympSymmetricArea P A = (|κ| / Real.sqrt |α * β|) * |p - α| :=
    asympSymmetricArea_hyperbola_secant hα hβ hq
  have hSB : asympSymmetricArea P B = (|κ| / Real.sqrt |α * β|) * |p - β| := by
    have h := asympSymmetricArea_hyperbola_secant hβ hα hq'
    rwa [mul_comm β α] at h
  have hLHS :
      asympSymmetricArea P A * asympSymmetricArea P B =
        (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
    rw [hSA, hSB]
    have hsq : Real.sqrt |α * β| * Real.sqrt |α * β| = |α * β| :=
      Real.mul_self_sqrt (abs_nonneg _)
    calc
      (|κ| / Real.sqrt |α * β|) * |p - α| * ((|κ| / Real.sqrt |α * β|) * |p - β|)
          = ((|κ| * |κ|) / (Real.sqrt |α * β| * Real.sqrt |α * β|)) *
              (|p - α| * |p - β|) := by
              ring
      _ = (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
              rw [hsq, ← abs_mul (p - α) (p - β), ← abs_mul κ κ, abs_mul_self, sq]
  have hRHS1 :
      projectedArea1 P A * projectedArea1 P B =
        (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
    calc
      projectedArea1 P A * projectedArea1 P B
          = |(κ / α) * (p - α)| * |(κ / β) * (p - β)| := by
              rw [projectedArea1_hyperbola, projectedArea1_hyperbola]
      _ = |((κ / α) * (p - α)) * ((κ / β) * (p - β))| := (abs_mul _ _).symm
      _ = |(κ ^ 2 / (α * β)) * ((p - α) * (p - β))| := by
              congr 1
              field_simp [hα, hβ]
      _ = (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
              rw [abs_mul, abs_div, abs_sq]
  have hRHS2 :
      projectedArea2 P A * projectedArea2 P B =
        (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
    calc
      projectedArea2 P A * projectedArea2 P B
          = |(κ / β) * (p - α)| * |(κ / α) * (p - β)| := by
              rw [projectedArea2_hyperbola_secant hα hβ hq,
                projectedArea2_hyperbola_secant hβ hα hq']
      _ = |((κ / β) * (p - α)) * ((κ / α) * (p - β))| := (abs_mul _ _).symm
      _ = |(κ ^ 2 / (α * β)) * ((p - α) * (p - β))| := by
              congr 1
              field_simp [hα, hβ]
      _ = (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
              rw [abs_mul, abs_div, abs_sq]
  exact ⟨hLHS.trans hRHS1.symm, hLHS.trans hRHS2.symm⟩

/-! ### Section 6.3: Power Theorem for Hyperbolas and the Three Power Conventions -/

/-- The hyperbolic power `Π(P; H) = |κ| * |p * q - κ|` of `P = (p, q)` with respect to
`x * y = κ`. -/
def hyperbolicPower (κ : ℝ) (P : Plane) : ℝ :=
  |κ| * |hyperbolicCoreQuantity κ P|

/-- Defining formula for `hyperbolicPower`. -/
theorem hyperbolicPower_def (κ : ℝ) (P : Plane) :
    hyperbolicPower κ P = |κ| * |hyperbolicCoreQuantity κ P| := by
  delta hyperbolicPower; rfl

/-- Theorem 6.1 (`affine-angles-acr.tex:1719-1744`): for any secant line through `P = (p, q)`
meeting `x * y = κ` (`κ ≠ 0`) at `A = (α, κ / α)` and `B = (β, κ / β)`, the product
`S_{P, A} * S_{P, B}` equals `|κ| * |p * q - κ|`, independent of the secant line. -/
theorem thm_hyperbolic_power {κ α β p q : ℝ} (hκ : κ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : q = κ * (α + β - p) / (α * β)) :
    let A := mkPt α (κ / α)
    let B := mkPt β (κ / β)
    let P := mkPt p q
    asympSymmetricArea P A * asympSymmetricArea P B = |κ| * |hyperbolicCoreQuantity κ P| := by
  intro A B P
  have h1 := (prop_one_sided_determinacy hα hβ hq).1
  have hcore : p * q - κ = -(κ / (α * β)) * ((p - α) * (p - β)) := by
    rw [hq]
    field_simp [hα, hβ]
    ring
  have hLHS :
      asympSymmetricArea P A * asympSymmetricArea P B =
        (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
    calc
      asympSymmetricArea P A * asympSymmetricArea P B
          = projectedArea1 P A * projectedArea1 P B := h1
      _ = |(κ / α) * (p - α)| * |(κ / β) * (p - β)| := by
              rw [projectedArea1_hyperbola, projectedArea1_hyperbola]
      _ = |((κ / α) * (p - α)) * ((κ / β) * (p - β))| := (abs_mul _ _).symm
      _ = |(κ ^ 2 / (α * β)) * ((p - α) * (p - β))| := by
              congr 1
              field_simp [hα, hβ]
      _ = (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
              rw [abs_mul, abs_div, abs_sq]
  have hRHS :
      |κ| * |hyperbolicCoreQuantity κ P| =
        (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
    calc
      |κ| * |hyperbolicCoreQuantity κ P|
          = |κ| * |-(κ / (α * β)) * ((p - α) * (p - β))| := by
              rw [hyperbolicCoreQuantity_mkPt, hcore]
      _ = |κ| * ((|κ| / |α * β|) * |(p - α) * (p - β)|) := by
              rw [abs_mul, abs_neg, abs_div]
      _ = (|κ| * |κ| / |α * β|) * |(p - α) * (p - β)| := by ring
      _ = (κ ^ 2 / |α * β|) * |(p - α) * (p - β)| := by
              rw [← abs_mul κ κ, abs_mul_self, sq]
  exact hLHS.trans hRHS.symm

/-- Specialization of `thm_hyperbolic_power` for `0 < κ`, matching `κ * |p * q - κ|`. -/
theorem thm_hyperbolic_power_of_pos {κ α β p q : ℝ} (hκ : 0 < κ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : q = κ * (α + β - p) / (α * β)) :
    let A := mkPt α (κ / α)
    let B := mkPt β (κ / β)
    let P := mkPt p q
    asympSymmetricArea P A * asympSymmetricArea P B = κ * |hyperbolicCoreQuantity κ P| := by
  have h := thm_hyperbolic_power (ne_of_gt hκ) hα hβ hq
  rwa [abs_of_pos hκ] at h

/-- Power Convention (1): for every `κ ≠ 0` and every point `P : Plane`, there exists a secant
line through `P` intersecting `x * y = κ` in two distinct points `A = (α, κ / α)` and
`B = (β, κ / β)`. -/
theorem hyperbolicPower_convention_secant_exists {κ : ℝ} (hκ : κ ≠ 0) (P : Plane) :
    ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ α ≠ β ∧ P 1 = κ * (α + β - P 0) / (α * β) := by
  set p := P 0
  set q := P 1
  have hex_m : ∃ m : ℝ, m ≠ 0 ∧ 0 < (q - m * p) ^ 2 + 4 * m * κ := by
    by_cases hp : p = 0
    · refine ⟨κ, hκ, ?_⟩
      rw [hp]
      have h1 : (q - κ * 0) ^ 2 + 4 * κ * κ = q ^ 2 + 4 * κ ^ 2 := by ring
      rw [h1]
      positivity
    · set B := |4 * κ - 2 * p * q| + 1
      have hB : 0 < B := by positivity
      have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      set m := B / p ^ 2
      have hm : 0 < m := div_pos hB hp2
      refine ⟨m, ne_of_gt hm, ?_⟩
      have h_id : (q - m * p) ^ 2 + 4 * m * κ =
          q ^ 2 + m * (p ^ 2 * m + (4 * κ - 2 * p * q)) := by ring
      rw [h_id]
      have hpm : p ^ 2 * m = B := mul_div_cancel₀ B (ne_of_gt hp2)
      have hlin : 0 < B + (4 * κ - 2 * p * q) := by
        have hle := neg_abs_le (4 * κ - 2 * p * q)
        dsimp [B]
        linarith
      rw [hpm]
      positivity
  rcases hex_m with ⟨m, hm, hΔ⟩
  set Δ := (q - m * p) ^ 2 + 4 * m * κ
  set s := Real.sqrt Δ
  have hs : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ)
  set α := (m * p - q + s) / (2 * m)
  set β := (m * p - q - s) / (2 * m)
  have hαβ : α * β = -κ / m := by
    dsimp [α, β]
    calc
      (m * p - q + s) / (2 * m) * ((m * p - q - s) / (2 * m))
          = ((m * p - q) ^ 2 - s ^ 2) / (4 * m ^ 2) := by ring
      _ = ((m * p - q) ^ 2 - ((q - m * p) ^ 2 + 4 * m * κ)) / (4 * m ^ 2) := by rw [hs2]
      _ = -κ / m := by
          field_simp [hm]
          ring
  have hprod_ne : α * β ≠ 0 := by
    rw [hαβ]
    exact div_ne_zero (neg_ne_zero.mpr hκ) hm
  refine ⟨α, β, left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne, ?_, ?_⟩
  · intro h_eq
    have hdiff : α - β = s / m := by
      dsimp [α, β]
      field_simp [hm]
      ring
    rw [h_eq, sub_self] at hdiff
    exact div_ne_zero (ne_of_gt hs) hm hdiff.symm
  · have hsum : α + β = (m * p - q) / m := by
      dsimp [α, β]
      field_simp [hm]
      ring
    rw [hsum, hαβ]
    field_simp [hm, hκ]
    ring

/-- Power Convention (2): the product `S_{P, A} * S_{P, B}` is independent of the choice of
secant line through `P` and equals `hyperbolicPower κ P`. -/
theorem hyperbolicPower_convention_line_independent {κ α₁ β₁ α₂ β₂ p q : ℝ} (hκ : κ ≠ 0)
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hq₁ : q = κ * (α₁ + β₁ - p) / (α₁ * β₁))
    (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) (hq₂ : q = κ * (α₂ + β₂ - p) / (α₂ * β₂)) :
    let P := mkPt p q
    asympSymmetricArea P (mkPt α₁ (κ / α₁)) * asympSymmetricArea P (mkPt β₁ (κ / β₁)) =
      asympSymmetricArea P (mkPt α₂ (κ / α₂)) * asympSymmetricArea P (mkPt β₂ (κ / β₂)) ∧
      asympSymmetricArea P (mkPt α₁ (κ / α₁)) * asympSymmetricArea P (mkPt β₁ (κ / β₁)) =
        hyperbolicPower κ P := by
  intro P
  have hp1 := thm_hyperbolic_power hκ hα₁ hβ₁ hq₁
  have hp2 := thm_hyperbolic_power hκ hα₂ hβ₂ hq₂
  dsimp only at hp1 hp2
  rw [← hyperbolicPower_def] at hp1 hp2
  exact ⟨hp1.trans hp2.symm, hp1⟩

/-- Power Convention (3): the sign of `hyperbolicCoreQuantity κ P` classifies the position of
`P` relative to `x * y = κ`, and `hyperbolicPower κ P = 0` iff `P` lies on the hyperbola. -/
theorem hyperbolicPower_convention_sign_classification {κ : ℝ} (hκ : κ ≠ 0) (P : Plane) :
    (hyperbolicCoreQuantity κ P < 0 ∨ hyperbolicCoreQuantity κ P = 0 ∨
      0 < hyperbolicCoreQuantity κ P) ∧
      (hyperbolicCoreQuantity κ P = 0 ↔ P 0 * P 1 = κ) ∧
      (hyperbolicPower κ P = 0 ↔ hyperbolicCoreQuantity κ P = 0) := by
  refine ⟨lt_trichotomy _ 0, ?_, ?_⟩
  · rw [hyperbolicCoreQuantity_def, sub_eq_zero]
  · rw [hyperbolicPower_def, mul_eq_zero, abs_eq_zero, abs_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hκ, fun h ↦ Or.inr h⟩

/-- Existence of real tangent lines from `P` to `x * y = κ`: whenever `P 1 ≠ 0` and
`κ * hyperbolicCoreQuantity κ P < 0` (in particular, `0 < hyperbolicCoreQuantity κ P` when
`κ < 0`, or `hyperbolicCoreQuantity κ P < 0` when `0 < κ`), there exists a point `T = (t, κ / t)`
on the hyperbola whose tangent line passes through `P`. -/
theorem hyperbolicPower_real_tangent_exists {κ : ℝ} (hκ : κ ≠ 0) {P : Plane} (hq : P 1 ≠ 0)
    (hsign : κ * hyperbolicCoreQuantity κ P < 0) :
    ∃ t : ℝ, t ≠ 0 ∧ P 1 - κ / t = (-κ / t ^ 2) * (P 0 - t) := by
  set p := P 0
  set q := P 1
  set Δ := 4 * κ * (κ - p * q)
  have hΔ : 0 < Δ := by
    have hcore : hyperbolicCoreQuantity κ P = p * q - κ := hyperbolicCoreQuantity_def κ P
    rw [hcore] at hsign
    dsimp [Δ]
    nlinarith
  set s := Real.sqrt Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ)
  have hex_t : ∃ t : ℝ, t ≠ 0 ∧ q * t ^ 2 - 2 * κ * t + κ * p = 0 := by
    by_cases hp : p = 0
    · refine ⟨2 * κ / q, div_ne_zero (mul_ne_zero two_ne_zero hκ) hq, ?_⟩
      rw [hp]
      field_simp [hq]
      ring
    · set t := (2 * κ + s) / (2 * q)
      have hquad : q * t ^ 2 - 2 * κ * t + κ * p = 0 := by
        dsimp [t, Δ] at hs2 ⊢
        calc
          q * ((2 * κ + s) / (2 * q)) ^ 2 - 2 * κ * ((2 * κ + s) / (2 * q)) + κ * p
              = (s ^ 2 - 4 * κ * (κ - p * q)) / (4 * q) := by
                  field_simp [hq]
                  ring
          _ = 0 := by rw [hs2, sub_self, zero_div]
      have ht : t ≠ 0 := by
        intro ht0
        rw [ht0] at hquad
        have hkp : κ * p = 0 := by linarith
        exact (mul_ne_zero hκ hp) hkp
      exact ⟨t, ht, hquad⟩
  rcases hex_t with ⟨t, ht, hquad⟩
  refine ⟨t, ht, ?_⟩
  field_simp [ht]
  linarith

/-! ### Section 6.4: Hyperbolic Radical Axis and Radical Center -/

/-- Shifted hyperbolic power `|κ| * |(p - x₀) * (q - y₀) - κ|`. -/
def shiftedHyperbolicPower (x₀ y₀ κ : ℝ) (P : Plane) : ℝ :=
  |κ| * |shiftedHyperbolicCore x₀ y₀ κ P|

/-- Defining formula for `shiftedHyperbolicPower`. -/
theorem shiftedHyperbolicPower_def (x₀ y₀ κ : ℝ) (P : Plane) :
    shiftedHyperbolicPower x₀ y₀ κ P = |κ| * |shiftedHyperbolicCore x₀ y₀ κ P| := by
  delta shiftedHyperbolicPower; rfl

/-- The difference of two shifted hyperbolic core quantities is affine linear in `P`. -/
theorem shiftedHyperbolicCore_sub_eq (x₁ y₁ κ₁ x₂ y₂ κ₂ : ℝ) (P : Plane) :
    shiftedHyperbolicCore x₁ y₁ κ₁ P - shiftedHyperbolicCore x₂ y₂ κ₂ P =
      (y₂ - y₁) * P 0 + (x₂ - x₁) * P 1 + (x₁ * y₁ - x₂ * y₂ - κ₁ + κ₂) := by
  rw [shiftedHyperbolicCore_def, shiftedHyperbolicCore_def]
  ring

/-- Theorem 6.2 (`affine-angles-acr.tex:1831-1857`): for two hyperbolas with asymptotes parallel
to the coordinate axes, the locus where their hyperbolic core quantities agree is an affine line
containing every intersection point of the two hyperbolas; whenever `|κ₁| = |κ₂|`, their
hyperbolic powers agree on the entire radical axis. -/
theorem thm_hyperbolic_radical_axis (x₁ y₁ κ₁ x₂ y₂ κ₂ : ℝ) :
    (∀ A : Plane,
      shiftedHyperbolicCore x₁ y₁ κ₁ A = 0 → shiftedHyperbolicCore x₂ y₂ κ₂ A = 0 →
        shiftedHyperbolicCore x₁ y₁ κ₁ A = shiftedHyperbolicCore x₂ y₂ κ₂ A) ∧
      (∀ P : Plane,
        shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P ↔
          (y₂ - y₁) * P 0 + (x₂ - x₁) * P 1 + (x₁ * y₁ - x₂ * y₂ - κ₁ + κ₂) = 0) ∧
      (|κ₁| = |κ₂| → ∀ P : Plane,
        shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P →
          shiftedHyperbolicPower x₁ y₁ κ₁ P = shiftedHyperbolicPower x₂ y₂ κ₂ P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A h1 h2
    rw [h1, h2]
  · intro P
    rw [← sub_eq_zero, shiftedHyperbolicCore_sub_eq]
  · intro hκ P hP
    rw [shiftedHyperbolicPower_def, shiftedHyperbolicPower_def, hκ, hP]

/-- Common-chord characterization of the hyperbolic radical axis: if two distinct hyperbolas with
asymptotes parallel to the coordinate axes intersect at two distinct points `A ≠ B`, then their
radical axis is non-degenerate and coincides precisely with the secant line `AB`; whenever
`|κ₁| = |κ₂|`, the shifted hyperbolic powers agree along the entire line `AB`. -/
theorem thm_hyperbolic_radical_axis_chord (x₁ y₁ κ₁ x₂ y₂ κ₂ : ℝ)
    (hdiff : x₁ ≠ x₂ ∨ y₁ ≠ y₂ ∨ κ₁ ≠ κ₂) {A B : Plane} (hAB : A ≠ B)
    (hA₁ : shiftedHyperbolicCore x₁ y₁ κ₁ A = 0)
    (hA₂ : shiftedHyperbolicCore x₂ y₂ κ₂ A = 0)
    (hB₁ : shiftedHyperbolicCore x₁ y₁ κ₁ B = 0)
    (hB₂ : shiftedHyperbolicCore x₂ y₂ κ₂ B = 0) :
    (y₂ - y₁ ≠ 0 ∨ x₂ - x₁ ≠ 0) ∧
      (∀ P : Plane,
        Projectivization.detFinTwo (B - A) (P - A) = 0 ↔
          shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P) ∧
      (|κ₁| = |κ₂| → ∀ P : Plane,
        Projectivization.detFinTwo (B - A) (P - A) = 0 →
          shiftedHyperbolicPower x₁ y₁ κ₁ P = shiftedHyperbolicPower x₂ y₂ κ₂ P) := by
  have hLA :
      (y₂ - y₁) * A 0 + (x₂ - x₁) * A 1 + (x₁ * y₁ - x₂ * y₂ - κ₁ + κ₂) = 0 := by
    rw [← shiftedHyperbolicCore_sub_eq, hA₁, hA₂, sub_self]
  have hLB :
      (y₂ - y₁) * B 0 + (x₂ - x₁) * B 1 + (x₁ * y₁ - x₂ * y₂ - κ₁ + κ₂) = 0 := by
    rw [← shiftedHyperbolicCore_sub_eq, hB₁, hB₂, sub_self]
  have hAB_lin : (y₂ - y₁) * (B 0 - A 0) + (x₂ - x₁) * (B 1 - A 1) = 0 := by
    linarith
  have hnondeg : y₂ - y₁ ≠ 0 ∨ x₂ - x₁ ≠ 0 := by
    by_contra h
    push Not at h
    have hy : y₁ = y₂ := by linarith [h.1]
    have hx : x₁ = x₂ := by linarith [h.2]
    have hκ : κ₁ = κ₂ := by
      rw [hx, hy] at hLA
      linarith
    rcases hdiff with h1 | h2 | h3
    · exact h1 hx
    · exact h2 hy
    · exact h3 hκ
  have hdiff_ne : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hAB
    exact plane_ext (by linarith [h.1]) (by linarith [h.2])
  have hiff : ∀ P : Plane,
      Projectivization.detFinTwo (B - A) (P - A) = 0 ↔
        shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P := by
    intro P
    rw [Projectivization.detFinTwo_def,
      ← sub_eq_zero (a := shiftedHyperbolicCore x₁ y₁ κ₁ P), shiftedHyperbolicCore_sub_eq]
    simp only [Pi.sub_apply]
    have hLP :
        (y₂ - y₁) * P 0 + (x₂ - x₁) * P 1 + (x₁ * y₁ - x₂ * y₂ - κ₁ + κ₂) =
          (y₂ - y₁) * (P 0 - A 0) + (x₂ - x₁) * (P 1 - A 1) := by
      linarith
    rw [hLP]
    have hid1 :
        (y₂ - y₁) * ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) +
          (B 1 - A 1) * ((y₂ - y₁) * (P 0 - A 0) + (x₂ - x₁) * (P 1 - A 1)) = 0 := by
      have h1 :
          (y₂ - y₁) * ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) +
            (B 1 - A 1) * ((y₂ - y₁) * (P 0 - A 0) + (x₂ - x₁) * (P 1 - A 1)) =
            ((y₂ - y₁) * (B 0 - A 0) + (x₂ - x₁) * (B 1 - A 1)) * (P 1 - A 1) := by
        ring
      rw [h1, hAB_lin, zero_mul]
    have hid2 :
        (x₂ - x₁) * ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) -
          (B 0 - A 0) * ((y₂ - y₁) * (P 0 - A 0) + (x₂ - x₁) * (P 1 - A 1)) = 0 := by
      have h2 :
          (x₂ - x₁) * ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) -
            (B 0 - A 0) * ((y₂ - y₁) * (P 0 - A 0) + (x₂ - x₁) * (P 1 - A 1)) =
            -((y₂ - y₁) * (B 0 - A 0) + (x₂ - x₁) * (B 1 - A 1)) * (P 0 - A 0) := by
        ring
      rw [h2, hAB_lin, neg_zero, zero_mul]
    constructor
    · intro hdet
      rw [hdet, mul_zero, zero_add] at hid1
      rw [hdet, mul_zero, zero_sub, neg_eq_zero] at hid2
      rcases hdiff_ne with hdx | hdy
      · exact (mul_eq_zero.mp hid2).resolve_left hdx
      · exact (mul_eq_zero.mp hid1).resolve_left hdy
    · intro hL
      rw [hL, mul_zero, add_zero] at hid1
      rw [hL, mul_zero, sub_zero] at hid2
      rcases hnondeg with ha | hb
      · exact (mul_eq_zero.mp hid1).resolve_left ha
      · exact (mul_eq_zero.mp hid2).resolve_left hb
  refine ⟨hnondeg, hiff, ?_⟩
  intro hκ P hdet
  exact (thm_hyperbolic_radical_axis x₁ y₁ κ₁ x₂ y₂ κ₂).2.2 hκ P ((hiff P).mp hdet)

/-- Theorem 6.3 (`affine-angles-acr.tex:1898-1921`): for three hyperbolas with asymptotes
parallel to the reference directions, the three radical axes are concurrent (any point on two
radical axes lies on the third). -/
theorem thm_hyperbolic_radical_center (x₁ y₁ κ₁ x₂ y₂ κ₂ x₃ y₃ κ₃ : ℝ) (P : Plane)
    (h₁₂ : shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P)
    (h₂₃ : shiftedHyperbolicCore x₂ y₂ κ₂ P = shiftedHyperbolicCore x₃ y₃ κ₃ P) :
    shiftedHyperbolicCore x₃ y₃ κ₃ P = shiftedHyperbolicCore x₁ y₁ κ₁ P ∧
      (|κ₁| = |κ₂| → |κ₂| = |κ₃| →
        shiftedHyperbolicPower x₃ y₃ κ₃ P = shiftedHyperbolicPower x₁ y₁ κ₁ P) := by
  have h₃₁ : shiftedHyperbolicCore x₃ y₃ κ₃ P = shiftedHyperbolicCore x₁ y₁ κ₁ P :=
    (h₁₂.trans h₂₃).symm
  refine ⟨h₃₁, ?_⟩
  intro hκ₁₂ hκ₂₃
  rw [shiftedHyperbolicPower_def, shiftedHyperbolicPower_def, h₃₁, hκ₁₂, hκ₂₃]

/-- Existence and uniqueness of the hyperbolic radical center: for three hyperbolas with parallel
coordinate asymptotes and non-collinear centers `(x₁, y₁)`, `(x₂, y₂)`, `(x₃, y₃)`, there exists
a unique point `P : Plane` where all three shifted hyperbolic core quantities agree; whenever
`|κ₁| = |κ₂| = |κ₃|`, all three shifted hyperbolic powers agree at `P`. -/
theorem existsUnique_hyperbolic_radical_center (x₁ y₁ κ₁ x₂ y₂ κ₂ x₃ y₃ κ₃ : ℝ)
    (hnc : Projectivization.detFinTwo (mkPt x₂ y₂ - mkPt x₁ y₁) (mkPt x₃ y₃ - mkPt x₁ y₁) ≠ 0) :
    (∃! P : Plane,
      shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P ∧
        shiftedHyperbolicCore x₂ y₂ κ₂ P = shiftedHyperbolicCore x₃ y₃ κ₃ P) ∧
      (|κ₁| = |κ₂| → |κ₂| = |κ₃| →
        ∀ P : Plane,
          shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P →
          shiftedHyperbolicCore x₂ y₂ κ₂ P = shiftedHyperbolicCore x₃ y₃ κ₃ P →
            shiftedHyperbolicPower x₁ y₁ κ₁ P = shiftedHyperbolicPower x₂ y₂ κ₂ P ∧
              shiftedHyperbolicPower x₂ y₂ κ₂ P = shiftedHyperbolicPower x₃ y₃ κ₃ P ∧
              shiftedHyperbolicPower x₃ y₃ κ₃ P = shiftedHyperbolicPower x₁ y₁ κ₁ P) := by
  set a₁ := y₂ - y₁
  set b₁ := x₂ - x₁
  set d₁ := x₂ * y₂ - x₁ * y₁ + κ₁ - κ₂
  set a₂ := y₃ - y₁
  set b₂ := x₃ - x₁
  set d₂ := x₃ * y₃ - x₁ * y₁ + κ₁ - κ₃
  set D := a₁ * b₂ - a₂ * b₁
  have hD : D ≠ 0 := by
    rw [Projectivization.detFinTwo_def] at hnc
    simp only [Pi.sub_apply, mkPt_zero, mkPt_one] at hnc
    intro h0
    apply hnc
    dsimp [D, a₁, b₁, a₂, b₂] at h0
    linarith
  set p₀ := (d₁ * b₂ - d₂ * b₁) / D
  set q₀ := (a₁ * d₂ - a₂ * d₁) / D
  have hlin_iff : ∀ P : Plane,
      (shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P ∧
        shiftedHyperbolicCore x₂ y₂ κ₂ P = shiftedHyperbolicCore x₃ y₃ κ₃ P) ↔
      (a₁ * P 0 + b₁ * P 1 = d₁ ∧ a₂ * P 0 + b₂ * P 1 = d₂) := by
    intro P
    have heq12 :
        shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₂ y₂ κ₂ P ↔
          a₁ * P 0 + b₁ * P 1 = d₁ := by
      rw [← sub_eq_zero, shiftedHyperbolicCore_sub_eq]
      dsimp [a₁, b₁, d₁]
      constructor <;> intro h <;> linarith
    have heq13 :
        shiftedHyperbolicCore x₁ y₁ κ₁ P = shiftedHyperbolicCore x₃ y₃ κ₃ P ↔
          a₂ * P 0 + b₂ * P 1 = d₂ := by
      rw [← sub_eq_zero, shiftedHyperbolicCore_sub_eq]
      dsimp [a₂, b₂, d₂]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨h12, h23⟩
      exact ⟨heq12.mp h12, heq13.mp (h12.trans h23)⟩
    · rintro ⟨h1, h2⟩
      have h12 := heq12.mpr h1
      have h13 := heq13.mpr h2
      exact ⟨h12, h12.symm.trans h13⟩
  refine ⟨⟨mkPt p₀ q₀, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hlin_iff]
    simp only [mkPt_zero, mkPt_one]
    constructor
    · dsimp [p₀, q₀]
      field_simp [hD]
      dsimp [D]
      ring
    · dsimp [p₀, q₀]
      field_simp [hD]
      dsimp [D]
      ring
  · intro P hP
    rcases (hlin_iff P).mp hP with ⟨h1, h2⟩
    apply plane_ext
    · simp only [mkPt_zero]
      have hmul : D * P 0 = d₁ * b₂ - d₂ * b₁ := by
        calc
          D * P 0 = b₂ * (a₁ * P 0 + b₁ * P 1) - b₁ * (a₂ * P 0 + b₂ * P 1) := by
            dsimp [D]; ring
          _ = d₁ * b₂ - d₂ * b₁ := by rw [h1, h2]; ring
      dsimp [p₀]
      field_simp [hD]
      linarith
    · simp only [mkPt_one]
      have hmul : D * P 1 = a₁ * d₂ - a₂ * d₁ := by
        calc
          D * P 1 = a₁ * (a₂ * P 0 + b₂ * P 1) - a₂ * (a₁ * P 0 + b₁ * P 1) := by
            dsimp [D]; ring
          _ = a₁ * d₂ - a₂ * d₁ := by rw [h1, h2]
      dsimp [q₀]
      field_simp [hD]
      linarith
  · intro hκ₁₂ hκ₂₃ P h₁₂ h₂₃
    refine ⟨?_, ?_, ?_⟩
    · rw [shiftedHyperbolicPower_def, shiftedHyperbolicPower_def, hκ₁₂, h₁₂]
    · rw [shiftedHyperbolicPower_def, shiftedHyperbolicPower_def, hκ₂₃, h₂₃]
    · exact (thm_hyperbolic_radical_center x₁ y₁ κ₁ x₂ y₂ κ₂ x₃ y₃ κ₃ P h₁₂ h₂₃).2 hκ₁₂ hκ₂₃

/-- Hyperbolic core quantity along arbitrary reference directions `d = (u, v)` for the hyperbola
with center `C` and asymptotes parallel to `d.u` and `d.v`, evaluated via
`normalizeToRectangularEquiv C d`. -/
def hyperbolicCoreAlong (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) : ℝ :=
  hyperbolicCoreQuantity κ (normalizeToRectangularEquiv C d P)

/-- Defining formula for `hyperbolicCoreAlong`. -/
theorem hyperbolicCoreAlong_def (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) :
    hyperbolicCoreAlong d C κ P = hyperbolicCoreQuantity κ (normalizeToRectangularEquiv C d P) := by
  have _ := d.u; delta hyperbolicCoreAlong; rfl

/-- In `(d.u, d.v)`-coordinates `L = normalizeLinearEquiv d`, `hyperbolicCoreAlong d C κ P`
coincides with `shiftedHyperbolicCore (L C 0) (L C 1) κ (L P)`. -/
theorem hyperbolicCoreAlong_eq_shifted (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) :
    hyperbolicCoreAlong d C κ P =
      shiftedHyperbolicCore (normalizeLinearEquiv d C 0) (normalizeLinearEquiv d C 1) κ
        (normalizeLinearEquiv d P) := by
  rw [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def, shiftedHyperbolicCore_def]
  have hsub : normalizeToRectangularEquiv C d P =
      normalizeLinearEquiv d P - normalizeLinearEquiv d C := by
    change normalizeLinearEquiv d (P - C) = normalizeLinearEquiv d P - normalizeLinearEquiv d C
    exact map_sub (normalizeLinearEquiv d) P C
  rw [hsub]
  simp only [Pi.sub_apply]

/-- Hyperbolic power `|κ| * |hyperbolicCoreAlong d C κ P|` in normalized `(d.u, d.v)`-coordinates
for a hyperbola centered at `C` with asymptotes parallel to `d.u` and `d.v`. -/
def hyperbolicPowerAlong (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) : ℝ :=
  |κ| * |hyperbolicCoreAlong d C κ P|

/-- Defining formula for `hyperbolicPowerAlong`. -/
theorem hyperbolicPowerAlong_def (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) :
    hyperbolicPowerAlong d C κ P = |κ| * |hyperbolicCoreAlong d C κ P| := by
  have _ := d.u; delta hyperbolicPowerAlong; rfl

/-- In `(d.u, d.v)`-coordinates `L = normalizeLinearEquiv d`, `hyperbolicPowerAlong d C κ P`
coincides with `shiftedHyperbolicPower (L C 0) (L C 1) κ (L P)`. -/
theorem hyperbolicPowerAlong_eq_shifted (d : RefDirections) (C : Plane) (κ : ℝ) (P : Plane) :
    hyperbolicPowerAlong d C κ P =
      shiftedHyperbolicPower (normalizeLinearEquiv d C 0) (normalizeLinearEquiv d C 1) κ
        (normalizeLinearEquiv d P) := by
  rw [hyperbolicPowerAlong_def d, shiftedHyperbolicPower_def, hyperbolicCoreAlong_eq_shifted d]

private theorem detFinTwo_normalizeLinearEquiv (d : RefDirections) (u v : Plane) :
    Projectivization.detFinTwo (normalizeLinearEquiv d u) (normalizeLinearEquiv d v) =
      Projectivization.detFinTwo u v / Projectivization.detFinTwo d.u d.v := by
  have hΔ : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
  rw [Projectivization.detFinTwo_def] at hΔ ⊢
  have hΔ' : d.v 1 * d.u 0 - d.v 0 * d.u 1 ≠ 0 := fun h0 ↦ hΔ (by linarith)
  dsimp [normalizeLinearEquiv]
  simp only [mkPt_zero, mkPt_one, Projectivization.detFinTwo_def]
  field_simp [hΔ, hΔ']
  ring

private theorem detFinTwo_normalizeLinearEquiv_eq_zero_iff (d : RefDirections) (u v : Plane) :
    Projectivization.detFinTwo (normalizeLinearEquiv d u) (normalizeLinearEquiv d v) = 0 ↔
      Projectivization.detFinTwo u v = 0 := by
  rw [detFinTwo_normalizeLinearEquiv, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right d.det_ne_zero, fun h ↦ Or.inl h⟩

/-- Theorem 6.2 in arbitrary reference directions `(d.u, d.v)` (`affine-angles-acr.tex:1831-1857`):
for two hyperbolas centered at `C₁, C₂` with asymptotes parallel to `d.u` and `d.v`, the locus
where `hyperbolicCoreAlong` agrees is an affine line containing all intersection points, and
whenever `|κ₁| = |κ₂|`, `hyperbolicPowerAlong` agrees along the entire radical axis. -/
theorem thm_hyperbolic_radical_axis_refDirections (d : RefDirections) (C₁ C₂ : Plane)
    (κ₁ κ₂ : ℝ) :
    (∀ A : Plane,
      hyperbolicCoreAlong d C₁ κ₁ A = 0 → hyperbolicCoreAlong d C₂ κ₂ A = 0 →
        hyperbolicCoreAlong d C₁ κ₁ A = hyperbolicCoreAlong d C₂ κ₂ A) ∧
      (∀ P : Plane,
        let c₁ := normalizeLinearEquiv d C₁
        let c₂ := normalizeLinearEquiv d C₂
        let qP := normalizeLinearEquiv d P
        hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P ↔
          (c₂ 1 - c₁ 1) * qP 0 + (c₂ 0 - c₁ 0) * qP 1 +
            (c₁ 0 * c₁ 1 - c₂ 0 * c₂ 1 - κ₁ + κ₂) = 0) ∧
      (|κ₁| = |κ₂| → ∀ P : Plane,
        hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P →
          hyperbolicPowerAlong d C₁ κ₁ P = hyperbolicPowerAlong d C₂ κ₂ P) := by
  set c₁ := normalizeLinearEquiv d C₁
  set c₂ := normalizeLinearEquiv d C₂
  have h := thm_hyperbolic_radical_axis (c₁ 0) (c₁ 1) κ₁ (c₂ 0) (c₂ 1) κ₂
  refine ⟨?_, ?_, ?_⟩
  · intro A h1 h2
    simp only [hyperbolicCoreAlong_eq_shifted] at h1 h2 ⊢
    exact h.1 (normalizeLinearEquiv d A) h1 h2
  · intro P
    dsimp only
    rw [hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted]
    exact h.2.1 (normalizeLinearEquiv d P)
  · intro hκ P hP
    rw [hyperbolicPowerAlong_eq_shifted, hyperbolicPowerAlong_eq_shifted]
    rw [hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted] at hP
    exact h.2.2 hκ (normalizeLinearEquiv d P) hP

/-- Common-chord characterization of the hyperbolic radical axis in arbitrary reference directions
`d = (u, v)` (`affine-angles-acr.tex:1831-1857`): if two distinct hyperbolas with asymptotes
parallel to `d.u, d.v` intersect at `A ≠ B`, the locus where `hyperbolicCoreAlong` agrees
coincides with the line `AB`, and whenever `|κ₁| = |κ₂|`, `hyperbolicPowerAlong` agrees along
`AB`. -/
theorem thm_hyperbolic_radical_axis_chord_refDirections (d : RefDirections) (C₁ C₂ : Plane)
    (κ₁ κ₂ : ℝ) (hdiff : C₁ ≠ C₂ ∨ κ₁ ≠ κ₂) {A B : Plane} (hAB : A ≠ B)
    (hA₁ : hyperbolicCoreAlong d C₁ κ₁ A = 0) (hA₂ : hyperbolicCoreAlong d C₂ κ₂ A = 0)
    (hB₁ : hyperbolicCoreAlong d C₁ κ₁ B = 0) (hB₂ : hyperbolicCoreAlong d C₂ κ₂ B = 0) :
    (normalizeLinearEquiv d C₂ 1 - normalizeLinearEquiv d C₁ 1 ≠ 0 ∨
        normalizeLinearEquiv d C₂ 0 - normalizeLinearEquiv d C₁ 0 ≠ 0) ∧
      (∀ P : Plane,
        Projectivization.detFinTwo (B - A) (P - A) = 0 ↔
          hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P) ∧
      (|κ₁| = |κ₂| → ∀ P : Plane,
        Projectivization.detFinTwo (B - A) (P - A) = 0 →
          hyperbolicPowerAlong d C₁ κ₁ P = hyperbolicPowerAlong d C₂ κ₂ P) := by
  set L := normalizeLinearEquiv d
  set c₁ := L C₁
  set c₂ := L C₂
  have hdiff' : c₁ 0 ≠ c₂ 0 ∨ c₁ 1 ≠ c₂ 1 ∨ κ₁ ≠ κ₂ := by
    rcases hdiff with hC | hκ
    · by_contra hcon
      push Not at hcon
      apply hC
      exact L.injective (plane_ext hcon.1 hcon.2.1)
    · exact Or.inr (Or.inr hκ)
  have hAB' : L A ≠ L B := fun h ↦ hAB (L.injective h)
  rw [hyperbolicCoreAlong_eq_shifted] at hA₁ hA₂ hB₁ hB₂
  have hchord := thm_hyperbolic_radical_axis_chord (c₁ 0) (c₁ 1) κ₁ (c₂ 0) (c₂ 1) κ₂
    hdiff' hAB' hA₁ hA₂ hB₁ hB₂
  refine ⟨hchord.1, ?_, ?_⟩
  · intro P
    have hdet :
        Projectivization.detFinTwo (B - A) (P - A) = 0 ↔
          Projectivization.detFinTwo (L B - L A) (L P - L A) = 0 := by
      rw [← map_sub L B A, ← map_sub L P A]
      exact (detFinTwo_normalizeLinearEquiv_eq_zero_iff d (B - A) (P - A)).symm
    rw [hdet, hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted]
    exact hchord.2.1 (L P)
  · intro hκ P hdet
    have hdet' : Projectivization.detFinTwo (L B - L A) (L P - L A) = 0 := by
      rw [← map_sub L B A, ← map_sub L P A]
      exact (detFinTwo_normalizeLinearEquiv_eq_zero_iff d (B - A) (P - A)).mpr hdet
    rw [hyperbolicPowerAlong_eq_shifted, hyperbolicPowerAlong_eq_shifted]
    exact hchord.2.2 hκ (L P) hdet'

/-- Theorem 6.3 in arbitrary reference directions `(d.u, d.v)` (`affine-angles-acr.tex:1898-1921`):
for three hyperbolas with asymptotes parallel to `d.u` and `d.v`, the three radical axes are
concurrent (any point on two radical axes lies on the third). -/
theorem thm_hyperbolic_radical_center_refDirections (d : RefDirections) (C₁ C₂ C₃ : Plane)
    (κ₁ κ₂ κ₃ : ℝ) (P : Plane)
    (h₁₂ : hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P)
    (h₂₃ : hyperbolicCoreAlong d C₂ κ₂ P = hyperbolicCoreAlong d C₃ κ₃ P) :
    hyperbolicCoreAlong d C₃ κ₃ P = hyperbolicCoreAlong d C₁ κ₁ P ∧
      (|κ₁| = |κ₂| → |κ₂| = |κ₃| →
        hyperbolicPowerAlong d C₃ κ₃ P = hyperbolicPowerAlong d C₁ κ₁ P) := by
  rw [hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted] at h₁₂ h₂₃
  rw [hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted,
    hyperbolicPowerAlong_eq_shifted, hyperbolicPowerAlong_eq_shifted]
  exact thm_hyperbolic_radical_center _ _ κ₁ _ _ κ₂ _ _ κ₃ (normalizeLinearEquiv d P) h₁₂ h₂₃

/-- Existence and uniqueness of the hyperbolic radical center in arbitrary reference directions
`d = (u, v)` (`affine-angles-acr.tex:1898-1921`): for three hyperbolas with asymptotes parallel
to `d.u, d.v` and non-collinear centers `C₁, C₂, C₃`, there exists a unique point `P : Plane`
where all three `hyperbolicCoreAlong` agree; whenever `|κ₁| = |κ₂| = |κ₃|`, all three
`hyperbolicPowerAlong` agree at `P`. -/
theorem existsUnique_hyperbolic_radical_center_refDirections (d : RefDirections)
    (C₁ C₂ C₃ : Plane) (κ₁ κ₂ κ₃ : ℝ)
    (hnc : Projectivization.detFinTwo (C₂ - C₁) (C₃ - C₁) ≠ 0) :
    (∃! P : Plane,
      hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P ∧
        hyperbolicCoreAlong d C₂ κ₂ P = hyperbolicCoreAlong d C₃ κ₃ P) ∧
      (|κ₁| = |κ₂| → |κ₂| = |κ₃| →
        ∀ P : Plane,
          hyperbolicCoreAlong d C₁ κ₁ P = hyperbolicCoreAlong d C₂ κ₂ P →
          hyperbolicCoreAlong d C₂ κ₂ P = hyperbolicCoreAlong d C₃ κ₃ P →
            hyperbolicPowerAlong d C₁ κ₁ P = hyperbolicPowerAlong d C₂ κ₂ P ∧
              hyperbolicPowerAlong d C₂ κ₂ P = hyperbolicPowerAlong d C₃ κ₃ P ∧
              hyperbolicPowerAlong d C₃ κ₃ P = hyperbolicPowerAlong d C₁ κ₁ P) := by
  set L := normalizeLinearEquiv d
  set c₁ := L C₁
  set c₂ := L C₂
  set c₃ := L C₃
  have hnc' :
      Projectivization.detFinTwo (mkPt (c₂ 0) (c₂ 1) - mkPt (c₁ 0) (c₁ 1))
        (mkPt (c₃ 0) (c₃ 1) - mkPt (c₁ 0) (c₁ 1)) ≠ 0 := by
    rw [mkPt_coords c₁, mkPt_coords c₂, mkPt_coords c₃, ← map_sub L C₂ C₁, ← map_sub L C₃ C₁]
    intro h0
    exact hnc ((detFinTwo_normalizeLinearEquiv_eq_zero_iff d (C₂ - C₁) (C₃ - C₁)).mp h0)
  have hrc := existsUnique_hyperbolic_radical_center (c₁ 0) (c₁ 1) κ₁ (c₂ 0) (c₂ 1) κ₂
    (c₃ 0) (c₃ 1) κ₃ hnc'
  refine ⟨?_, ?_⟩
  · rcases hrc.1 with ⟨Q, hQ, hQuniq⟩
    refine ⟨L.symm Q, ?_, ?_⟩
    · dsimp only
      simp only [hyperbolicCoreAlong_eq_shifted]
      change shiftedHyperbolicCore (c₁ 0) (c₁ 1) κ₁ (L (L.symm Q)) =
          shiftedHyperbolicCore (c₂ 0) (c₂ 1) κ₂ (L (L.symm Q)) ∧
        shiftedHyperbolicCore (c₂ 0) (c₂ 1) κ₂ (L (L.symm Q)) =
          shiftedHyperbolicCore (c₃ 0) (c₃ 1) κ₃ (L (L.symm Q))
      rw [L.apply_symm_apply]
      exact hQ
    · intro P hP
      simp only [hyperbolicCoreAlong_eq_shifted] at hP
      have hPQ : L P = Q := hQuniq (L P) hP
      exact (L.symm_apply_apply P).symm.trans (congrArg L.symm hPQ)
  · intro hκ₁₂ hκ₂₃ P h₁₂ h₂₃
    rw [hyperbolicCoreAlong_eq_shifted, hyperbolicCoreAlong_eq_shifted] at h₁₂ h₂₃
    rw [hyperbolicPowerAlong_eq_shifted, hyperbolicPowerAlong_eq_shifted,
      hyperbolicPowerAlong_eq_shifted]
    exact hrc.2 hκ₁₂ hκ₂₃ (L P) h₁₂ h₂₃

/-! ### Formalization Note Witness and Non-Vacuity -/

/-- Counterexample for unequal scaling constants `|κ₁| ≠ |κ₂|` in Theorem 6.2:
the hyperbolas `H₁ : x * y = 1` and `H₂ : (x - 1) * (y - 1) = 5` intersect at two distinct real
points `A = ((-3 + √5) / 2, (-3 - √5) / 2)` and `B = ((-3 - √5) / 2, (-3 + √5) / 2)`, and the
point `P = (0, -3)` lies on their common chord `AB` (given by `x + y + 3 = 0`) away from `A` and
`B` with equal core quantities `shiftedHyperbolicCore 0 0 1 P = shiftedHyperbolicCore 1 1 5 P`,
yet unequal hyperbolic powers
`shiftedHyperbolicPower 0 0 1 P = 1 ≠ 5 = shiftedHyperbolicPower 1 1 5 P`. -/
theorem erratum_radical_axis_unequal_kappa_example :
    let P := mkPt 0 (-3)
    (∃ A B : Plane,
      A ≠ B ∧
        shiftedHyperbolicCore 0 0 1 A = 0 ∧
        shiftedHyperbolicCore 1 1 5 A = 0 ∧
        shiftedHyperbolicCore 0 0 1 B = 0 ∧
        shiftedHyperbolicCore 1 1 5 B = 0 ∧
        P ≠ A ∧
        P ≠ B ∧
        Projectivization.detFinTwo (B - A) (P - A) = 0) ∧
      shiftedHyperbolicCore 0 0 1 P = shiftedHyperbolicCore 1 1 5 P ∧
      P 0 + P 1 + 3 = 0 ∧
      shiftedHyperbolicPower 0 0 1 P = 1 ∧
      shiftedHyperbolicPower 1 1 5 P = 5 ∧
      shiftedHyperbolicPower 0 0 1 P ≠ shiftedHyperbolicPower 1 1 5 P := by
  intro P
  set s := Real.sqrt 5
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set A := mkPt ((-3 + s) / 2) ((-3 - s) / 2)
  set B := mkPt ((-3 - s) / 2) ((-3 + s) / 2)
  refine ⟨⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hAB
    have h0 := congrFun hAB 0
    simp only [A, B, mkPt_zero] at h0
    linarith
  · simp only [A, shiftedHyperbolicCore_mkPt]
    nlinarith
  · simp only [A, shiftedHyperbolicCore_mkPt]
    nlinarith
  · simp only [B, shiftedHyperbolicCore_mkPt]
    nlinarith
  · simp only [B, shiftedHyperbolicCore_mkPt]
    nlinarith
  · intro hPA
    have h0 := congrFun hPA 0
    simp only [P, A, mkPt_zero] at h0
    nlinarith
  · intro hPB
    have h0 := congrFun hPB 0
    simp only [P, B, mkPt_zero] at h0
    linarith
  · rw [Projectivization.detFinTwo_def]
    simp only [P, A, B, Pi.sub_apply, mkPt_zero, mkPt_one]
    ring
  · dsimp [P]
    simp only [shiftedHyperbolicCore_mkPt]
    norm_num
  · dsimp [P]
    simp only [mkPt_zero, mkPt_one]
    norm_num
  · dsimp [P]
    simp only [shiftedHyperbolicPower_def, shiftedHyperbolicCore_mkPt]
    norm_num
  · dsimp [P]
    simp only [shiftedHyperbolicPower_def, shiftedHyperbolicCore_mkPt]
    norm_num
  · dsimp [P]
    simp only [shiftedHyperbolicPower_def, shiftedHyperbolicCore_mkPt]
    norm_num

/-- Unconditional non-vacuity witnesses for Section 6: concrete non-degenerate instances for
`isopticHyperbola_affine_normalize`, `thm_hyperbolic_power`, `thm_hyperbolic_radical_axis_chord`,
and `existsUnique_hyperbolic_radical_center`. -/
theorem hyperbolicPower_nonvacuity :
    (let θ := (1 / 2 : ℝ) * Real.log 2
     let C := isopticCenter RefDirections.diag normA₀ normB₀ θ
     let c₁ :=
       Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.v /
         Projectivization.detFinTwo RefDirections.diag.u RefDirections.diag.v
     let c₂ :=
       Projectivization.detFinTwo RefDirections.diag.u (normB₀ - normA₀) /
         Projectivization.detFinTwo RefDirections.diag.u RefDirections.diag.v
     let κ := -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)
     θ ≠ 0 ∧
       Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.u ≠ 0 ∧
       Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.v ≠ 0 ∧
       κ ≠ 0 ∧
       hyperbolicCoreQuantity κ
         (normalizeToRectangularEquiv C RefDirections.diag (mkPt (7 / 2) (3 / 2))) = 0) ∧
    (let A := mkPt 1 (1 / 1)
     let B := mkPt 2 (1 / 2)
     let P := mkPt 4 (-1 / 2)
     asympSymmetricArea P A * asympSymmetricArea P B = 3 ∧
       hyperbolicPower 1 P = 3) ∧
    (let A := mkPt 1 2
     let B := mkPt 2 1
     let P := mkPt 0 3
     A ≠ B ∧
       shiftedHyperbolicCore 0 0 2 A = 0 ∧
       shiftedHyperbolicCore 3 3 2 A = 0 ∧
       shiftedHyperbolicCore 0 0 2 B = 0 ∧
       shiftedHyperbolicCore 3 3 2 B = 0 ∧
       Projectivization.detFinTwo (B - A) (P - A) = 0 ∧
       shiftedHyperbolicCore 0 0 2 P = shiftedHyperbolicCore 3 3 2 P ∧
       shiftedHyperbolicPower 0 0 2 P = 4 ∧
       shiftedHyperbolicPower 3 3 2 P = 4) ∧
    (Projectivization.detFinTwo (mkPt 1 0 - mkPt 0 0) (mkPt 0 1 - mkPt 0 0) ≠ 0 ∧
      ∃! P : Plane,
        shiftedHyperbolicCore 0 0 1 P = shiftedHyperbolicCore 1 0 (-1) P ∧
          shiftedHyperbolicCore 1 0 (-1) P = shiftedHyperbolicCore 0 1 (-1) P ∧
          P = mkPt 2 2 ∧
          shiftedHyperbolicPower 0 0 1 P = 3 ∧
          shiftedHyperbolicPower 1 0 (-1) P = 3 ∧
          shiftedHyperbolicPower 0 1 (-1) P = 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnv := isopticHyperbolas_nonvacuity
    have hθ : (1 / 2 : ℝ) * Real.log 2 ≠ 0 := hnv.1
    have hAu : Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.u ≠ 0 := hnv.2.1
    have hAv : Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.v ≠ 0 := hnv.2.2.1
    have hhyp :
        isopticHyperbolaEq RefDirections.diag normA₀ normB₀ ((1 / 2 : ℝ) * Real.log 2)
          (mkPt (7 / 2) (3 / 2)) := hnv.2.2.2.1.2.2.2.2.2.1
    have hnorm := isopticHyperbola_affine_normalize RefDirections.diag hAu hAv hθ
    exact ⟨hθ, hAu, hAv, hnorm.1, (hnorm.2 (mkPt (7 / 2) (3 / 2))).mp hhyp⟩
  · have hpow := thm_hyperbolic_power (κ := 1) (α := 1) (β := 2) (p := 4) (q := -1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hpow
    have hval : |(1 : ℝ)| * |hyperbolicCoreQuantity 1 (mkPt 4 (-1 / 2))| = 3 := by
      rw [hyperbolicCoreQuantity_mkPt]
      norm_num
    refine ⟨hpow.trans hval, ?_⟩
    rw [hyperbolicPower_def]
    exact hval
  · have hAB : mkPt 1 2 ≠ mkPt 2 1 := fun h ↦ by
      have h0 := congrFun h 0
      simp only [mkPt_zero] at h0
      norm_num at h0
    have hA₁ : shiftedHyperbolicCore 0 0 2 (mkPt 1 2) = 0 := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have hA₂ : shiftedHyperbolicCore 3 3 2 (mkPt 1 2) = 0 := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have hB₁ : shiftedHyperbolicCore 0 0 2 (mkPt 2 1) = 0 := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have hB₂ : shiftedHyperbolicCore 3 3 2 (mkPt 2 1) = 0 := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have hdet : Projectivization.detFinTwo (mkPt 2 1 - mkPt 1 2) (mkPt 0 3 - mkPt 1 2) = 0 := by
      rw [Projectivization.detFinTwo_def]
      simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hchord := thm_hyperbolic_radical_axis_chord 0 0 2 3 3 2
      (Or.inl (by norm_num)) hAB hA₁ hA₂ hB₁ hB₂
    have hcore : shiftedHyperbolicCore 0 0 2 (mkPt 0 3) =
        shiftedHyperbolicCore 3 3 2 (mkPt 0 3) := (hchord.2.1 (mkPt 0 3)).mp hdet
    have hp1 : shiftedHyperbolicPower 0 0 2 (mkPt 0 3) = 4 := by
      simp only [shiftedHyperbolicPower_def, shiftedHyperbolicCore_mkPt]; norm_num
    have hp2 : shiftedHyperbolicPower 3 3 2 (mkPt 0 3) = 4 := by
      rw [← hchord.2.2 rfl (mkPt 0 3) hdet]
      exact hp1
    exact ⟨hAB, hA₁, hA₂, hB₁, hB₂, hdet, hcore, hp1, hp2⟩
  · have hnc : Projectivization.detFinTwo (mkPt 1 0 - mkPt 0 0) (mkPt 0 1 - mkPt 0 0) ≠ 0 := by
      rw [Projectivization.detFinTwo_def]
      simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hrc := existsUnique_hyperbolic_radical_center 0 0 1 1 0 (-1) 0 1 (-1) hnc
    have h12 : shiftedHyperbolicCore 0 0 1 (mkPt 2 2) =
        shiftedHyperbolicCore 1 0 (-1) (mkPt 2 2) := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have h23 : shiftedHyperbolicCore 1 0 (-1) (mkPt 2 2) =
        shiftedHyperbolicCore 0 1 (-1) (mkPt 2 2) := by
      simp only [shiftedHyperbolicCore_mkPt]; norm_num
    have hp1 : shiftedHyperbolicPower 0 0 1 (mkPt 2 2) = 3 := by
      simp only [shiftedHyperbolicPower_def, shiftedHyperbolicCore_mkPt]; norm_num
    have hpeq := hrc.2 (by norm_num) (by norm_num) (mkPt 2 2) h12 h23
    refine ⟨hnc, ⟨mkPt 2 2, ⟨h12, h23, rfl, hp1, hpeq.1.symm.trans hp1,
      hpeq.2.1.symm.trans (hpeq.1.symm.trans hp1)⟩, ?_⟩⟩
    rintro P ⟨hP12, hP23, _⟩
    rcases hrc.1 with ⟨Q, _, hQuniq⟩
    exact (hQuniq P ⟨hP12, hP23⟩).trans (hQuniq (mkPt 2 2) ⟨h12, h23⟩).symm

/-- Unconditional non-vacuity witness for the general-`RefDirections` hyperbolic radical axis
and radical center theorems (`thm_hyperbolic_radical_axis_chord_refDirections`,
`existsUnique_hyperbolic_radical_center_refDirections`) on `RefDirections.diag`. -/
theorem hyperbolicPower_refDirections_nonvacuity :
    (let d := RefDirections.diag
     let C₁ := mkPt 0 0
     let C₂ := mkPt 6 0
     let A := mkPt 3 (-1)
     let B := mkPt 3 1
     let P := mkPt 3 (-3)
     A ≠ B ∧
       hyperbolicCoreAlong d C₁ 2 A = 0 ∧
       hyperbolicCoreAlong d C₂ 2 A = 0 ∧
       hyperbolicCoreAlong d C₁ 2 B = 0 ∧
       hyperbolicCoreAlong d C₂ 2 B = 0 ∧
       Projectivization.detFinTwo (B - A) (P - A) = 0 ∧
       hyperbolicCoreAlong d C₁ 2 P = hyperbolicCoreAlong d C₂ 2 P ∧
       hyperbolicPowerAlong d C₁ 2 P = 4 ∧
       hyperbolicPowerAlong d C₂ 2 P = 4) ∧
    (let d := RefDirections.diag
     let C₁ := mkPt 0 0
     let C₂ := mkPt 1 1
     let C₃ := mkPt 1 (-1)
     Projectivization.detFinTwo (C₂ - C₁) (C₃ - C₁) ≠ 0 ∧
       ∃! P : Plane,
         hyperbolicCoreAlong d C₁ 1 P = hyperbolicCoreAlong d C₂ (-1) P ∧
           hyperbolicCoreAlong d C₂ (-1) P = hyperbolicCoreAlong d C₃ (-1) P ∧
           P = mkPt 4 0 ∧
           hyperbolicPowerAlong d C₁ 1 P = 3 ∧
           hyperbolicPowerAlong d C₂ (-1) P = 3 ∧
           hyperbolicPowerAlong d C₃ (-1) P = 3) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hAB : mkPt 3 (-1) ≠ mkPt 3 1 := fun h ↦ by
      have h1 := congrFun h 1
      simp only [mkPt_one] at h1
      norm_num at h1
    have hA₁ : hyperbolicCoreAlong RefDirections.diag (mkPt 0 0) 2 (mkPt 3 (-1)) = 0 := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hA₂ : hyperbolicCoreAlong RefDirections.diag (mkPt 6 0) 2 (mkPt 3 (-1)) = 0 := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hB₁ : hyperbolicCoreAlong RefDirections.diag (mkPt 0 0) 2 (mkPt 3 1) = 0 := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hB₂ : hyperbolicCoreAlong RefDirections.diag (mkPt 6 0) 2 (mkPt 3 1) = 0 := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hdet :
        Projectivization.detFinTwo (mkPt 3 1 - mkPt 3 (-1)) (mkPt 3 (-3) - mkPt 3 (-1)) = 0 := by
      rw [Projectivization.detFinTwo_def]
      simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hdiff : mkPt 0 0 ≠ mkPt 6 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp only [mkPt_zero] at h0
      norm_num at h0
    have hchord := thm_hyperbolic_radical_axis_chord_refDirections RefDirections.diag
      (mkPt 0 0) (mkPt 6 0) 2 2 (Or.inl hdiff) hAB hA₁ hA₂ hB₁ hB₂
    have hcore :
        hyperbolicCoreAlong RefDirections.diag (mkPt 0 0) 2 (mkPt 3 (-3)) =
          hyperbolicCoreAlong RefDirections.diag (mkPt 6 0) 2 (mkPt 3 (-3)) :=
      (hchord.2.1 (mkPt 3 (-3))).mp hdet
    have hp1 : hyperbolicPowerAlong RefDirections.diag (mkPt 0 0) 2 (mkPt 3 (-3)) = 4 := by
      simp only [hyperbolicPowerAlong_def, hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hp2 : hyperbolicPowerAlong RefDirections.diag (mkPt 6 0) 2 (mkPt 3 (-3)) = 4 := by
      rw [← hchord.2.2 rfl (mkPt 3 (-3)) hdet]
      exact hp1
    exact ⟨hAB, hA₁, hA₂, hB₁, hB₂, hdet, hcore, hp1, hp2⟩
  · have hnc : Projectivization.detFinTwo (mkPt 1 1 - mkPt 0 0) (mkPt 1 (-1) - mkPt 0 0) ≠ 0 := by
      rw [Projectivization.detFinTwo_def]
      simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hrc := existsUnique_hyperbolic_radical_center_refDirections RefDirections.diag
      (mkPt 0 0) (mkPt 1 1) (mkPt 1 (-1)) 1 (-1) (-1) hnc
    have h12 :
        hyperbolicCoreAlong RefDirections.diag (mkPt 0 0) 1 (mkPt 4 0) =
          hyperbolicCoreAlong RefDirections.diag (mkPt 1 1) (-1) (mkPt 4 0) := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have h23 :
        hyperbolicCoreAlong RefDirections.diag (mkPt 1 1) (-1) (mkPt 4 0) =
          hyperbolicCoreAlong RefDirections.diag (mkPt 1 (-1)) (-1) (mkPt 4 0) := by
      simp only [hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hp1 : hyperbolicPowerAlong RefDirections.diag (mkPt 0 0) 1 (mkPt 4 0) = 3 := by
      simp only [hyperbolicPowerAlong_def, hyperbolicCoreAlong_def, hyperbolicCoreQuantity_def,
        normalizeToRectangularEquiv_apply, RefDirections.diag_u, RefDirections.diag_v,
        Projectivization.detFinTwo_def, Pi.sub_apply, mkPt_zero, mkPt_one]
      norm_num
    have hpeq := hrc.2 (by norm_num) (by norm_num) (mkPt 4 0) h12 h23
    refine ⟨hnc, ⟨mkPt 4 0, ⟨h12, h23, rfl, hp1, hpeq.1.symm.trans hp1,
      hpeq.2.1.symm.trans (hpeq.1.symm.trans hp1)⟩, ?_⟩⟩
    rintro P ⟨hP12, hP23, _⟩
    rcases hrc.1 with ⟨Q, _, hQuniq⟩
    exact (hQuniq P ⟨hP12, hP23⟩).trans (hQuniq (mkPt 4 0) ⟨h12, h23⟩).symm

end

end Papers.arxiv_2603_22218
