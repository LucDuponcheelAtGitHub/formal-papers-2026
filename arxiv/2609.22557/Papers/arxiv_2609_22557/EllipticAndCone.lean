module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22557.CurveNormalization
public import Papers.arxiv_2609_22557.EllipticAndConeBridge
public import Papers.arxiv_2609_22557.HyperellipticSetup
public import Papers.arxiv_2609_22557.MaroniInvariant
public import Papers.arxiv_2609_22557.ProjectiveModelBridge
public import Papers.arxiv_2609_22557.SingularCurves
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalSubfield
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Modified Elliptic Projection and Cone Models (Sections 3.3–3.4)

This module formalizes Sections 3.3 and 3.4 of Hilario, Salomão, and Martins (arXiv:2609.22557v3):

* **Theorem 3.4 (`thm:elliptic`)**: for `g = 1`, the modified elliptic projection `Φ_e : C̃ ⟶ ℙ³`,
  `(x, y) ↦ (φ(x) : z : y - λ(x) : 1)` with `z = x t + ℓ₁ u`, extends to `P_∞` with image
  `(0 : 1 : 0 : 0)`, normalizes `C_e`, has `Sing C_e = {Q}` where `Q = (0 : 0 : 0 : 1)` is a
  non-split node with branch `P`, has arithmetic genus `2` and `#C_e(k) = #C̃(k) + 1`, and
  preserves maximality over `k`.
* **Theorem 3.5 (`thm:cone`)**: for `g ≥ 4`, the Rosa–Stöhr cone model `Ψ : C̃ ⟶ ℙ^g`,
  `(x, y) ↦ (1 : x : ⋯ : x^{g-1} : Y)` with `Y = t / φ(x)`, lies on the cone over the rational
  normal curve of degree `g - 1` with vertex `Q' = (0 : ⋯ : 0 : 1)`, normalizes `C'` and is an
  isomorphism away from `Q'`, has `Sing C' = {Q'}` where `Q'` is a non-split node with branch `P⁻`,
  has arithmetic genus `g + 1` and `#C'(k) = #C̃(k) + 1`, preserves maximality over `k`, is
  Gorenstein with conductor `𝔠_{Q'} = 𝔪_{P⁻}`, is canonically embedded by `L(K_{C̃} + P⁻)`, and
  has rulings cutting out a `g^1_3` with unique base point `Q'`.
* **Remark 3.6 (`rem:coneswap`)**: replacing `β` by `-β` negates `λ`, fixes `h`, exchanges `P` and
  `P⁻`, and produces a cone model `φ Y² - 2 λ Y - h = 0` whose unique non-split node lies under `P`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂

/-! ### Section 1: Modified Elliptic Projection (`Section 3.3`, Theorem 3.4) -/

section EllipticProjection

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F]

/-- The modified coordinate `z = x t + ℓ₁ u ∈ F` of Section 3.3. -/
def ellipticZ (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    (β : k₂) (y : F) : F :=
  coordX k F * shiftedY hfin hα β y +
    algebraMap k F (interpSlope hfin hα β) * polyToF k F (minpoly k α)

theorem ellipticZ_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticZ hfin hα β y = coordX k F * shiftedY hfin hα β y +
      algebraMap k F (interpSlope hfin hα β) * polyToF k F (minpoly k α) := by rfl

/-- Expanded identity `z = x y - (ℓ₀ + ℓ₁ σ) x + ℓ₁ η`. -/
theorem ellipticZ_eq_mul_y_sub (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticZ hfin hα β y =
      coordX k F * y -
        algebraMap k F (interpIntercept hfin hα β + interpSlope hfin hα β * quadTrace hfin α) *
          coordX k F +
        algebraMap k F (interpSlope hfin hα β * quadNorm hfin α) := by
  rw [ellipticZ_def, shiftedY_def, interpPoly_def, minpoly_eq_quad hfin hα]
  simp only [map_add, map_sub, map_mul, map_pow, polyToF_C, polyToF_X]; ring

/-- The projective coordinate tuple `(φ(x) : z : y - λ(x) : 1)` in `ℙ³` for Theorem 3.4. -/
def ellipticTuple (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) : Fin 4 → F :=
  ![polyToF k F (minpoly k α), ellipticZ hfin hα β y, shiftedY hfin hα β y, 1]

theorem ellipticTuple_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticTuple hfin hα β y =
      ![polyToF k F (minpoly k α), ellipticZ hfin hα β y, shiftedY hfin hα β y, 1] := by rfl

@[simp] theorem ellipticTuple_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticTuple hfin hα β y 0 = polyToF k F (minpoly k α) := by rfl
@[simp] theorem ellipticTuple_one (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticTuple hfin hα β y 1 = ellipticZ hfin hα β y := by rfl
@[simp] theorem ellipticTuple_two (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticTuple hfin hα β y 2 = shiftedY hfin hα β y := by rfl
@[simp] theorem ellipticTuple_three (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    ellipticTuple hfin hα β y 3 = 1 := by rfl

/-- **Equation**: `t² u = (z - ℓ₁ u)² - σ t (z - ℓ₁ u) + η t²`. -/
theorem elliptic_eq_Ie (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    let u := polyToF k F (minpoly k α); let z := ellipticZ hfin hα β y
    let t := shiftedY hfin hα β y; let l1 := algebraMap k F (interpSlope hfin hα β)
    t ^ 2 * u = (z - l1 * u) ^ 2 - algebraMap k F (quadTrace hfin α) * t * (z - l1 * u) +
      algebraMap k F (quadNorm hfin α) * t ^ 2 := by
  intro u z t l1
  have hxt : z - l1 * u = coordX k F * t := by simp only [z, ellipticZ_def, l1, u, t]; ring
  rw [hxt]; simp only [u, minpoly_eq_quad hfin hα, map_add, map_sub, map_mul, map_pow,
    polyToF_C, polyToF_X]; ring

variable [IsScalarTower k (RatFunc k) F]

/-- For `g = 1`, `v_{P_∞}(z) = -5`. -/
theorem ord_placeInfty_ellipticZ (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hdeg : f.natDegree = 3) (β : k₂)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy).ord (ellipticZ hfin hα β y) =
      -5 := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  let p : k[X] := Polynomial.C (interpSlope hfin hα β * quadNorm hfin α) -
    Polynomial.C (interpIntercept hfin hα β + interpSlope hfin hα β * quadTrace hfin α) *
      Polynomial.X
  have hz : ellipticZ hfin hα β y = coordX k F * y + polyToF k F p := by
    rw [ellipticZ_eq_mul_y_sub hfin hα β y]; simp only [p, map_sub, map_mul, polyToF_C, polyToF_X]
    ring
  have hord_xy : (placeInfty hodd hgen hy).ord (coordX k F * y) = -5 := by
    rw [(placeInfty hodd hgen hy).ord_mul (coordX_ne_zero (k := k)) (y_ne_zero_of_oddModel hodd hy),
      ord_placeInfty_coordX, ord_placeInfty_y (g := 1) hdeg hgen hy]; norm_num
  rw [hz]; by_cases hp0 : polyToF k F p = 0
  · rw [hp0, add_zero, hord_xy]
  · have hp_deg : p.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_C]; omega)
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
    have hord_p : -2 ≤ (placeInfty hodd hgen hy).ord (polyToF k F p) := by
      rw [ord_placeInfty_polyToF hodd hgen hy]; omega
    rw [(placeInfty hodd hgen hy).ord_add_eq_min_of_ord_ne
        (mul_ne_zero (coordX_ne_zero (k := k)) (y_ne_zero_of_oddModel hodd hy)) hp0 (by omega),
      hord_xy]; omega

theorem ellipticZ_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hdeg : f.natDegree = 3) (β : k₂)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    ellipticZ hfin hα β y ≠ 0 := fun h0 ↦ by
  have h := ord_placeInfty_ellipticZ hfin hα hdeg β hgen hy; rw [h0, Place.ord_zero] at h; omega

/-- **Equation**:
`t³ + 2 ℓ₁ t (z - ℓ₁ u) + 2 ℓ₀ t² = u (h₁ (z - ℓ₁ u) + h₀ t)`. -/
theorem elliptic_eq_IIe (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hdeg : f.natDegree = 3)
    {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    let u := polyToF k F (minpoly k α); let z := ellipticZ hfin hα β y
    let t := shiftedY hfin hα β y; let l1 := algebraMap k F (interpSlope hfin hα β)
    let l0 := algebraMap k F (interpIntercept hfin hα β); let h := quotientPoly hfin hα f β
    t ^ 3 + 2 * l1 * t * (z - l1 * u) + 2 * l0 * t ^ 2 =
      u * (algebraMap k F (h.coeff 1) * (z - l1 * u) + algebraMap k F (h.coeff 0) * t) := by
  intro u z t l1 l0 h
  have hxt : z - l1 * u = coordX k F * t := by simp only [z, ellipticZ_def, l1, u, t]; ring
  have hdeg_h : h.natDegree = 1 := natDegree_quotientPoly hfin hα (g := 1) le_rfl hdeg hβ
  have hh_eval : polyToF k F h =
      algebraMap k F (h.coeff 1) * coordX k F + algebraMap k F (h.coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_h.le]
    simp only [map_add, map_mul, polyToF_C, polyToF_X]
  have hlam_eval : polyToF k F (interpPoly hfin hα β) = l0 + l1 * coordX k F := by
    rw [interpPoly_def]; simp only [map_add, map_mul, polyToF_C, polyToF_X, l0, l1]
  rw [hxt]
  have hfe' : t ^ 2 + 2 * (l0 + l1 * coordX k F) * t =
      u * (algebraMap k F (h.coeff 1) * coordX k F + algebraMap k F (h.coeff 0)) := by
    dsimp only [u, t]; rw [← hlam_eval, ← hh_eval]; exact functional_equation hfin hα hβ hy
  linear_combination t * hfe'

section EllipticScheme

variable (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {f : k[X]} (hdeg : f.natDegree = 3) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))

/-- The modified elliptic morphism `Φ_e : C̃ ⟶ ℙ³` of Theorem 3.4. -/
abbrev ellipticMorphism :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ⟶ projectiveSpace k 3 :=
  projMorphismOfTuple
    (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (ellipticTuple hfin hα β y) 3

/-- The modified elliptic curve `C_e = Φ_e(C̃) ⊂ ℙ³` of Theorem 3.4. -/
abbrev ellipticCurve : Scheme.{u} :=
  imageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (ellipticTuple hfin hα β y) 3

/-- The normalization morphism `C̃ ⟶ C_e`. -/
abbrev toEllipticCurve :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ⟶ ellipticCurve hfin hα hdeg β hgen hy :=
  toImageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (ellipticTuple hfin hα β y) 3

/-- The closed immersion `C_e ↪ ℙ³`. -/
abbrev ellipticCurveι : ellipticCurve hfin hα hdeg β hgen hy ⟶ projectiveSpace k 3 :=
  imageCurveι (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (ellipticTuple hfin hα β y) 3

include hdeg hgen hy in
private theorem elliptic_eq_top_of_mem {L : IntermediateField k F}
    (huL : polyToF k F (minpoly k α) ∈ L) (hzL : ellipticZ hfin hα β y ∈ L)
    (htL : shiftedY hfin hα β y ∈ L) : L = ⊤ := by
  have ht0 := shiftedY_ne_zero hfin hα (g := 1) le_rfl hdeg β hgen hy
  have hxL : coordX k F ∈ L :=
    (show coordX k F = (ellipticZ hfin hα β y - algebraMap k F (interpSlope hfin hα β) *
        polyToF k F (minpoly k α)) / shiftedY hfin hα β y by
      rw [ellipticZ_def]; field_simp [ht0]; ring) ▸
      L.div_mem (L.sub_mem hzL (L.mul_mem (L.algebraMap_mem _) huL)) htL
  have hyL : y ∈ L :=
    (show y = shiftedY hfin hα β y + algebraMap k F (interpIntercept hfin hα β) +
        algebraMap k F (interpSlope hfin hα β) * coordX k F by
      rw [shiftedY_def, interpPoly_def]; simp only [map_add, map_mul, polyToF_C, polyToF_X]; ring) ▸
      L.add_mem (L.add_mem htL (L.algebraMap_mem _)) (L.mul_mem (L.algebraMap_mem _) hxL)
  exact intermediateField_eq_top_of_coordX_y_mem hgen hxL hyL

include hdeg hgen hy in
/-- Birationality of `Φ_e` on chart `{S ≠ 0}`: `k(u, z, t) = F`. -/
theorem elliptic_birational_chart3 :
    IntermediateField.adjoin k
      (Set.range fun j : Fin 3 ↦
        ellipticTuple hfin hα β y ((3 : Fin 4).succAbove j) / ellipticTuple hfin hα β y 3) = ⊤ := by
  let S : Set F := Set.range fun j : Fin 3 ↦
    ellipticTuple hfin hα β y ((3 : Fin 4).succAbove j) / ellipticTuple hfin hα β y 3
  have hmem : ∀ j : Fin 3, ellipticTuple hfin hα β y ((3 : Fin 4).succAbove j) ∈
      IntermediateField.adjoin k S := fun j ↦ by
    have h := IntermediateField.subset_adjoin k S ⟨j, rfl⟩; dsimp only at h
    rwa [ellipticTuple_three, div_one] at h
  refine elliptic_eq_top_of_mem hfin hα hdeg β hgen hy ?_ ?_ ?_
  · have h := hmem 0; rwa [show (3 : Fin 4).succAbove 0 = 0 by decide, ellipticTuple_zero] at h
  · have h := hmem 1; rwa [show (3 : Fin 4).succAbove 1 = 1 by decide, ellipticTuple_one] at h
  · have h := hmem 2; rwa [show (3 : Fin 4).succAbove 2 = 2 by decide, ellipticTuple_two] at h

include hdeg hgen hy in
private theorem ellipticBir : IsBirationalChart (k := k) (ellipticTuple hfin hα β y) 3 :=
  (isBirationalChart_iff ..).mpr ⟨by simp, elliptic_birational_chart3 hfin hα hdeg β hgen hy⟩

/-- `C_e` is a curve over `k`. -/
theorem isCurveOver_ellipticCurve : (ellipticCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
  (ellipticBir hfin hα hdeg β hgen hy).isCurveOver _ (coordX_ne_zero (k := k)) transcendental_coordX

/-- `k` is integrally closed in `k(C_e)`. -/
theorem isIntegrallyClosedIn_ellipticCurve :
    IsIntegrallyClosedIn k (ellipticCurve hfin hα hdeg β hgen hy).functionField :=
  isIntegrallyClosedIn_imageCurve_functionField _ (coordX_ne_zero (k := k)) transcendental_coordX _
    (by simp) (by simp) (elliptic_birational_chart3 hfin hα hdeg β hgen hy)
    (isIntegrallyClosedIn_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)

/-- **Theorem 3.4(a)** (normalization): `C̃ ≅ curveNormalization C_e` over `C_e`. -/
def ellipticSmoothIsoNormalization :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ≅ curveNormalization (ellipticCurve hfin hα hdeg β hgen hy) :=
  (twoChartModelIsoNormalization _ (coordX_ne_zero (k := k)) transcendental_coordX _
    (by simp) (by simp) (elliptic_birational_chart3 hfin hα hdeg β hgen hy)).trans
    (curveNormalizationIso (ellipticCurve hfin hα hdeg β hgen hy)).symm

theorem ellipticSmoothIsoNormalization_hom_comp :
    (ellipticSmoothIsoNormalization hfin hα hdeg β hgen hy).hom ≫
        curveNormalizationHom (ellipticCurve hfin hα hdeg β hgen hy) =
      toEllipticCurve hfin hα hdeg β hgen hy :=
  (ellipticBir hfin hα hdeg β hgen hy).isoNorm_comp _ (coordX_ne_zero (k := k))
    transcendental_coordX

/-- The codimension-one point of `C_e` underlying a place `R` of `F`. -/
def ellipticPointOfPlace (R : Place k F) :
    CodimensionOnePoint (ellipticCurve hfin hα hdeg β hgen hy) :=
  (ellipticBir hfin hα hdeg β hgen hy).pt _ (coordX_ne_zero (k := k)) transcendental_coordX R

theorem ellipticPointOfPlace_coe (R : Place k F) :
    (ellipticPointOfPlace hfin hα hdeg β hgen hy R : ellipticCurve hfin hα hdeg β hgen hy) =
      toEllipticCurve hfin hα hdeg β hgen hy
        ((twoChartModel.equivPlace (hF := isFunctionField_of_oddModel
          (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)
          (hx := coordX_ne_zero (k := k)) transcendental_coordX).symm R : _) :=
  (ellipticBir hfin hα hdeg β hgen hy).pt_coe _ (coordX_ne_zero (k := k)) transcendental_coordX R

/-- **Theorem 3.4(a)** at `P_∞`: `Φ_e(P_∞) = (0 : 1 : 0 : 0)` in chart `{W ≠ 0}` with coordinate
valuations `v_{P_∞}(u/z) = 1`, `v_{P_∞}(t/z) = 2`, `v_{P_∞}(1/z) = 5`. -/
theorem ellipticMorphism_placeInfty :
    let hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
    let Pinf := placeInfty hodd hgen hy; let s := ellipticTuple hfin hα β y
    (∀ j : Fin 4, s j / s 1 ∈ Pinf.integers) ∧
      Pinf.ord (s 0 / s 1) = 1 ∧ Pinf.ord (s 2 / s 1) = 2 ∧ Pinf.ord (s 3 / s 1) = 5 ∧
      (∀ (j : Fin 3) (hreg : s ((1 : Fin 4).succAbove j) / s 1 ∈ Pinf.integers),
        IsLocalRing.residue Pinf.integers ⟨s ((1 : Fin 4).succAbove j) / s 1, hreg⟩ = 0) ∧
      ellipticMorphism hfin hα hdeg β hgen hy
          ((twoChartModel.equivPlace (hF := isFunctionField_of_oddModel hodd hgen hy)
            (hx := coordX_ne_zero (k := k)) transcendental_coordX).symm Pinf : _) ∈
        projectiveSpaceBasicOpen k 3 1 := by
  intro hodd Pinf s
  have hz0 := ellipticZ_ne_zero hfin hα hdeg β hgen hy
  have hz_ord := ord_placeInfty_ellipticZ hfin hα hdeg β hgen hy
  have hu0 : polyToF k F (minpoly k α) ≠ 0 :=
    polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero
  have hu_ord : Pinf.ord (polyToF k F (minpoly k α)) = -4 := by
    rw [ord_placeInfty_polyToF hodd hgen hy, natDegree_minpoly_quad hfin hα]; norm_num
  have ht0 := shiftedY_ne_zero hfin hα (g := 1) le_rfl hdeg β hgen hy
  have ht_ord := ord_placeInfty_shiftedY_eq hfin hα (g := 1) le_rfl hdeg β hgen hy
  have ho0 : Pinf.ord (s 0 / s 1) = 1 := by
    dsimp only [s]; rw [ellipticTuple_zero, ellipticTuple_one, Pinf.ord_div hu0 hz0, hu_ord, hz_ord]
    norm_num
  have ho2 : Pinf.ord (s 2 / s 1) = 2 := by
    dsimp only [s]; rw [ellipticTuple_two, ellipticTuple_one, Pinf.ord_div ht0 hz0, ht_ord, hz_ord]
    norm_num
  have ho3 : Pinf.ord (s 3 / s 1) = 5 := by
    dsimp only [s]
    rw [ellipticTuple_three, ellipticTuple_one, Pinf.ord_div one_ne_zero hz0, Place.ord_one, hz_ord]
    norm_num
  have hreg : ∀ j : Fin 4, s j / s 1 ∈ Pinf.integers := fun j ↦ by
    rw [Pinf.mem_integers_iff_ord_nonneg]
    fin_cases j <;> dsimp
    · change 0 ≤ Pinf.ord (s 0 / s 1); omega
    · change 0 ≤ Pinf.ord (s 1 / s 1); rw [div_self (by simp [s, hz0]), Place.ord_one]
    · omega
    · omega
  refine ⟨hreg, ho0, ho2, ho3, fun j hj ↦ ?_,
    projMorphismOfTuple_mem_basicOpen _ (coordX_ne_zero (k := k)) transcendental_coordX s
      (by simp [s]) (by simp [s, hz0]) Pinf hreg⟩
  fin_cases j
  · exact (Pinf.residue_eq_zero_iff_ord_pos (f := ⟨s 0 / s 1, hj⟩) (div_ne_zero hu0 hz0)).mpr
      (by change 0 < Pinf.ord (s 0 / s 1); omega)
  · exact (Pinf.residue_eq_zero_iff_ord_pos (f := ⟨s 2 / s 1, hj⟩) (div_ne_zero ht0 hz0)).mpr
      (by change 0 < Pinf.ord (s 2 / s 1); omega)
  · exact (Pinf.residue_eq_zero_iff_ord_pos (f := ⟨s 3 / s 1, hj⟩)
        (div_ne_zero one_ne_zero hz0)).mpr (by change 0 < Pinf.ord (s 3 / s 1); omega)

private theorem elliptic_mem_chart3 {R : Place k F}
    (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy) :
    (ellipticPointOfPlace hfin hα hdeg β hgen hy R : ellipticCurve hfin hα hdeg β hgen hy) ∈
      chartOpenOnImageCurve _ (coordX_ne_zero (k := k)) transcendental_coordX
        (ellipticTuple hfin hα β y) 3 3 := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  refine (ellipticBir hfin hα hdeg β hgen hy).mem_chartOpen_of_projMorphism _
    (coordX_ne_zero (k := k)) transcendental_coordX <| projMorphismOfTuple_mem_basicOpen _
      (coordX_ne_zero (k := k)) transcendental_coordX (ellipticTuple hfin hα β y) (by simp)
      (by simp) R fun j ↦ ?_
  rw [ellipticTuple_three, div_one]; fin_cases j <;> dsimp
  · exact polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _
  · change ellipticZ hfin hα β y ∈ R.integers; rw [ellipticZ_def, shiftedY_def]
    exact add_mem (mul_mem (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
      (sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _)))
      (mul_mem (R.algebraMap_mem_integers _)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _))
  · change shiftedY hfin hα β y ∈ R.integers; rw [shiftedY_def]
    exact sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
      (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _)
  · exact one_mem _

private theorem ellipticPointOfPlace_ne_placeInfty
    {R : Place k F} (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy) :
    ellipticPointOfPlace hfin hα hdeg β hgen hy R ≠
      ellipticPointOfPlace hfin hα hdeg β hgen hy
        (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy) := fun heq ↦ by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg; let Pinf := placeInfty hodd hgen hy
  have hs3 : ellipticTuple hfin hα β y 3 ≠ 0 := by simp
  have h0 := chartSubalgebra_le_integers_of_mem_chartOpen _ (coordX_ne_zero (k := k))
    transcendental_coordX (ellipticTuple hfin hα β y) hs3 hs3
    (heq ▸ elliptic_mem_chart3 hfin hα hdeg β hgen hy hRinf)
    (ellipticPointOfPlace_coe _ _ _ _ _ _ Pinf).symm
    (div_mem_chartSubalgebra (k := k) (ellipticTuple hfin hα β y) 3 0)
  rw [show (3 : Fin 4).succAbove 0 = 0 by decide, ellipticTuple_zero, ellipticTuple_three,
    div_one] at h0
  have hord := Pinf.mem_integers_iff_ord_nonneg.mp h0
  rw [ord_placeInfty_polyToF hodd hgen hy, natDegree_minpoly_quad hfin hα] at hord; omega

/-- **Theorem 3.4**: for `g = 1` and a degree-two place `P` with
`f(α) = β² ≠ 0` and `1 ≤ v_P(y - λ(x))`, the modified elliptic curve `C_e = Φ_e(C̃) ⊂ ℙ³` has exact
singular locus `{Q}` with `Q = Φ_e(P) = (0 : 0 : 0 : 1)` a non-split node of branch `P`
(irrespective of `β`), arithmetic genus `2`, `#C_e(k) = #C̃(k) + 1`, and attains the Aubry–Perret
bound whenever `C̃` is maximal over `k`. -/
theorem theorem_elliptic [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let C := ellipticCurve hfin hα hdeg β hgen hy
    let _ : C.IsCurveOver k := isCurveOver_ellipticCurve hfin hα hdeg β hgen hy
    let Q := ellipticPointOfPlace hfin hα hdeg β hgen hy P
    let eC := imageCurveFunctionFieldEquiv _ (coordX_ne_zero (k := k)) transcendental_coordX
      (ellipticTuple hfin hα β y) (by simp) (by simp)
      (elliptic_birational_chart3 hfin hα hdeg β hgen hy)
    IsNonSplitSingularity k C Q ∧ branches k C Q = {P.map eC.symm} ∧ singularLocus k C = {Q} ∧
      geometricGenus k C = 1 ∧ arithmeticGenus k C = 2 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k = Nat.card {R : Place k F | R.degree = 1} + 1 ∧
      (Nat.card {R : Place k F | R.degree = 1} =
          Nat.card k + 1 + 1 * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) →
        IsMaximalCurve k C) := by
  classical
  intro C _ Q eC
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  let hF := isFunctionField_of_oddModel hodd hgen hy; let Pinf := placeInfty hodd hgen hy
  let s := ellipticTuple hfin hα β y; have hb := ellipticBir hfin hα hdeg β hgen hy
  have hx0 : coordX k F ≠ 0 := coordX_ne_zero (k := k)
  have hxt : Transcendental k (coordX k F) := transcendental_coordX
  have hPinf : P ≠ Pinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP).1
  have hu0 : polyToF k F (minpoly k α) ≠ 0 :=
    polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero
  have ht0 := shiftedY_ne_zero hfin hα (g := 1) le_rfl hdeg β hgen hy
  have hz0 := ellipticZ_ne_zero hfin hα hdeg β hgen hy
  let h_poly := quotientPoly hfin hα f β
  have hdeg_h : h_poly.natDegree = 1 := natDegree_quotientPoly hfin hα (g := 1) le_rfl hdeg hβ
  have hh_irr : Irreducible h_poly := Polynomial.irreducible_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree (quotientPoly_ne_zero hfin hα (g := 1) le_rfl hdeg hβ),
      hdeg_h]; rfl)
  have hprod : shiftedY hfin hα β y * (y + polyToF k F (interpPoly hfin hα β)) =
      polyToF k F (minpoly k α) * polyToF k F h_poly := by
    have hfe := functional_equation hfin hα hβ hy
    rw [shiftedY_def] at hfe ⊢; linear_combination hfe
  have hys0 : y + polyToF k F (interpPoly hfin hα β) ≠ 0 :=
    (mul_ne_zero_iff.mp (hprod ▸ mul_ne_zero hu0 (polyToF_ne_zero hh_irr.ne_zero))).2
  have hmem3 : ∀ R ≠ Pinf, (hb.pt hF hx0 hxt R : C) ∈ chartOpenOnImageCurve hF hx0 hxt s 3 3 :=
    fun R hR ↦ elliptic_mem_chart3 hfin hα hdeg β hgen hy hR
  have hu_ch3 : polyToF k F (minpoly k α) ∈ chartSubalgebra (k := k) s 3 := by
    have h := div_mem_chartSubalgebra (k := k) s 3 0; dsimp only [s] at h
    rwa [show (3 : Fin 4).succAbove 0 = 0 by decide, ellipticTuple_zero, ellipticTuple_three,
      div_one] at h
  have hz_ch3 : ellipticZ hfin hα β y ∈ chartSubalgebra (k := k) s 3 := by
    have h := div_mem_chartSubalgebra (k := k) s 3 1; dsimp only [s] at h
    rwa [show (3 : Fin 4).succAbove 1 = 1 by decide, ellipticTuple_one, ellipticTuple_three,
      div_one] at h
  have ht_ch3 : shiftedY hfin hα β y ∈ chartSubalgebra (k := k) s 3 := by
    have h := div_mem_chartSubalgebra (k := k) s 3 2; dsimp only [s] at h
    rwa [show (3 : Fin 4).succAbove 2 = 2 by decide, ellipticTuple_two, ellipticTuple_three,
      div_one] at h
  have hPu_ord := ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα
  have hPh_ord : P.ord (polyToF k F h_poly) = 0 := by
    rw [polyToF_eq_algebraMap,
      Place.ord_algebraMap_eq_of_restrict_eq (irreducible_minpoly_quad hfin α) hP,
      multiplicity_eq_zero_of_not_dvd fun hd ↦ by
        have hle := Polynomial.natDegree_le_of_dvd hd hh_irr.ne_zero
        rw [natDegree_minpoly_quad hfin hα, hdeg_h] at hle; omega]; simp
  have hPt_ord : P.ord (shiftedY hfin hα β y) = 1 := by
    have hys := (ord_shiftedY_dichotomy h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP).2.2.mp
      ht
    have hord := congrArg P.ord hprod
    rw [P.ord_mul ht0 hys0, P.ord_mul hu0 (polyToF_ne_zero hh_irr.ne_zero), hys, hPu_ord,
      hPh_ord] at hord; omega
  have hpos_u_t : ∀ R ≠ Pinf, 0 < R.ord (polyToF k F (minpoly k α)) →
      0 < R.ord (shiftedY hfin hα β y) → R = P := fun R hR hRu hRt ↦ by
    rcases eq_or_eq_conjugatePlace_of_ord_minpoly_pos h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα
        hgen hy hP hR hRu with rfl | rfl
    · rfl
    · have := ord_shiftedY_conjugatePlace_eq_zero h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα
        hgen hy hP ht; omega
  have huniP : ∀ R', hb.pt hF hx0 hxt R' = hb.pt hF hx0 hxt P → R' = P := fun R' hR' ↦ by
    have hR'inf : R' ≠ Pinf := fun h ↦ ellipticPointOfPlace_ne_placeInfty hfin hα hdeg β hgen hy
      hPinf (hR'.symm.trans (h ▸ rfl))
    exact hpos_u_t R' hR'inf
      ((R'.valuation_lt_one_iff_ord_pos hu0).mp <|
        (hb.val_lt_one_iff hF hx0 hxt hR'.symm
          (hb.chart_le_st hF hx0 hxt hb.hs₀ (hmem3 P hPinf) hu_ch3)).mp
          ((P.valuation_lt_one_iff_ord_pos hu0).mpr (by omega)))
      ((R'.valuation_lt_one_iff_ord_pos ht0).mp <|
        (hb.val_lt_one_iff hF hx0 hxt hR'.symm
          (hb.chart_le_st hF hx0 hxt hb.hs₀ (hmem3 P hPinf) ht_ch3)).mp
          ((P.valuation_lt_one_iff_ord_pos ht0).mpr (by omega)))
  have hPz_ge : 1 ≤ P.ord (ellipticZ hfin hα β y) := by
    rw [ellipticZ_def]
    have h1 : 1 ≤ P.ord (coordX k F * shiftedY hfin hα β y) := by
      rw [P.ord_mul hx0 ht0, hPt_ord]
      have := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hPinf Polynomial.X
      rw [polyToF_X] at this; omega
    by_cases hslope : interpSlope hfin hα β = 0
    · simpa [hslope] using h1
    · have h2' : 1 ≤ P.ord (algebraMap k F (interpSlope hfin hα β) *
          polyToF k F (minpoly k α)) := by
        rw [P.ord_mul ((_root_.map_ne_zero _).mpr hslope) hu0, P.ord_algebraMap, zero_add, hPu_ord]
      exact (le_min h1 h2').trans (P.min_ord_le_ord_add (by rwa [← ellipticZ_def]))
  have hstP : hb.st hF hx0 hxt P = nonSplitNodeSubalgebra P := by
    let z' := ellipticZ hfin hα β y -
      algebraMap k F (interpSlope hfin hα β) * polyToF k F (minpoly k α)
    have hz't_eq : z' / shiftedY hfin hα β y = coordX k F := by
      dsimp only [z']; rw [ellipticZ_def]; field_simp [ht0]; ring
    refine hb.st_eq_nonSplit_of_chart hF hx0 hxt hb.hs₀ hb.hbir hPdeg (hmem3 P hPinf) huniP
      (fun j _ ↦ ?_) hu_ch3 hPu_ord ht_ch3 hPt_ord
      (Subalgebra.sub_mem _ hz_ch3 (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hu_ch3))
      (hz't_eq ▸ coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf) ?_
    · rw [ellipticTuple_three, div_one]; fin_cases j
      · change 1 ≤ P.ord (polyToF k F (minpoly k α)); omega
      · exact hPz_ge
      · change 1 ≤ P.ord (shiftedY hfin hα β y); omega
    · rw [show (⟨z' / shiftedY hfin hα β y, _⟩ : P.integers) =
          ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf⟩ from
        Subtype.ext hz't_eq]
      exact residue_coordX_notMem_range hfin hodd hgen hy hα hP hPdeg
  have hns : IsNonSplitSingularity k C Q :=
    (hb.isNonSplit_and_gorenstein_of_st_eq hF hx0 hxt P hPdeg huniP hstP).1
  have hsmooth : ∀ Q' : CodimensionOnePoint C, Q' ≠ Q → singularityDegree k C Q' = 0 := by
    intro Q' hQ'ne; obtain ⟨R, rfl⟩ := hb.pt_surj hF hx0 hxt Q'
    have hRneP : R ≠ P := fun h ↦ hQ'ne (h ▸ rfl)
    by_cases hRinf : R = Pinf
    · subst hRinf
      have hbir1 : IntermediateField.adjoin k
          (Set.range fun j : Fin 3 ↦ s ((1 : Fin 4).succAbove j) / s 1) = ⊤ := by
        let S1 : Set F := Set.range fun j : Fin 3 ↦ s ((1 : Fin 4).succAbove j) / s 1
        let L := IntermediateField.adjoin k S1
        have hzL : ellipticZ hfin hα β y ∈ L := by
          have h := L.inv_mem (IntermediateField.subset_adjoin k S1 ⟨2, rfl⟩)
          dsimp only [s] at h
          rwa [show (1 : Fin 4).succAbove 2 = 3 by decide, ellipticTuple_three, ellipticTuple_one,
            one_div, inv_inv] at h
        refine elliptic_eq_top_of_mem hfin hα hdeg β hgen hy ?_ hzL ?_
        · have h := L.mul_mem (IntermediateField.subset_adjoin k S1 ⟨0, rfl⟩) hzL
          dsimp only [s] at h
          rwa [show (1 : Fin 4).succAbove 0 = 0 by decide, ellipticTuple_zero, ellipticTuple_one,
            div_mul_cancel₀ _ hz0] at h
        · have h := L.mul_mem (IntermediateField.subset_adjoin k S1 ⟨1, rfl⟩) hzL
          dsimp only [s] at h
          rwa [show (1 : Fin 4).succAbove 1 = 2 by decide, ellipticTuple_two, ellipticTuple_one,
            div_mul_cancel₀ _ hz0] at h
      have hinf_props := ellipticMorphism_placeInfty hfin hα hdeg β hgen hy
      have hmem1 := hb.mem_chartOpen_of_projMorphism hF hx0 hxt hinf_props.2.2.2.2.2
      exact hb.smooth_of_st_eq_integers hF hx0 hxt Pinf <|
        hb.st_eq_integers_of_deg1 hF hx0 hxt (by simp [hz0]) hbir1 (degree_placeInfty hodd hgen hy)
          hmem1 (fun R' hR' ↦ by_contra fun hne ↦
            ellipticPointOfPlace_ne_placeInfty hfin hα hdeg β hgen hy hne hR')
          (by have h := div_mem_chartSubalgebra (k := k) s 1 0
              rwa [show (1 : Fin 4).succAbove 0 = 0 by decide] at h) hinf_props.2.1
    · have hRt_nn : 0 ≤ R.ord (shiftedY hfin hα β y) := R.mem_integers_iff_ord_nonneg.mp (by
        rw [shiftedY_def]; exact sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
          (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _))
      have hx_st : coordX k F ∈ hb.st hF hx0 hxt R := by
        rw [hb.st_def]
        by_cases hRt0 : R.ord (shiftedY hfin hα β y) = 0
        · refine (mem_stalkSubalgebra_iff_exists_div hF hx0 hxt s hb.hs₀ hb.hs₀
            (hmem3 R hRinf) (hb.pt_coe hF hx0 hxt R).symm _).mpr
            ⟨ellipticZ hfin hα β y - algebraMap k F (interpSlope hfin hα β) *
              polyToF k F (minpoly k α),
              Subalgebra.sub_mem _ hz_ch3 (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
                hu_ch3), shiftedY hfin hα β y, ht_ch3, ht0, hRt0,
              by rw [ellipticZ_def, add_sub_cancel_right, mul_div_cancel_right₀ _ ht0]⟩
        · have hRt_pos : 0 < R.ord (shiftedY hfin hα β y) := by omega
          have hRu0 : R.ord (polyToF k F (minpoly k α)) = 0 := by
            have := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hRinf (minpoly k α)
            by_contra hne0; exact hRneP (hpos_u_t R hRinf (by omega) hRt_pos)
          have hh1_ne : h_poly.coeff 1 ≠ 0 := by
            rw [← hdeg_h, ← Polynomial.leadingCoeff]
            exact Polynomial.leadingCoeff_ne_zero.mpr
              (quotientPoly_ne_zero hfin hα (g := 1) le_rfl hdeg hβ)
          let u := polyToF k F (minpoly k α); let t := shiftedY hfin hα β y
          let l1 := algebraMap k F (interpSlope hfin hα β)
          let l0 := algebraMap k F (interpIntercept hfin hα β)
          let denom := u * algebraMap k F (h_poly.coeff 1) - 2 * l1 * t
          have h10 : u * algebraMap k F (h_poly.coeff 1) ≠ 0 :=
            mul_ne_zero hu0 ((_root_.map_ne_zero _).mpr hh1_ne)
          have ho1 : R.ord (u * algebraMap k F (h_poly.coeff 1)) = 0 := by
            rw [R.ord_mul hu0 ((_root_.map_ne_zero _).mpr hh1_ne), R.ord_algebraMap, hRu0, add_zero]
          have ho2_of : 2 * l1 * t ≠ 0 → 0 < R.ord (2 * l1 * t) := fun h2l ↦ by
            have hl10 : interpSlope hfin hα β ≠ 0 := fun h0 ↦ h2l (by simp [l1, h0])
            rw [show (2 : F) = algebraMap k F 2 from (map_ofNat (algebraMap k F) 2).symm,
              R.ord_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
                ((_root_.map_ne_zero _).mpr hl10)) ht0,
              R.ord_mul ((_root_.map_ne_zero _).mpr h2) ((_root_.map_ne_zero _).mpr hl10),
              R.ord_algebraMap, R.ord_algebraMap]; omega
          have hden0 : denom ≠ 0 := fun h0 ↦ by
            have h2l : 2 * l1 * t = u * algebraMap k F (h_poly.coeff 1) := (sub_eq_zero.mp h0).symm
            have := ho2_of (h2l.symm ▸ h10); rw [h2l, ho1] at this; omega
          have hden_ord : R.ord denom = 0 := by
            by_cases h2l : 2 * l1 * t = 0
            · dsimp only [denom]; rw [h2l, sub_zero]; exact ho1
            · have := ho2_of h2l; dsimp only [denom]
              rw [sub_eq_add_neg, R.ord_add_eq_min_of_ord_ne h10 (neg_ne_zero.mpr h2l)
                (by rw [Place.ord_neg, ho1]; omega), ho1, Place.ord_neg]; omega
          have hfe_x : coordX k F = (t ^ 2 + 2 * l0 * t - u * algebraMap k F (h_poly.coeff 0)) /
              denom := by
            have hh_eval : polyToF k F h_poly =
                algebraMap k F (h_poly.coeff 1) * coordX k F + algebraMap k F (h_poly.coeff 0) := by
              conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_h.le]
              simp only [map_add, map_mul, polyToF_C, polyToF_X]
            have hlam_eval : polyToF k F (interpPoly hfin hα β) = l0 + l1 * coordX k F := by
              rw [interpPoly_def]; simp only [map_add, map_mul, polyToF_C, polyToF_X, l0, l1]
            have hfe := functional_equation hfin hα hβ hy
            have hfe' : t ^ 2 + 2 * polyToF k F (interpPoly hfin hα β) * t =
                u * polyToF k F h_poly := hfe
            rw [hlam_eval, hh_eval] at hfe'; rw [eq_div_iff hden0]; dsimp only [denom]
            linear_combination -hfe'
          have h2_ch3 : (2 : F) ∈ chartSubalgebra (k := k) s 3 := by
            rw [show (2 : F) = algebraMap k F 2 from (map_ofNat (algebraMap k F) 2).symm]
            exact Subalgebra.algebraMap_mem _ 2
          exact (mem_stalkSubalgebra_iff_exists_div hF hx0 hxt s hb.hs₀ hb.hs₀
            (hmem3 R hRinf) (hb.pt_coe hF hx0 hxt R).symm _).mpr
            ⟨t ^ 2 + 2 * l0 * t - u * algebraMap k F (h_poly.coeff 0),
              Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.pow_mem _ ht_ch3 2)
                (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h2_ch3 (Subalgebra.algebraMap_mem _ _))
                  ht_ch3)) (Subalgebra.mul_mem _ hu_ch3 (Subalgebra.algebraMap_mem _ _)),
              denom, Subalgebra.sub_mem _
                (Subalgebra.mul_mem _ hu_ch3 (Subalgebra.algebraMap_mem _ _))
                (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h2_ch3 (Subalgebra.algebraMap_mem _ _))
                  ht_ch3), hden0, hden_ord, hfe_x⟩
      have hy_st : y ∈ hb.st hF hx0 hxt R := by
        have hy_eq : shiftedY hfin hα β y + algebraMap k F (interpIntercept hfin hα β) +
            algebraMap k F (interpSlope hfin hα β) * coordX k F = y := by
          rw [shiftedY_def, interpPoly_def]
          simp only [map_add, map_mul, polyToF_C, polyToF_X]; ring
        exact Eq.subst (motive := fun w ↦ w ∈ hb.st hF hx0 hxt R) hy_eq <|
          Subalgebra.add_mem _ (Subalgebra.add_mem _
            (hb.chart_le_st hF hx0 hxt hb.hs₀ (hmem3 R hRinf) ht_ch3)
            (Subalgebra.algebraMap_mem _ _))
            (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx_st)
      exact hb.smooth_of_st_eq_integers hF hx0 hxt R
        (unique_and_st_eq_integers_of_coordX_y_mem h2 hf hodd hgen hy hb hRinf hx_st hy_st).2
  have hinv := hb.singleton_invariants hF hx0 hxt
    (genus_eq_of_oddModel (g := 1) hdeg hgen hy h2 hf) Q hns hsmooth
  exact ⟨hns, hb.branches_eq_singleton hF hx0 hxt P huniP,
    hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩

end EllipticScheme

end EllipticProjection

/-! ### Section 2: Rosa–Stöhr Cone Model (`Section 3.4`, Theorem 3.5 & Remark 3.6) -/

section ConeModel

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F]

/-- The Rosa–Stöhr coordinate `Y = t / φ(x) = (y - λ(x)) / φ(x) ∈ F` of Section 3.4. -/
def coneY (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    (β : k₂) (y : F) : F :=
  shiftedY hfin hα β y / polyToF k F (minpoly k α)

theorem coneY_def (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    (β : k₂) (y : F) :
    coneY hfin hα β y = shiftedY hfin hα β y / polyToF k F (minpoly k α) := by rfl

/-- The projective coordinate tuple `(1 : x : x² : ⋯ : x^{g-1} : Y)` in `ℙ^g` for Theorem 3.5. -/
def coneTuple (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    (g : ℕ) (β : k₂) (y : F) : Fin (g + 1) → F :=
  Fin.snoc (fun j : Fin g ↦ coordX k F ^ (j : ℕ)) (coneY hfin hα β y)

theorem coneTuple_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) (y : F) :
    coneTuple hfin hα g β y =
      Fin.snoc (fun j : Fin g ↦ coordX k F ^ (j : ℕ)) (coneY hfin hα β y) := by rfl

@[simp] theorem coneTuple_castSucc (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) (y : F) (j : Fin g) :
    coneTuple hfin hα g β y j.castSucc = coordX k F ^ (j : ℕ) :=
  Fin.snoc_castSucc _ _ j
@[simp] theorem coneTuple_last (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) (y : F) :
    coneTuple hfin hα g β y (Fin.last g) = coneY hfin hα β y := Fin.snoc_last _ _
@[simp] theorem coneTuple_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) (β : k₂) (y : F) :
    coneTuple hfin hα g β y 0 = 1 := by
  have h0 : (0 : Fin (g + 1)) = (⟨0, by omega⟩ : Fin g).castSucc := rfl
  rw [h0, coneTuple_castSucc, pow_zero]

/-- The image of `Ψ` lies on the cone `S ⊂ ℙ^g` over the rational normal curve of degree `g - 1`
with vertex `(0 : ⋯ : 0 : 1)`: all `2 × 2` minors `X_i X_{j+1} = X_{i+1} X_j` vanish. -/
theorem coneTuple_lies_on_cone (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) (y : F) (i j : Fin g)
    (hi : (i : ℕ) + 1 < g) (hj : (j : ℕ) + 1 < g) :
    coneTuple hfin hα g β y i.castSucc * coneTuple hfin hα g β y (⟨j.1 + 1, hj⟩ : Fin g).castSucc =
      coneTuple hfin hα g β y (⟨i.1 + 1, hi⟩ : Fin g).castSucc *
        coneTuple hfin hα g β y j.castSucc := by
  simp only [coneTuple_castSucc]; ring

/-- **Equation**: Rosa–Stöhr normal form
`φ(x) Y² + 2 λ(x) Y - h(x) = 0`. -/
theorem rosaStohr_equation [IsScalarTower k (RatFunc k) F]
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    polyToF k F (minpoly k α) * coneY hfin hα β y ^ 2 +
      2 * polyToF k F (interpPoly hfin hα β) * coneY hfin hα β y -
      polyToF k F (quotientPoly hfin hα f β) = 0 := by
  have hu0 : polyToF k F (minpoly k α) ≠ 0 :=
    polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero
  rw [coneY_def]; field_simp [hu0]
  linear_combination functional_equation hfin hα hβ hy

/-- Degree bounds of the Rosa–Stöhr coefficients `c₂ = φ`, `c₁ = 2λ`, `c₀ = -h` for `π = g + 1`. -/
theorem rosaStohr_degree_bounds (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) :
    let π := g + 1
    let c₂ := minpoly k α; let c₁ := (2 : k) • interpPoly hfin hα β
    let c₀ := -quotientPoly hfin hα f β
    c₂.natDegree = 2 ∧ c₁.natDegree ≤ 1 ∧ c₀.natDegree = 2 * g - 1 ∧
      c₂.natDegree ≤ 2 ∧ c₁.natDegree ≤ π ∧ c₀.natDegree ≤ 2 * π - 2 := by
  intro π c₂ c₁ c₀
  have h2 : c₂.natDegree = 2 := natDegree_minpoly_quad hfin hα
  have h1 : c₁.natDegree ≤ 1 :=
    (Polynomial.natDegree_smul_le _ _).trans (natDegree_interpPoly_le_one hfin hα β)
  have h0 : c₀.natDegree = 2 * g - 1 := by
    dsimp only [c₀]; rw [Polynomial.natDegree_neg]; exact natDegree_quotientPoly hfin hα hg hdeg hβ
  refine ⟨h2, h1, h0, h2.le, by omega, by omega⟩

variable [IsScalarTower k (RatFunc k) F]

/-- Valuation of `Y = t / φ(x)` at `P_∞`: `v_{P_∞}(Y) = -(2g - 3) = 3 - 2g`. -/
theorem ord_placeInfty_coneY (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord (coneY hfin hα β y) =
      3 - 2 * (g : ℤ) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  rw [coneY_def, (placeInfty hodd hgen hy).ord_div (shiftedY_ne_zero hfin hα hg hdeg β hgen hy)
      (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
    ord_placeInfty_shiftedY_eq hfin hα hg hdeg β hgen hy, ord_placeInfty_polyToF hodd hgen hy,
    natDegree_minpoly_quad hfin hα]; omega

theorem coneY_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    coneY hfin hα β y ≠ 0 :=
  div_ne_zero (shiftedY_ne_zero hfin hα hg hdeg β hgen hy)
    (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)

/-- Valuation of `Y` at `P⁻`: `v_{P⁻}(Y) = -1`. -/
theorem ord_conjugatePlace_coneY [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P).ord (coneY hfin hα β y) = -1 := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hP' : (conjugatePlace hodd hgen hy P).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  rw [coneY_def, (conjugatePlace hodd hgen hy P).ord_div
      (shiftedY_ne_zero hfin hα hg hdeg β hgen hy)
      (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
    ord_shiftedY_conjugatePlace_eq_zero h2 hfin hα hg hf hdeg hβ hfα hgen hy hP ht,
    ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP' h2 hf hfα]; norm_num

/-- `Y` is regular at every place `R ∉ {P_∞, P⁻}`. -/
theorem ord_coneY_nonneg_of_ne [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) {R : Place k F}
    (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (hRconj : R ≠ conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P) :
    0 ≤ R.ord (coneY hfin hα β y) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  rw [coneY_def, R.ord_div (shiftedY_ne_zero hfin hα hg hdeg β hgen hy)
    (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)]
  by_cases hRP : R = P
  · subst hRP; rw [ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα]; omega
  · have hRt : 0 ≤ R.ord (shiftedY hfin hα β y) := R.mem_integers_iff_ord_nonneg.mp (by
      rw [shiftedY_def]; exact sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf _))
    have hRu0 : R.ord (polyToF k F (minpoly k α)) = 0 := by
      have hnn := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hRinf (minpoly k α)
      by_contra hne0
      rcases eq_or_eq_conjugatePlace_of_ord_minpoly_pos h2 hfin hα hg hf hdeg hβ hfα hgen hy hP
          hRinf (by omega) with h1 | h2'
      · exact hRP h1
      · exact hRconj h2'
    omega

section ConeScheme

variable (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {g : ℕ} (hg : 4 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))

/-- The Rosa–Stöhr cone morphism `Ψ : C̃ ⟶ ℙ^g` of Theorem 3.5. -/
abbrev coneMorphism :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ⟶ projectiveSpace k g :=
  projMorphismOfTuple (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (coneTuple hfin hα g β y) 0

/-- The cone curve `C' = Ψ(C̃) ⊂ ℙ^g` of Theorem 3.5. -/
abbrev coneCurve : Scheme.{u} :=
  imageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (coneTuple hfin hα g β y) 0

/-- The normalization morphism `C̃ ⟶ C'`. -/
abbrev toConeCurve :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ⟶ coneCurve hfin hα hdeg β hgen hy :=
  toImageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (coneTuple hfin hα g β y) 0

/-- The closed immersion `C' ↪ ℙ^g`. -/
abbrev coneCurveι : coneCurve hfin hα hdeg β hgen hy ⟶ projectiveSpace k g :=
  imageCurveι (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k)) transcendental_coordX (coneTuple hfin hα g β y) 0

include hgen in
private theorem cone_eq_top_of_mem {L : IntermediateField k F}
    (hxL : coordX k F ∈ L) (hYL : coneY hfin hα β y ∈ L) : L = ⊤ := by
  have hu0 : polyToF k F (minpoly k α) ≠ 0 :=
    polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero
  have hyL : y ∈ L :=
    (show polyToF k F (minpoly k α) * coneY hfin hα β y + polyToF k F (interpPoly hfin hα β) = y by
      rw [coneY_def, shiftedY_def]; field_simp [hu0]; ring) ▸
      L.add_mem (L.mul_mem (polyToF_mem_subalgebra (A := L.toSubalgebra) hxL _) hYL)
        (polyToF_mem_subalgebra (A := L.toSubalgebra) hxL _)
  exact intermediateField_eq_top_of_coordX_y_mem hgen hxL hyL

include hg hgen in
/-- Birationality of `Ψ` on chart `{X₀ ≠ 0}`: `k(x, …, x^{g-1}, Y) = F`. -/
theorem cone_birational_chart0 :
    IntermediateField.adjoin k
      (Set.range fun j : Fin g ↦
        coneTuple hfin hα g β y ((0 : Fin (g + 1)).succAbove j) / coneTuple hfin hα g β y 0) =
      ⊤ := by
  let S : Set F := Set.range fun j : Fin g ↦
    coneTuple hfin hα g β y ((0 : Fin (g + 1)).succAbove j) / coneTuple hfin hα g β y 0
  have hmem : ∀ j : Fin g, coneTuple hfin hα g β y j.succ ∈ IntermediateField.adjoin k S :=
    fun j ↦ by
      have h := IntermediateField.subset_adjoin k S ⟨j, rfl⟩; dsimp only at h
      rwa [Fin.succAbove_zero, coneTuple_zero hfin hα (by omega), div_one] at h
  refine cone_eq_top_of_mem hfin hα β hgen ?_ ?_
  · have h := hmem ⟨0, by omega⟩
    have h1 : (⟨0, by omega⟩ : Fin g).succ = (⟨1, by omega⟩ : Fin g).castSucc := by ext; simp
    rwa [h1, coneTuple_castSucc, pow_one] at h
  · have h := hmem ⟨g - 1, by omega⟩
    have hlast : (⟨g - 1, by omega⟩ : Fin g).succ = Fin.last g := by ext; simp; omega
    rwa [hlast, coneTuple_last] at h

include hg hgen in
private theorem coneBir : IsBirationalChart (k := k) (coneTuple hfin hα g β y) 0 :=
  (isBirationalChart_iff ..).mpr
    ⟨by rw [coneTuple_zero hfin hα (by omega)]; exact one_ne_zero,
      cone_birational_chart0 hfin hα hg β hgen⟩

include hg in
/-- `C'` is a curve over `k`. -/
theorem isCurveOver_coneCurve : (coneCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
  (coneBir hfin hα hg β hgen).isCurveOver _ (coordX_ne_zero (k := k)) transcendental_coordX

include hg in
/-- `k` is integrally closed in `k(C')`. -/
theorem isIntegrallyClosedIn_coneCurve :
    IsIntegrallyClosedIn k (coneCurve hfin hα hdeg β hgen hy).functionField :=
  isIntegrallyClosedIn_imageCurve_functionField _ (coordX_ne_zero (k := k)) transcendental_coordX _
    (coneBir hfin hα hg β hgen).hs₀ (coneBir hfin hα hg β hgen).hs₀
    (cone_birational_chart0 hfin hα hg β hgen)
    (isIntegrallyClosedIn_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)

include hg in
/-- **Theorem 3.5(a)** (normalization): `C̃ ≅ curveNormalization C'` over `C'`. -/
def coneSmoothIsoNormalization :
    twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
      (coordX_ne_zero (k := k)) ≅ curveNormalization (coneCurve hfin hα hdeg β hgen hy) :=
  (twoChartModelIsoNormalization _ (coordX_ne_zero (k := k)) transcendental_coordX _
    (coneBir hfin hα hg β hgen).hs₀ (coneBir hfin hα hg β hgen).hs₀
    (cone_birational_chart0 hfin hα hg β hgen)).trans
    (curveNormalizationIso (coneCurve hfin hα hdeg β hgen hy)).symm

include hg in
theorem coneSmoothIsoNormalization_hom_comp :
    (coneSmoothIsoNormalization hfin hα hg hdeg β hgen hy).hom ≫
        curveNormalizationHom (coneCurve hfin hα hdeg β hgen hy) =
      toConeCurve hfin hα hdeg β hgen hy :=
  (coneBir hfin hα hg β hgen).isoNorm_comp _ (coordX_ne_zero (k := k)) transcendental_coordX

include hg in
/-- The codimension-one point of `C'` underlying a place `R` of `F`. -/
def conePointOfPlace (R : Place k F) : CodimensionOnePoint (coneCurve hfin hα hdeg β hgen hy) :=
  (coneBir hfin hα hg β hgen).pt _ (coordX_ne_zero (k := k)) transcendental_coordX R

include hg in
theorem conePointOfPlace_coe (R : Place k F) :
    (conePointOfPlace hfin hα hg hdeg β hgen hy R : coneCurve hfin hα hdeg β hgen hy) =
      toConeCurve hfin hα hdeg β hgen hy
        ((twoChartModel.equivPlace (hF := isFunctionField_of_oddModel
          (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (hx := coordX_ne_zero (k := k)) transcendental_coordX).symm R : _) :=
  (coneBir hfin hα hg β hgen).pt_coe _ (coordX_ne_zero (k := k)) transcendental_coordX R

include hg in
/-- The vertex `Q' = Ψ(P⁻) = (0 : ⋯ : 0 : 1)` of the cone curve `C'`. -/
def coneVertex (P : Place k F) : CodimensionOnePoint (coneCurve hfin hα hdeg β hgen hy) :=
  conePointOfPlace hfin hα hg hdeg β hgen hy
    (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P)

include hg in
/-- **Theorem 3.5** at `P_∞`: `Ψ(P_∞) = (0 : ⋯ : 0 : 1 : 0)` lies in chart `{X_{g-1} ≠ 0}` with
uniformizer `v_{P_∞}(Y / x^{g-1}) = 1`. -/
theorem coneMorphism_placeInfty :
    let hodd := odd_of_eq_two_mul_add_one hdeg; let Pinf := placeInfty hodd hgen hy
    let s := coneTuple hfin hα g β y
    let i_inf : Fin (g + 1) := (⟨g - 1, by omega⟩ : Fin g).castSucc
    (∀ j : Fin (g + 1), s j / s i_inf ∈ Pinf.integers) ∧
      Pinf.ord (s (Fin.last g) / s i_inf) = 1 ∧
      (∀ (j : Fin g) (hreg : s (i_inf.succAbove j) / s i_inf ∈ Pinf.integers),
        IsLocalRing.residue Pinf.integers ⟨s (i_inf.succAbove j) / s i_inf, hreg⟩ = 0) ∧
      coneMorphism hfin hα hdeg β hgen hy
          ((twoChartModel.equivPlace (hF := isFunctionField_of_oddModel hodd hgen hy)
            (hx := coordX_ne_zero (k := k)) transcendental_coordX).symm Pinf : _) ∈
        projectiveSpaceBasicOpen k g i_inf := by
  intro hodd Pinf s i_inf
  have hx0 : coordX k F ≠ 0 := coordX_ne_zero (k := k)
  have hY0 := coneY_ne_zero hfin hα (by omega) hdeg β hgen hy
  have hsi : s i_inf ≠ 0 := by
    dsimp only [s, i_inf]; rw [coneTuple_castSucc]; exact pow_ne_zero _ hx0
  have hord_i : Pinf.ord (s i_inf) = -2 * ((g : ℤ) - 1) := by
    dsimp only [s, i_inf]; rw [coneTuple_castSucc, Place.ord_pow, ord_placeInfty_coordX]
    have : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
    rw [this]; ring
  have hoY : Pinf.ord (s (Fin.last g) / s i_inf) = 1 := by
    rw [Pinf.ord_div (by dsimp only [s]; rw [coneTuple_last]; exact hY0) hsi,
      show s (Fin.last g) = coneY hfin hα β y from coneTuple_last ..,
      ord_placeInfty_coneY hfin hα (by omega) hdeg β hgen hy, hord_i]; omega
  have hoCast : ∀ r : Fin g, Pinf.ord (s r.castSucc / s i_inf) = 2 * ((g : ℤ) - 1 - r.1) :=
    fun r ↦ by
      rw [Pinf.ord_div (by dsimp only [s]; rw [coneTuple_castSucc]; exact pow_ne_zero _ hx0) hsi,
        show s r.castSucc = coordX k F ^ r.1 from coneTuple_castSucc .., Place.ord_pow,
        ord_placeInfty_coordX, hord_i]; ring
  have hreg : ∀ j : Fin (g + 1), s j / s i_inf ∈ Pinf.integers := fun j ↦ by
    rw [Pinf.mem_integers_iff_ord_nonneg]
    refine Fin.lastCases (by omega) (fun r ↦ by rw [hoCast r]; omega) j
  refine ⟨hreg, hoY, fun j hj ↦ ?_,
    projMorphismOfTuple_mem_basicOpen _ hx0 transcendental_coordX s
      (coneBir hfin hα hg β hgen).hs₀ hsi Pinf hreg⟩
  have hne_i : i_inf.succAbove j ≠ i_inf := Fin.succAbove_ne i_inf j
  revert hj hne_i; generalize i_inf.succAbove j = a
  refine Fin.lastCases (fun hj _ ↦ ?_) (fun r hj hne_i ↦ ?_) a
  · exact (Pinf.residue_eq_zero_iff_ord_pos (f := ⟨s (Fin.last g) / s i_inf, hj⟩)
      (div_ne_zero (by dsimp only [s]; rw [coneTuple_last]; exact hY0) hsi)).mpr
      (by dsimp only; omega)
  · have hlt : r.1 < g - 1 := by
      have : r.1 ≠ g - 1 := fun heq ↦ hne_i (by ext; exact heq)
      omega
    exact (Pinf.residue_eq_zero_iff_ord_pos (f := ⟨s r.castSucc / s i_inf, hj⟩)
      (div_ne_zero (by dsimp only [s]; rw [coneTuple_castSucc]; exact pow_ne_zero _ hx0) hsi)).mpr
      (by dsimp only; rw [hoCast r]; omega)

include hg in
/-- **Theorem 3.5** at `P⁻`: `Ψ(P⁻) = (0 : ⋯ : 0 : 1) = Q'` lies in chart `{Y ≠ 0}` with
`v_{P⁻}(1 / Y) = 1` and `1 ≤ v_{P⁻}(x^j / Y)` for all `j < g`. -/
theorem coneMorphism_vertex [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let hodd := odd_of_eq_two_mul_add_one hdeg; let Pconj := conjugatePlace hodd hgen hy P
    let s := coneTuple hfin hα g β y
    (∀ j : Fin (g + 1), s j / s (Fin.last g) ∈ Pconj.integers) ∧
      Pconj.ord (s 0 / s (Fin.last g)) = 1 ∧
      (∀ r : Fin g, 1 ≤ Pconj.ord (s r.castSucc / s (Fin.last g))) ∧
      (∀ (j : Fin g) (hreg : s ((Fin.last g).succAbove j) / s (Fin.last g) ∈ Pconj.integers),
        IsLocalRing.residue Pconj.integers
          ⟨s ((Fin.last g).succAbove j) / s (Fin.last g), hreg⟩ = 0) ∧
      coneMorphism hfin hα hdeg β hgen hy
          ((twoChartModel.equivPlace (hF := isFunctionField_of_oddModel hodd hgen hy)
            (hx := coordX_ne_zero (k := k)) transcendental_coordX).symm Pconj : _) ∈
        projectiveSpaceBasicOpen k g (Fin.last g) := by
  intro hodd Pconj s
  have hx0 : coordX k F ≠ 0 := coordX_ne_zero (k := k)
  have hY0 := coneY_ne_zero hfin hα (by omega) hdeg β hgen hy
  have hPconj_inf : Pconj ≠ placeInfty hodd hgen hy := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hordY : Pconj.ord (coneY hfin hα β y) = -1 :=
    ord_conjugatePlace_coneY h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP ht
  have ho0 : Pconj.ord (s 0 / s (Fin.last g)) = 1 := by
    dsimp only [s]; rw [coneTuple_zero hfin hα (by omega), coneTuple_last,
      Pconj.ord_div one_ne_zero hY0, Place.ord_one, hordY]; norm_num
  have hoCast : ∀ r : Fin g, 1 ≤ Pconj.ord (s r.castSucc / s (Fin.last g)) := fun r ↦ by
    dsimp only [s]; rw [coneTuple_castSucc, coneTuple_last,
      Pconj.ord_div (pow_ne_zero _ hx0) hY0, Place.ord_pow, hordY]
    have hx_nn : 0 ≤ Pconj.ord (coordX k F) := Pconj.mem_integers_iff_ord_nonneg.mp
      (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPconj_inf)
    nlinarith
  have hreg : ∀ j : Fin (g + 1), s j / s (Fin.last g) ∈ Pconj.integers := fun j ↦ by
    rw [Pconj.mem_integers_iff_ord_nonneg]
    refine Fin.lastCases ?_ (fun r ↦ by have := hoCast r; omega) j
    rw [div_self (by simp [s, hY0]), Place.ord_one]
  refine ⟨hreg, ho0, hoCast, fun j hj ↦ ?_,
    projMorphismOfTuple_mem_basicOpen _ hx0 transcendental_coordX s
      (coneBir hfin hα hg β hgen).hs₀ (by simp [s, hY0]) Pconj hreg⟩
  revert hj; rw [Fin.succAbove_last]; intro hj
  exact (Pconj.residue_eq_zero_iff_ord_pos (f := ⟨s j.castSucc / s (Fin.last g), hj⟩)
    (div_ne_zero (by dsimp only [s]; rw [coneTuple_castSucc]; exact pow_ne_zero _ hx0)
      (by simp [s, hY0]))).mpr (by dsimp only; have := hoCast j; omega)

include hg in
private theorem cone_mem_chart0 [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) {R : Place k F}
    (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (hRconj : R ≠ conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P) :
    (conePointOfPlace hfin hα hg hdeg β hgen hy R : coneCurve hfin hα hdeg β hgen hy) ∈
      chartOpenOnImageCurve _ (coordX_ne_zero (k := k)) transcendental_coordX
        (coneTuple hfin hα g β y) 0 0 := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  refine (coneBir hfin hα hg β hgen).mem_chartOpen_of_projMorphism _ (coordX_ne_zero (k := k))
    transcendental_coordX <| projMorphismOfTuple_mem_basicOpen _ (coordX_ne_zero (k := k))
      transcendental_coordX (coneTuple hfin hα g β y) (coneBir hfin hα hg β hgen).hs₀
      (coneBir hfin hα hg β hgen).hs₀ R fun j ↦ ?_
  rw [coneTuple_zero hfin hα (by omega), div_one]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · rw [coneTuple_last, R.mem_integers_iff_ord_nonneg]
    exact ord_coneY_nonneg_of_ne h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP ht hRinf hRconj
  · rw [coneTuple_castSucc]
    exact pow_mem (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hRinf) _

include hg in
/-- **Theorem 3.5(d)** (canonical embedding & Maroni invariant zero): `(g - 1) · (x)_∞` represents
the canonical class of `C̃`, `(1, x, …, x^{g-1}, Y)` is a `k`-basis of the Rosenlicht canonical
space `L(K_{C̃} + P⁻)` of dimension `π = g + 1`, and the Maroni invariant with respect to `x` is
`0`. -/
theorem coneTuple_canonical_embedding [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let hodd := odd_of_eq_two_mul_add_one hdeg
    let hF := isFunctionField_of_oddModel hodd hgen hy
    let hex := isIntegrallyClosedIn_of_oddModel hodd hgen hy
    let K : Divisor k F :=
      ((g : ℤ) - 1) • Divisor.poles hF (Units.mk0 (coordX k F) (coordX_ne_zero (k := k)))
    let D : Divisor k F := K + WeilDivisor.ofPoint (conjugatePlace hodd hgen hy P)
    (Place.orderSystem hF).divisorClass K = canonicalClass hF hex ∧
      Divisor.dim D = g + 1 ∧
      LinearIndependent k (coneTuple hfin hα g β y) ∧
      Submodule.span k (Set.range (coneTuple hfin hα g β y)) = riemannRochSpace D ∧
      maroniInvariant k (riemannRochSpace D) (coordX k F) = 0 := by
  intro hodd hF hex K D
  classical
  let Pinf := placeInfty hodd hgen hy; let Pconj := conjugatePlace hodd hgen hy P
  have hg_eq : genus k F = g := genus_eq_of_oddModel hdeg hgen hy h2 hf
  have hdeg2 : Module.finrank k⟮coordX k F⟯ F = 2 := by
    rw [coordX_def, finrank_adjoin_algebraMap_X]
    exact finrank_ratFunc_eq_two_of_oddModel hodd hgen hy
  have hK_can : (Place.orderSystem hF).divisorClass K = canonicalClass hF hex := by
    simpa [K, hg_eq] using
      divisorClass_sub_one_zsmul_poles_eq_canonicalClass hF hex transcendental_coordX hdeg2
  have hPconj_deg : Pconj.degree = 2 := by
    rw [degree_conjugatePlace]
    exact (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP).1
  have hK_eq : K = (2 * (g : ℤ) - 2) • WeilDivisor.ofPoint Pinf := by
    dsimp only [K, Pinf]; rw [poles_coordX hodd hgen hy hF, smul_smul]; congr 1; ring
  have hD_deg : Divisor.degree D = 2 * (g : ℤ) := by
    dsimp only [D]; rw [map_add, hK_eq, map_zsmul, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, degree_placeInfty hodd hgen hy, hPconj_deg]; push_cast; ring
  have hD_dim : Divisor.dim D = g + 1 := by
    have hleD : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D := by rw [hD_deg, hg_eq]; omega
    have hdimZ :=
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hleD
    rw [hD_deg, hg_eq] at hdimZ; omega
  have hPconj_inf : Pconj ≠ Pinf := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hY0 := coneY_ne_zero hfin hα (by omega) hdeg β hgen hy
  have hordY_conj := ord_conjugatePlace_coneY h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP ht
  have hx_ord : Pinf.ord (coordX k F) = -2 := ord_placeInfty_coordX hodd hgen hy
  have hY_ord : Pinf.ord (coneY hfin hα β y) = -(2 * (g : ℤ) - 3) := by
    dsimp only [Pinf]; rw [ord_placeInfty_coneY hfin hα (by omega) hdeg β hgen hy]; omega
  have hlin : LinearIndependent k (coneTuple hfin hα g β y) := by
    refine linearIndependent_of_ord_injective Pinf (coneTuple hfin hα g β y) (fun i ↦ ?_) ?_
    · refine Fin.lastCases (by rw [coneTuple_last]; exact hY0) (fun r ↦ by
        rw [coneTuple_castSucc]; exact pow_ne_zero r.1 (coordX_ne_zero (k := k))) i
    · have hord_t : ∀ i, Pinf.ord (coneTuple hfin hα g β y i) =
          if i = Fin.last g then -(2 * (g : ℤ) - 3) else -2 * (i.1 : ℤ) := fun i ↦
        Fin.lastCases (by simp only [coneTuple_last, ↓reduceIte, hY_ord]) (fun r ↦ by
          simp only [coneTuple_castSucc, Fin.castSucc_ne_last, ↓reduceIte, Place.ord_pow,
            hx_ord, Fin.val_castSucc]; ring) i
      intro i₁ i₂ h; dsimp only at h; rw [hord_t, hord_t] at h
      split_ifs at h with h1 h2 h2
      · exact h1.trans h2.symm
      · omega
      · omega
      · exact Fin.ext (by omega)
  have hle : Submodule.span k (Set.range (coneTuple hfin hα g β y)) ≤ riemannRochSpace D := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [SetLike.mem_coe, coneTuple_last, mem_riemannRochSpace_iff_neg_le_ord hY0]; intro R
      change -(K + WeilDivisor.ofPoint Pconj).coeff R ≤ R.ord (coneY hfin hα β y)
      rw [WeilDivisor.coeff_add, hK_eq, WeilDivisor.coeff_zsmul]
      by_cases hRinf : R = Pinf
      · subst hRinf
        rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hPconj_inf.symm,
          hY_ord]; omega
      · by_cases hRconj : R = Pconj
        · subst hRconj
          rw [WeilDivisor.coeff_ofPoint_of_ne hRinf, WeilDivisor.coeff_ofPoint_self, hordY_conj]
          omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hRinf, WeilDivisor.coeff_ofPoint_of_ne hRconj]
          have := ord_coneY_nonneg_of_ne h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP ht
            hRinf hRconj; omega
    · rw [coneTuple_castSucc]
      have hmemK : coordX k F ^ r.1 ∈ riemannRochSpace K := by
        have hsp := riemannRochSpace_sub_one_zsmul_poles_eq_span hF hex transcendental_coordX hdeg2
        rw [hg_eq] at hsp; change coordX k F ^ r.1 ∈ riemannRochSpace K
        rw [show K = ((g : ℤ) - 1) • Divisor.poles hF (Units.mk0 (coordX k F)
          (coordX_ne_zero (k := k))) from rfl, hsp]
        exact Submodule.subset_span ⟨r, rfl⟩
      exact riemannRochSpace_mono (WeilDivisor.le_add_ofPoint K Pconj) hmemK
  have : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have hspan_eq : Submodule.span k (Set.range (coneTuple hfin hα g β y)) = riemannRochSpace D :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hlin, Fintype.card_fin, ← hD_dim, Divisor.dim_def])
  have hordV : ∀ z ∈ riemannRochSpace D, z = 0 ∨ -(2 * (g : ℤ) - 2) ≤ Pinf.ord z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Pinf
      change -(K + WeilDivisor.ofPoint Pconj).coeff Pinf ≤ Pinf.ord z at h1
      rw [WeilDivisor.coeff_add, hK_eq, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne hPconj_inf.symm] at h1; omega
  have hmar := (canonicalPencilSpace_finrank_and_maroniInvariant_eq_zero Pinf (by omega) hx_ord
    hY_ord (fun r ↦ coneTuple_castSucc hfin hα g β y r) (coneTuple_last hfin hα g β y) hlin
    hspan_eq hordV).2.2.2
  exact ⟨hK_can, hD_dim, hlin, hspan_eq, hmar⟩

include hg in
/-- **Theorem 3.5(d)** (Maroni invariant zero, direct form). -/
theorem coneTuple_maroniInvariant_eq_zero [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    maroniInvariant k (riemannRochSpace (((g : ℤ) - 1) • Divisor.poles
        (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (Units.mk0 (coordX k F) (coordX_ne_zero (k := k))) +
      WeilDivisor.ofPoint (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P)))
      (coordX k F) = 0 :=
  (coneTuple_canonical_embedding hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht).2.2.2.2

include hg in
/-- **Theorem 3.5**: for `g ≥ 4` and a degree-two place `P` with
`f(α) = β² ≠ 0` and `1 ≤ v_P(y - λ(x))`, the Rosa–Stöhr cone model `Ψ : C̃ ⟶ C' ⊂ ℙ^g`:
(a) is the normalization of `C'` and restricts to an isomorphism away from the vertex `Q'`;
(b) has exact singular locus `Sing C' = {Q'}` where `Q' = Ψ(P⁻) = (0 : ⋯ : 0 : 1)` is a non-split
    node of branch `P⁻`, arithmetic genus `g + 1`, and `#C'(k) = #C̃(k) + 1`;
(c) attains the Aubry–Perret bound over `k` whenever `C̃` is maximal over `k`;
(d) is a canonical Gorenstein curve (conductor `𝔠_{Q'} = 𝔪_{P⁻}`, embedded by `L(K_{C̃} + P⁻)`)
    with Maroni invariant zero, whose cone rulings cut out a `g^1_3` with local degrees `2` at
    `Ψ(P_∞)`, `1` at `Q'`, `0` elsewhere, and with `Q'` as its unique base (non-principal) point. -/
theorem theorem_cone [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let hodd := odd_of_eq_two_mul_add_one hdeg
    let hF := isFunctionField_of_oddModel hodd hgen hy
    let C := coneCurve hfin hα hdeg β hgen hy
    let _ : C.IsCurveOver k := isCurveOver_coneCurve hfin hα hg hdeg β hgen hy
    let Q' := coneVertex hfin hα hg hdeg β hgen hy P
    let Pconj := conjugatePlace hodd hgen hy P
    let Pinf := placeInfty hodd hgen hy
    let hs0 : coneTuple hfin hα g β y 0 ≠ 0 := by
      rw [coneTuple_zero hfin hα (by omega)]; exact one_ne_zero
    let eC := imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := k)) transcendental_coordX
      (coneTuple hfin hα g β y) hs0 hs0 (cone_birational_chart0 hfin hα hg β hgen)
    have hcl : IsClosed ({(Q' : C)} : Set C) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := k)) Q'.2
    IsIso ((toConeCurve hfin hα hdeg β hgen hy) ∣_
        (⟨{(Q' : C)}ᶜ, hcl.isOpen_compl⟩ : C.Opens)) ∧
      IsNonSplitSingularity k C Q' ∧ branches k C Q' = {Pconj.map eC.symm} ∧
      singularLocus k C = {Q'} ∧ geometricGenus k C = g ∧ arithmeticGenus k C = g + 1 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k = Nat.card {R : Place k F | R.degree = 1} + 1 ∧
      (Nat.card {R : Place k F | R.degree = 1} =
          Nat.card k + 1 + g * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) →
        IsMaximalCurve k C) ∧
      (∀ Q : CodimensionOnePoint C, IsGorensteinPoint k C Q) ∧
      (∀ a : integralClosureLocal k C Q',
        a ∈ conductorSubmodule k C Q' ↔ eC a.1 = 0 ∨ 1 ≤ Pconj.ord (eC a.1)) ∧
      pencilStalkLocalDeg k C (eC.symm (coordX k F))
        (conePointOfPlace hfin hα hg hdeg β hgen hy Pinf) = 2 ∧
      pencilStalkLocalDeg k C (eC.symm (coordX k F)) Q' = 1 ∧
      (∀ Q : CodimensionOnePoint C,
        Q ≠ conePointOfPlace hfin hα hg hdeg β hgen hy Pinf → Q ≠ Q' →
          pencilStalkLocalDeg k C (eC.symm (coordX k F)) Q = 0) ∧
      (∀ Q : CodimensionOnePoint C,
        IsPrincipalPencilStalk k C (eC.symm (coordX k F)) Q ↔ Q ≠ Q') ∧
      maroniInvariant k (riemannRochSpace
        (((g : ℤ) - 1) • Divisor.poles hF (Units.mk0 (coordX k F) (coordX_ne_zero (k := k))) +
          WeilDivisor.ofPoint Pconj)) (coordX k F) = 0 := by
  classical
  intro hodd hF C _ Q' Pconj Pinf hs0 eC hcl
  let s := coneTuple hfin hα g β y; have hb := coneBir hfin hα hg β hgen
  have hx0 : coordX k F ≠ 0 := coordX_ne_zero (k := k)
  have hxt : Transcendental k (coordX k F) := transcendental_coordX
  have hY0 := coneY_ne_zero hfin hα (by omega) hdeg β hgen hy
  have hPconj_inf : Pconj ≠ Pinf := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hPconj_deg : Pconj.degree = 2 := by
    rw [degree_conjugatePlace]
    exact (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP).1
  have hmem0 : ∀ R ≠ Pinf, R ≠ Pconj →
      (hb.pt hF hx0 hxt R : C) ∈ chartOpenOnImageCurve hF hx0 hxt s 0 0 :=
    fun R h1 h2' ↦ cone_mem_chart0 hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht h1 h2'
  have hne_inf_of_chart0 : ∀ R ≠ Pinf, R ≠ Pconj →
      hb.pt hF hx0 hxt R ≠ hb.pt hF hx0 hxt Pinf := fun R h1 h2' heq ↦ by
    have h0 := chartSubalgebra_le_integers_of_mem_chartOpen hF hx0 hxt s hb.hs₀ hb.hs₀
      (heq ▸ hmem0 R h1 h2') (hb.pt_coe hF hx0 hxt Pinf).symm
      (div_mem_chartSubalgebra (k := k) s 0 ⟨0, by omega⟩)
    dsimp only [s] at h0
    rw [Fin.succAbove_zero, show (⟨0, by omega⟩ : Fin g).succ =
      (⟨1, by omega⟩ : Fin g).castSucc from by ext; simp, coneTuple_castSucc, pow_one,
      coneTuple_zero hfin hα (by omega), div_one] at h0
    have := Pinf.mem_integers_iff_ord_nonneg.mp h0; rw [ord_placeInfty_coordX] at this; omega
  have hne_vert_of_chart0 : ∀ R ≠ Pinf, R ≠ Pconj →
      hb.pt hF hx0 hxt R ≠ hb.pt hF hx0 hxt Pconj := fun R h1 h2' heq ↦ by
    have h0 := chartSubalgebra_le_integers_of_mem_chartOpen hF hx0 hxt s hb.hs₀ hb.hs₀
      (heq ▸ hmem0 R h1 h2') (hb.pt_coe hF hx0 hxt Pconj).symm
      (div_mem_chartSubalgebra (k := k) s 0 ⟨g - 1, by omega⟩)
    dsimp only [s] at h0
    rw [Fin.succAbove_zero, show (⟨g - 1, by omega⟩ : Fin g).succ = Fin.last g from by
        ext; simp; omega, coneTuple_last, coneTuple_zero hfin hα (by omega), div_one] at h0
    have := Pconj.mem_integers_iff_ord_nonneg.mp h0
    rw [ord_conjugatePlace_coneY h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP ht] at this
    omega
  have hinf_props := coneMorphism_placeInfty hfin hα hg hdeg β hgen hy
  have hvert_props := coneMorphism_vertex hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht
  let i_inf : Fin (g + 1) := (⟨g - 1, by omega⟩ : Fin g).castSucc
  have hsi_inf : s i_inf ≠ 0 := by
    dsimp only [s, i_inf]; rw [coneTuple_castSucc]; exact pow_ne_zero _ hx0
  have hslast : s (Fin.last g) ≠ 0 := by dsimp only [s]; rw [coneTuple_last]; exact hY0
  have hmem_inf := hb.mem_chartOpen_of_projMorphism hF hx0 hxt hinf_props.2.2.2
  have hmem_vert := hb.mem_chartOpen_of_projMorphism hF hx0 hxt hvert_props.2.2.2.2
  have hinf_ne_vert : hb.pt hF hx0 hxt Pinf ≠ hb.pt hF hx0 hxt Pconj := fun heq ↦ by
    have h0 := chartSubalgebra_le_integers_of_mem_chartOpen hF hx0 hxt s hb.hs₀
      hslast (heq.symm ▸ hmem_vert) (hb.pt_coe hF hx0 hxt Pinf).symm
      (div_mem_chartSubalgebra (k := k) s (Fin.last g) ⟨g - 1, by omega⟩)
    rw [Fin.succAbove_last] at h0
    have hord := Pinf.mem_integers_iff_ord_nonneg.mp h0
    rw [Pinf.ord_div hsi_inf hslast] at hord
    have h1 : Pinf.ord (s (Fin.last g) / s i_inf) = 1 := hinf_props.2.1
    rw [Pinf.ord_div hslast hsi_inf] at h1; omega
  have huni_vert : ∀ R', hb.pt hF hx0 hxt R' = hb.pt hF hx0 hxt Pconj → R' = Pconj :=
    fun R' hR' ↦ by
      by_contra hne; by_cases hR'inf : R' = Pinf
      · exact hinf_ne_vert (hR'inf ▸ hR')
      · exact hne_vert_of_chart0 R' hR'inf hne hR'
  have huni_inf : ∀ R', hb.pt hF hx0 hxt R' = hb.pt hF hx0 hxt Pinf → R' = Pinf :=
    fun R' hR' ↦ by
      by_contra hne; by_cases hR'conj : R' = Pconj
      · exact hinf_ne_vert (hR'conj ▸ hR').symm
      · exact hne_inf_of_chart0 R' hne hR'conj hR'
  have hbir_inf : IntermediateField.adjoin k
      (Set.range fun j : Fin g ↦ s (i_inf.succAbove j) / s i_inf) = ⊤ := by
    let Si : Set F := Set.range fun j : Fin g ↦ s (i_inf.succAbove j) / s i_inf
    let L := IntermediateField.adjoin k Si
    have hx_inv : (coordX k F)⁻¹ ∈ L := by
      have h := IntermediateField.subset_adjoin k Si ⟨⟨g - 2, by omega⟩, rfl⟩; dsimp only at h
      have hsa : i_inf.succAbove ⟨g - 2, by omega⟩ = (⟨g - 2, by omega⟩ : Fin g).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt]
        exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
      rw [hsa, show s (⟨g - 2, by omega⟩ : Fin g).castSucc = coordX k F ^ (g - 2) from
        coneTuple_castSucc .., show s i_inf = coordX k F ^ (g - 1) from coneTuple_castSucc ..] at h
      have heq : coordX k F ^ (g - 2) / coordX k F ^ (g - 1) = (coordX k F)⁻¹ := by
        rw [show g - 1 = (g - 2) + 1 by omega, pow_succ]; field_simp [hx0]
      rwa [heq] at h
    have hxL : coordX k F ∈ L := inv_inv (coordX k F) ▸ L.inv_mem hx_inv
    have hYL : coneY hfin hα β y ∈ L := by
      have h := IntermediateField.subset_adjoin k Si ⟨⟨g - 1, by omega⟩, rfl⟩; dsimp only at h
      have hsa : i_inf.succAbove ⟨g - 1, by omega⟩ = Fin.last g := by
        rw [Fin.succAbove_of_le_castSucc]; · ext; simp; omega
        · exact Fin.mk_le_mk.mpr le_rfl
      rw [hsa, show s (Fin.last g) = coneY hfin hα β y from coneTuple_last ..,
        show s i_inf = coordX k F ^ (g - 1) from coneTuple_castSucc ..] at h
      have hm := L.mul_mem h (pow_mem hxL (g - 1))
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at hm
    exact cone_eq_top_of_mem hfin hα β hgen hxL hYL
  have hbir_vert : IntermediateField.adjoin k
      (Set.range fun j : Fin g ↦ s ((Fin.last g).succAbove j) / s (Fin.last g)) = ⊤ := by
    let Sv : Set F := Set.range fun j : Fin g ↦ s ((Fin.last g).succAbove j) / s (Fin.last g)
    let L := IntermediateField.adjoin k Sv
    have hY_inv : (coneY hfin hα β y)⁻¹ ∈ L := by
      have h := IntermediateField.subset_adjoin k Sv ⟨⟨0, by omega⟩, rfl⟩; dsimp only [s] at h
      rwa [Fin.succAbove_last, show (⟨0, by omega⟩ : Fin g).castSucc = 0 from rfl,
        coneTuple_zero hfin hα (by omega), coneTuple_last, one_div] at h
    have hYL : coneY hfin hα β y ∈ L := inv_inv (coneY hfin hα β y) ▸ L.inv_mem hY_inv
    have hxL : coordX k F ∈ L := by
      have h := IntermediateField.subset_adjoin k Sv ⟨⟨1, by omega⟩, rfl⟩; dsimp only [s] at h
      rw [Fin.succAbove_last, coneTuple_castSucc, pow_one, coneTuple_last] at h
      have hm := L.mul_mem h hYL; rwa [div_mul_cancel₀ _ hY0] at hm
    exact cone_eq_top_of_mem hfin hα β hgen hxL hYL
  have hnonrat := residue_coordX_conjugate_notMem_range hfin hodd hgen hy hα hP
    (by rw [← degree_conjugatePlace hodd hgen hy P]; exact hPconj_deg)
  have hst_vert : hb.st hF hx0 hxt Pconj = nonSplitNodeSubalgebra Pconj := by
    have h1Y_ch : (1 : F) / coneY hfin hα β y ∈ chartSubalgebra (k := k) s (Fin.last g) := by
      have h := div_mem_chartSubalgebra (k := k) s (Fin.last g) ⟨0, by omega⟩; dsimp only [s] at h
      rwa [Fin.succAbove_last, show (⟨0, by omega⟩ : Fin g).castSucc = 0 from rfl,
        coneTuple_zero hfin hα (by omega), coneTuple_last] at h
    have hxY_ch : coordX k F / coneY hfin hα β y ∈ chartSubalgebra (k := k) s (Fin.last g) := by
      have h := div_mem_chartSubalgebra (k := k) s (Fin.last g) ⟨1, by omega⟩; dsimp only [s] at h
      rwa [Fin.succAbove_last, coneTuple_castSucc, pow_one, coneTuple_last] at h
    have hratio : (coordX k F / coneY hfin hα β y) / ((1 : F) / coneY hfin hα β y) =
        coordX k F := by field_simp [hY0]
    have h1Y_ord : Pconj.ord ((1 : F) / coneY hfin hα β y) = 1 := by
      have h := hvert_props.2.1; rwa [coneTuple_zero hfin hα (by omega), coneTuple_last] at h
    refine hb.st_eq_nonSplit_of_chart hF hx0 hxt hslast hbir_vert hPconj_deg hmem_vert
      huni_vert (fun j _ ↦ by rw [Fin.succAbove_last]; exact hvert_props.2.2.1 j)
      h1Y_ch h1Y_ord h1Y_ch h1Y_ord hxY_ch
      (Eq.subst (motive := fun w ↦ w ∈ Pconj.integers) hratio.symm
        (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPconj_inf)) ?_
    rw [show (⟨(coordX k F / coneY hfin hα β y) / ((1 : F) / coneY hfin hα β y), _⟩ :
        Pconj.integers) = ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
          hPconj_inf⟩ from Subtype.ext hratio]
    exact hnonrat
  have haway : ∀ R : Place k F, hb.pt hF hx0 hxt R ≠ Q' →
      (∀ R', hb.pt hF hx0 hxt R' = hb.pt hF hx0 hxt R → R' = R) ∧
      (∀ z, z ∈ hb.st hF hx0 hxt R ↔ z ∈ R.integers) := fun R hRne ↦ by
    have hRconj : R ≠ Pconj := fun h ↦ hRne (h ▸ rfl)
    by_cases hRinf : R = Pinf
    · subst hRinf
      refine ⟨huni_inf, hb.st_eq_integers_of_deg1 hF hx0 hxt hsi_inf hbir_inf
        (degree_placeInfty hodd hgen hy) hmem_inf huni_inf ?_ hinf_props.2.1⟩
      have h := div_mem_chartSubalgebra (k := k) s i_inf ⟨g - 1, by omega⟩
      have hsa : i_inf.succAbove ⟨g - 1, by omega⟩ = Fin.last g := by
        rw [Fin.succAbove_of_le_castSucc]; · ext; simp; omega
        · exact Fin.mk_le_mk.mpr le_rfl
      rwa [hsa] at h
    · have hx_ch0 : coordX k F ∈ chartSubalgebra (k := k) s 0 := by
        have h := div_mem_chartSubalgebra (k := k) s 0 ⟨0, by omega⟩; dsimp only [s] at h
        rwa [Fin.succAbove_zero, show (⟨0, by omega⟩ : Fin g).succ =
          (⟨1, by omega⟩ : Fin g).castSucc from by ext; simp, coneTuple_castSucc, pow_one,
          coneTuple_zero hfin hα (by omega), div_one] at h
      have hY_ch0 : coneY hfin hα β y ∈ chartSubalgebra (k := k) s 0 := by
        have h := div_mem_chartSubalgebra (k := k) s 0 ⟨g - 1, by omega⟩; dsimp only [s] at h
        rwa [Fin.succAbove_zero, show (⟨g - 1, by omega⟩ : Fin g).succ = Fin.last g from by
          ext; simp; omega, coneTuple_last, coneTuple_zero hfin hα (by omega), div_one] at h
      have hx_st : coordX k F ∈ hb.st hF hx0 hxt R :=
        hb.chart_le_st hF hx0 hxt hb.hs₀ (hmem0 R hRinf hRconj) hx_ch0
      have hY_st : coneY hfin hα β y ∈ hb.st hF hx0 hxt R :=
        hb.chart_le_st hF hx0 hxt hb.hs₀ (hmem0 R hRinf hRconj) hY_ch0
      have hu0 : polyToF k F (minpoly k α) ≠ 0 :=
        polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero
      have hy_eq : polyToF k F (minpoly k α) * coneY hfin hα β y +
          polyToF k F (interpPoly hfin hα β) = y := by
        rw [coneY_def, shiftedY_def]; field_simp [hu0]; ring
      have hy_st : y ∈ hb.st hF hx0 hxt R :=
        Eq.subst (motive := fun w ↦ w ∈ hb.st hF hx0 hxt R) hy_eq <|
          Subalgebra.add_mem _ (Subalgebra.mul_mem _ (polyToF_mem_subalgebra hx_st _) hY_st)
            (polyToF_mem_subalgebra hx_st _)
      have ha := unique_and_st_eq_integers_of_coordX_y_mem h2 hf hodd hgen hy hb hRinf hx_st hy_st
      refine ⟨fun R' hR' ↦ ha.1 R' (fun h ↦ hne_inf_of_chart0 R hRinf hRconj (hR'.symm.trans
        (h ▸ rfl))) hR', ha.2⟩
  have hiso := hb.isIso_away_from hF hx0 hxt Q' haway
  have hns_gor := hb.isNonSplit_and_gorenstein_of_st_eq hF hx0 hxt Pconj hPconj_deg
    huni_vert hst_vert
  have hsmooth : ∀ Q : CodimensionOnePoint C, Q ≠ Q' → singularityDegree k C Q = 0 := by
    intro Q hQne; obtain ⟨R, rfl⟩ := hb.pt_surj hF hx0 hxt Q
    exact hb.smooth_of_st_eq_integers hF hx0 hxt R (haway R hQne).2
  have hinv := hb.singleton_invariants hF hx0 hxt
    (genus_eq_of_oddModel hdeg hgen hy h2 hf) Q' hns_gor.1 hsmooth
  have hgor_all : ∀ Q : CodimensionOnePoint C, IsGorensteinPoint k C Q := fun Q ↦ by
    by_cases hQQ' : Q = Q'
    · exact hQQ' ▸ hns_gor.2.1
    · exact isGorensteinPoint_of_singularityDegree_eq_zero k C Q (hsmooth Q hQQ')
  have hpen_inf := hb.pencilStalk_smooth_ord_neg_two hF hx0 hxt (P := Pinf)
    (degree_placeInfty hodd hgen hy) (haway Pinf hinf_ne_vert).2 hx0
    (ord_placeInfty_coordX hodd hgen hy) (ord_placeInfty_localParamInfty hdeg hgen hy)
  have hpen_vert := hb.pencilStalk_nonSplit_node hF hx0 hxt hPconj_deg huni_vert hst_vert
    (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPconj_inf) hnonrat
  have hpen_other : ∀ Q : CodimensionOnePoint C, Q ≠ hb.pt hF hx0 hxt Pinf → Q ≠ Q' →
      pencilStalkLocalDeg k C (eC.symm (coordX k F)) Q = 0 ∧
        IsPrincipalPencilStalk k C (eC.symm (coordX k F)) Q := fun Q hQinf hQQ' ↦ by
    obtain ⟨R, rfl⟩ := hb.pt_surj hF hx0 hxt Q
    have hRinf : R ≠ Pinf := fun h ↦ hQinf (h ▸ rfl)
    have hz_loc : eC.symm (coordX k F) ∈ localSubring k C (hb.pt hF hx0 hxt R) := by
      rw [← hb.mem_stalk_iff hF hx0 hxt _ (eC.symm (coordX k F)), ← hb.st_def hF hx0 hxt R,
        (haway R hQQ').2, AlgEquiv.apply_symm_apply]
      exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy hRinf
    exact (pencilStalk_of_mem_localSubring k C hz_loc).2
  have hmar := (coneTuple_canonical_embedding hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht).2.2.2.2
  refine ⟨hiso, hns_gor.1, hb.branches_eq_singleton hF hx0 hxt Pconj huni_vert,
    hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2, hgor_all, hns_gor.2.2,
    hpen_inf.1, hpen_vert.2.1, fun Q h1 h2' ↦ (hpen_other Q h1 h2').1, fun Q ↦ ?_, hmar⟩
  refine ⟨fun hp hQQ' ↦ hpen_vert.2.2 (by subst hQQ'; exact hp), fun hQQ' ↦ ?_⟩
  by_cases hQinf : Q = hb.pt hF hx0 hxt Pinf
  · exact hQinf ▸ hpen_inf.2
  · exact (hpen_other Q hQinf hQQ').2
end ConeScheme
/-! ### Section 3: Swapping `β ↦ -β` (`Remark 3.6`) -/
section ConeSwap

/-- Replacing `β` by `-β` negates the interpolating polynomial: `λ_{-β} = -λ_β`. -/
theorem interpPoly_neg (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) :
    interpPoly hfin hα (-β) = -interpPoly hfin hα β :=
  (eq_interpPoly_of_aeval_eq hfin hα (-β)
    (by rw [Polynomial.natDegree_neg]; exact natDegree_interpPoly_le_one hfin hα β)
    (by rw [map_neg, aeval_interpPoly])).symm

/-- Replacing `β` by `-β` leaves the quotient polynomial `h = (f - λ²) / φ` invariant. -/
theorem quotientPoly_neg (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (f : k[X]) (β : k₂) :
    quotientPoly hfin hα f (-β) = quotientPoly hfin hα f β := by
  rw [quotientPoly_def, quotientPoly_def, interpPoly_neg hfin hα β, neg_sq]

/-- Replacing `β` by `-β` transfers the vanishing condition `1 ≤ v_P(y - λ_β(x))` to `P⁻`:
`1 ≤ v_{P⁻}(y - λ_{-β}(x))`. -/
theorem ord_conjugatePlace_shiftedY_neg_pos (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hodd : Odd f.natDegree) (β : k₂)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    1 ≤ (conjugatePlace hodd hgen hy P).ord (shiftedY hfin hα (-β) y) := by
  rw [ord_conjugatePlace, shiftedY_def, interpPoly_neg hfin hα β, map_neg, sub_neg_eq_add,
    map_add, hyperellipticInvolution_y, polyToF_eq_algebraMap,
    hyperellipticInvolution_algebraMap_ratFunc, ← polyToF_eq_algebraMap,
    show -y + polyToF k F (interpPoly hfin hα β) = -(shiftedY hfin hα β y) by
      rw [shiftedY_def]; ring, Place.ord_neg]; exact ht
/-- **Remark 3.6** normal form: replacing `β` by `-β` yields `φ(x) Y² - 2 λ(x) Y - h(x) = 0`. -/
theorem rosaStohr_equation_swap (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} {β : k₂}
    (hβ : β ^ 2 = Polynomial.aeval α f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    polyToF k F (minpoly k α) * coneY hfin hα (-β) y ^ 2 -
      2 * polyToF k F (interpPoly hfin hα β) * coneY hfin hα (-β) y -
      polyToF k F (quotientPoly hfin hα f β) = 0 := by
  have h := rosaStohr_equation hfin hα (β := -β) (by rwa [neg_sq]) hy
  rw [interpPoly_neg hfin hα β, quotientPoly_neg hfin hα f β, map_neg] at h; linear_combination h
/-- **Remark 3.6**: replacing `β` by `-β` yields a cone model
`C'_swap ⊂ ℙ^g` whose unique singular point is a non-split node lying under `P` (instead of `P⁻`),
with arithmetic genus `g + 1`, `#C'_swap(k) = #C̃(k) + 1`, and maximality preservation. -/
theorem theorem_cone_swap [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 4 ≤ g) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let hodd := odd_of_eq_two_mul_add_one hdeg
    let hF := isFunctionField_of_oddModel hodd hgen hy
    let C := coneCurve hfin hα hdeg (-β) hgen hy
    let _ : C.IsCurveOver k := isCurveOver_coneCurve hfin hα hg hdeg (-β) hgen hy
    let Q := conePointOfPlace hfin hα hg hdeg (-β) hgen hy P
    let hs0 : coneTuple hfin hα g (-β) y 0 ≠ 0 := by
      rw [coneTuple_zero hfin hα (by omega)]; exact one_ne_zero
    let eC := imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := k)) transcendental_coordX
      (coneTuple hfin hα g (-β) y) hs0 hs0 (cone_birational_chart0 hfin hα hg (-β) hgen)
    IsNonSplitSingularity k C Q ∧ branches k C Q = {P.map eC.symm} ∧
      singularLocus k C = {Q} ∧ geometricGenus k C = g ∧ arithmeticGenus k C = g + 1 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k = Nat.card {R : Place k F | R.degree = 1} + 1 ∧
      (Nat.card {R : Place k F | R.degree = 1} =
          Nat.card k + 1 + g * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) →
        IsMaximalCurve k C) ∧
      (∀ Q' : CodimensionOnePoint C, IsGorensteinPoint k C Q') := by
  intro hodd hF C _ Q hs0 eC
  have hP' : (conjugatePlace hodd hgen hy P).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hres := theorem_cone hfin hα hg hdeg (-β) hgen hy h2 hf (by rwa [neg_sq]) hfα hP'
    (ord_conjugatePlace_shiftedY_neg_pos hfin hα hodd β hgen hy ht)
  dsimp only at hres
  have hQeq : coneVertex hfin hα hg hdeg (-β) hgen hy (conjugatePlace hodd hgen hy P) = Q := by
    dsimp only [coneVertex, Q]; rw [conjugatePlace_invol]
  rw [hQeq, conjugatePlace_invol] at hres
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.1⟩
end ConeSwap
end ConeModel
attribute [nolint defsWithUnderscore] ellipticZ ellipticTuple ellipticMorphism ellipticCurve
  toEllipticCurve ellipticCurveι ellipticSmoothIsoNormalization ellipticPointOfPlace coneY
  coneTuple coneMorphism coneCurve toConeCurve coneCurveι coneSmoothIsoNormalization
  conePointOfPlace coneVertex
end Papers.arxiv_2609_22557
