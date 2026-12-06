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

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2609_22557.CurveNormalization
public import Papers.arxiv_2609_22557.HyperellipticSetup
public import Papers.arxiv_2609_22557.ProjectiveModelBridge
public import Papers.arxiv_2609_22557.SingularCurves
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Main Projective Model, Normalization, and Affine Smoothness (Section 3.2)

This module formalizes the projective model construction of Section 3.2 (Theorem 3.3(a)–(b))
of Hilario, Salomão, and Martins (arXiv:2609.22557v3): the affine coordinates `(u, w, t)`,
algebraic relations (I) and (II), Stöhr's embedding tuple and projection matrix `M`
for `g ≥ 2` (and why `g = 1` needs `|6 P_∞|` rather than `|4 P_∞|`), the projective morphism
`Φ : C̃ ⟶ ℙ³` and its image curve `C`, exact valuations at `P_∞`, normalization and branch-fiber
bridge lemmas, and smoothness away from `{Q, Q⁻, Q_∞}`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace Papers.arxiv_2609_22557

universe u u₂

/-! ### Section 1: Affine Coordinates, Algebraic Relations, Stöhr's Tuple, and Matrix `M` -/

/-- Stöhr's coordinate tuple `(1, x, x², …, x^{g+1}, y)` of length `g + 3` in `F`. -/
def stohrTuple (k : Type u) {F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F]
    (g : ℕ) (y : F) : Fin (g + 3) → F :=
  fun i ↦ if i.val < g + 2 then coordX k F ^ i.val else y

/-- Definitional unfolding of `stohrTuple`. -/
theorem stohrTuple_def (k : Type u) {F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F]
    (g : ℕ) (y : F) (i : Fin (g + 3)) :
    stohrTuple k g y i = if i.val < g + 2 then coordX k F ^ i.val else y := by rfl

section CoordinatesAndRelations

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F]

/-- The degree-`m` homogenization `H(w, u) = ∑_{i=0}^{m} h_i w^i u^{m - i}` of a polynomial `h`. -/
def homogenizedQuotient (h : k[X]) (m : ℕ) (w u : F) : F :=
  ∑ i ∈ Finset.range (m + 1), algebraMap k F (h.coeff i) * w ^ i * u ^ (m - i)

omit [Algebra (RatFunc k) F] in
theorem homogenizedQuotient_def (h : k[X]) (m : ℕ) (w u : F) :
    homogenizedQuotient h m w u =
      ∑ i ∈ Finset.range (m + 1), algebraMap k F (h.coeff i) * w ^ i * u ^ (m - i) := by rfl

theorem homogenizedQuotient_mul_coordX {h : k[X]} {m : ℕ} (hdeg : h.natDegree ≤ m) (u : F) :
    homogenizedQuotient h m (coordX k F * u) u = u ^ m * polyToF k F h := by
  rw [homogenizedQuotient_def, polyToF_apply,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, Algebra.smul_def,
    show algebraMap k F (h.coeff i) * (coordX k F ^ i * u ^ i) * u ^ (m - i) =
      (u ^ i * u ^ (m - i)) * (algebraMap k F (h.coeff i) * coordX k F ^ i) by ring,
    ← pow_add, Nat.add_sub_cancel' him]

omit [Algebra k F] in
theorem stohrTuple_of_lt (g : ℕ) (y : F) {i : Fin (g + 3)} (hi : i.val < g + 2) :
    stohrTuple k g y i = coordX k F ^ i.val := by simp [stohrTuple_def, hi]

omit [Algebra k F] in
theorem stohrTuple_last (g : ℕ) (y : F) : stohrTuple k g y ⟨g + 2, by omega⟩ = y := by
  simp [stohrTuple_def]

section FiniteCoords

variable [Finite k]

/-- The affine-to-projective coordinate tuple `(u, w, t, 1) = (φ(x), x φ(x), y - λ(x), 1)`
defining the morphism `Φ : C̃ ⟶ ℙ³`. -/
def mainTuple (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) : Fin 4 → F :=
  ![polyToF k F (minpoly k α), coordX k F * polyToF k F (minpoly k α),
    shiftedY hfin hα β y, 1]

theorem mainTuple_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y =
      ![polyToF k F (minpoly k α), coordX k F * polyToF k F (minpoly k α),
        shiftedY hfin hα β y, 1] := by rfl

@[simp] theorem mainTuple_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 0 = polyToF k F (minpoly k α) := by rw [mainTuple_def]; rfl

@[simp] theorem mainTuple_one (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 1 = coordX k F * polyToF k F (minpoly k α) := by rw [mainTuple_def]; rfl

@[simp] theorem mainTuple_two (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 2 = shiftedY hfin hα β y := by rw [mainTuple_def]; rfl

@[simp] theorem mainTuple_three (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 3 = 1 := by rw [mainTuple_def]; rfl

theorem mainTuple_three_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 3 ≠ 0 := by rw [mainTuple_three]; exact one_ne_zero

/-- **Relation (I)**: `w² - σ u w + η u² = u³`. -/
theorem relation_I (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    let s := mainTuple hfin hα β y
    s 1 ^ 2 - algebraMap k F (quadTrace hfin α) * s 0 * s 1 +
      algebraMap k F (quadNorm hfin α) * s 0 ^ 2 = s 0 ^ 3 := by
  simp only [mainTuple_zero, mainTuple_one]
  have hu : polyToF k F (minpoly k α) =
      coordX k F ^ 2 - algebraMap k F (quadTrace hfin α) * coordX k F +
        algebraMap k F (quadNorm hfin α) := by rw [minpoly_eq_quad hfin hα]; simp
  calc (coordX k F * polyToF k F (minpoly k α)) ^ 2 -
        algebraMap k F (quadTrace hfin α) * polyToF k F (minpoly k α) *
          (coordX k F * polyToF k F (minpoly k α)) +
        algebraMap k F (quadNorm hfin α) * polyToF k F (minpoly k α) ^ 2
      = polyToF k F (minpoly k α) ^ 2 *
          (coordX k F ^ 2 - algebraMap k F (quadTrace hfin α) * coordX k F +
            algebraMap k F (quadNorm hfin α)) := by ring
    _ = polyToF k F (minpoly k α) ^ 3 := by rw [← hu]; ring

/-- The `4 × (g + 3)` projection matrix `M` for `g ≥ 2`, satisfying
`M *ᵥ stohrTuple = mainTuple`. -/
def projectionMatrixM (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) :
    Matrix (Fin 4) (Fin (g + 3)) k :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then quadNorm hfin α
      else if j.val = 1 then -quadTrace hfin α else if j.val = 2 then 1 else 0
    else if i.val = 1 then
      if j.val = 1 then quadNorm hfin α
      else if j.val = 2 then -quadTrace hfin α else if j.val = 3 then 1 else 0
    else if i.val = 2 then
      if j.val = 0 then -interpIntercept hfin hα β
      else if j.val = 1 then -interpSlope hfin hα β else if j.val = g + 2 then 1 else 0
    else if j.val = 0 then 1 else 0

theorem projectionMatrixM_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (g : ℕ) (β : k₂) :
    projectionMatrixM hfin hα g β =
      fun i j ↦
        if i.val = 0 then
          if j.val = 0 then quadNorm hfin α
          else if j.val = 1 then -quadTrace hfin α else if j.val = 2 then 1 else 0
        else if i.val = 1 then
          if j.val = 1 then quadNorm hfin α
          else if j.val = 2 then -quadTrace hfin α else if j.val = 3 then 1 else 0
        else if i.val = 2 then
          if j.val = 0 then -interpIntercept hfin hα β
          else if j.val = 1 then -interpSlope hfin hα β else if j.val = g + 2 then 1 else 0
        else if j.val = 0 then 1 else 0 := by rfl

/-- For `g ≥ 2`, the projection matrix `M` maps Stöhr's tuple `(1, x, …, x^{g+1}, y)` onto
`mainTuple = (φ(x), x φ(x), y - λ(x), 1)`. -/
theorem projectionMatrixM_mulVec_stohrTuple (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 2 ≤ g) (β : k₂) (y : F) :
    (projectionMatrixM hfin hα g β).map (algebraMap k F) *ᵥ stohrTuple k g y =
      mainTuple hfin hα β y := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hsum3 (fn : Fin (g + 3) → F) (a b c : Fin (g + 3)) (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) (h0 : ∀ j, j ≠ a → j ≠ b → j ≠ c → fn j = 0) :
      ∑ j : Fin (g + 3), fn j = fn a + fn b + fn c := by
    rw [← Finset.sum_subset (s₁ := {a, b, c}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact h0 j hj.1 hj.2.1 hj.2.2
  have hne {a b : ℕ} (ha : a < g + 3) (hb : b < g + 3) (h : a ≠ b) :
      (⟨a, ha⟩ : Fin (g + 3)) ≠ ⟨b, hb⟩ := fun he ↦ h (congrArg Fin.val he)
  have hst (n : ℕ) (hn : n < g + 2) : stohrTuple k g y ⟨n, by omega⟩ = coordX k F ^ n :=
    stohrTuple_of_lt g y (i := ⟨n, by omega⟩) hn
  fin_cases i
  · change ∑ j, algebraMap k F (projectionMatrixM hfin hα g β 0 j) * stohrTuple k g y j =
      mainTuple hfin hα β y 0
    rw [mainTuple_zero, hsum3 _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))]
    · simp only [projectionMatrixM_def, hst 0 (by omega), hst 1 (by omega), hst 2 (by omega),
        minpoly_eq_quad hfin hα]; simp; ring
    · intro j h0 h1 h2
      simp [projectionMatrixM_def, show j.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
        show j.val ≠ 1 from fun h ↦ h1 (Fin.ext h), show j.val ≠ 2 from fun h ↦ h2 (Fin.ext h)]
  · change ∑ j, algebraMap k F (projectionMatrixM hfin hα g β 1 j) * stohrTuple k g y j =
      mainTuple hfin hα β y 1
    rw [mainTuple_one, hsum3 _ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))]
    · simp only [projectionMatrixM_def, hst 1 (by omega), hst 2 (by omega), hst 3 (by omega),
        minpoly_eq_quad hfin hα]; simp; ring
    · intro j h1 h2 h3
      simp [projectionMatrixM_def, show j.val ≠ 1 from fun h ↦ h1 (Fin.ext h),
        show j.val ≠ 2 from fun h ↦ h2 (Fin.ext h), show j.val ≠ 3 from fun h ↦ h3 (Fin.ext h)]
  · change ∑ j, algebraMap k F (projectionMatrixM hfin hα g β 2 j) * stohrTuple k g y j =
      mainTuple hfin hα β y 2
    rw [mainTuple_two, hsum3 _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨g + 2, by omega⟩
      (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))]
    · simp only [projectionMatrixM_def, hst 0 (by omega), hst 1 (by omega), stohrTuple_last,
        shiftedY_def, interpPoly_def]
      simp [show g + 2 ≠ 1 by omega]; ring
    · intro j h0 h1 hl
      simp [projectionMatrixM_def, show j.val ≠ 0 from fun h ↦ h0 (Fin.ext h),
        show j.val ≠ 1 from fun h ↦ h1 (Fin.ext h),
        show j.val ≠ g + 2 from fun h ↦ hl (Fin.ext h)]
  · change ∑ j, algebraMap k F (projectionMatrixM hfin hα g β 3 j) * stohrTuple k g y j =
      mainTuple hfin hα β y 3
    rw [mainTuple_three, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [projectionMatrixM_def, stohrTuple_def]
    · intro j _ h0; simp [projectionMatrixM_def, show j.val ≠ 0 from fun h ↦ h0 (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h

variable [IsScalarTower k (RatFunc k) F]

theorem mainTuple_zero_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 0 ≠ 0 := by
  rw [mainTuple_zero]; exact polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero

theorem mainTuple_one_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    mainTuple hfin hα β y 1 ≠ 0 := by
  rw [mainTuple_one]
  exact mul_ne_zero coordX_ne_zero (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)

/-- **Relation (II)** (`g ≥ 2`):
`u^{2g - 2} t² + 2 ℓ₀ u^{2g - 2} t + 2 ℓ₁ w u^{2g - 3} t = H(w, u)`. -/
theorem relation_II (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 2 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    let s := mainTuple hfin hα β y
    s 0 ^ (2 * g - 2) * s 2 ^ 2 +
      2 * algebraMap k F (interpIntercept hfin hα β) * s 0 ^ (2 * g - 2) * s 2 +
      2 * algebraMap k F (interpSlope hfin hα β) * s 1 * s 0 ^ (2 * g - 3) * s 2 =
      homogenizedQuotient (quotientPoly hfin hα f β) (2 * g - 1) (s 1) (s 0) := by
  simp only [mainTuple_zero, mainTuple_one, mainTuple_two]
  set u := polyToF k F (minpoly k α); set t := shiftedY hfin hα β y
  have hlam : polyToF k F (interpPoly hfin hα β) =
      algebraMap k F (interpIntercept hfin hα β) +
        algebraMap k F (interpSlope hfin hα β) * coordX k F := by rw [interpPoly_def]; simp
  have hpow1 : u * u ^ (2 * g - 3) = u ^ (2 * g - 2) := by
    rw [← pow_succ', show 2 * g - 3 + 1 = 2 * g - 2 by omega]
  have hpow2 : u ^ (2 * g - 2) * u = u ^ (2 * g - 1) := by
    rw [← pow_succ, show 2 * g - 2 + 1 = 2 * g - 1 by omega]
  rw [homogenizedQuotient_mul_coordX
    (le_of_eq (natDegree_quotientPoly hfin hα (by omega) hdeg hβ))]
  calc u ^ (2 * g - 2) * t ^ 2 +
        2 * algebraMap k F (interpIntercept hfin hα β) * u ^ (2 * g - 2) * t +
        2 * algebraMap k F (interpSlope hfin hα β) * (coordX k F * u) * u ^ (2 * g - 3) * t
      = u ^ (2 * g - 2) * t ^ 2 +
        2 * algebraMap k F (interpIntercept hfin hα β) * u ^ (2 * g - 2) * t +
        2 * algebraMap k F (interpSlope hfin hα β) * coordX k F *
          (u * u ^ (2 * g - 3)) * t := by ring
    _ = u ^ (2 * g - 2) * (t ^ 2 + 2 * polyToF k F (interpPoly hfin hα β) * t) := by
        rw [hpow1, hlam]; ring
    _ = u ^ (2 * g - 1) * polyToF k F (quotientPoly hfin hα f β) := by
        rw [functional_equation hfin hα hβ hy, ← mul_assoc, hpow2]

/-- **Relation (II)** (`g = 1`):
`u t² + 2 ℓ₀ u t + 2 ℓ₁ w t = h₁ u w + h₀ u²`. -/
theorem relation_II_genus_one (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hdeg : f.natDegree = 3)
    {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    let s := mainTuple hfin hα β y
    let h := quotientPoly hfin hα f β
    s 0 * s 2 ^ 2 + 2 * algebraMap k F (interpIntercept hfin hα β) * s 0 * s 2 +
      2 * algebraMap k F (interpSlope hfin hα β) * s 1 * s 2 =
      algebraMap k F (h.coeff 1) * s 0 * s 1 + algebraMap k F (h.coeff 0) * s 0 ^ 2 := by
  simp only [mainTuple_zero, mainTuple_one, mainTuple_two]
  set u := polyToF k F (minpoly k α); set h := quotientPoly hfin hα f β
  have hlam : polyToF k F (interpPoly hfin hα β) =
      algebraMap k F (interpIntercept hfin hα β) +
        algebraMap k F (interpSlope hfin hα β) * coordX k F := by rw [interpPoly_def]; simp
  have hhdeg : h.natDegree = 1 := natDegree_quotientPoly hfin hα (g := 1) le_rfl hdeg hβ
  have hh : polyToF k F h =
      algebraMap k F (h.coeff 1) * coordX k F + algebraMap k F (h.coeff 0) := by
    rw [polyToF_apply, Polynomial.aeval_eq_sum_range' (show h.natDegree < 2 by omega),
      Finset.sum_range_succ, Finset.sum_range_one]; simp [Algebra.smul_def]; ring
  calc u * shiftedY hfin hα β y ^ 2 +
        2 * algebraMap k F (interpIntercept hfin hα β) * u * shiftedY hfin hα β y +
        2 * algebraMap k F (interpSlope hfin hα β) * (coordX k F * u) * shiftedY hfin hα β y
      = u * (shiftedY hfin hα β y ^ 2 + 2 * polyToF k F (interpPoly hfin hα β) *
          shiftedY hfin hα β y) := by rw [hlam]; ring
    _ = algebraMap k F (h.coeff 1) * u * (coordX k F * u) +
        algebraMap k F (h.coeff 0) * u ^ 2 := by
        rw [functional_equation hfin hα hβ hy, hh]; ring

omit [Finite k] in
/-- Every coordinate of `stohrTuple` lies in `L((2g + 2) P_∞)` for every `g ≥ 1`. -/
theorem stohrTuple_mem_riemannRochSpace {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) (i : Fin (g + 3)) :
    stohrTuple k g y i ∈
      riemannRochSpace (((2 * g + 2 : ℕ) : ℤ) •
        WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  by_cases hi : i.val < g + 2
  · rw [stohrTuple_of_lt g y hi,
      mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero _ coordX_ne_zero)]
    intro Q; by_cases hQ : Q = placeInfty hodd hgen hy
    · subst hQ; simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        Place.ord_pow, ord_placeInfty_coordX]; omega
    · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, neg_zero,
        Place.ord_pow]
      have := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQ Polynomial.X
      rw [polyToF_X] at this; nlinarith
  · rw [show i = ⟨g + 2, by omega⟩ from Fin.ext (show i.val = g + 2 by have := i.isLt; omega),
      stohrTuple_last, mem_riemannRochSpace_iff_neg_le_ord (y_ne_zero_of_oddModel hodd hy)]
    intro Q; by_cases hQ : Q = placeInfty hodd hgen hy
    · subst hQ; simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        ord_placeInfty_y hdeg hgen hy]; omega
    · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, neg_zero]
      exact ord_y_nonneg_of_ne_placeInfty hodd hgen hy hQ

omit [Finite k] in
/-- Stöhr's tuple `(1, x, …, x^{g+1}, y)` is `k`-linearly independent for every `g ≥ 1`. -/
theorem stohrTuple_linearIndependent {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    LinearIndependent k (stohrTuple k g y) := by
  classical
  have hodd := odd_of_eq_two_mul_add_one hdeg; set Pinf := placeInfty hodd hgen hy
  have hne : ∀ i : Fin (g + 3), stohrTuple k g y i ≠ 0 := fun i ↦ by
    by_cases hi : i.val < g + 2
    · rw [stohrTuple_of_lt g y hi]; exact pow_ne_zero _ coordX_ne_zero
    · rw [show i = ⟨g + 2, by omega⟩ from Fin.ext (show i.val = g + 2 by have := i.isLt; omega),
        stohrTuple_last]; exact y_ne_zero_of_oddModel hodd hy
  have hord_inj : Function.Injective (fun i : Fin (g + 3) ↦ Pinf.ord (stohrTuple k g y i)) := by
    intro i j hij; dsimp only at hij
    by_cases hi : i.val < g + 2 <;> by_cases hj : j.val < g + 2
    · rw [stohrTuple_of_lt g y hi, stohrTuple_of_lt g y hj, Place.ord_pow, Place.ord_pow,
        ord_placeInfty_coordX] at hij; exact Fin.ext (by omega)
    · rw [stohrTuple_of_lt g y hi,
        show j = ⟨g + 2, by omega⟩ from Fin.ext (show j.val = g + 2 by have := j.isLt; omega),
        stohrTuple_last, Place.ord_pow, ord_placeInfty_coordX, ord_placeInfty_y hdeg hgen hy] at hij
      omega
    · rw [show i = ⟨g + 2, by omega⟩ from Fin.ext (show i.val = g + 2 by have := i.isLt; omega),
        stohrTuple_last, stohrTuple_of_lt g y hj, Place.ord_pow, ord_placeInfty_coordX,
        ord_placeInfty_y hdeg hgen hy] at hij; omega
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  rw [Fintype.linearIndependent_iff]; intro c hsum i; by_contra hci
  let S := Finset.univ.filter fun j : Fin (g + 3) ↦ c j ≠ 0
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j ↦ Pinf.ord (stohrTuple k g y j))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  have hS0 : ∑ j ∈ S, algebraMap k F (c j) * stohrTuple k g y j = 0 := by
    rw [← hsum]; refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def (c j) (stohrTuple k g y j)).symm)
    simp [not_not.mp (by simpa [S] using hj)]
  exact Pinf.sum_ne_zero_of_forall_ord_lt hj₀
    (mul_ne_zero ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj₀).2) (hne j₀))
    (fun j hj hne' ↦ by
      rw [Pinf.ord_mul ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj₀).2) (hne j₀),
        Pinf.ord_mul ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj).2) (hne j),
        Pinf.ord_algebraMap, Pinf.ord_algebraMap, zero_add, zero_add]
      exact lt_of_le_of_ne (hmin j hj) fun h ↦ hne' (hord_inj h.symm)) hS0

omit [Finite k] in
/-- Stöhr's tuple `(1, x, …, x^{g+1}, y)` spans `L((2g + 2) P_∞)` for every `g ≥ 1`. -/
theorem stohrTuple_span_eq_riemannRochSpace (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Submodule.span k (Set.range (stohrTuple k g y)) =
      riemannRochSpace (((2 * g + 2 : ℕ) : ℤ) •
        WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hgen_eq := genus_eq_of_oddModel hdeg hgen hy h2 hf
  set D : Divisor k F := ((2 * g + 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)
  have : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have hdegD : Divisor.degree D = 2 * g + 2 := by simp [D, Divisor.degree_ofPoint]
  have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF
    (isIntegrallyClosedIn_of_oddModel hodd hgen hy) (D := D) (by rw [hdegD, hgen_eq]; omega)
  rw [Divisor.dim_def, hdegD, hgen_eq] at hrr
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (stohrTuple_mem_riemannRochSpace hdeg hgen hy)))
    (by rw [finrank_span_eq_card (stohrTuple_linearIndependent hdeg hgen hy), Fintype.card_fin]
        omega)

/-- When `g = 1` (`f.natDegree = 3`), the coordinate `w = x φ(x)` has valuation `-6` at `P_∞`, so
`w ∉ L(4 P_∞)` and `w` cannot be written as a `k`-linear combination of the `L(4 P_∞)` basis
`(1, x, x², y)`, motivating the `|6 P_∞|` embedding `(1 : x : x² : x³ : y : x y)` in
Section 3.2. -/
theorem w_notMem_riemannRochSpace_four_infty (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hdeg : f.natDegree = 3)
    (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy
    let w := mainTuple hfin hα β y 1
    Pinf.ord w = -6 ∧
      w ∉ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint Pinf) ∧
      ¬ ∃ c : Fin 4 → k,
        ∑ j : Fin 4, algebraMap k F (c j) * stohrTuple k 1 y j = w := by
  set Pinf := placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy
  have hw_ord : Pinf.ord (mainTuple hfin hα β y 1) = -6 := by
    rw [mainTuple_one,
      Pinf.ord_mul coordX_ne_zero (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
      ord_placeInfty_coordX, ord_placeInfty_polyToF, natDegree_minpoly_quad hfin hα]; norm_num
  have hw_not : mainTuple hfin hα β y 1 ∉ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint Pinf) :=
    fun hmem ↦ by
      have hle := (mem_riemannRochSpace_iff_neg_le_ord
        (mainTuple_one_ne_zero hfin hα β y)).mp hmem Pinf
      simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hle; omega
  refine ⟨hw_ord, hw_not, fun ⟨c, hc⟩ ↦ hw_not (hc ▸ Submodule.sum_mem _ fun j _ ↦ by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ (c j) (stohrTuple_mem_riemannRochSpace (g := 1) hdeg hgen hy j))⟩

end FiniteCoords

end CoordinatesAndRelations

/-! ### Section 2: Projective Morphism, Image Curve, Normalization, and Valuations at `P_∞` -/

section ProjectiveModelAndInfty

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))

include hfin hα in
/-- Exact valuation of `u = φ(x)` at `P_∞`: `v_{P_∞}(u) = -4`. -/
@[simp] theorem ord_placeInfty_u :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord (polyToF k F (minpoly k α)) = -4 := by
  rw [ord_placeInfty_polyToF, natDegree_minpoly_quad hfin hα]; norm_num

include hfin hα in
/-- Exact valuation of `w = x φ(x)` at `P_∞`: `v_{P_∞}(w) = -6`. -/
@[simp] theorem ord_placeInfty_w :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord
      (coordX k F * polyToF k F (minpoly k α)) = -6 := by
  rw [(placeInfty _ hgen hy).ord_mul coordX_ne_zero
    (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
    ord_placeInfty_coordX, ord_placeInfty_u hfin hα hdeg hgen hy]; norm_num

/-- Exact valuation of `t = y - λ(x)` at `P_∞`: `v_{P_∞}(t) = -(2g + 1)` for every `g ≥ 1`. -/
@[simp] theorem ord_placeInfty_shiftedY (hg : 1 ≤ g) :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord (shiftedY hfin hα β y) =
      -(2 * (g : ℤ) + 1) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg; set Pinf := placeInfty hodd hgen hy
  rw [shiftedY_def]; by_cases hlam0 : interpPoly hfin hα β = 0
  · rw [hlam0, map_zero, sub_zero, ord_placeInfty_y hdeg hgen hy]
  · have hlam_ord := ord_placeInfty_polyToF hodd hgen hy (interpPoly hfin hα β)
    have hlam_deg := natDegree_interpPoly_le_one hfin hα β
    rw [sub_eq_add_neg, Pinf.ord_add_eq_min_of_ord_ne (y_ne_zero_of_oddModel hodd hy)
      (neg_ne_zero.mpr (polyToF_ne_zero hlam0))] <;>
      · rw [Place.ord_neg, ord_placeInfty_y hdeg hgen hy, hlam_ord]; omega

include hdeg hgen hy in
theorem mainTuple_two_ne_zero (hg : 1 ≤ g) : mainTuple hfin hα β y 2 ≠ 0 := fun h0 ↦ by
  have hord := ord_placeInfty_shiftedY hfin hα hdeg β hgen hy hg
  rw [mainTuple_two] at h0; rw [h0, Place.ord_zero] at hord; omega

omit [Finite k] [Field k₂] [Algebra k k₂] in
/-- The smooth hyperelliptic curve `C̃ = twoChartModel hF hx` of the odd-degree model
`y² = f(x)`. -/
abbrev mainSmooth : Scheme.{u} :=
  twoChartModel (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k) (F := F))

/-- The projective morphism `Φ : C̃ ⟶ ℙ³` extending `(x, y) ↦ (φ(x) : x φ(x) : y - λ(x) : 1)`. -/
abbrev mainMorphism : mainSmooth hdeg hgen hy ⟶ projectiveSpace k 3 :=
  projMorphismOfTuple (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
    (mainTuple hfin hα β y) 3

/-- The image curve `C := Φ(C̃) ⊂ ℙ³`. -/
abbrev mainCurve : Scheme.{u} :=
  imageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
    (mainTuple hfin hα β y) 3

/-- The canonical surjective morphism `C̃ ⟶ C`. -/
abbrev toMainCurve : mainSmooth hdeg hgen hy ⟶ mainCurve hfin hα hdeg β hgen hy :=
  toImageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
    (mainTuple hfin hα β y) 3

/-- The closed immersion `C ↪ ℙ³`. -/
abbrev mainCurveι : mainCurve hfin hα hdeg β hgen hy ⟶ projectiveSpace k 3 :=
  imageCurveι (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
    (mainTuple hfin hα β y) 3

include hgen in
/-- Birationality on chart `3` (`{S ≠ 0}`): `k(u, w, t) = F`. -/
theorem mainTuple_birational_chart3 :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 3 ↦
          mainTuple hfin hα β y ((3 : Fin 4).succAbove j) / mainTuple hfin hα β y 3) = ⊤ := by
  let S : Set F := Set.range fun j : Fin 3 ↦
    mainTuple hfin hα β y ((3 : Fin 4).succAbove j) / mainTuple hfin hα β y 3
  let L : IntermediateField k F := IntermediateField.adjoin k S
  have hmem (j : Fin 3) :
      mainTuple hfin hα β y ((3 : Fin 4).succAbove j) / mainTuple hfin hα β y 3 ∈ L :=
    IntermediateField.subset_adjoin k S ⟨j, rfl⟩
  have hu : polyToF k F (minpoly k α) ∈ L := by
    have h := hmem 0; rwa [show (3 : Fin 4).succAbove 0 = 0 by decide,
      mainTuple_zero, mainTuple_three, div_one] at h
  have hw : coordX k F * polyToF k F (minpoly k α) ∈ L := by
    have h := hmem 1; rwa [show (3 : Fin 4).succAbove 1 = 1 by decide,
      mainTuple_one, mainTuple_three, div_one] at h
  have ht : shiftedY hfin hα β y ∈ L := by
    have h := hmem 2; rwa [show (3 : Fin 4).succAbove 2 = 2 by decide,
      mainTuple_two, mainTuple_three, div_one] at h
  have hx : coordX k F ∈ L :=
    (mul_div_cancel_right₀ (coordX k F)
      (polyToF_ne_zero (F := F) (irreducible_minpoly_quad hfin α).ne_zero)) ▸ div_mem hw hu
  have hpoly : ∀ p : k[X], polyToF k F p ∈ L := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [polyToF_apply, Polynomial.aeval_monomial]
      exact mul_mem (L.algebraMap_mem a) (pow_mem hx n)
  have hy_mem : y ∈ L :=
    (show shiftedY hfin hα β y + polyToF k F (interpPoly hfin hα β) = y by
      rw [shiftedY_def]; ring) ▸ add_mem ht (hpoly (interpPoly hfin hα β))
  have hrat : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ L := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀, ← polyToF_eq_algebraMap, ← polyToF_eq_algebraMap]
    exact div_mem (hpoly r.num) (hpoly r.denom)
  let Lsub : IntermediateField (RatFunc k) F :=
    { carrier := L, mul_mem' := fun ha hb ↦ mul_mem ha hb, one_mem' := one_mem L,
      add_mem' := fun ha hb ↦ add_mem ha hb, zero_mem' := zero_mem L,
      inv_mem' := fun _ ha ↦ inv_mem ha, algebraMap_mem' := hrat }
  have htop : (RatFunc k)⟮y⟯ ≤ Lsub := IntermediateField.adjoin_simple_le_iff.mpr hy_mem
  rw [eq_top_iff]; intro z _; exact htop (by rw [hgen]; trivial)

include hgen in
/-- Birationality on every nonzero chart `i : Fin 4` of `mainTuple`. -/
theorem mainTuple_birational_chart (i : Fin 4) (hsi : mainTuple hfin hα β y i ≠ 0) :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 3 ↦
          mainTuple hfin hα β y (i.succAbove j) / mainTuple hfin hα β y i) = ⊤ := by
  by_cases hi : i = 3
  · subst hi; exact mainTuple_birational_chart3 hfin hα β hgen
  · let s := mainTuple hfin hα β y
    let S : Set F := Set.range fun j : Fin 3 ↦ s (i.succAbove j) / s i
    let L := IntermediateField.adjoin k S
    obtain ⟨j₃, hj₃⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    have hinv : (s i)⁻¹ ∈ L := by
      have hm : s (i.succAbove j₃) / s i ∈ L := IntermediateField.subset_adjoin k S ⟨j₃, rfl⟩
      rwa [hj₃, show s 3 = 1 from mainTuple_three hfin hα β y, one_div] at hm
    have hsi_mem : s i ∈ L := by simpa using inv_mem hinv
    have hall : ∀ r : Fin 4, s r ∈ L := fun r ↦ by
      by_cases hri : r = i; · exact hri ▸ hsi_mem
      · obtain ⟨jr, hjr⟩ := Fin.exists_succAbove_eq hri
        exact (div_mul_cancel₀ (s r) hsi) ▸
          mul_mem (hjr ▸ IntermediateField.subset_adjoin k S ⟨jr, rfl⟩) hsi_mem
    rw [eq_top_iff, ← mainTuple_birational_chart3 hfin hα β hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩; simpa [s, mainTuple_three] using hall ((3 : Fin 4).succAbove j)

/-- **Theorem 3.3(b)**: `mainCurve` is an integral, proper, geometrically irreducible curve
over `k`, and `toMainCurve : C̃ ⟶ C` is its normalization. -/
theorem isCurveOver_mainCurve : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
  isCurveOver_imageCurve (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    _ _ (mainTuple hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_birational_chart3 hfin hα β hgen)

theorem isIntegrallyClosedIn_mainCurve :
    IsIntegrallyClosedIn k (mainCurve hfin hα hdeg β hgen hy).functionField :=
  isIntegrallyClosedIn_imageCurve_functionField _ _ _ (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen)
    (isIntegrallyClosedIn_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)

/-- Canonical `k`-algebra isomorphism `K(C) ≃ₐ[k] F`. -/
def mainCurveFunctionFieldEquiv : (mainCurve hfin hα hdeg β hgen hy).functionField ≃ₐ[k] F :=
  imageCurveFunctionFieldEquiv _ _ _ (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen)

theorem isFinite_toMainCurve : IsFinite (toMainCurve hfin hα hdeg β hgen hy) :=
  isFinite_toImageCurve _ _ _ (mainTuple hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_birational_chart3 hfin hα β hgen)

/-- Canonical isomorphism `C̃ ≅ curveNormalization C` over `C`. -/
def mainSmoothIsoNormalization :
    mainSmooth hdeg hgen hy ≅ curveNormalization (mainCurve hfin hα hdeg β hgen hy) :=
  (twoChartModelIsoNormalization _ _ _ (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen)).trans
    (curveNormalizationIso (mainCurve hfin hα hdeg β hgen hy)).symm

theorem mainSmoothIsoNormalization_hom_comp :
    (mainSmoothIsoNormalization hfin hα hdeg β hgen hy).hom ≫
        curveNormalizationHom (mainCurve hfin hα hdeg β hgen hy) =
      toMainCurve hfin hα hdeg β hgen hy := by
  dsimp only [mainSmoothIsoNormalization, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc,
    show (curveNormalizationIso (mainCurve hfin hα hdeg β hgen hy)).inv ≫
        curveNormalizationHom (mainCurve hfin hα hdeg β hgen hy) =
      ((mainCurve hfin hα hdeg β hgen hy).fromSpecStalk
        (genericPoint (mainCurve hfin hα hdeg β hgen hy))).fromNormalization from
      (Iso.inv_comp_eq (curveNormalizationIso _)).mpr
        (curveNormalizationIso_hom_fromNormalization _).symm]
  exact twoChartModelIsoNormalization_hom_fromNormalization _ _ _ _ _ _ _

/-- The geometric genus of `mainCurve` is `g`. -/
theorem geometricGenus_mainCurve (h2 : (2 : k) ≠ 0) (hf : Squarefree f) :
    geometricGenus k (mainCurve hfin hα hdeg β hgen hy) = g := by
  let e := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  rw [geometricGenus_def, ← TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv
    fun c ↦ e.commutes c]
  exact genus_eq_of_oddModel hdeg hgen hy h2 hf

/-- Exact valuations of the affine chart ratios at `P_∞` in chart `{W ≠ 0}`:
`v(U/W) = 2`, `v(T/W) = 5 - 2g`, `v(S/W) = 6`. -/
theorem ord_placeInfty_chart1_ratios (hg : 1 ≤ g) :
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let s := mainTuple hfin hα β y
    Pinf.ord (s 0 / s 1) = 2 ∧ Pinf.ord (s 2 / s 1) = 5 - 2 * (g : ℤ) ∧
      Pinf.ord (s 3 / s 1) = 6 := by
  have h0 := mainTuple_zero_ne_zero hfin hα β y; have h1 := mainTuple_one_ne_zero hfin hα β y
  have h2 := mainTuple_two_ne_zero hfin hα hdeg β hgen hy hg
  have h3 := mainTuple_three_ne_zero hfin hα β y
  refine ⟨?_, ?_, ?_⟩
  · rw [Place.ord_div _ h0 h1, mainTuple_zero, mainTuple_one, ord_placeInfty_u hfin hα hdeg hgen hy,
      ord_placeInfty_w hfin hα hdeg hgen hy]; norm_num
  · rw [Place.ord_div _ h2 h1, mainTuple_two, mainTuple_one,
      ord_placeInfty_shiftedY hfin hα hdeg β hgen hy hg,
      ord_placeInfty_w hfin hα hdeg hgen hy]; omega
  · rw [Place.ord_div _ h3 h1, mainTuple_three, mainTuple_one, Place.ord_one,
      ord_placeInfty_w hfin hα hdeg hgen hy]; norm_num

/-- Exact valuations of the affine chart ratios at `P_∞` in chart `{T ≠ 0}`:
`v(U/T) = 2g - 3`, `v(W/T) = 2g - 5`, `v(S/T) = 2g + 1`. -/
theorem ord_placeInfty_chart2_ratios (hg : 1 ≤ g) :
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let s := mainTuple hfin hα β y
    Pinf.ord (s 0 / s 2) = 2 * (g : ℤ) - 3 ∧ Pinf.ord (s 1 / s 2) = 2 * (g : ℤ) - 5 ∧
      Pinf.ord (s 3 / s 2) = 2 * (g : ℤ) + 1 := by
  have h0 := mainTuple_zero_ne_zero hfin hα β y; have h1 := mainTuple_one_ne_zero hfin hα β y
  have h2 := mainTuple_two_ne_zero hfin hα hdeg β hgen hy hg
  have h3 := mainTuple_three_ne_zero hfin hα β y
  refine ⟨?_, ?_, ?_⟩
  · rw [Place.ord_div _ h0 h2, mainTuple_zero, mainTuple_two, ord_placeInfty_u hfin hα hdeg hgen hy,
      ord_placeInfty_shiftedY hfin hα hdeg β hgen hy hg]; omega
  · rw [Place.ord_div _ h1 h2, mainTuple_one, mainTuple_two, ord_placeInfty_w hfin hα hdeg hgen hy,
      ord_placeInfty_shiftedY hfin hα hdeg β hgen hy hg]; omega
  · rw [Place.ord_div _ h3 h2, mainTuple_three, mainTuple_two, Place.ord_one,
      ord_placeInfty_shiftedY hfin hα hdeg β hgen hy hg]; omega

/-- Regularity of `mainTuple` in chart `{W ≠ 0}` at `P_∞` when `1 ≤ g ≤ 2`. -/
theorem mainTuple_reg_placeInfty_chart1 (hg : 1 ≤ g) (hg2 : g ≤ 2) :
    ∀ j : Fin 4, mainTuple hfin hα β y j / mainTuple hfin hα β y 1 ∈
      (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).integers := by
  obtain ⟨h0, h2, h3⟩ := ord_placeInfty_chart1_ratios hfin hα hdeg β hgen hy hg
  intro j; rw [Place.mem_integers_iff_ord_nonneg]; fin_cases j
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 0 / mainTuple hfin hα β y 1); omega
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 1 / mainTuple hfin hα β y 1)
    rw [div_self (mainTuple_one_ne_zero hfin hα β y), Place.ord_one]
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 2 / mainTuple hfin hα β y 1); omega
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 3 / mainTuple hfin hα β y 1); omega

/-- Regularity of `mainTuple` in chart `{T ≠ 0}` at `P_∞` when `3 ≤ g`. -/
theorem mainTuple_reg_placeInfty_chart2 (hg3 : 3 ≤ g) :
    ∀ j : Fin 4, mainTuple hfin hα β y j / mainTuple hfin hα β y 2 ∈
      (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).integers := by
  obtain ⟨h0, h1, h3⟩ := ord_placeInfty_chart2_ratios hfin hα hdeg β hgen hy (by omega)
  intro j; rw [Place.mem_integers_iff_ord_nonneg]; fin_cases j
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 0 / mainTuple hfin hα β y 2); omega
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 1 / mainTuple hfin hα β y 2); omega
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 2 / mainTuple hfin hα β y 2)
    rw [div_self (mainTuple_two_ne_zero hfin hα hdeg β hgen hy (by omega)), Place.ord_one]
  · change 0 ≤ (placeInfty _ hgen hy).ord (mainTuple hfin hα β y 3 / mainTuple hfin hα β y 2); omega

/-- **Theorem 3.3(a) at `P_∞` (`g ≤ 2`)**: `Φ(P_∞) = (0 : 1 : 0 : 0)`. -/
theorem mainMorphism_placeInfty_le_two (hg : 1 ≤ g) (hg2 : g ≤ 2) :
    let hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let hreg := mainTuple_reg_placeInfty_chart1 hfin hα hdeg β hgen hy hg hg2
    mainMorphism hfin hα hdeg β hgen hy
        ((twoChartModel.equivPlace (hF := hF) (hx := coordX_ne_zero)
          (transcendental_coordX (k := k) (F := F))).symm Pinf : mainSmooth hdeg hgen hy) ∈
        projectiveSpaceBasicOpen k 3 1 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 0 / mainTuple hfin hα β y 1,
        hreg 0⟩ = 0 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 2 / mainTuple hfin hα β y 1,
        hreg 2⟩ = 0 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 3 / mainTuple hfin hα β y 1,
        hreg 3⟩ = 0 := by
  obtain ⟨h0, h2, h3⟩ := ord_placeInfty_chart1_ratios hfin hα hdeg β hgen hy hg
  refine ⟨projMorphismOfTuple_mem_basicOpen _ _ _ _ (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_one_ne_zero hfin hα β y) _
    (mainTuple_reg_placeInfty_chart1 hfin hα hdeg β hgen hy hg hg2),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos (div_ne_zero
      (mainTuple_zero_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y))).mpr
      (by dsimp; omega),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos (div_ne_zero
      (mainTuple_two_ne_zero hfin hα hdeg β hgen hy hg) (mainTuple_one_ne_zero hfin hα β y))).mpr
      (by dsimp; omega),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos (div_ne_zero
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y))).mpr
      (by dsimp; omega)⟩

/-- **Theorem 3.3(a) at `P_∞` (`g ≥ 3`)**: `Φ(P_∞) = (0 : 0 : 1 : 0)`. -/
theorem mainMorphism_placeInfty_ge_three (hg3 : 3 ≤ g) :
    let hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let hreg := mainTuple_reg_placeInfty_chart2 hfin hα hdeg β hgen hy hg3
    mainMorphism hfin hα hdeg β hgen hy
        ((twoChartModel.equivPlace (hF := hF) (hx := coordX_ne_zero)
          (transcendental_coordX (k := k) (F := F))).symm Pinf : mainSmooth hdeg hgen hy) ∈
        projectiveSpaceBasicOpen k 3 2 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 0 / mainTuple hfin hα β y 2,
        hreg 0⟩ = 0 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 1 / mainTuple hfin hα β y 2,
        hreg 1⟩ = 0 ∧
      IsLocalRing.residue Pinf.integers ⟨mainTuple hfin hα β y 3 / mainTuple hfin hα β y 2,
        hreg 3⟩ = 0 := by
  obtain ⟨h0, h1, h3⟩ := ord_placeInfty_chart2_ratios hfin hα hdeg β hgen hy (by omega)
  have h2ne := mainTuple_two_ne_zero hfin hα hdeg β hgen hy (by omega)
  refine ⟨projMorphismOfTuple_mem_basicOpen _ _ _ _ (mainTuple_three_ne_zero hfin hα β y) h2ne _
    (mainTuple_reg_placeInfty_chart2 hfin hα hdeg β hgen hy hg3),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos
      (div_ne_zero (mainTuple_zero_ne_zero hfin hα β y) h2ne)).mpr (by dsimp; omega),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos
      (div_ne_zero (mainTuple_one_ne_zero hfin hα β y) h2ne)).mpr (by dsimp; omega),
    ((placeInfty _ hgen hy).residue_eq_zero_iff_ord_pos
      (div_ne_zero (mainTuple_three_ne_zero hfin hα β y) h2ne)).mpr (by dsimp; omega)⟩

end ProjectiveModelAndInfty

/-! ### Section 3: Pointwise Fibers, Smoothness, Non-Split Nodes, and the Point at Infinity -/

section MainCurveAnalysis

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))

/-- The codimension-one point `Φ(R) ∈ C` associated to a place `R` of `F / k`. -/
def mainPointOfPlace (R : Place k F) : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy) :=
  let hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy
  let p := (twoChartModel.equivPlace (hF := hF) (hx := coordX_ne_zero)
    (transcendental_coordX (k := k) (F := F))).symm R
  let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
    isCurveOver_mainCurve hfin hα hdeg β hgen hy
  let iso := mainSmoothIsoNormalization hfin hα hdeg β hgen hy
  ⟨toMainCurve hfin hα hdeg β hgen hy (p : mainSmooth hdeg hgen hy), by
    rw [← mainSmoothIsoNormalization_hom_comp hfin hα hdeg β hgen hy, Scheme.Hom.comp_apply]
    exact coheight_curveNormalizationHom_eq_one (k := k) _
      ((coheight_eq_of_isOpenImmersion iso.hom).trans p.2)⟩

/-- Unfolding of the underlying point of `mainPointOfPlace`. -/
theorem mainPointOfPlace_val (R : Place k F) :
    (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) =
      toMainCurve hfin hα hdeg β hgen hy
        ((twoChartModel.equivPlace
          (hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (hx := coordX_ne_zero) (transcendental_coordX (k := k) (F := F))).symm R :
          mainSmooth hdeg hgen hy) := by rfl

/-- The place of `K(C) / k` corresponding to `R : Place k F` via `mainCurveFunctionFieldEquiv`. -/
def placeOfMainCurve (R : Place k F) :
    Place k (mainCurve hfin hα hdeg β hgen hy).functionField :=
  R.map (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy).symm

/-- Definitional unfolding of `placeOfMainCurve`. -/
theorem placeOfMainCurve_def (R : Place k F) :
    placeOfMainCurve hfin hα hdeg β hgen hy R =
      R.map (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy).symm := by rfl

/-- The image point `Q = Φ(P)` on `mainCurve`. -/
abbrev pointQ (P : Place k F) : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy) :=
  mainPointOfPlace hfin hα hdeg β hgen hy P

/-- The image point `Q⁻ = Φ(P⁻)` on `mainCurve`. -/
abbrev pointQConj (P : Place k F) : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy) :=
  mainPointOfPlace hfin hα hdeg β hgen hy
    (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P)

/-- The image point `Q_∞ = Φ(P_∞)` on `mainCurve`. -/
abbrev pointQInfty : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy) :=
  mainPointOfPlace hfin hα hdeg β hgen hy (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)

private theorem bijective_toMainCurve_functionFieldMap :
    Function.Bijective (toMainCurve hfin hα hdeg β hgen hy).functionFieldMap := by
  let hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := coordX_ne_zero)
    (transcendental_coordX (k := k) (F := F))
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  have hcomp : ⇑(toMainCurve hfin hα hdeg β hgen hy).functionFieldMap = ⇑(eC.trans eX.symm) :=
    funext fun a ↦ eX.injective (by
      rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
      change eX ((toMainCurve hfin hα hdeg β hgen hy).functionFieldMap a) =
        imageCurveFunctionFieldEquiv _ _ _ _ _ _ _ a
      rw [imageCurveFunctionFieldEquiv_apply, imageCurveFunctionFieldHom_apply,
        (toMainCurve hfin hα hdeg β hgen hy).functionFieldAlgHom_apply k])
  rw [hcomp]; exact (eC.trans eX.symm).bijective

private theorem placeOfMainCurve_injective :
    Function.Injective (placeOfMainCurve hfin hα hdeg β hgen hy) := fun R₁ R₂ h ↦ by
  apply (Place.mapEquiv (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy).symm).injective
  rwa [Place.mapEquiv_apply, Place.mapEquiv_apply]

theorem mem_branches_mainCurve_iff
    (Q : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy)) (R : Place k F) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    placeOfMainCurve hfin hα hdeg β hgen hy R ∈
        branches k (mainCurve hfin hα hdeg β hgen hy) Q ↔
      mainPointOfPlace hfin hα hdeg β hgen hy R = Q := by
  intro _
  let hF := isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy
  let hxt := transcendental_coordX (k := k) (F := F)
  have : IsNoetherian (mainSmooth hdeg hgen hy) := twoChartModel.isNoetherian
  have : AlgebraicGeometry.IsRegular (mainSmooth hdeg hgen hy) :=
    ⟨twoChartModel.isRegularLocalRing_stalk⟩
  have : IsFinite (toMainCurve hfin hα hdeg β hgen hy) :=
    isFinite_toMainCurve hfin hα hdeg β hgen hy
  let ν := toMainCurve hfin hα hdeg β hgen hy
  have hbij := bijective_toMainCurve_functionFieldMap hfin hα hdeg β hgen hy
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := coordX_ne_zero) hxt
  let eν := AlgEquiv.ofBijective (ν.functionFieldAlgHom k) (bijective_functionFieldAlgHom ν hbij)
  have heq_alg : eX.trans eC.symm = eν.symm := AlgEquiv.ext fun w ↦ by
    apply eν.injective; rw [AlgEquiv.apply_symm_apply]; apply eX.injective
    rw [AlgEquiv.trans_apply]
    have h1 : eX (eν (eC.symm (eX w))) = eC (eC.symm (eX w)) := by
      change eX (ν.functionFieldAlgHom k (eC.symm (eX w))) =
        imageCurveFunctionFieldEquiv _ _ _ _ _ _ _ (eC.symm (eX w))
      rw [imageCurveFunctionFieldEquiv_apply, imageCurveFunctionFieldHom_apply]
    rw [h1, AlgEquiv.apply_symm_apply]
  have hplace_eq (p : CodimensionOnePoint (mainSmooth hdeg hgen hy)) :
      have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := mainSmooth hdeg hgen hy) p
      ((mainSmooth hdeg hgen hy).toPlace (k := k) (p : _)).map eν.symm =
        placeOfMainCurve hfin hα hdeg β hgen hy (twoChartModel.equivPlace hxt p) := by
    rw [placeOfMainCurve, twoChartModel.equivPlace_apply hxt p, Place.map_map, heq_alg]
  let eqv := branchesEquivFiberOfRegularFiniteBirational (k := k) ν hbij Q
  constructor
  · intro hmem
    obtain ⟨⟨p, hp⟩, hpeq⟩ := eqv.surjective ⟨placeOfMainCurve hfin hα hdeg β hgen hy R, hmem⟩
    have hR : twoChartModel.equivPlace hxt p = R :=
      placeOfMainCurve_injective hfin hα hdeg β hgen hy
        ((hplace_eq p).symm.trans
          ((branchesEquivFiberOfRegularFiniteBirational_apply _ _ _ _).symm.trans
          (congrArg Subtype.val hpeq)))
    apply Subtype.ext; change ν ((twoChartModel.equivPlace hxt).symm R : _) = (Q : _)
    rw [← hR, Equiv.symm_apply_apply]; exact hp
  · intro hQ
    let p := (twoChartModel.equivPlace (hF := hF) (hx := coordX_ne_zero) hxt).symm R
    have hmem := (eqv ⟨p, congrArg Subtype.val hQ⟩).2
    rw [branchesEquivFiberOfRegularFiniteBirational_apply] at hmem
    have h2 := hplace_eq p; rw [Equiv.apply_symm_apply] at h2; rwa [← h2]

theorem exists_place_eq_placeOfMainCurve
    (P_C : Place k (mainCurve hfin hα hdeg β hgen hy).functionField) :
    ∃ R : Place k F, P_C = placeOfMainCurve hfin hα hdeg β hgen hy R :=
  ⟨P_C.map (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy),
    by rw [placeOfMainCurve, Place.map_symm_map]⟩

theorem exists_mainPointOfPlace_eq
    (Q : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy)) :
    ∃ R : Place k F, mainPointOfPlace hfin hα hdeg β hgen hy R = Q := by
  let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
    isCurveOver_mainCurve hfin hα hdeg β hgen hy
  obtain ⟨P_C, hPC⟩ := branches_nonempty (k := k) Q
  obtain ⟨R, rfl⟩ := exists_place_eq_placeOfMainCurve hfin hα hdeg β hgen hy P_C
  exact ⟨R, (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R).mp hPC⟩

theorem isUnibranch_mainPointOfPlace_iff (R : Place k F) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsUnibranch k (mainCurve hfin hα hdeg β hgen hy)
        (mainPointOfPlace hfin hα hdeg β hgen hy R) ↔
      ∀ R' : Place k F,
        mainPointOfPlace hfin hα hdeg β hgen hy R' =
          mainPointOfPlace hfin hα hdeg β hgen hy R → R' = R := by
  intro _
  rw [isUnibranch_iff_existsUnique]
  have hmem := (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy
    (mainPointOfPlace hfin hα hdeg β hgen hy R) R).mpr rfl
  refine ⟨fun ⟨_, _, hu⟩ R' hR' ↦ placeOfMainCurve_injective hfin hα hdeg β hgen hy
      ((hu _ ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy _ R').mpr hR')).trans
        (hu _ hmem).symm),
    fun huni ↦ ⟨_, hmem, fun P' hP' ↦ by
      obtain ⟨R', rfl⟩ := exists_place_eq_placeOfMainCurve hfin hα hdeg β hgen hy P'
      rw [huni R' ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy _ R').mp hP')]⟩⟩

theorem mem_localSubring_mainCurve_iff
    (Q : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy))
    (z : (mainCurve hfin hα hdeg β hgen hy).functionField) :
    z ∈ localSubring k (mainCurve hfin hα hdeg β hgen hy) Q ↔
      mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy z ∈
        stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
          (mainTuple hfin hα β y) 3 (Q : mainCurve hfin hα hdeg β hgen hy) := by
  rw [mem_localSubring_iff, mem_stalkSubalgebra_iff]
  change (∃ a, _) ↔ (∃ a, _ = imageCurveFunctionFieldEquiv _ _ _ _ _ _ _ z)
  rw [imageCurveFunctionFieldEquiv_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg _ ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, imageCurveFunctionFieldHom_injective _ _ _ _ _ ha⟩⟩

theorem mem_valueSemigroup_mainCurve_iff
    (Q : CodimensionOnePoint (mainCurve hfin hα hdeg β hgen hy)) (R : Place k F) (n : ℕ) :
    n ∈ valueSemigroup k (mainCurve hfin hα hdeg β hgen hy) Q
        (placeOfMainCurve hfin hα hdeg β hgen hy R) ↔
      ∃ z ∈ stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
          (mainTuple hfin hα β y) 3 (Q : mainCurve hfin hα hdeg β hgen hy),
        z ≠ 0 ∧ R.ord z = (n : ℤ) := by
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  rw [mem_valueSemigroup_iff]
  refine ⟨fun ⟨w, hw, hw0, hord⟩ ↦ ⟨eC w, (mem_localSubring_mainCurve_iff _ _ _ _ _ _ Q w).mp hw,
      by simpa using hw0, by
        rwa [placeOfMainCurve, Place.ord_map, AlgEquiv.symm_symm] at hord⟩,
    fun ⟨z, hz, hz0, hord⟩ ↦ ⟨eC.symm z,
      (mem_localSubring_mainCurve_iff _ _ _ _ _ _ Q _).mpr (by simpa [eC] using hz),
      by simpa using hz0, by
        rw [placeOfMainCurve, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
        exact hord⟩⟩

theorem ord_pos_iff_of_mainPointOfPlace_eq {R R' : Place k F}
    (hEq : mainPointOfPlace hfin hα hdeg β hgen hy R' = mainPointOfPlace hfin hα hdeg β hgen hy R)
    {z : F} (hz : z ∈ stalkSubalgebra
      (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
      (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
      (mainTuple hfin hα β y) 3
      (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy)) :
    0 < R.ord z ↔ 0 < R'.ord z := by
  let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
    isCurveOver_mainCurve hfin hα hdeg β hgen hy
  set Q := mainPointOfPlace hfin hα hdeg β hgen hy R
  have hzL : (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy).symm z ∈
      localSubring k (mainCurve hfin hα hdeg β hgen hy) Q :=
    (mem_localSubring_mainCurve_iff hfin hα hdeg β hgen hy Q _).mpr
      (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := ((mem_branches_iff Q (placeOfMainCurve hfin hα hdeg β hgen hy R)).mp
    ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R).mpr rfl)).2 _ hzL
  have h2' := ((mem_branches_iff Q (placeOfMainCurve hfin hα hdeg β hgen hy R')).mp
    ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R').mpr hEq)).2 _ hzL
  have hiff := h1.trans h2'.symm
  rw [placeOfMainCurve, placeOfMainCurve, Place.valuation_map, Place.valuation_map,
    AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at hiff
  by_cases hz0 : z = 0; · subst hz0; simp
  · rwa [R.valuation_lt_one_iff_ord_pos hz0, R'.valuation_lt_one_iff_ord_pos hz0] at hiff

theorem singularityDegree_eq_zero_of_stalkSubalgebra_eq_integers (R : Place k F)
    (heq : ∀ z : F,
      z ∈ stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3
        (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) ↔
      z ∈ R.integers) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    singularityDegree k (mainCurve hfin hα hdeg β hgen hy)
      (mainPointOfPlace hfin hα hdeg β hgen hy R) = 0 := by
  intro _
  set Q := mainPointOfPlace hfin hα hdeg β hgen hy R
  rw [singularityDegree_eq_zero_iff]
  refine le_antisymm (localSubring_le_integralClosureLocal Q) fun z hz ↦ ?_
  rw [mem_localSubring_mainCurve_iff, heq]
  have h1 := (mem_integralClosureLocal_iff_forall_branches Q z).mp hz _
    ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R).mpr rfl)
  rwa [placeOfMainCurve, Place.mem_integers_map_iff, AlgEquiv.symm_symm] at h1

theorem isNonSplitSingularity_of_stalkSubalgebra_eq_nonSplitNodeSubalgebra (R : Place k F)
    (huni : ∀ R' : Place k F,
      mainPointOfPlace hfin hα hdeg β hgen hy R' =
        mainPointOfPlace hfin hα hdeg β hgen hy R → R' = R)
    (hRdeg : R.degree = 2)
    (heq : stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3
        (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) =
      nonSplitNodeSubalgebra R) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsNonSplitSingularity k (mainCurve hfin hα hdeg β hgen hy)
      (mainPointOfPlace hfin hα hdeg β hgen hy R) := by
  intro _
  set C := mainCurve hfin hα hdeg β hgen hy; set Q := mainPointOfPlace hfin hα hdeg β hgen hy R
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  have hmemR := (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R).mpr rfl
  have huni_Q : IsUnibranch k C Q :=
    (isUnibranch_mainPointOfPlace_iff hfin hα hdeg β hgen hy R).mpr huni
  have hbr : branches k C Q = {placeOfMainCurve hfin hα hdeg β hgen hy R} := Set.Subset.antisymm
    (fun P' hP' ↦ by
      obtain ⟨R', rfl⟩ := exists_place_eq_placeOfMainCurve hfin hα hdeg β hgen hy P'
      rw [huni R' ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q R').mp hP')]; rfl)
    (Set.singleton_subset_iff.mpr hmemR)
  have hloc : ∀ z : C.functionField, z ∈ localSubring k C Q ↔ eC z ∈ nonSplitNodeSubalgebra R :=
    fun z ↦ by rw [mem_localSubring_mainCurve_iff, heq]
  have hic : ∀ z : C.functionField, z ∈ integralClosureLocal k C Q ↔ eC z ∈ R.integers := fun z ↦ by
    rw [mem_integralClosureLocal_iff_forall_branches, hbr]
    simp only [Set.mem_singleton_iff, forall_eq, placeOfMainCurve, Place.mem_integers_map_iff,
      AlgEquiv.symm_symm]; rfl
  have hrat : IsRationalPoint k C Q := by
    rw [isRationalPoint_iff, pointDegree_def, Scheme.residueDegree_over_eq_finrank]
    have hsurj : Function.Surjective (Algebra.ofId k (C.residueField (Q : C))) := fun y' ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := C.presheaf.stalk (Q : C)) y'
      obtain ⟨c, hc⟩ := (mem_nonSplitNodeSubalgebra_iff_exists_const R _).mp
        ((hloc _).mp ((mem_localSubring_iff Q _).mpr ⟨a, rfl⟩))
      refine ⟨c, ?_⟩
      change algebraMap k (C.residueField (Q : C)) c = IsLocalRing.residue _ a
      have htower : algebraMap k (C.residueField (Q : C)) c =
          IsLocalRing.residue (C.presheaf.stalk (Q : C))
            (algebraMap k (C.presheaf.stalk (Q : C)) c) :=
        IsScalarTower.algebraMap_apply k (C.presheaf.stalk (Q : C)) (C.residueField (Q : C)) c
      rw [htower]
      change IsLocalRing.residue (C.presheaf.stalk (Q : C))
        (algebraMap k (C.presheaf.stalk (Q : C)) c) = IsLocalRing.residue _ a
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hunit_loc : IsUnit (⟨algebraMap (C.presheaf.stalk (Q : C)) C.functionField
          (algebraMap k _ c - a), (mem_localSubring_iff Q _).mpr ⟨_, rfl⟩⟩ :
          localSubring k C Q) := by
        have h : IsUnit (stalkEquivLocalSubring k C Q (algebraMap k _ c - a)) :=
          hu.map (stalkEquivLocalSubring k C Q).toRingHom
        rwa [show stalkEquivLocalSubring k C Q (algebraMap k _ c - a) = ⟨_, _⟩ from
          Subtype.ext (coe_stalkEquivLocalSubring (X := C) Q _)] at h
      have hlt : R.valuation (eC (algebraMap (C.presheaf.stalk (Q : C)) C.functionField
          (algebraMap k _ c - a))) < 1 := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply k (C.presheaf.stalk (Q : C)) C.functionField,
          map_sub, AlgEquiv.commutes, ← neg_sub, Valuation.map_neg]
        rcases hc with h0 | hpos
        · rw [h0, map_zero]; exact zero_lt_one
        · exact (R.valuation_lt_one_iff_ord_pos
            (fun h0 ↦ by rw [h0, R.ord_zero] at hpos; omega)).mpr hpos
      have hdom := ((mem_branches_iff Q _).mp hmemR).2
        (algebraMap (C.presheaf.stalk (Q : C)) C.functionField (algebraMap k _ c - a))
        ((mem_localSubring_iff Q _).mpr ⟨algebraMap k _ c - a, rfl⟩)
      rw [placeOfMainCurve, Place.valuation_map, AlgEquiv.symm_symm] at hdom
      exact hdom.mp hlt hunit_loc
    exact (AlgEquiv.ofBijective (Algebra.ofId k _)
      ⟨RingHom.injective (Algebra.ofId k _).toRingHom, hsurj⟩).symm.toLinearEquiv.finrank_eq.trans
      (Module.finrank_self k)
  have hδ : singularityDegree k C Q = 1 := by
    let eIC : (integralClosureLocal k C Q).toSubmodule ≃ₗ[k] R.integers :=
      { toFun := fun z ↦ ⟨eC z.1, (hic z.1).mp z.2⟩
        invFun := fun w ↦ ⟨eC.symm w.1, (hic _).mpr (by simp [w.2])⟩
        left_inv := fun _ ↦ Subtype.ext (eC.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (eC.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eC _ _)
        map_smul' := fun c z ↦ Subtype.ext (by
          dsimp only [RingHom.id_apply]; rw [SetLike.val_smul, map_smul, Algebra.smul_def,
            Algebra.smul_def]; rfl) }
    let resLin := (IsScalarTower.toAlgHom k R.integers R.ResidueField).toLinearMap
    let W : Submodule k R.integers :=
      (LinearMap.range (Algebra.linearMap k R.ResidueField)).comap resLin
    let heqv := Submodule.Quotient.equiv
      ((localSubring k C Q).toSubmodule.comap (integralClosureLocal k C Q).toSubmodule.subtype) W
      eIC (Submodule.ext fun w ↦ by
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
        refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ⟨eIC.symm w, ?_, eIC.apply_symm_apply w⟩⟩
        · obtain ⟨_, c, hc⟩ := (mem_nonSplitNodeSubalgebra_iff R (w : F)).mp
            ((congrArg Subtype.val hzw).symm ▸ (hloc z.1).mp hz)
          exact ⟨c, hc⟩
        · rw [hloc]; change eC (eC.symm w.1) ∈ nonSplitNodeSubalgebra R
          rw [AlgEquiv.apply_symm_apply]
          exact (mem_nonSplitNodeSubalgebra_iff R w.1).mpr ⟨w.2, hw⟩)
    rw [singularityDegree_def, heqv.finrank_eq]
    have : Module.Finite k R.ResidueField :=
      R.finiteDimensional_residueField
        (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    let ψ := (LinearMap.range (Algebra.linearMap k R.ResidueField)).mkQ.comp resLin
    have hker : LinearMap.ker ψ = W := by
      ext w; simp [ψ, W, resLin, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    have hqeq := (Submodule.quotEquivOfEq W _ hker.symm).trans
      (ψ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp
        IsLocalRing.residue_surjective))
    have hadd := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (Algebra.linearMap k R.ResidueField))
    have hrg1 : Module.finrank k (LinearMap.range (Algebra.linearMap k R.ResidueField)) = 1 := by
      rw [LinearMap.finrank_range_of_inj
        (RingHom.injective (Algebra.ofId k R.ResidueField).toRingHom), Module.finrank_self]
    rw [← hqeq.finrank_eq, ← R.degree_eq_finrank, hRdeg, hrg1] at hadd; omega
  exact (isNonSplitSingularity_iff Q).mpr ⟨hrat, hδ, huni_Q, fun B hB ↦ by
    rw [hbr, Set.mem_singleton_iff] at hB; rw [hB, placeOfMainCurve, Place.degree_map, hRdeg]⟩

/-- A place `R` maps into the affine chart `{S ≠ 0}` if and only if `R ≠ P_∞`. -/
theorem mainPointOfPlace_mem_chartOpen3_iff (R : Place k F) :
    (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) ∈
        chartOpenOnImageCurve
          (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
          (mainTuple hfin hα β y) 3 3 ↔
      R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  constructor
  · intro hmem hEq; subst hEq
    have hu_int := chartSubalgebra_le_integers_of_mem_chartOpen
      (isFunctionField_of_oddModel hodd hgen hy) (coordX_ne_zero (k := k) (F := F))
      (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y)
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
      hmem rfl (div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 0)
    rw [show (3 : Fin 4).succAbove 0 = 0 by decide, mainTuple_zero, mainTuple_three, div_one,
      Place.mem_integers_iff_ord_nonneg, ord_placeInfty_u hfin hα hdeg hgen hy] at hu_int; omega
  · intro hne
    rw [chartOpenOnImageCurve_def]
    change mainCurveι hfin hα hdeg β hgen hy (toMainCurve hfin hα hdeg β hgen hy _) ∈
      projectiveSpaceBasicOpen k 3 3
    rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
    refine projMorphismOfTuple_mem_basicOpen _ _ _ _ (mainTuple_three_ne_zero hfin hα β y)
      (mainTuple_three_ne_zero hfin hα β y) R fun j ↦ ?_
    rw [mainTuple_three, div_one]; fin_cases j
    · exact polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hne (minpoly k α)
    · exact mul_mem (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hne)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hne (minpoly k α))
    · change shiftedY hfin hα β y ∈ R.integers; rw [shiftedY_def]
      exact sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hne)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hne (interpPoly hfin hα β))
    · exact one_mem R.integers
/-- `P_∞` is the unique place of `F / k` mapping to `Q_∞ = Φ(P_∞)`. -/
theorem mainPointOfPlace_eq_pointQInfty_iff (R : Place k F) :
    mainPointOfPlace hfin hα hdeg β hgen hy R = pointQInfty hfin hα hdeg β hgen hy ↔
      R = placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy R).mpr hne
  rw [h] at h1; exact (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy _).mp h1 rfl
omit [IsScalarTower k (RatFunc k) F] in
theorem u_w_t_mem_chartSubalgebra3 :
    polyToF k F (minpoly k α) ∈ chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 ∧
      coordX k F * polyToF k F (minpoly k α) ∈ chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 ∧
      shiftedY hfin hα β y ∈ chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 :=
  ⟨by simpa [show (3 : Fin 4).succAbove 0 = 0 by decide, mainTuple_zero, mainTuple_three] using
      div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 0,
    by simpa [show (3 : Fin 4).succAbove 1 = 1 by decide, mainTuple_one, mainTuple_three] using
      div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 1,
    by simpa [show (3 : Fin 4).succAbove 2 = 2 by decide, mainTuple_two, mainTuple_three] using
      div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 2⟩

theorem mem_stalkSubalgebra_of_chartSubalgebra {i : Fin 4}
    (hsi : mainTuple hfin hα β y i ≠ 0) {R : Place k F}
    (hmem : (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) ∈
      chartOpenOnImageCurve
        (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3 i)
    {a : F} (ha : a ∈ chartSubalgebra (k := k) (mainTuple hfin hα β y) i) :
    a ∈ stalkSubalgebra
      (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
      (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
      (mainTuple hfin hα β y) 3
      (mainPointOfPlace hfin hα hdeg β hgen hy R : mainCurve hfin hα hdeg β hgen hy) :=
  (mem_stalkSubalgebra_iff_exists_div _ _ _ _ (mainTuple_three_ne_zero hfin hα β y) hsi hmem rfl
    a).mpr ⟨a, ha, 1, one_mem _, one_ne_zero, Place.ord_one R, (div_one a).symm⟩
omit [Finite k] [Algebra k F] [IsScalarTower k (RatFunc k) F] in
include hdeg hgen hy in
private theorem isGalois_ratFunc_oddModel (h2 : (2 : k) ≠ 0) : IsGalois (RatFunc k) F := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have : Algebra.IsSeparable (RatFunc k) F := isSeparable_of_oddModel hodd hgen hy h2
  let q : (RatFunc k)[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (RatFunc k) f)
  have hq_map : q.map (algebraMap (RatFunc k) F) =
      (Polynomial.X - Polynomial.C y) * (Polynomial.X + Polynomial.C y) := by
    simp only [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hy,
      map_pow]; ring
  have : Polynomial.IsSplittingField (RatFunc k) F q := ⟨by
    rw [hq_map, show Polynomial.X + Polynomial.C y = Polynomial.X - Polynomial.C (-y) by simp]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_sub_C _), by
    have hy_mem : y ∈ Algebra.adjoin (RatFunc k) (q.rootSet F) :=
      Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne (fun h0 ↦ by
        have := congrArg (fun r : (RatFunc k)[X] ↦ r.coeff 2) h0; simp [q] at this)).mpr
        (by simp [q, hy]))
    have htop : (Algebra.adjoin (RatFunc k) {y} : Subalgebra (RatFunc k) F) = ⊤ := by
      have halg : IsAlgebraic (RatFunc k) y := ⟨q, fun h0 ↦ by
        have := congrArg (fun r : (RatFunc k)[X] ↦ r.coeff 2) h0; simp [q] at this, by simp [q, hy]⟩
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hgen]; rfl
    exact top_unique (htop ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy_mem))⟩
  have : Normal (RatFunc k) F := Normal.of_isSplittingField q; exact ⟨⟩
/-- At every affine place `R ≠ P_∞` where `u = φ(x)` does not vanish (`R.ord u = 0`), `Φ` is
injective on `R` and `mainCurve` is smooth at `Φ(R)` (`δ_{Φ(R)} = 0`). -/
theorem affine_fiber_unique_and_smooth (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (R : Place k F)
    (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (hRu : R.ord (polyToF k F (minpoly k α)) = 0) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    (∀ R' : Place k F,
      mainPointOfPlace hfin hα hdeg β hgen hy R' =
        mainPointOfPlace hfin hα hdeg β hgen hy R → R' = R) ∧
      singularityDegree k (mainCurve hfin hα hdeg β hgen hy)
        (mainPointOfPlace hfin hα hdeg β hgen hy R) = 0 := by
  classical
  intro _
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have : IsGalois (RatFunc k) F := isGalois_ratFunc_oddModel hdeg hgen hy h2
  set Q := mainPointOfPlace hfin hα hdeg β hgen hy R
  set S := stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3
    (Q : mainCurve hfin hα hdeg β hgen hy)
  have hQ3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy R).mpr hRinf
  obtain ⟨hu_ch, hw_ch, ht_ch⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  have hxS : coordX k F ∈ S := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y) hQ3 rfl _).mpr
    ⟨_, hw_ch, _, hu_ch, polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero, hRu,
      (mul_div_cancel_right₀ _ (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)).symm⟩
  have hpolyS : ∀ p : k[X], polyToF k F p ∈ S := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [polyToF_apply, Polynomial.aeval_monomial]
      exact mul_mem (S.algebraMap_mem a) (pow_mem hxS n)
  have hyS : y ∈ S := (show shiftedY hfin hα β y + polyToF k F (interpPoly hfin hα β) = y by
    rw [shiftedY_def]; ring) ▸ add_mem
      (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
        (mainTuple_three_ne_zero hfin hα β y) hQ3 ht_ch) (hpolyS (interpPoly hfin hα β))
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (R.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hRq⟩
  · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy R hinf) hRinf
  have hf_ne0 : f ≠ 0 := fun hf0 ↦ by subst hf0; simp at hdeg
  let ψkX : k[X] →ₐ[k] R.ResidueField :=
    (IsScalarTower.toAlgHom k R.integers R.ResidueField).comp
      (Polynomial.aeval ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy hRinf⟩)
  have hψ_apply (p : k[X]) : ψkX p = IsLocalRing.residue R.integers
      ⟨polyToF k F p, polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf p⟩ := by
    change IsLocalRing.residue R.integers _ = _
    congr 1; exact Subtype.ext ((Place.coe_aeval_integers _ _ _).trans (polyToF_apply p).symm)
  have hker_ψ : RingHom.ker ψkX.toRingHom = Ideal.span {q} := by
    ext p; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_apply,
      Ideal.mem_span_singleton]
    by_cases hp0 : p = 0
    · subst hp0
      rw [show (⟨polyToF k F 0, _⟩ : R.integers) = 0 from Subtype.ext (map_zero _), map_zero]; simp
    rw [R.residue_eq_zero_iff_ord_pos (polyToF_ne_zero hp0)]
    change 0 < R.ord (polyToF k F p) ↔ q ∣ p
    rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hRq]
    have hepos : 0 < Place.ramificationIdx (RatFunc k) R := Place.ramificationIdx_pos _ R
    have hfinm := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hp0
    rw [show 0 < (Place.ramificationIdx (RatFunc k) R : ℤ) * (multiplicity q p : ℤ) ↔
        1 ≤ multiplicity q p from ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
      ← hfinm.pow_dvd_iff_le_multiplicity, pow_one]
  have hfin_range : Module.finrank k ψkX.range = q.natDegree := by
    have hker_rr : RingHom.ker ψkX.rangeRestrict = Ideal.span {q} := by
      ext p; simp [RingHom.mem_ker, Subtype.ext_iff, ← hker_ψ]
    have heqv := (Ideal.quotientEquivAlgOfEq k hker_rr.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := ψkX.rangeRestrict) fun ⟨_, p, hp⟩ ↦
        ⟨p, Subtype.ext hp⟩)
    rw [← heqv.toLinearEquiv.finrank_eq,
      (Place.adicOfIrreducibleResidueFieldEquiv hq).toLinearEquiv.finrank_eq,
      ← Place.degree_eq_finrank, Place.degree_adicOfIrreducible]
  have hy_sub_ne (p : k[X]) : y - polyToF k F p ≠ 0 := fun h0 ↦ by
    have htop_bot : (RatFunc k)⟮y⟯ ≤ ⊥ := IntermediateField.adjoin_simple_le_iff.mpr
      (by rw [sub_eq_zero.mp h0, polyToF_eq_algebraMap]; exact IntermediateField.algebraMap_mem _ _)
    rw [hgen] at htop_bot
    have h1 := IntermediateField.finrank_eq_one_iff.mpr (le_antisymm htop_bot bot_le)
    rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at h1; omega
  have hnot_both_pos (p : k[X]) (he1 : Place.ramificationIdx (RatFunc k) R = 1)
      (hsub : 0 < R.ord (y - polyToF k F p)) (hadd : 0 < R.ord (y + polyToF k F p)) : False := by
    have hsum_y : (y + polyToF k F p) + (y - polyToF k F p) = algebraMap k F 2 * y := by
      rw [map_ofNat]; ring
    have hmin := R.min_ord_le_ord_add (hsum_y ▸ mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      (y_ne_zero_of_oddModel hodd hy))
    rw [hsum_y, R.ord_mul ((_root_.map_ne_zero _).mpr h2) (y_ne_zero_of_oddModel hodd hy),
      R.ord_algebraMap, zero_add] at hmin
    have hsq : 2 ≤ R.ord (y ^ 2) := by rw [Place.ord_pow]; omega
    rw [hy, Place.ord_algebraMap_eq_of_restrict_eq hq hRq, he1, Nat.cast_one, one_mul] at hsq
    have hfinf := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hf_ne0
    exact hq.not_isUnit (hf q (sq q ▸ (hfinf.pow_dvd_iff_le_multiplicity (k := 2)).mpr (by omega)))
  have hsurj_of_rel1 (hrel : Place.relativeDegree k (RatFunc k) R = 1) :
      ∀ w : R.ResidueField, ∃ p : k[X], ψkX p = w := fun w ↦ by
    have : Module.Finite k R.ResidueField := R.finiteDimensional_residueField hF
    have hdimR : Module.finrank k R.ResidueField = q.natDegree := by
      rw [← Place.degree_eq_finrank,
        Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k),
        hRq, Place.degree_adicOfIrreducible, hrel, mul_one]
    have htop : ψkX.range.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hfin_range.trans hdimR.symm)
    exact (htop.symm ▸ Submodule.mem_top : w ∈ ψkX.range.toSubmodule)
  have hfin_qq := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hq.ne_zero
  have huni : ∀ R' : Place k F, mainPointOfPlace hfin hα hdeg β hgen hy R' = Q → R' = R := by
    intro R' hR'
    have hR'inf : R' ≠ placeInfty hodd hgen hy :=
      (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy R').mp (hR' ▸ hQ3)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (R'.restrict k (RatFunc k)) with
      hinf' | ⟨q', hq', hR'q'⟩
    · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy R' hinf') hR'inf
    have hq_pos : 0 < R'.ord (polyToF k F q) :=
      (ord_pos_iff_of_mainPointOfPlace_eq hfin hα hdeg β hgen hy hR' (hpolyS q)).mp (by
        rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hRq,
          multiplicity_self hfin_qq]; have := Place.ramificationIdx_pos (RatFunc k) R; omega)
    have hq'q : q' ∣ q := by
      rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq' hR'q'] at hq_pos
      by_contra hndvd; rw [multiplicity_eq_zero_of_not_dvd hndvd] at hq_pos; simp at hq_pos
    have hR'q : R'.restrict k (RatFunc k) = Place.adicOfIrreducible hq := by
      rw [hR'q', Place.adicOfIrreducible_eq_adicOfIrreducible_iff]; rcases hq'q with ⟨r, hr⟩
      exact ⟨((hq.isUnit_or_isUnit hr).resolve_left hq'.not_isUnit).unit, hr.symm⟩
    by_contra hne
    have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
      (Place.adicOfIrreducible hq) {R, R'} fun Q' hQ' ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ'
        rcases hQ' with rfl | rfl <;> assumption
    rw [Finset.sum_pair (Ne.symm hne), finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum
    have h1 := Place.ramificationIdx_pos (RatFunc k) R
    have h2' := Place.one_le_relativeDegree k (RatFunc k) R
    have h3 := Place.ramificationIdx_pos (RatFunc k) R'
    have h4 := Place.one_le_relativeDegree k (RatFunc k) R'
    have heR : Place.ramificationIdx (RatFunc k) R = 1 := by nlinarith
    obtain ⟨p, hp⟩ := hsurj_of_rel1 (by nlinarith)
      (IsLocalRing.residue R.integers ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf⟩)
    have hsub_pos : 0 < R.ord (y - polyToF k F p) :=
      (R.residue_eq_zero_iff_ord_pos (f := ⟨y - polyToF k F p, sub_mem
        (y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf)
        (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf p)⟩) (hy_sub_ne p)).mp (by
          rw [show (⟨y - polyToF k F p, _⟩ : R.integers) =
              ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf⟩ -
                ⟨polyToF k F p, polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf p⟩ from
            Subtype.ext rfl, map_sub, ← hψ_apply p, hp, sub_self])
    have hsub_pos' := (ord_pos_iff_of_mainPointOfPlace_eq hfin hα hdeg β hgen hy hR'
      (sub_mem hyS (hpolyS p))).mp hsub_pos
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq (hRq.trans hR'q.symm)
    have hσy : σ y = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hy, σ.commutes])).resolve_left fun heq ↦ hne (by
        have hσ1 : σ = 1 := AlgEquiv.ext fun z ↦ by
          let E : IntermediateField (RatFunc k) F :=
            { carrier := {w | σ w = w}, one_mem' := map_one σ, zero_mem' := map_zero σ
              mul_mem' := fun ha hb ↦ by change σ (_ * _) = _; rw [map_mul, ha, hb]
              add_mem' := fun ha hb ↦ by change σ (_ + _) = _; rw [map_add, ha, hb]
              inv_mem' := fun _ ha ↦ by change σ _⁻¹ = _; rw [map_inv₀, ha]
              algebraMap_mem' := fun r ↦ σ.commutes r }
          exact (IntermediateField.adjoin_simple_le_iff.mpr heq : (RatFunc k)⟮y⟯ ≤ E)
            (by rw [hgen]; trivial)
        rw [← hσ, hσ1, one_smul])
    have hadd_pos : 0 < R.ord (y + polyToF k F p) := by
      rwa [← hσ, show y - polyToF k F p = -(σ (y + polyToF k F p)) by
          rw [map_add, hσy, polyToF_eq_algebraMap, σ.commutes]; ring,
        Place.ord_neg, Place.ord_smul_apply] at hsub_pos'
    exact hnot_both_pos p heR hsub_pos hadd_pos
  refine ⟨huni, singularityDegree_eq_zero_of_stalkSubalgebra_eq_integers
    hfin hα hdeg β hgen hy R ?_⟩
  have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen) hQ3 rfl fun p' hp' ↦
    (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).injective (by
      rw [Equiv.apply_symm_apply]
      refine huni _ (Subtype.ext ?_)
      change toMainCurve hfin hα hdeg β hgen hy
        (((twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).symm
          (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F)) p') :
          CodimensionOnePoint (mainSmooth hdeg hgen hy)) : mainSmooth hdeg hgen hy) = (Q : _)
      rw [Equiv.symm_apply_apply]; exact hp')
  have hSP : ∀ r ∈ S, r ∈ R.integers := fun _ hr ↦ stalkSubalgebra_le_integers _ _ _ _ _ rfl hr
  have hef_le : Place.ramificationIdx (RatFunc k) R * Place.relativeDegree k (RatFunc k) R ≤ 2 := by
    have h1 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
      (Place.adicOfIrreducible hq) {R} (by simp [hRq])
    rwa [Finset.sum_singleton, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at h1
  have hepos := Place.ramificationIdx_pos (RatFunc k) R
  have hfpos := Place.one_le_relativeDegree k (RatFunc k) R
  have hunif : ∃ π ∈ S, R.ord π = 1 := by
    by_cases he1 : Place.ramificationIdx (RatFunc k) R = 1
    · exact ⟨polyToF k F q, hpolyS q, by
        rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hRq, he1,
          multiplicity_self hfin_qq]; norm_num⟩
    · have he2 : Place.ramificationIdx (RatFunc k) R = 2 := by
        have := Nat.le_mul_of_pos_right (Place.ramificationIdx (RatFunc k) R) hfpos; omega
      have : Algebra.IsSeparable (RatFunc k) F := isSeparable_of_oddModel hodd hgen hy h2
      have hqdvd : q ∣ f := by_contra fun hndvd ↦ by
        have := Place.ramificationIdx_eq_one_of_restrict_eq h2 hf hgen hy hq hndvd hRq; omega
      have hfinf := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hf_ne0
      have hmul1 : multiplicity q f = 1 := by
        have : 1 ≤ multiplicity q f := hfinf.pow_dvd_iff_le_multiplicity.mp (by simpa using hqdvd)
        have : ¬ 2 ≤ multiplicity q f := fun hle ↦
          hq.not_isUnit (hf q (sq q ▸ hfinf.pow_dvd_iff_le_multiplicity.mpr hle))
        omega
      refine ⟨y, hyS, ?_⟩
      have hsq := congrArg R.ord hy
      rw [Place.ord_pow, Place.ord_algebraMap_eq_of_restrict_eq hq hRq, he2, hmul1] at hsq; omega
  have hres_surj : ∀ w : R.ResidueField,
      ∃ r, ∃ hr : r ∈ S, IsLocalRing.residue R.integers ⟨r, hSP r hr⟩ = w := by
    by_cases hf1 : Place.relativeDegree k (RatFunc k) R = 1
    · intro w; obtain ⟨p, rfl⟩ := hsurj_of_rel1 hf1 w
      exact ⟨polyToF k F p, hpolyS p, (hψ_apply p).symm⟩
    · have hf2 : Place.relativeDegree k (RatFunc k) R = 2 := by
        have := Nat.le_mul_of_pos_left (Place.relativeDegree k (RatFunc k) R) hepos; omega
      have he1 : Place.ramificationIdx (RatFunc k) R = 1 := by nlinarith
      let mkP (p : k[X]) : R.integers :=
        ⟨polyToF k F p, polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hRinf p⟩
      let yI : R.integers := ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hRinf⟩
      let ybar : R.ResidueField := IsLocalRing.residue R.integers yI
      have hybar_not : ybar ∉ ψkX.range := by
        rintro ⟨p, hp⟩
        have hpos_sub : 0 < R.ord (y - polyToF k F p) :=
          (R.residue_eq_zero_iff_ord_pos (f := yI - mkP p) (hy_sub_ne p)).mp (by
            rw [map_sub, ← hψ_apply p]; exact sub_eq_zero.mpr hp.symm)
        have hconj_ne : conjugatePlace hodd hgen hy R ≠ R := fun hEq ↦ by
          have := congrArg (fun P' : Place k F ↦ P'.ord (y - polyToF k F p)) hEq
          rw [ord_conjugatePlace, map_sub, hyperellipticInvolution_y,
            hyperellipticInvolution_aeval_poly,
            show -y - polyToF k F p = -(y + polyToF k F p) by ring, Place.ord_neg] at this
          exact hnot_both_pos p he1 hpos_sub (by omega)
        have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
          (Place.adicOfIrreducible hq) {R, conjugatePlace hodd hgen hy R} fun Q' hQ' ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hQ'
            rcases hQ' with rfl | rfl; exacts [hRq, by rw [restrict_conjugatePlace, hRq]]
        rw [Finset.sum_pair hconj_ne.symm, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy,
          hf2, he1] at hsum
        have := Place.ramificationIdx_pos (RatFunc k) (conjugatePlace hodd hgen hy R)
        have := Place.one_le_relativeDegree k (RatFunc k) (conjugatePlace hodd hgen hy R); nlinarith
      let M : Submodule k R.ResidueField :=
        ψkX.range.toSubmodule ⊔ ψkX.range.toSubmodule.map (LinearMap.mulRight k ybar)
      have hdisj : Disjoint ψkX.range.toSubmodule
          (ψkX.range.toSubmodule.map (LinearMap.mulRight k ybar)) := by
        rw [Submodule.disjoint_def]; rintro w hw1 ⟨a, ha, hwa⟩
        change a * ybar = w at hwa; by_cases ha0 : a = 0; · simp [← hwa, ha0]
        exfalso; apply hybar_not
        have : Ideal.IsMaximal (Ideal.span {q}) := PrincipalIdealRing.isMaximal_of_irreducible hq
        have hker_rr : RingHom.ker ψkX.rangeRestrict = Ideal.span {q} := by
          ext p; simp [RingHom.mem_ker, Subtype.ext_iff, ← hker_ψ]
        let e := (Ideal.quotientEquivAlgOfEq k hker_rr.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := ψkX.rangeRestrict) fun ⟨_, p, hp⟩ ↦
            ⟨p, Subtype.ext hp⟩)
        obtain ⟨ainv, hainv⟩ := (e.symm.toRingEquiv.toMulEquiv.isField
          (Ideal.Quotient.field (Ideal.span {q})).toIsField).mul_inv_cancel
          (show (⟨a, ha⟩ : ψkX.range) ≠ 0 from fun h ↦ ha0 (congrArg Subtype.val h))
        have ha_inv : ainv.1 * a = 1 := by simpa [mul_comm] using congrArg Subtype.val hainv
        exact (show ybar = ainv.1 * w by rw [← hwa, ← mul_assoc, ha_inv, one_mul]) ▸
          mul_mem ainv.2 hw1
      have hfin_map : Module.finrank k
          (ψkX.range.toSubmodule.map (LinearMap.mulRight k ybar)) = q.natDegree := by
        have hinj : Function.Injective (LinearMap.mulRight k ybar) := fun _ _ h ↦
          mul_right_cancel₀ (fun h0 ↦ hybar_not (by rw [h0]; exact zero_mem _)) h
        have hrg : LinearMap.range ((LinearMap.mulRight k ybar).comp
            ψkX.range.toSubmodule.subtype) =
            ψkX.range.toSubmodule.map (LinearMap.mulRight k ybar) := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        rw [← hrg, LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hinj h)]
        exact hfin_range
      have : Module.Finite k R.ResidueField := R.finiteDimensional_residueField hF
      have hdimR : Module.finrank k R.ResidueField = 2 * q.natDegree := by
        rw [← Place.degree_eq_finrank, Place.degree_eq_degree_restrict_mul_relativeDegree k
          (RatFunc k), hRq, Place.degree_adicOfIrreducible, hf2]; ring
      have hMtop : M = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq ψkX.range.toSubmodule
          (ψkX.range.toSubmodule.map (LinearMap.mulRight k ybar))
        rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_map] at hadd
        change Module.finrank k ψkX.range.toSubmodule = q.natDegree at hfin_range
        dsimp only [M]; rw [hdimR]; omega)
      intro w
      obtain ⟨_, ⟨p₁, rfl⟩, _, ⟨_, ⟨p₂, rfl⟩, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.mp (hMtop.symm ▸ Submodule.mem_top : w ∈ M)
      refine ⟨polyToF k F p₁ + polyToF k F p₂ * y,
        add_mem (hpolyS p₁) (mul_mem (hpolyS p₂) hyS), ?_⟩
      rw [show (⟨polyToF k F p₁ + polyToF k F p₂ * y, _⟩ : R.integers) = mkP p₁ + mkP p₂ * yI from
        Subtype.ext rfl, map_add, map_mul, ← hψ_apply p₁, ← hψ_apply p₂]; rfl
  exact eq_integers_of_uniformizer_and_residue_surj R S hSP hcond hres_surj hunif
end MainCurveAnalysis
attribute [nolint defsWithUnderscore] stohrTuple homogenizedQuotient mainTuple projectionMatrixM
  mainSmooth mainMorphism mainCurve toMainCurve mainCurveι mainCurveFunctionFieldEquiv
  mainSmoothIsoNormalization mainPointOfPlace placeOfMainCurve pointQ pointQConj pointQInfty
end Papers.arxiv_2609_22557
