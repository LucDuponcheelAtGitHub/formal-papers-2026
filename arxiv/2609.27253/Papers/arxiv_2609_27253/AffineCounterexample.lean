module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_27253.Examples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Type `Ã₂` Counterexample to Dyer's Conjecture

Working entirely under standard Lean axioms, this module develops shared geometric-representation
and reachability helpers for `affineA2System` and formalizes the counterexample showing that
Dyer's Bruhat-preclosure join conjecture fails in affine type `Ã₂`:

1. **Affine `Ã₂` coordinate and reachability API**: defines `affineA2Vec`, explicit formulas for
   the geometric action of simple reflections (`affineA2_geom_s0`, `affineA2_geom_s1`,
   `affineA2_geom_s2`), the braid identity `affineA2_braid`, and coordinate-sign criteria
   (`affineA2_reachableStep_of_coord_pos`, `affineA2_no_outgoing_step_of_coord_neg`,
   `affineA2_step_mul_simple`, `affineA2_posRoot_α02`).
2. **Counterexample and disproof of Dyer's conjecture**: for `E = I(s₂ * s₁)`, `F = I(s₀)`, and
   `C = E ∪ F = {α₀, α₂, α₁ + α₂}`, establishes `α₀ + α₂, α₁ + α₂ ∈ bruhatPreclosure cs C`,
   proves `γ = α₀ + α₁ + 2 • α₂ ∉ bruhatPreclosure cs C` by backward closure of the
   seven-vertex decreasing-path set from `t_γ = s₂ * s₀ * s₁ * s₀ * s₂`, and concludes
   `¬ DyerBruhatPreclosureJoinConjecture affineA2System`.

## Main declarations

* `Papers.arxiv_2609_27253.affineA2Vec`, `Papers.arxiv_2609_27253.affineA2Vec_def`,
  `Papers.arxiv_2609_27253.affineA2Vec_apply_zero`,
  `Papers.arxiv_2609_27253.affineA2Vec_apply_one`,
  `Papers.arxiv_2609_27253.affineA2Vec_apply_two`,
  `Papers.arxiv_2609_27253.single_zero_eq_affineA2Vec`,
  `Papers.arxiv_2609_27253.single_one_eq_affineA2Vec`,
  `Papers.arxiv_2609_27253.single_two_eq_affineA2Vec`,
  `Papers.arxiv_2609_27253.affineA2Vec_add`,
  `Papers.arxiv_2609_27253.affineA2Vec_eq_iff`.
* `Papers.arxiv_2609_27253.affineA2_geom_s0`, `Papers.arxiv_2609_27253.affineA2_geom_s1`,
  `Papers.arxiv_2609_27253.affineA2_geom_s2`, `Papers.arxiv_2609_27253.affineA2_geom_one`,
  `Papers.arxiv_2609_27253.affineA2_geom_mul`, `Papers.arxiv_2609_27253.affineA2_braid`.
* `Papers.arxiv_2609_27253.affineA2_reachableStep_of_coord_pos`,
  `Papers.arxiv_2609_27253.affineA2_no_outgoing_step_of_coord_neg`,
  `Papers.arxiv_2609_27253.affineA2_step_mul_simple`,
  `Papers.arxiv_2609_27253.affineA2_rootInversions_simple`,
  `Papers.arxiv_2609_27253.affineA2_posRoot_α02`.
* `Papers.arxiv_2609_27253.example_affineA2_counterexample`,
  `Papers.arxiv_2609_27253.not_dyerBruhatPreclosureJoinConjecture_affineA2`.

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Section 1, Conjecture 1.1:
  `not_dyerBruhatPreclosureJoinConjecture_affineA2`.
* Section 1, Example 1.4 and Figure 1: `example_affineA2_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-! ### Geometric representation and reachability helpers in type `Ã₂` -/

section AffineA2Helpers

/-- Coordinate vector `a • α₀ + b • α₁ + c • α₂` in the geometric root space `Fin 3 →₀ ℝ` of
affine type `Ã₂`. -/
noncomputable def affineA2Vec (a b c : ℝ) : Fin 3 →₀ ℝ :=
  a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1

/-- Definitional unfolding of `affineA2Vec`. -/
theorem affineA2Vec_def :
    affineA2Vec = fun a b c ↦
      a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1 := (rfl)

/-- Zeroth coordinate of `affineA2Vec a b c`. -/
@[simp]
theorem affineA2Vec_apply_zero (a b c : ℝ) : affineA2Vec a b c 0 = a := by
  simp [affineA2Vec]

/-- First coordinate of `affineA2Vec a b c`. -/
@[simp]
theorem affineA2Vec_apply_one (a b c : ℝ) : affineA2Vec a b c 1 = b := by
  simp [affineA2Vec]

/-- Second coordinate of `affineA2Vec a b c`. -/
@[simp]
theorem affineA2Vec_apply_two (a b c : ℝ) : affineA2Vec a b c 2 = c := by
  simp [affineA2Vec]

/-- Coordinate representation of the simple root `α₀`. -/
theorem single_zero_eq_affineA2Vec :
    Finsupp.single (0 : Fin 3) (1 : ℝ) = affineA2Vec 1 0 0 := by
  simp [affineA2Vec]

/-- Coordinate representation of the simple root `α₁`. -/
theorem single_one_eq_affineA2Vec :
    Finsupp.single (1 : Fin 3) (1 : ℝ) = affineA2Vec 0 1 0 := by
  simp [affineA2Vec]

/-- Coordinate representation of the simple root `α₂`. -/
theorem single_two_eq_affineA2Vec :
    Finsupp.single (2 : Fin 3) (1 : ℝ) = affineA2Vec 0 0 1 := by
  simp [affineA2Vec]

/-- Coordinatewise addition for `affineA2Vec`. -/
theorem affineA2Vec_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    affineA2Vec a₁ b₁ c₁ + affineA2Vec a₂ b₂ c₂ =
      affineA2Vec (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext k
  fin_cases k <;> simp

/-- Equality criterion for `affineA2Vec` in terms of coordinates. -/
theorem affineA2Vec_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    affineA2Vec a₁ b₁ c₁ = affineA2Vec a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by rw [ha, hb, hc]⟩
  exact ⟨by simpa using congrArg (· 0) h,
    by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩

private lemma geomForm_single_vec_zero (a b c : ℝ) :
    affineA2Matrix.geometricForm (Finsupp.single 0 1) (affineA2Vec a b c) =
      a - (b + c) / 2 := by
  simp only [affineA2Vec, map_add, map_smul, smul_eq_mul,
    CoxeterMatrix.geometricForm_single_single, affineA2Matrix_apply,
    show ¬ ((0 : Fin 3) = 1) by decide, show ¬ ((0 : Fin 3) = 2) by decide, ite_true,
    ite_false, Nat.cast_one, Nat.cast_ofNat, div_one, Real.cos_pi, Real.cos_pi_div_three]
  ring

private lemma geomForm_single_vec_one (a b c : ℝ) :
    affineA2Matrix.geometricForm (Finsupp.single 1 1) (affineA2Vec a b c) =
      b - (a + c) / 2 := by
  simp only [affineA2Vec, map_add, map_smul, smul_eq_mul,
    CoxeterMatrix.geometricForm_single_single, affineA2Matrix_apply,
    show ¬ ((1 : Fin 3) = 0) by decide, show ¬ ((1 : Fin 3) = 2) by decide, ite_true,
    ite_false, Nat.cast_one, Nat.cast_ofNat, div_one, Real.cos_pi, Real.cos_pi_div_three]
  ring

private lemma geomForm_single_vec_two (a b c : ℝ) :
    affineA2Matrix.geometricForm (Finsupp.single 2 1) (affineA2Vec a b c) =
      c - (a + b) / 2 := by
  simp only [affineA2Vec, map_add, map_smul, smul_eq_mul,
    CoxeterMatrix.geometricForm_single_single, affineA2Matrix_apply,
    show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide, ite_true,
    ite_false, Nat.cast_one, Nat.cast_ofNat, div_one, Real.cos_pi, Real.cos_pi_div_three]
  ring

/-- Action of simple reflection `s₀` on `affineA2Vec a b c`. -/
theorem affineA2_geom_s0 (a b c : ℝ) :
    affineA2System.geometricRepresentation (affineA2System.simple 0) (affineA2Vec a b c) =
      affineA2Vec (b + c - a) b c := by
  rw [affineA2System.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
    geomForm_single_vec_zero]
  ext k
  fin_cases k
  · simp; ring
  · simp
  · simp

/-- Action of simple reflection `s₁` on `affineA2Vec a b c`. -/
theorem affineA2_geom_s1 (a b c : ℝ) :
    affineA2System.geometricRepresentation (affineA2System.simple 1) (affineA2Vec a b c) =
      affineA2Vec a (a + c - b) c := by
  rw [affineA2System.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
    geomForm_single_vec_one]
  ext k
  fin_cases k
  · simp
  · simp; ring
  · simp

/-- Action of simple reflection `s₂` on `affineA2Vec a b c`. -/
theorem affineA2_geom_s2 (a b c : ℝ) :
    affineA2System.geometricRepresentation (affineA2System.simple 2) (affineA2Vec a b c) =
      affineA2Vec a b (a + b - c) := by
  rw [affineA2System.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
    geomForm_single_vec_two]
  ext k
  fin_cases k
  · simp
  · simp
  · simp; ring

/-- Identity action in the geometric representation of `affineA2System`. -/
theorem affineA2_geom_one (x : Fin 3 →₀ ℝ) :
    affineA2System.geometricRepresentation 1 x = x := by
  rw [map_one, one_apply_eq_self]

/-- Multiplicative composition in the geometric representation of `affineA2System`. -/
theorem affineA2_geom_mul (u v : affineA2Matrix.Group) (x : Fin 3 →₀ ℝ) :
    affineA2System.geometricRepresentation (u * v) x =
      affineA2System.geometricRepresentation u (affineA2System.geometricRepresentation v x) := by
  rw [map_mul, mul_apply_eq_comp]

/-- Braid relation `s_i s_j s_i = s_j s_i s_j` for distinct simple reflections in
`affineA2System`. -/
theorem affineA2_braid {i j : Fin 3} (h : i ≠ j) :
    affineA2System.simple i * affineA2System.simple j * affineA2System.simple i =
      affineA2System.simple j * affineA2System.simple i * affineA2System.simple j :=
  braid_of_matrix_eq_three affineA2System (affineA2Matrix_apply_of_ne h)

private lemma mem_posGeometricRoots_of_coord_pos {v : Fin 3 →₀ ℝ}
    (hv : v ∈ affineA2System.geometricRoots) {k : Fin 3} (hk : 0 < v k) :
    v ∈ affineA2System.posGeometricRoots := by
  rcases affineA2System.pos_or_neg_of_mem_geometricRoots hv with hpos | hneg
  · exact affineA2System.mem_posGeometricRoots.mpr ⟨hv, hpos⟩
  · exfalso
    have hle : v k ≤ (0 : Fin 3 →₀ ℝ) k := (Finsupp.le_def.mp hneg.le) k
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hle
    linarith

private lemma mem_negGeometricRoots_of_coord_neg {v : Fin 3 →₀ ℝ}
    (hv : v ∈ affineA2System.geometricRoots) {k : Fin 3} (hk : v k < 0) :
    v ∈ affineA2System.negGeometricRoots := by
  rcases affineA2System.pos_or_neg_of_mem_geometricRoots hv with hpos | hneg
  · exfalso
    have hle : (0 : Fin 3 →₀ ℝ) k ≤ v k := (Finsupp.le_def.mp hpos.le) k
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hle
    linarith
  · exact affineA2System.mem_negGeometricRoots.mpr ⟨hv, hneg⟩

private lemma length_mul_reflection_gt_of_coord_pos {u : affineA2Matrix.Group}
    (β : affineA2System.posGeometricRoots) {k : Fin 3}
    (hk : 0 < (affineA2System.geometricRepresentation u β.1) k) :
    affineA2System.length u <
      affineA2System.length (u * (affineA2System.reflectionOfPosRoot β).1) := by
  rw [affineA2System.length_mul_reflectionOfPosRoot_gt_iff]
  have hroot : affineA2System.geometricRepresentation u β.1 ∈ affineA2System.geometricRoots :=
    (affineA2System.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
      (affineA2System.mem_posGeometricRoots.mp β.2).1
  exact mem_posGeometricRoots_of_coord_pos hroot hk

private lemma not_length_lt_mul_reflection_of_coord_neg {u : affineA2Matrix.Group}
    (β : affineA2System.posGeometricRoots) {k : Fin 3}
    (hk : (affineA2System.geometricRepresentation u β.1) k < 0) :
    ¬ affineA2System.length u <
        affineA2System.length (u * (affineA2System.reflectionOfPosRoot β).1) := by
  rw [affineA2System.length_mul_reflectionOfPosRoot_gt_iff]
  have hroot : affineA2System.geometricRepresentation u β.1 ∈ affineA2System.geometricRoots :=
    (affineA2System.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
      (affineA2System.mem_posGeometricRoots.mp β.2).1
  have hneg := mem_negGeometricRoots_of_coord_neg hroot hk
  exact fun hpos ↦ affineA2System.disjoint_posGeometricRoots_negGeometricRoots.le_bot ⟨hpos, hneg⟩

/-- Positivity of one coordinate of `u • α` implies `ReachableStep affineA2System C u v` when
`α ∈ C` and `u * t_α = v`. -/
theorem affineA2_reachableStep_of_coord_pos {C : Set (Fin 3 →₀ ℝ)}
    {u v t : affineA2Matrix.Group} {α : Fin 3 →₀ ℝ} (hαC : α ∈ C)
    (hα : α ∈ affineA2System.posGeometricRoots)
    (ht : (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).1 = t)
    (hv : u * t = v) {k : Fin 3}
    (hk : 0 < (affineA2System.geometricRepresentation u α) k) :
    ReachableStep affineA2System C u v := by
  have hlen := length_mul_reflection_gt_of_coord_pos (u := u) ⟨α, hα⟩ hk
  rw [ht, hv] at hlen
  exact reachableStep_iff.mpr ⟨α, hαC, hα, by rw [ht, hv], hlen⟩

private lemma no_incoming_step_of_coord_pos {u v : affineA2Matrix.Group} {α : Fin 3 →₀ ℝ}
    (hα : α ∈ affineA2System.posGeometricRoots)
    (hv : v = u * (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).1)
    (hlt : affineA2System.length u < affineA2System.length v)
    (k : Fin 3) (hk : 0 < (affineA2System.geometricRepresentation v α) k) : False := by
  have hu : u = v * (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).1 := by
    rw [hv, mul_assoc, (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).2.mul_self, mul_one]
  have hgt := length_mul_reflection_gt_of_coord_pos (u := v) ⟨α, hα⟩ hk
  rw [← hu] at hgt
  omega

/-- Negativity of one coordinate of `u • α` rules out an increasing step `v = u * t_α`. -/
theorem affineA2_no_outgoing_step_of_coord_neg {u v : affineA2Matrix.Group} {α : Fin 3 →₀ ℝ}
    (hα : α ∈ affineA2System.posGeometricRoots)
    (hv : v = u * (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).1)
    (hlt : affineA2System.length u < affineA2System.length v)
    (k : Fin 3) (hk : (affineA2System.geometricRepresentation u α) k < 0) : False := by
  rw [hv] at hlt
  exact not_length_lt_mul_reflection_of_coord_neg ⟨α, hα⟩ hk hlt

/-- Step update for positivity, reflection, Coxeter length, and inversion set under right
multiplication by `affineA2System.simple i` when `g • α_i = β` has a positive coordinate. -/
theorem affineA2_step_mul_simple {g : affineA2Matrix.Group} {i k : Fin 3} {β : Fin 3 →₀ ℝ}
    (hβ : affineA2System.geometricRepresentation g (Finsupp.single i 1) = β)
    (hk : 0 < β k) :
    β ∈ affineA2System.posGeometricRoots ∧
      (∀ h : β ∈ affineA2System.posGeometricRoots,
        (affineA2System.reflectionOfPosRoot ⟨β, h⟩).1 =
          g * affineA2System.simple i * g⁻¹) ∧
      affineA2System.length (g * affineA2System.simple i) = affineA2System.length g + 1 ∧
      affineA2System.rootInversions (g * affineA2System.simple i) =
        insert β (affineA2System.rootInversions g) := by
  have hroot : β ∈ affineA2System.geometricRoots :=
    hβ ▸ (affineA2System.geometricRepresentation_apply_mem_geometricRoots_iff g).mpr
      (affineA2System.single_mem_geometricRoots i)
  have hpos : β ∈ affineA2System.posGeometricRoots := mem_posGeometricRoots_of_coord_pos hroot hk
  have hnd : ¬ affineA2System.IsRightDescent g i := by
    rw [← affineA2System.geometricRepresentation_single_mem_posGeometricRoots_iff, hβ]
    exact hpos
  refine ⟨hpos, fun h ↦ ?_, affineA2System.not_isRightDescent_iff.mp hnd, ?_⟩
  · have hsub : (⟨β, h⟩ : affineA2System.posGeometricRoots) = ⟨β, hpos⟩ := Subtype.ext rfl
    rw [hsub, affineA2System.reflectionOfPosRoot_coe_of_eq hβ]
  · rw [affineA2System.rootInversions_mul_simple_of_not_isRightDescent hnd, hβ]

/-- Left inversion set of a simple reflection `affineA2System.simple i`. -/
theorem affineA2_rootInversions_simple (i : Fin 3) :
    affineA2System.rootInversions (affineA2System.simple i) = {Finsupp.single i 1} := by
  simpa [affineA2System.rootInversions_one] using
    affineA2System.rootInversions_mul_simple_of_not_isRightDescent
      (affineA2System.not_isRightDescent_one i)

/-- Positivity of `α₀ + α₂`, reflection formula `s₀ * s₂ * s₀`, and inversion set
`I(s₀ * s₂) = {α₀ + α₂, α₀}` in `affineA2System`. -/
theorem affineA2_posRoot_α02 :
    (Finsupp.single (0 : Fin 3) (1 : ℝ) + Finsupp.single 2 1) ∈
        affineA2System.posGeometricRoots ∧
      (∀ h : (Finsupp.single (0 : Fin 3) (1 : ℝ) + Finsupp.single 2 1) ∈
          affineA2System.posGeometricRoots,
        (affineA2System.reflectionOfPosRoot
          ⟨Finsupp.single 0 1 + Finsupp.single 2 1, h⟩).1 =
          affineA2System.simple 0 * affineA2System.simple 2 * affineA2System.simple 0) ∧
      affineA2System.rootInversions (affineA2System.simple 0 * affineA2System.simple 2) =
        {Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 0 1} := by
  have h02 : (Finsupp.single (0 : Fin 3) (1 : ℝ) + Finsupp.single 2 1) = affineA2Vec 1 0 1 := by
    rw [single_zero_eq_affineA2Vec, single_two_eq_affineA2Vec, affineA2Vec_add, affineA2Vec_eq_iff]
    norm_num
  have hact :
      affineA2System.geometricRepresentation (affineA2System.simple 0) (Finsupp.single 2 1) =
        Finsupp.single (0 : Fin 3) (1 : ℝ) + Finsupp.single 2 1 := by
    rw [h02, single_two_eq_affineA2Vec, affineA2_geom_s0, affineA2Vec_eq_iff]
    norm_num
  have hk : 0 < (Finsupp.single (0 : Fin 3) (1 : ℝ) + Finsupp.single 2 1 : Fin 3 →₀ ℝ) 0 := by
    rw [h02]
    norm_num
  obtain ⟨hpos, hrefl, _, hinv⟩ := affineA2_step_mul_simple hact hk
  refine ⟨hpos, fun h ↦ ?_, ?_⟩
  · rw [hrefl h, (affineA2System.isReflection_simple 0).inv]
  · rw [hinv, affineA2_rootInversions_simple]

end AffineA2Helpers

/-! ### Counterexample to Dyer's conjecture in type `Ã₂` -/

section AffineA2Counterexample

private noncomputable abbrev s0A2 : affineA2Matrix.Group := affineA2System.simple 0
private noncomputable abbrev s1A2 : affineA2Matrix.Group := affineA2System.simple 1
private noncomputable abbrev s2A2 : affineA2Matrix.Group := affineA2System.simple 2

private noncomputable abbrev α0A2 : Fin 3 →₀ ℝ := Finsupp.single 0 1
private noncomputable abbrev α1A2 : Fin 3 →₀ ℝ := Finsupp.single 1 1
private noncomputable abbrev α2A2 : Fin 3 →₀ ℝ := Finsupp.single 2 1

private noncomputable abbrev setECex : Set (Fin 3 →₀ ℝ) :=
  affineA2System.rootInversions (s2A2 * s1A2)

private noncomputable abbrev setFCex : Set (Fin 3 →₀ ℝ) :=
  affineA2System.rootInversions s0A2

private noncomputable abbrev setCCex : Set (Fin 3 →₀ ℝ) :=
  setECex ∪ setFCex

private noncomputable abbrev γCex : Fin 3 →₀ ℝ :=
  α0A2 + α1A2 + 2 • α2A2

private lemma α0A2_eq_vec3 : α0A2 = affineA2Vec 1 0 0 := single_zero_eq_affineA2Vec
private lemma α1A2_eq_vec3 : α1A2 = affineA2Vec 0 1 0 := single_one_eq_affineA2Vec
private lemma α2A2_eq_vec3 : α2A2 = affineA2Vec 0 0 1 := single_two_eq_affineA2Vec

private lemma α02_eq_vec3 : α0A2 + α2A2 = affineA2Vec 1 0 1 := by
  rw [α0A2_eq_vec3, α2A2_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
  norm_num

private lemma α12_eq_vec3 : α1A2 + α2A2 = affineA2Vec 0 1 1 := by
  rw [α1A2_eq_vec3, α2A2_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
  norm_num

private lemma γCex_eq_vec3 : γCex = affineA2Vec 1 1 2 := by
  ext k
  fin_cases k <;> simp [γCex, affineA2Vec]

private lemma posRoot_α12_and_setECex :
    (α1A2 + α2A2) ∈ affineA2System.posGeometricRoots ∧
      (∀ h : (α1A2 + α2A2) ∈ affineA2System.posGeometricRoots,
        (affineA2System.reflectionOfPosRoot ⟨α1A2 + α2A2, h⟩).1 = s2A2 * s1A2 * s2A2) ∧
      setECex = {α2A2, α1A2 + α2A2} := by
  have hact : affineA2System.geometricRepresentation s2A2 α1A2 = α1A2 + α2A2 := by
    rw [α12_eq_vec3, α1A2_eq_vec3, affineA2_geom_s2, affineA2Vec_eq_iff]
    norm_num
  have hk : 0 < (α1A2 + α2A2) 1 := by rw [α12_eq_vec3]; norm_num
  obtain ⟨hpos, hrefl, _, hinv⟩ := affineA2_step_mul_simple hact hk
  refine ⟨hpos, fun h ↦ ?_, ?_⟩
  · rw [hrefl h, (affineA2System.isReflection_simple 2).inv]
  · rw [setECex, hinv, affineA2_rootInversions_simple]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

private lemma setCCex_eq : setCCex = {α0A2, α2A2, α1A2 + α2A2} := by
  rw [setCCex, posRoot_α12_and_setECex.2.2, setFCex, affineA2_rootInversions_simple]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma path_α02_mem_bruhatPreclosure :
    ReachableStep affineA2System setCCex 1 s0A2 ∧
      ReachableStep affineA2System setCCex s0A2 (s0A2 * s2A2) ∧
      ReachableStep affineA2System setCCex (s0A2 * s2A2) (s0A2 * s2A2 * s0A2) ∧
      α0A2 + α2A2 ∈ bruhatPreclosure affineA2System setCCex := by
  have hα0C : α0A2 ∈ setCCex := by rw [setCCex_eq]; simp
  have hα2C : α2A2 ∈ setCCex := by rw [setCCex_eq]; simp
  have hst1 : ReachableStep affineA2System setCCex 1 s0A2 :=
    affineA2_reachableStep_of_coord_pos hα0C (affineA2System.single_mem_posGeometricRoots 0)
      (affineA2System.reflectionOfPosRoot_single 0) (one_mul s0A2) (k := 0)
      (by rw [affineA2_geom_one, α0A2_eq_vec3]; norm_num)
  have hst2 : ReachableStep affineA2System setCCex s0A2 (s0A2 * s2A2) :=
    affineA2_reachableStep_of_coord_pos hα2C (affineA2System.single_mem_posGeometricRoots 2)
      (affineA2System.reflectionOfPosRoot_single 2) rfl (k := 0)
      (by rw [α2A2_eq_vec3, affineA2_geom_s0]; norm_num)
  have hst3 : ReachableStep affineA2System setCCex (s0A2 * s2A2) (s0A2 * s2A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos hα0C (affineA2System.single_mem_posGeometricRoots 0)
      (affineA2System.reflectionOfPosRoot_single 0) rfl (k := 2)
      (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]
        norm_num)
  refine ⟨hst1, hst2, hst3, mem_bruhatPreclosure.mpr ⟨affineA2_posRoot_α02.1, ?_⟩⟩
  rw [affineA2_posRoot_α02.2.1]
  exact hst3.mem_reachableSet (hst2.mem_reachableSet
    (hst1.mem_reachableSet (one_mem_reachableSet affineA2System setCCex)))

private lemma posRoot_γCex :
    ∃ hγ : γCex ∈ affineA2System.posGeometricRoots,
      (affineA2System.reflectionOfPosRoot ⟨γCex, hγ⟩).1 =
        s2A2 * s0A2 * s1A2 * s0A2 * s2A2 := by
  have hact : affineA2System.geometricRepresentation (s2A2 * s0A2) α1A2 = γCex := by
    rw [α1A2_eq_vec3, γCex_eq_vec3]
    simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2, affineA2Vec_eq_iff]
    norm_num
  have hk : 0 < γCex 0 := by rw [γCex_eq_vec3]; norm_num
  obtain ⟨hpos, hrefl, _, _⟩ := affineA2_step_mul_simple hact hk
  refine ⟨hpos, ?_⟩
  rw [hrefl hpos, mul_inv_rev, (affineA2System.isReflection_simple 0).inv,
    (affineA2System.isReflection_simple 2).inv]
  group

private noncomputable def badSetCex : Set affineA2Matrix.Group :=
  {s2A2 * s0A2 * s1A2 * s0A2 * s2A2,
   s2A2 * s0A2 * s1A2 * s0A2,
   s2A2 * s0A2 * s1A2,
   s2A2 * s1A2 * s0A2 * s2A2,
   s2A2 * s1A2 * s0A2,
   s2A2 * s1A2,
   s1A2}

private lemma one_notMem_badSetCex : (1 : affineA2Matrix.Group) ∉ badSetCex := by
  simp only [badSetCex, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α2A2) 0) h
    rw [α2A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
      affineA2_geom_s2] at h1; norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α0A2) 1) h
    rw [α0A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
      affineA2_geom_s2] at h1; norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α0A2) 0) h
    rw [α0A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
      affineA2_geom_s2] at h1; norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α2A2) 0) h
    rw [α2A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
      affineA2_geom_s2] at h1; norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α0A2) 0) h
    rw [α0A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
      affineA2_geom_s2] at h1; norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α1A2) 1) h
    rw [α1A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s1, affineA2_geom_s2] at h1
    norm_num at h1
  · intro h; have h1 := congrArg (fun g ↦ (affineA2System.geometricRepresentation g α1A2) 1) h
    rw [α1A2_eq_vec3] at h1
    simp only [affineA2_geom_one, affineA2_geom_s1] at h1; norm_num at h1

private lemma mem_badSetCex_of_reachableStep {u v : affineA2Matrix.Group} (hv : v ∈ badSetCex)
    (hstep : ReachableStep affineA2System setCCex u v) : u ∈ badSetCex := by
  obtain ⟨α, hαC, hα, hv_eq, hlt⟩ := reachableStep_iff.mp hstep
  rw [setCCex_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hαC
  have hu_eq : u = v * (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).1 := by
    rw [hv_eq, mul_assoc, (affineA2System.reflectionOfPosRoot ⟨α, hα⟩).2.mul_self, mul_one]
  have ht0 : ∀ h : α0A2 ∈ affineA2System.posGeometricRoots,
      (affineA2System.reflectionOfPosRoot ⟨α0A2, h⟩).1 = s0A2 := fun h ↦ by
    rw [show (⟨α0A2, h⟩ : affineA2System.posGeometricRoots) =
        ⟨α0A2, affineA2System.single_mem_posGeometricRoots 0⟩ from Subtype.ext rfl,
      affineA2System.reflectionOfPosRoot_single]
  have ht2 : ∀ h : α2A2 ∈ affineA2System.posGeometricRoots,
      (affineA2System.reflectionOfPosRoot ⟨α2A2, h⟩).1 = s2A2 := fun h ↦ by
    rw [show (⟨α2A2, h⟩ : affineA2System.posGeometricRoots) =
        ⟨α2A2, affineA2System.single_mem_posGeometricRoots 2⟩ from Subtype.ext rfl,
      affineA2System.reflectionOfPosRoot_single]
  have ht12 := posRoot_α12_and_setECex.2.1
  have hs0_sq : s0A2 * s0A2 = 1 := affineA2System.simple_mul_simple_self 0
  have hs1_sq : s1A2 * s1A2 = 1 := affineA2System.simple_mul_simple_self 1
  have hs2_sq : s2A2 * s2A2 = 1 := affineA2System.simple_mul_simple_self 2
  have hb01 : s0A2 * s1A2 * s0A2 = s1A2 * s0A2 * s1A2 := affineA2_braid (by decide)
  have hb21 : s2A2 * s1A2 * s2A2 = s1A2 * s2A2 * s1A2 := affineA2_braid (by decide)
  simp only [badSetCex, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hαC with rfl | rfl | rfl
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · rw [hu_eq, ht2, mul_assoc (s2A2 * s0A2 * s1A2 * s0A2), hs2_sq, mul_one]; simp [badSetCex]
    · rw [hu_eq, ht12]
      have hsimp : s2A2 * s0A2 * s1A2 * s0A2 * s2A2 * (s2A2 * s1A2 * s2A2) =
          s2A2 * s1A2 * s0A2 * s2A2 := by
        calc s2A2 * s0A2 * s1A2 * s0A2 * s2A2 * (s2A2 * s1A2 * s2A2)
            = s2A2 * (s0A2 * s1A2 * s0A2) * (s2A2 * s2A2) * s1A2 * s2A2 := by group
          _ = s2A2 * s1A2 * s0A2 * (s1A2 * s1A2) * s2A2 := by rw [hs2_sq, mul_one, hb01]; group
          _ = s2A2 * s1A2 * s0A2 * s2A2 := by rw [hs1_sq, mul_one]
      rw [hsimp]; simp [badSetCex]
  · rcases hαC with rfl | rfl | rfl
    · rw [hu_eq, ht0, mul_assoc (s2A2 * s0A2 * s1A2), hs0_sq, mul_one]; simp [badSetCex]
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α2A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α12_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 1 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α2A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α12_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 1 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · rw [hu_eq, ht2, mul_assoc (s2A2 * s1A2 * s0A2), hs2_sq, mul_one]; simp [badSetCex]
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α12_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · rw [hu_eq, ht0, mul_assoc (s2A2 * s1A2), hs0_sq, mul_one]; simp [badSetCex]
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α2A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α12_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1,
          affineA2_geom_s2]; norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s1, affineA2_geom_s2]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 1 (by
        rw [α2A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s1, affineA2_geom_s2]; norm_num)).elim
    · rw [hu_eq, ht12]
      have hsimp : s2A2 * s1A2 * (s2A2 * s1A2 * s2A2) = s1A2 := by
        calc s2A2 * s1A2 * (s2A2 * s1A2 * s2A2)
            = (s2A2 * s1A2 * s2A2) * s1A2 * s2A2 := by group
          _ = s1A2 * s2A2 * (s1A2 * s1A2) * s2A2 := by rw [hb21]; group
          _ = s1A2 * (s2A2 * s2A2) := by rw [hs1_sq, mul_one, mul_assoc]
          _ = s1A2 := by rw [hs2_sq, mul_one]
      rw [hsimp]; simp [badSetCex]
  · rcases hαC with rfl | rfl | rfl
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_s1]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 1 (by
        rw [α2A2_eq_vec3]; simp only [affineA2_geom_s1]; norm_num)).elim
    · exact (no_incoming_step_of_coord_pos hα hv_eq hlt 2 (by
        rw [α12_eq_vec3]; simp only [affineA2_geom_s1]; norm_num)).elim

private lemma notMem_badSetCex_of_mem_reachableSet {w : affineA2Matrix.Group}
    (hw : w ∈ reachableSet affineA2System setCCex) : w ∉ badSetCex := by
  refine reachableSet_induction (motive := fun x ↦ x ∉ badSetCex) one_notMem_badSetCex ?_ hw
  intro u v _ hstep hu hv
  exact hu (mem_badSetCex_of_reachableStep hv hstep)

/-- Counterexample in affine type `Ã₂` (`affineA2System`): for `E = I(s₂ * s₁)`, `F = I(s₀)`, and
`C = E ∪ F = {α₀, α₂, α₁ + α₂}`, both `α₀ + α₂` (via `1 → s₀ → s₀ * s₂ → s₀ * s₂ * s₀`) and
`α₁ + α₂` lie in `bruhatPreclosure affineA2System C`, whereas their sum
`γ = α₀ + α₁ + 2 • α₂` is a positive root with reflection `t_γ = s₂ * s₀ * s₁ * s₀ * s₂` not in
`bruhatPreclosure affineA2System C` (because the seven-element decreasing-path set from `t_γ` is
closed under backward `ReachableStep`s and avoids `1`). Consequently,
`bruhatPreclosure affineA2System C` is neither `2`-closed nor `2`-biclosed. -/
theorem example_affineA2_counterexample :
    let cs := affineA2System
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let s₂ := cs.simple 2
    let α₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
    let α₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
    let E := cs.rootInversions (s₂ * s₁)
    let F := cs.rootInversions s₀
    let C := E ∪ F
    let γ := α₀ + α₁ + 2 • α₂
    let S_bad : Set affineA2Matrix.Group :=
      {s₂ * s₀ * s₁ * s₀ * s₂, s₂ * s₀ * s₁ * s₀, s₂ * s₀ * s₁,
       s₂ * s₁ * s₀ * s₂, s₂ * s₁ * s₀, s₂ * s₁, s₁}
    cs.IsTwoBiclosed E ∧
    cs.IsTwoBiclosed F ∧
    C = {α₀, α₂, α₁ + α₂} ∧
    ReachableStep cs C 1 s₀ ∧
    ReachableStep cs C s₀ (s₀ * s₂) ∧
    ReachableStep cs C (s₀ * s₂) (s₀ * s₂ * s₀) ∧
    α₀ + α₂ ∈ bruhatPreclosure cs C ∧
    α₁ + α₂ ∈ bruhatPreclosure cs C ∧
    (∃ hγ : γ ∈ cs.posGeometricRoots,
      (cs.reflectionOfPosRoot ⟨γ, hγ⟩).1 = s₂ * s₀ * s₁ * s₀ * s₂) ∧
    ((1 : affineA2Matrix.Group) ∉ S_bad ∧
      ∀ u v, v ∈ S_bad → ReachableStep cs C u v → u ∈ S_bad) ∧
    s₂ * s₀ * s₁ * s₀ * s₂ ∉ reachableSet cs C ∧
    γ ∉ bruhatPreclosure cs C ∧
    ¬ cs.IsTwoClosed (bruhatPreclosure cs C) ∧
    ¬ cs.IsTwoBiclosed (bruhatPreclosure cs C) := by
  obtain ⟨hst1, hst2, hst3, h02_pre⟩ := path_α02_mem_bruhatPreclosure
  have h12_pre : α1A2 + α2A2 ∈ bruhatPreclosure affineA2System setCCex :=
    mem_bruhatPreclosure_of_mem (by rw [setCCex_eq]; simp) posRoot_α12_and_setECex.1
  obtain ⟨hγ_pos, hγ_refl⟩ := posRoot_γCex
  have htγ_not_reach : s2A2 * s0A2 * s1A2 * s0A2 * s2A2 ∉ reachableSet affineA2System setCCex :=
    fun hmem ↦ notMem_badSetCex_of_mem_reachableSet hmem (by simp [badSetCex])
  have hγ_not_pre : γCex ∉ bruhatPreclosure affineA2System setCCex := by
    intro hmem
    obtain ⟨hγ', hmem⟩ := mem_bruhatPreclosure.mp hmem
    have hsub : (⟨γCex, hγ'⟩ : affineA2System.posGeometricRoots) = ⟨γCex, hγ_pos⟩ :=
      Subtype.ext rfl
    rw [hsub, hγ_refl] at hmem
    exact htγ_not_reach hmem
  have hnot_closed : ¬ affineA2System.IsTwoClosed (bruhatPreclosure affineA2System setCCex) := by
    intro hcl
    rw [affineA2System.isTwoClosed_def] at hcl
    have hγ_sum : (α0A2 + α2A2) + (α1A2 + α2A2) = γCex := by
      rw [α02_eq_vec3, α12_eq_vec3, γCex_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
      norm_num
    have hγ_cone : γCex ∈ affineA2System.rootCone {α0A2 + α2A2, α1A2 + α2A2} := by
      refine affineA2System.mem_rootCone.mpr ⟨hγ_pos, ?_⟩
      rw [← hγ_sum]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    exact hγ_not_pre (hcl.2 h02_pre h12_pre hγ_cone)
  have hnot_biclosed :
      ¬ affineA2System.IsTwoBiclosed (bruhatPreclosure affineA2System setCCex) := by
    rw [affineA2System.isTwoBiclosed_def]
    exact fun ⟨hcl, _⟩ ↦ hnot_closed hcl
  exact ⟨affineA2System.isTwoBiclosed_rootInversions (s2A2 * s1A2),
    affineA2System.isTwoBiclosed_rootInversions s0A2,
    setCCex_eq, hst1, hst2, hst3, h02_pre, h12_pre, ⟨hγ_pos, hγ_refl⟩,
    ⟨one_notMem_badSetCex, fun _ _ hv hst ↦ mem_badSetCex_of_reachableStep hv hst⟩,
    htγ_not_reach, hγ_not_pre, hnot_closed, hnot_biclosed⟩

/-- Disproof of Dyer's Bruhat-preclosure join conjecture in affine type `Ã₂`:
`DyerBruhatPreclosureJoinConjecture affineA2System` is false. -/
theorem not_dyerBruhatPreclosureJoinConjecture_affineA2 :
    ¬ DyerBruhatPreclosureJoinConjecture affineA2System := by
  intro hconj
  let E : BiclosedSets affineA2System :=
    ⟨setECex, affineA2System.isTwoBiclosed_rootInversions (s2A2 * s1A2)⟩
  let F : BiclosedSets affineA2System :=
    ⟨setFCex, affineA2System.isTwoBiclosed_rootInversions s0A2⟩
  obtain ⟨hbi, _⟩ := dyerBruhatPreclosureJoinConjecture_iff.mp hconj E F
  exact example_affineA2_counterexample.2.2.2.2.2.2.2.2.2.2.2.2.2 hbi

end AffineA2Counterexample

end Papers.arxiv_2609_27253

end
