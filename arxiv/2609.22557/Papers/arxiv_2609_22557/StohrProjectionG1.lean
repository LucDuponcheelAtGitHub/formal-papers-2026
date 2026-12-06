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
public import Papers.arxiv_2609_22557.MainModel
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Genus-One Stöhr Embedding Tuple and Projection Matrix (Section 3.2)

This module formalizes the genus-one `|6 P_∞|` Stöhr embedding tuple
`(1 : x : x² : x³ : y : x y)` into `ℙ⁵` and its `4 × 6` linear projection `ρ : ℙ⁵ ⇢ ℙ³`
(Equation (9) with zero coefficient on `Z = x y`) factoring `mainTuple` in Section 3.2
of Hilario, Salomão, and Martins (arXiv:2609.22557v3):

* `stohrTupleG1` and its Riemann–Roch basis properties for `L(6 P_∞)`
  (`stohrTupleG1_mem_riemannRochSpace`, `stohrTupleG1_linearIndependent`,
  `stohrTupleG1_span_eq_riemannRochSpace`).
* Birationality on `{X₀ ≠ 0}` (`stohrTupleG1_birational_chart0`) and smooth uniformizer
  `(x y) / x³` at `P_∞` (`ord_placeInfty_stohrTupleG1_five_div_three`).
* The `4 × 6` projection matrix `projectionMatrixMG1` with vanishing column `5`
  (`projectionMatrixMG1_col5_eq_zero`) factoring `mainTuple`
  (`projectionMatrixMG1_mulVec_stohrTupleG1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace Papers.arxiv_2609_22557

universe u u₂

/-! ### Section 1: The Genus-One `|6 P_∞|` Stöhr Embedding Tuple -/

section StohrTupleG1

/-- Stöhr's `g = 1` embedding tuple `(1, x, x², x³, y, x y)` of length `6` in `F`, forming a
basis of `L(6 P_∞)` in Section 3.2. -/
@[nolint defsWithUnderscore]
def stohrTupleG1 (k : Type u) {F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F]
    (y : F) : Fin 6 → F :=
  ![1, coordX k F, coordX k F ^ 2, coordX k F ^ 3, y, coordX k F * y]

/-- Definitional unfolding of `stohrTupleG1`. -/
theorem stohrTupleG1_def (k : Type u) {F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F]
    (y : F) :
    stohrTupleG1 k y = ![1, coordX k F, coordX k F ^ 2, coordX k F ^ 3, y, coordX k F * y] := by
  rfl

@[simp] theorem stohrTupleG1_zero (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 0 = 1 := by rw [stohrTupleG1_def]; rfl

@[simp] theorem stohrTupleG1_one (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 1 = coordX k F := by
  rw [stohrTupleG1_def]; rfl

@[simp] theorem stohrTupleG1_two (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 2 = coordX k F ^ 2 := by
  rw [stohrTupleG1_def]; rfl

@[simp] theorem stohrTupleG1_three (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 3 = coordX k F ^ 3 := by
  rw [stohrTupleG1_def]; rfl

@[simp] theorem stohrTupleG1_four (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 4 = y := by rw [stohrTupleG1_def]; rfl

@[simp] theorem stohrTupleG1_five (k : Type u) {F : Type u} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) : stohrTupleG1 k y 5 = coordX k F * y := by
  rw [stohrTupleG1_def]; rfl

section RiemannRochG1

variable {k F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

private theorem stohrTupleG1_ne_zero {f : k[X]} (hdeg : f.natDegree = 3) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) (i : Fin 6) :
    stohrTupleG1 k y i ≠ 0 := by
  have hy0 := y_ne_zero_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg) hy
  have hx0 : coordX k F ≠ 0 := coordX_ne_zero
  fin_cases i
  · simp
  · simpa using hx0
  · simpa using pow_ne_zero 2 hx0
  · simpa using pow_ne_zero 3 hx0
  · simpa using hy0
  · simpa using mul_ne_zero hx0 hy0

private theorem ord_placeInfty_stohrTupleG1 {f : k[X]} (hdeg : f.natDegree = 3) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) (i : Fin 6) :
    (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy).ord
      (stohrTupleG1 k y i) = ![(0 : ℤ), -2, -4, -6, -3, -5] i := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hy0 := y_ne_zero_of_oddModel hodd hy; have hx0 : coordX k F ≠ 0 := coordX_ne_zero
  fin_cases i
  · simp
  · simp [ord_placeInfty_coordX]
  · simp [Place.ord_pow, ord_placeInfty_coordX]
  · simp [Place.ord_pow, ord_placeInfty_coordX]
  · simp [ord_placeInfty_y (g := 1) hdeg hgen hy]
  · simp [(placeInfty hodd hgen hy).ord_mul hx0 hy0, ord_placeInfty_coordX,
      ord_placeInfty_y (g := 1) hdeg hgen hy]

/-- Every coordinate of `stohrTupleG1` lies in `L(6 P_∞)`. -/
theorem stohrTupleG1_mem_riemannRochSpace {f : k[X]} (hdeg : f.natDegree = 3) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    ∀ i : Fin 6, stohrTupleG1 k y i ∈
      riemannRochSpace ((6 : ℤ) •
        WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)) := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  intro i; rw [mem_riemannRochSpace_iff_neg_le_ord (stohrTupleG1_ne_zero hdeg hy i)]
  intro Q; by_cases hQ : Q = placeInfty hodd hgen hy
  · subst hQ
    simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
      ord_placeInfty_stohrTupleG1 hdeg hgen hy i]
    fin_cases i <;> simp
  · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, neg_zero]
    have hx_nn : 0 ≤ Q.ord (coordX k F) := by
      have := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQ Polynomial.X
      rwa [polyToF_X] at this
    have hy_nn := ord_y_nonneg_of_ne_placeInfty hodd hgen hy hQ
    fin_cases i
    · change 0 ≤ Q.ord (stohrTupleG1 k y 0); simp
    · change 0 ≤ Q.ord (stohrTupleG1 k y 1); simpa using hx_nn
    · change 0 ≤ Q.ord (stohrTupleG1 k y 2); simp only [stohrTupleG1_two, Place.ord_pow]; nlinarith
    · change 0 ≤ Q.ord (stohrTupleG1 k y 3)
      simp only [stohrTupleG1_three, Place.ord_pow]; nlinarith
    · change 0 ≤ Q.ord (stohrTupleG1 k y 4); simpa using hy_nn
    · change 0 ≤ Q.ord (stohrTupleG1 k y 5)
      rw [stohrTupleG1_five, Q.ord_mul (coordX_ne_zero (k := k) (F := F))
        (y_ne_zero_of_oddModel hodd hy)]; linarith

/-- The six functions `(1, x, x², x³, y, x y)` have pairwise distinct valuations
`0, -2, -4, -6, -3, -5` at `P_∞`, hence are `k`-linearly independent. -/
theorem stohrTupleG1_linearIndependent {f : k[X]} (hdeg : f.natDegree = 3) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    LinearIndependent k (stohrTupleG1 k y) := by
  classical
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg; set Pinf := placeInfty hodd hgen hy
  have hne := stohrTupleG1_ne_zero hdeg hy
  have hord_inj : Function.Injective (fun i : Fin 6 ↦ Pinf.ord (stohrTupleG1 k y i)) := by
    intro i j hij; dsimp only at hij
    rw [ord_placeInfty_stohrTupleG1 hdeg hgen hy i,
      ord_placeInfty_stohrTupleG1 hdeg hgen hy j] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by simp)
  rw [Fintype.linearIndependent_iff]; intro c hsum i; by_contra hci
  let S := Finset.univ.filter fun j : Fin 6 ↦ c j ≠ 0
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j ↦ Pinf.ord (stohrTupleG1 k y j))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  have hS0 : ∑ j ∈ S, algebraMap k F (c j) * stohrTupleG1 k y j = 0 := by
    rw [← hsum]; refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def (c j) (stohrTupleG1 k y j)).symm)
    simp [not_not.mp (by simpa [S] using hj)]
  exact Pinf.sum_ne_zero_of_forall_ord_lt hj₀
    (mul_ne_zero ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj₀).2) (hne j₀))
    (fun j hj hne' ↦ by
      rw [Pinf.ord_mul ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj₀).2) (hne j₀),
        Pinf.ord_mul ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hj).2) (hne j),
        Pinf.ord_algebraMap, Pinf.ord_algebraMap, zero_add, zero_add]
      exact lt_of_le_of_ne (hmin j hj) fun h ↦ hne' (hord_inj h.symm)) hS0

/-- When `char(k) ≠ 2` and `f` is squarefree of degree `3`, `stohrTupleG1` spans `L(6 P_∞)`. -/
theorem stohrTupleG1_span_eq_riemannRochSpace (h2 : (2 : k) ≠ 0) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 3) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Submodule.span k (Set.range (stohrTupleG1 k y)) =
      riemannRochSpace ((6 : ℤ) •
        WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)) := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hgen_eq := genus_eq_of_oddModel (g := 1) hdeg hgen hy h2 hf
  set D : Divisor k F := (6 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)
  have : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have hdegD : Divisor.degree D = 6 := by simp [D, Divisor.degree_ofPoint]
  have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF
    (isIntegrallyClosedIn_of_oddModel hodd hgen hy) (D := D) (by rw [hdegD, hgen_eq]; omega)
  rw [Divisor.dim_def, hdegD, hgen_eq] at hrr
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (stohrTupleG1_mem_riemannRochSpace hdeg hgen hy)))
    (by rw [finrank_span_eq_card (stohrTupleG1_linearIndependent hdeg hgen hy), Fintype.card_fin]
        omega)

/-- Birationality of the `g = 1` Stöhr embedding `ι : C̃ ⟶ ℙ⁵` on chart `0` (`{X₀ ≠ 0}`). -/
theorem stohrTupleG1_birational_chart0 {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤) :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 5 ↦
          stohrTupleG1 k y ((0 : Fin 6).succAbove j) / stohrTupleG1 k y 0) = ⊤ := by
  let S : Set F := Set.range fun j : Fin 5 ↦
    stohrTupleG1 k y ((0 : Fin 6).succAbove j) / stohrTupleG1 k y 0
  let L : IntermediateField k F := IntermediateField.adjoin k S
  have hmem (j : Fin 5) :
      stohrTupleG1 k y ((0 : Fin 6).succAbove j) / stohrTupleG1 k y 0 ∈ L :=
    IntermediateField.subset_adjoin k S ⟨j, rfl⟩
  have hx : coordX k F ∈ L := by
    have h := hmem 0; rwa [show (0 : Fin 6).succAbove 0 = 1 by decide,
      stohrTupleG1_one, stohrTupleG1_zero, div_one] at h
  have hy_mem : y ∈ L := by
    have h := hmem 3; rwa [show (0 : Fin 6).succAbove 3 = 4 by decide,
      stohrTupleG1_four, stohrTupleG1_zero, div_one] at h
  have hpoly : ∀ p : k[X], polyToF k F p ∈ L := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [polyToF_apply, Polynomial.aeval_monomial]
      exact mul_mem (L.algebraMap_mem a) (pow_mem hx n)
  have hrat : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ L := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀, ← polyToF_eq_algebraMap, ← polyToF_eq_algebraMap]
    exact div_mem (hpoly r.num) (hpoly r.denom)
  let Lsub : IntermediateField (RatFunc k) F :=
    { carrier := L, mul_mem' := fun ha hb ↦ mul_mem ha hb, one_mem' := one_mem L,
      add_mem' := fun ha hb ↦ add_mem ha hb, zero_mem' := zero_mem L,
      inv_mem' := fun _ ha ↦ inv_mem ha, algebraMap_mem' := hrat }
  have htop : (RatFunc k)⟮y⟯ ≤ Lsub := IntermediateField.adjoin_simple_le_iff.mpr hy_mem
  rw [eq_top_iff]; intro z _; exact htop (by rw [hgen]; trivial)

/-- On chart `3` (`{X₃ ≠ 0}`), the ratio `Z / X₃ = (x y) / x³` has valuation `1` at `P_∞`,
giving a smooth uniformizer at `P_∞`. -/
theorem ord_placeInfty_stohrTupleG1_five_div_three {f : k[X]} (hdeg : f.natDegree = 3) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy).ord
      (stohrTupleG1 k y 5 / stohrTupleG1 k y 3) = 1 := by
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  rw [(placeInfty hodd hgen hy).ord_div (stohrTupleG1_ne_zero hdeg hy 5)
      (stohrTupleG1_ne_zero hdeg hy 3),
    ord_placeInfty_stohrTupleG1 hdeg hgen hy 5, ord_placeInfty_stohrTupleG1 hdeg hgen hy 3]
  norm_num

end RiemannRochG1

end StohrTupleG1

/-! ### Section 2: The `4 × 6` Projection Matrix `M` for `g = 1` -/

section ProjectionMatrixG1

variable {k : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]

/-- The `4 × 6` linear projection matrix `M` (Equation (9)) for `g = 1`, mapping
`(X₀ : X₁ : X₂ : X₃ : Y : Z)` to `(U : W : T : S)` with zero coefficient on `Z = x y`. -/
@[nolint defsWithUnderscore]
def projectionMatrixMG1 (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) : Matrix (Fin 4) (Fin 6) k :=
  Matrix.of
    ![![quadNorm hfin α, -quadTrace hfin α, 1, 0, 0, 0],
      ![0, quadNorm hfin α, -quadTrace hfin α, 1, 0, 0],
      ![-interpIntercept hfin hα β, -interpSlope hfin hα β, 0, 0, 1, 0],
      ![1, 0, 0, 0, 0, 0]]

/-- Definitional unfolding of `projectionMatrixMG1`. -/
theorem projectionMatrixMG1_def (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) :
    projectionMatrixMG1 hfin hα β =
      Matrix.of
        ![![quadNorm hfin α, -quadTrace hfin α, 1, 0, 0, 0],
          ![0, quadNorm hfin α, -quadTrace hfin α, 1, 0, 0],
          ![-interpIntercept hfin hα β, -interpSlope hfin hα β, 0, 0, 1, 0],
          ![1, 0, 0, 0, 0, 0]] := by rfl

/-- Column `5` (corresponding to `Z = x y`) of `projectionMatrixMG1` is identically zero. -/
theorem projectionMatrixMG1_col5_eq_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) :
    ∀ i : Fin 4, projectionMatrixMG1 hfin hα β i 5 = 0 := by
  intro i; rw [projectionMatrixMG1_def]; fin_cases i <;> rfl

private theorem mulVec_eq_row {F : Type u} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    (β : k₂) (y : F) (i : Fin 4) :
    ((projectionMatrixMG1 hfin hα β).map (algebraMap k F) *ᵥ stohrTupleG1 k y) i =
      algebraMap k F (projectionMatrixMG1 hfin hα β i 0) +
        algebraMap k F (projectionMatrixMG1 hfin hα β i 1) * coordX k F +
        algebraMap k F (projectionMatrixMG1 hfin hα β i 2) * coordX k F ^ 2 +
        algebraMap k F (projectionMatrixMG1 hfin hα β i 3) * coordX k F ^ 3 +
        algebraMap k F (projectionMatrixMG1 hfin hα β i 4) * y := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_three]
  simp only [← add_assoc, Matrix.map_apply]
  change algebraMap k F (projectionMatrixMG1 hfin hα β i 0) * stohrTupleG1 k y 0 +
      algebraMap k F (projectionMatrixMG1 hfin hα β i 1) * stohrTupleG1 k y 1 +
      algebraMap k F (projectionMatrixMG1 hfin hα β i 2) * stohrTupleG1 k y 2 +
      algebraMap k F (projectionMatrixMG1 hfin hα β i 3) * stohrTupleG1 k y 3 +
      algebraMap k F (projectionMatrixMG1 hfin hα β i 4) * stohrTupleG1 k y 4 +
      algebraMap k F (projectionMatrixMG1 hfin hα β i 5) * stohrTupleG1 k y 5 = _
  simp only [projectionMatrixMG1_col5_eq_zero hfin hα β i, map_zero, zero_mul, add_zero,
    stohrTupleG1_zero, stohrTupleG1_one, stohrTupleG1_two, stohrTupleG1_three, stohrTupleG1_four,
    mul_one]

/-- The `4 × 6` matrix `projectionMatrixMG1` maps `stohrTupleG1 = (1, x, x², x³, y, x y)` onto
`mainTuple = (φ(x), x φ(x), y - λ(x), 1)`. -/
theorem projectionMatrixMG1_mulVec_stohrTupleG1 {F : Type u} [Field F]
    [Algebra (RatFunc k) F] [Algebra k F] (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (β : k₂) (y : F) :
    (projectionMatrixMG1 hfin hα β).map (algebraMap k F) *ᵥ stohrTupleG1 k y =
      mainTuple hfin hα β y := by
  ext i
  have hu : polyToF k F (minpoly k α) =
      coordX k F ^ 2 - algebraMap k F (quadTrace hfin α) * coordX k F +
        algebraMap k F (quadNorm hfin α) := by rw [minpoly_eq_quad hfin hα]; simp
  fin_cases i
  · change _ = mainTuple hfin hα β y 0
    rw [mulVec_eq_row, mainTuple_zero, hu]
    change algebraMap k F (quadNorm hfin α) + algebraMap k F (-quadTrace hfin α) * coordX k F +
      algebraMap k F 1 * coordX k F ^ 2 + algebraMap k F 0 * coordX k F ^ 3 +
      algebraMap k F 0 * y = _; simp; ring
  · change _ = mainTuple hfin hα β y 1
    rw [mulVec_eq_row, mainTuple_one, hu]
    change algebraMap k F 0 + algebraMap k F (quadNorm hfin α) * coordX k F +
      algebraMap k F (-quadTrace hfin α) * coordX k F ^ 2 + algebraMap k F 1 * coordX k F ^ 3 +
      algebraMap k F 0 * y = _; simp; ring
  · change _ = mainTuple hfin hα β y 2
    rw [mulVec_eq_row, mainTuple_two, shiftedY_def, interpPoly_def]
    change algebraMap k F (-interpIntercept hfin hα β) +
      algebraMap k F (-interpSlope hfin hα β) * coordX k F +
      algebraMap k F 0 * coordX k F ^ 2 + algebraMap k F 0 * coordX k F ^ 3 +
      algebraMap k F 1 * y = _; simp; ring
  · change _ = mainTuple hfin hα β y 3
    rw [mulVec_eq_row, mainTuple_three]
    change algebraMap k F 1 + algebraMap k F 0 * coordX k F + algebraMap k F 0 * coordX k F ^ 2 +
      algebraMap k F 0 * coordX k F ^ 3 + algebraMap k F 0 * y = _; simp

end ProjectionMatrixG1

end Papers.arxiv_2609_22557
