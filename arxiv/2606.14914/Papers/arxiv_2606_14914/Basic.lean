module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay Dever, Eva G. Goedhart, Gregory S.
   Heilbrunn, Tony W. H. Wong, "Atoms in the Semigroup of Non-Negative Integer Matrices",
   arXiv:2606.14914, https://arxiv.org/abs/2606.14914. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for `M₂(ℕ₀)•` and Bisymmetric / Balanced Matrices

This module formalizes the foundational definitions and Section 2–3 preliminaries from
*Atoms in the Semigroup of Non-Negative Integer Matrices* by Lindsay Dever, Eva G. Goedhart,
Gregory S. Heilbrunn, and Tony W. H. Wong (`arXiv:2606.14914`, under standard Lean axioms).

## Main declarations

- `intDet`: integer-valued `2 × 2` determinant over `ℕ` and agreement with `Matrix.det` on `ℤ`.
- `m2NatNz`, `M2NatNz`: the multiplicative submonoid of `2 × 2` non-negative integer matrices
  with nonzero determinant, together with `absDet`, `transposeM2`, `exchangeMatrix`, left/right
  cancellation (`IsCancelMul`), units (`isUnit_m2NatNz_iff`), and associates (`IsAssociate`).
- `RelPrimeAdjacent`: pairwise coprimality of adjacent entries (`relPrimeAdjacent_iff_coprime_mul`),
  invariance under associates and transpose.
- `IsDivisorClosed`, `Bisym`, `bisymSubmonoid`, `bisymStarSet`, `consecutiveSubmonoid`:
  divisor-closed subsets, bisymmetric matrices, and Section 2 separating examples.
- `RowDominant0`, `RowDominant1`, `RowBalanced`, `ColBalanced`, `DoublyBalanced`: row/column
  dominance and balancing predicates (`doublyBalanced_iff_lt`) and invariance properties.

## Source correspondence

- Section 2 (`Atoms_in_Matrix_Semigroups.tex:145-175`): `m2NatNz` (`M₂(ℕ₀)•`), `IsCancelMul`,
  `isUnit_m2NatNz_iff`, `IsAssociate`, `RelPrimeAdjacent`, `IsDivisorClosed`, `bisymSubmonoid`
  (`ℬ`), `bisymStarSet` (`ℬ*`), `consecutiveSubmonoid`, and concrete examples.
- Section 3 (`Atoms_in_Matrix_Semigroups.tex:179-184`): `RowDominant0`, `RowDominant1`,
  `RowBalanced`, `ColBalanced`, `DoublyBalanced`, `doublyBalanced_iff_lt`, and
  associate/transpose invariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Integer Determinant and the Monoid `M₂(ℕ₀)•` -/

/-- The signed integer determinant `A 0 0 * A 1 1 - A 0 1 * A 1 0` of a `2 × 2` matrix over `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def intDet (A : Matrix (Fin 2) (Fin 2) ℕ) : ℤ :=
  (A 0 0 : ℤ) * A 1 1 - (A 0 1 : ℤ) * A 1 0

@[grind =]
theorem intDet_def (A : Matrix (Fin 2) (Fin 2) ℕ) :
    intDet A = (A 0 0 : ℤ) * A 1 1 - (A 0 1 : ℤ) * A 1 0 :=
  rfl

/-- `intDet A` agrees with `Matrix.det` after casting entries to `ℤ`. -/
theorem intDet_eq_det_map (A : Matrix (Fin 2) (Fin 2) ℕ) :
    intDet A = (A.map Int.ofNat).det := by
  simp [intDet, Matrix.det_fin_two]

@[simp]
theorem intDet_one : intDet (1 : Matrix (Fin 2) (Fin 2) ℕ) = 1 := by
  simp [intDet]

@[simp]
theorem intDet_mul (A B : Matrix (Fin 2) (Fin 2) ℕ) :
    intDet (A * B) = intDet A * intDet B := by
  have hcast : (A * B).map Int.ofNat = A.map Int.ofNat * B.map Int.ofNat := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [intDet_eq_det_map, hcast, Matrix.det_mul, ← intDet_eq_det_map, ← intDet_eq_det_map]

@[simp]
theorem intDet_transpose (A : Matrix (Fin 2) (Fin 2) ℕ) :
    intDet A.transpose = intDet A := by
  simp [intDet, mul_comm]

@[simp]
theorem intDet_of_fin2 (w x y z : ℕ) :
    intDet !![w, x; y, z] = (w : ℤ) * z - (x : ℤ) * y := by
  simp [intDet]

/-- The submonoid of `2 × 2` matrices over `ℕ` with nonzero determinant. -/
@[expose, nolint defsWithUnderscore]
def m2NatNz : Submonoid (Matrix (Fin 2) (Fin 2) ℕ) where
  carrier := {A | intDet A ≠ 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, intDet_mul]
    exact mul_ne_zero hA hB

/-- Type of `2 × 2` non-negative integer matrices with nonzero determinant. -/
@[nolint defsWithUnderscore]
abbrev M2NatNz := m2NatNz

@[simp, grind =]
theorem mem_m2NatNz_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    A ∈ m2NatNz ↔ intDet A ≠ 0 :=
  Iff.rfl

@[ext]
theorem m2NatNz_ext {A B : M2NatNz} (h : ∀ i j, A.1 i j = B.1 i j) : A = B :=
  Subtype.ext (Matrix.ext h)

/-- Constructor for elements of `M2NatNz` from four natural-number entries. -/
@[expose, nolint defsWithUnderscore]
def mk2 (w x y z : ℕ) (h : (w : ℤ) * z - (x : ℤ) * y ≠ 0) : M2NatNz :=
  ⟨!![w, x; y, z], by simpa [mem_m2NatNz_iff, intDet_of_fin2] using h⟩

@[simp, grind =]
theorem coe_mk2 (w x y z : ℕ) (h : (w : ℤ) * z - (x : ℤ) * y ≠ 0) :
    (mk2 w x y z h : Matrix (Fin 2) (Fin 2) ℕ) = !![w, x; y, z] :=
  rfl

/-- Absolute value of the determinant of a matrix in `M2NatNz`. -/
@[expose, nolint defsWithUnderscore]
def absDet (A : M2NatNz) : ℕ :=
  (intDet A.1).natAbs

@[grind =]
theorem absDet_def (A : M2NatNz) : absDet A = (intDet A.1).natAbs :=
  rfl

theorem absDet_pos (A : M2NatNz) : 0 < absDet A :=
  Int.natAbs_pos.mpr A.2

@[simp]
theorem absDet_one : absDet 1 = 1 := by
  simp [absDet]

@[simp]
theorem absDet_mul (A B : M2NatNz) : absDet (A * B) = absDet A * absDet B := by
  simp only [absDet_def, Submonoid.coe_mul, intDet_mul, Int.natAbs_mul]

/-- Transpose operation on `M2NatNz`. -/
@[expose, nolint defsWithUnderscore]
def transposeM2 (A : M2NatNz) : M2NatNz :=
  ⟨A.1.transpose, by
    simpa only [mem_m2NatNz_iff, intDet_transpose] using A.2⟩

@[simp, grind =]
theorem coe_transposeM2 (A : M2NatNz) : (transposeM2 A).1 = A.1.transpose :=
  rfl

@[simp]
theorem absDet_transpose (A : M2NatNz) : absDet (transposeM2 A) = absDet A := by
  simp only [absDet_def, coe_transposeM2, intDet_transpose]

@[simp]
theorem transposeM2_mul (A B : M2NatNz) :
    transposeM2 (A * B) = transposeM2 B * transposeM2 A := by
  ext i j
  simp [Submonoid.coe_mul, Matrix.mul_apply, mul_comm]

@[simp]
theorem transposeM2_transposeM2 (A : M2NatNz) :
    transposeM2 (transposeM2 A) = A := by
  ext i j
  simp

@[simp]
theorem transposeM2_one : transposeM2 (1 : M2NatNz) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` exchange matrix `J = !![0, 1; 1, 0]` in `M2NatNz`. -/
@[expose, nolint defsWithUnderscore]
def exchangeMatrix : M2NatNz :=
  mk2 0 1 1 0 (by decide)

@[simp]
theorem coe_exchangeMatrix :
    (exchangeMatrix : Matrix (Fin 2) (Fin 2) ℕ) = !![0, 1; 1, 0] :=
  rfl

@[simp]
theorem exchangeMatrix_sq : exchangeMatrix * exchangeMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem exchangeMatrix_ne_one : exchangeMatrix ≠ 1 := by
  intro h
  have h00 : exchangeMatrix.1 0 0 = (1 : M2NatNz).1 0 0 := congrArg (fun M => M.1 0 0) h
  simp at h00

@[simp]
theorem transposeM2_exchangeMatrix : transposeM2 exchangeMatrix = exchangeMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem matrix_map_ofNat_injective :
    Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℕ => A.map Int.ofNat) := by
  intro A B h
  ext i j
  have hij := congrFun (congrFun h i) j
  simpa using Int.ofNat.inj hij

private theorem map_ofNat_mul (A B : Matrix (Fin 2) (Fin 2) ℕ) :
    (A * B).map Int.ofNat = A.map Int.ofNat * B.map Int.ofNat := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

instance : IsCancelMul M2NatNz where
  mul_left_cancel A B C h := by
    have hZ : A.1.map Int.ofNat * B.1.map Int.ofNat =
        A.1.map Int.ofNat * C.1.map Int.ofNat := by
      have h1 : (A * B).1.map Int.ofNat = (A * C).1.map Int.ofNat :=
        congrArg (fun X : M2NatNz => X.1.map Int.ofNat) h
      simpa only [Submonoid.coe_mul, map_ofNat_mul] using h1
    have hAdj := congrArg (fun M => (A.1.map Int.ofNat).adjugate * M) hZ
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hAdj
    have hDet : (A.1.map Int.ofNat).det ≠ 0 := by
      rw [← intDet_eq_det_map]
      exact A.2
    have hBC : B.1.map Int.ofNat = C.1.map Int.ofNat := by
      ext i j
      have hij := congrFun (congrFun hAdj i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hDet hij
    exact Subtype.ext (matrix_map_ofNat_injective hBC)
  mul_right_cancel B A C h := by
    have hZ : A.1.map Int.ofNat * B.1.map Int.ofNat =
        C.1.map Int.ofNat * B.1.map Int.ofNat := by
      have h1 : (A * B).1.map Int.ofNat = (C * B).1.map Int.ofNat :=
        congrArg (fun X : M2NatNz => X.1.map Int.ofNat) h
      simpa only [Submonoid.coe_mul, map_ofNat_mul] using h1
    have hAdj := congrArg (fun M => M * (B.1.map Int.ofNat).adjugate) hZ
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hAdj
    have hDet : (B.1.map Int.ofNat).det ≠ 0 := by
      rw [← intDet_eq_det_map]
      exact B.2
    have hAC : A.1.map Int.ofNat = C.1.map Int.ofNat := by
      ext i j
      have hij := congrFun (congrFun hAdj i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hDet hij
    exact Subtype.ext (matrix_map_ofNat_injective hAC)

@[simp]
theorem isUnit_exchangeMatrix : IsUnit exchangeMatrix := by
  refine ⟨⟨exchangeMatrix, exchangeMatrix, exchangeMatrix_sq, exchangeMatrix_sq⟩, rfl⟩

private theorem m2NatNz_eq_one_or_exchange_of_mul_eq_one {A B : M2NatNz} (h : A * B = 1) :
    A = 1 ∨ A = exchangeMatrix := by
  have h00 : A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 = 1 := by
    have := congrArg (fun M : M2NatNz => M.1 0 0) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_one] using this
  have h01 : A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 = 0 := by
    have := congrArg (fun M : M2NatNz => M.1 0 1) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_one] using this
  have h10 : A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 = 0 := by
    have := congrArg (fun M : M2NatNz => M.1 1 0) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_one] using this
  have h11 : A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 = 1 := by
    have := congrArg (fun M : M2NatNz => M.1 1 1) h
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_one] using this
  have le1 : A.1 0 0 ≤ 1 ∧ A.1 0 1 ≤ 1 ∧ A.1 1 0 ≤ 1 ∧ A.1 1 1 ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hgt
      have hge2 : 2 ≤ A.1 0 0 := by omega
      have hb00 : B.1 0 0 = 0 := by nlinarith
      have hb01 : B.1 0 1 = 0 := by nlinarith
      have : A.1 0 1 * B.1 1 0 = 1 := by simpa [hb00] using h00
      have hb10 : B.1 1 0 = 1 := (_root_.mul_eq_one.mp this).2
      have ha11 : A.1 1 1 = 0 := by nlinarith
      have : A.1 1 1 * B.1 1 1 = 1 := by simpa [hb01] using h11
      simp [ha11] at this
    · by_contra hgt
      have hge2 : 2 ≤ A.1 0 1 := by omega
      have hb10 : B.1 1 0 = 0 := by nlinarith
      have hb11 : B.1 1 1 = 0 := by nlinarith
      have : A.1 0 0 * B.1 0 0 = 1 := by simpa [hb10] using h00
      have hb00 : B.1 0 0 = 1 := (_root_.mul_eq_one.mp this).2
      have ha10 : A.1 1 0 = 0 := by nlinarith
      have : A.1 1 0 * B.1 0 1 = 1 := by simpa [hb11] using h11
      simp [ha10] at this
    · by_contra hgt
      have hge2 : 2 ≤ A.1 1 0 := by omega
      have hb00 : B.1 0 0 = 0 := by nlinarith
      have hb01 : B.1 0 1 = 0 := by nlinarith
      have : A.1 0 1 * B.1 1 0 = 1 := by simpa [hb00] using h00
      have ha01 : A.1 0 1 = 1 := (_root_.mul_eq_one.mp this).1
      have hb11 : B.1 1 1 = 0 := by nlinarith
      have : A.1 1 1 * B.1 1 1 = 1 := by simpa [hb01] using h11
      simp [hb11] at this
    · by_contra hgt
      have hge2 : 2 ≤ A.1 1 1 := by omega
      have hb10 : B.1 1 0 = 0 := by nlinarith
      have hb11 : B.1 1 1 = 0 := by nlinarith
      have : A.1 0 0 * B.1 0 0 = 1 := by simpa [hb10] using h00
      have ha00 : A.1 0 0 = 1 := (_root_.mul_eq_one.mp this).1
      have hb01 : B.1 0 1 = 0 := by nlinarith
      have : A.1 1 0 * B.1 0 1 = 1 := by simpa [hb11] using h11
      simp [hb01] at this
  have hdetA : (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 = 1 ∨
      (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 = -1 := by
    have hmul_det : intDet A.1 * intDet B.1 = 1 := by
      rw [← intDet_mul, ← Submonoid.coe_mul, h, Submonoid.coe_one, intDet_one]
    exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul_det |>.imp And.left And.left
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le1.1 with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le1.2.1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le1.2.2.1 with h2 | h2 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le1.2.2.2 with h3 | h3 <;>
    simp only [h0, h1, h2, h3] at hdetA h00 h01 h10 h11
  all_goals try omega
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]

/-- The only units in `M2NatNz` are the identity `1` and the exchange matrix `exchangeMatrix`. -/
theorem isUnit_m2NatNz_iff (A : M2NatNz) : IsUnit A ↔ A = 1 ∨ A = exchangeMatrix := by
  constructor
  · rintro ⟨u, rfl⟩
    exact m2NatNz_eq_one_or_exchange_of_mul_eq_one u.val_inv
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_exchangeMatrix

theorem isUnit_mul_iff (A B : M2NatNz) : IsUnit (A * B) ↔ IsUnit A ∧ IsUnit B := by
  constructor
  · intro h
    rcases (isUnit_m2NatNz_iff (A * B)).mp h with h1 | hJ
    · rcases m2NatNz_eq_one_or_exchange_of_mul_eq_one h1 with rfl | rfl
      · have hB : B = 1 := by simpa using h1
        simp [hB]
      · have hB : B = exchangeMatrix := by
          apply mul_left_cancel (a := exchangeMatrix)
          rw [h1, exchangeMatrix_sq]
        simp [hB]
    · have hJB : (exchangeMatrix * A) * B = 1 := by
        rw [mul_assoc, hJ, exchangeMatrix_sq]
      rcases m2NatNz_eq_one_or_exchange_of_mul_eq_one hJB with hJA | hJA
      · have hA : A = exchangeMatrix := by
          apply mul_left_cancel (a := exchangeMatrix)
          rw [hJA, exchangeMatrix_sq]
        subst hA
        have hB : B = 1 := by simpa [← mul_assoc] using hJB
        simp [hB]
      · have hA : A = 1 := by
          apply mul_left_cancel (a := exchangeMatrix)
          simpa using hJA
        subst hA
        have hB : B = exchangeMatrix := by simpa using hJ
        simp [hB]
  · rintro ⟨hA, hB⟩
    exact hA.mul hB

/-- Two matrices in `M2NatNz` are two-sided associates iff one is obtained from the other
by multiplying on the left and/or right by `exchangeMatrix`. -/
@[expose, nolint defsWithUnderscore]
def IsAssociate (X Y : M2NatNz) : Prop :=
  Y = X ∨ Y = exchangeMatrix * X ∨ Y = X * exchangeMatrix ∨
    Y = exchangeMatrix * X * exchangeMatrix

theorem isAssociate_def (X Y : M2NatNz) :
    IsAssociate X Y ↔ Y = X ∨ Y = exchangeMatrix * X ∨ Y = X * exchangeMatrix ∨
      Y = exchangeMatrix * X * exchangeMatrix :=
  Iff.rfl

theorem isAssociate_iff_exists_units (X Y : M2NatNz) :
    IsAssociate X Y ↔ ∃ u v : M2NatNzˣ, (u : M2NatNz) * X * v = Y := by
  let J_u : M2NatNzˣ := ⟨exchangeMatrix, exchangeMatrix, exchangeMatrix_sq, exchangeMatrix_sq⟩
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, 1, by simp⟩
    · exact ⟨J_u, 1, by simp [J_u]⟩
    · exact ⟨1, J_u, by simp [J_u]⟩
    · exact ⟨J_u, J_u, by simp [J_u]⟩
  · rintro ⟨u, v, rfl⟩
    have hu : (u : M2NatNz) = 1 ∨ (u : M2NatNz) = exchangeMatrix :=
      (isUnit_m2NatNz_iff u).mp u.isUnit
    have hv : (v : M2NatNz) = 1 ∨ (v : M2NatNz) = exchangeMatrix :=
      (isUnit_m2NatNz_iff v).mp v.isUnit
    rcases hu with hu1 | huJ <;> rcases hv with hv1 | hvJ
    · left; simp [hu1, hv1]
    · right; right; left; simp [hu1, hvJ]
    · right; left; simp [huJ, hv1]
    · right; right; right; simp [huJ, hvJ]

theorem IsAssociate.refl (X : M2NatNz) : IsAssociate X X :=
  Or.inl rfl

theorem IsAssociate.symm {X Y : M2NatNz} (h : IsAssociate X Y) : IsAssociate Y X := by
  rw [isAssociate_iff_exists_units] at h ⊢
  rcases h with ⟨u, v, rfl⟩
  refine ⟨u⁻¹, v⁻¹, ?_⟩
  simp [mul_assoc]

theorem IsAssociate.trans {X Y Z : M2NatNz} (hXY : IsAssociate X Y) (hYZ : IsAssociate Y Z) :
    IsAssociate X Z := by
  rw [isAssociate_iff_exists_units] at hXY hYZ ⊢
  rcases hXY with ⟨u₁, v₁, rfl⟩
  rcases hYZ with ⟨u₂, v₂, rfl⟩
  refine ⟨u₂ * u₁, v₁ * v₂, ?_⟩
  simp [mul_assoc]

theorem IsAssociate.irreducible_iff {X Y : M2NatNz} (h : IsAssociate X Y) :
    Irreducible X ↔ Irreducible Y := by
  rcases (isAssociate_iff_exists_units X Y).mp h with ⟨u, v, rfl⟩
  rw [irreducible_mul_units, irreducible_units_mul]

theorem irreducible_transposeM2_iff (X : M2NatNz) :
    Irreducible (transposeM2 X) ↔ Irreducible X := by
  have helper : ∀ A : M2NatNz, Irreducible A → Irreducible (transposeM2 A) := by
    intro A hA
    rw [irreducible_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · intro hu
      apply hA.1
      rcases (isUnit_m2NatNz_iff (transposeM2 A)).mp hu with h1 | hJ
      · have : A = 1 := by
          calc A = transposeM2 (transposeM2 A) := (transposeM2_transposeM2 A).symm
            _ = transposeM2 1 := by rw [h1]
            _ = 1 := transposeM2_one
        simp [this]
      · have : A = exchangeMatrix := by
          calc A = transposeM2 (transposeM2 A) := (transposeM2_transposeM2 A).symm
            _ = transposeM2 exchangeMatrix := by rw [hJ]
            _ = exchangeMatrix := transposeM2_exchangeMatrix
        simp [this]
    · intro a b hab
      have hA_eq : A = transposeM2 b * transposeM2 a := by
        calc A = transposeM2 (transposeM2 A) := (transposeM2_transposeM2 A).symm
          _ = transposeM2 (a * b) := by rw [hab]
          _ = transposeM2 b * transposeM2 a := transposeM2_mul a b
      rcases hA.2 hA_eq with htb | hta
      · right
        rw [isUnit_m2NatNz_iff] at htb ⊢
        rcases htb with h1 | hJ
        · left
          calc b = transposeM2 (transposeM2 b) := (transposeM2_transposeM2 b).symm
            _ = transposeM2 1 := by rw [h1]
            _ = 1 := transposeM2_one
        · right
          calc b = transposeM2 (transposeM2 b) := (transposeM2_transposeM2 b).symm
            _ = transposeM2 exchangeMatrix := by rw [hJ]
            _ = exchangeMatrix := transposeM2_exchangeMatrix
      · left
        rw [isUnit_m2NatNz_iff] at hta ⊢
        rcases hta with h1 | hJ
        · left
          calc a = transposeM2 (transposeM2 a) := (transposeM2_transposeM2 a).symm
            _ = transposeM2 1 := by rw [h1]
            _ = 1 := transposeM2_one
        · right
          calc a = transposeM2 (transposeM2 a) := (transposeM2_transposeM2 a).symm
            _ = transposeM2 exchangeMatrix := by rw [hJ]
            _ = exchangeMatrix := transposeM2_exchangeMatrix
  refine ⟨fun h => ?_, helper X⟩
  simpa [transposeM2_transposeM2] using helper (transposeM2 X) h

/-! ### Relatively Prime Adjacent Entries -/

/-- A `2 × 2` matrix over `ℕ` has relatively prime adjacent entries if every row and every
column has coprime entries. -/
@[expose, nolint defsWithUnderscore]
def RelPrimeAdjacent (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  Nat.Coprime (A 0 0) (A 0 1) ∧ Nat.Coprime (A 1 0) (A 1 1) ∧
    Nat.Coprime (A 0 0) (A 1 0) ∧ Nat.Coprime (A 0 1) (A 1 1)

theorem relPrimeAdjacent_def (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RelPrimeAdjacent A ↔ Nat.Coprime (A 0 0) (A 0 1) ∧ Nat.Coprime (A 1 0) (A 1 1) ∧
      Nat.Coprime (A 0 0) (A 1 0) ∧ Nat.Coprime (A 0 1) (A 1 1) :=
  Iff.rfl

theorem relPrimeAdjacent_iff_coprime_mul (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RelPrimeAdjacent A ↔ Nat.Coprime (A 0 1 * A 1 0) (A 0 0 * A 1 1) := by
  rw [relPrimeAdjacent_def, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, Nat.coprime_comm (m := A 0 1) (n := A 0 0),
    Nat.coprime_comm (m := A 1 0) (n := A 0 0), Nat.coprime_comm (m := A 1 1) (n := A 1 0)]
  tauto

theorem relPrimeAdjacent_transpose (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RelPrimeAdjacent A.transpose ↔ RelPrimeAdjacent A := by
  rw [relPrimeAdjacent_iff_coprime_mul, relPrimeAdjacent_iff_coprime_mul]
  simp [mul_comm]

theorem relPrimeAdjacent_exchange_mul (X : M2NatNz) :
    RelPrimeAdjacent (exchangeMatrix * X).1 ↔ RelPrimeAdjacent X.1 := by
  rw [relPrimeAdjacent_iff_coprime_mul, relPrimeAdjacent_iff_coprime_mul]
  have h00 : (exchangeMatrix * X).1 0 0 = X.1 1 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (exchangeMatrix * X).1 0 1 = X.1 1 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11, Nat.coprime_comm]
  simp [mul_comm]

theorem relPrimeAdjacent_mul_exchange (X : M2NatNz) :
    RelPrimeAdjacent (X * exchangeMatrix).1 ↔ RelPrimeAdjacent X.1 := by
  rw [relPrimeAdjacent_iff_coprime_mul, relPrimeAdjacent_iff_coprime_mul]
  have h00 : (X * exchangeMatrix).1 0 0 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (X * exchangeMatrix).1 0 1 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (X * exchangeMatrix).1 1 0 = X.1 1 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (X * exchangeMatrix).1 1 1 = X.1 1 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11, Nat.coprime_comm, mul_comm (X.1 0 1) (X.1 1 0)]

theorem IsAssociate.relPrimeAdjacent_iff {X Y : M2NatNz} (h : IsAssociate X Y) :
    RelPrimeAdjacent X.1 ↔ RelPrimeAdjacent Y.1 := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact (relPrimeAdjacent_exchange_mul X).symm
  · exact (relPrimeAdjacent_mul_exchange X).symm
  · rw [relPrimeAdjacent_mul_exchange, relPrimeAdjacent_exchange_mul]

theorem relPrimeAdjacent_one : RelPrimeAdjacent (1 : M2NatNz).1 := by
  simp [relPrimeAdjacent_iff_coprime_mul]

theorem relPrimeAdjacent_exchange : RelPrimeAdjacent exchangeMatrix.1 := by
  simp [relPrimeAdjacent_iff_coprime_mul]

/-! ### Divisor-Closed Subsets and Bisymmetric Matrices -/

/-- A subset `T` of a monoid `M` is divisor-closed if every factorization of an element of `T`
has both factors in `T`. -/
@[expose, nolint defsWithUnderscore]
def IsDivisorClosed {M : Type*} [Monoid M] (T : Set M) : Prop :=
  ∀ x ∈ T, ∀ a b : M, x = a * b → a ∈ T ∧ b ∈ T

theorem isDivisorClosed_def {M : Type*} [Monoid M] (T : Set M) :
    IsDivisorClosed T ↔ ∀ x ∈ T, ∀ a b : M, x = a * b → a ∈ T ∧ b ∈ T :=
  Iff.rfl

/-- An atom within a divisor-closed subset `T` of `M2NatNz` is irreducible in all of `M2NatNz`. -/
theorem irreducible_of_isDivisorClosed {T : Set M2NatNz} (hT : IsDivisorClosed T)
    {X : M2NatNz} (hXT : X ∈ T) (hnu : ¬IsUnit X)
    (hirr : ∀ A ∈ T, ∀ B ∈ T, X = A * B → IsUnit A ∨ IsUnit B) :
    Irreducible X := by
  rw [irreducible_iff]
  refine ⟨hnu, fun a b hab => ?_⟩
  obtain ⟨ha, hb⟩ := hT X hXT a b hab
  exact hirr a ha b hb hab

/-- A `2 × 2` matrix is bisymmetric if its main diagonal entries are equal and its off-diagonal
entries are equal. -/
@[expose, nolint defsWithUnderscore]
def Bisym (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  A 0 0 = A 1 1 ∧ A 0 1 = A 1 0

@[grind =]
theorem bisym_def (A : Matrix (Fin 2) (Fin 2) ℕ) :
    Bisym A ↔ A 0 0 = A 1 1 ∧ A 0 1 = A 1 0 :=
  Iff.rfl

/-- Construct the `2 × 2` bisymmetric matrix `!![x, y; y, x]`. -/
@[expose, nolint defsWithUnderscore]
def bisymMatrix (x y : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![x, y; y, x]

@[grind =]
theorem bisymMatrix_def (x y : ℕ) : bisymMatrix x y = !![x, y; y, x] :=
  rfl

@[simp, grind =]
theorem bisymMatrix_zero_zero (x y : ℕ) : bisymMatrix x y 0 0 = x :=
  rfl

@[simp, grind =]
theorem bisymMatrix_zero_one (x y : ℕ) : bisymMatrix x y 0 1 = y :=
  rfl

@[simp, grind =]
theorem bisymMatrix_one_zero (x y : ℕ) : bisymMatrix x y 1 0 = y :=
  rfl

@[simp, grind =]
theorem bisymMatrix_one_one (x y : ℕ) : bisymMatrix x y 1 1 = x :=
  rfl

@[simp]
theorem bisym_bisymMatrix (x y : ℕ) : Bisym (bisymMatrix x y) := by
  simp [bisym_def, bisymMatrix_def]

/-- Construct a bisymmetric matrix in `M2NatNz` from `x ≠ y`. -/
@[expose, nolint defsWithUnderscore]
def bisymM2 (x y : ℕ) (h : x ≠ y) : M2NatNz :=
  mk2 x y y x (by
    intro heq
    have hsq : (x : ℤ) ^ 2 = (y : ℤ) ^ 2 := by
      have : (x : ℤ) * x - (y : ℤ) * y = 0 := heq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxy | hxy
    · exact h (Int.ofNat.inj hxy)
    · omega)

@[simp, grind =]
theorem coe_bisymM2 (x y : ℕ) (h : x ≠ y) : (bisymM2 x y h).1 = bisymMatrix x y :=
  rfl

/-- The submonoid `ℬ` of bisymmetric matrices in `M2NatNz`. -/
@[expose, nolint defsWithUnderscore]
def bisymSubmonoid : Submonoid M2NatNz where
  carrier := {A | Bisym A.1}
  one_mem' := by simp [bisym_def]
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA0, hA1⟩
    rcases hB with ⟨hB0, hB1⟩
    simp only [Set.mem_ofPred_eq, bisym_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> rw [hA0, hA1, hB0, hB1] <;> ring

@[simp, grind =]
theorem mem_bisymSubmonoid_iff (A : M2NatNz) : A ∈ bisymSubmonoid ↔ Bisym A.1 :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance : CommMonoid bisymSubmonoid where
  mul_comm A B := by
    ext i j
    rcases A.2 with ⟨hA0, hA1⟩
    rcases B.2 with ⟨hB0, hB1⟩
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change A.1.1 0 0 * B.1.1 0 0 + A.1.1 0 1 * B.1.1 1 0 =
        B.1.1 0 0 * A.1.1 0 0 + B.1.1 0 1 * A.1.1 1 0
      rw [hA1, hB1]; ring
    · change A.1.1 0 0 * B.1.1 0 1 + A.1.1 0 1 * B.1.1 1 1 =
        B.1.1 0 0 * A.1.1 0 1 + B.1.1 0 1 * A.1.1 1 1
      rw [hA0, hB0]; ring
    · change A.1.1 1 0 * B.1.1 0 0 + A.1.1 1 1 * B.1.1 1 0 =
        B.1.1 1 0 * A.1.1 0 0 + B.1.1 1 1 * A.1.1 1 0
      rw [hA0, hB0]; ring
    · change A.1.1 1 0 * B.1.1 0 1 + A.1.1 1 1 * B.1.1 1 1 =
        B.1.1 1 0 * A.1.1 0 1 + B.1.1 1 1 * A.1.1 1 1
      rw [hA1, hB1]; ring

/-- The set `ℬ*` of bisymmetric matrices in `M2NatNz` with relatively prime entries. -/
@[expose, nolint defsWithUnderscore]
def bisymStarSet : Set M2NatNz :=
  {A | Bisym A.1 ∧ Nat.Coprime (A.1 0 0) (A.1 0 1)}

@[simp, grind =]
theorem mem_bisymStarSet_iff (A : M2NatNz) :
    A ∈ bisymStarSet ↔ Bisym A.1 ∧ Nat.Coprime (A.1 0 0) (A.1 0 1) :=
  Iff.rfl

/-- Concrete factorization example showing `![![15, 10], ![10, 15]]` factors into non-bisymmetric
matrices and into a scalar multiple of a bisymmetric matrix. -/
theorem example_eq1factor :
    !![15, 10; 10, 15] = !![1, 2; 3, 1] * !![1, 4; 7, 3] ∧
      !![15, 10; 10, 15] = !![5, 0; 0, 5] * !![3, 2; 2, 3] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- The submonoid `ℬ` of bisymmetric matrices is not divisor-closed in `M2NatNz`. -/
theorem not_isDivisorClosed_bisymSubmonoid :
    ¬IsDivisorClosed (bisymSubmonoid : Set M2NatNz) := by
  intro h
  let X : M2NatNz := bisymM2 15 10 (by decide)
  let A : M2NatNz := mk2 1 2 3 1 (by decide)
  let B : M2NatNz := mk2 1 4 7 3 (by decide)
  have hX : X ∈ (bisymSubmonoid : Set M2NatNz) := bisym_bisymMatrix 15 10
  have hmul : X = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hA := (h X hX A B hmul).1
  rw [SetLike.mem_coe, mem_bisymSubmonoid_iff, bisym_def] at hA
  have h01 : A.1 0 1 = A.1 1 0 := hA.2
  simp [A, mk2] at h01

/-- `ℬ*` is not closed under multiplication. -/
theorem example_bisymStar_not_mul_closed :
    let A := bisymM2 3 1 (by decide)
    let B := bisymM2 1 5 (by decide)
    A ∈ bisymStarSet ∧ B ∈ bisymStarSet ∧ A * B ∉ bisymStarSet := by
  refine ⟨⟨bisym_bisymMatrix 3 1, by decide⟩, ⟨bisym_bisymMatrix 1 5, by decide⟩, ?_⟩
  intro hAB
  rw [mem_bisymStarSet_iff] at hAB
  have hcop := hAB.2
  have h00 : (bisymM2 3 1 (by decide) * bisymM2 1 5 (by decide)).1 0 0 = 8 := by decide
  have h01 : (bisymM2 3 1 (by decide) * bisymM2 1 5 (by decide)).1 0 1 = 16 := by decide
  rw [h00, h01] at hcop
  norm_num at hcop

/-- The consecutive-entry bisymmetric submonoid
`T = {bisymMatrix x (x + 1), bisymMatrix (x + 1) x}`. -/
@[expose, nolint defsWithUnderscore]
def consecutiveSubmonoid : Submonoid M2NatNz where
  carrier := {A | ∃ x : ℕ, A.1 = bisymMatrix x (x + 1) ∨ A.1 = bisymMatrix (x + 1) x}
  one_mem' := ⟨0, Or.inr (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨x, hx | hx⟩ <;> rcases hB with ⟨y, hy | hy⟩
    · refine ⟨2 * x * y + x + y, Or.inr ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, bisymMatrix] <;> ring
    · refine ⟨2 * x * y + x + y, Or.inl ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, bisymMatrix] <;> ring
    · refine ⟨2 * x * y + x + y, Or.inl ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, bisymMatrix] <;> ring
    · refine ⟨2 * x * y + x + y, Or.inr ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, bisymMatrix] <;> ring

@[simp, grind =]
theorem mem_consecutiveSubmonoid_iff (A : M2NatNz) :
    A ∈ consecutiveSubmonoid ↔
      ∃ x : ℕ, A.1 = bisymMatrix x (x + 1) ∨ A.1 = bisymMatrix (x + 1) x :=
  Iff.rfl

private theorem consecutive_mem_of_bounds {a b c d : ℕ}
    (hbd : (((a : ℤ) * d - b * c).natAbs) ≤ b + d)
    (hac : (((a : ℤ) * d - b * c).natAbs) ≤ a + c)
    (hdiff1 : a ≠ c) (hdiff2 : b ≠ d) (hsgn : a < c ↔ d < b) :
    a = d ∧ b = c ∧ (a = b + 1 ∨ b = a + 1) := by
  have h1 : c < a ↔ b < d := by omega
  rcases lt_or_gt_of_ne hdiff1 with hac_lt | hca_lt
  · have hdb_lt : d < b := hsgn.mp hac_lt
    obtain ⟨u, hu1_ge, rfl⟩ : ∃ u ≥ 1, c = a + u := ⟨c - a, by omega, by omega⟩
    obtain ⟨v, hv1_ge, rfl⟩ : ∃ v ≥ 1, b = d + v := ⟨b - d, by omega, by omega⟩
    have hdet_eq : ((a : ℤ) * d - ((d + v : ℕ) : ℤ) * ((a + u : ℕ) : ℤ)) =
        -((a : ℤ) * v + d * u + u * v) := by push_cast; ring
    have habs_eq : (((a : ℤ) * d - ((d + v : ℕ) : ℤ) * ((a + u : ℕ) : ℤ)).natAbs) =
        a * v + d * u + u * v := by
      rw [hdet_eq, Int.natAbs_neg]
      exact_mod_cast Int.natAbs_natCast (a * v + d * u + u * v)
    rw [habs_eq] at hbd hac
    have hu1 : u = 1 := by nlinarith
    have hv1 : v = 1 := by nlinarith
    subst hu1 hv1
    have had : a = d := by omega
    subst had
    exact ⟨rfl, rfl, Or.inr rfl⟩
  · have hbd_lt : b < d := h1.mp hca_lt
    obtain ⟨u, hu1_ge, rfl⟩ : ∃ u ≥ 1, a = c + u := ⟨a - c, by omega, by omega⟩
    obtain ⟨v, hv1_ge, rfl⟩ : ∃ v ≥ 1, d = b + v := ⟨d - b, by omega, by omega⟩
    have hdet_eq : (((c + u : ℕ) : ℤ) * ((b + v : ℕ) : ℤ) - (b : ℤ) * c) =
        (c : ℤ) * v + b * u + u * v := by push_cast; ring
    have habs_eq : ((((c + u : ℕ) : ℤ) * ((b + v : ℕ) : ℤ) - (b : ℤ) * c).natAbs) =
        c * v + b * u + u * v := by
      rw [hdet_eq]
      exact_mod_cast Int.natAbs_natCast (c * v + b * u + u * v)
    rw [habs_eq] at hbd hac
    have hu1 : u = 1 := by nlinarith
    have hv1 : v = 1 := by nlinarith
    subst hu1 hv1
    have hbc : b = c := by omega
    subst hbc
    exact ⟨rfl, rfl, Or.inl rfl⟩

private theorem consecutive_mem_of_matrix_eq {A : M2NatNz}
    (h : A.1 0 0 = A.1 1 1 ∧ A.1 0 1 = A.1 1 0 ∧
      (A.1 0 0 = A.1 0 1 + 1 ∨ A.1 0 1 = A.1 0 0 + 1)) :
    A ∈ consecutiveSubmonoid := by
  rcases h with ⟨h00, h01, h0 | h1⟩
  · refine ⟨A.1 0 1, Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bisymMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact h0
    · exact h01.symm
    · exact h00.symm.trans h0
  · refine ⟨A.1 0 0, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bisymMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact h1
    · exact h01.symm.trans h1
    · exact h00.symm

private theorem isDivisorClosed_consecutiveSubmonoid_aux {x : ℕ} {A B : M2NatNz}
    (hmul : bisymMatrix x (x + 1) = A.1 * B.1 ∨ bisymMatrix (x + 1) x = A.1 * B.1) :
    A ∈ consecutiveSubmonoid ∧ B ∈ consecutiveSubmonoid := by
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  let e := B.1 0 0
  let f := B.1 0 1
  let g := B.1 1 0
  let h := B.1 1 1
  have hdetA : (a : ℤ) * d - (b : ℤ) * c ≠ 0 := A.2
  have hdetB : (e : ℤ) * h - (f : ℤ) * g ≠ 0 := B.2
  have hentries :
      ((a : ℤ) * (e - f) + b * (g - h) = -1 ∧ (c : ℤ) * (e - f) + d * (g - h) = 1 ∧
        ((a : ℤ) - c) * e + (b - d) * g = -1 ∧ ((a : ℤ) - c) * f + (b - d) * h = 1) ∨
      ((a : ℤ) * (e - f) + b * (g - h) = 1 ∧ (c : ℤ) * (e - f) + d * (g - h) = -1 ∧
        ((a : ℤ) - c) * e + (b - d) * g = 1 ∧ ((a : ℤ) - c) * f + (b - d) * h = -1) := by
    rcases hmul with h1 | h1
    · left
      have h00 : a * e + b * g = x := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 0 0) h1.symm
      have h01 : a * f + b * h = x + 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 0 1) h1.symm
      have h10 : c * e + d * g = x + 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 1 0) h1.symm
      have h11 : c * f + d * h = x := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 1 1) h1.symm
      have z00 : (a : ℤ) * e + b * g = x := by exact_mod_cast h00
      have z01 : (a : ℤ) * f + b * h = x + 1 := by exact_mod_cast h01
      have z10 : (c : ℤ) * e + d * g = x + 1 := by exact_mod_cast h10
      have z11 : (c : ℤ) * f + d * h = x := by exact_mod_cast h11
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right
      have h00 : a * e + b * g = x + 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 0 0) h1.symm
      have h01 : a * f + b * h = x := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 0 1) h1.symm
      have h10 : c * e + d * g = x := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 1 0) h1.symm
      have h11 : c * f + d * h = x + 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix] using
          congrArg (fun M => M 1 1) h1.symm
      have z00 : (a : ℤ) * e + b * g = x + 1 := by exact_mod_cast h00
      have z01 : (a : ℤ) * f + b * h = x := by exact_mod_cast h01
      have z10 : (c : ℤ) * e + d * g = x := by exact_mod_cast h10
      have z11 : (c : ℤ) * f + d * h = x + 1 := by exact_mod_cast h11
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hA_eqs : ((a : ℤ) * d - b * c) * (e - f) = -(b + d) ∧
      ((a : ℤ) * d - b * c) * (g - h) = a + c ∨
      ((a : ℤ) * d - b * c) * (e - f) = b + d ∧
      ((a : ℤ) * d - b * c) * (g - h) = -(a + c) := by
    rcases hentries with ⟨hr1, hr2, _, _⟩ | ⟨hr1, hr2, _, _⟩
    · left
      constructor
      · calc ((a : ℤ) * d - b * c) * (e - f) =
            d * ((a : ℤ) * (e - f) + b * (g - h)) -
              b * ((c : ℤ) * (e - f) + d * (g - h)) := by ring
          _ = d * (-1) - b * 1 := by rw [hr1, hr2]
          _ = -(b + d) := by ring
      · calc ((a : ℤ) * d - b * c) * (g - h) =
            -c * ((a : ℤ) * (e - f) + b * (g - h)) +
              a * ((c : ℤ) * (e - f) + d * (g - h)) := by ring
          _ = -c * (-1) + a * 1 := by rw [hr1, hr2]
          _ = a + c := by ring
    · right
      constructor
      · calc ((a : ℤ) * d - b * c) * (e - f) =
            d * ((a : ℤ) * (e - f) + b * (g - h)) -
              b * ((c : ℤ) * (e - f) + d * (g - h)) := by ring
          _ = d * 1 - b * (-1) := by rw [hr1, hr2]
          _ = b + d := by ring
      · calc ((a : ℤ) * d - b * c) * (g - h) =
            -c * ((a : ℤ) * (e - f) + b * (g - h)) +
              a * ((c : ℤ) * (e - f) + d * (g - h)) := by ring
          _ = -c * 1 + a * (-1) := by rw [hr1, hr2]
          _ = -(a + c) := by ring
  have hB_eqs : ((a : ℤ) - c) * (e * h - f * g) = -(g + h) ∧
      ((b : ℤ) - d) * (e * h - f * g) = e + f ∨
      ((a : ℤ) - c) * (e * h - f * g) = g + h ∧
      ((b : ℤ) - d) * (e * h - f * g) = -(e + f) := by
    rcases hentries with ⟨_, _, hc1, hc2⟩ | ⟨_, _, hc1, hc2⟩
    · left
      constructor
      · calc ((a : ℤ) - c) * (e * h - f * g) =
            h * (((a : ℤ) - c) * e + (b - d) * g) -
              g * (((a : ℤ) - c) * f + (b - d) * h) := by ring
          _ = h * (-1) - g * 1 := by rw [hc1, hc2]
          _ = -(g + h) := by ring
      · calc ((b : ℤ) - d) * (e * h - f * g) =
            -f * (((a : ℤ) - c) * e + (b - d) * g) +
              e * (((a : ℤ) - c) * f + (b - d) * h) := by ring
          _ = -f * (-1) + e * 1 := by rw [hc1, hc2]
          _ = e + f := by ring
    · right
      constructor
      · calc ((a : ℤ) - c) * (e * h - f * g) =
            h * (((a : ℤ) - c) * e + (b - d) * g) -
              g * (((a : ℤ) - c) * f + (b - d) * h) := by ring
          _ = h * 1 - g * (-1) := by rw [hc1, hc2]
          _ = g + h := by ring
      · calc ((b : ℤ) - d) * (e * h - f * g) =
            -f * (((a : ℤ) - c) * e + (b - d) * g) +
              e * (((a : ℤ) - c) * f + (b - d) * h) := by ring
          _ = -f * 1 + e * (-1) := by rw [hc1, hc2]
          _ = -(e + f) := by ring
  have heq_sum_A : ((a : ℤ) + c) * (e - f) + (b + d) * (g - h) = 0 := by
    rcases hentries with ⟨hr1, hr2, _, _⟩ | ⟨hr1, hr2, _, _⟩ <;> linarith
  have heq_sum_B : ((a : ℤ) - c) * (e + f) + (b - d) * (g + h) = 0 := by
    rcases hentries with ⟨_, _, hc1, hc2⟩ | ⟨_, _, hc1, hc2⟩ <;> linarith
  have hac_pos : 0 < a + c := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    simp [ha0, hc0] at hdetA
  have hbd_pos : 0 < b + d := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hd0 : d = 0 := by omega
    simp [hb0, hd0] at hdetA
  have hef_pos : 0 < e + f := by
    by_contra h0
    have he0 : e = 0 := by omega
    have hf0 : f = 0 := by omega
    simp [he0, hf0] at hdetB
  have hgh_pos : 0 < g + h := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hh0 : h = 0 := by omega
    simp [hg0, hh0] at hdetB
  have hef_ne : e ≠ f := by
    intro heq
    have hmul0 : ((a : ℤ) * d - b * c) * (e - f) = 0 := by rw [heq]; ring
    rcases hA_eqs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hgh_ne : g ≠ h := by
    intro heq
    have hmul0 : ((a : ℤ) * d - b * c) * (g - h) = 0 := by rw [heq]; ring
    rcases hA_eqs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hac_ne : a ≠ c := by
    intro heq
    have hmul0 : ((a : ℤ) - c) * (e * h - f * g) = 0 := by rw [heq]; ring
    rcases hB_eqs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hbd_ne : b ≠ d := by
    intro heq
    have hmul0 : ((b : ℤ) - d) * (e * h - f * g) = 0 := by rw [heq]; ring
    rcases hB_eqs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hA_bd : (((a : ℤ) * d - b * c).natAbs) ≤ b + d := by
    have h1 : (((a : ℤ) * d - b * c).natAbs) * ((e : ℤ) - f).natAbs = b + d := by
      have hmul : (((a : ℤ) * d - b * c) * ((e : ℤ) - f)).natAbs = b + d := by
        rcases hA_eqs with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1, Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (b + d)
        · rw [h1]; exact_mod_cast Int.natAbs_natCast (b + d)
      simpa [Int.natAbs_mul] using hmul
    have hpos : 0 < ((e : ℤ) - f).natAbs := Int.natAbs_pos.mpr (by omega)
    nlinarith
  have hA_ac : (((a : ℤ) * d - b * c).natAbs) ≤ a + c := by
    have h1 : (((a : ℤ) * d - b * c).natAbs) * ((g : ℤ) - h).natAbs = a + c := by
      have hmul : (((a : ℤ) * d - b * c) * ((g : ℤ) - h)).natAbs = a + c := by
        rcases hA_eqs with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact_mod_cast Int.natAbs_natCast (a + c)
        · rw [h2, Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (a + c)
      simpa [Int.natAbs_mul] using hmul
    have hpos : 0 < ((g : ℤ) - h).natAbs := Int.natAbs_pos.mpr (by omega)
    nlinarith
  have hB_gh : (((e : ℤ) * h - g * f).natAbs) ≤ g + h := by
    have h1 : ((a : ℤ) - c).natAbs * (((e : ℤ) * h - f * g).natAbs) = g + h := by
      have hmul : (((a : ℤ) - c) * ((e : ℤ) * h - f * g)).natAbs = g + h := by
        rcases hB_eqs with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1, Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (g + h)
        · rw [h1]; exact_mod_cast Int.natAbs_natCast (g + h)
      simpa [Int.natAbs_mul] using hmul
    have hpos : 0 < ((a : ℤ) - c).natAbs := Int.natAbs_pos.mpr (by omega)
    have h1' : ((a : ℤ) - c).natAbs * (((e : ℤ) * h - g * f).natAbs) = g + h := by
      simpa only [mul_comm (f : ℤ) g] using h1
    nlinarith
  have hB_ef : (((e : ℤ) * h - g * f).natAbs) ≤ e + f := by
    have h1 : ((b : ℤ) - d).natAbs * (((e : ℤ) * h - f * g).natAbs) = e + f := by
      have hmul : (((b : ℤ) - d) * ((e : ℤ) * h - f * g)).natAbs = e + f := by
        rcases hB_eqs with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact_mod_cast Int.natAbs_natCast (e + f)
        · rw [h2, Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (e + f)
      simpa [Int.natAbs_mul] using hmul
    have hpos : 0 < ((b : ℤ) - d).natAbs := Int.natAbs_pos.mpr (by omega)
    have h1' : ((b : ℤ) - d).natAbs * (((e : ℤ) * h - g * f).natAbs) = e + f := by
      simpa only [mul_comm (f : ℤ) g] using h1
    nlinarith
  have hsgn_A : a < c ↔ d < b := by
    have hefZ : (0 : ℤ) < e + f := by exact_mod_cast hef_pos
    have hghZ : (0 : ℤ) < g + h := by exact_mod_cast hgh_pos
    constructor <;> intro hlt <;> nlinarith
  have hsgn_B : e < f ↔ h < g := by
    have hacZ : (0 : ℤ) < a + c := by exact_mod_cast hac_pos
    have hbdZ : (0 : ℤ) < b + d := by exact_mod_cast hbd_pos
    constructor <;> intro hlt <;> nlinarith
  have hA_res := consecutive_mem_of_bounds hA_bd hA_ac hac_ne hbd_ne hsgn_A
  have hB_res := consecutive_mem_of_bounds hB_gh hB_ef hef_ne hgh_ne hsgn_B
  refine ⟨consecutive_mem_of_matrix_eq hA_res, consecutive_mem_of_matrix_eq ?_⟩
  rcases hB_res with ⟨hB0, hB1, hB2⟩
  refine ⟨hB0, hB1.symm, ?_⟩
  change e = f + 1 ∨ f = e + 1
  rw [← hB1]
  exact hB2

/-- The consecutive-entry submonoid `T` is divisor-closed in `M2NatNz`. -/
theorem isDivisorClosed_consecutiveSubmonoid :
    IsDivisorClosed (consecutiveSubmonoid : Set M2NatNz) := by
  intro X hX A B hmul
  rcases hX with ⟨x, hx | hx⟩
  · have hmul' : bisymMatrix x (x + 1) = A.1 * B.1 := by
      rw [← hx, hmul, Submonoid.coe_mul]
    exact isDivisorClosed_consecutiveSubmonoid_aux (Or.inl hmul')
  · have hmul' : bisymMatrix (x + 1) x = A.1 * B.1 := by
      rw [← hx, hmul, Submonoid.coe_mul]
    exact isDivisorClosed_consecutiveSubmonoid_aux (Or.inr hmul')

/-- The consecutive-entry matrix `!![5, 4; 4, 5]` is not irreducible in `M2NatNz`,
as it factors as `!![1, 2; 2, 1] * !![1, 2; 2, 1]`. -/
theorem not_irreducible_bisymM2_5_4 :
    ¬Irreducible (bisymM2 5 4 (by decide)) := by
  let A : M2NatNz := bisymM2 1 2 (by decide)
  have hmul : bisymM2 5 4 (by decide) = A * A := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hnu : ¬IsUnit A := by
    rw [isUnit_m2NatNz_iff]
    rintro (h1 | hJ)
    · have h00 : A.1 0 0 = (1 : M2NatNz).1 0 0 := congrArg (fun M => M.1 0 0) h1
      change (1 : ℕ) = 1 at h00
      have h01 : A.1 0 1 = (1 : M2NatNz).1 0 1 := congrArg (fun M => M.1 0 1) h1
      change (2 : ℕ) = 0 at h01
      omega
    · have h00 : A.1 0 0 = exchangeMatrix.1 0 0 := congrArg (fun M => M.1 0 0) hJ
      simp [A] at h00
  intro hirr
  rcases (irreducible_iff.mp hirr).2 hmul with h | h <;> exact hnu h


/-! ### Row/Column Dominance and Balancing -/

/-- Row 0 dominates Row 1 in `A`. -/
@[expose, nolint defsWithUnderscore]
def RowDominant0 (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  A 1 0 ≤ A 0 0 ∧ A 1 1 ≤ A 0 1

/-- Row 0 dominates Row 1 in `A` iff `A 1 0 ≤ A 0 0` and `A 1 1 ≤ A 0 1`. -/
theorem rowDominant0_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RowDominant0 A ↔ A 1 0 ≤ A 0 0 ∧ A 1 1 ≤ A 0 1 :=
  Iff.rfl

/-- Row 1 dominates Row 0 in `A`. -/
@[expose, nolint defsWithUnderscore]
def RowDominant1 (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  A 0 0 ≤ A 1 0 ∧ A 0 1 ≤ A 1 1

/-- Row 1 dominates Row 0 in `A` iff `A 0 0 ≤ A 1 0` and `A 0 1 ≤ A 1 1`. -/
theorem rowDominant1_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RowDominant1 A ↔ A 0 0 ≤ A 1 0 ∧ A 0 1 ≤ A 1 1 :=
  Iff.rfl

/-- Neither row of `A` dominates the other. -/
@[expose, nolint defsWithUnderscore]
def RowBalanced (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  ¬RowDominant0 A ∧ ¬RowDominant1 A

/-- `A` is row-balanced iff neither row dominates the other. -/
theorem rowBalanced_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RowBalanced A ↔ ¬RowDominant0 A ∧ ¬RowDominant1 A :=
  Iff.rfl

/-- Neither column of `A` dominates the other. -/
@[expose, nolint defsWithUnderscore]
def ColBalanced (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  RowBalanced A.transpose

/-- `A` is column-balanced iff `A.transpose` is row-balanced. -/
theorem colBalanced_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    ColBalanced A ↔ RowBalanced A.transpose :=
  Iff.rfl

/-- `A` is both row-balanced and column-balanced. -/
@[expose, nolint defsWithUnderscore]
def DoublyBalanced (A : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  RowBalanced A ∧ ColBalanced A

/-- `A` is doubly-balanced iff it is both row-balanced and column-balanced. -/
theorem doublyBalanced_iff (A : Matrix (Fin 2) (Fin 2) ℕ) :
    DoublyBalanced A ↔ RowBalanced A ∧ ColBalanced A :=
  Iff.rfl

theorem rowBalanced_iff_lt (A : Matrix (Fin 2) (Fin 2) ℕ) :
    RowBalanced A ↔ (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1) ∨ (A 1 0 < A 0 0 ∧ A 0 1 < A 1 1) := by
  simp only [RowBalanced, RowDominant0, RowDominant1, not_and, not_le]
  omega

theorem colBalanced_iff_lt (A : Matrix (Fin 2) (Fin 2) ℕ) :
    ColBalanced A ↔ (A 0 0 < A 0 1 ∧ A 1 1 < A 1 0) ∨ (A 0 1 < A 0 0 ∧ A 1 0 < A 1 1) := by
  simpa [ColBalanced, Matrix.transpose_apply] using rowBalanced_iff_lt A.transpose

/-- `A` is doubly-balanced iff its two diagonal entries are strictly smaller than both
off-diagonal entries, or vice versa. -/
theorem doublyBalanced_iff_lt (A : Matrix (Fin 2) (Fin 2) ℕ) :
    DoublyBalanced A ↔
      (A 0 0 < A 0 1 ∧ A 0 0 < A 1 0 ∧ A 1 1 < A 0 1 ∧ A 1 1 < A 1 0) ∨
        (A 0 1 < A 0 0 ∧ A 1 0 < A 0 0 ∧ A 0 1 < A 1 1 ∧ A 1 0 < A 1 1) := by
  rw [DoublyBalanced, rowBalanced_iff_lt, colBalanced_iff_lt]
  omega

/-- Transposing a `2 × 2` matrix preserves `DoublyBalanced`. -/
theorem doublyBalanced_transpose (A : Matrix (Fin 2) (Fin 2) ℕ) :
    DoublyBalanced A.transpose ↔ DoublyBalanced A := by
  simp only [DoublyBalanced, ColBalanced, Matrix.transpose_transpose, and_comm]

/-- Left-multiplying by `exchangeMatrix` preserves `DoublyBalanced`. -/
theorem doublyBalanced_exchange_mul (X : M2NatNz) :
    DoublyBalanced (exchangeMatrix * X).1 ↔ DoublyBalanced X.1 := by
  have h00 : (exchangeMatrix * X).1 0 0 = X.1 1 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (exchangeMatrix * X).1 0 1 = X.1 1 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [doublyBalanced_iff_lt, doublyBalanced_iff_lt, h00, h01, h10, h11]
  tauto

/-- Right-multiplying by `exchangeMatrix` preserves `DoublyBalanced`. -/
theorem doublyBalanced_mul_exchange (X : M2NatNz) :
    DoublyBalanced (X * exchangeMatrix).1 ↔ DoublyBalanced X.1 := by
  have h00 : (X * exchangeMatrix).1 0 0 = X.1 0 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (X * exchangeMatrix).1 0 1 = X.1 0 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (X * exchangeMatrix).1 1 0 = X.1 1 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (X * exchangeMatrix).1 1 1 = X.1 1 0 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [doublyBalanced_iff_lt, doublyBalanced_iff_lt, h00, h01, h10, h11]
  tauto

theorem IsAssociate.doublyBalanced_iff {X Y : M2NatNz} (h : IsAssociate X Y) :
    DoublyBalanced X.1 ↔ DoublyBalanced Y.1 := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact (doublyBalanced_exchange_mul X).symm
  · exact (doublyBalanced_mul_exchange X).symm
  · rw [doublyBalanced_mul_exchange, doublyBalanced_exchange_mul]

/-- The identity matrix is doubly-balanced. -/
theorem doublyBalanced_one : DoublyBalanced (1 : M2NatNz).1 := by
  simp [doublyBalanced_iff_lt]

/-- The exchange matrix is doubly-balanced. -/
theorem doublyBalanced_exchange : DoublyBalanced exchangeMatrix.1 := by
  simp [doublyBalanced_iff_lt]

end Papers.arxiv_2606_14914
