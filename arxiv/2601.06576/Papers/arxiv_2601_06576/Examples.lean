module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Geetika Gudwani,
   Mohammadi El Hamdoui, "Commutativity criteria for prime rings with involution via pairs of
   endomorphisms", arXiv:2601.06576v2 (arXiv:2601.06576), https://arxiv.org/abs/2601.06576.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06576.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Star.Prod
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Examples 2.9, 2.10, and Joint Intended-Domain Non-Vacuity Witnesses

Formalizes the compiled examples of `arXiv:2601.06576v2` together with joint intended-domain
non-vacuity witnesses for the main commutativity criteria, all proved under standard Lean axioms:

- **Symplectic `2 × 2` matrices (`SymplecticMat2`)**: wraps `Matrix (Fin 2) (Fin 2) K` with
  ring operations (`instRingSymplecticMat2`), `symplecticMat2Equiv : SymplecticMat2 K ≃+*
  Matrix (Fin 2) (Fin 2) K`, and the symplectic involution `star X := ⟨X.val.adjugate⟩`
  (`instStarRingSymplecticMat2`, `(a b; c d)* = (d -b; -c a)`), avoiding any typeclass diamond
  with `Matrix.conjTranspose`.
- **Example 2.9 (`\label{example5.1}`, `example5_1`)**: on `SymplecticMat2 ℚ` with
  `symplecticSignEndo`, proves primality, `2`-torsion-freeness, involution of the first kind (with
  explicit characterization of `Set.center (SymplecticMat2 ℚ)` as scalar matrices over `ℚ`),
  nontriviality of `symplecticSignEndo`, satisfaction of `(A₁)`–`(A₄)`, and noncommutativity.
- **Example 2.10 (unlabelled `\begin{exa}`, `example5_2`)**: on `SymplecticMat2 ℚ × ℂ` with the
  product involution and zero endomorphisms, proves semiprimality, non-primality,
  `2`-torsion-freeness, involution of the second kind, satisfaction of `(A₁)`–`(A₄)`, and
  noncommutativity.
- **Joint non-vacuity witnesses**: `complex_conj_joint_witness` on `ℂ` with complex conjugation
  and `poly_complex_shift_joint_witness` on `Polynomial ℂ` (using the scoped `StarRing` instance
  `PolyStar.instStarRingPolyComplex`) with the shift endomorphism `p ↦ p.comp (Polynomial.X + 1)`.

## Main declarations

* `Papers.arxiv_2601_06576.SymplecticMat2`, `Papers.arxiv_2601_06576.instRingSymplecticMat2`,
  `Papers.arxiv_2601_06576.instStarRingSymplecticMat2`,
  `Papers.arxiv_2601_06576.symplecticMat2Equiv`
* `Papers.arxiv_2601_06576.symplecticSignEndo`, `Papers.arxiv_2601_06576.example5_1`
* `Papers.arxiv_2601_06576.example5_2`
* `Papers.arxiv_2601_06576.conjNonUnital`,
  `Papers.arxiv_2601_06576.complex_conj_joint_witness`
* `Papers.arxiv_2601_06576.PolyStar.instStarRingPolyComplex`,
  `Papers.arxiv_2601_06576.shiftEndo`,
  `Papers.arxiv_2601_06576.poly_complex_shift_joint_witness`

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  - Example 2.9 (`\label{example5.1}`, lines 553–578): `SymplecticMat2`, `symplecticSignEndo`,
    `symplecticMat2_rat_center`, `example5_1`.
  - Example 2.10 (unlabelled `\begin{exa}`, lines 580–582):
    `prod_symplecticMat2_rat_complex_isSemiprimeRing`,
    `prod_symplecticMat2_rat_complex_not_isPrimeRing`,
    `prod_symplecticMat2_rat_complex_isSecondKind`, `example5_2`.

## Formalization Notes

* **Scalar-set notation in `\label{example5.1}` (line 576)**: the source writes `a ∈ R` in the
  set-builder description of `Z(R)` for `R = M₂(ℚ)`, where scalar entries `a ∈ ℚ` are intended
  (`symplecticMat2_rat_center`).
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Symplectic `2 × 2` matrix wrapper `SymplecticMat2` -/

/-- `2 × 2` matrices over `K`, wrapped so that `StarRing (SymplecticMat2 K)` carries the
symplectic involution `X ↦ ⟨X.val.adjugate⟩` without colliding with `Matrix.conjTranspose`. -/
@[ext]
structure SymplecticMat2 (K : Type*) where
  /-- Underlying `2 × 2` matrix. -/
  val : Matrix (Fin 2) (Fin 2) K

section SymplecticRing

variable {K : Type*}

/-- Projection of `SymplecticMat2.mk` recovers the underlying matrix. -/
@[simp]
theorem SymplecticMat2.val_mk (A : Matrix (Fin 2) (Fin 2) K) :
    (⟨A⟩ : SymplecticMat2 K).val = A := rfl

variable [Ring K]

/-- Ring structure on `SymplecticMat2 K` inherited from `Matrix (Fin 2) (Fin 2) K`. -/
instance instRingSymplecticMat2 : Ring (SymplecticMat2 K) where
  add X Y := ⟨X.val + Y.val⟩
  add_assoc X Y Z := SymplecticMat2.ext (add_assoc X.val Y.val Z.val)
  zero := ⟨0⟩
  zero_add X := SymplecticMat2.ext (zero_add X.val)
  add_zero X := SymplecticMat2.ext (add_zero X.val)
  nsmul n X := ⟨n • X.val⟩
  nsmul_zero X := SymplecticMat2.ext (zero_nsmul X.val)
  nsmul_succ n X := SymplecticMat2.ext (succ_nsmul X.val n)
  neg X := ⟨-X.val⟩
  sub X Y := ⟨X.val - Y.val⟩
  sub_eq_add_neg X Y := SymplecticMat2.ext (sub_eq_add_neg X.val Y.val)
  zsmul z X := ⟨z • X.val⟩
  zsmul_zero' X := SymplecticMat2.ext (zero_zsmul X.val)
  zsmul_succ' n X := SymplecticMat2.ext <| by
    change ((n.succ : ℤ) • X.val) = (n : ℤ) • X.val + X.val
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul_neg' n X := SymplecticMat2.ext <| by
    change (Int.negSucc n • X.val) = -((n.succ : ℤ) • X.val)
    rw [Int.negSucc_eq, neg_smul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  neg_add_cancel X := SymplecticMat2.ext (neg_add_cancel X.val)
  add_comm X Y := SymplecticMat2.ext (add_comm X.val Y.val)
  left_distrib X Y Z := SymplecticMat2.ext (left_distrib X.val Y.val Z.val)
  right_distrib X Y Z := SymplecticMat2.ext (right_distrib X.val Y.val Z.val)
  zero_mul X := SymplecticMat2.ext (zero_mul X.val)
  mul_zero X := SymplecticMat2.ext (mul_zero X.val)
  mul X Y := ⟨X.val * Y.val⟩
  mul_assoc X Y Z := SymplecticMat2.ext (mul_assoc X.val Y.val Z.val)
  one := ⟨1⟩
  one_mul X := SymplecticMat2.ext (one_mul X.val)
  mul_one X := SymplecticMat2.ext (mul_one X.val)
  npow n X := ⟨X.val ^ n⟩
  npow_zero X := SymplecticMat2.ext (pow_zero X.val)
  npow_succ n X := SymplecticMat2.ext (pow_succ X.val n)
  natCast n := ⟨n⟩
  natCast_zero := SymplecticMat2.ext Nat.cast_zero
  natCast_succ n := SymplecticMat2.ext (Nat.cast_succ n)
  intCast z := ⟨z⟩
  intCast_ofNat n := SymplecticMat2.ext (Int.cast_natCast n)
  intCast_negSucc n := SymplecticMat2.ext (Int.cast_negSucc n)

/-- Underlying matrix of `0 : SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_zero : (0 : SymplecticMat2 K).val = 0 := by rfl

/-- Underlying matrix of `1 : SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_one : (1 : SymplecticMat2 K).val = 1 := by rfl

/-- Underlying matrix of `X + Y` in `SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_add (X Y : SymplecticMat2 K) :
    (X + Y).val = X.val + Y.val := by rfl

/-- Underlying matrix of `-X` in `SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_neg (X : SymplecticMat2 K) : (-X).val = -X.val := by rfl

/-- Underlying matrix of `X - Y` in `SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_sub (X Y : SymplecticMat2 K) :
    (X - Y).val = X.val - Y.val := by rfl

/-- Underlying matrix of `X * Y` in `SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_mul (X Y : SymplecticMat2 K) :
    (X * Y).val = X.val * Y.val := by rfl

/-- Underlying matrix of `n • X` in `SymplecticMat2 K`. -/
theorem SymplecticMat2.val_nsmul (n : ℕ) (X : SymplecticMat2 K) :
    (n • X).val = n • X.val := by rfl

/-- Underlying matrix of `z • X` in `SymplecticMat2 K`. -/
theorem SymplecticMat2.val_zsmul (z : ℤ) (X : SymplecticMat2 K) :
    (z • X).val = z • X.val := by rfl

/-- Underlying matrix of `(n : SymplecticMat2 K)`. -/
@[simp]
theorem SymplecticMat2.val_natCast (n : ℕ) : (n : SymplecticMat2 K).val = n := by rfl

/-- Underlying matrix of `(z : SymplecticMat2 K)`. -/
@[simp]
theorem SymplecticMat2.val_intCast (z : ℤ) : (z : SymplecticMat2 K).val = z := by rfl

/-- Underlying matrix of `X ^ n` in `SymplecticMat2 K`. -/
@[simp]
theorem SymplecticMat2.val_pow (X : SymplecticMat2 K) (n : ℕ) :
    (X ^ n).val = X.val ^ n := by rfl

/-- Canonical ring isomorphism identifying `SymplecticMat2 K` with `Matrix (Fin 2) (Fin 2) K`. -/
def symplecticMat2Equiv : SymplecticMat2 K ≃+* Matrix (Fin 2) (Fin 2) K where
  toFun X := X.val
  invFun A := ⟨A⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Forward application of `symplecticMat2Equiv` projects `.val`. -/
@[simp]
theorem symplecticMat2Equiv_apply (X : SymplecticMat2 K) :
    symplecticMat2Equiv X = X.val := by rfl

/-- Inverse application of `symplecticMat2Equiv` wraps a `2 × 2` matrix. -/
@[simp]
theorem symplecticMat2Equiv_symm_apply (A : Matrix (Fin 2) (Fin 2) K) :
    symplecticMat2Equiv.symm A = ⟨A⟩ := by rfl

end SymplecticRing

section SymplecticStar

variable {K : Type*} [CommRing K]

private theorem adjugate_fin_two_apply (A : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    A.adjugate i j =
      if i = 0 then (if j = 0 then A 1 1 else -A 0 1)
      else (if j = 0 then -A 1 0 else A 0 0) := by
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> rfl

/-- Symplectic `StarRing` structure on `SymplecticMat2 K` given by the `2 × 2` adjugate
`X ↦ ⟨X.val.adjugate⟩`. -/
instance instStarRingSymplecticMat2 : StarRing (SymplecticMat2 K) where
  star X := ⟨X.val.adjugate⟩
  star_involutive X := by
    refine SymplecticMat2.ext ?_
    simpa only [Fintype.card_fin, Nat.sub_self, pow_zero, one_smul] using
      Matrix.adjugate_adjugate' X.val
  star_mul X Y := SymplecticMat2.ext (Matrix.adjugate_mul_distrib X.val Y.val)
  star_add X Y := by
    refine SymplecticMat2.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two_apply] <;> ring

/-- Underlying matrix of `star X` in `SymplecticMat2 K` is the `2 × 2` adjugate. -/
@[simp]
theorem SymplecticMat2.val_star (X : SymplecticMat2 K) :
    (star X).val = X.val.adjugate := by rfl

/-- Explicit entry formula `(a b; c d)* = (d -b; -c a)` for the symplectic involution. -/
theorem SymplecticMat2.val_star_apply (X : SymplecticMat2 K) (i j : Fin 2) :
    (star X).val i j =
      if i = 0 then (if j = 0 then X.val 1 1 else -X.val 0 1)
      else (if j = 0 then -X.val 1 0 else X.val 0 0) :=
  adjugate_fin_two_apply X.val i j

/-- In `SymplecticMat2 K`, `X * star X = ⟨X.val.det • 1⟩`. -/
theorem SymplecticMat2.mul_star_eq_det_smul_one (X : SymplecticMat2 K) :
    X * star X = ⟨X.val.det • (1 : Matrix (Fin 2) (Fin 2) K)⟩ :=
  SymplecticMat2.ext (Matrix.mul_adjugate X.val)

/-- In `SymplecticMat2 K`, `star X * X = ⟨X.val.det • 1⟩`. -/
theorem SymplecticMat2.star_mul_eq_det_smul_one (X : SymplecticMat2 K) :
    star X * X = ⟨X.val.det • (1 : Matrix (Fin 2) (Fin 2) K)⟩ :=
  SymplecticMat2.ext (Matrix.adjugate_mul X.val)

end SymplecticStar

/-! ### 2. Example 2.9 (`\label{example5.1}`: `SymplecticMat2 ℚ` with sign-flip endomorphism) -/

/-- Sign-flip conjugation endomorphism `(a b; c d) ↦ (a -b; -c d)` on `SymplecticMat2 ℚ`. -/
def symplecticSignEndo : SymplecticMat2 ℚ →ₙ+* SymplecticMat2 ℚ where
  toFun X := ⟨Matrix.of fun i j ↦ if i = j then X.val i j else -X.val i j⟩
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Entrywise formula for `symplecticSignEndo`. -/
@[simp]
theorem val_symplecticSignEndo (X : SymplecticMat2 ℚ) (i j : Fin 2) :
    (symplecticSignEndo X).val i j = if i = j then X.val i j else -X.val i j := by rfl

private theorem scalar_mem_center_symplecticMat2 (a : ℚ) :
    (⟨a • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ : SymplecticMat2 ℚ) ∈
      Set.center (SymplecticMat2 ℚ) := by
  refine Semigroup.mem_center_iff.mpr fun Y ↦ SymplecticMat2.ext ?_
  simp only [SymplecticMat2.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- `SymplecticMat2 ℚ` is a prime ring. -/
theorem symplecticMat2_rat_isPrimeRing : IsPrimeRing (SymplecticMat2 ℚ) := by
  have hM : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    isPrimeRing_iff_isPrime_bot.mpr TwoSidedIdeal.isPrime_bot_matrix_rat
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero] at hM ⊢
  refine ⟨symplecticMat2Equiv.symm.injective.nontrivial, fun a b hab ↦ ?_⟩
  have hab' : ∀ s : Matrix (Fin 2) (Fin 2) ℚ,
      symplecticMat2Equiv a * s * symplecticMat2Equiv b = 0 := fun s ↦ by
    obtain ⟨r, rfl⟩ := symplecticMat2Equiv.surjective s
    rw [← map_mul, ← map_mul, hab r, map_zero]
  exact (hM.2 _ _ hab').imp
    (fun ha ↦ symplecticMat2Equiv.injective (ha.trans (map_zero _).symm))
    (fun hb ↦ symplecticMat2Equiv.injective (hb.trans (map_zero _).symm))

/-- `SymplecticMat2 ℚ` is `2`-torsion-free. -/
theorem symplecticMat2_rat_isNTorsionFree_two : Ring.IsNTorsionFree 2 (SymplecticMat2 ℚ) := by
  rw [Ring.isNTorsionFree_two_iff]
  intro X hX
  ext i j
  have hij := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val i j) hX
  simp only [two_nsmul, SymplecticMat2.val_add, SymplecticMat2.val_zero, Matrix.add_apply,
    Matrix.zero_apply] at hij ⊢
  linarith

/-- The center of `SymplecticMat2 ℚ` consists precisely of rational scalar matrices `a • 1`
(`a : ℚ`). -/
theorem symplecticMat2_rat_center :
    Set.center (SymplecticMat2 ℚ) =
      Set.range (fun a : ℚ ↦ (⟨a • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ : SymplecticMat2 ℚ)) := by
  ext X
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hc := Semigroup.mem_center_iff.mp hX
    let E00 : SymplecticMat2 ℚ :=
      ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0⟩
    let E01 : SymplecticMat2 ℚ :=
      ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0⟩
    have h00 := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val 0 1) (hc E00)
    have h10 := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val 1 0) (hc E00)
    have hdiag := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val 0 1) (hc E01)
    simp only [E00, E01, SymplecticMat2.val_mul, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, and_true, and_false,
      true_and, false_and, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at h00 h10 hdiag
    refine ⟨X.val 0 0, SymplecticMat2.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10.symm, hdiag]
  · rintro ⟨a, rfl⟩
    exact scalar_mem_center_symplecticMat2 a

/-- The symplectic involution on `SymplecticMat2 ℚ` is of the first kind. -/
theorem symplecticMat2_rat_isFirstKind : StarRing.IsFirstKind (SymplecticMat2 ℚ) := by
  rw [StarRing.isFirstKind_iff, symplecticMat2_rat_center]
  rintro _ ⟨a, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SymplecticMat2.val_star_apply]

private theorem symplecticMat2_rat_not_comm :
    ¬ ∀ X Y : SymplecticMat2 ℚ, X * Y = Y * X := by
  intro hcomm
  let E00 : SymplecticMat2 ℚ :=
    ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0⟩
  let E01 : SymplecticMat2 ℚ :=
    ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0⟩
  have h01 := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val 0 1) (hcomm E00 E01)
  simp [E00, E01, Matrix.mul_apply] at h01

/-- `SymplecticMat2 ℚ` is a `2`-torsion-free prime ring whose involution is of the first kind
(not of the second kind), admitting the nontrivial endomorphism `symplecticSignEndo` satisfying
`(A₁)`–`(A₄)`, yet it is noncommutative. -/
theorem example5_1 :
    IsPrimeRing (SymplecticMat2 ℚ) ∧
      Ring.IsNTorsionFree 2 (SymplecticMat2 ℚ) ∧
      StarRing.IsFirstKind (SymplecticMat2 ℚ) ∧
      ¬ StarRing.IsSecondKind (SymplecticMat2 ℚ) ∧
      Set.center (SymplecticMat2 ℚ) =
        Set.range (fun a : ℚ ↦ (⟨a • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ : SymplecticMat2 ℚ)) ∧
      symplecticSignEndo ≠ NonUnitalRingHom.id (SymplecticMat2 ℚ) ∧
      CondA1 symplecticSignEndo symplecticSignEndo ∧
      CondA2 symplecticSignEndo symplecticSignEndo ∧
      CondA3 symplecticSignEndo symplecticSignEndo ∧
      CondA4 symplecticSignEndo symplecticSignEndo ∧
      ¬ ∀ X Y : SymplecticMat2 ℚ, X * Y = Y * X := by
  have h1st : StarRing.IsFirstKind (SymplecticMat2 ℚ) := symplecticMat2_rat_isFirstKind
  have hn2nd : ¬ StarRing.IsSecondKind (SymplecticMat2 ℚ) := fun h2nd ↦
    StarRing.not_isFirstKind_and_isSecondKind (SymplecticMat2 ℚ) ⟨h1st, h2nd⟩
  have hne_id : symplecticSignEndo ≠ NonUnitalRingHom.id (SymplecticMat2 ℚ) := by
    intro heq
    let E01 : SymplecticMat2 ℚ :=
      ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0⟩
    have h01 := congrArg (fun f : SymplecticMat2 ℚ →ₙ+* SymplecticMat2 ℚ ↦ (f E01).val 0 1) heq
    simp [E01] at h01
    linarith
  have hfix_scalar : ∀ a : ℚ,
      symplecticSignEndo ⟨a • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ =
        ⟨a • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ := fun a ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmap_mul_star : ∀ X : SymplecticMat2 ℚ,
      symplecticSignEndo X * symplecticSignEndo (star X) =
        ⟨X.val.det • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩ := fun X ↦ by
    rw [← map_mul, SymplecticMat2.mul_star_eq_det_smul_one, hfix_scalar]
  have hA1 : CondA1 symplecticSignEndo symplecticSignEndo := condA1_iff.mpr fun X ↦ by
    rw [hmap_mul_star, SymplecticMat2.mul_star_eq_det_smul_one, sub_self]
    exact zero_mem_center
  have hA2 : CondA2 symplecticSignEndo symplecticSignEndo := condA2_iff.mpr fun X ↦ by
    rw [hmap_mul_star, SymplecticMat2.mul_star_eq_det_smul_one]
    exact Set.add_mem_center (scalar_mem_center_symplecticMat2 _)
      (scalar_mem_center_symplecticMat2 _)
  have hA3 : CondA3 symplecticSignEndo symplecticSignEndo := condA3_iff.mpr fun X ↦ by
    rw [hmap_mul_star, SymplecticMat2.star_mul_eq_det_smul_one, sub_self]
    exact zero_mem_center
  have hA4 : CondA4 symplecticSignEndo symplecticSignEndo := condA4_iff.mpr fun X ↦ by
    rw [hmap_mul_star, SymplecticMat2.star_mul_eq_det_smul_one]
    exact Set.add_mem_center (scalar_mem_center_symplecticMat2 _)
      (scalar_mem_center_symplecticMat2 _)
  exact ⟨symplecticMat2_rat_isPrimeRing, symplecticMat2_rat_isNTorsionFree_two,
    h1st, hn2nd, symplecticMat2_rat_center, hne_id, hA1, hA2, hA3, hA4,
    symplecticMat2_rat_not_comm⟩

/-! ### 3. Example 2.10 (unlabelled `\begin{exa}`: `SymplecticMat2 ℚ × ℂ` semiprime product) -/

/-- `SymplecticMat2 ℚ × ℂ` is a semiprime ring. -/
theorem prod_symplecticMat2_rat_complex_isSemiprimeRing :
    IsSemiprimeRing (SymplecticMat2 ℚ × ℂ) := by
  have hS1 : IsSemiprimeRing (SymplecticMat2 ℚ) :=
    @IsPrimeRing.toIsSemiprimeRing _ _ symplecticMat2_rat_isPrimeRing
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hS1 ⊢
  intro a ha
  have h1 : a.1 = 0 := hS1 a.1 fun r₁ ↦ by
    have := congrArg Prod.fst (ha (r₁, 0))
    simpa using this
  have h2 : a.2 = 0 := by
    have := congrArg Prod.snd (ha (0, 1))
    simp only [Prod.snd_mul, mul_one, Prod.snd_zero, mul_self_eq_zero] at this
    exact this
  exact Prod.ext h1 h2

/-- `SymplecticMat2 ℚ × ℂ` is not a prime ring. -/
theorem prod_symplecticMat2_rat_complex_not_isPrimeRing :
    ¬ IsPrimeRing (SymplecticMat2 ℚ × ℂ) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  rintro ⟨_, h⟩
  have h0 : ∀ r : SymplecticMat2 ℚ × ℂ, (1, (0 : ℂ)) * r * (0, (1 : ℂ)) = 0 := fun r ↦
    Prod.ext (by simp) (by simp)
  rcases h (1, 0) (0, 1) h0 with h1 | h2
  · have h00 := congrArg (fun M : SymplecticMat2 ℚ ↦ M.val 0 0) (congrArg Prod.fst h1)
    simp at h00
  · have h00 := congrArg Prod.snd h2
    simp at h00

/-- The product involution on `SymplecticMat2 ℚ × ℂ` is of the second kind. -/
theorem prod_symplecticMat2_rat_complex_isSecondKind :
    StarRing.IsSecondKind (SymplecticMat2 ℚ × ℂ) := by
  refine StarRing.isSecondKind_iff.mpr ⟨(0, Complex.I), ?_, ?_⟩
  · refine Semigroup.mem_center_iff.mpr fun ⟨Y, v⟩ ↦ Prod.ext ?_ ?_
    · simp
    · exact mul_comm v Complex.I
  · intro heq
    have hI := congrArg Prod.snd heq
    simp only [Prod.snd_star, Complex.star_def, Complex.conj_I] at hI
    exact neg_ne_self.mpr Complex.I_ne_zero hI

/-- `SymplecticMat2 ℚ × ℂ` is a `2`-torsion-free semiprime (non-prime) ring whose product
involution is of the second kind; with `g₁ = g₂ = 0`, all four conditions `(A₁)`–`(A₄)` hold,
yet the ring is noncommutative. -/
theorem example5_2 :
    IsSemiprimeRing (SymplecticMat2 ℚ × ℂ) ∧
      ¬ IsPrimeRing (SymplecticMat2 ℚ × ℂ) ∧
      Ring.IsNTorsionFree 2 (SymplecticMat2 ℚ × ℂ) ∧
      StarRing.IsSecondKind (SymplecticMat2 ℚ × ℂ) ∧
      CondA1 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 ∧
      CondA2 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 ∧
      CondA3 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 ∧
      CondA4 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 ∧
      ¬ ∀ X Y : SymplecticMat2 ℚ × ℂ, X * Y = Y * X := by
  have h2 : Ring.IsNTorsionFree 2 (SymplecticMat2 ℚ × ℂ) := by
    rw [Ring.isNTorsionFree_two_iff]
    rintro ⟨X, u⟩ h
    have hX := congrArg Prod.fst h
    have hu := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.fst_zero] at hX
    simp only [two_nsmul, Prod.snd_add, Prod.snd_zero] at hu
    have hX0 : X = 0 := symplecticMat2_rat_isNTorsionFree_two.eq_zero_of_nsmul_eq_zero hX
    have hu0 : u = 0 := by
      have h2u : (2 : ℂ) * u = 0 := by rw [two_mul]; exact hu
      exact (mul_eq_zero.mp h2u).resolve_left two_ne_zero
    exact Prod.ext hX0 hu0
  have hprod_mem_center : ∀ x : SymplecticMat2 ℚ × ℂ,
      x * star x ∈ Set.center (SymplecticMat2 ℚ × ℂ) ∧
        star x * x ∈ Set.center (SymplecticMat2 ℚ × ℂ) := by
    rintro ⟨X, u⟩
    have hc1 : (X * star X, u * star u) ∈ Set.center (SymplecticMat2 ℚ × ℂ) := by
      refine Semigroup.mem_center_iff.mpr fun ⟨Y, v⟩ ↦ Prod.ext ?_ ?_
      · rw [SymplecticMat2.mul_star_eq_det_smul_one]
        exact Semigroup.mem_center_iff.mp
          (scalar_mem_center_symplecticMat2 X.val.det) Y
      · exact mul_comm v (u * star u)
    have hc2 : (star X * X, star u * u) ∈ Set.center (SymplecticMat2 ℚ × ℂ) := by
      refine Semigroup.mem_center_iff.mpr fun ⟨Y, v⟩ ↦ Prod.ext ?_ ?_
      · rw [SymplecticMat2.star_mul_eq_det_smul_one]
        exact Semigroup.mem_center_iff.mp
          (scalar_mem_center_symplecticMat2 X.val.det) Y
      · exact mul_comm v (star u * u)
    exact ⟨hc1, hc2⟩
  have hA1 : CondA1 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 :=
    condA1_iff.mpr fun x ↦ by
      simpa only [NonUnitalRingHom.zero_apply, zero_mul, zero_sub] using
        Set.neg_mem_center (hprod_mem_center x).1
  have hA2 : CondA2 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 :=
    condA2_iff.mpr fun x ↦ by
      simpa only [NonUnitalRingHom.zero_apply, zero_mul, zero_add] using
        (hprod_mem_center x).1
  have hA3 : CondA3 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 :=
    condA3_iff.mpr fun x ↦ by
      simpa only [NonUnitalRingHom.zero_apply, zero_mul, zero_sub] using
        Set.neg_mem_center (hprod_mem_center x).2
  have hA4 : CondA4 (0 : SymplecticMat2 ℚ × ℂ →ₙ+* SymplecticMat2 ℚ × ℂ) 0 :=
    condA4_iff.mpr fun x ↦ by
      simpa only [NonUnitalRingHom.zero_apply, zero_mul, zero_add] using
        (hprod_mem_center x).2
  have hnc : ¬ ∀ X Y : SymplecticMat2 ℚ × ℂ, X * Y = Y * X := fun hcomm ↦
    symplecticMat2_rat_not_comm fun X Y ↦ congrArg Prod.fst (hcomm (X, 0) (Y, 0))
  exact ⟨prod_symplecticMat2_rat_complex_isSemiprimeRing,
    prod_symplecticMat2_rat_complex_not_isPrimeRing, h2,
    prod_symplecticMat2_rat_complex_isSecondKind, hA1, hA2, hA3, hA4, hnc⟩

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

/-- Complex conjugation viewed as a non-unital ring endomorphism of `ℂ`. -/
def conjNonUnital : ℂ →ₙ+* ℂ :=
  (starRingEnd ℂ).toNonUnitalRingHom

/-- Evaluation of `conjNonUnital` at `z : ℂ`. -/
@[simp]
theorem conjNonUnital_apply (z : ℂ) : conjNonUnital z = star z := by rfl

/-- Joint non-vacuity witness on `ℂ` with `g₁ = g₂ = conjNonUnital`: `ℂ` is a
`2`-torsion-free prime `⋆`-ring of the second kind, `conjNonUnital ≠ id`, `conjNonUnital` fixes
`selfAdjoint ℂ ∩ Set.center ℂ`, and all four identities `(A₁)`–`(A₄)` hold. -/
theorem complex_conj_joint_witness :
    IsPrimeRing ℂ ∧
      Ring.IsNTorsionFree 2 ℂ ∧
      StarRing.IsSecondKind ℂ ∧
      conjNonUnital ≠ NonUnitalRingHom.id ℂ ∧
      (∀ h ∈ selfAdjoint ℂ, h ∈ Set.center ℂ → conjNonUnital h = h) ∧
      CondA1 conjNonUnital conjNonUnital ∧
      CondA2 conjNonUnital conjNonUnital ∧
      CondA3 conjNonUnital conjNonUnital ∧
      CondA4 conjNonUnital conjNonUnital := by
  have hprime : IsPrimeRing ℂ :=
    isPrimeRing_iff_forall_mul_mul_eq_zero.mpr
      ⟨inferInstance, fun a b hab ↦ mul_eq_zero.mp (by simpa using hab 1)⟩
  have h2 : Ring.IsNTorsionFree 2 ℂ :=
    Ring.isNTorsionFree_two_of_isAddTorsionFree ℂ
  have hne : conjNonUnital ≠ NonUnitalRingHom.id ℂ := by
    intro heq
    have hI := congrArg (fun f : ℂ →ₙ+* ℂ ↦ f Complex.I) heq
    simp only [conjNonUnital_apply, Complex.star_def, Complex.conj_I,
      NonUnitalRingHom.id_apply] at hI
    exact neg_ne_self.mpr Complex.I_ne_zero hI
  have hfix : ∀ h ∈ selfAdjoint ℂ, h ∈ Set.center ℂ → conjNonUnital h = h :=
    fun _ hh _ ↦ selfAdjoint.mem_iff.mp hh
  have hcenter : ∀ z : ℂ, z ∈ Set.center ℂ := fun z ↦
    Semigroup.mem_center_iff.mpr fun w ↦ mul_comm w z
  exact ⟨hprime, h2, inferInstance, hne, hfix,
    condA1_iff.mpr fun _ ↦ hcenter _, condA2_iff.mpr fun _ ↦ hcenter _,
    condA3_iff.mpr fun _ ↦ hcenter _, condA4_iff.mpr fun _ ↦ hcenter _⟩

namespace PolyStar

/-- Scoped conjugation `StarRing` instance on `Polynomial ℂ`, defined via
`Polynomial.mapRingHom (starRingEnd ℂ)`. -/
noncomputable scoped instance instStarRingPolyComplex : StarRing (Polynomial ℂ) where
  star := Polynomial.mapRingHom (starRingEnd ℂ)
  star_involutive p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, starRingEnd_self_apply]
  star_mul p q := by
    simp only [map_mul, mul_comm]
  star_add p q := map_add (Polynomial.mapRingHom (starRingEnd ℂ)) p q

end PolyStar

/-- Translation endomorphism `p ↦ p.comp (Polynomial.X + 1)` on `Polynomial ℂ`. -/
noncomputable def shiftEndo : Polynomial ℂ →ₙ+* Polynomial ℂ :=
  (Polynomial.compRingHom (Polynomial.X + 1)).toNonUnitalRingHom

/-- Evaluation of `shiftEndo` on `p : Polynomial ℂ`. -/
@[simp]
theorem shiftEndo_apply (p : Polynomial ℂ) :
    shiftEndo p = p.comp (Polynomial.X + 1) := by rfl

section PolyWitness

open scoped PolyStar

/-- Joint non-vacuity witness for the repaired `(A₂)` criterion on the infinite-dimensional
non-field prime domain `Polynomial ℂ` with `g₁ = g₂ = shiftEndo`: `Polynomial ℂ` is a
`2`-torsion-free prime `⋆`-ring of the second kind, `shiftEndo ≠ id`, `CondA2` holds, and
`k = Polynomial.C Complex.I` is a nonzero central skew-adjoint element with `shiftEndo k = k`
and `shiftEndo k ≠ -k`. -/
theorem poly_complex_shift_joint_witness :
    IsPrimeRing (Polynomial ℂ) ∧
      Ring.IsNTorsionFree 2 (Polynomial ℂ) ∧
      StarRing.IsSecondKind (Polynomial ℂ) ∧
      shiftEndo ≠ NonUnitalRingHom.id (Polynomial ℂ) ∧
      CondA2 shiftEndo shiftEndo ∧
      ∃ k ∈ skewAdjoint (Polynomial ℂ),
        k ∈ Set.center (Polynomial ℂ) ∧ k ≠ 0 ∧ shiftEndo k = k ∧ shiftEndo k ≠ -k := by
  have hprime : IsPrimeRing (Polynomial ℂ) :=
    isPrimeRing_iff_forall_mul_mul_eq_zero.mpr
      ⟨inferInstance, fun a b hab ↦ mul_eq_zero.mp (by simpa using hab 1)⟩
  have h2 : Ring.IsNTorsionFree 2 (Polynomial ℂ) :=
    Ring.isNTorsionFree_two_of_isAddTorsionFree (Polynomial ℂ)
  have hstar_C : ∀ z : ℂ, star (Polynomial.C z) = Polynomial.C (star z) := fun z ↦ by
    change (Polynomial.mapRingHom (starRingEnd ℂ)) (Polynomial.C z) = Polynomial.C (star z)
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, starRingEnd_apply]
  let k : Polynomial ℂ := Polynomial.C Complex.I
  have hk_star : star k = -k := by
    simp only [k, hstar_C, Complex.star_def, Complex.conj_I, map_neg]
  have hk_skew : k ∈ skewAdjoint (Polynomial ℂ) :=
    skewAdjoint.mem_iff.mpr hk_star
  have hk_center : k ∈ Set.center (Polynomial ℂ) :=
    Semigroup.mem_center_iff.mpr fun p ↦ mul_comm p k
  have hk_ne : k ≠ 0 := Polynomial.C_ne_zero.mpr Complex.I_ne_zero
  have h2nd : StarRing.IsSecondKind (Polynomial ℂ) := by
    refine StarRing.isSecondKind_iff.mpr ⟨k, hk_center, ?_⟩
    rw [hk_star]
    exact neg_ne_self.mpr hk_ne
  have hne : shiftEndo ≠ NonUnitalRingHom.id (Polynomial ℂ) := by
    intro heq
    have hX := congrArg (fun f : Polynomial ℂ →ₙ+* Polynomial ℂ ↦ f Polynomial.X) heq
    simp only [shiftEndo_apply, Polynomial.X_comp, NonUnitalRingHom.id_apply] at hX
    have h1 : (1 : Polynomial ℂ) = 0 := by
      have := congrArg (fun p : Polynomial ℂ ↦ p - Polynomial.X) hX
      simpa only [add_sub_cancel_left, sub_self] using this
    exact one_ne_zero h1
  have hA2 : CondA2 shiftEndo shiftEndo := condA2_iff.mpr fun _ ↦
    Semigroup.mem_center_iff.mpr fun q ↦ mul_comm q _
  have hk_fix : shiftEndo k = k := by
    simp only [shiftEndo_apply, k, Polynomial.C_comp]
  have hk_ne_neg : shiftEndo k ≠ -k := by
    rw [hk_fix]
    intro heq
    have hI : Complex.I = -Complex.I := by
      have := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) heq
      simpa only [k, Polynomial.coeff_neg, Polynomial.coeff_C_zero] using this
    exact neg_ne_self.mpr Complex.I_ne_zero hI.symm
  exact ⟨hprime, h2, h2nd, hne, hA2, ⟨k, hk_skew, hk_center, hk_ne, hk_fix, hk_ne_neg⟩⟩

end PolyWitness

end Papers.arxiv_2601_06576
