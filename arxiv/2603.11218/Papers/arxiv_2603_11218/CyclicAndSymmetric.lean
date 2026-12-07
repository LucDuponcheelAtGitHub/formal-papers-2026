module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2603_11218.AntiFlexible

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $A_3$-Associative and $S_3$-Associative Algebras

Formalization of Section 4 of Xerxes D. Arsiwalla and Fernando Olivie Méndez Méndez,
*Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `IsA3Associative`, `IsA3AssociativeStructure`, `AdmitsA3AssociativeStructure`:
  $A_3$-associative (cyclic-associative) algebras and pre-Lie structures (Definition 4.1).
- `isA3Associative_iff_isSubgroupAssociative`, `IsA3Associative.isLieAdmissible`,
  `IsA3Associative.algCurvature_cyclicSum_eq_zero`,
  `IsA3Associative.rightAlgCurvature_cyclicSum_eq_zero`: alternating-subgroup characterization,
  Lie-admissibility, and the first Bianchi identity for left and right curvature operators.
- `dihedralQuandleMul`, `dihedralQuandleMul_basis_eq_dihedral3`,
  `dihedralQuandleMul_basis_quandle`: three-dimensional commutative nonassociative $A_3$-associative
  algebra realizing the dihedral quandle of order 3 (Example 4.1).
- `IsS3Associative`, `IsS3AssociativeStructure`, `AdmitsS3AssociativeStructure`,
  `isS3Associative_iff_isSubgroupAssociative`, `isS3Associative_iff_isLieAdmissible`:
  $S_3$-associative algebras, equivalence with Lie-admissibility (`LieAdmissibleRing` /
  `LieAdmissibleAlgebra`), and subsumption of associative, LSA, RSA, AFA, and $A_3$-associative
  classes (Definition 4.2).
- `s3FamilyMul`, `isS3Associative_s3FamilyMul`, `isA3Associative_s3FamilyMul_iff`,
  `exclusively_s3Associative_s3FamilyMul`: two-parameter family demonstrating exclusively
  $S_3$-associative algebras when `α ≠ β` (Example 4.2).

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`):
  - Definition 4.1 (`csa1.tex:662–669`) — `IsA3Associative`, `IsA3AssociativeStructure`,
    `AdmitsA3AssociativeStructure`
  - First Bianchi identity (`csa1.tex:684–688`) — `IsA3Associative.algCurvature_cyclicSum_eq_zero`,
    `IsA3Associative.rightAlgCurvature_cyclicSum_eq_zero`
  - Example 4.1 (`csa1.tex:673–681`) — `dihedralQuandleMul`,
    `dihedralQuandleMul_basis_eq_dihedral3`, `dihedralQuandleMul_basis_quandle`
  - Definition 4.2 (`csa1.tex:692–699`) — `IsS3Associative`, `IsS3AssociativeStructure`,
    `AdmitsS3AssociativeStructure`, `isS3Associative_iff_isLieAdmissible`
  - Example 4.2 (`csa1.tex:704–713`) — `s3FamilyMul`, `isS3Associative_s3FamilyMul`,
    `isA3Associative_s3FamilyMul_iff`, `exclusively_s3Associative_s3FamilyMul`
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap

/-! ### 1. $A_3$-Associative Algebras and First Bianchi Identity (Definition 4.1) -/

section A3Associative

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Definition 4.1 (`csa1.tex:662–669`): an `R`-bilinear multiplication `mul` is
*$A_3$-associative* if `(x, y, z) + (y, z, x) + (z, x, y) = 0` for all `x, y, z`. -/
@[expose] def IsA3Associative (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y = 0

/-- Definitional unfolding of `IsA3Associative`. -/
theorem isA3Associative_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsA3Associative mul ↔
      ∀ x y z : U,
        mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isA3Associative_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsA3Associative mul ↔
      ∀ x y z : U,
        cyclicSum (fun a b c ↦ mulAssociator mul a b c) x y z = 0 :=
  Iff.rfl

/-- `IsA3Associative` is Eq. (2) for the alternating subgroup `A₃ ≤ S₃`. -/
theorem isA3Associative_iff_isSubgroupAssociative (mul : U →ₗ[R] U →ₗ[R] U) :
    IsA3Associative mul ↔ IsSubgroupAssociative mul (alternatingGroup (Fin 3)) := by
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h2 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h3 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h4 : Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h5 : Equiv.swap (1 : Fin 3) 2 ∉ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h6 : Equiv.swap (0 : Fin 3) 2 ∉ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  classical
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  have hsum : ∀ x : Fin 3 → U,
      ∑ σ : Equiv.Perm (Fin 3),
        (if σ ∈ alternatingGroup (Fin 3) then (Equiv.Perm.sign σ : ℤ) else 0) •
          mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) =
      mulAssociator mul (x 0) (x 1) (x 2) +
        mulAssociator mul (x 1) (x 2) (x 0) +
        mulAssociator mul (x 2) (x 0) (x 1) := by
    intro x
    rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, zero_smul, add_zero,
      Equiv.Perm.sign_one, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
      Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Function.comp_apply, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      mul_one, mul_neg, neg_neg, Units.val_one, one_zsmul]
    abel
  refine ⟨fun h x ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hsum x, h (x 0) (x 1) (x 2)]
  · have hx := h ![x, y, z]
    rw [hsum ![x, y, z]] at hx
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] using hx

/-- Every $A_3$-associative `R`-bilinear multiplication is Lie-admissible. -/
theorem IsA3Associative.isLieAdmissible {mul : U →ₗ[R] U →ₗ[R] U} (h : IsA3Associative mul) :
    IsLieAdmissible mul := by
  rw [isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero]
  intro u v w
  simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator]
  calc
    (mulAssociator mul v u w - mulAssociator mul u v w) +
        (mulAssociator mul w v u - mulAssociator mul v w u) +
        (mulAssociator mul u w v - mulAssociator mul w u v) =
      (mulAssociator mul v u w + mulAssociator mul u w v + mulAssociator mul w v u) -
        (mulAssociator mul u v w + mulAssociator mul v w u + mulAssociator mul w u v) := by abel
    _ = 0 - 0 := by rw [h v u w, h u v w]
    _ = 0 := sub_self 0

/-- **First Bianchi identity (left connection)**: for an $A_3$-associative multiplication `mul`,
the left curvature operator `R_L(x, y) = [L_x, L_y] - L_{[x, y]}` satisfies
`R_L(x, y) z + R_L(y, z) x + R_L(z, x) y = 0`. -/
theorem IsA3Associative.algCurvature_cyclicSum_eq_zero {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsA3Associative mul) (x y z : U) :
    algCurvature mul x y z + algCurvature mul y z x + algCurvature mul z x y = 0 := by
  simp only [algCurvature_eq_sub_mulAssociator]
  calc
    (mulAssociator mul y x z - mulAssociator mul x y z) +
        (mulAssociator mul z y x - mulAssociator mul y z x) +
        (mulAssociator mul x z y - mulAssociator mul z x y) =
      (mulAssociator mul y x z + mulAssociator mul x z y + mulAssociator mul z y x) -
        (mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y) := by abel
    _ = 0 - 0 := by rw [h y x z, h x y z]
    _ = 0 := sub_self 0

end A3Associative

section A3RightBianchi

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **First Bianchi identity (right connection)**: for an $A_3$-associative multiplication `mul`
on `L`, the right curvature operator `R_R(x, y) = [R_x, R_y] + R_{[x, y]}` satisfies
`R_R(x, y) z + R_R(y, z) x + R_R(z, x) y = 0`. -/
theorem IsA3Associative.rightAlgCurvature_cyclicSum_eq_zero {mul : L →ₗ[R] L →ₗ[R] L}
    (h : IsA3Associative mul) (x y z : L) :
    rightAlgCurvature mul x y z + rightAlgCurvature mul y z x +
      rightAlgCurvature mul z x y = 0 := by
  have h1 := h z y x
  have h2 := h x y z
  simp only [rightAlgCurvature_apply, mulAssociator_apply, map_sub] at h1 h2 ⊢
  calc
    (mul (mul z y) x - mul (mul z x) y + (mul z (mul x y) - mul z (mul y x))) +
      ((mul (mul x z) y - mul (mul x y) z) + (mul x (mul y z) - mul x (mul z y))) +
      ((mul (mul y x) z - mul (mul y z) x) + (mul y (mul z x) - mul y (mul x z))) =
      (mul (mul z y) x - mul z (mul y x) + (mul (mul y x) z - mul y (mul x z)) +
        (mul (mul x z) y - mul x (mul z y))) -
      (mul (mul x y) z - mul x (mul y z) + (mul (mul y z) x - mul y (mul z x)) +
        (mul (mul z x) y - mul z (mul x y))) := by abel
    _ = 0 - 0 := by rw [h1, h2]
    _ = 0 := sub_self 0

/-- An *$A_3$-associative structure* on a Lie algebra `L` is an $A_3$-associative bilinear
product `mul` whose commutator equals the Lie bracket of `L`. -/
@[expose] def IsA3AssociativeStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsA3Associative mul ∧ IsPreAlgebraicStructure mul

variable (R L) in
/-- Predicate asserting that the Lie algebra `L` admits an $A_3$-associative structure. -/
@[expose] def AdmitsA3AssociativeStructure : Prop :=
  ∃ mul : L →ₗ[R] L →ₗ[R] L, IsA3AssociativeStructure mul

end A3RightBianchi

/-! ### 2. Example 4.1: Dihedral Quandle Algebra of Order 3 -/

section Example41

/-- Example 4.1: three-dimensional bilinear multiplication on `Fin 3 → R` defined by
`eᵢ · eᵢ = eᵢ` and `eᵢ · eⱼ = e_k` for `{i, j, k} = {1, 2, 3}`. -/
def dihedralQuandleMul {R : Type*} [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ![x 0 * y 0 + x 1 * y 2 + x 2 * y 1,
      x 1 * y 1 + x 2 * y 0 + x 0 * y 2,
      x 2 * y 2 + x 0 * y 1 + x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem dihedralQuandleMul_apply {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    dihedralQuandleMul x y =
      ![x 0 * y 0 + x 1 * y 2 + x 2 * y 1,
        x 1 * y 1 + x 2 * y 0 + x 0 * y 2,
        x 2 * y 2 + x 0 * y 1 + x 1 * y 0] := by rfl

/-- `dihedralQuandleMul` is commutative, has vanishing commutator bracket, and is
$A_3$-associative over any commutative ring `R`. -/
theorem dihedralQuandleMul_comm_and_isA3Associative {R : Type*} [CommRing R] :
    (∀ x y : Fin 3 → R, dihedralQuandleMul x y = dihedralQuandleMul y x) ∧
      commBracket (dihedralQuandleMul (R := R)) = 0 ∧
      IsA3Associative (dihedralQuandleMul (R := R)) := by
  refine ⟨fun x y ↦ ?_, ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp [dihedralQuandleMul] <;> ring
  · ext x y i; fin_cases i <;> simp [commBracket_apply, dihedralQuandleMul] <;> ring
  · ext i; fin_cases i <;> simp [mulAssociator_apply, dihedralQuandleMul] <;> ring

/-- Over any nontrivial commutative ring `R`, `dihedralQuandleMul` is non-associative. -/
theorem not_isAssociative_dihedralQuandleMul {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsAssociative (dihedralQuandleMul (R := R)) := by
  intro hass
  have h := congrFun (hass ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 1
  simp [dihedralQuandleMul] at h

/-- On the basis indices `Fin 3`, the product `eᵢ · eⱼ = e_{2 * j - i}` matches the dihedral
quandle operation `i ▷ j = 2 * j - i` on `Fin 3`. -/
theorem dihedralQuandleMul_basis_eq_dihedral3 (i j : Fin 3) :
    dihedralQuandleMul (R := ℤ) (Pi.single i 1) (Pi.single j 1) =
      Pi.single (2 * j - i) 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- On the basis indices `Fin 3`, `dihedralQuandleMul` satisfies the axioms of an involutory
dihedral quandle of order 3: idempotence (`eᵢ · eᵢ = eᵢ`), involutivity
(`(eᵢ · eⱼ) · eⱼ = eᵢ`), and right self-distributivity
(`(eᵢ · eⱼ) · e_k = (eᵢ · e_k) · (eⱼ · e_k)`). -/
theorem dihedralQuandleMul_basis_quandle (i j k : Fin 3) :
    dihedralQuandleMul (R := ℤ) (Pi.single i 1) (Pi.single i 1) = Pi.single i 1 ∧
      dihedralQuandleMul (R := ℤ)
        (dihedralQuandleMul (R := ℤ) (Pi.single i 1) (Pi.single j 1)) (Pi.single j 1) =
        Pi.single i 1 ∧
      dihedralQuandleMul (R := ℤ)
        (dihedralQuandleMul (R := ℤ) (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
        dihedralQuandleMul (R := ℤ)
          (dihedralQuandleMul (R := ℤ) (Pi.single i 1) (Pi.single k 1))
          (dihedralQuandleMul (R := ℤ) (Pi.single j 1) (Pi.single k 1)) := by
  simp only [dihedralQuandleMul_basis_eq_dihedral3]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

end Example41

/-! ### 3. $S_3$-Associative Algebras and Subsumption Hierarchy (Definition 4.2) -/

section S3Associative

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Definition 4.2 (`csa1.tex:692–699`): an `R`-bilinear multiplication `mul` is
*$S_3$-associative* if `(x, y, z) + (y, z, x) + (z, x, y) = (y, x, z) + (x, z, y) + (z, y, x)`
for all `x, y, z`. -/
@[expose] def IsS3Associative (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U,
    mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y =
      mulAssociator mul y x z + mulAssociator mul x z y + mulAssociator mul z y x

/-- Definitional unfolding of `IsS3Associative`. -/
theorem isS3Associative_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsS3Associative mul ↔
      ∀ x y z : U,
        mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y =
          mulAssociator mul y x z + mulAssociator mul x z y + mulAssociator mul z y x :=
  Iff.rfl

/-- `IsS3Associative` is Eq. (2) for the full symmetric group
`⊤ : Subgroup (Equiv.Perm (Fin 3))`. -/
theorem isS3Associative_iff_isSubgroupAssociative (mul : U →ₗ[R] U →ₗ[R] U) :
    IsS3Associative mul ↔ IsSubgroupAssociative mul ⊤ := by
  classical
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  have hsum : ∀ x : Fin 3 → U,
      ∑ σ : Equiv.Perm (Fin 3),
        (if σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) then (Equiv.Perm.sign σ : ℤ) else 0) •
          mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) =
      (mulAssociator mul (x 0) (x 1) (x 2) +
        mulAssociator mul (x 1) (x 2) (x 0) +
        mulAssociator mul (x 2) (x 0) (x 1)) -
      (mulAssociator mul (x 1) (x 0) (x 2) +
        mulAssociator mul (x 0) (x 2) (x 1) +
        mulAssociator mul (x 2) (x 1) (x 0)) := by
    intro x
    rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Subgroup.mem_top, ↓reduceIte, Equiv.Perm.sign_one, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Function.comp_apply, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      mul_one, mul_neg, neg_neg, Units.val_one, Units.val_neg, one_zsmul, neg_smul]
    abel
  refine ⟨fun h x ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hsum x, h (x 0) (x 1) (x 2), sub_self]
  · have hx := h ![x, y, z]
    rw [hsum ![x, y, z]] at hx
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, sub_eq_zero] using hx

/-- An `R`-bilinear multiplication `mul` is $S_3$-associative if and only if it is
Lie-admissible (`IsS3Associative mul ↔ IsLieAdmissible mul`). -/
theorem isS3Associative_iff_isLieAdmissible (mul : U →ₗ[R] U →ₗ[R] U) :
    IsS3Associative mul ↔ IsLieAdmissible mul := by
  rw [isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero]
  refine ⟨fun h u v w ↦ ?_, fun h x y z ↦ ?_⟩
  · have h0 := sub_eq_zero.mpr (h u v w).symm
    simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator]
    calc
      (mulAssociator mul v u w - mulAssociator mul u v w) +
          (mulAssociator mul w v u - mulAssociator mul v w u) +
          (mulAssociator mul u w v - mulAssociator mul w u v) =
        (mulAssociator mul v u w + mulAssociator mul u w v + mulAssociator mul w v u) -
          (mulAssociator mul u v w + mulAssociator mul v w u + mulAssociator mul w u v) := by
        abel
      _ = 0 := h0
  · have hxyz := h x y z
    simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator] at hxyz
    refine sub_eq_zero.mp ?_
    calc
      (mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y) -
          (mulAssociator mul y x z + mulAssociator mul x z y + mulAssociator mul z y x) =
        -((mulAssociator mul y x z - mulAssociator mul x y z) +
          (mulAssociator mul z y x - mulAssociator mul y z x) +
          (mulAssociator mul x z y - mulAssociator mul z x y)) := by
        abel
      _ = 0 := by rw [hxyz, neg_zero]

/-- Every associative `R`-bilinear multiplication is $S_3$-associative. -/
theorem IsAssociative.isS3Associative {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAssociative mul) :
    IsS3Associative mul :=
  (isS3Associative_iff_isLieAdmissible mul).mpr
    (isLeftSymmetric_of_isAssociative h).isLieAdmissible

/-- Every left-symmetric `R`-bilinear multiplication is $S_3$-associative. -/
theorem IsLeftSymmetric.isS3Associative {mul : U →ₗ[R] U →ₗ[R] U} (h : IsLeftSymmetric mul) :
    IsS3Associative mul :=
  (isS3Associative_iff_isLieAdmissible mul).mpr h.isLieAdmissible

/-- Every right-symmetric `R`-bilinear multiplication is $S_3$-associative. -/
theorem IsRightSymmetric.isS3Associative {mul : U →ₗ[R] U →ₗ[R] U} (h : IsRightSymmetric mul) :
    IsS3Associative mul :=
  (isS3Associative_iff_isLieAdmissible mul).mpr h.isLieAdmissible

/-- Every anti-flexible `R`-bilinear multiplication is $S_3$-associative. -/
theorem IsAntiFlexible.isS3Associative {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    IsS3Associative mul :=
  (isS3Associative_iff_isLieAdmissible mul).mpr h.isLieAdmissible

/-- Every $A_3$-associative `R`-bilinear multiplication is $S_3$-associative. -/
theorem IsA3Associative.isS3Associative {mul : U →ₗ[R] U →ₗ[R] U} (h : IsA3Associative mul) :
    IsS3Associative mul :=
  (isS3Associative_iff_isLieAdmissible mul).mpr h.isLieAdmissible

end S3Associative

section S3Structures

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An *$S_3$-associative structure* on a Lie algebra `L` is an $S_3$-associative bilinear
product `mul` whose commutator equals the Lie bracket of `L`. -/
@[expose] def IsS3AssociativeStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsS3Associative mul ∧ IsPreAlgebraicStructure mul

variable (R L) in
/-- Predicate asserting that the Lie algebra `L` admits an $S_3$-associative structure. -/
@[expose] def AdmitsS3AssociativeStructure : Prop :=
  ∃ mul : L →ₗ[R] L →ₗ[R] L, IsS3AssociativeStructure mul

end S3Structures

/-! ### 4. Example 4.2: Two-Parameter Exclusively $S_3$-Associative Family -/

section Example42

/-- Example 4.2 (`csa1.tex:704–713`): two-parameter three-dimensional bilinear multiplication
on `Fin 3 → R` defined by `eᵢ · eᵢ = eᵢ`, cyclic products `e₁ · e₂ = α e₃` (etc.), and
anti-cyclic products `e₂ · e₁ = β e₃` (etc.). -/
def s3FamilyMul {R : Type*} [CommRing R] (α β : R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ![x 0 * y 0 + α * (x 1 * y 2) + β * (x 2 * y 1),
      x 1 * y 1 + α * (x 2 * y 0) + β * (x 0 * y 2),
      x 2 * y 2 + α * (x 0 * y 1) + β * (x 1 * y 0)])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem s3FamilyMul_apply {R : Type*} [CommRing R] (α β : R) (x y : Fin 3 → R) :
    s3FamilyMul α β x y =
      ![x 0 * y 0 + α * (x 1 * y 2) + β * (x 2 * y 1),
        x 1 * y 1 + α * (x 2 * y 0) + β * (x 0 * y 2),
        x 2 * y 2 + α * (x 0 * y 1) + β * (x 1 * y 0)] := by rfl

/-- `s3FamilyMul α β` is $S_3$-associative for all `α, β : R`. -/
theorem isS3Associative_s3FamilyMul {R : Type*} [CommRing R] (α β : R) :
    IsS3Associative (s3FamilyMul α β) := by
  intro x y z
  ext i
  fin_cases i <;> simp [mulAssociator_apply, s3FamilyMul] <;> ring

/-- Over any commutative ring `R`, `s3FamilyMul α β` is $A_3$-associative if and only if
`α = β`. -/
theorem isA3Associative_s3FamilyMul_iff {R : Type*} [CommRing R] (α β : R) :
    IsA3Associative (s3FamilyMul α β) ↔ α = β := by
  constructor
  · intro h
    have h0 := congrFun (h ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 2
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero, zero_add,
      zero_sub] at h0
    exact sub_eq_zero.mp (by linear_combination h0)
  · rintro rfl x y z
    ext i
    fin_cases i
    · simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hsub :
          (x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1)) * z 0 +
              α * ((x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2)) * z 2) +
              α * ((x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0)) * z 1) -
            (x 0 * (y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1)) +
              α * (x 1 * (y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0))) +
              α * (x 2 * (y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2)))) +
          ((y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1)) * x 0 +
              α * ((y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2)) * x 2) +
              α * ((y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0)) * x 1) -
            (y 0 * (z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1)) +
              α * (y 1 * (z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0))) +
              α * (y 2 * (z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2))))) +
          ((z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1)) * y 0 +
              α * ((z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2)) * y 2) +
              α * ((z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0)) * y 1) -
            (z 0 * (x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1)) +
              α * (z 1 * (x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0))) +
              α * (z 2 * (x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2))))) = 0 := by ring
      exact hsub
    · simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hsub :
          (x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2)) * z 1 +
              α * ((x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0)) * z 0) +
              α * ((x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1)) * z 2) -
            (x 1 * (y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2)) +
              α * (x 2 * (y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1))) +
              α * (x 0 * (y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0)))) +
          ((y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2)) * x 1 +
              α * ((y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0)) * x 0) +
              α * ((y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1)) * x 2) -
            (y 1 * (z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2)) +
              α * (y 2 * (z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1))) +
              α * (y 0 * (z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0))))) +
          ((z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2)) * y 1 +
              α * ((z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0)) * y 0) +
              α * ((z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1)) * y 2) -
            (z 1 * (x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2)) +
              α * (z 2 * (x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1))) +
              α * (z 0 * (x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0))))) = 0 := by ring
      exact hsub
    · simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hsub :
          (x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0)) * z 2 +
              α * ((x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1)) * z 1) +
              α * ((x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2)) * z 0) -
            (x 2 * (y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0)) +
              α * (x 0 * (y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2))) +
              α * (x 1 * (y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1)))) +
          ((y 2 * z 2 + α * (y 0 * z 1) + α * (y 1 * z 0)) * x 2 +
              α * ((y 0 * z 0 + α * (y 1 * z 2) + α * (y 2 * z 1)) * x 1) +
              α * ((y 1 * z 1 + α * (y 2 * z 0) + α * (y 0 * z 2)) * x 0) -
            (y 2 * (z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0)) +
              α * (y 0 * (z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2))) +
              α * (y 1 * (z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1))))) +
          ((z 2 * x 2 + α * (z 0 * x 1) + α * (z 1 * x 0)) * y 2 +
              α * ((z 0 * x 0 + α * (z 1 * x 2) + α * (z 2 * x 1)) * y 1) +
              α * ((z 1 * x 1 + α * (z 2 * x 0) + α * (z 0 * x 2)) * y 0) -
            (z 2 * (x 2 * y 2 + α * (x 0 * y 1) + α * (x 1 * y 0)) +
              α * (z 0 * (x 1 * y 1 + α * (x 2 * y 0) + α * (x 0 * y 2))) +
              α * (z 1 * (x 0 * y 0 + α * (x 1 * y 2) + α * (x 2 * y 1))))) = 0 := by ring
      exact hsub

/-- Over an integral domain `D` with `2 ≠ 0`, whenever `α ≠ β`, `s3FamilyMul α β`
is *exclusively* $S_3$-associative: it is $S_3$-associative yet neither associative,
left-symmetric, right-symmetric, anti-flexible, nor $A_3$-associative. -/
theorem exclusively_s3Associative_s3FamilyMul {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) {α β : D} (hne : α ≠ β) :
    IsS3Associative (s3FamilyMul α β) ∧
      ¬ IsAssociative (s3FamilyMul α β) ∧
      ¬ IsLeftSymmetric (s3FamilyMul α β) ∧
      ¬ IsRightSymmetric (s3FamilyMul α β) ∧
      ¬ IsAntiFlexible (s3FamilyMul α β) ∧
      ¬ IsA3Associative (s3FamilyMul α β) := by
  have ha3 : ¬ IsA3Associative (s3FamilyMul α β) := by
    rw [isA3Associative_s3FamilyMul_iff]; exact hne
  have hafa : ¬ IsAntiFlexible (s3FamilyMul α β) := by
    intro h
    have h0 := congrFun (h ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 2
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, zero_sub] at h0
    have h0' := congrFun (h ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 1
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] at h0'
    have hαβ : α = -β := by linear_combination h0
    have hprod : 2 * (α * β) = 0 := by linear_combination -h0'
    have hα0 : α = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2) with hα | hβ
      · exact hα
      · rw [hβ, neg_zero] at hαβ; exact hαβ
    have hβ0 : β = 0 := by linear_combination hαβ - hα0
    exact hne (hα0.trans hβ0.symm)
  have hlsa : ¬ IsLeftSymmetric (s3FamilyMul α β) := by
    intro h
    have h0 := congrFun (h ![1, 0, 0] ![0, 1, 0] ![1, 0, 0]) 2
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_zero] at h0
    have hβ0 : β = 0 := neg_eq_zero.mp h0.symm
    have h0' := congrFun (h ![1, 0, 0] ![0, 1, 0] ![1, 0, 0]) 1
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      hβ0] at h0'
    have hα0 : α = 0 := sq_eq_zero_iff.mp (by linear_combination h0')
    exact hne (hα0.trans hβ0.symm)
  have hrsa : ¬ IsRightSymmetric (s3FamilyMul α β) := by
    intro h
    have h0 := congrFun (h ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 2
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h0
    have hα0 : α = 0 := by linear_combination h0
    have h0' := congrFun (h ![1, 0, 0] ![1, 0, 0] ![0, 1, 0]) 1
    simp only [mulAssociator_apply, s3FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      zero_sub, hα0] at h0'
    have hβ0 : β = 0 := mul_self_eq_zero.mp (neg_eq_zero.mp h0'.symm)
    exact hne (hα0.trans hβ0.symm)
  refine ⟨isS3Associative_s3FamilyMul α β, fun hass ↦ ha3 ?_, hlsa, hrsa, hafa, ha3⟩
  rw [isAssociative_iff_mulAssociator_eq_zero] at hass
  intro x y z
  rw [hass, hass, hass, add_zero, add_zero]

end Example42

end Papers.arxiv_2603_11218
