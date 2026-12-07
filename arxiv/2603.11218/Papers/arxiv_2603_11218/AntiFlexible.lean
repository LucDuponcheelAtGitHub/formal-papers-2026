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

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Anti-Flexible Algebras and Pre-Lie Structures on Lie Algebras

Formalization of Section 2 of Xerxes D. Arsiwalla and Fernando Olivie Méndez Méndez,
*Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `SatisfiesAssociatorPerm`, `IsSubgroupAssociative`: permutation and subgroup associator
  identities (Eqs. (1)–(2)).
- `IsAntiFlexible`, `IsRightSymmetric`: anti-flexible and right-symmetric bilinear
  multiplications (Definition 2.1).
- `akivis_jacobi_identity`, `IsAntiFlexible.isLieAdmissible`: the Teichmüller–Akivis identity
  (Eq. (4), with corrected overall sign) and Lie-admissibility of anti-flexible algebras.
- `IsPreAlgebraicStructure`, `IsAntiFlexibleStructure`, `IsLeftSymmetricStructure`,
  `IsRightSymmetricStructure`, `AdmitsAntiFlexibleStructure`: pre-algebraic and pre-Lie
  structures compatible with a given Lie bracket (Definition 2.2).
- `satisfiesAssociatorPerm_flip`, `isAntiFlexible_flip_iff`,
  `isLeftSymmetric_flip_iff_isRightSymmetric`: opposite-algebra behavior (Proposition 2.1).
- `isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric`,
  `isRightSymmetric_of_isLeftSymmetric_of_isAntiFlexible`,
  `isLeftSymmetric_of_isRightSymmetric_of_isAntiFlexible`: two-of-three implication among LSA,
  RSA, and AFA (Proposition 2.2).
- `isAssociative_of_comm_or_anticomm_of_isAntiFlexible`: repaired characterization showing
  commutative or anticommutative AFAs over 2-torsion-free modules are associative
  (Proposition 2.3).
- `isAntiFlexible_iff_lie_leftMul_rightMul_comm`, `isAntiFlexibleStructure_iff_symmMul_bracket`,
  `isAntiFlexibleStructure_of_lsa_of_rightMul_antiRep`: operator commutator characterizations and
  LSA anti-representation corollary (Proposition 2.4, Corollary 2.1).
- `ad_eq_leftMul_sub_rightMul`, `rightAlgCurvature`, `leftAlgCurvature_eq_neg_rightAlgCurvature`:
  adjoint decomposition and curvature matching for AFAs (Eqs. (9)–(10)).
- `ex21Mul`, `ex22Mul`, `ex22Sl2Bracket`: three-dimensional solvable AFA examples and the
  $\mathfrak{sl}(2, \mathbb{C})$ triple extension (Examples 2.1–2.2).

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`):
  - Eq. (1) (`csa1.tex:104–106`) — `SatisfiesAssociatorPerm`
  - Eq. (2) (`csa1.tex:108–112`) — `IsSubgroupAssociative`
  - Definition 2.1 (`csa1.tex:116–123`) — `IsAntiFlexible`, `IsRightSymmetric`
  - Eq. (4) (`csa1.tex:126–129`) — `akivis_jacobi_identity`,
    `IsAntiFlexible.isLieAdmissible`
  - Definition 2.2 (`csa1.tex:140–147`) — `IsPreAlgebraicStructure`, `IsAntiFlexibleStructure`,
    `AdmitsAntiFlexibleStructure`
  - Proposition 2.1 (`csa1.tex:153–167`) — `satisfiesAssociatorPerm_flip`,
    `isAntiFlexible_flip_iff`, `isLeftSymmetric_flip_iff_isRightSymmetric`
  - Proposition 2.2 (`csa1.tex:172–185`) —
    `isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric`,
    `isRightSymmetric_of_isLeftSymmetric_of_isAntiFlexible`,
    `isLeftSymmetric_of_isRightSymmetric_of_isAntiFlexible`
  - Proposition 2.3 (`csa1.tex:199–212`) —
    `isAssociative_of_comm_or_anticomm_of_isAntiFlexible`
  - Proposition 2.4 (`csa1.tex:218–243`) —
    `isAntiFlexible_iff_lie_leftMul_rightMul_comm`,
    `isAntiFlexibleStructure_iff_symmMul_bracket`
  - Corollary 2.1 (`csa1.tex:246–248`) — `isAntiFlexibleStructure_of_lsa_of_rightMul_antiRep`
  - Eqs. (9)–(10) (`csa1.tex:257–267`) — `ad_eq_leftMul_sub_rightMul`,
    `rightAlgCurvature`, `leftAlgCurvature_eq_neg_rightAlgCurvature`
  - Examples 2.1–2.2 (`csa1.tex:279–320`) — `ex21Mul`, `ex22Mul`, `ex22Sl2Bracket`

## Formalization notes

- Eq. (4) (`csa1.tex:126–129`):
  `[x_1, [x_2, x_3]] + [x_2, [x_3, x_1]] + [x_3, [x_1, x_2]]`
  equals `-∑_{σ ∈ S_3} sgn(σ) (x_{σ(1)}, x_{σ(2)}, x_{σ(3)})` (with an overall minus sign;
  the plus sign holds for `[[x_1, x_2], x_3] + ...`).
- Proposition 2.3 (`csa1.tex:199–212`): associative commutative or
  anticommutative algebras (e.g., `ℂ`) satisfy Eq. (1) for LSA, RSA, and AFA because all
  associators vanish; over a 2-torsion-free module, commutative or anticommutative AFAs, LSAs,
  and RSAs are precisely associative algebras.
- Proposition 2.4 (`csa1.tex:218–243`): items (2) and (3) require the compatibility
  condition `x · y - y · x = [x, y]`, and `(3) → (1)` requires 2-torsion-freeness because
  `[S_x, S_y] - [ad_x, ad_y] = 2 ([L_x, R_y] + [R_x, L_y])`.
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap

/-! ### 1. Permutation Associator Identities and Anti-Flexible Algebras -/

section Definitions

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Eq. (1): an `R`-bilinear multiplication `mul` satisfies the associator permutation identity
for `σ ∈ S₃` if `(x₀, x₁, x₂) = (x_{σ(0)}, x_{σ(1)}, x_{σ(2)})` for all `x : Fin 3 → U`. -/
@[expose] def SatisfiesAssociatorPerm (mul : U →ₗ[R] U →ₗ[R] U) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ x : Fin 3 → U, mulAssociator mul (x 0) (x 1) (x 2) =
    mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2))

/-- Definitional unfolding of `SatisfiesAssociatorPerm`. -/
theorem satisfiesAssociatorPerm_def (mul : U →ₗ[R] U →ₗ[R] U) (σ : Equiv.Perm (Fin 3)) :
    SatisfiesAssociatorPerm mul σ ↔
      ∀ x : Fin 3 → U, mulAssociator mul (x 0) (x 1) (x 2) =
        mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) :=
  Iff.rfl

/-- Eq. (2): an `R`-bilinear multiplication `mul` satisfies the signed subgroup associator
identity for `G ≤ S₃` if
`∑ σ ∈ S₃, (if σ ∈ G then sgn(σ) else 0) •`
`  (x_{σ(0)}, x_{σ(1)}, x_{σ(2)}) = 0`. -/
@[expose] def IsSubgroupAssociative (mul : U →ₗ[R] U →ₗ[R] U) (G : Subgroup (Equiv.Perm (Fin 3))) :
    Prop := by
  classical
  exact ∀ x : Fin 3 → U,
    ∑ σ : Equiv.Perm (Fin 3),
      (if σ ∈ G then (Equiv.Perm.sign σ : ℤ) else 0) •
        mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) = 0

/-- Definitional unfolding of `IsSubgroupAssociative`. -/
theorem isSubgroupAssociative_def (mul : U →ₗ[R] U →ₗ[R] U)
    (G : Subgroup (Equiv.Perm (Fin 3))) :
    IsSubgroupAssociative mul G ↔
      by
        classical
        exact ∀ x : Fin 3 → U,
          ∑ σ : Equiv.Perm (Fin 3),
            (if σ ∈ G then (Equiv.Perm.sign σ : ℤ) else 0) •
              mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) = 0 :=
  Iff.rfl

/-- Definition 2.1: an `R`-bilinear multiplication `mul` is *anti-flexible* (center-symmetric) if
its associator satisfies `(x, y, z) = (z, y, x)` for all `x, y, z`. -/
@[expose] def IsAntiFlexible (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul z y x

/-- Definitional unfolding of `IsAntiFlexible`. -/
theorem isAntiFlexible_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔ ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul z y x :=
  Iff.rfl

@[simp, grind =]
theorem isAntiFlexible_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔
      ∀ x y z : U, mul (mul x y) z - mul x (mul y z) = mul (mul z y) x - mul z (mul y x) :=
  Iff.rfl

/-- An `R`-bilinear multiplication `mul` is *right-symmetric* if its associator is symmetric in
its last two arguments: `(x, y, z) = (x, z, y)`. -/
@[expose] def IsRightSymmetric (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul x z y

/-- Definitional unfolding of `IsRightSymmetric`. -/
theorem isRightSymmetric_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsRightSymmetric mul ↔ ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul x z y :=
  Iff.rfl

@[simp, grind =]
theorem isRightSymmetric_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsRightSymmetric mul ↔
      ∀ x y z : U, mul (mul x y) z - mul x (mul y z) = mul (mul x z) y - mul x (mul z y) :=
  Iff.rfl

/-- `IsAntiFlexible` is Eq. (1) for the transposition `(1 3)` (`Equiv.swap 0 2`). -/
theorem isAntiFlexible_iff_satisfiesAssociatorPerm (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔ SatisfiesAssociatorPerm mul (Equiv.swap 0 2) := by
  refine ⟨fun h x ↦ h (x 0) (x 1) (x 2), fun h x y z ↦ ?_⟩
  have h0 := h ![x, y, z]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    using h0

/-- `IsLeftSymmetric` is Eq. (1) for the transposition `(1 2)` (`Equiv.swap 0 1`). -/
theorem isLeftSymmetric_iff_satisfiesAssociatorPerm (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLeftSymmetric mul ↔ SatisfiesAssociatorPerm mul (Equiv.swap 0 1) := by
  refine ⟨fun h x ↦ h (x 0) (x 1) (x 2), fun h x y z ↦ ?_⟩
  have h0 := h ![x, y, z]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    using h0

/-- `IsRightSymmetric` is Eq. (1) for the transposition `(2 3)` (`Equiv.swap 1 2`). -/
theorem isRightSymmetric_iff_satisfiesAssociatorPerm (mul : U →ₗ[R] U →ₗ[R] U) :
    IsRightSymmetric mul ↔ SatisfiesAssociatorPerm mul (Equiv.swap 1 2) := by
  refine ⟨fun h x ↦ h (x 0) (x 1) (x 2), fun h x y z ↦ ?_⟩
  have h0 := h ![x, y, z]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
    using h0

/-- `IsAntiFlexible` is Eq. (2) for the order-2 subgroup generated by `(1 3)`. -/
theorem isAntiFlexible_iff_isSubgroupAssociative (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔ IsSubgroupAssociative mul (Subgroup.closure {Equiv.swap 0 2}) := by
  classical
  let G : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 2}
  have hmem : ∀ σ : Equiv.Perm (Fin 3), σ ∈ G ↔ σ = 1 ∨ σ = Equiv.swap 0 2 := by
    intro σ
    rw [Subgroup.mem_closure_singleton]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← hn, ← two_mul, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow]
      · right; rw [← hn, zpow_add, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul,
          zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  have hsum : ∀ x : Fin 3 → U,
      ∑ σ : Equiv.Perm (Fin 3),
        (if σ ∈ G then (Equiv.Perm.sign σ : ℤ) else 0) •
          mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) =
      mulAssociator mul (x 0) (x 1) (x 2) - mulAssociator mul (x 2) (x 1) (x 0) := by
    intro x
    have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
          Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by
      decide
    rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ G := G.one_mem
    have h2 : Equiv.swap (0 : Fin 3) 2 ∈ G := Subgroup.subset_closure rfl
    have h3 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∉ G := by
      rw [hmem]; decide
    have h4 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∉ G := by
      rw [hmem]; decide
    have h5 : Equiv.swap (0 : Fin 3) 1 ∉ G := by
      rw [hmem]; decide
    have h6 : Equiv.swap (1 : Fin 3) 2 ∉ G := by
      rw [hmem]; decide
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, zero_smul, zero_add,
      Equiv.Perm.sign_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), Units.val_neg, neg_smul,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    abel
  refine ⟨fun h x ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hsum x, h (x 0) (x 1) (x 2), sub_self]
  · have hx : ∑ σ : Equiv.Perm (Fin 3),
        (if σ ∈ G then (Equiv.Perm.sign σ : ℤ) else 0) •
          mulAssociator mul (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) = 0 :=
      h ![x, y, z]
    rw [hsum ![x, y, z]] at hx
    simpa using sub_eq_zero.mp hx

end Definitions

/-! ### 2. Akivis Identity (Eq. (4)) and Lie-Admissibility -/

section AkivisAndLieAdmissible

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- **Teichmüller–Akivis identity** (Eq. (4) with corrected sign): for any `R`-bilinear product
`mul`, the cyclic commutator sum `[x₀, [x₁, x₂]] + [x₁, [x₂, x₀]] + [x₂, [x₀, x₁]]` equals
`-∑_{σ ∈ S₃} sgn(σ) • (x_{σ(0)}, x_{σ(1)}, x_{σ(2)})`. -/
theorem akivis_jacobi_identity (mul : U →ₗ[R] U →ₗ[R] U) (x : Fin 3 → U) :
    commBracket mul (x 0) (commBracket mul (x 1) (x 2)) +
      commBracket mul (x 1) (commBracket mul (x 2) (x 0)) +
      commBracket mul (x 2) (commBracket mul (x 0) (x 1)) =
    -∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • mulAssociator mul (x (σ 0)) (x (σ 1)) (x (σ 2)) := by
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
    Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Function.comp_apply, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
    mul_neg, neg_neg, mul_one, Units.val_one, Units.val_neg,
    one_zsmul, neg_smul, commBracket_apply, mulAssociator_apply, map_sub]
  abel

/-- Every anti-flexible `R`-bilinear multiplication is Lie-admissible. -/
theorem IsAntiFlexible.isLieAdmissible {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    IsLieAdmissible mul := by
  rw [isLieAdmissible_iff]
  intro u v w
  have h1 := h u v w
  have h2 := h v w u
  have h3 := h w u v
  simp only [mulAssociator_apply] at h1 h2 h3
  have hsum :
      (mul (mul u v) w - mul u (mul v w)) +
        (mul (mul v w) u - mul v (mul w u)) +
        (mul (mul w u) v - mul w (mul u v)) =
      (mul (mul w v) u - mul w (mul v u)) +
        (mul (mul u w) v - mul u (mul w v)) +
        (mul (mul v u) w - mul v (mul u w)) := by
    rw [h1, h2, h3]
  have hjac :
      commBracket mul u (commBracket mul v w) +
        commBracket mul v (commBracket mul w u) +
        commBracket mul w (commBracket mul u v) =
      ((mul (mul w v) u - mul w (mul v u)) +
        (mul (mul u w) v - mul u (mul w v)) +
        (mul (mul v u) w - mul v (mul u w))) -
      ((mul (mul u v) w - mul u (mul v w)) +
        (mul (mul v w) u - mul v (mul w u)) +
        (mul (mul w u) v - mul w (mul u v))) := by
    simp only [commBracket_apply, map_sub]
    abel
  rw [hjac, hsum, sub_self]

/-- Every right-symmetric `R`-bilinear multiplication is Lie-admissible. -/
theorem IsRightSymmetric.isLieAdmissible {mul : U →ₗ[R] U →ₗ[R] U} (h : IsRightSymmetric mul) :
    IsLieAdmissible mul := by
  rw [isLieAdmissible_iff]
  intro u v w
  have h1 := h u v w
  have h2 := h v w u
  have h3 := h w u v
  simp only [mulAssociator_apply] at h1 h2 h3
  have hsum :
      (mul (mul u v) w - mul u (mul v w)) +
        (mul (mul v w) u - mul v (mul w u)) +
        (mul (mul w u) v - mul w (mul u v)) =
      (mul (mul u w) v - mul u (mul w v)) +
        (mul (mul v u) w - mul v (mul u w)) +
        (mul (mul w v) u - mul w (mul v u)) := by
    rw [h1, h2, h3]
  have hjac :
      commBracket mul u (commBracket mul v w) +
        commBracket mul v (commBracket mul w u) +
        commBracket mul w (commBracket mul u v) =
      ((mul (mul u w) v - mul u (mul w v)) +
        (mul (mul v u) w - mul v (mul u w)) +
        (mul (mul w v) u - mul w (mul v u))) -
      ((mul (mul u v) w - mul u (mul v w)) +
        (mul (mul v w) u - mul v (mul w u)) +
        (mul (mul w u) v - mul w (mul u v))) := by
    simp only [commBracket_apply, map_sub]
    abel
  rw [hjac, hsum, sub_self]

end AkivisAndLieAdmissible

/-! ### 3. Pre-Algebraic and Anti-Flexible Structures on Lie Algebras (Definition 2.2) -/

section LieStructures

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A bilinear product `mul : L →ₗ[R] L →ₗ[R] L` is a *pre-algebraic structure* on `L` if its
commutator recovers the Lie bracket: `mul x y - mul y x = ⁅x, y⁆` for all `x, y ∈ L`. -/
@[expose] def IsPreAlgebraicStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  ∀ x y : L, mul x y - mul y x = ⁅x, y⁆

/-- Definitional unfolding of `IsPreAlgebraicStructure`. -/
theorem isPreAlgebraicStructure_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsPreAlgebraicStructure mul ↔ ∀ x y : L, mul x y - mul y x = ⁅x, y⁆ :=
  Iff.rfl

/-- Equivalence `IsPreAlgebraicStructure mul ↔ commBracket mul = LieAlgebra.lieBracket R L`. -/
theorem isPreAlgebraicStructure_iff_commBracket_eq (mul : L →ₗ[R] L →ₗ[R] L) :
    IsPreAlgebraicStructure mul ↔ commBracket mul = LieAlgebra.lieBracket R L := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext x y; exact h x y
  · exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- Definition 2.2: an *anti-flexible structure* on a Lie algebra `L` is an anti-flexible
bilinear product `mul` whose commutator equals the Lie bracket of `L`. -/
@[expose] def IsAntiFlexibleStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsAntiFlexible mul ∧ IsPreAlgebraicStructure mul

/-- Definitional unfolding of `IsAntiFlexibleStructure`. -/
theorem isAntiFlexibleStructure_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsAntiFlexibleStructure mul ↔ IsAntiFlexible mul ∧ IsPreAlgebraicStructure mul :=
  Iff.rfl

/-- A *left-symmetric structure* on a Lie algebra `L` is a left-symmetric bilinear product `mul`
whose commutator equals the Lie bracket of `L`. -/
@[expose] def IsLeftSymmetricStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsLeftSymmetric mul ∧ IsPreAlgebraicStructure mul

/-- A *right-symmetric structure* on a Lie algebra `L` is a right-symmetric bilinear product `mul`
whose commutator equals the Lie bracket of `L`. -/
@[expose] def IsRightSymmetricStructure (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsRightSymmetric mul ∧ IsPreAlgebraicStructure mul

variable (R L) in
/-- Predicate asserting that the Lie algebra `L` admits an anti-flexible structure. -/
@[expose] def AdmitsAntiFlexibleStructure : Prop :=
  ∃ mul : L →ₗ[R] L →ₗ[R] L, IsAntiFlexibleStructure mul

variable (R L) in
/-- Predicate asserting that the Lie algebra `L` admits a left-symmetric structure. -/
@[expose] def AdmitsLeftSymmetricStructure : Prop :=
  ∃ mul : L →ₗ[R] L →ₗ[R] L, IsLeftSymmetricStructure mul

variable (R L) in
/-- Predicate asserting that the Lie algebra `L` admits a right-symmetric structure. -/
@[expose] def AdmitsRightSymmetricStructure : Prop :=
  ∃ mul : L →ₗ[R] L →ₗ[R] L, IsRightSymmetricStructure mul

end LieStructures

/-! ### 4. Propositions 2.1, 2.2, 2.3, 2.4, Corollary 2.1, and Curvature Matching -/

section Properties

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Associator of the opposite bilinear product `mul.flip` satisfies
`ass_{mul.flip}(x, y, z) = -ass_{mul}(z, y, x)`. -/
theorem mulAssociator_flip (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulAssociator mul.flip x y z = -mulAssociator mul z y x := by
  simp only [mulAssociator_apply, LinearMap.flip_apply]
  abel

/-- **Proposition 2.1**: if `mul` satisfies Eq. (1) for `σ ∈ S₃`, then the opposite product
`mul.flip` (`x ∘ y = y · x`) satisfies Eq. (1) for `(1 3) * σ * (1 3)`. -/
theorem satisfiesAssociatorPerm_flip {mul : U →ₗ[R] U →ₗ[R] U} {σ : Equiv.Perm (Fin 3)}
    (h : SatisfiesAssociatorPerm mul σ) :
    SatisfiesAssociatorPerm mul.flip (Equiv.swap 0 2 * σ * Equiv.swap 0 2) := by
  intro x
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have h1 : mulAssociator mul.flip (x 0) (x 1) (x 2) =
      -mulAssociator mul ((x ∘ τ) 0) ((x ∘ τ) 1) ((x ∘ τ) 2) := by
    rw [mulAssociator_flip]
    have ht0 : (x ∘ τ) 0 = x 2 := by simp [τ]
    have ht1 : (x ∘ τ) 1 = x 1 := by
      simp [τ,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    have ht2 : (x ∘ τ) 2 = x 0 := by simp [τ]
    rw [ht0, ht1, ht2]
  have h2 := congrArg Neg.neg (h (x ∘ τ))
  have h3 : -mulAssociator mul ((x ∘ τ) (σ 0)) ((x ∘ τ) (σ 1)) ((x ∘ τ) (σ 2)) =
      mulAssociator mul.flip (x ((τ * σ * τ) 0)) (x ((τ * σ * τ) 1)) (x ((τ * σ * τ) 2)) := by
    rw [mulAssociator_flip]
    have h0 : (x ∘ τ) (σ 0) = x ((τ * σ * τ) 2) := by simp [τ, Equiv.Perm.mul_apply]
    have h1' : (x ∘ τ) (σ 1) = x ((τ * σ * τ) 1) := by
      simp [τ, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    have h2' : (x ∘ τ) (σ 2) = x ((τ * σ * τ) 0) := by simp [τ, Equiv.Perm.mul_apply]
    rw [h0, h1', h2']
  exact h1.trans (h2.trans h3)

/-- Anti-flexible algebras are self-opposite (`IsAntiFlexible mul.flip ↔ IsAntiFlexible mul`). -/
theorem isAntiFlexible_flip_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul.flip ↔ IsAntiFlexible mul := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have h' := h z y x
    rw [mulAssociator_flip, mulAssociator_flip, neg_inj] at h'
    exact h'
  · rw [mulAssociator_flip, mulAssociator_flip, neg_inj]
    exact h z y x

/-- Left-symmetric and right-symmetric algebras are mutually opposite. -/
theorem isLeftSymmetric_flip_iff_isRightSymmetric (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLeftSymmetric mul.flip ↔ IsRightSymmetric mul := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have h' := h z y x
    rw [mulAssociator_flip, mulAssociator_flip, neg_inj] at h'
    exact h'
  · rw [mulAssociator_flip, mulAssociator_flip, neg_inj]
    exact h z y x

/-- **Proposition 2.2 (part 1)**: any product that is both left-symmetric and right-symmetric
is anti-flexible. -/
theorem isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric {mul : U →ₗ[R] U →ₗ[R] U}
    (hL : IsLeftSymmetric mul) (hR : IsRightSymmetric mul) : IsAntiFlexible mul := by
  intro x y z
  calc
    mulAssociator mul x y z = mulAssociator mul x z y := hR x y z
    _ = mulAssociator mul z x y := hL x z y
    _ = mulAssociator mul z y x := hR z x y

/-- **Proposition 2.2 (part 2)**: any product that is both left-symmetric and anti-flexible
is right-symmetric. -/
theorem isRightSymmetric_of_isLeftSymmetric_of_isAntiFlexible {mul : U →ₗ[R] U →ₗ[R] U}
    (hL : IsLeftSymmetric mul) (hA : IsAntiFlexible mul) : IsRightSymmetric mul := by
  intro x y z
  calc
    mulAssociator mul x y z = mulAssociator mul y x z := hL x y z
    _ = mulAssociator mul z x y := hA y x z
    _ = mulAssociator mul x z y := hL z x y

/-- **Proposition 2.2 (part 3)**: any product that is both right-symmetric and anti-flexible
is left-symmetric. -/
theorem isLeftSymmetric_of_isRightSymmetric_of_isAntiFlexible {mul : U →ₗ[R] U →ₗ[R] U}
    (hR : IsRightSymmetric mul) (hA : IsAntiFlexible mul) : IsLeftSymmetric mul := by
  intro x y z
  calc
    mulAssociator mul x y z = mulAssociator mul z y x := hA x y z
    _ = mulAssociator mul z x y := hR z y x
    _ = mulAssociator mul y x z := hA z x y

/-- Eq. (6) (`csa1.tex:204–206`): in any commutative or anticommutative algebra
(`mul x y = ± mul y x`), the associator satisfies `(x, y, z) = -(z, y, x)`. -/
theorem mulAssociator_eq_neg_swap_of_comm_or_anticomm {mul : U →ₗ[R] U →ₗ[R] U}
    (h : (∀ x y : U, mul x y = mul y x) ∨ (∀ x y : U, mul x y = -mul y x)) (x y z : U) :
    mulAssociator mul x y z = -mulAssociator mul z y x := by
  rcases h with hcomm | hanti
  · simp only [mulAssociator_apply]
    rw [hcomm (mul x y) z, hcomm x y, hcomm x (mul y z), hcomm y z]
    abel
  · simp only [mulAssociator_apply]
    have h1 : mul (mul x y) z = mul z (mul y x) := by
      calc
        mul (mul x y) z = -mul z (mul x y) := hanti (mul x y) z
        _ = -mul z (-mul y x) := by rw [hanti x y]
        _ = -(-mul z (mul y x)) := by rw [map_neg]
        _ = mul z (mul y x) := neg_neg _
    have h2 : mul x (mul y z) = mul (mul z y) x := by
      calc
        mul x (mul y z) = -mul (mul y z) x := hanti x (mul y z)
        _ = -mul (-mul z y) x := by rw [hanti y z]
        _ = -(-mul (mul z y) x) := by simp
        _ = mul (mul z y) x := neg_neg _
    rw [h1, h2]
    abel

/-- **Proposition 2.3 (repaired)**: over a `2`-torsion-free module `U`, any commutative or
anticommutative anti-flexible multiplication is associative. -/
theorem isAssociative_of_comm_or_anticomm_of_isAntiFlexible
    (h2 : ∀ u : U, u + u = 0 → u = 0)
    {mul : U →ₗ[R] U →ₗ[R] U}
    (hcomm : (∀ x y : U, mul x y = mul y x) ∨ (∀ x y : U, mul x y = -mul y x))
    (hafa : IsAntiFlexible mul) : IsAssociative mul := by
  rw [isAssociative_iff_mulAssociator_eq_zero]
  intro x y z
  have h1 := mulAssociator_eq_neg_swap_of_comm_or_anticomm hcomm x y z
  rw [← hafa x y z] at h1
  exact h2 _ (add_eq_zero_iff_eq_neg.mpr h1)

/-- **Proposition 2.3 (LSA case, repaired)**: over a `2`-torsion-free module `U`, any
commutative or anticommutative left-symmetric multiplication is associative. -/
theorem isAssociative_of_comm_or_anticomm_of_isLeftSymmetric
    (h2 : ∀ u : U, u + u = 0 → u = 0)
    {mul : U →ₗ[R] U →ₗ[R] U}
    (hcomm : (∀ x y : U, mul x y = mul y x) ∨ (∀ x y : U, mul x y = -mul y x))
    (hlsa : IsLeftSymmetric mul) : IsAssociative mul := by
  have hrsa : IsRightSymmetric mul := by
    intro x y z
    have h1 := mulAssociator_eq_neg_swap_of_comm_or_anticomm hcomm x y z
    have h2' := mulAssociator_eq_neg_swap_of_comm_or_anticomm hcomm x z y
    have h3 := hlsa z y x
    rw [h3, ← h2'] at h1
    exact h1
  exact isAssociative_of_comm_or_anticomm_of_isAntiFlexible h2 hcomm
    (isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric hlsa hrsa)

/-- **Proposition 2.3 (RSA case, repaired)**: over a `2`-torsion-free module `U`, any
commutative or anticommutative right-symmetric multiplication is associative. -/
theorem isAssociative_of_comm_or_anticomm_of_isRightSymmetric
    (h2 : ∀ u : U, u + u = 0 → u = 0)
    {mul : U →ₗ[R] U →ₗ[R] U}
    (hcomm : (∀ x y : U, mul x y = mul y x) ∨ (∀ x y : U, mul x y = -mul y x))
    (hrsa : IsRightSymmetric mul) : IsAssociative mul := by
  have hlsa : IsLeftSymmetric mul := by
    intro x y z
    have h1 := mulAssociator_eq_neg_swap_of_comm_or_anticomm hcomm x y z
    have h2' := mulAssociator_eq_neg_swap_of_comm_or_anticomm hcomm y x z
    have h3 := hrsa z y x
    rw [h3, ← h2'] at h1
    exact h1
  exact isAssociative_of_comm_or_anticomm_of_isAntiFlexible h2 hcomm
    (isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric hlsa hrsa)

end Properties

section OperatorEquivalences

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Symmetric multiplication endomorphism `S_x = L_x + R_x` of an `R`-bilinear product `mul`. -/
def symmMul (mul : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R L :=
  leftMul mul x + rightMul mul x

/-- Evaluation of `symmMul mul x y = mul x y + mul y x`. -/
@[simp, grind =]
theorem symmMul_apply (mul : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    symmMul mul x y = mul x y + mul y x := by rfl

/-- **Proposition 2.4 (`1 ↔ 2`)**: an `R`-bilinear product `mul` is anti-flexible if and only
if `[L_x, R_y] = [L_y, R_x]` for all `x, y ∈ L`. -/
theorem isAntiFlexible_iff_lie_leftMul_rightMul_comm (mul : L →ₗ[R] L →ₗ[R] L) :
    IsAntiFlexible mul ↔
      ∀ x y : L, ⁅leftMul mul x, rightMul mul y⁆ = ⁅leftMul mul y, rightMul mul x⁆ := by
  refine ⟨fun h x y ↦ ?_, fun h x z y ↦ ?_⟩
  · ext z
    have hxyz := h x z y
    simp only [mulAssociator_apply] at hxyz
    have hid :
        ⁅leftMul mul x, rightMul mul y⁆ z - ⁅leftMul mul y, rightMul mul x⁆ z =
          (mul (mul y z) x - mul y (mul z x)) - (mul (mul x z) y - mul x (mul z y)) := by
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
        leftMul_apply, rightMul_apply]
      abel
    exact sub_eq_zero.mp (by rw [hid, hxyz, sub_self])
  · have hz := DFunLike.congr_fun (h x y) z
    have hid :
        mulAssociator mul x z y - mulAssociator mul y z x =
          ⁅leftMul mul y, rightMul mul x⁆ z - ⁅leftMul mul x, rightMul mul y⁆ z := by
      simp only [mulAssociator_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        mul_apply_eq_comp, leftMul_apply, rightMul_apply]
      abel
    exact sub_eq_zero.mp (by rw [hid, hz, sub_self])

/-- **Proposition 2.4 (`1 ↔ 3`, repaired)**: for a pre-algebraic structure `mul` on a
`2`-torsion-free Lie algebra `L`, `IsAntiFlexibleStructure mul` holds if and only if
`[S_x, S_y] = ad_{[x, y]}` for all `x, y ∈ L`. -/
theorem isAntiFlexibleStructure_iff_symmMul_bracket
    (h2 : ∀ u : L, u + u = 0 → u = 0)
    {mul : L →ₗ[R] L →ₗ[R] L} (hpre : IsPreAlgebraicStructure mul) :
    IsAntiFlexibleStructure mul ↔
      ∀ x y : L, ⁅symmMul mul x, symmMul mul y⁆ = LieAlgebra.ad R L ⁅x, y⁆ := by
  have had : ∀ x : L, LieAlgebra.ad R L x = leftMul mul x - rightMul mul x := by
    intro x; ext z
    simpa [LieAlgebra.ad_apply, leftMul_apply, rightMul_apply] using (hpre x z).symm
  have hdiff : ∀ x y : L,
      ⁅symmMul mul x, symmMul mul y⁆ - LieAlgebra.ad R L ⁅x, y⁆ =
        (⁅leftMul mul x, rightMul mul y⁆ - ⁅leftMul mul y, rightMul mul x⁆) +
          (⁅leftMul mul x, rightMul mul y⁆ - ⁅leftMul mul y, rightMul mul x⁆) := by
    intro x y
    rw [LieHom.map_lie, had x, had y, symmMul, symmMul]
    ext z
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.add_apply,
      mul_apply_eq_comp, leftMul_apply, rightMul_apply, map_add, map_sub]
    abel
  refine ⟨fun ⟨hafa, _⟩ x y ↦ ?_, fun hS ↦ ⟨?_, hpre⟩⟩
  · apply sub_eq_zero.mp
    rw [hdiff x y, (isAntiFlexible_iff_lie_leftMul_rightMul_comm mul).mp hafa x y, sub_self,
      add_zero]
  · rw [isAntiFlexible_iff_lie_leftMul_rightMul_comm]
    intro x y
    have h0 : (⁅leftMul mul x, rightMul mul y⁆ - ⁅leftMul mul y, rightMul mul x⁆) +
        (⁅leftMul mul x, rightMul mul y⁆ - ⁅leftMul mul y, rightMul mul x⁆) = 0 := by
      rw [← hdiff x y, hS x y, sub_self]
    ext z
    exact sub_eq_zero.mp (h2 _ (by simpa using DFunLike.congr_fun h0 z))

/-- **Corollary 2.1**: if `mul` is a left-symmetric structure on `L` and the right-multiplication
operator `R : L → gl(L)` is a Lie anti-representation (`R_{[x, y]} = -[R_x, R_y]`), then `mul`
is an anti-flexible structure. -/
theorem isAntiFlexibleStructure_of_lsa_of_rightMul_antiRep {mul : L →ₗ[R] L →ₗ[R] L}
    (hlsa : IsLeftSymmetricStructure mul)
    (hanti : ∀ x y : L, rightMul mul ⁅x, y⁆ = -⁅rightMul mul x, rightMul mul y⁆) :
    IsAntiFlexibleStructure mul := by
  refine ⟨?_, hlsa.2⟩
  rw [isAntiFlexible_iff_lie_leftMul_rightMul_comm]
  intro x y
  have had : ∀ u : L, LieAlgebra.ad R L u = leftMul mul u - rightMul mul u := by
    intro u; ext z
    simpa [LieAlgebra.ad_apply, leftMul_apply, rightMul_apply] using (hlsa.2 u z).symm
  have h1 : ⁅leftMul mul x - rightMul mul x, leftMul mul y - rightMul mul y⁆ =
      leftMul mul ⁅x, y⁆ - rightMul mul ⁅x, y⁆ := by
    rw [← had x, ← had y, ← LieHom.map_lie, had ⁅x, y⁆]
  have hL : leftMul mul ⁅x, y⁆ = ⁅leftMul mul x, leftMul mul y⁆ := by
    have := hlsa.1.leftMul_commBracket x y
    rwa [(isPreAlgebraicStructure_iff_commBracket_eq mul).mp hlsa.2] at this
  rw [hL, hanti x y] at h1
  ext z
  have h1z := DFunLike.congr_fun h1 z
  have hid :
      ⁅leftMul mul x, rightMul mul y⁆ z - ⁅leftMul mul y, rightMul mul x⁆ z =
        (⁅leftMul mul x, leftMul mul y⁆ - -⁅rightMul mul x, rightMul mul y⁆) z -
          ⁅leftMul mul x - rightMul mul x, leftMul mul y - rightMul mul y⁆ z := by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.neg_apply,
      mul_apply_eq_comp, leftMul_apply, rightMul_apply, map_sub]
    abel
  exact sub_eq_zero.mp (by rw [hid, h1z, sub_self])

/-- Eq. (9) (`csa1.tex:257–260`): for any pre-algebraic structure `mul` on `L`,
`ad_x = L_x - R_x`. -/
theorem ad_eq_leftMul_sub_rightMul {mul : L →ₗ[R] L →ₗ[R] L}
    (hpre : IsPreAlgebraicStructure mul) (x : L) :
    LieAlgebra.ad R L x = leftMul mul x - rightMul mul x := by
  ext z
  simpa [LieAlgebra.ad_apply, leftMul_apply, rightMul_apply] using (hpre x z).symm

/-- Right-connection curvature operator `R_R(x, y) = [R_x, R_y] + R_{[x, y]}` associated to the
affine connection `∇̃_x = -R_x` (Section 2.2). -/
def rightAlgCurvature (mul : L →ₗ[R] L →ₗ[R] L) (x y : L) : Module.End R L :=
  ⁅rightMul mul x, rightMul mul y⁆ + rightMul mul (commBracket mul x y)

/-- Evaluation formula for `rightAlgCurvature`. -/
@[simp, grind =]
theorem rightAlgCurvature_apply (mul : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    rightAlgCurvature mul x y z =
      mul (mul z y) x - mul (mul z x) y + mul z (mul x y - mul y x) := by
  simp only [rightAlgCurvature, LinearMap.add_apply, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, mul_apply_eq_comp, rightMul_apply, commBracket_apply]

/-- Eq. (10) (`csa1.tex:264–267`): for any anti-flexible structure on `L`, the left and right
curvature operators match up to sign: `[L_x, L_y] - L_{[x, y]} = -([R_x, R_y] + R_{[x, y]})`. -/
theorem leftAlgCurvature_eq_neg_rightAlgCurvature {mul : L →ₗ[R] L →ₗ[R] L}
    (hafa : IsAntiFlexibleStructure mul) (x y : L) :
    ⁅leftMul mul x, leftMul mul y⁆ - leftMul mul ⁅x, y⁆ =
      -(⁅rightMul mul x, rightMul mul y⁆ + rightMul mul ⁅x, y⁆) := by
  have hcomm : ∀ u v : L, ⁅u, v⁆ = commBracket mul u v := fun u v ↦ (hafa.2 u v).symm
  rw [hcomm x y]
  ext z
  have h1 := hafa.1 x y z
  have h2 := hafa.1 y x z
  simp only [mulAssociator_apply] at h1 h2
  have hid :
      (⁅leftMul mul x, leftMul mul y⁆ - leftMul mul (commBracket mul x y)) z -
        (-(⁅rightMul mul x, rightMul mul y⁆ + rightMul mul (commBracket mul x y))) z =
      ((mul (mul z y) x - mul z (mul y x)) - (mul (mul x y) z - mul x (mul y z))) +
        ((mul (mul y x) z - mul y (mul x z)) - (mul (mul z x) y - mul z (mul x y))) := by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, mul_apply_eq_comp, leftMul_apply, rightMul_apply, commBracket_apply,
      map_sub]
    abel
  exact sub_eq_zero.mp (by rw [hid, h1, h2, sub_self, sub_self, add_zero])

end OperatorEquivalences

/-! ### 5. Examples 2.1 and 2.2 -/

section ExamplesSection2

/-- Example 2.1: three-dimensional bilinear multiplication on `Fin 3 → ℂ` defined by
`e₁ · e₁ = e₁`, `e₂ · e₂ = λ₂ e₂`, `e₃ · e₃ = λ₃ e₃`, `e₁ · e₂ = e₂`, `e₁ · e₃ = e₃`
(0-indexed `0, 1, 2`). -/
def ex21Mul (l2 l3 : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![x 0 * y 0, x 0 * y 1 + l2 * (x 1 * y 1), x 0 * y 2 + l3 * (x 2 * y 2)])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `ex21Mul l2 l3` is an anti-flexible algebra for all `l2, l3 : ℂ`. -/
theorem isAntiFlexible_ex21Mul (l2 l3 : ℂ) : IsAntiFlexible (ex21Mul l2 l3) := by
  intro x y z
  ext i
  fin_cases i <;> simp [mulAssociator_apply, ex21Mul] <;> ring

/-- When `l2 ≠ 0 ∨ l3 ≠ 0`, `ex21Mul l2 l3` is neither left-symmetric nor right-symmetric. -/
theorem not_lsa_and_not_rsa_ex21Mul {l2 l3 : ℂ} (hne : l2 ≠ 0 ∨ l3 ≠ 0) :
    ¬ IsLeftSymmetric (ex21Mul l2 l3) ∧ ¬ IsRightSymmetric (ex21Mul l2 l3) := by
  refine ⟨fun hlsa ↦ ?_, fun hrsa ↦ ?_⟩
  · rcases hne with hl2 | hl3
    · have h := congrFun (hlsa ![0, 1, 0] ![1, 0, 0] ![0, 1, 0]) 1
      simp only [mulAssociator_apply, ex21Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_add, mul_zero, mul_one, add_zero] at h
      exact hl2 (by linear_combination -h)
    · have h := congrFun (hlsa ![0, 0, 1] ![1, 0, 0] ![0, 0, 1]) 2
      simp only [mulAssociator_apply, ex21Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_add, mul_zero, mul_one, add_zero] at h
      exact hl3 (by linear_combination -h)
  · rcases hne with hl2 | hl3
    · have h := congrFun (hrsa ![0, 1, 0] ![1, 0, 0] ![0, 1, 0]) 1
      simp only [mulAssociator_apply, ex21Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_add, mul_zero, mul_one, add_zero] at h
      exact hl2 (by linear_combination -h)
    · have h := congrFun (hrsa ![0, 0, 1] ![1, 0, 0] ![0, 0, 1]) 2
      simp only [mulAssociator_apply, ex21Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_add, mul_zero, mul_one, add_zero] at h
      exact hl3 (by linear_combination -h)

/-- The commutator Lie algebra `BilinLie (commBracket (ex21Mul l2 l3))` of Example 2.1 has
brackets `[e₁, e₂] = e₂`, `[e₁, e₃] = e₃`, `[e₂, e₃] = 0` and is solvable. -/
theorem isSolvable_ex21Mul (l2 l3 : ℂ) :
    let hself : ∀ x : Fin 3 → ℂ, commBracket (ex21Mul l2 l3) x x = 0 := commBracket_self _
    let hjac : ∀ x y z : Fin 3 → ℂ,
        commBracket (ex21Mul l2 l3) x (commBracket (ex21Mul l2 l3) y z) +
          commBracket (ex21Mul l2 l3) y (commBracket (ex21Mul l2 l3) z x) +
          commBracket (ex21Mul l2 l3) z (commBracket (ex21Mul l2 l3) x y) = 0 :=
      (isAntiFlexible_ex21Mul l2 l3).isLieAdmissible
    @LieAlgebra.IsSolvable (BilinLie (commBracket (ex21Mul l2 l3)))
      (BilinLie.lieRing hself hjac) := by
  intro hself hjac
  let _ : LieRing (BilinLie (commBracket (ex21Mul l2 l3))) := BilinLie.lieRing hself hjac
  let _ : LieAlgebra ℂ (BilinLie (commBracket (ex21Mul l2 l3))) := BilinLie.lieAlgebra hself hjac
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]
  refine ⟨2, ?_⟩
  rw [← LieAlgebra.abelian_iff_derived_succ_eq_bot]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hx' : x ∈ ((LieAlgebra.derivedSeries ℂ (BilinLie (commBracket (ex21Mul l2 l3))) 1 :
      LieIdeal ℂ _) : LieSubalgebra ℂ _).toSubmodule := hx
  have hy' : y ∈ ((LieAlgebra.derivedSeries ℂ (BilinLie (commBracket (ex21Mul l2 l3))) 1 :
      LieIdeal ℂ _) : LieSubalgebra ℂ _).toSubmodule := hy
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hx' hy'
  apply Subtype.ext
  change ⁅x, y⁆ = 0
  clear hx hy
  induction hx' using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨a, b, rfl⟩
    induction hy' using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨c, d, rfl⟩
      ext i
      change commBracket (ex21Mul l2 l3)
        (commBracket (ex21Mul l2 l3) a.val b.val)
        (commBracket (ex21Mul l2 l3) c.val d.val) i = 0
      fin_cases i <;> simp [commBracket_apply, ex21Mul] <;> ring
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [lie_add, h1, h2]
    | smul r _ _ h1 => simp [lie_smul, h1]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [add_lie, h1, h2]
  | smul r _ _ h1 => simp [smul_lie, h1]

/-- Example 2.2: three-dimensional bilinear multiplication on `Fin 3 → ℂ` with parameter `δ : ℂ`
defined by `e₁ · e₂ = δ e₂`, `e₂ · e₁ = -i δ e₂`, `e₃ · e₁ = δ e₃`, `e₁ · e₃ = -i δ e₃`. -/
def ex22Mul (δ : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![0, δ * (x 0 * y 1 - Complex.I * (x 1 * y 0)),
      δ * (x 2 * y 0 - Complex.I * (x 0 * y 2))])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `ex22Mul δ` is an anti-flexible algebra for all `δ : ℂ`. -/
theorem isAntiFlexible_ex22Mul (δ : ℂ) : IsAntiFlexible (ex22Mul δ) := by
  intro x y z
  ext i
  fin_cases i
  · simp [mulAssociator_apply, ex22Mul]
  · simp only [mulAssociator_apply, ex22Mul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp only [mulAssociator_apply, ex22Mul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- In Example 2.2, for `δ ≠ 0`, rescaling the generators by `(δ * (1 + I))⁻¹` yields the
solvable Lie bracket `[e₁, e₂] = e₂` and `[e₃, e₁] = e₃`. -/
theorem ex22Mul_rescaled_brackets {δ : ℂ} (hδ : δ ≠ 0) :
    let s : ℂ := (δ * (1 + Complex.I))⁻¹
    let e1 : Fin 3 → ℂ := s • ![1, 0, 0]
    let e2 : Fin 3 → ℂ := s • ![0, 1, 0]
    let e3 : Fin 3 → ℂ := s • ![0, 0, 1]
    commBracket (ex22Mul δ) e1 e2 = e2 ∧
    commBracket (ex22Mul δ) e3 e1 = e3 ∧
    commBracket (ex22Mul δ) e2 e3 = 0 := by
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hprod : δ * (1 + Complex.I) ≠ 0 := mul_ne_zero hδ h1I
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [commBracket_apply, ex22Mul]
    · simp only [commBracket_apply, ex22Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        sub_zero, zero_sub, mul_neg]
      set s : ℂ := (δ * (1 + Complex.I))⁻¹
      calc
        δ * (s * s) - -(δ * (Complex.I * (s * s))) =
          (δ * (1 + Complex.I)) * s * s := by ring
        _ = 1 * s := by rw [mul_inv_cancel₀ hprod]
        _ = s * ![0, 1, 0] 1 := by simp
    · simp [commBracket_apply, ex22Mul]
  · ext i
    fin_cases i
    · simp [commBracket_apply, ex22Mul]
    · simp [commBracket_apply, ex22Mul]
    · simp only [commBracket_apply, ex22Mul, LinearMap.mk₂_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, sub_zero, zero_sub, mul_neg]
      set s : ℂ := (δ * (1 + Complex.I))⁻¹
      calc
        δ * (s * s) - -(δ * (Complex.I * (s * s))) =
          (δ * (1 + Complex.I)) * s * s := by ring
        _ = 1 * s := by rw [mul_inv_cancel₀ hprod]
        _ = s * ![0, 0, 1] 2 := by simp
  · ext i; fin_cases i <;> simp [commBracket_apply, ex22Mul]

/-- Example 2.2 (`sl₂` remark, lines 317–320): extending the Example 2.2 Lie bracket with
`[e₂, e₃] = (1/2) e₁` and rescaling `eᵢ ↦ 2 eᵢ` produces an `sl₂` triple `(2 e₁, 2 e₂, 2 e₃)`. -/
noncomputable def ex22Sl2Bracket : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![(1 / 2 : ℂ) * (x 1 * y 2 - x 2 * y 1),
      x 0 * y 1 - x 1 * y 0,
      x 2 * y 0 - x 0 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `ex22Sl2Bracket` satisfies the Jacobi identity and makes `BilinLie ex22Sl2Bracket` a Lie
algebra in which `(2 e₁, 2 e₂, 2 e₃)` is an `IsSl2Triple`. -/
theorem ex22Sl2Bracket_isSl2Triple :
    let hself : ∀ x : Fin 3 → ℂ, ex22Sl2Bracket x x = 0 := by
      intro x; ext i; fin_cases i <;> simp [ex22Sl2Bracket] <;> ring
    let hjac : ∀ x y z : Fin 3 → ℂ,
        ex22Sl2Bracket x (ex22Sl2Bracket y z) + ex22Sl2Bracket y (ex22Sl2Bracket z x) +
          ex22Sl2Bracket z (ex22Sl2Bracket x y) = 0 := by
      intro x y z; ext i; fin_cases i <;> simp [ex22Sl2Bracket] <;> ring
    @IsSl2Triple (BilinLie ex22Sl2Bracket) (BilinLie.lieRing hself hjac)
      (⟨(2 : ℂ) • ![1, 0, 0]⟩ : BilinLie ex22Sl2Bracket)
      (⟨(2 : ℂ) • ![0, 1, 0]⟩ : BilinLie ex22Sl2Bracket)
      (⟨(2 : ℂ) • ![0, 0, 1]⟩ : BilinLie ex22Sl2Bracket) := by
  intro hself hjac
  let _ : LieRing (BilinLie ex22Sl2Bracket) := BilinLie.lieRing hself hjac
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' := congrFun (congrArg BilinLie.val h0) 0
    simp at h0'
  · ext i
    change ex22Sl2Bracket ((2 : ℂ) • ![0, 1, 0]) ((2 : ℂ) • ![0, 0, 1]) i =
      ((2 : ℂ) • ![1, 0, 0]) i
    fin_cases i <;> simp [ex22Sl2Bracket]
  · ext i
    change ex22Sl2Bracket ((2 : ℂ) • ![1, 0, 0]) ((2 : ℂ) • ![0, 1, 0]) i =
      (2 • ((2 : ℂ) • ![0, 1, 0])) i
    fin_cases i <;> simp [ex22Sl2Bracket]
  · ext i
    change ex22Sl2Bracket ((2 : ℂ) • ![1, 0, 0]) ((2 : ℂ) • ![0, 0, 1]) i =
      (-(2 • ((2 : ℂ) • ![0, 0, 1]))) i
    fin_cases i <;> simp [ex22Sl2Bracket]

end ExamplesSection2

end Papers.arxiv_2603_11218
