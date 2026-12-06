module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Djordjević, "Solving the Sylvester
   equation in Banach modules", arXiv:2605.13419, https://arxiv.org/abs/2605.13419v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13419.Intertwining
public import Papers.arxiv_2605_13419.MatrixAlgebra

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Inhomogeneous Sylvester Equations via the Upper-Triangular Unit Group $\mathcal{M}_0^{-1}$

This module formalizes Section 3.4 of Bogdan D. Djordjević,
*Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419`), establishing the
group structure on $\mathcal{M}_0^{-1}$ (`Proposition 3.1`), the factorization correspondence
with the generalized intertwining set $\Omega$ (`Lemma 3.3`), the matrix solvability
and particular-solution theorem (`Theorem 3.3`), the non-solvability of $ax - xa = 1$
in any nontrivial complex unital Banach algebra (`Corollary 3.1`), and the two-equation
parameter system (`Corollary 3.2`).

## Main declarations

- `Papers.arxiv_2605_13419.commutantUpperUnitOfUnits` and
  `Papers.arxiv_2605_13419.isUnit_commutantUpper_iff`: the unit group
  $\mathcal{M}_0^{-1} := (\mathcal{M}_0)^\times$ (`Proposition 3.1`).
- `Papers.arxiv_2605_13419.exists_factorization_of_mem_intertwiningSet` and
  `Papers.arxiv_2605_13419.mem_intertwiningSet_of_factorization`: `Lemma 3.3`.
- `Papers.arxiv_2605_13419.sylvester_solvable_matrix_tfae`,
  `Papers.arxiv_2605_13419.particular_solution_matrix_uv_eq_and_solves`, and
  `Papers.arxiv_2605_13419.particular_solution_uv_eq_and_solves`: `Theorem 3.3`.
- `Papers.arxiv_2605_13419.not_exists_commutator_eq_one`: `Corollary 3.1`.
- `Papers.arxiv_2605_13419.sylvester_solvable_iff_exists_uv_system`:
  `Corollary 3.2`.

## Source correspondence

- `Sylvester_equation_in_Banach_bimodules.tex:375-381` (Proposition 3.1):
  `commutantUpperUnitOfUnits`, `isUnit_commutantUpper_iff`.
- `Sylvester_equation_in_Banach_bimodules.tex:386-435`:
  `exists_factorization_of_mem_intertwiningSet`, `mem_intertwiningSet_of_factorization`.
- `Sylvester_equation_in_Banach_bimodules.tex:438-495`:
  `sylvester_solvable_matrix_tfae`, `particular_solution_matrix_uv_eq_and_solves`,
  `particular_solution_uv_eq_and_solves`.
- `Sylvester_equation_in_Banach_bimodules.tex:499-537`:
  `not_exists_commutator_eq_one`.
- `Sylvester_equation_in_Banach_bimodules.tex:541-550`: `sylvester_solvable_iff_exists_uv_system`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_13419

open scoped RightActions

section GroupM0Inv

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- If a unit `u` commutes with `x`, then `u⁻¹` also commutes with `x`. -/
lemma commute_inv_of_commute {R : Type*} [Monoid R] {u : Rˣ} {x : R}
    (h : Commute (u : R) x) : Commute (↑u⁻¹ : R) x := by
  have h1 : (↑u⁻¹ : R) * ((u : R) * x) * (↑u⁻¹ : R) =
      (↑u⁻¹ : R) * (x * (u : R)) * (↑u⁻¹ : R) := by
    rw [h.eq]
  have h2 : (↑u⁻¹ : R) * x = x * (↑u⁻¹ : R) := by
    simpa [mul_assoc] using h1.symm
  exact h2

/-- **Proposition 3.1**: An element $\begin{bmatrix} u_1 & u_2 \\ 0 & u_4 \end{bmatrix}$
of $\mathcal{M}_0$ with units $u_1 \in A_1^\times$ and $u_4 \in A_2^\times$ defines an element
of the unit group $\mathcal{M}_0^{-1} := (\mathcal{M}_0)^\times$ with explicit inverse
$\begin{bmatrix} u_1^{-1} & -u_1^{-1} u_2 u_4^{-1} \\ 0 & u_4^{-1} \end{bmatrix}$. -/
@[expose, nolint defsWithUnderscore]
def commutantUpperUnitOfUnits {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M) (u₄ : A₂ˣ)
    (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    (commutantUpperSubalgebra (M := M) a b)ˣ where
  val := ⟨⟨(u₁ : A₁), u₂, PUnit.unit, (u₄ : A₂)⟩, hu₁, hu₄⟩
  inv := ⟨⟨(↑u₁⁻¹ : A₁), -((↑u₁⁻¹ : A₁) • u₂ <• (↑u₄⁻¹ : A₂)), PUnit.unit, (↑u₄⁻¹ : A₂)⟩,
    commute_inv_of_commute hu₁, (commute_inv_of_commute hu₄.symm).symm⟩
  val_inv := by
    ext
    · exact Units.mul_inv u₁
    · dsimp only [Subalgebra.coe_mul, OneMemClass.coe_one, BimoduleMatrix.mul_a12,
        BimoduleMatrix.one_a12]
      rw [smul_neg, ← mul_smul, Units.mul_inv, one_smul, neg_add_cancel]
    · exact Units.mul_inv u₄
  inv_val := by
    ext
    · exact Units.inv_mul u₁
    · dsimp only [Subalgebra.coe_mul, OneMemClass.coe_one, BimoduleMatrix.mul_a12,
        BimoduleMatrix.one_a12]
      rw [smul_neg, ← smul_comm (↑u₁⁻¹ : A₁), ← mul_smul, ← MulOpposite.op_mul,
        Units.inv_mul, MulOpposite.op_one, one_smul, add_neg_cancel]
    · exact Units.inv_mul u₄

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_val_a11 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M) (u₄ : A₂ˣ)
    (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    ((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a11 = u₁ := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_val_a12 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M) (u₄ : A₂ˣ)
    (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    ((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a12 = u₂ := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_val_a22 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M) (u₄ : A₂ˣ)
    (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    ((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a22 = u₄ := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_inv_val_a11 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M)
    (u₄ : A₂ˣ) (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    (((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄)⁻¹).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a11 = (↑u₁⁻¹ : A₁) := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_inv_val_a12 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M)
    (u₄ : A₂ˣ) (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    (((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄)⁻¹).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a12 =
      -((↑u₁⁻¹ : A₁) • u₂ <• (↑u₄⁻¹ : A₂)) := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp] theorem commutantUpperUnitOfUnits_inv_val_a22 {a : A₁} {b : A₂} (u₁ : A₁ˣ) (u₂ : M)
    (u₄ : A₂ˣ) (hu₁ : Commute (u₁ : A₁) a) (hu₄ : Commute b (u₄ : A₂)) :
    (((commutantUpperUnitOfUnits (M := M) u₁ u₂ u₄ hu₁ hu₄)⁻¹).1 :
      BimoduleMatrix A₁ M PUnit.{1} A₂).a22 = (↑u₄⁻¹ : A₂) := rfl

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- An element $U \in \mathcal{M}_0$ belongs to the unit group $\mathcal{M}_0^{-1}$ if and only
if its diagonal entries $U_{11}$ and $U_{22}$ are invertible in $A_1$ and $A_2$, respectively. -/
theorem isUnit_commutantUpper_iff {a : A₁} {b : A₂}
    (U : commutantUpperSubalgebra (M := M) a b) :
    IsUnit U ↔ IsUnit U.1.a11 ∧ IsUnit U.1.a22 := by
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨⟨⟨V.1.1.a11, V.2.1.a11, ?_, ?_⟩, rfl⟩, ⟨⟨V.1.1.a22, V.2.1.a22, ?_, ?_⟩, rfl⟩⟩
    · exact congrArg (fun X : commutantUpperSubalgebra a b ↦ X.1.a11) V.val_inv
    · exact congrArg (fun X : commutantUpperSubalgebra a b ↦ X.1.a11) V.inv_val
    · exact congrArg (fun X : commutantUpperSubalgebra a b ↦ X.1.a22) V.val_inv
    · exact congrArg (fun X : commutantUpperSubalgebra a b ↦ X.1.a22) V.inv_val
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₄, hu₄⟩⟩
    have hc1 : Commute (u₁ : A₁) a := hu₁ ▸ U.2.1
    have hc4 : Commute b (u₄ : A₂) := hu₄ ▸ U.2.2
    refine ⟨commutantUpperUnitOfUnits u₁ U.1.a12 u₄ hc1 hc4, ?_⟩
    ext <;> simp [hu₁, hu₄]

/-- **Lemma — Part (a)**: Let $a \in A_1^\times$, $b \in A_2^\times$ satisfy
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$. For every
$(z, w) \in \Omega$, there exist $U, V \in \mathcal{M}_0^{-1}$ such that
$N_0^2 = (U^{-1} N_0^- U)(V N_0^- V^{-1})$, $-(a u_1 v_2 + u_1 v_2 b) = z$, and
$a u_2 v_4 + u_2 v_4 b = w$. -/
theorem exists_factorization_of_mem_intertwiningSet {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane)
    {z w : M} (hzw : (z, w) ∈ intertwiningSet (a : A₁) (b : A₂)) :
    ∃ U V : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ,
      sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
        ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
        ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
          ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) ∧
      -((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
        (U.1.1.a11 • V.1.1.a12) <• (b : A₂)) = z ∧
      (a : A₁) • (U.1.1.a12 <• V.1.1.a22) +
        (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) = w := by
  set p₁ : M := regularSylvesterIntegral (a : A₁) (b : A₂) w
  set p₂ : M := regularSylvesterIntegral (a : A₁) (b : A₂) z
  have hp₁ : (a : A₁) • p₁ + p₁ <• (b : A₂) = w := regularSylvesterIntegral_spec ha hb w
  have hp₂ : (a : A₁) • p₂ + p₂ <• (b : A₂) = z := regularSylvesterIntegral_spec ha hb z
  let U : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ :=
    commutantUpperUnitOfUnits 1 p₁ 1 (Commute.one_left _) (Commute.one_right _)
  let V : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ :=
    commutantUpperUnitOfUnits 1 (-p₂) 1 (Commute.one_left _) (Commute.one_right _)
  have hconjU :
      ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
        negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
        ⟨(a : A₁), w, PUnit.unit, -(b : A₂)⟩ := by
    ext
    · simp [U]
    · simp only [U, commutantUpperUnitOfUnits_val_a12, commutantUpperUnitOfUnits_val_a22,
        commutantUpperUnitOfUnits_inv_val_a11, commutantUpperUnitOfUnits_inv_val_a12,
        negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
        BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, inv_one,
        Units.val_one, one_mul, one_smul, smul_zero, zero_add, MulOpposite.op_one,
        MulOpposite.op_neg, smul_neg, neg_smul, neg_neg]
      exact hp₁
    · simp [U]
  have hconjV :
      (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
        ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
        ⟨(a : A₁), z, PUnit.unit, -(b : A₂)⟩ := by
    ext
    · simp [V]
    · simp only [V, commutantUpperUnitOfUnits_val_a11, commutantUpperUnitOfUnits_val_a12,
        commutantUpperUnitOfUnits_inv_val_a12, commutantUpperUnitOfUnits_inv_val_a22,
        negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
        BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, inv_one,
        Units.val_one, one_mul, one_smul, smul_zero, MulOpposite.op_one,
        MulOpposite.op_neg, neg_neg, smul_neg, neg_smul]
      rw [← hp₂]
      abel_nf
    · simp [V]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · rw [hconjU, hconjV]
    ext
    · simp [sq]
    · simp only [sqDiagMatrix_a12, BimoduleMatrix.mul_a12, MulOpposite.op_neg, neg_smul]
      rw [mem_intertwiningSet_iff.mp hzw, add_neg_cancel]
    · simp [sq]
  · simp only [U, V, commutantUpperUnitOfUnits_val_a11, commutantUpperUnitOfUnits_val_a12,
      Units.val_one, one_smul, smul_neg, neg_add_rev, neg_neg, add_comm]
    exact hp₂
  · simp only [U, V, commutantUpperUnitOfUnits_val_a12, commutantUpperUnitOfUnits_val_a22,
      Units.val_one, MulOpposite.op_one, one_smul]
    exact hp₁

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- **Lemma — Part (b)**: If $U, V \in \mathcal{M}_0^{-1}$ satisfy
$N_0^2 = (U^{-1} N_0^- U)(V N_0^- V^{-1})$, then both sign pairs
$(\pm(a u_1 v_2 + u_1 v_2 b), \mp(u_2 v_4 b + a u_2 v_4))$ lie in $\Omega$. -/
theorem mem_intertwiningSet_of_factorization {a : A₁ˣ} {b : A₂ˣ}
    {U V : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ}
    (hfac : sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
      ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
        negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
      ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
        ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂))) :
    ((a : A₁) • (U.1.1.a11 • V.1.1.a12) + (U.1.1.a11 • V.1.1.a12) <• (b : A₂),
      -((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22))) ∈
        intertwiningSet (a : A₁) (b : A₂) ∧
    (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) + (U.1.1.a11 • V.1.1.a12) <• (b : A₂)),
      (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22)) ∈
        intertwiningSet (a : A₁) (b : A₂) := by
  let U0 : BimoduleMatrix A₁ M PUnit.{1} A₂ := U.1.1
  let V0 : BimoduleMatrix A₁ M PUnit.{1} A₂ := V.1.1
  have hconj :
      U0 * sqDiagMatrix (a : A₁) (b : A₂) * V0 =
        negDiagMatrix (a : A₁) (b : A₂) * (U0 * V0) * negDiagMatrix (a : A₁) (b : A₂) := by
    have hmul1 :
        (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          sqDiagMatrix (a : A₁) (b : A₂) * (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
        (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          (((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
              ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂))) *
          (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) := by
      rw [← hfac]
    have hU_cancel :
        (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast U.val_inv
    have hV_cancel :
        ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast V.inv_val
    calc
      U0 * sqDiagMatrix (a : A₁) (b : A₂) * V0 =
          ((U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
            negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
            (((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
        convert hmul1 using 1
        simp only [mul_assoc]
      _ = negDiagMatrix (a : A₁) (b : A₂) * (U0 * V0) * negDiagMatrix (a : A₁) (b : A₂) := by
        rw [hU_cancel, hV_cancel, one_mul, mul_one]
        simp only [U0, V0, mul_assoc]
  have h12 := congrArg BimoduleMatrix.a12 hconj
  simp only [BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, BimoduleMatrix.mul_a22,
    sqDiagMatrix_a11, sqDiagMatrix_a12, sqDiagMatrix_a22,
    negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
    smul_zero, zero_add, add_zero, MulOpposite.op_neg, neg_smul, smul_add] at h12
  have hu1_comm : U0.a11 * (a : A₁) ^ 2 = (a : A₁) ^ 2 * U0.a11 :=
    (U.1.2.1.pow_right 2).eq
  have hv4_comm : (b : A₂) ^ 2 * V0.a22 = V0.a22 * (b : A₂) ^ 2 :=
    (V.1.2.2.pow_left 2).eq
  have hsum0 :
      (a : A₁) • ((a : A₁) • (U0.a11 • V0.a12) + (U0.a11 • V0.a12) <• (b : A₂)) +
        ((U0.a12 <• V0.a22) <• (b : A₂) + (a : A₁) • (U0.a12 <• V0.a22)) <• (b : A₂) = 0 := by
    have hleft1 : (U0.a11 * (a : A₁) ^ 2) • V0.a12 = (a : A₁) ^ 2 • (U0.a11 • V0.a12) := by
      rw [hu1_comm, mul_smul]
    have hleft2 : (U0.a12 <• (b : A₂) ^ 2) <• V0.a22 = (U0.a12 <• V0.a22) <• (b : A₂) ^ 2 := by
      rw [← mul_smul, ← MulOpposite.op_mul, hv4_comm, MulOpposite.op_mul, mul_smul]
    rw [hleft1, hleft2] at h12
    have hrel : ((a : A₁) ^ 2 • (U0.a11 • V0.a12) + (U0.a12 <• V0.a22) <• (b : A₂) ^ 2) +
        ((a : A₁) • (U0.a11 • V0.a12) <• (b : A₂) + (a : A₁) • (U0.a12 <• V0.a22) <• (b : A₂)) =
        0 := by
      rw [h12, ← neg_add, smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U0.a11 • V0.a12),
        smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U0.a12 <• V0.a22), neg_add_cancel]
    convert hrel using 1
    rw [smul_add, smul_add, ← mul_smul (a : A₁) (a : A₁) (U0.a11 • V0.a12), ← sq,
      ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (b : A₂)) (U0.a12 <• V0.a22),
      ← MulOpposite.op_mul, ← sq, smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U0.a11 • V0.a12),
      smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U0.a12 <• V0.a22)]
    abel_nf
  refine ⟨?_, ?_⟩
  · simp only [mem_intertwiningSet_iff, smul_neg, eq_neg_iff_add_eq_zero, add_comm]
    rw [add_comm ((a : A₁) • (U.1.1.a12 <• V.1.1.a22))]
    exact hsum0
  · simp only [mem_intertwiningSet_iff, smul_neg, neg_eq_iff_add_eq_zero]
    exact hsum0

/-- **Theorem — Part 1**:
Let $a \in A_1^\times$, $b \in A_2^\times$ satisfy $\sigma_{\mathbb{C}}(a) \cup
\sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$ (generalizing the paper's intersecting-spectrum
regime $\sigma_{\mathbb{C}}(a) \cap \sigma_{\mathbb{C}}(b) \neq \emptyset$), and let $\bar{c} =
\int_0^\infty e^{-ta} c e^{-tb}\,dt$. The following statements are equivalent:
- (a) The Sylvester equation $ax - xb = c$ is solvable in $M$.
- (b) There exist $U, V \in \mathcal{M}_0^{-1}$ such that
  $N_0^2 = (U^{-1} N_0^- U)(V N_0^- V^{-1})$ and $u_1 v_2 + u_2 v_4 = \bar{c}$.
- (c) For every pair of commuting units $a' \in (a)'^\times$ and $b' \in (b)'^\times$, there
  exist $u, v \in M$ such that $U' = \begin{bmatrix} a & u \\ 0 & b' \end{bmatrix} \in
  \mathcal{M}_0^{-1}$ and $V' = \begin{bmatrix} a' & v \\ 0 & b \end{bmatrix} \in
  \mathcal{M}_0^{-1}$ satisfy $U' N_0^2 V' = N_0^- U' V' N_0^-$ and $av + ub = \bar{c}$. -/
theorem sylvester_solvable_matrix_tfae {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    List.TFAE [
      ∃ x : M, (a : A₁) • x - x <• (b : A₂) = c,
      ∃ U V : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ,
        sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
          ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
            ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) ∧
        U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22 =
          regularSylvesterIntegral (a : A₁) (b : A₂) c,
      ∀ (a' : A₁ˣ) (ha' : Commute (a' : A₁) (a : A₁))
        (b' : A₂ˣ) (hb' : Commute (b : A₂) (b' : A₂)),
        ∃ u v : M,
          let U' := commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb'
          let V' := commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)
          (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
            negDiagMatrix (a : A₁) (b : A₂) *
              ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
              negDiagMatrix (a : A₁) (b : A₂) ∧
          (a : A₁) • v + u <• (b : A₂) = regularSylvesterIntegral (a : A₁) (b : A₂) c
    ] := by
  set cbar : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hcbar : (a : A₁) • cbar + cbar <• (b : A₂) = c := regularSylvesterIntegral_spec ha hb c
  tfae_have 1 ↔ 2 := by
    rw [exists_sylvester_iff_shiftedIntertwiningSet_nonempty]
    constructor
    · rintro ⟨⟨c₂, c₁⟩, hzw, hdiff⟩
      obtain ⟨U, V, hfac, hz, hw⟩ := exists_factorization_of_mem_intertwiningSet ha hb hzw
      refine ⟨U, V, hfac, ?_⟩
      apply regularSylvester_unique ha hb
      calc
        (a : A₁) • (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) +
            (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) <• (b : A₂) =
          ((a : A₁) • (U.1.1.a12 <• V.1.1.a22) + (U.1.1.a12 <• V.1.1.a22) <• (b : A₂)) -
            (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
              (U.1.1.a11 • V.1.1.a12) <• (b : A₂))) := by
          rw [smul_add, smul_add]
          abel
        _ = c₁ - c₂ := by rw [hw, hz]
        _ = c := hdiff
    · rintro ⟨U, V, hfac, hsum⟩
      obtain ⟨_, hmem⟩ := mem_intertwiningSet_of_factorization hfac
      refine ⟨(-((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
          (U.1.1.a11 • V.1.1.a12) <• (b : A₂)),
        (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22)), hmem, ?_⟩
      dsimp only
      calc
        ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22)) -
            (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
              (U.1.1.a11 • V.1.1.a12) <• (b : A₂))) =
          (a : A₁) • (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) +
            (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) <• (b : A₂) := by
          rw [smul_add, smul_add]
          abel
        _ = (a : A₁) • cbar + cbar <• (b : A₂) := by rw [hsum]
        _ = c := hcbar
  tfae_have 2 → 3 := by
    rintro ⟨U, V, hfac, hsum⟩ a' ha' b' hb'
    let v : M := (↑a⁻¹ : A₁) • (U.1.1.a11 • V.1.1.a12)
    let u : M := (U.1.1.a12 <• V.1.1.a22) <• (↑b⁻¹ : A₂)
    refine ⟨u, v, ?_, ?_⟩
    · have hconj :
          (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
            negDiagMatrix (a : A₁) (b : A₂) *
              ((U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
              negDiagMatrix (a : A₁) (b : A₂) := by
        have hmul1 :
            (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              sqDiagMatrix (a : A₁) (b : A₂) * (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
            (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              (((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
                  ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂))) *
              (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) := by
          rw [← hfac]
        have hU_cancel :
            (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
          exact_mod_cast U.val_inv
        have hV_cancel :
            ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
          exact_mod_cast V.inv_val
        calc
          (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
              ((U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
                negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
                (((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                  (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
            convert hmul1 using 1
            simp only [mul_assoc]
          _ = negDiagMatrix (a : A₁) (b : A₂) *
                ((U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                  (V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
                negDiagMatrix (a : A₁) (b : A₂) := by
            rw [hU_cancel, hV_cancel, one_mul, mul_one]
            simp only [mul_assoc]
      have h12 := congrArg BimoduleMatrix.a12 hconj
      simp only [BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, BimoduleMatrix.mul_a22,
        sqDiagMatrix_a11, sqDiagMatrix_a12, sqDiagMatrix_a22,
        negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
        smul_zero, zero_add, add_zero, MulOpposite.op_neg, neg_smul, smul_add] at h12
      have hu1_comm : U.1.1.a11 * (a : A₁) ^ 2 = (a : A₁) ^ 2 * U.1.1.a11 :=
        (U.1.2.1.pow_right 2).eq
      have hv4_comm : (b : A₂) ^ 2 * V.1.1.a22 = V.1.1.a22 * (b : A₂) ^ 2 :=
        (V.1.2.2.pow_left 2).eq
      have hleft1 : (U.1.1.a11 * (a : A₁) ^ 2) • V.1.1.a12 =
          (a : A₁) ^ 2 • (U.1.1.a11 • V.1.1.a12) := by
        rw [hu1_comm, mul_smul]
      have hleft2 : (U.1.1.a12 <• (b : A₂) ^ 2) <• V.1.1.a22 =
          (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) ^ 2 := by
        rw [← mul_smul, ← MulOpposite.op_mul, hv4_comm, MulOpposite.op_mul, mul_smul]
      rw [hleft1, hleft2] at h12
      have h12' : (a : A₁) ^ 3 • v + u <• (b : A₂) ^ 3 =
          -((a : A₁) ^ 2 • v <• (b : A₂) + (a : A₁) • u <• (b : A₂) ^ 2) := by
        have hv_eq : (a : A₁) • v = U.1.1.a11 • V.1.1.a12 := by
          dsimp only [v]
          rw [← mul_smul, Units.mul_inv, one_smul]
        have hu_eq : u <• (b : A₂) = U.1.1.a12 <• V.1.1.a22 := by
          dsimp only [u]
          rw [← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
        have ha3 : (a : A₁) ^ 3 • v = (a : A₁) ^ 2 • (U.1.1.a11 • V.1.1.a12) := by
          rw [pow_succ, mul_smul, hv_eq]
        have hb3 : u <• (b : A₂) ^ 3 = (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) ^ 2 := by
          rw [pow_succ', MulOpposite.op_mul, mul_smul, hu_eq]
        have ha2b : (a : A₁) ^ 2 • v <• (b : A₂) =
            (a : A₁) • (U.1.1.a11 • V.1.1.a12) <• (b : A₂) := by
          rw [smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)), sq, mul_smul, hv_eq,
            ← smul_comm (a : A₁) (MulOpposite.op (b : A₂))]
        have hab2 : (a : A₁) • u <• (b : A₂) ^ 2 =
            (a : A₁) • (U.1.1.a12 <• V.1.1.a22) <• (b : A₂) := by
          rw [sq, MulOpposite.op_mul, mul_smul, smul_comm (a : A₁) (MulOpposite.op (b : A₂)),
            hu_eq, ← smul_comm (a : A₁) (MulOpposite.op (b : A₂))]
        rw [ha3, hb3, ha2b, hab2, h12, ← neg_add,
          smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U.1.1.a11 • V.1.1.a12),
          smul_comm (a : A₁) (MulOpposite.op (b : A₂)) (U.1.1.a12 <• V.1.1.a22)]
      ext
      · simp only [commutantUpperUnitOfUnits_val_a11, sqDiagMatrix_a11, negDiagMatrix_a11,
          BimoduleMatrix.mul_a11, sq, mul_assoc]
        rw [ha'.symm.eq]
      · simp only [commutantUpperUnitOfUnits_val_a11, commutantUpperUnitOfUnits_val_a12,
          commutantUpperUnitOfUnits_val_a22, sqDiagMatrix_a11, sqDiagMatrix_a12, sqDiagMatrix_a22,
          negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
          BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, BimoduleMatrix.mul_a22,
          smul_zero, zero_add, add_zero, MulOpposite.op_neg, neg_smul, smul_add]
        have hp3a : ((a : A₁) * (a : A₁) ^ 2) • v = (a : A₁) ^ 3 • v := by
          rw [← pow_succ']
        have hp3b : (u <• (b : A₂) ^ 2) <• (b : A₂) = u <• (b : A₂) ^ 3 := by
          rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ]
        have hp2a : ((a : A₁) • ((a : A₁) • v)) <• (b : A₂) = ((a : A₁) ^ 2 • v) <• (b : A₂) := by
          rw [← mul_smul (a : A₁) (a : A₁) v, ← sq]
        have hp2b : ((a : A₁) • (u <• (b : A₂))) <• (b : A₂) = (a : A₁) • u <• (b : A₂) ^ 2 := by
          rw [smul_comm (a : A₁) (MulOpposite.op (b : A₂)),
            ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (b : A₂)),
            ← MulOpposite.op_mul, ← sq,
            smul_comm (a : A₁) (MulOpposite.op ((b : A₂) ^ 2)) u]
        rw [hp3a, hp3b, hp2a, hp2b, h12', neg_add,
          smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)) v]
      · simp only [commutantUpperUnitOfUnits_val_a22, sqDiagMatrix_a22, negDiagMatrix_a22,
          BimoduleMatrix.mul_a22, neg_mul, mul_neg, neg_neg, sq, mul_assoc]
        rw [← mul_assoc (b' : A₂) (b : A₂), hb'.symm.eq, mul_assoc]
    · dsimp only [v, u]
      have hv_eq : (a : A₁) • ((↑a⁻¹ : A₁) • (U.1.1.a11 • V.1.1.a12)) = U.1.1.a11 • V.1.1.a12 := by
        rw [← mul_smul, Units.mul_inv, one_smul]
      have hu_eq : ((U.1.1.a12 <• V.1.1.a22) <• (↑b⁻¹ : A₂)) <• (b : A₂) =
          U.1.1.a12 <• V.1.1.a22 := by
        rw [← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
      rw [hv_eq, hu_eq]
      exact hsum
  tfae_have 3 → 2 := by
    intro h3
    obtain ⟨u, v, hconj, hsum⟩ := h3 1 (Commute.one_left _) 1 (Commute.one_right _)
    let U' := commutantUpperUnitOfUnits (M := M) (b := (b : A₂)) a u (1 : A₂ˣ)
      (Commute.refl _) (Commute.one_right _)
    let V' := commutantUpperUnitOfUnits (M := M) (a := (a : A₁)) (1 : A₁ˣ) v b
      (Commute.one_left _) (Commute.refl _)
    refine ⟨U', V', ?_, hsum⟩
    have hU'_cancel :
        ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast U'.inv_val
    have hV'_cancel :
        (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast V'.val_inv
    calc
      sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
          1 * sqDiagMatrix (a : A₁) (b : A₂) * 1 := by simp
      _ = (((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) * sqDiagMatrix (a : A₁) (b : A₂) *
            ((V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
        rw [hU'_cancel, hV'_cancel]
      _ = ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
            ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) := by
        simp only [mul_assoc]
      _ = ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            negDiagMatrix (a : A₁) (b : A₂) * (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
            ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
        rw [hconj]
        simp only [U', V', mul_assoc]
  tfae_finish

/-- **Theorem — Part 2(a)**: Given $U, V \in \mathcal{M}_0^{-1}$
satisfying $N_0^2 = (U^{-1} N_0^- U)(V N_0^- V^{-1})$ and $u_1 v_2 + u_2 v_4 = \bar{c}$, the
expressions $x_{u_1 v_2} := -(a u_1 v_2 b^{-1} + u_1 v_2)$ and
$x_{u_2 v_4} := a^{-1} u_2 v_4 b + u_2 v_4$ coincide and solve $ax - xb = c$. -/
theorem particular_solution_matrix_uv_eq_and_solves {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) {c : M}
    {U V : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ}
    (hfac : sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
      ((U⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
        negDiagMatrix (a : A₁) (b : A₂) * (U.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
      ((V.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
        ((V⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)))
    (hsum : U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22 =
      regularSylvesterIntegral (a : A₁) (b : A₂) c) :
    let x₁ := -(((a : A₁) • (U.1.1.a11 • V.1.1.a12)) <• (↑b⁻¹ : A₂) + U.1.1.a11 • V.1.1.a12)
    let x₂ := (↑a⁻¹ : A₁) • ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂)) + U.1.1.a12 <• V.1.1.a22
    x₁ = x₂ ∧ (a : A₁) • x₁ - x₁ <• (b : A₂) = c := by
  dsimp only
  obtain ⟨_, hmem⟩ := mem_intertwiningSet_of_factorization hfac
  have hrel :
      ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22) + 0) <•
        (b : A₂) =
      (a : A₁) • (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
        (U.1.1.a11 • V.1.1.a12) <• (b : A₂)) + 0) := by
    simpa only [add_zero] using (mem_intertwiningSet_iff.mp hmem).symm
  have hc : c =
      ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22)) -
        (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) + (U.1.1.a11 • V.1.1.a12) <• (b : A₂))) := by
    calc
      c = (a : A₁) • regularSylvesterIntegral (a : A₁) (b : A₂) c +
            regularSylvesterIntegral (a : A₁) (b : A₂) c <• (b : A₂) :=
        (regularSylvesterIntegral_spec ha hb c).symm
      _ = (a : A₁) • (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) +
            (U.1.1.a11 • V.1.1.a12 + U.1.1.a12 <• V.1.1.a22) <• (b : A₂) := by rw [hsum]
      _ = ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) + (a : A₁) • (U.1.1.a12 <• V.1.1.a22)) -
            (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) +
              (U.1.1.a11 • V.1.1.a12) <• (b : A₂))) := by
        rw [smul_add, smul_add]
        abel
  obtain ⟨heq, hsol⟩ := particular_solution_of_decomp hc hrel
  have hx₂ :
      (↑a⁻¹ : A₁) • ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂) +
        (a : A₁) • (U.1.1.a12 <• V.1.1.a22) + 0) =
      (↑a⁻¹ : A₁) • ((U.1.1.a12 <• V.1.1.a22) <• (b : A₂)) + U.1.1.a12 <• V.1.1.a22 := by
    rw [add_zero, smul_add]
    congr 1
    rw [← mul_smul, Units.inv_mul, one_smul]
  have hx₁ :
      (-((a : A₁) • (U.1.1.a11 • V.1.1.a12) + (U.1.1.a11 • V.1.1.a12) <• (b : A₂)) + 0) <•
        (↑b⁻¹ : A₂) =
      -(((a : A₁) • (U.1.1.a11 • V.1.1.a12)) <• (↑b⁻¹ : A₂) + U.1.1.a11 • V.1.1.a12) := by
    rw [add_zero, smul_neg, smul_add]
    congr 1
    congr 1
    rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
  rw [hx₂, hx₁] at heq
  rw [hx₂] at hsol
  exact ⟨heq.symm, heq.symm ▸ hsol⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
private lemma commutantUpperUnit_sqDiag_conj_iff
    {a : A₁ˣ} {b : A₂ˣ} {a' : A₁ˣ} (ha' : Commute (a' : A₁) (a : A₁))
    {b' : A₂ˣ} (hb' : Commute (b : A₂) (b' : A₂)) (u v : M) :
    let U' := commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb'
    let V' := commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)
    ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
        (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
      negDiagMatrix (a : A₁) (b : A₂) *
        ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
        negDiagMatrix (a : A₁) (b : A₂)) ↔
    (a : A₁) ^ 3 • v + ((a : A₁) ^ 2 • v) <• (b : A₂) +
      u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 = 0 := by
  dsimp only
  have h11 :
      ((commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb').1 :
          BimoduleMatrix A₁ M PUnit.{1} A₂).a11 *
        (sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a11 *
        ((commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)).1 :
          BimoduleMatrix A₁ M PUnit.{1} A₂).a11 =
      (negDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a11 *
        (((commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb').1 :
            BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)).1 :
            BimoduleMatrix A₁ M PUnit.{1} A₂)).a11 *
        (negDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a11 := by
    simp only [commutantUpperUnitOfUnits_val_a11, sqDiagMatrix_a11, negDiagMatrix_a11,
      BimoduleMatrix.mul_a11]
    rw [sq]
    simp only [mul_assoc]
    rw [ha'.symm.eq]
  have h22 :
      ((commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb').1 :
          BimoduleMatrix A₁ M PUnit.{1} A₂).a22 *
        (sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a22 *
        ((commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)).1 :
          BimoduleMatrix A₁ M PUnit.{1} A₂).a22 =
      (negDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a22 *
        (((commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) hb').1 :
            BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((commutantUpperUnitOfUnits (M := M) a' v b ha' (Commute.refl _)).1 :
            BimoduleMatrix A₁ M PUnit.{1} A₂)).a22 *
        (negDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂)).a22 := by
    simp only [commutantUpperUnitOfUnits_val_a22, sqDiagMatrix_a22, negDiagMatrix_a22,
      BimoduleMatrix.mul_a22, neg_mul, mul_neg, neg_neg]
    rw [sq]
    simp only [mul_assoc]
    rw [← mul_assoc (b' : A₂) (b : A₂), hb'.symm.eq, mul_assoc]
  have hp3a : ((a : A₁) * (a : A₁) ^ 2) • v = (a : A₁) ^ 3 • v := by
    rw [← pow_succ']
  have hp3b : (u <• (b : A₂) ^ 2) <• (b : A₂) = u <• (b : A₂) ^ 3 := by
    rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ]
  have hp2a : ((a : A₁) • ((a : A₁) • v)) <• (b : A₂) = ((a : A₁) ^ 2 • v) <• (b : A₂) := by
    rw [← mul_smul, ← sq]
  have hterm : ((a : A₁) • (u <• (b : A₂))) <• (b : A₂) = ((a : A₁) • u) <• (b : A₂) ^ 2 := by
    rw [sq, MulOpposite.op_mul, mul_smul,
      (smul_comm (a : A₁) (MulOpposite.op (b : A₂)) u).symm]
  constructor
  · intro hconj
    have h12 := congrArg BimoduleMatrix.a12 hconj
    simp only [commutantUpperUnitOfUnits_val_a11, commutantUpperUnitOfUnits_val_a12,
      commutantUpperUnitOfUnits_val_a22, sqDiagMatrix_a11, sqDiagMatrix_a12, sqDiagMatrix_a22,
      negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
      BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, BimoduleMatrix.mul_a22,
      smul_zero, zero_add, add_zero, MulOpposite.op_neg, neg_smul,
      smul_add, hp3a, hp3b, hp2a, hterm] at h12
    have hsum0 :
        (a : A₁) ^ 3 • v + u <• (b : A₂) ^ 3 -
          (-(((a : A₁) ^ 2 • v) <• (b : A₂)) + -(((a : A₁) • u) <• (b : A₂) ^ 2)) = 0 :=
      sub_eq_zero.mpr h12
    convert hsum0 using 1
    abel
  · intro hcubic
    ext
    · exact h11
    · simp only [commutantUpperUnitOfUnits_val_a11, commutantUpperUnitOfUnits_val_a12,
        commutantUpperUnitOfUnits_val_a22, sqDiagMatrix_a11, sqDiagMatrix_a12, sqDiagMatrix_a22,
        negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
        BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12, BimoduleMatrix.mul_a22,
        smul_zero, zero_add, add_zero, MulOpposite.op_neg, neg_smul,
        smul_add, hp3a, hp3b, hp2a, hterm]
      rw [← sub_eq_zero]
      convert hcubic using 1
      abel
    · exact h22

/-- **Theorem — Part 2(b)**: Given $u, v \in M$ satisfying
$av + ub = \bar{c}$ and $a^3 v + a^2 v b + u b^3 + a u b^2 = 0$, the expressions
$x_v := -(a^2 v b^{-1} + av)$ and $x_u := a^{-1} u b^2 + ub$ coincide and solve
$ax - xb = c$. -/
theorem particular_solution_uv_eq_and_solves {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) {c : M} {u v : M}
    (hsum : (a : A₁) • v + u <• (b : A₂) = regularSylvesterIntegral (a : A₁) (b : A₂) c)
    (hcubic : (a : A₁) ^ 3 • v + ((a : A₁) ^ 2 • v) <• (b : A₂) +
      u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 = 0) :
    let xv := -(((a : A₁) ^ 2 • v) <• (↑b⁻¹ : A₂) + (a : A₁) • v)
    let xu := (↑a⁻¹ : A₁) • (u <• (b : A₂) ^ 2) + u <• (b : A₂)
    xv = xu ∧ (a : A₁) • xv - xv <• (b : A₂) = c := by
  dsimp only
  let U' : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ :=
    commutantUpperUnitOfUnits a u (1 : A₂ˣ) (Commute.refl _) (Commute.one_right _)
  let V' : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ :=
    commutantUpperUnitOfUnits (1 : A₁ˣ) v b (Commute.one_left _) (Commute.refl _)
  have hconj :=
    (commutantUpperUnit_sqDiag_conj_iff (a' := (1 : A₁ˣ)) (Commute.one_left _)
      (b' := (1 : A₂ˣ)) (Commute.one_right _) u v).mpr hcubic
  have hfac :
      sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
        ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          negDiagMatrix (a : A₁) (b : A₂) * (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
        ((V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
          ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
    have hU'_cancel :
        ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast U'.inv_val
    have hV'_cancel :
        (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) = 1 := by
      exact_mod_cast V'.val_inv
    calc
      sqDiagMatrix (M := M) (K := PUnit.{1}) (a : A₁) (b : A₂) =
          1 * sqDiagMatrix (a : A₁) (b : A₂) * 1 := by simp
      _ = (((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) * sqDiagMatrix (a : A₁) (b : A₂) *
            ((V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
              ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
        rw [hU'_cancel, hV'_cancel]
      _ = ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
            ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) := by
        simp only [mul_assoc]
      _ = ((U'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
            negDiagMatrix (a : A₁) (b : A₂) * (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
          ((V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * negDiagMatrix (a : A₁) (b : A₂) *
            ((V'⁻¹).1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) := by
        dsimp only [U', V']
        rw [hconj]
        simp only [mul_assoc]
  have hsum' : U'.1.1.a11 • V'.1.1.a12 + U'.1.1.a12 <• V'.1.1.a22 =
      regularSylvesterIntegral (a : A₁) (b : A₂) c := by
    simpa [U', V'] using hsum
  obtain ⟨heq, hsol⟩ := particular_solution_matrix_uv_eq_and_solves ha hb hfac hsum'
  have h1 :
      -(((a : A₁) • (U'.1.1.a11 • V'.1.1.a12)) <• (↑b⁻¹ : A₂) + U'.1.1.a11 • V'.1.1.a12) =
        -(((a : A₁) ^ 2 • v) <• (↑b⁻¹ : A₂) + (a : A₁) • v) := by
    simp [U', V', sq, mul_smul]
  have h2 :
      (↑a⁻¹ : A₁) • ((U'.1.1.a12 <• V'.1.1.a22) <• (b : A₂)) + U'.1.1.a12 <• V'.1.1.a22 =
        (↑a⁻¹ : A₁) • (u <• (b : A₂) ^ 2) + u <• (b : A₂) := by
    simp [U', V', sq, mul_smul]
  rw [h1, h2] at heq
  rw [h1] at hsol
  exact ⟨heq, hsol⟩

/-- **Corollary**: Under the assumptions of
`Theorem 3.3`, the Sylvester equation $ax - xb = c$ is solvable in $M$ if and only if
there exist $u, v \in M$ solving the system
$$av + ub = \bar{c}, \qquad a^3 v + a^2 v b + u b^3 + a u b^2 = 0,$$
in which case $x_v := -(a^2 v b^{-1} + av)$ and $x_u := a^{-1} u b^2 + ub$ define one and the
same particular solution to $ax - xb = c$. -/
theorem sylvester_solvable_iff_exists_uv_system {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (∃ x : M, (a : A₁) • x - x <• (b : A₂) = c) ↔
      ∃ u v : M,
        (a : A₁) • v + u <• (b : A₂) = regularSylvesterIntegral (a : A₁) (b : A₂) c ∧
        (a : A₁) ^ 3 • v + ((a : A₁) ^ 2 • v) <• (b : A₂) +
          u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 = 0 := by
  have htfae := sylvester_solvable_matrix_tfae ha hb c
  have h13 : (∃ x : M, (a : A₁) • x - x <• (b : A₂) = c) ↔
      ∀ (a' : A₁ˣ) (_ : Commute (a' : A₁) (a : A₁))
        (b' : A₂ˣ) (_ : Commute (b : A₂) (b' : A₂)),
        ∃ u v : M,
          let U' := commutantUpperUnitOfUnits (M := M) a u b' (Commute.refl _) ‹_›
          let V' := commutantUpperUnitOfUnits (M := M) a' v b ‹_› (Commute.refl _)
          (U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) * sqDiagMatrix (a : A₁) (b : A₂) *
              (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) =
            negDiagMatrix (a : A₁) (b : A₂) *
              ((U'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂) *
                (V'.1 : BimoduleMatrix A₁ M PUnit.{1} A₂)) *
              negDiagMatrix (a : A₁) (b : A₂) ∧
          (a : A₁) • v + u <• (b : A₂) = regularSylvesterIntegral (a : A₁) (b : A₂) c :=
    htfae.out 1 3
  rw [h13]
  constructor
  · intro h3
    obtain ⟨u, v, hconj, hsum⟩ := h3 1 (Commute.one_left _) 1 (Commute.one_right _)
    exact ⟨u, v, hsum,
      (commutantUpperUnit_sqDiag_conj_iff (a' := (1 : A₁ˣ)) (Commute.one_left _)
        (b' := (1 : A₂ˣ)) (Commute.one_right _) u v).mp hconj⟩
  · rintro ⟨u, v, hsum, hcubic⟩ a' ha' b' hb'
    exact ⟨u, v, (commutantUpperUnit_sqDiag_conj_iff ha' hb' u v).mpr hcubic, hsum⟩

end GroupM0Inv

section WintnerWielandt

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]

omit [CompleteSpace A] in
/-- **Corollary**: In any nontrivial complex unital Banach algebra $A$,
the commutator equation $ax - xa = 1_A$ has no solution $x \in A$. -/
theorem not_exists_commutator_eq_one (a : A) :
    ¬∃ x : A, a * x - x * a = 1 := by
  rintro ⟨x, hx⟩
  have hpow : ∀ n : ℕ, a * x ^ (n + 1) - x ^ (n + 1) * a = ((n + 1 : ℕ) : ℂ) • x ^ n := by
    intro n
    induction n with
    | zero =>
      simp [hx]
    | succ n ih =>
      have h1 : a * x ^ (n + 2) = ((n + 1 : ℕ) : ℂ) • x ^ (n + 1) + x ^ (n + 1) * (a * x) := by
        calc
          a * x ^ (n + 2) = (a * x ^ (n + 1)) * x := by rw [pow_succ, mul_assoc]
          _ = (((n + 1 : ℕ) : ℂ) • x ^ n + x ^ (n + 1) * a) * x := by
            rw [← eq_add_of_sub_eq ih]
          _ = ((n + 1 : ℕ) : ℂ) • x ^ (n + 1) + x ^ (n + 1) * (a * x) := by
            rw [add_mul, Algebra.smul_mul_assoc, ← pow_succ, mul_assoc]
      have h2 : x ^ (n + 1) * (a * x) = x ^ (n + 1) + x ^ (n + 2) * a := by
        have hax : a * x = 1 + x * a := eq_add_of_sub_eq hx
        calc
          x ^ (n + 1) * (a * x) = x ^ (n + 1) * (1 + x * a) := by rw [hax]
          _ = x ^ (n + 1) + x ^ (n + 2) * a := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ]
      have hcast : (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℕ) : ℂ) := by
        push_cast
        ring
      have hsub : ((n + 1 : ℕ) : ℂ) • x ^ (n + 1) + (x ^ (n + 1) + x ^ (n + 2) * a) -
          x ^ (n + 1 + 1) * a = (((n + 1 : ℕ) : ℂ) + 1) • x ^ (n + 1) := by
        calc
          ((n + 1 : ℕ) : ℂ) • x ^ (n + 1) + (x ^ (n + 1) + x ^ (n + 2) * a) -
              x ^ (n + 1 + 1) * a =
            ((n + 1 : ℕ) : ℂ) • x ^ (n + 1) + (1 : ℂ) • x ^ (n + 1) := by
              rw [one_smul]
              abel
          _ = (((n + 1 : ℕ) : ℂ) + 1) • x ^ (n + 1) := (add_smul _ _ _).symm
      rw [h1, h2, hsub, hcast]
  have hpow_ne : ∀ n : ℕ, x ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact one_ne_zero
    | succ n ih =>
      intro hxn
      have hcomm0 : ((n + 1 : ℕ) : ℂ) • x ^ n = 0 := by
        rw [← hpow n, hxn, zero_mul, mul_zero, sub_self]
      have hnpos : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact ih ((smul_eq_zero.mp hcomm0).resolve_left hnpos)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ * ‖x‖)
  have hnorm_bound : ((N + 1 : ℕ) : ℝ) * ‖x ^ N‖ ≤ 2 * ‖a‖ * ‖x‖ * ‖x ^ N‖ := by
    have h1 : ((N + 1 : ℕ) : ℝ) * ‖x ^ N‖ = ‖a * x ^ (N + 1) - x ^ (N + 1) * a‖ := by
      rw [hpow N, norm_smul, Complex.norm_natCast]
    have h2 : ‖a * x ^ (N + 1) - x ^ (N + 1) * a‖ ≤
        ‖a‖ * ‖x ^ (N + 1)‖ + ‖x ^ (N + 1)‖ * ‖a‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h3 : ‖x ^ (N + 1)‖ ≤ ‖x ^ N‖ * ‖x‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    calc
      ((N + 1 : ℕ) : ℝ) * ‖x ^ N‖ = ‖a * x ^ (N + 1) - x ^ (N + 1) * a‖ := h1
      _ ≤ ‖a‖ * ‖x ^ (N + 1)‖ + ‖x ^ (N + 1)‖ * ‖a‖ := h2
      _ ≤ ‖a‖ * (‖x ^ N‖ * ‖x‖) + (‖x ^ N‖ * ‖x‖) * ‖a‖ := by gcongr
      _ = 2 * ‖a‖ * ‖x‖ * ‖x ^ N‖ := by ring
  have hpos : 0 < ‖x ^ N‖ := norm_pos_iff.mpr (hpow_ne N)
  have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * ‖a‖ * ‖x‖ :=
    le_of_mul_le_mul_right hnorm_bound hpos
  push_cast at hle
  linarith

end WintnerWielandt

end Papers.arxiv_2605_13419
