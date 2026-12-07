module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. W. Hall, "Matrices with integer
   eigenvalues for all permutations of coefficients (thanks to Pythagoras!)", arXiv:2601.01083
   (v2), https://arxiv.org/abs/2601.01083. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Equations for Integer Matrices with Integer Eigenvalues

This module formalizes Section "The basic equations" of Michael J. W. Hall,
*Matrices with integer eigenvalues for all permutations of coefficients (thanks to Pythagoras!)*
(`arXiv:2601.01083v2`, Parabola 61(3), 2025).

## Main declarations

- `mat2`: constructor for `2 × 2` matrices from four entries `(a, b, c, d)`.
- `HasIntegerEigenvalues`: predicate asserting that every complex eigenvalue of an integer
  `n × n` matrix is an integer.
- `disc_identity` and `hasIntegerEigenvalues_mat2_iff_disc_sq`: characterization of
  `HasIntegerEigenvalues (mat2 a b c d)` by `∃ u : ℤ, u ^ 2 = (a - d) ^ 2 + 4 * b * c` (and
  equivalent characterizations via characteristic polynomial splitting, eigenvalues over `ℤ`, and
  rationality of the quadratic discriminant square root).
- `hasIntegerEigenvalues_mat2_swap_symm`: invariance of the characteristic polynomial and
  integer-eigenvalue property under swapping diagonal entries (`a ↔ d`) and/or off-diagonal
  entries (`b ↔ c`).
- `card_perm_fin_four`, `SatisfiesSixDiscriminants`, and `all_perms_hasIntegerEigenvalues_iff`:
  characterization of integer eigenvalues across all `24` entry permutations
  `σ : Equiv.Perm (Fin 4)` via the six discriminant-square equations.

## Source correspondence

- Characteristic equation $\lambda^2 - (a+d)\lambda + (ad-bc) = 0$ and quadratic roots:
  `charpoly_mat2`, `hasEigenvalue_complex_mat2_iff`, `real_root_quadratic_formula`.
- Rationality and parity of $\sqrt{(a+d)^2 - 4(ad-bc)}$: `sqrt_disc_rational_iff_int_sq`,
  `same_parity_of_sq_eq_disc`.
- Equation `\eqref{c1}` ($u^2 = (a+d)^2 - 4(ad-bc) = (a-d)^2 + 4bc$): `disc_identity`,
  `hasIntegerEigenvalues_mat2_iff_trace_det_sq`, `hasIntegerEigenvalues_mat2_iff_disc_sq`.
- Diagonal and off-diagonal swap invariance: `charpoly_mat2_swap_diag`,
  `charpoly_mat2_swap_offdiag`, `hasIntegerEigenvalues_mat2_swap_symm`.
- Equations `\eqref{c1}`–`\eqref{c6}` across all 24 permutations: `card_perm_fin_four`,
  `SatisfiesSixDiscriminants`, `all_perms_hasIntegerEigenvalues_iff`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2601_01083

open Polynomial

/-- Construct a `2 × 2` matrix over `R` from row-major entries `a, b, c, d`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional unfolding of `mat2`. -/
theorem mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by
  unfold mat2
  rfl

@[simp]
theorem mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by
  unfold mat2
  rfl

@[simp]
theorem mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by
  unfold mat2
  rfl

@[simp]
theorem mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by
  unfold mat2
  rfl

@[simp]
theorem mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by
  unfold mat2
  rfl

@[simp]
theorem mat2_map {R S : Type*} (f : R → S) (a b c d : R) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem mat2_smul {R : Type*} [SMul R R] (s a b c d : R) :
    s • mat2 a b c d = mat2 (s • a) (s • b) (s • c) (s • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem trace_mat2 {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  simp

/-- Characteristic polynomial $\lambda^2 - (a+d)\lambda + (ad-bc)$ of a `2 × 2` matrix. -/
theorem charpoly_mat2 {R : Type*} [CommRing R] [Nontrivial R] (a b c d : R) :
    (mat2 a b c d).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  rw [Matrix.charpoly_fin_two, trace_mat2, det_mat2]

/-- A `2 × 2` matrix over a commutative ring has characteristic polynomial
`(X - C μ₁) * (X - C μ₂)` iff its trace is `μ₁ + μ₂` and its determinant is `μ₁ * μ₂`. -/
theorem charpoly_mat2_eq_mul_iff {R : Type*} [CommRing R] [Nontrivial R] (a b c d μ₁ μ₂ : R) :
    (mat2 a b c d).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ↔
      a + d = μ₁ + μ₂ ∧ a * d - b * c = μ₁ * μ₂ := by
  rw [charpoly_mat2]
  have hfac : (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
      Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
    simp only [map_add, map_mul]
    ring
  rw [hfac]
  constructor
  · intro h
    have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) h
    have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h1 h0
    norm_num at h1 h0
    exact ⟨by linear_combination -h1, h0⟩
  · rintro ⟨htr, hdet⟩
    rw [htr, hdet]

/-- An integer matrix has integer eigenvalues if every eigenvalue of its induced
`ℂ`-linear endomorphism is an integer. -/
def HasIntegerEigenvalues {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map (Int.castRingHom ℂ))) μ →
    ∃ k : ℤ, μ = k

/-- Definitional characterization of `HasIntegerEigenvalues`. -/
theorem hasIntegerEigenvalues_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    HasIntegerEigenvalues M ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map (Int.castRingHom ℂ))) μ →
        ∃ k : ℤ, μ = k :=
  Iff.rfl

/-- Every `2 × 2` integer matrix admits at least one complex eigenvalue. -/
theorem exists_complex_eigenvalue_mat2 (a b c d : ℤ) :
    ∃ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ :=
  Module.End.exists_eigenvalue _

/-- A complex number `μ` is an eigenvalue of `mat2 a b c d` iff it satisfies the quadratic
eigenvalue equation $\mu^2 - (a+d)\mu + (ad-bc) = 0$. -/
theorem hasEigenvalue_complex_mat2_iff (a b c d : ℤ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ ↔
      μ ^ 2 - ((a + d : ℤ) : ℂ) * μ + ((a * d - b * c : ℤ) : ℂ) = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', mat2_map,
    charpoly_mat2, Polynomial.IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, Int.coe_castRingHom,
    Int.cast_add, Int.cast_sub, Int.cast_mul]

/-- Algebraic identity $(a+d)^2 - 4(ad-bc) = (a-d)^2 + 4bc$. -/
theorem disc_identity (a b c d : ℤ) :
    (a + d) ^ 2 - 4 * (a * d - b * c) = (a - d) ^ 2 + 4 * b * c := by
  ring

/-- If $u^2 = (a+d)^2 - 4(ad-bc)$, then $u$ has the same parity as $a+d$, so $a+d \pm u$
are both even. -/
theorem same_parity_of_sq_eq_disc {a b c d u : ℤ}
    (hu : u ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c)) :
    u % 2 = (a + d) % 2 ∧ 2 ∣ a + d + u ∧ 2 ∣ a + d - u := by
  have h1 : (a + d + u) * (a + d - u) = 4 * (a * d - b * c) := by
    linear_combination -hu
  have hmod : ((a + d + u) * (a + d - u)) % 2 = 0 := by
    rw [h1]
    omega
  have heven_prod : (a + d + u) % 2 = 0 ∨ (a + d - u) % 2 = 0 := by
    rw [Int.mul_emod] at hmod
    by_cases hp : (a + d + u) % 2 = 0
    · exact Or.inl hp
    · by_cases hm : (a + d - u) % 2 = 0
      · exact Or.inr hm
      · exfalso
        have h1' : (a + d + u) % 2 = 1 := by omega
        have h2' : (a + d - u) % 2 = 1 := by omega
        rw [h1', h2'] at hmod
        norm_num at hmod
  have hdvd_plus : 2 ∣ a + d + u := by omega
  have hdvd_minus : 2 ∣ a + d - u := by omega
  exact ⟨by omega, hdvd_plus, hdvd_minus⟩

/-- When $u^2 = (a-d)^2 + 4bc$, the characteristic polynomial of `mat2 a b c d` factors over `ℤ`
as $(X - (a+d+u)/2)(X - (a+d-u)/2)$. -/
theorem charpoly_mat2_of_disc_sq {a b c d u : ℤ} (hu : u ^ 2 = (a - d) ^ 2 + 4 * b * c) :
    (mat2 a b c d).charpoly =
      (Polynomial.X - Polynomial.C ((a + d + u) / 2)) *
        (Polynomial.X - Polynomial.C ((a + d - u) / 2)) := by
  have hu' : u ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := by
    rw [disc_identity]
    exact hu
  obtain ⟨_, ⟨p, hp⟩, ⟨q, hq⟩⟩ := same_parity_of_sq_eq_disc hu'
  have hp' : (a + d + u) / 2 = p := by omega
  have hq' : (a + d - u) / 2 = q := by omega
  rw [charpoly_mat2_eq_mul_iff, hp', hq']
  constructor
  · linarith
  · have hprod : (2 * p) * (2 * q) = (a + d) ^ 2 - u ^ 2 := by
      rw [← hp, ← hq]
      ring
    have h4 : 4 * (p * q) = 4 * (a * d - b * c) := by
      rw [hu'] at hprod
      linarith
    linarith

/-- Matrices with equal characteristic polynomials share the same complex eigenvalues. -/
theorem hasEigenvalue_complex_congr_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℤ} (h : M.charpoly = N.charpoly) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (M.map (Int.castRingHom ℂ))) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (N.map (Int.castRingHom ℂ))) μ := by
  simp only [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map, h]

/-- Matrices with equal characteristic polynomials have the same `HasIntegerEigenvalues` truth
value. -/
theorem hasIntegerEigenvalues_congr_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℤ} (h : M.charpoly = N.charpoly) :
    HasIntegerEigenvalues M ↔ HasIntegerEigenvalues N := by
  simp only [hasIntegerEigenvalues_def, hasEigenvalue_complex_congr_charpoly h]

/-- If `mat2 a b c d` has trace `μ₁ + μ₂` and determinant `μ₁ * μ₂` over `ℤ`, then its complex
eigenvalues are precisely `μ₁` and `μ₂`. -/
theorem hasEigenvalue_complex_mat2_of_trace_det {a b c d μ₁ μ₂ : ℤ}
    (htr : a + d = μ₁ + μ₂) (hdet : a * d - b * c = μ₁ * μ₂) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ ↔
      μ = (μ₁ : ℂ) ∨ μ = (μ₂ : ℂ) := by
  have hsplit : (mat2 a b c d).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) :=
    (charpoly_mat2_eq_mul_iff a b c d μ₁ μ₂).mpr ⟨htr, hdet⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map, hsplit]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Int.coe_castRingHom, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]

/-- When $u^2 = (a-d)^2 + 4bc$, the complex eigenvalues of `mat2 a b c d` are precisely
$(a+d+u)/2$ and $(a+d-u)/2$. -/
theorem hasEigenvalue_complex_mat2_of_disc_sq {a b c d u : ℤ}
    (hu : u ^ 2 = (a - d) ^ 2 + 4 * b * c) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ ↔
      μ = (((a + d + u) / 2 : ℤ) : ℂ) ∨ μ = (((a + d - u) / 2 : ℤ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map, charpoly_mat2_of_disc_sq hu]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Int.coe_castRingHom, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]

/-- Characterization of `HasIntegerEigenvalues (mat2 a b c d)` by splitting of the
characteristic polynomial over `ℤ`. -/
theorem hasIntegerEigenvalues_mat2_iff_splits (a b c d : ℤ) :
    HasIntegerEigenvalues (mat2 a b c d) ↔
      ∃ μ₁ μ₂ : ℤ, (mat2 a b c d).charpoly =
        (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_complex_eigenvalue_mat2 a b c d
    obtain ⟨k, rfl⟩ := h μ hμ
    rw [hasEigenvalue_complex_mat2_iff] at hμ
    have hk : k ^ 2 - (a + d) * k + (a * d - b * c) = 0 := by
      exact_mod_cast hμ
    refine ⟨k, a + d - k, ?_⟩
    rw [charpoly_mat2_eq_mul_iff]
    exact ⟨by ring, by linear_combination hk⟩
  · rintro ⟨μ₁, μ₂, hsplit⟩ μ hμ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Matrix.charpoly_map, hsplit] at hμ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero] at hμ
    rcases hμ with rfl | rfl
    · exact ⟨μ₁, rfl⟩
    · exact ⟨μ₂, rfl⟩

/-- Trace-determinant discriminant characterization: `mat2 a b c d` has integer eigenvalues iff
$(a+d)^2 - 4(ad-bc) = u^2$ for some integer $u$. -/
theorem hasIntegerEigenvalues_mat2_iff_trace_det_sq (a b c d : ℤ) :
    HasIntegerEigenvalues (mat2 a b c d) ↔
      ∃ u : ℤ, u ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := by
  rw [hasIntegerEigenvalues_mat2_iff_splits]
  constructor
  · rintro ⟨μ₁, μ₂, hsplit⟩
    rw [charpoly_mat2_eq_mul_iff] at hsplit
    refine ⟨μ₁ - μ₂, ?_⟩
    rcases hsplit with ⟨htr, hdet⟩
    rw [htr, hdet]
    ring
  · rintro ⟨u, hu⟩
    rw [disc_identity] at hu
    exact ⟨(a + d + u) / 2, (a + d - u) / 2, charpoly_mat2_of_disc_sq hu⟩

/-- Discriminant-square characterization: `mat2 a b c d` has integer eigenvalues iff
$(a-d)^2 + 4bc = u^2$ for some integer $u$. -/
theorem hasIntegerEigenvalues_mat2_iff_disc_sq (a b c d : ℤ) :
    HasIntegerEigenvalues (mat2 a b c d) ↔
      ∃ u : ℤ, u ^ 2 = (a - d) ^ 2 + 4 * b * c := by
  rw [hasIntegerEigenvalues_mat2_iff_trace_det_sq, disc_identity]

/-- Integer scalar multiplication preserves `HasIntegerEigenvalues`. -/
theorem hasIntegerEigenvalues_mat2_smul (a b c d s : ℤ)
    (h : HasIntegerEigenvalues (mat2 a b c d)) :
    HasIntegerEigenvalues (s • mat2 a b c d) := by
  rw [mat2_smul, hasIntegerEigenvalues_mat2_iff_disc_sq]
  rw [hasIntegerEigenvalues_mat2_iff_disc_sq] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨s * u, ?_⟩
  simp only [smul_eq_mul]
  linear_combination s ^ 2 * hu

/-- Equivalence with existence of an eigenvalue directly over `ℤ`. -/
theorem hasIntegerEigenvalues_mat2_iff_exists_int_eigenvalue (a b c d : ℤ) :
    HasIntegerEigenvalues (mat2 a b c d) ↔
      ∃ μ₁ : ℤ, Module.End.HasEigenvalue (Matrix.toLin' (mat2 a b c d)) μ₁ := by
  rw [hasIntegerEigenvalues_mat2_iff_splits]
  constructor
  · rintro ⟨μ₁, μ₂, hsplit⟩
    refine ⟨μ₁, ?_⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hsplit]
    simp [IsRoot.def]
  · rintro ⟨μ₁, hμ₁⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      charpoly_mat2] at hμ₁
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hμ₁
    refine ⟨μ₁, a + d - μ₁, ?_⟩
    rw [charpoly_mat2_eq_mul_iff]
    exact ⟨by ring, by linear_combination hμ₁⟩

/-- Real quadratic roots $\lambda_\pm = \frac{a+d \pm \sqrt{(a+d)^2 - 4(ad-bc)}}{2}$ equal the
integers $(a + d \pm |u|)/2$ whenever $(a+d)^2 - 4(ad-bc) = u^2$. -/
theorem real_root_quadratic_formula {a b c d u : ℤ}
    (hu : u ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c)) :
    ((a + d : ℝ) + Real.sqrt ((a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c))) / 2 =
      (((a + d + |u|) / 2 : ℤ) : ℝ) ∧
    ((a + d : ℝ) - Real.sqrt ((a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c))) / 2 =
      (((a + d - |u|) / 2 : ℤ) : ℝ) := by
  have habs_sq : |u| ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := by
    rw [sq_abs]
    exact hu
  obtain ⟨_, hp, hm⟩ := same_parity_of_sq_eq_disc habs_sq
  have hreal : (a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c) = ((|u| : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast habs_sq.symm
  have hsqrt : Real.sqrt ((a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c)) = ((|u| : ℤ) : ℝ) := by
    rw [hreal, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  constructor
  · obtain ⟨k, hk⟩ := hp
    have hk_div : (a + d + |u|) / 2 = k := by omega
    rw [hk_div]
    have hk_real : (a + d : ℝ) + ((|u| : ℤ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    linarith
  · obtain ⟨k, hk⟩ := hm
    have hk_div : (a + d - |u|) / 2 = k := by omega
    rw [hk_div]
    have hk_real : (a + d : ℝ) - ((|u| : ℤ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    linarith

/-- For a non-negative integer discriminant $D = (a+d)^2 - 4(ad-bc)$, $\sqrt{D}$ is rational
iff $D = u^2$ for some integer $u$ (and equivalently $\sqrt{D}$ is an integer). -/
theorem sqrt_disc_rational_iff_int_sq (a b c d : ℤ)
    (hnonneg : 0 ≤ (a + d) ^ 2 - 4 * (a * d - b * c)) :
    (∃ q : ℚ, (q : ℝ) = Real.sqrt ((a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c))) ↔
      ∃ u : ℤ, u ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := by
  have hcast :
      ((a + d : ℝ) ^ 2 - 4 * ((a : ℝ) * d - b * c)) =
        (((a + d) ^ 2 - 4 * (a * d - b * c) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  constructor
  · rintro ⟨q, hq⟩
    have hnotirr : ¬ Irrational (Real.sqrt (((a + d) ^ 2 - 4 * (a * d - b * c) : ℤ) : ℝ)) := by
      rw [← hq]
      exact q.not_irrational
    rw [irrational_sqrt_intCast_iff_of_nonneg hnonneg, not_not] at hnotirr
    obtain ⟨u, hu⟩ := hnotirr
    exact ⟨u, by linear_combination -hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨(|u| : ℚ), ?_⟩
    have habs_sq : (((a + d) ^ 2 - 4 * (a * d - b * c) : ℤ) : ℝ) = ((|u| : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast (by rw [sq_abs]; exact hu.symm)
    rw [habs_sq, Real.sqrt_sq (by positivity)]
    push_cast
    rfl

/-- Swapping the diagonal entries `a ↔ d` preserves the characteristic polynomial. -/
theorem charpoly_mat2_swap_diag (a b c d : ℤ) :
    (mat2 d b c a).charpoly = (mat2 a b c d).charpoly := by
  simp only [charpoly_mat2]
  ring_nf

/-- Swapping the off-diagonal entries `b ↔ c` preserves the characteristic polynomial. -/
theorem charpoly_mat2_swap_offdiag (a b c d : ℤ) :
    (mat2 a c b d).charpoly = (mat2 a b c d).charpoly := by
  simp only [charpoly_mat2]
  ring_nf

/-- Swapping both diagonal and off-diagonal entries preserves the characteristic polynomial. -/
theorem charpoly_mat2_swap_both (a b c d : ℤ) :
    (mat2 d c b a).charpoly = (mat2 a b c d).charpoly := by
  rw [charpoly_mat2_swap_diag, charpoly_mat2_swap_offdiag]

/-- Swapping diagonal (`a ↔ d`) and/or off-diagonal (`b ↔ c`) coefficients preserves
`HasIntegerEigenvalues`. -/
theorem hasIntegerEigenvalues_mat2_swap_symm (a b c d : ℤ) :
    (HasIntegerEigenvalues (mat2 a b c d) ↔ HasIntegerEigenvalues (mat2 d b c a)) ∧
    (HasIntegerEigenvalues (mat2 a b c d) ↔ HasIntegerEigenvalues (mat2 a c b d)) ∧
    (HasIntegerEigenvalues (mat2 a b c d) ↔ HasIntegerEigenvalues (mat2 d c b a)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hasIntegerEigenvalues_mat2_iff_splits, charpoly_mat2_swap_diag]
  · simp only [hasIntegerEigenvalues_mat2_iff_splits, charpoly_mat2_swap_offdiag]
  · simp only [hasIntegerEigenvalues_mat2_iff_splits, charpoly_mat2_swap_both]

/-- Four-tuple `(a, b, c, d)` indexed by `Fin 4`. -/
def quad (a b c d : ℤ) : Fin 4 → ℤ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

@[simp]
theorem quad_zero (a b c d : ℤ) : quad a b c d 0 = a := by
  unfold quad
  rfl

@[simp]
theorem quad_one (a b c d : ℤ) : quad a b c d 1 = b := by
  unfold quad
  rfl

@[simp]
theorem quad_two (a b c d : ℤ) : quad a b c d 2 = c := by
  unfold quad
  rfl

@[simp]
theorem quad_three (a b c d : ℤ) : quad a b c d 3 = d := by
  unfold quad
  rfl

/-- Scalar multiple of a 4-tuple distributes entrywise. -/
theorem smul_quad (s a b c d : ℤ) :
    s • quad a b c d = quad (s * a) (s * b) (s * c) (s * d) := by
  ext i
  fin_cases i <;> simp

/-- The `2 × 2` matrix obtained by permuting a 4-tuple `q : Fin 4 → ℤ` by
`σ : Equiv.Perm (Fin 4)`. -/
def permMat (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3))

/-- Definitional unfolding of `permMat`. -/
theorem permMat_def (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat q σ = mat2 (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) := by
  unfold permMat
  rfl

@[simp]
theorem permMat_zero_zero (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat q σ 0 0 = q (σ 0) := by
  unfold permMat
  simp

@[simp]
theorem permMat_zero_one (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat q σ 0 1 = q (σ 1) := by
  unfold permMat
  simp

@[simp]
theorem permMat_one_zero (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat q σ 1 0 = q (σ 2) := by
  unfold permMat
  simp

@[simp]
theorem permMat_one_one (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat q σ 1 1 = q (σ 3) := by
  unfold permMat
  simp

/-- The six permutation discriminant-square conditions on `(a, b, c, d)`. -/
def SatisfiesSixDiscriminants (a b c d : ℤ) : Prop :=
  (∃ u : ℤ, u ^ 2 = (a - d) ^ 2 + 4 * b * c) ∧
  (∃ v : ℤ, v ^ 2 = (b - c) ^ 2 + 4 * a * d) ∧
  (∃ w : ℤ, w ^ 2 = (a - b) ^ 2 + 4 * c * d) ∧
  (∃ x : ℤ, x ^ 2 = (c - d) ^ 2 + 4 * a * b) ∧
  (∃ y : ℤ, y ^ 2 = (a - c) ^ 2 + 4 * b * d) ∧
  (∃ z : ℤ, z ^ 2 = (b - d) ^ 2 + 4 * a * c)

/-- Unfolding equivalence for `SatisfiesSixDiscriminants`. -/
theorem satisfiesSixDiscriminants_iff (a b c d : ℤ) :
    SatisfiesSixDiscriminants a b c d ↔
      (∃ u : ℤ, u ^ 2 = (a - d) ^ 2 + 4 * b * c) ∧
      (∃ v : ℤ, v ^ 2 = (b - c) ^ 2 + 4 * a * d) ∧
      (∃ w : ℤ, w ^ 2 = (a - b) ^ 2 + 4 * c * d) ∧
      (∃ x : ℤ, x ^ 2 = (c - d) ^ 2 + 4 * a * b) ∧
      (∃ y : ℤ, y ^ 2 = (a - c) ^ 2 + 4 * b * d) ∧
      (∃ z : ℤ, z ^ 2 = (b - d) ^ 2 + 4 * a * c) :=
  Iff.rfl

/-- Scaling `(a, b, c, d)` by an integer `s` preserves `SatisfiesSixDiscriminants`. -/
theorem satisfiesSixDiscriminants_smul {a b c d : ℤ} (s : ℤ)
    (h : SatisfiesSixDiscriminants a b c d) :
    SatisfiesSixDiscriminants (s * a) (s * b) (s * c) (s * d) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := h
  refine ⟨⟨s * u, ?_⟩, ⟨s * v, ?_⟩, ⟨s * w, ?_⟩, ⟨s * x, ?_⟩, ⟨s * y, ?_⟩, ⟨s * z, ?_⟩⟩
  · linear_combination s ^ 2 * hu
  · linear_combination s ^ 2 * hv
  · linear_combination s ^ 2 * hw
  · linear_combination s ^ 2 * hx
  · linear_combination s ^ 2 * hy
  · linear_combination s ^ 2 * hz

/-- There are `24` permutations of four matrix coefficients. -/
theorem card_perm_fin_four : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  decide

private theorem six_discriminants_of_distinct_indices {a b c d : ℤ}
    (hsix : SatisfiesSixDiscriminants a b c d)
    {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ u : ℤ, u ^ 2 = (quad a b c d i - quad a b c d l) ^ 2 +
      4 * quad a b c d j * quad a b c d k := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hsix
  have hmem : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have hil_cases :
      ((i = 0 ∧ l = 3) ∨ (i = 3 ∧ l = 0)) ∨
      ((i = 1 ∧ l = 2) ∨ (i = 2 ∧ l = 1)) ∨
      ((i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0)) ∨
      ((i = 2 ∧ l = 3) ∨ (i = 3 ∧ l = 2)) ∨
      ((i = 0 ∧ l = 2) ∨ (i = 2 ∧ l = 0)) ∨
      ((i = 1 ∧ l = 3) ∨ (i = 3 ∧ l = 1)) := by
    fin_cases i <;> fin_cases l <;> simp_all
  rcases hil_cases with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨u, by linear_combination hu⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨v, by linear_combination hv⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨w, by linear_combination hw⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨x, by linear_combination hx⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨y, by linear_combination hy⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmem j with rfl | rfl | rfl | rfl <;> rcases hmem k with rfl | rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, quad_zero, quad_one, quad_two, quad_three]
    all_goals exact ⟨z, by linear_combination hz⟩

/-- All `24` matrices formed by permuting `(a, b, c, d)` have integer eigenvalues iff
`SatisfiesSixDiscriminants a b c d` holds. -/
theorem all_perms_hasIntegerEigenvalues_iff (a b c d : ℤ) :
    (∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad a b c d) σ)) ↔
      SatisfiesSixDiscriminants a b c d := by
  constructor
  · intro hall
    have h0 := hall 1
    have h1 := hall (Equiv.swap 0 1 * Equiv.swap 2 3)
    have h2 := hall (Equiv.swap 1 3)
    have h3 := hall (Equiv.swap 0 2)
    have h4 := hall (Equiv.swap 2 3)
    have h5 := hall (Equiv.swap 0 1)
    simp only [permMat_def, Equiv.Perm.one_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, quad_zero, quad_one, quad_two, quad_three,
      hasIntegerEigenvalues_mat2_iff_disc_sq] at h0 h1 h2 h3 h4 h5
    refine ⟨h0, h1, ?_, ?_, h4, h5⟩
    · rcases h2 with ⟨w, hw⟩
      exact ⟨w, by linear_combination hw⟩
    · rcases h3 with ⟨x, hx⟩
      exact ⟨x, by linear_combination hx⟩
  · intro hsix σ
    rw [permMat_def, hasIntegerEigenvalues_mat2_iff_disc_sq]
    exact six_discriminants_of_distinct_indices hsix
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

end Papers.arxiv_2601_01083
