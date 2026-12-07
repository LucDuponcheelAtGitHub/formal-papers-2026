/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Permanent.QPermanent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Schur Multipliers and $q$-Permanent Conversions

This module defines the paper-specific spaces and operators for `arXiv:2605.24349v2` inside
`namespace Papers.arxiv_2605_24349`, reusing canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix.qPermanent`, `Matrix.permanent`, `Matrix.det`, `Matrix.hadamard`,
`Matrix.IsLowerHessenberg`, `Equiv.Perm.invLength`, and `DihedralGroup`).

## Main declarations

* `Papers.arxiv_2605_24349.σTrace`, `Papers.arxiv_2605_24349.σTrace_def`,
  `Papers.arxiv_2605_24349.σTrace_one`, `Papers.arxiv_2605_24349.diagProd`: the $\sigma$-trace
  $\mathrm{Tr}_\sigma(M)$ and diagonal weight product $\mathrm{wt}_\sigma(M)$.
* `Papers.arxiv_2605_24349.cpowMatrix`: entrywise complex power matrix $z^M$ for
  $z \in \mathbb{C}$ and $M \in \mathbb{R}^{n \times n}$, together with the Hadamard $q$-permanent
  `qPermanent_cpowMatrix_hadamard` and coefficient-extraction lemma
  `eq_zero_of_sum_diagProd_eq_zero`.
* `Papers.arxiv_2605_24349.IsDetConverter`, `Papers.arxiv_2605_24349.IsPermConverter`,
  `Papers.arxiv_2605_24349.IsGeneralConverter`: linear conversion predicates from Section 1.
* `Papers.arxiv_2605_24349.preserverExponents`, `Papers.arxiv_2605_24349.unitCirclePreservers`:
  the preserver exponent spaces $\mathcal{R}_n$ and $\mathcal{S}_n(z)$ from Section 3.
* `Papers.arxiv_2605_24349.hessenbergPerms`,
  `Papers.arxiv_2605_24349.hessenbergPlusExponents`,
  `Papers.arxiv_2605_24349.hessenbergMinusExponents`: Hessenberg-compatible permutations
  $\mathfrak{S}_n^*$ and converter exponent spaces $\mathcal{H}_n^+$ and $\mathcal{H}_n^-$
  from Section 4.
* `Papers.arxiv_2605_24349.dihedralPermHom`, `Papers.arxiv_2605_24349.dihedralSubgroup`,
  `Papers.arxiv_2605_24349.finCycle`, `Papers.arxiv_2605_24349.permConverterExponents`:
  the dihedral subgroup $D_n \le \mathfrak{S}_n$ and $\tau$-converter exponent spaces
  $\mathcal{C}^{(n)}(\tau)$ from Section 5.
* `Papers.arxiv_2605_24349.mixedConverterProp`,
  `Papers.arxiv_2605_24349.mixedExponentsFixed`,
  `Papers.arxiv_2605_24349.mixedExponentsUniversal`,
  `Papers.arxiv_2605_24349.qPermanentZeroLocus`: mixed P\'olya exponent spaces
  $\mathcal{M}_n$ and zero locus $\mathcal{V}_q^{(n)}$ from Section 6.

## Source correspondence

Corresponds to `q-permanent.tex` (`arXiv:2605.24349v2`):
* Section 1 (`\label{conv0}`, `\label{gen}`, `\label{dil}`, Notations, L153--184):
  `σTrace`, `diagProd`, `cpowMatrix`, `IsDetConverter`, `IsPermConverter`, `IsGeneralConverter`.
* Section 3 (`\label{Rn}`, `\label{Sn}`, L326--333):
  `preserverExponents`, `unitCirclePreservers`.
* Section 4 (L479--505):
  `hessenbergPerms`, `hessenbergPlusExponents`, `hessenbergMinusExponents`.
* Section 5 (`\label{eq:tau_converter}`, L672--678):
  `finCycle`, `dihedralPermHom`, `dihedralSubgroup`, `permConverterExponents`.
* Section 6 (`\label{eq:mixed_polya}`, L882--903, L965):
  `mixedConverterProp`, `mixedExponentsFixed`, `mixedExponentsUniversal`, `qPermanentZeroLocus`.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

/-! ### 1. Matrix traces, diagonal products, and entrywise exponentials -/

section TracesAndProducts

variable {n R : Type*}

/-- The $n \times n$ all-ones matrix $J_n$. -/
def allOnesMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (n : ℕ) (R : Type*) [One R] :
    allOnesMatrix n R = Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp]
theorem allOnesMatrix_apply (n : ℕ) (R : Type*) [One R] (i j : Fin n) :
    allOnesMatrix n R i j = 1 := by
  rfl

/-- The $\sigma$-trace $\mathrm{Tr}_\sigma(M) = \sum_i M_{i, \sigma(i)}$. -/
def σTrace [Fintype n] [AddCommMonoid R] (σ : Equiv.Perm n) (M : Matrix n n R) : R :=
  ∑ i : n, M i (σ i)

theorem σTrace_def [Fintype n] [AddCommMonoid R] (σ : Equiv.Perm n) (M : Matrix n n R) :
    σTrace σ M = ∑ i : n, M i (σ i) := by
  rfl

@[simp]
theorem σTrace_zero [Fintype n] [AddCommMonoid R] (σ : Equiv.Perm n) :
    σTrace σ (0 : Matrix n n R) = 0 := by
  simp [σTrace]

@[simp]
theorem σTrace_add [Fintype n] [AddCommMonoid R] (σ : Equiv.Perm n) (A B : Matrix n n R) :
    σTrace σ (A + B) = σTrace σ A + σTrace σ B := by
  simp [σTrace, Finset.sum_add_distrib]

@[simp]
theorem σTrace_sub [Fintype n] [AddCommGroup R] (σ : Equiv.Perm n) (A B : Matrix n n R) :
    σTrace σ (A - B) = σTrace σ A - σTrace σ B := by
  simp [σTrace, Finset.sum_sub_distrib]

@[simp]
theorem σTrace_neg [Fintype n] [AddCommGroup R] (σ : Equiv.Perm n) (A : Matrix n n R) :
    σTrace σ (-A) = -σTrace σ A := by
  simp [σTrace]

@[simp]
theorem σTrace_smul [Fintype n] {S : Type*} [AddCommMonoid R] [DistribSMul S R]
    (σ : Equiv.Perm n) (c : S) (A : Matrix n n R) :
    σTrace σ (c • A) = c • σTrace σ A := by
  simp [σTrace_def, Finset.smul_sum]

@[simp]
theorem σTrace_transpose [Fintype n] [AddCommMonoid R] (σ : Equiv.Perm n) (A : Matrix n n R) :
    σTrace σ Aᵀ = σTrace σ⁻¹ A := by
  simp only [σTrace, Matrix.transpose_apply]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  simp

theorem σTrace_one [Fintype n] [AddCommMonoid R] (A : Matrix n n R) :
    σTrace 1 A = Matrix.trace A := by
  rfl

/-- Frobenius inner product relation `σTrace σ M = ∑ i, ∑ j, (σ.permMatrix R) i j * M i j`. -/
theorem σTrace_eq_sum_permMatrix_mul [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ : Equiv.Perm n) (M : Matrix n n R) :
    (∑ i : n, ∑ j : n, (σ.permMatrix R) i j * M i j) = σTrace σ M := by
  rw [σTrace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single (σ i) (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
    ?_
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hj.symm]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

@[simp]
theorem σTrace_permMatrix_mul [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ τ : Equiv.Perm n) (M : Matrix n n R) :
    σTrace σ (τ.permMatrix R * M) = σTrace (σ * τ⁻¹) M := by
  simp only [σTrace, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have hterm : ∀ i : n,
      (∑ k : n, (if τ i = k then (1 : R) else 0) * M k (σ i)) = M (τ i) (σ i) := by
    intro i
    rw [Finset.sum_eq_single (τ i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [hterm]
  exact Fintype.sum_equiv τ _ _ fun i ↦ by simp

@[simp]
theorem σTrace_mul_permMatrix [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ τ : Equiv.Perm n) (M : Matrix n n R) :
    σTrace σ (M * τ.permMatrix R) = σTrace (τ⁻¹ * σ) M := by
  simp only [σTrace, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (τ⁻¹ (σ i))]
  · simp
  · intro k _ hk
    have hne : τ k ≠ σ i := fun h ↦ hk (by rw [← h]; exact (Equiv.symm_apply_apply τ k).symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem σTrace_mul_permMatrix_transpose [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (σ τ : Equiv.Perm n) (M : Matrix n n R) :
    σTrace σ (M * (τ.permMatrix R)ᵀ) = σTrace (τ * σ) M := by
  simp only [σTrace, Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (τ (σ i))]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The diagonal product $\mathrm{wt}_\sigma(M) = \prod_i M_{i, \sigma(i)}$. -/
def diagProd [Fintype n] [CommMonoid R] (σ : Equiv.Perm n) (M : Matrix n n R) : R :=
  ∏ i : n, M i (σ i)

theorem diagProd_def [Fintype n] [CommMonoid R] (σ : Equiv.Perm n) (M : Matrix n n R) :
    diagProd σ M = ∏ i : n, M i (σ i) := by
  rfl

@[simp]
theorem diagProd_hadamard [Fintype n] [CommMonoid R] (σ : Equiv.Perm n) (A B : Matrix n n R) :
    diagProd σ (A ⊙ B) = diagProd σ A * diagProd σ B := by
  simp [diagProd, Finset.prod_mul_distrib]

@[simp]
theorem diagProd_mul_permMatrix [Fintype n] [DecidableEq n] [CommSemiring R]
    (σ τ : Equiv.Perm n) (A : Matrix n n R) :
    diagProd σ (A * τ.permMatrix R) = diagProd (τ⁻¹ * σ) A := by
  simp only [diagProd, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (τ⁻¹ (σ i))]
  · simp
  · intro k _ hk
    have hne : τ k ≠ σ i := fun h ↦ hk (by rw [← h]; exact (Equiv.symm_apply_apply τ k).symm)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- On a permutation matrix `σ.permMatrix R`, `diagProd τ` acts as the Kronecker delta `τ = σ`. -/
@[simp]
theorem diagProd_permMatrix [Fintype n] [DecidableEq n] [CommMonoidWithZero R]
    (σ τ : Equiv.Perm n) :
    diagProd τ (σ.permMatrix R) = if τ = σ then 1 else 0 := by
  rw [diagProd]
  split_ifs with h
  · subst h
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · have hex : ∃ i : n, τ i ≠ σ i := by
      by_contra hno
      push Not at hno
      exact h (Equiv.ext hno)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hi]

/-- Entrywise complex power matrix `z ^ M` with `(cpowMatrix z M) i j = z ^ (M i j : ℂ)`. -/
noncomputable def cpowMatrix {n : Type*} (z : ℂ) (M : Matrix n n ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ z ^ (M i j : ℂ)

theorem cpowMatrix_def {n : Type*} (z : ℂ) (M : Matrix n n ℝ) :
    cpowMatrix z M = Matrix.of fun i j ↦ z ^ (M i j : ℂ) := by
  rfl

@[simp]
theorem cpowMatrix_apply {n : Type*} (z : ℂ) (M : Matrix n n ℝ) (i j : n) :
    cpowMatrix z M i j = z ^ (M i j : ℂ) := by
  rfl

@[simp]
theorem cpowMatrix_zero {n : Type*} (z : ℂ) :
    cpowMatrix z (0 : Matrix n n ℝ) = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp

theorem cpowMatrix_add {n : Type*} {z : ℂ} (hz : z ≠ 0) (A B : Matrix n n ℝ) :
    cpowMatrix z (A + B) = cpowMatrix z A ⊙ cpowMatrix z B := by
  ext i j
  simp [Complex.cpow_add _ _ hz]

/-- Along any permutation `σ`, the diagonal product of `z ^ M` equals `z ^ (σTrace σ M)`. -/
theorem diagProd_cpowMatrix [Fintype n] {z : ℂ} (hz : z ≠ 0)
    (σ : Equiv.Perm n) (M : Matrix n n ℝ) :
    diagProd σ (cpowMatrix z M) = z ^ ((σTrace σ M : ℝ) : ℂ) := by
  classical
  simp only [diagProd, cpowMatrix_apply, σTrace]
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.ofReal_add, ih,
      Complex.cpow_add _ _ hz]

/-- Hadamard $q$-permanent expansion `(cpowMatrix z M ⊙ A).qPermanent q`. -/
theorem qPermanent_cpowMatrix_hadamard [Fintype n] [LinearOrder n] {z : ℂ} (hz : z ≠ 0)
    (q : ℂ) (M : Matrix n n ℝ) (A : Matrix n n ℂ) :
    (cpowMatrix z M ⊙ A).qPermanent q =
      ∑ σ : Equiv.Perm n, q ^ σ.invLength * z ^ ((σTrace σ M : ℝ) : ℂ) * diagProd σ A := by
  rw [Matrix.qPermanent_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : (∏ i : n, (cpowMatrix z M ⊙ A) i (σ i)) =
      z ^ ((σTrace σ M : ℝ) : ℂ) * diagProd σ A := by
    rw [← diagProd_cpowMatrix hz σ M, ← diagProd_hadamard, diagProd_def]
  rw [hprod, mul_assoc]

/-- Column permutation expansion of `(A * τ.permMatrix R).qPermanent q`. -/
theorem qPermanent_mul_permMatrix [Fintype n] [LinearOrder n] [CommSemiring R]
    (q : R) (τ : Equiv.Perm n) (A : Matrix n n R) :
    (A * τ.permMatrix R).qPermanent q =
      ∑ ν : Equiv.Perm n, q ^ (τ * ν).invLength * diagProd ν A := by
  rw [Matrix.qPermanent_def]
  refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun σ ↦ ?_
  have hprod : (∏ i : n, (A * τ.permMatrix R) i (σ i)) = diagProd (τ⁻¹ * σ) A := by
    rw [← diagProd_mul_permMatrix σ τ A, diagProd_def]
  simp [hprod]

/-- Evaluating a linear combination of `diagProd σ A` at permutation matrices extracts
individual coefficients. -/
theorem eq_zero_of_sum_diagProd_eq_zero [Fintype n] [DecidableEq n] (c : Equiv.Perm n → ℂ)
    (h : ∀ A : Matrix n n ℂ, (∑ σ : Equiv.Perm n, c σ * diagProd σ A) = 0) :
    ∀ σ : Equiv.Perm n, c σ = 0 := by
  intro σ
  have hσ := h (σ.permMatrix ℂ)
  simpa [diagProd_permMatrix] using hσ

/-- Two linear combinations of `diagProd σ A` agree for all `A` iff their coefficients agree. -/
theorem eq_of_sum_diagProd_eq [Fintype n] [DecidableEq n] (c₁ c₂ : Equiv.Perm n → ℂ)
    (h : ∀ A : Matrix n n ℂ,
      (∑ σ : Equiv.Perm n, c₁ σ * diagProd σ A) = ∑ σ : Equiv.Perm n, c₂ σ * diagProd σ A) :
    ∀ σ : Equiv.Perm n, c₁ σ = c₂ σ := by
  have hdiff : ∀ A : Matrix n n ℂ, (∑ σ : Equiv.Perm n, (c₁ σ - c₂ σ) * diagProd σ A) = 0 := by
    intro A
    simp only [sub_mul, Finset.sum_sub_distrib, h A, sub_self]
  intro σ
  exact sub_eq_zero.mp (eq_zero_of_sum_diagProd_eq_zero _ hdiff σ)

end TracesAndProducts

/-! ### 2. Linear conversion problems and exponent spaces -/

section ConversionProblems

/-- A linear transformation `φ` converts the $q$-permanent to the determinant (`eq:conv0`,
first case). -/
def IsDetConverter (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Function.Injective φ ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).det

theorem isDetConverter_def (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsDetConverter n q φ =
      (Function.Injective φ ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).det) := by
  rfl

@[simp]
theorem isDetConverter_iff (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsDetConverter n q φ ↔
      Function.Injective φ ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).det :=
  Iff.rfl

/-- A linear transformation `φ` converts the $q$-permanent to the permanent (`eq:conv0`,
second case). -/
def IsPermConverter (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Function.Injective φ ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).permanent

theorem isPermConverter_def (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsPermConverter n q φ =
      (Function.Injective φ ∧
        ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).permanent) := by
  rfl

@[simp]
theorem isPermConverter_iff (n : ℕ) (q : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsPermConverter n q φ ↔
      Function.Injective φ ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).permanent :=
  Iff.rfl

/-- Extended linear conversion `Per_q(X) = Per_{q'}(φ(X))` (`eq:gen`). -/
def IsGeneralConverter (n : ℕ) (q q' : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).qPermanent q'

theorem isGeneralConverter_def (n : ℕ) (q q' : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsGeneralConverter n q q' φ =
      (∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).qPermanent q') := by
  rfl

@[simp]
theorem isGeneralConverter_iff (n : ℕ) (q q' : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsGeneralConverter n q q' φ ↔
      ∀ X : Matrix (Fin n) (Fin n) ℂ, X.qPermanent q = (φ X).qPermanent q' :=
  Iff.rfl

/-- The universal preserver exponent space $\mathcal{R}_n$ (`eq:Rn`), consisting of real
matrices `R` for which `z ^ R ⊙ A` preserves `Per_q` for all `z ∈ ℂˣ \ S¹`. -/
def preserverExponents (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { R | ∀ z : ℂ, z ≠ 0 → ‖z‖ ≠ 1 → ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q }

theorem preserverExponents_def (n : ℕ) (q : ℂ) :
    preserverExponents n q =
      { R | ∀ z : ℂ, z ≠ 0 → ‖z‖ ≠ 1 → ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q } := by
  rfl

@[simp]
theorem mem_preserverExponents_iff {n : ℕ} {q : ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverExponents n q ↔
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≠ 1 → ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q :=
  Iff.rfl

/-- The unit-circle preserver exponent space $\mathcal{S}_n(z)$ (`eq:Sn`). -/
def unitCirclePreservers (n : ℕ) (q z : ℂ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { R | ∀ A : Matrix (Fin n) (Fin n) ℂ, (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q }

theorem unitCirclePreservers_def (n : ℕ) (q z : ℂ) :
    unitCirclePreservers n q z =
      { R | ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q } := by
  rfl

@[simp]
theorem mem_unitCirclePreservers_iff {n : ℕ} {q z : ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ unitCirclePreservers n q z ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ, (cpowMatrix z R ⊙ A).qPermanent q = A.qPermanent q :=
  Iff.rfl

/-- The set of Hessenberg-compatible permutations $\mathfrak{S}_n^*$ (`σ i ≤ i + 1`). -/
def hessenbergPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1

theorem hessenbergPerms_def (n : ℕ) :
    hessenbergPerms n =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1 := by
  rfl

@[simp]
theorem mem_hessenbergPerms_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ hessenbergPerms n ↔ ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1 := by
  simp [hessenbergPerms]

/-- The Hessenberg permanent converter exponent space $\mathcal{H}_n^+$. -/
def hessenbergPlusExponents (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { H | ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
    A.qPermanent q = (cpowMatrix q H ⊙ A).permanent }

theorem hessenbergPlusExponents_def (n : ℕ) (q : ℂ) :
    hessenbergPlusExponents n q =
      { H | ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
        A.qPermanent q = (cpowMatrix q H ⊙ A).permanent } := by
  rfl

@[simp]
theorem mem_hessenbergPlusExponents_iff {n : ℕ} {q : ℂ} {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ hessenbergPlusExponents n q ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
        A.qPermanent q = (cpowMatrix q H ⊙ A).permanent :=
  Iff.rfl

/-- The Hessenberg determinant converter exponent space $\mathcal{H}_n^-$. -/
def hessenbergMinusExponents (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { H | ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
    A.qPermanent q = (cpowMatrix (-q) H ⊙ A).det }

theorem hessenbergMinusExponents_def (n : ℕ) (q : ℂ) :
    hessenbergMinusExponents n q =
      { H | ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
        A.qPermanent q = (cpowMatrix (-q) H ⊙ A).det } := by
  rfl

@[simp]
theorem mem_hessenbergMinusExponents_iff {n : ℕ} {q : ℂ} {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ hessenbergMinusExponents n q ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerHessenberg →
        A.qPermanent q = (cpowMatrix (-q) H ⊙ A).det :=
  Iff.rfl

/-- The cyclic shift permutation $c = (1\;2\;\dots\;n)$ on `Fin n` (`i ↦ i + 1`). -/
def finCycle (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

theorem finCycle_def (n : ℕ) [NeZero n] :
    finCycle n = Equiv.addRight (1 : Fin n) := by
  rfl

@[simp]
theorem finCycle_apply {n : ℕ} [NeZero n] (i : Fin n) :
    finCycle n i = i + 1 := by
  rfl

private lemma fin_rev_eq_neg_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    Fin.rev i = -(i + 1) := by
  ext
  by_cases hn : n = 1
  · subst hn
    have h0 : i = 0 := Subsingleton.elim i 0
    subst h0
    simp
  · have h1lt : 1 < n := Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn)
    have h1val : ((1 : Fin n) : ℕ) = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt h1lt)
    rw [Fin.val_rev, Fin.val_neg', Fin.val_add, h1val]
    have hi : (i : ℕ) < n := Fin.is_lt i
    by_cases h : (i : ℕ) + 1 = n
    · simp [h]
    · have hi1 : (i : ℕ) + 1 < n := lt_of_le_of_ne hi h
      rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (by omega)]

private def finOfZMod {n : ℕ} [NeZero n] (k : ZMod n) : Fin n :=
  ⟨k.val, ZMod.val_lt k⟩

private lemma finOfZMod_zero {n : ℕ} [NeZero n] : finOfZMod (0 : ZMod n) = 0 := by
  ext
  simp [finOfZMod, ZMod.val_zero]

private lemma finOfZMod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    finOfZMod (a + b) = finOfZMod a + finOfZMod b := by
  ext
  simp [finOfZMod, ZMod.val_add, Fin.val_add]

private lemma finOfZMod_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    finOfZMod (a - b) = finOfZMod a - finOfZMod b := by
  have h : finOfZMod (a - b) + finOfZMod b = finOfZMod a := by
    rw [← finOfZMod_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

/-- Canonical homomorphism from `DihedralGroup n` to `Equiv.Perm (Fin n)` sending `r k` to the
cyclic shift by `k` and `sr k` to `Fin.rev ∘ (· + k)`. -/
def dihedralPermHom (n : ℕ) [NeZero n] : DihedralGroup n →* Equiv.Perm (Fin n) where
  toFun
    | DihedralGroup.r k => Equiv.addRight (finOfZMod k)
    | DihedralGroup.sr k => (Equiv.addRight (finOfZMod k)).trans Fin.revPerm
  map_one' := by
    rw [DihedralGroup.one_def]
    ext i
    simp [finOfZMod_zero]
  map_mul' a b := by
    rcases a with a | a <;> rcases b with b | b <;> ext i
    · simp only [DihedralGroup.r_mul_r, Equiv.Perm.mul_apply, Equiv.coe_addRight,
        finOfZMod_add]
      abel_nf
    · simp only [DihedralGroup.r_mul_sr, Equiv.Perm.mul_apply, Equiv.trans_apply,
        Equiv.coe_addRight, Fin.revPerm_apply, finOfZMod_sub]
      rw [fin_rev_eq_neg_add_one, fin_rev_eq_neg_add_one]
      abel_nf
    · simp only [DihedralGroup.sr_mul_r, Equiv.Perm.mul_apply, Equiv.trans_apply,
        Equiv.coe_addRight, Fin.revPerm_apply, finOfZMod_add]
      abel_nf
    · simp only [DihedralGroup.sr_mul_sr, Equiv.Perm.mul_apply, Equiv.trans_apply,
        Equiv.coe_addRight, Fin.revPerm_apply, finOfZMod_sub]
      rw [fin_rev_eq_neg_add_one, fin_rev_eq_neg_add_one]
      abel_nf

theorem dihedralPermHom_r {n : ℕ} [NeZero n] (k : ZMod n) (i : Fin n) :
    dihedralPermHom n (DihedralGroup.r k) i = i + ⟨k.val, ZMod.val_lt k⟩ := by
  rfl

theorem dihedralPermHom_sr {n : ℕ} [NeZero n] (k : ZMod n) (i : Fin n) :
    dihedralPermHom n (DihedralGroup.sr k) i = Fin.rev (i + ⟨k.val, ZMod.val_lt k⟩) := by
  rfl

/-- The dihedral subgroup $D_n \le \mathfrak{S}_n$ generated by the cyclic shift and reversal. -/
def dihedralSubgroup (n : ℕ) [NeZero n] : Subgroup (Equiv.Perm (Fin n)) :=
  (dihedralPermHom n).range

theorem dihedralSubgroup_def (n : ℕ) [NeZero n] :
    dihedralSubgroup n = (dihedralPermHom n).range := by
  rfl

@[simp]
theorem mem_dihedralSubgroup_iff {n : ℕ} [NeZero n] {τ : Equiv.Perm (Fin n)} :
    τ ∈ dihedralSubgroup n ↔ ∃ g : DihedralGroup n, dihedralPermHom n g = τ :=
  Iff.rfl

/-- The space $\mathcal{C}^{(n)}(\tau)$ of $\tau$-converter exponents (`eq:tau_converter`). -/
def permConverterExponents (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  { Λ | ∃ r : ℂ, r ≠ 0 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r }

theorem permConverterExponents_def (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) :
    permConverterExponents n q τ =
      { Λ | ∃ r : ℂ, r ≠ 0 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r } := by
  rfl

@[simp]
theorem mem_permConverterExponents_iff {n : ℕ} {q : ℂ} {τ : Equiv.Perm (Fin n)}
    {Λ : Matrix (Fin n) (Fin n) ℝ} :
    Λ ∈ permConverterExponents n q τ ↔
      ∃ r : ℂ, r ≠ 0 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r :=
  Iff.rfl

/-- The mixed P\'olya conversion identity (`eq:mixed_polya`) at parameter `q` and exponent matrix
`M`. -/
def mixedConverterProp (n : ℕ) (q : ℂ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℂ,
    A.qPermanent q =
      ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
        ((1 - q) / 2) * (cpowMatrix (-q) M ⊙ A).det

theorem mixedConverterProp_def (n : ℕ) (q : ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    mixedConverterProp n q M =
      (∀ A : Matrix (Fin n) (Fin n) ℂ,
        A.qPermanent q =
          ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
            ((1 - q) / 2) * (cpowMatrix (-q) M ⊙ A).det) := by
  rfl

@[simp]
theorem mixedConverterProp_iff {n : ℕ} {q : ℂ} {M : Matrix (Fin n) (Fin n) ℝ} :
    mixedConverterProp n q M ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        A.qPermanent q =
          ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
            ((1 - q) / 2) * (cpowMatrix (-q) M ⊙ A).det :=
  Iff.rfl

/-- Exponent matrices satisfying the mixed P\'olya identity at a fixed `q`. -/
def mixedExponentsFixed (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | mixedConverterProp n q M }

theorem mixedExponentsFixed_def (n : ℕ) (q : ℂ) :
    mixedExponentsFixed n q = { M | mixedConverterProp n q M } := by
  rfl

@[simp]
theorem mem_mixedExponentsFixed_iff {n : ℕ} {q : ℂ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ mixedExponentsFixed n q ↔ mixedConverterProp n q M :=
  Iff.rfl

/-- Universal mixed P\'olya exponent matrices $\mathcal{M}_n$ (valid for all
`q ∈ ℂˣ \ S¹`). -/
def mixedExponentsUniversal (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | ∀ q : ℂ, q ≠ 0 → ‖q‖ ≠ 1 → mixedConverterProp n q M }

theorem mixedExponentsUniversal_def (n : ℕ) :
    mixedExponentsUniversal n =
      { M | ∀ q : ℂ, q ≠ 0 → ‖q‖ ≠ 1 → mixedConverterProp n q M } := by
  rfl

@[simp]
theorem mem_mixedExponentsUniversal_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ mixedExponentsUniversal n ↔
      ∀ q : ℂ, q ≠ 0 → ‖q‖ ≠ 1 → mixedConverterProp n q M :=
  Iff.rfl

/-- The zero locus $\mathcal{V}_q^{(n)}$ of the $q$-permanent on `ℂ^{n × n}`. -/
def qPermanentZeroLocus (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  { A | A.qPermanent q = 0 }

theorem qPermanentZeroLocus_def (n : ℕ) (q : ℂ) :
    qPermanentZeroLocus n q = { A | A.qPermanent q = 0 } := by
  rfl

@[simp]
theorem mem_qPermanentZeroLocus_iff {n : ℕ} {q : ℂ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ qPermanentZeroLocus n q ↔ A.qPermanent q = 0 :=
  Iff.rfl

end ConversionProblems

end Papers.arxiv_2605_24349
