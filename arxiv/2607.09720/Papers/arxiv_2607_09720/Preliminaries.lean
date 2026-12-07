module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Preliminaries for Commutator-Based Solutions to $AXA = XAX$

This module formalizes the Section 1.1 preliminaries and solution-set definitions of
`arXiv:2607.09720` for the homogeneous and inhomogeneous Yang–Baxter-like matrix equations
under standard Lean axioms: `ybmeSolSet`, `inhomYbmeSolSet`, and `commutatorSolSet`,
column-stacking vectorization for triple matrix products, Penrose's linear matrix equation
solvability theorem (`SLT = W`), the Moore–Penrose pseudoinverse of `J₂(0)`, and the
algebraic/pseudoinverse calculus of Kronecker products.

## Main declarations

* `Papers.arxiv_2607_09720.ybmeSolSet`, `Papers.arxiv_2607_09720.inhomYbmeSolSet`,
  `Papers.arxiv_2607_09720.commutatorSolSet`: solution sets $\mathcal{S}_A$,
  $\{X : AXA - XAX = B\}$, and $\mathcal{S}_A(Y)$, with membership and similarity-invariance lemmas.
* `Papers.arxiv_2607_09720.vec_mul_mul`: vectorization identity
  `(T * L * S).vec = (Sᵀ ⊗ₖ T) *ᵥ L.vec`.
* `Papers.arxiv_2607_09720.isInnerInverse_exists_mul_mul_eq_iff`,
  `Papers.arxiv_2607_09720.isInnerInverse_mul_mul_eq_iff_exists`,
  `Papers.arxiv_2607_09720.exists_mul_mul_eq_iff_exists_isInnerInverse`,
  `Papers.arxiv_2607_09720.exists_mul_mul_eq_iff_pinv`: Penrose's theorem for `S * L * T = W`
  and its one-sided specializations.
* `Papers.arxiv_2607_09720.superdiagonalShift_two_sq`,
  `Papers.arxiv_2607_09720.pinv_superdiagonalShift_two`,
  `Papers.arxiv_2607_09720.pinv_kronecker`,
  `Papers.arxiv_2607_09720.kronecker_properties`: algebraic and Moore–Penrose properties
  of $J_2(0)$ and the Kronecker product.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 1 (Eq. (1)): `ybmeSolSet`.
  - Section 1.1 (`vec(TLS) = (S^T \otimes T) vec(L)`): `vec_mul_mul`.
  - Theorem 1.1 (Eq. (3)):
    `exists_mul_mul_eq_iff_exists_isInnerInverse`,
    `isInnerInverse_mul_mul_eq_iff_exists`, `exists_mul_mul_eq_iff_pinv`.
  - Section 1.1 (`J_2(0)^\dag = J_2(0)^T`): `pinv_superdiagonalShift_two`.
  - Proposition 1.1: `pinv_kronecker`, `kronecker_properties`.
  - Section 2 (`\mathcal{S}_A`, `\mathcal{S}_A(Y)`): `ybmeSolSet`, `commutatorSolSet`.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix
open scoped Kronecker

section SolutionSets

variable {m R : Type*} [Fintype m]

/-- Solution set `S_A = {X | A * X * A = X * A * X}` of the homogeneous Yang–Baxter-like matrix
equation `A * X * A = X * A * X`. -/
@[expose]
def ybmeSolSet [Mul R] [AddCommMonoid R] (A : Matrix m m R) : Set (Matrix m m R) :=
  {X | A * X * A = X * A * X}

/-- Definitional characterization of `ybmeSolSet`. -/
theorem ybmeSolSet_def [Mul R] [AddCommMonoid R] (A : Matrix m m R) :
    ybmeSolSet A = {X | A * X * A = X * A * X} :=
  rfl

/-- Membership characterization for `ybmeSolSet`. -/
@[simp, grind =]
theorem mem_ybmeSolSet_iff [Mul R] [AddCommMonoid R] {A X : Matrix m m R} :
    X ∈ ybmeSolSet A ↔ A * X * A = X * A * X :=
  Iff.rfl

/-- Solution set `{X | A * X * A - X * A * X = B}` of the inhomogeneous Yang–Baxter-like matrix
equation `A * X * A - X * A * X = B`. -/
@[expose]
def inhomYbmeSolSet [Ring R] (A B : Matrix m m R) : Set (Matrix m m R) :=
  {X | A * X * A - X * A * X = B}

/-- Definitional characterization of `inhomYbmeSolSet`. -/
theorem inhomYbmeSolSet_def [Ring R] (A B : Matrix m m R) :
    inhomYbmeSolSet A B = {X | A * X * A - X * A * X = B} :=
  rfl

/-- Membership characterization for `inhomYbmeSolSet`. -/
@[simp, grind =]
theorem mem_inhomYbmeSolSet_iff [Ring R] {A B X : Matrix m m R} :
    X ∈ inhomYbmeSolSet A B ↔ A * X * A - X * A * X = B :=
  Iff.rfl

/-- Additive form of membership in `inhomYbmeSolSet`: `A * X * A = X * A * X + B`. -/
theorem mem_inhomYbmeSolSet_iff_eq_add [Ring R] {A B X : Matrix m m R} :
    X ∈ inhomYbmeSolSet A B ↔ A * X * A = X * A * X + B := by
  rw [mem_inhomYbmeSolSet_iff, sub_eq_iff_eq_add, add_comm]

/-- Commutator-constrained solution set `S_A(Y) = {X ∈ S_A | A * X - X * A = Y}`. -/
@[expose]
def commutatorSolSet [Ring R] (A Y : Matrix m m R) : Set (Matrix m m R) :=
  {X | X ∈ ybmeSolSet A ∧ A * X - X * A = Y}

/-- Definitional characterization of `commutatorSolSet`. -/
theorem commutatorSolSet_def [Ring R] (A Y : Matrix m m R) :
    commutatorSolSet A Y = {X | X ∈ ybmeSolSet A ∧ A * X - X * A = Y} :=
  rfl

/-- Membership characterization for `commutatorSolSet`. -/
@[simp, grind =]
theorem mem_commutatorSolSet_iff [Ring R] {A Y X : Matrix m m R} :
    X ∈ commutatorSolSet A Y ↔ A * X * A = X * A * X ∧ A * X - X * A = Y :=
  Iff.rfl

/-- Every element of `commutatorSolSet A Y` solves the homogeneous Yang–Baxter-like matrix
equation `A * X * A = X * A * X`. -/
theorem commutatorSolSet_subset_ybmeSolSet [Ring R] (A Y : Matrix m m R) :
    commutatorSolSet A Y ⊆ ybmeSolSet A :=
  fun _ h ↦ h.1

end SolutionSets

section SimilarityInvariance

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Conjugating `A`, `B`, and `X` by an invertible matrix `U` preserves membership in
`inhomYbmeSolSet`. -/
theorem conj_mem_inhomYbmeSolSet_iff {U A B X : Matrix m m R} (hU : IsUnit U) :
    (U * X * U⁻¹) ∈ inhomYbmeSolSet (U * A * U⁻¹) (U * B * U⁻¹) ↔ X ∈ inhomYbmeSolSet A B := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hU1 : U⁻¹ * U = 1 := U.nonsing_inv_mul hdet
  have hL : (U * A * U⁻¹) * (U * X * U⁻¹) * (U * A * U⁻¹) -
      (U * X * U⁻¹) * (U * A * U⁻¹) * (U * X * U⁻¹) = U * (A * X * A - X * A * X) * U⁻¹ := by
    have h1 : (U * A * U⁻¹) * (U * X * U⁻¹) * (U * A * U⁻¹) = U * (A * X * A) * U⁻¹ := by
      calc (U * A * U⁻¹) * (U * X * U⁻¹) * (U * A * U⁻¹)
          = U * A * (U⁻¹ * U) * X * (U⁻¹ * U) * A * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (A * X * A) * U⁻¹ := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (U * X * U⁻¹) * (U * A * U⁻¹) * (U * X * U⁻¹) = U * (X * A * X) * U⁻¹ := by
      calc (U * X * U⁻¹) * (U * A * U⁻¹) * (U * X * U⁻¹)
          = U * X * (U⁻¹ * U) * A * (U⁻¹ * U) * X * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (X * A * X) * U⁻¹ := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  simp only [mem_inhomYbmeSolSet_iff, hL]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  calc A * X * A - X * A * X
      = (U⁻¹ * U) * (A * X * A - X * A * X) * (U⁻¹ * U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = U⁻¹ * (U * (A * X * A - X * A * X) * U⁻¹) * U := by simp only [Matrix.mul_assoc]
    _ = U⁻¹ * (U * B * U⁻¹) * U := by rw [h]
    _ = (U⁻¹ * U) * B * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- Conjugating `A` and `X` by an invertible matrix `U` preserves membership in `ybmeSolSet`. -/
theorem conj_mem_ybmeSolSet_iff {U A X : Matrix m m R} (hU : IsUnit U) :
    (U * X * U⁻¹) ∈ ybmeSolSet (U * A * U⁻¹) ↔ X ∈ ybmeSolSet A := by
  have h := conj_mem_inhomYbmeSolSet_iff (A := A) (B := (0 : Matrix m m R)) (X := X) hU
  simpa only [Matrix.mul_zero, Matrix.zero_mul, mem_inhomYbmeSolSet_iff, sub_eq_zero,
    mem_ybmeSolSet_iff] using h

/-- Conjugating `A`, `Y`, and `X` by an invertible matrix `U` preserves membership in
`commutatorSolSet`. -/
theorem conj_mem_commutatorSolSet_iff {U A Y X : Matrix m m R} (hU : IsUnit U) :
    (U * X * U⁻¹) ∈ commutatorSolSet (U * A * U⁻¹) (U * Y * U⁻¹) ↔
      X ∈ commutatorSolSet A Y := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hU1 : U⁻¹ * U = 1 := U.nonsing_inv_mul hdet
  have hcomm : (U * A * U⁻¹) * (U * X * U⁻¹) - (U * X * U⁻¹) * (U * A * U⁻¹) =
      U * (A * X - X * A) * U⁻¹ := by
    have h1 : (U * A * U⁻¹) * (U * X * U⁻¹) = U * (A * X) * U⁻¹ := by
      calc (U * A * U⁻¹) * (U * X * U⁻¹)
          = U * A * (U⁻¹ * U) * X * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (A * X) * U⁻¹ := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (U * X * U⁻¹) * (U * A * U⁻¹) = U * (X * A) * U⁻¹ := by
      calc (U * X * U⁻¹) * (U * A * U⁻¹)
          = U * X * (U⁻¹ * U) * A * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (X * A) * U⁻¹ := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  rw [mem_commutatorSolSet_iff, mem_commutatorSolSet_iff,
    show A * X * A = X * A * X ↔ (U * X * U⁻¹) ∈ ybmeSolSet (U * A * U⁻¹) from
      (conj_mem_ybmeSolSet_iff hU).symm,
    mem_ybmeSolSet_iff, hcomm]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  calc A * X - X * A
      = (U⁻¹ * U) * (A * X - X * A) * (U⁻¹ * U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = U⁻¹ * (U * (A * X - X * A) * U⁻¹) * U := by simp only [Matrix.mul_assoc]
    _ = U⁻¹ * (U * Y * U⁻¹) * U := by rw [h]
    _ = (U⁻¹ * U) * Y * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

end SimilarityInvariance

section Vectorization

/-- Column-stacking vectorization of a triple matrix product:
`(T * L * S).vec = (Sᵀ ⊗ₖ T) *ᵥ L.vec`. -/
theorem vec_mul_mul {l r p q R : Type*} [CommSemiring R] [Fintype r] [Fintype p]
    (T : Matrix l r R) (L : Matrix r p R) (S : Matrix p q R) :
    (T * L * S).vec = (Sᵀ ⊗ₖ T) *ᵥ L.vec := by
  rw [kronecker_mulVec_vec, transpose_transpose]

end Vectorization

section PenroseTheorem

section RingPenroseTwoSided

variable {l r p q R : Type*} [Ring R] [Fintype l] [Fintype r] [Fintype p] [Fintype q]

/-- The Penrose compatibility condition `S * S₁ * W * T₁ * T = W` is independent of the chosen
inner inverses `S₁` of `S` and `T₁` of `T`. -/
theorem isInnerInverse_mul_mul_mul_mul_eq_iff {S : Matrix l r R} {T : Matrix p q R}
    {S₁ S₂ : Matrix r l R} {T₁ T₂ : Matrix q p R}
    (hS₁ : IsInnerInverse S S₁) (hS₂ : IsInnerInverse S S₂)
    (hT₁ : IsInnerInverse T T₁) (hT₂ : IsInnerInverse T T₂) (W : Matrix l q R) :
    S * S₁ * W * T₁ * T = W ↔ S * S₂ * W * T₂ * T = W := by
  have hstep {A₁ A₂ : Matrix r l R} {B₁ B₂ : Matrix q p R}
      (hA : IsInnerInverse S A₂) (hB : IsInnerInverse T B₂)
      (h : S * A₁ * W * B₁ * T = W) : S * A₂ * W * B₂ * T = W :=
    calc S * A₂ * W * B₂ * T
        = S * A₂ * (S * A₁ * W * B₁ * T) * B₂ * T := by rw [h]
      _ = (S * A₂ * S) * A₁ * W * B₁ * (T * B₂ * T) := by simp only [Matrix.mul_assoc]
      _ = S * A₁ * W * B₁ * T := by rw [hA.mul_mul_eq_self, hB.mul_mul_eq_self]
      _ = W := h
  exact ⟨hstep hS₂ hT₂, hstep hS₁ hT₁⟩

/-- Given inner inverses `S₁` of `S` and `T₁` of `T`, the two-sided linear matrix equation
`S * L * T = W` is consistent if and only if `S * S₁ * W * T₁ * T = W`. -/
theorem isInnerInverse_exists_mul_mul_eq_iff {S : Matrix l r R} {T : Matrix p q R}
    {S₁ : Matrix r l R} {T₁ : Matrix q p R}
    (hS : IsInnerInverse S S₁) (hT : IsInnerInverse T T₁) (W : Matrix l q R) :
    (∃ L : Matrix r p R, S * L * T = W) ↔ S * S₁ * W * T₁ * T = W := by
  refine ⟨?_, fun hW ↦ ⟨S₁ * W * T₁, by simpa only [Matrix.mul_assoc] using hW⟩⟩
  rintro ⟨L, rfl⟩
  calc S * S₁ * (S * L * T) * T₁ * T
      = (S * S₁ * S) * L * (T * T₁ * T) := by simp only [Matrix.mul_assoc]
    _ = S * L * T := by rw [hS.mul_mul_eq_self, hT.mul_mul_eq_self]

/-- Under the Penrose consistency condition `S * S₁ * W * T₁ * T = W`, the solution set of
`S * L * T = W` is `S₁ * W * T₁ + Z - S₁ * S * Z * T * T₁` as `Z` ranges over `Matrix r p R`. -/
theorem isInnerInverse_mul_mul_eq_iff_exists {S : Matrix l r R} {T : Matrix p q R}
    {S₁ : Matrix r l R} {T₁ : Matrix q p R}
    (hS : IsInnerInverse S S₁) (hT : IsInnerInverse T T₁)
    {W : Matrix l q R} (hW : S * S₁ * W * T₁ * T = W) (L : Matrix r p R) :
    S * L * T = W ↔ ∃ Z : Matrix r p R, L = S₁ * W * T₁ + Z - S₁ * S * Z * T * T₁ := by
  refine ⟨fun hL ↦ ⟨L, ?_⟩, ?_⟩
  · have hsub : S₁ * W * T₁ - S₁ * S * L * T * T₁ = 0 := by
      rw [← hL]
      simp only [Matrix.mul_assoc, sub_self]
    calc L = 0 + L := (zero_add L).symm
      _ = (S₁ * W * T₁ - S₁ * S * L * T * T₁) + L := by rw [hsub]
      _ = S₁ * W * T₁ + L - S₁ * S * L * T * T₁ := by abel
  · rintro ⟨Z, rfl⟩
    have hW' : S * (S₁ * W * T₁) * T = W := by simpa only [Matrix.mul_assoc] using hW
    have hZ : S * (S₁ * S * Z * T * T₁) * T = S * Z * T := by
      calc S * (S₁ * S * Z * T * T₁) * T
          = (S * S₁ * S) * Z * (T * T₁ * T) := by simp only [Matrix.mul_assoc]
        _ = S * Z * T := by rw [hS.mul_mul_eq_self, hT.mul_mul_eq_self]
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, hW', hZ,
      add_sub_cancel_right]

end RingPenroseTwoSided

section RingPenroseLeft

variable {l r q R : Type*} [Ring R] [Fintype l] [Fintype r]

/-- Independence of the left compatibility condition `S * S₁ * W = W` from the choice of inner
inverse `S₁`. -/
theorem isInnerInverse_mul_left_compat_iff {S : Matrix l r R}
    {S₁ S₂ : Matrix r l R} (hS₁ : IsInnerInverse S S₁) (hS₂ : IsInnerInverse S S₂)
    (W : Matrix l q R) :
    S * S₁ * W = W ↔ S * S₂ * W = W := by
  have hstep {A₁ A₂ : Matrix r l R} (hA : IsInnerInverse S A₂) (h : S * A₁ * W = W) :
      S * A₂ * W = W :=
    calc S * A₂ * W = S * A₂ * (S * A₁ * W) := by rw [h]
      _ = (S * A₂ * S) * A₁ * W := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hA.mul_mul_eq_self, h]
  exact ⟨hstep hS₂, hstep hS₁⟩

/-- Consistency criterion for the left matrix equation `S * L = W`: `∃ L, S * L = W` if and only
if `S * S₁ * W = W`. -/
theorem isInnerInverse_exists_mul_left_eq_iff {S : Matrix l r R}
    {S₁ : Matrix r l R} (hS : IsInnerInverse S S₁) (W : Matrix l q R) :
    (∃ L : Matrix r q R, S * L = W) ↔ S * S₁ * W = W := by
  refine ⟨?_, fun hW ↦ ⟨S₁ * W, by simpa only [Matrix.mul_assoc] using hW⟩⟩
  rintro ⟨L, rfl⟩
  calc S * S₁ * (S * L) = (S * S₁ * S) * L := by simp only [Matrix.mul_assoc]
    _ = S * L := by rw [hS.mul_mul_eq_self]

/-- General solution to a consistent left matrix equation `S * L = W` using an inner inverse
`S₁` of `S`. -/
theorem isInnerInverse_mul_left_eq_iff_exists [DecidableEq r] {S : Matrix l r R}
    {S₁ : Matrix r l R} (hS : IsInnerInverse S S₁) {W : Matrix l q R}
    (hW : S * S₁ * W = W) (L : Matrix r q R) :
    S * L = W ↔ ∃ Z : Matrix r q R, L = S₁ * W + (1 - S₁ * S) * Z := by
  refine ⟨fun hL ↦ ⟨L, ?_⟩, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hL, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    have hZ : S * ((1 - S₁ * S) * Z) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hS.mul_mul_eq_self, sub_self]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hW, hZ, add_zero]

end RingPenroseLeft

section RingPenroseRight

variable {l p q R : Type*} [Ring R] [Fintype p] [Fintype q]

/-- Independence of the right compatibility condition `W * T₁ * T = W` from the choice of inner
inverse `T₁`. -/
theorem isInnerInverse_mul_right_compat_iff {T : Matrix p q R}
    {T₁ T₂ : Matrix q p R} (hT₁ : IsInnerInverse T T₁) (hT₂ : IsInnerInverse T T₂)
    (W : Matrix l q R) :
    W * T₁ * T = W ↔ W * T₂ * T = W := by
  have hstep {B₁ B₂ : Matrix q p R} (hB : IsInnerInverse T B₂) (h : W * B₁ * T = W) :
      W * B₂ * T = W :=
    calc W * B₂ * T = (W * B₁ * T) * B₂ * T := by rw [h]
      _ = W * B₁ * (T * B₂ * T) := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hB.mul_mul_eq_self, h]
  exact ⟨hstep hT₂, hstep hT₁⟩

/-- Consistency criterion for the right matrix equation `L * T = W`: `∃ L, L * T = W` if and only
if `W * T₁ * T = W`. -/
theorem isInnerInverse_exists_mul_right_eq_iff {T : Matrix p q R}
    {T₁ : Matrix q p R} (hT : IsInnerInverse T T₁) (W : Matrix l q R) :
    (∃ L : Matrix l p R, L * T = W) ↔ W * T₁ * T = W := by
  refine ⟨?_, fun hW ↦ ⟨W * T₁, hW⟩⟩
  rintro ⟨L, rfl⟩
  rw [Matrix.mul_assoc L T T₁, Matrix.mul_assoc, hT.mul_mul_eq_self]

/-- General solution to a consistent right matrix equation `L * T = W` using an inner inverse
`T₁` of `T`. -/
theorem isInnerInverse_mul_right_eq_iff_exists [DecidableEq p] {T : Matrix p q R}
    {T₁ : Matrix q p R} (hT : IsInnerInverse T T₁) {W : Matrix l q R}
    (hW : W * T₁ * T = W) (L : Matrix l p R) :
    L * T = W ↔ ∃ Z : Matrix l p R, L = W * T₁ + Z * (1 - T * T₁) := by
  refine ⟨fun hL ↦ ⟨L, ?_⟩, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    have hZ : Z * (1 - T * T₁) * T = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc T T₁ T, hT.mul_mul_eq_self, sub_self]
    rw [Matrix.add_mul, hW, hZ, add_zero]

end RingPenroseRight

section StarOrderedPenroseTwoSided

variable {l r p q R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype r] [Fintype p] [Fintype q]

/-- **Penrose's consistency theorem** over a star-ordered field (such as `ℂ`): `S * L * T = W` is
consistent if and only if `S * S₁ * W * T₁ * T = W` for some inner inverses `S₁` of `S` and `T₁`
of `T`. -/
theorem exists_mul_mul_eq_iff_exists_isInnerInverse
    (S : Matrix l r R) (T : Matrix p q R) (W : Matrix l q R) :
    (∃ L : Matrix r p R, S * L * T = W) ↔
      ∃ S₁ : Matrix r l R, ∃ T₁ : Matrix q p R,
        IsInnerInverse S S₁ ∧ IsInnerInverse T T₁ ∧ S * S₁ * W * T₁ * T = W := by
  refine ⟨fun h ↦ ⟨S.pinv, T.pinv, (isReflexiveInverse_pinv S).isInnerInverse,
    (isReflexiveInverse_pinv T).isInnerInverse, ?_⟩, ?_⟩
  · exact (isInnerInverse_exists_mul_mul_eq_iff
      (isReflexiveInverse_pinv S).isInnerInverse
      (isReflexiveInverse_pinv T).isInnerInverse W).mp h
  · rintro ⟨S₁, T₁, hS₁, hT₁, hW⟩
    exact (isInnerInverse_exists_mul_mul_eq_iff hS₁ hT₁ W).mpr hW

/-- Moore–Penrose specialization of Penrose's consistency theorem: `S * L * T = W` is consistent
if and only if `S * S.pinv * W * T.pinv * T = W`. -/
theorem exists_mul_mul_eq_iff_pinv
    (S : Matrix l r R) (T : Matrix p q R) (W : Matrix l q R) :
    (∃ L : Matrix r p R, S * L * T = W) ↔ S * S.pinv * W * T.pinv * T = W :=
  isInnerInverse_exists_mul_mul_eq_iff
    (isReflexiveInverse_pinv S).isInnerInverse
    (isReflexiveInverse_pinv T).isInnerInverse W

/-- Universal inner-inverse form of Penrose's consistency theorem over a star-ordered field:
`S * L * T = W` is consistent if and only if `S * S₁ * W * T₁ * T = W` for all inner inverses
`S₁` of `S` and `T₁` of `T`. -/
theorem exists_mul_mul_eq_iff_forall_isInnerInverse
    (S : Matrix l r R) (T : Matrix p q R) (W : Matrix l q R) :
    (∃ L : Matrix r p R, S * L * T = W) ↔
      ∀ S₁ : Matrix r l R, ∀ T₁ : Matrix q p R,
        IsInnerInverse S S₁ → IsInnerInverse T T₁ → S * S₁ * W * T₁ * T = W :=
  ⟨fun h S₁ T₁ hS₁ hT₁ ↦
      (isInnerInverse_exists_mul_mul_eq_iff (S₁ := S₁) (T₁ := T₁) hS₁ hT₁ W).mp h,
    fun h ↦ (isInnerInverse_exists_mul_mul_eq_iff
      (isReflexiveInverse_pinv S).isInnerInverse
      (isReflexiveInverse_pinv T).isInnerInverse W).mpr
      (h S.pinv T.pinv (isReflexiveInverse_pinv S).isInnerInverse
        (isReflexiveInverse_pinv T).isInnerInverse)⟩

end StarOrderedPenroseTwoSided

section StarOrderedPenroseOneSided

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Moore–Penrose specialization for `S * L = W`: consistent if and only if `S * S.pinv * W = W`.
-/
theorem exists_mul_left_eq_iff_pinv {l r q : Type*} [Fintype l] [Fintype r]
    (S : Matrix l r R) (W : Matrix l q R) :
    (∃ L : Matrix r q R, S * L = W) ↔ S * S.pinv * W = W :=
  isInnerInverse_exists_mul_left_eq_iff (isReflexiveInverse_pinv S).isInnerInverse W

/-- Moore–Penrose specialization for `L * T = W`: consistent if and only if `W * T.pinv * T = W`.
-/
theorem exists_mul_right_eq_iff_pinv {l p q : Type*} [Fintype p] [Fintype q]
    (T : Matrix p q R) (W : Matrix l q R) :
    (∃ L : Matrix l p R, L * T = W) ↔ W * T.pinv * T = W :=
  isInnerInverse_exists_mul_right_eq_iff (isReflexiveInverse_pinv T).isInnerInverse W

end StarOrderedPenroseOneSided

end PenroseTheorem

section JordanTwo

/-- The `2 × 2` superdiagonal shift matrix `J₂(0)` satisfies `J₂(0) ^ 2 = 0`. -/
theorem superdiagonalShift_two_sq {R : Type*} [Semiring R] :
    (TauCeti.superdiagonalShift (A := R) 2) ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, TauCeti.superdiagonalShift_apply]

/-- Product `J₂(0) * J₂(0)ᵀ` equals the `(0, 0)` matrix unit on `Fin 2`. -/
theorem superdiagonalShift_two_mul_transpose {R : Type*} [Semiring R] :
    (TauCeti.superdiagonalShift (A := R) 2) * (TauCeti.superdiagonalShift (A := R) 2)ᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : R) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply]

/-- Product `J₂(0)ᵀ * J₂(0)` equals the `(1, 1)` matrix unit on `Fin 2`. -/
theorem transpose_mul_superdiagonalShift_two {R : Type*} [Semiring R] :
    (TauCeti.superdiagonalShift (A := R) 2)ᵀ * (TauCeti.superdiagonalShift (A := R) 2) =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : R) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, TauCeti.superdiagonalShift_apply]

/-- For `J₂(0)`, the two projections add up to the identity:
`J₂(0) * J₂(0)ᵀ + J₂(0)ᵀ * J₂(0) = 1`. -/
theorem superdiagonalShift_two_mul_transpose_add_transpose_mul_self {R : Type*} [Semiring R] :
    (TauCeti.superdiagonalShift (A := R) 2) * (TauCeti.superdiagonalShift (A := R) 2)ᵀ +
        (TauCeti.superdiagonalShift (A := R) 2)ᵀ * (TauCeti.superdiagonalShift (A := R) 2) = 1 := by
  rw [superdiagonalShift_two_mul_transpose, transpose_mul_superdiagonalShift_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Moore–Penrose pseudoinverse of `J₂(0) = TauCeti.superdiagonalShift 2` is its transpose
`J₂(0)ᵀ`. -/
@[scoped simp, scoped grind =]
theorem pinv_superdiagonalShift_two {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    (TauCeti.superdiagonalShift (A := R) 2).pinv = (TauCeti.superdiagonalShift (A := R) 2)ᵀ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply]
  · rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply]
  · rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, TauCeti.superdiagonalShift_apply]

end JordanTwo

section KroneckerProperties

/-- Over a star-ordered field, the Moore–Penrose pseudoinverse distributes over the Kronecker
product: `(S ⊗ₖ T).pinv = S.pinv ⊗ₖ T.pinv`. -/
@[scoped simp, scoped grind =]
theorem pinv_kronecker {l r p q R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype l] [Fintype r] [Fintype p] [Fintype q]
    (S : Matrix l r R) (T : Matrix p q R) :
    (S ⊗ₖ T).pinv = S.pinv ⊗ₖ T.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_pinv_mul_self, mul_pinv_mul_self]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]
  · rw [← mul_kronecker_mul]
    exact (isHermitian_mul_pinv S).kronecker (isHermitian_mul_pinv T)
  · rw [← mul_kronecker_mul]
    exact (isHermitian_pinv_mul S).kronecker (isHermitian_pinv_mul T)

/-- Combined Kronecker product identities (bilinearity, mixed-product property, and Moore–Penrose
pseudoinverse distributivity) over a star-ordered field. -/
theorem kronecker_properties {l r p q m n R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype l] [Fintype r] [Fintype p] [Fintype q] :
    (∀ (S : Matrix l r R) (T C : Matrix p q R), S ⊗ₖ (T + C) = S ⊗ₖ T + S ⊗ₖ C) ∧
      (∀ (T C : Matrix l r R) (S : Matrix p q R), (T + C) ⊗ₖ S = T ⊗ₖ S + C ⊗ₖ S) ∧
      (∀ (S : Matrix l r R) (T : Matrix p q R) (C : Matrix r m R) (D : Matrix q n R),
        (S ⊗ₖ T) * (C ⊗ₖ D) = (S * C) ⊗ₖ (T * D)) ∧
      (∀ (S : Matrix l r R) (T : Matrix p q R), (S ⊗ₖ T).pinv = S.pinv ⊗ₖ T.pinv) :=
  ⟨fun S T C ↦ kronecker_add S T C,
   fun T C S ↦ add_kronecker T C S,
   fun S T C D ↦ (mul_kronecker_mul S C T D).symm,
   fun S T ↦ pinv_kronecker S T⟩

end KroneckerProperties

end Papers.arxiv_2607_09720
