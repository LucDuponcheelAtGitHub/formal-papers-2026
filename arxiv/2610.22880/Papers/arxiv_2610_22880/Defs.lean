module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Thi Ngan Nguyen, "Solving
   the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
   diagonalization via congruence", arXiv:2610.22880, https://arxiv.org/abs/2610.22880. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PencilMinEigenvalue
public import PaperLib.Analysis.Matrix.PsdSimultaneousCongruence
public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.Analysis.Matrix.Order

/-!
# Definitions for Tikhonov Regularization of the Total Least Squares Problem

Core objective functions, reduced block formats, bordered matrix pencils, and attainment
predicates for *Solving the Tikhonov Regularization of the Total Least Squares Problem by matrix
simultaneous diagonalization via congruence* (`arXiv:2610.22880`).

## Main declarations

- `Papers.arxiv_2610_22880.IsTrlsConstrainedFeasible`,
  `Papers.arxiv_2610_22880.trlsConstrainedObj`: constrained total least squares with Tikhonov
  regularization (Eq. (1), Section 1).
- `Papers.arxiv_2610_22880.trlsFractionalObj`: unconstrained fractional Tikhonov-regularized
  total least squares objective (Eq. (2)).
- `Papers.arxiv_2610_22880.genTrlsObj`: generalized fractional-plus-quadratic objective `(P)`.
- `Papers.arxiv_2610_22880.format1Obj`, `Papers.arxiv_2610_22880.format3Obj`,
  `Papers.arxiv_2610_22880.format2Obj`: the three canonical simultaneous-congruence reduced
  objectives (Eq. (20), Eq. (21), Eq. (22)).
- `Papers.arxiv_2610_22880.format2ZeroSlice`, `Papers.arxiv_2610_22880.hbarMat`,
  `Papers.arxiv_2610_22880.mbarMat`, `Papers.arxiv_2610_22880.hhatMat`,
  `Papers.arxiv_2610_22880.mhatMat`: zero-slice fractional quotient and bordered matrix pencils
  $(\bar{H}, \bar{M})$ and $(\hat{H}, \hat{M})$.
- `Papers.arxiv_2610_22880.probOptVal`, `Papers.arxiv_2610_22880.IsProbAttained`: global
  infimum and attainment predicates.

## Source correspondence

Corresponds to `13-03-26.tex`:
- Section 1: constrained `(TRTLS)`, Eq. (2), and general problem `(P)`.
- Section 2: reduced problems Eq. (20), Eq. (21), and Eq. (22).
- Section 3: bordered pencils $(\bar{H}, \bar{M})$ and $(\hat{H}, \hat{M})$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 notes on
Lemma 4 (`13-03-26.tex:585`) and Theorem 4 (`13-03-26.tex:619`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2610_22880

section Objectives

/-- Feasibility condition `(A + ΔA) *ᵥ x = b + Δb` for the constrained total least squares
problem with Tikhonov regularization. -/
def IsTrlsConstrainedFeasible {m n : Type*} [Fintype n] (A ΔA : Matrix m n ℝ) (b Δb : m → ℝ)
    (x : n → ℝ) : Prop :=
  (A + ΔA) *ᵥ x = b + Δb

/-- Definitional expansion of `IsTrlsConstrainedFeasible`. -/
theorem isTrlsConstrainedFeasible_def {m n : Type*} [Fintype n] (A ΔA : Matrix m n ℝ)
    (b Δb : m → ℝ) (x : n → ℝ) :
    IsTrlsConstrainedFeasible A ΔA b Δb x = ((A + ΔA) *ᵥ x = b + Δb) := by
  unfold IsTrlsConstrainedFeasible; rfl

@[simp, grind =]
theorem isTrlsConstrainedFeasible_iff {m n : Type*} [Fintype n] (A ΔA : Matrix m n ℝ)
    (b Δb : m → ℝ) (x : n → ℝ) :
    IsTrlsConstrainedFeasible A ΔA b Δb x ↔ (A + ΔA) *ᵥ x = b + Δb := by
  unfold IsTrlsConstrainedFeasible; rfl

/-- Objective function `‖ΔA‖_F² + ‖Δb‖² + ρ ‖L x‖²` of the constrained Tikhonov-regularized
total least squares problem `(TRTLS)`. -/
def trlsConstrainedObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) (ΔA : Matrix m n ℝ) (Δb : m → ℝ) : ℝ :=
  (∑ i : m, ∑ j : n, (ΔA i j) ^ 2) + (Δb ⬝ᵥ Δb) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x))

/-- Definitional expansion of `trlsConstrainedObj`. -/
theorem trlsConstrainedObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) (ΔA : Matrix m n ℝ) (Δb : m → ℝ) :
    trlsConstrainedObj L ρ x ΔA Δb =
      (∑ i : m, ∑ j : n, (ΔA i j) ^ 2) + (Δb ⬝ᵥ Δb) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) := by
  unfold trlsConstrainedObj; rfl

/-- Unconstrained fractional objective `‖A x - b‖² / (‖x‖² + 1) + ρ ‖L x‖²` of `(TRTLS)`. -/
def trlsFractionalObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) : ℝ :=
  ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x))

/-- Definitional expansion of `trlsFractionalObj`. -/
theorem trlsFractionalObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) :
    trlsFractionalObj A b L ρ x =
      ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / (x ⬝ᵥ x + 1) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) := by
  unfold trlsFractionalObj; rfl

/-- Generalized problem `(P)` objective
`(xᵀ W x - 2 aᵀ x + α) / (‖x‖² + 1) + xᵀ B x`. -/
def genTrlsObj {n : Type*} [Fintype n] (W B : Matrix n n ℝ) (a : n → ℝ) (α : ℝ) (x : n → ℝ) : ℝ :=
  (x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α) / (x ⬝ᵥ x + 1) + x ⬝ᵥ B *ᵥ x

/-- Definitional expansion of `genTrlsObj`. -/
theorem genTrlsObj_def {n : Type*} [Fintype n] (W B : Matrix n n ℝ) (a : n → ℝ) (α : ℝ)
    (x : n → ℝ) :
    genTrlsObj W B a α x =
      (x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α) / (x ⬝ᵥ x + 1) + x ⬝ᵥ B *ᵥ x := by
  unfold genTrlsObj; rfl

/-- First reduced objective format Eq. (20) where `v ∈ ℝ^r` is absent from the
numerator. -/
def format1Obj {k r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (p : Fin k → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ) (u : Fin k → ℝ) (v : Fin r → ℝ) : ℝ :=
  (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α) / ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) +
    u ⬝ᵥ D₁ *ᵥ u

/-- Definitional expansion of `format1Obj`. -/
theorem format1Obj_def {k r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (p : Fin k → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ) (u : Fin k → ℝ) (v : Fin r → ℝ) :
    format1Obj A₁ D₁ p α M u v =
      (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α) / ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) +
        u ⬝ᵥ D₁ *ᵥ u := by
  unfold format1Obj; rfl

/-- Second reduced objective format Eq. (21) with three coordinate blocks
`u ∈ ℝ^k`, `v ∈ ℝ^s`, and `ω ∈ ℝ^r` (`r = n - k - s > 0`). -/
def format3Obj {k s r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
    (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
    (u : Fin k → ℝ) (v : Fin s → ℝ) (ω : Fin r → ℝ) : ℝ :=
  (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
      ((Sum.elim u (Sum.elim v ω)) ⬝ᵥ M *ᵥ (Sum.elim u (Sum.elim v ω)) + 1) +
    u ⬝ᵥ D₁ *ᵥ u

/-- Definitional expansion of `format3Obj`. -/
theorem format3Obj_def {k s r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (W₃ : Matrix (Fin s) (Fin s) ℝ) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
    (u : Fin k → ℝ) (v : Fin s → ℝ) (ω : Fin r → ℝ) :
    format3Obj A₁ D₁ W₃ p q α M u v ω =
      (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
          ((Sum.elim u (Sum.elim v ω)) ⬝ᵥ M *ᵥ (Sum.elim u (Sum.elim v ω)) + 1) +
        u ⬝ᵥ D₁ *ᵥ u := by
  unfold format3Obj; rfl

/-- Third reduced objective format Eq. (22) with two blocks `u ∈ ℝ^k` and `v ∈ ℝ^s`
(`s = n - k > 0`). -/
def format2Obj {k s : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
    (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ) (u : Fin k → ℝ) (v : Fin s → ℝ) : ℝ :=
  (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
      ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) +
    u ⬝ᵥ D₁ *ᵥ u

/-- Definitional expansion of `format2Obj`. -/
theorem format2Obj_def {k s : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
    (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ) (u : Fin k → ℝ) (v : Fin s → ℝ) :
    format2Obj A₁ D₁ W₃ p q α M u v =
      (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
          ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) +
        u ⬝ᵥ D₁ *ᵥ u := by
  unfold format2Obj; rfl

/-- Zero-`u` fractional slice `(vᵀ W₃ v - 2 qᵀ v + α) / (vᵀ M₃ v + 1)` of Eq. (22). -/
def format2ZeroSlice {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M₃ : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) : ℝ :=
  (v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) / (v ⬝ᵥ M₃ *ᵥ v + 1)

/-- Definitional expansion of `format2ZeroSlice`. -/
theorem format2ZeroSlice_def {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M₃ : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) :
    format2ZeroSlice W₃ q α M₃ v =
      (v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) / (v ⬝ᵥ M₃ *ᵥ v + 1) := by
  unfold format2ZeroSlice; rfl

/-- Bordered numerator matrix `\bar{H} = [[W₃, -q], [-qᵀ, α]]` on `Fin s ⊕ Unit`. -/
def hbarMat {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ) (α : ℝ) :
    Matrix (Fin s ⊕ Unit) (Fin s ⊕ Unit) ℝ :=
  Matrix.blockBorder W₃ (-q) α

/-- Definitional expansion of `hbarMat`. -/
theorem hbarMat_def {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ) (α : ℝ) :
    hbarMat W₃ q α = Matrix.blockBorder W₃ (-q) α := by
  unfold hbarMat; rfl

/-- Bordered denominator matrix `\bar{M} = [[M₃, 0], [0, 1]]` on `Fin s ⊕ Unit`. -/
def mbarMat {s : ℕ} (M₃ : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin s ⊕ Unit) (Fin s ⊕ Unit) ℝ :=
  Matrix.blockBorder M₃ 0 1

/-- Definitional expansion of `mbarMat`. -/
theorem mbarMat_def {s : ℕ} (M₃ : Matrix (Fin s) (Fin s) ℝ) :
    mbarMat M₃ = Matrix.blockBorder M₃ 0 1 := by
  unfold mbarMat; rfl

/-- Full bordered numerator matrix `\hat{H} = [[A₁, 0, -p], [0, W₃, -q], [-pᵀ, -qᵀ, α]]`
on `(Fin k ⊕ Fin s) ⊕ Unit`. -/
def hhatMat {k s : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
    (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ) :
    Matrix ((Fin k ⊕ Fin s) ⊕ Unit) ((Fin k ⊕ Fin s) ⊕ Unit) ℝ :=
  Matrix.blockBorder (Matrix.fromBlocks A₁ 0 0 W₃) (-(Sum.elim p q)) α

/-- Definitional expansion of `hhatMat`. -/
theorem hhatMat_def {k s : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
    (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ) :
    hhatMat A₁ W₃ p q α = Matrix.blockBorder (Matrix.fromBlocks A₁ 0 0 W₃) (-(Sum.elim p q)) α := by
  unfold hhatMat; rfl

/-- Full bordered denominator matrix `\hat{M} = [[M, 0], [0, 1]]` on `(Fin k ⊕ Fin s) ⊕ Unit`. -/
def mhatMat {k s : ℕ} (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ) :
    Matrix ((Fin k ⊕ Fin s) ⊕ Unit) ((Fin k ⊕ Fin s) ⊕ Unit) ℝ :=
  Matrix.blockBorder M 0 1

/-- Definitional expansion of `mhatMat`. -/
theorem mhatMat_def {k s : ℕ} (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ) :
    mhatMat M = Matrix.blockBorder M 0 1 := by
  unfold mhatMat; rfl

/-- Global infimum `sInf (Set.range f)` of a real-valued objective function. -/
def probOptVal {X : Type*} (f : X → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Definitional expansion of `probOptVal`. -/
theorem probOptVal_def {X : Type*} (f : X → ℝ) :
    probOptVal f = sInf (Set.range f) := by
  unfold probOptVal; rfl

/-- Global attainment predicate `∃ x, IsMinOn f Set.univ x` for a real-valued objective. -/
def IsProbAttained {X : Type*} (f : X → ℝ) : Prop :=
  ∃ x : X, IsMinOn f Set.univ x

/-- Definitional expansion of `IsProbAttained`. -/
theorem isProbAttained_def {X : Type*} (f : X → ℝ) :
    IsProbAttained f = (∃ x : X, IsMinOn f Set.univ x) := by
  unfold IsProbAttained; rfl

@[simp, grind =]
theorem isProbAttained_iff {X : Type*} (f : X → ℝ) :
    IsProbAttained f ↔ ∃ x : X, IsMinOn f Set.univ x := by
  unfold IsProbAttained; rfl

end Objectives

section BasicLemmas

/-- If `M : Matrix n n ℝ` is positive semidefinite, then `0 < v ⬝ᵥ M *ᵥ v + 1` for every `v`. -/
theorem posSemidef_quad_add_one_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (v : n → ℝ) : 0 < v ⬝ᵥ M *ᵥ v + 1 := by
  have hnn : 0 ≤ v ⬝ᵥ M *ᵥ v := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
  linarith

/-- For any vector `x : n → ℝ`, `0 < x ⬝ᵥ x + 1`. -/
theorem dotProduct_self_add_one_pos {n : Type*} [Fintype n] (x : n → ℝ) :
    0 < x ⬝ᵥ x + 1 := by
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  linarith

/-- Evaluating `format1Obj` at `(0, v)` simplifies to
`α / ((Sum.elim 0 v) ⬝ᵥ M *ᵥ (Sum.elim 0 v) + 1)`. -/
@[simp]
theorem format1Obj_zero_left {k r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ) (p : Fin k → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ) (v : Fin r → ℝ) :
    format1Obj A₁ D₁ p α M 0 v =
      α / ((Sum.elim (0 : Fin k → ℝ) v) ⬝ᵥ M *ᵥ (Sum.elim 0 v) + 1) := by
  simp [format1Obj_def]

/-- Evaluating `format3Obj` at `(0, v, ω)` matches `format2ZeroSlice` with the `(u, v)`-block
of `M`. -/
theorem format3Obj_zero_left {k s r : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (W₃ : Matrix (Fin s) (Fin s) ℝ) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
    (v : Fin s → ℝ) (ω : Fin r → ℝ) :
    format3Obj A₁ D₁ W₃ p q α M 0 v ω =
      (v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
        ((Sum.elim (0 : Fin k → ℝ) (Sum.elim v ω)) ⬝ᵥ M *ᵥ
          (Sum.elim 0 (Sum.elim v ω)) + 1) := by
  simp [format3Obj_def]

/-- Evaluating `format2Obj` at `(0, v)` equals `format2ZeroSlice` on the bottom-right block
`M.submatrix Sum.inr Sum.inr`. -/
theorem format2Obj_zero_left {k s : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (W₃ : Matrix (Fin s) (Fin s) ℝ) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ) (v : Fin s → ℝ) :
    format2Obj A₁ D₁ W₃ p q α M 0 v =
      format2ZeroSlice W₃ q α (M.submatrix Sum.inr Sum.inr) v := by
  rw [format2Obj_def, format2ZeroSlice_def]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, zero_add, add_zero]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply]

/-- When `M.PosSemidef` and `0 ≤ num` everywhere, `probOptVal` is bounded below by `0`. -/
theorem zero_le_probOptVal {X : Type*} [Nonempty X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ probOptVal f := by
  rw [probOptVal_def]
  refine le_csInf (Set.range_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  exact hf x

/-- If `IsMinOn f Set.univ x₀`, then `probOptVal f = f x₀`. -/
theorem probOptVal_eq_of_isMinOn {X : Type*} {f : X → ℝ} {x₀ : X} (hx₀ : IsMinOn f Set.univ x₀) :
    probOptVal f = f x₀ := by
  have : Nonempty X := ⟨x₀⟩
  rw [probOptVal_def]
  refine le_antisymm (csInf_le ⟨f x₀, ?_⟩ ⟨x₀, rfl⟩) (le_csInf (Set.range_nonempty f) ?_)
  · rintro _ ⟨x, rfl⟩
    exact hx₀ (Set.mem_univ x)
  · rintro _ ⟨x, rfl⟩
    exact hx₀ (Set.mem_univ x)

end BasicLemmas

end Papers.arxiv_2610_22880
