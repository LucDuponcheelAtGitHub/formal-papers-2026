module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Díaz, Esmeralda Mainar, "Total
   Positivity of Analytic Bases through Symmetric Functions", arXiv:2601.19998v1,
   https://arxiv.org/abs/2601.19998v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Symmetric Functions, Collocation Matrices, Schur Polynomials, and Wronskians

Core definitions and foundational API for the formalization of Díaz and Mainar,
*Total Positivity of Analytic Bases through Symmetric Functions* (`arXiv:2601.19998`), under
standard Lean axioms.

## Main declarations

* Multivariate symmetries: `IsSymmetricFn`, `IsAlternatingFn`, algebraic closure properties, and
  factorization of alternating functions via `vandermondeDet`.
* Collocation matrices & total positivity: `collocationMatrix`, `IsTPSystemOn`, `IsSTPSystemOn`,
  and alternating symmetry of collocation minors.
* Gasca–Peña initial minors: `initialRowEmb`, `initialColEmb`, `initialNodes`, `leadingNodes`,
  `initialMinor`, and `initialTransposeMinor`.
* Vandermonde determinants & Schur evaluations: `vandermondeDet`, `fallingVandermondeDet`,
  `PartitionsBounded`, `schurEval`, positivity / vanishing / homogeneity properties, and Jacobi's
  bialternant formulas in both falling-power and rising-power forms.
* Partition minors, normalizing factorials & infinite Wronskian: `partitionColEmb`,
  `partitionFinColEmb`, `infinitePartitionMinor`, `finitePartitionMinor`,
  `partitionFactorialProd`, `infiniteWronskianAt`, and `infiniteWronskian`.

## Source correspondence

* Section 1 (`\label{Aminors}`): `initialRowEmb`, `initialColEmb`, `initialMinor`,
  `initialTransposeMinor`.
* Section 2 (`\label{eq:ColMF}`): `IsSymmetricFn`, `IsAlternatingFn`, `collocationMatrix`,
  `IsTPSystemOn`, `IsSTPSystemOn`, `det_submatrix_collocation_isAlternatingFn`.
* Section 2 (`\label{eq:partition}`–`\label{schurdef}`):
  `PartitionsBounded`, `finitePartitionMinor`, `fallingVandermondeDet`, `vandermondeDet`,
  `schurEval`, `schurEval_pos_of_pos`, `schurEval_eq_zero_of_lt_colLen`, `schurEval_smul`,
  `det_fallingExp_eq_schurEval_mul_fallingVandermondeDet`.
* Section 3 (`\label{eq:gij}`, `\label{extendedW}`, `\label{eq:CLambda}`):
  `isAlternatingFn_iff_exists_isSymmetricFn_mul`, `infiniteWronskianAt`, `infiniteWronskian`,
  `infinitePartitionMinor`, `partitionFactorialProd`.

## Formalization notes

* Equation `\label{eq:V}` defines $V(x_1, \dots, x_n) := \det(x_j^{n-i})_{i,j=1}^n$
  (`fallingVandermondeDet`), which equals $(-1)^{n(n-1)/2} \prod_{i < j} (x_j - x_i)$
  (`fallingVandermondeDet_eq`) and is negative at $n = 2$ for $x_1 < x_2$
  (`fallingVandermondeDet_fin_two_example`), whereas Sections 3–4 use the rising-power Vandermonde
  $\prod_{i < j} (x_j - x_i)$ (`vandermondeDet`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2601_19998

/-! ### 1. Symmetric and alternating multivariate functions -/

section MultivariateSymmetry

/-- A multivariate function `f : (Fin n → α) → β` is **symmetric** if permuting its `n`
arguments leaves every value unchanged. -/
def IsSymmetricFn {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = f x

/-- Definitional unfolding of `IsSymmetricFn`. -/
theorem isSymmetricFn_def {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) :
    IsSymmetricFn f ↔ ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = f x :=
  Iff.rfl

/-- Characterization of `IsSymmetricFn` via permutation invariance. -/
@[simp, grind =]
theorem isSymmetricFn_iff {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) :
    IsSymmetricFn f ↔ ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = f x :=
  Iff.rfl

/-- Applying a symmetric function to a permuted tuple yields the original value. -/
theorem IsSymmetricFn.apply_comp {n : ℕ} {α β : Type*} {f : (Fin n → α) → β}
    (hf : IsSymmetricFn f) (σ : Equiv.Perm (Fin n)) (x : Fin n → α) : f (x ∘ σ) = f x :=
  hf σ x

/-- Every constant multivariate function is symmetric. -/
theorem isSymmetricFn_const {n : ℕ} {α β : Type*} (c : β) :
    IsSymmetricFn (fun _ : Fin n → α ↦ c) :=
  fun _ _ ↦ rfl

/-- Postcomposing a symmetric function with any map preserves symmetry. -/
theorem IsSymmetricFn.comp {n : ℕ} {α β γ : Type*} {f : (Fin n → α) → β}
    (hf : IsSymmetricFn f) (g : β → γ) : IsSymmetricFn (fun x ↦ g (f x)) :=
  fun σ x ↦ congrArg g (hf σ x)

/-- The sum of two symmetric functions is symmetric. -/
theorem IsSymmetricFn.add {n : ℕ} {α β : Type*} [Add β] {f g : (Fin n → α) → β}
    (hf : IsSymmetricFn f) (hg : IsSymmetricFn g) : IsSymmetricFn (fun x ↦ f x + g x) :=
  fun σ x ↦ by dsimp only; rw [hf σ x, hg σ x]

/-- The negation of a symmetric function is symmetric. -/
theorem IsSymmetricFn.neg {n : ℕ} {α β : Type*} [Neg β] {f : (Fin n → α) → β}
    (hf : IsSymmetricFn f) : IsSymmetricFn (fun x ↦ -f x) :=
  fun σ x ↦ by dsimp only; rw [hf σ x]

/-- The difference of two symmetric functions is symmetric. -/
theorem IsSymmetricFn.sub {n : ℕ} {α β : Type*} [Sub β] {f g : (Fin n → α) → β}
    (hf : IsSymmetricFn f) (hg : IsSymmetricFn g) : IsSymmetricFn (fun x ↦ f x - g x) :=
  fun σ x ↦ by dsimp only; rw [hf σ x, hg σ x]

/-- The product of two symmetric functions is symmetric. -/
theorem IsSymmetricFn.mul {n : ℕ} {α β : Type*} [Mul β] {f g : (Fin n → α) → β}
    (hf : IsSymmetricFn f) (hg : IsSymmetricFn g) : IsSymmetricFn (fun x ↦ f x * g x) :=
  fun σ x ↦ by dsimp only; rw [hf σ x, hg σ x]

/-- Scalar multiplication preserves `IsSymmetricFn`. -/
theorem IsSymmetricFn.smul {n : ℕ} {α R β : Type*} [SMul R β] {f : (Fin n → α) → β}
    (c : R) (hf : IsSymmetricFn f) : IsSymmetricFn (fun x ↦ c • f x) :=
  fun σ x ↦ by dsimp only; rw [hf σ x]

/-- Evaluating a symmetric multivariate polynomial produces a symmetric function. -/
theorem isSymmetricFn_eval_of_isSymmetric {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p.IsSymmetric) :
    IsSymmetricFn (fun x : Fin n → R ↦ MvPolynomial.eval x p) := by
  intro σ x
  dsimp only
  conv_rhs => rw [← hp σ, MvPolynomial.eval_rename]

/-- A multivariate function `f : (Fin n → α) → R` valued in a commutative ring `R` is
**alternating** if permuting its `n` arguments by `σ` multiplies the value by `Equiv.Perm.sign σ`.
-/
def IsAlternatingFn {n : ℕ} {α R : Type*} [CommRing R] (f : (Fin n → α) → R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • f x

/-- Definitional unfolding of `IsAlternatingFn`. -/
theorem isAlternatingFn_def {n : ℕ} {α R : Type*} [CommRing R] (f : (Fin n → α) → R) :
    IsAlternatingFn f ↔
      ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • f x :=
  Iff.rfl

/-- Characterization of `IsAlternatingFn` via integer-sign scaling. -/
@[simp, grind =]
theorem isAlternatingFn_iff {n : ℕ} {α R : Type*} [CommRing R] (f : (Fin n → α) → R) :
    IsAlternatingFn f ↔
      ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • f x :=
  Iff.rfl

/-- Characterization of `IsAlternatingFn` using ring multiplication by the cast sign. -/
theorem isAlternatingFn_iff_mul {n : ℕ} {α R : Type*} [CommRing R] (f : (Fin n → α) → R) :
    IsAlternatingFn f ↔
      ∀ σ : Equiv.Perm (Fin n), ∀ x : Fin n → α, f (x ∘ σ) = (Equiv.Perm.sign σ : R) * f x := by
  simp [isAlternatingFn_def, zsmul_eq_mul]

/-- Applying an alternating function to a permuted tuple yields the signed value. -/
theorem IsAlternatingFn.apply_comp {n : ℕ} {α R : Type*} [CommRing R] {f : (Fin n → α) → R}
    (hf : IsAlternatingFn f) (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    f (x ∘ σ) = (Equiv.Perm.sign σ : R) * f x :=
  (isAlternatingFn_iff_mul f).mp hf σ x

/-- The zero function is alternating. -/
theorem isAlternatingFn_zero {n : ℕ} {α R : Type*} [CommRing R] :
    IsAlternatingFn (fun _ : Fin n → α ↦ (0 : R)) :=
  fun _ _ ↦ by simp

/-- The sum of two alternating functions is alternating. -/
theorem IsAlternatingFn.add {n : ℕ} {α R : Type*} [CommRing R] {f g : (Fin n → α) → R}
    (hf : IsAlternatingFn f) (hg : IsAlternatingFn g) :
    IsAlternatingFn (fun x ↦ f x + g x) :=
  fun σ x ↦ by simp only [hf.apply_comp, hg.apply_comp, zsmul_eq_mul]; ring

/-- The negation of an alternating function is alternating. -/
theorem IsAlternatingFn.neg {n : ℕ} {α R : Type*} [CommRing R] {f : (Fin n → α) → R}
    (hf : IsAlternatingFn f) : IsAlternatingFn (fun x ↦ -f x) :=
  fun σ x ↦ by simp only [hf.apply_comp, zsmul_eq_mul]; ring

/-- The difference of two alternating functions is alternating. -/
theorem IsAlternatingFn.sub {n : ℕ} {α R : Type*} [CommRing R] {f g : (Fin n → α) → R}
    (hf : IsAlternatingFn f) (hg : IsAlternatingFn g) :
    IsAlternatingFn (fun x ↦ f x - g x) :=
  fun σ x ↦ by simp only [hf.apply_comp, hg.apply_comp, zsmul_eq_mul]; ring

/-- Scaling an alternating function by a constant preserves alternation. -/
theorem IsAlternatingFn.const_mul {n : ℕ} {α R : Type*} [CommRing R] {f : (Fin n → α) → R}
    (c : R) (hf : IsAlternatingFn f) : IsAlternatingFn (fun x ↦ c * f x) :=
  fun σ x ↦ by simp only [hf.apply_comp, zsmul_eq_mul]; ring

/-- The product of an alternating function and a symmetric function is alternating. -/
theorem IsAlternatingFn.mul_isSymmetricFn {n : ℕ} {α R : Type*} [CommRing R]
    {f g : (Fin n → α) → R} (hf : IsAlternatingFn f) (hg : IsSymmetricFn g) :
    IsAlternatingFn (fun x ↦ f x * g x) :=
  fun σ x ↦ by simp only [hf.apply_comp, hg.apply_comp, zsmul_eq_mul]; ring

/-- The product of a symmetric function and an alternating function is alternating. -/
theorem IsSymmetricFn.mul_isAlternatingFn {n : ℕ} {α R : Type*} [CommRing R]
    {f g : (Fin n → α) → R} (hf : IsSymmetricFn f) (hg : IsAlternatingFn g) :
    IsAlternatingFn (fun x ↦ f x * g x) :=
  fun σ x ↦ by simp only [hf.apply_comp, hg.apply_comp, zsmul_eq_mul]; ring

/-- The product of two alternating functions is symmetric. -/
theorem IsAlternatingFn.mul_isAlternatingFn_isSymmetricFn {n : ℕ} {α R : Type*} [CommRing R]
    {f g : (Fin n → α) → R} (hf : IsAlternatingFn f) (hg : IsAlternatingFn g) :
    IsSymmetricFn (fun x ↦ f x * g x) := by
  intro σ x
  dsimp only
  rw [hf.apply_comp, hg.apply_comp]
  have hsq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc
    ((Equiv.Perm.sign σ : ℤ) : R) * f x * (((Equiv.Perm.sign σ : ℤ) : R) * g x)
      = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) * (f x * g x) := by
        ring
    _ = f x * g x := by rw [hsq, one_mul]

/-- An alternating function satisfies `f x = -f x` whenever two coordinates of `x` agree. -/
theorem IsAlternatingFn.eq_neg_of_apply_eq {n : ℕ} {α R : Type*} [CommRing R]
    {f : (Fin n → α) → R} (hf : IsAlternatingFn f) {x : Fin n → α} {i j : Fin n}
    (hne : i ≠ j) (hij : x i = x j) : f x = -f x := by
  have hcomp : x ∘ Equiv.swap i j = x := by
    ext k
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hswap := hf.apply_comp (Equiv.swap i j) x
  rw [hcomp, Equiv.Perm.sign_swap hne] at hswap
  simpa using hswap

/-- Over a commutative ring in which `2` is regular, an alternating function vanishes whenever
two arguments are equal. -/
theorem IsAlternatingFn.eq_zero_of_apply_eq {n : ℕ} {α R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {f : (Fin n → α) → R} (hf : IsAlternatingFn f) {x : Fin n → α}
    {i j : Fin n} (hne : i ≠ j) (hij : x i = x j) : f x = 0 := by
  have hneg := hf.eq_neg_of_apply_eq hne hij
  have h2 : (2 : R) * f x = 0 := by
    rw [two_mul]
    nth_rw 2 [hneg]
    ring
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

end MultivariateSymmetry

/-! ### 2. Collocation matrices and totally positive systems -/

section Collocation

/-- The **collocation matrix** `M_{f, x}` of a system of functions `f : Fin n → α → R` at nodes
`x : Fin n → α`, with `(i, j)` entry `f j (x i)`. -/
def collocationMatrix {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ f j (x i)

/-- Definitional unfolding of `collocationMatrix`. -/
theorem collocationMatrix_def {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α) :
    collocationMatrix f x = Matrix.of fun i j ↦ f j (x i) :=
  rfl

/-- Entry formula for a collocation matrix. -/
@[simp, grind =]
theorem collocationMatrix_apply {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α)
    (i j : Fin n) : collocationMatrix f x i j = f j (x i) :=
  rfl

/-- Any submatrix of a collocation matrix has entries `f (cols s) (x (rows r))`. -/
theorem collocationMatrix_submatrix {n k l : ℕ} {α R : Type*} (f : Fin n → α → R)
    (x : Fin n → α) (rows : Fin k → Fin n) (cols : Fin l → Fin n) :
    (collocationMatrix f x).submatrix rows cols =
      Matrix.of fun r s ↦ f (cols s) (x (rows r)) :=
  rfl

/-- A square submatrix of a collocation matrix is itself a collocation matrix. -/
theorem collocationMatrix_submatrix_square {n k : ℕ} {α R : Type*} (f : Fin n → α → R)
    (x : Fin n → α) (rows cols : Fin k → Fin n) :
    (collocationMatrix f x).submatrix rows cols = collocationMatrix (f ∘ cols) (x ∘ rows) :=
  rfl

/-- Permuting the nodes of a collocation matrix permutes its rows. -/
theorem collocationMatrix_comp_perm {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    collocationMatrix f (x ∘ σ) = (collocationMatrix f x).submatrix σ id :=
  rfl

/-- The determinant of a collocation matrix is an alternating function of the nodes. -/
theorem det_collocationMatrix_isAlternatingFn {n : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) :
    IsAlternatingFn (fun x : Fin n → α ↦ (collocationMatrix f x).det) := by
  intro σ x
  dsimp only
  rw [collocationMatrix_comp_perm, Matrix.det_permute, zsmul_eq_mul]

/-- Every `k × k` minor of a collocation matrix on fixed columns `cols : Fin k → Fin n` is an
alternating function of the selected `k` nodes `y : Fin k → α`. -/
theorem det_submatrix_collocation_isAlternatingFn {n k : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) (cols : Fin k → Fin n) :
    IsAlternatingFn (fun y : Fin k → α ↦ (Matrix.of fun r s : Fin k ↦ f (cols s) (y r)).det) :=
  det_collocationMatrix_isAlternatingFn (f ∘ cols)

/-- A system `f : Fin n → ℝ → ℝ` is **totally positive (TP) on `I`** (in the sense of all
minors being nonnegative) if `collocationMatrix f x` is `Matrix.IsTotallyNonneg` for every
strictly increasing tuple of nodes `x` in `I`. -/
def IsTPSystemOn {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyNonneg

/-- Definitional unfolding of `IsTPSystemOn`. -/
theorem isTPSystemOn_def {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsTPSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyNonneg :=
  Iff.rfl

/-- Characterization of `IsTPSystemOn` via `Matrix.IsTotallyNonnegRect`. -/
theorem isTPSystemOn_iff {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsTPSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x →
        (collocationMatrix f x).IsTotallyNonnegRect :=
  Iff.rfl

/-- Total positivity on a set restricts to every subset. -/
theorem IsTPSystemOn.mono {n : ℕ} {f : Fin n → ℝ → ℝ} {I I' : Set ℝ}
    (hf : IsTPSystemOn f I) (hsub : I' ⊆ I) : IsTPSystemOn f I' :=
  fun x hx hmono ↦ hf x (fun i ↦ hsub (hx i)) hmono

/-- The collocation matrix of a TP system at strictly increasing nodes in `I` is totally
nonnegative. -/
theorem IsTPSystemOn.isTotallyNonneg {n : ℕ} {f : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hf : IsTPSystemOn f I) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hmono : StrictMono x) :
    (collocationMatrix f x).IsTotallyNonneg :=
  hf x hx hmono

/-- A system `f : Fin n → ℝ → ℝ` is **strictly totally positive (STP) on `I`** if
`collocationMatrix f x` is `Matrix.IsTotallyPositive` for every strictly increasing tuple of
nodes `x` in `I`. -/
def IsSTPSystemOn {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyPositive

/-- Definitional unfolding of `IsSTPSystemOn`. -/
theorem isSTPSystemOn_def {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsSTPSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyPositive :=
  Iff.rfl

/-- Characterization of `IsSTPSystemOn`. -/
theorem isSTPSystemOn_iff {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsSTPSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyPositive :=
  Iff.rfl

/-- Strict total positivity on a set restricts to every subset. -/
theorem IsSTPSystemOn.mono {n : ℕ} {f : Fin n → ℝ → ℝ} {I I' : Set ℝ}
    (hf : IsSTPSystemOn f I) (hsub : I' ⊆ I) : IsSTPSystemOn f I' :=
  fun x hx hmono ↦ hf x (fun i ↦ hsub (hx i)) hmono

/-- Every strictly totally positive system is totally positive. -/
theorem IsSTPSystemOn.isTPSystemOn {n : ℕ} {f : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hf : IsSTPSystemOn f I) : IsTPSystemOn f I :=
  fun x hx hmono ↦ (hf x hx hmono).isTotallyNonneg

/-- The collocation matrix of an STP system at strictly increasing nodes in `I` is totally
positive. -/
theorem IsSTPSystemOn.isTotallyPositive {n : ℕ} {f : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hf : IsSTPSystemOn f I) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hmono : StrictMono x) :
    (collocationMatrix f x).IsTotallyPositive :=
  hf x hx hmono

end Collocation

/-! ### 3. Initial minors and contiguous node selections -/

section InitialMinors

/-- Order embedding `Fin j ↪o Fin n` selecting the contiguous block of `j` indices ending at
`i - 1`, namely `i - j, …, i - 1` (0-indexed version of `i - j + 1, …, i`). -/
def initialRowEmb {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r ↦ ⟨i - j + r.1, by omega⟩) fun a b hab ↦ by
    change i - j + a.1 < i - j + b.1
    change a.1 < b.1 at hab
    omega

/-- Definitional value of `initialRowEmb`. -/
theorem initialRowEmb_apply {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    initialRowEmb j i hji hin r = ⟨i - j + r.1, by omega⟩ :=
  rfl

/-- Natural-number value of `initialRowEmb`. -/
@[simp, grind =]
theorem val_initialRowEmb {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    (initialRowEmb j i hji hin r : ℕ) = i - j + r.1 :=
  rfl

/-- Order embedding `Fin j ↪o Fin n` selecting the leading `j` indices `0, …, j - 1`
(0-indexed version of `1, …, j`). -/
def initialColEmb {n : ℕ} (j : ℕ) (hjn : j ≤ n) : Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨c.1, by omega⟩) fun _ _ hab ↦ hab

/-- Definitional value of `initialColEmb`. -/
theorem initialColEmb_apply {n : ℕ} (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    initialColEmb j hjn c = ⟨c.1, by omega⟩ :=
  rfl

/-- Natural-number value of `initialColEmb`. -/
@[simp, grind =]
theorem val_initialColEmb {n : ℕ} (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    (initialColEmb j hjn c : ℕ) = c.1 :=
  rfl

/-- When `i = j`, `initialRowEmb` coincides with `initialColEmb`. -/
@[simp]
theorem initialRowEmb_self {n : ℕ} (j : ℕ) (hjn : j ≤ n) :
    initialRowEmb j j le_rfl hjn = initialColEmb j hjn := by
  ext c
  simp

/-- The contiguous slice of nodes `(x_{i-j}, …, x_{i-1})` (1-indexed `(x_{i-j+1}, …, x_i)`). -/
def initialNodes {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    Fin j → α :=
  fun r ↦ x (initialRowEmb j i hji hin r)

/-- Definitional unfolding of `initialNodes`. -/
theorem initialNodes_def {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) :
    initialNodes x j i hji hin = fun r ↦ x ⟨i - j + r.1, by omega⟩ :=
  rfl

/-- Entry formula for `initialNodes`. -/
@[simp, grind =]
theorem initialNodes_apply {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (r : Fin j) :
    initialNodes x j i hji hin r = x ⟨i - j + r.1, by omega⟩ :=
  rfl

/-- The leading slice of nodes `(x_0, …, x_{j-1})` (1-indexed `(x_1, …, x_j)`). -/
def leadingNodes {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) : Fin j → α :=
  fun c ↦ x (initialColEmb j hjn c)

/-- Definitional unfolding of `leadingNodes`. -/
theorem leadingNodes_def {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) :
    leadingNodes x j hjn = fun c ↦ x ⟨c.1, by omega⟩ :=
  rfl

/-- Entry formula for `leadingNodes`. -/
@[simp, grind =]
theorem leadingNodes_apply {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n)
    (c : Fin j) :
    leadingNodes x j hjn c = x ⟨c.1, by omega⟩ :=
  rfl

/-- When `i = j`, `initialNodes` equals `leadingNodes`. -/
@[simp]
theorem initialNodes_self {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) :
    initialNodes x j j le_rfl hjn = leadingNodes x j hjn := by
  ext c
  simp

/-- Selecting all `n` leading nodes recovers the original tuple. -/
@[simp]
theorem leadingNodes_id {n : ℕ} {α : Type*} (x : Fin n → α) :
    leadingNodes x n le_rfl = x := by
  ext c
  simp

/-- Selecting all `n` initial nodes at `i = n` recovers the original tuple. -/
theorem initialNodes_id {n : ℕ} {α : Type*} (x : Fin n → α) :
    initialNodes x n n le_rfl le_rfl = x := by
  ext c
  simp

/-- `initialNodes` preserves strict monotonicity. -/
theorem StrictMono.initialNodes {n : ℕ} {α : Type*} [Preorder α] {x : Fin n → α}
    (hx : StrictMono x) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    StrictMono (initialNodes x j i hji hin) :=
  hx.comp (initialRowEmb j i hji hin).strictMono

/-- `leadingNodes` preserves strict monotonicity. -/
theorem StrictMono.leadingNodes {n : ℕ} {α : Type*} [Preorder α] {x : Fin n → α}
    (hx : StrictMono x) (j : ℕ) (hjn : j ≤ n) :
    StrictMono (leadingNodes x j hjn) :=
  hx.comp (initialColEmb j hjn).strictMono

/-- Set membership passes to `initialNodes`. -/
theorem initialNodes_mem {n : ℕ} {α : Type*} {I : Set α} {x : Fin n → α}
    (hx : ∀ k, x k ∈ I) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    initialNodes x j i hji hin r ∈ I :=
  hx _

/-- Set membership passes to `leadingNodes`. -/
theorem leadingNodes_mem {n : ℕ} {α : Type*} {I : Set α} {x : Fin n → α}
    (hx : ∀ k, x k ∈ I) (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    leadingNodes x j hjn c ∈ I :=
  hx _

/-- The **initial minor** `\det A[i - j + 1, …, i | 1, …, j]` (in 0-indexed coordinates, rows
`i - j, …, i - 1` and columns `0, …, j - 1`). -/
noncomputable def initialMinor {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : R :=
  (A.submatrix (initialRowEmb j i hji hin) (initialColEmb j (hji.trans hin))).det

/-- Definitional unfolding of `initialMinor`. -/
theorem initialMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialMinor A j i hji hin =
      (A.submatrix (initialRowEmb j i hji hin) (initialColEmb j (hji.trans hin))).det :=
  rfl

/-- The `0 × 0` initial minor is `1`. -/
@[simp]
theorem initialMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) :
    initialMinor A 0 i (Nat.zero_le i) hin = 1 := by
  simp [initialMinor_def]

/-- The full `n × n` initial minor is the determinant of `A`. -/
@[simp]
theorem initialMinor_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    initialMinor A n n le_rfl le_rfl = A.det := by
  rw [initialMinor_def]
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply]
  exact congrArg₂ A (Fin.ext (by simp)) (Fin.ext (by simp))

/-- An initial minor of a collocation matrix is the determinant of the restricted collocation
matrix on the leading functions and contiguous nodes. -/
theorem initialMinor_collocationMatrix {n : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialMinor (collocationMatrix f x) j i hji hin =
      (collocationMatrix (leadingNodes f j (hji.trans hin))
        (initialNodes x j i hji hin)).det := by
  rw [initialMinor_def]
  congr 1

/-- The **transpose initial minor** `\det A^T[i - j + 1, …, i | 1, …, j]`. -/
noncomputable def initialTransposeMinor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : R :=
  initialMinor Aᵀ j i hji hin

/-- Definitional unfolding of `initialTransposeMinor`. -/
theorem initialTransposeMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor A j i hji hin = initialMinor Aᵀ j i hji hin :=
  rfl

/-- Direct submatrix representation of `initialTransposeMinor`. -/
theorem initialTransposeMinor_eq_det_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor A j i hji hin =
      (A.submatrix (initialColEmb j (hji.trans hin)) (initialRowEmb j i hji hin)).det := by
  rw [initialTransposeMinor_def, initialMinor_def, ← Matrix.det_transpose,
    Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- The `0 × 0` transpose initial minor is `1`. -/
@[simp]
theorem initialTransposeMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) :
    initialTransposeMinor A 0 i (Nat.zero_le i) hin = 1 := by
  simp [initialTransposeMinor_def]

/-- The full `n × n` transpose initial minor is the determinant of `A`. -/
@[simp]
theorem initialTransposeMinor_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    initialTransposeMinor A n n le_rfl le_rfl = A.det := by
  rw [initialTransposeMinor_def, initialMinor_self, Matrix.det_transpose]

/-- A transpose initial minor of a collocation matrix is the determinant of the restricted
collocation matrix on the contiguous functions and leading nodes. -/
theorem initialTransposeMinor_collocationMatrix {n : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor (collocationMatrix f x) j i hji hin =
      (collocationMatrix (initialNodes f j i hji hin)
        (leadingNodes x j (hji.trans hin))).det := by
  rw [initialTransposeMinor_eq_det_submatrix]
  congr 1

/-- All initial minors of a totally nonnegative matrix are nonnegative. -/
theorem initialMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 ≤ initialMinor A j i hji hin :=
  hA (initialRowEmb j i hji hin).strictMono (initialColEmb j (hji.trans hin)).strictMono

/-- All transpose initial minors of a totally nonnegative matrix are nonnegative. -/
theorem initialTransposeMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 ≤ initialTransposeMinor A j i hji hin :=
  initialMinor_nonneg hA.transpose j i hji hin

/-- All initial minors of a totally positive matrix are strictly positive. -/
theorem initialMinor_pos {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyPositive) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 < initialMinor A j i hji hin :=
  hA (initialRowEmb j i hji hin).strictMono (initialColEmb j (hji.trans hin)).strictMono

/-- All transpose initial minors of a totally positive matrix are strictly positive. -/
theorem initialTransposeMinor_pos {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyPositive) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 < initialTransposeMinor A j i hji hin :=
  initialMinor_pos hA.transpose j i hji hin

end InitialMinors

/-! ### 4. Vandermonde determinants and Schur polynomials -/

section Vandermonde

/-- Sum of `n - 1 - i` over `i : Fin n`, equal to `n * (n - 1) / 2`. -/
private theorem sum_sub_fin (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hshift : (∑ i : Fin n, (n - (i.1 + 1))) = ∑ i : Fin n, (n - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hshift, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring,
        Nat.mul_add_div (by decide), add_comm]

/-- The sign of order reversal `Fin.revPerm` on `Fin n` is `(-1) ^ (n * (n - 1) / 2)`. -/
theorem sign_fin_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hprod :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : ℤˣ) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hnot : ¬ Fin.revPerm i < Fin.revPerm j := by
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
      exact hij.not_gt
    exact ite_eq_right hnot
  rw [hprod]
  simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_sub_fin]

/-- The **rising-power Vandermonde determinant** `V(x_1, …, x_n) = \det(x_i^{j-1})_{i,j=1}^n`,
equal to `\prod_{i < j} (x_j - x_i)`. -/
noncomputable def vandermondeDet {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  (Matrix.vandermonde x).det

/-- Definitional unfolding of `vandermondeDet`. -/
theorem vandermondeDet_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    vandermondeDet x = (Matrix.vandermonde x).det :=
  rfl

/-- Product formula for the rising-power Vandermonde determinant. -/
theorem vandermondeDet_eq_prod {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    vandermondeDet x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- The `0 × 0` Vandermonde determinant is `1`. -/
@[simp]
theorem vandermondeDet_zero {R : Type*} [CommRing R] (x : Fin 0 → R) :
    vandermondeDet x = 1 := by
  simp [vandermondeDet_def]

/-- The `1 × 1` Vandermonde determinant is `1`. -/
@[simp]
theorem vandermondeDet_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeDet x = 1 := by
  simp [vandermondeDet_eq_prod]

/-- The `2 × 2` Vandermonde determinant is `x 1 - x 0`. -/
theorem vandermondeDet_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    vandermondeDet x = x 1 - x 0 := by
  rw [vandermondeDet_eq_prod, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext k
    fin_cases k <;> simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext k
    fin_cases k <;> simp
  simp [h0, h1]

/-- Over an integral domain, `vandermondeDet x` vanishes iff `x` has a repeated entry. -/
theorem vandermondeDet_eq_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] (x : Fin n → R) :
    vandermondeDet x = 0 ↔ ∃ i j : Fin n, x i = x j ∧ i ≠ j :=
  Matrix.det_vandermonde_eq_zero_iff

/-- Over an integral domain, `vandermondeDet x ≠ 0` iff `x` is injective. -/
theorem vandermondeDet_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] (x : Fin n → R) :
    vandermondeDet x ≠ 0 ↔ Function.Injective x :=
  Matrix.det_vandermonde_ne_zero_iff

/-- For strictly increasing nodes in an ordered ring, `vandermondeDet x > 0`. -/
theorem vandermondeDet_pos_of_strictMono {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : StrictMono x) :
    0 < vandermondeDet x := by
  rw [vandermondeDet_eq_prod]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- For weakly increasing nodes in an ordered ring, `vandermondeDet x ≥ 0`. -/
theorem vandermondeDet_nonneg_of_monotone {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : Monotone x) :
    0 ≤ vandermondeDet x := by
  rw [vandermondeDet_eq_prod]
  refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_
  exact sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

/-- Scaling all variables by `c` multiplies `vandermondeDet` by `c ^ (n * (n - 1) / 2)`. -/
theorem vandermondeDet_smul {n : ℕ} {R : Type*} [CommRing R] (c : R) (x : Fin n → R) :
    vandermondeDet (fun i ↦ c * x i) = c ^ (n * (n - 1) / 2) * vandermondeDet x := by
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod]
  have hsub : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, c * x j - c * x i = c * (x j - x i) :=
    fun i j _ ↦ by ring
  calc
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (c * x j - c * x i)
      = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (c * (x j - x i)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hsub i)
    _ = (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = c ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
        simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_sub_fin]

/-- Ring homomorphisms commute with `vandermondeDet`. -/
theorem vandermondeDet_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Fin n → R) :
    φ (vandermondeDet x) = vandermondeDet (φ ∘ x) := by
  simp only [vandermondeDet_eq_prod, map_prod, map_sub, Function.comp_apply]

/-- `vandermondeDet` is an alternating function of the variables. -/
theorem vandermondeDet_isAlternatingFn {n : ℕ} {R : Type*} [CommRing R] :
    IsAlternatingFn (vandermondeDet (n := n) (R := R)) := by
  intro σ x
  have hmat : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    simp
  rw [vandermondeDet_def, hmat, Matrix.det_permute, ← vandermondeDet_def, zsmul_eq_mul]

/-- The **falling-power Vandermonde determinant** `\det(x_j^{n-i})_{i,j=1}^n`, equal to
`(-1)^{n(n-1)/2} vandermondeDet x`. -/
noncomputable def fallingVandermondeDet {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)).det

/-- Definitional unfolding of `fallingVandermondeDet`. -/
theorem fallingVandermondeDet_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    fallingVandermondeDet x = (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)).det :=
  rfl

/-- Exact sign relation between `fallingVandermondeDet` and `vandermondeDet`:
`fallingVandermondeDet x = (-1) ^ (n * (n - 1) / 2) * vandermondeDet x`. -/
theorem fallingVandermondeDet_eq {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    fallingVandermondeDet x = (-1 : R) ^ (n * (n - 1) / 2) * vandermondeDet x := by
  have hmat : (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)) =
      ((Matrix.vandermonde x).submatrix id Fin.revPerm)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [fallingVandermondeDet_def, hmat, Matrix.det_transpose, Matrix.det_permute',
    sign_fin_revPerm, ← vandermondeDet_def]
  simp [Units.val_pow_eq_pow_val]

/-- `fallingVandermondeDet` is an alternating function of the variables. -/
theorem fallingVandermondeDet_isAlternatingFn {n : ℕ} {R : Type*} [CommRing R] :
    IsAlternatingFn (fallingVandermondeDet (n := n) (R := R)) := by
  intro σ x
  rw [fallingVandermondeDet_eq, fallingVandermondeDet_eq,
    vandermondeDet_isAlternatingFn.apply_comp, zsmul_eq_mul]
  ring

/-- The `2 × 2` falling-power Vandermonde determinant is `x 0 - x 1`. -/
theorem fallingVandermondeDet_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    fallingVandermondeDet x = x 0 - x 1 := by
  rw [fallingVandermondeDet_eq, vandermondeDet_two]
  norm_num

/-- Counterexample showing that the literal falling-power Vandermonde determinant at `n = 2` is
negative on strictly increasing positive nodes `(1, 2)`. -/
theorem fallingVandermondeDet_fin_two_example :
    fallingVandermondeDet ![1, (2 : ℝ)] = -1 := by
  rw [fallingVandermondeDet_two]
  norm_num

/-- Every alternating function over a field of characteristic not `2` factors as `vandermondeDet`
times a symmetric function. -/
theorem isAlternatingFn_iff_exists_isSymmetricFn_mul {n : ℕ} {K : Type*} [Field K]
    [NeZero (2 : K)] (f : (Fin n → K) → K) :
    IsAlternatingFn f ↔
      ∃ g : (Fin n → K) → K, IsSymmetricFn g ∧ ∀ x, f x = vandermondeDet x * g x := by
  constructor
  · intro hf
    refine ⟨fun x ↦ f x / vandermondeDet x, ?_, fun x ↦ ?_⟩
    · intro σ x
      dsimp only
      have hsign : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hf.apply_comp, vandermondeDet_isAlternatingFn.apply_comp,
        mul_div_mul_left _ _ hsign]
    · by_cases hinj : Function.Injective x
      · have hne : vandermondeDet x ≠ 0 := (vandermondeDet_ne_zero_iff x).mpr hinj
        exact (mul_div_cancel₀ (f x) hne).symm
      · have hex : ∃ i j : Fin n, i ≠ j ∧ x i = x j := by
          obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n, x i = x j ∧ i ≠ j := by
            simpa [Function.Injective] using hinj
          exact ⟨i, j, hne, hij⟩
        obtain ⟨i, j, hne, hij⟩ := hex
        have hfx : f x = 0 := hf.eq_zero_of_apply_eq hne hij
        have hvx : vandermondeDet x = 0 :=
          (vandermondeDet_eq_zero_iff x).mpr ⟨i, j, hij, hne⟩
        simp [hfx, hvx]
  · rintro ⟨g, hg, hfg⟩
    have heq : f = fun x ↦ vandermondeDet x * g x := funext hfg
    rw [heq]
    exact vandermondeDet_isAlternatingFn.mul_isSymmetricFn hg

end Vandermonde

/-! ### 5. Partitions and Schur polynomial evaluations -/

section Schur

/-- The set `\Lambda_j` of integer partitions (modeled by `YoungDiagram`) whose first part is
at most `j`. -/
def PartitionsBounded (j : ℕ) : Set YoungDiagram :=
  {μ : YoungDiagram | μ.rowLen 0 ≤ j}

/-- Definitional unfolding of `PartitionsBounded`. -/
theorem partitionsBounded_def (j : ℕ) :
    PartitionsBounded j = {μ : YoungDiagram | μ.rowLen 0 ≤ j} :=
  rfl

/-- Membership characterization for `PartitionsBounded`. -/
@[simp, grind =]
theorem mem_partitionsBounded_iff (j : ℕ) (μ : YoungDiagram) :
    μ ∈ PartitionsBounded j ↔ μ.rowLen 0 ≤ j :=
  Iff.rfl

/-- The empty partition belongs to `PartitionsBounded j` for every `j`. -/
theorem bot_mem_partitionsBounded (j : ℕ) : (⊥ : YoungDiagram) ∈ PartitionsBounded j := by
  simp

/-- `PartitionsBounded` is monotone in the upper bound `j`. -/
theorem partitionsBounded_mono {j k : ℕ} (hjk : j ≤ k) :
    PartitionsBounded j ⊆ PartitionsBounded k :=
  fun _ hμ ↦ hμ.trans hjk

/-- Evaluation of the Schur polynomial `s_μ` of a `YoungDiagram` `μ` at `x : Fin n → R`, via
`TauCeti.diagramSchurPoly`. -/
noncomputable def schurEval {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram)
    (x : Fin n → R) : R :=
  MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ)

/-- Definitional unfolding of `schurEval`. -/
theorem schurEval_def {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram) (x : Fin n → R) :
    schurEval μ x = MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) :=
  rfl

/-- Tableau generating-function expansion of `schurEval`. -/
theorem schurEval_eq_sum {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram)
    (x : Fin n → R) :
    schurEval μ x = ∑ T : TauCeti.BoundedSSYT n μ, ∏ i, x i ^ TauCeti.BoundedSSYT.weight T i :=
  TauCeti.eval_diagramSchurPoly x

/-- The Schur polynomial of the empty Young diagram evaluates to `1`. -/
@[simp, grind =]
theorem schurEval_bot {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) :
    schurEval (⊥ : YoungDiagram) x = 1 := by
  simp [schurEval_def]

/-- Ring homomorphisms commute with `schurEval`. -/
theorem schurEval_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (μ : YoungDiagram) (x : Fin n → R) :
    φ (schurEval μ x) = schurEval μ (φ ∘ x) := by
  simp only [schurEval_eq_sum, map_sum, map_prod, map_pow, Function.comp_apply]

/-- `schurEval μ` is a symmetric function of its `n` variables. -/
theorem schurEval_isSymmetricFn {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram) :
    IsSymmetricFn (schurEval (n := n) (R := R) μ) :=
  isSymmetricFn_eval_of_isSymmetric (TauCeti.isSymmetric_diagramSchurPoly n R μ)

/-- Evaluating `schurEval μ` at nonnegative entries yields a nonnegative value. -/
theorem schurEval_nonneg_of_nonneg {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) {x : Fin n → R} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ schurEval μ x := by
  rw [schurEval_eq_sum]
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Positivity of `schurEval`: if `μ.colLen 0 ≤ n` and every entry of `x` is strictly positive,
then `0 < schurEval μ x`. -/
theorem schurEval_pos_of_pos {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {x : Fin n → R}
    (hx : ∀ i, 0 < x i) :
    0 < schurEval μ x := by
  let T₀ : TauCeti.BoundedSSYT n μ :=
    ⟨_root_.SemistandardYoungTableau.highestWeight μ, fun i c hic ↦ by
      rw [_root_.SemistandardYoungTableau.highestWeight_apply, ite_eq_left hic]
      exact (_root_.YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le c) hic)).trans_le hμ⟩
  rw [schurEval_eq_sum]
  exact Finset.sum_pos (fun T _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (hx i) _)
    ⟨T₀, Finset.mem_univ _⟩

/-- Vanishing of `schurEval`: if the Young diagram has more than `n` rows (`n < μ.colLen 0`), then
`schurEval μ x = 0`. -/
theorem schurEval_eq_zero_of_lt_colLen {n : ℕ} {R : Type*} [CommSemiring R] {μ : YoungDiagram}
    (hμ : n < μ.colLen 0) (x : Fin n → R) :
    schurEval μ x = 0 := by
  rw [schurEval_def, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hμ, map_zero]

/-- At strictly positive arguments, `schurEval μ x > 0` iff `μ.colLen 0 ≤ n`. -/
theorem schurEval_pos_iff_colLen_le {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {μ : YoungDiagram} {x : Fin n → R} (hx : ∀ i, 0 < x i) :
    0 < schurEval μ x ↔ μ.colLen 0 ≤ n := by
  refine ⟨fun hpos ↦ ?_, fun hle ↦ schurEval_pos_of_pos hle hx⟩
  by_contra hlt
  have h0 := schurEval_eq_zero_of_lt_colLen (not_le.mp hlt) x
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

/-- Homogeneity of `schurEval μ` of degree `μ.card`. -/
theorem schurEval_smul {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram) (α : R)
    (x : Fin n → R) :
    schurEval μ (fun i ↦ α * x i) = α ^ μ.card * schurEval μ x := by
  simp only [schurEval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  calc
    ∏ i : Fin n, (α * x i) ^ TauCeti.BoundedSSYT.weight T i
      = (∏ i : Fin n, α ^ TauCeti.BoundedSSYT.weight T i) *
          ∏ i : Fin n, x i ^ TauCeti.BoundedSSYT.weight T i := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = α ^ (∑ i : Fin n, TauCeti.BoundedSSYT.weight T i) *
          ∏ i : Fin n, x i ^ TauCeti.BoundedSSYT.weight T i := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = α ^ μ.card * ∏ i : Fin n, x i ^ TauCeti.BoundedSSYT.weight T i := by
        rw [TauCeti.BoundedSSYT.sum_weight T]

/-- Evaluating an alternant polynomial at `x` yields the determinant of the power matrix
`(x_i^{α_j})`. -/
private theorem eval_alternant_eq_det {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → ℕ)
    (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.alternant (Fin n) R α) =
      (Matrix.of fun i j : Fin n ↦ x i ^ α j).det := by
  rw [TauCeti.alternant_def, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- **Jacobi's bialternant formula** in falling-exponent form:
`\det(x_j^{λ_i + n - i}) = s_λ(x) · V_{fall}(x)` whenever `μ.colLen 0 ≤ n`. -/
theorem det_fallingExp_eq_schurEval_mul_fallingVandermondeDet {n : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (x : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det =
      schurEval μ x * fallingVandermondeDet x := by
  have hpoly := congrArg (MvPolynomial.eval x)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) n μ hμ)
  rw [map_mul, eval_alternant_eq_det, eval_alternant_eq_det] at hpoly
  have hL : (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det = fallingVandermondeDet x := by
    rw [← Matrix.det_transpose, fallingVandermondeDet_def]
    congr 1
  have hR : (Matrix.of fun i j : Fin n ↦ x i ^ μ.betaNumber n j.1).det =
      (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [YoungDiagram.betaNumber_def]
  rw [hL, hR] at hpoly
  exact hpoly.symm

/-- **Jacobi's bialternant formula** in rising-exponent form:
`\det(x_r^{λ_{n-s} + s - 1}) = V(x) · s_λ(x)` whenever `μ.colLen 0 ≤ n`. -/
theorem det_risingExp_eq_vandermondeDet_mul_schurEval {n : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (x : Fin n → R) :
    (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen (n - 1 - s.1) + s.1)).det =
      vandermondeDet x * schurEval μ x := by
  have hsub : (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen (n - 1 - s.1) + s.1)) =
      (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen s.1 + (n - 1 - s.1))).submatrix id
        Fin.revPerm := by
    ext r s
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    rw [show n - (s.1 + 1) = n - 1 - s.1 by omega, show n - 1 - (n - 1 - s.1) = s.1 by omega]
  have hdet_tr : (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen s.1 + (n - 1 - s.1))).det =
      (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hsub, Matrix.det_permute', sign_fin_revPerm, hdet_tr,
    det_fallingExp_eq_schurEval_mul_fallingVandermondeDet hμ, fallingVandermondeDet_eq]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  set σ : R := (-1 : R) ^ (n * (n - 1) / 2)
  have hσ : σ * σ = 1 := by
    dsimp [σ]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    σ * (schurEval μ x * (σ * vandermondeDet x))
      = (σ * σ) * (vandermondeDet x * schurEval μ x) := by ring
    _ = vandermondeDet x * schurEval μ x := by rw [hσ, one_mul]

/-- Division form of Jacobi's bialternant formula over a field at pairwise distinct nodes. -/
theorem schurEval_eq_div_vandermondeDet {n : ℕ} {K : Type*} [Field K] {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {x : Fin n → K} (hx : Function.Injective x) :
    schurEval μ x =
      (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen (n - 1 - s.1) + s.1)).det /
        vandermondeDet x := by
  have hne : vandermondeDet x ≠ 0 := (vandermondeDet_ne_zero_iff x).mpr hx
  rw [det_risingExp_eq_vandermondeDet_mul_schurEval hμ, mul_div_cancel_left₀ _ hne]

/-- In one variable, a single-row (or empty) Schur polynomial evaluates to `t ^ (μ.rowLen 0)`. -/
theorem schurEval_fin_one_of_colLen_le_one {R : Type*} [CommRing R] {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) (t : R) :
    schurEval μ (fun _ : Fin 1 ↦ t) = t ^ μ.rowLen 0 := by
  have h := det_risingExp_eq_vandermondeDet_mul_schurEval hμ (fun _ : Fin 1 ↦ t)
  simp only [vandermondeDet_one, one_mul, Matrix.det_fin_one, Matrix.of_apply,
    Fin.val_zero, Nat.sub_zero, add_zero] at h
  exact h.symm

end Schur

/-! ### 6. Partition minors, factorial products, and the infinite Wronskian -/

section PartitionMinorsAndWronskian

/-- Strictly increasing embedding `Fin j ↪o ℕ` selecting the columns
`μ.rowLen (j - 1 - c) + c` (0-indexed version of `λ_j + 1, …, λ_1 + j`). -/
def partitionColEmb (j : ℕ) (μ : YoungDiagram) : Fin j ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun c ↦ μ.rowLen (j - 1 - c.1) + c.1) fun a b hab ↦ by
    have hrow : μ.rowLen (j - 1 - a.1) ≤ μ.rowLen (j - 1 - b.1) :=
      μ.rowLen_anti _ _ (by omega)
    change a.1 < b.1 at hab
    change μ.rowLen (j - 1 - a.1) + a.1 < μ.rowLen (j - 1 - b.1) + b.1
    omega

/-- Entry formula for `partitionColEmb`. -/
@[simp, grind =]
theorem partitionColEmb_apply (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c = μ.rowLen (j - 1 - c.1) + c.1 :=
  rfl

/-- For the empty partition, `partitionColEmb j ⊥` is the canonical inclusion into `ℕ`. -/
theorem partitionColEmb_bot (j : ℕ) (c : Fin j) :
    partitionColEmb j ⊥ c = c.1 := by
  simp

/-- `partitionColEmb j μ c` coincides with the beta-number `μ.betaNumber j (j - 1 - c)`. -/
theorem partitionColEmb_eq_betaNumber (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c = μ.betaNumber j (j - 1 - c.1) := by
  rw [partitionColEmb_apply, YoungDiagram.betaNumber_def]
  congr 1
  omega

/-- Upper bound `partitionColEmb j μ c ≤ μ.rowLen 0 + c`. -/
theorem partitionColEmb_le (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c ≤ μ.rowLen 0 + c.1 := by
  have hrow : μ.rowLen (j - 1 - c.1) ≤ μ.rowLen 0 := μ.rowLen_anti 0 _ (Nat.zero_le _)
  rw [partitionColEmb_apply]
  omega

/-- When `μ.rowLen 0 + j ≤ n`, every column index in `partitionColEmb j μ` lies below `n`. -/
theorem partitionColEmb_lt {n j : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen 0 + j ≤ n) (c : Fin j) :
    partitionColEmb j μ c < n :=
  lt_of_le_of_lt (partitionColEmb_le j μ c) (by omega)

/-- Order embedding `Fin j ↪o Fin n` selecting the partition columns `λ_j + 1, …, λ_1 + j` inside
`Fin n` when `μ.rowLen 0 + j ≤ n`. -/
def partitionFinColEmb {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨partitionColEmb j μ c, partitionColEmb_lt hμ c⟩)
    fun _ _ hab ↦ (partitionColEmb j μ).strictMono hab

/-- Definitional value of `partitionFinColEmb`. -/
theorem partitionFinColEmb_apply {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n)
    (c : Fin j) :
    partitionFinColEmb j μ hμ c = ⟨μ.rowLen (j - 1 - c.1) + c.1, partitionColEmb_lt hμ c⟩ :=
  rfl

/-- Natural-number value of `partitionFinColEmb`. -/
@[simp, grind =]
theorem val_partitionFinColEmb {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n)
    (c : Fin j) :
    (partitionFinColEmb j μ hμ c : ℕ) = μ.rowLen (j - 1 - c.1) + c.1 :=
  rfl

/-- For the empty partition, `partitionFinColEmb` agrees with `initialColEmb`. -/
@[simp]
theorem partitionFinColEmb_bot {n : ℕ} (j : ℕ) (hμ : (⊥ : YoungDiagram).rowLen 0 + j ≤ n) :
    partitionFinColEmb j ⊥ hμ = initialColEmb j (by simpa using hμ) := by
  ext c
  simp

/-- The `j × j` partition minor `B[i, λ]` of a matrix `B : Matrix (Fin n) ℕ R`, on rows
`i - j, …, i - 1` and partition columns `partitionColEmb j μ`. -/
noncomputable def infinitePartitionMinor {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) : R :=
  (B.submatrix (initialRowEmb j i hji hin) (partitionColEmb j μ)).det

/-- Definitional unfolding of `infinitePartitionMinor`. -/
theorem infinitePartitionMinor_def {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor B j i hji hin μ =
      (B.submatrix (initialRowEmb j i hji hin) (partitionColEmb j μ)).det :=
  rfl

/-- For `j = 0`, `infinitePartitionMinor` is `1`. -/
@[simp]
theorem infinitePartitionMinor_zero {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (i : ℕ) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor B 0 i (Nat.zero_le i) hin μ = 1 := by
  simp [infinitePartitionMinor_def]

/-- If `B` vanishes from column `m` onward and `m < μ.rowLen 0 + j` with `0 < j`, then
`infinitePartitionMinor B j i hji hin μ = 0`. -/
theorem infinitePartitionMinor_eq_zero_of_cols_zero {n : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) ℕ R} {m : ℕ} (hB : ∀ r : Fin n, ∀ k : ℕ, m ≤ k → B r k = 0)
    {j i : ℕ} (hj : 0 < j) (hji : j ≤ i) (hin : i ≤ n) {μ : YoungDiagram}
    (hμ : m < μ.rowLen 0 + j) :
    infinitePartitionMinor B j i hji hin μ = 0 := by
  rw [infinitePartitionMinor_def]
  let c₀ : Fin j := ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩
  refine Matrix.det_eq_zero_of_column_eq_zero c₀ fun r ↦ ?_
  rw [Matrix.submatrix_apply]
  refine hB _ _ ?_
  simp only [partitionColEmb_apply, c₀, Nat.sub_self]
  omega

/-- Every `infinitePartitionMinor` of a totally nonnegative matrix is nonnegative. -/
theorem infinitePartitionMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {B : Matrix (Fin n) ℕ R} (hB : B.IsTotallyNonnegRect) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (μ : YoungDiagram) :
    0 ≤ infinitePartitionMinor B j i hji hin μ :=
  hB (initialRowEmb j i hji hin).strictMono (partitionColEmb j μ).strictMono

/-- The `j × j` partition minor `A[i, λ]` of an `n × n` matrix `A`, for `j ≤ i ≤ n` and
`μ.rowLen 0 + j ≤ n`. -/
noncomputable def finitePartitionMinor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 + j ≤ n) : R :=
  (A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ)).det

/-- Definitional unfolding of `finitePartitionMinor`. -/
theorem finitePartitionMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor A j i hji hin μ hμ =
      (A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ)).det :=
  rfl

/-- For `j = 0`, `finitePartitionMinor` is `1`. -/
@[simp]
theorem finitePartitionMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + 0 ≤ n) :
    finitePartitionMinor A 0 i (Nat.zero_le i) hin μ hμ = 1 := by
  simp [finitePartitionMinor_def]

/-- For the empty partition, `finitePartitionMinor` reduces to `initialMinor`. -/
@[simp]
theorem finitePartitionMinor_bot {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (hμ : (⊥ : YoungDiagram).rowLen 0 + j ≤ n) :
    finitePartitionMinor A j i hji hin ⊥ hμ = initialMinor A j i hji hin := by
  rw [finitePartitionMinor_def, initialMinor_def, partitionFinColEmb_bot]

/-- When `μ.rowLen 0 + j ≤ n`, `infinitePartitionMinor` agrees with `finitePartitionMinor` on
any matching `n × n` leading block. -/
theorem infinitePartitionMinor_eq_finitePartitionMinor {n : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) ℕ R} {A : Matrix (Fin n) (Fin n) R}
    (hBA : ∀ r c : Fin n, B r c.1 = A r c)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    infinitePartitionMinor B j i hji hin μ = finitePartitionMinor A j i hji hin μ hμ := by
  rw [infinitePartitionMinor_def, finitePartitionMinor_def]
  congr 1
  ext r c
  exact hBA (initialRowEmb j i hji hin r) (partitionFinColEmb j μ hμ c)

/-- Right multiplication by a diagonal matrix scales `finitePartitionMinor` by the product of the
selected diagonal entries. -/
theorem finitePartitionMinor_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor (A * Matrix.diagonal d) j i hji hin μ hμ =
      (∏ c : Fin j, d (partitionFinColEmb j μ hμ c)) *
        finitePartitionMinor A j i hji hin μ hμ := by
  rw [finitePartitionMinor_def, finitePartitionMinor_def]
  have hsub : (A * Matrix.diagonal d).submatrix (initialRowEmb j i hji hin)
        (partitionFinColEmb j μ hμ) =
      A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ) *
        Matrix.diagonal (fun c : Fin j ↦ d (partitionFinColEmb j μ hμ c)) := by
    ext r c
    simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- The factorial normalizing constant
`C_λ = λ_j! (λ_{j-1} + 1)! ⋯ (λ_1 + j - 1)! = ∏_{c < j} (μ.rowLen (j - 1 - c) + c)!`. -/
def partitionFactorialProd (j : ℕ) (μ : YoungDiagram) : ℕ :=
  ∏ c : Fin j, (μ.rowLen (j - 1 - c.1) + c.1).factorial

/-- Definitional unfolding of `partitionFactorialProd`. -/
theorem partitionFactorialProd_def (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ = ∏ c : Fin j, (μ.rowLen (j - 1 - c.1) + c.1).factorial :=
  rfl

/-- `partitionFactorialProd` written as the product over beta-numbers `(μ.betaNumber j r)!`. -/
theorem partitionFactorialProd_eq_prod_betaNumber (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ = ∏ r : Fin j, (μ.betaNumber j r.1).factorial := by
  rw [partitionFactorialProd_def]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun c ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev, YoungDiagram.betaNumber_def]
  rw [show j - (c.1 + 1) = j - 1 - c.1 by omega, show j - 1 - (j - 1 - c.1) = c.1 by omega]

/-- For `j = 0`, `partitionFactorialProd` is `1`. -/
@[simp]
theorem partitionFactorialProd_zero (μ : YoungDiagram) :
    partitionFactorialProd 0 μ = 1 := by
  simp [partitionFactorialProd_def]

/-- For `j = 1`, `partitionFactorialProd` is `(μ.rowLen 0)!`. -/
@[simp]
theorem partitionFactorialProd_one (μ : YoungDiagram) :
    partitionFactorialProd 1 μ = (μ.rowLen 0).factorial := by
  simp [partitionFactorialProd_def]

/-- `partitionFactorialProd j μ` is always strictly positive. -/
theorem partitionFactorialProd_pos (j : ℕ) (μ : YoungDiagram) :
    0 < partitionFactorialProd j μ :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- `partitionFactorialProd j μ` is never zero. -/
theorem partitionFactorialProd_ne_zero (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ ≠ 0 :=
  (partitionFactorialProd_pos j μ).ne'

/-- Cast to `ℝ`, `partitionFactorialProd j μ` is strictly positive. -/
theorem partitionFactorialProd_cast_pos (j : ℕ) (μ : YoungDiagram) :
    0 < (partitionFactorialProd j μ : ℝ) :=
  Nat.cast_pos.mpr (partitionFactorialProd_pos j μ)

/-- Over any characteristic-zero semiring, `(partitionFactorialProd j μ : R) ≠ 0`. -/
theorem partitionFactorialProd_cast_ne_zero {R : Type*} [Semiring R] [CharZero R]
    (j : ℕ) (μ : YoungDiagram) : (partitionFactorialProd j μ : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (partitionFactorialProd_ne_zero j μ)

/-- Right scaling by `diag(0!, 1!, …, (n-1)!)` multiplies `finitePartitionMinor` by `C_λ`. -/
theorem finitePartitionMinor_mul_diagonal_factorial {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor (A * Matrix.diagonal fun c : Fin n ↦ (c.1.factorial : R))
        j i hji hin μ hμ =
      (partitionFactorialProd j μ : R) * finitePartitionMinor A j i hji hin μ hμ := by
  rw [finitePartitionMinor_mul_diagonal]
  congr 1
  rw [partitionFactorialProd_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp

/-- The **infinite Wronskian matrix** `W_{f, a}` of a system `f : Fin n → ℝ → ℝ` at `a : ℝ`,
with `(k, m)` entry `iteratedDeriv k (f m) a`. -/
noncomputable def infiniteWronskianAt {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) :
    Matrix ℕ (Fin n) ℝ :=
  Matrix.of fun k m ↦ iteratedDeriv k (f m) a

/-- Definitional unfolding of `infiniteWronskianAt`. -/
theorem infiniteWronskianAt_def {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) :
    infiniteWronskianAt f a = Matrix.of fun k m ↦ iteratedDeriv k (f m) a :=
  rfl

/-- Entry formula for `infiniteWronskianAt`. -/
@[simp, grind =]
theorem infiniteWronskianAt_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k : ℕ) (m : Fin n) :
    infiniteWronskianAt f a k m = iteratedDeriv k (f m) a :=
  rfl

/-- The **infinite Wronskian matrix** `W_f := W_{f, 0}` at `0`. -/
noncomputable def infiniteWronskian {n : ℕ} (f : Fin n → ℝ → ℝ) : Matrix ℕ (Fin n) ℝ :=
  infiniteWronskianAt f 0

/-- Definitional unfolding of `infiniteWronskian`. -/
theorem infiniteWronskian_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    infiniteWronskian f = infiniteWronskianAt f 0 :=
  rfl

/-- Entry formula for `infiniteWronskian`. -/
@[simp, grind =]
theorem infiniteWronskian_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) (m : Fin n) :
    infiniteWronskian f k m = iteratedDeriv k (f m) 0 :=
  rfl

/-- Entry formula for the transpose of `infiniteWronskianAt`. -/
@[simp, grind =]
theorem infiniteWronskianAt_transpose_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (m : Fin n)
    (k : ℕ) :
    (infiniteWronskianAt f a)ᵀ m k = iteratedDeriv k (f m) a :=
  rfl

/-- Entrywise row-shift identity for the infinite Wronskian of the `k`-th derivative system. -/
theorem infiniteWronskianAt_iteratedDeriv_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k r : ℕ)
    (m : Fin n) :
    infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a r m =
      infiniteWronskianAt f a (r + k) m := by
  simp only [infiniteWronskianAt_apply, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- Matrix row-shift identity for the infinite Wronskian of the `k`-th derivative system. -/
theorem infiniteWronskianAt_iteratedDeriv {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k : ℕ) :
    infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a =
      (infiniteWronskianAt f a).submatrix (fun r ↦ r + k) id := by
  ext r m
  exact infiniteWronskianAt_iteratedDeriv_apply f a k r m

/-- Matrix row-shift identity for `infiniteWronskian` at `0`. -/
theorem infiniteWronskian_iteratedDeriv {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) :
    infiniteWronskian (fun i ↦ iteratedDeriv k (f i)) =
      (infiniteWronskian f).submatrix (fun r ↦ r + k) id :=
  infiniteWronskianAt_iteratedDeriv f 0 k

/-- If `W_{f, a}` is totally nonnegative, then so is the Wronskian of every derivative system
`f_k = (f_1^{(k)}, …, f_n^{(k)})`. -/
theorem isTotallyNonnegRect_infiniteWronskianAt_iteratedDeriv {n : ℕ} {f : Fin n → ℝ → ℝ}
    {a : ℝ} (hf : (infiniteWronskianAt f a).IsTotallyNonnegRect) (k : ℕ) :
    (infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a).IsTotallyNonnegRect := by
  rw [infiniteWronskianAt_iteratedDeriv]
  exact hf.submatrix (fun r s hrs ↦ by omega) strictMono_id

/-- If `W_f` is totally nonnegative, then so is `W_{f_k}` for every `k : ℕ`. -/
theorem isTotallyNonnegRect_infiniteWronskian_iteratedDeriv {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    (infiniteWronskian (fun i ↦ iteratedDeriv k (f i))).IsTotallyNonnegRect :=
  isTotallyNonnegRect_infiniteWronskianAt_iteratedDeriv hf k

/-- Every partition minor `W_{f, a}^t [i, λ]` of a totally nonnegative infinite Wronskian is
nonnegative. -/
theorem infinitePartitionMinor_wronskian_nonneg {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ}
    (hf : (infiniteWronskianAt f a).IsTotallyNonnegRect) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (μ : YoungDiagram) :
    0 ≤ infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ :=
  infinitePartitionMinor_nonneg hf.transpose j i hji hin μ

/-- Determinant formula for `W_{f, a}^t [i, λ]` in terms of iterated derivatives. -/
theorem infinitePartitionMinor_infiniteWronskianAt_transpose_eq_det {n : ℕ}
    (f : Fin n → ℝ → ℝ) (a : ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ =
      (Matrix.of fun r s : Fin j ↦
        iteratedDeriv (μ.rowLen (j - 1 - s.1) + s.1)
          (f ⟨i - j + r.1, by omega⟩) a).det := by
  rw [infinitePartitionMinor_def]
  congr 1

/-- Reversing the derivative orders from decreasing beta-numbers `μ.betaNumber j s` to increasing
partition column indices introduces the sign `(-1) ^ (j * (j - 1) / 2)`. -/
theorem det_betaNumber_iteratedDeriv_eq_sign_mul_infinitePartitionMinor {n : ℕ}
    (f : Fin n → ℝ → ℝ) (a : ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    (Matrix.of fun s r : Fin j ↦
        iteratedDeriv (μ.betaNumber j s.1) (f ⟨i - j + r.1, by omega⟩) a).det =
      (-1 : ℝ) ^ (j * (j - 1) / 2) *
        infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ := by
  rw [infinitePartitionMinor_infiniteWronskianAt_transpose_eq_det]
  conv_rhs => rw [← Matrix.det_transpose]
  have hsub :
      (Matrix.of fun s r : Fin j ↦
          iteratedDeriv (μ.betaNumber j s.1) (f ⟨i - j + r.1, by omega⟩) a) =
        ((Matrix.of fun r s : Fin j ↦
            iteratedDeriv (μ.rowLen (j - 1 - s.1) + s.1)
              (f ⟨i - j + r.1, by omega⟩) a)ᵀ).submatrix Fin.revPerm id := by
    ext s r
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev, YoungDiagram.betaNumber_def]
    rw [show j - (s.1 + 1) = j - 1 - s.1 by omega, show j - 1 - (j - 1 - s.1) = s.1 by omega]
  rw [hsub, Matrix.det_permute, sign_fin_revPerm]
  simp [Units.val_pow_eq_pow_val]

end PartitionMinorsAndWronskian

/-! ### 7. Benchmark sanity checks -/

section Benchmarks

/-- The collocation matrix of the monomial basis `(1, x, …, x^{n-1})` is the Vandermonde
matrix. -/
theorem collocationMatrix_monomialBasis {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    collocationMatrix (fun m : Fin n ↦ fun t : R ↦ t ^ m.1) x = Matrix.vandermonde x :=
  rfl

/-- An exponential system `f_m(x) = exp(a_m x)` with strictly increasing frequencies `a` is
strictly totally positive on `ℝ`. -/
theorem isSTPSystemOn_exp_mul {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    IsSTPSystemOn (fun m x ↦ Real.exp (a m * x)) Set.univ := by
  intro x _ hx
  have hmat : collocationMatrix (fun m y ↦ Real.exp (a m * y)) x =
      Matrix.of fun i j ↦ Real.exp (x i * a j) := by
    ext i j
    simp [mul_comm]
  rw [hmat]
  exact Matrix.isTotallyPositive_exp_mul hx ha

/-- Non-vacuity benchmark for `n = 2`, `f = (1, id)` at `(1, 2)`: the `2 × 2` initial minor,
Wronskian minor, factorial constant, Schur evaluation, and rising Vandermonde determinant all equal
`1`, matching the `0`th-degree Maclaurin term. -/
theorem benchmark_linear_basis_fin_two :
    let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]
    let x : Fin 2 → ℝ := ![1, 2]
    initialMinor (collocationMatrix f x) 2 2 le_rfl le_rfl = 1 ∧
      infinitePartitionMinor (infiniteWronskian f)ᵀ 2 2 le_rfl le_rfl ⊥ = 1 ∧
      partitionFactorialProd 2 ⊥ = 1 ∧
      schurEval (⊥ : YoungDiagram) x = 1 ∧
      vandermondeDet x = 1 := by
  intro f x
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · rw [initialMinor_self, Matrix.det_fin_two]
    norm_num [f, x]
  · rw [infiniteWronskian_def, infinitePartitionMinor_infiniteWronskianAt_transpose_eq_det,
      Matrix.det_fin_two]
    simp [f]
  · simp [partitionFactorialProd_def, Fin.prod_univ_two]
  · rw [vandermondeDet_two]
    norm_num [x]

end Benchmarks

end Papers.arxiv_2601_19998
