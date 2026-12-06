module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakly Nonlinear Oscillatory Systems and Standard Form

This module formalizes the mathematical framework for weakly nonlinear oscillatory systems and
their variation-of-constants standard form from Rosemeier and Klein (`arXiv:2606.13807`),
under standard Lean axioms.

## Main declarations

* `WeaklyNonlinearSystem` and `harmonicOscillatorSystem`: real skew-symmetric linear-plus-nonlinear
  oscillatory systems and the two-dimensional harmonic oscillator benchmark.
* `linearField`, `weaklyNonlinearField`, `IsLinearOscillatorySol`, `IsWeaklyNonlinearSol`:
  vector fields and global trajectory predicates for the unperturbed linear and full weakly
  nonlinear systems.
* `skewSymmetric_inner_self_eq_zero`, `norm_sq_const_of_isLinearOscillatorySol`: orthogonality of
  skew-symmetric linear actions and exact conservation of squared Euclidean norm along linear
  oscillatory trajectories.
* `complexModalTerm`, `realModalTerm`, `complexModalTerm_im_eq_zero`,
  `realLinearModalSuperposition`, `isLinearOscillatorySol_realLinearModalSuperposition`: complex
  conjugate eigenmode pairs, proof that conjugate pairs are real-valued, multi-modal real linear
  superpositions, and verification that they solve the linear oscillatory system.
* `wkbPhase`, `unitWkbPhase`, `complexWkbModalTerm`, `complexWkbModalAnsatz`, `wkbModalAnsatz`,
  `complexWkbModalAnsatz_im_eq_zero`, `ofRealEuclid_wkbModalAnsatz`, `wkbModalAnsatz_const`,
  `wkbModalAnsatz_zero_amp`, `exists_wkbModalAnsatz_of_conjSymmetric`,
  `exists_wkbModalAnsatz_trajectory_of_conjSymmetric`: time-dependent WKB amplitude-phase ansatz,
  real-valuedness, reduction to linear modal superposition for constant parameters, phase
  non-uniqueness at vanishing amplitude, and polar coordinate surjectivity on conjugate-symmetric
  modal expansions.
* `variationOfConstantsMap`, `perturbedODEField`, `standardFormField`, `IsPerturbedODESol`,
  `IsStandardFormSol`, `isPerturbedODESol_iff_isStandardFormSol`: equivalence between perturbed
  linear differential equations and their variation-of-constants standard form via the matrix
  exponential.

## Source correspondence

* Section 2 (`Weakly nonlinear system and derivation of the transformation`):
  `WeaklyNonlinearSystem`, `linearField`, `weaklyNonlinearField`, `IsLinearOscillatorySol`,
  `IsWeaklyNonlinearSol`, `complexModalTerm`, `realModalTerm`, `realLinearModalSuperposition`,
  `isLinearOscillatorySol_realLinearModalSuperposition`, `wkbPhase`, `unitWkbPhase`,
  `wkbModalAnsatz`, `wkbModalAnsatz_const`, `wkbModalAnsatz_zero_amp`,
  `exists_wkbModalAnsatz_of_conjSymmetric`, and
  `exists_wkbModalAnsatz_trajectory_of_conjSymmetric`.
* Appendix A (`Standard form of a weakly nonlinear problem`): `variationOfConstantsMap`,
  `standardFormField`, `IsPerturbedODESol`, `IsStandardFormSol`, and
  `isPerturbedODESol_iff_isStandardFormSol`.

## Formalization Notes

None. Routine nondegeneracy hypotheses such as `eps ≠ 0` are stated explicitly where division by
`eps` occurs.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_13807

/-! ### Euclidean Embeddings and Weakly Nonlinear Systems -/

/-- Canonical embedding of coordinate vectors `Fin n → 𝕜` into `EuclideanSpace 𝕜 (Fin n)`. -/
abbrev toEuclid {𝕜 : Type*} {n : ℕ} (x : Fin n → 𝕜) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 x

/-- Componentwise complex conjugate of a vector in `EuclideanSpace ℂ (Fin n)`. -/
@[expose]
def conjEuclid {n : ℕ} (r : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toEuclid fun i => star (r i)

/-- Coordinate-wise evaluation of `conjEuclid`. -/
@[simp, grind =]
theorem conjEuclid_apply {n : ℕ} (r : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    conjEuclid r i = star (r i) := rfl

/-- Canonical embedding of `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℂ (Fin n)`. -/
@[expose]
def ofRealEuclid {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toEuclid fun i => (x i : ℂ)

/-- Coordinate-wise evaluation of `ofRealEuclid`. -/
@[simp, grind =]
theorem ofRealEuclid_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofRealEuclid x i = (x i : ℂ) := rfl

/-- Zero preservation for `ofRealEuclid`. -/
@[simp, grind =]
theorem ofRealEuclid_zero {n : ℕ} :
    ofRealEuclid (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp

/-- Additivity of `ofRealEuclid`. -/
@[simp, grind =]
theorem ofRealEuclid_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ofRealEuclid (x + y) = ofRealEuclid x + ofRealEuclid y := by ext i; simp

/-- Real scalar homogeneity of `ofRealEuclid`. -/
@[simp, grind =]
theorem ofRealEuclid_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ofRealEuclid (c • x) = (c : ℂ) • ofRealEuclid x := by ext i; simp

/-- Componentwise real part of a vector in `EuclideanSpace ℂ (Fin n)`. -/
@[expose]
def reEuclid {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toEuclid fun i => (z i).re

/-- Coordinate-wise evaluation of `reEuclid`. -/
@[simp, grind =]
theorem reEuclid_apply {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    reEuclid z i = (z i).re := rfl

/-- Left-inverse property of `reEuclid` on embedded real vectors. -/
@[simp, grind =]
theorem reEuclid_ofRealEuclid {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    reEuclid (ofRealEuclid x) = x := by ext i; simp

/-- Additivity of `reEuclid`. -/
@[simp, grind =]
theorem reEuclid_add {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    reEuclid (z + w) = reEuclid z + reEuclid w := by ext i; simp

/-- Real scalar homogeneity of `reEuclid`. -/
@[simp, grind =]
theorem reEuclid_smul_real {n : ℕ} (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    reEuclid (c • z) = c • reEuclid z := by ext i; simp

/-- A real weakly nonlinear oscillatory system on `EuclideanSpace ℝ (Fin n)` governed by a
skew-symmetric matrix `L` and a nonlinear vector field `N`. -/
@[ext]
structure WeaklyNonlinearSystem (n : ℕ) where
  /-- Skew-symmetric linear operator matrix governing the fast linear dynamics. -/
  L : Matrix (Fin n) (Fin n) ℝ
  /-- Skew-symmetry condition stating that the transpose equals the negation. -/
  skew_L : Lᵀ = -L
  /-- Nonlinear vector field perturbing the fast linear dynamics. -/
  N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)

attribute [simp] WeaklyNonlinearSystem.skew_L

/-- Two-dimensional harmonic oscillator system with skew-symmetric rotation matrix and zero
nonlinearity. -/
@[expose]
def harmonicOscillatorSystem : WeaklyNonlinearSystem 2 where
  L := !![0, 1; -1, 0]
  skew_L := by ext i j; fin_cases i <;> fin_cases j <;> simp
  N := 0

/-- Definitional equation for `harmonicOscillatorSystem`. -/
theorem harmonicOscillatorSystem_def :
    harmonicOscillatorSystem = ⟨!![0, 1; -1, 0], harmonicOscillatorSystem.skew_L, 0⟩ := rfl

/-- Linear matrix projection of `harmonicOscillatorSystem`. -/
@[simp, grind =]
theorem harmonicOscillatorSystem_L : harmonicOscillatorSystem.L = !![0, 1; -1, 0] := rfl

/-- Nonlinearity projection of `harmonicOscillatorSystem`. -/
@[simp, grind =]
theorem harmonicOscillatorSystem_N : harmonicOscillatorSystem.N = 0 := rfl

/-- Fast linear vector field `y ↦ (1 / eps) • toEuclid (sys.L *ᵥ y)`. -/
@[expose]
def linearField {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := (1 / eps) • toEuclid (sys.L *ᵥ y)

/-- Definitional equation for `linearField`. -/
theorem linearField_def {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearField sys eps y = (1 / eps) • toEuclid (sys.L *ᵥ y) := rfl

/-- Coordinate-wise evaluation of `linearField`. -/
@[simp, grind =]
theorem linearField_apply {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    linearField sys eps y i = (1 / eps) * (sys.L *ᵥ y) i := rfl

/-- Full vector field `y ↦ (1 / eps) • toEuclid (sys.L *ᵥ y) + sys.N y`. -/
@[expose]
def weaklyNonlinearField {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := linearField sys eps y + sys.N y

/-- Definitional equation for `weaklyNonlinearField`. -/
theorem weaklyNonlinearField_def {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    weaklyNonlinearField sys eps y = linearField sys eps y + sys.N y := rfl

/-- Coordinate-wise evaluation of `weaklyNonlinearField`. -/
@[simp, grind =]
theorem weaklyNonlinearField_apply {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    weaklyNonlinearField sys eps y i = (1 / eps) * (sys.L *ᵥ y) i + sys.N y i := rfl

/-- Predicate expressing that `y : ℝ → EuclideanSpace ℝ (Fin n)` solves the unperturbed linear
oscillatory system `y'(t) = (1 / eps) • toEuclid (sys.L *ᵥ y t)` for all real times `t`. -/
@[expose]
def IsLinearOscillatorySol {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop := ∀ t : ℝ, HasDerivAt y (linearField sys eps (y t)) t

/-- Definitional characterization of `IsLinearOscillatorySol`. -/
theorem isLinearOscillatorySol_def {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLinearOscillatorySol sys eps y ↔ ∀ t : ℝ, HasDerivAt y (linearField sys eps (y t)) t :=
  by rfl

/-- Characterization of `IsLinearOscillatorySol` via pointwise derivatives. -/
@[simp, grind =]
theorem isLinearOscillatorySol_iff {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLinearOscillatorySol sys eps y ↔ ∀ t : ℝ, HasDerivAt y (linearField sys eps (y t)) t :=
  by rfl

/-- Pointwise derivative evaluation for `IsLinearOscillatorySol`. -/
theorem isLinearOscillatorySol_apply {n : ℕ} {sys : WeaklyNonlinearSystem n} {eps : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : IsLinearOscillatorySol sys eps y) (t : ℝ) :
    HasDerivAt y (linearField sys eps (y t)) t := hy t

/-- Predicate expressing that `y : ℝ → EuclideanSpace ℝ (Fin n)` solves the weakly nonlinear
oscillatory system `y'(t) = (1 / eps) • toEuclid (sys.L *ᵥ y t) + sys.N (y t)` for all `t`. -/
@[expose]
def IsWeaklyNonlinearSol {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, HasDerivAt y (weaklyNonlinearField sys eps (y t)) t

/-- Definitional characterization of `IsWeaklyNonlinearSol`. -/
theorem isWeaklyNonlinearSol_def {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsWeaklyNonlinearSol sys eps y ↔
      ∀ t : ℝ, HasDerivAt y (weaklyNonlinearField sys eps (y t)) t := by rfl

/-- Characterization of `IsWeaklyNonlinearSol` via pointwise derivatives. -/
@[simp, grind =]
theorem isWeaklyNonlinearSol_iff {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsWeaklyNonlinearSol sys eps y ↔
      ∀ t : ℝ, HasDerivAt y (weaklyNonlinearField sys eps (y t)) t := by rfl

/-- Pointwise derivative evaluation for `IsWeaklyNonlinearSol`. -/
theorem isWeaklyNonlinearSol_apply {n : ℕ} {sys : WeaklyNonlinearSystem n} {eps : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : IsWeaklyNonlinearSol sys eps y) (t : ℝ) :
    HasDerivAt y (weaklyNonlinearField sys eps (y t)) t := hy t

/-! ### Skew-Symmetry Orthogonality and Norm Conservation -/

/-- For any real skew-symmetric matrix `L` and vector `y`, `toEuclid (L *ᵥ y)` is orthogonal
to `y` with respect to the real Euclidean inner product. -/
theorem skewSymmetric_inner_self_eq_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lᵀ = -L) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪toEuclid (L *ᵥ y), y⟫_ℝ = 0 := by
  have hskew : ∀ i j : Fin n, L i j = -L j i := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hL
    simpa [Matrix.transpose_apply] using hij
  have hsum :
      ⟪toEuclid (L *ᵥ y), y⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, L i j * y j * y i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Finset.sum_mul]
  have hneg :
      (∑ i : Fin n, ∑ j : Fin n, L i j * y j * y i) =
        -(∑ i : Fin n, ∑ j : Fin n, L i j * y j * y i) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, L i j * y j * y i)
          = ∑ j : Fin n, ∑ i : Fin n, L i j * y j * y i := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -(L j i * y i * y j) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hskew i j]; ring
      _ = -(∑ j : Fin n, ∑ i : Fin n, L j i * y i * y j) := by
          simp_rw [Finset.sum_neg_distrib]
  linarith

/-- The linear oscillatory vector field is everywhere orthogonal to the state vector. -/
@[simp, grind =]
theorem linearField_inner_self_eq_zero {n : ℕ} (sys : WeaklyNonlinearSystem n)
    (eps : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪linearField sys eps y, y⟫_ℝ = 0 := by
  rw [linearField_def, inner_smul_left, conj_trivial,
    skewSymmetric_inner_self_eq_zero sys.skew_L y, mul_zero]

/-- Any solution to the unperturbed linear oscillatory system conserves its squared Euclidean
norm `‖y t‖ ^ 2 = ‖y 0‖ ^ 2` for all times `t`. -/
theorem norm_sq_const_of_isLinearOscillatorySol {n : ℕ}
    {sys : WeaklyNonlinearSystem n} {eps : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsLinearOscillatorySol sys eps y) (t : ℝ) :
    ‖y t‖ ^ 2 = ‖y 0‖ ^ 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u => ‖y u‖ ^ 2) 0 s := by
    intro s
    have hs := (hy s).norm_sq
    rwa [real_inner_comm, linearField_inner_self_eq_zero, mul_zero] at hs
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

/-! ### Complex Spectral Modal Superposition -/

/-- Conjugate eigenmode pair `c * exp (I * (mu * t / eps)) • r +
star c * exp (-I * (mu * t / eps)) • conjEuclid r` in `EuclideanSpace ℂ (Fin n)`. -/
@[expose]
def complexModalTerm {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (c * Complex.exp (Complex.I * ((mu * t / eps : ℝ) : ℂ))) • r +
    (star c * Complex.exp (-Complex.I * ((mu * t / eps : ℝ) : ℂ))) • conjEuclid r

/-- Definitional equation for `complexModalTerm`. -/
theorem complexModalTerm_def {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) :
    complexModalTerm c mu eps t r =
      (c * Complex.exp (Complex.I * ((mu * t / eps : ℝ) : ℂ))) • r +
        (star c * Complex.exp (-Complex.I * ((mu * t / eps : ℝ) : ℂ))) • conjEuclid r := rfl

/-- Coordinate-wise evaluation of `complexModalTerm`. -/
theorem complexModalTerm_apply {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    complexModalTerm c mu eps t r i =
      c * Complex.exp (Complex.I * ((mu * t / eps : ℝ) : ℂ)) * r i +
        star c * Complex.exp (-Complex.I * ((mu * t / eps : ℝ) : ℂ)) * star (r i) := by
  simp [complexModalTerm, mul_assoc]

/-- Every conjugate eigenmode pair has vanishing imaginary part in each coordinate. -/
@[simp, grind =]
theorem complexModalTerm_im_eq_zero {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (complexModalTerm c mu eps t r i).im = 0 := by
  let z : ℂ := c * Complex.exp (Complex.I * ((mu * t / eps : ℝ) : ℂ)) * r i
  have hexp :
      Complex.exp (-Complex.I * ((mu * t / eps : ℝ) : ℂ)) =
        star (Complex.exp (Complex.I * ((mu * t / eps : ℝ) : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [neg_mul]
  have hconj :
      star c * Complex.exp (-Complex.I * ((mu * t / eps : ℝ) : ℂ)) * star (r i) = star z := by
    rw [hexp]; simp only [z, star_mul]; ring
  rw [complexModalTerm_apply, hconj, Complex.add_im, RCLike.star_def, Complex.conj_im,
    add_neg_cancel]

/-- Real vector in `EuclideanSpace ℝ (Fin n)` represented by a conjugate eigenmode pair. -/
@[expose]
def realModalTerm {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  reEuclid (complexModalTerm c mu eps t r)

/-- Definitional equation for `realModalTerm`. -/
theorem realModalTerm_def {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) :
    realModalTerm c mu eps t r = reEuclid (complexModalTerm c mu eps t r) := rfl

/-- Coordinate-wise evaluation of `realModalTerm`. -/
@[simp, grind =]
theorem realModalTerm_apply {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    realModalTerm c mu eps t r i = (complexModalTerm c mu eps t r i).re := rfl

/-- Embedding `realModalTerm` into `EuclideanSpace ℂ (Fin n)` recovers `complexModalTerm`. -/
@[simp, grind =]
theorem ofRealEuclid_realModalTerm {n : ℕ} (c : ℂ) (mu eps t : ℝ)
    (r : EuclideanSpace ℂ (Fin n)) :
    ofRealEuclid (realModalTerm c mu eps t r) = complexModalTerm c mu eps t r := by
  ext i; apply Complex.ext <;> simp

/-- Real multi-modal linear superposition consisting of a stationary zero-frequency mode
`a₀ • r₀` and `J` conjugate eigenmode pairs parameterized by frequencies `mu j`, amplitudes
`a j`, phase offsets `psi j`, and complex eigenvectors `r j`. -/
@[expose]
def realLinearModalSuperposition {n J : ℕ} (a₀ : ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu a psi : Fin J → ℝ) (r : Fin J → EuclideanSpace ℂ (Fin n))
    (eps t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  a₀ • r₀ + ∑ j : Fin J,
    realModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps t (r j)

/-- Definitional equation for `realLinearModalSuperposition`. -/
theorem realLinearModalSuperposition_def {n J : ℕ} (a₀ : ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu a psi : Fin J → ℝ) (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) :
    realLinearModalSuperposition a₀ r₀ mu a psi r eps t =
      a₀ • r₀ + ∑ j : Fin J,
        realModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps t (r j) :=
  rfl

/-- Coordinate-wise evaluation of `realLinearModalSuperposition`. -/
@[simp, grind =]
theorem realLinearModalSuperposition_apply {n J : ℕ} (a₀ : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (mu a psi : Fin J → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) (i : Fin n) :
    realLinearModalSuperposition a₀ r₀ mu a psi r eps t i =
      a₀ * r₀ i + ∑ j : Fin J,
        (complexModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ)))
          (mu j) eps t (r j) i).re := by
  simp [realLinearModalSuperposition, Finset.sum_apply]

private def reEuclidCLM (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := reEuclid
      map_add' := reEuclid_add
      map_smul' := reEuclid_smul_real }
    1
    (fun x => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ => ?_
      change (x i).re ^ 2 ≤ ‖x i‖ ^ 2
      have hle : (x i).re ^ 2 ≤ Complex.normSq (x i) := by
        rw [Complex.normSq_apply, ← sq, ← sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact hle.trans_eq (Complex.sq_norm (x i)).symm)

private theorem hasDerivAt_complexExp_mul_ofReal (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (ω * (s : ℂ))) (ω * Complex.exp (ω * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (ω * z))
      (Complex.exp (ω * (t : ℂ)) * ω) (t : ℂ) := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (ω * (t : ℂ))).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).const_mul ω)
  have h2 := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (h1.restrictScalars ℝ)
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  convert h2 using 1
  · rfl
  · simp [mul_comm]

private theorem reEuclid_map_mulVec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    reEuclid (toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ v)) = toEuclid (L *ᵥ reEuclid v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private theorem map_mulVec_conjEuclid {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ conjEuclid v) =
      conjEuclid (toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ v)) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private theorem hasDerivAt_complexModalTerm {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (c : ℂ) (mu : ℝ) (r : EuclideanSpace ℂ (Fin n))
    (hr : toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ r) = (Complex.I * (mu : ℂ)) • r)
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => complexModalTerm c mu eps s r)
      (((1 / eps : ℝ) : ℂ) •
        toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ complexModalTerm c mu eps t r)) t := by
  let ω : ℂ := Complex.I * ((mu / eps : ℝ) : ℂ)
  have harg : ∀ s : ℝ, Complex.I * ((mu * s / eps : ℝ) : ℂ) = ω * (s : ℂ) := by
    intro s; simp only [ω, Complex.ofReal_div, Complex.ofReal_mul]; ring
  have h1 : HasDerivAt (fun s : ℝ => (c * Complex.exp (ω * (s : ℂ))) • r)
      ((c * ω * Complex.exp (ω * (t : ℂ))) • r) t := by
    convert ((hasDerivAt_complexExp_mul_ofReal ω t).const_mul c).smul_const r using 1; congr 1; ring
  have h2 : HasDerivAt (fun s : ℝ => (star c * Complex.exp ((-ω) * (s : ℂ))) • conjEuclid r)
      ((star c * (-ω) * Complex.exp ((-ω) * (t : ℂ))) • conjEuclid r) t := by
    convert ((hasDerivAt_complexExp_mul_ofReal (-ω) t).const_mul (star c)).smul_const
      (conjEuclid r) using 1; congr 1; ring
  have hsum : HasDerivAt (fun s => complexModalTerm c mu eps s r)
      ((c * ω * Complex.exp (ω * (t : ℂ))) • r +
        (star c * (-ω) * Complex.exp ((-ω) * (t : ℂ))) • conjEuclid r) t := by
    convert h1.add h2 using 1
    ext s i
    simp only [complexModalTerm, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      harg s, neg_mul]
  convert hsum using 1
  have hrconj : toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ conjEuclid r) =
      (-Complex.I * (mu : ℂ)) • conjEuclid r := by
    rw [map_mulVec_conjEuclid, hr]; ext i; simp [mul_comm]
  have hlin : toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ complexModalTerm c mu eps t r) =
      (c * Complex.exp (ω * (t : ℂ))) • toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ r) +
        (star c * Complex.exp ((-ω) * (t : ℂ))) •
          toEuclid (L.map (algebraMap ℝ ℂ) *ᵥ conjEuclid r) := by
    ext i
    simp only [complexModalTerm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, harg t, neg_mul,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_) <;> ring
  rw [hlin, hr, hrconj]; ext i
  simp only [ω, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one]
  field_simp [heps]

private theorem sum_apply_euclid {ι n : ℕ} (s : Finset (Fin ι))
    (f : Fin ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A real multi-modal linear superposition solves the unperturbed linear oscillatory system
`y'(t) = (1 / eps) • toEuclid (sys.L *ᵥ y t)` whenever `r₀` is in the kernel of `sys.L`,
each `r j` is an eigenvector of `sys.L` with eigenvalue `I * mu j`, and `eps ≠ 0`. -/
theorem isLinearOscillatorySol_realLinearModalSuperposition {n J : ℕ}
    (sys : WeaklyNonlinearSystem n) (a₀ : ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu a psi : Fin J → ℝ) (r : Fin J → EuclideanSpace ℂ (Fin n))
    (hr₀ : sys.L *ᵥ r₀ = 0)
    (hr : ∀ j : Fin J,
      toEuclid (sys.L.map (algebraMap ℝ ℂ) *ᵥ r j) = (Complex.I * (mu j : ℂ)) • r j)
    {eps : ℝ} (heps : eps ≠ 0) :
    IsLinearOscillatorySol sys eps (realLinearModalSuperposition a₀ r₀ mu a psi r eps) := by
  intro t
  have hzero : HasDerivAt (fun _ : ℝ => a₀ • r₀) (linearField sys eps (a₀ • r₀)) t := by
    have hlin0 : linearField sys eps (a₀ • r₀) = 0 := by
      ext i; simp [linearField, Matrix.mulVec_smul, hr₀]
    rw [hlin0]
    exact hasDerivAt_const t (a₀ • r₀)
  have hmodes : HasDerivAt (fun s : ℝ => ∑ j : Fin J,
      realModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps s (r j))
      (∑ j : Fin J, linearField sys eps
        (realModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps t (r j)))
      t := by
    convert HasDerivAt.sum (u := Finset.univ)
      (A := fun (j : Fin J) (s : ℝ) =>
        realModalTerm ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps s (r j))
      (fun j _ => ?_) using 1
    · ext s; simp only [Finset.sum_apply]
    · let cj : ℂ := (a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))
      have hc := hasDerivAt_complexModalTerm sys.L cj (mu j) (r j) (hr j) heps t
      have hre := HasFDerivAt.comp_hasDerivAt t
        ((reEuclidCLM n).hasFDerivAt (x := complexModalTerm cj (mu j) eps t (r j))) hc
      convert hre using 1
      · rfl
      · change linearField sys eps (realModalTerm cj (mu j) eps t (r j)) =
          reEuclid (((1 / eps : ℝ) : ℂ) •
            toEuclid (sys.L.map (algebraMap ℝ ℂ) *ᵥ complexModalTerm cj (mu j) eps t (r j)))
        rw [Complex.coe_smul, reEuclid_smul_real, reEuclid_map_mulVec, ← realModalTerm_def,
          ← linearField_def]
  have htot := hzero.add hmodes
  convert htot using 1
  · ext s; simp only [Pi.add_apply, realLinearModalSuperposition]
  · ext i
    rw [PiLp.add_apply, sum_apply_euclid]
    simp only [linearField_apply, realLinearModalSuperposition_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp

/-! ### Time-Dependent WKB Amplitude-Phase Ansatz -/

/-- Multi-modal WKB phase function `mu * t + eps * psi t`. -/
@[expose]
def wkbPhase (mu : ℝ) (psi : ℝ → ℝ) (eps t : ℝ) : ℝ := mu * t + eps * psi t

/-- Definitional equation for `wkbPhase`. -/
theorem wkbPhase_def (mu : ℝ) (psi : ℝ → ℝ) (eps t : ℝ) :
    wkbPhase mu psi eps t = mu * t + eps * psi t := rfl

/-- Evaluation of `wkbPhase`. -/
@[simp, grind =]
theorem wkbPhase_apply (mu : ℝ) (psi : ℝ → ℝ) (eps t : ℝ) :
    wkbPhase mu psi eps t = mu * t + eps * psi t := rfl

/-- Unit-frequency WKB phase function `t + eps * psi t`. -/
@[expose]
def unitWkbPhase (psi : ℝ → ℝ) (eps t : ℝ) : ℝ := t + eps * psi t

/-- Definitional equation for `unitWkbPhase`. -/
theorem unitWkbPhase_def (psi : ℝ → ℝ) (eps t : ℝ) :
    unitWkbPhase psi eps t = t + eps * psi t := rfl

/-- Evaluation of `unitWkbPhase`. -/
@[simp, grind =]
theorem unitWkbPhase_apply (psi : ℝ → ℝ) (eps t : ℝ) :
    unitWkbPhase psi eps t = t + eps * psi t := rfl

/-- `unitWkbPhase` coincides with `wkbPhase 1`. -/
theorem unitWkbPhase_eq_wkbPhase_one (psi : ℝ → ℝ) (eps t : ℝ) :
    unitWkbPhase psi eps t = wkbPhase 1 psi eps t := by simp

/-- Single complex conjugate eigenmode pair with time-dependent amplitude and phase. -/
@[expose]
def complexWkbModalTerm {n : ℕ} (a : ℝ → ℝ) (mu : ℝ) (psi : ℝ → ℝ)
    (r : EuclideanSpace ℂ (Fin n)) (eps t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  complexModalTerm (a t : ℂ) (wkbPhase mu psi eps t) eps 1 r

/-- Coordinate-wise evaluation of `complexWkbModalTerm`. -/
theorem complexWkbModalTerm_apply {n : ℕ} (a : ℝ → ℝ) (mu : ℝ) (psi : ℝ → ℝ)
    (r : EuclideanSpace ℂ (Fin n)) (eps t : ℝ) (i : Fin n) :
    complexWkbModalTerm a mu psi r eps t i =
      (a t : ℂ) * Complex.exp (Complex.I * ((wkbPhase mu psi eps t / eps : ℝ) : ℂ)) * r i +
        (a t : ℂ) * Complex.exp (-Complex.I * ((wkbPhase mu psi eps t / eps : ℝ) : ℂ)) *
          star (r i) := by
  simp [complexWkbModalTerm, complexModalTerm_apply]

/-- Complex-valued time-dependent multi-modal WKB ansatz prior to taking real parts. -/
@[expose]
def complexWkbModalAnsatz {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  (a₀ t : ℂ) • ofRealEuclid r₀ +
    ∑ j : Fin J, complexWkbModalTerm (a j) (mu j) (psi j) (r j) eps t

/-- Coordinate-wise evaluation of `complexWkbModalAnsatz`. -/
theorem complexWkbModalAnsatz_apply {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) (i : Fin n) :
    complexWkbModalAnsatz a₀ r₀ mu a psi r eps t i =
      (a₀ t : ℂ) * (r₀ i : ℂ) +
        ∑ j : Fin J, complexWkbModalTerm (a j) (mu j) (psi j) (r j) eps t i := by
  simp [complexWkbModalAnsatz, Finset.sum_apply]

/-- Every component of the complex WKB modal superposition has vanishing imaginary part. -/
@[simp, grind =]
theorem complexWkbModalAnsatz_im_eq_zero {n J : ℕ} (a₀ : ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) (i : Fin n) :
    (complexWkbModalAnsatz a₀ r₀ mu a psi r eps t i).im = 0 := by
  rw [complexWkbModalAnsatz_apply, Complex.add_im, Complex.im_sum]
  simp [complexWkbModalTerm]

/-- Time-dependent real-valued multi-modal WKB amplitude-phase ansatz. -/
@[expose]
def wkbModalAnsatz {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  reEuclid (complexWkbModalAnsatz a₀ r₀ mu a psi r eps t)

/-- Definitional equation for `wkbModalAnsatz`. -/
theorem wkbModalAnsatz_def {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) :
    wkbModalAnsatz a₀ r₀ mu a psi r eps t =
      reEuclid (complexWkbModalAnsatz a₀ r₀ mu a psi r eps t) := rfl

/-- Coordinate-wise evaluation of `wkbModalAnsatz`. -/
@[simp, grind =]
theorem wkbModalAnsatz_apply {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) (i : Fin n) :
    wkbModalAnsatz a₀ r₀ mu a psi r eps t i =
      (complexWkbModalAnsatz a₀ r₀ mu a psi r eps t i).re := rfl

/-- Embedding `wkbModalAnsatz` into `EuclideanSpace ℂ (Fin n)` recovers the complex ansatz. -/
@[simp, grind =]
theorem ofRealEuclid_wkbModalAnsatz {n J : ℕ} (a₀ : ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (mu : Fin J → ℝ) (a psi : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ) :
    ofRealEuclid (wkbModalAnsatz a₀ r₀ mu a psi r eps t) =
      complexWkbModalAnsatz a₀ r₀ mu a psi r eps t := by
  ext i; apply Complex.ext <;> simp

/-- For time-independent amplitudes and phases and nonzero `eps`, the time-dependent WKB modal
ansatz reduces to `realLinearModalSuperposition`. -/
theorem wkbModalAnsatz_const {n J : ℕ} (a₀ : ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu a psi : Fin J → ℝ) (r : Fin J → EuclideanSpace ℂ (Fin n))
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    wkbModalAnsatz (fun _ => a₀) r₀ mu (fun j _ => a j) (fun j _ => psi j) r eps t =
      realLinearModalSuperposition a₀ r₀ mu a psi r eps t := by
  have hinj : Function.Injective (ofRealEuclid (n := n)) := by
    intro x y hxy; ext i; simpa using congrArg (fun v => (v i).re) hxy
  apply hinj
  rw [ofRealEuclid_wkbModalAnsatz]
  ext i
  simp only [complexWkbModalAnsatz_apply, ofRealEuclid_apply, realLinearModalSuperposition_apply,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := congrArg (fun v => v i) (ofRealEuclid_realModalTerm
    ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) (mu j) eps t (r j))
  simp only [ofRealEuclid_apply, realModalTerm_apply] at hi
  rw [hi, complexModalTerm_apply, complexWkbModalTerm_apply]
  have hphase : ((wkbPhase (mu j) (fun _ => psi j) eps t / eps : ℝ) : ℂ) =
      (psi j : ℂ) + ((mu j * t / eps : ℝ) : ℂ) := by
    simp only [wkbPhase_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
    field_simp [heps]; ring
  have hstar : star ((a j : ℂ) * Complex.exp (Complex.I * (psi j : ℂ))) =
      (a j : ℂ) * Complex.exp (-Complex.I * (psi j : ℂ)) := by
    rw [star_mul, RCLike.star_def, ← Complex.exp_conj]; simp [neg_mul]; ring
  rw [hphase, hstar]
  simp only [mul_add, Complex.exp_add]
  ring

/-- Phase non-uniqueness of the WKB ansatz: whenever `a j t = 0`, modifying `psi j` leaves
`wkbModalAnsatz` unchanged. -/
theorem wkbModalAnsatz_zero_amp {n J : ℕ} (a₀ : ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin n))
    (mu : Fin J → ℝ) (a psi psi' : Fin J → ℝ → ℝ)
    (r : Fin J → EuclideanSpace ℂ (Fin n)) (eps t : ℝ)
    (h : ∀ j, a j t = 0 ∨ psi j t = psi' j t) :
    wkbModalAnsatz a₀ r₀ mu a psi r eps t = wkbModalAnsatz a₀ r₀ mu a psi' r eps t := by
  ext i
  simp only [wkbModalAnsatz_apply, complexWkbModalAnsatz_apply, Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with haj | hpsij
  · simp [complexWkbModalTerm_apply, haj]
  · simp [complexWkbModalTerm_apply, wkbPhase_apply, hpsij]

private lemma complex_polar_conj_pair (z : ℂ) (v : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) * v +
      (‖z‖ : ℂ) * Complex.exp (-Complex.I * (z.arg : ℂ)) * star v =
      z * v + star z * star v := by
  have hz : (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
    rw [mul_comm Complex.I (z.arg : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hzc : (‖z‖ : ℂ) * Complex.exp (-Complex.I * (z.arg : ℂ)) = star z := by
    have hst := congrArg star hz
    rw [star_mul, RCLike.star_def, ← Complex.exp_conj] at hst
    rw [mul_comm]
    simpa [neg_mul] using hst
  rw [hz, hzc]

/-- Polar coordinate surjectivity for `wkbModalAnsatz` (`eps ≠ 0`): every real state
`y : EuclideanSpace ℝ (Fin n)` admitting a conjugate-symmetric modal expansion
`ofRealEuclid y = c₀ • ofRealEuclid r₀ + ∑ j, (c j • r j + star (c j) • conjEuclid (r j))`
is represented identically at time `t` by non-negative polar amplitudes `a j ≥ 0` and phases
`psi j`. -/
theorem exists_wkbModalAnsatz_of_conjSymmetric {n J : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {c₀ : ℝ} {r₀ : EuclideanSpace ℝ (Fin n)}
    (mu : Fin J → ℝ) {c : Fin J → ℂ} {r : Fin J → EuclideanSpace ℂ (Fin n)}
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ)
    (hy : ofRealEuclid y =
      (c₀ : ℂ) • ofRealEuclid r₀ +
        ∑ j : Fin J, (c j • r j + star (c j) • conjEuclid (r j))) :
    ∃ (a psi : Fin J → ℝ), (∀ j, 0 ≤ a j) ∧
      y = wkbModalAnsatz (fun _ => c₀) r₀ mu (fun j _ => a j) (fun j _ => psi j) r eps t := by
  refine ⟨fun j => ‖c j‖, fun j => (c j).arg - mu j * t / eps, fun j => norm_nonneg (c j), ?_⟩
  have hinj : Function.Injective (ofRealEuclid (n := n)) := fun u v huv => by
    ext i; simpa using congrArg (fun w => (w i).re) huv
  apply hinj
  rw [ofRealEuclid_wkbModalAnsatz, hy]
  ext i
  simp only [complexWkbModalAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, ofRealEuclid_apply,
    WithLp.ofLp_sum, Finset.sum_apply, conjEuclid_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexWkbModalTerm_apply]
  have hphase : wkbPhase (mu j) (fun _ => (c j).arg - mu j * t / eps) eps t / eps = (c j).arg := by
    rw [wkbPhase_apply]
    field_simp [heps]
    ring
  rw [hphase]
  exact (complex_polar_conj_pair (c j) (r j i)).symm

/-- Trajectory polar coordinate surjectivity for `wkbModalAnsatz` (`eps ≠ 0`): every real
trajectory `y : ℝ → EuclideanSpace ℝ (Fin n)` admitting time-dependent conjugate-symmetric modal
coefficients `(c₀ t, c · t)` is represented identically across all `t : ℝ` by non-negative polar
amplitudes `a j t ≥ 0` and phase functions `psi j t`. -/
theorem exists_wkbModalAnsatz_trajectory_of_conjSymmetric {n J : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {c₀ : ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin n)}
    (mu : Fin J → ℝ) {c : Fin J → ℝ → ℂ} {r : Fin J → EuclideanSpace ℂ (Fin n)}
    {eps : ℝ} (heps : eps ≠ 0)
    (hy : ∀ t : ℝ, ofRealEuclid (y t) =
      (c₀ t : ℂ) • ofRealEuclid r₀ +
        ∑ j : Fin J, (c j t • r j + star (c j t) • conjEuclid (r j))) :
    ∃ (a psi : Fin J → ℝ → ℝ), (∀ j t, 0 ≤ a j t) ∧
      ∀ t : ℝ, y t = wkbModalAnsatz c₀ r₀ mu a psi r eps t := by
  refine ⟨fun j t => ‖c j t‖, fun j t => (c j t).arg - mu j * t / eps,
    fun j t => norm_nonneg (c j t), fun t => ?_⟩
  have hinj : Function.Injective (ofRealEuclid (n := n)) := fun u v huv => by
    ext i; simpa using congrArg (fun w => (w i).re) huv
  apply hinj
  rw [ofRealEuclid_wkbModalAnsatz, hy t]
  ext i
  simp only [complexWkbModalAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, ofRealEuclid_apply,
    WithLp.ofLp_sum, Finset.sum_apply, conjEuclid_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexWkbModalTerm_apply]
  have hphase :
      wkbPhase (mu j) (fun s => (c j s).arg - mu j * s / eps) eps t / eps = (c j t).arg := by
    rw [wkbPhase_apply]
    field_simp [heps]
    ring
  rw [hphase]
  exact (complex_polar_conj_pair (c j t) (r j i)).symm

/-! ### Appendix A: Variation of Constants and Standard Form -/

/-- Variation-of-constants coordinate map `t ↦ NormedSpace.exp (t • A) *ᵥ w t`. -/
@[expose]
def variationOfConstantsMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ := NormedSpace.exp (t • A) *ᵥ w t

/-- Definitional equation for `variationOfConstantsMap`. -/
theorem variationOfConstantsMap_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : ℝ → Fin n → ℝ) (t : ℝ) :
    variationOfConstantsMap A w t = NormedSpace.exp (t • A) *ᵥ w t := rfl

/-- Evaluation of `variationOfConstantsMap`. -/
@[simp, grind =]
theorem variationOfConstantsMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : ℝ → Fin n → ℝ) (t : ℝ) :
    variationOfConstantsMap A w t = NormedSpace.exp (t • A) *ᵥ w t := rfl

/-- Vector field `u ↦ A *ᵥ u + eps • f u t eps` of the perturbed linear ODE. -/
@[expose]
def perturbedODEField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (u : Fin n → ℝ) (t eps : ℝ) : Fin n → ℝ :=
  A *ᵥ u + eps • f u t eps

/-- Definitional equation for `perturbedODEField`. -/
theorem perturbedODEField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (u : Fin n → ℝ) (t eps : ℝ) :
    perturbedODEField A f u t eps = A *ᵥ u + eps • f u t eps := rfl

/-- Evaluation of `perturbedODEField`. -/
@[simp, grind =]
theorem perturbedODEField_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (u : Fin n → ℝ) (t eps : ℝ) :
    perturbedODEField A f u t eps = A *ᵥ u + eps • f u t eps := rfl

/-- Transformed vector field `w ↦ eps • (NormedSpace.exp ((-t) • A) *ᵥ
f (NormedSpace.exp (t • A) *ᵥ w) t eps)` of the variation-of-constants standard form. -/
@[expose]
def standardFormField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (w : Fin n → ℝ) (t eps : ℝ) : Fin n → ℝ :=
  eps • (NormedSpace.exp ((-t) • A) *ᵥ f (NormedSpace.exp (t • A) *ᵥ w) t eps)

/-- Definitional equation for `standardFormField`. -/
theorem standardFormField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (w : Fin n → ℝ) (t eps : ℝ) :
    standardFormField A f w t eps =
      eps • (NormedSpace.exp ((-t) • A) *ᵥ f (NormedSpace.exp (t • A) *ᵥ w) t eps) := rfl

/-- Evaluation of `standardFormField`. -/
@[simp, grind =]
theorem standardFormField_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (w : Fin n → ℝ) (t eps : ℝ) :
    standardFormField A f w t eps =
      eps • (NormedSpace.exp ((-t) • A) *ᵥ f (NormedSpace.exp (t • A) *ᵥ w) t eps) := rfl

/-- Predicate expressing that `u` solves `u'(t) = A *ᵥ u t + eps • f (u t) t eps` with
initial value `u 0 = u₀`. -/
@[expose]
def IsPerturbedODESol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ)
    (u : ℝ → Fin n → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt u (perturbedODEField A f (u t) t eps) t

/-- Definitional characterization of `IsPerturbedODESol`. -/
theorem isPerturbedODESol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ) (u : ℝ → Fin n → ℝ) :
    IsPerturbedODESol A f eps u₀ u ↔
      u 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt u (perturbedODEField A f (u t) t eps) t := Iff.rfl

/-- Characterization of `IsPerturbedODESol` via initial value and pointwise derivatives. -/
@[simp, grind =]
theorem isPerturbedODESol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ) (u : ℝ → Fin n → ℝ) :
    IsPerturbedODESol A f eps u₀ u ↔
      u 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt u (perturbedODEField A f (u t) t eps) t := Iff.rfl

/-- Predicate expressing that `w` solves the standard-form ODE with initial value `w 0 = u₀`. -/
@[expose]
def IsStandardFormSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ)
    (w : ℝ → Fin n → ℝ) : Prop :=
  w 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt w (standardFormField A f (w t) t eps) t

/-- Definitional characterization of `IsStandardFormSol`. -/
theorem isStandardFormSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ) (w : ℝ → Fin n → ℝ) :
    IsStandardFormSol A f eps u₀ w ↔
      w 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt w (standardFormField A f (w t) t eps) t := Iff.rfl

/-- Characterization of `IsStandardFormSol` via initial value and pointwise derivatives. -/
@[simp, grind =]
theorem isStandardFormSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ) (eps : ℝ) (u₀ : Fin n → ℝ) (w : ℝ → Fin n → ℝ) :
    IsStandardFormSol A f eps u₀ w ↔
      w 0 = u₀ ∧ ∀ t : ℝ, HasDerivAt w (standardFormField A f (w t) t eps) t := Iff.rfl

private theorem hasDerivAt_pi_iff {n : ℕ} {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ} {t : ℝ} :
    HasDerivAt g g' t ↔ ∀ i : Fin n, HasDerivAt (fun s => g s i) (g' i) t := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
  refine forall_congr' fun i => ?_
  rw [hasDerivAt_iff_hasFDerivAt, show (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.toSpanSingleton ℝ g') =
    ContinuousLinearMap.toSpanSingleton ℝ (g' i) from ContinuousLinearMap.ext fun _ => rfl]

private theorem hasDerivAt_mulVec {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi_iff]; intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  convert HasDerivAt.sum (u := Finset.univ) fun j _ =>
    (hM i j).mul ((hasDerivAt_pi_iff.mp hv) j) using 1
  ext s; simp

section FrobeniusHelpers
open scoped Matrix.Norms.Frobenius

private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun M => by
      change |M i j| ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private theorem hasDerivAt_exp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t :=
  HasFDerivAt.comp_hasDerivAt t (matrixEntryCLM i j).hasFDerivAt
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private theorem hasDerivAt_exp_neg_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • A) i j)
      ((NormedSpace.exp ((-t) • A) * (-A)) i j) t := by
  have hcomp := HasFDerivAt.comp_hasDerivAt t (matrixEntryCLM i j).hasFDerivAt
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t)
  simp only [neg_smul, smul_neg] at hcomp ⊢
  exact hcomp

end FrobeniusHelpers

/-- Equivalence between the perturbed linear ODE initial-value problem and its
variation-of-constants standard form under `u t = NormedSpace.exp (t • A) *ᵥ w t`. -/
theorem isPerturbedODESol_iff_isStandardFormSol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ)
    (eps : ℝ) (u₀ : Fin n → ℝ) (u w : ℝ → Fin n → ℝ)
    (huw : ∀ t : ℝ, u t = variationOfConstantsMap A w t) :
    IsPerturbedODESol A f eps u₀ u ↔ IsStandardFormSol A f eps u₀ w := by
  have hu0 : u 0 = w 0 := by simp [huw 0]
  have hwu : ∀ t : ℝ, w t = NormedSpace.exp ((-t) • A) *ᵥ u t := fun t => by
    rw [huw t, variationOfConstantsMap_apply, Matrix.mulVec_mulVec, neg_smul,
      Matrix.exp_neg_mul_exp, Matrix.one_mulVec]
  constructor
  · rintro ⟨hu_init, hu_deriv⟩
    refine ⟨hu0.symm.trans hu_init, fun t => ?_⟩
    have hprod := hasDerivAt_mulVec (hasDerivAt_exp_neg_smul_entry A t) (hu_deriv t)
    have hfun : (fun s => NormedSpace.exp ((-s) • A) *ᵥ u s) = w := funext fun s => (hwu s).symm
    rw [hfun] at hprod
    convert hprod using 1
    simp only [standardFormField_apply, perturbedODEField_apply, huw t,
      variationOfConstantsMap_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_neg]
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mulVec, neg_add_cancel_left]
  · rintro ⟨hw_init, hw_deriv⟩
    refine ⟨hu0.trans hw_init, fun t => ?_⟩
    have hprod := hasDerivAt_mulVec (hasDerivAt_exp_smul_entry A t) (hw_deriv t)
    have hfun : (fun s => NormedSpace.exp (s • A) *ᵥ w s) = u := funext fun s => (huw s).symm
    rw [hfun] at hprod
    convert hprod using 1
    simp only [perturbedODEField_apply, standardFormField_apply, huw t,
      variationOfConstantsMap_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      neg_smul, Matrix.exp_mul_exp_neg, Matrix.one_mulVec]

/-! ### Benchmark Verification on the Harmonic Oscillator -/

/-- The complex vector `toEuclid ![(1 / √2 : ℂ), Complex.I / √2]` is an eigenvector of the
harmonic oscillator linear operator with eigenvalue `Complex.I * 1`. -/
theorem harmonicOscillatorSystem_eigenvec :
    toEuclid (harmonicOscillatorSystem.L.map (algebraMap ℝ ℂ) *ᵥ
        toEuclid ![(1 / √2 : ℂ), Complex.I / √2]) =
      (Complex.I * (1 : ℝ)) • toEuclid ![(1 / √2 : ℂ), Complex.I / √2] := by
  let v : EuclideanSpace ℂ (Fin 2) := toEuclid ![(1 / √2 : ℂ), Complex.I / √2]
  have h0 : (harmonicOscillatorSystem.L.map (algebraMap ℝ ℂ) *ᵥ v) 0 =
      ((Complex.I * (1 : ℝ)) • v) 0 := by
    have hs : (harmonicOscillatorSystem.L.map (algebraMap ℝ ℂ) *ᵥ v) 0 = Complex.I / ↑√2 := by
      simp [v, Matrix.mulVec, dotProduct]
    rw [hs]
    simp only [v, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      Complex.ofReal_one, mul_one]
    ring
  have h1 : (harmonicOscillatorSystem.L.map (algebraMap ℝ ℂ) *ᵥ v) 1 =
      ((Complex.I * (1 : ℝ)) • v) 1 := by
    have hs : (harmonicOscillatorSystem.L.map (algebraMap ℝ ℂ) *ᵥ v) 1 = -(1 / ↑√2 : ℂ) := by
      simp [v, Matrix.mulVec, dotProduct]
    rw [hs]
    simp only [v, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Complex.ofReal_one, mul_one]
    calc -(1 / ↑√2 : ℂ) = (Complex.I * Complex.I) * (1 / ↑√2) := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * (Complex.I / ↑√2) := by ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Single-mode linear modal superpositions on `harmonicOscillatorSystem` solve the linear
oscillatory equation for all `eps ≠ 0`. -/
theorem harmonicOscillatorSystem_linear_sol (a psi : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    IsLinearOscillatorySol harmonicOscillatorSystem eps
      (realLinearModalSuperposition 0 0 ![1] ![a] ![psi]
        ![toEuclid ![(1 / √2 : ℂ), Complex.I / √2]] eps) := by
  refine isLinearOscillatorySol_realLinearModalSuperposition harmonicOscillatorSystem
    0 0 ![1] ![a] ![psi] ![toEuclid ![(1 / √2 : ℂ), Complex.I / √2]]
    (by simp) (fun j => ?_) heps
  fin_cases j; exact harmonicOscillatorSystem_eigenvec

attribute [nolint defsWithUnderscore]
  IsLinearOscillatorySol IsPerturbedODESol IsStandardFormSol IsWeaklyNonlinearSol
  WeaklyNonlinearSystem.L WeaklyNonlinearSystem.N complexModalTerm complexWkbModalAnsatz
  complexWkbModalTerm conjEuclid harmonicOscillatorSystem linearField ofRealEuclid
  perturbedODEField reEuclid realLinearModalSuperposition realModalTerm standardFormField
  toEuclid unitWkbPhase variationOfConstantsMap weaklyNonlinearField wkbModalAnsatz wkbPhase

end Papers.arxiv_2606_13807
