module

/- Source paper attribution (adapted work):
   Adapted from: Changjian Xie, "Efficient Multigrid Methods for Semi-implicit
   Landau-Lifshitz Schemes in Micromagnetic Simulations", arXiv:2608.09102 (v1),
   https://arxiv.org/abs/2608.09102v1. Copyright (c) 2026 Changjian Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Landau–Lifshitz–Gilbert Governing Equations, Conservation Laws, and Helical Wave

Under standard Lean axioms, this module formalizes Section 2.0 of `arXiv:2608.09102v1`: the
pointwise 3D Landau–Lifshitz precession and Gilbert damping algebra (including its matrix
representation via `TauCeti.crossProductMatrix`), the spatial vector Laplacian and exchange energy
on `EuclideanSpace ℝ (Fin d)`, the undamped, damped, and full micromagnetic LLG PDE predicates,
unit-length conservation, unconditional exchange energy conservation and dissipation on rectangular
boxes under zero-flux (Neumann / stationary Dirichlet) or periodic boundary conditions, an
unconditional exact non-constant 1D helical spin-wave solution (`helicalWave1D`), and the full LLG
source field, stray field, and Permalloy dimensionless parameters.

## Main declarations

- **Pointwise LL algebra**: `llPrecession`, `llDamping`, `llRhs`, orthogonality to `m` and `h`,
  damping energy-dissipation sign, `cross_cross_eq`, componentwise formulas
  `llDamping_apply_zero/one/two`, `llPrecession_eq_neg_crossProductMatrix_mulVec`,
  `llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec`, and
  `posSemidef_neg_sq_crossProductMatrix`.
- **Spatial operators & PDEs**: `partialDeriv`, `gradSq`, `vecLaplacian`, `exchangeEnergy`,
  `IsUndampedLLSolution`, `IsDampedLLSolution`, `IsFullLLGSolution`, `euclideanBox`,
  `IsBoxPeriodic`, `IsZeroFluxBoxBC`, `isZeroFluxBoxBC_of_neumann`, `isZeroFluxBoxBC_of_dirichlet`.
- **Conservation & dissipation laws**: `dotProduct_self_const_of_llRhs`,
  `dotProduct_self_const_of_undampedLL`, `dotProduct_self_const_of_dampedLL`,
  `dotProduct_self_const_of_fullLLG`, `hasDerivAt_exchangeEnergy_undampedLL`,
  `exchangeEnergy_const_of_undampedLL`, `deriv_exchangeEnergy_dampedLL`,
  `deriv_exchangeEnergy_dampedLL_nonpos`.
- **Exact 1D helical spin wave**: `helicalWave1D`, `dotProduct_self_helicalWave1D`,
  `vecLaplacian_helicalWave1D`, `isUndampedLLSolution_helicalWave1D`, `gradSq_helicalWave1D`,
  `hasDerivAt_exchangeEnergy_helicalWave1D`, `helicalWave1D_nonconstant`.
- **Full LLG source, stray field & Permalloy constants**: `anisotropyField`, `llgSourceField`,
  `strayPotential`, `strayPotential_eq_neg_gradY`, `strayField`, `exchangeParam`,
  `anisotropyParam`, `permalloyCex`, `permalloyKu`, `permalloyMs`, and positivity lemmas.

## Source correspondence

From `draft1_simulation_v1.tex` (`arXiv:2608.09102v1`):
- Section 2 (undamped LL equation): `llPrecession`, `IsUndampedLLSolution`,
  `dotProduct_self_const_of_undampedLL`, `hasDerivAt_exchangeEnergy_undampedLL`,
  `exchangeEnergy_const_of_undampedLL`, `isUndampedLLSolution_helicalWave1D`.
- Section 2 (damped LL equation): `llDamping`, `llRhs`, `IsDampedLLSolution`,
  `dotProduct_self_const_of_dampedLL`, `deriv_exchangeEnergy_dampedLL`,
  `deriv_exchangeEnergy_dampedLL_nonpos`.
- Section 2 (exchange energy): `partialDeriv`, `gradSq`, `vecLaplacian`, `exchangeEnergy`.
- Section 2 (full LLG equation and stray field): `IsFullLLGSolution`, `anisotropyField`,
  `llgSourceField`, `strayPotential`, `strayField`, `exchangeParam`, `anisotropyParam`,
  `permalloyCex`, `permalloyKu`, `permalloyMs`.
- Section 2.1 (componentwise semi-implicit BDF1 expansion): `cross_cross_eq`,
  `llDamping_apply_zero`, `llDamping_apply_one`, `llDamping_apply_two`.
-/

public section

namespace Papers.arxiv_2608_09102

open MeasureTheory Matrix
open scoped Matrix

/-! ### Pointwise 3D Landau–Lifshitz precession and Gilbert damping algebra -/

section PointwiseAlgebra

/-- The gyromagnetic precession torque $-\boldsymbol{m} \times \boldsymbol{h}$ in $\mathbb{R}^3$. -/
@[expose, nolint defsWithUnderscore]
def llPrecession (m h : Fin 3 → ℝ) : Fin 3 → ℝ := -(m ⨯₃ h)

theorem llPrecession_def (m h : Fin 3 → ℝ) : llPrecession m h = -(m ⨯₃ h) := rfl

@[simp, grind =] theorem llPrecession_apply_zero (m h : Fin 3 → ℝ) :
    llPrecession m h 0 = -(m 1 * h 2 - m 2 * h 1) := rfl

@[simp, grind =] theorem llPrecession_apply_one (m h : Fin 3 → ℝ) :
    llPrecession m h 1 = -(m 2 * h 0 - m 0 * h 2) := rfl

@[simp, grind =] theorem llPrecession_apply_two (m h : Fin 3 → ℝ) :
    llPrecession m h 2 = -(m 0 * h 1 - m 1 * h 0) := rfl

/-- The Gilbert damping torque
$-\alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})$ in $\mathbb{R}^3$. -/
@[expose, nolint defsWithUnderscore]
def llDamping (α : ℝ) (m h : Fin 3 → ℝ) : Fin 3 → ℝ := -α • (m ⨯₃ (m ⨯₃ h))

theorem llDamping_def (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h = -α • (m ⨯₃ (m ⨯₃ h)) := rfl

/-- Full Landau–Lifshitz right-hand side:
$-\boldsymbol{m} \times \boldsymbol{h}
  - \alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})$. -/
@[expose, nolint defsWithUnderscore]
def llRhs (α : ℝ) (m h : Fin 3 → ℝ) : Fin 3 → ℝ := llPrecession m h + llDamping α m h

theorem llRhs_def (α : ℝ) (m h : Fin 3 → ℝ) :
    llRhs α m h = llPrecession m h + llDamping α m h := rfl

@[simp] theorem llDamping_zero_left (m h : Fin 3 → ℝ) : llDamping 0 m h = 0 := by
  simp [llDamping_def]

@[simp] theorem llRhs_zero_left (m h : Fin 3 → ℝ) : llRhs 0 m h = llPrecession m h := by
  simp [llRhs_def]

/-- Vector triple-product identity
$\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})
  = (\boldsymbol{m} \cdot \boldsymbol{h})\boldsymbol{m}
  - (\boldsymbol{m} \cdot \boldsymbol{m})\boldsymbol{h}$. -/
theorem cross_cross_eq (m h : Fin 3 → ℝ) :
    m ⨯₃ (m ⨯₃ h) = (dotProduct m h) • m - (dotProduct m m) • h := by
  ext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Component `0` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_zero (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 0 = -(m 1 ^ 2 + m 2 ^ 2) * h 0 + m 0 * m 1 * h 1 + m 0 * m 2 * h 2 := by
  simp [cross_apply]
  ring

/-- Component `1` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_one (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 1 = m 0 * m 1 * h 0 - (m 0 ^ 2 + m 2 ^ 2) * h 1 + m 1 * m 2 * h 2 := by
  simp [cross_apply]
  ring

/-- Component `2` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_two (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 2 = m 0 * m 2 * h 0 + m 1 * m 2 * h 1 - (m 0 ^ 2 + m 1 ^ 2) * h 2 := by
  simp [cross_apply]
  ring

/-- Component `0` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_zero (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 0 =
      -α * (-(m 1 ^ 2 + m 2 ^ 2) * h 0 + m 0 * m 1 * h 1 + m 0 * m 2 * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_zero]

/-- Component `1` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_one (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 1 =
      -α * (m 0 * m 1 * h 0 - (m 0 ^ 2 + m 2 ^ 2) * h 1 + m 1 * m 2 * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_one]

/-- Component `2` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_two (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 2 =
      -α * (m 0 * m 2 * h 0 + m 1 * m 2 * h 1 - (m 0 ^ 2 + m 1 ^ 2) * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_two]

/-- Precession torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llPrecession_self (m h : Fin 3 → ℝ) :
    dotProduct m (llPrecession m h) = 0 := by
  rw [llPrecession_def, dotProduct_neg, dot_self_cross, neg_zero]

/-- Gilbert damping torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llDamping_self (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct m (llDamping α m h) = 0 := by
  rw [llDamping_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- The full Landau–Lifshitz torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llRhs_self (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct m (llRhs α m h) = 0 := by
  rw [llRhs_def, dotProduct_add, dotProduct_llPrecession_self, dotProduct_llDamping_self, add_zero]

/-- Precession torque is orthogonal to the effective field $\boldsymbol{h}$. -/
@[simp] theorem dotProduct_field_llPrecession (m h : Fin 3 → ℝ) :
    dotProduct h (llPrecession m h) = 0 := by
  rw [llPrecession_def, dotProduct_neg, dot_cross_self, neg_zero]

/-- Energy dissipation pairing identity:
$\boldsymbol{h} \cdot \big(-\alpha\,\boldsymbol{m} \times
  (\boldsymbol{m} \times \boldsymbol{h})\big)
  = \alpha\,|\boldsymbol{m} \times \boldsymbol{h}|^2$. -/
theorem dotProduct_field_llDamping (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct h (llDamping α m h) = α * dotProduct (m ⨯₃ h) (m ⨯₃ h) := by
  rw [llDamping_def, dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    cross_cross_apply_zero, cross_cross_apply_one, cross_cross_apply_two,
    dotProduct, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- For non-negative damping $\alpha \ge 0$, Gilbert damping has non-negative pairing with
$\boldsymbol{h}$. -/
theorem dotProduct_field_llDamping_nonneg {α : ℝ} (hα : 0 ≤ α) (m h : Fin 3 → ℝ) :
    0 ≤ dotProduct h (llDamping α m h) := by
  rw [dotProduct_field_llDamping]
  rw [dotProduct, Fin.sum_univ_three]
  refine mul_nonneg hα ?_
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Effective-field pairing with the full Landau–Lifshitz torque reduces to the damping term. -/
theorem dotProduct_field_llRhs (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct h (llRhs α m h) = α * dotProduct (m ⨯₃ h) (m ⨯₃ h) := by
  rw [llRhs_def, dotProduct_add, dotProduct_field_llPrecession, zero_add,
    dotProduct_field_llDamping]

/-- Matrix representation of precession via the hat matrix `TauCeti.crossProductMatrix ℝ m`. -/
theorem llPrecession_eq_neg_crossProductMatrix_mulVec (m h : Fin 3 → ℝ) :
    llPrecession m h = -(TauCeti.crossProductMatrix ℝ m *ᵥ h) := by
  rw [llPrecession_def, TauCeti.crossProductMatrix_mulVec]

/-- Matrix representation of Gilbert damping via the squared hat matrix
`TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m`. -/
theorem llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h =
      -α • ((TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m) *ᵥ h) := by
  rw [llDamping_def, ← mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec]

/-- The matrix $-\widehat{\boldsymbol{m}}^2$ is symmetric. -/
theorem isHermitian_neg_sq_crossProductMatrix (m : Fin 3 → ℝ) :
    (-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
    Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg]

/-- The matrix $-\widehat{\boldsymbol{m}}^2$ is positive semidefinite over $\mathbb{R}$, with
quadratic form $\boldsymbol{v}^\top (-\widehat{\boldsymbol{m}}^2)\boldsymbol{v}
= |\boldsymbol{m} \times \boldsymbol{v}|^2 \ge 0$. -/
theorem posSemidef_neg_sq_crossProductMatrix (m : Fin 3 → ℝ) :
    (-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_neg_sq_crossProductMatrix m, fun v ↦ ?_⟩
  have hq : dotProduct (star v)
      ((-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)) *ᵥ v) =
      dotProduct (m ⨯₃ v) (m ⨯₃ v) := by
    have h1 := dotProduct_field_llDamping 1 m v
    rw [one_mul, llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec] at h1
    simpa only [star_trivial, neg_mulVec, neg_smul, one_smul] using h1
  rw [hq, dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

end PointwiseAlgebra

/-! ### Spatial derivatives, vector Laplacian, exchange energy, and PDE definitions -/

section SpatialOperatorsAndPDE

variable {d : ℕ}

/-- The `k`-th coordinate partial derivative of a scalar field on `EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialDeriv (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

theorem partialDeriv_def (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv k f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

@[simp, grind =] theorem partialDeriv_apply (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

/-- Squared Frobenius norm $|\nabla \boldsymbol{m}(x)|^2 = \sum_{c=0}^2 \sum_{k=0}^{d-1}
(\partial_k m_c(x))^2$ of the spatial gradient of a magnetization field. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gradSq (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m y c) x) ^ 2

theorem gradSq_def (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradSq m x = ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m y c) x) ^ 2 := rfl

/-- Non-negativity of the pointwise gradient energy density $|\nabla \boldsymbol{m}(x)|^2$. -/
theorem gradSq_nonneg (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gradSq m x := by
  rw [gradSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Componentwise spatial Laplacian
$(\Delta \boldsymbol{m})(x)_c = \sum_{k=0}^{d-1} \partial_k^2 m_c(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vecLaplacian (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin 3) : ℝ :=
  ∑ k : Fin d, partialDeriv k (partialDeriv k (fun y ↦ m y c)) x

theorem vecLaplacian_def (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin 3) :
    vecLaplacian m x c = ∑ k : Fin d, partialDeriv k (partialDeriv k (fun y ↦ m y c)) x := rfl

/-- Total micromagnetic exchange energy
$E(\boldsymbol{m}) = \frac{1}{2}\int_\Omega |\nabla \boldsymbol{m}(x)|^2\,dx$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exchangeEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, gradSq m x

theorem exchangeEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    exchangeEnergy Ω m = (1 / 2 : ℝ) * ∫ x in Ω, gradSq m x := rfl

/-- The exchange energy of any magnetization field is non-negative. -/
theorem exchangeEnergy_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : 0 ≤ exchangeEnergy Ω m := by
  rw [exchangeEnergy_def]
  have hint : 0 ≤ ∫ x in Ω, gradSq m x :=
    MeasureTheory.integral_nonneg fun x ↦ gradSq_nonneg m x
  positivity

/-- Solution predicate for the undamped Landau–Lifshitz equation
$\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta \boldsymbol{m}$
on $\Omega \times [0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsUndampedLLSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x) (llPrecession (m t x) (vecLaplacian (m t) x)) t

theorem isUndampedLLSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsUndampedLLSolution Ω T m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x) (llPrecession (m t x) (vecLaplacian (m t) x)) t := Iff.rfl

/-- Solution predicate for the damped Landau–Lifshitz equation
$\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta \boldsymbol{m}
  - \alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \Delta \boldsymbol{m})$
on $\Omega \times [0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsDampedLLSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x) (llRhs α (m t x) (vecLaplacian (m t) x)) t

theorem isDampedLLSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsDampedLLSolution Ω T α m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x) (llRhs α (m t x) (vecLaplacian (m t) x)) t := Iff.rfl

/-- Undamped Landau–Lifshitz is the $\alpha = 0$ specialization of the damped equation. -/
theorem isUndampedLLSolution_iff_isDampedLLSolution_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsUndampedLLSolution Ω T m ↔ IsDampedLLSolution Ω T 0 m := by
  simp only [isUndampedLLSolution_iff, isDampedLLSolution_iff, llRhs_zero_left]

/-- Solution predicate for the full nondimensionalized LLG equation
$\boldsymbol{m}_t = -\boldsymbol{m} \times (\epsilon \Delta \boldsymbol{m} + \boldsymbol{f})
  - \alpha\,\boldsymbol{m} \times
    (\boldsymbol{m} \times (\epsilon \Delta \boldsymbol{m} + \boldsymbol{f}))$
on $\Omega \times [0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsFullLLGSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T ε α : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x)
      (llRhs α (m t x) (ε • vecLaplacian (m t) x + f t x)) t

theorem isFullLLGSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T ε α : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsFullLLGSolution Ω T ε α f m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x)
          (llRhs α (m t x) (ε • vecLaplacian (m t) x + f t x)) t := Iff.rfl

end SpatialOperatorsAndPDE

/-! ### Unit-length conservation and exchange energy conservation / dissipation -/

section ConservationLaws

private lemma hasDerivAt_dotProduct_self_of_hasDerivAt {m : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hm : HasDerivAt m v t) :
    HasDerivAt (fun s ↦ dotProduct (m s) (m s)) (2 * dotProduct (m t) v) t := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s ↦ m s i) (v i) t :=
    fun i ↦ (hasDerivAt_pi.mp hm) i
  have hsq : ∀ i : Fin 3, HasDerivAt (fun s ↦ m s i * m s i) (2 * (m t i * v i)) t := fun i ↦ by
    have hmul := (hc i).mul (hc i)
    convert hmul using 1
    ring
  have hsum : HasDerivAt (fun s ↦ m s 0 * m s 0 + m s 1 * m s 1 + m s 2 * m s 2)
      (2 * (m t 0 * v 0) + 2 * (m t 1 * v 1) + 2 * (m t 2 * v 2)) t :=
    ((hsq 0).add (hsq 1)).add (hsq 2)
  have hfun : (fun s ↦ dotProduct (m s) (m s)) =
      fun s ↦ m s 0 * m s 0 + m s 1 * m s 1 + m s 2 * m s 2 :=
    funext fun s ↦ by rw [dotProduct, Fin.sum_univ_three]
  rw [hfun]
  convert hsum using 1
  rw [dotProduct, Fin.sum_univ_three]
  ring

private lemma const_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc 0 T, g t = g 0 := by
  have hdiff : DifferentiableOn ℝ g (Set.Icc 0 T) :=
    fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt
  have hf' : ∀ t ∈ Set.Icc 0 T, fderivWithin ℝ g (Set.Icc 0 T) t = 0 := by
    intro t ht
    have hderiv_eq : HasDerivWithinAt g 0 (Set.Icc 0 T) t := (hg t ht).hasDerivWithinAt
    by_cases huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t
    · rw [hderiv_eq.hasFDerivWithinAt.fderivWithin huniq]
      ext
      simp
    · rw [uniqueDiffWithinAt_iff_accPt] at huniq
      exact fderivWithin_zero_of_not_accPt huniq
  intro t ht
  exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hf' ht ⟨le_rfl, hT⟩

/-- **Pointwise unit-length conservation**: any trajectory `m : ℝ → Fin 3 → ℝ` satisfying
`m'(t) = llRhs α (m t) (h t)` on `[0, T]` (for arbitrary damping `α` and effective field `h`)
conserves `dotProduct (m t) (m t)` identically on `[0, T]`. -/
theorem dotProduct_self_const_of_llRhs {T α : ℝ} (hT : 0 ≤ T)
    {m h : ℝ → Fin 3 → ℝ}
    (hm : ∀ t ∈ Set.Icc 0 T, HasDerivAt m (llRhs α (m t) (h t)) t) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t) (m t) = dotProduct (m 0) (m 0) := by
  refine const_on_Icc_of_hasDerivAt_zero hT fun t ht ↦ ?_
  have h1 := hasDerivAt_dotProduct_self_of_hasDerivAt (hm t ht)
  rwa [dotProduct_llRhs_self, mul_zero] at h1

/-- Every solution of the undamped Landau–Lifshitz equation conserves pointwise length on
`[0, T]`. -/
theorem dotProduct_self_const_of_undampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hT : 0 ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution Ω T m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) := by
  refine dotProduct_self_const_of_llRhs (α := 0) hT (h := fun s ↦ vecLaplacian (m s) x) ?_
  intro t ht
  rw [llRhs_zero_left]
  exact hm x hx t ht

/-- Every solution of the damped Landau–Lifshitz equation conserves pointwise length on `[0, T]`. -/
theorem dotProduct_self_const_of_dampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T α : ℝ}
    (hT : 0 ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution Ω T α m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) :=
  dotProduct_self_const_of_llRhs hT (h := fun s ↦ vecLaplacian (m s) x) (hm x hx)

/-- Every solution of the full micromagnetic LLG equation conserves pointwise length on `[0, T]`. -/
theorem dotProduct_self_const_of_fullLLG {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T ε α : ℝ}
    (hT : 0 ≤ T) {f m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsFullLLGSolution Ω T ε α f m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) :=
  dotProduct_self_const_of_llRhs hT (h := fun s ↦ ε • vecLaplacian (m s) x + f s x) (hm x hx)

/-- Closed axis-aligned rectangular box $\{x \mid \forall i,\, a_i \le x_i \le b_i\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
def euclideanBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

theorem euclideanBox_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    euclideanBox a b = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := rfl

@[simp, grind =] theorem mem_euclideanBox_iff {d : ℕ} {a b x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

private lemma euclideanBox_eq_preimage_Icc {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    euclideanBox a b =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        Set.Icc (EuclideanSpace.equiv (Fin d) ℝ a) (EuclideanSpace.equiv (Fin d) ℝ b) := by
  ext x; simp only [mem_euclideanBox_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, forall_and]
  rfl

theorem isClosed_euclideanBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsClosed (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem isCompact_euclideanBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsCompact (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

theorem interior_euclideanBox {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    interior (euclideanBox a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have h1 : interior (euclideanBox a b) = e ⁻¹' interior (Set.Icc (e a) (e b)) := by
    rw [euclideanBox_eq_preimage_Icc]; exact (e.preimage_interior _).symm
  rw [h1, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc,
    Set.mem_Ioo, Set.mem_ofPred_eq]
  rfl

/-- Coordinatewise periodicity of `u : EuclideanSpace ℝ (Fin d) → F` relative to the rectangular
box `euclideanBox a b`. -/
@[expose, nolint defsWithUnderscore]
def IsBoxPeriodic {d : ℕ} {F : Type*} (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    u (x + (b i - a i) • EuclideanSpace.single i 1) = u x

theorem isBoxPeriodic_def {d : ℕ} {F : Type*} (a b : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → F) :
    IsBoxPeriodic a b u = ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      u (x + (b i - a i) • EuclideanSpace.single i 1) = u x := rfl

@[simp, grind =] theorem isBoxPeriodic_iff {d : ℕ} {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → F} :
    IsBoxPeriodic a b u ↔ ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      u (x + (b i - a i) • EuclideanSpace.single i 1) = u x := Iff.rfl

/-- Zero boundary flux on the faces of `euclideanBox a b` at time `t`: on each face
`x_k = a_k` or `x_k = b_k`, `(∂_k m_c)(t, x) * (∂_t m_c)(t, x) = 0`. Holds under either
homogeneous Neumann or stationary Dirichlet boundary conditions. -/
@[expose, nolint defsWithUnderscore]
def IsZeroFluxBoxBC {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) (t : ℝ) : Prop :=
  ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b →
    (x k = a k ∨ x k = b k) → ∀ c : Fin 3,
      partialDeriv k (fun y ↦ m t y c) x * deriv (fun s ↦ m s x c) t = 0

theorem isZeroFluxBoxBC_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) (t : ℝ) :
    IsZeroFluxBoxBC a b m t =
      (∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b →
        (x k = a k ∨ x k = b k) → ∀ c : Fin 3,
          partialDeriv k (fun y ↦ m t y c) x * deriv (fun s ↦ m s x c) t = 0) := rfl

/-- Homogeneous Neumann boundary conditions ($\partial_{\boldsymbol{n}} \boldsymbol{m} = 0$
on all box faces) imply `IsZeroFluxBoxBC`. -/
theorem isZeroFluxBoxBC_of_neumann {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ} {t : ℝ}
    (hN : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b →
      (x k = a k ∨ x k = b k) → ∀ c : Fin 3, partialDeriv k (fun y ↦ m t y c) x = 0) :
    IsZeroFluxBoxBC a b m t :=
  fun k x hx hface c ↦ by rw [hN k x hx hface c, zero_mul]

/-- Stationary Dirichlet boundary conditions ($\partial_t \boldsymbol{m} = 0$ on all box faces)
imply `IsZeroFluxBoxBC`. -/
theorem isZeroFluxBoxBC_of_dirichlet {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ} {t : ℝ}
    (hD : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b →
      (x k = a k ∨ x k = b k) → ∀ c : Fin 3, deriv (fun s ↦ m s x c) t = 0) :
    IsZeroFluxBoxBC a b m t :=
  fun k x hx hface c ↦ by rw [hD k x hx hface c, mul_zero]

private lemma hasDerivAt_uncurry_time {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ G s x) (fderiv ℝ (Function.uncurry G) (t, x) (1, 0)) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry G) (t, x) :=
    hG.differentiable one_ne_zero (t, x)
  have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hcomp : HasFDerivAt (fun s ↦ G s x)
      (fderiv ℝ (Function.uncurry G) (t, x) ∘L ContinuousLinearMap.inl ℝ ℝ E) t :=
    (show (Function.uncurry G ∘ fun s ↦ (s, x)) = fun s ↦ G s x from rfl) ▸
      hd.hasFDerivAt.comp t hinl
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hcomp.hasDerivAt

private lemma partialDeriv_eq_fderiv_uncurry {d : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (φ t) x =
      fderiv ℝ (Function.uncurry φ) (t, x) (0, EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry φ) (t, x) :=
    hφ.differentiable one_ne_zero (t, x)
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (φ t)
      (fderiv ℝ (Function.uncurry φ) (t, x) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (show (Function.uncurry φ ∘ fun y ↦ (t, y)) = φ t from funext fun _ ↦ rfl) ▸
      hd.hasFDerivAt.comp x hinr
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

private lemma deriv_partialDeriv_comm {d : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (i : Fin d) (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t ↦ partialDeriv i (φ t) x) t₀ =
      partialDeriv i (fun y ↦ deriv (fun t ↦ φ t y) t₀) x := by
  let DΦ := fderiv ℝ (Function.uncurry φ)
  have hDΦ_diff : DifferentiableAt ℝ DΦ (t₀, x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t₀, x)
  let et : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
  let ev_i : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
  let ev_t : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ et
  have hlhs_fun : (fun t ↦ partialDeriv i (φ t) x) = fun t ↦ ev_i (DΦ (t, x)) :=
    funext fun t ↦ partialDeriv_eq_fderiv_uncurry (hφ.of_le (by norm_num)) i t x
  have hlhs : HasDerivAt (fun t ↦ ev_i (DΦ (t, x))) (fderiv ℝ DΦ (t₀, x) et ei) t₀ := by
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, ev_i,
      ContinuousLinearMap.apply_apply, et] using
      ((ev_i.hasFDerivAt.comp (t₀, x) hDΦ_diff.hasFDerivAt).comp t₀ hinl).hasDerivAt
  have hrhs_fun : (fun y ↦ deriv (fun t ↦ φ t y) t₀) = fun y ↦ ev_t (DΦ (t₀, y)) :=
    funext fun y ↦ (hasDerivAt_uncurry_time (hφ.of_le (by norm_num)) t₀ y).deriv
  have hrhs : partialDeriv i (fun y ↦ ev_t (DΦ (t₀, y))) x = fderiv ℝ DΦ (t₀, x) ei et := by
    have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t₀, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t₀ x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt (fun y ↦ ev_t (DΦ (t₀, y)))
        ((ev_t.comp (fderiv ℝ DΦ (t₀, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (ev_t.hasFDerivAt.comp (t₀, x) hDΦ_diff.hasFDerivAt).comp x hinr
    rw [partialDeriv_apply, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ev_t,
      ContinuousLinearMap.apply_apply, ei]
  rw [hlhs_fun, hlhs.deriv, hrhs_fun, hrhs,
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq et ei]

private lemma hasDerivAt_integral_euclideanBox {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in euclideanBox a b, F t x)
      (∫ x in euclideanBox a b, deriv (fun t ↦ F t x) t₀) t₀ := by
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ fderiv ℝ (Function.uncurry F) (t, x) (1, 0)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      (hF.fderiv_right (m := 0) le_rfl).continuous
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall t₀ 1 ×ˢ euclideanBox a b
  have hK_cpt : IsCompact K := (isCompact_closedBall t₀ 1).prod (isCompact_euclideanBox a b)
  have hK_ne : K.Nonempty :=
    ⟨(t₀, a), Metric.mem_closedBall_self zero_le_one, fun i ↦ ⟨le_rfl, hab i⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_cpt.exists_isMaxOn hK_ne hF'_cont.norm.continuousOn
  simp_rw [show ∀ x, deriv (fun t ↦ F t x) t₀ = F' t₀ x from
    fun x ↦ (hasDerivAt_uncurry_time hF t₀ x).deriv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall t₀ 1)
    (bound := fun _ ↦ ‖Function.uncurry F' p₀‖) (Metric.closedBall_mem_nhds t₀ zero_lt_one)
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun _ ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (ae_restrict_mem (isClosed_euclideanBox a b).measurableSet).mono fun x hx t ht ↦
      isMaxOn_iff.mp hp₀ (t, x) ⟨ht, hx⟩
  · exact integrableOn_const (isCompact_euclideanBox a b).measure_lt_top.ne
  · exact Filter.Eventually.of_forall fun x t _ ↦ hasDerivAt_uncurry_time hF t x

private lemma contDiff_partialDeriv {d : ℕ} {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (partialDeriv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right hm)

private lemma continuous_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (partialDeriv i f) :=
  (contDiff_partialDeriv (m := 0) hf (by norm_num) i).continuous

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma euclideanSpace_single_apply {d : ℕ} (i j : Fin d) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin d)) j = if j = i then c else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma insertNth_upper_eq_lower_add_period {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) (y : Fin n → ℝ) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) (b i) y) =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) (a i) y) +
        (b i - a i) • EuclideanSpace.single i 1 := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private lemma integral_div_euclideanBox_eq_zero_of_face_eq {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {φ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (fun x ↦ φ x i))
    (hface : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b →
      x i = a i → φ (x + (b i - a i) • EuclideanSpace.single i 1) i = φ x i) :
    ∫ x in euclideanBox a b, ∑ i : Fin d, partialDeriv i (fun z ↦ φ z i) x = 0 := by
  cases d with
  | zero => simp
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = euclideanBox a b :=
      (euclideanBox_eq_preimage_Icc a b).symm
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ φ (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ φ z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hdiv_cont : Continuous (fun x ↦ ∑ i : Fin (n + 1), partialDeriv i (fun z ↦ φ z i) x) :=
      continuous_sum_finset _ fun i _ ↦ continuous_partialDeriv (hφ i) i
    have hdiv_int : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), partialDeriv i (fun z ↦ φ z i) x)
        (euclideanBox a b) volume :=
      hdiv_cont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    have hvol_eq : ∫ x in euclideanBox a b, ∑ i : Fin (n + 1), partialDeriv i (fun z ↦ φ z i) x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hvol_eq]
    have hdiv_eq : ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) =
        ∑ i : Fin (n + 1),
          ((∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL b i) y)) -
            ∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL a i) y)) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
        Set.countable_empty ?_ ?_ ?_
      · exact fun i ↦ ((hφ i).continuous.comp eL.symm.continuous).continuousOn
      · intro y _ i
        have hdi : DifferentiableAt ℝ (fun z ↦ φ z i) (eL.symm y) :=
          (hφ i).differentiable one_ne_zero (eL.symm y)
        exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) (isClosed_euclideanBox a b).measurableSet
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_)
    let x₀ := eL.symm (i.insertNth (α := fun _ ↦ ℝ) (a i) y)
    have hx₀_box : x₀ ∈ euclideanBox a b := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hval : x₀ j = a j := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j (a j) y
        rw [hval]; exact ⟨le_rfl, hab j⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        have hval : x₀ (i.succAbove k) = y k :=
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (a i) y k
        rw [hval]; exact ⟨hy.1 k, hy.2 k⟩
    have hx₀_face : x₀ i = a i := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (a i) y
    change φ (eL.symm (i.insertNth (b i) y)) i = φ x₀ i
    rw [insertNth_upper_eq_lower_add_period a b i y]
    exact hface i x₀ hx₀_box hx₀_face

private lemma green_first_identity_euclideanBox_scalar {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hface : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b → x i = a i →
      u (x + (b i - a i) • EuclideanSpace.single i 1) *
        partialDeriv i v (x + (b i - a i) • EuclideanSpace.single i 1) =
          u x * partialDeriv i v x) :
    (∫ x in euclideanBox a b, ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) +
      (∫ x in euclideanBox a b, u x * ∑ i : Fin d, partialDeriv i (partialDeriv i v) x) = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x i ↦ u x * partialDeriv i v x
  have hφ : ∀ i, ContDiff ℝ 1 (fun x ↦ φ x i) := fun i ↦
    hu.mul (contDiff_partialDeriv hv (by norm_num) i)
  have hdiv0 := integral_div_euclideanBox_eq_zero_of_face_eq hab hφ hface
  have hint1 : IntegrableOn (fun x ↦ ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x)
      (euclideanBox a b) volume := by
    have hcont : Continuous (fun x ↦ ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) :=
      continuous_sum_finset _ fun i _ ↦
        (continuous_partialDeriv hu i).mul
          (continuous_partialDeriv (hv.of_le (by norm_num)) i)
    exact hcont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn
      (fun x ↦ u x * ∑ i : Fin d, partialDeriv i (partialDeriv i v) x)
      (euclideanBox a b) volume := by
    have hcont : Continuous
        (fun x ↦ u x * ∑ i : Fin d, partialDeriv i (partialDeriv i v) x) :=
      hu.continuous.mul <| continuous_sum_finset _ fun i _ ↦
        continuous_partialDeriv (contDiff_partialDeriv (m := 1) hv (by norm_num) i) i
    exact hcont.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hpw : ∀ x, (∑ i : Fin d, partialDeriv i (fun z ↦ φ z i) x) =
      (∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) +
        u x * ∑ i : Fin d, partialDeriv i (partialDeriv i v) x := fun x ↦ by
    have hterm : ∀ i : Fin d, partialDeriv i (fun z ↦ φ z i) x =
        partialDeriv i u x * partialDeriv i v x + u x * partialDeriv i (partialDeriv i v) x :=
      fun i ↦ by
        have hdu : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
        have hdv : DifferentiableAt ℝ (partialDeriv i v) x :=
          (contDiff_partialDeriv (m := 1) hv (by norm_num) i).differentiable one_ne_zero x
        have hmul : HasFDerivAt (fun z ↦ u z * partialDeriv i v z)
            (u x • fderiv ℝ (partialDeriv i v) x + partialDeriv i v x • fderiv ℝ u x) x :=
          hdu.hasFDerivAt.mul hdv.hasFDerivAt
        change (fderiv ℝ (fun z ↦ u z * partialDeriv i v z) x) (EuclideanSpace.single i 1) =
          partialDeriv i u x * partialDeriv i v x + u x * partialDeriv i (partialDeriv i v) x
        rw [hmul.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_apply]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hpw] at hdiv0
  rwa [integral_add hint1 hint2] at hdiv0

private lemma hasDerivAt_exchangeEnergy_euclideanBox {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm_cd : ContDiff ℝ 2 (Function.uncurry m)) (t : ℝ)
    (hbc : IsZeroFluxBoxBC a b m t ∨ ∀ s, IsBoxPeriodic a b (m s)) :
    HasDerivAt (fun s ↦ exchangeEnergy (euclideanBox a b) (m s))
      (-∫ x in euclideanBox a b,
        dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t)) t := by
  have hm_c : ∀ c : Fin 3, ContDiff ℝ 2 (Function.uncurry fun s x ↦ m s x c) := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).contDiff.comp hm_cd
  have hpd_cd : ∀ c : Fin 3, ∀ k : Fin d, ContDiff ℝ 1
      (Function.uncurry fun s x ↦ partialDeriv k (fun y ↦ m s y c) x) := fun c k ↦ by
    rw [show (Function.uncurry fun s x ↦ partialDeriv k (fun y ↦ m s y c) x) =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) ∘
          fderiv ℝ (Function.uncurry fun s x ↦ m s x c) from
      funext fun p ↦ partialDeriv_eq_fderiv_uncurry ((hm_c c).of_le (by norm_num)) k p.1 p.2]
    exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
      ((hm_c c).fderiv_right (m := 1) (by norm_num))
  have hgrad_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ gradSq (m s) x) := by
    rw [show (Function.uncurry fun s x ↦ gradSq (m s) x) =
        fun p ↦ ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m p.1 y c) p.2) ^ 2 from
      funext fun p ↦ gradSq_def (m p.1) p.2]
    exact ContDiff.sum fun c _ ↦ ContDiff.sum fun k _ ↦ (hpd_cd c k).pow 2
  have hraw := (hasDerivAt_integral_euclideanBox hab hgrad_cd t).const_mul (1 / 2 : ℝ)
  have hderiv_comp : ∀ c : Fin 3, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s ↦ m s x c) t = deriv (fun s ↦ m s x) t c := fun c x ↦ by
    have hd : DifferentiableAt ℝ (fun s ↦ m s x) t :=
      (hasDerivAt_uncurry_time (hm_cd.of_le (by norm_num)) t x).differentiableAt
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c
      ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    exact hc.deriv
  have hpw_deriv : ∀ x, (1 / 2 : ℝ) * deriv (fun s ↦ gradSq (m s) x) t =
      ∑ c : Fin 3, ∑ k : Fin d,
        partialDeriv k (fun y ↦ deriv (fun s ↦ m s y) t c) x *
          partialDeriv k (fun y ↦ m t y c) x := fun x ↦ by
    have hd_ck : ∀ c : Fin 3, ∀ k : Fin d,
        HasDerivAt (fun s ↦ (partialDeriv k (fun y ↦ m s y c) x) ^ 2)
          (2 * partialDeriv k (fun y ↦ m t y c) x *
            deriv (fun s ↦ partialDeriv k (fun y ↦ m s y c) x) t) t := fun c k ↦ by
      have hdi := (hasDerivAt_uncurry_time (hpd_cd c k) t x).differentiableAt.hasDerivAt
      have hmul := hdi.mul hdi
      simp only [← sq] at hmul; convert hmul using 1; ring
    have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_ck c k
    rw [show (fun s ↦ gradSq (m s) x) =
        fun s ↦ ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m s y c) x) ^ 2 from
      funext fun s ↦ gradSq_def (m s) x, hd_sum.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deriv_partialDeriv_comm (hm_c c) k t x]
    simp_rw [hderiv_comp c]
    ring
  have hw_cd : ∀ c : Fin 3, ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ m s y) t c) := fun c ↦ by
    simp_rw [← hderiv_comp c]
    rw [show (fun y ↦ deriv (fun s ↦ m s y c) t) = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
          (fderiv ℝ (Function.uncurry fun s x ↦ m s x c) (t, y)) from
      funext fun y ↦ (hasDerivAt_uncurry_time ((hm_c c).of_le (by norm_num)) t y).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
      (((hm_c c).fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  have hm_t_cd : ∀ c : Fin 3, ContDiff ℝ 2 (fun y ↦ m t y c) := fun c ↦
    (hm_c c).comp (contDiff_const.prodMk contDiff_id)
  have hgreen_c : ∀ c : Fin 3,
      (∫ x in euclideanBox a b, ∑ k : Fin d,
          partialDeriv k (fun y ↦ deriv (fun s ↦ m s y) t c) x *
            partialDeriv k (fun y ↦ m t y c) x) =
        -∫ x in euclideanBox a b,
          deriv (fun s ↦ m s x) t c * vecLaplacian (m t) x c := fun c ↦ by
    have hface : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ euclideanBox a b → x i = a i →
        deriv (fun s ↦ m s (x + (b i - a i) • EuclideanSpace.single i 1)) t c *
          partialDeriv i (fun y ↦ m t y c)
            (x + (b i - a i) • EuclideanSpace.single i 1) =
        deriv (fun s ↦ m s x) t c * partialDeriv i (fun y ↦ m t y c) x := by
      intro i x hx hxa
      rcases hbc with hzf | hper
      · have hx_b : x + (b i - a i) • EuclideanSpace.single i (1 : ℝ) ∈ euclideanBox a b := by
          intro j
          by_cases hji : j = i
          · subst hji
            have hxj : (x + (b j - a j) • EuclideanSpace.single j (1 : ℝ)).ofLp j = b.ofLp j := by
              change x.ofLp j + (b.ofLp j - a.ofLp j) *
                (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = b.ofLp j
              rw [euclideanSpace_single_apply]; simp [hxa]
            change a.ofLp j ≤ (x + (b j - a j) • EuclideanSpace.single j (1 : ℝ)).ofLp j ∧
              (x + (b j - a j) • EuclideanSpace.single j (1 : ℝ)).ofLp j ≤ b.ofLp j
            rw [hxj]; exact ⟨hab j, le_rfl⟩
          · have hxj : (x + (b i - a i) • EuclideanSpace.single i (1 : ℝ)).ofLp j = x.ofLp j := by
              change x.ofLp j + (b.ofLp i - a.ofLp i) *
                (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = x.ofLp j
              rw [euclideanSpace_single_apply]; simp [hji]
            change a.ofLp j ≤ (x + (b i - a i) • EuclideanSpace.single i (1 : ℝ)).ofLp j ∧
              (x + (b i - a i) • EuclideanSpace.single i (1 : ℝ)).ofLp j ≤ b.ofLp j
            rw [hxj]; exact hx j
        have hx_b_face : (x + (b i - a i) • EuclideanSpace.single i (1 : ℝ)) i = b i := by
          change x.ofLp i + (b.ofLp i - a.ofLp i) *
            (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = b.ofLp i
          rw [euclideanSpace_single_apply]; simp [hxa]
        have h1 : partialDeriv i (fun y ↦ m t y c) x * deriv (fun s ↦ m s x c) t = 0 :=
          hzf i x hx (Or.inl hxa) c
        have h2 : partialDeriv i (fun y ↦ m t y c)
            (x + (b i - a i) • EuclideanSpace.single i 1) *
            deriv (fun s ↦ m s (x + (b i - a i) • EuclideanSpace.single i 1) c) t = 0 :=
          hzf i _ hx_b (Or.inr hx_b_face) c
        rw [← hderiv_comp c, ← hderiv_comp c, mul_comm _ (partialDeriv _ _ x), h1,
          mul_comm, h2]
      · have hdt_per : deriv (fun s ↦ m s (x + (b i - a i) • EuclideanSpace.single i 1)) t c =
            deriv (fun s ↦ m s x) t c := by
          rw [show (fun s ↦ m s (x + (b i - a i) • EuclideanSpace.single i 1)) =
            fun s ↦ m s x from funext fun s ↦ hper s i x]
        have hpd_per : partialDeriv i (fun y ↦ m t y c)
            (x + (b i - a i) • EuclideanSpace.single i 1) =
            partialDeriv i (fun y ↦ m t y c) x := by
          have hfun : (fun y ↦ m t (y + (b i - a i) • EuclideanSpace.single i 1) c) =
              fun y ↦ m t y c := funext fun y ↦ congrFun (hper t i y) c
          rw [partialDeriv_apply, partialDeriv_apply]
          have hcomp : HasFDerivAt
              (fun y ↦ m t (y + (b i - a i) • EuclideanSpace.single i 1) c)
              (fderiv ℝ (fun y ↦ m t y c) (x + (b i - a i) • EuclideanSpace.single i 1)) x := by
            have hdiff := (hm_t_cd c).differentiable (by norm_num)
              (x + (b i - a i) • EuclideanSpace.single i 1)
            have htrans : HasFDerivAt
                (fun y : EuclideanSpace ℝ (Fin d) ↦
                  y + (b i - a i) • EuclideanSpace.single i 1)
                (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
              (hasFDerivAt_id x).add_const _
            simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
              hdiff.hasFDerivAt.comp x htrans
          rw [← hcomp.fderiv, hfun]
        rw [hdt_per, hpd_per]
    have hgi := green_first_identity_euclideanBox_scalar hab (hw_cd c) (hm_t_cd c) hface
    change (∫ x in euclideanBox a b, ∑ k : Fin d,
        partialDeriv k (fun y ↦ deriv (fun s ↦ m s y) t c) x *
          partialDeriv k (fun y ↦ m t y c) x) +
      (∫ x in euclideanBox a b,
        deriv (fun s ↦ m s x) t c * vecLaplacian (m t) x c) = 0 at hgi
    linarith
  have hint_c : ∀ c : Fin 3, IntegrableOn
      (fun x ↦ ∑ k : Fin d, partialDeriv k (fun y ↦ deriv (fun s ↦ m s y) t c) x *
        partialDeriv k (fun y ↦ m t y c) x) (euclideanBox a b) volume := fun c ↦
    (continuous_sum_finset _ fun k _ ↦
      (continuous_partialDeriv (hw_cd c) k).mul
        (continuous_partialDeriv ((hm_t_cd c).of_le (by norm_num)) k)
      ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have hint_lap_c : ∀ c : Fin 3, IntegrableOn
      (fun x ↦ deriv (fun s ↦ m s x) t c * vecLaplacian (m t) x c)
      (euclideanBox a b) volume := fun c ↦
    ((hw_cd c).continuous.mul <| continuous_sum_finset _ fun k _ ↦
      continuous_partialDeriv (contDiff_partialDeriv (m := 1) (hm_t_cd c) (by norm_num) k) k
        ).continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
  have int_sum3 : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ c, IntegrableOn (f c) (euclideanBox a b) volume) →
      (∫ x in euclideanBox a b, ∑ c : Fin 3, f c x) =
        ∑ c : Fin 3, ∫ x in euclideanBox a b, f c x := fun f hf ↦ by
    have h01 : ∫ x in euclideanBox a b, (f 0 + f 1) x =
        (∫ x in euclideanBox a b, f 0 x) + ∫ x in euclideanBox a b, f 1 x :=
      integral_add (hf 0) (hf 1)
    have h012 : ∫ x in euclideanBox a b, ((f 0 + f 1) + f 2) x =
        (∫ x in euclideanBox a b, (f 0 + f 1) x) + ∫ x in euclideanBox a b, f 2 x :=
      integral_add ((hf 0).add (hf 1)) (hf 2)
    simp_rw [Fin.sum_univ_three]
    exact h012.trans (congrArg (· + ∫ x in euclideanBox a b, f 2 x) h01)
  have hval : (1 / 2 : ℝ) *
      (∫ x in euclideanBox a b, deriv (fun s ↦ gradSq (m s) x) t) =
      -∫ x in euclideanBox a b, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t) := by
    rw [← integral_const_mul]
    simp_rw [hpw_deriv]
    rw [int_sum3 _ hint_c]
    simp_rw [hgreen_c, Finset.sum_neg_distrib, ← int_sum3 _ hint_lap_c]
    congr 2; ext x
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  simpa only [exchangeEnergy_def] using hval ▸ hraw

/-- **Exchange energy conservation (instantaneous form)** on a rectangular box `euclideanBox a b`:
every smooth ($C^2$) undamped Landau–Lifshitz solution satisfying zero-flux (homogeneous Neumann or
stationary Dirichlet) or periodic boundary conditions has vanishing energy time derivative
$\frac{d}{dt} E(\boldsymbol{m}(t)) = 0$. -/
theorem hasDerivAt_exchangeEnergy_undampedLL {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {T t : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution (euclideanBox a b) T m) (ht : t ∈ Set.Icc 0 T)
    (hm_cd : ContDiff ℝ 2 (Function.uncurry m))
    (hbc : IsZeroFluxBoxBC a b m t ∨ ∀ s, IsBoxPeriodic a b (m s)) :
    HasDerivAt (fun s ↦ exchangeEnergy (euclideanBox a b) (m s)) 0 t := by
  have hleib := hasDerivAt_exchangeEnergy_euclideanBox hab hm_cd t hbc
  have hint : ∫ x in euclideanBox a b,
      dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [(hm x hx t ht).deriv, dotProduct_field_llPrecession]
  rwa [hint, neg_zero] at hleib

/-- **Exchange energy conservation on `[0, T]`** on `euclideanBox a b`: every smooth ($C^2$)
undamped Landau–Lifshitz solution with zero-flux or periodic boundary conditions satisfies
$E(\boldsymbol{m}(t)) = E(\boldsymbol{m}(0))$ for all $t \in [0, T]$. -/
theorem exchangeEnergy_const_of_undampedLL {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {T : ℝ} (hT : 0 ≤ T)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution (euclideanBox a b) T m)
    (hm_cd : ContDiff ℝ 2 (Function.uncurry m))
    (hbc : ∀ t ∈ Set.Icc 0 T, IsZeroFluxBoxBC a b m t ∨ ∀ s, IsBoxPeriodic a b (m s)) :
    ∀ t ∈ Set.Icc 0 T,
      exchangeEnergy (euclideanBox a b) (m t) = exchangeEnergy (euclideanBox a b) (m 0) :=
  const_on_Icc_of_hasDerivAt_zero hT fun t ht ↦
    hasDerivAt_exchangeEnergy_undampedLL hab hm ht hm_cd (hbc t ht)

/-- **Exchange energy dissipation identity** on `euclideanBox a b`: for any smooth ($C^2$) damped
Landau–Lifshitz solution with zero-flux or periodic boundary conditions,
$\frac{d}{dt} E(\boldsymbol{m}(t)) = -\alpha \int_\Omega
  |\boldsymbol{m}(t, x) \times \Delta \boldsymbol{m}(t, x)|^2\,dx$. -/
theorem deriv_exchangeEnergy_dampedLL {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {T α t : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution (euclideanBox a b) T α m) (ht : t ∈ Set.Icc 0 T)
    (hm_cd : ContDiff ℝ 2 (Function.uncurry m))
    (hbc : IsZeroFluxBoxBC a b m t ∨ ∀ s, IsBoxPeriodic a b (m s)) :
    deriv (fun s ↦ exchangeEnergy (euclideanBox a b) (m s)) t =
      -α * ∫ x in euclideanBox a b,
        dotProduct (m t x ⨯₃ vecLaplacian (m t) x) (m t x ⨯₃ vecLaplacian (m t) x) := by
  have hleib := hasDerivAt_exchangeEnergy_euclideanBox hab hm_cd t hbc
  have heq : ∫ x in euclideanBox a b,
        dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t) =
      ∫ x in euclideanBox a b, α * dotProduct (m t x ⨯₃ vecLaplacian (m t) x)
        (m t x ⨯₃ vecLaplacian (m t) x) := by
    refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x hx ↦ ?_
    rw [(hm x hx t ht).deriv, dotProduct_field_llRhs]
  rw [hleib.deriv, heq, integral_const_mul, neg_mul]

/-- **Exchange energy monotonicity** on `euclideanBox a b`: for $\alpha \ge 0$, every smooth ($C^2$)
damped Landau–Lifshitz solution with zero-flux or periodic boundary conditions is energy-dissipative
($\frac{d}{dt} E(\boldsymbol{m}(t)) \le 0$). -/
theorem deriv_exchangeEnergy_dampedLL_nonpos {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {T α t : ℝ} (hα : 0 ≤ α)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution (euclideanBox a b) T α m) (ht : t ∈ Set.Icc 0 T)
    (hm_cd : ContDiff ℝ 2 (Function.uncurry m))
    (hbc : IsZeroFluxBoxBC a b m t ∨ ∀ s, IsBoxPeriodic a b (m s)) :
    deriv (fun s ↦ exchangeEnergy (euclideanBox a b) (m s)) t ≤ 0 := by
  rw [deriv_exchangeEnergy_dampedLL hab hm ht hm_cd hbc]
  have hint : 0 ≤ ∫ x in euclideanBox a b,
      dotProduct (m t x ⨯₃ vecLaplacian (m t) x) (m t x ⨯₃ vecLaplacian (m t) x) := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    rw [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  nlinarith

end ConservationLaws

/-! ### Unconditional exact 1D helical spin-wave solution -/

section HelicalWave1D

/-- Exact 1D helical spin wave on `EuclideanSpace ℝ (Fin 1)`:
$\boldsymbol{m}(t, x) = (\cos(k x_0 + k^2 \cos\theta \cdot t)\sin\theta,\,
  \sin(k x_0 + k^2 \cos\theta \cdot t)\sin\theta,\, \cos\theta)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def helicalWave1D (k θ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
    Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
    Real.cos θ]

theorem helicalWave1D_def (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x =
      ![Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        Real.cos θ] := rfl

@[simp, grind =] theorem helicalWave1D_zero (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 0 =
      Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := rfl

@[simp, grind =] theorem helicalWave1D_one (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 1 =
      Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := rfl

@[simp, grind =] theorem helicalWave1D_two (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 2 = Real.cos θ := rfl

/-- `helicalWave1D` has unit Euclidean length everywhere in space and time. -/
@[simp] theorem dotProduct_self_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dotProduct (helicalWave1D k θ t x) (helicalWave1D k θ t x) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, helicalWave1D_zero, helicalWave1D_one,
    helicalWave1D_two]
  have h1 := Real.cos_sq_add_sin_sq (k * x 0 + k ^ 2 * Real.cos θ * t)
  have h2 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma partialDeriv_coord0_linear (k c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  simpa only [smul_eq_mul] using (hproj.const_mul k).add_const c

private lemma partialDeriv_cos_affine (k c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (k * y 0 + c) * a) x =
      -(k * Real.sin (k * x 0 + c) * a) := by
  have hlin := partialDeriv_coord0_linear k c x
  have hcos : HasDerivAt Real.cos (-Real.sin (k * x 0 + c)) (k * x 0 + c) :=
    Real.hasDerivAt_cos (k * x 0 + c)
  have hcomp : HasFDerivAt (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      ((-Real.sin (k * x 0 + c)) •
        (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) x :=
    hcos.comp_hasFDerivAt x hlin
  have hmul := hcomp.mul_const a
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (k * y 0 + c) * a) =
      fun y ↦ (Real.cos ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ k * z 0 + c) y * a := rfl
  rw [hfun, partialDeriv_apply, hmul.fderiv]
  simp only [smul_apply, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul]
  ring

private lemma partialDeriv_sin_affine (k c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (k * y 0 + c) * a) x =
      k * Real.cos (k * x 0 + c) * a := by
  have hlin := partialDeriv_coord0_linear k c x
  have hsin : HasDerivAt Real.sin (Real.cos (k * x 0 + c)) (k * x 0 + c) :=
    Real.hasDerivAt_sin (k * x 0 + c)
  have hcomp : HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      ((Real.cos (k * x 0 + c)) •
        (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) x :=
    hsin.comp_hasFDerivAt x hlin
  have hmul := hcomp.mul_const a
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (k * y 0 + c) * a) =
      fun y ↦ (Real.sin ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ k * z 0 + c) y * a := rfl
  rw [hfun, partialDeriv_apply, hmul.fderiv]
  simp only [smul_apply, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul]
  ring

private lemma partialDeriv_helicalWave1D_zero (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 0) x =
      -(k * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) :=
  partialDeriv_cos_affine k (k ^ 2 * Real.cos θ * t) (Real.sin θ) x

private lemma partialDeriv_helicalWave1D_one (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 1) x =
      k * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ :=
  partialDeriv_sin_affine k (k ^ 2 * Real.cos θ * t) (Real.sin θ) x

private lemma partialDeriv_helicalWave1D_two (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 2) x = 0 := by
  simp only [helicalWave1D_two, partialDeriv_apply, fderiv_const_apply, zero_apply]

/-- Exact spatial vector Laplacian of the 1D helical spin wave `helicalWave1D`. -/
theorem vecLaplacian_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    vecLaplacian (helicalWave1D k θ t) x =
      ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        0] := by
  ext c
  match c with
  | 0 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 0) y) =
        fun y ↦ Real.sin (k * y 0 + k ^ 2 * Real.cos θ * t) * (-(k * Real.sin θ)) :=
      funext fun y ↦ by rw [partialDeriv_helicalWave1D_zero]; ring
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 0) x =
      -k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 0) = _ from hfun,
      partialDeriv_sin_affine]
    ring
  | 1 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 1) y) =
        fun y ↦ Real.cos (k * y 0 + k ^ 2 * Real.cos θ * t) * (k * Real.sin θ) :=
      funext fun y ↦ by rw [partialDeriv_helicalWave1D_one]; ring
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 1) x =
      -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 1) = _ from hfun,
      partialDeriv_cos_affine]
    ring
  | 2 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 2) y) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ partialDeriv_helicalWave1D_two k θ t y
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 2) x = 0
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 2) = _ from hfun,
      partialDeriv_apply, fderiv_const_apply, zero_apply]

/-- Unconditional verification that `helicalWave1D k θ` is an exact smooth solution of the
undamped Landau–Lifshitz equation $\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta
\boldsymbol{m}$ on every domain $\Omega \subset \mathbb{R}^1$ and every time horizon $T$. -/
theorem isUndampedLLSolution_helicalWave1D (k θ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) (T : ℝ) :
    IsUndampedLLSolution Ω T (helicalWave1D k θ) := by
  intro x _ t _
  have hphase : HasDerivAt (fun s ↦ k * x 0 + k ^ 2 * Real.cos θ * s)
      (k ^ 2 * Real.cos θ) t := by
    simpa using ((hasDerivAt_id t).const_mul (k ^ 2 * Real.cos θ)).const_add (k * x 0)
  have h0 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 0)
      (-(k ^ 2 * Real.cos θ) * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) t := by
    have hc := (Real.hasDerivAt_cos (k * x 0 + k ^ 2 * Real.cos θ * t)).comp t hphase
    have hc' := hc.mul_const (Real.sin θ)
    have heq : (fun s ↦ helicalWave1D k θ s x 0) =
        fun s ↦ (Real.cos ∘ fun u ↦ k * x 0 + k ^ 2 * Real.cos θ * u) s * Real.sin θ := rfl
    rw [heq]
    convert hc' using 1
    ring
  have h1 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 1)
      (k ^ 2 * Real.cos θ * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) t := by
    have hs := (Real.hasDerivAt_sin (k * x 0 + k ^ 2 * Real.cos θ * t)).comp t hphase
    have hs' := hs.mul_const (Real.sin θ)
    have heq : (fun s ↦ helicalWave1D k θ s x 1) =
        fun s ↦ (Real.sin ∘ fun u ↦ k * x 0 + k ^ 2 * Real.cos θ * u) s * Real.sin θ := rfl
    rw [heq]
    convert hs' using 1
    ring
  have h2 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 2) 0 t :=
    hasDerivAt_const t (Real.cos θ)
  refine hasDerivAt_pi.mpr fun c ↦ ?_
  rw [vecLaplacian_helicalWave1D]
  match c with
  | 0 =>
    have hv0 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 0 =
        -(k ^ 2 * Real.cos θ) * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := by
      simp only [llPrecession_apply_zero, helicalWave1D_one, helicalWave1D_two,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    rw [hv0]
    exact h0
  | 1 =>
    have hv1 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 1 =
        k ^ 2 * Real.cos θ * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := by
      simp only [llPrecession_apply_one, helicalWave1D_zero, helicalWave1D_two,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring
    rw [hv1]
    exact h1
  | 2 =>
    have hv2 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 2 = 0 := by
      simp only [llPrecession_apply_two, helicalWave1D_zero, helicalWave1D_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hv2]
    exact h2

/-- Pointwise gradient energy density of `helicalWave1D k θ`: constant in both space and time,
equal to $k^2 \sin^2 \theta$. -/
theorem gradSq_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradSq (helicalWave1D k θ t) x = k ^ 2 * Real.sin θ ^ 2 := by
  rw [gradSq_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_one, partialDeriv_helicalWave1D_zero, partialDeriv_helicalWave1D_one,
    partialDeriv_helicalWave1D_two]
  have htrig := Real.cos_sq_add_sin_sq (k * x 0 + k ^ 2 * Real.cos θ * t)
  nlinarith

/-- Unconditional exchange energy conservation for `helicalWave1D k θ` on any domain $\Omega$:
$E(\boldsymbol{m}(t))$ is independent of $t$ and has zero time derivative everywhere. -/
theorem exchangeEnergy_helicalWave1D_eq (k θ t s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    exchangeEnergy Ω (helicalWave1D k θ t) = exchangeEnergy Ω (helicalWave1D k θ s) := by
  simp only [exchangeEnergy_def, gradSq_helicalWave1D]

theorem hasDerivAt_exchangeEnergy_helicalWave1D (k θ t : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    HasDerivAt (fun s ↦ exchangeEnergy Ω (helicalWave1D k θ s)) 0 t := by
  have hconst : (fun s ↦ exchangeEnergy Ω (helicalWave1D k θ s)) =
      fun _ ↦ exchangeEnergy Ω (helicalWave1D k θ 0) :=
    funext fun s ↦ exchangeEnergy_helicalWave1D_eq k θ s 0 Ω
  rw [hconst]
  exact hasDerivAt_const t _

/-- Non-constancy witness for `helicalWave1D`: at $k = \pi$, $\theta = \pi / 2$, $t = 0$, the
helical wave takes opposite values at $x = 0$ and $x = e_0$, showing `IsUndampedLLSolution` is
inhabited by a genuinely non-constant smooth unit-length solution. -/
theorem helicalWave1D_nonconstant :
    helicalWave1D Real.pi (Real.pi / 2) 0 0 ≠
      helicalWave1D Real.pi (Real.pi / 2) 0 (EuclideanSpace.single 0 1) := by
  intro h
  have h0 := congrFun h 0
  simp only [helicalWave1D_zero, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_true, mul_zero, mul_one, add_zero, Real.cos_zero, Real.cos_pi, Real.sin_pi_div_two] at h0
  linarith

end HelicalWave1D

/-! ### Full LLG source term, stray field, and Permalloy dimensionless parameters -/

section FullLLGAndParameters

/-- Uniaxial anisotropy field $-q(m_2 \boldsymbol{e}_2 + m_3 \boldsymbol{e}_3)$ (1-indexed
components $m_2, m_3$, i.e. 0-indexed `m 1, m 2`), matching Eq. (5). -/
@[expose, nolint defsWithUnderscore]
def anisotropyField (q : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, -(q * m 1), -(q * m 2)]

theorem anisotropyField_def (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m = ![0, -(q * m 1), -(q * m 2)] := rfl

@[simp, grind =] theorem anisotropyField_zero (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 0 = 0 := rfl

@[simp, grind =] theorem anisotropyField_one (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 1 = -(q * m 1) := rfl

@[simp, grind =] theorem anisotropyField_two (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 2 = -(q * m 2) := rfl

/-- Full LLG source term $\boldsymbol{f} = -q(m_2\boldsymbol{e}_2 + m_3\boldsymbol{e}_3) +
\boldsymbol{h}_s + \boldsymbol{h}_e$. -/
@[expose, nolint defsWithUnderscore]
def llgSourceField (q : ℝ) (m hs he : Fin 3 → ℝ) : Fin 3 → ℝ :=
  anisotropyField q m + hs + he

theorem llgSourceField_def (q : ℝ) (m hs he : Fin 3 → ℝ) :
    llgSourceField q m hs he = anisotropyField q m + hs + he := rfl

/-- Negative magnetostatic scalar potential
$u_s(x) = \frac{1}{4\pi} \int_\Omega \nabla_x \!\left(\frac{1}{|x - y|}\right) \cdot
\boldsymbol{m}(y)\,dy = -\frac{1}{4\pi} \int_\Omega \nabla_y \!\left(\frac{1}{|x - y|}\right) \cdot
\boldsymbol{m}(y)\,dy$, whose $\boldsymbol{x}$-gradient is the stray field. -/
@[expose, nolint defsWithUnderscore]
noncomputable def strayPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖z - y‖)⁻¹) x) (m y)

theorem strayPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω m x =
      (4 * Real.pi)⁻¹ *
        ∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖z - y‖)⁻¹) x) (m y) :=
  rfl

/-- Antisymmetry of the Coulomb kernel partial derivatives:
$\partial_{x_k} |x - y|^{-1} = -\partial_{y_k} |x - y|^{-1}$ everywhere. -/
theorem partialDeriv_inv_norm_sub_left_eq_neg_right (k : Fin 3)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv k (fun z ↦ (‖z - y‖)⁻¹) x = -partialDeriv k (fun z ↦ (‖x - z‖)⁻¹) y := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (‖z - y‖)⁻¹
  let iso : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.neg ℝ
  have hcomp : (fun z ↦ (‖x - z‖)⁻¹) = (fun w ↦ g (x + y + w)) ∘ iso := by
    ext z; simp only [g, iso, Function.comp_apply, ContinuousLinearEquiv.coe_neg, Pi.neg_apply]
    congr 2; abel
  have hxy : x + y + iso y = x := by simp [iso]
  rw [partialDeriv_apply, partialDeriv_apply, hcomp, iso.comp_right_fderiv, fderiv_comp_add_left,
    hxy]
  simp [iso, g]

/-- Equivalence between the $\nabla_x$ formulation and $-\nabla_y$ formulation of
`strayPotential`. -/
theorem strayPotential_eq_neg_gradY (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω m x =
      -(4 * Real.pi)⁻¹ *
        ∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖x - z‖)⁻¹) y) (m y) := by
  rw [strayPotential_def]
  have hint :
      (∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖z - y‖)⁻¹) x) (m y)) =
        -∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖x - z‖)⁻¹) y) (m y) := by
    rw [← MeasureTheory.integral_neg]
    congr 1; ext y
    simp only [dotProduct, Fin.sum_univ_three, partialDeriv_inv_norm_sub_left_eq_neg_right]
    ring
  rw [hint]; ring

@[simp] theorem strayPotential_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω 0 x = 0 := by
  simp [strayPotential_def]

theorem strayPotential_neg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω (-m) x = -strayPotential Ω m x := by
  rw [strayPotential_def, strayPotential_def, ← mul_neg, ← MeasureTheory.integral_neg]
  congr 2; ext y
  simp [dotProduct, Fin.sum_univ_three]

/-- Magnetostatic stray (demagnetizing) field
$\boldsymbol{h}_s(x) = \frac{1}{4\pi}\nabla_x \int_\Omega
  \nabla_x \!\left(\frac{1}{|x - y|}\right) \cdot \boldsymbol{m}(y)\,dy
  = -\frac{1}{4\pi}\nabla_x \int_\Omega
  \nabla_y \!\left(\frac{1}{|x - y|}\right) \cdot \boldsymbol{m}(y)\,dy$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def strayField (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun k ↦ partialDeriv k (strayPotential Ω m) x

theorem strayField_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω m x = fun k ↦ partialDeriv k (strayPotential Ω m) x := rfl

@[simp, grind =] theorem strayField_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    strayField Ω m x k = partialDeriv k (strayPotential Ω m) x := rfl

@[simp] theorem strayField_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω 0 x = 0 := by
  ext k
  rw [strayField_apply, partialDeriv_apply,
    show strayPotential Ω 0 = fun _ ↦ (0 : ℝ) from funext (strayPotential_zero Ω),
    fderiv_const_apply]
  simp

theorem strayField_neg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω (-m) x = -strayField Ω m x := by
  ext k
  rw [Pi.neg_apply, strayField_apply, strayField_apply, partialDeriv_apply, partialDeriv_apply,
    show strayPotential Ω (-m) = -strayPotential Ω m from funext (strayPotential_neg Ω m),
    fderiv_neg, neg_apply]

/-- Dimensionless exchange parameter $\epsilon = C_{\mathrm{ex}} / (\mu_0 M_s^2 L^2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exchangeParam (Cex μ0 Ms L : ℝ) : ℝ := Cex / (μ0 * Ms ^ 2 * L ^ 2)

theorem exchangeParam_def (Cex μ0 Ms L : ℝ) :
    exchangeParam Cex μ0 Ms L = Cex / (μ0 * Ms ^ 2 * L ^ 2) := rfl

/-- Dimensionless anisotropy parameter $q = K_u / (\mu_0 M_s^2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def anisotropyParam (Ku μ0 Ms : ℝ) : ℝ := Ku / (μ0 * Ms ^ 2)

theorem anisotropyParam_def (Ku μ0 Ms : ℝ) :
    anisotropyParam Ku μ0 Ms = Ku / (μ0 * Ms ^ 2) := rfl

/-- Positivity of `exchangeParam` for positive physical parameters. -/
theorem exchangeParam_pos {Cex μ0 Ms L : ℝ} (hC : 0 < Cex) (hμ : 0 < μ0)
    (hM : 0 < Ms) (hL : 0 < L) : 0 < exchangeParam Cex μ0 Ms L := by
  rw [exchangeParam_def]
  positivity

/-- Positivity of `anisotropyParam` for positive physical parameters. -/
theorem anisotropyParam_pos {Ku μ0 Ms : ℝ} (hK : 0 < Ku) (hμ : 0 < μ0) (hM : 0 < Ms) :
    0 < anisotropyParam Ku μ0 Ms := by
  rw [anisotropyParam_def]
  positivity

/-- Typical Permalloy exchange constant $C_{\mathrm{ex}} = 1.3 \times 10^{-11}\,\mathrm{J/m}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def permalloyCex : ℝ := (13 / 10 : ℝ) * (10 : ℝ) ^ (-11 : ℤ)

/-- Typical Permalloy uniaxial anisotropy constant $K_u = 100\,\mathrm{J/m^3}$. -/
@[expose, nolint defsWithUnderscore] def permalloyKu : ℝ := 100

/-- Typical Permalloy saturation magnetization $M_s = 8.0 \times 10^5\,\mathrm{A/m}$. -/
@[expose, nolint defsWithUnderscore] def permalloyMs : ℝ := 8 * 10 ^ 5

/-- Positivity of `permalloyCex`. -/
theorem permalloyCex_pos : 0 < permalloyCex := by
  rw [permalloyCex]
  positivity

/-- Positivity of `permalloyKu`. -/
theorem permalloyKu_pos : 0 < permalloyKu := by
  rw [permalloyKu]
  norm_num

/-- Positivity of `permalloyMs`. -/
theorem permalloyMs_pos : 0 < permalloyMs := by
  rw [permalloyMs]
  norm_num

end FullLLGAndParameters

end Papers.arxiv_2608_09102
