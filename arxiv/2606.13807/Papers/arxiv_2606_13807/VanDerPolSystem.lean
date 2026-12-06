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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2606_13807.WeaklyNonlinear

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# van der Pol Oscillator: Amplitude–Phase Transformation and Modal Equivalence

This module formalizes the van der Pol oscillator coordinate formulations and exact amplitude–phase
differential equations from Rosemeier and Klein (`arXiv:2606.13807`, Section 3.2 and
Appendices C.1–C.2), under standard Lean axioms. Two-scale multiscale expansions, sublinear
fast-scale averaging, and Bernoulli limit-cycle asymptotics are formalized in
`Papers.arxiv_2606_13807.VanDerPolAsymptotics`.

## Main declarations

* `IsVdpSecondOrderSol`, `vdpFirstOrderField`, `IsVdpFirstOrderSol`,
  `isVdpSecondOrderSol_iff_firstOrder`, `isVdpFirstOrderSol_iff_secondOrder`,
  `vdp_origin_equilibrium`, `isVdpFirstOrderSol_zero`: unrescaled second-order and first-order
  van der Pol ODEs and their equivalence.
* `vdpLinearMatrix`, `vdpNonlinearity`, `vdpNonlinearField`, `vdpSystem`,
  `isWeaklyNonlinearSol_vdpSystem_zero`, `isVdpFirstOrderSol_iff_rescaled`: time-rescaled weakly
  nonlinear system on `EuclideanSpace ℝ (Fin 2)` under `τ = ε t` for `ε ≠ 0`.
* `vdpVec`, `vdpAnsatz`, `vdpAnsatz_eq_complexModal`, `vdpAnsatz_eq_wkbModalAnsatz`,
  `exists_vdpAnsatz_eq`, `exists_vdpAnsatz_trajectory`,
  `vdpNonlinearField_dot_conj_vdpVec`, `vdpNonlinearField_dot_vdpVec`,
  `vdpNonlinearField_weighted_add`, `vdpNonlinearField_weighted_sub`, `vdpPhiRhs_eq_complexProj`:
  complex eigenmodes `(1 / √2)(1, ±i)`, WKB ansatz, polar coordinate surjectivity on
  `EuclideanSpace ℝ (Fin 2)`, and complex bilinear nonlinearity projections.
* `vdpAmpRhs`, `vdpPhiRhs`, `vdpPsiRhs`, `IsVdpAmpPhaseSol`, `IsVdpAmpPsiSol`,
  `isVdpAmpPhaseSol_iff_ampPsi`, `hasDerivAt_vdpAnsatz_iff`,
  `isWeaklyNonlinearSol_vdpAnsatz_iff_ampPhase`, `isWeaklyNonlinearSol_vdpAnsatz_iff`,
  `isWeaklyNonlinearSol_vdpAnsatz_of_ampPsi`: exact ODEs in `(a, φ)` and `(a, ψ)` coordinates and
  equivalence with the rescaled van der Pol system.

## Source correspondence

* Section 3.2 (`System 2: van der Pol oscillator`, eqs. (16)–(25)) and Appendices C.1–C.2
  (`Details for van der Pol oscillator`, eqs. (60)–(90)).

## Formalization Notes

None. Standard regularity and nondegeneracy hypotheses (`eps ≠ 0`, `Differentiable`, and `a t ≠ 0`
in the inverse amplitude–phase transformation) are stated explicitly.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_13807

/-! ### Second-Order and First-Order Unrescaled van der Pol Equations -/

/-- Predicate expressing that `y : ℝ → ℝ` solves the unrescaled second-order van der Pol
ordinary differential equation `y'' + y = eps * (1 - y^2) * y'` for all real times `t`. -/
@[expose]
def IsVdpSecondOrderSol (eps : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
    (∀ t : ℝ, HasDerivAt y' (-y t + eps * (1 - y t ^ 2) * y' t) t)

/-- Definitional characterization of `IsVdpSecondOrderSol`. -/
theorem isVdpSecondOrderSol_def (eps : ℝ) (y : ℝ → ℝ) :
    IsVdpSecondOrderSol eps y ↔ ∃ y' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
      (∀ t : ℝ, HasDerivAt y' (-y t + eps * (1 - y t ^ 2) * y' t) t) := Iff.rfl

/-- Characterization of `IsVdpSecondOrderSol` via existence of a velocity trajectory. -/
@[simp, grind =]
theorem isVdpSecondOrderSol_iff (eps : ℝ) (y : ℝ → ℝ) :
    IsVdpSecondOrderSol eps y ↔ ∃ y' : ℝ → ℝ, (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
      (∀ t : ℝ, HasDerivAt y' (-y t + eps * (1 - y t ^ 2) * y' t) t) := Iff.rfl

/-- First-order unrescaled van der Pol vector field
`(y₁, y₂) ↦ (y₂, -y₁ + eps * (1 - y₁^2) * y₂)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def vdpFirstOrderField (eps : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toEuclid ![y 1, -y 0 + eps * (1 - y 0 ^ 2) * y 1]

/-- Definitional equation for `vdpFirstOrderField`. -/
theorem vdpFirstOrderField_def (eps : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vdpFirstOrderField eps y = toEuclid ![y 1, -y 0 + eps * (1 - y 0 ^ 2) * y 1] := rfl

/-- First-coordinate evaluation of `vdpFirstOrderField`. -/
@[simp, grind =]
theorem vdpFirstOrderField_zero_coord (eps : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vdpFirstOrderField eps y 0 = y 1 := rfl

/-- Second-coordinate evaluation of `vdpFirstOrderField`. -/
@[simp, grind =]
theorem vdpFirstOrderField_one_coord (eps : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vdpFirstOrderField eps y 1 = -y 0 + eps * (1 - y 0 ^ 2) * y 1 := rfl

/-- Predicate expressing that `y : ℝ → EuclideanSpace ℝ (Fin 2)` solves the unrescaled
first-order van der Pol system `y₁' = y₂`, `y₂' = -y₁ + eps * (1 - y₁^2) * y₂`. -/
@[expose]
def IsVdpFirstOrderSol (eps : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ, HasDerivAt y (vdpFirstOrderField eps (y t)) t

/-- Definitional characterization of `IsVdpFirstOrderSol`. -/
theorem isVdpFirstOrderSol_def (eps : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVdpFirstOrderSol eps y ↔ ∀ t : ℝ, HasDerivAt y (vdpFirstOrderField eps (y t)) t := Iff.rfl

/-- Characterization of `IsVdpFirstOrderSol` via pointwise derivatives. -/
@[simp, grind =]
theorem isVdpFirstOrderSol_iff (eps : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVdpFirstOrderSol eps y ↔ ∀ t : ℝ, HasDerivAt y (vdpFirstOrderField eps (y t)) t := Iff.rfl

/-- Pointwise derivative evaluation for `IsVdpFirstOrderSol`. -/
theorem isVdpFirstOrderSol_apply {eps : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsVdpFirstOrderSol eps y) (t : ℝ) :
    HasDerivAt y (vdpFirstOrderField eps (y t)) t := hy t

private theorem hasDerivAt_euclid2_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt f v t ↔
      HasDerivAt (fun s => f s 0) (v 0) t ∧ HasDerivAt (fun s => f s 1) (v 1) t := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have he : HasDerivAt f v t ↔ HasDerivAt (fun s => e (f s)) (e v) t :=
    ⟨fun h => e.hasFDerivAt.comp_hasDerivAt t h, fun h => by
      simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t h⟩
  rw [he, hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
  have hpi :
      (∀ i : Fin 2, HasFDerivAt (fun s => e (f s) i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ (e v))) t) ↔
      (∀ i : Fin 2, HasDerivAt (fun s => f s i) (v i) t) := by
    refine forall_congr' fun i => ?_
    rw [hasDerivAt_iff_hasFDerivAt]
    have hcomp :
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ (e v)) =
          ContinuousLinearMap.toSpanSingleton ℝ (v i) := ContinuousLinearMap.ext fun _ => rfl
    rw [hcomp]; rfl
  rw [hpi, Fin.forall_fin_two]

/-- Componentwise characterization of `IsVdpFirstOrderSol`. -/
theorem isVdpFirstOrderSol_iff_components (eps : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVdpFirstOrderSol eps y ↔ ∀ t : ℝ, HasDerivAt (fun s => y s 0) (y t 1) t ∧
      HasDerivAt (fun s => y s 1) (-y t 0 + eps * (1 - y t 0 ^ 2) * y t 1) t :=
  forall_congr' fun t => by
    rw [hasDerivAt_euclid2_iff, vdpFirstOrderField_zero_coord, vdpFirstOrderField_one_coord]

/-- Exact equivalence between the second-order van der Pol ODE and the first-order system
for `t ↦ (y t, deriv y t)`. -/
theorem isVdpSecondOrderSol_iff_firstOrder (eps : ℝ) (y : ℝ → ℝ) :
    IsVdpSecondOrderSol eps y ↔
      IsVdpFirstOrderSol eps (fun t => toEuclid ![y t, deriv y t]) := by
  rw [isVdpSecondOrderSol_iff, isVdpFirstOrderSol_iff_components]
  constructor
  · rintro ⟨y', hy, hy'⟩
    have hderiv : deriv y = y' := funext fun t => (hy t).deriv
    intro t
    change HasDerivAt y (deriv y t) t ∧
      HasDerivAt (fun s => deriv y s) (-y t + eps * (1 - y t ^ 2) * deriv y t) t
    rw [hderiv]; exact ⟨hy t, hy' t⟩
  · exact fun h => ⟨deriv y, fun t => (h t).1, fun t => (h t).2⟩

/-- Equivalence between a first-order van der Pol trajectory `y` and the second-order equation
for its first component `t ↦ y t 0` paired with `y t 1 = deriv (fun s => y s 0) t`. -/
theorem isVdpFirstOrderSol_iff_secondOrder (eps : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVdpFirstOrderSol eps y ↔ IsVdpSecondOrderSol eps (fun t => y t 0) ∧
      ∀ t : ℝ, y t 1 = deriv (fun s => y s 0) t := by
  rw [isVdpFirstOrderSol_iff_components, isVdpSecondOrderSol_iff]
  constructor
  · exact fun h => ⟨⟨fun t => y t 1, fun t => (h t).1, fun t => (h t).2⟩,
      fun t => (h t).1.deriv.symm⟩
  · rintro ⟨⟨y', hy0, hy1⟩, hvel⟩ t
    have hy' : ∀ s : ℝ, y s 1 = y' s := fun s => (hvel s).trans (hy0 s).deriv
    rw [hy' t, show (fun s => y s 1) = y' from funext hy']; exact ⟨hy0 t, hy1 t⟩

/-- The origin `(0, 0)` is an equilibrium point where the van der Pol vector field vanishes. -/
@[simp, grind =]
theorem vdp_origin_equilibrium (eps : ℝ) : vdpFirstOrderField eps 0 = 0 := by
  ext i; fin_cases i <;> simp [vdpFirstOrderField_def]

/-- The constant zero trajectory solves the first-order van der Pol system for all `eps`. -/
theorem isVdpFirstOrderSol_zero (eps : ℝ) : IsVdpFirstOrderSol eps 0 := fun t => by
  change HasDerivAt (0 : ℝ → EuclideanSpace ℝ (Fin 2)) (vdpFirstOrderField eps 0) t
  rw [vdp_origin_equilibrium]; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))

/-! ### Time-Rescaled Weakly Nonlinear System -/

/-- Skew-symmetric linear matrix `[[0, 1], [-1, 0]]` of the rescaled van der Pol system. -/
@[expose]
def vdpLinearMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Definitional equation for `vdpLinearMatrix`. -/
theorem vdpLinearMatrix_def : vdpLinearMatrix = !![0, 1; -1, 0] := rfl

/-- Skew-symmetry of `vdpLinearMatrix`. -/
@[simp]
theorem vdpLinearMatrix_skew : vdpLinearMatrixᵀ = -vdpLinearMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vdpLinearMatrix_def]

/-- Scalar cubic van der Pol damping nonlinearity `g(y) = (1 - y₀^2) * y₁`. -/
@[expose]
def vdpNonlinearity (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 - y 0 ^ 2) * y 1

/-- Definitional equation for `vdpNonlinearity`. -/
theorem vdpNonlinearity_def (y : EuclideanSpace ℝ (Fin 2)) :
    vdpNonlinearity y = (1 - y 0 ^ 2) * y 1 := rfl

/-- Evaluation of `vdpNonlinearity`. -/
@[simp, grind =]
theorem vdpNonlinearity_apply (y : EuclideanSpace ℝ (Fin 2)) :
    vdpNonlinearity y = (1 - y 0 ^ 2) * y 1 := rfl

/-- Nonlinear vector field `y ↦ (0, (1 - y₀^2) * y₁)` of the rescaled van der Pol system. -/
@[expose]
def vdpNonlinearField (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toEuclid ![0, vdpNonlinearity y]

/-- Definitional equation for `vdpNonlinearField`. -/
theorem vdpNonlinearField_def (y : EuclideanSpace ℝ (Fin 2)) :
    vdpNonlinearField y = toEuclid ![0, vdpNonlinearity y] := rfl

/-- First-coordinate evaluation of `vdpNonlinearField`. -/
@[simp, grind =]
theorem vdpNonlinearField_zero_coord (y : EuclideanSpace ℝ (Fin 2)) :
    vdpNonlinearField y 0 = 0 := rfl

/-- Second-coordinate evaluation of `vdpNonlinearField`. -/
@[simp, grind =]
theorem vdpNonlinearField_one_coord (y : EuclideanSpace ℝ (Fin 2)) :
    vdpNonlinearField y 1 = (1 - y 0 ^ 2) * y 1 := rfl

/-- Vanishing of `vdpNonlinearField` at the origin. -/
@[simp, grind =]
theorem vdpNonlinearField_zero : vdpNonlinearField 0 = 0 := by ext i; fin_cases i <;> simp

/-- Rescaled van der Pol oscillator instantiated as a `WeaklyNonlinearSystem 2`. -/
@[expose]
def vdpSystem : WeaklyNonlinearSystem 2 where
  L := vdpLinearMatrix
  skew_L := vdpLinearMatrix_skew
  N := vdpNonlinearField

/-- Definitional equation for `vdpSystem`. -/
theorem vdpSystem_def :
    vdpSystem = ⟨vdpLinearMatrix, vdpLinearMatrix_skew, vdpNonlinearField⟩ := rfl

/-- Linear matrix projection of `vdpSystem`. -/
@[simp, grind =]
theorem vdpSystem_L : vdpSystem.L = vdpLinearMatrix := rfl

/-- Nonlinear vector field projection of `vdpSystem`. -/
@[simp, grind =]
theorem vdpSystem_N : vdpSystem.N = vdpNonlinearField := rfl

/-- The constant zero trajectory solves the rescaled weakly nonlinear van der Pol system. -/
theorem isWeaklyNonlinearSol_vdpSystem_zero (eps : ℝ) : IsWeaklyNonlinearSol vdpSystem eps 0 := by
  rw [isWeaklyNonlinearSol_iff]; intro t
  have hw : weaklyNonlinearField vdpSystem eps 0 = 0 := by
    ext i; rw [weaklyNonlinearField_apply]; fin_cases i <;> simp [vdpLinearMatrix_def]
  change HasDerivAt (0 : ℝ → EuclideanSpace ℝ (Fin 2)) (weaklyNonlinearField vdpSystem eps 0) t
  rw [hw]; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))

private theorem smul_vdpFirstOrderField_eq {eps : ℝ} (heps : eps ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (1 / eps) • vdpFirstOrderField eps z = weaklyNonlinearField vdpSystem eps z := by
  ext i; rw [PiLp.smul_apply, smul_eq_mul, weaklyNonlinearField_apply]
  fin_cases i <;>
    simp [vdpFirstOrderField_def, vdpLinearMatrix_def, vdpNonlinearField_def,
      Matrix.mulVec, dotProduct]
  field_simp [heps]

/-- For `eps ≠ 0`, `y` solves the unrescaled first-order van der Pol system if and only if
the time-rescaled trajectory `tau ↦ y (tau / eps)` solves `IsWeaklyNonlinearSol vdpSystem eps`. -/
theorem isVdpFirstOrderSol_iff_rescaled {eps : ℝ} (heps : eps ≠ 0)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVdpFirstOrderSol eps y ↔
      IsWeaklyNonlinearSol vdpSystem eps (fun tau => y (tau / eps)) := by
  rw [isVdpFirstOrderSol_iff, isWeaklyNonlinearSol_iff]
  constructor
  · intro hy tau
    have hdiv : HasDerivAt (fun s : ℝ => s / eps) (1 / eps) tau := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id tau).mul_const eps⁻¹
    have hcomp := (hy (tau / eps)).scomp tau hdiv
    rwa [smul_vdpFirstOrderField_eq heps] at hcomp
  · intro hz t
    have hmul : HasDerivAt (fun s : ℝ => s * eps) eps t := by
      simpa using (hasDerivAt_id t).mul_const eps
    have hcomp := (hz (t * eps)).scomp t hmul
    dsimp only [Function.comp_def] at hcomp
    have hfun : (fun s : ℝ => y (s * eps / eps)) = y :=
      funext fun s => by rw [mul_div_cancel_right₀ _ heps]
    rw [hfun, mul_div_cancel_right₀ _ heps, ← smul_vdpFirstOrderField_eq heps,
      smul_smul, mul_one_div_cancel heps, one_smul] at hcomp
    exact hcomp

/-! ### Complex Eigenvectors and WKB Amplitude–Phase Ansatz -/

/-- Normalized complex eigenvector `(1 / √2) (1, i)` of `vdpLinearMatrix` with eigenvalue `i`. -/
@[expose]
def vdpVec : EuclideanSpace ℂ (Fin 2) := toEuclid ![(1 / √2 : ℂ), Complex.I / √2]

/-- Definitional equation for `vdpVec`. -/
theorem vdpVec_def : vdpVec = toEuclid ![(1 / √2 : ℂ), Complex.I / √2] := rfl

/-- First-coordinate evaluation of `vdpVec`. -/
@[simp, grind =]
theorem vdpVec_zero : vdpVec 0 = (1 / √2 : ℂ) := rfl

/-- Second-coordinate evaluation of `vdpVec`. -/
@[simp, grind =]
theorem vdpVec_one : vdpVec 1 = Complex.I / √2 := rfl

/-- First-coordinate evaluation of `conjEuclid vdpVec`. -/
theorem conj_vdpVec_zero : conjEuclid vdpVec 0 = (1 / √2 : ℂ) := by
  rw [conjEuclid_apply, vdpVec_zero, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]

/-- Second-coordinate evaluation of `conjEuclid vdpVec`. -/
theorem conj_vdpVec_one : conjEuclid vdpVec 1 = -Complex.I / √2 := by
  rw [conjEuclid_apply, vdpVec_one, star_div₀, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]

private theorem vdpLinearMatrix_mulVec_eig {c : ℂ} (hc : c ^ 2 = -1)
    (v : EuclideanSpace ℂ (Fin 2)) (hv0 : v 0 = (1 / √2 : ℂ)) (hv1 : v 1 = c / √2) :
    vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ v = c • v := by
  ext i; fin_cases i
  · simp [vdpLinearMatrix_def, Matrix.mulVec, dotProduct, hv0, hv1, div_eq_mul_inv]
  · have hrow : (vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ v) 1 = -(1 / (√2 : ℂ)) := by
      simp [vdpLinearMatrix_def, Matrix.mulVec, dotProduct, hv0]
    change (vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ v) 1 = (c • (v : Fin 2 → ℂ)) 1
    rw [hrow, Pi.smul_apply, smul_eq_mul, hv1]
    calc -(1 / (√2 : ℂ)) = (-1) * (1 / √2) := by ring
      _ = c ^ 2 * (1 / √2) := by rw [hc]
      _ = c * (c / √2) := by ring

/-- `vdpVec` is an eigenvector of `vdpLinearMatrix` with eigenvalue `Complex.I`. -/
theorem vdpLinearMatrix_mulVec_vdpVec :
    vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ vdpVec = Complex.I • vdpVec :=
  vdpLinearMatrix_mulVec_eig Complex.I_sq vdpVec vdpVec_zero vdpVec_one

/-- `conjEuclid vdpVec` is an eigenvector of `vdpLinearMatrix` with eigenvalue `-Complex.I`. -/
theorem vdpLinearMatrix_mulVec_conj_vdpVec :
    vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ conjEuclid vdpVec =
      (-Complex.I) • conjEuclid vdpVec :=
  vdpLinearMatrix_mulVec_eig (by rw [neg_sq, Complex.I_sq]) (conjEuclid vdpVec)
    conj_vdpVec_zero conj_vdpVec_one

private theorem complex_sqrt2_sq : (√2 : ℂ) * √2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem complex_sqrt2_pow_two : (√2 : ℂ) ^ 2 = 2 := by rw [sq, complex_sqrt2_sq]

/-- Bilinear dot product `vdpVec ⬝ᵥ conjEuclid vdpVec = 1`. -/
theorem vdpVec_dot_conj : vdpVec ⬝ᵥ conjEuclid vdpVec = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, vdpVec_zero, conj_vdpVec_zero, vdpVec_one,
    conj_vdpVec_one]
  calc (1 / (√2 : ℂ)) * (1 / √2) + (Complex.I / √2) * (-Complex.I / √2)
      = (1 - Complex.I * Complex.I) / (√2 * √2) := by ring
    _ = 1 := by rw [Complex.I_mul_I, complex_sqrt2_sq]; norm_num

/-- Bilinear dot product `conjEuclid vdpVec ⬝ᵥ vdpVec = 1`. -/
theorem conj_vdpVec_dot : conjEuclid vdpVec ⬝ᵥ vdpVec = 1 := by
  rw [dotProduct_comm, vdpVec_dot_conj]

/-- Self bilinear dot product `vdpVec ⬝ᵥ vdpVec = 0`. -/
theorem vdpVec_dot_self : vdpVec ⬝ᵥ vdpVec = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, vdpVec_zero, vdpVec_one]
  calc (1 / (√2 : ℂ)) * (1 / √2) + (Complex.I / √2) * (Complex.I / √2)
      = (1 + Complex.I * Complex.I) / (√2 * √2) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; norm_num

/-- Self bilinear dot product `conjEuclid vdpVec ⬝ᵥ conjEuclid vdpVec = 0`. -/
theorem conj_vdpVec_dot_self : conjEuclid vdpVec ⬝ᵥ conjEuclid vdpVec = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, conj_vdpVec_zero, conj_vdpVec_one]
  calc (1 / (√2 : ℂ)) * (1 / √2) + (-Complex.I / √2) * (-Complex.I / √2)
      = (1 + Complex.I * Complex.I) / (√2 * √2) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; norm_num

/-- Real WKB amplitude–phase ansatz
`t ↦ (√2 * a t * cos (phi t / eps), -√2 * a t * sin (phi t / eps))` for the van der Pol
oscillator. -/
@[expose]
def vdpAnsatz (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclid ![√2 * a t * Real.cos (phi t / eps), -√2 * a t * Real.sin (phi t / eps)]

/-- Definitional equation for `vdpAnsatz`. -/
theorem vdpAnsatz_def (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpAnsatz eps a phi t =
      toEuclid ![√2 * a t * Real.cos (phi t / eps), -√2 * a t * Real.sin (phi t / eps)] := rfl

/-- First-coordinate evaluation of `vdpAnsatz`. -/
@[simp, grind =]
theorem vdpAnsatz_zero (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpAnsatz eps a phi t 0 = √2 * a t * Real.cos (phi t / eps) := rfl

/-- Second-coordinate evaluation of `vdpAnsatz`. -/
@[simp, grind =]
theorem vdpAnsatz_one (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpAnsatz eps a phi t 1 = -√2 * a t * Real.sin (phi t / eps) := rfl

private theorem complex_cos_eq_exp (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  have h2 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

private theorem complex_sin_eq_exp (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
        (2 * Complex.I) := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  have h2 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h2I]; ring

private theorem cexp_pow_add_neg (k : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ^ k + Complex.exp (-Complex.I * (θ : ℂ)) ^ k =
      (2 * Real.cos (k * θ) : ℝ) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) ^ k =
      Complex.exp (Complex.I * ((k * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) ^ k =
      Complex.exp (-Complex.I * ((k * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rw [h1, h2, Complex.ofReal_mul 2, complex_cos_eq_exp]; push_cast; ring

private theorem cexp_pow_sub_neg (k : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ^ k - Complex.exp (-Complex.I * (θ : ℂ)) ^ k =
      2 * Complex.I * (Real.sin (k * θ) : ℂ) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) ^ k =
      Complex.exp (Complex.I * ((k * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) ^ k =
      Complex.exp (-Complex.I * ((k * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rw [h1, h2, complex_sin_eq_exp]
  field_simp [mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero]

private theorem ofRealEuclid_trig_pair (A B θ : ℝ) :
    ofRealEuclid (toEuclid ![√2 * A * Real.cos θ - √2 * B * Real.sin θ,
        -√2 * A * Real.sin θ - √2 * B * Real.cos θ]) =
      (((A : ℂ) + Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) • vdpVec +
        (((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) •
          conjEuclid vdpVec := by
  have hrt2_ne : (√2 : ℂ) ≠ 0 := by norm_num
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  ext i; fin_cases i
  · change ((√2 * A * Real.cos θ - √2 * B * Real.sin θ : ℝ) : ℂ) =
      (((A : ℂ) + Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * vdpVec 0 +
        (((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
          conjEuclid vdpVec 0
    rw [vdpVec_zero, conj_vdpVec_zero, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul, complex_cos_eq_exp, complex_sin_eq_exp]
    field_simp [hrt2_ne, h2I]; rw [complex_sqrt2_pow_two]; ring_nf; rw [Complex.I_sq]; ring
  · change ((-√2 * A * Real.sin θ - √2 * B * Real.cos θ : ℝ) : ℂ) =
      (((A : ℂ) + Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * vdpVec 1 +
        (((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
          conjEuclid vdpVec 1
    rw [vdpVec_one, conj_vdpVec_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, complex_cos_eq_exp,
      complex_sin_eq_exp]
    field_simp [hrt2_ne, h2I]; rw [complex_sqrt2_pow_two]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    ring_nf; rw [Complex.I_sq, hI3]; ring

/-- Complex conjugate eigenmode representation of `vdpAnsatz`:
`ofRealEuclid (vdpAnsatz eps a phi t) = a(t) e^{i φ(t)/ε} r + a(t) e^{-i φ(t)/ε} conj r`. -/
theorem vdpAnsatz_eq_complexModal (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (vdpAnsatz eps a phi t) =
      ((a t : ℂ) * Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))) • vdpVec +
        ((a t : ℂ) * Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) •
          conjEuclid vdpVec := by
  have h := ofRealEuclid_trig_pair (a t) 0 (phi t / eps)
  have hL : toEuclid ![√2 * a t * Real.cos (phi t / eps) - √2 * 0 * Real.sin (phi t / eps),
      -√2 * a t * Real.sin (phi t / eps) - √2 * 0 * Real.cos (phi t / eps)] =
      vdpAnsatz eps a phi t := by
    ext i; fin_cases i <;> simp [vdpAnsatz_def]
  rw [hL] at h; simpa using h

/-- Compatibility of `vdpAnsatz` with the single-mode `wkbModalAnsatz` from `WeaklyNonlinear`. -/
theorem vdpAnsatz_eq_wkbModalAnsatz (eps : ℝ) (a psi : ℝ → ℝ) (t : ℝ) :
    vdpAnsatz eps a (unitWkbPhase psi eps) t =
      wkbModalAnsatz (fun _ => 0) 0 ![1] ![a] ![psi] ![vdpVec] eps t := by
  have hinj : Function.Injective (ofRealEuclid (n := 2)) :=
    fun x y hxy => by ext i; simpa using congrArg (fun v => (v i).re) hxy
  apply hinj; rw [ofRealEuclid_wkbModalAnsatz, vdpAnsatz_eq_complexModal]
  ext i; rw [complexWkbModalAnsatz_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    Complex.ofReal_zero, zero_mul, zero_add]
  rw [complexWkbModalTerm_apply, unitWkbPhase_eq_wkbPhase_one]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjEuclid_apply]

private theorem ofRealEuclid_eq_vdpVec_conjSymmetric (y : EuclideanSpace ℝ (Fin 2)) :
    let c : ℂ := ((y 0 : ℂ) - Complex.I * (y 1 : ℂ)) / √2
    ofRealEuclid y =
      ((0 : ℝ) : ℂ) • ofRealEuclid (0 : EuclideanSpace ℝ (Fin 2)) +
        ∑ j : Fin 1, (![c] j • ![vdpVec] j + star (![c] j) • conjEuclid (![vdpVec] j)) := by
  intro c
  have hrt2_ne : (√2 : ℂ) ≠ 0 := by norm_num
  have hstar_c : star c = ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / √2 := by
    simp only [c, Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  ext i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    Complex.ofReal_zero, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ofRealEuclid_apply, hstar_c]
  fin_cases i
  · simp only [Fin.zero_eta, vdpVec_zero, conj_vdpVec_zero, c]
    field_simp [hrt2_ne]; rw [complex_sqrt2_pow_two]; ring
  · simp only [Fin.mk_one, vdpVec_one, conj_vdpVec_one, c]
    field_simp [hrt2_ne]; rw [complex_sqrt2_pow_two]; ring_nf; rw [Complex.I_sq]; ring

/-- Pointwise polar coordinate surjectivity on `EuclideanSpace ℝ (Fin 2)` (`eps ≠ 0`): every
state `y` at time `t` can be written in the form `vdpAnsatz eps (fun _ => a) (fun _ => phi) t`
with non-negative amplitude `0 ≤ a`. -/
theorem exists_vdpAnsatz_eq {eps : ℝ} (heps : eps ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃ a phi : ℝ, 0 ≤ a ∧ y = vdpAnsatz eps (fun _ => a) (fun _ => phi) t := by
  let c : ℂ := ((y 0 : ℂ) - Complex.I * (y 1 : ℂ)) / √2
  obtain ⟨a_vec, psi_vec, ha, hy⟩ := exists_wkbModalAnsatz_of_conjSymmetric
    (c₀ := 0) (r₀ := 0) ![1] (c := ![c]) (r := ![vdpVec]) heps t
    (ofRealEuclid_eq_vdpVec_conjSymmetric y)
  refine ⟨a_vec 0, t + eps * psi_vec 0, ha 0, ?_⟩
  have ha_eq : (fun j : Fin 1 => fun _ : ℝ => a_vec j) = ![fun _ : ℝ => a_vec 0] := by
    ext j _; fin_cases j; rfl
  have hpsi_eq : (fun j : Fin 1 => fun _ : ℝ => psi_vec j) = ![fun _ : ℝ => psi_vec 0] := by
    ext j _; fin_cases j; rfl
  rw [hy, ha_eq, hpsi_eq, ← vdpAnsatz_eq_wkbModalAnsatz]
  rfl

/-- Trajectory polar coordinate surjectivity on `EuclideanSpace ℝ (Fin 2)` (`eps ≠ 0`): every
real trajectory `y : ℝ → EuclideanSpace ℝ (Fin 2)` is represented across all times `t` as
`vdpAnsatz eps a (unitWkbPhase psi eps) t` with non-negative amplitude `0 ≤ a t`. -/
theorem exists_vdpAnsatz_trajectory {eps : ℝ} (heps : eps ≠ 0)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ∃ a psi : ℝ → ℝ, (∀ t, 0 ≤ a t) ∧ ∀ t, y t = vdpAnsatz eps a (unitWkbPhase psi eps) t := by
  let c : Fin 1 → ℝ → ℂ := ![fun t => ((y t 0 : ℂ) - Complex.I * (y t 1 : ℂ)) / √2]
  obtain ⟨a_vec, psi_vec, ha, hy⟩ := exists_wkbModalAnsatz_trajectory_of_conjSymmetric
    (c₀ := fun _ => 0) (r₀ := 0) ![1] (c := c) (r := ![vdpVec]) heps
    (fun t => ofRealEuclid_eq_vdpVec_conjSymmetric (y t))
  refine ⟨a_vec 0, psi_vec 0, fun t => ha 0 t, fun t => ?_⟩
  have ha_eq : a_vec = ![a_vec 0] := by ext j s; fin_cases j; rfl
  have hpsi_eq : psi_vec = ![psi_vec 0] := by ext j s; fin_cases j; rfl
  rw [hy t, ha_eq, hpsi_eq, ← vdpAnsatz_eq_wkbModalAnsatz]
  rfl

/-! ### Complex Bilinear Projections of the Nonlinearity -/

private theorem ofRealEuclid_vdpNonlinearField_ansatz (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) 1 =
      (Complex.I * (a t : ℂ) / √2) *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) -
      (Complex.I * (a t : ℂ) ^ 3 / (2 * √2)) *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3 +
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3) := by
  let E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
  let E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
  have hEE' : E * E' = 1 := by
    dsimp [E, E']; rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hy0 : ((vdpAnsatz eps a phi t 0 : ℝ) : ℂ) = ((a t : ℂ) / √2) * (E + E') := by
    have h0 := congrArg (fun v => v 0) (vdpAnsatz_eq_complexModal eps a phi t)
    rw [ofRealEuclid_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, vdpVec_zero, conj_vdpVec_zero] at h0
    change ((vdpAnsatz eps a phi t 0 : ℝ) : ℂ) =
      (a t : ℂ) * E * (1 / √2) + (a t : ℂ) * E' * (1 / √2) at h0
    rw [h0]; ring
  have hy1 : ((vdpAnsatz eps a phi t 1 : ℝ) : ℂ) = (Complex.I * (a t : ℂ) / √2) * (E - E') := by
    have h1 := congrArg (fun v => v 1) (vdpAnsatz_eq_complexModal eps a phi t)
    rw [ofRealEuclid_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, vdpVec_one, conj_vdpVec_one] at h1
    change ((vdpAnsatz eps a phi t 1 : ℝ) : ℂ) =
      (a t : ℂ) * E * (Complex.I / √2) + (a t : ℂ) * E' * (-Complex.I / √2) at h1
    rw [h1]; ring
  rw [ofRealEuclid_apply, vdpNonlinearField_one_coord, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow, hy0, hy1]
  change (1 - ((a t : ℂ) / √2 * (E + E')) ^ 2) * (Complex.I * (a t : ℂ) / √2 * (E - E')) =
    (Complex.I * (a t : ℂ) / √2) * (E - E') -
      (Complex.I * (a t : ℂ) ^ 3 / (2 * √2)) * (E ^ 3 + E - E' - E' ^ 3)
  field_simp [show (√2 : ℂ) ≠ 0 by norm_num]; rw [complex_sqrt2_pow_two]
  have halg : ↑(a t) * (2 - ↑(a t) ^ 2 * (E + E') ^ 2) * (E - E') * 2 =
      ↑(a t) * 2 * ((E - E') * 2 - ↑(a t) ^ 2 * (E ^ 3 - E' ^ 3 + (E * E') * (E - E'))) := by ring
  rw [halg, hEE', one_mul]; ring

/-- Complex bilinear dot product of `(0, g(y))` with `conjEuclid vdpVec` along `vdpAnsatz`. -/
theorem vdpNonlinearField_dot_conj_vdpVec (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec =
      (1 / 2 : ℂ) * (a t : ℂ) *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) -
      (1 / 4 : ℂ) * (a t : ℂ) ^ 3 *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3 +
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3) := by
  have hg := ofRealEuclid_vdpNonlinearField_ansatz eps a phi t; rw [ofRealEuclid_apply] at hg
  simp only [dotProduct, Fin.sum_univ_two, ofRealEuclid_apply, vdpNonlinearField_zero_coord,
    Complex.ofReal_zero, conj_vdpVec_zero, zero_mul, zero_add, conj_vdpVec_one]
  rw [hg]; field_simp [show (√2 : ℂ) ≠ 0 by norm_num]; rw [complex_sqrt2_pow_two, Complex.I_sq]
  ring

/-- Complex bilinear dot product of `(0, g(y))` with `vdpVec` along `vdpAnsatz`. -/
theorem vdpNonlinearField_dot_vdpVec (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec =
      -(1 / 2 : ℂ) * (a t : ℂ) *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) +
      (1 / 4 : ℂ) * (a t : ℂ) ^ 3 *
        (Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3 +
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) ^ 3) := by
  have hneg : ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec =
      -(ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) := by
    simp only [dotProduct, Fin.sum_univ_two, ofRealEuclid_apply, vdpNonlinearField_zero_coord,
      Complex.ofReal_zero, vdpVec_zero, conj_vdpVec_zero, zero_mul, zero_add, vdpVec_one,
      conj_vdpVec_one]; ring
  rw [hneg, vdpNonlinearField_dot_conj_vdpVec]; ring

private theorem vdpNonlinearField_weighted_decomp (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    let E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
    let E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
    E' * (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) =
      (1 / 2 : ℂ) * (a t : ℂ) * (1 - E' ^ 2) -
        (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 2 + 1 - E' ^ 2 - E' ^ 4) ∧
    E * (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec) =
      -(1 / 2 : ℂ) * (a t : ℂ) * (E ^ 2 - 1) +
        (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 4 + E ^ 2 - 1 - E' ^ 2) := by
  intro E E'
  have hEE' : E * E' = 1 := by
    dsimp [E, E']; rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  rw [vdpNonlinearField_dot_conj_vdpVec, vdpNonlinearField_dot_vdpVec]
  change E' * ((1 / 2 : ℂ) * (a t : ℂ) * (E - E') -
        (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 3 + E - E' - E' ^ 3)) = _ ∧
      E * (-(1 / 2 : ℂ) * (a t : ℂ) * (E - E') +
        (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 3 + E - E' - E' ^ 3)) = _
  constructor
  · calc E' * ((1 / 2 : ℂ) * (a t : ℂ) * (E - E') -
            (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 3 + E - E' - E' ^ 3))
        = (1 / 2 : ℂ) * (a t : ℂ) * (E * E' - E' ^ 2) -
            (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * ((E * E') * E ^ 2 + E * E' - E' ^ 2 - E' ^ 4) := by ring
      _ = _ := by rw [hEE', one_mul]
  · calc E * (-(1 / 2 : ℂ) * (a t : ℂ) * (E - E') +
            (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 3 + E - E' - E' ^ 3))
        = -(1 / 2 : ℂ) * (a t : ℂ) * (E ^ 2 - E * E') +
            (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 4 + E ^ 2 - E * E' - (E * E') * E' ^ 2) := by ring
      _ = _ := by rw [hEE', one_mul]

/-- Phase-weighted sum of the conjugate modal projections of `(0, g(y))`, yielding the
trigonometric right-hand side of the amplitude equation. -/
theorem vdpNonlinearField_weighted_add (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    (1 / 2 : ℂ) *
        (Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) *
            (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) +
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) *
            (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec)) =
      (((1 / 2) * a t - (1 / 4) * a t ^ 3 -
          (1 / 2) * a t * Real.cos (2 * phi t / eps) +
          (1 / 4) * a t ^ 3 * Real.cos (4 * phi t / eps) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := vdpNonlinearField_weighted_decomp eps a phi t; dsimp only at h1 h2
  set E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
  set E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
  have hcos2 : E ^ 2 + E' ^ 2 = (2 * Real.cos (2 * phi t / eps) : ℝ) := by
    simpa [E, E', Nat.cast_ofNat, mul_div_assoc'] using cexp_pow_add_neg 2 (phi t / eps)
  have hcos4 : E ^ 4 + E' ^ 4 = (2 * Real.cos (4 * phi t / eps) : ℝ) := by
    simpa [E, E', Nat.cast_ofNat, mul_div_assoc'] using cexp_pow_add_neg 4 (phi t / eps)
  calc (1 / 2 : ℂ) * (E' * _ + E * _)
      = (1 / 2 : ℂ) * (a t : ℂ) - (1 / 4 : ℂ) * (a t : ℂ) ^ 3 -
          (1 / 4 : ℂ) * (a t : ℂ) * (E ^ 2 + E' ^ 2) +
          (1 / 8 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 4 + E' ^ 4) := by rw [h1, h2]; ring
    _ = _ := by rw [hcos2, hcos4]; push_cast; ring

/-- Phase-weighted difference of the conjugate modal projections of `(0, g(y))`, yielding the
trigonometric right-hand side of the phase equation. -/
theorem vdpNonlinearField_weighted_sub (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) *
        (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) -
      Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) *
        (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec) =
      Complex.I *
        (((a t - a t ^ 3) * Real.sin (2 * phi t / eps) -
            (1 / 2) * a t ^ 3 * Real.sin (4 * phi t / eps) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := vdpNonlinearField_weighted_decomp eps a phi t; dsimp only at h1 h2
  set E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
  set E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
  have hsin2 : E ^ 2 - E' ^ 2 = 2 * Complex.I * (Real.sin (2 * phi t / eps) : ℂ) := by
    simpa [E, E', Nat.cast_ofNat, mul_div_assoc'] using cexp_pow_sub_neg 2 (phi t / eps)
  have hsin4 : E ^ 4 - E' ^ 4 = 2 * Complex.I * (Real.sin (4 * phi t / eps) : ℂ) := by
    simpa [E, E', Nat.cast_ofNat, mul_div_assoc'] using cexp_pow_sub_neg 4 (phi t / eps)
  calc E' * _ - E * _
      = (1 / 2 : ℂ) * ((a t : ℂ) - (a t : ℂ) ^ 3) * (E ^ 2 - E' ^ 2) -
          (1 / 4 : ℂ) * (a t : ℂ) ^ 3 * (E ^ 4 - E' ^ 4) := by rw [h1, h2]; ring
    _ = _ := by rw [hsin2, hsin4]; push_cast; ring

/-! ### Exact Amplitude–Phase and `(a, ψ)` Differential Equations -/

/-- Right-hand side of the van der Pol amplitude ODE in `(a, φ)` coordinates. -/
@[expose]
def vdpAmpRhs (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * a t - (1 / 4) * a t ^ 3 -
    (1 / 2) * a t * Real.cos (2 * phi t / eps) + (1 / 4) * a t ^ 3 * Real.cos (4 * phi t / eps)

/-- Definitional equation for `vdpAmpRhs`. -/
theorem vdpAmpRhs_def (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpAmpRhs eps a phi t = (1 / 2) * a t - (1 / 4) * a t ^ 3 -
      (1 / 2) * a t * Real.cos (2 * phi t / eps) + (1 / 4) * a t ^ 3 * Real.cos (4 * phi t / eps) :=
  rfl

/-- Evaluation of `vdpAmpRhs`. -/
@[simp, grind =]
theorem vdpAmpRhs_apply (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpAmpRhs eps a phi t = (1 / 2) * a t - (1 / 4) * a t ^ 3 -
      (1 / 2) * a t * Real.cos (2 * phi t / eps) + (1 / 4) * a t ^ 3 * Real.cos (4 * phi t / eps) :=
  rfl

/-- Right-hand side of the van der Pol phase ODE in `(a, φ)` coordinates. -/
@[expose]
def vdpPhiRhs (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + eps * ((1 / 2) * Real.sin (2 * phi t / eps) -
    (1 / 2) * a t ^ 2 * Real.sin (2 * phi t / eps) - (1 / 4) * a t ^ 2 * Real.sin (4 * phi t / eps))

/-- Definitional equation for `vdpPhiRhs`. -/
theorem vdpPhiRhs_def (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpPhiRhs eps a phi t = 1 + eps * ((1 / 2) * Real.sin (2 * phi t / eps) -
      (1 / 2) * a t ^ 2 * Real.sin (2 * phi t / eps) -
      (1 / 4) * a t ^ 2 * Real.sin (4 * phi t / eps)) := rfl

/-- Evaluation of `vdpPhiRhs`. -/
@[simp, grind =]
theorem vdpPhiRhs_apply (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    vdpPhiRhs eps a phi t = 1 + eps * ((1 / 2) * Real.sin (2 * phi t / eps) -
      (1 / 2) * a t ^ 2 * Real.sin (2 * phi t / eps) -
      (1 / 4) * a t ^ 2 * Real.sin (4 * phi t / eps)) := rfl

/-- Complex bilinear projection representation of `vdpPhiRhs` for nonvanishing `a t`. -/
theorem vdpPhiRhs_eq_complexProj (eps : ℝ) {a phi : ℝ → ℝ} {t : ℝ} (ha : a t ≠ 0) :
    (vdpPhiRhs eps a phi t : ℂ) =
      1 - (Complex.I * (eps : ℂ) / (2 * (a t : ℂ))) *
        (Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) *
            (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) -
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) *
            (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec)) := by
  rw [vdpNonlinearField_weighted_sub, vdpPhiRhs_apply]
  have haC : (a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast; field_simp [haC]; rw [Complex.I_sq]; ring

/-- Right-hand side of the van der Pol phase-shift ODE in `(a, ψ)` coordinates. -/
@[expose]
def vdpPsiRhs (eps : ℝ) (a psi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * Real.sin ((2 / eps) * (t + eps * psi t)) -
    (1 / 2) * a t ^ 2 * Real.sin ((2 / eps) * (t + eps * psi t)) -
    (1 / 4) * a t ^ 2 * Real.sin ((4 / eps) * (t + eps * psi t))

/-- Definitional equation for `vdpPsiRhs`. -/
theorem vdpPsiRhs_def (eps : ℝ) (a psi : ℝ → ℝ) (t : ℝ) :
    vdpPsiRhs eps a psi t = (1 / 2) * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 2) * a t ^ 2 * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 4) * a t ^ 2 * Real.sin ((4 / eps) * (t + eps * psi t)) := rfl

/-- Evaluation of `vdpPsiRhs`. -/
@[simp, grind =]
theorem vdpPsiRhs_apply (eps : ℝ) (a psi : ℝ → ℝ) (t : ℝ) :
    vdpPsiRhs eps a psi t = (1 / 2) * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 2) * a t ^ 2 * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 4) * a t ^ 2 * Real.sin ((4 / eps) * (t + eps * psi t)) := rfl

/-- Predicate expressing that `(a, φ)` solves the exact van der Pol amplitude–phase ODEs. -/
@[expose]
def IsVdpAmpPhaseSol (eps : ℝ) (a phi : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt a ((1 / 2) * a t - (1 / 4) * a t ^ 3 -
      (1 / 2) * a t * Real.cos (2 * phi t / eps) +
      (1 / 4) * a t ^ 3 * Real.cos (4 * phi t / eps)) t ∧
    HasDerivAt phi (1 + eps * ((1 / 2) * Real.sin (2 * phi t / eps) -
      (1 / 2) * a t ^ 2 * Real.sin (2 * phi t / eps) -
      (1 / 4) * a t ^ 2 * Real.sin (4 * phi t / eps))) t

/-- Definitional characterization of `IsVdpAmpPhaseSol`. -/
theorem isVdpAmpPhaseSol_def (eps : ℝ) (a phi : ℝ → ℝ) :
    IsVdpAmpPhaseSol eps a phi ↔
      ∀ t : ℝ, HasDerivAt a (vdpAmpRhs eps a phi t) t ∧ HasDerivAt phi (vdpPhiRhs eps a phi t) t :=
  Iff.rfl

/-- Characterization of `IsVdpAmpPhaseSol` via pointwise derivatives. -/
@[simp, grind =]
theorem isVdpAmpPhaseSol_iff (eps : ℝ) (a phi : ℝ → ℝ) :
    IsVdpAmpPhaseSol eps a phi ↔
      ∀ t : ℝ, HasDerivAt a (vdpAmpRhs eps a phi t) t ∧ HasDerivAt phi (vdpPhiRhs eps a phi t) t :=
  Iff.rfl

/-- Predicate expressing that `(a, ψ)` solves the exact van der Pol amplitude and phase-shift ODEs
under `φ(t) = t + ε ψ(t)`. -/
@[expose]
def IsVdpAmpPsiSol (eps : ℝ) (a psi : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt a ((1 / 2) * a t - (1 / 4) * a t ^ 3 -
      (1 / 2) * a t * Real.cos ((2 / eps) * (t + eps * psi t)) +
      (1 / 4) * a t ^ 3 * Real.cos ((4 / eps) * (t + eps * psi t))) t ∧
    HasDerivAt psi ((1 / 2) * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 2) * a t ^ 2 * Real.sin ((2 / eps) * (t + eps * psi t)) -
      (1 / 4) * a t ^ 2 * Real.sin ((4 / eps) * (t + eps * psi t))) t

/-- Definitional characterization of `IsVdpAmpPsiSol`. -/
theorem isVdpAmpPsiSol_def (eps : ℝ) (a psi : ℝ → ℝ) :
    IsVdpAmpPsiSol eps a psi ↔
      ∀ t : ℝ, HasDerivAt a (vdpAmpRhs eps a (unitWkbPhase psi eps) t) t ∧
        HasDerivAt psi (vdpPsiRhs eps a psi t) t := by
  simp only [IsVdpAmpPsiSol, vdpAmpRhs_apply, unitWkbPhase_apply, vdpPsiRhs_apply]
  refine forall_congr' fun t => ?_
  rw [show 2 * (t + eps * psi t) / eps = 2 / eps * (t + eps * psi t) by ring,
    show 4 * (t + eps * psi t) / eps = 4 / eps * (t + eps * psi t) by ring]

/-- Characterization of `IsVdpAmpPsiSol` via pointwise derivatives. -/
@[simp, grind =]
theorem isVdpAmpPsiSol_iff (eps : ℝ) (a psi : ℝ → ℝ) :
    IsVdpAmpPsiSol eps a psi ↔
      ∀ t : ℝ, HasDerivAt a (vdpAmpRhs eps a (unitWkbPhase psi eps) t) t ∧
        HasDerivAt psi (vdpPsiRhs eps a psi t) t :=
  isVdpAmpPsiSol_def eps a psi

private theorem hasDerivAt_unitWkbPhase_iff {eps : ℝ} (heps : eps ≠ 0)
    {psi : ℝ → ℝ} {psi' t : ℝ} :
    HasDerivAt (unitWkbPhase psi eps) (1 + eps * psi') t ↔ HasDerivAt psi psi' t := by
  constructor
  · intro h
    have hmul : HasDerivAt (fun s => (1 / eps) * (unitWkbPhase psi eps s - s))
        ((1 / eps) * ((1 + eps * psi') - 1)) t := (h.sub (hasDerivAt_id t)).const_mul (1 / eps)
    have hfun : (fun s => (1 / eps) * (unitWkbPhase psi eps s - s)) = psi := by
      ext s; rw [unitWkbPhase_apply]; field_simp [heps]; ring
    have hval : (1 / eps) * ((1 + eps * psi') - 1) = psi' := by field_simp [heps]; ring
    rwa [hfun, hval] at hmul
  · exact fun h => (hasDerivAt_id t).add (h.const_mul eps)

/-- Equivalence between `IsVdpAmpPhaseSol eps a (unitWkbPhase psi eps)` and
`IsVdpAmpPsiSol eps a psi` for `eps ≠ 0`. -/
theorem isVdpAmpPhaseSol_iff_ampPsi {eps : ℝ} (heps : eps ≠ 0) (a psi : ℝ → ℝ) :
    IsVdpAmpPhaseSol eps a (unitWkbPhase psi eps) ↔ IsVdpAmpPsiSol eps a psi := by
  rw [isVdpAmpPhaseSol_iff, isVdpAmpPsiSol_iff]
  refine forall_congr' fun t => and_congr Iff.rfl ?_
  rw [vdpPhiRhs_apply, show 2 * unitWkbPhase psi eps t / eps = 2 / eps * (t + eps * psi t) by
      rw [unitWkbPhase_apply]; ring,
    show 4 * unitWkbPhase psi eps t / eps = 4 / eps * (t + eps * psi t) by
      rw [unitWkbPhase_apply]; ring, ← vdpPsiRhs_apply]
  exact hasDerivAt_unitWkbPhase_iff heps

private def ofRealEuclidCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := ofRealEuclid, map_add' := ofRealEuclid_add
      map_smul' := fun c x => by ext i; simp [ofRealEuclid_apply, PiLp.smul_apply] }
    1 (fun x => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [PiLp.norm_sq_eq_of_L2])

private theorem hasDerivAt_vdpAnsatz_complex {eps : ℝ} (heps : eps ≠ 0)
    {a phi : ℝ → ℝ} {a' phi' t : ℝ}
    (ha : HasDerivAt a a' t) (hphi : HasDerivAt phi phi' t) :
    HasDerivAt (fun s => ofRealEuclid (vdpAnsatz eps a phi s))
      ((((a' : ℂ) + Complex.I * (a t : ℂ) * (phi' : ℂ) / (eps : ℂ)) *
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))) • vdpVec +
        (((a' : ℂ) - Complex.I * (a t : ℂ) * (phi' : ℂ) / (eps : ℂ)) *
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) • conjEuclid vdpVec) t := by
  have hdiv : HasDerivAt (fun s => phi s / eps) (phi' / eps) t := by
    simpa [div_eq_mul_inv] using hphi.mul_const eps⁻¹
  have h0 : HasDerivAt (fun s => vdpAnsatz eps a phi s 0)
      (√2 * a' * Real.cos (phi t / eps) -
        √2 * a t * (phi' / eps) * Real.sin (phi t / eps)) t := by
    have hfn : (fun s => vdpAnsatz eps a phi s 0) =
        (fun y => √2 * a y) * (Real.cos ∘ fun s => phi s / eps) := by
      ext s; simp [Pi.mul_apply, mul_assoc]
    rw [hfn]
    refine ((ha.const_mul √2).mul ((Real.hasDerivAt_cos (phi t / eps)).comp t hdiv)).congr_deriv ?_
    simp only [Function.comp_def]; ring
  have h1 : HasDerivAt (fun s => vdpAnsatz eps a phi s 1)
      (-√2 * a' * Real.sin (phi t / eps) -
        √2 * a t * (phi' / eps) * Real.cos (phi t / eps)) t := by
    have hfn : (fun s => vdpAnsatz eps a phi s 1) =
        (fun y => -√2 * a y) * (Real.sin ∘ fun s => phi s / eps) := by
      ext s; simp [Pi.mul_apply, mul_assoc]
    rw [hfn]
    refine ((ha.const_mul (-√2)).mul
        ((Real.hasDerivAt_sin (phi t / eps)).comp t hdiv)).congr_deriv ?_
    simp only [Function.comp_def]; ring
  have hreal : HasDerivAt (vdpAnsatz eps a phi)
      (toEuclid ![√2 * a' * Real.cos (phi t / eps) -
          √2 * a t * (phi' / eps) * Real.sin (phi t / eps),
        -√2 * a' * Real.sin (phi t / eps) -
          √2 * a t * (phi' / eps) * Real.cos (phi t / eps)]) t :=
    hasDerivAt_euclid2_iff.mpr ⟨h0, h1⟩
  refine (ofRealEuclidCLM.hasFDerivAt.comp_hasDerivAt t hreal).congr_deriv ?_
  have hpair := ofRealEuclid_trig_pair a' (a t * (phi' / eps)) (phi t / eps)
  have hvec_eq :
      (toEuclid ![√2 * a' * Real.cos (phi t / eps) -
          √2 * a t * (phi' / eps) * Real.sin (phi t / eps),
        -√2 * a' * Real.sin (phi t / eps) -
          √2 * a t * (phi' / eps) * Real.cos (phi t / eps)] : EuclideanSpace ℝ (Fin 2)) =
      toEuclid ![√2 * a' * Real.cos (phi t / eps) -
          √2 * (a t * (phi' / eps)) * Real.sin (phi t / eps),
        -√2 * a' * Real.sin (phi t / eps) -
          √2 * (a t * (phi' / eps)) * Real.cos (phi t / eps)] := by
    ext i; fin_cases i <;> simp [mul_assoc]
  change ofRealEuclid _ = _
  rw [hvec_eq, hpair]; simp only [Complex.ofReal_mul, Complex.ofReal_div]
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps
  congr 2 <;> · congr 1; field_simp [hepsC]

private theorem modal_dot_conj (c₁ c₂ : ℂ) :
    (c₁ • vdpVec + c₂ • conjEuclid vdpVec) ⬝ᵥ conjEuclid vdpVec = c₁ := by
  have h : (c₁ • vdpVec + c₂ • conjEuclid vdpVec : EuclideanSpace ℂ (Fin 2)) =
      c₁ • (vdpVec : Fin 2 → ℂ) + c₂ • (conjEuclid vdpVec : Fin 2 → ℂ) := rfl
  rw [h, add_dotProduct, smul_dotProduct, smul_dotProduct, vdpVec_dot_conj,
    conj_vdpVec_dot_self, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

private theorem modal_dot_self (c₁ c₂ : ℂ) :
    (c₁ • vdpVec + c₂ • conjEuclid vdpVec) ⬝ᵥ vdpVec = c₂ := by
  have h : (c₁ • vdpVec + c₂ • conjEuclid vdpVec : EuclideanSpace ℂ (Fin 2)) =
      c₁ • (vdpVec : Fin 2 → ℂ) + c₂ • (conjEuclid vdpVec : Fin 2 → ℂ) := rfl
  rw [h, add_dotProduct, smul_dotProduct, smul_dotProduct, vdpVec_dot_self,
    conj_vdpVec_dot, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]

private theorem modal_add_dot_conj (c₁ c₂ : ℂ) (g : EuclideanSpace ℂ (Fin 2)) :
    (c₁ • vdpVec + c₂ • conjEuclid vdpVec + g) ⬝ᵥ conjEuclid vdpVec =
      c₁ + g ⬝ᵥ conjEuclid vdpVec := by
  have h : (c₁ • vdpVec + c₂ • conjEuclid vdpVec + g : EuclideanSpace ℂ (Fin 2)) =
      (c₁ • vdpVec + c₂ • conjEuclid vdpVec : EuclideanSpace ℂ (Fin 2)) +
        (g : Fin 2 → ℂ) := rfl
  rw [h, add_dotProduct, modal_dot_conj]

private theorem modal_add_dot_self (c₁ c₂ : ℂ) (g : EuclideanSpace ℂ (Fin 2)) :
    (c₁ • vdpVec + c₂ • conjEuclid vdpVec + g) ⬝ᵥ vdpVec = c₂ + g ⬝ᵥ vdpVec := by
  have h : (c₁ • vdpVec + c₂ • conjEuclid vdpVec + g : EuclideanSpace ℂ (Fin 2)) =
      (c₁ • vdpVec + c₂ • conjEuclid vdpVec : EuclideanSpace ℂ (Fin 2)) +
        (g : Fin 2 → ℂ) := rfl
  rw [h, add_dotProduct, modal_dot_self]

private theorem euclid2_complex_ext_dot {z w : EuclideanSpace ℂ (Fin 2)}
    (h1 : z ⬝ᵥ conjEuclid vdpVec = w ⬝ᵥ conjEuclid vdpVec)
    (h2 : z ⬝ᵥ vdpVec = w ⬝ᵥ vdpVec) : z = w := by
  have hrt2_ne : (√2 : ℂ) ≠ 0 := by norm_num
  simp only [dotProduct, Fin.sum_univ_two, conj_vdpVec_zero, conj_vdpVec_one, vdpVec_zero,
    vdpVec_one] at h1 h2
  have hz0 : z 0 = w 0 := by
    have hadd := congrArg₂ (· + ·) h1 h2
    have halg : ∀ u : EuclideanSpace ℂ (Fin 2),
        (u 0 * (1 / √2) + u 1 * (-Complex.I / √2)) +
          (u 0 * (1 / √2) + u 1 * (Complex.I / √2)) = (2 / √2) * u 0 := fun u => by ring
    rw [halg z, halg w] at hadd; exact mul_left_cancel₀ (div_ne_zero (by norm_num) hrt2_ne) hadd
  have hz1 : z 1 = w 1 := by
    have hsub := congrArg₂ (· - ·) h2 h1
    have halg : ∀ u : EuclideanSpace ℂ (Fin 2),
        (u 0 * (1 / √2) + u 1 * (Complex.I / √2)) -
          (u 0 * (1 / √2) + u 1 * (-Complex.I / √2)) =
          (2 * Complex.I / √2) * u 1 := fun u => by ring
    rw [halg z, halg w] at hsub
    exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hrt2_ne) hsub
  ext i; fin_cases i <;> assumption

private theorem ofRealEuclid_linearField_ansatz (eps : ℝ) (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (linearField vdpSystem eps (vdpAnsatz eps a phi t)) =
      ((Complex.I / (eps : ℂ)) * (a t : ℂ) *
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))) • vdpVec +
        ((-Complex.I / (eps : ℂ)) * (a t : ℂ) *
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) • conjEuclid vdpVec := by
  set E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
  set E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
  have hmul :
      vdpLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ
          (ofRealEuclid (vdpAnsatz eps a phi t) : Fin 2 → ℂ) =
        ((Complex.I * (a t : ℂ) * E) • vdpVec +
          (-Complex.I * (a t : ℂ) * E') • conjEuclid vdpVec : EuclideanSpace ℂ (Fin 2)) := by
    have hmod : (ofRealEuclid (vdpAnsatz eps a phi t) : Fin 2 → ℂ) =
        ((a t : ℂ) * E) • (vdpVec : Fin 2 → ℂ) +
          ((a t : ℂ) * E') • (conjEuclid vdpVec : Fin 2 → ℂ) :=
      congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x.ofLp) (vdpAnsatz_eq_complexModal eps a phi t)
    rw [hmod, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      vdpLinearMatrix_mulVec_vdpVec, vdpLinearMatrix_mulVec_conj_vdpVec]
    ext i; simp [smul_smul]; ring
  ext i; rw [ofRealEuclid_apply, linearField_apply, vdpSystem_L]
  have hli := congrArg (fun v : Fin 2 → ℂ => v i) hmul
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Complex.coe_algebraMap, ofRealEuclid_apply] at hli ⊢
  rw [Complex.ofReal_mul, Complex.ofReal_div 1 eps, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_mul, hli]; ring

private theorem vdpPhiRhs_complex_identity {eps : ℝ} (heps : eps ≠ 0) (a phi : ℝ → ℝ) (t : ℝ) :
    Complex.I * (a t : ℂ) * (vdpPhiRhs eps a phi t : ℂ) / (eps : ℂ) =
      Complex.I * (a t : ℂ) / (eps : ℂ) +
        (1 / 2 : ℂ) *
          (Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ)) *
              (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ conjEuclid vdpVec) -
            Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ)) *
              (ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t)) ⬝ᵥ vdpVec)) := by
  rw [vdpNonlinearField_weighted_sub, vdpPhiRhs_apply]
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps
  push_cast; field_simp [hepsC]; ring

private theorem ofRealEuclid_weaklyNonlinear_ansatz_modal {eps : ℝ} (heps : eps ≠ 0)
    (a phi : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (weaklyNonlinearField vdpSystem eps (vdpAnsatz eps a phi t)) =
      (((vdpAmpRhs eps a phi t : ℂ) +
          Complex.I * (a t : ℂ) * (vdpPhiRhs eps a phi t : ℂ) / (eps : ℂ)) *
          Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))) • vdpVec +
        (((vdpAmpRhs eps a phi t : ℂ) -
          Complex.I * (a t : ℂ) * (vdpPhiRhs eps a phi t : ℂ) / (eps : ℂ)) *
          Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) • conjEuclid vdpVec := by
  let E : ℂ := Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))
  let E' : ℂ := Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))
  have hEE' : E * E' = 1 := by
    dsimp [E, E']; rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hE'E : E' * E = 1 := by rw [mul_comm]; exact hEE'
  let gVec := ofRealEuclid (vdpNonlinearField (vdpAnsatz eps a phi t))
  have hadd_w : (vdpAmpRhs eps a phi t : ℂ) =
      (1 / 2 : ℂ) * (E' * (gVec ⬝ᵥ conjEuclid vdpVec) + E * (gVec ⬝ᵥ vdpVec)) :=
    (vdpNonlinearField_weighted_add eps a phi t).symm
  have hphi_w := vdpPhiRhs_complex_identity heps a phi t
  rw [weaklyNonlinearField_def, vdpSystem_N, ofRealEuclid_add, ofRealEuclid_linearField_ansatz]
  apply euclid2_complex_ext_dot
  · rw [modal_add_dot_conj, modal_dot_conj, hadd_w, hphi_w]
    calc (Complex.I / (eps : ℂ)) * (a t : ℂ) * E + gVec ⬝ᵥ conjEuclid vdpVec
        = (Complex.I / (eps : ℂ)) * (a t : ℂ) * E +
            (E' * E) * (gVec ⬝ᵥ conjEuclid vdpVec) := by rw [hE'E, one_mul]
      _ = _ := by ring
  · rw [modal_add_dot_self, modal_dot_self, hadd_w, hphi_w]
    calc (-Complex.I / (eps : ℂ)) * (a t : ℂ) * E' + gVec ⬝ᵥ vdpVec
        = (-Complex.I / (eps : ℂ)) * (a t : ℂ) * E' +
            (E * E') * (gVec ⬝ᵥ vdpVec) := by rw [hEE', one_mul]
      _ = _ := by ring

private theorem modal_pair_eq_iff (u₁ v₁ u₂ v₂ : ℂ) (θ : ℝ) :
    ((u₁ * Complex.exp (Complex.I * (θ : ℂ))) • vdpVec +
        (v₁ * Complex.exp (-Complex.I * (θ : ℂ))) • conjEuclid vdpVec =
      (u₂ * Complex.exp (Complex.I * (θ : ℂ))) • vdpVec +
        (v₂ * Complex.exp (-Complex.I * (θ : ℂ))) • conjEuclid vdpVec) ↔
      u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) =>
      (v : Fin 2 → ℂ) ⬝ᵥ conjEuclid vdpVec) h
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v : Fin 2 → ℂ) ⬝ᵥ vdpVec) h
    rw [modal_dot_conj, modal_dot_conj] at h1; rw [modal_dot_self, modal_dot_self] at h2
    exact ⟨mul_right_cancel₀ (Complex.exp_ne_zero _) h1,
      mul_right_cancel₀ (Complex.exp_ne_zero _) h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def coordReCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => (z i).re, map_add' := fun x y => by simp, map_smul' := fun c x => by simp }
    1 (fun z => by
      rw [one_mul, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
      have h1 : (z i).re ^ 2 ≤ ‖z i‖ ^ 2 := by
        have hle : (z i).re ^ 2 ≤ Complex.normSq (z i) := by
          rw [Complex.normSq_apply, ← sq, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _)
        exact hle.trans_eq (Complex.sq_norm (z i)).symm
      have h2 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
      exact h1.trans h2)

private theorem hasDerivAt_of_ofRealEuclid {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : HasDerivAt (fun s => ofRealEuclid (f s)) (ofRealEuclid v) t) : HasDerivAt f v t :=
  hasDerivAt_euclid2_iff.mpr
    ⟨(coordReCLM 0).hasFDerivAt.comp_hasDerivAt t h, (coordReCLM 1).hasFDerivAt.comp_hasDerivAt t h⟩

/-- Pointwise equivalence between the ODE derivative condition on `vdpAnsatz` and the
algebraic amplitude–phase derivative equations when `eps ≠ 0` and `a t ≠ 0`. -/
theorem hasDerivAt_vdpAnsatz_iff {eps : ℝ} (heps : eps ≠ 0)
    {a phi : ℝ → ℝ} {a' phi' t : ℝ} (ha_ne : a t ≠ 0)
    (ha : HasDerivAt a a' t) (hphi : HasDerivAt phi phi' t) :
    HasDerivAt (vdpAnsatz eps a phi)
        (weaklyNonlinearField vdpSystem eps (vdpAnsatz eps a phi t)) t ↔
      a' = vdpAmpRhs eps a phi t ∧ phi' = vdpPhiRhs eps a phi t := by
  have hderivC := hasDerivAt_vdpAnsatz_complex heps ha hphi
  have hvec :
      HasDerivAt (vdpAnsatz eps a phi)
          (weaklyNonlinearField vdpSystem eps (vdpAnsatz eps a phi t)) t ↔
        ofRealEuclid (weaklyNonlinearField vdpSystem eps (vdpAnsatz eps a phi t)) =
          (((a' : ℂ) + Complex.I * (a t : ℂ) * (phi' : ℂ) / (eps : ℂ)) *
              Complex.exp (Complex.I * ((phi t / eps : ℝ) : ℂ))) • vdpVec +
            (((a' : ℂ) - Complex.I * (a t : ℂ) * (phi' : ℂ) / (eps : ℂ)) *
              Complex.exp (-Complex.I * ((phi t / eps : ℝ) : ℂ))) • conjEuclid vdpVec :=
    ⟨fun h => (ofRealEuclidCLM.hasFDerivAt.comp_hasDerivAt t h).unique hderivC,
      fun heq => hasDerivAt_of_ofRealEuclid (heq ▸ hderivC)⟩
  rw [hvec, ofRealEuclid_weaklyNonlinear_ansatz_modal heps a phi t, modal_pair_eq_iff]
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps
  have haC : (a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
  constructor
  · rintro ⟨h1, h2⟩
    have ha_eq : (a' : ℂ) = (vdpAmpRhs eps a phi t : ℂ) := by
      linear_combination -(h1 + h2) / 2
    have hdiv : (2 * Complex.I * (a t : ℂ) / (eps : ℂ)) * (phi' : ℂ) =
        (2 * Complex.I * (a t : ℂ) / (eps : ℂ)) * (vdpPhiRhs eps a phi t : ℂ) := by
      linear_combination -(h1 - h2)
    have hphi_eq : (phi' : ℂ) = (vdpPhiRhs eps a phi t : ℂ) :=
      mul_left_cancel₀
        (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) haC) hepsC) hdiv
    exact ⟨Complex.ofReal_inj.mp ha_eq, Complex.ofReal_inj.mp hphi_eq⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- Exact equivalence between `IsWeaklyNonlinearSol vdpSystem eps (vdpAnsatz eps a phi)` and
`IsVdpAmpPhaseSol eps a phi` for differentiable `a, phi` with nonvanishing amplitude and
`eps ≠ 0`. -/
theorem isWeaklyNonlinearSol_vdpAnsatz_iff_ampPhase {eps : ℝ} (heps : eps ≠ 0)
    {a phi : ℝ → ℝ} (ha : Differentiable ℝ a) (hphi : Differentiable ℝ phi)
    (ha_ne : ∀ t : ℝ, a t ≠ 0) :
    IsWeaklyNonlinearSol vdpSystem eps (vdpAnsatz eps a phi) ↔ IsVdpAmpPhaseSol eps a phi := by
  rw [isWeaklyNonlinearSol_iff, isVdpAmpPhaseSol_iff]
  refine forall_congr' fun t => ?_
  rw [hasDerivAt_vdpAnsatz_iff heps (ha_ne t) (ha t).hasDerivAt (hphi t).hasDerivAt]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1 ▸ (ha t).hasDerivAt, h2 ▸ (hphi t).hasDerivAt⟩,
    fun ⟨h1, h2⟩ => ⟨(ha t).hasDerivAt.unique h1, (hphi t).hasDerivAt.unique h2⟩⟩

/-- Exact equivalence between
`IsWeaklyNonlinearSol vdpSystem eps (vdpAnsatz eps a (unitWkbPhase psi eps))` and
`IsVdpAmpPsiSol eps a psi` for differentiable `a, psi` with nonvanishing amplitude and
`eps ≠ 0`. -/
theorem isWeaklyNonlinearSol_vdpAnsatz_iff {eps : ℝ} (heps : eps ≠ 0)
    {a psi : ℝ → ℝ} (ha : Differentiable ℝ a) (hpsi : Differentiable ℝ psi)
    (ha_ne : ∀ t : ℝ, a t ≠ 0) :
    IsWeaklyNonlinearSol vdpSystem eps (vdpAnsatz eps a (unitWkbPhase psi eps)) ↔
      IsVdpAmpPsiSol eps a psi := by
  have hphi : Differentiable ℝ (unitWkbPhase psi eps) :=
    fun t => ((hasDerivAt_id t).add ((hpsi t).hasDerivAt.const_mul eps)).differentiableAt
  rw [isWeaklyNonlinearSol_vdpAnsatz_iff_ampPhase heps ha hphi ha_ne]
  exact isVdpAmpPhaseSol_iff_ampPsi heps a psi

/-- Any solution `(a, ψ)` of `IsVdpAmpPsiSol eps a psi` produces a solution
`vdpAnsatz eps a (unitWkbPhase psi eps)` of `IsWeaklyNonlinearSol vdpSystem eps` for `eps ≠ 0`,
even without assuming `a t ≠ 0`. -/
theorem isWeaklyNonlinearSol_vdpAnsatz_of_ampPsi {eps : ℝ} (heps : eps ≠ 0)
    {a psi : ℝ → ℝ} (h : IsVdpAmpPsiSol eps a psi) :
    IsWeaklyNonlinearSol vdpSystem eps (vdpAnsatz eps a (unitWkbPhase psi eps)) := by
  have hphi : IsVdpAmpPhaseSol eps a (unitWkbPhase psi eps) :=
    (isVdpAmpPhaseSol_iff_ampPsi heps a psi).mpr h
  rw [isWeaklyNonlinearSol_iff]
  intro t
  obtain ⟨ha_t, hphi_t⟩ := (isVdpAmpPhaseSol_iff eps a (unitWkbPhase psi eps)).mp hphi t
  exact hasDerivAt_of_ofRealEuclid
    ((ofRealEuclid_weaklyNonlinear_ansatz_modal heps a (unitWkbPhase psi eps) t).symm ▸
      hasDerivAt_vdpAnsatz_complex heps ha_t hphi_t)

attribute [nolint defsWithUnderscore]
  IsVdpAmpPhaseSol IsVdpAmpPsiSol IsVdpFirstOrderSol IsVdpSecondOrderSol vdpAmpRhs vdpAnsatz
  vdpFirstOrderField vdpLinearMatrix vdpNonlinearField vdpNonlinearity vdpPhiRhs vdpPsiRhs
  vdpSystem vdpVec

end Papers.arxiv_2606_13807
