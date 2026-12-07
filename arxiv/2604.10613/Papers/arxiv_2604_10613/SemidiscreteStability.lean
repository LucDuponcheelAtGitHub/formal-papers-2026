module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2604_10613.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Semidiscrete Galerkin System: Well-Posedness, $L^2(\mathcal{D})$ Stability, and Moment Laws

Formalizes the semidiscrete conforming finite element analysis on $\mathcal{D} = (0, x_{\max})$:
diagonal quadratic operator estimates, mass-matrix symmetry/positive-definiteness and nonlinear
ODE reduction, Picard–Lindelöf local $C^1$ existence and Grönwall uniqueness, finite-time
$L^2(\mathcal{D})$ stability, exact discrete hypervolume conservation when $\prod_i x_i \in V_h$,
and exact discrete particle-number growth when $1 \in V_h$, verified under standard Lean axioms.

## Main declarations
- Algebraic ODE structure and well-posedness: `abs_aggForm_diag_le`, `abs_breakForm_diag_le`,
  `expandCoeffs`, `semidiscreteMassMatrix`, `semidiscreteMassMatrix_eq_gramMass`,
  `isSymm_semidiscreteMassMatrix`, `posDef_semidiscreteMassMatrix`,
  `isUnit_semidiscreteMassMatrix`, `aggTensor`, `breakTensor`, `semidiscreteQuadRHS`,
  `aggDiagMatrix`, `breakDiagMatrix`, `hadamardSq`, `semidiscreteQuadRHS_single`,
  `semidiscreteVectorField`, `semidiscrete_variational_iff_mulVec`,
  `semidiscrete_variational_iff_ode`, `exists_lipschitzOnWith_semidiscreteVectorField_closedBall`,
  `exists_local_semidiscreteSolution`, `semidiscreteSolution_unique`.
- Finite-time $L^2(\mathcal{D})$ stability: `semidiscrete_stability_le`,
  `semidiscrete_stability_of_lt_inv`.
- Hypervolume conservation and particle-number growth: `IsBoundedCombinedKernel`,
  `IsBoundedBreakageKernel.isBoundedCombinedKernel`, `truncHypervolL2`, `truncHypervolMoment`,
  `breakForm_eq_aggForm_truncHypervolL2`,
  `semidiscrete_hasDerivWithinAt_truncHypervolMoment_zero`,
  `semidiscrete_truncHypervolMoment_eq_init`, `truncConstOneL2`, `truncNumberMoment`,
  `breakForm_sub_aggForm_truncConstOneL2`, `semidiscrete_hasDerivWithinAt_truncNumberMoment`,
  `semidiscrete_truncNumberMoment_rate_nonneg`, `semidiscrete_truncNumberMoment_monotoneOn`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Section 3.1: algebraic structure, mass matrix $\mathbf{M}$, nonlinear quadratic operator
    tensors and diagonal matrices, Cauchy–Schwarz quadratic bounds, and Cauchy–Lipschitz
    (Picard–Lindelöf) local existence and uniqueness.
  - Section 3.2 (Lemma 3.1): finite-time $L^2(\mathcal{D})$ stability estimate
    $\|u_h(t)\| \le \|u_h(0)\| / (1 - K t \|u_h(0)\|)$ for $K t \|u_h(0)\| < 1$.
  - Section 3.2 (Hypervolume Conservation & Number Preservation): exact cancellation
    $\mathcal{B}(u, v; \prod_i x_i) = \mathcal{A}(u, v; \prod_i x_i)$ and zeroth-moment rate
    identity on $V_h$.

## Formalization Notes
- `arXiv:2604.10613v1`, Eq. (10) (lines 348–371) and Section 3.2 (lines 522–622): substituting
  the expansion $u_h = \sum_{i=1}^M \alpha_i \varphi_i$ into the bilinear slots of $\mathcal{A}$
  and $\mathcal{B}$ produces the full double sum $\sum_{i,k=1}^M \alpha_i \alpha_k
  (\mathcal{B}(\varphi_i, \varphi_k; \varphi_j) - \mathcal{A}(\varphi_i, \varphi_k; \varphi_j))$
  (`semidiscreteQuadRHS`), whereas Eq. (10) writes the diagonal shorthand
  $\sum_i \alpha_i^2 (\mathcal{B}(\varphi_i, \varphi_i; \varphi_j) -
  \mathcal{A}(\varphi_i, \varphi_i; \varphi_j))$ (which agrees on single basis modes,
  `semidiscreteQuadRHS_single`). All ODE equivalence, well-posedness, stability, and conservation
  theorems are proved for the exact full Galerkin bilinear expansion.
- `arXiv:2604.10613v1`, Section 3.1 (lines 449–454): the text invokes Picard–Lindelöf to claim
  global existence on $[0, T]$ for arbitrary $\boldsymbol{\alpha}^0 \in \mathbb{R}^M$, whereas the
  quadratic ODE can blow up in finite time; `exists_local_semidiscreteSolution` proves local
  existence on $[0, \delta]$, and `CaseAndBlowupErrata.lean` refutes global existence on $[0, 2]$.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal ContDiff Matrix

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Diagonal Operator Bounds, Algebraic ODE System, and Well-Posedness -/

section AlgebraicODE
variable {d M : ℕ} {xMax : Fin d → ℝ}
  {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}

/-- Diagonal quadratic Cauchy–Schwarz bound for `aggForm`. -/
theorem abs_aggForm_diag_le (hx : ∀ i, 0 ≤ xMax i) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u φ : TruncL2 xMax) :
    |aggForm xMax Γ u u φ| ≤ C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) * ‖φ‖ * ‖u‖ ^ 2 :=
  (abs_aggForm_le hx hΓ u u φ).trans_eq (by ring)

/-- Diagonal quadratic Cauchy–Schwarz bound for `breakForm`. -/
theorem abs_breakForm_diag_le (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u φ : TruncL2 xMax) :
    |breakForm xMax β Γ u u φ| ≤ C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) * ‖φ‖ * ‖u‖ ^ 2 :=
  (abs_breakForm_le hx hβ hΓ u u φ).trans_eq (by ring)

/-- Finite element basis expansion $\sum_{i=1}^M \alpha_i \varphi_i \in V_h$. -/
def expandCoeffs (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α : Fin M → ℝ) : TruncL2 xMax := ∑ i, α i • (Φ i : TruncL2 xMax)
theorem expandCoeffs_def (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) :
    expandCoeffs V_h Φ = fun α ↦ ∑ i, α i • (Φ i : TruncL2 xMax) := by rfl
@[simp, grind =] theorem expandCoeffs_apply (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (α : Fin M → ℝ) :
    expandCoeffs V_h Φ α = ∑ i, α i • (Φ i : TruncL2 xMax) := by rfl

/-- Membership `expandCoeffs V_h Φ α ∈ V_h`. -/
theorem expandCoeffs_mem (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α : Fin M → ℝ) : expandCoeffs V_h Φ α ∈ V_h :=
  Submodule.sum_mem V_h fun i _ ↦ V_h.smul_mem (α i) (Φ i).2

theorem expandCoeffs_zero (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) :
    expandCoeffs V_h Φ 0 = 0 := by simp

theorem expandCoeffs_add (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α₁ α₂ : Fin M → ℝ) :
    expandCoeffs V_h Φ (α₁ + α₂) = expandCoeffs V_h Φ α₁ + expandCoeffs V_h Φ α₂ := by
  simp only [expandCoeffs_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem expandCoeffs_smul (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (c : ℝ) (α : Fin M → ℝ) : expandCoeffs V_h Φ (c • α) = c • expandCoeffs V_h Φ α := by
  simp only [expandCoeffs_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem expandCoeffs_sub (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α₁ α₂ : Fin M → ℝ) :
    expandCoeffs V_h Φ (α₁ - α₂) = expandCoeffs V_h Φ α₁ - expandCoeffs V_h Φ α₂ := by
  simp only [expandCoeffs_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Basis coordinate reconstruction `expandCoeffs V_h Φ (Φ.repr v) = v`. -/
theorem expandCoeffs_repr (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (v : V_h) : expandCoeffs V_h Φ (Φ.repr v) = (v : TruncL2 xMax) := by
  have h := congrArg (V_h.subtype : V_h →ₗ[ℝ] TruncL2 xMax) (Φ.sum_repr v)
  simpa only [expandCoeffs_apply, map_sum, LinearMap.map_smul, Submodule.coe_subtype] using h

/-- Injectivity of `expandCoeffs V_h Φ`. -/
theorem expandCoeffs_injective (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : Function.Injective (expandCoeffs V_h Φ) := by
  intro α₁ α₂ hEq
  have hSub : ∑ i, α₁ i • Φ i = ∑ i, α₂ i • Φ i :=
    Subtype.ext (by simpa [expandCoeffs_apply] using hEq)
  exact Φ.equivFun.symm.injective (by simpa [Module.Basis.equivFun_symm_apply] using hSub)

/-- Time differentiation through `expandCoeffs V_h Φ`. -/
theorem hasDerivWithinAt_expandCoeffs (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) {α : ℝ → Fin M → ℝ} {α' : Fin M → ℝ} {s : Set ℝ} {t : ℝ}
    (hα : HasDerivWithinAt α α' s t) :
    HasDerivWithinAt (fun r ↦ expandCoeffs V_h Φ (α r)) (expandCoeffs V_h Φ α') s t := by
  simpa only [expandCoeffs_apply] using HasDerivWithinAt.fun_sum fun i _ ↦
    (hasDerivWithinAt_pi.mp hα i).smul_const (Φ i : TruncL2 xMax)

/-- Semidiscrete mass matrix
$M_{ij} = \langle \varphi_i, \varphi_j \rangle_{L^2(\mathcal{D})}$. -/
def semidiscreteMassMatrix (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (Φ i : TruncL2 xMax) (Φ j : TruncL2 xMax)
theorem semidiscreteMassMatrix_def (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : semidiscreteMassMatrix xMax V_h Φ =
      Matrix.of fun i j ↦ inner ℝ (Φ i : TruncL2 xMax) (Φ j : TruncL2 xMax) := by rfl
@[simp, grind =] theorem semidiscreteMassMatrix_apply (xMax : Fin d → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (i j : Fin M) :
    semidiscreteMassMatrix xMax V_h Φ i j =
      inner ℝ (Φ i : TruncL2 xMax) (Φ j : TruncL2 xMax) := by rfl

/-- Identification of `semidiscreteMassMatrix` with `Matrix.gramMass`. -/
theorem semidiscreteMassMatrix_eq_gramMass (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) :
    semidiscreteMassMatrix xMax V_h Φ = Matrix.gramMass V_h.subtype Φ := by
  ext i j; simp [Matrix.gramMass_apply, real_inner_comm]

/-- Symmetry of the semidiscrete mass matrix. -/
theorem isSymm_semidiscreteMassMatrix (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : (semidiscreteMassMatrix xMax V_h Φ).IsSymm := by
  rw [semidiscreteMassMatrix_eq_gramMass]; exact Matrix.isSymm_gramMass V_h.subtype Φ

/-- Positive-definiteness of the semidiscrete mass matrix. -/
theorem posDef_semidiscreteMassMatrix (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : (semidiscreteMassMatrix xMax V_h Φ).PosDef := by
  rw [semidiscreteMassMatrix_eq_gramMass]
  exact Matrix.posDef_gramMass Φ.linearIndependent
    (fun _ _ h ↦ Subtype.ext (Subtype.ext_iff.mp (by simpa using h)))

/-- Invertibility of the semidiscrete mass matrix. -/
theorem isUnit_semidiscreteMassMatrix (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : IsUnit (semidiscreteMassMatrix xMax V_h Φ) :=
  (posDef_semidiscreteMassMatrix xMax V_h Φ).isUnit

/-- Action `(M *ᵥ α') j = inner ℝ (expandCoeffs V_h Φ α') (Φ j)` of the mass matrix. -/
theorem mulVec_semidiscreteMassMatrix_apply (xMax : Fin d → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (α' : Fin M → ℝ) (j : Fin M) :
    (semidiscreteMassMatrix xMax V_h Φ *ᵥ α') j =
      inner ℝ (expandCoeffs V_h Φ α') (Φ j : TruncL2 xMax) := by
  simp only [Matrix.mulVec, dotProduct, semidiscreteMassMatrix_apply, expandCoeffs_apply,
    sum_inner, inner_smul_left, RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax), mul_comm]

/-- Full trilinear collisional loss tensor $\mathcal{A}(\varphi_i, \varphi_k; \varphi_j)$. -/
def aggTensor (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (i k j : Fin M) : ℝ :=
  aggForm xMax Γ (Φ i) (Φ k) (Φ j)
theorem aggTensor_def (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) :
    aggTensor xMax Γ V_h Φ = fun i k j ↦ aggForm xMax Γ (Φ i) (Φ k) (Φ j) := by rfl
@[simp, grind =] theorem aggTensor_apply (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (i k j : Fin M) :
    aggTensor xMax Γ V_h Φ i k j = aggForm xMax Γ (Φ i) (Φ k) (Φ j) := by rfl

/-- Full trilinear breakage gain tensor $\mathcal{B}(\varphi_i, \varphi_k; \varphi_j)$. -/
def breakTensor (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (i k j : Fin M) : ℝ :=
  breakForm xMax β Γ (Φ i) (Φ k) (Φ j)
theorem breakTensor_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) :
    breakTensor xMax β Γ V_h Φ = fun i k j ↦ breakForm xMax β Γ (Φ i) (Φ k) (Φ j) := by rfl
@[simp, grind =] theorem breakTensor_apply (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (i k j : Fin M) :
    breakTensor xMax β Γ V_h Φ i k j = breakForm xMax β Γ (Φ i) (Φ k) (Φ j) := by rfl

/-- Exact quadratic Galerkin right-hand side vector on $\mathbb{R}^M$. -/
def semidiscreteQuadRHS (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α : Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦ ∑ i, ∑ k, (breakTensor xMax β Γ V_h Φ i k j - aggTensor xMax Γ V_h Φ i k j) * α i * α k
theorem semidiscreteQuadRHS_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : semidiscreteQuadRHS xMax β Γ V_h Φ = fun α j ↦ ∑ i, ∑ k,
      (breakTensor xMax β Γ V_h Φ i k j - aggTensor xMax Γ V_h Φ i k j) * α i * α k := by rfl
@[simp, grind =] theorem semidiscreteQuadRHS_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (α : Fin M → ℝ)
    (j : Fin M) : semidiscreteQuadRHS xMax β Γ V_h Φ α j = ∑ i, ∑ k,
      (breakTensor xMax β Γ V_h Φ i k j - aggTensor xMax Γ V_h Φ i k j) * α i * α k := by rfl

/-- Diagonal collisional loss matrix $A_{ij} = \mathcal{A}(\varphi_i, \varphi_i; \varphi_j)$. -/
def aggDiagMatrix (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ aggForm xMax Γ (Φ i) (Φ i) (Φ j)
theorem aggDiagMatrix_def (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) :
    aggDiagMatrix xMax Γ V_h Φ = Matrix.of fun i j ↦ aggForm xMax Γ (Φ i) (Φ i) (Φ j) := by rfl
@[simp, grind =] theorem aggDiagMatrix_apply (xMax : Fin d → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (i j : Fin M) :
    aggDiagMatrix xMax Γ V_h Φ i j = aggForm xMax Γ (Φ i) (Φ i) (Φ j) := by rfl

/-- Diagonal breakage gain matrix $B_{ij} = \mathcal{B}(\varphi_i, \varphi_i; \varphi_j)$. -/
def breakDiagMatrix (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ breakForm xMax β Γ (Φ i) (Φ i) (Φ j)
theorem breakDiagMatrix_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : breakDiagMatrix xMax β Γ V_h Φ =
      Matrix.of fun i j ↦ breakForm xMax β Γ (Φ i) (Φ i) (Φ j) := by rfl
@[simp, grind =] theorem breakDiagMatrix_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (i j : Fin M) :
    breakDiagMatrix xMax β Γ V_h Φ i j = breakForm xMax β Γ (Φ i) (Φ i) (Φ j) := by rfl

/-- Componentwise Hadamard square $\alpha^{\odot 2}_i = \alpha_i^2$. -/
def hadamardSq (α : Fin M → ℝ) : Fin M → ℝ := fun i ↦ (α i) ^ 2
theorem hadamardSq_def : (hadamardSq : (Fin M → ℝ) → Fin M → ℝ) = fun α i ↦ (α i) ^ 2 := by rfl
@[simp, grind =] theorem hadamardSq_apply (α : Fin M → ℝ) (i : Fin M) :
    hadamardSq α i = (α i) ^ 2 := by rfl

/-- On single basis modes `Pi.single r c`, `semidiscreteQuadRHS` coincides with the diagonal
Hadamard-square expression `(B - A)ᵀ *ᵥ α^{\odot 2}`. -/
theorem semidiscreteQuadRHS_single (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (r : Fin M) (c : ℝ) :
    semidiscreteQuadRHS xMax β Γ V_h Φ (Pi.single r c) =
      (breakDiagMatrix xMax β Γ V_h Φ - aggDiagMatrix xMax Γ V_h Φ)ᵀ *ᵥ
        hadamardSq (Pi.single r c) := by
  ext j
  simp only [semidiscreteQuadRHS_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.sub_apply, breakDiagMatrix_apply, aggDiagMatrix_apply, hadamardSq_apply]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r, Finset.sum_eq_single r]
  · simp only [Pi.single_eq_same, breakTensor_apply, aggTensor_apply]; ring
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro i _ hi; exact Finset.sum_eq_zero fun k _ ↦ by simp [Pi.single_eq_of_ne hi]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Bilinear expansion of `aggForm` on `expandCoeffs V_h Φ α`. -/
theorem aggForm_expandCoeffs (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (α βc : Fin M → ℝ)
    (φ : TruncL2 xMax) :
    aggForm xMax Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ βc) φ =
      ∑ i, ∑ k, aggForm xMax Γ (Φ i) (Φ k) φ * α i * βc k := by
  have hLeft : ∀ s : Finset (Fin M), ∀ w : TruncL2 xMax,
      aggForm xMax Γ (∑ i ∈ s, α i • (Φ i : TruncL2 xMax)) w φ =
        ∑ i ∈ s, α i * aggForm xMax Γ (Φ i) w φ := by
    intro s w
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, aggForm_add_left hΓ, aggForm_smul_left, ih, Finset.sum_cons]
  have hMid : ∀ i : Fin M, ∀ s : Finset (Fin M),
      aggForm xMax Γ (Φ i) (∑ k ∈ s, βc k • (Φ k : TruncL2 xMax)) φ =
        ∑ k ∈ s, βc k * aggForm xMax Γ (Φ i) (Φ k) φ := by
    intro i s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, aggForm_add_middle hΓ, aggForm_smul_middle, ih, Finset.sum_cons]
  rw [expandCoeffs_apply, expandCoeffs_apply, hLeft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hMid, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Bilinear expansion of `breakForm` on `expandCoeffs V_h Φ α`. -/
theorem breakForm_expandCoeffs (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (α βc : Fin M → ℝ) (φ : TruncL2 xMax) :
    breakForm xMax β Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ βc) φ =
      ∑ i, ∑ k, breakForm xMax β Γ (Φ i) (Φ k) φ * α i * βc k := by
  have hLeft : ∀ s : Finset (Fin M), ∀ w : TruncL2 xMax,
      breakForm xMax β Γ (∑ i ∈ s, α i • (Φ i : TruncL2 xMax)) w φ =
        ∑ i ∈ s, α i * breakForm xMax β Γ (Φ i) w φ := by
    intro s w
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, breakForm_add_left hβ hΓ, breakForm_smul_left, ih, Finset.sum_cons]
  have hMid : ∀ i : Fin M, ∀ s : Finset (Fin M),
      breakForm xMax β Γ (Φ i) (∑ k ∈ s, βc k • (Φ k : TruncL2 xMax)) φ =
        ∑ k ∈ s, βc k * breakForm xMax β Γ (Φ i) (Φ k) φ := by
    intro i s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, breakForm_add_middle hβ hΓ, breakForm_smul_middle, ih, Finset.sum_cons]
  rw [expandCoeffs_apply, expandCoeffs_apply, hLeft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hMid, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Autonomous nonlinear ODE vector field $\mathbf{M}^{-1} \mathbf{F}(\alpha)$ on
$\mathbb{R}^M$. -/
def semidiscreteVectorField (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α : Fin M → ℝ) : Fin M → ℝ :=
  (semidiscreteMassMatrix xMax V_h Φ)⁻¹ *ᵥ semidiscreteQuadRHS xMax β Γ V_h Φ α
theorem semidiscreteVectorField_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) : semidiscreteVectorField xMax β Γ V_h Φ =
      fun α ↦ (semidiscreteMassMatrix xMax V_h Φ)⁻¹ *ᵥ semidiscreteQuadRHS xMax β Γ V_h Φ α := by
  rfl
@[simp, grind =] theorem semidiscreteVectorField_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) (α : Fin M → ℝ) :
    semidiscreteVectorField xMax β Γ V_h Φ α =
      (semidiscreteMassMatrix xMax V_h Φ)⁻¹ *ᵥ semidiscreteQuadRHS xMax β Γ V_h Φ α := by rfl

/-- Exact equivalence between the semidiscrete Galerkin variational equation on $V_h$ and the
mass-matrix algebraic system $\mathbf{M} \alpha' = \mathbf{F}(\alpha)$. -/
theorem semidiscrete_variational_iff_mulVec (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (α α' : Fin M → ℝ) :
    (∀ φ_h ∈ V_h, inner ℝ (expandCoeffs V_h Φ α') φ_h +
        aggForm xMax Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ α) φ_h =
      breakForm xMax β Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ α) φ_h) ↔
      semidiscreteMassMatrix xMax V_h Φ *ᵥ α' = semidiscreteQuadRHS xMax β Γ V_h Φ α := by
  constructor
  · intro hVar; ext j
    have hj := hVar (Φ j) (Φ j).2
    rw [mulVec_semidiscreteMassMatrix_apply, eq_sub_of_add_eq hj,
      breakForm_expandCoeffs hβ hΓ, aggForm_expandCoeffs hΓ, semidiscreteQuadRHS_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [breakTensor_apply, aggTensor_apply]; ring
  · intro hMat φ_h hφ
    let u := expandCoeffs V_h Φ α
    let u' := expandCoeffs V_h Φ α'
    have hBasis : ∀ j : Fin M, inner ℝ u' (Φ j : TruncL2 xMax) + aggForm xMax Γ u u (Φ j) =
        breakForm xMax β Γ u u (Φ j) := by
      intro j
      have hj := congrFun hMat j
      rw [mulVec_semidiscreteMassMatrix_apply] at hj; dsimp only [u', u]
      rw [hj, breakForm_expandCoeffs hβ hΓ, aggForm_expandCoeffs hΓ, semidiscreteQuadRHS_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [breakTensor_apply, aggTensor_apply]; ring
    have hSum : ∀ s : Finset (Fin M), ∀ c : Fin M → ℝ,
        inner ℝ u' (∑ j ∈ s, c j • (Φ j : TruncL2 xMax)) +
            aggForm xMax Γ u u (∑ j ∈ s, c j • (Φ j : TruncL2 xMax)) =
          breakForm xMax β Γ u u (∑ j ∈ s, c j • (Φ j : TruncL2 xMax)) := by
      intro s c
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.sum_cons, inner_add_right, inner_smul_right, aggForm_add_right hΓ,
          aggForm_smul_right, breakForm_add_right hβ hΓ, breakForm_smul_right,
          ← ih, ← hBasis a]
        ring
    have hRepr : ∑ i, (Φ.repr ⟨φ_h, hφ⟩) i • (Φ i : TruncL2 xMax) = φ_h := by
      simpa [expandCoeffs_apply] using expandCoeffs_repr V_h Φ ⟨φ_h, hφ⟩
    rw [← hRepr]; exact hSum Finset.univ (Φ.repr ⟨φ_h, hφ⟩)

/-- Exact equivalence between the semidiscrete Galerkin equation and the resolved ODE
$\alpha' = \mathbf{M}^{-1} \mathbf{F}(\alpha)$. -/
theorem semidiscrete_variational_iff_ode (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) (α α' : Fin M → ℝ) :
    (∀ φ_h ∈ V_h, inner ℝ (expandCoeffs V_h Φ α') φ_h +
        aggForm xMax Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ α) φ_h =
      breakForm xMax β Γ (expandCoeffs V_h Φ α) (expandCoeffs V_h Φ α) φ_h) ↔
      α' = semidiscreteVectorField xMax β Γ V_h Φ α := by
  rw [semidiscrete_variational_iff_mulVec hβ hΓ, semidiscreteVectorField_apply]
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_semidiscreteMassMatrix xMax V_h Φ)
  exact ⟨fun h ↦ by
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec],
    fun h ↦ by
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]⟩

/-- Smoothness ($C^1$) of the polynomial ODE vector field. -/
theorem contDiff_semidiscreteVectorField (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (V_h : Submodule ℝ (TruncL2 xMax))
    (Φ : Module.Basis (Fin M) ℝ V_h) :
    ContDiff ℝ 1 (semidiscreteVectorField xMax β Γ V_h Φ) := by
  rw [contDiff_pi]; intro l
  simp only [semidiscreteVectorField_apply, Matrix.mulVec, dotProduct, semidiscreteQuadRHS_apply]
  refine ContDiff.sum fun j _ ↦
    contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦ ?_)
  exact (contDiff_const.mul (contDiff_pi.mp contDiff_id i)).mul (contDiff_pi.mp contDiff_id k)

/-- Global local-Lipschitz regularity of `semidiscreteVectorField`. -/
theorem locallyLipschitz_semidiscreteVectorField (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h) :
    LocallyLipschitz (semidiscreteVectorField xMax β Γ V_h Φ) :=
  (contDiff_semidiscreteVectorField xMax β Γ V_h Φ).locallyLipschitz

/-- Lipschitz continuity of `semidiscreteVectorField` on every closed ball in $\mathbb{R}^M$. -/
theorem exists_lipschitzOnWith_semidiscreteVectorField_closedBall (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) (Φ : Module.Basis (Fin M) ℝ V_h)
    (α₀ : Fin M → ℝ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (semidiscreteVectorField xMax β Γ V_h Φ)
      (Metric.closedBall α₀ R) :=
  (locallyLipschitz_semidiscreteVectorField xMax β Γ V_h Φ).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall α₀ R)

/-- Picard–Lindelöf local existence of a $C^1$ semidiscrete Galerkin solution on $[0, \delta]$. -/
theorem exists_local_semidiscreteSolution (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (V_h : Submodule ℝ (TruncL2 xMax))
    [CompleteSpace V_h] (Φ : Module.Basis (Fin M) ℝ V_h) (u₀ : TruncL2 xMax) :
    ∃ δ > 0, ∃ u_h u_h_deriv : ℝ → TruncL2 xMax,
      IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ δ ∧
        ContinuousOn u_h_deriv (Icc 0 δ) := by
  let α₀ : Fin M → ℝ := Φ.repr ⟨V_h.starProjection u₀, V_h.starProjection_apply_mem u₀⟩
  let F := semidiscreteVectorField xMax β Γ V_h Φ
  have hF : ContDiff ℝ 1 F := contDiff_semidiscreteVectorField xMax β Γ V_h Φ
  obtain ⟨δ, hδ, a, r, L, K, _, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (x₀ := α₀) hF.contDiffAt
  obtain ⟨α, hα0, hαDeriv⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self r.coe_nonneg)
  have hSub : Icc 0 δ ⊆ Icc (0 - δ) (0 + δ) := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨δ, hδ, fun t ↦ expandCoeffs V_h Φ (α t), fun t ↦ expandCoeffs V_h Φ (F (α t)), ?_, ?_⟩
  · rw [isSemidiscreteSolution_iff]
    refine ⟨fun t _ ↦ expandCoeffs_mem V_h Φ (α t),
      fun t ht ↦ hasDerivWithinAt_expandCoeffs V_h Φ ((hαDeriv t (hSub ht)).mono hSub),
      ?_, fun t _ ↦ (semidiscrete_variational_iff_ode hβ hΓ V_h Φ (α t) (F (α t))).mpr rfl⟩
    have h0 : α 0 = α₀ := hα0
    rw [h0]
    exact expandCoeffs_repr V_h Φ ⟨V_h.starProjection u₀, V_h.starProjection_apply_mem u₀⟩
  · have hContα : ContinuousOn α (Icc 0 δ) :=
      fun t ht ↦ ((hαDeriv t (hSub ht)).mono hSub).continuousWithinAt
    have hContExp : Continuous (expandCoeffs V_h Φ) := by rw [expandCoeffs_def]; fun_prop
    exact hContExp.comp_continuousOn (hF.continuous.comp_continuousOn hContα)

/-- Uniqueness of semidiscrete Galerkin solutions on $[0, T]$ via quadratic difference bounds and
energy Grönwall monotonicity. -/
theorem semidiscreteSolution_unique {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {u₁ u₁' u₂ u₂' : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol₁ : IsSemidiscreteSolution xMax β Γ V_h u₁ u₁' u₀ T)
    (hSol₂ : IsSemidiscreteSolution xMax β Γ V_h u₂ u₂' u₀ T) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  rw [isSemidiscreteSolution_iff] at hSol₁ hSol₂
  rcases hSol₁ with ⟨hMem₁, hDer₁, hInit₁, hVar₁⟩
  rcases hSol₂ with ⟨hMem₂, hDer₂, hInit₂, hVar₂⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hInit₁, hInit₂]
  have hTpos : 0 < T := ht0.trans_le ht.2
  have hCont₁ : ContinuousOn (fun s ↦ ‖u₁ s‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn fun s hs ↦ (hDer₁ s hs).continuousWithinAt
  have hCont₂ : ContinuousOn (fun s ↦ ‖u₂ s‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn fun s hs ↦ (hDer₂ s hs).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont₂
  let R := max 0 (max R₁ R₂)
  have hBoundU : ∀ s ∈ Icc 0 T, ‖u₁ s‖ + ‖u₂ s‖ ≤ 2 * R := fun s hs ↦ by
    have h1 : ‖u₁ s‖ ≤ R := (Real.norm_of_nonneg (norm_nonneg (u₁ s)) ▸ hR₁ s hs).trans <|
      (le_max_left R₁ R₂).trans (le_max_right 0 _)
    have h2 : ‖u₂ s‖ ≤ R := (Real.norm_of_nonneg (norm_nonneg (u₂ s)) ▸ hR₂ s hs).trans <|
      (le_max_right R₁ R₂).trans (le_max_right 0 _)
    linarith
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K :=
    stabilityConst_nonneg hx (isBoundedCollisionKernel_iff.mp hΓ).1
      (isBoundedBreakageKernel_iff.mp hβ).1
  let C := 4 * R * K
  let e : ℝ → TruncL2 xMax := fun s ↦ u₁ s - u₂ s
  let g : ℝ → ℝ := fun s ↦ -Real.exp (-C * s) * ‖e s‖ ^ 2
  have hDerE : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ ‖e r‖ ^ 2) (2 * inner ℝ (u₁' s - u₂' s) (e s)) (Icc 0 T) s := by
    intro s hs
    have hd : HasDerivWithinAt e (u₁' s - u₂' s) (Icc 0 T) s := (hDer₁ s hs).sub (hDer₂ s hs)
    have hInner := (hd.inner ℝ hd).congr (fun r _ ↦ (real_inner_self_eq_norm_sq (e r)).symm)
      (real_inner_self_eq_norm_sq (e s)).symm
    refine hInner.congr_deriv ?_
    rw [real_inner_comm (e s) (u₁' s - u₂' s)]; ring
  have hInnerLe : ∀ s ∈ Icc 0 T, inner ℝ (u₁' s - u₂' s) (e s) ≤ 2 * R * K * ‖e s‖ ^ 2 := by
    intro s hs
    have heMem : e s ∈ V_h := V_h.sub_mem (hMem₁ s hs) (hMem₂ s hs)
    have hDiff := congrArg₂ (· - ·) (eq_sub_of_add_eq (hVar₁ s hs (e s) heMem))
      (eq_sub_of_add_eq (hVar₂ s hs (e s) heMem))
    rw [inner_sub_left, hDiff]
    have hAlg : (breakForm xMax β Γ (u₁ s) (u₁ s) (e s) - aggForm xMax Γ (u₁ s) (u₁ s) (e s)) -
          (breakForm xMax β Γ (u₂ s) (u₂ s) (e s) - aggForm xMax Γ (u₂ s) (u₂ s) (e s)) =
        (breakForm xMax β Γ (e s) (u₁ s) (e s) + breakForm xMax β Γ (u₂ s) (e s) (e s)) -
          (aggForm xMax Γ (e s) (u₁ s) (e s) + aggForm xMax Γ (u₂ s) (e s) (e s)) := by
      have hb := breakForm_diag_sub_diag hβ hΓ (u₁ s) (u₂ s) (e s)
      have ha := aggForm_diag_sub_diag hΓ (u₁ s) (u₂ s) (e s)
      dsimp only [e]; linarith
    rw [hAlg]
    refine (le_abs_self _).trans <| (abs_sub _ _).trans <|
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_breakForm_le hx hβ hΓ _ _ _)
        (abs_breakForm_le hx hβ hΓ _ _ _)))
        ((abs_add_le _ _).trans (add_le_add (abs_aggForm_le hx hΓ _ _ _)
          (abs_aggForm_le hx hΓ _ _ _)))).trans ?_
    have hFactor : C₀ * b₀ * truncVol xMax ^ ((3 : ℝ) / 2) * ‖e s‖ * ‖e s‖ * ‖u₁ s‖ +
        C₀ * b₀ * truncVol xMax ^ ((3 : ℝ) / 2) * ‖e s‖ * ‖u₂ s‖ * ‖e s‖ +
        (C₀ * truncVol xMax ^ ((1 : ℝ) / 2) * ‖e s‖ * ‖e s‖ * ‖u₁ s‖ +
          C₀ * truncVol xMax ^ ((1 : ℝ) / 2) * ‖e s‖ * ‖u₂ s‖ * ‖e s‖) =
        (‖u₁ s‖ + ‖u₂ s‖) * K * ‖e s‖ ^ 2 := by
      dsimp only [K]; rw [stabilityConst_apply]; ring
    rw [hFactor]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hBoundU s hs) hK) (sq_nonneg _)
  have hDerG : ∀ s ∈ Icc 0 T, HasDerivWithinAt g
      (Real.exp (-C * s) * (C * ‖e s‖ ^ 2 - 2 * inner ℝ (u₁' s - u₂' s) (e s))) (Icc 0 T) s := by
    intro s hs
    have hExp : HasDerivWithinAt (fun r ↦ -Real.exp (-C * r))
        (C * Real.exp (-C * s)) (Icc 0 T) s :=
      (((hasDerivAt_id s).const_mul (-C)).exp.neg.hasDerivWithinAt).congr_deriv (by simp; ring)
    refine (hExp.mul (hDerE s hs)).congr_deriv ?_; ring
  have hMono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s ↦ Real.exp (-C * s) * (C * ‖e s‖ ^ 2 - 2 * inner ℝ (u₁' s - u₂' s) (e s)))
      (fun s hs ↦ (hDerG s hs).continuousWithinAt) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs ⊢
      exact ((hDerG s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hle := hInnerLe s (Ioo_subset_Icc_self hs)
      dsimp only [C]; linarith
  have hg0 : g 0 = 0 := by simp [g, e, hInit₁, hInit₂]
  have hgt_ge : 0 ≤ g t := hg0 ▸ hMono ⟨le_rfl, hTpos.le⟩ ht ht.1
  have hgt_le : g t ≤ 0 := by
    dsimp only [g]; nlinarith [Real.exp_pos (-C * t), sq_nonneg ‖e t‖]
  have hSq0 : ‖e t‖ ^ 2 = 0 := by
    have h0 : -Real.exp (-C * t) * ‖e t‖ ^ 2 = 0 := le_antisymm hgt_le hgt_ge
    rcases mul_eq_zero.mp h0 with hexp | hsq
    · exfalso; linarith [Real.exp_pos (-C * t)]
    · exact hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hSq0))

end AlgebraicODE

/-! ### 2. Finite-Time $L^2(\mathcal{D})$ Stability of the Semidiscrete Scheme -/

section SemidiscreteStabilityBound
variable {d : ℕ} {xMax : Fin d → ℝ}
  {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
  {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
  {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ}

/-- Finite-time $L^2(\mathcal{D})$ stability estimate
$\|u_h(t)\| \le \|u_h(0)\| / (1 - K t \|u_h(0)\|)$ whenever $K t \|u_h(0)\| < 1$. -/
theorem semidiscrete_stability_le (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hKt : stabilityConst xMax C₀ b₀ * t * ‖u_h 0‖ < 1) :
    ‖u_h t‖ ≤ ‖u_h 0‖ / (1 - stabilityConst xMax C₀ b₀ * t * ‖u_h 0‖) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rw [isSemidiscreteSolution_iff] at hSol
  rcases hSol with ⟨hMem, hDer, _, hVar⟩
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K :=
    stabilityConst_nonneg hx (isBoundedCollisionKernel_iff.mp hΓ).1
      (isBoundedBreakageKernel_iff.mp hβ).1
  have hEps : ∀ ε : ℝ, 0 < ε →
      (1 - K * t * √(‖u_h 0‖ ^ 2 + ε ^ 2)) * ‖u_h t‖ ≤ √(‖u_h 0‖ ^ 2 + ε ^ 2) := by
    intro ε hε
    let r : ℝ → ℝ := fun s ↦ √(‖u_h s‖ ^ 2 + ε ^ 2)
    have hrPos : ∀ s, 0 < r s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hNormLe : ∀ s, ‖u_h s‖ ≤ r s := fun s ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (u_h s))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    let f : ℝ → ℝ := fun s ↦ (r s)⁻¹ + K * s
    have hDerF : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt f (-(inner ℝ (u_h_deriv s) (u_h s)) / r s ^ 3 + K) (Icc 0 T) s := by
      intro s hs
      have hSq : HasDerivWithinAt (fun q ↦ ‖u_h q‖ ^ 2 + ε ^ 2)
          (2 * inner ℝ (u_h_deriv s) (u_h s)) (Icc 0 T) s := by
        have hd := (hDer s hs).inner ℝ (hDer s hs)
        simpa [real_inner_self_eq_norm_sq, real_inner_comm (u_h s), two_mul] using
          hd.add_const (ε ^ 2)
      have hSqrt : HasDerivWithinAt r (inner ℝ (u_h_deriv s) (u_h s) / r s) (Icc 0 T) s := by
        refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt s hSq).congr_deriv ?_
        dsimp only [r]; field_simp [(hrPos s).ne']
      have hInv : HasDerivWithinAt (fun q ↦ (r q)⁻¹)
          (-(inner ℝ (u_h_deriv s) (u_h s)) / r s ^ 3) (Icc 0 T) s := by
        refine ((hasDerivAt_inv (hrPos s).ne').comp_hasDerivWithinAt s hSqrt).congr_deriv ?_
        field_simp [(hrPos s).ne']
      have hLin : HasDerivWithinAt (fun q ↦ K * q) K (Icc 0 T) s := by
        simpa using ((hasDerivAt_id s).const_mul K).hasDerivWithinAt
      exact hInv.add hLin
    have hSubIcc : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    have hMono : MonotoneOn f (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (f' := fun s ↦ -(inner ℝ (u_h_deriv s) (u_h s)) / r s ^ 3 + K)
        (fun s hs ↦ ((hDerF s (hSubIcc hs)).mono hSubIcc).continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs ⊢
        have hsT : Icc 0 T ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
        exact ((hDerF s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt hsT)
          |>.hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hEq := eq_sub_of_add_eq (hVar s hsT (u_h s) (hMem s hsT))
        have hLe : inner ℝ (u_h_deriv s) (u_h s) ≤ K * r s ^ 3 := by
          rw [hEq]
          refine (le_abs_self _).trans <|
            (abs_breakForm_sub_aggForm_diag_le hx hβ hΓ (u_h s)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hNormLe s) 3) hK
        have hr3 : 0 < r s ^ 3 := pow_pos (hrPos s) 3
        have hDiv : inner ℝ (u_h_deriv s) (u_h s) / r s ^ 3 ≤ K := (div_le_iff₀ hr3).mpr hLe
        rw [neg_div]; linarith
    have hf0t : (r 0)⁻¹ ≤ (r t)⁻¹ + K * t := by
      simpa [f] using hMono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    have hMul : (1 - K * t * r 0) * r t ≤ r 0 := by
      have h1 := mul_le_mul_of_nonneg_left hf0t (mul_pos (hrPos 0) (hrPos t)).le
      have hr0ne := (hrPos 0).ne'
      have hrtne := (hrPos t).ne'
      have hId1 : r 0 * r t * (r 0)⁻¹ = r t := by field_simp [hr0ne]
      have hId2 : r 0 * r t * ((r t)⁻¹ + K * t) = r 0 + K * t * r 0 * r t := by
        field_simp [hrtne]
      linarith
    rcases le_or_gt 0 (1 - K * t * r 0) with hPos | hNeg
    · exact (mul_le_mul_of_nonneg_left (hNormLe t) hPos).trans hMul
    · exact (mul_nonpos_of_nonpos_of_nonneg hNeg.le (norm_nonneg _)).trans (hrPos 0).le
  have hContL : Continuous fun ε : ℝ ↦
      (1 - K * t * √(‖u_h 0‖ ^ 2 + ε ^ 2)) * ‖u_h t‖ := by fun_prop
  have hContR : Continuous fun ε : ℝ ↦ √(‖u_h 0‖ ^ 2 + ε ^ 2) := by fun_prop
  have hLim := le_of_tendsto_of_tendsto
    ((hContL.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hContR.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun ε (hε : ε ∈ Ioi 0) ↦ hEps ε hε))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg (u_h 0))] at hLim
  exact (le_div_iff₀' (sub_pos.mpr hKt)).mpr hLim

/-- Stability bound under $t < (K \|u_h(0)\|)^{-1}$ when $K > 0$ and $u_h(0) \ne 0$. -/
theorem semidiscrete_stability_of_lt_inv (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T)
    (hK : 0 < stabilityConst xMax C₀ b₀) (hu0 : u_h 0 ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ht_lt : t < 1 / (stabilityConst xMax C₀ b₀ * ‖u_h 0‖)) :
    ‖u_h t‖ ≤ ‖u_h 0‖ / (1 - stabilityConst xMax C₀ b₀ * t * ‖u_h 0‖) := by
  refine semidiscrete_stability_le hx hβ hΓ hSol ht ?_
  have hDen : 0 < stabilityConst xMax C₀ b₀ * ‖u_h 0‖ := mul_pos hK (norm_pos_iff.mpr hu0)
  have hMul := (lt_div_iff₀ hDen).mp ht_lt
  linarith

end SemidiscreteStabilityBound

/-! ### 3. Hypervolume Conservation and Particle-Number Preservation on $\mathcal{D}$ -/

section SemidiscreteMomentConservation
variable {d : ℕ}

private lemma ae_truncDomain (xMax : Fin d → ℝ) :
    ∀ᵐ x ∂truncMeasure xMax, x ∈ truncDomain xMax := by
  rw [truncMeasure_def]; exact ae_restrict_mem (measurableSet_truncDomain xMax)

/-- Combined-kernel boundedness $|\beta(x, y, z) \Gamma(y, z)| \le M$ on $\mathcal{D}^3$,
admitting both bounded $\beta$ and physical breakage kernels $\beta(x, y, z) \propto
(\prod_i y_i)^{-1}$ whose product $\beta \Gamma$ is uniformly bounded. -/
def IsBoundedCombinedKernel (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧
    AEStronglyMeasurable (fun p : Euc[d] × Euc[d] × Euc[d] ↦ β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2)
      ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) ∧
    ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, ∀ z ∈ truncDomain xMax,
      |β x y z * Γ y z| ≤ M
@[grind =] theorem isBoundedCombinedKernel_iff {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {M : ℝ} :
    IsBoundedCombinedKernel xMax β Γ M ↔
      0 ≤ M ∧
        AEStronglyMeasurable
          (fun p : Euc[d] × Euc[d] × Euc[d] ↦ β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2)
          ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) ∧
        ∀ x ∈ truncDomain xMax, ∀ y ∈ truncDomain xMax, ∀ z ∈ truncDomain xMax,
          |β x y z * Γ y z| ≤ M := by rfl

/-- Any bounded breakage kernel paired with a bounded collision kernel satisfies
`IsBoundedCombinedKernel` with bound $b_0 C_0$. -/
theorem IsBoundedBreakageKernel.isBoundedCombinedKernel {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀) :
    IsBoundedCombinedKernel xMax β Γ (b₀ * C₀) := by
  rw [isBoundedBreakageKernel_iff] at hβ
  rw [isBoundedCollisionKernel_iff] at hΓ
  refine ⟨mul_nonneg hβ.1 hΓ.1, ?_, fun x hx y hy z hz ↦ ?_⟩
  · rw [truncMeasure_def, Measure.prod_restrict, Measure.prod_restrict]
    have hMeas3 := (measurableSet_truncDomain xMax).prod
      ((measurableSet_truncDomain xMax).prod (measurableSet_truncDomain xMax))
    exact (hβ.2.1.mul (hΓ.2.1.comp continuous_snd.continuousOn
      fun _ hp ↦ hp.2)).aestronglyMeasurable hMeas3
  · rw [abs_mul, abs_of_nonneg (hβ.2.2 x hx y hy z hz).1, abs_of_nonneg (hΓ.2.2 y hy z hz).1]
    exact mul_le_mul (hβ.2.2 x hx y hy z hz).2 (hΓ.2.2 y hy z hz).2 (hΓ.2.2 y hy z hz).1 hβ.1

private lemma memLp_hypervolWeight (xMax : Fin d → ℝ) (_hx : ∀ i, 0 ≤ xMax i) :
    MemLp (hypervolWeight : Euc[d] → ℝ) 2 (truncMeasure xMax) := by
  have hCont : Continuous (hypervolWeight : Euc[d] → ℝ) := by
    rw [hypervolWeight_def]; fun_prop
  refine MemLp.of_bound hCont.aestronglyMeasurable (truncVol xMax) ?_
  filter_upwards [ae_truncDomain xMax] with x hxD
  rw [Real.norm_eq_abs, hypervolWeight_apply, truncVol_apply,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (mem_truncDomain_iff.mp hxD i).1.le)]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (mem_truncDomain_iff.mp hxD i).1.le)
    fun i _ ↦ (mem_truncDomain_iff.mp hxD i).2.le

/-- Canonical $L^2(\mathcal{D})$ element representing the hypervolume weight $\prod_i x_i$. -/
def truncHypervolL2 (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i) : TruncL2 xMax :=
  (memLp_hypervolWeight xMax hx).toLp hypervolWeight

/-- Almost-everywhere evaluation of `truncHypervolL2`. -/
theorem coeFn_truncHypervolL2 (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i) :
    (truncHypervolL2 xMax hx : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] hypervolWeight :=
  MemLp.coeFn_toLp (memLp_hypervolWeight xMax hx)

/-- Discrete hypervolume functional $\langle v, \prod_i x_i \rangle_{L^2(\mathcal{D})}$. -/
def truncHypervolMoment (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i) (v : TruncL2 xMax) : ℝ :=
  inner ℝ v (truncHypervolL2 xMax hx)
theorem truncHypervolMoment_def (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i) :
    truncHypervolMoment xMax hx = fun v ↦ inner ℝ v (truncHypervolL2 xMax hx) := by rfl
@[simp, grind =] theorem truncHypervolMoment_apply (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i)
    (v : TruncL2 xMax) : truncHypervolMoment xMax hx v = inner ℝ v (truncHypervolL2 xMax hx) := by
  rfl

/-- Integral representation of `truncHypervolMoment`. -/
theorem truncHypervolMoment_eq_integral (xMax : Fin d → ℝ) (hx : ∀ i, 0 ≤ xMax i)
    (v : TruncL2 xMax) :
    truncHypervolMoment xMax hx v =
      ∫ x, hypervolWeight x * (v : Euc[d] → ℝ) x ∂truncMeasure xMax := by
  rw [truncHypervolMoment_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_truncHypervolL2 xMax hx] with x hxEq
  simp only [RCLike.inner_apply, conj_trivial, hxEq]

/-- Canonical $L^2(\mathcal{D})$ element representing the constant function $1$. -/
def truncConstOneL2 (xMax : Fin d → ℝ) : TruncL2 xMax := Lp.const 2 (truncMeasure xMax) (1 : ℝ)

/-- Almost-everywhere evaluation of `truncConstOneL2`. -/
theorem coeFn_truncConstOneL2 (xMax : Fin d → ℝ) :
    (truncConstOneL2 xMax : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] fun _ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 (truncMeasure xMax) (1 : ℝ)

/-- Discrete total particle-number functional $\langle v, 1 \rangle_{L^2(\mathcal{D})}$. -/
def truncNumberMoment (xMax : Fin d → ℝ) (v : TruncL2 xMax) : ℝ :=
  inner ℝ v (truncConstOneL2 xMax)
theorem truncNumberMoment_def (xMax : Fin d → ℝ) :
    truncNumberMoment xMax = fun v ↦ inner ℝ v (truncConstOneL2 xMax) := by rfl
@[simp, grind =] theorem truncNumberMoment_apply (xMax : Fin d → ℝ) (v : TruncL2 xMax) :
    truncNumberMoment xMax v = inner ℝ v (truncConstOneL2 xMax) := by rfl

/-- Integral representation of `truncNumberMoment`. -/
theorem truncNumberMoment_eq_integral (xMax : Fin d → ℝ) (v : TruncL2 xMax) :
    truncNumberMoment xMax v = ∫ x, (v : Euc[d] → ℝ) x ∂truncMeasure xMax := by
  rw [truncNumberMoment_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_truncConstOneL2 xMax] with x hxEq
  simp [RCLike.inner_apply, hxEq]

section MomentProofs
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
  {Γ ν : Euc[d] → Euc[d] → ℝ} {C₀ M : ℝ}

private lemma integrable_truncL2' (w : TruncL2 xMax) :
    Integrable (w : Euc[d] → ℝ) (truncMeasure xMax) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (truncConstOneL2 xMax) w).congr ?_
  filter_upwards [coeFn_truncConstOneL2 xMax] with x hx
  simp [RCLike.inner_apply, hx]

private lemma integrable_mul_truncL2' (f g : TruncL2 xMax) :
    Integrable (fun x ↦ (f : Euc[d] → ℝ) x * (g : Euc[d] → ℝ) x) (truncMeasure xMax) :=
  (L2.integrable_inner (𝕜 := ℝ) g f).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply])

private lemma aggForm_eq_weighted_prod (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {φ : TruncL2 xMax} {w : Euc[d] → ℝ} (hφ : (φ : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] w)
    (u v : TruncL2 xMax) :
    Integrable (fun q : Euc[d] × Euc[d] ↦ w q.1 * (Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 *
      (v : Euc[d] → ℝ) q.2)) ((truncMeasure xMax).prod (truncMeasure xMax)) ∧
    aggForm xMax Γ u v φ = ∫ q, w q.1 * (Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 *
      (v : Euc[d] → ℝ) q.2) ∂(truncMeasure xMax).prod (truncMeasure xMax) := by
  rw [isBoundedCollisionKernel_iff] at hΓ
  have hMeasΓ : AEStronglyMeasurable (Function.uncurry Γ)
      ((truncMeasure xMax).prod (truncMeasure xMax)) := by
    rw [truncMeasure_def, Measure.prod_restrict]
    exact hΓ.2.1.aestronglyMeasurable
      ((measurableSet_truncDomain xMax).prod (measurableSet_truncDomain xMax))
  have hBddΓ : ∀ᵐ q ∂(truncMeasure xMax).prod (truncMeasure xMax),
      ‖Function.uncurry Γ q‖ ≤ C₀ := by
    rw [truncMeasure_def, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_truncDomain xMax).prod
      (measurableSet_truncDomain xMax))] with ⟨x, y⟩ ⟨hx, hy⟩
    simpa [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hΓ.2.2 x hx y hy).1] using
      (hΓ.2.2 x hx y hy).2
  have hIntφ := ((integrable_mul_truncL2' φ u).mul_prod (integrable_truncL2' v)).bdd_mul
    hMeasΓ hBddΓ
  have hCongr : (fun q : Euc[d] × Euc[d] ↦ Function.uncurry Γ q *
        (((φ : Euc[d] → ℝ) q.1 * (u : Euc[d] → ℝ) q.1) * (v : Euc[d] → ℝ) q.2)) =ᵐ[
          (truncMeasure xMax).prod (truncMeasure xMax)]
      fun q ↦ w q.1 * (Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφ] with ⟨x, y⟩ hx
    dsimp only [Function.uncurry] at hx ⊢; rw [hx]; ring
  refine ⟨hIntφ.congr hCongr, ?_⟩
  rw [← integral_congr_ae hCongr, MeasureTheory.integral_prod _ hIntφ, aggForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.uncurry]
  simp_rw [show ∀ y, Γ x y * (((φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x) * (v : Euc[d] → ℝ) y) =
    ((φ : Euc[d] → ℝ) x * (u : Euc[d] → ℝ) x) * (Γ x y * (v : Euc[d] → ℝ) y) from fun _ ↦ by ring,
    integral_const_mul]

private lemma breakForm_eq_lowerBox_prod (hK : IsBoundedCombinedKernel xMax β Γ M)
    {φ : TruncL2 xMax} {w : Euc[d] → ℝ} (hφ : (φ : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] w)
    (u v : TruncL2 xMax) :
    Integrable (fun q : Euc[d] × Euc[d] ↦
      (∫ x in lowerBox q.1, w x * (β x q.1 q.2 * Γ q.1 q.2)) *
        ((u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2))
      ((truncMeasure xMax).prod (truncMeasure xMax)) ∧
    breakForm xMax β Γ u v φ = ∫ q,
      (∫ x in lowerBox q.1, w x * (β x q.1 q.2 * Γ q.1 q.2)) *
        ((u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2)
      ∂(truncMeasure xMax).prod (truncMeasure xMax) := by
  rw [isBoundedCombinedKernel_iff] at hK
  let S : Set (Euc[d] × Euc[d] × Euc[d]) := {p | p.2.1 ∈ upperTruncBox xMax p.1}
  have hMeasS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, {p | p.1 i ≤ p.2.1 i} ∩ {p | p.2.1 i < xMax i} by ext; simp [S]]
    exact .iInter fun i ↦ (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hBddK : ∀ᵐ p ∂(truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax)),
      ‖β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2‖ ≤ M := by
    rw [truncMeasure_def, Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_truncDomain xMax).prod
      ((measurableSet_truncDomain xMax).prod (measurableSet_truncDomain xMax)))] with
      ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simpa only [Real.norm_eq_abs] using hK.2.2 x hx y hy z hz
  let F := S.indicator fun p : Euc[d] × Euc[d] × Euc[d] ↦
    (β p.1 p.2.1 p.2.2 * Γ p.2.1 p.2.2) *
      ((φ : Euc[d] → ℝ) p.1 * ((u : Euc[d] → ℝ) p.2.1 * (v : Euc[d] → ℝ) p.2.2))
  have hIntF : Integrable F
      ((truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax))) :=
    (((integrable_truncL2' φ).mul_prod ((integrable_truncL2' u).mul_prod
      (integrable_truncL2' v))).bdd_mul hK.2.1 hBddK).indicator hMeasS
  have hEqBreak : breakForm xMax β Γ u v φ = ∫ p, F p
      ∂(truncMeasure xMax).prod ((truncMeasure xMax).prod (truncMeasure xMax)) := by
    rw [MeasureTheory.integral_prod _ hIntF, breakForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_truncDomain xMax, hIntF.prod_right_ae] with x hx hxInt
    have hRestr : volume.restrict (upperTruncBox xMax x) =
        (truncMeasure xMax).restrict (upperTruncBox xMax x) := by
      rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_upperTruncBox xMax x),
        inter_eq_self_of_subset_left (upperTruncBox_subset_truncDomain hx)]
    rw [MeasureTheory.integral_prod _ hxInt, hRestr,
      ← integral_indicator (measurableSet_upperTruncBox xMax x), ← integral_const_mul]
    congr 1; ext y; by_cases hy : y ∈ upperTruncBox xMax x
    · rw [indicator_of_mem hy, ← integral_const_mul]; congr 1; ext z
      have hp : (x, y, z) ∈ S := hy
      simp only [F, indicator_of_mem hp]; ring
    · have h0 : (fun z ↦ F (x, y, z)) = 0 :=
        funext fun z ↦ indicator_of_notMem (show (x, y, z) ∉ S from hy) _
      simp [hy, h0]
  have hLowerSub : ∀ {y : Euc[d]}, y ∈ truncDomain xMax →
      lowerBox y ⊆ (truncDomain xMax : Set Euc[d]) := fun hy _ hx ↦
    (mem_truncDomain_and_mem_upperTruncBox_iff.mpr ⟨hy, hx⟩).1
  have hSliceYZ : (fun q : Euc[d] × Euc[d] ↦ ∫ x, F (x, q) ∂truncMeasure xMax) =ᵐ[
        (truncMeasure xMax).prod (truncMeasure xMax)]
      fun q ↦ (∫ x in lowerBox q.1, w x * (β x q.1 q.2 * Γ q.1 q.2)) *
        ((u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2) := by
    have hD2 : ∀ᵐ q ∂(truncMeasure xMax).prod (truncMeasure xMax),
        q.1 ∈ truncDomain xMax ∧ q.2 ∈ truncDomain xMax := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_truncDomain xMax),
        Measure.quasiMeasurePreserving_snd.ae (ae_truncDomain xMax)] with q h1 h2 using ⟨h1, h2⟩
    filter_upwards [hD2] with ⟨y, z⟩ ⟨hy, _⟩
    dsimp only
    have hRestrL : (truncMeasure xMax).restrict (lowerBox y) = volume.restrict (lowerBox y) := by
      rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_lowerBox y),
        inter_eq_self_of_subset_left (hLowerSub hy)]
    have hInd : (fun x ↦ F (x, y, z)) =ᵐ[truncMeasure xMax]
        (lowerBox y).indicator fun x ↦
          (w x * (β x y z * Γ y z)) * ((u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z) := by
      filter_upwards [ae_truncDomain xMax, hφ] with x hx hφx
      have hiff : (x, y, z) ∈ S ↔ x ∈ lowerBox y :=
        ⟨fun hxy ↦ (mem_truncDomain_and_mem_upperTruncBox_iff.mp ⟨hx, hxy⟩).2,
          fun hxl ↦ (mem_truncDomain_and_mem_upperTruncBox_iff.mpr ⟨hy, hxl⟩).2⟩
      by_cases hxl : x ∈ lowerBox y
      · simp only [F, hxl, indicator_of_mem, indicator_of_mem (hiff.mpr hxl), hφx]; ring
      · simp [F, hxl, indicator_of_notMem (fun h ↦ hxl (hiff.mp h))]
    rw [integral_congr_ae hInd, integral_indicator (measurableSet_lowerBox y), hRestrL,
      integral_mul_const]
  refine ⟨hIntF.integral_prod_right.congr hSliceYZ, ?_⟩
  rw [hEqBreak, MeasureTheory.integral_prod_symm F hIntF, integral_congr_ae hSliceYZ]

/-- Exact equality $\mathcal{B}(u, v; \prod_i x_i) = \mathcal{A}(u, v; \prod_i x_i)$ on
$L^2(\mathcal{D})$ under local fragment hypervolume conservation. -/
theorem breakForm_eq_aggForm_truncHypervolL2 (hx : ∀ i, 0 ≤ xMax i)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hCons : ConservesFragmentHypervolume (truncDomain xMax) β) (u v : TruncL2 xMax) :
    breakForm xMax β Γ u v (truncHypervolL2 xMax hx) =
      aggForm xMax Γ u v (truncHypervolL2 xMax hx) := by
  rw [conservesFragmentHypervolume_iff] at hCons
  rw [(breakForm_eq_lowerBox_prod hK (coeFn_truncHypervolL2 xMax hx) u v).2,
    (aggForm_eq_weighted_prod hΓ (coeFn_truncHypervolL2 xMax hx) u v).2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_truncDomain xMax),
    Measure.quasiMeasurePreserving_snd.ae (ae_truncDomain xMax)] with ⟨y, z⟩ hy hz
  dsimp only
  have hInt : (∫ x in lowerBox y, hypervolWeight x * (β x y z * Γ y z)) =
      hypervolWeight y * Γ y z := by
    simp_rw [show ∀ x, hypervolWeight x * (β x y z * Γ y z) =
      (hypervolWeight x * β x y z) * Γ y z from fun _ ↦ by ring,
      integral_mul_const, (hCons y hy z hz).2]
  rw [hInt]; ring

/-- Zero time derivative of discrete total hypervolume along a semidiscrete Galerkin solution when
$\prod_i x_i \in V_h$. -/
theorem semidiscrete_hasDerivWithinAt_truncHypervolMoment_zero
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T t : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hCons : ConservesFragmentHypervolume (truncDomain xMax) β)
    (hMemW : truncHypervolL2 xMax hx ∈ V_h)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ truncHypervolMoment xMax hx (u_h s)) 0 (Icc 0 T) t := by
  rw [isSemidiscreteSolution_iff] at hSol
  rcases hSol with ⟨_, hDer, _, hVar⟩
  have hd := (hDer t ht).inner ℝ (hasDerivWithinAt_const t (Icc 0 T) (truncHypervolL2 xMax hx))
  have hZero : inner ℝ (u_h_deriv t) (truncHypervolL2 xMax hx) = 0 := by
    have hv := eq_sub_of_add_eq (hVar t ht (truncHypervolL2 xMax hx) hMemW)
    rw [hv, breakForm_eq_aggForm_truncHypervolL2 hx hΓ hK hCons, sub_self]
  simpa [truncHypervolMoment_apply, hZero] using hd

/-- Exact hypervolume invariance `truncHypervolMoment (u_h t) = truncHypervolMoment (u_h 0)` on
$[0, T]$ when $\prod_i x_i \in V_h$. -/
theorem semidiscrete_truncHypervolMoment_eq_init
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T t : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hCons : ConservesFragmentHypervolume (truncDomain xMax) β)
    (hMemW : truncHypervolL2 xMax hx ∈ V_h)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T) (ht : t ∈ Icc 0 T) :
    truncHypervolMoment xMax hx (u_h t) = truncHypervolMoment xMax hx (u_h 0) :=
  isPreconnected_Icc.eq_of_hasDerivWithinAt_zero
    (fun _ hs ↦
      semidiscrete_hasDerivWithinAt_truncHypervolMoment_zero hx hΓ hK hCons hMemW hSol hs)
    ht ⟨le_rfl, ht.1.trans ht.2⟩

/-- Exact zeroth-moment net production identity $\mathcal{B}(u, v; 1) - \mathcal{A}(u, v; 1)$ on
$L^2(\mathcal{D})$ under fragment multiplicity $\nu$. -/
theorem breakForm_sub_aggForm_truncConstOneL2 (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hMult : HasFragmentMultiplicity (truncDomain xMax) β ν) (u v : TruncL2 xMax) :
    breakForm xMax β Γ u v (truncConstOneL2 xMax) - aggForm xMax Γ u v (truncConstOneL2 xMax) =
      ∫ z, ∫ y, (ν y z - 1) * Γ y z * (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z
        ∂truncMeasure xMax ∂truncMeasure xMax := by
  rw [hasFragmentMultiplicity_iff] at hMult
  obtain ⟨hIntB, hEqB⟩ := breakForm_eq_lowerBox_prod hK (coeFn_truncConstOneL2 xMax) u v
  obtain ⟨hIntA, hEqA⟩ := aggForm_eq_weighted_prod hΓ (coeFn_truncConstOneL2 xMax) u v
  have hCongrB : (fun q : Euc[d] × Euc[d] ↦
        (∫ x in lowerBox q.1, (1 : ℝ) * (β x q.1 q.2 * Γ q.1 q.2)) *
          ((u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2)) =ᵐ[
            (truncMeasure xMax).prod (truncMeasure xMax)]
      fun q ↦ ν q.1 q.2 * Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_truncDomain xMax),
      Measure.quasiMeasurePreserving_snd.ae (ae_truncDomain xMax)] with ⟨y, z⟩ hy hz
    dsimp only
    simp_rw [one_mul, integral_mul_const, (hMult y hy z hz).2.1]; ring
  have hIntNu := hIntB.congr hCongrB
  have hIntOne : Integrable (fun q : Euc[d] × Euc[d] ↦
      Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2)
      ((truncMeasure xMax).prod (truncMeasure xMax)) := by simpa only [one_mul] using hIntA
  have hSubInt : Integrable (fun q : Euc[d] × Euc[d] ↦
      ν q.1 q.2 * Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2 -
        Γ q.1 q.2 * (u : Euc[d] → ℝ) q.1 * (v : Euc[d] → ℝ) q.2)
      ((truncMeasure xMax).prod (truncMeasure xMax)) := hIntNu.sub hIntOne
  rw [hEqB, integral_congr_ae hCongrB, hEqA]
  simp only [one_mul]
  rw [← integral_sub hIntNu hIntOne, MeasureTheory.integral_prod_symm _ hSubInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring))

/-- Exact particle-number rate law along a semidiscrete Galerkin solution when $1 \in V_h$. -/
theorem semidiscrete_hasDerivWithinAt_truncNumberMoment
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T t : ℝ}
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hMult : HasFragmentMultiplicity (truncDomain xMax) β ν)
    (hMem1 : truncConstOneL2 xMax ∈ V_h)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ truncNumberMoment xMax (u_h s))
      (∫ z, ∫ y, (ν y z - 1) * Γ y z * (u_h t : Euc[d] → ℝ) y * (u_h t : Euc[d] → ℝ) z
        ∂truncMeasure xMax ∂truncMeasure xMax) (Icc 0 T) t := by
  rw [isSemidiscreteSolution_iff] at hSol
  rcases hSol with ⟨_, hDer, _, hVar⟩
  have hd := (hDer t ht).inner ℝ (hasDerivWithinAt_const t (Icc 0 T) (truncConstOneL2 xMax))
  have hv := eq_sub_of_add_eq (hVar t ht (truncConstOneL2 xMax) hMem1)
  rw [breakForm_sub_aggForm_truncConstOneL2 hΓ hK hMult] at hv
  simpa [truncNumberMoment_apply, hv] using hd

/-- Nonnegativity of the semidiscrete particle-number production rate for $u_h(t) \ge 0$ a.e. -/
theorem semidiscrete_truncNumberMoment_rate_nonneg (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hMult : HasFragmentMultiplicity (truncDomain xMax) β ν)
    {u : TruncL2 xMax} (hu : 0 ≤ᵐ[truncMeasure xMax] (u : Euc[d] → ℝ)) :
    0 ≤ ∫ z, ∫ y, (ν y z - 1) * Γ y z * (u : Euc[d] → ℝ) y * (u : Euc[d] → ℝ) z
      ∂truncMeasure xMax ∂truncMeasure xMax := by
  rw [isBoundedCollisionKernel_iff] at hΓ
  rw [hasFragmentMultiplicity_iff] at hMult
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_truncDomain xMax, hu] with z hz huz
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_truncDomain xMax, hu] with y hy huy
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [(hMult y hy z hz).2.2])
    (hΓ.2.2 y hy z hz).1) huy) huz

/-- Monotonicity of total particle number on $[0, T]$ along a.e.-nonnegative semidiscrete
solutions when $1 \in V_h$. -/
theorem semidiscrete_truncNumberMoment_monotoneOn
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]
    {u_h u_h_deriv : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ}
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hK : IsBoundedCombinedKernel xMax β Γ M)
    (hMult : HasFragmentMultiplicity (truncDomain xMax) β ν)
    (hMem1 : truncConstOneL2 xMax ∈ V_h)
    (hSol : IsSemidiscreteSolution xMax β Γ V_h u_h u_h_deriv u₀ T)
    (hu : ∀ t ∈ Icc 0 T, 0 ≤ᵐ[truncMeasure xMax] (u_h t : Euc[d] → ℝ)) :
    MonotoneOn (fun s ↦ truncNumberMoment xMax (u_h s)) (Icc 0 T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (f' := fun t ↦ ∫ z, ∫ y, (ν y z - 1) * Γ y z * (u_h t : Euc[d] → ℝ) y *
      (u_h t : Euc[d] → ℝ) z ∂truncMeasure xMax ∂truncMeasure xMax)
    (fun t ht ↦ (semidiscrete_hasDerivWithinAt_truncNumberMoment hΓ hK hMult hMem1 hSol ht)
      |>.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht ⊢
    exact ((semidiscrete_hasDerivWithinAt_truncNumberMoment hΓ hK hMult hMem1 hSol
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact semidiscrete_truncNumberMoment_rate_nonneg hΓ hMult (hu t (Ioo_subset_Icc_self ht))

end MomentProofs
end SemidiscreteMomentConservation

end

end Papers.arxiv_2604_10613
