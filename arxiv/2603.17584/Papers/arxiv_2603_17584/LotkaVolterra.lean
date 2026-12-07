module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. Mooij, M. Baudena, A. S. von der
   Heydt, L. Miele, I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive
   networks", arXiv:2603.17584 (v2), https://arxiv.org/abs/2603.17584. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Competitive Lotka–Volterra Dynamics, Jacobian Stability, and Critical Coupling

This module formalizes the competitive Lotka–Volterra dynamical system on finite simple graphs,
its equilibrium branch, Jacobian linearization and Hurwitz stability, coexistence coupling, and
connected-component decomposition of the critical coupling threshold.

## Main declarations

- **Lotka–Volterra vector field and equilibria**: `lvVectorField`, `lvVectorField_def`,
  `lvVectorField_apply`, `lvVectorField_eq_neighborFinset`, `IsLVEquilibrium`,
  `isLVEquilibrium_def`, `isLVEquilibrium_iff`, `IsFeasibleEquilibrium`,
  `isFeasibleEquilibrium_def`, `isFeasibleEquilibrium_iff`, `isFeasibleEquilibrium_iff_mulVec`.
- **Jacobian linearization and differentiability**: `lvJacobian`, `lvJacobian_def`,
  `lvJacobian_apply`, `hasFDerivAt_lvVectorField`, `lvJacobian_eq_neg_diagonal_mul`,
  `lvJacobian_apply_of_equilibrium`.
- **Equilibrium branch and continuity**: `lvEquilibrium`, `lvEquilibrium_def`,
  `lvEquilibrium_apply`, `mulVec_lvEquilibrium_of_isUnit`, `eq_lvEquilibrium_of_mulVec_eq_one`,
  `eq_lvEquilibrium_of_isFeasibleEquilibrium`, `isLVEquilibrium_lvEquilibrium_of_isUnit`,
  `continuousOn_lvEquilibrium`.
- **Spectral and Hurwitz stability bridges**: `isSymm_one_add_smul_adjMatrix`,
  `posDef_one_add_smul_adjMatrix_iff`, `minEigenvalue_adjMatrix_le_neg_one`,
  `posDef_one_add_smul_adjMatrix_iff_lt`, `lvJacobian_conj_sqrt`,
  `posDef_diagonal_sqrt_mul_iff`, `neg_lvJacobian_eigenvalue_pos_iff`,
  `lvJacobian_hurwitz_of_posDef`, `det_lvJacobian_eq_zero_at_neg_inv_minEigenvalue`,
  `zero_mem_spectrum_lvJacobian_at_neg_inv_minEigenvalue`.
- **Critical coupling and connected-component decomposition**: `IsCoexistenceCoupling`,
  `isCoexistenceCoupling_def`, `isCoexistenceCoupling_iff`,
  `isFeasibleEquilibrium_lvEquilibrium_of_isCoexistenceCoupling`, `criticalCoupling`,
  `criticalCoupling_def`, `criticalCouplingENN`, `criticalCouplingENN_def`,
  `isCoexistenceCoupling_zero`, `criticalCoupling_nonneg`, `criticalCoupling_eq_sSup`,
  `isCoexistenceCoupling_of_lt`, `criticalCoupling_eq_sInf_zero_or_not_posDef`,
  `exists_zero_of_criticalCoupling_lt`, `iso_isCoexistenceCoupling_iff`,
  `iso_criticalCoupling_eq`, `iso_criticalCouplingENN_eq`,
  `isCoexistenceCoupling_iff_forall_connectedComponent`,
  `isCoexistenceCoupling_of_edgeFinset_eq_empty`, `criticalCoupling_le_induce_component`,
  `criticalCouplingENN_eq_iInf_component`, `criticalCoupling_eq_of_forall_component_eq_top_aux`.

## Source correspondence

Formalizes Section 2 (Equations (1)–(5)) and the setup of Section 2.1 of M. N. Mooij, M. Baudena,
A. S. von der Heydt, L. Miele, and I. Kryven, "A dynamic mechanism for prevalence of triangles in
competitive networks", `arXiv:2603.17584v2`.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2603_17584

/-! ### 1. Competitive Lotka–Volterra Vector Field and Equilibria -/

section VectorField

variable {V : Type*} [Fintype V]

/-- The competitive Lotka–Volterra vector field on a finite simple graph `G` with competitive
pressure `τ : ℝ` and species abundance vector `x : V → ℝ`:
`(lvVectorField G τ x) i = x i * (1 - x i) - τ * ∑ j, G.adjMatrix ℝ i j * x i * x j`. -/
def lvVectorField (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i ↦ x i * (1 - x i) - τ * ∑ j : V, G.adjMatrix ℝ i j * x i * x j

/-- Definitional expansion of `lvVectorField`. -/
theorem lvVectorField_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    lvVectorField G τ x =
      fun i ↦ x i * (1 - x i) - τ * ∑ j : V, G.adjMatrix ℝ i j * x i * x j :=
  rfl

/-- Coordinatewise evaluation of `lvVectorField`. -/
@[simp, grind =]
theorem lvVectorField_apply (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ)
    (i : V) :
    lvVectorField G τ x i =
      x i * (1 - x i) - τ * ∑ j : V, G.adjMatrix ℝ i j * x i * x j :=
  rfl

/-- Expresses `lvVectorField G τ x i` as a sum over `G.neighborFinset i`. -/
theorem lvVectorField_eq_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (x : V → ℝ) (i : V) :
    lvVectorField G τ x i = x i * (1 - x i) - τ * ∑ j ∈ G.neighborFinset i, x i * x j := by
  rw [lvVectorField_apply]
  congr 2
  have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
    ext j
    simp
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> ring

/-- Predicate asserting that `x : V → ℝ` is an equilibrium point of the competitive Lotka–Volterra
system on `G` at coupling strength `τ`. -/
def IsLVEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) : Prop :=
  lvVectorField G τ x = 0

/-- Definitional expansion of `IsLVEquilibrium`. -/
theorem isLVEquilibrium_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    IsLVEquilibrium G τ x = (lvVectorField G τ x = 0) :=
  rfl

/-- Characterization of `IsLVEquilibrium`. -/
@[simp, grind =]
theorem isLVEquilibrium_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    IsLVEquilibrium G τ x ↔ lvVectorField G τ x = 0 :=
  Iff.rfl

/-- Predicate asserting that `x : V → ℝ` is a strictly positive (feasible) coexistence equilibrium
of the competitive Lotka–Volterra system on `G` at coupling strength `τ`. -/
def IsFeasibleEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    Prop :=
  IsLVEquilibrium G τ x ∧ ∀ i, 0 < x i

/-- Definitional expansion of `IsFeasibleEquilibrium`. -/
theorem isFeasibleEquilibrium_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (x : V → ℝ) :
    IsFeasibleEquilibrium G τ x = (IsLVEquilibrium G τ x ∧ ∀ i, 0 < x i) :=
  rfl

/-- Characterization of `IsFeasibleEquilibrium`. -/
@[simp, grind =]
theorem isFeasibleEquilibrium_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (x : V → ℝ) :
    IsFeasibleEquilibrium G τ x ↔ IsLVEquilibrium G τ x ∧ ∀ i, 0 < x i :=
  Iff.rfl

private lemma lvVectorField_eq_mul_one_sub_mulVec [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) (i : V) :
    lvVectorField G τ x i = x i * (1 - ((1 + τ • G.adjMatrix ℝ) *ᵥ x) i) := by
  rw [lvVectorField_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sub,
    mul_add, Finset.mul_sum, mul_one]
  have hsum : (∑ j : V, τ * (G.adjMatrix ℝ i j * x i * x j)) =
      ∑ j : V, x i * (τ * (G.adjMatrix ℝ i j * x j)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- A strictly positive vector `x : V → ℝ` is a feasible Lotka–Volterra equilibrium on `G` at
coupling `τ` if and only if `(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)`. -/
theorem isFeasibleEquilibrium_iff_mulVec [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    IsFeasibleEquilibrium G τ x ↔
      (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1) ∧ ∀ i, 0 < x i := by
  rw [isFeasibleEquilibrium_iff, isLVEquilibrium_iff, funext_iff, funext_iff]
  constructor
  · rintro ⟨heq, hpos⟩
    refine ⟨fun i ↦ ?_, hpos⟩
    have hi := heq i
    rw [Pi.zero_apply, lvVectorField_eq_mul_one_sub_mulVec] at hi
    rcases mul_eq_zero.mp hi with hx0 | hsub
    · exact absurd hx0 (hpos i).ne'
    · exact (sub_eq_zero.mp hsub).symm
  · rintro ⟨hmul, hpos⟩
    refine ⟨fun i ↦ ?_, hpos⟩
    rw [Pi.zero_apply, lvVectorField_eq_mul_one_sub_mulVec, hmul i, sub_self, mul_zero]

end VectorField

/-! ### 2. Jacobian Matrix and Fréchet Differentiability -/

section Jacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Jacobian matrix `J(x)` of the competitive Lotka–Volterra vector field `lvVectorField G τ` at
state `x : V → ℝ`. -/
def lvJacobian (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i k ↦
    (if i = k then 1 - 2 * x i - τ * ∑ j : V, G.adjMatrix ℝ i j * x j else 0) -
      τ * x i * G.adjMatrix ℝ i k

/-- Definitional expansion of `lvJacobian`. -/
theorem lvJacobian_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    lvJacobian G τ x =
      Matrix.of fun i k ↦
        (if i = k then 1 - 2 * x i - τ * ∑ j : V, G.adjMatrix ℝ i j * x j else 0) -
          τ * x i * G.adjMatrix ℝ i k :=
  rfl

/-- Entry formula for `lvJacobian`. -/
@[simp, grind =]
theorem lvJacobian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ)
    (i k : V) :
    lvJacobian G τ x i k =
      (if i = k then 1 - 2 * x i - τ * ∑ j : V, G.adjMatrix ℝ i j * x j else 0) -
        τ * x i * G.adjMatrix ℝ i k :=
  rfl

/-- The Fréchet derivative of `lvVectorField G τ` at `x : V → ℝ` is the linear operator induced
by `lvJacobian G τ x`. -/
theorem hasFDerivAt_lvVectorField (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (x : V → ℝ) :
    HasFDerivAt (lvVectorField G τ)
      (Matrix.toLin' (lvJacobian G τ x)).toContinuousLinearMap x := by
  let π : V → (V → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k
  let L : V → (V → ℝ) →L[ℝ] ℝ := fun i ↦
    ((x i) • (-π i) + (1 - x i) • (π i)) -
      τ • ∑ j : V, ((G.adjMatrix ℝ i j * x i) • (π j) + (G.adjMatrix ℝ i j * x j) • (π i))
  have hcoord : ∀ i : V, HasFDerivAt (fun y : V → ℝ ↦ lvVectorField G τ y i) (L i) x := by
    intro i
    have hsub : HasFDerivAt (fun y : V → ℝ ↦ 1 - y i) (0 - π i) x :=
      (hasFDerivAt_const (1 : ℝ) x).sub (π i).hasFDerivAt
    have hlog : HasFDerivAt (fun y : V → ℝ ↦ y i * (1 - y i))
        ((x i) • (0 - π i) + (1 - x i) • (π i)) x :=
      (π i).hasFDerivAt.mul hsub
    have hinter : HasFDerivAt (fun y : V → ℝ ↦ ∑ j : V, G.adjMatrix ℝ i j * y i * y j)
        (∑ j : V, ((G.adjMatrix ℝ i j * x i) • (π j) +
          (G.adjMatrix ℝ i j * x j) • (π i))) x := by
      have hterm : ∀ j : V, HasFDerivAt (fun y : V → ℝ ↦ G.adjMatrix ℝ i j * y i * y j)
          ((G.adjMatrix ℝ i j * x i) • (π j) + (G.adjMatrix ℝ i j * x j) • (π i)) x := by
        intro j
        have h1 : HasFDerivAt (fun y : V → ℝ ↦ G.adjMatrix ℝ i j * y i)
            (G.adjMatrix ℝ i j • π i) x :=
          (π i).hasFDerivAt.const_mul (G.adjMatrix ℝ i j)
        refine (h1.mul (π j).hasFDerivAt).congr_fderiv ?_
        ext h
        simp only [ContinuousLinearMap.proj_apply, smul_apply, add_apply, smul_eq_mul, π]
        ring
      exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
    exact (hlog.sub (hinter.const_smul τ)).congr_fderiv (by simp [L])
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, sub_apply, add_apply,
    smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    lvJacobian_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, L, π]
  have hs1 : (∑ k : V, τ * x i * G.adjMatrix ℝ i k * h k) =
      τ * ∑ j : V, G.adjMatrix ℝ i j * x i * h j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : (τ * ∑ j : V, G.adjMatrix ℝ i j * x j) * h i =
      τ * ∑ j : V, G.adjMatrix ℝ i j * x j * h i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs1, hs2]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  ring

/-- Along any solution of `(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)`, the Lotka–Volterra
Jacobian simplifies to `-(Matrix.diagonal x * (1 + τ • G.adjMatrix ℝ))`. -/
theorem lvJacobian_eq_neg_diagonal_mul (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (x : V → ℝ) (hx : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) :
    lvJacobian G τ x = -(Matrix.diagonal x * (1 + τ • G.adjMatrix ℝ)) := by
  ext i k
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hx
  have hi : x i + τ * ∑ j : V, G.adjMatrix ℝ i j * x j = 1 := by
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using congrFun hx i
  have hdiag : 1 - 2 * x i - τ * ∑ j : V, G.adjMatrix ℝ i j * x j = -x i := by linarith
  simp only [lvJacobian_apply, hdiag, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Entrywise simplification of `lvJacobian` along `(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)`. -/
theorem lvJacobian_apply_of_equilibrium (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    {x : V → ℝ} (hx : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) (i k : V) :
    lvJacobian G τ x i k = -(if i = k then x i else 0) - τ * x i * G.adjMatrix ℝ i k := by
  rw [lvJacobian_eq_neg_diagonal_mul G τ x hx]
  simp only [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end Jacobian

/-! ### 3. Equilibrium Branch and Continuity -/

section EquilibriumBranch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Lotka–Volterra interior equilibrium branch `x*(τ) = (I + τ A)⁻¹ 1`. -/
noncomputable def lvEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) : V → ℝ :=
  (1 + τ • G.adjMatrix ℝ)⁻¹ *ᵥ (fun _ ↦ 1)

/-- Definitional expansion of `lvEquilibrium`. -/
theorem lvEquilibrium_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    lvEquilibrium G τ = (1 + τ • G.adjMatrix ℝ)⁻¹ *ᵥ (fun _ ↦ 1) :=
  rfl

/-- Coordinatewise evaluation of `lvEquilibrium`. -/
@[simp, grind =]
theorem lvEquilibrium_apply (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (i : V) :
    lvEquilibrium G τ i = ∑ j : V, (1 + τ • G.adjMatrix ℝ)⁻¹ i j := by
  simp [lvEquilibrium_def, Matrix.mulVec, dotProduct]

/-- When `1 + τ • G.adjMatrix ℝ` is invertible, `lvEquilibrium G τ` solves
`(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)`. -/
theorem mulVec_lvEquilibrium_of_isUnit (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    (1 + τ • G.adjMatrix ℝ) *ᵥ lvEquilibrium G τ = (fun _ ↦ 1) := by
  rw [lvEquilibrium_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Uniqueness of the solution to `(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)` when
`1 + τ • G.adjMatrix ℝ` is invertible. -/
theorem eq_lvEquilibrium_of_mulVec_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) {x : V → ℝ}
    (hx : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) :
    x = lvEquilibrium G τ := by
  rw [lvEquilibrium_def, ← hx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Whenever `1 + τ • G.adjMatrix ℝ` is invertible, `lvEquilibrium G τ` is a Lotka–Volterra
equilibrium of `G` at coupling `τ`. -/
theorem isLVEquilibrium_lvEquilibrium_of_isUnit (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hU : IsUnit (1 + τ • G.adjMatrix ℝ)) :
    IsLVEquilibrium G τ (lvEquilibrium G τ) := by
  rw [isLVEquilibrium_iff, funext_iff]
  intro i
  rw [Pi.zero_apply, lvVectorField_eq_mul_one_sub_mulVec,
    mulVec_lvEquilibrium_of_isUnit G hU, sub_self, mul_zero]

omit [Fintype V] in
private lemma continuous_one_add_smul_adjMatrix_entry (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    Continuous (fun τ : ℝ ↦ (1 + τ • G.adjMatrix ℝ) i j) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.add (continuous_id.mul continuous_const)

private lemma continuous_det_one_add_smul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (fun τ : ℝ ↦ (1 + τ • G.adjMatrix ℝ).det) := by
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum Finset.univ fun σ _ ↦ Continuous.const_smul ?_ _
  exact continuous_finsetProd Finset.univ fun i _ ↦
    continuous_one_add_smul_adjMatrix_entry G (σ i) i

private lemma continuous_adjugate_one_add_smul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    Continuous (fun τ : ℝ ↦ (1 + τ • G.adjMatrix ℝ).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuous_finsetSum Finset.univ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_finsetProd Finset.univ fun a _ ↦ ?_
  simp_rw [Matrix.updateRow_apply]
  by_cases h : σ a = j
  · simp [h, continuous_const]
  · simp only [h, ↓reduceIte]
    exact continuous_one_add_smul_adjMatrix_entry G (σ a) a

/-- The equilibrium branch `lvEquilibrium G` is continuous on the positive-definite locus
`{τ : ℝ | (1 + τ • G.adjMatrix ℝ).PosDef}`. -/
theorem continuousOn_lvEquilibrium (G : SimpleGraph V) [DecidableRel G.Adj] :
    ContinuousOn (lvEquilibrium G) {τ : ℝ | (1 + τ • G.adjMatrix ℝ).PosDef} := by
  rw [continuousOn_pi]
  intro i
  have hcont : ContinuousOn
      (fun τ : ℝ ↦ ∑ j : V, (1 + τ • G.adjMatrix ℝ).det⁻¹ * (1 + τ • G.adjMatrix ℝ).adjugate i j)
      {τ : ℝ | (1 + τ • G.adjMatrix ℝ).PosDef} := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    refine ContinuousOn.mul ?_ (continuous_adjugate_one_add_smul_adjMatrix G i j).continuousOn
    exact (continuous_det_one_add_smul_adjMatrix G).continuousOn.inv₀ fun τ hτ ↦
      (Matrix.PosDef.det_pos hτ).ne'
  refine hcont.congr fun τ hτ ↦ ?_
  have hdet_ne : (1 + τ • G.adjMatrix ℝ).det ≠ 0 := (Matrix.PosDef.det_pos hτ).ne'
  have hinv : (1 + τ • G.adjMatrix ℝ)⁻¹ =
      (1 + τ • G.adjMatrix ℝ).det⁻¹ • (1 + τ • G.adjMatrix ℝ).adjugate := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  rw [lvEquilibrium_apply, hinv]
  simp only [Matrix.smul_apply, smul_eq_mul]

end EquilibriumBranch

/-! ### 4. Spectral and Positive-Definiteness Bridges -/

section SpectralBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- For every `τ : ℝ`, the matrix `1 + τ • G.adjMatrix ℝ` is symmetric. -/
theorem isSymm_one_add_smul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    (1 + τ • G.adjMatrix ℝ).IsSymm := by
  ext i j
  simp [Matrix.one_apply, eq_comm, G.adj_comm]

/-- For `τ ≥ 0` on a nonempty finite vertex type, `1 + τ • G.adjMatrix ℝ` is positive definite
if and only if `0 < 1 + τ * λ_min(A(G))`. -/
theorem posDef_one_add_smul_adjMatrix_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ • G.adjMatrix ℝ).PosDef ↔
      0 < 1 + τ * (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by
  let A := G.adjMatrix ℝ
  let hA := G.isSymm_adjMatrix (α := ℝ)
  have hH : (1 + τ • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_add_smul_adjMatrix G τ)
  constructor
  · intro hpos
    obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hdot := hpos.dotProduct_mulVec_pos hv_ne
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hdot
    exact hdot
  · intro hlam
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv
    have hray := mul_le_mul_of_nonneg_left (hA.minEigenvalue_mul_dotProduct_le v) hτ
    have hprod : 0 < (1 + τ * hA.minEigenvalue) * (v ⬝ᵥ v) := mul_pos hlam hv_pos
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith

omit [DecidableEq V] in
/-- Any finite simple graph with at least one edge has `λ_min(A(G)) ≤ -1`. -/
theorem minEigenvalue_adjMatrix_le_neg_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue ≤ -1 := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    let c : V → ℝ := fun i ↦ (if i = u then 1 else 0) - (if i = v then 1 else 0)
    have h1 : (∑ i : V, (c i) ^ 2) =
        ∑ i : V, ((if i = u then (1 : ℝ) else 0) + (if i = v then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [c]
      by_cases hiu : i = u <;> by_cases hiv : i = v
      · exact False.elim (huv (hiu.symm.trans hiv))
      · subst hiu
        simp [huv]
      · subst hiv
        simp [huv.symm]
      · simp [hiu, hiv]
    have hcc : c ⬝ᵥ c = 2 := by
      simp only [dotProduct, ← sq]
      rw [h1, Finset.sum_add_distrib, Finset.sum_eq_single u, Finset.sum_eq_single v]
      · simp
        norm_num
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ v))
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    have hmul : ∀ i : V, (G.adjMatrix ℝ *ᵥ c) i = G.adjMatrix ℝ i u - G.adjMatrix ℝ i v := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      simp only [c, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ v))
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    have hcAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = -2 := by
      simp only [dotProduct, hmul, c, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
      · simp [SimpleGraph.adjMatrix_apply, hadj, hadj.symm]
        norm_num
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ v))
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u))
    have hray := (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le c
    rw [hcc, hcAc] at hray
    linarith

/-- For a finite simple graph with at least one edge and `τ ≥ 0`, `1 + τ • G.adjMatrix ℝ` is
positive definite if and only if `τ < -λ_min(A(G))⁻¹`. -/
theorem posDef_one_add_smul_adjMatrix_iff_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ • G.adjMatrix ℝ).PosDef ↔
      τ < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ := by
  obtain ⟨e, he⟩ := hE
  have hne : Nonempty V := e.ind fun u _ ↦ ⟨u⟩
  have hmin : (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue ≤ -1 :=
    minEigenvalue_adjMatrix_le_neg_one ⟨e, he⟩
  have hneg_pos : 0 < -(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue := by linarith
  rw [posDef_one_add_smul_adjMatrix_iff G hτ, ← inv_neg, ← one_div, lt_div_iff₀ hneg_pos]
  constructor <;> intro h <;> linarith

/-- Diagonal square-root similarity transforming `lvJacobian G τ x` into the symmetric matrix
`-(Matrix.diagonal (Real.sqrt ∘ x) * (1 + τ • G.adjMatrix ℝ) * Matrix.diagonal (Real.sqrt ∘ x))`
along a positive equilibrium `x`. -/
theorem lvJacobian_conj_sqrt (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eq : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) :
    Matrix.diagonal (Real.sqrt ∘ x)⁻¹ * lvJacobian G τ x * Matrix.diagonal (Real.sqrt ∘ x) =
      -(Matrix.diagonal (Real.sqrt ∘ x) * (1 + τ • G.adjMatrix ℝ) *
        Matrix.diagonal (Real.sqrt ∘ x)) := by
  rw [lvJacobian_eq_neg_diagonal_mul G τ x hx_eq]
  have hdiag : Matrix.diagonal (Real.sqrt ∘ x)⁻¹ * Matrix.diagonal x =
      Matrix.diagonal (Real.sqrt ∘ x) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Pi.inv_apply, Function.comp_apply]
    have hs_pos : 0 < Real.sqrt (x i) := Real.sqrt_pos.mpr (hx_pos i)
    calc (Real.sqrt (x i))⁻¹ * x i
        = (Real.sqrt (x i))⁻¹ * (Real.sqrt (x i) * Real.sqrt (x i)) := by
          rw [Real.mul_self_sqrt (hx_pos i).le]
      _ = Real.sqrt (x i) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
  calc Matrix.diagonal (Real.sqrt ∘ x)⁻¹ * -(Matrix.diagonal x * (1 + τ • G.adjMatrix ℝ)) *
        Matrix.diagonal (Real.sqrt ∘ x)
      = -((Matrix.diagonal (Real.sqrt ∘ x)⁻¹ * Matrix.diagonal x) * (1 + τ • G.adjMatrix ℝ) *
        Matrix.diagonal (Real.sqrt ∘ x)) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(Matrix.diagonal (Real.sqrt ∘ x) * (1 + τ • G.adjMatrix ℝ) *
        Matrix.diagonal (Real.sqrt ∘ x)) := by
        rw [hdiag]

/-- Congruence invariance of positive definiteness under `Matrix.diagonal (Real.sqrt ∘ x)` for
strictly positive `x`. -/
theorem posDef_diagonal_sqrt_mul_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) :
    (Matrix.diagonal (Real.sqrt ∘ x) * (1 + τ • G.adjMatrix ℝ) *
        Matrix.diagonal (Real.sqrt ∘ x)).PosDef ↔
      (1 + τ • G.adjMatrix ℝ).PosDef := by
  let D : Matrix V V ℝ := Matrix.diagonal (Real.sqrt ∘ x)
  have hD_unit : IsUnit D :=
    Matrix.isUnit_diagonal.mpr
      (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (Real.sqrt_pos.mpr (hx_pos i)).ne')
  have hD_star : star D = D := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    rfl
  simpa [D, hD_star, Matrix.mul_assoc] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := 1 + τ • G.adjMatrix ℝ) hD_unit)

private lemma units_inv_diagonal_sqrt {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (u : (Matrix V V ℝ)ˣ) (hu : (u : Matrix V V ℝ) = Matrix.diagonal (Real.sqrt ∘ x)) :
    (↑u⁻¹ : Matrix V V ℝ) = Matrix.diagonal (Real.sqrt ∘ x)⁻¹ := by
  have hmul : (u : Matrix V V ℝ) * Matrix.diagonal (Real.sqrt ∘ x)⁻¹ = 1 := by
    rw [hu, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Pi.inv_apply, Function.comp_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hx_pos i)).ne'
    · rfl
  simpa [hmul] using (u.inv_mul_cancel_left (Matrix.diagonal (Real.sqrt ∘ x)⁻¹))

/-- Along a positive equilibrium `x`, all real eigenvalues of `-lvJacobian G τ x` are strictly
positive if and only if `(1 + τ • G.adjMatrix ℝ).PosDef`. -/
theorem neg_lvJacobian_eigenvalue_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eq : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) :
    (∀ μ ∈ spectrum ℝ (-lvJacobian G τ x), 0 < μ) ↔ (1 + τ • G.adjMatrix ℝ).PosDef := by
  let D : Matrix V V ℝ := Matrix.diagonal (Real.sqrt ∘ x)
  let S : Matrix V V ℝ := D * (1 + τ • G.adjMatrix ℝ) * D
  have hD_unit : IsUnit D :=
    Matrix.isUnit_diagonal.mpr
      (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (Real.sqrt_pos.mpr (hx_pos i)).ne')
  obtain ⟨u, hu⟩ := hD_unit
  have hDinv := units_inv_diagonal_sqrt hx_pos u hu
  have hconj : (↑u⁻¹ : Matrix V V ℝ) * (-lvJacobian G τ x) * (u : Matrix V V ℝ) = S := by
    rw [hDinv, hu, Matrix.mul_neg, Matrix.neg_mul, lvJacobian_conj_sqrt G τ hx_pos hx_eq, neg_neg]
  have hspec : spectrum ℝ (-lvJacobian G τ x) = spectrum ℝ S := by
    rw [← hconj]
    exact (spectrum.units_conjugate' (R := ℝ) (u := u)).symm
  have hH : (1 + τ • G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_add_smul_adjMatrix G τ)
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal _
  have hS_herm : S.IsHermitian := by
    simpa [S, hD_symm.eq, Matrix.mul_assoc] using Matrix.isHermitian_conjTranspose_mul_mul D hH
  rw [hspec, hS_herm.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range,
    ← hS_herm.posDef_iff_eigenvalues_pos]
  exact posDef_diagonal_sqrt_mul_iff G τ hx_pos

/-- Hurwitz stability: when `(1 + τ • G.adjMatrix ℝ).PosDef`, every complex eigenvalue of
`lvJacobian G τ x` along a positive equilibrium `x` has strictly negative real part. -/
theorem lvJacobian_hurwitz_of_posDef (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    {x : V → ℝ} (hpos : (1 + τ • G.adjMatrix ℝ).PosDef) (hx_pos : ∀ i, 0 < x i)
    (hx_eq : (1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((lvJacobian G τ x).map Complex.ofRealHom)) :
    μ.re < 0 := by
  let D : Matrix V V ℝ := Matrix.diagonal (Real.sqrt ∘ x)
  let S : Matrix V V ℝ := D * (1 + τ • G.adjMatrix ℝ) * D
  have hD_unit : IsUnit D :=
    Matrix.isUnit_diagonal.mpr
      (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (Real.sqrt_pos.mpr (hx_pos i)).ne')
  obtain ⟨u, hu⟩ := hD_unit
  have hDinv := units_inv_diagonal_sqrt hx_pos u hu
  have hconj : (↑u⁻¹ : Matrix V V ℝ) * (-lvJacobian G τ x) * (u : Matrix V V ℝ) = S := by
    rw [hDinv, hu, Matrix.mul_neg, Matrix.neg_mul, lvJacobian_conj_sqrt G τ hx_pos hx_eq, neg_neg]
  have hS_pos : S.PosDef := (posDef_diagonal_sqrt_mul_iff G τ hx_pos).mpr hpos
  have hS_herm : S.IsHermitian := hS_pos.isHermitian
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let uC : (Matrix V V ℂ)ˣ := Units.map (RingHom.mapMatrix f).toMonoidHom u
  have hconjC :
      S.map f = (↑uC⁻¹ : Matrix V V ℂ) * (-((lvJacobian G τ x).map f)) * (uC : Matrix V V ℂ) := by
    rw [← hconj, ← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.map_neg _ (map_neg f)]
    rfl
  have hneg_mem : -μ ∈ spectrum ℂ (-((lvJacobian G τ x).map f)) := by
    rw [spectrum.mem_iff] at hμ ⊢
    have heq : algebraMap ℂ (Matrix V V ℂ) (-μ) - (-((lvJacobian G τ x).map f)) =
        -(algebraMap ℂ (Matrix V V ℂ) μ - (lvJacobian G τ x).map f) := by
      rw [map_neg]
      abel
    rwa [heq, IsUnit.neg_iff]
  have hspecC : spectrum ℂ (S.map f) = spectrum ℂ (-((lvJacobian G τ x).map f)) := by
    rw [hconjC]
    exact spectrum.units_conjugate' (R := ℂ) (u := uC)
  rw [← hspecC, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_map,
    hS_herm.charpoly_eq, Polynomial.map_prod] at hneg_mem
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hneg_mem
  obtain ⟨i, hi⟩ := hneg_mem
  have hμ_eq : μ = -((hS_herm.eigenvalues i : ℝ) : ℂ) := neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hi)
  rw [hμ_eq, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
  exact hS_pos.eigenvalues_pos i

/-- At the spectral threshold `τ = -λ_min(A(G))⁻¹`, any equilibrium `x` satisfying
`(1 + τ • G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)` has singular Jacobian: `det (lvJacobian G τ x) = 0`.
-/
theorem det_lvJacobian_eq_zero_at_neg_inv_minEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {x : V → ℝ}
    (hx_eq : (1 + (-((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹) •
      G.adjMatrix ℝ) *ᵥ x = (fun _ ↦ 1)) :
    (lvJacobian G (-((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹) x).det = 0 := by
  obtain ⟨e, he⟩ := hE
  have hne : Nonempty V := e.ind fun u _ ↦ ⟨u⟩
  let hA := G.isSymm_adjMatrix (α := ℝ)
  have hmin : hA.minEigenvalue ≤ -1 := minEigenvalue_adjMatrix_le_neg_one ⟨e, he⟩
  have hmin_ne : hA.minEigenvalue ≠ 0 := by linarith
  let τ : ℝ := -(hA.minEigenvalue)⁻¹
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hker : (1 + τ • G.adjMatrix ℝ) *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul]
    have hcoeff : 1 + τ * hA.minEigenvalue = 0 := by
      simp only [τ]
      rw [neg_mul, inv_mul_cancel₀ hmin_ne, add_neg_cancel]
    calc v + (τ * hA.minEigenvalue) • v
        = (1 : ℝ) • v + (τ * hA.minEigenvalue) • v := by rw [one_smul]
      _ = (1 + τ * hA.minEigenvalue) • v := (add_smul 1 (τ * hA.minEigenvalue) v).symm
      _ = 0 := by rw [hcoeff, zero_smul]
  have hdetM : (1 + τ • G.adjMatrix ℝ).det = 0 := by
    by_contra hnz
    have hinj : Function.Injective (1 + τ • G.adjMatrix ℝ).mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero hnz
    exact hv_ne (hinj (hker.trans (Matrix.mulVec_zero _).symm))
  rw [lvJacobian_eq_neg_diagonal_mul G τ x hx_eq, Matrix.det_neg, Matrix.det_mul, hdetM, mul_zero,
    mul_zero]

end SpectralBridges

/-! ### 5. Critical Coupling and Connected-Component Decomposition -/

section CriticalCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `τ : ℝ` lies in the coexistence regime of `G`: `1 + τ • G.adjMatrix ℝ`
is positive definite and `lvEquilibrium G τ` is strictly positive on every vertex. -/
def IsCoexistenceCoupling (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) : Prop :=
  (1 + τ • G.adjMatrix ℝ).PosDef ∧ ∀ i : V, 0 < lvEquilibrium G τ i

/-- Definitional expansion of `IsCoexistenceCoupling`. -/
theorem isCoexistenceCoupling_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    IsCoexistenceCoupling G τ =
      ((1 + τ • G.adjMatrix ℝ).PosDef ∧ ∀ i : V, 0 < lvEquilibrium G τ i) :=
  rfl

/-- Characterization of `IsCoexistenceCoupling`. -/
@[simp, grind =]
theorem isCoexistenceCoupling_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    IsCoexistenceCoupling G τ ↔
      (1 + τ • G.adjMatrix ℝ).PosDef ∧ ∀ i : V, 0 < lvEquilibrium G τ i :=
  Iff.rfl

/-- Every coexistence coupling `τ` yields a feasible Lotka–Volterra equilibrium
`lvEquilibrium G τ`. -/
theorem isFeasibleEquilibrium_lvEquilibrium_of_isCoexistenceCoupling (G : SimpleGraph V)
    [DecidableRel G.Adj] {τ : ℝ} (hτ : IsCoexistenceCoupling G τ) :
    IsFeasibleEquilibrium G τ (lvEquilibrium G τ) :=
  ⟨isLVEquilibrium_lvEquilibrium_of_isUnit G hτ.1.isUnit, hτ.2⟩

/-- The real critical coupling `τ_c(G)` of a finite simple graph `G`, defined as the infimum of
positive couplings `τ > 0` failing `IsCoexistenceCoupling G τ`. -/
noncomputable def criticalCoupling (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}

/-- Definitional expansion of `criticalCoupling`. -/
theorem criticalCoupling_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    criticalCoupling G = sInf {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ} :=
  rfl

/-- The extended nonnegative real critical coupling of a finite simple graph `G`, taking the value
`⊤` on edgeless graphs where coexistence persists for all `τ ≥ 0`. -/
noncomputable def criticalCouplingENN (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ≥0∞ :=
  sInf ((fun τ : ℝ ↦ ENNReal.ofReal τ) '' {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ})

/-- Definitional expansion of `criticalCouplingENN`. -/
theorem criticalCouplingENN_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    criticalCouplingENN G =
      sInf ((fun τ : ℝ ↦ ENNReal.ofReal τ) '' {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}) :=
  rfl

/-- At coupling strength `τ = 0`, coexistence holds on every finite simple graph `G`. -/
theorem isCoexistenceCoupling_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCoexistenceCoupling G 0 := by
  refine ⟨by simpa using (Matrix.PosDef.one : (1 : Matrix V V ℝ).PosDef), fun i ↦ ?_⟩
  simp [Matrix.one_apply]

/-- For every finite simple graph `G`, `0 ≤ criticalCoupling G`. -/
theorem criticalCoupling_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ criticalCoupling G :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

omit [Fintype V] in
private lemma posDef_one_add_smul_adjMatrix_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hpos : (1 + τ • G.adjMatrix ℝ).PosDef) :
    (1 + t • G.adjMatrix ℝ).PosDef := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa using (Matrix.PosDef.one : (1 : Matrix V V ℝ).PosDef)
  · have hτ_pos : 0 < τ := lt_of_lt_of_le ht_pos htτ
    let α : ℝ := t / τ
    have hα_pos : 0 < α := div_pos ht_pos hτ_pos
    have hα_le : α ≤ 1 := (div_le_one hτ_pos).mpr htτ
    have hdecomp : 1 + t • G.adjMatrix ℝ =
        (1 - α) • (1 : Matrix V V ℝ) + α • (1 + τ • G.adjMatrix ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, α]
      split_ifs <;>
        · field_simp [hτ_pos.ne']
          ring
    rw [hdecomp]
    exact (hpos.smul hα_pos).posSemidef_add
      ((Matrix.PosSemidef.one : (1 : Matrix V V ℝ).PosSemidef).smul (sub_nonneg.mpr hα_le))

private lemma not_isCoexistenceCoupling_neg_inv_minEigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    0 < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ ∧
      ¬ IsCoexistenceCoupling G (-((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹) := by
  have hmin : (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue ≤ -1 :=
    minEigenvalue_adjMatrix_le_neg_one hE
  have hτ₁_pos : 0 < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹ :=
    neg_pos.mpr (inv_neg''.mpr (by linarith))
  refine ⟨hτ₁_pos, fun hcoex ↦ ?_⟩
  exact lt_irrefl _ ((posDef_one_add_smul_adjMatrix_iff_lt hE hτ₁_pos.le).mp hcoex.1)

private lemma exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    ∃ τ : ℝ, 0 < τ ∧ ¬ IsCoexistenceCoupling G τ :=
  let ⟨hpos, hnot⟩ := not_isCoexistenceCoupling_neg_inv_minEigenvalue hE
  ⟨_, hpos, hnot⟩

/-- For any finite simple graph `G` with at least one edge, `criticalCoupling G` equals the
supremum of all `T : ℝ` such that coexistence holds on `[0, T)`. -/
theorem criticalCoupling_eq_sSup {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G =
      sSup {T : ℝ | ∀ τ, 0 ≤ τ → τ < T → IsCoexistenceCoupling G τ} := by
  let S : Set ℝ := {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}
  let A : Set ℝ := {T : ℝ | ∀ τ, 0 ≤ τ → τ < T → IsCoexistenceCoupling G τ}
  obtain ⟨τ₁, hτ₁_pos, hτ₁_not⟩ := exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty hE
  have hS_ne : S.Nonempty := ⟨τ₁, hτ₁_pos, hτ₁_not⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hA_ne : A.Nonempty := ⟨0, fun τ hτ0 hτ ↦ absurd hτ (not_lt.mpr hτ0)⟩
  have hA_bdd : BddAbove A := ⟨τ₁, fun T hT ↦ not_lt.mp fun hlt ↦ hτ₁_not (hT τ₁ hτ₁_pos.le hlt)⟩
  have hsInf_mem : sInf S ∈ A := by
    intro τ hτ0 hτ
    rcases hτ0.eq_or_lt with rfl | hτ_pos
    · exact isCoexistenceCoupling_zero G
    · by_contra hnot
      exact (not_lt.mpr (csInf_le hS_bdd ⟨hτ_pos, hnot⟩)) hτ
  refine le_antisymm (le_csSup hA_bdd hsInf_mem) (csSup_le hA_ne fun T hT ↦ ?_)
  exact le_csInf hS_ne fun τ ⟨hτ0, hnot⟩ ↦ not_lt.mp fun hlt ↦ hnot (hT τ hτ0.le hlt)

/-- Below `criticalCoupling G` (with `τ ≥ 0`), every coupling `τ` lies in the coexistence regime. -/
theorem isCoexistenceCoupling_of_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < criticalCoupling G) :
    IsCoexistenceCoupling G τ := by
  obtain ⟨τ₁, hτ₁_pos, hτ₁_not⟩ := exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty hE
  let A : Set ℝ := {T : ℝ | ∀ t, 0 ≤ t → t < T → IsCoexistenceCoupling G t}
  have hA_ne : A.Nonempty := ⟨0, fun t ht0 ht ↦ absurd ht (not_lt.mpr ht0)⟩
  have hA_bdd : BddAbove A := ⟨τ₁, fun T hT ↦ not_lt.mp fun hlt ↦ hτ₁_not (hT τ₁ hτ₁_pos.le hlt)⟩
  rw [criticalCoupling_eq_sSup hE, lt_csSup_iff hA_bdd hA_ne] at hτ
  obtain ⟨T, hT, hτT⟩ := hτ
  exact hT τ hτ0 hτT

/-- Characterization of `criticalCoupling G` via loss of positive definiteness or vanishing of an
equilibrium coordinate. -/
theorem criticalCoupling_eq_sInf_zero_or_not_posDef {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    criticalCoupling G =
      sInf {τ : ℝ | 0 < τ ∧
        (¬ (1 + τ • G.adjMatrix ℝ).PosDef ∨ ∃ i, lvEquilibrium G τ i = 0)} := by
  let S₁ : Set ℝ := {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ}
  let S₂ : Set ℝ :=
    {τ : ℝ | 0 < τ ∧ (¬ (1 + τ • G.adjMatrix ℝ).PosDef ∨ ∃ i, lvEquilibrium G τ i = 0)}
  obtain ⟨τ₁, hτ₁_pos, hτ₁_not⟩ := exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty hE
  have hS₁_ne : S₁.Nonempty := ⟨τ₁, hτ₁_pos, hτ₁_not⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ h ↦ h.1.le⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ h ↦ h.1.le⟩
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro τ ⟨hτ0, hdisj⟩
    refine ⟨hτ0, fun hcoex ↦ ?_⟩
    rcases hdisj with hnpd | ⟨i, hi0⟩
    · exact hnpd hcoex.1
    · exact (hcoex.2 i).ne' hi0
  have hS₁_le : ∀ τ ∈ S₁, sInf S₂ ≤ τ := by
    rintro τ ⟨hτ0, hnot⟩
    by_cases hpd : (1 + τ • G.adjMatrix ℝ).PosDef
    · have hex_le : ∃ i : V, lvEquilibrium G τ i ≤ 0 := by
        by_contra! hpos
        exact hnot ⟨hpd, hpos⟩
      obtain ⟨i, hi_le⟩ := hex_le
      have hsub_pd : Set.Icc 0 τ ⊆ {t : ℝ | (1 + t • G.adjMatrix ℝ).PosDef} :=
        fun t ht ↦ posDef_one_add_smul_adjMatrix_of_le G ht.1 ht.2 hpd
      have hcont : ContinuousOn (fun t ↦ lvEquilibrium G t i) (Set.Icc 0 τ) :=
        ((continuousOn_pi.mp (continuousOn_lvEquilibrium G)) i).mono hsub_pd
      have h0_eq : lvEquilibrium G 0 i = 1 := by simp [Matrix.one_apply]
      have hivt : (0 : ℝ) ∈ Set.Icc (lvEquilibrium G τ i) (lvEquilibrium G 0 i) :=
        ⟨hi_le, by linarith⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hτ0.le hcont hivt
      have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
        dsimp only at ht_eq
        rw [← h0, h0_eq] at ht_eq
        exact one_ne_zero ht_eq
      exact (csInf_le hS₂_bdd ⟨ht_pos, Or.inr ⟨i, ht_eq⟩⟩).trans ht_mem.2
    · exact csInf_le hS₂_bdd ⟨hτ0, Or.inl hpd⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨hB_pos, _⟩ := not_isCoexistenceCoupling_neg_inv_minEigenvalue hE
    refine ⟨_, hB_pos, Or.inl fun hpd ↦ ?_⟩
    exact lt_irrefl _ ((posDef_one_add_smul_adjMatrix_iff_lt hE hB_pos.le).mp hpd)
  exact le_antisymm (csInf_le_csInf hS₁_bdd hS₂_ne hS₂_sub) (le_csInf hS₁_ne hS₁_le)

/-- When `criticalCoupling G < -λ_min(A(G))⁻¹`, the matrix `1 + criticalCoupling G • G.adjMatrix ℝ`
remains positive definite, `lvEquilibrium G (criticalCoupling G)` is entrywise nonnegative, and
at least one coordinate vanishes. -/
theorem exists_zero_of_criticalCoupling_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty)
    (hlt : criticalCoupling G < -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹) :
    (1 + criticalCoupling G • G.adjMatrix ℝ).PosDef ∧
      (∀ i, 0 ≤ lvEquilibrium G (criticalCoupling G) i) ∧
      (∃ i, lvEquilibrium G (criticalCoupling G) i = 0) := by
  obtain ⟨e, he⟩ := hE
  have hne : Nonempty V := e.ind fun u _ ↦ ⟨u⟩
  let τc := criticalCoupling G
  have hτc_nn : 0 ≤ τc := criticalCoupling_nonneg G
  have hpd : (1 + τc • G.adjMatrix ℝ).PosDef :=
    (posDef_one_add_smul_adjMatrix_iff_lt ⟨e, he⟩ hτc_nn).mpr hlt
  have hnn : ∀ i : V, 0 ≤ lvEquilibrium G τc i := by
    intro i
    rcases hτc_nn.eq_or_lt with h0 | hpos
    · have h0' : τc = 0 := h0.symm
      rw [h0']
      simp [Matrix.one_apply]
    · have hsub_pd : Set.Icc 0 τc ⊆ {t : ℝ | (1 + t • G.adjMatrix ℝ).PosDef} :=
        fun t ht ↦ posDef_one_add_smul_adjMatrix_of_le G ht.1 ht.2 hpd
      have hcont : ContinuousOn (fun t ↦ lvEquilibrium G t i) (Set.Icc 0 τc) :=
        ((continuousOn_pi.mp (continuousOn_lvEquilibrium G)) i).mono hsub_pd
      have hcont_at : ContinuousWithinAt (fun t ↦ lvEquilibrium G t i) (Set.Ico 0 τc) τc :=
        (hcont τc ⟨hτc_nn, le_rfl⟩).mono Set.Ico_subset_Icc_self
      have hmem_cl : τc ∈ closure (Set.Ico 0 τc) := by
        rw [closure_Ico hpos.ne]
        exact ⟨hτc_nn, le_rfl⟩
      have : (nhdsWithin τc (Set.Ico 0 τc)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      refine ge_of_tendsto hcont_at ?_
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      exact (isCoexistenceCoupling_of_lt ⟨e, he⟩ ht.1 ht.2).2 i |>.le
  refine ⟨hpd, hnn, ?_⟩
  by_contra hno_zero
  push Not at hno_zero
  have hpos_all : ∀ i : V, 0 < lvEquilibrium G τc i :=
    fun i ↦ lt_of_le_of_ne (hnn i) (Ne.symm (hno_zero i))
  let B := -((G.isSymm_adjMatrix (α := ℝ)).minEigenvalue)⁻¹
  have hsub_B : Set.Ico 0 B ⊆ {t : ℝ | (1 + t • G.adjMatrix ℝ).PosDef} :=
    fun t ht ↦ (posDef_one_add_smul_adjMatrix_iff_lt ⟨e, he⟩ ht.1).mpr ht.2
  have hcont_B : ContinuousOn (lvEquilibrium G) (Set.Ico 0 B) :=
    (continuousOn_lvEquilibrium G).mono hsub_B
  have hδ_i : ∀ i : V, ∃ δ > 0, ∀ t ∈ Set.Ico 0 B, |t - τc| < δ → 0 < lvEquilibrium G t i := by
    intro i
    have hcont_i : ContinuousWithinAt (fun t ↦ lvEquilibrium G t i) (Set.Ico 0 B) τc :=
      (continuousOn_pi.mp hcont_B i) τc ⟨hτc_nn, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hcont_i
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_i (lvEquilibrium G τc i) (hpos_all i)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have hlt_abs := hδ ht hdist
    rw [Real.dist_eq, abs_lt] at hlt_abs
    linarith
  choose δ hδ_pos hδ_prop using hδ_i
  let δ₀ : ℝ := min (B - τc) (Finset.univ.inf' Finset.univ_nonempty δ)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (sub_pos.mpr hlt) ?_
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ hδ_pos i
  have hcoex_ext : ∀ t, 0 ≤ t → t < τc + δ₀ → IsCoexistenceCoupling G t := by
    intro t ht0 ht_lt
    by_cases ht_le : t ≤ τc
    · rcases ht_le.eq_or_lt with rfl | ht_lt_c
      · exact ⟨hpd, hpos_all⟩
      · exact isCoexistenceCoupling_of_lt ⟨e, he⟩ ht0 ht_lt_c
    · have ht_gt : τc < t := not_le.mp ht_le
      have ht_lt_B : t < B := by
        have hle1 : δ₀ ≤ B - τc := min_le_left _ _
        linarith
      refine ⟨(posDef_one_add_smul_adjMatrix_iff_lt ⟨e, he⟩ ht0).mpr ht_lt_B, fun i ↦ ?_⟩
      have hdist : |t - τc| < δ i := by
        rw [abs_of_pos (sub_pos.mpr ht_gt)]
        have hle2 : δ₀ ≤ δ i :=
          (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ i))
        linarith
      exact hδ_prop i t ⟨ht0, ht_lt_B⟩ hdist
  obtain ⟨τ₁, hτ₁_pos, hτ₁_not⟩ :=
    exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty ⟨e, he⟩
  have hle_sInf : τc + δ₀ ≤ τc := by
    refine le_csInf ⟨τ₁, hτ₁_pos, hτ₁_not⟩ fun t ⟨ht0, hnot⟩ ↦ ?_
    exact not_lt.mp fun hlt_t ↦ hnot (hcoex_ext t ht0.le hlt_t)
  linarith

section Isomorphism

omit [Fintype V] in
private lemma one_add_smul_adjMatrix_iso {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (τ : ℝ) :
    1 + τ • H.adjMatrix ℝ = (1 + τ • G.adjMatrix ℝ).submatrix e.symm e.symm := by
  ext w₁ w₂
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
    smul_eq_mul, SimpleGraph.adjMatrix_apply, e.symm.injective.eq_iff, e.symm.map_rel_iff]

/-- Coexistence coupling is invariant under graph isomorphism. -/
theorem iso_isCoexistenceCoupling_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (τ : ℝ) :
    IsCoexistenceCoupling G τ ↔ IsCoexistenceCoupling H τ := by
  have hsub : 1 + τ • H.adjMatrix ℝ = (1 + τ • G.adjMatrix ℝ).submatrix e.symm e.symm :=
    one_add_smul_adjMatrix_iso e τ
  have hpd_iff : (1 + τ • G.adjMatrix ℝ).PosDef ↔ (1 + τ • H.adjMatrix ℝ).PosDef := by
    refine ⟨fun hG ↦ hsub ▸ hG.submatrix e.symm.injective, fun hH ↦ ?_⟩
    rw [hsub] at hH
    have hG' := hH.submatrix e.injective
    have heq : ((1 + τ • G.adjMatrix ℝ).submatrix e.symm e.symm).submatrix e e =
        1 + τ • G.adjMatrix ℝ := by
      ext u v
      simp
    rwa [heq] at hG'
  refine ⟨fun ⟨hpdG, hposG⟩ ↦ ?_, fun ⟨hpdH, hposH⟩ ↦ ?_⟩
  · have hpdH := hpd_iff.mp hpdG
    refine ⟨hpdH, fun w ↦ ?_⟩
    have hmul : (1 + τ • H.adjMatrix ℝ) *ᵥ (lvEquilibrium G τ ∘ e.symm) = (fun _ ↦ 1) := by
      ext w'
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ x : W,
          (1 + τ • H.adjMatrix ℝ) w' x * (lvEquilibrium G τ ∘ e.symm) x =
            (1 + τ • G.adjMatrix ℝ) (e.symm w') (e.symm x) * lvEquilibrium G τ (e.symm x) := by
        intro x
        rw [Function.comp_apply, hsub, Matrix.submatrix_apply]
      simp_rw [hterm]
      have hsum :
          (∑ x : W,
            (1 + τ • G.adjMatrix ℝ) (e.symm w') (e.symm x) * lvEquilibrium G τ (e.symm x)) =
            ∑ v : V, (1 + τ • G.adjMatrix ℝ) (e.symm w') v * lvEquilibrium G τ v :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ ↦ rfl
      rw [hsum]
      exact congrFun (mulVec_lvEquilibrium_of_isUnit G hpdG.isUnit) (e.symm w')
    rw [← eq_lvEquilibrium_of_mulVec_eq_one H hpdH.isUnit hmul]
    exact hposG (e.symm w)
  · have hpdG := hpd_iff.mpr hpdH
    refine ⟨hpdG, fun v ↦ ?_⟩
    have hsub' : 1 + τ • G.adjMatrix ℝ = (1 + τ • H.adjMatrix ℝ).submatrix e e :=
      one_add_smul_adjMatrix_iso e.symm τ
    have hmul : (1 + τ • G.adjMatrix ℝ) *ᵥ (lvEquilibrium H τ ∘ e) = (fun _ ↦ 1) := by
      ext v'
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ x : V,
          (1 + τ • G.adjMatrix ℝ) v' x * (lvEquilibrium H τ ∘ e) x =
            (1 + τ • H.adjMatrix ℝ) (e v') (e x) * lvEquilibrium H τ (e x) := by
        intro x
        rw [Function.comp_apply, hsub', Matrix.submatrix_apply]
      simp_rw [hterm]
      have hsum :
          (∑ x : V, (1 + τ • H.adjMatrix ℝ) (e v') (e x) * lvEquilibrium H τ (e x)) =
            ∑ w : W, (1 + τ • H.adjMatrix ℝ) (e v') w * lvEquilibrium H τ w :=
        Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
      rw [hsum]
      exact congrFun (mulVec_lvEquilibrium_of_isUnit H hpdH.isUnit) (e v')
    rw [← eq_lvEquilibrium_of_mulVec_eq_one G hpdG.isUnit hmul]
    exact hposH (e v)

/-- Isomorphic finite simple graphs have equal real critical couplings `criticalCoupling`. -/
theorem iso_criticalCoupling_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    criticalCoupling G = criticalCoupling H := by
  simp only [criticalCoupling_def, iso_isCoexistenceCoupling_iff e]

/-- Isomorphic finite simple graphs have equal extended real critical couplings
`criticalCouplingENN`. -/
theorem iso_criticalCouplingENN_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    criticalCouplingENN G = criticalCouplingENN H := by
  simp only [criticalCouplingENN_def, iso_isCoexistenceCoupling_iff e]

end Isomorphism

section ConnectedComponents

/-- Noncomputable `Fintype` instance on the vertex support `c.supp` of a connected component `c`
of a finite simple graph, scoped to `Papers.«arxiv-2603.17584»`. -/
noncomputable scoped instance instFintypeConnectedComponentSupp {W : Type*} [Fintype W]
    (G : SimpleGraph W) (c : G.ConnectedComponent) : Fintype c.supp :=
  Fintype.ofFinite _

/-- Noncomputable `Fintype` instance on the connected components of a finite simple graph, scoped
to `Papers.«arxiv-2603.17584»`. -/
noncomputable scoped instance instFintypeConnectedComponent {W : Type*} [Fintype W]
    (G : SimpleGraph W) : Fintype G.ConnectedComponent :=
  Fintype.ofFinite _

open scoped Papers.arxiv_2603_17584

omit [Fintype V] in
private lemma one_add_smul_adjMatrix_induce_supp (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) (τ : ℝ) :
    1 + τ • (G.induce c.supp).adjMatrix ℝ =
      (1 + τ • G.adjMatrix ℝ).submatrix Subtype.val Subtype.val := by
  ext u v
  simp [Matrix.one_apply, SimpleGraph.adjMatrix_apply, Subtype.ext_iff]

omit [Fintype V] in
private lemma one_add_smul_adjMatrix_eq_zero_of_ne_component (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : ℝ) {u v : V}
    (hne : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    (1 + τ • G.adjMatrix ℝ) u v = 0 := by
  have huv : u ≠ v := fun h ↦ hne (congrArg G.connectedComponentMk h)
  have hadj : ¬ G.Adj u v :=
    fun h ↦ hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)
  simp [huv, SimpleGraph.adjMatrix_apply, hadj]

private lemma sum_eq_sum_connectedComponent {W M : Type*} [Fintype W] [AddCommMonoid M]
    (G : SimpleGraph W) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] (f : W → M) :
    (∑ v : W, f v) = ∑ c : G.ConnectedComponent, ∑ v : c.supp, f v.1 := by
  have h1 : (∑ p : Σ c : G.ConnectedComponent, c.supp, f p.2.1) = ∑ v : W, f v :=
    Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent.symm (fun p ↦ f p.2.1) f
      fun ⟨_, _⟩ ↦ rfl
  rw [← h1, Fintype.sum_sigma]

private lemma lvEquilibrium_induce_supp_congr {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (τ : ℝ)
    {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (x : W) (hx₁ : x ∈ c₁.supp)
    (hx₂ : x ∈ c₂.supp) :
    lvEquilibrium (G.induce c₁.supp) τ ⟨x, hx₁⟩ =
      lvEquilibrium (G.induce c₂.supp) τ ⟨x, hx₂⟩ := by
  subst h
  rfl

/-- A coupling `τ : ℝ` lies in the coexistence regime of `G` if and only if it lies in the
coexistence regime of every connected component `G.induce c.supp`. -/
theorem isCoexistenceCoupling_iff_forall_connectedComponent (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : ℝ) :
    IsCoexistenceCoupling G τ ↔
      ∀ c : G.ConnectedComponent, IsCoexistenceCoupling (G.induce c.supp) τ := by
  set M : Matrix V V ℝ := 1 + τ • G.adjMatrix ℝ
  set M_c : ∀ c : G.ConnectedComponent, Matrix c.supp c.supp ℝ :=
    fun c ↦ 1 + τ • (G.induce c.supp).adjMatrix ℝ
  have hpd_iff : M.PosDef ↔ ∀ c : G.ConnectedComponent, (M_c c).PosDef := by
    refine ⟨fun hM c ↦ ?_, fun hc ↦ ?_⟩
    · rw [show M_c c = M.submatrix Subtype.val Subtype.val from
        one_add_smul_adjMatrix_induce_supp G c τ]
      exact hM.submatrix Subtype.val_injective
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_add_smul_adjMatrix G τ)) fun x hx ↦ ?_
      let x_c : ∀ c : G.ConnectedComponent, c.supp → ℝ := fun c u ↦ x u.1
      have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ c : G.ConnectedComponent, x_c c ⬝ᵥ (M_c c *ᵥ x_c c) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [sum_eq_sum_connectedComponent G fun u : V ↦ ∑ v : V, x u * (M u v * x v)]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sum_eq_sum_connectedComponent G fun v : V ↦ x u.1 * (M u.1 v * x v),
          Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hsub := congrFun (congrFun (one_add_smul_adjMatrix_induce_supp G c τ) u) v
          simp only [Matrix.submatrix_apply] at hsub
          simp only [M_c, M, x_c, hsub]
        · intro d _ hdc
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hmk_u : G.connectedComponentMk u.1 = c := u.2
          have hmk_v : G.connectedComponentMk v.1 = d := v.2
          have hne : G.connectedComponentMk u.1 ≠ G.connectedComponentMk v.1 := by
            rw [hmk_u, hmk_v]
            exact hdc.symm
          have h0 : M u.1 v.1 = 0 := one_add_smul_adjMatrix_eq_zero_of_ne_component G τ hne
          rw [h0, zero_mul, mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ c))
      rw [star_trivial, hquad]
      obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
      let c₀ := G.connectedComponentMk u₀
      have hxc₀ : x_c c₀ ≠ 0 :=
        Function.ne_iff.mpr ⟨⟨u₀, rfl⟩, by simpa [x_c, c₀] using hu₀⟩
      refine Finset.sum_pos' (fun c _ ↦ ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
      · simpa only [star_trivial] using (hc c).posSemidef.dotProduct_mulVec_nonneg (x_c c)
      · simpa only [star_trivial] using (hc c₀).dotProduct_mulVec_pos hxc₀
  constructor
  · rintro ⟨hpd, hpos⟩ c
    have hpd_c := hpd_iff.mp hpd c
    refine ⟨hpd_c, fun ⟨u, hu⟩ ↦ ?_⟩
    have hmul : M_c c *ᵥ (fun v : c.supp ↦ lvEquilibrium G τ v.1) = (fun _ ↦ 1) := by
      ext ⟨w, hw⟩
      simp only [Matrix.mulVec, dotProduct]
      have hsub : ∀ v : c.supp, M_c c ⟨w, hw⟩ v = M w v.1 := fun v ↦ by
        have h := congrFun (congrFun (one_add_smul_adjMatrix_induce_supp G c τ) ⟨w, hw⟩) v
        simpa [M_c, M] using h
      simp_rw [hsub]
      have hsum_all : (∑ v : V, M w v * lvEquilibrium G τ v) =
          ∑ v : c.supp, M w v.1 * lvEquilibrium G τ v.1 := by
        rw [sum_eq_sum_connectedComponent G fun v : V ↦ M w v * lvEquilibrium G τ v,
          Finset.sum_eq_single c]
        · intro d _ hdc
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hmk_w : G.connectedComponentMk w = c := hw
          have hmk_v : G.connectedComponentMk v.1 = d := v.2
          have hne : G.connectedComponentMk w ≠ G.connectedComponentMk v.1 := by
            rw [hmk_w, hmk_v]
            exact hdc.symm
          have h0 : M w v.1 = 0 := one_add_smul_adjMatrix_eq_zero_of_ne_component G τ hne
          rw [h0, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ c))
      rw [← hsum_all]
      exact congrFun (mulVec_lvEquilibrium_of_isUnit G hpd.isUnit) w
    have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one (G.induce c.supp) hpd_c.isUnit hmul)
      ⟨u, hu⟩
    rw [← heq]
    exact hpos u
  · intro hc
    have hpd_c : ∀ c : G.ConnectedComponent, (M_c c).PosDef := fun c ↦ (hc c).1
    have hpd : M.PosDef := hpd_iff.mpr hpd_c
    refine ⟨hpd, fun u ↦ ?_⟩
    let y : V → ℝ :=
      fun w ↦ lvEquilibrium (G.induce (G.connectedComponentMk w).supp) τ ⟨w, rfl⟩
    have hmul : M *ᵥ y = (fun _ ↦ 1) := by
      ext w
      let c := G.connectedComponentMk w
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_eq_sum_connectedComponent G fun x : V ↦ M w x * y x, Finset.sum_eq_single c]
      · have hterm : (∑ v : c.supp, M w v.1 * y v.1) =
            ∑ v : c.supp, M_c c ⟨w, rfl⟩ v * lvEquilibrium (G.induce c.supp) τ v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hsub : M_c c ⟨w, rfl⟩ v = M w v.1 := by
            have h := congrFun (congrFun (one_add_smul_adjMatrix_induce_supp G c τ) ⟨w, rfl⟩) v
            simpa [M_c, M] using h
          have hy : y v.1 = lvEquilibrium (G.induce c.supp) τ v :=
            lvEquilibrium_induce_supp_congr G τ v.2 v.1 rfl v.2
          rw [hsub, hy]
        rw [hterm]
        exact congrFun (mulVec_lvEquilibrium_of_isUnit (G.induce c.supp) (hpd_c c).isUnit) ⟨w, rfl⟩
      · intro d _ hdc
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hmk_v : G.connectedComponentMk v.1 = d := v.2
        have hne : G.connectedComponentMk w ≠ G.connectedComponentMk v.1 := by
          change c ≠ G.connectedComponentMk v.1
          rw [hmk_v]
          exact hdc.symm
        have h0 : M w v.1 = 0 := one_add_smul_adjMatrix_eq_zero_of_ne_component G τ hne
        rw [h0, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ c))
    have heq := congrFun (eq_lvEquilibrium_of_mulVec_eq_one G hpd.isUnit hmul) u
    rw [← heq]
    exact (hc (G.connectedComponentMk u)).2 ⟨u, rfl⟩

/-- Every edgeless finite simple graph lies in the coexistence regime for all couplings `τ : ℝ`. -/
theorem isCoexistenceCoupling_of_edgeFinset_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset = ∅) (τ : ℝ) :
    IsCoexistenceCoupling G τ := by
  have hadj : G.adjMatrix ℝ = 0 := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]
    split_ifs with h
    · have hmem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
      rw [hE] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · rfl
  refine ⟨by simpa [hadj] using (Matrix.PosDef.one : (1 : Matrix V V ℝ).PosDef), fun i ↦ ?_⟩
  simp [hadj, Matrix.one_apply]

/-- For every connected component `c` of `G` containing at least one edge,
`criticalCoupling G ≤ criticalCoupling (G.induce c.supp)`. -/
theorem criticalCoupling_le_induce_component {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.ConnectedComponent) (hcE : (G.induce c.supp).edgeFinset.Nonempty) :
    criticalCoupling G ≤ criticalCoupling (G.induce c.supp) := by
  obtain ⟨τ₁, hτ₁_pos, hτ₁_not⟩ :=
    exists_not_isCoexistenceCoupling_of_edgeFinset_nonempty hcE
  have hbdd : BddBelow {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ} := ⟨0, fun _ h ↦ h.1.le⟩
  have hsub : {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling (G.induce c.supp) τ} ⊆
      {τ : ℝ | 0 < τ ∧ ¬ IsCoexistenceCoupling G τ} := by
    rintro τ ⟨hτ0, hnot⟩
    exact ⟨hτ0, fun hG ↦ hnot ((isCoexistenceCoupling_iff_forall_connectedComponent G τ).mp hG c)⟩
  exact csInf_le_csInf hbdd ⟨τ₁, hτ₁_pos, hτ₁_not⟩ hsub

/-- The extended real critical coupling `criticalCouplingENN G` equals the infimum over all
connected components `c` of `criticalCouplingENN (G.induce c.supp)`. -/
theorem criticalCouplingENN_eq_iInf_component (G : SimpleGraph V) [DecidableRel G.Adj] :
    criticalCouplingENN G = ⨅ c : G.ConnectedComponent, criticalCouplingENN (G.induce c.supp) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun c ↦ sInf_le_sInf (Set.image_mono fun τ ⟨hτ, hnot⟩ ↦ ?_)
    exact ⟨hτ, fun hG ↦ hnot ((isCoexistenceCoupling_iff_forall_connectedComponent G τ).mp hG c)⟩
  · refine le_sInf ?_
    rintro x ⟨τ, ⟨hτ, hnotG⟩, rfl⟩
    have hex : ∃ c : G.ConnectedComponent, ¬ IsCoexistenceCoupling (G.induce c.supp) τ := by
      by_contra! hall
      exact hnotG ((isCoexistenceCoupling_iff_forall_connectedComponent G τ).mpr hall)
    obtain ⟨c, hnotc⟩ := hex
    exact iInf_le_of_le c (sInf_le ⟨τ, ⟨hτ, hnotc⟩, rfl⟩)

/-- Component-wise coexistence transfer on `[0, T)`: if every connected component `G.induce c.supp`
is in the coexistence regime for all `0 ≤ τ < T`, then so is `G`. -/
theorem criticalCoupling_eq_of_forall_component_eq_top_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : ℝ}
    (hc : ∀ c : G.ConnectedComponent, ∀ τ, 0 ≤ τ → τ < T →
      IsCoexistenceCoupling (G.induce c.supp) τ) :
    ∀ τ, 0 ≤ τ → τ < T → IsCoexistenceCoupling G τ :=
  fun τ hτ0 hτT ↦
    (isCoexistenceCoupling_iff_forall_connectedComponent G τ).mpr fun c ↦ hc c τ hτ0 hτT

end ConnectedComponents

end CriticalCoupling

end Papers.arxiv_2603_17584
