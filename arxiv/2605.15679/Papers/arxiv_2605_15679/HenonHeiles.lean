module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15679.SpectralFramework
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Generalized n-Dimensional Hénon--Heiles Potential and Bordered Matrix Spectrum

This module formalizes the generalized `n`-dimensional Hénon--Heiles potential (`n = m + 2`), its
explicit block Hessian, and the spectral decomposition of the associated bordered symmetric matrix
from Section 4.2 of Mattia Scomparin, *Spectral separation of variables from equivalent Lagrangian
systems* (`arXiv:2605.15679v1`).

## Main declarations

* `henonHeilesPotential`, `contDiff_henonHeilesPotential`: the `(m + 2)`-dimensional Hénon--Heiles
  potential `U` and its `C^2` regularity.
* `partialDeriv_henonHeilesPotential_castSucc`, `partialDeriv_henonHeilesPotential_last`: explicit
  first-order partial derivatives of `U`.
* `henonHeilesHessianMatrix`, `hessianMatrix_henonHeilesPotential`: explicit block Hessian matrix
  of `U` and identification with `Optimization.hessianMatrix (henonHeilesPotential α β a b) q`.
* `henonHeilesBorderedMatrix`, `det_henonHeilesBorderedMatrix_sub_scalar`: the bordered symmetric
  matrix `A` and its characteristic determinant formula via Schur complements.
* `det_henonHeilesBorderedMatrix_sub_eq_zero_iff`,
  `det_henonHeilesBorderedMatrix_sub_eq_zero_iff_dim2`: exact eigenvalue sets of `A`.
* `henonHeilesEigenvectorPlus`, `henonHeilesEigenvectorMinus`,
  `henonHeilesUnitEigenvectorPlus`, `henonHeilesUnitEigenvectorMinus`: explicit eigenvectors `h_±`
  and normalized orthonormal eigenvectors `u_±` for `λ_± = d ± μ ‖v‖`.
* `henonHeilesDegenerateSubspace`, `mem_eigenspace_d_iff`,
  `finrank_henonHeilesDegenerateSubspace`: characterization and dimension `m = n - 2` of the
  degenerate eigenspace `E_d`, together with orthogonality against `h_±` and `u_±`.

## Source correspondence

* Section 4.2 (`sec:HHhigher`), Equations `eq:HessHH` and `eq:A_HH`, and Proposition 4.1
  (`prop:avlavtHH`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

private noncomputable def coordCLM {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

private lemma coordCLM_single {n : ℕ} (k r : Fin n) :
    coordCLM k (EuclideanSpace.single r (1 : ℝ)) = if k = r then 1 else 0 := by
  change (EuclideanSpace.single r (1 : ℝ)).ofLp k = _
  by_cases h : k = r <;> [subst h; skip] <;> simp [*]

private lemma sum_sq_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]

private lemma sum_ite_left {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ x : Fin n, (if i = x then c else 0) * f x = c * f i := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

private lemma sum_mul_self_eq_mul_norm_sq {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ x : Fin n, c * v.ofLp x * v.ofLp x = c * ‖v‖ ^ 2 := by
  rw [← sum_sq_eq_norm_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_eval_castSucc {m : ℕ} (q : EuclideanSpace ℝ (Fin (m + 2))) (i : Fin (m + 1)) :
    ∑ x : Fin (m + 1),
      2 * q.ofLp x.castSucc * (if x.castSucc = i.castSucc then (1 : ℝ) else 0) =
      2 * q.ofLp i.castSucc := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
    simp [show j.castSucc ≠ i.castSucc from fun h ↦ hji (Fin.castSucc_injective _ h)])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

private lemma sum_eval_last {m : ℕ} (q : EuclideanSpace ℝ (Fin (m + 2))) :
    ∑ x : Fin (m + 1),
      2 * q.ofLp x.castSucc * (if x.castSucc = Fin.last (m + 1) then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [(Fin.castSucc_lt_last j).ne]

section PotentialAndHessian

variable {m : ℕ}

/-- The generalized `(m + 2)`-dimensional Hénon--Heiles potential
`U(q) = (α/2) ∑ q_i² + (β/2) q_n² + a q_n ∑ q_i² + b q_n³`. -/
noncomputable def henonHeilesPotential (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) : ℝ :=
  (α / 2) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
    (β / 2) * (q.ofLp (Fin.last (m + 1))) ^ 2 +
    a * q.ofLp (Fin.last (m + 1)) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
    b * (q.ofLp (Fin.last (m + 1))) ^ 3
theorem henonHeilesPotential_def (α β a b : ℝ) :
    henonHeilesPotential (m := m) α β a b = fun q ↦
      (α / 2) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
        (β / 2) * (q.ofLp (Fin.last (m + 1))) ^ 2 +
        a * q.ofLp (Fin.last (m + 1)) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
        b * (q.ofLp (Fin.last (m + 1))) ^ 3 := by rfl
@[simp] theorem henonHeilesPotential_apply (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesPotential α β a b q =
      (α / 2) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
        (β / 2) * (q.ofLp (Fin.last (m + 1))) ^ 2 +
        a * q.ofLp (Fin.last (m + 1)) * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
        b * (q.ofLp (Fin.last (m + 1))) ^ 3 := by rfl

/-- The generalized Hénon--Heiles potential is twice continuously differentiable on `ℝ^{m+2}`. -/
theorem contDiff_henonHeilesPotential (α β a b : ℝ) :
    ContDiff ℝ 2 (henonHeilesPotential (m := m) α β a b) := by
  rw [henonHeilesPotential_def]
  have hsum : ContDiff ℝ 2
      (fun q : EuclideanSpace ℝ (Fin (m + 2)) ↦ ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2) :=
    ContDiff.sum fun i _ ↦ (coordCLM i.castSucc).contDiff.pow 2
  have hlast : ContDiff ℝ 2
      (fun q : EuclideanSpace ℝ (Fin (m + 2)) ↦ q.ofLp (Fin.last (m + 1))) :=
    (coordCLM (Fin.last (m + 1))).contDiff
  exact (((contDiff_const.mul hsum).add (contDiff_const.mul (hlast.pow 2))).add
    ((contDiff_const.mul hlast).mul hsum)).add (contDiff_const.mul (hlast.pow 3))

private lemma hasFDerivAt_sum_sq (q : EuclideanSpace ℝ (Fin (m + 2))) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ ∑ i : Fin (m + 1), (y.ofLp i.castSucc) ^ 2)
      (∑ i : Fin (m + 1), (2 * q.ofLp i.castSucc) • coordCLM i.castSucc) q :=
  HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((coordCLM i.castSucc).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [coordCLM, mul_assoc])

private lemma hasFDerivAt_henonHeilesPotential (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    HasFDerivAt (henonHeilesPotential α β a b)
      ((α / 2) • (∑ i : Fin (m + 1), (2 * q.ofLp i.castSucc) • coordCLM i.castSucc) +
        (β * q.ofLp (Fin.last (m + 1))) • coordCLM (Fin.last (m + 1)) +
        ((a * q.ofLp (Fin.last (m + 1))) •
            (∑ i : Fin (m + 1), (2 * q.ofLp i.castSucc) • coordCLM i.castSucc) +
          (∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2) • (a • coordCLM (Fin.last (m + 1)))) +
        (3 * b * (q.ofLp (Fin.last (m + 1))) ^ 2) • coordCLM (Fin.last (m + 1))) q := by
  rw [henonHeilesPotential_def]
  have hsum := hasFDerivAt_sum_sq q
  have hlast := (coordCLM (Fin.last (m + 1))).hasFDerivAt (x := q)
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ (β / 2) * (y.ofLp (Fin.last (m + 1))) ^ 2)
      ((β * q.ofLp (Fin.last (m + 1))) • coordCLM (Fin.last (m + 1))) q :=
    ((hlast.pow 2).const_mul (β / 2)).congr_fderiv (by ext w; simp [coordCLM]; ring)
  have h4 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ b * (y.ofLp (Fin.last (m + 1))) ^ 3)
      ((3 * b * (q.ofLp (Fin.last (m + 1))) ^ 2) • coordCLM (Fin.last (m + 1))) q :=
    ((hlast.pow 3).const_mul b).congr_fderiv (by ext w; simp [coordCLM]; ring)
  exact (((hsum.const_mul (α / 2)).add h2).add ((hlast.const_mul a).mul hsum)).add h4

/-- Partial derivative of `henonHeilesPotential` along an isotropic coordinate `i.castSucc`. -/
theorem partialDeriv_henonHeilesPotential_castSucc (α β a b : ℝ) (i : Fin (m + 1))
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    partialDeriv (henonHeilesPotential α β a b) i.castSucc q =
      (α + 2 * a * q.ofLp (Fin.last (m + 1))) * q.ofLp i.castSucc := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_henonHeilesPotential α β a b q).fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, coordCLM_single,
    smul_eq_mul, (Fin.castSucc_lt_last i).ne', ↓reduceIte, mul_zero, add_zero]
  rw [sum_eval_castSucc]; ring

/-- Partial derivative of `henonHeilesPotential` along the last coordinate `q_n`. -/
theorem partialDeriv_henonHeilesPotential_last (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    partialDeriv (henonHeilesPotential α β a b) (Fin.last (m + 1)) q =
      β * q.ofLp (Fin.last (m + 1)) + a * ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 +
        3 * b * (q.ofLp (Fin.last (m + 1))) ^ 2 := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_henonHeilesPotential α β a b q).fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, coordCLM_single,
    smul_eq_mul, ↓reduceIte, mul_one]
  rw [sum_eval_last]; ring

/-- Explicit block Hessian matrix of the `(m + 2)`-dimensional Hénon--Heiles potential. -/
def henonHeilesHessianMatrix (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases (β + 6 * b * q.ofLp (Fin.last (m + 1)))
        (fun j ↦ 2 * a * q.ofLp j.castSucc) c)
      (fun i ↦ Fin.lastCases (2 * a * q.ofLp i.castSucc)
        (fun j ↦ if i = j then α + 2 * a * q.ofLp (Fin.last (m + 1)) else 0) c) r
theorem henonHeilesHessianMatrix_def (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesHessianMatrix α β a b q =
      Matrix.of fun r c ↦
        Fin.lastCases
          (Fin.lastCases (β + 6 * b * q.ofLp (Fin.last (m + 1)))
            (fun j ↦ 2 * a * q.ofLp j.castSucc) c)
          (fun i ↦ Fin.lastCases (2 * a * q.ofLp i.castSucc)
            (fun j ↦ if i = j then α + 2 * a * q.ofLp (Fin.last (m + 1)) else 0) c) r := by rfl
@[simp] theorem henonHeilesHessianMatrix_castSucc_castSucc (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (i j : Fin (m + 1)) :
    henonHeilesHessianMatrix α β a b q i.castSucc j.castSucc =
      if i = j then α + 2 * a * q.ofLp (Fin.last (m + 1)) else 0 := by
  simp [henonHeilesHessianMatrix_def]
@[simp] theorem henonHeilesHessianMatrix_castSucc_last (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (i : Fin (m + 1)) :
    henonHeilesHessianMatrix α β a b q i.castSucc (Fin.last (m + 1)) =
      2 * a * q.ofLp i.castSucc := by simp [henonHeilesHessianMatrix_def]
@[simp] theorem henonHeilesHessianMatrix_last_castSucc (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (j : Fin (m + 1)) :
    henonHeilesHessianMatrix α β a b q (Fin.last (m + 1)) j.castSucc =
      2 * a * q.ofLp j.castSucc := by simp [henonHeilesHessianMatrix_def]
@[simp] theorem henonHeilesHessianMatrix_last_last (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesHessianMatrix α β a b q (Fin.last (m + 1)) (Fin.last (m + 1)) =
      β + 6 * b * q.ofLp (Fin.last (m + 1)) := by simp [henonHeilesHessianMatrix_def]

/-- The explicit Hénon--Heiles Hessian matrix is symmetric. -/
theorem henonHeilesHessianMatrix_isSymm (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) :
    (henonHeilesHessianMatrix α β a b q).IsSymm := by
  ext r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
    simp [eq_comm]

/-- The Euclidean Hessian of `henonHeilesPotential α β a b` equals `henonHeilesHessianMatrix`. -/
theorem hessianMatrix_henonHeilesPotential (α β a b : ℝ) (q : EuclideanSpace ℝ (Fin (m + 2))) :
    Optimization.hessianMatrix (henonHeilesPotential α β a b) q =
      henonHeilesHessianMatrix α β a b q := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (henonHeilesPotential (m := m) α β a b)) :=
    (contDiff_henonHeilesPotential α β a b).fderiv_right (by norm_num)
  have hdiff := h1.differentiable (by norm_num) q
  have hlast := (coordCLM (Fin.last (m + 1))).hasFDerivAt (x := q)
  ext r c; rw [hessianMatrix_eq_fderiv_partialDeriv hdiff r c]
  refine Fin.lastCases ?_ (fun k ↦ ?_) c
  · have hd3 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (m + 2)) ↦ 3 * b * (y.ofLp (Fin.last (m + 1))) ^ 2)
        ((6 * b * q.ofLp (Fin.last (m + 1))) • coordCLM (Fin.last (m + 1))) q :=
      ((hlast.pow 2).const_mul (3 * b)).congr_fderiv (by ext w; simp [coordCLM]; ring)
    have hd : HasFDerivAt
        (partialDeriv (henonHeilesPotential (m := m) α β a b) (Fin.last (m + 1)))
        (β • coordCLM (Fin.last (m + 1)) +
          a • (∑ i : Fin (m + 1), (2 * q.ofLp i.castSucc) • coordCLM i.castSucc) +
          (6 * b * q.ofLp (Fin.last (m + 1))) • coordCLM (Fin.last (m + 1))) q :=
      (((hlast.const_mul β).add ((hasFDerivAt_sum_sq q).const_mul a)).add
        hd3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ partialDeriv_henonHeilesPotential_last α β a b y)
    rw [hd.fderiv]; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [henonHeilesHessianMatrix_last_last, add_apply, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, coordCLM_single, smul_eq_mul, ↓reduceIte, mul_one]
      rw [sum_eval_last]; ring
    · simp only [henonHeilesHessianMatrix_castSucc_last, add_apply, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, coordCLM_single, smul_eq_mul, (Fin.castSucc_lt_last i).ne', ↓reduceIte,
        mul_zero, zero_add, add_zero]
      rw [sum_eval_castSucc]; ring
  · have hk := (coordCLM k.castSucc).hasFDerivAt (x := q)
    have hd : HasFDerivAt (partialDeriv (henonHeilesPotential (m := m) α β a b) k.castSucc)
        ((α + 2 * a * q.ofLp (Fin.last (m + 1))) • coordCLM k.castSucc +
          q.ofLp k.castSucc • ((2 * a) • coordCLM (Fin.last (m + 1)))) q :=
      (((hlast.const_mul (2 * a)).const_add α).mul hk).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          partialDeriv_henonHeilesPotential_castSucc α β a b k y)
    rw [hd.fderiv]; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [henonHeilesHessianMatrix_last_castSucc, add_apply, smul_apply, coordCLM_single,
        smul_eq_mul, (Fin.castSucc_lt_last k).ne, ↓reduceIte, mul_zero, mul_one, zero_add]; ring
    · simp only [henonHeilesHessianMatrix_castSucc_castSucc, add_apply, smul_apply,
        coordCLM_single, smul_eq_mul, (Fin.castSucc_lt_last i).ne', ↓reduceIte,
        mul_zero, add_zero]
      by_cases hik : i = k <;> [subst hik; skip]
      · simp
      · simp [hik, show k.castSucc ≠ i.castSucc from
          fun h ↦ hik (Fin.castSucc_injective _ h).symm]

end PotentialAndHessian

section BorderedMatrix

variable {m : ℕ}

/-- The `(m + 2) × (m + 2)` symmetric bordered matrix with upper-left block `d I_{m+1}`,
off-diagonal border `μ v` and `μ vᵀ`, and lower-right entry `d`. -/
def henonHeilesBorderedMatrix (d μ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases (Fin.lastCases d (fun j ↦ μ * v.ofLp j) c)
      (fun i ↦ Fin.lastCases (μ * v.ofLp i) (fun j ↦ if i = j then d else 0) c) r
theorem henonHeilesBorderedMatrix_def (d μ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v =
      Matrix.of fun r c ↦
        Fin.lastCases (Fin.lastCases d (fun j ↦ μ * v.ofLp j) c)
          (fun i ↦ Fin.lastCases (μ * v.ofLp i) (fun j ↦ if i = j then d else 0) c) r := by rfl
@[simp] theorem henonHeilesBorderedMatrix_castSucc_castSucc (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)) :
    henonHeilesBorderedMatrix d μ v i.castSucc j.castSucc = if i = j then d else 0 := by
  simp [henonHeilesBorderedMatrix_def]
@[simp] theorem henonHeilesBorderedMatrix_castSucc_last (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    henonHeilesBorderedMatrix d μ v i.castSucc (Fin.last (m + 1)) = μ * v.ofLp i := by
  simp [henonHeilesBorderedMatrix_def]
@[simp] theorem henonHeilesBorderedMatrix_last_castSucc (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    henonHeilesBorderedMatrix d μ v (Fin.last (m + 1)) j.castSucc = μ * v.ofLp j := by
  simp [henonHeilesBorderedMatrix_def]
@[simp] theorem henonHeilesBorderedMatrix_last_last (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v (Fin.last (m + 1)) (Fin.last (m + 1)) = d := by
  simp [henonHeilesBorderedMatrix_def]

/-- The bordered matrix `henonHeilesBorderedMatrix d μ v` is symmetric. -/
theorem henonHeilesBorderedMatrix_isSymm (d μ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesBorderedMatrix d μ v).IsSymm := by
  ext r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
    simp [eq_comm]

private lemma det_henonHeilesBorderedMatrix_sub_scalar_of_ne (d μ lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hlam : lam ≠ d) :
    (henonHeilesBorderedMatrix d μ v -
        lam • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)).det =
      (d - lam) ^ m * ((d - lam) ^ 2 - μ ^ 2 * ‖v‖ ^ 2) := by
  set t : ℝ := d - lam
  have ht : t ≠ 0 := sub_ne_zero.mpr hlam.symm
  let e : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) := finSumFinEquiv (m := m + 1) (n := 1)
  have hcast : ∀ i : Fin (m + 1), Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hlast : Fin.natAdd (m + 1) (0 : Fin 1) = Fin.last (m + 1) := by ext; simp
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := t • 1
  let R : Matrix (Fin (m + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ μ * v.ofLp i
  let S : Matrix (Fin 1) (Fin (m + 1)) ℝ := Matrix.of fun _ j ↦ μ * v.ofLp j
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t
  have hreindex : Matrix.reindex e.symm e.symm
      (henonHeilesBorderedMatrix d μ v - lam • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) =
      Matrix.fromBlocks P R S T := by
    ext r c; rcases r with i | r0 <;> rcases c with j | c0
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
        finSumFinEquiv_apply_left, hcast, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.fromBlocks_apply₁₁, P, henonHeilesBorderedMatrix_castSucc_castSucc]
      by_cases hij : i = j <;> [subst hij; skip]
      · simp [t]
      · simp [hij, show i.castSucc ≠ j.castSucc from fun h ↦ hij (Fin.castSucc_injective _ h)]
    · rw [Subsingleton.elim c0 0]; simp [e, hcast, hlast, R, (Fin.castSucc_lt_last i).ne]
    · rw [Subsingleton.elim r0 0]; simp [e, hcast, hlast, S, (Fin.castSucc_lt_last j).ne']
    · rw [Subsingleton.elim r0 0, Subsingleton.elim c0 0]; simp [e, hlast, T, t]
  let instInvP : Invertible P :=
    { invOf := t⁻¹ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      invOf_mul_self := by
        dsimp [P]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          inv_mul_cancel₀ ht, one_smul]
      mul_invOf_self := by
        dsimp [P]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ ht, one_smul] }
  rw [← Matrix.det_reindex_self e.symm, hreindex, Matrix.det_fromBlocks₁₁]
  have hdetP : P.det = t ^ (m + 1) := by simp [P]
  have hschur : (T - S * (t⁻¹ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) * R).det =
      t - t⁻¹ * μ ^ 2 * ‖v‖ ^ 2 := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, T, S, R, Matrix.of_apply]
    have hinner : ∑ x : Fin (m + 1),
        (∑ j : Fin (m + 1), μ * v.ofLp j * (t⁻¹ * if j = x then 1 else 0)) * (μ * v.ofLp x) =
        t⁻¹ * μ ^ 2 * ‖v‖ ^ 2 := by
      rw [← sum_sq_eq_norm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun j _ hjx ↦ by simp [hjx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]; simp; ring
    rw [hinner]
  change P.det * (T - S * (t⁻¹ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) * R).det = _
  rw [hdetP, hschur]
  calc t ^ (m + 1) * (t - t⁻¹ * μ ^ 2 * ‖v‖ ^ 2)
      = t ^ m * (t * t - (t * t⁻¹) * μ ^ 2 * ‖v‖ ^ 2) := by ring
    _ = t ^ m * (t ^ 2 - μ ^ 2 * ‖v‖ ^ 2) := by rw [mul_inv_cancel₀ ht]; ring

/-- Characteristic determinant formula `det(A - λ I) = (d - λ)^m ((d - λ)^2 - μ^2 ‖v‖^2)`. -/
theorem det_henonHeilesBorderedMatrix_sub_scalar (d μ lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesBorderedMatrix d μ v -
        lam • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)).det =
      (d - lam) ^ m * ((d - lam) ^ 2 - μ ^ 2 * ‖v‖ ^ 2) := by
  rcases eq_or_ne lam d with rfl | hlam
  · let f : ℝ → ℝ := fun x ↦
      (henonHeilesBorderedMatrix lam μ v - x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)).det
    let g : ℝ → ℝ := fun x ↦ (lam - x) ^ m * ((lam - x) ^ 2 - μ ^ 2 * ‖v‖ ^ 2)
    have hf : Continuous f := Continuous.matrix_det (continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_const.sub (continuous_id.mul continuous_const))
    have hg : Continuous g := ((continuous_const.sub continuous_id).pow m).mul
      (((continuous_const.sub continuous_id).pow 2).sub continuous_const)
    let seq : ℕ → ℝ := fun k ↦ lam + 1 / ((k : ℝ) + 1)
    have hseq : Filter.Tendsto seq Filter.atTop (nhds lam) := by
      simpa [seq] using
        (tendsto_const_nhds (x := lam)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hfg : f ∘ seq = g ∘ seq := funext fun k ↦
      det_henonHeilesBorderedMatrix_sub_scalar_of_ne lam μ (seq k) v (by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        change lam + 1 / ((k : ℝ) + 1) ≠ lam; linarith)
    exact tendsto_nhds_unique ((hf.tendsto lam).comp hseq) (hfg ▸ (hg.tendsto lam).comp hseq)
  · exact det_henonHeilesBorderedMatrix_sub_scalar_of_ne d μ lam v hlam

/-- Exact eigenvalues of the bordered matrix `A` in dimension `n = m + 2 ≥ 3` (`1 ≤ m`). -/
theorem det_henonHeilesBorderedMatrix_sub_eq_zero_iff (hm : 1 ≤ m) (d μ lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesBorderedMatrix d μ v -
        lam • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)).det = 0 ↔
      lam = d ∨ lam = d + μ * ‖v‖ ∨ lam = d - μ * ‖v‖ := by
  rw [det_henonHeilesBorderedMatrix_sub_scalar,
    show (d - lam) ^ 2 - μ ^ 2 * ‖v‖ ^ 2 = (d - lam - μ * ‖v‖) * (d - lam + μ * ‖v‖) by ring,
    mul_eq_zero, pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp hm), mul_eq_zero]
  exact ⟨by rintro (h | h | h) <;> [left; (right; right); (right; left)] <;> linarith,
    by rintro (rfl | rfl | rfl) <;> [left; (right; right); (right; left)] <;> ring⟩

/-- Exact eigenvalues of the `2 × 2` bordered matrix `A` (`m = 0`). -/
theorem det_henonHeilesBorderedMatrix_sub_eq_zero_iff_dim2 (d μ lam : ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) :
    (henonHeilesBorderedMatrix (m := 0) d μ v -
        lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      lam = d + μ * ‖v‖ ∨ lam = d - μ * ‖v‖ := by
  rw [det_henonHeilesBorderedMatrix_sub_scalar, pow_zero, one_mul,
    show (d - lam) ^ 2 - μ ^ 2 * ‖v‖ ^ 2 = (d - lam - μ * ‖v‖) * (d - lam + μ * ‖v‖) by ring,
    mul_eq_zero]
  exact ⟨by rintro (h | h) <;> [right; left] <;> linarith,
    by rintro (rfl | rfl) <;> [right; left] <;> ring⟩

/-- The eigenvector `h_+ = (v, ‖v‖)` associated with `λ_+ = d + μ ‖v‖`. -/
noncomputable def henonHeilesEigenvectorPlus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.lastCases ‖v‖ fun i ↦ v.ofLp i)
theorem henonHeilesEigenvectorPlus_def (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesEigenvectorPlus v = WithLp.toLp 2 (Fin.lastCases ‖v‖ fun i ↦ v.ofLp i) := by rfl
@[simp] theorem henonHeilesEigenvectorPlus_castSucc (v : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) : (henonHeilesEigenvectorPlus v).ofLp i.castSucc = v.ofLp i := by
  simp [henonHeilesEigenvectorPlus_def]
@[simp] theorem henonHeilesEigenvectorPlus_last (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesEigenvectorPlus v).ofLp (Fin.last (m + 1)) = ‖v‖ := by
  simp [henonHeilesEigenvectorPlus_def]

/-- The eigenvector `h_- = (v, -‖v‖)` associated with `λ_- = d - μ ‖v‖`. -/
noncomputable def henonHeilesEigenvectorMinus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.lastCases (-‖v‖) fun i ↦ v.ofLp i)
theorem henonHeilesEigenvectorMinus_def (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesEigenvectorMinus v =
      WithLp.toLp 2 (Fin.lastCases (-‖v‖) fun i ↦ v.ofLp i) := by rfl
@[simp] theorem henonHeilesEigenvectorMinus_castSucc (v : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) : (henonHeilesEigenvectorMinus v).ofLp i.castSucc = v.ofLp i := by
  simp [henonHeilesEigenvectorMinus_def]
@[simp] theorem henonHeilesEigenvectorMinus_last (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesEigenvectorMinus v).ofLp (Fin.last (m + 1)) = -‖v‖ := by
  simp [henonHeilesEigenvectorMinus_def]

private lemma borderedMatrix_mulVec_sign (d μ s : ℝ) (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v *ᵥ (Fin.lastCases (s * ‖v‖) fun i ↦ v.ofLp i) =
      (d + s * μ * ‖v‖) • (Fin.lastCases (s * ‖v‖) fun i ↦ v.ofLp i) := by
  ext r; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simp only [henonHeilesBorderedMatrix_last_castSucc, henonHeilesBorderedMatrix_last_last,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [sum_mul_self_eq_mul_norm_sq]
    calc μ * ‖v‖ ^ 2 + d * (s * ‖v‖)
        = (s ^ 2) * μ * ‖v‖ ^ 2 + d * (s * ‖v‖) := by rw [hs, one_mul]
      _ = (d + s * μ * ‖v‖) * (s * ‖v‖) := by ring
  · simp only [henonHeilesBorderedMatrix_castSucc_castSucc,
      henonHeilesBorderedMatrix_castSucc_last, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [sum_ite_left]; ring

/-- `h_+` satisfies `A h_+ = (d + μ ‖v‖) h_+`. -/
theorem henonHeilesBorderedMatrix_mulVec_plus (d μ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v *ᵥ (henonHeilesEigenvectorPlus v).ofLp =
      (d + μ * ‖v‖) • (henonHeilesEigenvectorPlus v).ofLp := by
  simpa [henonHeilesEigenvectorPlus_def] using borderedMatrix_mulVec_sign d μ 1 (by ring) v

/-- `h_-` satisfies `A h_- = (d - μ ‖v‖) h_-`. -/
theorem henonHeilesBorderedMatrix_mulVec_minus (d μ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v *ᵥ (henonHeilesEigenvectorMinus v).ofLp =
      (d - μ * ‖v‖) • (henonHeilesEigenvectorMinus v).ofLp := by
  simpa [henonHeilesEigenvectorMinus_def, sub_eq_add_neg] using
    borderedMatrix_mulVec_sign d μ (-1) (by ring) v

/-- Squared norm of `h_+`: `‖h_+‖² = 2 ‖v‖²`. -/
theorem norm_sq_henonHeilesEigenvectorPlus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖henonHeilesEigenvectorPlus v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [← sum_sq_eq_norm_sq, Fin.sum_univ_castSucc]
  simp only [henonHeilesEigenvectorPlus_castSucc, henonHeilesEigenvectorPlus_last,
    sum_sq_eq_norm_sq]; ring

/-- Squared norm of `h_-`: `‖h_-‖² = 2 ‖v‖²`. -/
theorem norm_sq_henonHeilesEigenvectorMinus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖henonHeilesEigenvectorMinus v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [← sum_sq_eq_norm_sq, Fin.sum_univ_castSucc]
  simp only [henonHeilesEigenvectorMinus_castSucc, henonHeilesEigenvectorMinus_last, neg_sq,
    sum_sq_eq_norm_sq]; ring

/-- Orthogonality of the eigenvectors `h_+` and `h_-`. -/
theorem inner_henonHeilesEigenvectorPlus_minus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (henonHeilesEigenvectorPlus v) (henonHeilesEigenvectorMinus v) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [star_trivial, henonHeilesEigenvectorPlus_castSucc, henonHeilesEigenvectorPlus_last,
    henonHeilesEigenvectorMinus_castSucc, henonHeilesEigenvectorMinus_last]
  rw [show ∑ x : Fin (m + 1), v.ofLp x * v.ofLp x = ‖v‖ ^ 2 by
    simpa [pow_two] using sum_sq_eq_norm_sq v]; ring

/-- Normalized eigenvector `u_+ = (1 / (√2 ‖v‖)) h_+` for `λ_+ = d + μ ‖v‖`. -/
noncomputable def henonHeilesUnitEigenvectorPlus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (1 / (Real.sqrt 2 * ‖v‖)) • henonHeilesEigenvectorPlus v
theorem henonHeilesUnitEigenvectorPlus_def (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesUnitEigenvectorPlus v =
      (1 / (Real.sqrt 2 * ‖v‖)) • henonHeilesEigenvectorPlus v := by rfl

/-- Normalized eigenvector `u_- = (1 / (√2 ‖v‖)) h_-` for `λ_- = d - μ ‖v‖`. -/
noncomputable def henonHeilesUnitEigenvectorMinus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (1 / (Real.sqrt 2 * ‖v‖)) • henonHeilesEigenvectorMinus v
theorem henonHeilesUnitEigenvectorMinus_def (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesUnitEigenvectorMinus v =
      (1 / (Real.sqrt 2 * ‖v‖)) • henonHeilesEigenvectorMinus v := by rfl

private lemma norm_unit_of_norm_sq {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0)
    {h : EuclideanSpace ℝ (Fin (m + 2))} (hh : ‖h‖ ^ 2 = 2 * ‖v‖ ^ 2) :
    ‖(1 / (Real.sqrt 2 * ‖v‖)) • h‖ = 1 := by
  have hden : 0 < Real.sqrt 2 * ‖v‖ :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr hv)
  have hnorm : ‖h‖ = Real.sqrt 2 * ‖v‖ := by
    have hsq : ‖h‖ ^ 2 = (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [hh, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg h]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm, one_div_mul_cancel hden.ne']

/-- Unit norm of `u_+` whenever `v ≠ 0`. -/
theorem norm_henonHeilesUnitEigenvectorPlus {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    ‖henonHeilesUnitEigenvectorPlus v‖ = 1 :=
  norm_unit_of_norm_sq hv (norm_sq_henonHeilesEigenvectorPlus v)

/-- Unit norm of `u_-` whenever `v ≠ 0`. -/
theorem norm_henonHeilesUnitEigenvectorMinus {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    ‖henonHeilesUnitEigenvectorMinus v‖ = 1 :=
  norm_unit_of_norm_sq hv (norm_sq_henonHeilesEigenvectorMinus v)

/-- Orthogonality of the normalized eigenvectors `u_+` and `u_-`. -/
theorem inner_henonHeilesUnitEigenvectorPlus_minus (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (henonHeilesUnitEigenvectorPlus v) (henonHeilesUnitEigenvectorMinus v) = 0 := by
  rw [henonHeilesUnitEigenvectorPlus_def, henonHeilesUnitEigenvectorMinus_def,
    inner_smul_left, inner_smul_right, inner_henonHeilesEigenvectorPlus_minus]; simp

/-- `u_+` satisfies `A u_+ = (d + μ ‖v‖) u_+`. -/
theorem henonHeilesBorderedMatrix_mulVec_unitPlus (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v *ᵥ (henonHeilesUnitEigenvectorPlus v).ofLp =
      (d + μ * ‖v‖) • (henonHeilesUnitEigenvectorPlus v).ofLp := by
  rw [henonHeilesUnitEigenvectorPlus_def]
  change henonHeilesBorderedMatrix d μ v *ᵥ
      ((1 / (Real.sqrt 2 * ‖v‖)) • (henonHeilesEigenvectorPlus v).ofLp) =
    (d + μ * ‖v‖) • ((1 / (Real.sqrt 2 * ‖v‖)) • (henonHeilesEigenvectorPlus v).ofLp)
  rw [Matrix.mulVec_smul, henonHeilesBorderedMatrix_mulVec_plus, smul_comm]

/-- `u_-` satisfies `A u_- = (d - μ ‖v‖) u_-`. -/
theorem henonHeilesBorderedMatrix_mulVec_unitMinus (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v *ᵥ (henonHeilesUnitEigenvectorMinus v).ofLp =
      (d - μ * ‖v‖) • (henonHeilesUnitEigenvectorMinus v).ofLp := by
  rw [henonHeilesUnitEigenvectorMinus_def]
  change henonHeilesBorderedMatrix d μ v *ᵥ
      ((1 / (Real.sqrt 2 * ‖v‖)) • (henonHeilesEigenvectorMinus v).ofLp) =
    (d - μ * ‖v‖) • ((1 / (Real.sqrt 2 * ‖v‖)) • (henonHeilesEigenvectorMinus v).ofLp)
  rw [Matrix.mulVec_smul, henonHeilesBorderedMatrix_mulVec_minus, smul_comm]

/-- The degenerate eigenspace `E_d = {(y, 0) ∈ ℝ^{m+2} : y · v = 0}` associated with the
eigenvalue `d` of `henonHeilesBorderedMatrix d μ v`. -/
def henonHeilesDegenerateSubspace (v : EuclideanSpace ℝ (Fin (m + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) where
  carrier := {w | w.ofLp (Fin.last (m + 1)) = 0 ∧
    ∑ i : Fin (m + 1), w.ofLp i.castSucc * v.ofLp i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp [hx1, hy1],
      by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, hx2, hy2, add_zero]⟩
  smul_mem' := by
    rintro _ _ ⟨hx1, hx2⟩
    exact ⟨by simp [hx1],
      by simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx2, mul_zero]⟩
theorem henonHeilesDegenerateSubspace_def (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (henonHeilesDegenerateSubspace v : Set (EuclideanSpace ℝ (Fin (m + 2)))) =
      {w | w.ofLp (Fin.last (m + 1)) = 0 ∧
        ∑ i : Fin (m + 1), w.ofLp i.castSucc * v.ofLp i = 0} := by rfl
@[simp] theorem mem_henonHeilesDegenerateSubspace_iff (v : EuclideanSpace ℝ (Fin (m + 1)))
    (w : EuclideanSpace ℝ (Fin (m + 2))) :
    w ∈ henonHeilesDegenerateSubspace v ↔
      w.ofLp (Fin.last (m + 1)) = 0 ∧
        ∑ i : Fin (m + 1), w.ofLp i.castSucc * v.ofLp i = 0 := by exact Iff.rfl

/-- Characterization of the `d`-eigenspace of `henonHeilesBorderedMatrix d μ v` when `μ ≠ 0` and
`v ≠ 0`. -/
theorem mem_eigenspace_d_iff {d μ : ℝ} {v : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ≠ 0) (hv : v ≠ 0) (w : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesBorderedMatrix d μ v *ᵥ w.ofLp = d • w.ofLp ↔
      w ∈ henonHeilesDegenerateSubspace v := by
  rw [mem_henonHeilesDegenerateSubspace_iff]
  constructor
  · intro heig
    have hcoord : ∀ i : Fin (m + 1), μ * v.ofLp i * w.ofLp (Fin.last (m + 1)) = 0 := fun i ↦ by
      have hi := congrFun heig i.castSucc
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      rw [Fin.sum_univ_castSucc] at hi
      simp only [henonHeilesBorderedMatrix_castSucc_castSucc,
        henonHeilesBorderedMatrix_castSucc_last] at hi
      rw [sum_ite_left] at hi; linarith
    have hlast : w.ofLp (Fin.last (m + 1)) = 0 := by
      by_contra hne
      exact hv (by ext i; exact
        (mul_eq_zero.mp ((mul_eq_zero.mp (hcoord i)).resolve_right hne)).resolve_left hμ)
    refine ⟨hlast, ?_⟩
    have hbot := congrFun heig (Fin.last (m + 1))
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hbot
    rw [Fin.sum_univ_castSucc] at hbot
    simp only [henonHeilesBorderedMatrix_last_castSucc, henonHeilesBorderedMatrix_last_last,
      hlast, mul_zero, add_zero] at hbot
    have hfac : μ * ∑ i : Fin (m + 1), w.ofLp i.castSucc * v.ofLp i = 0 := by
      rw [Finset.mul_sum]; convert hbot using 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (mul_eq_zero.mp hfac).resolve_left hμ
  · rintro ⟨hlast, horth⟩
    ext r; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [henonHeilesBorderedMatrix_last_castSucc, henonHeilesBorderedMatrix_last_last,
        hlast, mul_zero, add_zero]
      rw [show ∑ x : Fin (m + 1), μ * v.ofLp x * w.ofLp x.castSucc =
        μ * ∑ x : Fin (m + 1), w.ofLp x.castSucc * v.ofLp x by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, horth, mul_zero]
    · simp only [henonHeilesBorderedMatrix_castSucc_castSucc,
        henonHeilesBorderedMatrix_castSucc_last, hlast, mul_zero, add_zero]; rw [sum_ite_left]

/-- Dimension of the degenerate eigenspace `E_d`: for `v ≠ 0`, `dim E_d = m = n - 2`. -/
theorem finrank_henonHeilesDegenerateSubspace {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    Module.finrank ℝ (henonHeilesDegenerateSubspace v) = m := by
  let φ : EuclideanSpace ℝ (Fin (m + 2)) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w ↦
        (w.ofLp (Fin.last (m + 1)), ∑ i : Fin (m + 1), w.ofLp i.castSucc * v.ofLp i)
      map_add' := fun _ _ ↦ by ext <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker φ = henonHeilesDegenerateSubspace v := by
    ext w; simp [φ, LinearMap.mem_ker, Prod.ext_iff]
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, b⟩ _
    have hnormsq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    refine ⟨WithLp.toLp 2 (Fin.lastCases a fun i ↦ (b / ‖v‖ ^ 2) * v.ofLp i), ?_⟩
    ext
    · simp [φ]
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_castSucc]
      rw [sum_mul_self_eq_mul_norm_sq, div_mul_cancel₀ b hnormsq]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrk; omega

private lemma inner_deg_lastCases (c : ℝ) {v : EuclideanSpace ℝ (Fin (m + 1))}
    {w : EuclideanSpace ℝ (Fin (m + 2))} (hw : w ∈ henonHeilesDegenerateSubspace v) :
    inner ℝ w (WithLp.toLp 2 (Fin.lastCases c fun i ↦ v.ofLp i)) = 0 := by
  rcases (mem_henonHeilesDegenerateSubspace_iff v w).mp hw with ⟨hw1, hw2⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [star_trivial, Fin.lastCases_castSucc, Fin.lastCases_last, hw1, mul_zero, add_zero]
  convert hw2 using 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Every vector in `henonHeilesDegenerateSubspace v` is orthogonal to `h_+`. -/
theorem inner_degenerateSubspace_eigenvectorPlus_eq_zero
    {v : EuclideanSpace ℝ (Fin (m + 1))} {w : EuclideanSpace ℝ (Fin (m + 2))}
    (hw : w ∈ henonHeilesDegenerateSubspace v) :
    inner ℝ w (henonHeilesEigenvectorPlus v) = 0 := by
  rw [henonHeilesEigenvectorPlus_def]; exact inner_deg_lastCases ‖v‖ hw

/-- Every vector in `henonHeilesDegenerateSubspace v` is orthogonal to `h_-`. -/
theorem inner_degenerateSubspace_eigenvectorMinus_eq_zero
    {v : EuclideanSpace ℝ (Fin (m + 1))} {w : EuclideanSpace ℝ (Fin (m + 2))}
    (hw : w ∈ henonHeilesDegenerateSubspace v) :
    inner ℝ w (henonHeilesEigenvectorMinus v) = 0 := by
  rw [henonHeilesEigenvectorMinus_def]; exact inner_deg_lastCases (-‖v‖) hw

/-- Every vector in `henonHeilesDegenerateSubspace v` is orthogonal to `u_+`. -/
theorem inner_degenerateSubspace_unitEigenvectorPlus_eq_zero
    {v : EuclideanSpace ℝ (Fin (m + 1))} {w : EuclideanSpace ℝ (Fin (m + 2))}
    (hw : w ∈ henonHeilesDegenerateSubspace v) :
    inner ℝ w (henonHeilesUnitEigenvectorPlus v) = 0 := by
  rw [henonHeilesUnitEigenvectorPlus_def, inner_smul_right,
    inner_degenerateSubspace_eigenvectorPlus_eq_zero hw, mul_zero]

/-- Every vector in `henonHeilesDegenerateSubspace v` is orthogonal to `u_-`. -/
theorem inner_degenerateSubspace_unitEigenvectorMinus_eq_zero
    {v : EuclideanSpace ℝ (Fin (m + 1))} {w : EuclideanSpace ℝ (Fin (m + 2))}
    (hw : w ∈ henonHeilesDegenerateSubspace v) :
    inner ℝ w (henonHeilesUnitEigenvectorMinus v) = 0 := by
  rw [henonHeilesUnitEigenvectorMinus_def, inner_smul_right,
    inner_degenerateSubspace_eigenvectorMinus_eq_zero hw, mul_zero]

end BorderedMatrix

end Papers.arxiv_2605_15679
