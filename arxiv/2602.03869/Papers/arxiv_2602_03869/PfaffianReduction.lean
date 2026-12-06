module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the commutation of
   variation and differentiation in nonholonomic Systems: A Chetaev-based approach",
   arXiv:2602.03869 (v1), https://arxiv.org/abs/2602.03869. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03869.Multipliers
public import PaperLib.LinearAlgebra.Matrix.ReplacedMinors
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Linear Homogeneous Pfaffian Reduction and Bordered-Minor Consistency

Formalization of Section 2.3 and the first half of Appendix A (bordered minors, cofactor
reduction, Remark 4 Cramer multipliers, velocity-polynomial form, and Lemma 1 minor elimination)
of Federico Talamucci, *"On the commutation of variation and differentiation in nonholonomic
Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **Autonomous linear homogeneous Pfaffian constraints (Section 2.3)**:
  `Papers.arxiv_2602_03869.linearConstraint`,
  `Papers.arxiv_2602_03869.IsAdmissibleVelocity`,
  `Papers.arxiv_2602_03869.constraintMatrix`,
  `Papers.arxiv_2602_03869.solvedSlope`,
  `Papers.arxiv_2602_03869.admissible_velocity_explicit_solved_form`,
  `Papers.arxiv_2602_03869.exists_isAdmissibleVelocity_of_leadMinor_ne_zero`,
  `Papers.arxiv_2602_03869.chetaevVariation_linearConstraint`.
- **Skew-symmetric curl tensor and Lagrangian derivative reduction (Section 2.3)**:
  `Papers.arxiv_2602_03869.curlTensor`,
  `Papers.arxiv_2602_03869.curlTensor_skew`,
  `Papers.arxiv_2602_03869.curlTensor_self`,
  `Papers.arxiv_2602_03869.curlVec`,
  `Papers.arxiv_2602_03869.IsPfaffianChetaevOrthogonal`,
  `Papers.arxiv_2602_03869.linear_constraint_lagrangian_deriv`,
  `Papers.arxiv_2602_03869.linear_main_problem_iff_curl_in_span`,
  `Papers.arxiv_2602_03869.linear_main_problem_iff_pfaffian_chetaev_orth`.
- **Appendix A bordered minors, Remark 4 Cramer multipliers, and Lemma 1**:
  `Papers.arxiv_2602_03869.pfaffian_chetaev_orth_iff_bordered_minors_zero`,
  `Papers.arxiv_2602_03869.bordered_minor_eq_sub_sum_replaceOneMinor`,
  `Papers.arxiv_2602_03869.pfaffian_chetaev_orth_iff_bordered_sum_eq`,
  `Papers.arxiv_2602_03869.remark4_cramer_multipliers`,
  `Papers.arxiv_2602_03869.remark4_column_replacement_counterexample`,
  `Papers.arxiv_2602_03869.bordered_condition_velocity_polynomial`,
  `Papers.arxiv_2602_03869.appendix_lemma1_minor_elimination`,
  `Papers.arxiv_2602_03869.appendix_lemma1_perm_form`,
  `Papers.arxiv_2602_03869.appendix_lemma1_k1_specialization`,
  `Papers.arxiv_2602_03869.appendix_example_n4_k3`,
  `Papers.arxiv_2602_03869.appendix_example_k2`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 2.3: `linearConstraint` through
    `linear_main_problem_iff_pfaffian_chetaev_orth`.
  - Appendix A (`\label{betarho}`–`\label{relv2}`, `Remark 4`, `Lemma 1`, `Examples` at
    L1030–1036): `pfaffian_chetaev_orth_iff_bordered_minors_zero` through `appendix_example_k2`.

## Formalization Notes

* Appendix A, Remark 4 (L983–987): solving the leading `κ` equations
  `∑ μ, ϱ^(ν)_μ a_{μ, s} = β^(ν)_s` (`1 ≤ s ≤ κ`) by Cramer's rule requires replacing the `μ`-th
  **row** of the leading `κ × κ` constraint block `(a_{μ, s})` (equivalently the `μ`-th column of
  its transpose), rather than replacing the `r`-th column of `(a_{μ, s})`. Formalized as a
  genuine Pfaffian counterexample in `remark4_column_replacement_counterexample` and repaired in
  `remark4_cramer_multipliers`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_03869

open Finset Matrix
open scoped ContDiff

/-! ### Section 2.3: Autonomous Linear Homogeneous Pfaffian Constraints -/

section PfaffianDefinitions

variable {κ n : ℕ}

/-- Autonomous linear homogeneous Pfaffian constraint functional
`g_ν(q, v) = ∑_{j = 1}^n a_{ν, j}(q) v_j`. -/
def linearConstraint (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) : ℝ :=
  ∑ j : Fin n, a ν q j * v j

/-- Definitional formula for `linearConstraint`. -/
theorem linearConstraint_def (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) :
    linearConstraint a ν q v = ∑ j : Fin n, a ν q j * v j := by rfl

/-- Evaluation of `linearConstraint`. -/
@[simp, grind =]
theorem linearConstraint_apply (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) :
    linearConstraint a ν q v = ∑ j : Fin n, a ν q j * v j := by rfl

/-- Euclidean inner-product representation `inner ℝ (a ν q) v` of `linearConstraint`. -/
theorem linearConstraint_eq_inner
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) :
    linearConstraint a ν q v = inner ℝ (a ν q) v := by
  rw [linearConstraint_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Kinematic admissibility predicate `∀ μ, linearConstraint a μ q v = 0`. -/
def IsAdmissibleVelocity (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) : Prop :=
  ∀ μ : Fin κ, linearConstraint a μ q v = 0

/-- Definitional formula for `IsAdmissibleVelocity`. -/
theorem isAdmissibleVelocity_def
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) :
    IsAdmissibleVelocity a q v = (∀ μ : Fin κ, linearConstraint a μ q v = 0) := by rfl

/-- Characterization of `IsAdmissibleVelocity`. -/
@[simp, grind =]
theorem isAdmissibleVelocity_iff
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) :
    IsAdmissibleVelocity a q v ↔ ∀ μ : Fin κ, linearConstraint a μ q v = 0 := by rfl

/-- Orthogonal-complement characterization of `IsAdmissibleVelocity`. -/
theorem isAdmissibleVelocity_iff_mem_orthogonal
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) :
    IsAdmissibleVelocity a q v ↔ v ∈ (Submodule.span ℝ (Set.range fun μ ↦ a μ q))ᗮ := by
  rw [isAdmissibleVelocity_iff, Submodule.mem_orthogonal]
  refine ⟨fun hv u hu ↦ ?_, fun hv μ ↦ ?_⟩
  · induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨μ, rfl⟩ := hx; rw [← linearConstraint_eq_inner]; exact hv μ
    | zero => exact inner_zero_left v
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
  · rw [linearConstraint_eq_inner]
    exact hv (a μ q) (Submodule.subset_span ⟨μ, rfl⟩)

/-- `κ × n` constraint Jacobian matrix `M(q) = (a_{ν, j}(q))_{ν, j}`. -/
def constraintMatrix (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q : TauCeti.CoordinateSpace n) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν j ↦ a ν q j

/-- Definitional formula for `constraintMatrix`. -/
theorem constraintMatrix_def (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q : TauCeti.CoordinateSpace n) :
    constraintMatrix a q = Matrix.of fun ν j ↦ a ν q j := by rfl

/-- Entrywise evaluation of `constraintMatrix`. -/
@[simp, grind =]
theorem constraintMatrix_apply (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q : TauCeti.CoordinateSpace n) (ν : Fin κ) (j : Fin n) :
    constraintMatrix a q ν j = a ν q j := by rfl

/-- Equivalence between `IsAdmissibleVelocity a q v` and `constraintMatrix a q *ᵥ v = 0`. -/
theorem isAdmissibleVelocity_iff_mulVec
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) :
    IsAdmissibleVelocity a q v ↔ constraintMatrix a q *ᵥ (v : Fin n → ℝ) = 0 := by
  simp only [isAdmissibleVelocity_iff, linearConstraint_apply, funext_iff, mulVec, dotProduct,
    constraintMatrix_apply, Pi.zero_apply]

/-- Solved-form slope coefficient `b_{r, j}(q) = - D_r(κ + j)(q) / D(q)` expressing the `r`-th
dependent velocity in terms of the `j`-th independent velocity. -/
noncomputable def solvedSlope
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (r : Fin κ) (j : Fin (n - κ)) : ℝ :=
  -(constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j) /
    (constraintMatrix a q).leadMinor hκ

/-- Definitional formula for `solvedSlope`. -/
theorem solvedSlope_def
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (r : Fin κ) (j : Fin (n - κ)) :
    solvedSlope a hκ q r j =
      -(constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j) /
        (constraintMatrix a q).leadMinor hκ := by rfl

/-- Evaluation of `solvedSlope`. -/
@[simp, grind =]
theorem solvedSlope_apply
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (r : Fin κ) (j : Fin (n - κ)) :
    solvedSlope a hκ q r j =
      -(constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j) /
        (constraintMatrix a q).leadMinor hκ := by rfl

/-- Explicit solved-form velocity elimination: when `D(q) ≠ 0` and `v` is
kinematically admissible,
`v (Fin.castLE hκ r) = ∑ j, solvedSlope a hκ q r j * v (indIdx hκ j)`. -/
theorem admissible_velocity_explicit_solved_form
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (hv : IsAdmissibleVelocity a q v) (r : Fin κ) :
    v (Fin.castLE hκ r) = ∑ j : Fin (n - κ), solvedSlope a hκ q r j * v (indIdx hκ j) := by
  have hMv : constraintMatrix a q *ᵥ (v : Fin n → ℝ) = 0 :=
    (isAdmissibleVelocity_iff_mulVec a q v).mp hv
  have hrel := (constraintMatrix a q).leadMinor_mul_apply_castLE_eq_neg_sum hκ v hMv r
  calc v (Fin.castLE hκ r)
      = ((constraintMatrix a q).leadMinor hκ)⁻¹ *
          ((constraintMatrix a q).leadMinor hκ * v (Fin.castLE hκ r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    _ = ((constraintMatrix a q).leadMinor hκ)⁻¹ *
          (-∑ j : Fin (n - κ),
            (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j) * v (indIdx hκ j)) := by
          rw [hrel]
    _ = ∑ j : Fin (n - κ), solvedSlope a hκ q r j * v (indIdx hκ j) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [solvedSlope_apply]
          ring

/-- Existence of an admissible velocity `v` realizing any prescribed independent velocity vector
`w : Fin (n - κ) → ℝ` when `D(q) ≠ 0`. -/
theorem exists_isAdmissibleVelocity_of_leadMinor_ne_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) (w : Fin (n - κ) → ℝ) :
    ∃ v : TauCeti.CoordinateSpace n,
      IsAdmissibleVelocity a q v ∧ ∀ j : Fin (n - κ), v (indIdx hκ j) = w j := by
  obtain ⟨v, hv_mul, hv_ind⟩ :=
    (constraintMatrix a q).exists_mulVec_eq_zero_of_leadMinor_ne_zero hκ hD w
  exact ⟨WithLp.toLp 2 v, (isAdmissibleVelocity_iff_mulVec a q _).mpr hv_mul, fun j ↦ hv_ind j⟩

private theorem velPartial_linearConstraint
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (s : ℝ) (q w : TauCeti.CoordinateSpace n) (i : Fin n) :
    velPartial (fun _ r ↦ linearConstraint a ν r.1 r.2) s q w i = a ν q i := by
  rw [velPartial_apply, coordPartial_apply, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil]
  have hlin : (fun u : TauCeti.CoordinateSpace n ↦ linearConstraint a ν q u) =
      fun u ↦ ∑ j : Fin n, a ν q j * u j := funext fun u ↦ linearConstraint_apply a ν q u
  have hfd : HasFDerivAt (fun u : TauCeti.CoordinateSpace n ↦ ∑ j : Fin n, a ν q j * u j)
      (∑ j : Fin n, a ν q j • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j)) w :=
    HasFDerivAt.fun_sum fun j _ ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).hasFDerivAt.const_mul (a ν q j)
  rw [hlin, hfd.fderiv, sum_apply]
  simp [PiLp.single_apply, eq_comm]

/-- Chetaev virtual variation of `linearConstraint a ν` equals `linearConstraint a ν q δq`. -/
theorem chetaevVariation_linearConstraint
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (t : ℝ) (q v δq : TauCeti.CoordinateSpace n) :
    chetaevVariation (fun _ p ↦ linearConstraint a ν p.1 p.2) t q v δq =
      linearConstraint a ν q δq := by
  rw [chetaevVariation_apply, linearConstraint_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [velPartial_linearConstraint]

/-- Skew-symmetric curl tensor `A^(ν)_{i, j}(q) = ∂_{q_j} a_{ν, i}(q) - ∂_{q_i} a_{ν, j}(q)`. -/
noncomputable def curlTensor (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (i j : Fin n) : ℝ :=
  TauCeti.coordinateDeriv [j] (fun z ↦ a ν z i) q -
    TauCeti.coordinateDeriv [i] (fun z ↦ a ν z j) q

/-- Definitional formula for `curlTensor`. -/
theorem curlTensor_def (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (i j : Fin n) :
    curlTensor a ν q i j = TauCeti.coordinateDeriv [j] (fun z ↦ a ν z i) q -
      TauCeti.coordinateDeriv [i] (fun z ↦ a ν z j) q := by rfl

/-- Evaluation of `curlTensor`. -/
@[simp, grind =]
theorem curlTensor_apply (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (i j : Fin n) :
    curlTensor a ν q i j = TauCeti.coordinateDeriv [j] (fun z ↦ a ν z i) q -
      TauCeti.coordinateDeriv [i] (fun z ↦ a ν z j) q := by rfl

/-- Skew-symmetry `curlTensor a ν q j i = -curlTensor a ν q i j`. -/
theorem curlTensor_skew (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (i j : Fin n) :
    curlTensor a ν q j i = -curlTensor a ν q i j := by
  simp only [curlTensor_apply]; ring

/-- Diagonal vanishing `curlTensor a ν q i i = 0`. -/
theorem curlTensor_self (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (i : Fin n) :
    curlTensor a ν q i i = 0 := by
  simp only [curlTensor_apply, sub_self]

/-- Target column vector `β^(ν)_k = (A^(ν)(q) v)_k = ∑_s A^(ν)_{k, s}(q) v_s` of Appendix A. -/
noncomputable def curlVec (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) (k : Fin n) : ℝ :=
  ∑ s : Fin n, curlTensor a ν q k s * v s

/-- Definitional formula for `curlVec`. -/
theorem curlVec_def (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) :
    curlVec a ν q v = fun k ↦ ∑ s : Fin n, curlTensor a ν q k s * v s := by rfl

/-- Coordinate evaluation of `curlVec`. -/
@[simp, grind =]
theorem curlVec_apply (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) (k : Fin n) :
    curlVec a ν q v k = ∑ s : Fin n, curlTensor a ν q k s * v s := by rfl

/-- Chetaev orthogonality of the `ν`-th linear Pfaffian constraint at `(q, v)`. -/
def IsPfaffianChetaevOrthogonal
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) : Prop :=
  ∀ δq : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q δq →
    ∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * δq i = 0

/-- Definitional formula for `IsPfaffianChetaevOrthogonal`. -/
theorem isPfaffianChetaevOrthogonal_def
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) :
    IsPfaffianChetaevOrthogonal a q v ν =
      (∀ δq : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q δq →
        ∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * δq i = 0) := by rfl

/-- Characterization of `IsPfaffianChetaevOrthogonal`. -/
@[simp, grind =]
theorem isPfaffianChetaevOrthogonal_iff
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) :
    IsPfaffianChetaevOrthogonal a q v ν ↔
      ∀ δq : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q δq →
        ∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * δq i = 0 := by rfl

/-- Lagrangian derivative reduction for an autonomous linear homogeneous Pfaffian constraint
`g_ν(q, v) = ∑_j a_{ν, j}(q) v_j` along a curve `q` with `q'(t) = v(t)`:
`𝒟ᵢ g_ν(q, v)(t) = ∑_j A^(ν)_{i, j}(q(t)) v_j(t)`. -/
theorem linear_constraint_lagrangian_deriv
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ)
    (ha : ∀ j : Fin n, Differentiable ℝ (fun x ↦ a ν x j))
    (hq : HasDerivAt q (v t) t) (i : Fin n) :
    lagrangianDeriv (fun _ p ↦ linearConstraint a ν p.1 p.2) q v t i =
      ∑ j : Fin n, curlTensor a ν (q t) i j * v t j := by
  have hpos : posPartial (fun _ r ↦ linearConstraint a ν r.1 r.2) t (q t) (v t) i =
      ∑ j : Fin n, TauCeti.coordinateDeriv [i] (fun x ↦ a ν x j) (q t) * v t j := by
    rw [posPartial_apply, coordPartial_apply, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil]
    have hlin : (fun x : TauCeti.CoordinateSpace n ↦ linearConstraint a ν x (v t)) =
        fun x ↦ ∑ j : Fin n, a ν x j * v t j := funext fun x ↦ linearConstraint_apply a ν x (v t)
    have hfd : HasFDerivAt (fun x : TauCeti.CoordinateSpace n ↦ ∑ j : Fin n, a ν x j * v t j)
        (∑ j : Fin n, (v t j) • fderiv ℝ (fun x ↦ a ν x j) (q t)) (q t) :=
      HasFDerivAt.fun_sum fun j _ ↦ (ha j (q t)).hasFDerivAt.mul_const (v t j)
    rw [hlin, hfd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, mul_comm]
  have hcurve : deriv (fun s ↦ a ν (q s) i) t =
      ∑ j : Fin n, TauCeti.coordinateDeriv [j] (fun x ↦ a ν x i) (q t) * v t j := by
    have hcomp : HasDerivAt (fun s ↦ a ν (q s) i)
        ((fderiv ℝ (fun x ↦ a ν x i) (q t)) (v t)) t :=
      (ha i (q t)).hasFDerivAt.comp_hasDerivAt t hq
    rw [hcomp.deriv]
    have hv_exp : v t = ∑ j : Fin n, v t j • EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hv_exp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [lagrangianDeriv_apply]
  have hvel_fun : (fun s ↦ velPartial (fun _ r ↦ linearConstraint a ν r.1 r.2) s (q s) (v s) i) =
      fun s ↦ a ν (q s) i := funext fun s ↦ velPartial_linearConstraint a ν s (q s) (v s) i
  rw [hvel_fun, hcurve, hpos, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [curlTensor_apply]; ring

/-- Multiplier characterization of linear Chetaev orthogonality: `IsPfaffianChetaevOrthogonal a
q v ν` holds if and only if
`A^(ν)(q) v = ∑_μ ϱ_μ^(ν) a_μ(q)` for some multipliers `ϱ`. -/
theorem linear_main_problem_iff_curl_in_span
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) :
    IsPfaffianChetaevOrthogonal a q v ν ↔
      ∃ ρ : Fin κ → ℝ, ∀ i : Fin n,
        ∑ j : Fin n, curlTensor a ν q i j * v j = ∑ μ : Fin κ, ρ μ * a μ q i := by
  let b : Fin κ → TauCeti.CoordinateSpace n := fun μ ↦ a μ q
  let d : TauCeti.CoordinateSpace n :=
    WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin n, curlTensor a ν q i j * v j)
  have hb_inner : ∀ (μ : Fin κ) (δq : TauCeti.CoordinateSpace n),
      inner ℝ (b μ) δq = linearConstraint a μ q δq := fun μ δq ↦
    (linearConstraint_eq_inner a μ q δq).symm
  have hd_inner : ∀ δq : TauCeti.CoordinateSpace n,
      inner ℝ d δq = ∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * δq i := fun δq ↦ by
    simp only [d, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Finset.sum_mul]
  have hspan : (∃ ρ : Fin κ → ℝ, ∑ μ : Fin κ, ρ μ • b μ = d) ↔
      ∃ ρ : Fin κ → ℝ, ∀ i : Fin n,
        ∑ j : Fin n, curlTensor a ν q i j * v j = ∑ μ : Fin κ, ρ μ * a μ q i := by
    refine exists_congr fun ρ ↦ ?_
    rw [PiLp.ext_iff]
    simp [b, d, eq_comm]
  rw [isPfaffianChetaevOrthogonal_iff]
  simp_rw [isAdmissibleVelocity_iff, ← hb_inner, ← hd_inner]
  exact (orthogonal_ker_iff_exists_multipliers b d).trans hspan

/-- Equivalence between `SatisfiesMainProblem` for autonomous linear homogeneous constraints
along `q` (`q'(t) = v(t)`) and `∀ ν, IsPfaffianChetaevOrthogonal a (q t) (v t) ν`. -/
theorem linear_main_problem_iff_pfaffian_chetaev_orth
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (ha : ∀ (ν : Fin κ) (j : Fin n), Differentiable ℝ (fun x ↦ a ν x j))
    (hq : HasDerivAt q (v t) t) :
    SatisfiesMainProblem (fun ν _ p ↦ linearConstraint a ν p.1 p.2) q v t ↔
      ∀ ν : Fin κ, IsPfaffianChetaevOrthogonal a (q t) (v t) ν := by
  rw [satisfiesMainProblem_iff]
  refine forall_congr' fun ν ↦ ?_
  rw [isChetaevOrthogonal_iff, isPfaffianChetaevOrthogonal_iff]
  refine forall_congr' fun δq ↦ ?_
  rw [show (∀ μ : Fin κ, chetaevVariation (fun _ p ↦ linearConstraint a μ p.1 p.2)
        t (q t) (v t) δq = 0) ↔ IsAdmissibleVelocity a (q t) δq from by
    simp_rw [chetaevVariation_linearConstraint, isAdmissibleVelocity_iff]]
  refine imp_congr_right fun _ ↦ iff_of_eq (congrArg (· = 0) ?_)
  simp_rw [linear_constraint_lagrangian_deriv a q v t ν (ha ν) hq, Finset.sum_mul]

end PfaffianDefinitions

/-! ### Appendix A: Bordered Minors, Remark 4 Cramer Multipliers, and Lemma 1 -/

section AppendixBorderedAndLemma

variable {κ n : ℕ}

private theorem mulVec_transpose_constraintMatrix_iff
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) (ρ : Fin κ → ℝ) :
    (constraintMatrix a q)ᵀ *ᵥ ρ = curlVec a ν q v ↔
      ∀ k : Fin n, curlVec a ν q v k = ∑ μ : Fin κ, ρ μ * a μ q k := by
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [mulVec, dotProduct, eq_comm]
  exact iff_of_eq (congrArg (curlVec a ν q v k = ·) (Finset.sum_congr rfl fun μ _ ↦ by
    rw [transpose_apply, constraintMatrix_apply, mul_comm]))

/-- **Appendix A**: when `D(q) ≠ 0`, `IsPfaffianChetaevOrthogonal a q v ν` holds
if and only if all `n - κ` bordered `(κ + 1) × (κ + 1)` determinants vanish. -/
theorem pfaffian_chetaev_orth_iff_bordered_minors_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) :
    IsPfaffianChetaevOrthogonal a q v ν ↔
      ∀ i : Fin (n - κ),
        ((constraintMatrix a q).borderedMatrix hκ (curlVec a ν q v) i).det = 0 := by
  rw [linear_main_problem_iff_curl_in_span]
  simp_rw [← curlVec_apply, ← mulVec_transpose_constraintMatrix_iff]
  exact (constraintMatrix a q).mulVec_transpose_eq_iff_borderedMatrix_det_eq_zero
    hκ (curlVec a ν q v) hD

/-- **Appendix A**: cofactor expansion of the `i`-th
bordered `(κ + 1) × (κ + 1)` determinant along its last column. -/
theorem bordered_minor_eq_sub_sum_replaceOneMinor
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) (i : Fin (n - κ)) :
    ((constraintMatrix a q).borderedMatrix hκ (curlVec a ν q v) i).det =
      curlVec a ν q v (indIdx hκ i) * (constraintMatrix a q).leadMinor hκ -
        ∑ r : Fin κ,
          curlVec a ν q v (Fin.castLE hκ r) *
            (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) :=
  (constraintMatrix a q).borderedMatrix_det_eq_sub hκ (curlVec a ν q v) i

/-- **Appendix A**: under `D(q) ≠ 0`, `IsPfaffianChetaevOrthogonal a q v ν` is
equivalent to `∑ r, β^(ν)_r D_r(κ + i) = β^(ν)_{κ + i} D` for every `i : Fin (n - κ)`. -/
theorem pfaffian_chetaev_orth_iff_bordered_sum_eq
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) :
    IsPfaffianChetaevOrthogonal a q v ν ↔
      ∀ i : Fin (n - κ),
        ∑ r : Fin κ,
            curlVec a ν q v (Fin.castLE hκ r) *
              (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) =
          curlVec a ν q v (indIdx hκ i) * (constraintMatrix a q).leadMinor hκ := by
  rw [pfaffian_chetaev_orth_iff_bordered_minors_zero a hκ q v ν hD]
  refine forall_congr' fun i ↦ ?_
  rw [bordered_minor_eq_sub_sum_replaceOneMinor, sub_eq_zero, eq_comm]

/-- **Appendix A, Remark 4 (repaired row-replacement Cramer multiplier formula)**: when `D(q) ≠ 0`
and `IsPfaffianChetaevOrthogonal a q v ν` holds, the unique multiplier `ρ : Fin κ → ℝ` solving
`β^(ν)_k = ∑ μ, ρ_μ a_{μ, k}(q)` for all `k` is given by replacing the `μ`-th **row** of the
leading `κ × κ` constraint block with `r ↦ β^(ν)_r` (`Matrix.cramerRowMultiplier`). -/
theorem remark4_cramer_multipliers
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (horth : IsPfaffianChetaevOrthogonal a q v ν) :
    (∀ k : Fin n,
        curlVec a ν q v k =
          ∑ μ : Fin κ,
            (constraintMatrix a q).cramerRowMultiplier hκ (curlVec a ν q v) μ * a μ q k) ∧
      ∀ ρ : Fin κ → ℝ,
        (∀ k : Fin n, curlVec a ν q v k = ∑ μ : Fin κ, ρ μ * a μ q k) →
          ρ = (constraintMatrix a q).cramerRowMultiplier hκ (curlVec a ν q v) := by
  let M := constraintMatrix a q
  let β := curlVec a ν q v
  have hbord := (pfaffian_chetaev_orth_iff_bordered_minors_zero a hκ q v ν hD).mp horth
  have hsol : Mᵀ *ᵥ M.cramerRowMultiplier hκ β = β := by
    ext k
    rw [mulVec, dotProduct]
    by_cases hk : k.1 < κ
    · let r : Fin κ := ⟨k.1, hk⟩
      have hkr : k = Fin.castLE hκ r := Fin.ext rfl
      rw [hkr]
      calc ∑ μ : Fin κ, Mᵀ (Fin.castLE hκ r) μ * M.cramerRowMultiplier hκ β μ
          = ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r) :=
              Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
        _ = β (Fin.castLE hκ r) := M.sum_cramerRowMultiplier_castLE hκ β hD r
    · obtain ⟨ρ₀, hρ₀⟩ := (M.mulVec_transpose_eq_iff_borderedMatrix_det_eq_zero hκ β hD).mpr hbord
      have hA_eq :
          (M.submatrix id (Fin.castLE hκ))ᵀ *ᵥ (ρ₀ - M.cramerRowMultiplier hκ β) = 0 := by
        ext r
        rw [Pi.zero_apply, Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
        have h1 := congrFun hρ₀ (Fin.castLE hκ r)
        have h2 := M.sum_cramerRowMultiplier_castLE hκ β hD r
        rw [mulVec, dotProduct] at h1 ⊢
        rw [mulVec, dotProduct]
        calc ∑ μ : Fin κ, (M.submatrix id (Fin.castLE hκ))ᵀ r μ * ρ₀ μ
            = ∑ μ : Fin κ, Mᵀ (Fin.castLE hκ r) μ * ρ₀ μ := rfl
          _ = β (Fin.castLE hκ r) := h1
          _ = ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r) := h2.symm
          _ = ∑ μ : Fin κ,
                (M.submatrix id (Fin.castLE hκ))ᵀ r μ * M.cramerRowMultiplier hκ β μ :=
              Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
      have hdetAT : (M.submatrix id (Fin.castLE hκ))ᵀ.det ≠ 0 := by
        rwa [Matrix.det_transpose, ← pluckerSubmatrix_def, ← pluckerMinor_def,
          ← leadMinor_apply]
      have hunit : IsUnit (M.submatrix id (Fin.castLE hκ))ᵀ :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetAT)
      have hdiff0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
        (hA_eq.trans (Matrix.mulVec_zero _).symm)
      rw [← sub_eq_zero.mp hdiff0]
      exact congrFun hρ₀ k
  refine ⟨(mulVec_transpose_constraintMatrix_iff a q v ν _).mp hsol, fun ρ hρ ↦ ?_⟩
  have hρ_vec : Mᵀ *ᵥ ρ = β := (mulVec_transpose_constraintMatrix_iff a q v ν ρ).mpr hρ
  have hA_eq : (M.submatrix id (Fin.castLE hκ))ᵀ *ᵥ (ρ - M.cramerRowMultiplier hκ β) = 0 := by
    ext r
    rw [Pi.zero_apply, Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
    exact (congrFun hρ_vec (Fin.castLE hκ r)).trans (congrFun hsol (Fin.castLE hκ r)).symm
  have hdetAT : (M.submatrix id (Fin.castLE hκ))ᵀ.det ≠ 0 := by
    rwa [Matrix.det_transpose, ← pluckerSubmatrix_def, ← pluckerMinor_def, ← leadMinor_apply]
  have hunit : IsUnit (M.submatrix id (Fin.castLE hκ))ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetAT)
  exact sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (hA_eq.trans (Matrix.mulVec_zero _).symm))

/-- **Counterexample to the literal column-replacement statement in Appendix A, Remark 4**:
on `ℝ³` (`n = 3, κ = 2`), the smooth Pfaffian system `a₀(q) = (1 + q₂, 2 + 2 q₂, 0)`,
`a₁(q) = (0, 1, 0)` at `q = 0`, `v = (0, 0, 1)` satisfies `D(0) = 1 ≠ 0`, `v ≠ 0`,
`IsAdmissibleVelocity a 0 v`, and `IsPfaffianChetaevOrthogonal a 0 v 0`, with unique multiplier
`ρ = (1, 0)`, whereas replacing column `0` of the leading `2 × 2` block `(a_{μ, s}(0))` with
`(β^(0)_0, β^(0)_1)^T = (1, 2)^T` yields `-3 ≠ 1`. -/
theorem remark4_column_replacement_counterexample :
    ∃ (a : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
      (q v : TauCeti.CoordinateSpace 3),
      (∀ (ν : Fin 2) (j : Fin 3), ContDiff ℝ ∞ (fun x ↦ a ν x j)) ∧
      (constraintMatrix a q).leadMinor (by decide : 2 ≤ 3) ≠ 0 ∧
      v ≠ 0 ∧
      IsAdmissibleVelocity a q v ∧
      IsPfaffianChetaevOrthogonal a q v 0 ∧
      (∃! ρ : Fin 2 → ℝ, ∀ k : Fin 3, curlVec a 0 q v k = ∑ μ : Fin 2, ρ μ * a μ q k) ∧
      ∀ ρ : Fin 2 → ℝ,
        (∀ k : Fin 3, curlVec a 0 q v k = ∑ μ : Fin 2, ρ μ * a μ q k) →
        (((constraintMatrix a q).submatrix id (Fin.castLE (by decide : 2 ≤ 3))).updateCol 0
            (fun μ ↦ curlVec a 0 q v (Fin.castLE (by decide : 2 ≤ 3) μ))).det /
          (constraintMatrix a q).leadMinor (by decide : 2 ≤ 3) ≠ ρ 0 := by
  let a : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3 := fun ν x ↦
    if ν = 0 then WithLp.toLp 2 ![1 + x 2, 2 + 2 * x 2, 0] else WithLp.toLp 2 ![0, 1, 0]
  let q : TauCeti.CoordinateSpace 3 := 0
  let v : TauCeti.CoordinateSpace 3 := WithLp.toLp 2 ![0, 0, 1]
  have h23 : 2 ≤ 3 := by decide
  have hsmooth : ∀ (ν : Fin 2) (j : Fin 3), ContDiff ℝ ∞ (fun x ↦ a ν x j) := by
    intro ν j
    have hp2 : ContDiff ℝ ∞ (fun x : TauCeti.CoordinateSpace 3 ↦ x 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff
    fin_cases ν <;> fin_cases j <;> dsimp [a]
    · exact contDiff_const.add hp2
    · exact contDiff_const.add (contDiff_const.mul hp2)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hD_val : (constraintMatrix a q).leadMinor h23 = 1 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
    simp [constraintMatrix_apply, a, q]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h2 : v 2 = 0 := by rw [hv0]; simp
    norm_num [v] at h2
  have hadm : IsAdmissibleVelocity a q v := by
    rw [isAdmissibleVelocity_iff]
    intro μ
    rw [linearConstraint_apply, Fin.sum_univ_three]
    fin_cases μ <;> simp [a, q, v]
  have hd02 : TauCeti.coordinateDeriv [(2 : Fin 3)] (fun z ↦ a 0 z 0) q = 1 := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hfd : HasFDerivAt (fun z : TauCeti.CoordinateSpace 3 ↦ 1 + z 2)
        (0 + PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
      (hasFDerivAt_const (1 : ℝ) q).add
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
    change fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ 1 + z 2) q
      (EuclideanSpace.single 2 1) = 1
    rw [hfd.fderiv]; simp
  have hd12 : TauCeti.coordinateDeriv [(2 : Fin 3)] (fun z ↦ a 0 z 1) q = 2 := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hfd : HasFDerivAt (fun z : TauCeti.CoordinateSpace 3 ↦ 2 + 2 * z 2)
        (0 + (2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
      (hasFDerivAt_const (2 : ℝ) q).add
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.const_mul 2)
    change fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ 2 + 2 * z 2) q
      (EuclideanSpace.single 2 1) = 2
    rw [hfd.fderiv]; simp
  have hd2_const : ∀ j : Fin 3, TauCeti.coordinateDeriv [j] (fun z ↦ a 0 z 2) q = 0 := fun j ↦ by
    change TauCeti.coordinateDeriv [j] (fun _ : TauCeti.CoordinateSpace 3 ↦ (0 : ℝ)) q = 0
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hasFDerivAt_const (0 : ℝ) q).fderiv]; rfl
  have hβ0 : curlVec a 0 q v 0 = 1 := by
    rw [curlVec_apply, Fin.sum_univ_three]
    simp [v, curlTensor_apply, hd02, hd2_const]
  have hβ1 : curlVec a 0 q v 1 = 2 := by
    rw [curlVec_apply, Fin.sum_univ_three]
    simp [v, curlTensor_apply, hd12, hd2_const]
  have hβ2 : curlVec a 0 q v 2 = 0 := by
    rw [curlVec_apply, Fin.sum_univ_three]
    simp [v, curlTensor_apply]
  have hsol10 :
      ∀ k : Fin 3, curlVec a 0 q v k = ∑ μ : Fin 2, (![1, 0] : Fin 2 → ℝ) μ * a μ q k := by
    intro k; rw [Fin.sum_univ_two]
    fin_cases k <;> dsimp
    · rw [hβ0]; simp [a, q]
    · rw [hβ1]; simp [a, q]
    · rw [hβ2]; simp [a, q]
  have horth : IsPfaffianChetaevOrthogonal a q v 0 :=
    (linear_main_problem_iff_curl_in_span a q v 0).mpr ⟨![1, 0], fun k ↦ by
      rw [← curlVec_apply]; exact hsol10 k⟩
  have huniq : ∀ ρ : Fin 2 → ℝ,
      (∀ k : Fin 3, curlVec a 0 q v k = ∑ μ : Fin 2, ρ μ * a μ q k) → ρ = ![1, 0] := by
    intro ρ hρ
    have h0 := hρ 0
    have h1 := hρ 1
    rw [Fin.sum_univ_two, hβ0] at h0
    rw [Fin.sum_univ_two, hβ1] at h1
    simp [a, q] at h0 h1
    ext μ; fin_cases μ <;> simp <;> linarith
  refine ⟨a, q, v, hsmooth, by rw [hD_val]; exact one_ne_zero, hv_ne, hadm, horth,
    ⟨![1, 0], hsol10, huniq⟩, fun ρ hρ ↦ ?_⟩
  have hρ_eq := huniq ρ hρ
  rw [hρ_eq, hD_val, Matrix.det_fin_two]
  have hl0 : Fin.castLE h23 0 = 0 := rfl
  have hl1 : Fin.castLE h23 1 = 1 := rfl
  simp only [Matrix.updateCol_apply, Matrix.submatrix_apply, id_eq, hl0, hl1, ite_true,
    (by decide : ¬((1 : Fin 2) = 0)), ite_false, constraintMatrix_apply, hβ0, hβ1]
  norm_num [a, q]

/-- **Appendix A**: expansion of the `i`-th bordered consistency defect as a
homogeneous linear form in the generalized velocities `v_s`. -/
theorem bordered_condition_velocity_polynomial
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) (i : Fin (n - κ)) :
    (∑ r : Fin κ,
        curlVec a ν q v (Fin.castLE hκ r) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i)) -
      curlVec a ν q v (indIdx hκ i) * (constraintMatrix a q).leadMinor hκ =
    ∑ s : Fin n, v s *
      ((∑ r : Fin κ,
          curlTensor a ν q (Fin.castLE hκ r) s *
            (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i)) -
        curlTensor a ν q (indIdx hκ i) s * (constraintMatrix a q).leadMinor hκ) := by
  simp_rw [curlVec_apply, Finset.sum_mul, mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  · exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Appendix A, Lemma 1**: if `M ∈ Mat_{κ × n}(ℝ)` (`1 ≤ κ`) annihilates
`v ∈ ℝⁿ` (`M v = 0`), then `∑_{h : Fin n} v_h D_{h, i₁, …, i_{κ-1}} = 0` for every index tuple
`tail : Fin κ → Fin n`. -/
theorem appendix_lemma1_minor_elimination {κ n : ℕ} [NeZero κ] (M : Matrix (Fin κ) (Fin n) ℝ)
    (v : TauCeti.CoordinateSpace n) (hv : M.mulVec v = 0) (tail : Fin κ → Fin n) :
    ∑ h : Fin n, v h * M.pluckerMinor (Function.update tail 0 h) = 0 :=
  M.sum_mul_pluckerMinor_eq_zero v hv tail

/-- **Appendix A, Lemma 1 (`\label{relv2}`, permutation form)**: for any permutation
`σ : Equiv.Perm (Fin n)` and `1 ≤ κ ≤ n`, re-indexing along `σ` drops the first `κ - 1`
repeated-column terms. -/
theorem appendix_lemma1_perm_form {κ n : ℕ} [NeZero κ] (M : Matrix (Fin κ) (Fin n) ℝ)
    (hκn : κ ≤ n) (v : TauCeti.CoordinateSpace n) (hv : M.mulVec v = 0)
    (σ : Equiv.Perm (Fin n)) :
    let tail : Fin κ → Fin n := fun r ↦
      if r = 0 then σ ⟨0, by have := NeZero.pos κ; omega⟩ else σ ⟨r.1 - 1, by omega⟩
    ∑ m : Fin (n - (κ - 1)),
      v (σ ⟨(κ - 1) + m.1, by omega⟩) *
        M.pluckerMinor (Function.update tail 0 (σ ⟨(κ - 1) + m.1, by omega⟩)) = 0 := by
  intro tail
  have hκ1 : 1 ≤ κ := NeZero.pos κ
  have hsum := M.sum_mul_pluckerMinor_eq_zero v hv tail
  rw [← Equiv.sum_comp σ fun h : Fin n ↦
    v h * M.pluckerMinor (Function.update tail 0 h)] at hsum
  have hsplit : (∑ k : Fin n, v (σ k) * M.pluckerMinor (Function.update tail 0 (σ k))) =
      (∑ r : Fin (κ - 1),
        v (σ ⟨r.1, by omega⟩) *
          M.pluckerMinor (Function.update tail 0 (σ ⟨r.1, by omega⟩))) +
      ∑ m : Fin (n - (κ - 1)),
        v (σ ⟨(κ - 1) + m.1, by omega⟩) *
          M.pluckerMinor (Function.update tail 0 (σ ⟨(κ - 1) + m.1, by omega⟩)) := by
    let e : Fin (κ - 1) ⊕ Fin (n - (κ - 1)) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl
  have hzero_head : (∑ r : Fin (κ - 1),
      v (σ ⟨r.1, by omega⟩) *
        M.pluckerMinor (Function.update tail 0 (σ ⟨r.1, by omega⟩))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    let s : Fin κ := ⟨r.1 + 1, by omega⟩
    have hs0 : (0 : Fin κ) ≠ s := fun h ↦ by have := congrArg Fin.val h; simp [s] at this
    rw [M.pluckerMinor_eq_zero_of_column_eq _ hs0
      (by simp [Function.update_self, tail, s]), mul_zero]
  rw [hsplit, hzero_head, zero_add] at hsum
  exact hsum

/-- **Appendix A, Lemma 1 (`κ = 1` specialization)**: for a single constraint (`κ = 1`),
`M.pluckerMinor (fun _ ↦ h) = M 0 h`, recovering `∑ h, M 0 h * v h = 0`. -/
theorem appendix_lemma1_k1_specialization {n : ℕ} (M : Matrix (Fin 1) (Fin n) ℝ)
    (v : TauCeti.CoordinateSpace n) (hv : M.mulVec v = 0) :
    ∑ h : Fin n, M 0 h * v h = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsum := M.sum_mul_pluckerMinor_eq_zero v hv (fun _ ↦ (0 : Fin (m + 1)))
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_one, mul_comm]; rfl

/-- **Appendix A, Example (`n = 4, κ = 3`)**: for `M ∈ Mat_{3 × 4}(ℝ)` annihilating `v ∈ ℝ⁴` and
fixed columns `{2, 3}`, `v₀ D_{0, 2, 3} + v₁ D_{1, 2, 3} = 0`. -/
theorem appendix_example_n4_k3 (M : Matrix (Fin 3) (Fin 4) ℝ)
    (v : TauCeti.CoordinateSpace 4) (hv : M.mulVec v = 0) :
    v 0 * M.pluckerMinor ![0, 2, 3] + v 1 * M.pluckerMinor ![1, 2, 3] = 0 := by
  have hsum := M.sum_mul_pluckerMinor_eq_zero v hv ![0, 2, 3]
  rw [Fin.sum_univ_four] at hsum
  have h0 : Function.update (![0, 2, 3] : Fin 3 → Fin 4) 0 0 = ![0, 2, 3] := by
    ext k; fin_cases k <;> rfl
  have h1 : Function.update (![0, 2, 3] : Fin 3 → Fin 4) 0 1 = ![1, 2, 3] := by
    ext k; fin_cases k <;> rfl
  have h2 : M.pluckerMinor (Function.update (![0, 2, 3] : Fin 3 → Fin 4) 0 2) = 0 :=
    M.pluckerMinor_eq_zero_of_column_eq _ (by decide : (0 : Fin 3) ≠ 1) rfl
  have h3 : M.pluckerMinor (Function.update (![0, 2, 3] : Fin 3 → Fin 4) 0 3) = 0 :=
    M.pluckerMinor_eq_zero_of_column_eq _ (by decide : (0 : Fin 3) ≠ 2) rfl
  rw [h0, h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero] at hsum
  exact hsum

/-- **Appendix A, Example (`κ = 2`, arbitrary `n`)**: for two linear constraints `M v = 0`,
`∑ j, v j * D_{j, i} = 0`. -/
theorem appendix_example_k2 {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (v : TauCeti.CoordinateSpace n) (hv : M.mulVec v = 0) (i : Fin n) :
    ∑ j : Fin n, v j * M.pluckerMinor ![j, i] = 0 := by
  have hupd : ∀ j : Fin n, Function.update (![i, i] : Fin 2 → Fin n) 0 j = ![j, i] := fun j ↦ by
    ext k; fin_cases k <;> rfl
  simpa only [hupd] using M.sum_mul_pluckerMinor_eq_zero v hv ![i, i]

end AppendixBorderedAndLemma

end Papers.arxiv_2602_03869
