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

public import Papers.arxiv_2602_03869.PfaffianReduction
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Chetaev Obstruction Tensor, Theorem 1, and Coordinate-Permutation Invariance

Formalization of Section 3 and the second half of Appendix A (dependent-velocity elimination Eq. 49
and the proof of Theorem 1) of Federico Talamucci, *"On the commutation of variation and
differentiation in nonholonomic Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **Chetaev obstruction tensor and Appendix A velocity elimination (Section 3 & Appendix A)**:
  `Papers.arxiv_2602_03869.chetaevObstruction`,
  `Papers.arxiv_2602_03869.obstruction_skew`,
  `Papers.arxiv_2602_03869.obstruction_diag`,
  `Papers.arxiv_2602_03869.leadMinor_mul_bordered_defect_eq`,
  `Papers.arxiv_2602_03869.bordered_defect_eq_sum_obstruction_mul_vel`,
  `Papers.arxiv_2602_03869.theorem1_chetaev_obstruction_iff`,
  `Papers.arxiv_2602_03869.theorem1_chetaev_obstruction_iff_lt`,
  `Papers.arxiv_2602_03869.theorem1_satisfiesMainProblem_iff`,
  `Papers.arxiv_2602_03869.independent_condition_count`,
  `Papers.arxiv_2602_03869.obstruction_term_count`.
- **Coordinate-permutation invariance (Section 3)**:
  `Papers.arxiv_2602_03869.permCoord`,
  `Papers.arxiv_2602_03869.permCovector`,
  `Papers.arxiv_2602_03869.leadMinor_constraintMatrix_perm`,
  `Papers.arxiv_2602_03869.obstruction_invariant_under_coord_perm`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 3 (`Theorem 1`):
    `chetaevObstruction`, `obstruction_skew`, `obstruction_diag`,
    `theorem1_chetaev_obstruction_iff`, `theorem1_chetaev_obstruction_iff_lt`,
    `theorem1_satisfiesMainProblem_iff`, `obstruction_invariant_under_coord_perm`,
    `independent_condition_count`, `obstruction_term_count`.
  - Appendix A (`\label{pair_dr}`–Eq. 49 at L1064):
    `leadMinor_mul_bordered_defect_eq`, `bordered_defect_eq_sum_obstruction_mul_vel`.

## Formalization Notes

None in Section 3; see `README.md#formalization-notes` for Section 3.1 (Example 1), Section
3.1.3 (Example 4), Section 5, and Appendix A (Remark 4).
-/

public section

namespace Papers.arxiv_2602_03869

open Finset Matrix

/-! ### Section 3 & Appendix A: Obstruction Tensor, Velocity Elimination, and Theorem 1 -/

section ObstructionAndMainTheorem

variable {κ n : ℕ}

private theorem sum_fin_prod_split (f : Fin κ → Fin κ → ℝ) :
    (∑ r : Fin κ, ∑ s : Fin κ, f r s) =
      (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, (f r s + f s r)) + ∑ r : Fin κ, f r r := by
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, f r s) = ∑ r : Fin κ, ∑ s : Fin κ,
      ((if r < s then f r s else 0) + (if r = s then f r s else 0) +
        (if s < r then f r s else 0)) from
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rcases lt_trichotomy r s with h | rfl | h
      · simp [h, h.ne, lt_asymm h]
      · simp
      · simp [h, h.ne', lt_asymm h]]
  simp only [Finset.sum_add_distrib]
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, if r < s then f r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, f r s from
    Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    show (∑ r : Fin κ, ∑ s : Fin κ, if r = s then f r s else 0) = ∑ r : Fin κ, f r r from
    Finset.sum_congr rfl fun r _ ↦ (Finset.sum_eq_single r
      (fun s _ hsr ↦ by simp [hsr.symm]) (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans (by simp),
    show (∑ r : Fin κ, ∑ s : Fin κ, if s < r then f r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, f s r from by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    add_right_comm, ← Finset.sum_add_distrib]

/-- Chetaev-consistency obstruction tensor `μ^(ν)_{i, j}(q)` for `ν : Fin κ` and
`i, j : Fin (n - κ)`. -/
noncomputable def chetaevObstruction
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ) (i j : Fin (n - κ)) : ℝ :=
  (∑ r : Fin κ, (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
      (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) -
    curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
      (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j))) -
    curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * (constraintMatrix a q).leadMinor hκ -
    ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
      curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
        (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)

/-- Definitional formula for `chetaevObstruction`. -/
theorem chetaevObstruction_def
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ) :
    chetaevObstruction a hκ q ν = fun i j ↦
      (∑ r : Fin κ, (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) -
        curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j))) -
        curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * (constraintMatrix a q).leadMinor hκ -
        ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by rfl

/-- Evaluation of `chetaevObstruction`. -/
@[simp, grind =]
theorem chetaevObstruction_apply
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ) (i j : Fin (n - κ)) :
    chetaevObstruction a hκ q ν i j =
      (∑ r : Fin κ, (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) -
        curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j))) -
        curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * (constraintMatrix a q).leadMinor hκ -
        ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by rfl

/-- Skew-symmetry of the obstruction matrix:
`μ^(ν)_{j, i}(q) = - μ^(ν)_{i, j}(q)`. -/
theorem obstruction_skew
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ) (i j : Fin (n - κ)) :
    chetaevObstruction a hκ q ν j i = -chetaevObstruction a hκ q ν i j := by
  simp only [chetaevObstruction_apply]
  rw [curlTensor_skew a ν q (indIdx hκ i) (indIdx hκ j),
    show (∑ r : Fin κ, (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
        (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j) -
      curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
        (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i))) =
      -∑ r : Fin κ, (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
        (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i) -
      curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
        (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ j)) from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
    show (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
        curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
          (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ j) (indIdx hκ i)) =
      -∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
        curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
          (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) from by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(constraintMatrix a q).replaceTwoMinor_swap_cols hκ (Finset.mem_Ioi.mp hs).ne]; ring]
  ring

/-- Diagonal vanishing of the obstruction matrix: `μ^(ν)_{i, i}(q) = 0`. -/
theorem obstruction_diag
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ) (i : Fin (n - κ)) :
    chetaevObstruction a hκ q ν i i = 0 := by
  simp only [chetaevObstruction_apply, sub_self, Finset.sum_const_zero, curlTensor_self, zero_mul]
  rw [Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s hs ↦ by
    rw [(constraintMatrix a q).replaceTwoMinor_self_col hκ (Finset.mem_Ioi.mp hs).ne, mul_zero]]
  ring

/-- **Appendix A algebraic elimination identity (`\label{pair_dr}`–Eq. 49)**: for any admissible
velocity `v` (`IsAdmissibleVelocity a q v`), multiplying the `i`-th bordered consistency defect
by `D(q)` eliminates all dependent velocities `v_1, …, v_κ` via Lemma 1 and Plücker's identity,
yielding `D(q) * ∑_{j = 1}^{n - κ} μ^(ν)_{i, j}(q) v_{κ + j}`. -/
theorem leadMinor_mul_bordered_defect_eq
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n)
    (hv : IsAdmissibleVelocity a q v) (ν : Fin κ) (i : Fin (n - κ)) :
    (constraintMatrix a q).leadMinor hκ *
        ((∑ r : Fin κ,
            curlVec a ν q v (Fin.castLE hκ r) *
              (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i)) -
          curlVec a ν q v (indIdx hκ i) * (constraintMatrix a q).leadMinor hκ) =
      (constraintMatrix a q).leadMinor hκ *
        ∑ j : Fin (n - κ), chetaevObstruction a hκ q ν i j * v (indIdx hκ j) := by
  let M := constraintMatrix a q
  let D := M.leadMinor hκ
  have hMv : M *ᵥ (v : Fin n → ℝ) = 0 := (isAdmissibleVelocity_iff_mulVec a q v).mp hv
  have helim : ∀ s : Fin κ, D * v (Fin.castLE hκ s) =
      -∑ j : Fin (n - κ), M.replaceOneMinor hκ s (indIdx hκ j) * v (indIdx hκ j) :=
    fun s ↦ M.leadMinor_mul_apply_castLE_eq_neg_sum hκ v hMv s
  have hβ : ∀ k : Fin n, curlVec a ν q v k =
      (∑ s : Fin κ, curlTensor a ν q k (Fin.castLE hκ s) * v (Fin.castLE hκ s)) +
        ∑ j : Fin (n - κ), curlTensor a ν q k (indIdx hκ j) * v (indIdx hκ j) :=
    fun k ↦ by rw [curlVec_apply, sum_fin_eq_sum_castLE_add_ind hκ]
  simp_rw [hβ, add_mul, Finset.sum_add_distrib]
  have hT1 : D * (∑ r : Fin κ,
        (∑ s : Fin κ,
            curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) * v (Fin.castLE hκ s)) *
          M.replaceOneMinor hκ r (indIdx hκ i)) =
      D * ∑ j : Fin (n - κ),
        (-∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)) * v (indIdx hκ j) := by
    rw [show D * (∑ r : Fin κ,
          (∑ s : Fin κ,
              curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) * v (Fin.castLE hκ s)) *
            M.replaceOneMinor hκ r (indIdx hκ i)) =
        ∑ r : Fin κ, ∑ s : Fin κ, ∑ j : Fin (n - κ),
          -(curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ r (indIdx hκ i) *
            M.replaceOneMinor hκ s (indIdx hκ j) * v (indIdx hκ j)) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show D * (curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            v (Fin.castLE hκ s) * M.replaceOneMinor hκ r (indIdx hκ i)) =
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ r (indIdx hκ i) * (D * v (Fin.castLE hκ s)) from by ring,
        helim s, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [show (∑ r : Fin κ, ∑ s : Fin κ, ∑ j : Fin (n - κ),
          -(curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ r (indIdx hκ i) *
            M.replaceOneMinor hκ s (indIdx hκ j) * v (indIdx hκ j))) =
        ∑ j : Fin (n - κ), v (indIdx hκ j) *
          (-∑ r : Fin κ, ∑ s : Fin κ,
            curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              M.replaceOneMinor hκ r (indIdx hκ i) * M.replaceOneMinor hκ s (indIdx hκ j)) from by
      rw [show (∑ r : Fin κ, ∑ s : Fin κ, ∑ j : Fin (n - κ),
            -(curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              M.replaceOneMinor hκ r (indIdx hκ i) *
              M.replaceOneMinor hκ s (indIdx hκ j) * v (indIdx hκ j))) =
          ∑ r : Fin κ, ∑ j : Fin (n - κ), ∑ s : Fin κ,
            -(curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              M.replaceOneMinor hκ r (indIdx hκ i) *
              M.replaceOneMinor hκ s (indIdx hκ j) * v (indIdx hκ j)) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin_prod_split]
    have hdiag : (∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ r) *
        M.replaceOneMinor hκ r (indIdx hκ i) * M.replaceOneMinor hκ r (indIdx hκ j)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [curlTensor_self, zero_mul, zero_mul]
    rw [hdiag, add_zero]
    have hpl : (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
        (curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ r (indIdx hκ i) * M.replaceOneMinor hκ s (indIdx hκ j) +
          curlTensor a ν q (Fin.castLE hκ s) (Fin.castLE hκ r) *
            M.replaceOneMinor hκ s (indIdx hκ i) * M.replaceOneMinor hκ r (indIdx hκ j))) =
        D * ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r ≠ s := (Finset.mem_Ioi.mp hs).ne
      rw [curlTensor_skew a ν q (Fin.castLE hκ r) (Fin.castLE hκ s),
        show curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ r (indIdx hκ i) * M.replaceOneMinor hκ s (indIdx hκ j) +
          -curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceOneMinor hκ s (indIdx hκ i) * M.replaceOneMinor hκ r (indIdx hκ j) =
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            (M.replaceOneMinor hκ r (indIdx hκ i) * M.replaceOneMinor hκ s (indIdx hκ j) -
              M.replaceOneMinor hκ s (indIdx hκ i) * M.replaceOneMinor hκ r (indIdx hκ j)) from by
          ring, M.plucker_replaceTwoMinor hκ hrs (indIdx hκ i) (indIdx hκ j)]
      ring
    rw [hpl]; ring
  have hT2 : (∑ r : Fin κ,
        (∑ j : Fin (n - κ),
            curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) * v (indIdx hκ j)) *
          M.replaceOneMinor hκ r (indIdx hκ i)) =
      ∑ j : Fin (n - κ),
        (∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
          M.replaceOneMinor hκ r (indIdx hκ i)) * v (indIdx hκ j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hT3 : D * ((∑ s : Fin κ,
          curlTensor a ν q (indIdx hκ i) (Fin.castLE hκ s) * v (Fin.castLE hκ s)) * D) =
      D * ∑ j : Fin (n - κ),
        (∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
          M.replaceOneMinor hκ r (indIdx hκ j)) * v (indIdx hκ j) := by
    rw [Finset.sum_mul, Finset.mul_sum, show (∑ r : Fin κ,
          D * (curlTensor a ν q (indIdx hκ i) (Fin.castLE hκ r) * v (Fin.castLE hκ r) * D)) =
        ∑ r : Fin κ, ∑ j : Fin (n - κ),
          D * (curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
            M.replaceOneMinor hκ r (indIdx hκ j) * v (indIdx hκ j)) from by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [curlTensor_skew a ν q (Fin.castLE hκ r) (indIdx hκ i),
        show D * (-curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
            v (Fin.castLE hκ r) * D) =
          D * (-curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
            (D * v (Fin.castLE hκ r))) from by ring,
        helim r, neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  change D * ((∑ r : Fin κ,
        (∑ s : Fin κ,
            curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) * v (Fin.castLE hκ s)) *
          M.replaceOneMinor hκ r (indIdx hκ i) +
      ∑ r : Fin κ,
        (∑ j : Fin (n - κ),
            curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) * v (indIdx hκ j)) *
          M.replaceOneMinor hκ r (indIdx hκ i)) -
      ((∑ s : Fin κ,
          curlTensor a ν q (indIdx hκ i) (Fin.castLE hκ s) * v (Fin.castLE hκ s)) * D +
        (∑ j : Fin (n - κ), curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * v (indIdx hκ j)) *
          D)) =
    D * ∑ j : Fin (n - κ), chetaevObstruction a hκ q ν i j * v (indIdx hκ j)
  rw [mul_sub, mul_add, mul_add, hT1, hT2, hT3, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chetaevObstruction_apply, Finset.sum_sub_distrib]
  change D * ((-∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
        curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
          M.replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)) * v (indIdx hκ j)) +
      D * ((∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
        M.replaceOneMinor hκ r (indIdx hκ i)) * v (indIdx hκ j)) -
      D * ((∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
        M.replaceOneMinor hκ r (indIdx hκ j)) * v (indIdx hκ j)) -
      D * (curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * v (indIdx hκ j) * D) =
    D * ((((∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ j) *
          M.replaceOneMinor hκ r (indIdx hκ i)) -
        ∑ r : Fin κ, curlTensor a ν q (Fin.castLE hκ r) (indIdx hκ i) *
          M.replaceOneMinor hκ r (indIdx hκ j)) -
        curlTensor a ν q (indIdx hκ i) (indIdx hκ j) * D -
        ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a ν q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            M.replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)) * v (indIdx hκ j))
  ring

/-- **Appendix A, Eq. (49) (L1064)**: when `D(q) ≠ 0` and `v` is kinematically admissible, the
`i`-th bordered consistency defect reduces strictly to the linear form
`∑_{j = 1}^{n - κ} μ^(ν)_{i, j}(q) v_{κ + j}` in the independent velocities. -/
theorem bordered_defect_eq_sum_obstruction_mul_vel
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q v : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (hv : IsAdmissibleVelocity a q v) (ν : Fin κ) (i : Fin (n - κ)) :
    (∑ r : Fin κ,
        curlVec a ν q v (Fin.castLE hκ r) *
          (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ i)) -
      curlVec a ν q v (indIdx hκ i) * (constraintMatrix a q).leadMinor hκ =
    ∑ j : Fin (n - κ), chetaevObstruction a hκ q ν i j * v (indIdx hκ j) :=
  mul_left_cancel₀ hD (leadMinor_mul_bordered_defect_eq a hκ q v hv ν i)

/-- **Theorem 1**: for linear homogeneous Pfaffian constraints `a₁, …, a_κ` on
`ℝⁿ` (`κ ≤ n`) with `D(q) ≠ 0`, Chetaev orthogonality holds for all admissible velocities `v` and
all `ν : Fin κ` if and only if `μ^(ν)_{i, j}(q) = 0` for all `ν` and `i, j : Fin (n - κ)`. -/
theorem theorem1_chetaev_obstruction_iff
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) :
    (∀ v : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q v →
      ∀ ν : Fin κ, IsPfaffianChetaevOrthogonal a q v ν) ↔
      ∀ (ν : Fin κ) (i j : Fin (n - κ)), chetaevObstruction a hκ q ν i j = 0 := by
  refine ⟨fun hOrth ν i j ↦ ?_, fun hμ v hv ν ↦ ?_⟩
  · obtain ⟨v, hv_adm, hv_ind⟩ := exists_isAdmissibleVelocity_of_leadMinor_ne_zero a hκ q hD
      (Pi.single j 1)
    have hbord := (pfaffian_chetaev_orth_iff_bordered_sum_eq a hκ q v ν hD).mp (hOrth v hv_adm ν) i
    have hdef := bordered_defect_eq_sum_obstruction_mul_vel a hκ q v hD hv_adm ν i
    rw [sub_eq_zero.mpr hbord] at hdef
    symm at hdef
    simp_rw [hv_ind] at hdef
    rwa [Finset.sum_eq_single j (fun β _ hβj ↦ by simp [hβj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, mul_one] at hdef
  · rw [pfaffian_chetaev_orth_iff_bordered_sum_eq a hκ q v ν hD]
    intro i
    rw [← sub_eq_zero, bordered_defect_eq_sum_obstruction_mul_vel a hκ q v hD hv ν i]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hμ ν i j, zero_mul]

/-- **Theorem 1 (upper-triangular form)**: under `D(q) ≠ 0`, Chetaev orthogonality for all
admissible velocities is equivalent to `μ^(ν)_{i, j}(q) = 0` for all `i < j`. -/
theorem theorem1_chetaev_obstruction_iff_lt
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) :
    (∀ v : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q v →
      ∀ ν : Fin κ, IsPfaffianChetaevOrthogonal a q v ν) ↔
      ∀ (ν : Fin κ) (i j : Fin (n - κ)), i < j → chetaevObstruction a hκ q ν i j = 0 := by
  rw [theorem1_chetaev_obstruction_iff a hκ q hD]
  refine ⟨fun h ν i j _ ↦ h ν i j, fun h ν i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h ν i j hij
  · exact obstruction_diag a hκ q ν i
  · rw [obstruction_skew, h ν j i hji, neg_zero]

/-- **Theorem 1 (variational trajectory form)**: for differentiable linear
homogeneous Pfaffian constraints `a₁, …, a_κ` (`κ ≤ n`) at a configuration `q₀` with `D(q₀) ≠ 0`
and time `t`, the variational Main Problem (`∑ᵢ 𝒟ᵢ g_ν δqᵢ = 0` whenever `δ^(c) g_μ = 0`) holds
along every kinematically admissible trajectory `(q, v)` passing through `q₀` at time `t`
(`q(t) = q₀`, `q'(t) = v(t)`, `g_μ(q₀, v(t)) = 0`) if and only if `μ^(ν)_{i, j}(q₀) = 0` for all
`ν` and `i, j : Fin (n - κ)`. -/
theorem theorem1_satisfiesMainProblem_iff
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q₀ : TauCeti.CoordinateSpace n) (t : ℝ)
    (ha : ∀ (ν : Fin κ) (j : Fin n), Differentiable ℝ (fun x ↦ a ν x j))
    (hD : (constraintMatrix a q₀).leadMinor hκ ≠ 0) :
    (∀ q v : ℝ → TauCeti.CoordinateSpace n,
      q t = q₀ → HasDerivAt q (v t) t → IsAdmissibleVelocity a q₀ (v t) →
        SatisfiesMainProblem (fun ν _ p ↦ linearConstraint a ν p.1 p.2) q v t) ↔
      ∀ (ν : Fin κ) (i j : Fin (n - κ)), chetaevObstruction a hκ q₀ ν i j = 0 := by
  rw [← theorem1_chetaev_obstruction_iff a hκ q₀ hD]
  refine ⟨fun hMain w hw ↦ ?_, fun hOrth q v hqt hq hv ↦ ?_⟩
  · let q : ℝ → TauCeti.CoordinateSpace n := fun s ↦ q₀ + (s - t) • w
    let v : ℝ → TauCeti.CoordinateSpace n := fun _ ↦ w
    have hqt : q t = q₀ := by simp [q]
    have hderiv : HasDerivAt q (v t) t := by
      have hd := (((hasDerivAt_id t).sub_const t).smul_const w).const_add q₀
      simpa [q, v] using hd
    have hmp := hMain q v hqt hderiv hw
    simpa [hqt, v] using (linear_main_problem_iff_pfaffian_chetaev_orth a q v t ha hderiv).mp hmp
  · rw [linear_main_problem_iff_pfaffian_chetaev_orth a q v t ha hq, hqt]
    exact hOrth (v t) hv

/-- Number of independent upper-triangular entries `1 ≤ i < j ≤ n - κ` for each constraint `ν`:
`2 N_c = m (m - 1)` where `m = n - κ`. -/
theorem independent_condition_count (m : ℕ) :
    2 * ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card = m * (m - 1) := by
  have hcard : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card =
      Nat.choose m 2 := by
    have hbij : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card =
        ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
        rcases hs with ⟨_, x, y, hxy, rfl⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  rw [hcard, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- Complexity count of individual `A · D` products in each obstruction entry `μ^(ν)_{i, j}`:
`2 (2κ + 1 + C(κ, 2)) = (κ + 1)(κ + 2)`, independent of `n`. -/
theorem obstruction_term_count (κ : ℕ) :
    2 * (2 * κ + 1 + Nat.choose κ 2) = (κ + 1) * (κ + 2) := by
  have hch : 2 * Nat.choose κ 2 = κ * (κ - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self κ).two_dvd
  cases κ with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel] at hch
    calc 2 * (2 * (k + 1) + 1 + Nat.choose (k + 1) 2)
        = 4 * (k + 1) + 2 + 2 * Nat.choose (k + 1) 2 := by ring
      _ = 4 * (k + 1) + 2 + (k + 1) * k := by rw [hch]
      _ = (k + 1 + 1) * (k + 1 + 2) := by ring

end ObstructionAndMainTheorem

/-! ### Section 3: Coordinate-Permutation Invariance -/

section PermutationInvariance

variable {κ n : ℕ}

/-- Coordinate permutation on `TauCeti.CoordinateSpace n` sending `q` to `j ↦ q (σ j)`. -/
def permCoord (σ : Equiv.Perm (Fin n)) (q : TauCeti.CoordinateSpace n) :
    TauCeti.CoordinateSpace n :=
  WithLp.toLp 2 (q ∘ σ)

/-- Definitional formula for `permCoord`. -/
theorem permCoord_def (σ : Equiv.Perm (Fin n)) (q : TauCeti.CoordinateSpace n) :
    permCoord σ q = WithLp.toLp 2 (q ∘ σ) := by rfl

/-- Coordinate evaluation of `permCoord`. -/
@[simp, grind =]
theorem permCoord_apply (σ : Equiv.Perm (Fin n)) (q : TauCeti.CoordinateSpace n) (j : Fin n) :
    permCoord σ q j = q (σ j) := by rfl

/-- Pullback/pushforward of Pfaffian covector fields under a coordinate permutation `σ`. -/
def permCovector (σ : Equiv.Perm (Fin n))
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace n :=
  permCoord σ (a ν (permCoord σ.symm q))

/-- Definitional formula for `permCovector`. -/
theorem permCovector_def (σ : Equiv.Perm (Fin n))
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) :
    permCovector σ a ν q = permCoord σ (a ν (permCoord σ.symm q)) := by rfl

/-- Coordinate evaluation of `permCovector`. -/
@[simp, grind =]
theorem permCovector_apply (σ : Equiv.Perm (Fin n))
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q : TauCeti.CoordinateSpace n) (j : Fin n) :
    permCovector σ a ν q j = a ν (permCoord σ.symm q) (σ j) := by rfl

private theorem permCoord_symm_apply (σ : Equiv.Perm (Fin n)) (q : TauCeti.CoordinateSpace n) :
    permCoord σ.symm (permCoord σ q) = q :=
  PiLp.ext fun j ↦ by simp [permCoord_apply]

private theorem permCoord_apply_symm (σ : Equiv.Perm (Fin n)) (q : TauCeti.CoordinateSpace n) :
    permCoord σ (permCoord σ.symm q) = q :=
  PiLp.ext fun j ↦ by simp [permCoord_apply]

private noncomputable def permCoordCLE (σ : Equiv.Perm (Fin n)) :
    TauCeti.CoordinateSpace n ≃L[ℝ] TauCeti.CoordinateSpace n :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := permCoord σ, invFun := permCoord σ.symm
      left_inv := permCoord_symm_apply σ, right_inv := permCoord_apply_symm σ
      map_add' := fun x y ↦ PiLp.ext fun j ↦ by simp [permCoord_apply]
      map_smul' := fun c x ↦ PiLp.ext fun j ↦ by simp [permCoord_apply]
      norm_map' := fun x ↦ by
        simp only [EuclideanSpace.norm_eq]; congr 1
        exact Equiv.sum_comp σ fun j ↦ ‖x j‖ ^ 2 }

private theorem permCoordCLE_symm_single (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permCoordCLE σ).symm (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single (σ j) (1 : ℝ) := by
  ext k
  change (EuclideanSpace.single j (1 : ℝ)) (σ.symm k) = (EuclideanSpace.single (σ j) (1 : ℝ)) k
  simp [PiLp.single_apply, Equiv.symm_apply_eq]

private theorem fderiv_comp_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (g : F → ℝ) (x : E) (v : E) :
    fderiv ℝ (fun z ↦ g (e z)) x v = fderiv ℝ g (e x) (e v) := by
  by_cases hg : DifferentiableAt ℝ g (e x)
  · change fderiv ℝ (g ∘ e) x v = (fderiv ℝ g (e x)).comp (e : E →L[ℝ] F) v
    rw [(hg.hasFDerivAt.comp x e.hasFDerivAt).fderiv]
  · have hge : ¬DifferentiableAt ℝ (fun z ↦ g (e z)) x := fun hdiff ↦ hg <| by
      have hdiff' : DifferentiableAt ℝ (fun z ↦ g (e z)) (e.symm (e x)) :=
        (e.symm_apply_apply x).symm ▸ hdiff
      simpa [Function.comp_def, e.apply_symm_apply] using hdiff'.comp (e x) e.symm.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hge, fderiv_zero_of_not_differentiableAt hg]; simp

/-- Leading minor of `constraintMatrix` in permuted coordinates equals the
`(σ ∘ Fin.castLE hκ)` minor in the original coordinates. -/
theorem leadMinor_constraintMatrix_perm
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (σ : Equiv.Perm (Fin n)) :
    (constraintMatrix (permCovector σ a) (permCoord σ q)).leadMinor hκ =
      (constraintMatrix a q).pluckerMinor (σ ∘ Fin.castLE hκ) := by
  simp_rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
  congr 1; ext ν r
  simp [constraintMatrix_apply, permCovector_apply, permCoord_symm_apply]

/-- Coordinate-permutation invariance of the vanishing of `μ^(ν)_{i, j}` whenever both the
original and permuted leading `κ × κ` minors are nonzero. -/
theorem obstruction_invariant_under_coord_perm
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (σ : Equiv.Perm (Fin n))
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (hDσ : (constraintMatrix (permCovector σ a) (permCoord σ q)).leadMinor hκ ≠ 0) :
    (∀ (ν : Fin κ) (i j : Fin (n - κ)),
        chetaevObstruction (permCovector σ a) hκ (permCoord σ q) ν i j = 0) ↔
      ∀ (ν : Fin κ) (i j : Fin (n - κ)), chetaevObstruction a hκ q ν i j = 0 := by
  rw [← theorem1_chetaev_obstruction_iff (permCovector σ a) hκ (permCoord σ q) hDσ,
    ← theorem1_chetaev_obstruction_iff a hκ q hD]
  have hadm : ∀ v : TauCeti.CoordinateSpace n,
      IsAdmissibleVelocity (permCovector σ a) (permCoord σ q) (permCoord σ v) ↔
        IsAdmissibleVelocity a q v := fun v ↦ by
    simp only [isAdmissibleVelocity_iff, linearConstraint_apply, permCovector_apply,
      permCoord_symm_apply, permCoord_apply]
    exact forall_congr' fun μ ↦ by rw [Equiv.sum_comp σ fun j ↦ a μ q j * v j]
  have hcurl : ∀ (ν : Fin κ) (i j : Fin n),
      curlTensor (permCovector σ a) ν (permCoord σ q) i j =
        curlTensor a ν q (σ i) (σ j) := fun ν i j ↦ by
    have hderiv : ∀ p m : Fin n,
        TauCeti.coordinateDeriv [m] (fun z ↦ a ν (permCoord σ.symm z) (σ p)) (permCoord σ q) =
          TauCeti.coordinateDeriv [σ m] (fun y ↦ a ν y (σ p)) q := fun p m ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
        TauCeti.coordinateDeriv_nil]
      change fderiv ℝ (fun z ↦ a ν ((permCoordCLE σ).symm z) (σ p)) (permCoord σ q)
          (EuclideanSpace.single m 1) = _
      rw [fderiv_comp_continuousLinearEquiv (permCoordCLE σ).symm
        (fun y ↦ a ν y (σ p)) (permCoord σ q) (EuclideanSpace.single m 1),
        show (permCoordCLE σ).symm (permCoord σ q) = q from permCoord_symm_apply σ q,
        permCoordCLE_symm_single]
    simp only [curlTensor_apply, permCovector_apply, hderiv]
  have horth : ∀ (v : TauCeti.CoordinateSpace n) (ν : Fin κ),
      IsPfaffianChetaevOrthogonal (permCovector σ a) (permCoord σ q) (permCoord σ v) ν ↔
        IsPfaffianChetaevOrthogonal a q v ν := fun v ν ↦ by
    simp only [isPfaffianChetaevOrthogonal_iff]
    refine ⟨fun h δq hδq ↦ ?_, fun h δq' hδq' ↦ ?_⟩
    · have h' := h (permCoord σ δq) ((hadm δq).mpr hδq)
      simp_rw [hcurl, permCoord_apply] at h'
      rw [Equiv.sum_comp σ (fun i ↦ ∑ x_1 : Fin n,
        curlTensor a ν q i (σ x_1) * v (σ x_1) * δq i)] at h'
      exact (h'.symm.trans (Finset.sum_congr rfl fun i _ ↦
        Equiv.sum_comp σ (fun j ↦ curlTensor a ν q i j * v j * δq i))).symm
    · have hδq : IsAdmissibleVelocity a q (permCoord σ.symm δq') := by
        rw [← hadm (permCoord σ.symm δq'), permCoord_apply_symm]; exact hδq'
      have h' := h (permCoord σ.symm δq') hδq
      simp_rw [hcurl, permCoord_apply]
      have hre :
          (∑ x : Fin n, ∑ x_1 : Fin n, curlTensor a ν q (σ x) (σ x_1) * v (σ x_1) * δq' x) =
          ∑ x : Fin n, ∑ x_1 : Fin n,
            curlTensor a ν q x x_1 * v x_1 * δq' (σ.symm x) := by
        rw [← Equiv.sum_comp σ (fun i ↦
          ∑ x_1 : Fin n, curlTensor a ν q i x_1 * v x_1 * δq' (σ.symm i))]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [Equiv.symm_apply_apply]
        exact Equiv.sum_comp σ (fun j ↦ curlTensor a ν q (σ x) j * v j * δq' x)
      exact hre.trans h'
  refine ⟨fun h v hv ν ↦ (horth v ν).mp (h (permCoord σ v) ((hadm v).mpr hv) ν),
    fun h v' hv' ν ↦ ?_⟩
  have hv : IsAdmissibleVelocity a q (permCoord σ.symm v') := by
    rw [← hadm (permCoord σ.symm v'), permCoord_apply_symm]; exact hv'
  have h1 := h (permCoord σ.symm v') hv ν
  rwa [← horth (permCoord σ.symm v') ν, permCoord_apply_symm] at h1

end PermutationInvariance

end Papers.arxiv_2602_03869
