module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2606_20304.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Convexity, First-Order Optimality, and Diagonal Equivalence of the Penalty Model

Convexity, differentiability, first-order optimality conditions, existence and uniqueness of the
minimizer, equivalence with diagonal-matrix minimization, weighted multi-pair conjugacy extensions,
and small-versus-large violation scaling for the general odd- and even-order penalized diagonal
Hessian conjugacy model (`arXiv:2606.20304`, Section 2).

## Main declarations

* `Papers.arxiv_2606_20304.hasDerivAt_abs_pow`, `Papers.arxiv_2606_20304.hasDerivAt_abs_pow_div`,
  `strictMono_abs_pow_deriv`, `monotone_abs_pow_deriv`,
  `strictConvexOn_abs_pow`, `convexOn_abs_pow`: differentiability,
  derivative monotonicity, and strict convexity of the scalar power penalty `t ↦ |t| ^ m` for
  `2 ≤ m`.
* `penaltyGrad`, `penaltyGrad_def`, `penaltyGrad_eq_raw`,
  `hasGradientAt_penaltyObj`, `strongConvexOn_penaltyObj`,
  `convexOn_penaltyObj`, `strictConvexOn_penaltyObj`: exact gradient,
  `(1 + prm.rho)`-strong convexity, and strict convexity of `Papers.arxiv_2606_20304.penaltyObj`.
* `Papers.arxiv_2606_20304.isMinOn_penaltyObj_iff_penaltyGrad_eq_zero`,
  `isMinOn_penaltyObj_iff_foc`, `existsUnique_isMinOn_penaltyObj`:
  first-order optimality characterization and existence and uniqueness of the global minimizer of
  `Papers.arxiv_2606_20304.penaltyObj`.
* `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_iff`,
  `Papers.arxiv_2606_20304.existsUnique_isDiag_isMinOn_matrixPenaltyObj`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_iff_foc`,
  `isMinOn_matrixPenaltyObj_diag_of_foc`: equivalence between vector minimization and
  minimization over diagonal matrices `{Q : Matrix ι ι ℝ | Q.IsDiag}`, together with existence,
  uniqueness, and the first-order optimality sufficiency condition.
* `Papers.arxiv_2606_20304.matConjugacy_pair_diagonal_eq_zero_iff`,
  `matConjugacy_pair_diagonal_eq_sum`, `multiPenaltyObj`,
  `multiPenaltyObj_def`, `multiPenaltyObj_singleton`,
  `multiMatrixPenaltyObj`, `multiMatrixPenaltyObj_def`,
  `Papers.arxiv_2606_20304.multiMatrixPenaltyObj_singleton`,
  `multiMatrixPenaltyObj_diagonal_eq`, `multiPenaltyGrad`,
  `Papers.arxiv_2606_20304.multiPenaltyGrad_def`, `Papers.arxiv_2606_20304.multiPenaltyGrad_eq_raw`,
  `multiPenaltyGrad_singleton`, `hasGradientAt_multiPenaltyObj`,
  `strongConvexOn_multiPenaltyObj`, `convexOn_multiPenaltyObj`,
  `Papers.arxiv_2606_20304.strictConvexOn_multiPenaltyObj`,
  `Papers.arxiv_2606_20304.isMinOn_multiPenaltyObj_iff_multiPenaltyGrad_eq_zero`,
  `Papers.arxiv_2606_20304.existsUnique_isMinOn_multiPenaltyObj`,
  `Papers.arxiv_2606_20304.isMinOn_multiMatrixPenaltyObj_diag_iff`,
  `existsUnique_isDiag_isMinOn_multiMatrixPenaltyObj`: strengthened multi-pair
  conjugacy equivalence, weighted multi-pair penalty model, diagonal equivalence, gradient,
  `(1 + prm.rho)`-strong convexity, unique diagonal minimizer, and singleton specialization.
* `small_violation_penalty_lt`, `large_violation_penalty_lt`,
  `penaltyObj_lt_of_small_violation`: monotone penalty-order comparison showing flatter
  response to small conjugacy violations (`0 < |γ| < 1`) and steeper response to large violations
  (`1 < |γ|`) as `p` increases.
* `finTwo_matrixPenaltyObj_unique_min_witness`: concrete non-degenerate `Fin 2`
  witness computing the unique optimal diagonal matrix `Matrix.diagonal ![9 / 4, 13 / 8]` and
  verifying both global optimality over diagonal matrices and uniqueness.

## Source correspondence

* `DMADFO.tex`, Section 2 (lines 495–502, 528–592, and 649–658):
  - Eq. (2.4) (lines 495–502) ->
    `Papers.arxiv_2606_20304.matConjugacy_pair_diagonal_eq_zero_iff`,
    `matConjugacy_pair_diagonal_eq_sum`, `multiPenaltyObj`,
    `multiMatrixPenaltyObj`, `multiMatrixPenaltyObj_diagonal_eq`,
    `hasGradientAt_multiPenaltyObj`, `strongConvexOn_multiPenaltyObj`,
    `Papers.arxiv_2606_20304.existsUnique_isDiag_isMinOn_multiMatrixPenaltyObj`,
    `Papers.arxiv_2606_20304.multiPenaltyObj_singleton`
  - `DMADFO.tex:545` (order `p` response to small vs. large conjugacy violations) ->
    `small_violation_penalty_lt`, `large_violation_penalty_lt`,
    `Papers.arxiv_2606_20304.penaltyObj_lt_of_small_violation`
  - `DMADFO.tex:548` (`x ↦ |x|^{2p+z}` convexity and derivative) ->
    `Papers.arxiv_2606_20304.hasDerivAt_abs_pow`, `Papers.arxiv_2606_20304.hasDerivAt_abs_pow_div`,
    `strictMono_abs_pow_deriv`, `monotone_abs_pow_deriv`,
    `Papers.arxiv_2606_20304.strictConvexOn_abs_pow`, `Papers.arxiv_2606_20304.convexOn_abs_pow`
  - Eq. (2.7) -> `Papers.arxiv_2606_20304.strongConvexOn_penaltyObj`,
    `convexOn_penaltyObj`, `existsUnique_isMinOn_penaltyObj`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_iff`,
    `Papers.arxiv_2606_20304.existsUnique_isDiag_isMinOn_matrixPenaltyObj`
  - Eq. (2.22) -> `penaltyGrad`, `hasGradientAt_penaltyObj`,
    `Papers.arxiv_2606_20304.isMinOn_penaltyObj_iff_penaltyGrad_eq_zero`,
    `Papers.arxiv_2606_20304.isMinOn_penaltyObj_iff_foc`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_iff_foc`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_of_foc`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20304

open PaperLib.Optimization.FirstOrder

/-! ### Scalar penalty power differentiability and strict convexity -/

section ScalarAbsPow

/-- Derivative of the scalar penalty power `x ↦ |x| ^ m` at every `t : ℝ` for `2 ≤ m`. -/
theorem hasDerivAt_abs_pow (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ m) ((m : ℝ) * |t| ^ (m - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hcomp := (hasDerivAt_pow m |t|).comp t (hasDerivAt_abs_neg ht)
    have hderiv : (m : ℝ) * |t| ^ (m - 1) * (-1) = (m : ℝ) * |t| ^ (m - 2) * t := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, pow_succ, abs_of_neg ht]
      ring
    simpa [Function.comp_def, hderiv] using hcomp
  · have hm0 : m ≠ 0 := by omega
    have hm1 : m - 1 ≠ 0 := by omega
    have h0 : HasDerivAt (fun x : ℝ ↦ |x| ^ m) 0 0 := by
      rw [hasDerivAt_iff_tendsto]
      have hnormEq :
          (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖|x'| ^ m - |0| ^ m - (x' - 0) • (0 : ℝ)‖) =
            fun x' : ℝ ↦ |x'| ^ (m - 1) := by
        ext x'
        rw [sub_zero, abs_zero, zero_pow hm0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_pow, abs_abs]
        by_cases hx : x' = 0
        · subst hx
          simp [zero_pow hm0, zero_pow hm1]
        · have hm1' : m = (m - 1) + 1 := by omega
          nth_rw 1 [hm1']
          rw [pow_succ', inv_mul_cancel_left₀ (abs_ne_zero.mpr hx)]
      rw [hnormEq]
      have hcont : Continuous fun x : ℝ ↦ |x| ^ (m - 1) := continuous_abs.pow (m - 1)
      simpa [zero_pow hm1] using hcont.tendsto 0
    simpa using h0
  · have hcomp := (hasDerivAt_pow m |t|).comp t (hasDerivAt_abs_pos ht)
    have hderiv : (m : ℝ) * |t| ^ (m - 1) * 1 = (m : ℝ) * |t| ^ (m - 2) * t := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, pow_succ, abs_of_pos ht]
      ring
    simpa [Function.comp_def, hderiv] using hcomp

/-- Derivative of the normalized scalar penalty power `x ↦ |x| ^ m / m` at every `t : ℝ` for
`2 ≤ m`. -/
theorem hasDerivAt_abs_pow_div (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ m / (m : ℝ)) (|t| ^ (m - 2) * t) t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (hasDerivAt_abs_pow m hm t).const_smul ((m : ℝ)⁻¹)
  have hfun : ((m : ℝ)⁻¹ • fun x : ℝ ↦ |x| ^ m) = fun x : ℝ ↦ |x| ^ m / (m : ℝ) := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hder :
      (m : ℝ)⁻¹ • ContinuousLinearMap.toSpanSingleton ℝ ((m : ℝ) * |t| ^ (m - 2) * t) =
        ContinuousLinearMap.toSpanSingleton ℝ (|t| ^ (m - 2) * t) := by
    ext
    simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp
  rwa [hfun, hder] at h

/-- Strict monotonicity of the normalized derivative `t ↦ |t| ^ (m - 2) * t` for `2 ≤ m`. -/
theorem strictMono_abs_pow_deriv (m : ℕ) (hm : 2 ≤ m) :
    StrictMono (fun t : ℝ ↦ |t| ^ (m - 2) * t) := by
  intro x y hxy
  dsimp only
  have hm1 : (m - 2) + 1 = m - 1 := by omega
  have hm1_ne : m - 1 ≠ 0 := by omega
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 < y := hx.trans_lt hxy
    rw [abs_of_nonneg hx, abs_of_pos hy, ← pow_succ, ← pow_succ, hm1]
    exact pow_lt_pow_left₀ hxy hx hm1_ne
  · rcases le_or_gt 0 y with hy | hy
    · have hl : |x| ^ (m - 2) * x < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr hx.ne) _) hx
      have hr : 0 ≤ |y| ^ (m - 2) * y := mul_nonneg (pow_nonneg (abs_nonneg y) _) hy
      exact hl.trans_le hr
    · have hyx : |y| < |x| := by
        rw [abs_of_neg hy, abs_of_neg hx]
        linarith
      have hpow : |y| ^ (m - 1) < |x| ^ (m - 1) :=
        pow_lt_pow_left₀ hyx (abs_nonneg y) hm1_ne
      have hl : |x| ^ (m - 2) * x = -(|x| ^ (m - 1)) := by
        rw [← hm1, pow_succ, abs_of_neg hx]
        ring
      have hr : |y| ^ (m - 2) * y = -(|y| ^ (m - 1)) := by
        rw [← hm1, pow_succ, abs_of_neg hy]
        ring
      rw [hl, hr]
      linarith

/-- Monotonicity of the normalized derivative `t ↦ |t| ^ (m - 2) * t` for `2 ≤ m`. -/
theorem monotone_abs_pow_deriv (m : ℕ) (hm : 2 ≤ m) :
    Monotone (fun t : ℝ ↦ |t| ^ (m - 2) * t) :=
  (strictMono_abs_pow_deriv m hm).monotone

/-- Strict convexity of `t ↦ |t| ^ m` on `ℝ` for `2 ≤ m`. -/
theorem strictConvexOn_abs_pow (m : ℕ) (hm : 2 ≤ m) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ m) := by
  refine (strictConvexOn_iff_strictMono_deriv (hasDerivAt_abs_pow m hm)).mpr ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa only [mul_assoc] using (strictMono_abs_pow_deriv m hm).const_mul hm_pos

/-- Convexity of `t ↦ |t| ^ m` on `ℝ` for `2 ≤ m`. -/
theorem convexOn_abs_pow (m : ℕ) (hm : 2 ≤ m) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ m) :=
  (strictConvexOn_abs_pow m hm).convexOn

end ScalarAbsPow

/-! ### Gradient and strong convexity of `penaltyObj` -/

section PenaltyGradientAndConvexity

variable {ι : Type*} [Fintype ι]

/-- Gradient of the penalized diagonal conjugacy objective `penaltyObj prm pCurr tau` at
`pNext`. -/
@[expose] noncomputable def penaltyGrad (prm : PenaltyParams)
    (pCurr tau pNext : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 + prm.rho) • (pNext - bVec prm.rho pCurr) +
    (prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau

/-- Definitional unfolding of `penaltyGrad`. -/
theorem penaltyGrad_def (prm : PenaltyParams) (pCurr tau pNext : EuclideanSpace ℝ ι) :
    penaltyGrad prm pCurr tau pNext =
      (1 + prm.rho) • (pNext - bVec prm.rho pCurr) +
        (prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau :=
  rfl

omit [Fintype ι] in
private lemma one_add_rho_smul_sub_bVec {prm : PenaltyParams} (hrho : 1 + prm.rho ≠ 0)
    (pCurr pNext : EuclideanSpace ℝ ι) :
    (1 + prm.rho) • (pNext - bVec prm.rho pCurr) =
      (pNext - pCurr) + prm.rho • (pNext - invVec pCurr) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, invVec_apply]
  rw [mul_sub, one_add_rho_mul_bVec_apply hrho pCurr i, div_eq_mul_inv]
  ring

/-- Uncombined raw form of `penaltyGrad` matching the sum of gradients of the three terms of
`penaltyObj` whenever `1 + prm.rho ≠ 0`. -/
theorem penaltyGrad_eq_raw {prm : PenaltyParams} (hrho : 1 + prm.rho ≠ 0)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    penaltyGrad prm pCurr tau pNext =
      (pNext - pCurr) + prm.rho • (pNext - invVec pCurr) +
        (prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau := by
  rw [penaltyGrad_def, one_add_rho_smul_sub_bVec hrho]

private lemma hasFDerivAt_half_norm_sub_sq (c x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2)
      (innerSL ℝ (x - c)) x := by
  have hcomp := (hasFDerivAt_half_norm_sq (x - c)).comp x ((hasFDerivAt_id x).sub_const c)
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

private lemma hasFDerivAt_rho_half_norm_sub_invVec (rho : ℝ)
    (pCurr pNext : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ (rho / 2) * ‖x - invVec pCurr‖ ^ 2)
      (innerSL ℝ (rho • (pNext - invVec pCurr))) pNext := by
  have hraw := (hasFDerivAt_half_norm_sub_sq (invVec pCurr) pNext).const_smul rho
  have hfun : (rho • fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x - invVec pCurr‖ ^ 2) =
      fun x : EuclideanSpace ℝ ι ↦ (rho / 2) * ‖x - invVec pCurr‖ ^ 2 := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hder : rho • innerSL ℝ (pNext - invVec pCurr) =
      innerSL ℝ (rho • (pNext - invVec pCurr)) := by
    ext v
    simp
  rwa [hfun, hder] at hraw

private lemma hasFDerivAt_weighted_abs_pow_inner {prm : PenaltyParams} (h : prm.IsAdmissible)
    (coeff : ℝ) (tau pNext : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        (prm.mu / (prm.order : ℝ)) * (coeff * |⟪tau, x⟫_ℝ| ^ prm.order))
      (innerSL ℝ
        ((prm.mu * coeff * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau))
      pNext := by
  have hbase : HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦ |⟪tau, x⟫_ℝ| ^ prm.order / (prm.order : ℝ))
      ((|⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • innerSL ℝ tau) pNext :=
    (hasDerivAt_abs_pow_div prm.order (PenaltyParams.two_le_order h)
      ⟪tau, pNext⟫_ℝ).comp_hasFDerivAt pNext (innerSL ℝ tau).hasFDerivAt
  have hraw := hbase.const_smul (prm.mu * coeff)
  have hfun : ((prm.mu * coeff) • fun x : EuclideanSpace ℝ ι ↦
      |⟪tau, x⟫_ℝ| ^ prm.order / (prm.order : ℝ)) =
      fun x : EuclideanSpace ℝ ι ↦
        (prm.mu / (prm.order : ℝ)) * (coeff * |⟪tau, x⟫_ℝ| ^ prm.order) := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hder : (prm.mu * coeff) • ((|⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) •
      innerSL ℝ tau) =
      innerSL ℝ
        ((prm.mu * coeff * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
    ring
  rwa [hfun, hder] at hraw

private lemma abs_pow_deriv_mul_sub_nonneg {m : ℕ} (hm : 2 ≤ m) {coeff : ℝ} (hcoeff : 0 ≤ coeff)
    (a b : ℝ) :
    0 ≤ coeff * ((|b| ^ (m - 2) * b - |a| ^ (m - 2) * a) * (b - a)) := by
  have hmono : Monotone (fun t : ℝ ↦ |t| ^ (m - 2) * t) := monotone_abs_pow_deriv m hm
  have hterm : 0 ≤ (|b| ^ (m - 2) * b - |a| ^ (m - 2) * a) * (b - a) := by
    rcases le_total a b with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
  exact mul_nonneg hcoeff hterm

/-- For admissible penalty parameters, `penaltyObj prm pCurr tau` has gradient
`penaltyGrad prm pCurr tau pNext` at every `pNext`. -/
theorem hasGradientAt_penaltyObj {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    HasGradientAt (penaltyObj prm pCurr tau) (penaltyGrad prm pCurr tau pNext) pNext := by
  have h1 := hasFDerivAt_half_norm_sub_sq pCurr pNext
  have h2 := hasFDerivAt_rho_half_norm_sub_invVec prm.rho pCurr pNext
  have h3 := hasFDerivAt_weighted_abs_pow_inner h 1 tau pNext
  have hsum := (h1.add h2).add h3
  have hobj :
      (((fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x - pCurr‖ ^ 2) +
          (fun x : EuclideanSpace ℝ ι ↦ (prm.rho / 2) * ‖x - invVec pCurr‖ ^ 2)) +
          fun x : EuclideanSpace ℝ ι ↦
            (prm.mu / (prm.order : ℝ)) * (1 * |⟪tau, x⟫_ℝ| ^ prm.order)) =
      penaltyObj prm pCurr tau := by
    ext x
    simp only [Pi.add_apply, one_mul]
    exact (penaltyObj_def prm pCurr tau x).symm
  have hgrad : innerSL ℝ (pNext - pCurr) + innerSL ℝ (prm.rho • (pNext - invVec pCurr)) +
      innerSL ℝ
        ((prm.mu * 1 * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau) =
      innerSL ℝ (penaltyGrad prm pCurr tau pNext) := by
    rw [mul_one, penaltyGrad_eq_raw (PenaltyParams.one_add_rho_ne_zero h)]
    ext v
    simp
  rw [hobj, hgrad] at hsum
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- For admissible penalty parameters, `penaltyObj prm pCurr tau` is `(1 + prm.rho)`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_penaltyObj {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ (1 + prm.rho) (penaltyObj prm pCurr tau) := by
  refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_penaltyObj h pCurr tau z)).mpr ?_
  intro x _ y _
  let g : ℝ → ℝ := fun t ↦ |t| ^ (prm.order - 2) * t
  have hgrad_sub : penaltyGrad prm pCurr tau y - penaltyGrad prm pCurr tau x =
      (1 + prm.rho) • (y - x) + (prm.mu * (g ⟪tau, y⟫_ℝ - g ⟪tau, x⟫_ℝ)) • tau := by
    rw [penaltyGrad_def, penaltyGrad_def]
    have hsub1 : (1 + prm.rho) • (y - bVec prm.rho pCurr) -
        (1 + prm.rho) • (x - bVec prm.rho pCurr) = (1 + prm.rho) • (y - x) := by
      rw [← smul_sub]
      congr 1
      abel
    have hsub2 : (prm.mu * g ⟪tau, y⟫_ℝ) • tau - (prm.mu * g ⟪tau, x⟫_ℝ) • tau =
        (prm.mu * (g ⟪tau, y⟫_ℝ - g ⟪tau, x⟫_ℝ)) • tau := by
      rw [← sub_smul, mul_sub]
    simp_rw [mul_assoc]
    calc
      ((1 + prm.rho) • (y - bVec prm.rho pCurr) + (prm.mu * g ⟪tau, y⟫_ℝ) • tau) -
          ((1 + prm.rho) • (x - bVec prm.rho pCurr) + (prm.mu * g ⟪tau, x⟫_ℝ) • tau)
        = ((1 + prm.rho) • (y - bVec prm.rho pCurr) -
            (1 + prm.rho) • (x - bVec prm.rho pCurr)) +
          ((prm.mu * g ⟪tau, y⟫_ℝ) • tau - (prm.mu * g ⟪tau, x⟫_ℝ) • tau) := by abel
      _ = (1 + prm.rho) • (y - x) + (prm.mu * (g ⟪tau, y⟫_ℝ - g ⟪tau, x⟫_ℝ)) • tau := by
        rw [hsub1, hsub2]
  have hinner : ⟪penaltyGrad prm pCurr tau y - penaltyGrad prm pCurr tau x, y - x⟫_ℝ =
      (1 + prm.rho) * ‖y - x‖ ^ 2 +
        prm.mu * ((g ⟪tau, y⟫_ℝ - g ⟪tau, x⟫_ℝ) * (⟪tau, y⟫_ℝ - ⟪tau, x⟫_ℝ)) := by
    rw [hgrad_sub, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      real_inner_self_eq_norm_sq, inner_sub_right]
    ring
  have hnonneg : 0 ≤ prm.mu * ((g ⟪tau, y⟫_ℝ - g ⟪tau, x⟫_ℝ) * (⟪tau, y⟫_ℝ - ⟪tau, x⟫_ℝ)) :=
    abs_pow_deriv_mul_sub_nonneg (PenaltyParams.two_le_order h) h.mu_pos.le ⟪tau, x⟫_ℝ ⟪tau, y⟫_ℝ
  linarith

/-- For admissible penalty parameters, `penaltyObj prm pCurr tau` is convex on `Set.univ`. -/
theorem convexOn_penaltyObj {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (penaltyObj prm pCurr tau) :=
  strongConvexOn_zero.mp
    ((strongConvexOn_penaltyObj h pCurr tau).mono (PenaltyParams.one_add_rho_pos h).le)

/-- For admissible penalty parameters, `penaltyObj prm pCurr tau` is strictly convex on
`Set.univ`. -/
theorem strictConvexOn_penaltyObj {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    StrictConvexOn ℝ Set.univ (penaltyObj prm pCurr tau) :=
  (strongConvexOn_penaltyObj h pCurr tau).strictConvexOn (PenaltyParams.one_add_rho_pos h)

end PenaltyGradientAndConvexity

/-! ### First-order optimality and unique diagonal matrix minimizer -/

section OptimalityAndMatrixEquivalence

variable {ι : Type*} [Fintype ι]

/-- Global optimality on `Set.univ` of `penaltyObj prm pCurr tau` is equivalent to vanishing of
`penaltyGrad`. -/
theorem isMinOn_penaltyObj_iff_penaltyGrad_eq_zero {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj prm pCurr tau) Set.univ pNext ↔ penaltyGrad prm pCurr tau pNext = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_penaltyObj h pCurr tau)
    (hasGradientAt_penaltyObj h pCurr tau) pNext

/-- Global optimality on `Set.univ` of `penaltyObj prm pCurr tau` is equivalent to the
first-order optimality system. -/
theorem isMinOn_penaltyObj_iff_foc {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj prm pCurr tau) Set.univ pNext ↔
      pNext +
          ((prm.mu / (1 + prm.rho)) * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) •
            tau =
        bVec prm.rho pCurr := by
  rw [isMinOn_penaltyObj_iff_penaltyGrad_eq_zero h, penaltyGrad_def]
  have hrho : 1 + prm.rho ≠ 0 := PenaltyParams.one_add_rho_ne_zero h
  constructor
  · intro hgrad
    have hsmul : (1 + prm.rho)⁻¹ •
        ((1 + prm.rho) • (pNext - bVec prm.rho pCurr) +
          (prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) • tau) = 0 := by
      rw [hgrad, smul_zero]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hrho, one_smul, smul_smul] at hsmul
    have hcoeff : (1 + prm.rho)⁻¹ *
        (prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) =
        (prm.mu / (1 + prm.rho)) * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ := by
      ring
    rw [hcoeff] at hsmul
    exact sub_eq_zero.mp (by rw [← hsmul]; abel)
  · intro hfoc
    have hsub : pNext - bVec prm.rho pCurr =
        -(((prm.mu / (1 + prm.rho)) * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) •
          tau) := by
      rw [← hfoc]
      abel
    rw [hsub, smul_neg, smul_smul]
    have hcoeff : (1 + prm.rho) *
        ((prm.mu / (1 + prm.rho)) * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ) =
        prm.mu * |⟪tau, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tau, pNext⟫_ℝ := by
      field_simp
    rw [hcoeff, neg_add_cancel]

/-- For admissible penalty parameters, `penaltyObj prm pCurr tau` admits a unique global
minimizer on `EuclideanSpace ℝ ι`. -/
theorem existsUnique_isMinOn_penaltyObj {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    ∃! pStar : EuclideanSpace ℝ ι, IsMinOn (penaltyObj prm pCurr tau) Set.univ pStar :=
  existsUnique_isMinOn_of_strongConvexOn (PenaltyParams.one_add_rho_pos h)
    (strongConvexOn_penaltyObj h pCurr tau)

/-- When `pCurr` has nonzero entries, a diagonal matrix `Matrix.diagonal (fun i ↦ pNext i)`
globally minimizes `matrixPenaltyObj prm pCurr dPrev dCurr` over all diagonal matrices
`{Q : Matrix ι ι ℝ | Q.IsDiag}` if and only if `pNext` globally minimizes
`penaltyObj prm pCurr (hadamardProd dPrev dCurr)` on `Set.univ`. -/
theorem isMinOn_matrixPenaltyObj_diag_iff [DecidableEq ι] (prm : PenaltyParams)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr pNext : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
        (Matrix.diagonal (fun i ↦ pNext i)) ↔
      IsMinOn (penaltyObj prm pCurr (hadamardProd dPrev dCurr)) Set.univ pNext := by
  constructor
  · intro hmin q _
    have hq :
        matrixPenaltyObj prm pCurr dPrev dCurr (Matrix.diagonal (fun i ↦ pNext i)) ≤
          matrixPenaltyObj prm pCurr dPrev dCurr (Matrix.diagonal (fun i ↦ q i)) :=
      hmin (Matrix.isDiag_diagonal (fun i ↦ q i))
    change penaltyObj prm pCurr (hadamardProd dPrev dCurr) pNext ≤
      penaltyObj prm pCurr (hadamardProd dPrev dCurr) q
    rwa [matrixPenaltyObj_diagonal_eq prm hp, matrixPenaltyObj_diagonal_eq prm hp] at hq
  · intro hmin Q hQ
    let q : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.diag Q)
    have hQ_eq : Matrix.diagonal (fun i ↦ q i) = Q := hQ.diagonal_diag
    change matrixPenaltyObj prm pCurr dPrev dCurr (Matrix.diagonal (fun i ↦ pNext i)) ≤
      matrixPenaltyObj prm pCurr dPrev dCurr Q
    rw [← hQ_eq, matrixPenaltyObj_diagonal_eq prm hp, matrixPenaltyObj_diagonal_eq prm hp]
    exact hmin (Set.mem_univ q)

/-- For admissible penalty parameters and `pCurr` with nonzero entries, `matrixPenaltyObj` admits
a unique minimizer among all diagonal matrices `{Q : Matrix ι ι ℝ | Q.IsDiag}`. -/
theorem existsUnique_isDiag_isMinOn_matrixPenaltyObj [DecidableEq ι] {prm : PenaltyParams}
    (h : prm.IsAdmissible) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) :
    ∃! P : Matrix ι ι ℝ, P.IsDiag ∧
      IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag} P := by
  obtain ⟨pStar, hpStar_min, hpStar_uniq⟩ :=
    existsUnique_isMinOn_penaltyObj h pCurr (hadamardProd dPrev dCurr)
  refine ⟨Matrix.diagonal (fun i ↦ pStar i),
    ⟨Matrix.isDiag_diagonal _, (isMinOn_matrixPenaltyObj_diag_iff prm hp dPrev dCurr pStar).mpr
      hpStar_min⟩,
    ?_⟩
  rintro Q ⟨hQ_diag, hQ_min⟩
  let q : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.diag Q)
  have hQ_eq : Matrix.diagonal (fun i ↦ q i) = Q := hQ_diag.diagonal_diag
  rw [← hQ_eq] at hQ_min
  have hq_min : IsMinOn (penaltyObj prm pCurr (hadamardProd dPrev dCurr)) Set.univ q :=
    (isMinOn_matrixPenaltyObj_diag_iff prm hp dPrev dCurr q).mp hQ_min
  have hq_eq : q = pStar := hpStar_uniq q hq_min
  rw [← hQ_eq, hq_eq]

/-- Equivalence between diagonal-matrix optimality of `matrixPenaltyObj` and the vector
first-order optimality system. -/
theorem isMinOn_matrixPenaltyObj_diag_iff_foc [DecidableEq ι] {prm : PenaltyParams}
    (h : prm.IsAdmissible) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr pNext : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
        (Matrix.diagonal (fun i ↦ pNext i)) ↔
      pNext +
          ((prm.mu / (1 + prm.rho)) *
            |⟪hadamardProd dPrev dCurr, pNext⟫_ℝ| ^ (prm.order - 2) *
            ⟪hadamardProd dPrev dCurr, pNext⟫_ℝ) • hadamardProd dPrev dCurr =
        bVec prm.rho pCurr :=
  (isMinOn_matrixPenaltyObj_diag_iff prm hp dPrev dCurr pNext).trans
    (isMinOn_penaltyObj_iff_foc h pCurr (hadamardProd dPrev dCurr) pNext)

/-- Sufficiency of the first-order optimality system for global optimality of
`Matrix.diagonal (fun i ↦ pNext i)` over all diagonal matrices `{Q : Matrix ι ι ℝ | Q.IsDiag}`. -/
theorem isMinOn_matrixPenaltyObj_diag_of_foc [DecidableEq ι] {prm : PenaltyParams}
    (h : prm.IsAdmissible) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr pNext : EuclideanSpace ℝ ι)
    (hfoc :
      pNext +
          ((prm.mu / (1 + prm.rho)) *
            |⟪hadamardProd dPrev dCurr, pNext⟫_ℝ| ^ (prm.order - 2) *
            ⟪hadamardProd dPrev dCurr, pNext⟫_ℝ) • hadamardProd dPrev dCurr =
        bVec prm.rho pCurr) :
    IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
      (Matrix.diagonal (fun i ↦ pNext i)) :=
  (isMinOn_matrixPenaltyObj_diag_iff_foc h hp dPrev dCurr pNext).mpr hfoc

end OptimalityAndMatrixEquivalence

/-! ### Strengthened multi-pair conjugacy and weighted multi-pair penalty model -/

section MultiPairConjugacy

variable {ι : Type*} [Fintype ι]

/-- Diagonal matrix conjugacy equivalence for arbitrary direction pairs `(d j, d l)`:
`matConjugacy (d j) (d l) (Matrix.diagonal (fun i ↦ pNext i)) = 0` if and only if
`conjugacyVal (d j) (d l) pNext = 0`. -/
theorem matConjugacy_pair_diagonal_eq_zero_iff [DecidableEq ι]
    (d : ℕ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) (j l : ℕ) :
    matConjugacy (d j) (d l) (Matrix.diagonal (fun i ↦ pNext i)) = 0 ↔
      conjugacyVal (d j) (d l) pNext = 0 := by
  rw [matConjugacy_diagonal_eq]

/-- Coordinate sum expansion of `matConjugacy (d j) (d l) (Matrix.diagonal (fun i ↦ pNext i))`
for arbitrary pairs `(j, l)`: `∑ i, hadamardProd (d j) (d l) i * pNext i`. -/
theorem matConjugacy_pair_diagonal_eq_sum [DecidableEq ι]
    (d : ℕ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) (j l : ℕ) :
    matConjugacy (d j) (d l) (Matrix.diagonal (fun i ↦ pNext i)) =
      ∑ i, hadamardProd (d j) (d l) i * pNext i := by
  rw [matConjugacy_diagonal_eq, conjugacyVal_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadamardProd_apply]

/-- Weighted multi-pair vectorized penalized conjugacy objective combining Frobenius least-change
and conditioning with a finite weighted sum of conjugacy penalties over `pairs : Finset κ`. -/
@[expose] noncomputable def multiPenaltyObj {κ : Type*} (prm : PenaltyParams) (pairs : Finset κ)
    (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖pNext - pCurr‖ ^ 2 + (prm.rho / 2) * ‖pNext - invVec pCurr‖ ^ 2 +
    (prm.mu / (prm.order : ℝ)) * ∑ c ∈ pairs, w c * |⟪tauFam c, pNext⟫_ℝ| ^ prm.order

/-- Definitional unfolding of `multiPenaltyObj`. -/
theorem multiPenaltyObj_def {κ : Type*} (prm : PenaltyParams) (pairs : Finset κ) (w : κ → ℝ)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) :
    multiPenaltyObj prm pairs w pCurr tauFam pNext =
      (1 / 2 : ℝ) * ‖pNext - pCurr‖ ^ 2 + (prm.rho / 2) * ‖pNext - invVec pCurr‖ ^ 2 +
        (prm.mu / (prm.order : ℝ)) * ∑ c ∈ pairs, w c * |⟪tauFam c, pNext⟫_ℝ| ^ prm.order :=
  rfl

/-- Singleton specialization (`pairs = {c₀}`, `w c₀ = 1`) recovering `penaltyObj`. -/
theorem multiPenaltyObj_singleton {κ : Type*} (prm : PenaltyParams) (c₀ : κ) {w : κ → ℝ}
    (hw : w c₀ = 1) (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) :
    multiPenaltyObj prm {c₀} w pCurr tauFam pNext = penaltyObj prm pCurr (tauFam c₀) pNext := by
  rw [multiPenaltyObj_def, penaltyObj_def, Finset.sum_singleton, hw, one_mul]

open scoped Matrix.Norms.Frobenius in
/-- Weighted multi-pair matrix penalized conjugacy objective over `pairs : Finset κ` for
direction-pair families `d₁, d₂ : κ → EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def multiMatrixPenaltyObj {κ : Type*} [DecidableEq ι] (prm : PenaltyParams)
    (pairs : Finset κ) (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 +
    (prm.rho / 2) * ‖P - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 +
    (prm.mu / (prm.order : ℝ)) *
      ∑ c ∈ pairs, w c * |matConjugacy (d₁ c) (d₂ c) P| ^ prm.order

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `multiMatrixPenaltyObj`. -/
theorem multiMatrixPenaltyObj_def {κ : Type*} [DecidableEq ι] (prm : PenaltyParams)
    (pairs : Finset κ) (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ P =
      (1 / 2 : ℝ) * ‖P - Matrix.diagonal (fun i ↦ pCurr i)‖ ^ 2 +
        (prm.rho / 2) * ‖P - (Matrix.diagonal (fun i ↦ pCurr i))⁻¹‖ ^ 2 +
        (prm.mu / (prm.order : ℝ)) *
          ∑ c ∈ pairs, w c * |matConjugacy (d₁ c) (d₂ c) P| ^ prm.order :=
  rfl

/-- Singleton specialization (`pairs = {c₀}`, `w c₀ = 1`) recovering `matrixPenaltyObj`. -/
theorem multiMatrixPenaltyObj_singleton {κ : Type*} [DecidableEq ι] (prm : PenaltyParams)
    (c₀ : κ) {w : κ → ℝ} (hw : w c₀ = 1) (pCurr : EuclideanSpace ℝ ι)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    multiMatrixPenaltyObj prm {c₀} w pCurr d₁ d₂ P =
      matrixPenaltyObj prm pCurr (d₁ c₀) (d₂ c₀) P := by
  rw [multiMatrixPenaltyObj_def, matrixPenaltyObj_def, Finset.sum_singleton, hw, one_mul]

/-- When every entry of `pCurr` is nonzero, evaluating `multiMatrixPenaltyObj` at a diagonal
matrix `Matrix.diagonal (fun i ↦ pNext i)` matches `multiPenaltyObj` at
`fun c ↦ hadamardProd (d₁ c) (d₂ c)`. -/
theorem multiMatrixPenaltyObj_diagonal_eq {κ : Type*} [DecidableEq ι] (prm : PenaltyParams)
    (pairs : Finset κ) (w : κ → ℝ) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) :
    multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ (Matrix.diagonal (fun i ↦ pNext i)) =
      multiPenaltyObj prm pairs w pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c)) pNext := by
  rw [multiMatrixPenaltyObj_def, multiPenaltyObj_def, ← phiFrob_def, phiFrob_eq_norm_sq,
    ← psiFrob_def, psiFrob_eq_norm_sq hp]
  congr 2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [matConjugacy_diagonal_eq, conjugacyVal_def]

/-- Gradient of the weighted multi-pair penalized conjugacy objective `multiPenaltyObj`. -/
@[expose] noncomputable def multiPenaltyGrad {κ : Type*} (prm : PenaltyParams) (pairs : Finset κ)
    (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 + prm.rho) • (pNext - bVec prm.rho pCurr) +
    ∑ c ∈ pairs,
      (prm.mu * w c * |⟪tauFam c, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tauFam c, pNext⟫_ℝ) •
        tauFam c

/-- Definitional unfolding of `multiPenaltyGrad`. -/
theorem multiPenaltyGrad_def {κ : Type*} (prm : PenaltyParams) (pairs : Finset κ) (w : κ → ℝ)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) :
    multiPenaltyGrad prm pairs w pCurr tauFam pNext =
      (1 + prm.rho) • (pNext - bVec prm.rho pCurr) +
        ∑ c ∈ pairs,
          (prm.mu * w c * |⟪tauFam c, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tauFam c, pNext⟫_ℝ) •
            tauFam c :=
  rfl

/-- Uncombined raw form of `multiPenaltyGrad` whenever `1 + prm.rho ≠ 0`. -/
theorem multiPenaltyGrad_eq_raw {κ : Type*} {prm : PenaltyParams} (hrho : 1 + prm.rho ≠ 0)
    (pairs : Finset κ) (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι)
    (tauFam : κ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) :
    multiPenaltyGrad prm pairs w pCurr tauFam pNext =
      (pNext - pCurr) + prm.rho • (pNext - invVec pCurr) +
        ∑ c ∈ pairs,
          (prm.mu * w c * |⟪tauFam c, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tauFam c, pNext⟫_ℝ) •
            tauFam c := by
  rw [multiPenaltyGrad_def, one_add_rho_smul_sub_bVec hrho]

/-- Singleton specialization (`pairs = {c₀}`, `w c₀ = 1`) recovering `penaltyGrad`. -/
theorem multiPenaltyGrad_singleton {κ : Type*} (prm : PenaltyParams) (c₀ : κ) {w : κ → ℝ}
    (hw : w c₀ = 1) (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) :
    multiPenaltyGrad prm {c₀} w pCurr tauFam pNext =
      penaltyGrad prm pCurr (tauFam c₀) pNext := by
  rw [multiPenaltyGrad_def, penaltyGrad_def, Finset.sum_singleton, hw, mul_one]

/-- For admissible penalty parameters, `multiPenaltyObj prm pairs w pCurr tauFam` has gradient
`multiPenaltyGrad prm pairs w pCurr tauFam pNext` at every `pNext`. -/
theorem hasGradientAt_multiPenaltyObj {κ : Type*} {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pairs : Finset κ) (w : κ → ℝ) (pCurr : EuclideanSpace ℝ ι)
    (tauFam : κ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) :
    HasGradientAt (multiPenaltyObj prm pairs w pCurr tauFam)
      (multiPenaltyGrad prm pairs w pCurr tauFam pNext) pNext := by
  have h1 := hasFDerivAt_half_norm_sub_sq pCurr pNext
  have h2 := hasFDerivAt_rho_half_norm_sub_invVec prm.rho pCurr pNext
  have hterm : ∀ c ∈ pairs, HasFDerivAt
      (fun x : EuclideanSpace ℝ ι ↦
        (prm.mu / (prm.order : ℝ)) * (w c * |⟪tauFam c, x⟫_ℝ| ^ prm.order))
      (innerSL ℝ
        ((prm.mu * w c * |⟪tauFam c, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tauFam c, pNext⟫_ℝ) •
          tauFam c))
      pNext := fun c _ ↦ hasFDerivAt_weighted_abs_pow_inner h (w c) (tauFam c) pNext
  have h3 := HasFDerivAt.fun_sum hterm
  have hsum := (h1.add h2).add h3
  have hobj :
      (((fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x - pCurr‖ ^ 2) +
          (fun x : EuclideanSpace ℝ ι ↦ (prm.rho / 2) * ‖x - invVec pCurr‖ ^ 2)) +
          fun x : EuclideanSpace ℝ ι ↦
            ∑ c ∈ pairs, (prm.mu / (prm.order : ℝ)) * (w c * |⟪tauFam c, x⟫_ℝ| ^ prm.order)) =
      multiPenaltyObj prm pairs w pCurr tauFam := by
    ext x
    simp only [Pi.add_apply]
    rw [multiPenaltyObj_def, Finset.mul_sum]
  have hgrad : innerSL ℝ (pNext - pCurr) + innerSL ℝ (prm.rho • (pNext - invVec pCurr)) +
      ∑ c ∈ pairs, innerSL ℝ
        ((prm.mu * w c * |⟪tauFam c, pNext⟫_ℝ| ^ (prm.order - 2) * ⟪tauFam c, pNext⟫_ℝ) •
          tauFam c) =
      innerSL ℝ (multiPenaltyGrad prm pairs w pCurr tauFam pNext) := by
    rw [multiPenaltyGrad_eq_raw (PenaltyParams.one_add_rho_ne_zero h)]
    ext v
    simp [sum_apply]
  rw [hobj, hgrad] at hsum
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- For admissible penalty parameters and nonnegative weights `0 ≤ w c`,
`multiPenaltyObj prm pairs w pCurr tauFam` is `(1 + prm.rho)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_multiPenaltyObj {κ : Type*} {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pairs : Finset κ) {w : κ → ℝ} (hw : ∀ c ∈ pairs, 0 ≤ w c)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ (1 + prm.rho) (multiPenaltyObj prm pairs w pCurr tauFam) := by
  refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_multiPenaltyObj h pairs w pCurr tauFam z)).mpr ?_
  intro x _ y _
  let g : ℝ → ℝ := fun t ↦ |t| ^ (prm.order - 2) * t
  have hgrad_sub : multiPenaltyGrad prm pairs w pCurr tauFam y -
      multiPenaltyGrad prm pairs w pCurr tauFam x =
      (1 + prm.rho) • (y - x) +
        ∑ c ∈ pairs, (prm.mu * w c * (g ⟪tauFam c, y⟫_ℝ - g ⟪tauFam c, x⟫_ℝ)) • tauFam c := by
    rw [multiPenaltyGrad_def, multiPenaltyGrad_def]
    have hsub1 : (1 + prm.rho) • (y - bVec prm.rho pCurr) -
        (1 + prm.rho) • (x - bVec prm.rho pCurr) = (1 + prm.rho) • (y - x) := by
      rw [← smul_sub]
      congr 1
      abel
    have hsub2 :
        (∑ c ∈ pairs, (prm.mu * w c * g ⟪tauFam c, y⟫_ℝ) • tauFam c) -
          (∑ c ∈ pairs, (prm.mu * w c * g ⟪tauFam c, x⟫_ℝ) • tauFam c) =
          ∑ c ∈ pairs,
            (prm.mu * w c * (g ⟪tauFam c, y⟫_ℝ - g ⟪tauFam c, x⟫_ℝ)) • tauFam c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← sub_smul, mul_sub]
    simp_rw [mul_assoc]
    calc
      ((1 + prm.rho) • (y - bVec prm.rho pCurr) +
          ∑ c ∈ pairs, (prm.mu * (w c * g ⟪tauFam c, y⟫_ℝ)) • tauFam c) -
        ((1 + prm.rho) • (x - bVec prm.rho pCurr) +
          ∑ c ∈ pairs, (prm.mu * (w c * g ⟪tauFam c, x⟫_ℝ)) • tauFam c)
        = ((1 + prm.rho) • (y - bVec prm.rho pCurr) -
            (1 + prm.rho) • (x - bVec prm.rho pCurr)) +
          ((∑ c ∈ pairs, (prm.mu * (w c * g ⟪tauFam c, y⟫_ℝ)) • tauFam c) -
            (∑ c ∈ pairs, (prm.mu * (w c * g ⟪tauFam c, x⟫_ℝ)) • tauFam c)) := by abel
      _ = (1 + prm.rho) • (y - x) +
          ∑ c ∈ pairs,
            (prm.mu * (w c * (g ⟪tauFam c, y⟫_ℝ - g ⟪tauFam c, x⟫_ℝ))) • tauFam c := by
        simp_rw [← mul_assoc]
        rw [hsub1, hsub2]
  have hinner :
      ⟪multiPenaltyGrad prm pairs w pCurr tauFam y -
          multiPenaltyGrad prm pairs w pCurr tauFam x, y - x⟫_ℝ =
        (1 + prm.rho) * ‖y - x‖ ^ 2 +
          ∑ c ∈ pairs,
            (prm.mu * w c) *
              ((g ⟪tauFam c, y⟫_ℝ - g ⟪tauFam c, x⟫_ℝ) * (⟪tauFam c, y⟫_ℝ - ⟪tauFam c, x⟫_ℝ)) := by
    rw [hgrad_sub, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [inner_smul_left, conj_trivial, inner_sub_right]
    ring
  have hnonneg :
      0 ≤ ∑ c ∈ pairs,
        (prm.mu * w c) *
          ((g ⟪tauFam c, y⟫_ℝ - g ⟪tauFam c, x⟫_ℝ) *
            (⟪tauFam c, y⟫_ℝ - ⟪tauFam c, x⟫_ℝ)) := by
    refine Finset.sum_nonneg fun c hc ↦ ?_
    exact abs_pow_deriv_mul_sub_nonneg (PenaltyParams.two_le_order h)
      (mul_nonneg h.mu_pos.le (hw c hc)) ⟪tauFam c, x⟫_ℝ ⟪tauFam c, y⟫_ℝ
  linarith

/-- For admissible penalty parameters and nonnegative weights `0 ≤ w c`,
`multiPenaltyObj prm pairs w pCurr tauFam` is convex on `Set.univ`. -/
theorem convexOn_multiPenaltyObj {κ : Type*} {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pairs : Finset κ) {w : κ → ℝ} (hw : ∀ c ∈ pairs, 0 ≤ w c)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (multiPenaltyObj prm pairs w pCurr tauFam) :=
  strongConvexOn_zero.mp
    ((strongConvexOn_multiPenaltyObj h pairs hw pCurr tauFam).mono
      (PenaltyParams.one_add_rho_pos h).le)

/-- For admissible penalty parameters and nonnegative weights `0 ≤ w c`,
`multiPenaltyObj prm pairs w pCurr tauFam` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_multiPenaltyObj {κ : Type*} {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pairs : Finset κ) {w : κ → ℝ} (hw : ∀ c ∈ pairs, 0 ≤ w c)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι) :
    StrictConvexOn ℝ Set.univ (multiPenaltyObj prm pairs w pCurr tauFam) :=
  (strongConvexOn_multiPenaltyObj h pairs hw pCurr tauFam).strictConvexOn
    (PenaltyParams.one_add_rho_pos h)

/-- Global optimality on `Set.univ` of `multiPenaltyObj prm pairs w pCurr tauFam` is equivalent to
vanishing of `multiPenaltyGrad`. -/
theorem isMinOn_multiPenaltyObj_iff_multiPenaltyGrad_eq_zero {κ : Type*} {prm : PenaltyParams}
    (h : prm.IsAdmissible) (pairs : Finset κ) {w : κ → ℝ} (hw : ∀ c ∈ pairs, 0 ≤ w c)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι)
    (pNext : EuclideanSpace ℝ ι) :
    IsMinOn (multiPenaltyObj prm pairs w pCurr tauFam) Set.univ pNext ↔
      multiPenaltyGrad prm pairs w pCurr tauFam pNext = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn
    (convexOn_multiPenaltyObj h pairs hw pCurr tauFam)
    (hasGradientAt_multiPenaltyObj h pairs w pCurr tauFam) pNext

/-- For admissible penalty parameters and nonnegative weights `0 ≤ w c`,
`multiPenaltyObj prm pairs w pCurr tauFam` admits a unique global minimizer on
`EuclideanSpace ℝ ι`. -/
theorem existsUnique_isMinOn_multiPenaltyObj {κ : Type*} {prm : PenaltyParams}
    (h : prm.IsAdmissible) (pairs : Finset κ) {w : κ → ℝ} (hw : ∀ c ∈ pairs, 0 ≤ w c)
    (pCurr : EuclideanSpace ℝ ι) (tauFam : κ → EuclideanSpace ℝ ι) :
    ∃! pStar : EuclideanSpace ℝ ι,
      IsMinOn (multiPenaltyObj prm pairs w pCurr tauFam) Set.univ pStar :=
  existsUnique_isMinOn_of_strongConvexOn (PenaltyParams.one_add_rho_pos h)
    (strongConvexOn_multiPenaltyObj h pairs hw pCurr tauFam)

/-- Equivalence between diagonal-matrix minimization of `multiMatrixPenaltyObj` over
`{Q : Matrix ι ι ℝ | Q.IsDiag}` and vector minimization of `multiPenaltyObj` on `Set.univ`. -/
theorem isMinOn_multiMatrixPenaltyObj_diag_iff {κ : Type*} [DecidableEq ι] (prm : PenaltyParams)
    (pairs : Finset κ) (w : κ → ℝ) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) (pNext : EuclideanSpace ℝ ι) :
    IsMinOn (multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂) {Q : Matrix ι ι ℝ | Q.IsDiag}
        (Matrix.diagonal (fun i ↦ pNext i)) ↔
      IsMinOn (multiPenaltyObj prm pairs w pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c)))
        Set.univ pNext := by
  constructor
  · intro hmin q _
    have hq :
        multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ (Matrix.diagonal (fun i ↦ pNext i)) ≤
          multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ (Matrix.diagonal (fun i ↦ q i)) :=
      hmin (Matrix.isDiag_diagonal (fun i ↦ q i))
    change multiPenaltyObj prm pairs w pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c)) pNext ≤
      multiPenaltyObj prm pairs w pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c)) q
    rwa [multiMatrixPenaltyObj_diagonal_eq prm pairs w hp,
      multiMatrixPenaltyObj_diagonal_eq prm pairs w hp] at hq
  · intro hmin Q hQ
    let q : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.diag Q)
    have hQ_eq : Matrix.diagonal (fun i ↦ q i) = Q := hQ.diagonal_diag
    change multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ (Matrix.diagonal (fun i ↦ pNext i)) ≤
      multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂ Q
    rw [← hQ_eq, multiMatrixPenaltyObj_diagonal_eq prm pairs w hp,
      multiMatrixPenaltyObj_diagonal_eq prm pairs w hp]
    exact hmin (Set.mem_univ q)

/-- For admissible penalty parameters, nonnegative weights `0 ≤ w c`, and `pCurr` with nonzero
entries, `multiMatrixPenaltyObj` admits a unique minimizer among all diagonal matrices
`{Q : Matrix ι ι ℝ | Q.IsDiag}`. -/
theorem existsUnique_isDiag_isMinOn_multiMatrixPenaltyObj {κ : Type*} [DecidableEq ι]
    {prm : PenaltyParams} (h : prm.IsAdmissible) (pairs : Finset κ) {w : κ → ℝ}
    (hw : ∀ c ∈ pairs, 0 ≤ w c) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (d₁ d₂ : κ → EuclideanSpace ℝ ι) :
    ∃! P : Matrix ι ι ℝ, P.IsDiag ∧
      IsMinOn (multiMatrixPenaltyObj prm pairs w pCurr d₁ d₂) {Q : Matrix ι ι ℝ | Q.IsDiag} P := by
  obtain ⟨pStar, hpStar_min, hpStar_uniq⟩ :=
    existsUnique_isMinOn_multiPenaltyObj h pairs hw pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c))
  refine ⟨Matrix.diagonal (fun i ↦ pStar i),
    ⟨Matrix.isDiag_diagonal _,
      (isMinOn_multiMatrixPenaltyObj_diag_iff prm pairs w hp d₁ d₂ pStar).mpr hpStar_min⟩,
    ?_⟩
  rintro Q ⟨hQ_diag, hQ_min⟩
  let q : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.diag Q)
  have hQ_eq : Matrix.diagonal (fun i ↦ q i) = Q := hQ_diag.diagonal_diag
  rw [← hQ_eq] at hQ_min
  have hq_min :
      IsMinOn (multiPenaltyObj prm pairs w pCurr (fun c ↦ hadamardProd (d₁ c) (d₂ c)))
        Set.univ q :=
    (isMinOn_multiMatrixPenaltyObj_diag_iff prm pairs w hp d₁ d₂ q).mp hQ_min
  have hq_eq : q = pStar := hpStar_uniq q hq_min
  rw [← hQ_eq, hq_eq]

end MultiPairConjugacy

/-! ### Penalty order response to small versus large conjugacy violations -/

section ViolationOrderResponse

/-- For penalty orders `1 ≤ p₁ < p₂` and `z : ℕ`, a small nonzero conjugacy violation
`0 < |γ| < 1` yields a strictly smaller power penalty `|γ| ^ (2 * p₂ + z) < |γ| ^ (2 * p₁ + z)`,
a strictly smaller normalized penalty
`|γ| ^ (2 * p₂ + z) / (2 * p₂ + z : ℝ) < |γ| ^ (2 * p₁ + z) / (2 * p₁ + z : ℝ)`, and a strictly
smaller gradient factor `|γ| ^ (2 * p₂ + z - 1) < |γ| ^ (2 * p₁ + z - 1)`. -/
theorem small_violation_penalty_lt {p₁ p₂ z : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ < p₂)
    {γ : ℝ} (hγ0 : 0 < |γ|) (hγ1 : |γ| < 1) :
    |γ| ^ (2 * p₂ + z) < |γ| ^ (2 * p₁ + z) ∧
      |γ| ^ (2 * p₂ + z) / (2 * p₂ + z : ℝ) < |γ| ^ (2 * p₁ + z) / (2 * p₁ + z : ℝ) ∧
      |γ| ^ (2 * p₂ + z - 1) < |γ| ^ (2 * p₁ + z - 1) := by
  have hord : 2 * p₁ + z < 2 * p₂ + z := by omega
  have hord1 : 2 * p₁ + z - 1 < 2 * p₂ + z - 1 := by omega
  have hpow : |γ| ^ (2 * p₂ + z) < |γ| ^ (2 * p₁ + z) :=
    pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 hord
  have hgrad : |γ| ^ (2 * p₂ + z - 1) < |γ| ^ (2 * p₁ + z - 1) :=
    pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 hord1
  have hden1 : (0 : ℝ) < (2 * p₁ + z : ℝ) := by
    have hp1_real : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have hz_real : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    linarith
  have hden2 : (2 * p₁ + z : ℝ) < (2 * p₂ + z : ℝ) := by
    have hp_real : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp
    linarith
  have hdiv :
      |γ| ^ (2 * p₂ + z) / (2 * p₂ + z : ℝ) < |γ| ^ (2 * p₁ + z) / (2 * p₁ + z : ℝ) := by
    calc
      |γ| ^ (2 * p₂ + z) / (2 * p₂ + z : ℝ)
          < |γ| ^ (2 * p₁ + z) / (2 * p₂ + z : ℝ) :=
        div_lt_div_of_pos_right hpow (hden1.trans hden2)
      _ ≤ |γ| ^ (2 * p₁ + z) / (2 * p₁ + z : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hγ0.le _) hden1 hden2.le
  exact ⟨hpow, hdiv, hgrad⟩

/-- For penalty orders `1 ≤ p₁ < p₂` and `z : ℕ`, a large conjugacy violation `1 < |γ|` yields
a strictly larger power penalty `|γ| ^ (2 * p₁ + z) < |γ| ^ (2 * p₂ + z)` and a strictly larger
gradient factor `|γ| ^ (2 * p₁ + z - 1) < |γ| ^ (2 * p₂ + z - 1)`. -/
theorem large_violation_penalty_lt {p₁ p₂ z : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ < p₂)
    {γ : ℝ} (hγ : 1 < |γ|) :
    |γ| ^ (2 * p₁ + z) < |γ| ^ (2 * p₂ + z) ∧
      |γ| ^ (2 * p₁ + z - 1) < |γ| ^ (2 * p₂ + z - 1) := by
  have h2 : 2 ≤ 2 * p₁ + z := by omega
  have hord : 2 * p₁ + z < 2 * p₂ + z := by omega
  have hord1 : 2 * p₁ + z - 1 < 2 * p₂ + z - 1 :=
    Nat.sub_lt_sub_right (Nat.le_trans (by decide) h2) hord
  exact ⟨pow_lt_pow_right₀ hγ hord, pow_lt_pow_right₀ hγ hord1⟩

/-- For fixed `rho`, `0 < mu`, `1 ≤ p₁ < p₂`, and `z`, a small nonzero conjugacy violation
`0 < |⟪tau, pNext⟫_ℝ| < 1` yields a strictly smaller `penaltyObj` value for order `2 * p₂ + z`
than for order `2 * p₁ + z`. -/
theorem penaltyObj_lt_of_small_violation {ι : Type*} [Fintype ι] {rho mu : ℝ} (hmu : 0 < mu)
    {p₁ p₂ z : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ < p₂) (pCurr tau pNext : EuclideanSpace ℝ ι)
    (hγ0 : 0 < |⟪tau, pNext⟫_ℝ|) (hγ1 : |⟪tau, pNext⟫_ℝ| < 1) :
    penaltyObj ⟨rho, mu, p₂, z⟩ pCurr tau pNext <
      penaltyObj ⟨rho, mu, p₁, z⟩ pCurr tau pNext := by
  rw [penaltyObj_def, penaltyObj_def, PenaltyParams.order_def, PenaltyParams.order_def]
  dsimp only
  have hdiv := (small_violation_penalty_lt (z := z) hp₁ hp hγ0 hγ1).2.1
  have hmul :
      mu * (|⟪tau, pNext⟫_ℝ| ^ (2 * p₂ + z) / (2 * p₂ + z : ℝ)) <
        mu * (|⟪tau, pNext⟫_ℝ| ^ (2 * p₁ + z) / (2 * p₁ + z : ℝ)) :=
    mul_lt_mul_of_pos_left hdiv hmu
  have hterm : ∀ m : ℕ,
      (mu / (m : ℝ)) * |⟪tau, pNext⟫_ℝ| ^ m = mu * (|⟪tau, pNext⟫_ℝ| ^ m / (m : ℝ)) := fun m ↦ by
    ring
  rw [hterm (2 * p₂ + z), hterm (2 * p₁ + z)]
  push_cast
  linarith

end ViolationOrderResponse

/-! ### Concrete non-degenerate `Fin 2` witness -/

section Witness

/-- Concrete non-degenerate `Fin 2` witness for the quadratic (`p = 1, z = 0`) diagonal
conjugacy model with `rho = 1 / 2`, `mu = 3 / 2`, `pCurr = ![2, 4]`, `dPrev = ![1, -1]`, and
`dCurr = ![2, 3]`: the diagonal matrix `P* = Matrix.diagonal ![9 / 4, 13 / 8]` satisfies
`P*.IsDiag`, globally minimizes `matrixPenaltyObj` over all diagonal matrices
`{Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag}`, and is the unique diagonal minimizer. -/
theorem finTwo_matrixPenaltyObj_unique_min_witness :
    let prm : PenaltyParams := ⟨1 / 2, 3 / 2, 1, 0⟩
    let pCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let dPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let dCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9 / 4, 13 / 8]
    prm.IsAdmissible ∧
      PStar.IsDiag ∧
      IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr)
          {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
        Q = PStar) := by
  intro prm pCurr dPrev dCurr PStar
  let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 13 / 8]
  have hPStar_eq : PStar = Matrix.diagonal (fun i ↦ pStar i) := rfl
  have hprm : prm.IsAdmissible := by
    rw [PenaltyParams.isAdmissible_iff]
    exact ⟨by norm_num, by norm_num, le_rfl, Or.inl rfl⟩
  have hp : ∀ i : Fin 2, pCurr i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [pCurr]
  have horder : prm.order = 2 := by
    rw [PenaltyParams.order_def]
    norm_num [prm]
  have hinner : ⟪hadamardProd dPrev dCurr, pStar⟫_ℝ = -3 / 8 := by
    rw [← conjugacyVal_def, conjugacyVal_eq_sum]
    simp only [dPrev, dCurr, pStar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfoc :
      pStar +
          ((prm.mu / (1 + prm.rho)) *
            |⟪hadamardProd dPrev dCurr, pStar⟫_ℝ| ^ (prm.order - 2) *
            ⟪hadamardProd dPrev dCurr, pStar⟫_ℝ) • hadamardProd dPrev dCurr =
        bVec prm.rho pCurr := by
    rw [horder, hinner]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hadamardProd_apply, bVec_apply]
    fin_cases i <;> norm_num [prm, pCurr, dPrev, dCurr, pStar]
  have hmin : IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr)
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar := by
    rw [hPStar_eq]
    exact isMinOn_matrixPenaltyObj_diag_of_foc hprm hp dPrev dCurr pStar hfoc
  have hdiag : PStar.IsDiag := Matrix.isDiag_diagonal _
  obtain ⟨P0, _, hP0_uniq⟩ := existsUnique_isDiag_isMinOn_matrixPenaltyObj hprm hp dPrev dCurr
  have hPStar_eq_P0 : PStar = P0 := hP0_uniq PStar ⟨hdiag, hmin⟩
  refine ⟨hprm, hdiag, hmin, fun Q hQ_diag hQ_min ↦ ?_⟩
  exact (hP0_uniq Q ⟨hQ_diag, hQ_min⟩).trans hPStar_eq_P0.symm

end Witness

end Papers.arxiv_2606_20304
