module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Webb, Georg Maierhofer, "Stable
   Hermite transforms via the Golub-Welsch algorithm", arXiv:2604.02041v2,
   https://arxiv.org/abs/2604.02041v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2604_02041.Transform
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

/-!
# Bunck's Stabilized Recurrence for the Hermite Transform Matrix

This module formalizes Section 2.1 of Webb and Maierhofer, establishing the unscaled exponentially
rescaled recurrence, Bunck's adaptive log-threshold recurrence (Algorithm 1 and Eq. (9)), the
uniform `O(1)` bound on intermediate scaled iterates, exact reconstruction of the forward Hermite
transform matrix `T`, and a counterexample demonstrating the index-shift discrepancy in the
printed de-scaling loop. All proofs use standard Lean axioms.

## Main declarations

* `bunckUnscaledVec`, `bunckUnscaledVec_eq_exp_mul_hermiteFunction`: unscaled recurrence generating
  `exp(x_k^2 / 2) * ψ_j(x_k)`.
* `bunckLogThreshold`, `bunckLogThreshold_nonneg`, `abs_mul_exp_neg_bunckLogThreshold_le_ten`:
  adaptive logarithmic rescaling threshold `s_j`.
* `bunckRecurrenceState`, `bunckScaleLog`, `bunckScaledVec`, `bunckScaledVec_eq`,
  `abs_bunckScaledVec_le_ten`: Bunck's state-transition recurrence, cumulative scaling invariant,
  and uniform `|h_j(k)| ≤ 10` bound for `1 ≤ j ≤ N - 2`.
* `bunckTransformMatrix`, `bunckTransformMatrix_eq_hermiteTransformMatrix`: de-scaled matrix
  assembly and exact equality with `hermiteTransformMatrix N`.
* `bunckTransformMatrixUnshifted`, `bunckTransformMatrixUnshifted_ne_hermiteTransformMatrix`,
  `bunckTransformMatrixUnshifted_two_ne`: counterexample when the `j = 0` column is omitted from
  the de-scaling loop.

## Source correspondence

* Section 2.1 (`main.tex` line 252): unscaled recurrence `h_j(k) = ψ_j(x_k) exp(x_k^2 / 2)`.
* Section 2.1 (Algorithm 1 and Eq. (9), `main.tex` lines 228--258): Bunck's stabilized recurrence,
  adaptive scaling invariant, and matrix recovery.

## Formalization notes

* Algorithm 1 (`main.tex` lines 243--246): the de-scaling loop is written over `j = 1, ..., N - 1`,
  omitting `j = 0` and leaving column `0` equal to `π^(-1/4)` rather than `ψ_0(x_k)` for `N ≥ 2`.
  Formalized in `bunckTransformMatrixUnshifted` and `bunckTransformMatrixUnshifted_two_ne`.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2604_02041

private lemma rpow_neg_one_fourth_pi :
    Real.pi ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  rw [Real.rpow_neg hpi]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi]
  norm_num

private lemma rpow_neg_one_fourth_pi_eq_exp_mul_hermiteFunction_zero (x : ℝ) :
    Real.pi ^ (-(1 / 4 : ℝ)) = Real.exp (x ^ 2 / 2) * TauCeti.hermiteFunction 0 x := by
  rw [rpow_neg_one_fourth_pi, TauCeti.hermiteFunction_zero, div_eq_mul_inv]
  calc
    (Real.sqrt (Real.sqrt Real.pi))⁻¹
      = (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) * (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹) := by
          ring

/-! ### Unscaled Recurrence -/

/-- Unscaled recurrence `h_0(k) = π^(-1/4)`, `h_1(k) = √2 π^(-1/4) x_k`, and
`h_{j+2}(k) = √(2/(j+2)) x_k h_{j+1}(k) - √((j+1)/(j+2)) h_j(k)`. -/
def bunckUnscaledVec (N : ℕ) : ℕ → Fin N → ℝ
  | 0, _ => Real.pi ^ (-(1 / 4 : ℝ))
  | 1, k => Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * Polynomial.hermiteZero N k
  | j + 2, k =>
      Real.sqrt (2 / ((j : ℝ) + 2)) * Polynomial.hermiteZero N k * bunckUnscaledVec N (j + 1) k -
        Real.sqrt (((j : ℝ) + 1) / ((j : ℝ) + 2)) * bunckUnscaledVec N j k

/-- Zeroth iterate of `bunckUnscaledVec`. -/
@[simp]
theorem bunckUnscaledVec_zero (N : ℕ) (k : Fin N) :
    bunckUnscaledVec N 0 k = Real.pi ^ (-(1 / 4 : ℝ)) :=
  bunckUnscaledVec.eq_1 N k

/-- First iterate of `bunckUnscaledVec`. -/
@[simp]
theorem bunckUnscaledVec_one (N : ℕ) (k : Fin N) :
    bunckUnscaledVec N 1 k =
      Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * Polynomial.hermiteZero N k :=
  bunckUnscaledVec.eq_2 N k

/-- Three-term recurrence step for `bunckUnscaledVec`. -/
theorem bunckUnscaledVec_succ_succ (N j : ℕ) (k : Fin N) :
    bunckUnscaledVec N (j + 2) k =
      Real.sqrt (2 / ((j : ℝ) + 2)) * Polynomial.hermiteZero N k * bunckUnscaledVec N (j + 1) k -
        Real.sqrt (((j : ℝ) + 1) / ((j : ℝ) + 2)) * bunckUnscaledVec N j k :=
  bunckUnscaledVec.eq_3 N k j

/-- Closed-form identity `bunckUnscaledVec N j k = exp(x_k^2 / 2) * ψ_j(x_k)`. -/
theorem bunckUnscaledVec_eq_exp_mul_hermiteFunction (N j : ℕ) (k : Fin N) :
    bunckUnscaledVec N j k =
      Real.exp (Polynomial.hermiteZero N k ^ 2 / 2) *
        TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) := by
  have hbase0 : bunckUnscaledVec N 0 k =
      Real.exp (Polynomial.hermiteZero N k ^ 2 / 2) *
        TauCeti.hermiteFunction 0 (Polynomial.hermiteZero N k) := by
    rw [bunckUnscaledVec_zero, rpow_neg_one_fourth_pi_eq_exp_mul_hermiteFunction_zero]
  have hbase1 : bunckUnscaledVec N 1 k =
      Real.exp (Polynomial.hermiteZero N k ^ 2 / 2) *
        TauCeti.hermiteFunction 1 (Polynomial.hermiteZero N k) := by
    calc
      bunckUnscaledVec N 1 k
        = Real.sqrt 2 * Polynomial.hermiteZero N k * bunckUnscaledVec N 0 k := by
            rw [bunckUnscaledVec_one, bunckUnscaledVec_zero]
            ring
      _ = Real.sqrt 2 * Polynomial.hermiteZero N k *
            (Real.exp (Polynomial.hermiteZero N k ^ 2 / 2) *
              TauCeti.hermiteFunction 0 (Polynomial.hermiteZero N k)) := by rw [hbase0]
      _ = Real.exp (Polynomial.hermiteZero N k ^ 2 / 2) *
            TauCeti.hermiteFunction 1 (Polynomial.hermiteZero N k) := by
            rw [TauCeti.hermiteFunction_one]
            ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | m
    · exact hbase0
    · exact hbase1
    · have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hrec := hermiteFunction_succ_recurrence (m + 1) (Polynomial.hermiteZero N k)
      have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [Nat.add_sub_cancel, Nat.cast_add_one, h2] at hrec
      rw [bunckUnscaledVec_succ_succ, hm1, hm0, hrec]
      ring

/-! ### Bunck's Adaptive Log-Threshold and State-Transition Recurrence -/

/-- Adaptive logarithmic scaling threshold `s_j(k)` from Algorithm 1: `0` when `|y| < 10` and
`log |y|` otherwise. -/
def bunckLogThreshold (y : ℝ) : ℝ :=
  if |y| < 10 then 0 else Real.log |y|

/-- Definitional equation for `bunckLogThreshold`. -/
theorem bunckLogThreshold_def (y : ℝ) :
    bunckLogThreshold y = if |y| < 10 then 0 else Real.log |y| :=
  bunckLogThreshold.eq_1 y

/-- Below the threshold `|y| < 10`, `bunckLogThreshold y` vanishes. -/
theorem bunckLogThreshold_of_abs_lt {y : ℝ} (hy : |y| < 10) :
    bunckLogThreshold y = 0 := by
  rw [bunckLogThreshold_def, ite_eq_left_iff]
  exact fun h ↦ absurd hy h

/-- At or above the threshold `10 ≤ |y|`, `bunckLogThreshold y = log |y|`. -/
theorem bunckLogThreshold_of_ten_le {y : ℝ} (hy : 10 ≤ |y|) :
    bunckLogThreshold y = Real.log |y| := by
  rw [bunckLogThreshold_def, ite_eq_right_iff]
  exact fun h ↦ absurd hy (not_le.mpr h)

/-- `bunckLogThreshold y` is always nonnegative. -/
theorem bunckLogThreshold_nonneg (y : ℝ) : 0 ≤ bunckLogThreshold y := by
  by_cases hy : |y| < 10
  · rw [bunckLogThreshold_of_abs_lt hy]
  · have hge : (1 : ℝ) ≤ |y| := by linarith [not_lt.mp hy]
    rw [bunckLogThreshold_of_ten_le (not_lt.mp hy)]
    exact Real.log_nonneg hge

/-- Rescaling `y` by `exp(-bunckLogThreshold y)` bounds its magnitude by `10`. -/
theorem abs_mul_exp_neg_bunckLogThreshold_le_ten (y : ℝ) :
    |y * Real.exp (-bunckLogThreshold y)| ≤ 10 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hy : |y| < 10
  · rw [bunckLogThreshold_of_abs_lt hy, neg_zero, Real.exp_zero, mul_one]
    exact hy.le
  · have hge : 10 ≤ |y| := not_lt.mp hy
    have hpos : 0 < |y| := by linarith
    rw [bunckLogThreshold_of_ten_le hge, Real.exp_neg, Real.exp_log hpos,
      mul_inv_cancel₀ hpos.ne']
    norm_num

/-- Two-vector state `(h_m, h_{m+1}^{prov})` after `m` steps of Bunck's adaptive recurrence loop
(`j = 1, ..., m`). -/
def bunckRecurrenceState (N : ℕ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 =>
      (fun _ ↦ Real.pi ^ (-(1 / 4 : ℝ)),
        fun k ↦ Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * Polynomial.hermiteZero N k)
  | m + 1 =>
      let prev := (bunckRecurrenceState N m).1
      let curr := (bunckRecurrenceState N m).2
      let rawNext : Fin N → ℝ := fun k ↦
        Real.sqrt (2 / ((m : ℝ) + 2)) * Polynomial.hermiteZero N k * curr k -
          Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) * prev k
      (fun k ↦ curr k * Real.exp (-bunckLogThreshold (curr k)),
        fun k ↦ rawNext k * Real.exp (-bunckLogThreshold (curr k)))

/-- Initial state `(h_0, h_1^{prov})` of `bunckRecurrenceState`. -/
theorem bunckRecurrenceState_zero (N : ℕ) :
    bunckRecurrenceState N 0 =
      (fun _ ↦ Real.pi ^ (-(1 / 4 : ℝ)),
        fun k ↦ Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * Polynomial.hermiteZero N k) :=
  bunckRecurrenceState.eq_1 N

/-- One transition step of `bunckRecurrenceState`. -/
theorem bunckRecurrenceState_succ (N m : ℕ) :
    bunckRecurrenceState N (m + 1) =
      let prev := (bunckRecurrenceState N m).1
      let curr := (bunckRecurrenceState N m).2
      let rawNext : Fin N → ℝ := fun k ↦
        Real.sqrt (2 / ((m : ℝ) + 2)) * Polynomial.hermiteZero N k * curr k -
          Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) * prev k
      (fun k ↦ curr k * Real.exp (-bunckLogThreshold (curr k)),
        fun k ↦ rawNext k * Real.exp (-bunckLogThreshold (curr k))) :=
  bunckRecurrenceState.eq_2 N m

/-- Adaptive log-scaling exponent `(s_i)_k` produced during Bunck's loop (`0` for `i = 0` and
`i ≥ N - 1`). -/
def bunckScaleLog (N : ℕ) : ℕ → Fin N → ℝ
  | 0, _ => 0
  | i + 1, k =>
      if i + 3 ≤ N then bunckLogThreshold ((bunckRecurrenceState N i).2 k) else 0

/-- Zeroth log-scaling exponent vanishes. -/
@[simp]
theorem bunckScaleLog_zero (N : ℕ) (k : Fin N) : bunckScaleLog N 0 k = 0 :=
  bunckScaleLog.eq_1 N k

/-- Successor formula for `bunckScaleLog`. -/
theorem bunckScaleLog_succ (N i : ℕ) (k : Fin N) :
    bunckScaleLog N (i + 1) k =
      if i + 3 ≤ N then bunckLogThreshold ((bunckRecurrenceState N i).2 k) else 0 :=
  bunckScaleLog.eq_2 N k i

/-- Every adaptive log-scaling exponent `bunckScaleLog N i k` is nonnegative. -/
theorem bunckScaleLog_nonneg (N i : ℕ) (k : Fin N) : 0 ≤ bunckScaleLog N i k := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    rw [bunckScaleLog_succ]
    split_ifs
    · exact bunckLogThreshold_nonneg _
    · exact le_rfl

/-- The `j`-th adaptively scaled vector `h_j` produced by the forward loop of Algorithm 1. -/
def bunckScaledVec (N : ℕ) : ℕ → Fin N → ℝ
  | 0, k => (bunckRecurrenceState N 0).1 k
  | j + 1, k =>
      if j + 3 ≤ N then (bunckRecurrenceState N (j + 1)).1 k
      else (bunckRecurrenceState N j).2 k

/-- Zeroth column `h_0` of `bunckScaledVec`. -/
@[simp]
theorem bunckScaledVec_zero (N : ℕ) (k : Fin N) :
    bunckScaledVec N 0 k = Real.pi ^ (-(1 / 4 : ℝ)) := by
  rw [bunckScaledVec.eq_1, bunckRecurrenceState_zero]

/-- Successor column `h_{j+1}` of `bunckScaledVec`. -/
theorem bunckScaledVec_succ (N j : ℕ) (k : Fin N) :
    bunckScaledVec N (j + 1) k =
      if j + 3 ≤ N then (bunckRecurrenceState N (j + 1)).1 k
      else (bunckRecurrenceState N j).2 k :=
  bunckScaledVec.eq_2 N k j

private lemma bunckRecurrenceState_spec (N : ℕ) {m : ℕ} (hm : m + 2 ≤ N) (k : Fin N) :
    (bunckRecurrenceState N m).1 k =
        TauCeti.hermiteFunction m (Polynomial.hermiteZero N k) *
          Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
            ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k) ∧
      (bunckRecurrenceState N m).2 k =
        TauCeti.hermiteFunction (m + 1) (Polynomial.hermiteZero N k) *
          Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
            ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k) := by
  induction m with
  | zero =>
    simp only [bunckRecurrenceState_zero, Nat.zero_add, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, sub_zero]
    constructor
    · rw [rpow_neg_one_fourth_pi_eq_exp_mul_hermiteFunction_zero (Polynomial.hermiteZero N k),
        mul_comm]
    · rw [rpow_neg_one_fourth_pi_eq_exp_mul_hermiteFunction_zero (Polynomial.hermiteZero N k),
        TauCeti.hermiteFunction_one]
      ring
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hlog : bunckLogThreshold ((bunckRecurrenceState N m).2 k) =
        bunckScaleLog N (m + 1) k := by
      rw [bunckScaleLog_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    have hsum : ∑ i ∈ Finset.Icc 1 (m + 1), bunckScaleLog N i k =
        (∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k) + bunckScaleLog N (m + 1) k := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hexp_step :
        Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
              ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k) *
            Real.exp (-bunckScaleLog N (m + 1) k) =
          Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
            ∑ i ∈ Finset.Icc 1 (m + 1), bunckScaleLog N i k) := by
      rw [← Real.exp_add, hsum]
      congr 1
      ring
    constructor
    · rw [bunckRecurrenceState_succ]
      dsimp only
      rw [hlog, ih2, mul_assoc, hexp_step]
    · have hrec := hermiteFunction_succ_recurrence (m + 1) (Polynomial.hermiteZero N k)
      have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [Nat.add_sub_cancel, Nat.cast_add_one, h2] at hrec
      rw [bunckRecurrenceState_succ]
      dsimp only
      rw [hlog, ih1, ih2]
      calc
        (Real.sqrt (2 / ((m : ℝ) + 2)) * Polynomial.hermiteZero N k *
              (TauCeti.hermiteFunction (m + 1) (Polynomial.hermiteZero N k) *
                Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
                  ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k)) -
            Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              (TauCeti.hermiteFunction m (Polynomial.hermiteZero N k) *
                Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
                  ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k))) *
            Real.exp (-bunckScaleLog N (m + 1) k)
          = (Real.sqrt (2 / ((m : ℝ) + 2)) * Polynomial.hermiteZero N k *
                TauCeti.hermiteFunction (m + 1) (Polynomial.hermiteZero N k) -
              Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
                TauCeti.hermiteFunction m (Polynomial.hermiteZero N k)) *
              (Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
                  ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k) *
                Real.exp (-bunckScaleLog N (m + 1) k)) := by ring
        _ = TauCeti.hermiteFunction (m + 2) (Polynomial.hermiteZero N k) *
              Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
                ∑ i ∈ Finset.Icc 1 (m + 1), bunckScaleLog N i k) := by
              rw [hrec, hexp_step]

/-- Equation (9): each intermediate vector `h_j` (`0 ≤ j < N`)
satisfies `h_j(k) = ψ_j(x_k) * exp(x_k^2 / 2 - ∑_{i=1}^j s_i(k))`. -/
theorem bunckScaledVec_eq (N : ℕ) {j : ℕ} (hj : j < N) (k : Fin N) :
    bunckScaledVec N j k =
      TauCeti.hermiteFunction j (Polynomial.hermiteZero N k) *
        Real.exp (Polynomial.hermiteZero N k ^ 2 / 2 -
          ∑ i ∈ Finset.Icc 1 j, bunckScaleLog N i k) := by
  cases j with
  | zero =>
    simp only [bunckScaledVec_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      sub_zero]
    rw [rpow_neg_one_fourth_pi_eq_exp_mul_hermiteFunction_zero (Polynomial.hermiteZero N k),
      mul_comm]
  | succ m =>
    rw [bunckScaledVec_succ]
    split_ifs with hm3
    · exact (bunckRecurrenceState_spec N hm3 k).1
    · have hlog : bunckScaleLog N (m + 1) k = 0 := by
        rw [bunckScaleLog_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)]
      have hsum : ∑ i ∈ Finset.Icc 1 (m + 1), bunckScaleLog N i k =
          ∑ i ∈ Finset.Icc 1 m, bunckScaleLog N i k := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), hlog, add_zero]
      rw [hsum]
      exact (bunckRecurrenceState_spec N (by omega) k).2

/-- Uniform `O(1)` bound on Bunck's adaptively rescaled iterates: `|h_j(k)| ≤ 10` for every index
`1 ≤ j ≤ N - 2` (`j + 2 ≤ N`). -/
theorem abs_bunckScaledVec_le_ten (N : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ N) (k : Fin N) :
    |bunckScaledVec N j k| ≤ 10 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [bunckScaledVec_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h), bunckRecurrenceState_succ]
  exact abs_mul_exp_neg_bunckLogThreshold_le_ten _

/-! ### Algorithm 1 Matrix Reconstruction and Correctness -/

/-- Forward Hermite transform matrix reconstructed by de-scaling all columns `j = 0, ..., N - 1`
of `bunckScaledVec`. -/
def bunckTransformMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j : Fin N ↦
    bunckScaledVec N j k *
      Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
        ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k)

/-- Definitional equation for `bunckTransformMatrix`. -/
theorem bunckTransformMatrix_def (N : ℕ) :
    bunckTransformMatrix N =
      Matrix.of fun k j : Fin N ↦
        bunckScaledVec N j k *
          Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
            ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) :=
  bunckTransformMatrix.eq_1 N

/-- Entrywise formula for `bunckTransformMatrix`. -/
@[simp, grind =]
theorem bunckTransformMatrix_apply (N : ℕ) (k j : Fin N) :
    bunckTransformMatrix N k j =
      bunckScaledVec N j k *
        Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
          ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) := by
  rw [bunckTransformMatrix_def, Matrix.of_apply]

/-- Correctness of Algorithm 1 (with `j = 0` included in the de-scaling loop):
`bunckTransformMatrix N = hermiteTransformMatrix N`. -/
theorem bunckTransformMatrix_eq_hermiteTransformMatrix (N : ℕ) :
    bunckTransformMatrix N = hermiteTransformMatrix N := by
  ext k j
  rw [bunckTransformMatrix_apply, hermiteTransformMatrix_apply, bunckScaledVec_eq N j.isLt k,
    mul_assoc, ← Real.exp_add]
  have hzero :
      (Polynomial.hermiteZero N k ^ 2 / 2 - ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) +
        (-(Polynomial.hermiteZero N k ^ 2 / 2) +
          ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) = 0 := by
    ring
  rw [hzero, Real.exp_zero, mul_one]

/-! ### Formalization Note 3: Unshifted De-Scaling Loop (`j = 1, ..., N - 1`) -/

/-- Matrix produced by the literal de-scaling loop `j = 1, ..., N - 1` of Algorithm 1
(`main.tex` lines 243--246), which leaves column `j = 0` equal to `bunckScaledVec N 0`. -/
def bunckTransformMatrixUnshifted (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j : Fin N ↦
    if (j : ℕ) = 0 then bunckScaledVec N 0 k
    else
      bunckScaledVec N j k *
        Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
          ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k)

/-- Definitional equation for `bunckTransformMatrixUnshifted`. -/
theorem bunckTransformMatrixUnshifted_def (N : ℕ) :
    bunckTransformMatrixUnshifted N =
      Matrix.of fun k j : Fin N ↦
        if (j : ℕ) = 0 then bunckScaledVec N 0 k
        else
          bunckScaledVec N j k *
            Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
              ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) :=
  bunckTransformMatrixUnshifted.eq_1 N

/-- Entrywise formula for `bunckTransformMatrixUnshifted`. -/
@[simp, grind =]
theorem bunckTransformMatrixUnshifted_apply (N : ℕ) (k j : Fin N) :
    bunckTransformMatrixUnshifted N k j =
      if (j : ℕ) = 0 then bunckScaledVec N 0 k
      else
        bunckScaledVec N j k *
          Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2) +
            ∑ i ∈ Finset.Icc 1 (j : ℕ), bunckScaleLog N i k) := by
  rw [bunckTransformMatrixUnshifted_def, Matrix.of_apply]

/-- For every `N ≥ 2`, the unshifted de-scaling loop disagrees with `hermiteTransformMatrix N`
on column `0`. -/
theorem bunckTransformMatrixUnshifted_ne_hermiteTransformMatrix {N : ℕ} (hN : 2 ≤ N) :
    bunckTransformMatrixUnshifted N ≠ hermiteTransformMatrix N := by
  intro heq
  have hcol : ∀ k : Fin N, Polynomial.hermiteZero N k = 0 := by
    intro k
    have hk := congrFun (congrFun heq k) ⟨0, by omega⟩
    rw [bunckTransformMatrixUnshifted_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      bunckScaledVec_zero, hermiteTransformMatrix_apply, TauCeti.hermiteFunction_zero,
      rpow_neg_one_fourth_pi, div_eq_mul_inv, mul_comm (Real.exp _)] at hk
    have hpi_ne : (Real.sqrt (Real.sqrt Real.pi))⁻¹ ≠ 0 := by positivity
    have hexp1 : Real.exp (-(Polynomial.hermiteZero N k ^ 2 / 2)) = 1 :=
      mul_left_cancel₀ hpi_ne (hk.symm.trans (mul_one _).symm)
    have hsq0 : Polynomial.hermiteZero N k ^ 2 = 0 := by
      have harg := Real.exp_injective (hexp1.trans Real.exp_zero.symm)
      linarith
    exact sq_eq_zero_iff.mp hsq0
  have hlt : Polynomial.hermiteZero N ⟨0, by omega⟩ < Polynomial.hermiteZero N ⟨1, by omega⟩ :=
    Polynomial.strictMono_hermiteZero N (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  rw [hcol ⟨0, by omega⟩, hcol ⟨1, by omega⟩] at hlt
  exact lt_irrefl 0 hlt

/-- Explicit `N = 2` counterexample showing `bunckTransformMatrixUnshifted 2 ≠
hermiteTransformMatrix 2` (at `(0, 0)`, `π^(-1/4) ≠ π^(-1/4) * exp(-1/4)`). -/
theorem bunckTransformMatrixUnshifted_two_ne :
    bunckTransformMatrixUnshifted 2 ≠ hermiteTransformMatrix 2 :=
  bunckTransformMatrixUnshifted_ne_hermiteTransformMatrix le_rfl

end Papers.arxiv_2604_02041

end
