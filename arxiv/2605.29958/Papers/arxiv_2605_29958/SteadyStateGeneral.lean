module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29958.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# General Steady States of Cooperative Lattice Brownian Bees

This module formalizes the general steady-state analysis on `[0, L]` and `[-L, L]` using
standard Lean axioms: the first integral, strict monotonicity, Euler beta representations for
the half-width and mass integrals, the regularized incomplete beta profile, the canonical
profile construction on `[0, L]`, and the existence/uniqueness dichotomy separating `k ≠ 3`
from the scale-invariant critical case `k = 3`, as well as uniqueness of the `k = 1` cosine
solution.

## Main declarations

* `Papers.arxiv_2605_29958.steadyState_first_integral`,
  `Papers.arxiv_2605_29958.steadyState_strictAntiOn`,
  `Papers.arxiv_2605_29958.steadyState_derivWithin_neg`,
  `Papers.arxiv_2605_29958.steadyState_Ioo_bounds`: energy first integral and strict
  monotonicity of steady-state profiles.
* `Papers.arxiv_2605_29958.integralI1`, `Papers.arxiv_2605_29958.integralI2`,
  `Papers.arxiv_2605_29958.integralI1_eq_beta`,
  `Papers.arxiv_2605_29958.integralI2_eq_beta`: Euler beta formulas for the half-width and
  mass integrals, plus `k = 1, 3` evaluations.
* `Papers.arxiv_2605_29958.steadyState_halfWidth_eq`,
  `Papers.arxiv_2605_29958.steadyState_mass_eq`,
  `Papers.arxiv_2605_29958.steadyState_regularizedIncompleteBeta_eq`,
  `Papers.arxiv_2605_29958.steadyState_eq_inverseRegularizedIncompleteBeta`: exact parameter
  relations and incomplete beta representation of any steady state.
* `Papers.arxiv_2605_29958.canonicalSteadyProfile`,
  `Papers.arxiv_2605_29958.isSteadyState_canonicalSteadyProfile`: explicit steady-state
  profile via `TauCeti.inverseRegularizedIncompleteBeta`.
* `Papers.arxiv_2605_29958.existsUnique_isSteadyState_of_ne_three`,
  `Papers.arxiv_2605_29958.k3_steadyState_exists_iff_criticalAlpha`,
  `Papers.arxiv_2605_29958.k3_canonicalSteadyProfile_isSteadyState`,
  `Papers.arxiv_2605_29958.isSteadyState_k1_unique`: the `k ≠ 3` uniqueness theorem,
  the `k = 3` critical existence dichotomy, and `k = 1` cosine uniqueness.

## Source correspondence

* Sec. 3.1 (`eq:first_integral`--`eq:profile_general`, Table 1) of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Core half-line Lane-Emden structure and first integral -/

/-- Unnormalized half-line Lane-Emden ODE and boundary conditions without the mass constraint. -/
private def IsHalfLineODE (D lam : ℝ) (k : ℕ) (L : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < L ∧
  (∃ du ddu : ℝ → ℝ,
    (∀ x ∈ Icc 0 L,
      HasDerivWithinAt u (du x) (Icc 0 L) x ∧
      HasDerivWithinAt du (ddu x) (Icc 0 L) x ∧
      D * ddu x + lam * (u x) ^ k = 0) ∧
    du 0 = 0) ∧
  u L = 0 ∧
  ∀ x ∈ Ico 0 L, 0 < u x

private lemma isSteadyState_to_halfLineODE {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) : IsHalfLineODE D lam k L u := by
  rw [isSteadyState_def] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma halfLineODE_continuousOn {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsHalfLineODE D lam k L u) : ContinuousOn u (Icc 0 L) := by
  obtain ⟨_, ⟨du, _, hdu, _⟩, _, _⟩ := h
  exact fun x hx ↦ (hdu x hx).1.continuousWithinAt

private lemma halfLineODE_peak_pos {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsHalfLineODE D lam k L u) : 0 < u 0 :=
  h.2.2.2 0 (left_mem_Ico.mpr h.1)

private lemma halfLineODE_derivWithin_eq {D lam : ℝ} {k : ℕ} {L : ℝ} {u du ddu : ℝ → ℝ}
    (hL : 0 < L)
    (hdu : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt u (du x) (Icc 0 L) x ∧
      HasDerivWithinAt du (ddu x) (Icc 0 L) x ∧
      D * ddu x + lam * (u x) ^ k = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    du x = derivWithin u (Icc 0 L) x :=
  ((hdu x hx).1.derivWithin (uniqueDiffOn_Icc hL x hx)).symm

private lemma halfLineODE_first_integral {D lam : ℝ} (hD : 0 < D) {k : ℕ} {L : ℝ}
    {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    ∀ x ∈ Icc 0 L,
      (derivWithin u (Icc 0 L) x) ^ 2 =
        (2 * lam / (D * ((k : ℝ) + 1))) * ((u 0) ^ (k + 1) - (u x) ^ (k + 1)) := by
  obtain ⟨hL, ⟨du, ddu, hdu, hdu0⟩, _, _⟩ := h
  set c : ℝ := 2 * lam / (D * ((k : ℝ) + 1))
  set E : ℝ → ℝ := fun x ↦ (du x) ^ 2 + c * (u x) ^ (k + 1)
  have hE_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt E 0 (Icc 0 L) x := by
    intro x hx
    obtain ⟨h1, h2, hode⟩ := hdu x hx
    have hpow : HasDerivWithinAt (fun y ↦ (u y) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (u x) ^ k * du x) (Icc 0 L) x := by
      simpa [Nat.add_sub_cancel] using h1.fun_pow (k + 1)
    have hsq : HasDerivWithinAt (fun y ↦ (du y) ^ 2) (2 * du x * ddu x) (Icc 0 L) x := by
      simpa [pow_one] using h2.fun_pow 2
    have hsum : HasDerivWithinAt E
        (2 * du x * ddu x + c * (((k + 1 : ℕ) : ℝ) * (u x) ^ k * du x)) (Icc 0 L) x :=
      hsq.add (hpow.const_mul c)
    refine hsum.congr_deriv ?_
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hD_ne : D ≠ 0 := hD.ne'
    calc
      2 * du x * ddu x + c * (((k + 1 : ℕ) : ℝ) * (u x) ^ k * du x)
        = (2 * du x / D) * (D * ddu x + lam * (u x) ^ k) := by
          dsimp [c]; push_cast; field_simp
      _ = 0 := by rw [hode, mul_zero]
  have hE_const : ∀ x ∈ Icc 0 L, E x = E 0 := by
    refine constant_of_has_deriv_right_zero
      (fun x hx ↦ (hE_deriv x hx).continuousWithinAt) (fun x hx ↦ ?_)
    exact (hE_deriv x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  intro x hx
  have hx0 := hE_const x hx
  dsimp [E] at hx0
  rw [hdu0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hx0
  rw [← halfLineODE_derivWithin_eq hL hdu hx]
  linarith

private lemma halfLineODE_derivWithin_neg {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    ∀ x ∈ Ioc 0 L, derivWithin u (Icc 0 L) x < 0 := by
  obtain ⟨hL, ⟨du, ddu, hdu, hdu0⟩, _, hpos⟩ := h
  have hdu_cont : ContinuousOn du (Icc 0 L) :=
    fun x hx ↦ (hdu x hx).2.1.continuousWithinAt
  have hdu_anti : StrictAntiOn du (Icc 0 L) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 L) hdu_cont (f' := ddu) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdu x (Ioo_subset_Icc_self hx)).2.1.mono interior_subset
    · intro x hx
      rw [interior_Icc] at hx
      have hode := (hdu x (Ioo_subset_Icc_self hx)).2.2
      have hux : 0 < u x := hpos x ⟨hx.1.le, hx.2⟩
      have hpow : 0 < lam * (u x) ^ k := mul_pos hlam (pow_pos hux k)
      nlinarith
  intro x hx
  have hlt : du x < du 0 :=
    hdu_anti (left_mem_Icc.mpr hL.le) (Ioc_subset_Icc_self hx) hx.1
  rw [← halfLineODE_derivWithin_eq hL hdu (Ioc_subset_Icc_self hx)]
  linarith

private lemma halfLineODE_strictAntiOn {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    StrictAntiOn u (Icc 0 L) := by
  have hneg := halfLineODE_derivWithin_neg hD hlam h
  have hcont := halfLineODE_continuousOn h
  obtain ⟨hL, ⟨du, ddu, hdu, _⟩, _, _⟩ := h
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 L) hcont
    (f' := derivWithin u (Icc 0 L)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    rw [← halfLineODE_derivWithin_eq hL hdu (Ioo_subset_Icc_self hx)]
    exact (hdu x (Ioo_subset_Icc_self hx)).1.mono interior_subset
  · intro x hx
    rw [interior_Icc] at hx
    exact hneg x ⟨hx.1, hx.2.le⟩

private lemma halfLineODE_derivWithin_eq_neg_sqrt {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    ∀ x ∈ Icc 0 L,
      derivWithin u (Icc 0 L) x =
        -Real.sqrt ((2 * lam / (D * ((k : ℝ) + 1))) * ((u 0) ^ (k + 1) - (u x) ^ (k + 1))) := by
  have hfi := halfLineODE_first_integral hD h
  have hneg := halfLineODE_derivWithin_neg hD hlam h
  obtain ⟨hL, ⟨du, ddu, hdu, hdu0⟩, _, _⟩ := h
  intro x hx
  have hle : derivWithin u (Icc 0 L) x ≤ 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [← halfLineODE_derivWithin_eq hL hdu hx, hdu0]
    · exact (hneg x ⟨hx0, hx.2⟩).le
  have hsq := hfi x hx
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hle] at hsqrt
  linarith

/-- First integral of the steady-state Lane-Emden ODE on `[0, L]`. -/
theorem steadyState_first_integral {D lam : ℝ} (hD : 0 < D) (_hlam : 0 < lam)
    {k : ℕ} (_hk : 1 ≤ k) {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Icc 0 L,
      (derivWithin u (Icc 0 L) x) ^ 2 =
        (2 * lam / (D * ((k : ℝ) + 1))) * ((u 0) ^ (k + 1) - (u x) ^ (k + 1)) :=
  halfLineODE_first_integral hD (isSteadyState_to_halfLineODE h)

/-- At `x = 0`, the spatial derivative within `[0, L]` of a steady state vanishes. -/
theorem steadyState_derivWithin_zero {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) :
    derivWithin u (Icc 0 L) 0 = 0 := by
  obtain ⟨hL, ⟨du, _, hdu, hdu0⟩, _, _⟩ := isSteadyState_to_halfLineODE h
  rw [← halfLineODE_derivWithin_eq hL hdu (left_mem_Icc.mpr hL.le), hdu0]

/-- On `(0, L]`, the spatial derivative of a steady state is strictly negative. -/
theorem steadyState_derivWithin_neg {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (_hk : 1 ≤ k) {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Ioc 0 L, derivWithin u (Icc 0 L) x < 0 :=
  halfLineODE_derivWithin_neg hD hlam (isSteadyState_to_halfLineODE h)

/-- Every steady-state profile is strictly decreasing on `[0, L]`. -/
theorem steadyState_strictAntiOn {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (_hk : 1 ≤ k) {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    StrictAntiOn u (Icc 0 L) :=
  halfLineODE_strictAntiOn hD hlam (isSteadyState_to_halfLineODE h)

/-- On `(0, L)`, any steady-state density lies strictly between `0` and `u 0`. -/
theorem steadyState_Ioo_bounds {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Ioo 0 L, 0 < u x ∧ u x < u 0 := by
  have hanti := steadyState_strictAntiOn hD hlam hk h
  have hL := h.halfWidth_pos
  rw [isSteadyState_def] at h
  intro x hx
  refine ⟨h.2.2.2.1 x ⟨hx.1.le, hx.2⟩, ?_⟩
  exact hanti (left_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hx) hx.1

/-! ### Euler beta integrals `I_1(k)` and `I_2(k)` -/

/-- The half-width beta integral `∫_0^1 (1 - w^(k + 1))^(-1/2) dw`. -/
noncomputable def integralI1 (k : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))

theorem integralI1_def (k : ℕ) :
    integralI1 k = ∫ w in (0 : ℝ)..1, (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- The mass beta integral `∫_0^1 w (1 - w^(k + 1))^(-1/2) dw`. -/
noncomputable def integralI2 (k : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))

theorem integralI2_def (k : ℕ) :
    integralI2 k = ∫ w in (0 : ℝ)..1, w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Interval integrability of the integrand defining `integralI1`. -/
theorem intervalIntegrable_integralI1 (k : ℕ) :
    IntervalIntegrable (fun w : ℝ ↦ (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow hp hb
  refine h.congr_uIoo fun w hw ↦ ?_
  rw [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hw
  have hpow : w ^ ((k : ℝ) + 1) = w ^ (k + 1) := by
    rw [← Real.rpow_natCast w (k + 1)]
    push_cast
    rfl
  dsimp only
  rw [hpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]

/-- Interval integrability of the integrand defining `integralI2`. -/
theorem intervalIntegrable_integralI2 (k : ℕ) :
    IntervalIntegrable (fun w : ℝ ↦ w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := (intervalIntegrable_integralI1 k).mul_continuousOn (g := fun w : ℝ ↦ w)
    continuousOn_id
  simpa only [mul_comm] using h

/-- Closed form `integralI1 k = Β(1 / (k + 1), 1 / 2) / (k + 1)`. -/
theorem integralI1_eq_beta (k : ℕ) :
    integralI1 k = ProbabilityTheory.beta ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2) / ((k : ℝ) + 1) := by
  have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have h := TauCeti.integral_one_sub_rpow_rpow hp hb
  rw [integralI1_def]
  have hcongr : (∫ w in (0 : ℝ)..1, (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ ((k : ℝ) + 1)) ^ ((1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun w hw ↦ ?_)
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hw
    have hpow : w ^ (k + 1) = w ^ ((k : ℝ) + 1) := by
      rw [← Real.rpow_natCast w (k + 1)]
      push_cast
      rfl
    rw [hpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  rw [hcongr, h, ← one_div]

/-- Closed form `integralI2 k = Β(2 / (k + 1), 1 / 2) / (k + 1)` via `t = w^2`. -/
theorem integralI2_eq_beta (k : ℕ) :
    integralI2 k = ProbabilityTheory.beta ((2 : ℝ) / ((k : ℝ) + 1)) (1 / 2) / ((k : ℝ) + 1) := by
  set p : ℝ := ((k : ℝ) + 1) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hp hb
  have hpinv : p⁻¹ = (2 : ℝ) / ((k : ℝ) + 1) := by
    dsimp [p]
    field_simp
  have hp2 : 2 * p = ((k : ℝ) + 1) := by
    dsimp [p]
    ring
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ p) ^ ((1 / 2 : ℝ) - 1)
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun w : ℝ ↦ w ^ 2) (2 * w) (Ioo 0 1) w := fun w _ ↦ by
    simpa [pow_one] using ((hasDerivAt_pow 2 w).hasDerivWithinAt)
  have hinj : InjOn (fun w : ℝ ↦ w ^ 2) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    nlinarith
  have himg : (fun w : ℝ ↦ w ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨sq_pos_of_pos hw.1, by nlinarith [hw.1, hw.2]⟩
    · intro ht
      refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
      have hsq : (Real.sqrt t) ^ 2 < 1 := by rw [Real.sq_sqrt ht.1.le]; exact ht.2
      nlinarith [Real.sqrt_nonneg t]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hsub
  have hcongr_lhs :
      (∫ w in Ioo (0 : ℝ) 1, |2 * w| • g (w ^ 2)) =
        ∫ w in Ioo (0 : ℝ) 1, 2 * (w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hw.1)]
    dsimp [g]
    have hwpow : (w ^ 2) ^ p = w ^ (k + 1) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.1.le]
      push_cast
      rw [hp2, ← Real.rpow_natCast w (k + 1)]
      push_cast
      rfl
    rw [hwpow]
    norm_num
    ring
  rw [hcongr_lhs, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul] at hsub
  change ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ ((1 / 2 : ℝ) - 1) =
      2 * ∫ w in (0 : ℝ)..1, w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ)) at hsub
  rw [← integralI2_def, hbeta, hpinv] at hsub
  dsimp [p] at hsub
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hdiv : ProbabilityTheory.beta (2 / ((k : ℝ) + 1)) (1 / 2) / (((k : ℝ) + 1) / 2) =
      2 * (ProbabilityTheory.beta ((2 : ℝ) / ((k : ℝ) + 1)) (1 / 2) / ((k : ℝ) + 1)) := by
    field_simp
  rw [hdiv] at hsub
  linarith

/-- Positivity of `integralI1 k` for every `k : ℕ`. -/
theorem integralI1_pos (k : ℕ) : 0 < integralI1 k := by
  rw [integralI1_eq_beta]
  exact div_pos (ProbabilityTheory.beta_pos (by positivity) (by norm_num)) (by positivity)

/-- Positivity of `integralI2 k` for every `k : ℕ`. -/
theorem integralI2_pos (k : ℕ) : 0 < integralI2 k := by
  rw [integralI2_eq_beta]
  exact div_pos (ProbabilityTheory.beta_pos (by positivity) (by norm_num)) (by positivity)

private lemma beta_one_half_one_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  norm_num
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Evaluation `integralI1 1 = π / 2`. -/
theorem integralI1_one : integralI1 1 = Real.pi / 2 := by
  rw [integralI1_eq_beta]
  norm_num [beta_one_half_one_half]

/-- Evaluation `integralI2 1 = 1`. -/
theorem integralI2_one : integralI2 1 = 1 := by
  rw [integralI2_eq_beta]
  norm_num [ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Evaluation `integralI2 3 = π / 4`. -/
theorem integralI2_three : integralI2 3 = Real.pi / 4 := by
  rw [integralI2_eq_beta]
  norm_num [beta_one_half_one_half]

/-! ### Half-width, mass constraint, and incomplete beta profile -/

private lemma halfLineODE_scale_sq {D lam u_m : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hum : 0 < u_m) (k : ℕ) :
    let c := Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - k) / 2)
    (2 * lam / (D * ((k : ℝ) + 1))) * u_m ^ (k + 1) = (u_m / c) ^ 2 := by
  intro c
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ ((1 : ℝ) - k) := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (u_m ^ (((1 : ℝ) - k) / 2)) 2,
      ← Real.rpow_mul hum.le]
    ring_nf
  rw [div_pow, hc_sq]
  have hpow : u_m ^ (2 : ℝ) / u_m ^ ((1 : ℝ) - k) = u_m ^ ((k : ℝ) + 1) := by
    rw [← Real.rpow_sub hum]
    congr 1
    ring
  rw [← Real.rpow_natCast u_m 2, ← Real.rpow_natCast u_m (k + 1)]
  push_cast
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  calc
    2 * lam / (D * ((k : ℝ) + 1)) * u_m ^ ((k : ℝ) + 1)
      = 2 * lam / (D * ((k : ℝ) + 1)) * (u_m ^ (2 : ℝ) / u_m ^ ((1 : ℝ) - k)) := by rw [hpow]
    _ = u_m ^ (2 : ℝ) / (D * ((k : ℝ) + 1) / (2 * lam) * u_m ^ ((1 : ℝ) - k)) := by
        field_simp

private lemma halfLineODE_derivWithin_normalized {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    let u_m := u 0
    let c := Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - k) / 2)
    derivWithin u (Icc 0 L) x / u_m =
      -(1 / c) * Real.sqrt (1 - (u x / u_m) ^ (k + 1)) := by
  intro u_m c
  have hum : 0 < u_m := halfLineODE_peak_pos h
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdu := halfLineODE_derivWithin_eq_neg_sqrt hD hlam h x (Ioo_subset_Icc_self hx)
  have hsc := halfLineODE_scale_sq hD hlam hum k
  dsimp only at hsc
  change (2 * lam / (D * ((k : ℝ) + 1))) * u_m ^ (k + 1) = (u_m / c) ^ 2 at hsc
  have hfac : u_m ^ (k + 1) - (u x) ^ (k + 1) =
      u_m ^ (k + 1) * (1 - (u x / u_m) ^ (k + 1)) := by
    rw [div_pow]
    field_simp [hum.ne']
  have hinner : (2 * lam / (D * ((k : ℝ) + 1))) * (u_m ^ (k + 1) - (u x) ^ (k + 1)) =
      (u_m / c) ^ 2 * (1 - (u x / u_m) ^ (k + 1)) := by
    rw [hfac, ← mul_assoc, hsc]
  rw [hdu, hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hum hc_pos).le]
  field_simp

private lemma halfLineODE_halfWidth_and_ibeta {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    L = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((1 : ℝ) - k) / 2) *
        integralI1 k ∧
      ∀ x ∈ Icc 0 L,
        TauCeti.regularizedIncompleteBeta ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2)
          ((u x / u 0) ^ (k + 1)) = 1 - x / L := by
  have hum : 0 < u 0 := halfLineODE_peak_pos h
  have hanti := halfLineODE_strictAntiOn hD hlam h
  have hcont := halfLineODE_continuousOn h
  have hL := h.1
  have huL := h.2.2.1
  set a : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  set c : ℝ :=
    Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((1 : ℝ) - k) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let y : ℝ → ℝ := fun x ↦ (u x / u 0) ^ (k + 1)
  let G : ℝ → ℝ :=
    fun x ↦ c * integralI1 k * TauCeti.regularizedIncompleteBeta a (1 / 2) (y x)
  have hy_cont : ContinuousOn y (Icc 0 L) :=
    ((hcont.div_const (u 0)).pow (k + 1))
  have hG_cont : ContinuousOn (fun x ↦ G x + x) (Icc 0 L) := by
    refine ContinuousOn.add ?_ continuousOn_id
    refine continuousOn_const.mul ?_
    exact (TauCeti.continuous_regularizedIncompleteBeta ha.ne' (1 / 2)).comp_continuousOn hy_cont
  have hG_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x ↦ G x + x) 0 x := by
    intro x hx
    have hx_icc := Ioo_subset_Icc_self hx
    rcases id h with ⟨_, ⟨du, ddu, hdu, _⟩, _, hpos⟩
    have hud : HasDerivAt u (derivWithin u (Icc 0 L) x) x := by
      rw [← halfLineODE_derivWithin_eq hL hdu hx_icc]
      exact (hdu x hx_icc).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hwd : HasDerivAt (fun z ↦ u z / u 0) (derivWithin u (Icc 0 L) x / u 0) x :=
      hud.div_const (u 0)
    have hyd : HasDerivAt y
        (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0)) x := by
      simpa [y, Nat.add_sub_cancel] using hwd.fun_pow (k + 1)
    have hw_pos : 0 < u x / u 0 := div_pos (hpos x ⟨hx.1.le, hx.2⟩) hum
    have hw_lt : u x / u 0 < 1 := (div_lt_one hum).mpr
      (hanti (left_mem_Icc.mpr hL.le) hx_icc hx.1)
    have hy_pos : 0 < y x := pow_pos hw_pos (k + 1)
    have hy_lt : y x < 1 := pow_lt_one₀ hw_pos.le hw_lt (by omega)
    have hI := TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hy_pos hy_lt
    have hcomp := hI.comp x hyd
    have hG1 : HasDerivAt G
        (c * integralI1 k *
          (((y x) ^ (a - 1) * (1 - y x) ^ ((1 / 2 : ℝ) - 1) / ProbabilityTheory.beta a (1 / 2)) *
            (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0)))) x :=
      hcomp.const_mul (c * integralI1 k)
    have hsum := hG1.add (hasDerivAt_id x)
    refine hsum.congr_deriv ?_
    have hpow_cancel : (y x) ^ (a - 1) * (u x / u 0) ^ k = 1 := by
      dsimp [y]
      rw [← Real.rpow_natCast (u x / u 0) (k + 1), ← Real.rpow_natCast (u x / u 0) k,
        ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
      have hexp : (((k + 1 : ℕ) : ℝ) * (a - 1) + (k : ℝ)) = 0 := by
        dsimp [a]
        push_cast
        field_simp
        ring
      rw [hexp, Real.rpow_zero]
    have hsqrt_cancel :
        (1 - y x) ^ ((1 / 2 : ℝ) - 1) * (derivWithin u (Icc 0 L) x / u 0) = -(1 / c) := by
      rw [halfLineODE_derivWithin_normalized hD hlam h hx]
      have h1y : 0 < 1 - y x := sub_pos.mpr hy_lt
      have hexp : ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg h1y.le, ← Real.sqrt_eq_rpow (1 - y x)]
      dsimp [y]
      have hne : Real.sqrt (1 - (u x / u 0) ^ (k + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr h1y).ne'
      field_simp; dsimp [c]
    have hI1 : integralI1 k = ProbabilityTheory.beta a (1 / 2) / ((k : ℝ) + 1) :=
      integralI1_eq_beta k
    have hbeta_ne : ProbabilityTheory.beta a (1 / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos ha hb).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    calc
      c * integralI1 k *
            (((y x) ^ (a - 1) * (1 - y x) ^ ((1 / 2 : ℝ) - 1) /
                ProbabilityTheory.beta a (1 / 2)) *
              (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0))) +
          1
        = c * integralI1 k *
            (((y x) ^ (a - 1) * (u x / u 0) ^ k) *
              ((1 - y x) ^ ((1 / 2 : ℝ) - 1) * (derivWithin u (Icc 0 L) x / u 0)) *
              ((k + 1 : ℕ) : ℝ) / ProbabilityTheory.beta a (1 / 2)) + 1 := by ring
      _ = c * (ProbabilityTheory.beta a (1 / 2) / ((k : ℝ) + 1)) *
            (1 * (-(1 / c)) * ((k : ℝ) + 1) / ProbabilityTheory.beta a (1 / 2)) + 1 := by
          rw [hpow_cancel, hsqrt_cancel, hI1]; push_cast; rfl
      _ = 0 := by field_simp; ring
  have hconst : ∀ x ∈ Icc 0 L, G x + x = G 0 + 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G t + t) (fun _ ↦ (0 : ℝ)) hx0
        (hG_cont.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ hG_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩)
      have hsub : G x + x - (G 0 + 0) = 0 := by
        have hξ' : (G x + x - (G 0 + 0)) / (x - 0) = 0 := hξ.symm
        rwa [div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hx0.ne')] at hξ'
      linarith
  have hG0 : G 0 = c * integralI1 k := by
    dsimp [G, y]
    rw [div_self hum.ne', one_pow,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl, mul_one]
  have hGL : G L = 0 := by
    dsimp [G, y]
    rw [huL, zero_div, zero_pow (Nat.succ_ne_zero k),
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' (1 / 2) le_rfl, mul_zero]
  have hL_eq : L = c * integralI1 k := by
    have hL' := hconst L (right_mem_Icc.mpr hL.le)
    rw [hGL, zero_add, hG0, add_zero] at hL'
    exact hL'
  refine ⟨hL_eq, fun x hx ↦ ?_⟩
  have hx' := hconst x hx
  rw [hG0, add_zero, ← hL_eq] at hx'
  dsimp [G, y] at hx'
  rw [← hL_eq] at hx'
  have hL_ne : L ≠ 0 := hL.ne'
  have h1 : L * TauCeti.regularizedIncompleteBeta a (1 / 2) ((u x / u 0) ^ (k + 1)) = L - x := by
    linarith
  calc
    TauCeti.regularizedIncompleteBeta a (1 / 2) ((u x / u 0) ^ (k + 1))
      = (L - x) / L := (eq_div_iff_mul_eq hL_ne).mpr (by linarith)
    _ = 1 - x / L := by field_simp

private lemma halfLineODE_integral_eq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsHalfLineODE D lam k L u) :
    (∫ x in (0 : ℝ)..L, u x) =
      Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((3 : ℝ) - k) / 2) * integralI2 k := by
  have hum : 0 < u 0 := halfLineODE_peak_pos h
  have hanti := halfLineODE_strictAntiOn hD hlam h
  have hcont := halfLineODE_continuousOn h
  have hL := h.1
  have huL := h.2.2.1
  set a : ℝ := (2 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  set c : ℝ :=
    Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((1 : ℝ) - k) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let y : ℝ → ℝ := fun x ↦ (u x / u 0) ^ (k + 1)
  let M : ℝ → ℝ :=
    fun x ↦ c * u 0 * integralI2 k * TauCeti.regularizedIncompleteBeta a (1 / 2) (y x)
  let P : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, u t
  have hu_int : IntervalIntegrable u volume 0 L :=
    hcont.intervalIntegrable_of_Icc hL.le
  have hy_cont : ContinuousOn y (Icc 0 L) :=
    ((hcont.div_const (u 0)).pow (k + 1))
  have hM_cont : ContinuousOn M (Icc 0 L) :=
    continuousOn_const.mul
      ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' (1 / 2)).comp_continuousOn hy_cont)
  have hP_cont : ContinuousOn P (Icc 0 L) := by
    have hP' := intervalIntegral.continuousOn_primitive_interval' hu_int (left_mem_uIcc)
    simpa [P, uIcc_of_le hL.le] using hP'
  have hMP_cont : ContinuousOn (fun x ↦ M x + P x) (Icc 0 L) := hM_cont.add hP_cont
  have hMP_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x ↦ M x + P x) 0 x := by
    intro x hx
    have hx_icc := Ioo_subset_Icc_self hx
    rcases id h with ⟨_, ⟨du, ddu, hdu, _⟩, _, hpos⟩
    have hud : HasDerivAt u (derivWithin u (Icc 0 L) x) x := by
      rw [← halfLineODE_derivWithin_eq hL hdu hx_icc]
      exact (hdu x hx_icc).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hwd : HasDerivAt (fun z ↦ u z / u 0) (derivWithin u (Icc 0 L) x / u 0) x :=
      hud.div_const (u 0)
    have hyd : HasDerivAt y
        (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0)) x := by
      simpa [y, Nat.add_sub_cancel] using hwd.fun_pow (k + 1)
    have hw_pos : 0 < u x / u 0 := div_pos (hpos x ⟨hx.1.le, hx.2⟩) hum
    have hw_lt : u x / u 0 < 1 := (div_lt_one hum).mpr
      (hanti (left_mem_Icc.mpr hL.le) hx_icc hx.1)
    have hy_pos : 0 < y x := pow_pos hw_pos (k + 1)
    have hy_lt : y x < 1 := pow_lt_one₀ hw_pos.le hw_lt (by omega)
    have hI := TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hy_pos hy_lt
    have hcomp := hI.comp x hyd
    have hM1 : HasDerivAt M
        (c * u 0 * integralI2 k *
          (((y x) ^ (a - 1) * (1 - y x) ^ ((1 / 2 : ℝ) - 1) / ProbabilityTheory.beta a (1 / 2)) *
            (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0)))) x :=
      hcomp.const_mul (c * u 0 * integralI2 k)
    have hP1 : HasDerivAt P (u x) x := by
      have hu_ix : IntervalIntegrable u volume 0 x :=
        hu_int.mono_set
          (uIcc_subset_uIcc (left_mem_uIcc) (by rw [uIcc_of_le hL.le]; exact hx_icc))
      have hu_ca : ContinuousAt u x :=
        hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)
      have hu_meas : StronglyMeasurableAtFilter u (𝓝 x) :=
        (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
      exact intervalIntegral.integral_hasDerivAt_right hu_ix hu_meas hu_ca
    have hpow_simp : (y x) ^ (a - 1) * (u x / u 0) ^ k = u x / u 0 := by
      dsimp [y]
      rw [← Real.rpow_natCast (u x / u 0) (k + 1), ← Real.rpow_natCast (u x / u 0) k,
        ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
      have hexp : (((k + 1 : ℕ) : ℝ) * (a - 1) + (k : ℝ)) = 1 := by
        dsimp [a]
        push_cast
        field_simp
        ring
      rw [hexp, Real.rpow_one]
    have hsqrt_cancel :
        (1 - y x) ^ ((1 / 2 : ℝ) - 1) * (derivWithin u (Icc 0 L) x / u 0) = -(1 / c) := by
      rw [halfLineODE_derivWithin_normalized hD hlam h hx]
      have h1y : 0 < 1 - y x := sub_pos.mpr hy_lt
      have hexp : ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg h1y.le, ← Real.sqrt_eq_rpow (1 - y x)]
      dsimp [y]
      have hne : Real.sqrt (1 - (u x / u 0) ^ (k + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr h1y).ne'
      field_simp; dsimp [c]
    have hI2 : integralI2 k = ProbabilityTheory.beta a (1 / 2) / ((k : ℝ) + 1) :=
      integralI2_eq_beta k
    have hbeta_ne : ProbabilityTheory.beta a (1 / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos ha hb).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hum_ne : u 0 ≠ 0 := hum.ne'
    refine (hM1.add hP1).congr_deriv ?_
    calc
      c * u 0 * integralI2 k *
            (((y x) ^ (a - 1) * (1 - y x) ^ ((1 / 2 : ℝ) - 1) /
                ProbabilityTheory.beta a (1 / 2)) *
              (((k + 1 : ℕ) : ℝ) * (u x / u 0) ^ k * (derivWithin u (Icc 0 L) x / u 0))) +
          u x
        = c * u 0 * integralI2 k *
            (((y x) ^ (a - 1) * (u x / u 0) ^ k) *
              ((1 - y x) ^ ((1 / 2 : ℝ) - 1) * (derivWithin u (Icc 0 L) x / u 0)) *
              ((k + 1 : ℕ) : ℝ) / ProbabilityTheory.beta a (1 / 2)) + u x := by ring
      _ = c * u 0 * (ProbabilityTheory.beta a (1 / 2) / ((k : ℝ) + 1)) *
            ((u x / u 0) * (-(1 / c)) * ((k : ℝ) + 1) / ProbabilityTheory.beta a (1 / 2)) +
            u x := by
          rw [hpow_simp, hsqrt_cancel, hI2]; push_cast; rfl
      _ = 0 := by field_simp; ring
  have hconst : M L + P L = M 0 + P 0 := by
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun t ↦ M t + P t) (fun _ ↦ (0 : ℝ)) hL
      hMP_cont hMP_deriv
    have hsub : M L + P L - (M 0 + P 0) = 0 := by
      have hξ' : (M L + P L - (M 0 + P 0)) / (L - 0) = 0 := hξ.symm
      rwa [div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hL.ne')] at hξ'
    linarith
  have hM0 : M 0 = c * u 0 * integralI2 k := by
    dsimp [M, y]
    rw [div_self hum.ne', one_pow,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl, mul_one]
  have hML : M L = 0 := by
    dsimp [M, y]
    rw [huL, zero_div, zero_pow (Nat.succ_ne_zero k),
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' (1 / 2) le_rfl, mul_zero]
  have hP0 : P 0 = 0 := by simp [P]
  rw [hML, zero_add, hM0, hP0, add_zero] at hconst
  dsimp [P] at hconst
  rw [hconst]
  have hpow3 : (u 0) ^ (((1 : ℝ) - k) / 2) * u 0 = (u 0) ^ (((3 : ℝ) - k) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (u 0)]
    rw [← Real.rpow_add hum]
    congr 1
    ring
  dsimp [c]
  calc
    Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((1 : ℝ) - k) / 2) * u 0 *
        integralI2 k
      = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) *
          ((u 0) ^ (((1 : ℝ) - k) / 2) * u 0) * integralI2 k := by ring
    _ = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((3 : ℝ) - k) / 2) *
          integralI2 k := by rw [hpow3]

/-- Exact half-width formula `L = √(D (k + 1) / (2 λ)) u(0)^((1 - k) / 2) I_1(k)`. -/
theorem steadyState_halfWidth_eq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    L = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((1 : ℝ) - k) / 2) *
      integralI1 k :=
  (halfLineODE_halfWidth_and_ibeta hD hlam (isSteadyState_to_halfLineODE h)).1

/-- Exact mass constraint `1 / 2 = √(D (k + 1) / (2 λ)) u(0)^((3 - k) / 2) I_2(k)`. -/
theorem steadyState_mass_eq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    (1 / 2 : ℝ) =
      Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u 0) ^ (((3 : ℝ) - k) / 2) *
        integralI2 k := by
  have hint := halfLineODE_integral_eq hD hlam (isSteadyState_to_halfLineODE h)
  rw [isSteadyState_def] at h
  rw [h.2.2.2.2] at hint
  exact hint

/-- Regularized incomplete beta identity on `[0, L]` for any steady state. -/
theorem steadyState_regularizedIncompleteBeta_eq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Icc 0 L,
      TauCeti.regularizedIncompleteBeta ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2)
        ((u x / u 0) ^ (k + 1)) = 1 - x / L :=
  (halfLineODE_halfWidth_and_ibeta hD hlam (isSteadyState_to_halfLineODE h)).2

/-- Symmetric regularized incomplete beta identity on `[-L, L]` for `evenExt u`. -/
theorem steadyState_regularizedIncompleteBeta_evenExt_eq {D lam : ℝ} (hD : 0 < D)
    (hlam : 0 < lam) {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Icc (-L) L,
      TauCeti.regularizedIncompleteBeta ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2)
        ((evenExt u x / u 0) ^ (k + 1)) = 1 - |x| / L := by
  intro x hx
  rw [evenExt_apply]
  exact steadyState_regularizedIncompleteBeta_eq hD hlam h |x|
    ⟨abs_nonneg x, abs_le.mpr hx⟩

/-- Explicit inverse incomplete beta formula on `(-L, L) \ {0}` for `evenExt u`. -/
theorem steadyState_eq_inverseRegularizedIncompleteBeta {D lam : ℝ} (hD : 0 < D)
    (hlam : 0 < lam) {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    ∀ x ∈ Ioo (-L) L, x ≠ 0 →
      evenExt u x = u 0 * (TauCeti.inverseRegularizedIncompleteBeta
        ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2) (1 - |x| / L)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  have hL := h.halfWidth_pos
  have hum := h.peak_pos
  have hib := steadyState_regularizedIncompleteBeta_evenExt_eq hD hlam h
  have hanti := halfLineODE_strictAntiOn hD hlam (isSteadyState_to_halfLineODE h)
  have hpos_on := (isSteadyState_to_halfLineODE h).2.2.2
  intro x hx hx0
  have habs_pos : 0 < |x| := abs_pos.mpr hx0
  have habs_lt : |x| < L := abs_lt.mpr hx
  have habs_mem : |x| ∈ Icc 0 L := ⟨habs_pos.le, habs_lt.le⟩
  have hu_pos : 0 < evenExt u x := by
    rw [evenExt_apply]
    exact hpos_on |x| ⟨habs_pos.le, habs_lt⟩
  have hu_lt : evenExt u x < u 0 := by
    rw [evenExt_apply]
    exact hanti (left_mem_Icc.mpr hL.le) habs_mem habs_pos
  have hw_pos : 0 < evenExt u x / u 0 := div_pos hu_pos hum
  have hw_lt : evenExt u x / u 0 < 1 := (div_lt_one hum).mpr hu_lt
  have hy_pos : 0 < (evenExt u x / u 0) ^ (k + 1) := pow_pos hw_pos (k + 1)
  have hy_lt : (evenExt u x / u 0) ^ (k + 1) < 1 :=
    pow_lt_one₀ hw_pos.le hw_lt (by omega)
  have heq := hib x (Ioo_subset_Icc_self hx)
  have ha : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hinv := congrArg
    (TauCeti.inverseRegularizedIncompleteBeta ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2)) heq
  rw [TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hy_pos hy_lt]
    at hinv
  rw [← hinv, ← Real.rpow_natCast (evenExt u x / u 0) (k + 1), ← Real.rpow_mul hw_pos.le]
  have hexp : ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) = 1 := by
    push_cast; field_simp
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ hum.ne']

/-! ### Canonical steady-state profile and existence/uniqueness dichotomy -/

/-- Canonical steady-state density profile with peak `u_m` and half-width `L`. -/
noncomputable def canonicalSteadyProfile (u_m L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if |x| = 0 then u_m
  else if L ≤ |x| then 0
  else u_m * (TauCeti.inverseRegularizedIncompleteBeta
    ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2) (1 - |x| / L)) ^ ((1 : ℝ) / ((k : ℝ) + 1))

theorem canonicalSteadyProfile_def (u_m L : ℝ) (k : ℕ) (x : ℝ) :
    canonicalSteadyProfile u_m L k x =
      if |x| = 0 then u_m
      else if L ≤ |x| then 0
      else u_m * (TauCeti.inverseRegularizedIncompleteBeta
        ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2) (1 - |x| / L)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  rfl

@[simp]
theorem canonicalSteadyProfile_zero (u_m L : ℝ) (k : ℕ) :
    canonicalSteadyProfile u_m L k 0 = u_m := by
  simp [canonicalSteadyProfile_def]

@[simp]
theorem canonicalSteadyProfile_self (u_m : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    canonicalSteadyProfile u_m L k L = 0 := by
  rw [canonicalSteadyProfile_def, abs_of_pos hL]
  simp [hL.ne']

theorem canonicalSteadyProfile_neg (u_m L : ℝ) (k : ℕ) (x : ℝ) :
    canonicalSteadyProfile u_m L k (-x) = canonicalSteadyProfile u_m L k x := by
  simp [canonicalSteadyProfile_def]

theorem evenExt_canonicalSteadyProfile (u_m L : ℝ) (k : ℕ) :
    evenExt (canonicalSteadyProfile u_m L k) = canonicalSteadyProfile u_m L k := by
  ext x
  simp [evenExt_apply, canonicalSteadyProfile_def]

theorem canonicalSteadyProfile_of_mem_Ioo {u_m L : ℝ} (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    canonicalSteadyProfile u_m L k x =
      u_m * (TauCeti.inverseRegularizedIncompleteBeta
        ((1 : ℝ) / ((k : ℝ) + 1)) (1 / 2) (1 - x / L)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [canonicalSteadyProfile_def, abs_of_pos hx.1]
  simp [hx.1.ne', not_le_of_gt hx.2]

/-- Any steady state coincides with `canonicalSteadyProfile (u 0) L k` on `[0, L]`. -/
theorem steadyState_eqOn_canonicalSteadyProfile {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} {L : ℝ} {u : ℝ → ℝ} (h : IsSteadyState D lam k L u) :
    EqOn u (canonicalSteadyProfile (u 0) L k) (Icc 0 L) := by
  intro x hx
  have hL := h.halfWidth_pos
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  rcases eq_or_lt_of_le hx.2 with rfl | hxL
  · rw [canonicalSteadyProfile_self (u 0) hL k]
    rw [isSteadyState_def] at h
    exact h.2.2.1
  · have hx_oo : x ∈ Ioo 0 L := ⟨hx0, hxL⟩
    have hx_neg : x ∈ Ioo (-L) L := ⟨by linarith, hxL⟩
    have hev := steadyState_eq_inverseRegularizedIncompleteBeta hD hlam h x hx_neg hx0.ne'
    rw [evenExt_apply, abs_of_pos hx0] at hev
    rw [canonicalSteadyProfile_of_mem_Ioo k hx_oo]
    exact hev

private lemma canonicalSteadyProfile_continuousOn (u_m : ℝ) {L : ℝ} (hL : 0 < L)
    (k : ℕ) :
    ContinuousOn (canonicalSteadyProfile u_m L k) (Icc 0 L) := by
  set a : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  set u := canonicalSteadyProfile u_m L k
  let g : ℝ → ℝ := fun x ↦ u_m * (TauCeti.inverseRegularizedIncompleteBeta a (1 / 2)
    (1 - x / L)) ^ a
  have hg_oo : ContinuousOn g (Ioo 0 L) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const ?_ (fun x hx ↦ Or.inr ha.le)
    have hmap : MapsTo (fun x ↦ 1 - x / L) (Ioo 0 L) (Ioo 0 1) := fun x hx ↦
      ⟨sub_pos.mpr ((div_lt_one hL).mpr hx.2), sub_lt_self 1 (div_pos hx.1 hL)⟩
    exact (TauCeti.continuousOn_inverseRegularizedIncompleteBeta a (1 / 2)).comp
      (continuousOn_const.sub (continuousOn_id.div_const L)) hmap
  have hu_oo : EqOn u g (Ioo 0 L) := fun x hx ↦ canonicalSteadyProfile_of_mem_Ioo k hx
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · have hu0 : u 0 = u_m := canonicalSteadyProfile_zero u_m L k
    have hlim_p : Tendsto (fun x : ℝ ↦ 1 - x / L) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x : ℝ ↦ 1 - x / L) (𝓝 0) (𝓝 (1 - 0 / L)) :=
          (continuous_const.sub (continuous_id.div_const L)).continuousAt.tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact sub_lt_self 1 (div_pos ht hL)
    have hlim_ib := (TauCeti.tendsto_inverseRegularizedIncompleteBeta_one ha hb).comp hlim_p
    have hlim_rpow : Tendsto (fun t : ℝ ↦ t ^ a) (𝓝 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto
    have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 (u 0)) := by
      rw [hu0]
      simpa [g] using ((hlim_rpow.comp hlim_ib).const_mul u_m)
    have hlim_u : Tendsto u (𝓝[Ioo 0 L] 0) (𝓝 (u 0)) := by
      refine (hlim_g.mono_left (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo 0 L) ↦ ht.1))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hu_oo ht).symm
    have hnhds : 𝓝[Icc 0 L] (0 : ℝ) = 𝓝[insert 0 (Ioo 0 L)] 0 := by
      apply le_antisymm
      · rw [nhdsWithin_le_iff]
        refine Filter.mem_of_superset
          (nhdsWithin_mono 0 Icc_subset_Ici_self (Ico_mem_nhdsGE hL)) fun t ht ↦ ?_
        rcases ht.1.eq_or_lt with rfl | ht0
        · exact Or.inl rfl
        · exact Or.inr ⟨ht0, ht.2⟩
      · exact nhdsWithin_mono _ (insert_subset_iff.mpr
          ⟨left_mem_Icc.mpr hL.le, Ioo_subset_Icc_self⟩)
    rw [ContinuousWithinAt, hnhds, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds u 0, hlim_u⟩
  rcases hx.2.eq_or_lt with hxL_eq | hxL
  · have huL : u x = 0 := by rw [hxL_eq]; exact canonicalSteadyProfile_self u_m hL k
    have hlim_p : Tendsto (fun x : ℝ ↦ 1 - x / L) (𝓝[<] L) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x : ℝ ↦ 1 - x / L) (𝓝 L) (𝓝 (1 - L / L)) :=
          (continuous_const.sub (continuous_id.div_const L)).continuousAt.tendsto
        simpa [div_self hL.ne'] using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < L)
        exact sub_pos.mpr ((div_lt_one hL).mpr ht)
    have hlim_ib := (TauCeti.tendsto_inverseRegularizedIncompleteBeta_zero a (1 / 2)).comp hlim_p
    have hlim_rpow : Tendsto (fun t : ℝ ↦ t ^ a) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using
        (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    have hlim_g : Tendsto g (𝓝[<] L) (𝓝 (u x)) := by
      rw [huL]
      simpa [g] using ((hlim_rpow.comp hlim_ib).const_mul u_m)
    have hlim_u : Tendsto u (𝓝[Ioo 0 L] L) (𝓝 (u x)) := by
      refine (hlim_g.mono_left (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo 0 L) ↦ ht.2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hu_oo ht).symm
    have hnhds : 𝓝[Icc 0 L] L = 𝓝[insert L (Ioo 0 L)] L := by
      apply le_antisymm
      · rw [nhdsWithin_le_iff]
        refine Filter.mem_of_superset
          (nhdsWithin_mono L Icc_subset_Iic_self (Ioc_mem_nhdsLE hL)) fun t ht ↦ ?_
        rcases ht.2.eq_or_lt with htL_eq | htL
        · exact Or.inl htL_eq
        · exact Or.inr ⟨ht.1, htL⟩
      · exact nhdsWithin_mono _ (insert_subset_iff.mpr
          ⟨right_mem_Icc.mpr hL.le, Ioo_subset_Icc_self⟩)
    rw [ContinuousWithinAt, hxL_eq, hnhds, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds u L, by simpa [hxL_eq] using hlim_u⟩
  · have hmem : x ∈ Ioo 0 L := ⟨hx0, hxL⟩
    exact ((hg_oo.continuousAt (Ioo_mem_nhds hmem.1 hmem.2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2)
        (fun t ht ↦ hu_oo ht))).continuousWithinAt

private lemma canonicalSteadyProfile_bounds {u_m L : ℝ} (hum : 0 < u_m) (hL : 0 < L) (k : ℕ) :
    (∀ x ∈ Ico 0 L, 0 < canonicalSteadyProfile u_m L k x) ∧
      (∀ x ∈ Icc 0 L, canonicalSteadyProfile u_m L k x ≤ u_m) := by
  set a : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hoo : ∀ x ∈ Ioo 0 L, 0 < canonicalSteadyProfile u_m L k x ∧
      canonicalSteadyProfile u_m L k x < u_m := by
    intro x hx
    rw [canonicalSteadyProfile_of_mem_Ioo k hx]
    have hp0 : 0 < 1 - x / L := sub_pos.mpr ((div_lt_one hL).mpr hx.2)
    have hp1 : 1 - x / L < 1 := sub_lt_self 1 (div_pos hx.1 hL)
    have hib := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hp0 hp1
    refine ⟨mul_pos hum (Real.rpow_pos_of_pos hib.1 a), ?_⟩
    have hrpow : (TauCeti.inverseRegularizedIncompleteBeta a (1 / 2) (1 - x / L)) ^ a < 1 :=
      Real.rpow_lt_one hib.1.le hib.2 ha
    nlinarith
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa using hum
    · exact (hoo x ⟨hx0, hx.2⟩).1
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp
    rcases eq_or_lt_of_le hx.2 with rfl | hxL
    · rw [canonicalSteadyProfile_self u_m hL k]; exact hum.le
    · exact (hoo x ⟨hx0, hxL⟩).2.le

/-- `canonicalSteadyProfile u_m L k` is a genuine `IsSteadyState` whenever `u_m` and `L`
satisfy the general mass and half-width equations. -/
theorem isSteadyState_canonicalSteadyProfile {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (_hk : 1 ≤ k) {u_m L : ℝ} (hum : 0 < u_m)
    (hmass : (1 / 2 : ℝ) =
      Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((3 : ℝ) - k) / 2) * integralI2 k)
    (hL_eq : L =
      Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - k) / 2) * integralI1 k) :
    IsSteadyState D lam k L (canonicalSteadyProfile u_m L k) := by
  have hL : 0 < L := by
    rw [hL_eq]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hum _))
      (integralI1_pos k)
  set a : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  set u := canonicalSteadyProfile u_m L k
  set κ : ℝ := Real.sqrt (2 * lam / (D * ((k : ℝ) + 1)))
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  let du : ℝ → ℝ := fun x ↦ -κ * Real.sqrt (u_m ^ (k + 1) - (u x) ^ (k + 1))
  let ddu : ℝ → ℝ := fun x ↦ -(lam / D) * (u x) ^ k
  have hu_cont : ContinuousOn u (Icc 0 L) :=
    canonicalSteadyProfile_continuousOn u_m hL k
  obtain ⟨hu_pos_ico, _⟩ := canonicalSteadyProfile_bounds hum hL k
  have hdu_cont : ContinuousOn du (Icc 0 L) := by
    refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
    exact continuousOn_const.sub (hu_cont.pow (k + 1))
  have hddu_cont : ContinuousOn ddu (Icc 0 L) :=
    continuousOn_const.mul (hu_cont.pow k)
  have h_interior : ∀ x ∈ Ioo 0 L, HasDerivAt u (du x) x ∧ HasDerivAt du (ddu x) x := by
    intro x hx
    let p : ℝ → ℝ := fun z ↦ 1 - z / L
    let y : ℝ → ℝ := fun z ↦ TauCeti.inverseRegularizedIncompleteBeta a (1 / 2) (p z)
    have hp_mem : p x ∈ Ioo 0 1 :=
      ⟨sub_pos.mpr ((div_lt_one hL).mpr hx.2), sub_lt_self 1 (div_pos hx.1 hL)⟩
    have hy_mem : y x ∈ Ioo 0 1 :=
      TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hp_mem.1 hp_mem.2
    have hy_cont : ContinuousAt y x :=
      (TauCeti.continuousAt_inverseRegularizedIncompleteBeta a (1 / 2) hp_mem).comp
        (continuous_const.sub (continuous_id.div_const L)).continuousAt
    set f' : ℝ := (y x) ^ (a - 1) * (1 - y x) ^ ((1 / 2 : ℝ) - 1) /
      ProbabilityTheory.beta a (1 / 2)
    have hf' : f' ≠ 0 := by
      have := ProbabilityTheory.beta_pos ha hb
      have hy0 : 0 < y x := hy_mem.1
      have h1y : 0 < 1 - y x := sub_pos.mpr hy_mem.2
      positivity
    have hf : HasDerivAt (TauCeti.regularizedIncompleteBeta a (1 / 2)) f' (y x) :=
      TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hy_mem.1 hy_mem.2
    have hpd : HasDerivAt p (-1 / L) x := by
      have h0 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const L)
      refine h0.congr_deriv ?_
      ring
    have hcomp_eq : TauCeti.regularizedIncompleteBeta a (1 / 2) ∘ y =ᶠ[𝓝 x] p := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      have hpz : p z ∈ Ioo 0 1 :=
        ⟨sub_pos.mpr ((div_lt_one hL).mpr hz.2), sub_lt_self 1 (div_pos hz.1 hL)⟩
      exact TauCeti.regularizedIncompleteBeta_inverse ha hb hpz.1 hpz.2
    have hy_deriv : HasDerivAt y ((-1 / L) / f') x :=
      HasDerivAt.of_comp_left hy_cont hf hpd hf' hcomp_eq
    have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * (y x) ^ (a - 1)) (y x) :=
      Real.hasDerivAt_rpow_const (Or.inl hy_mem.1.ne')
    have hu_aux : HasDerivAt (fun z ↦ u_m * (y z) ^ a)
        (u_m * (a * (y x) ^ (a - 1) * ((-1 / L) / f'))) x :=
      (hrpow_deriv.comp x hy_deriv).const_mul u_m
    have hu_eq_nhds : (fun z ↦ u_m * (y z) ^ a) =ᶠ[𝓝 x] u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact (canonicalSteadyProfile_of_mem_Ioo k hz).symm
    have hu_deriv_raw := hu_aux.congr_of_eventuallyEq hu_eq_nhds.symm
    have h_ux : u x = u_m * (y x) ^ a := canonicalSteadyProfile_of_mem_Ioo k hx
    have h_ux_pow : (u x) ^ (k + 1) = u_m ^ (k + 1) * y x := by
      rw [h_ux, mul_pow, ← Real.rpow_natCast ((y x) ^ a) (k + 1), ← Real.rpow_mul hy_mem.1.le]
      have hexp : a * ((k + 1 : ℕ) : ℝ) = 1 := by
        dsimp [a]; push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have h_pref : u_m * integralI1 k / L = κ * Real.sqrt (u_m ^ (k + 1)) := by
      set c := Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - k) / 2)
      have hc : 0 < c := by dsimp [c]; positivity
      have hL' : L = c * integralI1 k := hL_eq
      have hI1_ne : integralI1 k ≠ 0 := (integralI1_pos k).ne'
      rw [hL', mul_div_mul_right _ _ hI1_ne]
      have hsq_eq : (u_m / c) ^ 2 = (κ * Real.sqrt (u_m ^ (k + 1))) ^ 2 := by
        rw [← halfLineODE_scale_sq hD hlam hum k, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      have hlhs_pos : 0 < u_m / c := div_pos hum hc
      have hrhs_pos : 0 < κ * Real.sqrt (u_m ^ (k + 1)) :=
        mul_pos hκ (Real.sqrt_pos.mpr (pow_pos hum (k + 1)))
      nlinarith
    have hdu_val : u_m * (a * (y x) ^ (a - 1) * ((-1 / L) / f')) = du x := by
      dsimp [f', du]
      have hy_ne : (y x) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hy_mem.1 _).ne'
      have h1y_pos : 0 < 1 - y x := sub_pos.mpr hy_mem.2
      have h1y_exp : (1 - y x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - y x))⁻¹ := by
        rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1y_pos.le,
          Real.sqrt_eq_rpow]
      have hsqrt_ne : Real.sqrt (1 - y x) ≠ 0 := (Real.sqrt_pos.mpr h1y_pos).ne'
      have hbeta_eq : a * ProbabilityTheory.beta a (1 / 2) = integralI1 k := by
        rw [integralI1_eq_beta]; dsimp [a]; field_simp
      rw [h1y_exp]
      have hstep :
          u_m * (a * (y x) ^ (a - 1) *
            ((-1 / L) / ((y x) ^ (a - 1) * (Real.sqrt (1 - y x))⁻¹ /
              ProbabilityTheory.beta a (1 / 2)))) =
            -(u_m * (a * ProbabilityTheory.beta a (1 / 2)) / L) * Real.sqrt (1 - y x) := by
        field_simp
      rw [hstep, hbeta_eq, h_pref, neg_mul, mul_assoc,
        ← Real.sqrt_mul (pow_nonneg hum.le (k + 1)), mul_one_sub, ← h_ux_pow, ← neg_mul]
    have hud : HasDerivAt u (du x) x := hu_deriv_raw.congr_deriv hdu_val
    have hu_lt_um : u x < u_m := by
      rw [h_ux]
      have hrpow : (y x) ^ a < 1 := Real.rpow_lt_one hy_mem.1.le hy_mem.2 ha
      nlinarith
    have hu_pos_x : 0 < u x := hu_pos_ico x ⟨hx.1.le, hx.2⟩
    have hdiff_pos : 0 < u_m ^ (k + 1) - (u x) ^ (k + 1) :=
      sub_pos.mpr (pow_lt_pow_left₀ hu_lt_um hu_pos_x.le (Nat.succ_ne_zero k))
    have hpow_d : HasDerivAt (fun z ↦ u_m ^ (k + 1) - (u z) ^ (k + 1))
        (-(((k + 1 : ℕ) : ℝ) * (u x) ^ k * du x)) x := by
      simpa [Nat.add_sub_cancel] using
        (hasDerivAt_const x (u_m ^ (k + 1))).fun_sub (hud.fun_pow (k + 1))
    have hsqrt_d := hpow_d.sqrt hdiff_pos.ne'
    have hdu_d := hsqrt_d.const_mul (-κ)
    refine ⟨hud, hdu_d.congr_deriv ?_⟩
    dsimp [du, ddu]
    have hκ_sq : κ ^ 2 = 2 * lam / (D * ((k : ℝ) + 1)) := by
      dsimp [κ]; exact Real.sq_sqrt (by positivity)
    have hs_ne : Real.sqrt (u_m ^ (k + 1) - (u x) ^ (k + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr hdiff_pos).ne'
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hD_ne : D ≠ 0 := hD.ne'
    push_cast
    calc
      -κ * (-(((k : ℝ) + 1) * (u x) ^ k *
            (-κ * Real.sqrt (u_m ^ (k + 1) - (u x) ^ (k + 1)))) /
          (2 * Real.sqrt (u_m ^ (k + 1) - (u x) ^ (k + 1))))
        = -(κ ^ 2 * ((k : ℝ) + 1) / 2) * (u x) ^ k := by
          field_simp
      _ = -((2 * lam / (D * ((k : ℝ) + 1))) * ((k : ℝ) + 1) / 2) * (u x) ^ k := by
          rw [hκ_sq]
      _ = -(lam / D) * (u x) ^ k := by field_simp
  have hode_icc : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt u (du x) (Icc 0 L) x ∧
      HasDerivWithinAt du (ddu x) (Icc 0 L) x ∧
      D * ddu x + lam * (u x) ^ k = 0 := by
    intro x hx
    refine ⟨TauCeti.hasDerivWithinAt_Icc_of_continuousOn hu_cont hdu_cont
        (fun z hz ↦ (h_interior z hz).1) hx,
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hdu_cont hddu_cont
        (fun z hz ↦ (h_interior z hz).2) hx, ?_⟩
    dsimp [ddu]
    field_simp [hD.ne']
    ring
  have hdu0 : du 0 = 0 := by
    dsimp [du, u]
    simp
  have hhalf : IsHalfLineODE D lam k L u :=
    ⟨hL, ⟨du, ddu, hode_icc, hdu0⟩, canonicalSteadyProfile_self u_m hL k, hu_pos_ico⟩
  have hint : (∫ x in (0 : ℝ)..L, u x) = 1 / 2 := by
    have hu0 : u 0 = u_m := canonicalSteadyProfile_zero u_m L k
    rw [halfLineODE_integral_eq hD hlam hhalf, hu0]
    exact hmass.symm
  rw [isSteadyState_def]
  exact ⟨hL, ⟨du, ddu, hode_icc, hdu0⟩, canonicalSteadyProfile_self u_m hL k, hu_pos_ico, hint⟩

/-- For `k ≠ 3`, there exists a unique `(L, u_m)` and unique profile on `[0, L]` solving
`IsSteadyState D lam k L u`. -/
theorem existsUnique_isSteadyState_of_ne_three {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    ∃ L u_m : ℝ, 0 < L ∧ 0 < u_m ∧
      IsSteadyState D lam k L (canonicalSteadyProfile u_m L k) ∧
      (∀ L' u', IsSteadyState D lam k L' u' →
        L' = L ∧ u' 0 = u_m ∧ EqOn u' (canonicalSteadyProfile u_m L k) (Icc 0 L)) := by
  set e : ℝ := ((3 : ℝ) - k) / 2
  have he : e ≠ 0 := by
    intro h0
    apply hk3
    have : (k : ℝ) = 3 := by dsimp [e] at h0; linarith
    exact_mod_cast this
  set A : ℝ := Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * integralI2 k
  have hA : 0 < A := mul_pos (Real.sqrt_pos.mpr (by positivity)) (integralI2_pos k)
  set u_m : ℝ := (1 / (2 * A)) ^ e⁻¹
  have hum : 0 < u_m := Real.rpow_pos_of_pos (div_pos one_pos (mul_pos two_pos hA)) _
  set L : ℝ :=
    Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - k) / 2) * integralI1 k
  have hL : 0 < L :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hum _))
      (integralI1_pos k)
  have hpow_um : u_m ^ e = 1 / (2 * A) := by
    dsimp [u_m]
    rw [← Real.rpow_mul (div_pos one_pos (mul_pos two_pos hA)).le, inv_mul_cancel₀ he,
      Real.rpow_one]
  have hmass : (1 / 2 : ℝ) =
      Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ (((3 : ℝ) - k) / 2) * integralI2 k := by
    change (1 / 2 : ℝ) = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * u_m ^ e * integralI2 k
    rw [mul_right_comm, hpow_um]
    have hI2_ne : integralI2 k ≠ 0 := (integralI2_pos k).ne'
    dsimp [A]
    field_simp
  have hss := isSteadyState_canonicalSteadyProfile hD hlam hk1 hum hmass rfl
  refine ⟨L, u_m, hL, hum, hss, ?_⟩
  intro L' u' h'
  have hum' : 0 < u' 0 := h'.peak_pos
  have hmass' := steadyState_mass_eq hD hlam h'
  have hpow' : (u' 0) ^ e = 1 / (2 * A) := by
    have h'eq : (1 / 2 : ℝ) = A * (u' 0) ^ e := by
      calc (1 / 2 : ℝ) = Real.sqrt (D * ((k : ℝ) + 1) / (2 * lam)) * (u' 0) ^ e *
          integralI2 k := hmass'
        _ = A * (u' 0) ^ e := by dsimp [A]; ring
    field_simp [hA.ne'] at h'eq ⊢
    linarith
  have hu0_eq : u' 0 = u_m := by
    have h1 := congrArg (fun t : ℝ ↦ t ^ e⁻¹) hpow'
    rw [← Real.rpow_mul hum'.le, mul_inv_cancel₀ he, Real.rpow_one] at h1
    exact h1
  have hL'_eq : L' = L := by
    rw [steadyState_halfWidth_eq hD hlam h', hu0_eq]
  refine ⟨hL'_eq, hu0_eq, ?_⟩
  have heq := steadyState_eqOn_canonicalSteadyProfile hD hlam h'
  rwa [hL'_eq, hu0_eq] at heq

/-- At `k = 3` and critical ratio `λ / D = π^2 / 2`, every peak density `u_m > 0` yields a
steady state. -/
theorem k3_canonicalSteadyProfile_isSteadyState {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hcrit : lam / D = Real.pi ^ 2 / 2) {u_m : ℝ} (hum : 0 < u_m) :
    let L :=
      Real.sqrt (D * ((3 : ℕ) + 1) / (2 * lam)) * u_m ^ (((1 : ℝ) - (3 : ℕ)) / 2) *
        integralI1 3
    0 < L ∧ IsSteadyState D lam 3 L (canonicalSteadyProfile u_m L 3) := by
  intro L
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hum _))
      (integralI1_pos 3)
  have hratio : D * ((3 : ℕ) + 1) / (2 * lam) = (2 / Real.pi) ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlamD : lam = D * (Real.pi ^ 2 / 2) := by
      rw [← hcrit]; field_simp [hD.ne']
    rw [hlamD]
    norm_num
    field_simp [hD.ne', hpi]
    ring
  have hsqrt : Real.sqrt (D * ((3 : ℕ) + 1) / (2 * lam)) = 2 / Real.pi := by
    rw [hratio, Real.sqrt_sq (by positivity)]
  have hmass : (1 / 2 : ℝ) =
      Real.sqrt (D * ((3 : ℕ) + 1) / (2 * lam)) * u_m ^ (((3 : ℝ) - (3 : ℕ)) / 2) *
        integralI2 3 := by
    rw [hsqrt, show ((3 : ℝ) - (3 : ℕ)) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      integralI2_three]
    field_simp [Real.pi_pos.ne']
    ring
  exact ⟨hL, isSteadyState_canonicalSteadyProfile hD hlam (by omega) hum hmass rfl⟩

/-- For `k = 3`, a steady state exists if and only if `λ / D = π^2 / 2`. -/
theorem k3_steadyState_exists_iff_criticalAlpha {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    (∃ L u, IsSteadyState D lam 3 L u) ↔ lam / D = Real.pi ^ 2 / 2 := by
  constructor
  · rintro ⟨L, u, h⟩
    have hmass := steadyState_mass_eq hD hlam h
    rw [show ((3 : ℝ) - (3 : ℕ)) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      integralI2_three] at hmass
    have hsqrt : Real.sqrt (D * ((3 : ℕ) + 1) / (2 * lam)) = 2 / Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi] at hmass ⊢
      linarith
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt
    rw [Real.sq_sqrt (by positivity), div_pow] at hsq
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    norm_num at hsq
    field_simp [hD.ne', hlam.ne', hpi] at hsq ⊢
    linarith
  · intro hcrit
    obtain ⟨_, hss⟩ := k3_canonicalSteadyProfile_isSteadyState hD hlam hcrit one_pos
    exact ⟨_, _, hss⟩

/-- Uniqueness of the `k = 1` cosine steady state on `[0, L]`. -/
theorem isSteadyState_k1_unique {D lam L : ℝ} (hD : 0 < D) (hlam : 0 < lam) {u : ℝ → ℝ}
    (h : IsSteadyState D lam 1 L u) :
    L = Real.pi * Real.sqrt (D / lam) / 2 ∧
      ∀ x ∈ Icc 0 L, u x = Real.cos (x / Real.sqrt (D / lam)) / (2 * Real.sqrt (D / lam)) := by
  set ℓ := Real.sqrt (D / lam)
  have hcos : IsSteadyState D lam 1 (Real.pi * ℓ / 2)
      (fun x ↦ Real.cos (x / ℓ) / (2 * ℓ)) :=
    isSteadyState_k1_cosine hD hlam
  obtain ⟨L₀, u_m, _, _, _, huniq⟩ :=
    existsUnique_isSteadyState_of_ne_three hD hlam (k := 1) (by omega) (by omega)
  obtain ⟨hL_eq, _, hu_eq⟩ := huniq L u h
  obtain ⟨hLcos_eq, _, hcos_eq⟩ :=
    huniq (Real.pi * ℓ / 2) (fun x ↦ Real.cos (x / ℓ) / (2 * ℓ)) hcos
  have hL : L = Real.pi * ℓ / 2 := hL_eq.trans hLcos_eq.symm
  refine ⟨hL, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ Icc 0 L₀ := hL_eq ▸ hx
  exact (hu_eq hx₀).trans (hcos_eq hx₀).symm

end

end Papers.arxiv_2605_29958
