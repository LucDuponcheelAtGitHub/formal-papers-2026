module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Kinetic Steady States and Logistic Comparison ODE (`arXiv:2601.06681v2`)

This module formalizes the finite-dimensional kinetic steady-state classification and the
logistic comparison upper bound for the non-local Klausmeier vegetation–water system from
Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06681.IsConstantSteadyState`,
  `Papers.arxiv_2601_06681.isConstantSteadyState_iff`,
  `Papers.arxiv_2601_06681.isConstantSteadyState_def`:
  the spatially uniform algebraic steady-state system `v ^ 2 * w - B * v = 0` and
  `-v ^ 2 * w - w + A = 0`.
* `Papers.arxiv_2601_06681.vStar1`, `Papers.arxiv_2601_06681.wStar1`,
  `Papers.arxiv_2601_06681.vStar2`, `Papers.arxiv_2601_06681.wStar2`,
  `Papers.arxiv_2601_06681.vStar3`, `Papers.arxiv_2601_06681.wStar3`,
  `Papers.arxiv_2601_06681.vStar4`, `Papers.arxiv_2601_06681.wStar4`:
  explicit formulas for the desert branch, the two positive branches (`A > 2B`), and the fold
  branch (`A = 2B`).
* `Papers.arxiv_2601_06681.isConstantSteadyState_unique_of_lt`,
  `Papers.arxiv_2601_06681.isConstantSteadyState_iff_of_eq`,
  `Papers.arxiv_2601_06681.isConstantSteadyState_iff_of_gt`,
  `Papers.arxiv_2601_06681.isConstantSteadyState_iff_cases`,
  `Papers.arxiv_2601_06681.exists_two_constantSteadyStates_of_eq`,
  `Papers.arxiv_2601_06681.exists_three_constantSteadyStates_of_gt`:
  complete classification and exact multiplicity of real uniform steady states for `A > 0, B > 0`.
* `Papers.arxiv_2601_06681.kinetic_deriv_vStar3_neg`:
  strict negativity of the kinetic reaction derivative `B * (1 - vStar3^2) / (1 + vStar3^2)` at
  the upper steady state when `2 * B < A`.
* `Papers.arxiv_2601_06681.logisticUpperBound`,
  `Papers.arxiv_2601_06681.hasDerivAt_logisticUpperBound`,
  `Papers.arxiv_2601_06681.logisticUpperBound_integral_identity`,
  `Papers.arxiv_2601_06681.logisticUpperBound_le_exp_of_lt`,
  `Papers.arxiv_2601_06681.tendsto_logisticUpperBound_atTop`:
  exact logistic upper-bound solution, invariant region `[0, B / R₁]`, Duhamel integral
  identity, exponential decay bound, and convergence to `0` for `nu0 < B / R1`.

## Source correspondence

* `main.tex`:
  - Section 2.2 (`\label{thm:Non-negativity}`, `\label{EQ:AprioriEsitmate_Unvariant_Region}`,
    `main.tex:326-385`) and Section 4.1 (`\label{thm:Exinction-Of-Vegetation}`,
    `main.tex:803-865`): `logisticUpperBound` and its differential/integral/asymptotic properties.
  - Section 3.1–3.2 (`\label{prp:ExistenceOfConstantSSKineticSystem}`,
    `\label{prp:nonlinearity_f_properties_at_v_star}`, `main.tex:694-791`): `IsConstantSteadyState`,
    `vStar1`–`wStar4`, classification lemmas, and `kinetic_deriv_vStar3_neg`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2601_06681

/-! ### Uniform kinetic steady-state system -/

/-- Spatially uniform (kinetic) steady-state system for the Klausmeier model:
`v ^ 2 * w - B * v = 0` and `-v ^ 2 * w - w + A = 0`. -/
def IsConstantSteadyState (A B v w : ℝ) : Prop :=
  v ^ 2 * w - B * v = 0 ∧ -v ^ 2 * w - w + A = 0

/-- Definitional characterization of `IsConstantSteadyState`. -/
theorem isConstantSteadyState_def (A B v w : ℝ) :
    IsConstantSteadyState A B v w ↔
      v ^ 2 * w - B * v = 0 ∧ -v ^ 2 * w - w + A = 0 :=
  Iff.rfl

/-- Characterization of the spatially uniform steady-state system `IsConstantSteadyState`. -/
@[simp, grind =]
theorem isConstantSteadyState_iff (A B v w : ℝ) :
    IsConstantSteadyState A B v w ↔
      v ^ 2 * w - B * v = 0 ∧ -v ^ 2 * w - w + A = 0 :=
  Iff.rfl

/-- Desert uniform steady-state vegetation component `v_{*,1} = 0`. -/
def vStar1 (_A _B : ℝ) : ℝ := 0

/-- Desert uniform steady-state water component `w_{*,1} = A`. -/
def wStar1 (A _B : ℝ) : ℝ := A

/-- Lower nontrivial uniform steady-state vegetation component `v_{*,2}` for `A > 2B`. -/
def vStar2 (A B : ℝ) : ℝ := (A - Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B)

/-- Lower nontrivial uniform steady-state water component `w_{*,2}` for `A > 2B`. -/
def wStar2 (A B : ℝ) : ℝ := 2 * B ^ 2 / (A - Real.sqrt (A ^ 2 - 4 * B ^ 2))

/-- Upper nontrivial uniform steady-state vegetation component `v_{*,3}` for `A > 2B`. -/
def vStar3 (A B : ℝ) : ℝ := (A + Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B)

/-- Upper nontrivial uniform steady-state water component `w_{*,3}` for `A > 2B`. -/
def wStar3 (A B : ℝ) : ℝ := 2 * B ^ 2 / (A + Real.sqrt (A ^ 2 - 4 * B ^ 2))

/-- Merged uniform steady-state vegetation component `v_{*,4} = 1` at `A = 2B`. -/
def vStar4 (_A _B : ℝ) : ℝ := 1

/-- Merged uniform steady-state water component `w_{*,4} = B` at `A = 2B`. -/
def wStar4 (_A B : ℝ) : ℝ := B

/-- Definitional formula for `vStar1`. -/
@[simp, grind =]
theorem vStar1_def (A B : ℝ) : vStar1 A B = 0 := rfl

/-- Definitional formula for `wStar1`. -/
@[simp, grind =]
theorem wStar1_def (A B : ℝ) : wStar1 A B = A := rfl

/-- Definitional formula for `vStar2`. -/
theorem vStar2_def (A B : ℝ) :
    vStar2 A B = (A - Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B) := rfl

/-- Definitional formula for `wStar2`. -/
theorem wStar2_def (A B : ℝ) :
    wStar2 A B = 2 * B ^ 2 / (A - Real.sqrt (A ^ 2 - 4 * B ^ 2)) := rfl

/-- Definitional formula for `vStar3`. -/
theorem vStar3_def (A B : ℝ) :
    vStar3 A B = (A + Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B) := rfl

/-- Definitional formula for `wStar3`. -/
theorem wStar3_def (A B : ℝ) :
    wStar3 A B = 2 * B ^ 2 / (A + Real.sqrt (A ^ 2 - 4 * B ^ 2)) := rfl

/-- Definitional formula for `vStar4`. -/
@[simp, grind =]
theorem vStar4_def (A B : ℝ) : vStar4 A B = 1 := rfl

/-- Definitional formula for `wStar4`. -/
@[simp, grind =]
theorem wStar4_def (A B : ℝ) : wStar4 A B = B := rfl

/-- At any uniform steady state `(v, w)`, the water density satisfies `w = A / (v ^ 2 + 1)`. -/
theorem wStar_eq_div {A B v w : ℝ} (h : IsConstantSteadyState A B v w) :
    w = A / (v ^ 2 + 1) := by
  rw [isConstantSteadyState_iff] at h
  have hpos : (0 : ℝ) < v ^ 2 + 1 := by positivity
  refine eq_div_of_mul_eq hpos.ne' ?_
  linarith [h.2]

private lemma isConstantSteadyState_iff_poly {A B v w : ℝ} :
    IsConstantSteadyState A B v w ↔
      w = A / (v ^ 2 + 1) ∧ (v = 0 ∨ B * v ^ 2 - A * v + B = 0) := by
  have hpos : v ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · intro h
    have hw : w = A / (v ^ 2 + 1) := wStar_eq_div h
    refine ⟨hw, ?_⟩
    rw [isConstantSteadyState_iff] at h
    have h1 := h.1
    rw [hw] at h1
    have hmul : -(v * (B * v ^ 2 - A * v + B)) = 0 := by
      field_simp [hpos] at h1
      linarith
    have hzero : v * (B * v ^ 2 - A * v + B) = 0 := by linarith
    exact mul_eq_zero.mp hzero
  · rintro ⟨hw, hv⟩
    rw [isConstantSteadyState_iff, hw]
    refine ⟨?_, ?_⟩
    · rcases hv with rfl | hv
      · simp
      · field_simp [hpos]
        linear_combination -v * hv
    · field_simp [hpos]
      ring

private lemma sqrt_disc_pos {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    0 < Real.sqrt (A ^ 2 - 4 * B ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  nlinarith

private lemma sqrt_disc_sq {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    Real.sqrt (A ^ 2 - 4 * B ^ 2) ^ 2 = A ^ 2 - 4 * B ^ 2 := by
  refine Real.sq_sqrt ?_
  nlinarith

private lemma sqrt_disc_lt_A {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    Real.sqrt (A ^ 2 - 4 * B ^ 2) < A := by
  have hd_pos := sqrt_disc_pos hB hAB
  have hd_sq := sqrt_disc_sq hB hAB
  have hA : 0 < A := by linarith
  nlinarith

private lemma sub_two_mul_lt_sqrt_disc {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    A - 2 * B < Real.sqrt (A ^ 2 - 4 * B ^ 2) := by
  have hd_pos := sqrt_disc_pos hB hAB
  have hd_sq := sqrt_disc_sq hB hAB
  nlinarith

/-- For `2 * B < A` and `0 < B`, the lower nontrivial steady state satisfies `0 < vStar2 A B`. -/
theorem vStar2_pos {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) : 0 < vStar2 A B := by
  rw [vStar2_def]
  have hlt := sqrt_disc_lt_A hB hAB
  exact div_pos (by linarith) (by linarith)

/-- For `2 * B < A` and `0 < B`, the lower nontrivial steady state satisfies `vStar2 A B < 1`. -/
theorem vStar2_lt_one {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) : vStar2 A B < 1 := by
  rw [vStar2_def, div_lt_one (by linarith)]
  linarith [sub_two_mul_lt_sqrt_disc hB hAB]

/-- For `2 * B < A` and `0 < B`, the upper nontrivial steady state satisfies `1 < vStar3 A B`. -/
theorem one_lt_vStar3 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) : 1 < vStar3 A B := by
  rw [vStar3_def, one_lt_div (by linarith)]
  have hd_pos := sqrt_disc_pos hB hAB
  linarith

/-- For `2 * B < A` and `0 < B`, the two positive steady-state branches are distinct. -/
theorem vStar2_ne_vStar3 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    vStar2 A B ≠ vStar3 A B :=
  (lt_trans (vStar2_lt_one hB hAB) (one_lt_vStar3 hB hAB)).ne

/-- For `2 * B < A` and `0 < B`, `vStar2 A B * wStar2 A B = B`. -/
theorem vStar2_mul_wStar2 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    vStar2 A B * wStar2 A B = B := by
  rw [vStar2_def, wStar2_def]
  have hsub : A - Real.sqrt (A ^ 2 - 4 * B ^ 2) ≠ 0 :=
    (sub_pos.mpr (sqrt_disc_lt_A hB hAB)).ne'
  field_simp [hB.ne', hsub]

/-- For `2 * B < A` and `0 < B`, `vStar3 A B * wStar3 A B = B`. -/
theorem vStar3_mul_wStar3 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    vStar3 A B * wStar3 A B = B := by
  rw [vStar3_def, wStar3_def]
  have hd_pos := sqrt_disc_pos hB hAB
  have hsum : A + Real.sqrt (A ^ 2 - 4 * B ^ 2) ≠ 0 := by linarith
  field_simp [hB.ne', hsum]

/-- `(vStar1 A B, wStar1 A B) = (0, A)` is always a uniform steady state. -/
theorem isConstantSteadyState_vStar1 (A B : ℝ) :
    IsConstantSteadyState A B (vStar1 A B) (wStar1 A B) := by
  simp

/-- At `A = 2 * B`, `(vStar4 A B, wStar4 A B) = (1, B)` is a uniform steady state. -/
theorem isConstantSteadyState_vStar4 {A B : ℝ} (hAB : A = 2 * B) :
    IsConstantSteadyState A B (vStar4 A B) (wStar4 A B) := by
  rw [isConstantSteadyState_iff, vStar4_def, wStar4_def]
  constructor <;> linarith

/-- For `2 * B < A` and `0 < B`, `(vStar2 A B, wStar2 A B)` is a uniform steady state. -/
theorem isConstantSteadyState_vStar2 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    IsConstantSteadyState A B (vStar2 A B) (wStar2 A B) := by
  have hd_sq := sqrt_disc_sq hB hAB
  have hsub : A - Real.sqrt (A ^ 2 - 4 * B ^ 2) ≠ 0 :=
    (sub_pos.mpr (sqrt_disc_lt_A hB hAB)).ne'
  rw [isConstantSteadyState_iff, vStar2_def, wStar2_def]
  constructor
  · field_simp [hB.ne', hsub]
    ring
  · field_simp [hB.ne', hsub]
    linear_combination -hd_sq

/-- For `2 * B < A` and `0 < B`, `(vStar3 A B, wStar3 A B)` is a uniform steady state. -/
theorem isConstantSteadyState_vStar3 {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    IsConstantSteadyState A B (vStar3 A B) (wStar3 A B) := by
  have hd_pos := sqrt_disc_pos hB hAB
  have hd_sq := sqrt_disc_sq hB hAB
  have hsum : A + Real.sqrt (A ^ 2 - 4 * B ^ 2) ≠ 0 := by linarith
  rw [isConstantSteadyState_iff, vStar3_def, wStar3_def]
  constructor
  · field_simp [hB.ne', hsum]
    ring
  · field_simp [hB.ne', hsum]
    linear_combination -hd_sq

/-- For `0 < A < 2 * B` and `0 < B`, `(0, A)` is the unique uniform steady state. -/
theorem isConstantSteadyState_unique_of_lt {A B v w : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A < 2 * B) :
    IsConstantSteadyState A B v w ↔ (v, w) = (0, A) := by
  rw [isConstantSteadyState_iff_poly]
  constructor
  · rintro ⟨hw, rfl | hv⟩
    · simp [hw]
    · exfalso
      have hsq : A ^ 2 < 4 * B ^ 2 := by nlinarith
      have hpos : 0 < 4 * B * (B * v ^ 2 - A * v + B) := by
        have hid : 4 * B * (B * v ^ 2 - A * v + B) =
            (2 * B * v - A) ^ 2 + (4 * B ^ 2 - A ^ 2) := by ring
        nlinarith [sq_nonneg (2 * B * v - A)]
      rw [hv, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · intro hp
    obtain ⟨hv, hw⟩ := Prod.mk.inj hp
    rw [hv, hw]
    exact ⟨by simp, Or.inl rfl⟩

/-- At `A = 2 * B` with `0 < B`, the uniform steady states are precisely `(0, A)` and `(1, B)`. -/
theorem isConstantSteadyState_iff_of_eq {A B v w : ℝ} (hB : 0 < B) (hAB : A = 2 * B) :
    IsConstantSteadyState A B v w ↔ (v, w) = (0, A) ∨ (v, w) = (1, B) := by
  rw [isConstantSteadyState_iff_poly]
  constructor
  · rintro ⟨hw, rfl | hv⟩
    · left
      simp [hw]
    · right
      have hv1 : B * (v - 1) ^ 2 = 0 := by
        rw [hAB] at hv
        linarith
      have hv_sq : (v - 1) ^ 2 = 0 := (mul_eq_zero.mp hv1).resolve_left hB.ne'
      have hv_eq : v = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
      subst hv_eq
      have hw_eq : w = B := by
        rw [hw, hAB]
        ring
      exact Prod.ext rfl hw_eq
  · rintro (hp | hp)
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hp
      rw [hv, hw]
      exact ⟨by simp, Or.inl rfl⟩
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hp
      rw [hv, hw]
      refine ⟨by rw [hAB]; ring, Or.inr ?_⟩
      rw [hAB]
      ring

/-- For `2 * B < A` and `0 < B`, the uniform steady states are precisely `(0, A)`,
`(vStar2 A B, wStar2 A B)`, and `(vStar3 A B, wStar3 A B)`. -/
theorem isConstantSteadyState_iff_of_gt {A B v w : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    IsConstantSteadyState A B v w ↔
      (v, w) = (0, A) ∨
        (v, w) = (vStar2 A B, wStar2 A B) ∨
        (v, w) = (vStar3 A B, wStar3 A B) := by
  constructor
  · intro h
    have hw : w = A / (v ^ 2 + 1) := wStar_eq_div h
    rw [isConstantSteadyState_iff_poly] at h
    rcases h.2 with rfl | hv
    · left
      simp [hw]
    · have hd_sq := sqrt_disc_sq hB hAB
      have hprod :
          (2 * B * (v - vStar2 A B)) * (2 * B * (v - vStar3 A B)) = 0 := by
        rw [vStar2_def, vStar3_def]
        have h2B : (2 * B) ≠ 0 := by linarith
        have hexpand :
            (2 * B * (v - (A - Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B))) *
              (2 * B * (v - (A + Real.sqrt (A ^ 2 - 4 * B ^ 2)) / (2 * B))) =
            (2 * B * v - A) ^ 2 - Real.sqrt (A ^ 2 - 4 * B ^ 2) ^ 2 := by
          field_simp [h2B]
          ring
        rw [hexpand, hd_sq]
        linear_combination 4 * B * hv
      rcases mul_eq_zero.mp hprod with h2 | h3
      · right; left
        have hv2 : v = vStar2 A B := by
          have : v - vStar2 A B = 0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
          linarith
        have hw2 : w = wStar2 A B := by
          have hss2 := isConstantSteadyState_vStar2 hB hAB
          rw [hw, hv2, ← wStar_eq_div hss2]
        exact Prod.ext hv2 hw2
      · right; right
        have hv3 : v = vStar3 A B := by
          have : v - vStar3 A B = 0 := (mul_eq_zero.mp h3).resolve_left (by linarith)
          linarith
        have hw3 : w = wStar3 A B := by
          have hss3 := isConstantSteadyState_vStar3 hB hAB
          rw [hw, hv3, ← wStar_eq_div hss3]
        exact Prod.ext hv3 hw3
  · rintro (hp | hp | hp)
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hp
      rw [hv, hw]
      exact isConstantSteadyState_vStar1 A B
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hp
      rw [hv, hw]
      exact isConstantSteadyState_vStar2 hB hAB
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hp
      rw [hv, hw]
      exact isConstantSteadyState_vStar3 hB hAB

/-- Complete trichotomy classification of all real uniform steady states for `A > 0` and
`B > 0`. -/
theorem isConstantSteadyState_iff_cases {A B v w : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsConstantSteadyState A B v w ↔
      (A < 2 * B ∧ (v, w) = (0, A)) ∨
        (A = 2 * B ∧ ((v, w) = (0, A) ∨ (v, w) = (1, B))) ∨
        (2 * B < A ∧ ((v, w) = (0, A) ∨
          (v, w) = (vStar2 A B, wStar2 A B) ∨
          (v, w) = (vStar3 A B, wStar3 A B))) := by
  rcases lt_trichotomy A (2 * B) with hlt | heq | hgt
  · rw [isConstantSteadyState_unique_of_lt hA hB hlt]
    constructor
    · intro h
      exact Or.inl ⟨hlt, h⟩
    · rintro (⟨_, h⟩ | ⟨he, _⟩ | ⟨hg, _⟩)
      · exact h
      · linarith
      · linarith
  · rw [isConstantSteadyState_iff_of_eq hB heq]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨heq, h⟩)
    · rintro (⟨hl, _⟩ | ⟨_, h⟩ | ⟨hg, _⟩)
      · linarith
      · exact h
      · linarith
  · rw [isConstantSteadyState_iff_of_gt hB hgt]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨hgt, h⟩)
    · rintro (⟨hl, _⟩ | ⟨he, _⟩ | ⟨_, h⟩)
      · linarith
      · linarith
      · exact h

/-- At `A = 2 * B` with `0 < B`, there exist exactly two distinct real uniform steady states. -/
theorem exists_two_constantSteadyStates_of_eq {A B : ℝ} (hB : 0 < B) (hAB : A = 2 * B) :
    ∃ s₁ s₂ : ℝ × ℝ, s₁ ≠ s₂ ∧
      ∀ p : ℝ × ℝ, IsConstantSteadyState A B p.1 p.2 ↔ p = s₁ ∨ p = s₂ := by
  refine ⟨(0, A), (1, B), ?_, ?_⟩
  · intro h
    have : (0 : ℝ) = 1 := (Prod.mk.inj h).1
    norm_num at this
  · intro p
    exact isConstantSteadyState_iff_of_eq hB hAB

/-- For `2 * B < A` and `0 < B`, there exist exactly three distinct real uniform steady states. -/
theorem exists_three_constantSteadyStates_of_gt {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    ∃ s₁ s₂ s₃ : ℝ × ℝ, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
      ∀ p : ℝ × ℝ, IsConstantSteadyState A B p.1 p.2 ↔ p = s₁ ∨ p = s₂ ∨ p = s₃ := by
  refine ⟨(0, A), (vStar2 A B, wStar2 A B), (vStar3 A B, wStar3 A B), ?_, ?_, ?_, ?_⟩
  · intro h
    have hv : (0 : ℝ) = vStar2 A B := (Prod.mk.inj h).1
    linarith [vStar2_pos hB hAB]
  · intro h
    have hv : (0 : ℝ) = vStar3 A B := (Prod.mk.inj h).1
    linarith [one_lt_vStar3 hB hAB]
  · intro h
    exact vStar2_ne_vStar3 hB hAB (Prod.mk.inj h).1
  · intro p
    exact isConstantSteadyState_iff_of_gt hB hAB

/-- Algebraic identity for the linearized reaction derivative at `vStar3 A B`. -/
theorem kinetic_deriv_vStar3_eq {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    2 * vStar3 A B * wStar3 A B +
      vStar3 A B ^ 2 * (-(2 * B / (vStar3 A B ^ 2 + 1))) - B =
      B * (1 - vStar3 A B ^ 2) / (1 + vStar3 A B ^ 2) := by
  have hmul : vStar3 A B * wStar3 A B = B := vStar3_mul_wStar3 hB hAB
  have hpos : (vStar3 A B ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  calc
    2 * vStar3 A B * wStar3 A B +
        vStar3 A B ^ 2 * (-(2 * B / (vStar3 A B ^ 2 + 1))) - B
      = 2 * (vStar3 A B * wStar3 A B) +
          vStar3 A B ^ 2 * (-(2 * B / (vStar3 A B ^ 2 + 1))) - B := by ring
    _ = 2 * B + vStar3 A B ^ 2 * (-(2 * B / (vStar3 A B ^ 2 + 1))) - B := by rw [hmul]
    _ = B * (1 - vStar3 A B ^ 2) / (1 + vStar3 A B ^ 2) := by
        field_simp [hpos]
        ring

/-- For `2 * B < A` and `0 < B`, the kinetic reaction derivative at `(vStar3 A B, wStar3 A B)` is
strictly negative. -/
theorem kinetic_deriv_vStar3_neg {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    B * (1 - vStar3 A B ^ 2) / (1 + vStar3 A B ^ 2) < 0 := by
  have hv : 1 < vStar3 A B := one_lt_vStar3 hB hAB
  have hv2 : 1 < vStar3 A B ^ 2 := by nlinarith
  have hnum : B * (1 - vStar3 A B ^ 2) < 0 := mul_neg_of_pos_of_neg hB (by linarith)
  have hden : 0 < 1 + vStar3 A B ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-! ### Logistic comparison ODE -/

/-- Closed-form solution of the logistic comparison ODE `ν' = R1 * ν ^ 2 - B * ν` with
initial value `nu0`. -/
def logisticUpperBound (R1 B nu0 t : ℝ) : ℝ :=
  (B * nu0) / (R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t))

/-- Definitional formula for `logisticUpperBound`. -/
theorem logisticUpperBound_def (R1 B nu0 t : ℝ) :
    logisticUpperBound R1 B nu0 t =
      (B * nu0) / (R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t)) :=
  rfl

/-- For `0 < R1`, `0 < B`, and `0 ≤ nu0 ≤ B / R1`, the denominator of `logisticUpperBound` is
strictly positive for every `t : ℝ`. -/
theorem logisticUpperBound_denom_pos {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_le : nu0 ≤ B / R1) (t : ℝ) :
    0 < R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t) := by
  have hle : R1 * nu0 ≤ B := (le_div_iff₀' hR1).mp hnu0_le
  rcases eq_or_lt_of_le hnu0 with rfl | hnu0_pos
  · simp only [mul_zero, zero_add, sub_zero]
    exact mul_pos hB (Real.exp_pos _)
  · have h1 : 0 < R1 * nu0 := mul_pos hR1 hnu0_pos
    have h2 : 0 ≤ (B - R1 * nu0) * Real.exp (B * t) :=
      mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
    linarith

/-- At `t = 0`, `logisticUpperBound R1 B nu0 0` equals `nu0` whenever `B ≠ 0`. -/
@[simp]
theorem logisticUpperBound_zero {R1 B nu0 : ℝ} (hB : B ≠ 0) :
    logisticUpperBound R1 B nu0 0 = nu0 := by
  rw [logisticUpperBound_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hB]
  ring

/-- On the invariant region `nu0 ∈ [0, B / R1]`, `logisticUpperBound` is nonnegative. -/
theorem logisticUpperBound_nonneg {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_le : nu0 ≤ B / R1) (t : ℝ) :
    0 ≤ logisticUpperBound R1 B nu0 t :=
  div_nonneg (mul_nonneg hB.le hnu0)
    (logisticUpperBound_denom_pos hR1 hB hnu0 hnu0_le t).le

/-- On the invariant region `nu0 ∈ [0, B / R1]`, `logisticUpperBound` stays bounded above by
`B / R1`. -/
theorem logisticUpperBound_le {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_le : nu0 ≤ B / R1) (t : ℝ) :
    logisticUpperBound R1 B nu0 t ≤ B / R1 := by
  rw [logisticUpperBound_def,
    div_le_div_iff₀ (logisticUpperBound_denom_pos hR1 hB hnu0 hnu0_le t) hR1]
  have hle : R1 * nu0 ≤ B := (le_div_iff₀' hR1).mp hnu0_le
  have hexp : 0 ≤ (B - R1 * nu0) * Real.exp (B * t) :=
    mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
  nlinarith

/-- When `nu0 < B / R1`, `logisticUpperBound` remains strictly below `B / R1`. -/
theorem logisticUpperBound_lt_of_lt {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_lt : nu0 < B / R1) (t : ℝ) :
    logisticUpperBound R1 B nu0 t < B / R1 := by
  rw [logisticUpperBound_def,
    div_lt_div_iff₀ (logisticUpperBound_denom_pos hR1 hB hnu0 hnu0_lt.le t) hR1]
  have hlt : R1 * nu0 < B := (lt_div_iff₀' hR1).mp hnu0_lt
  have hexp : 0 < (B - R1 * nu0) * Real.exp (B * t) :=
    mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)
  nlinarith

/-- When `nu0 = B / R1`, `logisticUpperBound` is constant equal to `B / R1`. -/
theorem logisticUpperBound_eq_of_eq {R1 B t : ℝ} (hR1 : R1 ≠ 0) (hB : B ≠ 0) :
    logisticUpperBound R1 B (B / R1) t = B / R1 := by
  rw [logisticUpperBound_def]
  field_simp [hR1, hB]
  ring

/-- `logisticUpperBound R1 B nu0` solves the ODE `ν'(t) = R1 * ν(t) ^ 2 - B * ν(t)` at every
`t : ℝ`. -/
theorem hasDerivAt_logisticUpperBound {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_le : nu0 ≤ B / R1) (t : ℝ) :
    HasDerivAt (logisticUpperBound R1 B nu0)
      (R1 * (logisticUpperBound R1 B nu0 t) ^ 2 - B * logisticUpperBound R1 B nu0 t) t := by
  have hden_pos := logisticUpperBound_denom_pos hR1 hB hnu0 hnu0_le t
  have hlin : HasDerivAt (fun s : ℝ => B * s) B t := by
    simpa using (hasDerivAt_id t).const_mul B
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (B * s)) (Real.exp (B * t) * B) t :=
    hlin.exp
  have hden :
      HasDerivAt (fun s : ℝ => R1 * nu0 + (B - R1 * nu0) * Real.exp (B * s))
        ((B - R1 * nu0) * (Real.exp (B * t) * B)) t :=
    (hexp.const_mul (B - R1 * nu0)).const_add (R1 * nu0)
  have hquot := (hasDerivAt_const t (B * nu0)).div hden hden_pos.ne'
  change HasDerivAt
    ((fun _ : ℝ => B * nu0) / fun s : ℝ => R1 * nu0 + (B - R1 * nu0) * Real.exp (B * s))
    (R1 * (logisticUpperBound R1 B nu0 t) ^ 2 - B * logisticUpperBound R1 B nu0 t) t
  convert hquot using 1
  rw [logisticUpperBound_def]
  field_simp [hden_pos.ne']
  ring

/-- Duhamel-style integral identity satisfied by `logisticUpperBound` on `[0, t]`. -/
theorem logisticUpperBound_integral_identity {R1 B nu0 d_v t : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_le : nu0 ≤ B / R1) (ht : 0 ≤ t) :
    Real.exp (-(d_v + B) * t) * nu0 +
      ∫ s in Set.Ioc 0 t,
        Real.exp (-(d_v + B) * (t - s)) *
          (d_v * logisticUpperBound R1 B nu0 s +
            R1 * (logisticUpperBound R1 B nu0 s) ^ 2) =
      logisticUpperBound R1 B nu0 t := by
  let u : ℝ → ℝ := logisticUpperBound R1 B nu0
  let g : ℝ → ℝ := fun s => Real.exp ((d_v + B) * s) * u s
  let g' : ℝ → ℝ := fun s =>
    Real.exp ((d_v + B) * s) * (d_v * u s + R1 * (u s) ^ 2)
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro s
    exact (hasDerivAt_logisticUpperBound hR1 hB hnu0 hnu0_le s).continuousAt
  have hg'_cont : Continuous g' := by
    refine Continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) ?_
    exact (continuous_const.mul hu_cont).add (continuous_const.mul (hu_cont.pow 2))
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt g (g' s) s := by
    intro s _
    have hexp :
        HasDerivAt (fun r : ℝ => Real.exp ((d_v + B) * r))
          (Real.exp ((d_v + B) * s) * (d_v + B)) s := by
      have hl : HasDerivAt (fun r : ℝ => (d_v + B) * r) (d_v + B) s := by
        simpa using (hasDerivAt_id s).const_mul (d_v + B)
      exact hl.exp
    have hu_deriv := hasDerivAt_logisticUpperBound hR1 hB hnu0 hnu0_le s
    convert hexp.mul hu_deriv using 1
    dsimp [g']
    ring
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable 0 t)
  have hmul := congrArg (fun x => Real.exp (-(d_v + B) * t) * x) hint
  have hlhs :
      Real.exp (-(d_v + B) * t) * (∫ s in (0 : ℝ)..t, g' s) =
        ∫ s in Set.Ioc 0 t,
          Real.exp (-(d_v + B) * (t - s)) * (d_v * u s + R1 * (u s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    dsimp [g']
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrhs :
      Real.exp (-(d_v + B) * t) * (g t - g 0) = u t - Real.exp (-(d_v + B) * t) * nu0 := by
    dsimp [g]
    have hu0 : u 0 = nu0 := logisticUpperBound_zero hB.ne'
    have hexp0 : -(d_v + B) * t + (d_v + B) * t = 0 := by ring
    rw [hu0, mul_zero, Real.exp_zero, one_mul, mul_sub, ← mul_assoc, ← Real.exp_add, hexp0,
      Real.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Exponential decay bound for `logisticUpperBound` whenever `nu0 < B / R1`. -/
theorem logisticUpperBound_le_exp_of_lt {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0 : 0 ≤ nu0) (hnu0_lt : nu0 < B / R1) (t : ℝ) :
    logisticUpperBound R1 B nu0 t ≤
      (B * nu0 / (B - R1 * nu0)) * Real.exp (-B * t) := by
  have hlt : R1 * nu0 < B := (lt_div_iff₀' hR1).mp hnu0_lt
  have hsub : 0 < B - R1 * nu0 := sub_pos.mpr hlt
  have hden_pos : 0 < (B - R1 * nu0) * Real.exp (B * t) :=
    mul_pos hsub (Real.exp_pos _)
  have hden_le :
      (B - R1 * nu0) * Real.exp (B * t) ≤ R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t) := by
    have : 0 ≤ R1 * nu0 := mul_nonneg hR1.le hnu0
    linarith
  have hexp_neg : Real.exp (-B * t) = (Real.exp (B * t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [logisticUpperBound_def]
  calc
    (B * nu0) / (R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t))
      ≤ (B * nu0) / ((B - R1 * nu0) * Real.exp (B * t)) :=
        div_le_div_of_nonneg_left (mul_nonneg hB.le hnu0) hden_pos hden_le
    _ = (B * nu0 / (B - R1 * nu0)) * Real.exp (-B * t) := by
        rw [hexp_neg]
        field_simp [hsub.ne']

/-- When `nu0 < B / R1`, `logisticUpperBound R1 B nu0 t` converges to `0` as `t → ∞`. -/
theorem tendsto_logisticUpperBound_atTop {R1 B nu0 : ℝ}
    (hR1 : 0 < R1) (hB : 0 < B) (hnu0_lt : nu0 < B / R1) :
    Tendsto (logisticUpperBound R1 B nu0) atTop (𝓝 0) := by
  have hlt : R1 * nu0 < B := (lt_div_iff₀' hR1).mp hnu0_lt
  have hsub : 0 < B - R1 * nu0 := sub_pos.mpr hlt
  have hexp : Tendsto (fun t : ℝ => Real.exp (B * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hB)
  have hden : Tendsto (fun t : ℝ => R1 * nu0 + (B - R1 * nu0) * Real.exp (B * t)) atTop atTop :=
    tendsto_const_nhds.add_atTop (hexp.const_mul_atTop hsub)
  exact tendsto_const_nhds.div_atTop hden

end Papers.arxiv_2601_06681
