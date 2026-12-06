module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_02568.Dispersion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Upper Solutions for the Travelling-Wave System

Construction, ordering of transition points `\bar\xi_1 ≤ \bar\xi_2 ≤ \bar\xi_3`, pointwise
relations (`Ī ≤ B̄`, `B̄ ≤ Ī + V̄`), piecewise-`C²` differential inequalities, and one-sided
corner derivative bounds (`dR < dL`) for `ρ ∈ (0, \bar ρ)` and `c = S(ρ)`.

## Main declarations

* `upperA1`, `upperA2`, `upperXi1`, `upperXi2`, `upperXi3`, `upperB`, `upperI`, `upperV`.
* `upperXi1_le_upperXi2`, `upperXi2_lt_upperXi3`, `upperI_le_upperB`, `upperB_le_upperI_add_upperV`.
* `upper_condition_lemma` (`\label{upper_condition_lemma}`, `main.tex:1090-1098`).
* `upperB_piecewise_props`, `upperI_piecewise_props`, `upperV_piecewise_props`.

## Source correspondence

* `main.tex:969-1363`: `\eqref{upper_definitions}`, `\eqref{uppersolutions}`, and Lemma
  `\label{upper_condition_lemma}`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2601_02568

/-! ### 1. Definitions, Transition Ordering, and Pointwise Bounds -/

/-- Upper-solution leading coefficient `A₁` for `B̄` (`main.tex:989, 1054`). -/
def upperA1 (D a c ρ : ℝ) : ℝ :=
  (c * ρ + a + 1 - D * ρ ^ 2) / ((c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2))

theorem upperA1_def (D a c ρ : ℝ) :
    upperA1 D a c ρ =
      (c * ρ + a + 1 - D * ρ ^ 2) / ((c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2)) :=
  (rfl)

/-- Upper-solution leading coefficient `A₂` for `Ī` (`main.tex:989, 1058`). -/
def upperA2 (D a c ρ : ℝ) : ℝ := 1 / (c * ρ + a - D * ρ ^ 2)

theorem upperA2_def (D a c ρ : ℝ) :
    upperA2 D a c ρ = 1 / (c * ρ + a - D * ρ ^ 2) := (rfl)

/-- Upper-solution transition point `\bar\xi_1 = ρ⁻¹ log (1 / A₁)` (`main.tex:1064`). -/
def upperXi1 (D a c ρ : ℝ) : ℝ := (1 / ρ) * Real.log (1 / upperA1 D a c ρ)

theorem upperXi1_def (D a c ρ : ℝ) :
    upperXi1 D a c ρ = (1 / ρ) * Real.log (1 / upperA1 D a c ρ) := (rfl)

/-- Upper-solution transition point `\bar\xi_2 = ρ⁻¹ log (1 / A₂)` (`main.tex:1002`). -/
def upperXi2 (D a c ρ : ℝ) : ℝ := (1 / ρ) * Real.log (1 / upperA2 D a c ρ)

theorem upperXi2_def (D a c ρ : ℝ) :
    upperXi2 D a c ρ = (1 / ρ) * Real.log (1 / upperA2 D a c ρ) := (rfl)

/-- Upper-solution transition point `\bar\xi_3 = ρ⁻¹ log (θ / γ)` (`main.tex:1002`). -/
def upperXi3 (γ θ ρ : ℝ) : ℝ := (1 / ρ) * Real.log (θ / γ)

theorem upperXi3_def (γ θ ρ : ℝ) :
    upperXi3 γ θ ρ = (1 / ρ) * Real.log (θ / γ) := (rfl)

/-- Upper solution `B̄(ξ) = min {A₁ e^{ρ ξ}, 1}` (`main.tex:989`). -/
def upperB (D a c ρ ξ : ℝ) : ℝ := min (upperA1 D a c ρ * Real.exp (ρ * ξ)) 1

theorem upperB_def (D a c ρ : ℝ) :
    upperB D a c ρ = fun ξ ↦ min (upperA1 D a c ρ * Real.exp (ρ * ξ)) 1 := (rfl)

@[simp]
theorem upperB_apply (D a c ρ ξ : ℝ) :
    upperB D a c ρ ξ = min (upperA1 D a c ρ * Real.exp (ρ * ξ)) 1 := (rfl)

/-- Upper solution `Ī(ξ) = min {A₂ e^{ρ ξ}, 1}` (`main.tex:989`). -/
def upperI (D a c ρ ξ : ℝ) : ℝ := min (upperA2 D a c ρ * Real.exp (ρ * ξ)) 1

theorem upperI_def (D a c ρ : ℝ) :
    upperI D a c ρ = fun ξ ↦ min (upperA2 D a c ρ * Real.exp (ρ * ξ)) 1 := (rfl)

@[simp]
theorem upperI_apply (D a c ρ ξ : ℝ) :
    upperI D a c ρ ξ = min (upperA2 D a c ρ * Real.exp (ρ * ξ)) 1 := (rfl)

/-- Upper solution `V̄(ξ) = min {e^{ρ ξ}, θ / γ}` (`main.tex:989`). -/
def upperV (γ θ ρ ξ : ℝ) : ℝ := min (Real.exp (ρ * ξ)) (θ / γ)

theorem upperV_def (γ θ ρ : ℝ) :
    upperV γ θ ρ = fun ξ ↦ min (Real.exp (ρ * ξ)) (θ / γ) := (rfl)

@[simp]
theorem upperV_apply (γ θ ρ ξ : ℝ) :
    upperV γ θ ρ ξ = min (Real.exp (ρ * ξ)) (θ / γ) := (rfl)

theorem continuous_upperB (D a c ρ : ℝ) : Continuous (upperB D a c ρ) := by
  rw [upperB_def]
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).min
    continuous_const

theorem continuous_upperI (D a c ρ : ℝ) : Continuous (upperI D a c ρ) := by
  rw [upperI_def]
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).min
    continuous_const

theorem continuous_upperV (γ θ ρ : ℝ) : Continuous (upperV γ θ ρ) := by
  rw [upperV_def]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).min continuous_const

theorem upperA2_pos {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    0 < upperA2 D a (speedCurve D a γ θ ρ) ρ := by
  rw [upperA2_def]
  exact one_div_pos.mpr (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1

theorem upperA1_pos {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    0 < upperA1 D a (speedCurve D a γ θ ρ) ρ := by
  obtain ⟨h1, h2, -, -⟩ := adm_bounds_of_lt_bar hD ha hγ hθ hρ
  rw [upperA1_def]
  exact div_pos (by linarith) (mul_pos h1 h2)

theorem upperA2_le_upperA1 {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    upperA2 D a (speedCurve D a γ θ ρ) ρ ≤ upperA1 D a (speedCurve D a γ θ ρ) ρ := by
  obtain ⟨h1, h2, -, -⟩ := adm_bounds_of_lt_bar hD ha hγ hθ hρ
  rw [upperA2_def, upperA1_def, div_le_div_iff₀ h1 (mul_pos h1 h2)]
  nlinarith

theorem upperA1_lt_upperA2_add_one {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    upperA1 D a (speedCurve D a γ θ ρ) ρ < upperA2 D a (speedCurve D a γ θ ρ) ρ + 1 := by
  obtain ⟨h1, h2, h3, -⟩ := adm_bounds_of_lt_bar hD ha hγ hθ hρ
  set c := speedCurve D a γ θ ρ
  change 0 < c * ρ + a - D * ρ ^ 2 at h1
  change 0 < c * ρ + 1 - D * ρ ^ 2 at h2
  change 0 < c * ρ - D * ρ ^ 2 at h3
  have hden : 0 < (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) := mul_pos h1 h2
  have hA1_eq : (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) * upperA1 D a c ρ =
      c * ρ + a + 1 - D * ρ ^ 2 := by
    rw [upperA1_def, mul_div_cancel₀ _ hden.ne']
  have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hprod : 0 < (c * ρ + a + 1 - D * ρ ^ 2) * (c * ρ - D * ρ ^ 2) :=
    mul_pos (by linarith) h3
  have hmul : (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) * upperA1 D a c ρ <
      (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) * (upperA2 D a c ρ + 1) := by
    nlinarith [hA1_eq, hA2_eq, hprod]
  exact lt_of_mul_lt_mul_left hmul hden.le

theorem upperXi1_le_upperXi2 {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    upperXi1 D a (speedCurve D a γ θ ρ) ρ ≤ upperXi2 D a (speedCurve D a γ θ ρ) ρ := by
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hA12 := upperA2_le_upperA1 hD ha hγ hθ hρ
  rw [upperXi1_def, upperXi2_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hA2 hA12))
    (one_div_le_one_div_of_le hA2 hA12)) (one_div_pos.mpr hρ.1).le

theorem upperXi2_lt_upperXi3 {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    upperXi2 D a (speedCurve D a γ θ ρ) ρ < upperXi3 γ θ ρ := by
  obtain ⟨h1, -, -, h4⟩ := adm_bounds_of_lt_bar hD ha hγ hθ hρ
  have hinv : 1 / upperA2 D a (speedCurve D a γ θ ρ) ρ =
      speedCurve D a γ θ ρ * ρ + a - D * ρ ^ 2 := by
    rw [upperA2_def, one_div_one_div]
  rw [upperXi2_def, upperXi3_def, hinv]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log h1 h4) (one_div_pos.mpr hρ.1)

private lemma mul_exp_le_iff_le_div_log {A K ρ ξ : ℝ} (hA : 0 < A) (hK : 0 < K) (hρ : 0 < ρ) :
    A * Real.exp (ρ * ξ) ≤ K ↔ ξ ≤ (1 / ρ) * Real.log (K / A) := by
  rw [← le_div_iff₀' hA]
  have hexp : Real.exp (ρ * ξ) ≤ K / A ↔ ρ * ξ ≤ Real.log (K / A) :=
    ⟨fun h ↦ by simpa using Real.log_le_log (Real.exp_pos _) h,
     fun h ↦ by simpa [Real.exp_log (div_pos hK hA)] using Real.exp_le_exp.mpr h⟩
  rw [hexp]
  constructor
  · intro h
    calc
      ξ = (1 / ρ) * (ρ * ξ) := by field_simp [hρ.ne']
      _ ≤ (1 / ρ) * Real.log (K / A) := mul_le_mul_of_nonneg_left h (one_div_pos.mpr hρ).le
  · intro h
    calc
      ρ * ξ ≤ ρ * ((1 / ρ) * Real.log (K / A)) := mul_le_mul_of_nonneg_left h hρ.le
      _ = Real.log (K / A) := by field_simp [hρ.ne']

private lemma mul_exp_eq_at_div_log {A K ρ : ℝ} (hA : 0 < A) (hK : 0 < K) (hρ : 0 < ρ) :
    A * Real.exp (ρ * ((1 / ρ) * Real.log (K / A))) = K := by
  rw [← mul_assoc, mul_one_div_cancel hρ.ne', one_mul, Real.exp_log (div_pos hK hA),
    mul_div_cancel₀ _ hA.ne']

theorem upperB_eq_exp_of_le {D a c ρ ξ : ℝ} (hA1 : 0 < upperA1 D a c ρ) (hρ : 0 < ρ)
    (hξ : ξ ≤ upperXi1 D a c ρ) :
    upperB D a c ρ ξ = upperA1 D a c ρ * Real.exp (ρ * ξ) := by
  rw [upperB_apply, min_eq_left]
  exact (mul_exp_le_iff_le_div_log hA1 zero_lt_one hρ).mpr hξ

theorem upperB_eq_one_of_ge {D a c ρ ξ : ℝ} (hA1 : 0 < upperA1 D a c ρ) (hρ : 0 < ρ)
    (hξ : upperXi1 D a c ρ ≤ ξ) :
    upperB D a c ρ ξ = 1 := by
  rw [upperB_apply, min_eq_right]
  have heq := mul_exp_eq_at_div_log hA1 zero_lt_one hρ
  rw [← upperXi1_def] at heq
  calc
    1 = upperA1 D a c ρ * Real.exp (ρ * upperXi1 D a c ρ) := heq.symm
    _ ≤ upperA1 D a c ρ * Real.exp (ρ * ξ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ hρ.le)) hA1.le

theorem upperI_eq_exp_of_le {D a c ρ ξ : ℝ} (hA2 : 0 < upperA2 D a c ρ) (hρ : 0 < ρ)
    (hξ : ξ ≤ upperXi2 D a c ρ) :
    upperI D a c ρ ξ = upperA2 D a c ρ * Real.exp (ρ * ξ) := by
  rw [upperI_apply, min_eq_left]
  exact (mul_exp_le_iff_le_div_log hA2 zero_lt_one hρ).mpr hξ

theorem upperI_eq_one_of_ge {D a c ρ ξ : ℝ} (hA2 : 0 < upperA2 D a c ρ) (hρ : 0 < ρ)
    (hξ : upperXi2 D a c ρ ≤ ξ) :
    upperI D a c ρ ξ = 1 := by
  rw [upperI_apply, min_eq_right]
  have heq := mul_exp_eq_at_div_log hA2 zero_lt_one hρ
  rw [← upperXi2_def] at heq
  calc
    1 = upperA2 D a c ρ * Real.exp (ρ * upperXi2 D a c ρ) := heq.symm
    _ ≤ upperA2 D a c ρ * Real.exp (ρ * ξ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ hρ.le)) hA2.le

theorem upperV_eq_exp_of_le {γ θ ρ ξ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hξ : ξ ≤ upperXi3 γ θ ρ) :
    upperV γ θ ρ ξ = Real.exp (ρ * ξ) := by
  rw [upperV_apply, min_eq_left]
  have h := (mul_exp_le_iff_le_div_log zero_lt_one (div_pos hθ hγ) hρ).mpr
    (by simpa [upperXi3_def] using hξ)
  simpa using h

theorem upperV_eq_const_of_ge {γ θ ρ ξ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hξ : upperXi3 γ θ ρ ≤ ξ) :
    upperV γ θ ρ ξ = θ / γ := by
  rw [upperV_apply, min_eq_right]
  have heq : Real.exp (ρ * upperXi3 γ θ ρ) = θ / γ := by
    simpa [upperXi3_def] using mul_exp_eq_at_div_log zero_lt_one (div_pos hθ hγ) hρ
  calc
    θ / γ = Real.exp (ρ * upperXi3 γ θ ρ) := heq.symm
    _ ≤ Real.exp (ρ * ξ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ hρ.le)

theorem upperB_pos {D a c ρ : ℝ} (hA1 : 0 < upperA1 D a c ρ) (ξ : ℝ) :
    0 < upperB D a c ρ ξ :=
  lt_min (mul_pos hA1 (Real.exp_pos _)) zero_lt_one

theorem upperB_le_one (D a c ρ ξ : ℝ) : upperB D a c ρ ξ ≤ 1 := min_le_right _ _

theorem upperI_pos {D a c ρ : ℝ} (hA2 : 0 < upperA2 D a c ρ) (ξ : ℝ) :
    0 < upperI D a c ρ ξ :=
  lt_min (mul_pos hA2 (Real.exp_pos _)) zero_lt_one

theorem upperI_le_one (D a c ρ ξ : ℝ) : upperI D a c ρ ξ ≤ 1 := min_le_right _ _

theorem upperV_pos {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (ρ ξ : ℝ) :
    0 < upperV γ θ ρ ξ :=
  lt_min (Real.exp_pos _) (div_pos hθ hγ)

theorem upperV_le_div (γ θ ρ ξ : ℝ) : upperV γ θ ρ ξ ≤ θ / γ := min_le_right _ _

theorem upperI_le_upperB {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) (ξ : ℝ) :
    upperI D a (speedCurve D a γ θ ρ) ρ ξ ≤ upperB D a (speedCurve D a γ θ ρ) ρ ξ := by
  have hA := upperA2_le_upperA1 hD ha hγ hθ hρ
  rw [upperI_apply, upperB_apply]
  exact min_le_min (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) le_rfl

theorem upperB_le_upperI_add_upperV {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) (ξ : ℝ) :
    upperB D a (speedCurve D a γ θ ρ) ρ ξ ≤
      upperI D a (speedCurve D a γ θ ρ) ρ ξ + upperV γ θ ρ ξ := by
  set c := speedCurve D a γ θ ρ
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hA_lt := upperA1_lt_upperA2_add_one hD ha hγ hθ hρ
  have h12 := upperXi1_le_upperXi2 hD ha hγ hθ hρ
  have h23 := upperXi2_lt_upperXi3 hD ha hγ hθ hρ
  by_cases hξ1 : ξ ≤ upperXi1 D a c ρ
  · have hξ2 : ξ ≤ upperXi2 D a c ρ := hξ1.trans h12
    have hξ3 : ξ ≤ upperXi3 γ θ ρ := hξ2.trans h23.le
    rw [upperB_eq_exp_of_le hA1 hρ.1 hξ1, upperI_eq_exp_of_le hA2 hρ.1 hξ2,
      upperV_eq_exp_of_le hγ hθ_pos hρ.1 hξ3]
    nlinarith [Real.exp_pos (ρ * ξ)]
  · push Not at hξ1
    rw [upperB_eq_one_of_ge hA1 hρ.1 hξ1.le]
    by_cases hξ2 : ξ ≤ upperXi2 D a c ρ
    · have hξ3 : ξ ≤ upperXi3 γ θ ρ := hξ2.trans h23.le
      rw [upperI_eq_exp_of_le hA2 hρ.1 hξ2, upperV_eq_exp_of_le hγ hθ_pos hρ.1 hξ3]
      have h1_eq := mul_exp_eq_at_div_log hA1 zero_lt_one hρ.1
      rw [← upperXi1_def] at h1_eq
      have hexp : Real.exp (ρ * upperXi1 D a c ρ) ≤ Real.exp (ρ * ξ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ1.le hρ.1.le)
      calc
        (1 : ℝ) = upperA1 D a c ρ * Real.exp (ρ * upperXi1 D a c ρ) := h1_eq.symm
        _ ≤ (upperA2 D a c ρ + 1) * Real.exp (ρ * upperXi1 D a c ρ) := by gcongr
        _ ≤ (upperA2 D a c ρ + 1) * Real.exp (ρ * ξ) := by gcongr
        _ = upperA2 D a c ρ * Real.exp (ρ * ξ) + Real.exp (ρ * ξ) := by ring
    · push Not at hξ2
      rw [upperI_eq_one_of_ge hA2 hρ.1 hξ2.le]
      linarith [upperV_pos hγ hθ_pos ρ ξ]

/-! ### 2. Piecewise Derivatives, Corner Conditions, and `upper_condition_lemma` -/

private lemma piecewise_min_exp_derivs {A K ρ : ℝ} (hA : 0 < A) (hK : 0 < K) (hρ : 0 < ρ) :
    let u : ℝ → ℝ := fun ξ ↦ min (A * Real.exp (ρ * ξ)) K
    let x₀ : ℝ := (1 / ρ) * Real.log (K / A)
    (∀ ξ : ℝ, ξ < x₀ →
      HasDerivAt u (ρ * A * Real.exp (ρ * ξ)) ξ ∧
        HasDerivAt (deriv u) (ρ ^ 2 * A * Real.exp (ρ * ξ)) ξ) ∧
    (∀ ξ : ℝ, x₀ < ξ → HasDerivAt u 0 ξ ∧ HasDerivAt (deriv u) 0 ξ) ∧
    HasDerivWithinAt u (ρ * K) (Iic x₀) x₀ ∧
    HasDerivWithinAt u 0 (Ici x₀) x₀ := by
  intro u x₀
  have hle_eq : ∀ ξ ≤ x₀, u ξ = A * Real.exp (ρ * ξ) := fun ξ hξ ↦
    min_eq_left ((mul_exp_le_iff_le_div_log hA hK hρ).mpr hξ)
  have hge_eq : ∀ ξ ≥ x₀, u ξ = K := fun ξ hξ ↦ min_eq_right <| by
    have heq := mul_exp_eq_at_div_log hA hK hρ
    calc
      K = A * Real.exp (ρ * x₀) := heq.symm
      _ ≤ A * Real.exp (ρ * ξ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ hρ.le)) hA.le
  have hexp_d1 : ∀ y : ℝ,
      HasDerivAt (fun t ↦ A * Real.exp (ρ * t)) (ρ * A * Real.exp (ρ * y)) y := fun y ↦ by
    refine (((hasDerivAt_id y).const_mul ρ).exp.const_mul A).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hexp_d2 : ∀ y : ℝ,
      HasDerivAt (fun t ↦ ρ * A * Real.exp (ρ * t)) (ρ ^ 2 * A * Real.exp (ρ * y)) y := fun y ↦ by
    refine (((hasDerivAt_id y).const_mul ρ).exp.const_mul (ρ * A)).congr_deriv ?_
    dsimp only [id_eq]
    ring
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_, ?_⟩
  · have hev : u =ᶠ[𝓝 ξ] fun t ↦ A * Real.exp (ρ * t) := by
      filter_upwards [Iio_mem_nhds hξ] with t ht
      exact hle_eq t ht.le
    have hd1 : HasDerivAt u (ρ * A * Real.exp (ρ * ξ)) ξ :=
      (hexp_d1 ξ).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 ξ] fun t ↦ ρ * A * Real.exp (ρ * t) := by
      filter_upwards [Iio_mem_nhds hξ] with t ht
      have hevt : u =ᶠ[𝓝 t] fun s ↦ A * Real.exp (ρ * s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hle_eq s hs.le
      exact ((hexp_d1 t).congr_of_eventuallyEq hevt).deriv
    exact ⟨hd1, (hexp_d2 ξ).congr_of_eventuallyEq hdeq⟩
  · have hev : u =ᶠ[𝓝 ξ] fun _ ↦ K := by
      filter_upwards [Ioi_mem_nhds hξ] with t ht
      exact hge_eq t ht.le
    have hd1 : HasDerivAt u 0 ξ := (hasDerivAt_const ξ K).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hξ] with t ht
      have hevt : u =ᶠ[𝓝 t] fun _ ↦ K := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hge_eq s hs.le
      exact ((hasDerivAt_const t K).congr_of_eventuallyEq hevt).deriv
    exact ⟨hd1, (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hdeq⟩
  · have heq0 : ρ * A * Real.exp (ρ * x₀) = ρ * K := by
      rw [mul_assoc, mul_exp_eq_at_div_log hA hK hρ]
    have hL := (hexp_d1 x₀).hasDerivWithinAt (s := Iic x₀)
    rw [heq0] at hL
    exact hL.congr (fun y hy ↦ hle_eq y hy) (hle_eq x₀ le_rfl)
  · exact (hasDerivAt_const x₀ K).hasDerivWithinAt.congr
      (fun y hy ↦ hge_eq y hy) (hge_eq x₀ le_rfl)

theorem upperB_piecewise_props {D a c ρ : ℝ} (hA1 : 0 < upperA1 D a c ρ) (hρ : 0 < ρ) :
    (∀ ξ ≠ upperXi1 D a c ρ,
      DifferentiableAt ℝ (upperB D a c ρ) ξ ∧
      DifferentiableAt ℝ (deriv (upperB D a c ρ)) ξ) ∧
    HasDerivWithinAt (upperB D a c ρ) ρ (Iic (upperXi1 D a c ρ)) (upperXi1 D a c ρ) ∧
    HasDerivWithinAt (upperB D a c ρ) 0 (Ici (upperXi1 D a c ρ)) (upperXi1 D a c ρ) := by
  have hp := piecewise_min_exp_derivs hA1 zero_lt_one hρ
  rw [← upperB_def, ← upperXi1_def] at hp
  refine ⟨fun ξ hne ↦ ?_, by simpa using hp.2.2.1, hp.2.2.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(hp.1 ξ h).1.differentiableAt, (hp.1 ξ h).2.differentiableAt⟩
  · exact ⟨(hp.2.1 ξ h).1.differentiableAt, (hp.2.1 ξ h).2.differentiableAt⟩

theorem upperI_piecewise_props {D a c ρ : ℝ} (hA2 : 0 < upperA2 D a c ρ) (hρ : 0 < ρ) :
    (∀ ξ ≠ upperXi2 D a c ρ,
      DifferentiableAt ℝ (upperI D a c ρ) ξ ∧
      DifferentiableAt ℝ (deriv (upperI D a c ρ)) ξ) ∧
    HasDerivWithinAt (upperI D a c ρ) ρ (Iic (upperXi2 D a c ρ)) (upperXi2 D a c ρ) ∧
    HasDerivWithinAt (upperI D a c ρ) 0 (Ici (upperXi2 D a c ρ)) (upperXi2 D a c ρ) := by
  have hp := piecewise_min_exp_derivs hA2 zero_lt_one hρ
  rw [← upperI_def, ← upperXi2_def] at hp
  refine ⟨fun ξ hne ↦ ?_, by simpa using hp.2.2.1, hp.2.2.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(hp.1 ξ h).1.differentiableAt, (hp.1 ξ h).2.differentiableAt⟩
  · exact ⟨(hp.2.1 ξ h).1.differentiableAt, (hp.2.1 ξ h).2.differentiableAt⟩

theorem upperV_piecewise_props {γ θ ρ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hρ : 0 < ρ) :
    (∀ ξ ≠ upperXi3 γ θ ρ,
      DifferentiableAt ℝ (upperV γ θ ρ) ξ ∧
      DifferentiableAt ℝ (deriv (upperV γ θ ρ)) ξ) ∧
    HasDerivWithinAt (upperV γ θ ρ) (ρ * (θ / γ)) (Iic (upperXi3 γ θ ρ)) (upperXi3 γ θ ρ) ∧
    HasDerivWithinAt (upperV γ θ ρ) 0 (Ici (upperXi3 γ θ ρ)) (upperXi3 γ θ ρ) := by
  have hp := piecewise_min_exp_derivs zero_lt_one (div_pos hθ hγ) hρ
  have hV : (fun ξ ↦ min (1 * Real.exp (ρ * ξ)) (θ / γ)) = upperV γ θ ρ := by
    ext ξ; simp [upperV_apply]
  have hx : (1 / ρ) * Real.log (θ / γ / 1) = upperXi3 γ θ ρ := by
    rw [div_one, upperXi3_def]
  rw [hV, hx] at hp
  refine ⟨fun ξ hne ↦ ?_, hp.2.2.1, hp.2.2.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(hp.1 ξ h).1.differentiableAt, (hp.1 ξ h).2.differentiableAt⟩
  · exact ⟨(hp.2.1 ξ h).1.differentiableAt, (hp.2.1 ξ h).2.differentiableAt⟩

/-- Lemma (`\label{upper_condition_lemma}`, `main.tex:1090-1098`): on all smooth pieces away
from the switch points `\bar\xi_1, \bar\xi_2, \bar\xi_3`, `(B̄, Ī, V̄)` satisfies the
differential inequalities for supersolutions of `\eqref{ODE_B}`. -/
theorem upper_condition_lemma {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    let c := speedCurve D a γ θ ρ
    let Bbar := upperB D a c ρ
    let Ibar := upperI D a c ρ
    let Vbar := upperV γ θ ρ
    (∀ ξ ≠ upperXi1 D a c ρ,
      ovtSmallF1 (Bbar ξ) (Ibar ξ) (Vbar ξ) ≤
        c * deriv Bbar ξ - D * deriv (deriv Bbar) ξ) ∧
    (∀ ξ ≠ upperXi2 D a c ρ,
      ovtSmallF2 a (Bbar ξ) (Ibar ξ) (Vbar ξ) ≤
        c * deriv Ibar ξ - D * deriv (deriv Ibar) ξ) ∧
    (∀ ξ ≠ upperXi3 γ θ ρ,
      ovtSmallF3 γ θ (Ibar ξ) (Vbar ξ) ≤
        c * deriv Vbar ξ - deriv (deriv Vbar) ξ) := by
  intro c Bbar Ibar Vbar
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have h12 := upperXi1_le_upperXi2 hD ha hγ hθ hρ
  have h23 := upperXi2_lt_upperXi3 hD ha hγ hθ hρ
  obtain ⟨h1, h2, -, -⟩ := adm_bounds_of_lt_bar hD ha hγ hθ hρ
  change 0 < c * ρ + a - D * ρ ^ 2 at h1
  change 0 < c * ρ + 1 - D * ρ ^ 2 at h2
  have hden : (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) ≠ 0 := (mul_pos h1 h2).ne'
  have hA1_eq : (c * ρ + a - D * ρ ^ 2) * (c * ρ + 1 - D * ρ ^ 2) * upperA1 D a c ρ =
      c * ρ + a + 1 - D * ρ ^ 2 := by
    rw [upperA1_def, mul_div_cancel₀ _ hden]
  have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hchar : (c * ρ + a - D * ρ ^ 2) * (c * ρ + γ - ρ ^ 2) = θ := by
    have hcr : c * ρ = lambda2 D a γ θ ρ := by
      dsimp only [c]
      rw [speedCurve_def, div_mul_cancel₀ _ hρ.1.ne']
    have hl := lambda2_char D a γ θ ρ hθ_pos.le
    rw [← hcr] at hl
    exact hl
  have hpB := piecewise_min_exp_derivs hA1 zero_lt_one hρ.1
  rw [← upperB_def, ← upperXi1_def] at hpB
  have hpI := piecewise_min_exp_derivs hA2 zero_lt_one hρ.1
  rw [← upperI_def, ← upperXi2_def] at hpI
  have hpV := piecewise_min_exp_derivs zero_lt_one (div_pos hθ_pos hγ) hρ.1
  have hVeq : (fun ξ ↦ min (1 * Real.exp (ρ * ξ)) (θ / γ)) = Vbar := by
    ext ξ; simp [Vbar, upperV_apply]
  have hxV : (1 / ρ) * Real.log (θ / γ / 1) = upperXi3 γ θ ρ := by
    rw [div_one, upperXi3_def]
  rw [hVeq, hxV] at hpV
  refine ⟨fun ξ hne ↦ ?_, fun ξ hne ↦ ?_, fun ξ hne ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hd1, hd2⟩ := hpB.1 ξ hlt
      have hξ2 : ξ ≤ upperXi2 D a c ρ := hlt.le.trans h12
      have hξ3 : ξ ≤ upperXi3 γ θ ρ := hξ2.trans h23.le
      have hBval : Bbar ξ = upperA1 D a c ρ * Real.exp (ρ * ξ) :=
        upperB_eq_exp_of_le hA1 hρ.1 hlt.le
      have hIval : Ibar ξ = upperA2 D a c ρ * Real.exp (ρ * ξ) :=
        upperI_eq_exp_of_le hA2 hρ.1 hξ2
      have hVval : Vbar ξ = Real.exp (ρ * ξ) := upperV_eq_exp_of_le hγ hθ_pos hρ.1 hξ3
      have hnonlin : Bbar ξ * (Ibar ξ + Vbar ξ - Bbar ξ) ≥ 0 :=
        mul_nonneg (upperB_pos hA1 ξ).le
          (sub_nonneg.mpr (upperB_le_upperI_add_upperV hD ha hγ hθ hρ ξ))
      have hlin : (c * ρ - D * ρ ^ 2 + 1) * upperA1 D a c ρ - upperA2 D a c ρ - 1 = 0 := by
        apply mul_left_cancel₀ h1.ne'
        rw [mul_zero]
        nlinarith [hA1_eq, hA2_eq]
      rw [hd1.deriv, hd2.deriv, ovtSmallF1_def]
      have hid : c * (ρ * upperA1 D a c ρ * Real.exp (ρ * ξ)) -
            D * (ρ ^ 2 * upperA1 D a c ρ * Real.exp (ρ * ξ)) -
            (-Bbar ξ + Bbar ξ ^ 2 - Bbar ξ * Ibar ξ - Bbar ξ * Vbar ξ + Ibar ξ + Vbar ξ) =
          Real.exp (ρ * ξ) * ((c * ρ - D * ρ ^ 2 + 1) * upperA1 D a c ρ -
            upperA2 D a c ρ - 1) + Bbar ξ * (Ibar ξ + Vbar ξ - Bbar ξ) := by
        rw [hBval, hIval, hVval]
        ring
      rw [hlin, mul_zero, zero_add] at hid
      linarith [hid, hnonlin]
    · obtain ⟨hd1, hd2⟩ := hpB.2.1 ξ hgt
      have hBval : Bbar ξ = 1 := upperB_eq_one_of_ge hA1 hρ.1 hgt.le
      rw [hd1.deriv, hd2.deriv, ovtSmallF1_def, hBval]
      ring_nf
      exact le_rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hd1, hd2⟩ := hpI.1 ξ hlt
      have hξ3 : ξ ≤ upperXi3 γ θ ρ := hlt.le.trans h23.le
      have hIval : Ibar ξ = upperA2 D a c ρ * Real.exp (ρ * ξ) :=
        upperI_eq_exp_of_le hA2 hρ.1 hlt.le
      have hVval : Vbar ξ = Real.exp (ρ * ξ) := upperV_eq_exp_of_le hγ hθ_pos hρ.1 hξ3
      have hBV : 0 ≤ Bbar ξ * Vbar ξ :=
        mul_nonneg (upperB_pos hA1 ξ).le (upperV_pos hγ hθ_pos ρ ξ).le
      have hlin : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ - 1 = 0 := by linarith [hA2_eq]
      rw [hd1.deriv, hd2.deriv, ovtSmallF2_def]
      have hid : c * (ρ * upperA2 D a c ρ * Real.exp (ρ * ξ)) -
            D * (ρ ^ 2 * upperA2 D a c ρ * Real.exp (ρ * ξ)) -
            (-a * Ibar ξ + (1 - Bbar ξ) * Vbar ξ) =
          Real.exp (ρ * ξ) * ((c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ - 1) +
            Bbar ξ * Vbar ξ := by
        rw [hIval, hVval]
        ring
      rw [hlin, mul_zero, zero_add] at hid
      linarith [hid, hBV]
    · obtain ⟨hd1, hd2⟩ := hpI.2.1 ξ hgt
      have hBval : Bbar ξ = 1 := upperB_eq_one_of_ge hA1 hρ.1 (h12.trans hgt.le)
      have hIval : Ibar ξ = 1 := upperI_eq_one_of_ge hA2 hρ.1 hgt.le
      rw [hd1.deriv, hd2.deriv, ovtSmallF2_def, hBval, hIval]
      linarith [ha.le]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hd1, hd2⟩ := hpV.1 ξ hlt
      have hVval : Vbar ξ = Real.exp (ρ * ξ) := upperV_eq_exp_of_le hγ hθ_pos hρ.1 hlt.le
      have hIle : Ibar ξ ≤ upperA2 D a c ρ * Real.exp (ρ * ξ) := by
        dsimp only [Ibar]; rw [upperI_apply]; exact min_le_left _ _
      have hθI : θ * Ibar ξ ≤ θ * (upperA2 D a c ρ * Real.exp (ρ * ξ)) :=
        mul_le_mul_of_nonneg_left hIle hθ_pos.le
      have hlin : (c * ρ + γ - ρ ^ 2) - θ * upperA2 D a c ρ = 0 := by
        apply mul_left_cancel₀ h1.ne'
        rw [mul_zero]
        nlinarith [hchar, hA2_eq]
      rw [hd1.deriv, hd2.deriv, ovtSmallF3_def, hVval]
      have hid : c * (ρ * 1 * Real.exp (ρ * ξ)) -
            (ρ ^ 2 * 1 * Real.exp (ρ * ξ)) - (θ * Ibar ξ - γ * Real.exp (ρ * ξ)) =
          Real.exp (ρ * ξ) * ((c * ρ + γ - ρ ^ 2) - θ * upperA2 D a c ρ) +
            (θ * (upperA2 D a c ρ * Real.exp (ρ * ξ)) - θ * Ibar ξ) := by
        ring
      rw [hlin, mul_zero, zero_add] at hid
      linarith [hid, hθI]
    · obtain ⟨hd1, hd2⟩ := hpV.2.1 ξ hgt
      have hIval : Ibar ξ = 1 := upperI_eq_one_of_ge hA2 hρ.1 (h23.le.trans hgt.le)
      have hVval : Vbar ξ = θ / γ := upperV_eq_const_of_ge hγ hθ_pos hρ.1 hgt.le
      rw [hd1.deriv, hd2.deriv, ovtSmallF3_def, hIval, hVval]
      have hγV : γ * (θ / γ) = θ := mul_div_cancel₀ θ hγ.ne'
      linarith

end Papers.arxiv_2601_02568
