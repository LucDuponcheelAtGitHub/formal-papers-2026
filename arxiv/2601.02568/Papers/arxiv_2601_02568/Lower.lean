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
public import Papers.arxiv_2601_02568.Upper

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lower Solutions, Discrepancy Counterexamples, and Repaired Bounds

Definitions, piecewise-`C²` differential inequalities, strict corner jump bounds (`dL < dR`),
counterexamples for `main.tex:1027/1370`, `1386`, and `1608-1618`, and tightened `κ`
existence giving `I̲ ≤ Ī`, `V̲ ≤ V̄`, and `c I̲' - D I̲'' ≤ -a I̲ + (1 - B̄) V̲`.

## Main declarations

* `lowerB2`, `lowerRatioR`, `lowerXi2`, `lowerXi3`, `lowerB`, `lowerI`, `lowerV`.
* `lowerI_piecewise_props`, `lowerV_piecewise_props`.
* `lower_piecewise_sign_counterexample`, `lower_condition_missing_D_counterexample`,
  `lower_condition_step5_counterexample`.
* `lower_condition_lemma`, `exists_tight_kappa`, `lowerI_le_upperI`, `lowerV_le_upperV`,
  `lower_condition_I_sharp`.

## Source correspondence

* `main.tex:991-1035, 1364-1639`: `\eqref{lower_definitions}`, `\eqref{lowersolutions2}`,
  and Lemma `\label{lower_lemma_inequalitoes}`.

## Formalization notes

* `main.tex:1027, 1370` (`\eqref{lowersolutions}`, `\eqref{lowersolutions2}`): the piecewise
  display prints `ξ ≥ \underline\xi_2` instead of `ξ ≤ \underline\xi_2` for the positive
  branch of `I̲` (`lower_piecewise_sign_counterexample`).
* `main.tex:1386` (`\eqref{lower_lemma_inequalitoes}`): diffusion coefficient `D` is omitted in
  `c I̲' - I̲'' ≤ -a I̲ + (1 - B̲) V̲` (`lower_condition_missing_D_counterexample` at `D = 2`).
* `main.tex:1608-1618` (Step 5): dropping `-\underline V` leads to the false claim
  `c I̲' - D I̲'' + a I̲ ≤ 0` (`lower_condition_step5_counterexample`). The repaired proof keeps
  `-\underline V` so the `κ e^{ρ ξ}` terms cancel exactly.
* `main.tex:1382, 1844`: proving `T₂[(B, I, V)] ≥ I̲` for all `(B, I, V) ∈ Γ̃` requires
  `c I̲' - D I̲'' ≤ -a I̲ + (1 - B̄) V̲`, guaranteed by choosing `ε < ρ` and `κ` sufficiently
  small (`A₁ e^{ρ \underline\xi_3} ≤ R - 1`; `exists_tight_kappa`, `lower_condition_I_sharp`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2601_02568

/-! ### 1. Definitions and Elementary Bounds -/

/-- Lower-solution subtrahend coefficient `B₂ = (c_ε (ρ + ε) + a - D (ρ + ε)²)⁻¹`. -/
def lowerB2 (D a c_eps ρ ε : ℝ) : ℝ :=
  1 / (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2)

theorem lowerB2_def (D a c_eps ρ ε : ℝ) :
    lowerB2 D a c_eps ρ ε = 1 / (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2) := (rfl)

/-- Ratio `R = (c (ρ + ε) + a - D (ρ + ε)²) / (c_ε (ρ + ε) + a - D (ρ + ε)²)`. -/
def lowerRatioR (D a c c_eps ρ ε : ℝ) : ℝ :=
  (c * (ρ + ε) + a - D * (ρ + ε) ^ 2) / (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2)

theorem lowerRatioR_def (D a c c_eps ρ ε : ℝ) :
    lowerRatioR D a c c_eps ρ ε =
      (c * (ρ + ε) + a - D * (ρ + ε) ^ 2) / (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2) := (rfl)

/-- Switch point `\underline\xi_2 = ε⁻¹ log (κ A₂ / B₂)` (`main.tex:1002`). -/
def lowerXi2 (D a c c_eps ρ ε κ : ℝ) : ℝ :=
  (1 / ε) * Real.log (κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε)

theorem lowerXi2_def (D a c c_eps ρ ε κ : ℝ) :
    lowerXi2 D a c c_eps ρ ε κ =
      (1 / ε) * Real.log (κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε) := (rfl)

/-- Switch point `\underline\xi_3 = ε⁻¹ log κ` (`main.tex:1002`). -/
def lowerXi3 (ε κ : ℝ) : ℝ := (1 / ε) * Real.log κ

theorem lowerXi3_def (ε κ : ℝ) : lowerXi3 ε κ = (1 / ε) * Real.log κ := (rfl)

/-- Lower solution `B̲ ≡ 0` (`main.tex:993`). -/
def lowerB (_ξ : ℝ) : ℝ := 0

theorem lowerB_def : lowerB = fun _ : ℝ ↦ (0 : ℝ) := (rfl)

@[simp]
theorem lowerB_apply (ξ : ℝ) : lowerB ξ = 0 := (rfl)

/-- Lower solution `I̲(ξ) = max {κ A₂ e^{ρ ξ} - B₂ e^{(ρ + ε) ξ}, 0}` (`main.tex:993`). -/
def lowerI (D a c c_eps ρ ε κ ξ : ℝ) : ℝ :=
  max (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
    lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) 0

theorem lowerI_def (D a c c_eps ρ ε κ : ℝ) :
    lowerI D a c c_eps ρ ε κ = fun ξ ↦
      max (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
        lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) 0 := (rfl)

@[simp]
theorem lowerI_apply (D a c c_eps ρ ε κ ξ : ℝ) :
    lowerI D a c c_eps ρ ε κ ξ =
      max (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
        lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) 0 := (rfl)

/-- Lower solution `V̲(ξ) = max {κ e^{ρ ξ} - e^{(ρ + ε) ξ}, 0}` (`main.tex:994`). -/
def lowerV (ρ ε κ ξ : ℝ) : ℝ :=
  max (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) 0

theorem lowerV_def (ρ ε κ : ℝ) :
    lowerV ρ ε κ = fun ξ ↦ max (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) 0 := (rfl)

@[simp]
theorem lowerV_apply (ρ ε κ ξ : ℝ) :
    lowerV ρ ε κ ξ = max (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) 0 := (rfl)

theorem continuous_lowerB : Continuous lowerB := continuous_const

theorem continuous_lowerI (D a c c_eps ρ ε κ : ℝ) :
    Continuous (lowerI D a c c_eps ρ ε κ) := by
  rw [lowerI_def]
  exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).max
    continuous_const

theorem continuous_lowerV (ρ ε κ : ℝ) : Continuous (lowerV ρ ε κ) := by
  rw [lowerV_def]
  exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).max continuous_const

theorem lowerI_nonneg (D a c c_eps ρ ε κ ξ : ℝ) :
    0 ≤ lowerI D a c c_eps ρ ε κ ξ := le_max_right _ _

theorem lowerV_nonneg (ρ ε κ ξ : ℝ) : 0 ≤ lowerV ρ ε κ ξ := le_max_right _ _

theorem lowerB2_pos {D a γ θ ρ ε : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    0 < lowerB2 D a (speedCurve D a γ θ (ρ + ε)) ρ ε := by
  rw [lowerB2_def]
  exact one_div_pos.mpr (adm_bounds_of_lt_bar hD ha hγ hθ hρε).1

theorem one_lt_lowerRatioR {D a γ θ ρ ε : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ) :
    1 < lowerRatioR D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε := by
  set c := speedCurve D a γ θ ρ
  set c_eps := speedCurve D a γ θ (ρ + ε)
  have hden := (adm_bounds_of_lt_bar hD ha hγ hθ hρε).1
  change 0 < c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2 at hden
  rw [lowerRatioR_def, one_lt_div hden]
  have hmul : c_eps * (ρ + ε) < c * (ρ + ε) := mul_lt_mul_of_pos_right hc_lt hρε.1
  linarith

theorem lowerXi3_neg {ε κ : ℝ} (hε : 0 < ε) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    lowerXi3 ε κ < 0 := by
  rw [lowerXi3_def]
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hε) (Real.log_neg hκ0 hκ1)

theorem lowerXi2_neg {D a c c_eps ρ ε κ : ℝ} (hε : 0 < ε) (hA2 : 0 < upperA2 D a c ρ)
    (hB2 : 0 < lowerB2 D a c_eps ρ ε) (hκ0 : 0 < κ)
    (hκ : κ < lowerB2 D a c_eps ρ ε / upperA2 D a c ρ) :
    lowerXi2 D a c c_eps ρ ε κ < 0 := by
  have hpos : 0 < κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε := by positivity
  have hlt1 : κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε < 1 := by
    rw [div_lt_one hB2]
    exact (lt_div_iff₀ hA2).mp hκ
  rw [lowerXi2_def]
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hε) (Real.log_neg hpos hlt1)

/-! ### 2. Piecewise Formulas, Derivatives, and Strict Corners (`dL < dR`) -/

private lemma exp_sub_exp_nonneg_iff {A B : ℝ} (ρ : ℝ) {ε ξ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hε : 0 < ε) :
    0 ≤ A * Real.exp (ρ * ξ) - B * Real.exp ((ρ + ε) * ξ) ↔
      ξ ≤ (1 / ε) * Real.log (A / B) := by
  have hid : A * Real.exp (ρ * ξ) - B * Real.exp ((ρ + ε) * ξ) =
      Real.exp (ρ * ξ) * (A - B * Real.exp (ε * ξ)) := by
    rw [add_mul, Real.exp_add]
    ring
  rw [hid, mul_nonneg_iff_of_pos_left (Real.exp_pos _), sub_nonneg, ← le_div_iff₀' hB,
    ← Real.log_le_log_iff (Real.exp_pos _) (div_pos hA hB), Real.log_exp]
  constructor
  · intro h
    calc
      ξ = (1 / ε) * (ε * ξ) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * Real.log (A / B) := mul_le_mul_of_nonneg_left h (one_div_pos.mpr hε).le
  · intro h
    calc
      ε * ξ ≤ ε * ((1 / ε) * Real.log (A / B)) := mul_le_mul_of_nonneg_left h hε.le
      _ = Real.log (A / B) := by field_simp [hε.ne']

private lemma piecewise_max_sub_exp_derivs {A B : ℝ} (ρ : ℝ) {ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hε : 0 < ε) :
    let u : ℝ → ℝ := fun ξ ↦ max (A * Real.exp (ρ * ξ) - B * Real.exp ((ρ + ε) * ξ)) 0
    let x₀ : ℝ := (1 / ε) * Real.log (A / B)
    (∀ ξ : ℝ, ξ < x₀ →
      HasDerivAt u (ρ * A * Real.exp (ρ * ξ) - (ρ + ε) * B * Real.exp ((ρ + ε) * ξ)) ξ ∧
        HasDerivAt (deriv u)
          (ρ ^ 2 * A * Real.exp (ρ * ξ) - (ρ + ε) ^ 2 * B * Real.exp ((ρ + ε) * ξ)) ξ) ∧
    (∀ ξ : ℝ, x₀ < ξ → HasDerivAt u 0 ξ ∧ HasDerivAt (deriv u) 0 ξ) ∧
    HasDerivWithinAt u (-ε * B * Real.exp ((ρ + ε) * x₀)) (Iic x₀) x₀ ∧
    HasDerivWithinAt u 0 (Ici x₀) x₀ := by
  intro u x₀
  have hle_eq : ∀ ξ ≤ x₀, u ξ = A * Real.exp (ρ * ξ) - B * Real.exp ((ρ + ε) * ξ) := fun ξ hξ ↦
    max_eq_left ((exp_sub_exp_nonneg_iff ρ hA hB hε).mpr hξ)
  have hge_eq : ∀ ξ ≥ x₀, u ξ = 0 := fun ξ hξ ↦ max_eq_right <| by
    by_cases heq : ξ = x₀
    · subst heq
      have heps : Real.exp (ε * x₀) = A / B := by
        dsimp only [x₀]
        rw [← mul_assoc, mul_one_div_cancel hε.ne', one_mul, Real.exp_log (div_pos hA hB)]
      have hBA : B * (Real.exp (ρ * x₀) * (A / B)) = A * Real.exp (ρ * x₀) := by
        calc
          B * (Real.exp (ρ * x₀) * (A / B)) = Real.exp (ρ * x₀) * (B * (A / B)) := by ring
          _ = Real.exp (ρ * x₀) * A := by rw [mul_div_cancel₀ _ hB.ne']
          _ = A * Real.exp (ρ * x₀) := by ring
      rw [add_mul, Real.exp_add, heps, hBA, sub_self]
    · have hnot : ¬ ξ ≤ x₀ := not_le.mpr (lt_of_le_of_ne hξ (Ne.symm heq))
      exact le_of_not_ge fun h ↦ hnot ((exp_sub_exp_nonneg_iff ρ hA hB hε).mp h)
  have hd1_fn : ∀ y : ℝ,
      HasDerivAt (fun t ↦ A * Real.exp (ρ * t) - B * Real.exp ((ρ + ε) * t))
        (ρ * A * Real.exp (ρ * y) - (ρ + ε) * B * Real.exp ((ρ + ε) * y)) y := fun y ↦ by
    have h1 := (((hasDerivAt_id y).const_mul ρ).exp.const_mul A)
    have h2 := (((hasDerivAt_id y).const_mul (ρ + ε)).exp.const_mul B)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hd2_fn : ∀ y : ℝ,
      HasDerivAt (fun t ↦ ρ * A * Real.exp (ρ * t) - (ρ + ε) * B * Real.exp ((ρ + ε) * t))
        (ρ ^ 2 * A * Real.exp (ρ * y) - (ρ + ε) ^ 2 * B * Real.exp ((ρ + ε) * y)) y := fun y ↦ by
    have h1 := (((hasDerivAt_id y).const_mul ρ).exp.const_mul (ρ * A))
    have h2 := (((hasDerivAt_id y).const_mul (ρ + ε)).exp.const_mul ((ρ + ε) * B))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id_eq]
    ring
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_, ?_⟩
  · have hev : u =ᶠ[𝓝 ξ] fun t ↦ A * Real.exp (ρ * t) - B * Real.exp ((ρ + ε) * t) := by
      filter_upwards [Iio_mem_nhds hξ] with t ht
      exact hle_eq t ht.le
    have hu1 := (hd1_fn ξ).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 ξ]
        fun t ↦ ρ * A * Real.exp (ρ * t) - (ρ + ε) * B * Real.exp ((ρ + ε) * t) := by
      filter_upwards [Iio_mem_nhds hξ] with t ht
      have hevt : u =ᶠ[𝓝 t] fun s ↦ A * Real.exp (ρ * s) - B * Real.exp ((ρ + ε) * s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hle_eq s hs.le
      exact ((hd1_fn t).congr_of_eventuallyEq hevt).deriv
    exact ⟨hu1, (hd2_fn ξ).congr_of_eventuallyEq hdeq⟩
  · have hev : u =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hξ] with t ht
      exact hge_eq t ht.le
    have hu1 : HasDerivAt u 0 ξ := (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hξ] with t ht
      have hevt : u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hge_eq s hs.le
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hevt).deriv
    exact ⟨hu1, (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hdeq⟩
  · have heps : Real.exp (ε * x₀) = A / B := by
      dsimp only [x₀]
      rw [← mul_assoc, mul_one_div_cancel hε.ne', one_mul, Real.exp_log (div_pos hA hB)]
    have heq_x0 : A * Real.exp (ρ * x₀) = B * Real.exp ((ρ + ε) * x₀) := by
      rw [add_mul, Real.exp_add, heps]
      calc
        A * Real.exp (ρ * x₀) = Real.exp (ρ * x₀) * A := by ring
        _ = Real.exp (ρ * x₀) * (B * (A / B)) := by rw [mul_div_cancel₀ _ hB.ne']
        _ = B * (Real.exp (ρ * x₀) * (A / B)) := by ring
    have hval : ρ * A * Real.exp (ρ * x₀) - (ρ + ε) * B * Real.exp ((ρ + ε) * x₀) =
        -ε * B * Real.exp ((ρ + ε) * x₀) := by
      linear_combination ρ * heq_x0
    have hL : HasDerivWithinAt (fun t ↦ A * Real.exp (ρ * t) - B * Real.exp ((ρ + ε) * t))
        (-ε * B * Real.exp ((ρ + ε) * x₀)) (Iic x₀) x₀ := by
      rw [← hval]
      exact (hd1_fn x₀).hasDerivWithinAt
    exact hL.congr (fun y hy ↦ hle_eq y hy) (hle_eq x₀ le_rfl)
  · exact (hasDerivAt_const x₀ (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ hge_eq y hy) (hge_eq x₀ le_rfl)

theorem lowerI_eq_exp_of_le {D a c c_eps ρ ε κ ξ : ℝ} (hA2 : 0 < upperA2 D a c ρ)
    (hB2 : 0 < lowerB2 D a c_eps ρ ε) (hε : 0 < ε) (hκ : 0 < κ)
    (hξ : ξ ≤ lowerXi2 D a c c_eps ρ ε κ) :
    lowerI D a c c_eps ρ ε κ ξ =
      κ * upperA2 D a c ρ * Real.exp (ρ * ξ) - lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
  rw [lowerI_apply, max_eq_left]
  rw [mul_assoc, lowerXi2_def] at *
  have h1 := (exp_sub_exp_nonneg_iff ρ (mul_pos hκ hA2) hB2 hε).mpr hξ
  simpa [mul_assoc] using h1

theorem lowerI_eq_zero_of_ge {D a c c_eps ρ ε κ ξ : ℝ} (hA2 : 0 < upperA2 D a c ρ)
    (hB2 : 0 < lowerB2 D a c_eps ρ ε) (hε : 0 < ε) (hκ : 0 < κ)
    (hξ : lowerXi2 D a c c_eps ρ ε κ ≤ ξ) :
    lowerI D a c c_eps ρ ε κ ξ = 0 := by
  rw [lowerI_apply, max_eq_right]
  by_cases heq : ξ = lowerXi2 D a c c_eps ρ ε κ
  · subst heq
    have heps : Real.exp (ε * lowerXi2 D a c c_eps ρ ε κ) =
        κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε := by
      rw [lowerXi2_def, ← mul_assoc, mul_one_div_cancel hε.ne', one_mul,
        Real.exp_log (div_pos (mul_pos hκ hA2) hB2)]
    rw [add_mul, Real.exp_add, heps, mul_left_comm (lowerB2 D a c_eps ρ ε),
      mul_div_cancel₀ _ hB2.ne', mul_comm (Real.exp _), sub_self]
  · have hnot : ¬ ξ ≤ lowerXi2 D a c c_eps ρ ε κ := not_le.mpr (lt_of_le_of_ne hξ (Ne.symm heq))
    rw [lowerXi2_def] at hnot
    exact le_of_not_ge fun h ↦ hnot ((exp_sub_exp_nonneg_iff ρ (mul_pos hκ hA2) hB2 hε).mp (by
      simpa [mul_assoc] using h))

theorem lowerV_eq_exp_of_le {ρ ε κ ξ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hξ : ξ ≤ lowerXi3 ε κ) :
    lowerV ρ ε κ ξ = κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) := by
  rw [lowerV_apply, max_eq_left]
  have h1 := (exp_sub_exp_nonneg_iff ρ hκ zero_lt_one hε).mpr (by simpa [lowerXi3_def] using hξ)
  simpa using h1

theorem lowerV_eq_zero_of_ge {ρ ε κ ξ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hξ : lowerXi3 ε κ ≤ ξ) :
    lowerV ρ ε κ ξ = 0 := by
  rw [lowerV_apply, max_eq_right]
  by_cases heq : ξ = lowerXi3 ε κ
  · subst heq
    have heps : Real.exp (ε * lowerXi3 ε κ) = κ := by
      rw [lowerXi3_def, ← mul_assoc, mul_one_div_cancel hε.ne', one_mul, Real.exp_log hκ]
    rw [add_mul, Real.exp_add, heps]
    linarith [Real.exp_pos (ρ * lowerXi3 ε κ)]
  · have hnot : ¬ ξ ≤ lowerXi3 ε κ := not_le.mpr (lt_of_le_of_ne hξ (Ne.symm heq))
    rw [lowerXi3_def] at hnot
    exact le_of_not_ge fun h ↦ hnot <| by
      simpa [div_one] using (exp_sub_exp_nonneg_iff ρ hκ zero_lt_one hε).mp (by simpa using h)

theorem lowerI_piecewise_props {D a c c_eps ρ ε κ : ℝ} (hA2 : 0 < upperA2 D a c ρ)
    (hB2 : 0 < lowerB2 D a c_eps ρ ε) (hε : 0 < ε) (hκ : 0 < κ) :
    (∀ ξ ≠ lowerXi2 D a c c_eps ρ ε κ,
      DifferentiableAt ℝ (lowerI D a c c_eps ρ ε κ) ξ ∧
      DifferentiableAt ℝ (deriv (lowerI D a c c_eps ρ ε κ)) ξ) ∧
    ∃ dL < (0 : ℝ),
      HasDerivWithinAt (lowerI D a c c_eps ρ ε κ) dL
        (Iic (lowerXi2 D a c c_eps ρ ε κ)) (lowerXi2 D a c c_eps ρ ε κ) ∧
      HasDerivWithinAt (lowerI D a c c_eps ρ ε κ) 0
        (Ici (lowerXi2 D a c c_eps ρ ε κ)) (lowerXi2 D a c c_eps ρ ε κ) := by
  have hp := piecewise_max_sub_exp_derivs ρ (mul_pos hκ hA2) hB2 hε
  have hI : (fun ξ ↦ max ((κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
      lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) 0) = lowerI D a c c_eps ρ ε κ := by
    ext ξ; simp [lowerI_apply, mul_assoc]
  have hx : (1 / ε) * Real.log ((κ * upperA2 D a c ρ) / lowerB2 D a c_eps ρ ε) =
      lowerXi2 D a c c_eps ρ ε κ := (lowerXi2_def D a c c_eps ρ ε κ).symm
  rw [hI, hx] at hp
  refine ⟨fun ξ hne ↦ ?_, -ε * lowerB2 D a c_eps ρ ε *
      Real.exp ((ρ + ε) * lowerXi2 D a c c_eps ρ ε κ), ?_, hp.2.2.1, hp.2.2.2⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(hp.1 ξ h).1.differentiableAt, (hp.1 ξ h).2.differentiableAt⟩
    · exact ⟨(hp.2.1 ξ h).1.differentiableAt, (hp.2.1 ξ h).2.differentiableAt⟩
  · have hpos : 0 < ε * lowerB2 D a c_eps ρ ε *
        Real.exp ((ρ + ε) * lowerXi2 D a c c_eps ρ ε κ) := by positivity
    linarith

theorem lowerV_piecewise_props {ρ ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    (∀ ξ ≠ lowerXi3 ε κ,
      DifferentiableAt ℝ (lowerV ρ ε κ) ξ ∧ DifferentiableAt ℝ (deriv (lowerV ρ ε κ)) ξ) ∧
    ∃ dL < (0 : ℝ),
      HasDerivWithinAt (lowerV ρ ε κ) dL (Iic (lowerXi3 ε κ)) (lowerXi3 ε κ) ∧
      HasDerivWithinAt (lowerV ρ ε κ) 0 (Ici (lowerXi3 ε κ)) (lowerXi3 ε κ) := by
  have hp := piecewise_max_sub_exp_derivs ρ hκ zero_lt_one hε
  have hV : (fun ξ ↦ max (κ * Real.exp (ρ * ξ) - 1 * Real.exp ((ρ + ε) * ξ)) 0) =
      lowerV ρ ε κ := by
    ext ξ; simp [lowerV_apply]
  have hx : (1 / ε) * Real.log (κ / 1) = lowerXi3 ε κ := by
    rw [div_one, lowerXi3_def]
  rw [hV, hx] at hp
  refine ⟨fun ξ hne ↦ ?_, -ε * 1 * Real.exp ((ρ + ε) * lowerXi3 ε κ), ?_,
      hp.2.2.1, hp.2.2.2⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(hp.1 ξ h).1.differentiableAt, (hp.1 ξ h).2.differentiableAt⟩
    · exact ⟨(hp.2.1 ξ h).1.differentiableAt, (hp.2.1 ξ h).2.differentiableAt⟩
  · have hpos : 0 < ε * 1 * Real.exp ((ρ + ε) * lowerXi3 ε κ) := by positivity
    linarith

/-! ### 3. Counterexamples to Printed Lower-Solution Formulas (`main.tex:1027/1370, 1386,
  1608-1618`) -/

/-- Source discrepancy (`main.tex:1027, 1370`): `I̲` is strictly positive precisely
for `ξ < \underline\xi_2` and zero for `ξ ≥ \underline\xi_2`, opposite to the printed
inequalities `ξ ≥ \underline\xi_2` and `ξ < \underline\xi_2` in `\eqref{lowersolutions}` and
`\eqref{lowersolutions2}`. -/
theorem lower_piecewise_sign_counterexample {D a γ θ ρ ε κ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ)) (hκ : 0 < κ) :
    let c := speedCurve D a γ θ ρ
    let c_eps := speedCurve D a γ θ (ρ + ε)
    (∀ ξ : ℝ, ξ < lowerXi2 D a c c_eps ρ ε κ →
      0 < lowerI D a c c_eps ρ ε κ ξ ∧
      lowerI D a c c_eps ρ ε κ ξ =
        κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) ∧
    (∃ ξ : ℝ, ξ < lowerXi2 D a c c_eps ρ ε κ ∧ 0 < lowerI D a c c_eps ρ ε κ ξ) := by
  intro c c_eps
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2]⟩
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have hlt_eq : ∀ ξ < lowerXi2 D a c c_eps ρ ε κ,
      0 < lowerI D a c c_eps ρ ε κ ξ ∧
      lowerI D a c c_eps ρ ε κ ξ =
        κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
    intro ξ hξ
    have heq := lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ hξ.le
    have hneg : Real.exp (ε * ξ) < Real.exp (ε * lowerXi2 D a c c_eps ρ ε κ) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hξ hε.1)
    have heps : Real.exp (ε * lowerXi2 D a c c_eps ρ ε κ) =
        κ * upperA2 D a c ρ / lowerB2 D a c_eps ρ ε := by
      rw [lowerXi2_def, ← mul_assoc, mul_one_div_cancel hε.1.ne', one_mul,
        Real.exp_log (div_pos (mul_pos hκ hA2) hB2)]
    rw [heps] at hneg
    have hmul : lowerB2 D a c_eps ρ ε * Real.exp (ε * ξ) < κ * upperA2 D a c ρ := by
      have := mul_lt_mul_of_pos_left hneg hB2
      rwa [mul_div_cancel₀ _ hB2.ne'] at this
    have hpos_diff : 0 < κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
        lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
      have hid : κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
            lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) =
          Real.exp (ρ * ξ) * (κ * upperA2 D a c ρ - lowerB2 D a c_eps ρ ε * Real.exp (ε * ξ)) := by
        rw [add_mul, Real.exp_add]; ring
      rw [hid]
      exact mul_pos (Real.exp_pos _) (sub_pos.mpr hmul)
    exact ⟨heq ▸ hpos_diff, heq⟩
  exact ⟨hlt_eq, lowerXi2 D a c c_eps ρ ε κ - 1, sub_one_lt _,
    (hlt_eq _ (sub_one_lt _)).1⟩

/-- Source discrepancy (`main.tex:1608-1618` Step 5): the text claims `c I̲' - D I̲'' + a I̲ ≤ 0`
for `ξ < min(\underline\xi_2, \underline\xi_3)`, which fails for `ξ ≪ 0` since the positive
leading term `κ e^{ρ ξ}` dominates `-R e^{(ρ+ε) ξ}`. -/
theorem lower_condition_step5_counterexample {D a γ θ ρ ε κ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ)) (hκ : 0 < κ) :
    let c := speedCurve D a γ θ ρ
    let c_eps := speedCurve D a γ θ (ρ + ε)
    ∃ ξ < min (lowerXi2 D a c c_eps ρ ε κ) (lowerXi3 ε κ),
      0 < c * deriv (lowerI D a c c_eps ρ ε κ) ξ -
        D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) ξ +
        a * lowerI D a c c_eps ρ ε κ ξ := by
  intro c c_eps
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2]⟩
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have h1 := (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1
  change 0 < c * ρ + a - D * ρ ^ 2 at h1
  have h1_eps := (adm_bounds_of_lt_bar hD ha hγ hθ hρε).1
  change 0 < c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2 at h1_eps
  set R := lowerRatioR D a c c_eps ρ ε
  have hR_pos : 0 < |R| + 1 := by positivity
  set ξ₀ := min (lowerXi2 D a c c_eps ρ ε κ) (lowerXi3 ε κ)
  set ξ := min (ξ₀ - 1) ((1 / ε) * Real.log (κ / (2 * (|R| + 1))))
  have hξ_lt : ξ < min (lowerXi2 D a c c_eps ρ ε κ) (lowerXi3 ε κ) :=
    (min_le_left _ _).trans_lt (sub_one_lt _)
  have hξ_xi2 : ξ < lowerXi2 D a c c_eps ρ ε κ := lt_of_lt_of_le hξ_lt (min_le_left _ _)
  have hp := piecewise_max_sub_exp_derivs ρ (mul_pos hκ hA2) hB2 hε.1
  have hI : (fun x ↦ max ((κ * upperA2 D a c ρ) * Real.exp (ρ * x) -
      lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * x)) 0) = lowerI D a c c_eps ρ ε κ := by
    ext x; simp [lowerI_apply, mul_assoc]
  have hx : (1 / ε) * Real.log ((κ * upperA2 D a c ρ) / lowerB2 D a c_eps ρ ε) =
      lowerXi2 D a c c_eps ρ ε κ := (lowerXi2_def D a c c_eps ρ ε κ).symm
  rw [hI, hx] at hp
  obtain ⟨hd1, hd2⟩ := hp.1 ξ hξ_xi2
  have hIval : lowerI D a c c_eps ρ ε κ ξ =
      κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
        lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
    lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ hξ_xi2.le
  have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hB2_eq : (c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε = R := by
    dsimp only [R]
    rw [lowerB2_def, lowerRatioR_def]
    ring
  have hid : c * deriv (lowerI D a c c_eps ρ ε κ) ξ -
        D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) ξ + a * lowerI D a c c_eps ρ ε κ ξ =
      Real.exp (ρ * ξ) * (κ - R * Real.exp (ε * ξ)) := by
    have hexp_add : Real.exp ((ρ + ε) * ξ) = Real.exp (ρ * ξ) * Real.exp (ε * ξ) := by
      rw [add_mul, Real.exp_add]
    rw [hd1.deriv, hd2.deriv, hIval, hexp_add]
    calc
      c * (ρ * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
            (ρ + ε) * lowerB2 D a c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ))) -
          D * (ρ ^ 2 * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
            (ρ + ε) ^ 2 * lowerB2 D a c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ))) +
          a * (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
            lowerB2 D a c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ)))
          = Real.exp (ρ * ξ) * (κ * ((c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ) -
              ((c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε) *
                Real.exp (ε * ξ)) := by ring
      _ = Real.exp (ρ * ξ) * (κ - R * Real.exp (ε * ξ)) := by rw [hA2_eq, hB2_eq, mul_one]
  have heps_le : Real.exp (ε * ξ) ≤ κ / (2 * (|R| + 1)) := by
    have h1' : ε * ξ ≤ Real.log (κ / (2 * (|R| + 1))) := by
      calc
        ε * ξ ≤ ε * ((1 / ε) * Real.log (κ / (2 * (|R| + 1)))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hε.1.le
        _ = Real.log (κ / (2 * (|R| + 1))) := by field_simp [hε.1.ne']
    have hpos : 0 < κ / (2 * (|R| + 1)) := by positivity
    simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr h1'
  have hR_le : R * Real.exp (ε * ξ) ≤ κ / 2 := by
    calc
      R * Real.exp (ε * ξ) ≤ |R| * Real.exp (ε * ξ) :=
        mul_le_mul_of_nonneg_right (le_abs_self R) (Real.exp_pos _).le
      _ ≤ (|R| + 1) * (κ / (2 * (|R| + 1))) := mul_le_mul (by linarith) heps_le
          (Real.exp_pos _).le (by positivity)
      _ = κ / 2 := by field_simp [hR_pos.ne']
  refine ⟨ξ, hξ_lt, ?_⟩
  rw [hid]
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- Source discrepancy (`main.tex:1386`): omitting diffusion coefficient `D` in the second
inequality `c I̲' - I̲'' ≤ -a I̲ + (1 - B̲) V̲` fails at `D = 2` (specifically
`(D, a, γ, θ) = (2, 1, 1, 2)` and for every `1 < D`) when `ξ ≪ 0`. -/
theorem lower_condition_missing_D_counterexample :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * 1 < 2 ∧
    ∃ ρ ∈ Ioo 0 (admissibleRhoBar 2 1 1 2),
      admissibleSpeedBar 2 1 1 2 < speedCurve 2 1 1 2 ρ ∧
      ∃ ε ∈ Ioo 0 (admissibleRhoBar 2 1 1 2 - ρ),
        speedCurve 2 1 1 2 (ρ + ε) < speedCurve 2 1 1 2 ρ ∧
        ∃ κ ∈ Ioo 0 (min 1 (lowerB2 2 1 (speedCurve 2 1 1 2 (ρ + ε)) ρ ε /
            upperA2 2 1 (speedCurve 2 1 1 2 ρ) ρ)),
          ∃ ξ < min (lowerXi2 2 1 (speedCurve 2 1 1 2 ρ)
              (speedCurve 2 1 1 2 (ρ + ε)) ρ ε κ) (lowerXi3 ε κ),
            -1 * lowerI 2 1 (speedCurve 2 1 1 2 ρ)
                (speedCurve 2 1 1 2 (ρ + ε)) ρ ε κ ξ +
              (1 - lowerB ξ) * lowerV ρ ε κ ξ <
            speedCurve 2 1 1 2 ρ *
                deriv (lowerI 2 1 (speedCurve 2 1 1 2 ρ)
                  (speedCurve 2 1 1 2 (ρ + ε)) ρ ε κ) ξ -
              deriv (deriv (lowerI 2 1 (speedCurve 2 1 1 2 ρ)
                (speedCurve 2 1 1 2 (ρ + ε)) ρ ε κ)) ξ := by
  have hD : (0 : ℝ) < 2 := by norm_num
  have ha : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hθ : (1 : ℝ) * 1 < 2 := by norm_num
  have hc : admissibleSpeedBar 2 1 1 2 < admissibleSpeedBar 2 1 1 2 + 1 := by linarith
  obtain ⟨ρ, hρ, hceq, hgt⟩ := exists_rho_eps_of_gt_admissibleSpeedBar hD ha hγ hθ hc
  have hc_gt : admissibleSpeedBar 2 1 1 2 < speedCurve 2 1 1 2 ρ := by linarith
  have hbar := admissibleRhoBar_pos hD ha hγ hθ
  set ε : ℝ := (admissibleRhoBar 2 1 1 2 - ρ) / 2
  have hε : ε ∈ Ioo 0 (admissibleRhoBar 2 1 1 2 - ρ) :=
    ⟨by dsimp only [ε]; linarith [hρ.2], by dsimp only [ε]; linarith [hρ.2]⟩
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar 2 1 1 2) := (hgt ε hε).1
  have hc_lt : speedCurve 2 1 1 2 (ρ + ε) < speedCurve 2 1 1 2 ρ := by
    linarith [(hgt ε hε).2, hceq]
  set c := speedCurve 2 1 1 2 ρ
  set c_eps := speedCurve 2 1 1 2 (ρ + ε)
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  set m := min (1 : ℝ) (lowerB2 2 1 c_eps ρ ε / upperA2 2 1 c ρ)
  have hm_pos : 0 < m := lt_min zero_lt_one (div_pos hB2 hA2)
  set κ := m / 2
  have hκ : κ ∈ Ioo 0 m := ⟨half_pos hm_pos, half_lt_self hm_pos⟩
  have h1 := (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1
  change 0 < c * ρ + 1 - 2 * ρ ^ 2 at h1
  set R := lowerRatioR 2 1 c c_eps ρ ε
  have hA2_eq : (c * ρ + 1 - 2 * ρ ^ 2) * upperA2 2 1 c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hB2_eq : (c * (ρ + ε) + 1 - 2 * (ρ + ε) ^ 2) * lowerB2 2 1 c_eps ρ ε = R := by
    dsimp only [R]
    rw [lowerB2_def, lowerRatioR_def]
    ring
  set C0 : ℝ := ρ ^ 2 * κ * upperA2 2 1 c ρ
  set C1 : ℝ := |R - 1| + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε + 1
  have hC0 : 0 < C0 := mul_pos (mul_pos (sq_pos_of_pos hρ.1) hκ.1) hA2
  have hC1 : 0 < C1 := by positivity
  set ξ₀ := min (lowerXi2 2 1 c c_eps ρ ε κ) (lowerXi3 ε κ)
  set ξ := min (ξ₀ - 1) ((1 / ε) * Real.log (C0 / (2 * C1)))
  have hξ_lt : ξ < ξ₀ := (min_le_left _ _).trans_lt (sub_one_lt _)
  have hξ_xi2 : ξ < lowerXi2 2 1 c c_eps ρ ε κ := lt_of_lt_of_le hξ_lt (min_le_left _ _)
  have hξ_xi3 : ξ < lowerXi3 ε κ := lt_of_lt_of_le hξ_lt (min_le_right _ _)
  have hp := piecewise_max_sub_exp_derivs ρ (mul_pos hκ.1 hA2) hB2 hε.1
  have hI : (fun x ↦ max ((κ * upperA2 2 1 c ρ) * Real.exp (ρ * x) -
      lowerB2 2 1 c_eps ρ ε * Real.exp ((ρ + ε) * x)) 0) = lowerI 2 1 c c_eps ρ ε κ := by
    ext x; simp [lowerI_apply, mul_assoc]
  have hx : (1 / ε) * Real.log ((κ * upperA2 2 1 c ρ) / lowerB2 2 1 c_eps ρ ε) =
      lowerXi2 2 1 c c_eps ρ ε κ := (lowerXi2_def 2 1 c c_eps ρ ε κ).symm
  rw [hI, hx] at hp
  obtain ⟨hd1, hd2⟩ := hp.1 ξ hξ_xi2
  have hIval : lowerI 2 1 c c_eps ρ ε κ ξ =
      κ * upperA2 2 1 c ρ * Real.exp (ρ * ξ) -
        lowerB2 2 1 c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
    lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ.1 hξ_xi2.le
  have hVval : lowerV ρ ε κ ξ = κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) :=
    lowerV_eq_exp_of_le hε.1 hκ.1 hξ_xi3.le
  have hid : (c * deriv (lowerI 2 1 c c_eps ρ ε κ) ξ -
        deriv (deriv (lowerI 2 1 c c_eps ρ ε κ)) ξ) -
        (-1 * lowerI 2 1 c c_eps ρ ε κ ξ + (1 - lowerB ξ) * lowerV ρ ε κ ξ) =
      Real.exp (ρ * ξ) * (C0 -
        ((R - 1) + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) * Real.exp (ε * ξ)) := by
    have hexp_add : Real.exp ((ρ + ε) * ξ) = Real.exp (ρ * ξ) * Real.exp (ε * ξ) := by
      rw [add_mul, Real.exp_add]
    rw [hd1.deriv, hd2.deriv, hIval, hVval, lowerB_apply, hexp_add]
    calc
      (c * (ρ * (κ * upperA2 2 1 c ρ) * Real.exp (ρ * ξ) -
            (ρ + ε) * lowerB2 2 1 c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ))) -
          (ρ ^ 2 * (κ * upperA2 2 1 c ρ) * Real.exp (ρ * ξ) -
            (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ)))) -
          (-1 * (κ * upperA2 2 1 c ρ * Real.exp (ρ * ξ) -
            lowerB2 2 1 c_eps ρ ε * (Real.exp (ρ * ξ) * Real.exp (ε * ξ))) +
            (1 - 0) * (κ * Real.exp (ρ * ξ) - Real.exp (ρ * ξ) * Real.exp (ε * ξ)))
          = Real.exp (ρ * ξ) * (κ * ((c * ρ + 1 - 2 * ρ ^ 2) * upperA2 2 1 c ρ - 1) +
              ρ ^ 2 * κ * upperA2 2 1 c ρ -
              (((c * (ρ + ε) + 1 - 2 * (ρ + ε) ^ 2) * lowerB2 2 1 c_eps ρ ε - 1) +
                (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) * Real.exp (ε * ξ)) := by ring
      _ = Real.exp (ρ * ξ) * (C0 -
              ((R - 1) + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) * Real.exp (ε * ξ)) := by
        rw [hA2_eq, hB2_eq, sub_self, mul_zero, zero_add]
  have heps_le : Real.exp (ε * ξ) ≤ C0 / (2 * C1) := by
    have h1' : ε * ξ ≤ Real.log (C0 / (2 * C1)) := by
      calc
        ε * ξ ≤ ε * ((1 / ε) * Real.log (C0 / (2 * C1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hε.1.le
        _ = Real.log (C0 / (2 * C1)) := by field_simp [hε.1.ne']
    have hpos : 0 < C0 / (2 * C1) := by positivity
    simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr h1'
  have hle_C1 : ((R - 1) + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) ≤ C1 := by
    have h_abs : R - 1 ≤ |R - 1| := le_abs_self _
    have h_sq : 0 ≤ (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε := by positivity
    dsimp only [C1]
    linarith
  have hbd : ((R - 1) + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) * Real.exp (ε * ξ) ≤ C0 / 2 := by
    calc
      ((R - 1) + (ρ + ε) ^ 2 * lowerB2 2 1 c_eps ρ ε) * Real.exp (ε * ξ)
          ≤ C1 * (C0 / (2 * C1)) := mul_le_mul hle_C1 heps_le (Real.exp_pos _).le hC1.le
      _ = C0 / 2 := by field_simp [hC1.ne']
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ρ, hρ, hc_gt, ε, hε, hc_lt, κ, hκ, ξ, hξ_lt, ?_⟩
  have hdiff_pos : 0 < (c * deriv (lowerI 2 1 c c_eps ρ ε κ) ξ -
        deriv (deriv (lowerI 2 1 c c_eps ρ ε κ)) ξ) -
      (-1 * lowerI 2 1 c c_eps ρ ε κ ξ + (1 - lowerB ξ) * lowerV ρ ε κ ξ) := by
    rw [hid]
    exact mul_pos (Real.exp_pos _) (by linarith)
  linarith

/-! ### 4. Repaired `lower_condition_lemma` and Tightened `κ` Bounds -/

/-- Repaired Lemma (`\label{lower_lemma_inequalitoes}`, `main.tex:1379-1390`, with restored
diffusion `D`): for any `0 < κ`, `(B̲, I̲, V̲)` satisfies the subsolution differential inequalities
on all smooth pieces. -/
theorem lower_condition_lemma {D a γ θ ρ ε κ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ))
    (hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ)
    (hκ0 : 0 < κ) :
    let c := speedCurve D a γ θ ρ
    let c_eps := speedCurve D a γ θ (ρ + ε)
    let Iu := lowerI D a c c_eps ρ ε κ
    let Vu := lowerV ρ ε κ
    (∀ ξ : ℝ, c * deriv lowerB ξ - D * deriv (deriv lowerB) ξ ≤
      ovtSmallF1 (lowerB ξ) (Iu ξ) (Vu ξ)) ∧
    (∀ ξ ≠ lowerXi2 D a c c_eps ρ ε κ,
      c * deriv Iu ξ - D * deriv (deriv Iu) ξ ≤
        ovtSmallF2 a (lowerB ξ) (Iu ξ) (Vu ξ)) ∧
    (∀ ξ ≠ lowerXi3 ε κ,
      c * deriv Vu ξ - deriv (deriv Vu) ξ ≤
        ovtSmallF3 γ θ (Iu ξ) (Vu ξ)) := by
  intro c c_eps Iu Vu
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2]⟩
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have hR_gt : 1 < lowerRatioR D a c c_eps ρ ε :=
    one_lt_lowerRatioR hD ha hγ hθ hρε hc_lt
  have h1 := (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1
  change 0 < c * ρ + a - D * ρ ^ 2 at h1
  have h1_eps := (adm_bounds_of_lt_bar hD ha hγ hθ hρε).1
  change 0 < c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2 at h1_eps
  have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hB2_eq : (c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε =
      lowerRatioR D a c c_eps ρ ε := by
    rw [lowerB2_def, lowerRatioR_def]
    ring
  have hB2_eps : (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε = 1 := by
    rw [lowerB2_def, one_div, mul_inv_cancel₀ h1_eps.ne']
  have hchar : (c * ρ + a - D * ρ ^ 2) * (c * ρ - ρ ^ 2 + γ) = θ := by
    have hcr : c * ρ = lambda2 D a γ θ ρ := by
      dsimp only [c]
      rw [speedCurve_def, div_mul_cancel₀ _ hρ.1.ne']
    have hl := lambda2_char D a γ θ ρ hθ_pos.le
    rw [← hcr] at hl
    linarith [hl]
  have hchar_eps : (c_eps * (ρ + ε) + a - D * (ρ + ε) ^ 2) *
      (c_eps * (ρ + ε) - (ρ + ε) ^ 2 + γ) = θ := by
    have hcr : c_eps * (ρ + ε) = lambda2 D a γ θ (ρ + ε) := by
      dsimp only [c_eps]
      rw [speedCurve_def, div_mul_cancel₀ _ hρε.1.ne']
    have hl := lambda2_char D a γ θ (ρ + ε) hθ_pos.le
    rw [← hcr] at hl
    linarith [hl]
  have hpI := piecewise_max_sub_exp_derivs ρ (mul_pos hκ0 hA2) hB2 hε.1
  have hIeq : (fun x ↦ max ((κ * upperA2 D a c ρ) * Real.exp (ρ * x) -
      lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * x)) 0) = Iu := by
    ext x; simp [Iu, lowerI_apply, mul_assoc]
  have hxI : (1 / ε) * Real.log ((κ * upperA2 D a c ρ) / lowerB2 D a c_eps ρ ε) =
      lowerXi2 D a c c_eps ρ ε κ := (lowerXi2_def D a c c_eps ρ ε κ).symm
  rw [hIeq, hxI] at hpI
  have hpV := piecewise_max_sub_exp_derivs ρ hκ0 zero_lt_one hε.1
  have hVeq : (fun x ↦ max (κ * Real.exp (ρ * x) - 1 * Real.exp ((ρ + ε) * x)) 0) = Vu := by
    ext x; simp [Vu, lowerV_apply]
  have hxV : (1 / ε) * Real.log (κ / 1) = lowerXi3 ε κ := by
    rw [div_one, lowerXi3_def]
  rw [hVeq, hxV] at hpV
  refine ⟨fun ξ ↦ ?_, fun ξ hne ↦ ?_, fun ξ hne ↦ ?_⟩
  · have hB0 : lowerB = fun _ : ℝ ↦ (0 : ℝ) := lowerB_def
    rw [hB0, deriv_const', deriv_const', mul_zero, mul_zero, sub_zero, ovtSmallF1_def]
    have hInn : 0 ≤ Iu ξ := lowerI_nonneg D a c c_eps ρ ε κ ξ
    have hVnn : 0 ≤ Vu ξ := lowerV_nonneg ρ ε κ ξ
    linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hd1, hd2⟩ := hpI.1 ξ hlt
      have hIval : Iu ξ = κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
        lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ0 hlt.le
      have hid : c * deriv Iu ξ - D * deriv (deriv Iu) ξ + a * Iu ξ =
          κ * Real.exp (ρ * ξ) - lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
        rw [hd1.deriv, hd2.deriv, hIval]
        calc
          c * (ρ * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
                (ρ + ε) * lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) -
              D * (ρ ^ 2 * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
                (ρ + ε) ^ 2 * lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) +
              a * (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
                lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ))
              = κ * ((c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
                  ((c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε) *
                    Real.exp ((ρ + ε) * ξ) := by ring
          _ = κ * Real.exp (ρ * ξ) -
                lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
            rw [hA2_eq, hB2_eq, mul_one]
      have hVge : κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) ≤ Vu ξ := le_max_left _ _
      have hRle : Real.exp ((ρ + ε) * ξ) ≤
          lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hR_gt.le
      rw [ovtSmallF2_def, lowerB_apply, sub_zero, one_mul]
      linarith [hid, hVge, hRle]
    · obtain ⟨hd1, hd2⟩ := hpI.2.1 ξ hgt
      have hIval : Iu ξ = 0 := lowerI_eq_zero_of_ge hA2 hB2 hε.1 hκ0 hgt.le
      rw [hd1.deriv, hd2.deriv, ovtSmallF2_def, hIval, lowerB_apply]
      have hVnn : 0 ≤ Vu ξ := lowerV_nonneg ρ ε κ ξ
      linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hd1, hd2⟩ := hpV.1 ξ hlt
      have hVval : Vu ξ = κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) :=
        lowerV_eq_exp_of_le hε.1 hκ0 hlt.le
      have hP : c * ρ - ρ ^ 2 + γ = θ * upperA2 D a c ρ := by
        apply mul_left_cancel₀ h1.ne'
        linear_combination hchar - θ * hA2_eq
      have hQ : c_eps * (ρ + ε) - (ρ + ε) ^ 2 + γ = θ * lowerB2 D a c_eps ρ ε := by
        apply mul_left_cancel₀ h1_eps.ne'
        linear_combination hchar_eps - θ * hB2_eps
      have hQlt : c_eps * (ρ + ε) - (ρ + ε) ^ 2 + γ < c * (ρ + ε) - (ρ + ε) ^ 2 + γ := by
        have hmul := mul_lt_mul_of_pos_right hc_lt hρε.1
        linarith
      have hIge : κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) ≤ Iu ξ := le_max_left _ _
      have hθI : θ * (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) ≤ θ * Iu ξ :=
        mul_le_mul_of_nonneg_left hIge hθ_pos.le
      have hexp_ge : θ * lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) ≤
          (c * (ρ + ε) - (ρ + ε) ^ 2 + γ) * Real.exp ((ρ + ε) * ξ) :=
        mul_le_mul_of_nonneg_right (by linarith [hQ, hQlt]) (Real.exp_pos _).le
      rw [hd1.deriv, hd2.deriv, ovtSmallF3_def, hVval]
      have hid : c * (ρ * κ * Real.exp (ρ * ξ) - (ρ + ε) * 1 * Real.exp ((ρ + ε) * ξ)) -
            (ρ ^ 2 * κ * Real.exp (ρ * ξ) - (ρ + ε) ^ 2 * 1 * Real.exp ((ρ + ε) * ξ)) +
            γ * (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) =
          κ * (c * ρ - ρ ^ 2 + γ) * Real.exp (ρ * ξ) -
            (c * (ρ + ε) - (ρ + ε) ^ 2 + γ) * Real.exp ((ρ + ε) * ξ) := by ring
      have heq1 : κ * (c * ρ - ρ ^ 2 + γ) * Real.exp (ρ * ξ) =
          θ * (κ * upperA2 D a c ρ * Real.exp (ρ * ξ)) := by
        rw [hP]; ring
      have hbd : c * (ρ * κ * Real.exp (ρ * ξ) - (ρ + ε) * 1 * Real.exp ((ρ + ε) * ξ)) -
            (ρ ^ 2 * κ * Real.exp (ρ * ξ) - (ρ + ε) ^ 2 * 1 * Real.exp ((ρ + ε) * ξ)) +
            γ * (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) ≤ θ * Iu ξ := by
        rw [hid, heq1]
        linarith [hexp_ge, hθI]
      linarith [hbd]
    · obtain ⟨hd1, hd2⟩ := hpV.2.1 ξ hgt
      have hVval : Vu ξ = 0 := lowerV_eq_zero_of_ge hε.1 hκ0 hgt.le
      rw [hd1.deriv, hd2.deriv, ovtSmallF3_def, hVval]
      have hInn : 0 ≤ Iu ξ := lowerI_nonneg D a c c_eps ρ ε κ ξ
      simpa using mul_nonneg hθ_pos.le hInn

/-- Tightened `κ` choice guaranteeing `(I̲, V̲) ≤ (Ī, V̄)` and
`A₁ e^{ρ \underline\xi_3} ≤ R - 1` when `0 < ε < min (\bar ρ - ρ) ρ`. -/
theorem exists_tight_kappa {D a γ θ ρ ε : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (min (admissibleRhoBar D a γ θ - ρ) ρ))
    (hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ) :
    let c := speedCurve D a γ θ ρ
    let c_eps := speedCurve D a γ θ (ρ + ε)
    ∃ κ : ℝ, 0 < κ ∧
      κ < min 1 (lowerB2 D a c_eps ρ ε / upperA2 D a c ρ) ∧
      κ * upperA2 D a c ρ ≤ 1 ∧
      κ ≤ θ / γ ∧
      upperA1 D a c ρ * Real.exp (ρ * lowerXi3 ε κ) ≤ lowerRatioR D a c c_eps ρ ε - 1 := by
  intro c c_eps
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2, min_le_left (admissibleRhoBar D a γ θ - ρ) ρ]⟩
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have hR_gt : 1 < lowerRatioR D a c c_eps ρ ε :=
    one_lt_lowerRatioR hD ha hγ hθ hρε hc_lt
  set m := min 1 (lowerB2 D a c_eps ρ ε / upperA2 D a c ρ)
  have hm : 0 < m := lt_min zero_lt_one (div_pos hB2 hA2)
  set κ₀ : ℝ := min (m / 2) (min (1 / upperA2 D a c ρ) (θ / γ))
  have hκ₀ : 0 < κ₀ := lt_min (half_pos hm) (lt_min (one_div_pos.mpr hA2) (div_pos hθ_pos hγ))
  set B_R : ℝ := (lowerRatioR D a c c_eps ρ ε - 1) / upperA1 D a c ρ
  have hB_R : 0 < B_R := div_pos (sub_pos.mpr hR_gt) hA1
  set M : ℝ := max 0 (max (-(Real.log κ₀ / ε)) (-(Real.log B_R / ρ))) + 1
  have hM_pos : 0 < M := by positivity
  set κ : ℝ := Real.exp (-ε * M)
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ_le_κ₀ : κ ≤ κ₀ := by
    have h1 : -M ≤ Real.log κ₀ / ε := by
      have hge : -(Real.log κ₀ / ε) ≤
          max 0 (max (-(Real.log κ₀ / ε)) (-(Real.log B_R / ρ))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [M]; linarith
    have h2 : -ε * M ≤ Real.log κ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hε.1.le
      rw [mul_div_cancel₀ _ hε.1.ne'] at this
      linarith
    calc
      κ = Real.exp (-ε * M) := rfl
      _ ≤ Real.exp (Real.log κ₀) := Real.exp_le_exp.mpr h2
      _ = κ₀ := Real.exp_log hκ₀
  have hκ_lt_m : κ < m := lt_of_le_of_lt (hκ_le_κ₀.trans (min_le_left _ _)) (half_lt_self hm)
  have hκ_A2 : κ * upperA2 D a c ρ ≤ 1 := by
    have hle : κ ≤ 1 / upperA2 D a c ρ :=
      hκ_le_κ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      κ * upperA2 D a c ρ ≤ (1 / upperA2 D a c ρ) * upperA2 D a c ρ :=
        mul_le_mul_of_nonneg_right hle hA2.le
      _ = 1 := one_div_mul_cancel hA2.ne'
  have hκ_θγ : κ ≤ θ / γ := hκ_le_κ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hxi3_eq : lowerXi3 ε κ = -M := by
    rw [lowerXi3_def, Real.log_exp]
    field_simp [hε.1.ne']
  have hBnd_R : Real.exp (ρ * lowerXi3 ε κ) ≤ B_R := by
    rw [hxi3_eq]
    have h1 : -M ≤ Real.log B_R / ρ := by
      have hge : -(Real.log B_R / ρ) ≤
          max 0 (max (-(Real.log κ₀ / ε)) (-(Real.log B_R / ρ))) :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [M]; linarith
    have h2 : ρ * (-M) ≤ Real.log B_R := by
      have := mul_le_mul_of_nonneg_left h1 hρ.1.le
      rwa [mul_div_cancel₀ _ hρ.1.ne'] at this
    calc
      Real.exp (ρ * (-M)) ≤ Real.exp (Real.log B_R) := Real.exp_le_exp.mpr h2
      _ = B_R := Real.exp_log hB_R
  have hR_bound : upperA1 D a c ρ * Real.exp (ρ * lowerXi3 ε κ) ≤
      lowerRatioR D a c c_eps ρ ε - 1 := by
    have := mul_le_mul_of_nonneg_left hBnd_R hA1.le
    dsimp only [B_R] at this
    rwa [mul_div_cancel₀ _ hA1.ne'] at this
  exact ⟨κ, hκ0, hκ_lt_m, hκ_A2, hκ_θγ, hR_bound⟩

theorem lowerI_le_upperI {D a γ θ ρ ε κ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ))
    (hκ0 : 0 < κ) (hκ1 : κ < min 1 (lowerB2 D a (speedCurve D a γ θ (ρ + ε)) ρ ε /
      upperA2 D a (speedCurve D a γ θ ρ) ρ))
    (hκ_A2 : κ * upperA2 D a (speedCurve D a γ θ ρ) ρ ≤ 1) (ξ : ℝ) :
    lowerI D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε κ ξ ≤
      upperI D a (speedCurve D a γ θ ρ) ρ ξ := by
  set c := speedCurve D a γ θ ρ
  set c_eps := speedCurve D a γ θ (ρ + ε)
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2]⟩
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have hxi2_neg : lowerXi2 D a c c_eps ρ ε κ < 0 :=
    lowerXi2_neg hε.1 hA2 hB2 hκ0 (lt_of_lt_of_le hκ1 (min_le_right _ _))
  by_cases hξ : ξ ≤ lowerXi2 D a c c_eps ρ ε κ
  · have hξ_neg : ξ < 0 := lt_of_le_of_lt hξ hxi2_neg
    have hexp_le_one : Real.exp (ρ * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.1.le hξ_neg.le)
    rw [lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ0 hξ, upperI_apply]
    have hsub_le : κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
        lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) ≤
        κ * upperA2 D a c ρ * Real.exp (ρ * ξ) :=
      sub_le_self _ (mul_nonneg hB2.le (Real.exp_pos _).le)
    have hle1 : κ * upperA2 D a c ρ * Real.exp (ρ * ξ) ≤ 1 := by
      calc
        κ * upperA2 D a c ρ * Real.exp (ρ * ξ) ≤ (κ * upperA2 D a c ρ) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le_one (mul_nonneg hκ0.le hA2.le)
        _ ≤ 1 := by linarith
    have hκ_le1 : κ ≤ 1 := (lt_of_lt_of_le hκ1 (min_le_left _ _)).le
    have hle_exp : κ * upperA2 D a c ρ * Real.exp (ρ * ξ) ≤
        upperA2 D a c ρ * Real.exp (ρ * ξ) := by
      nlinarith [mul_pos hA2 (Real.exp_pos (ρ * ξ))]
    exact hsub_le.trans (le_min hle_exp hle1)
  · push Not at hξ
    rw [lowerI_eq_zero_of_ge hA2 hB2 hε.1 hκ0 hξ.le]
    exact (upperI_pos hA2 ξ).le

theorem lowerV_le_upperV {γ θ ρ ε κ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκ_θγ : κ ≤ θ / γ) (ξ : ℝ) :
    lowerV ρ ε κ ξ ≤ upperV γ θ ρ ξ := by
  have hxi3_neg : lowerXi3 ε κ < 0 := lowerXi3_neg hε hκ0 hκ1
  by_cases hξ : ξ ≤ lowerXi3 ε κ
  · have hξ_neg : ξ < 0 := lt_of_le_of_lt hξ hxi3_neg
    have hexp_le_one : Real.exp (ρ * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.le hξ_neg.le)
    rw [lowerV_eq_exp_of_le hε hκ0 hξ, upperV_apply]
    have hsub_le : κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) ≤ κ * Real.exp (ρ * ξ) :=
      sub_le_self _ (Real.exp_pos _).le
    have hle_exp : κ * Real.exp (ρ * ξ) ≤ Real.exp (ρ * ξ) := by
      nlinarith [Real.exp_pos (ρ * ξ)]
    have hle_θγ : κ * Real.exp (ρ * ξ) ≤ θ / γ := by
      calc
        κ * Real.exp (ρ * ξ) ≤ κ * 1 := mul_le_mul_of_nonneg_left hexp_le_one hκ0.le
        _ ≤ θ / γ := by linarith
    exact hsub_le.trans (le_min hle_exp hle_θγ)
  · push Not at hξ
    rw [lowerV_eq_zero_of_ge hε hκ0 hξ.le]
    exact (upperV_pos hγ hθ ρ ξ).le

/-- Repaired lower-solution differential inequality with `(1 - B̄) V̲` (`main.tex:1844`):
needed to show `T₂[(B, I, V)] ≥ I̲` for all `(B, I, V) ∈ Γ̃`. -/
theorem lower_condition_I_sharp {D a γ θ ρ ε κ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (min (admissibleRhoBar D a γ θ - ρ) ρ))
    (hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ)
    (hκ0 : 0 < κ)
    (hR_bound : upperA1 D a (speedCurve D a γ θ ρ) ρ * Real.exp (ρ * lowerXi3 ε κ) ≤
      lowerRatioR D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε - 1) :
    let c := speedCurve D a γ θ ρ
    let c_eps := speedCurve D a γ θ (ρ + ε)
    ∀ ξ ≠ lowerXi2 D a c c_eps ρ ε κ,
      c * deriv (lowerI D a c c_eps ρ ε κ) ξ -
        D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) ξ ≤
      -a * lowerI D a c c_eps ρ ε κ ξ +
        (1 - upperB D a c ρ ξ) * lowerV ρ ε κ ξ := by
  intro c c_eps ξ hne
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε.2, min_le_left (admissibleRhoBar D a γ θ - ρ) ρ]⟩
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  have hR_gt : 1 < lowerRatioR D a c c_eps ρ ε :=
    one_lt_lowerRatioR hD ha hγ hθ hρε hc_lt
  have h1 := (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1
  change 0 < c * ρ + a - D * ρ ^ 2 at h1
  have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
    rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
  have hB2_eq : (c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε =
      lowerRatioR D a c c_eps ρ ε := by
    rw [lowerB2_def, lowerRatioR_def]
    ring
  have hpI := piecewise_max_sub_exp_derivs ρ (mul_pos hκ0 hA2) hB2 hε.1
  have hIeq : (fun x ↦ max ((κ * upperA2 D a c ρ) * Real.exp (ρ * x) -
      lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * x)) 0) = lowerI D a c c_eps ρ ε κ := by
    ext x; simp [lowerI_apply, mul_assoc]
  have hxI : (1 / ε) * Real.log ((κ * upperA2 D a c ρ) / lowerB2 D a c_eps ρ ε) =
      lowerXi2 D a c c_eps ρ ε κ := (lowerXi2_def D a c c_eps ρ ε κ).symm
  rw [hIeq, hxI] at hpI
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hd1, hd2⟩ := hpI.1 ξ hlt
    have hIval : lowerI D a c c_eps ρ ε κ ξ =
        κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
          lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
      lowerI_eq_exp_of_le hA2 hB2 hε.1 hκ0 hlt.le
    have hid : c * deriv (lowerI D a c c_eps ρ ε κ) ξ -
          D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) ξ + a * lowerI D a c c_eps ρ ε κ ξ =
        κ * Real.exp (ρ * ξ) - lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
      rw [hd1.deriv, hd2.deriv, hIval]
      calc
        c * (ρ * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
              (ρ + ε) * lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) -
            D * (ρ ^ 2 * (κ * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
              (ρ + ε) ^ 2 * lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ)) +
            a * (κ * upperA2 D a c ρ * Real.exp (ρ * ξ) -
              lowerB2 D a c_eps ρ ε * Real.exp ((ρ + ε) * ξ))
            = κ * ((c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ) * Real.exp (ρ * ξ) -
                ((c * (ρ + ε) + a - D * (ρ + ε) ^ 2) * lowerB2 D a c_eps ρ ε) *
                  Real.exp ((ρ + ε) * ξ) := by ring
        _ = κ * Real.exp (ρ * ξ) -
              lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) := by
          rw [hA2_eq, hB2_eq, mul_one]
    by_cases hξ3 : ξ ≤ lowerXi3 ε κ
    · have hVval : lowerV ρ ε κ ξ = κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ) :=
        lowerV_eq_exp_of_le hε.1 hκ0 hξ3
      have hB_le : upperB D a c ρ ξ ≤ upperA1 D a c ρ * Real.exp (ρ * ξ) := by
        rw [upperB_apply]
        exact min_le_left _ _
      have hB_nn : 0 ≤ upperB D a c ρ ξ := (upperB_pos hA1 ξ).le
      have hε_lt_ρ : ε < ρ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have heps_xi3 : Real.exp (ε * lowerXi3 ε κ) = κ := by
        rw [lowerXi3_def, ← mul_assoc, mul_one_div_cancel hε.1.ne', one_mul, Real.exp_log hκ0]
      have h_exp_prod : κ * Real.exp (ρ * ξ) * Real.exp (ρ * ξ) ≤
          Real.exp ((ρ + ε) * ξ) * Real.exp (ρ * lowerXi3 ε κ) := by
        calc
          κ * Real.exp (ρ * ξ) * Real.exp (ρ * ξ)
              = Real.exp (ε * lowerXi3 ε κ) * Real.exp (ρ * ξ) * Real.exp (ρ * ξ) := by
            rw [heps_xi3]
          _ = Real.exp ((ρ + ε) * ξ) * Real.exp (ε * lowerXi3 ε κ + (ρ - ε) * ξ) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          _ ≤ Real.exp ((ρ + ε) * ξ) * Real.exp (ε * lowerXi3 ε κ + (ρ - ε) * lowerXi3 ε κ) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hξ3 (sub_pos.mpr hε_lt_ρ).le)
          _ = Real.exp ((ρ + ε) * ξ) * Real.exp (ρ * lowerXi3 ε κ) := by
            congr 2; ring
      have hBV : upperB D a c ρ ξ * lowerV ρ ε κ ξ ≤
          (lowerRatioR D a c c_eps ρ ε - 1) * Real.exp ((ρ + ε) * ξ) := by
        calc
          upperB D a c ρ ξ * lowerV ρ ε κ ξ
              ≤ upperB D a c ρ ξ * (κ * Real.exp (ρ * ξ)) := by
            rw [hVval]
            exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hB_nn
          _ ≤ (upperA1 D a c ρ * Real.exp (ρ * ξ)) * (κ * Real.exp (ρ * ξ)) :=
            mul_le_mul_of_nonneg_right hB_le (mul_nonneg hκ0.le (Real.exp_pos _).le)
          _ = upperA1 D a c ρ * (κ * Real.exp (ρ * ξ) * Real.exp (ρ * ξ)) := by ring
          _ ≤ upperA1 D a c ρ * (Real.exp ((ρ + ε) * ξ) * Real.exp (ρ * lowerXi3 ε κ)) :=
            mul_le_mul_of_nonneg_left h_exp_prod hA1.le
          _ = (upperA1 D a c ρ * Real.exp (ρ * lowerXi3 ε κ)) * Real.exp ((ρ + ε) * ξ) := by ring
          _ ≤ (lowerRatioR D a c c_eps ρ ε - 1) * Real.exp ((ρ + ε) * ξ) :=
            mul_le_mul_of_nonneg_right hR_bound (Real.exp_pos _).le
      rw [hVval] at hBV ⊢
      have h1V : (1 - upperB D a c ρ ξ) * (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) =
          (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) -
            upperB D a c ρ ξ * (κ * Real.exp (ρ * ξ) - Real.exp ((ρ + ε) * ξ)) := by ring
      linarith [hid, hBV, h1V]
    · push Not at hξ3
      rw [lowerV_eq_zero_of_ge hε.1 hκ0 hξ3.le, mul_zero]
      have heps_ge : κ ≤ Real.exp (ε * ξ) := by
        have heps_xi3 : Real.exp (ε * lowerXi3 ε κ) = κ := by
          rw [lowerXi3_def, ← mul_assoc, mul_one_div_cancel hε.1.ne', one_mul, Real.exp_log hκ0]
        rw [← heps_xi3, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hξ3.le hε.1.le
      have hκexp : κ * Real.exp (ρ * ξ) ≤ Real.exp ((ρ + ε) * ξ) := by
        rw [add_mul, Real.exp_add, mul_comm (Real.exp (ρ * ξ))]
        exact mul_le_mul_of_nonneg_right heps_ge (Real.exp_pos _).le
      have hRexp : Real.exp ((ρ + ε) * ξ) ≤
          lowerRatioR D a c c_eps ρ ε * Real.exp ((ρ + ε) * ξ) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hR_gt.le
      linarith
  · obtain ⟨hd1, hd2⟩ := hpI.2.1 ξ hgt
    have hIval : lowerI D a c c_eps ρ ε κ ξ = 0 :=
      lowerI_eq_zero_of_ge hA2 hB2 hε.1 hκ0 hgt.le
    rw [hd1.deriv, hd2.deriv, hIval]
    have h1B : 0 ≤ 1 - upperB D a c ρ ξ := sub_nonneg.mpr (upperB_le_one D a c ρ ξ)
    have hVnn : 0 ≤ lowerV ρ ε κ ξ := lowerV_nonneg ρ ε κ ξ
    linarith [mul_nonneg h1B hVnn]

end Papers.arxiv_2601_02568

