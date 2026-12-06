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

public import Papers.arxiv_2601_02568.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linearization Spectra, Dispersion Curve, and Admissible Speed Thresholds

Spectral analysis of `A(ρ)`, positivity and coercivity of the invasion speed curve
`S(ρ) = λ₂(ρ) / ρ`, case analysis for positivity of the eigenvector `ν₂(ρ)`, small-`ρ`
asymptotics of `H₄(ρ) > S(ρ)`, and admissible decay-rate choice `\bar ρ` and wave speed
`\bar c = S(\bar ρ)`.

## Main declarations

* **Eigenvalues & eigenvectors**: `linMat_mulVec_nu1`, `lambda2_char`, `lambda3_char`,
  `lambda3_lt_lambda2`, `lambda2_gt_quad`, `lambda2_pos`,
  `linMat_mulVec_nu2`.
* **Speed curve & minimum speed**: `continuousOn_speedCurve`, `tendsto_speedCurve_nhdsGT_zero`,
  `tendsto_speedCurve_atTop`, `exists_strictAntiOn_speedCurve_near_zero`, `minSpeedRho_mem`,
  `minSpeed_pos`, `minSpeed_le`, `minSpeed_lt_of_lt_minSpeedRho`.
* **Eigenvector positivity & boundary curves**: `lem_cases`,
  `lem_cases_boundary_counterexample`, `speedCurve_lt_H4_near_zero`, `admissibleRhoBar_pos`,
  `H1_lt_speedCurve_of_lt_bar`,
  `H3_lt_speedCurve_of_lt_bar`, `speedCurve_lt_H4_of_lt_bar`,
  `exists_rho_eps_of_gt_admissibleSpeedBar`.

## Source correspondence

* `main.tex:401-453`: `A(ρ)` eigenpairs, Lemma 1 (behavior near `0` and `∞`, global minimizer
  `ρ_m`).
* `main.tex:457-594`: Lemma 2 (`λ₂ > 0`) and Lemma 3 (`λ₂ > D ρ² - a`).
* `main.tex:618-902`: Lemma 4, thresholds `\rho_*, \check\rho, \tilde\rho`,
  `\bar\rho`, and Lemma 5 (`\label{lem:asymptotic}` / `\label{lem:H4>S_near_zero}`).
* `main.tex:937-966`: choice of `ρ, ε, c_ε` for `c > \bar c`.

## Formalization notes

* In `main.tex:629` (`\label{lem:cases}` Case 4), positivity of `ν₂` fails at the endpoint
  `ρ = ρ_*` (where `λ₂(ρ_*) + 1 - D ρ_*² = 0` and `(ν₂ ρ_*) 0 = 0`), witnessed explicitly by
  `lem_cases_boundary_counterexample` at `(D, a, γ, θ, ρ) = (5, 21, 1, 80, 1)`; the repaired
  Case 4 restricts to `0 < ρ < ρ_*`.
* In `main.tex:939`, the text writes that `S` is increasing on `(0, \bar ρ]`, whereas `S` decreases
  near `0⁺`; choosing `ρ = sSup { r ∈ (0, \bar ρ] | c ≤ S r }` still gives `S(ρ) = c` and
  `S(ρ + ε) < c` for every `0 < ε < \bar ρ - ρ` (`exists_rho_eps_of_gt_admissibleSpeedBar`).
-/

public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2601_02568

/-! ### 1. Linearization Spectra and Characteristic Identities -/

theorem linMat_mulVec_nu1 (D a γ θ ρ : ℝ) :
    (linMat D a γ θ ρ) *ᵥ nu1 = lambda1 D ρ • nu1 := by
  ext i
  fin_cases i <;>
    simp [linMat_apply, nu1_def, lambda1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem lambda2_char (D a γ θ ρ : ℝ) (hθ : 0 ≤ θ) :
    (lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + γ - ρ ^ 2) = θ := by
  set s := Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)
  have hnonneg : 0 ≤ (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ := by positivity
  have hs : s ^ 2 = (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ := Real.sq_sqrt hnonneg
  rw [lambda2_def]
  have hid :
      4 * ((ρ ^ 2 + D * ρ ^ 2 - a - γ + s) / 2 + a - D * ρ ^ 2) *
          ((ρ ^ 2 + D * ρ ^ 2 - a - γ + s) / 2 + γ - ρ ^ 2) =
        s ^ 2 - (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 := by
    ring
  linarith

theorem lambda3_char (D a γ θ ρ : ℝ) (hθ : 0 ≤ θ) :
    (lambda3 D a γ θ ρ + a - D * ρ ^ 2) * (lambda3 D a γ θ ρ + γ - ρ ^ 2) = θ := by
  set s := Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)
  have hnonneg : 0 ≤ (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ := by positivity
  have hs : s ^ 2 = (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ := Real.sq_sqrt hnonneg
  rw [lambda3_def]
  have hid :
      4 * ((ρ ^ 2 + D * ρ ^ 2 - a - γ - s) / 2 + a - D * ρ ^ 2) *
          ((ρ ^ 2 + D * ρ ^ 2 - a - γ - s) / 2 + γ - ρ ^ 2) =
        s ^ 2 - (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 := by
    ring
  linarith

theorem lambda3_lt_lambda2 {D a γ θ : ℝ} (hθ : 0 < θ) (ρ : ℝ) :
    lambda3 D a γ θ ρ < lambda2 D a γ θ ρ := by
  have hs : 0 < Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [lambda3_def, lambda2_def]
  linarith

/-- Core lower bound `λ₂(ρ) > D ρ² - a` assuming only `0 < θ`. -/
theorem lambda2_gt_quad_of_pos {D a γ θ : ℝ} (hθ : 0 < θ) (ρ : ℝ) :
    D * ρ ^ 2 - a < lambda2 D a γ θ ρ := by
  set u := ρ ^ 2 - D * ρ ^ 2 + a - γ
  have hsq : u ^ 2 < u ^ 2 + 4 * θ := by linarith
  have habs : |u| < Real.sqrt (u ^ 2 + 4 * θ) := by
    rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) hsq
  have hle : -u ≤ |u| := neg_le_abs u
  have hpos : 0 < u + Real.sqrt (u ^ 2 + 4 * θ) := by linarith
  rw [lambda2_def]
  change D * ρ ^ 2 - a < (ρ ^ 2 + D * ρ ^ 2 - a - γ + Real.sqrt (u ^ 2 + 4 * θ)) / 2
  linarith

/-- Lemma 3 (`\label{estimate_lambda_lemma}`, `main.tex:579`):
`λ₂(ρ) > D ρ² - a` under `θ > a γ`. -/
theorem lambda2_gt_quad {D a γ θ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ) (ρ : ℝ) :
    D * ρ ^ 2 - a < lambda2 D a γ θ ρ :=
  lambda2_gt_quad_of_pos (lt_trans (mul_pos ha hγ) hθ) ρ

/-- Lemma 2 (`main.tex:457`): `λ₂(ρ) > 0` for all `ρ : ℝ` under `0 ≤ D`, `0 < a`, `0 < γ`,
`a γ < θ`. -/
theorem lambda2_pos {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (ρ : ℝ) : 0 < lambda2 D a γ θ ρ := by
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  set A := ρ ^ 2 - γ
  set B := D * ρ ^ 2 - a
  have hAB_sum : A + B = ρ ^ 2 + D * ρ ^ 2 - a - γ := by ring
  have hAB_diff : A - B = ρ ^ 2 - D * ρ ^ 2 + a - γ := by ring
  rw [lambda2_def, ← hAB_sum, ← hAB_diff]
  by_cases hsum : 0 ≤ A + B
  · have hs : 0 < Real.sqrt ((A - B) ^ 2 + 4 * θ) := Real.sqrt_pos.mpr (by positivity)
    linarith
  · push Not at hsum
    have hmul : A * B ≤ a * γ := by
      by_cases hA : 0 ≤ A
      · have hB : B ≤ 0 := by linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hA hB).trans (by positivity)
      · push Not at hA
        by_cases hB : 0 ≤ B
        · exact (mul_nonpos_of_nonpos_of_nonneg hA.le hB).trans (by positivity)
        · push Not at hB
          have hA' : -A ≤ γ := by dsimp [A]; linarith [sq_nonneg ρ]
          have hB' : -B ≤ a := by dsimp [B]; nlinarith [sq_nonneg ρ]
          calc
            A * B = (-A) * (-B) := by ring
            _ ≤ γ * a := mul_le_mul hA' hB' (by linarith) hγ.le
            _ = a * γ := mul_comm γ a
    have hlt : A * B < θ := lt_of_le_of_lt hmul hθ
    have hsq : (A + B) ^ 2 < (A - B) ^ 2 + 4 * θ := by nlinarith
    have habs : -(A + B) < Real.sqrt ((A - B) ^ 2 + 4 * θ) := by
      have heq : -(A + B) = Real.sqrt ((A + B) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hsum]
      rw [heq]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

theorem linMat_mulVec_nu2 {D a γ θ ρ : ℝ} (hθ : 0 < θ)
    (h1 : lambda2 D a γ θ ρ + 1 - D * ρ ^ 2 ≠ 0) :
    (linMat D a γ θ ρ) *ᵥ nu2 D a γ θ ρ = lambda2 D a γ θ ρ • nu2 D a γ θ ρ := by
  have h2 : lambda2 D a γ θ ρ + a - D * ρ ^ 2 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (by linarith [lambda2_gt_quad_of_pos (D := D) (a := a) (γ := γ) hθ ρ]))
  have hchar : θ * (lambda2 D a γ θ ρ + a - D * ρ ^ 2)⁻¹ = lambda2 D a γ θ ρ + γ - ρ ^ 2 := by
    have h0 := lambda2_char D a γ θ ρ hθ.le
    calc
      θ * (lambda2 D a γ θ ρ + a - D * ρ ^ 2)⁻¹
          = (lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + γ - ρ ^ 2) *
              (lambda2 D a γ θ ρ + a - D * ρ ^ 2)⁻¹ := by rw [h0]
      _ = (lambda2 D a γ θ ρ + γ - ρ ^ 2) * (lambda2 D a γ θ ρ + a - D * ρ ^ 2) *
              (lambda2 D a γ θ ρ + a - D * ρ ^ 2)⁻¹ := by ring
      _ = lambda2 D a γ θ ρ + γ - ρ ^ 2 := mul_inv_cancel_right₀ h2 _
  have hnu0 : nu2 D a γ θ ρ 0 = (lambda2 D a γ θ ρ + 1 + a - D * ρ ^ 2) /
      ((lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + 1 - D * ρ ^ 2)) := by
    rw [nu2_def]; rfl
  have hnu1 : nu2 D a γ θ ρ 1 = 1 / (lambda2 D a γ θ ρ + a - D * ρ ^ 2) := by
    rw [nu2_def]; rfl
  have hnu2 : nu2 D a γ θ ρ 2 = 1 := by
    rw [nu2_def]; rfl
  refine funext fun i ↦ ?_
  match i with
  | 0 =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      linMat_apply, linMat_apply, linMat_apply,
      hnu0, hnu1, hnu2, Pi.smul_apply, smul_eq_mul, hnu0]
    dsimp only
    field_simp [h1, h2]
    ring
  | 1 =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      linMat_apply, linMat_apply, linMat_apply,
      hnu0, hnu1, hnu2, Pi.smul_apply, smul_eq_mul, hnu1]
    dsimp only
    field_simp [h2]
    ring
  | 2 =>
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      linMat_apply, linMat_apply, linMat_apply,
      hnu0, hnu1, hnu2, Pi.smul_apply, smul_eq_mul, hnu2]
    dsimp only
    rw [zero_mul, zero_add, one_div, hchar]
    ring

/-! ### 2. Speed Curve Positivity, Asymptotics, Decay Near Zero, and Global Minimum -/

theorem speedCurve_pos {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < speedCurve D a γ θ ρ := by
  rw [speedCurve_def]
  exact div_pos (lambda2_pos hD ha hγ hθ ρ) hρ

theorem continuous_lambda2 (D a γ θ : ℝ) : Continuous (lambda2 D a γ θ) := by
  have hfun : lambda2 D a γ θ = fun ρ : ℝ ↦
      (ρ ^ 2 + D * ρ ^ 2 - a - γ + Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)) / 2 :=
    funext fun ρ ↦ lambda2_def D a γ θ ρ
  rw [hfun]
  fun_prop

theorem continuousOn_speedCurve (D a γ θ : ℝ) : ContinuousOn (speedCurve D a γ θ) (Ioi 0) := by
  have hfun : speedCurve D a γ θ = fun ρ ↦ lambda2 D a γ θ ρ / ρ :=
    funext fun ρ ↦ speedCurve_def D a γ θ ρ
  rw [hfun]
  exact (continuous_lambda2 D a γ θ).continuousOn.div continuousOn_id fun x hx ↦ ne_of_gt hx

theorem tendsto_speedCurve_nhdsGT_zero {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) : Tendsto (speedCurve D a γ θ) (𝓝[>] 0) atTop := by
  have h0 : 0 < lambda2 D a γ θ 0 := lambda2_pos hD ha hγ hθ 0
  have hcont : Tendsto (lambda2 D a γ θ) (𝓝[>] 0) (𝓝 (lambda2 D a γ θ 0)) :=
    (continuous_lambda2 D a γ θ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), lambda2 D a γ θ 0 / 2 < lambda2 D a γ θ ρ :=
    hcont.eventually (Ioi_mem_nhds (by linarith))
  have hbd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (lambda2 D a γ θ 0 / 2) * ρ⁻¹ ≤ speedCurve D a γ θ ρ := by
    filter_upwards [hev, self_mem_nhdsWithin] with ρ hρl hρpos
    rw [speedCurve_def, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hρl.le (inv_nonneg.mpr (le_of_lt hρpos))
  refine tendsto_atTop_mono' _ hbd ?_
  exact Tendsto.const_mul_atTop (by linarith) tendsto_inv_nhdsGT_zero

theorem tendsto_speedCurve_atTop {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) : Tendsto (speedCurve D a γ θ) atTop atTop := by
  have hbd : ∀ᶠ ρ in atTop, D * ρ - a / ρ ≤ speedCurve D a γ θ ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hlt := lambda2_gt_quad (D := D) ha hγ hθ ρ
    rw [speedCurve_def]
    calc
      D * ρ - a / ρ = (D * ρ ^ 2 - a) / ρ := by field_simp [hρ.ne']
      _ ≤ lambda2 D a γ θ ρ / ρ := (div_le_div_iff_of_pos_right hρ).mpr hlt.le
  refine tendsto_atTop_mono' _ hbd ?_
  have hlin : Tendsto (fun ρ : ℝ ↦ D * ρ) atTop atTop := tendsto_id.const_mul_atTop hD
  have hdiv : Tendsto (fun ρ : ℝ ↦ a / ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun ρ : ℝ ↦ D * ρ - a / ρ) atTop atTop := by
    simpa [sub_eq_add_neg] using hlin.atTop_add hdiv.neg
  exact hsub

/-- Lemma 1 (small-`ρ` decay, `main.tex:438`): `S` is strictly decreasing near `0⁺`. -/
theorem exists_strictAntiOn_speedCurve_near_zero {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) :
    ∃ δ > 0, StrictAntiOn (speedCurve D a γ θ) (Ioo 0 δ) := by
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  let r : ℝ → ℝ := fun ρ ↦ (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ
  let r' : ℝ → ℝ := fun ρ ↦ 4 * (1 - D) * ρ * (ρ ^ 2 - D * ρ ^ 2 + a - γ)
  let l' : ℝ → ℝ := fun ρ ↦ ((1 + D) * ρ + r' ρ / (4 * Real.sqrt (r ρ)))
  have hr_pos : ∀ ρ : ℝ, 0 < r ρ := fun ρ ↦ by dsimp [r]; positivity
  have hr_deriv : ∀ ρ : ℝ, HasDerivAt r (r' ρ) ρ := by
    intro ρ
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - D * x ^ 2 + a - γ) (2 * (1 - D) * ρ) ρ := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ ^ 1) ρ := hasDerivAt_pow 2 ρ
      have h2 := ((hsq.sub (hsq.const_mul D)).add_const a).sub_const γ
      refine h2.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - D * x ^ 2 + a - γ) ^ 2 + 4 * θ)
        (2 * (ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 1 * (2 * (1 - D) * ρ)) ρ :=
      (h1.pow 2).add_const (4 * θ)
    refine h2.congr_deriv ?_
    dsimp [r']
    ring
  have hl_deriv : ∀ ρ : ℝ, HasDerivAt (lambda2 D a γ θ) (l' ρ) ρ := by
    intro ρ
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (r x))
        (r' ρ / (2 * Real.sqrt (r ρ))) ρ := (hr_deriv ρ).sqrt (hr_pos ρ).ne'
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + D * x ^ 2 - a - γ) (2 * (1 + D) * ρ) ρ := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ ^ 1) ρ := hasDerivAt_pow 2 ρ
      have h2 := ((hsq.add (hsq.const_mul D)).sub_const a).sub_const γ
      refine h2.congr_deriv ?_
      ring
    have hsum := (hpoly.add hsqrt).div_const 2
    have hfun : lambda2 D a γ θ =
        fun x : ℝ ↦ (x ^ 2 + D * x ^ 2 - a - γ + Real.sqrt (r x)) / 2 :=
      funext fun x ↦ lambda2_def D a γ θ x
    rw [hfun]
    refine hsum.congr_deriv ?_
    dsimp [l']
    ring
  have hl'_cont : Continuous l' := by
    dsimp [l', r', r]
    refine (continuous_const.mul continuous_id).add ?_
    refine Continuous.div ?_ ?_ (fun ρ ↦ by positivity)
    · fun_prop
    · refine continuous_const.mul (Continuous.sqrt ?_)
      fun_prop
  have hl'_zero : l' 0 = 0 := by
    dsimp [l', r']
    simp
  let num : ℝ → ℝ := fun ρ ↦ l' ρ * ρ - lambda2 D a γ θ ρ
  have hnum_cont : Continuous num := (hl'_cont.mul continuous_id).sub (continuous_lambda2 D a γ θ)
  have hnum_zero : num 0 < 0 := by
    dsimp [num]
    rw [hl'_zero]
    linarith [lambda2_pos hD ha hγ hθ 0]
  have hnhds : ∀ᶠ ρ in 𝓝 (0 : ℝ), num ρ < 0 := hnum_cont.continuousAt.eventually (by
    exact IsOpen.mem_nhds isOpen_Iio hnum_zero)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ_pos, ?_⟩
  have hderiv_neg : ∀ ρ ∈ Ioo 0 δ, deriv (speedCurve D a γ θ) ρ < 0 := by
    intro ρ hρ
    have hne : ρ ≠ 0 := hρ.1.ne'
    have hq : HasDerivAt (speedCurve D a γ θ)
        ((l' ρ * ρ - lambda2 D a γ θ ρ) / ρ ^ 2) ρ := by
      have hfun : speedCurve D a γ θ = fun x ↦ lambda2 D a γ θ x / x :=
        funext fun x ↦ speedCurve_def D a γ θ x
      rw [hfun]
      exact ((hl_deriv ρ).fun_div (hasDerivAt_id ρ) hne).congr_deriv (by simp)
    rw [hq.deriv]
    have hmem : ρ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
      exact hρ.2
    exact div_neg_of_neg_of_pos (hball hmem) (sq_pos_of_ne_zero hne)
  exact strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
    ((continuousOn_speedCurve D a γ θ).mono Ioo_subset_Ioi_self)
    (fun ρ hρ ↦ by rw [interior_Ioo] at hρ; exact hderiv_neg ρ hρ)

private lemma exists_bracket_speedCurve {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (M : ℝ) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 1 ≤ r₂ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r₁ ∨ r₂ < ρ → M < speedCurve D a γ θ ρ := by
  have h0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), M < speedCurve D a γ θ ρ :=
    (tendsto_speedCurve_nhdsGT_zero hD.le ha hγ hθ).eventually (eventually_gt_atTop M)
  rw [eventually_nhdsWithin_iff] at h0
  obtain ⟨δ₁, hδ₁, h0'⟩ := Metric.mem_nhds_iff.mp h0
  have hinf : ∀ᶠ ρ in atTop, M < speedCurve D a γ θ ρ :=
    (tendsto_speedCurve_atTop hD ha hγ hθ).eventually (eventually_gt_atTop M)
  obtain ⟨R₂, hinf'⟩ := eventually_atTop.mp hinf
  refine ⟨min (δ₁ / 2) 1, max R₂ 1, by positivity, min_le_right _ _, le_max_right _ _, ?_⟩
  rintro ρ hρ (hlt | hgt)
  · have hmem : ρ ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ]
      linarith [min_le_left (δ₁ / 2) 1]
    exact h0' hmem hρ
  · exact hinf' ρ (le_trans (le_max_left R₂ 1) hgt.le)

/-- Lemma 1 (global minimum attainment, `main.tex:443-453`): `S` attains `c_m` at `ρ_m > 0`,
and `ρ_m` is the smallest positive minimizer with `0 < c_m`. -/
theorem minSpeedRho_mem {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) :
    0 < minSpeedRho D a γ θ ∧
      speedCurve D a γ θ (minSpeedRho D a γ θ) = minSpeed D a γ θ := by
  obtain ⟨r₁, r₂, hr₁, hr₁1, h1r₂, hout⟩ :=
    exists_bracket_speedCurve hD ha hγ hθ (speedCurve D a γ θ 1)
  have hIcc : (Icc r₁ r₂).Nonempty := ⟨1, hr₁1, h1r₂⟩
  have hcont : ContinuousOn (speedCurve D a γ θ) (Icc r₁ r₂) :=
    (continuousOn_speedCurve D a γ θ).mono fun x hx ↦ lt_of_lt_of_le hr₁ hx.1
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc hcont
  have hmin_all : IsMinOn (speedCurve D a γ θ) (Ioi 0) ρ₀ := by
    intro ρ hρ
    by_cases hmem : ρ ∈ Icc r₁ r₂
    · exact hρ₀_min hmem
    · have hout_ρ : ρ < r₁ ∨ r₂ < ρ := by
        rw [mem_Icc, not_and_or] at hmem
        rcases hmem with h | h
        · exact Or.inl (lt_of_not_ge h)
        · exact Or.inr (lt_of_not_ge h)
      have h1_mem : (1 : ℝ) ∈ Icc r₁ r₂ := ⟨hr₁1, h1r₂⟩
      exact le_trans (hρ₀_min h1_mem) (hout ρ hρ hout_ρ).le
  have hcm_eq : minSpeed D a γ θ = speedCurve D a γ θ ρ₀ := by
    rw [minSpeed_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨speedCurve D a γ θ ρ₀, by rintro _ ⟨ρ, hρ, rfl⟩; exact hmin_all hρ⟩
        ⟨ρ₀, lt_of_lt_of_le hr₁ hρ₀_mem.1, rfl⟩
    · refine le_csInf ⟨speedCurve D a γ θ 1, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hmin_all hρ
  let Smin : Set ℝ := { ρ : ℝ | 0 < ρ ∧ speedCurve D a γ θ ρ = minSpeed D a γ θ }
  have hSmin_ne : Smin.Nonempty := ⟨ρ₀, lt_of_lt_of_le hr₁ hρ₀_mem.1, hcm_eq.symm⟩
  have hSmin_sub : Smin ⊆ Icc r₁ r₂ := by
    intro ρ ⟨hρpos, hρeq⟩
    by_contra hnot
    have hout_ρ : ρ < r₁ ∨ r₂ < ρ := by
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hlt := hout ρ hρpos hout_ρ
    have h1_le : speedCurve D a γ θ ρ₀ ≤ speedCurve D a γ θ 1 := hρ₀_min ⟨hr₁1, h1r₂⟩
    linarith [hcm_eq]
  have hSmin_eq : Smin = Icc r₁ r₂ ∩ (speedCurve D a γ θ ⁻¹' {minSpeed D a γ θ}) := by
    ext ρ
    refine ⟨fun h ↦ ⟨hSmin_sub h, h.2⟩, fun ⟨hI, heq⟩ ↦ ⟨lt_of_lt_of_le hr₁ hI.1, heq⟩⟩
  have hSmin_closed : IsClosed Smin := by
    rw [hSmin_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSmin_bdd : BddBelow Smin := ⟨r₁, fun ρ hρ ↦ (hSmin_sub hρ).1⟩
  have hmem := hSmin_closed.csInf_mem hSmin_ne hSmin_bdd
  rw [minSpeedRho_def]
  exact hmem

theorem minSpeed_le {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    {ρ : ℝ} (hρ : 0 < ρ) : minSpeed D a γ θ ≤ speedCurve D a γ θ ρ := by
  have hbdd : BddBelow (speedCurve D a γ θ '' Ioi 0) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (speedCurve_pos hD.le ha hγ hθ hr).le⟩
  rw [minSpeed_def]
  exact csInf_le hbdd ⟨ρ, hρ, rfl⟩

theorem minSpeed_pos {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ) :
    0 < minSpeed D a γ θ := by
  obtain ⟨hpos, heq⟩ := minSpeedRho_mem hD ha hγ hθ
  rw [← heq]
  exact speedCurve_pos hD.le ha hγ hθ hpos

theorem minSpeed_lt_of_lt_minSpeedRho {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) {ρ : ℝ} (hρ : 0 < ρ) (hlt : ρ < minSpeedRho D a γ θ) :
    minSpeed D a γ θ < speedCurve D a γ θ ρ := by
  have hle := minSpeed_le hD ha hγ hθ hρ
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmem : ρ ∈ { r : ℝ | 0 < r ∧ speedCurve D a γ θ r = minSpeed D a γ θ } := ⟨hρ, heq.symm⟩
  obtain ⟨r₁, r₂, hr₁, -, -, hout⟩ :=
    exists_bracket_speedCurve hD ha hγ hθ (minSpeed D a γ θ + 1)
  have hbdd : BddBelow { r : ℝ | 0 < r ∧ speedCurve D a γ θ r = minSpeed D a γ θ } := by
    refine ⟨r₁, fun r ⟨hrpos, hreq⟩ ↦ ?_⟩
    by_contra hnot
    have hout_r := hout r hrpos (Or.inl (lt_of_not_ge hnot))
    linarith
  have := csInf_le hbdd hmem
  rw [← minSpeedRho_def] at this
  linarith

/-! ### 3. Eigenvector Positivity (`lem:cases`), `H₁..H₄`, and Admissible Speed `\bar c` -/

theorem nu2_one_pos {D a γ θ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ) (ρ : ℝ) :
    0 < nu2 D a γ θ ρ 1 := by
  have hgt : 0 < lambda2 D a γ θ ρ + a - D * ρ ^ 2 := by
    linarith [lambda2_gt_quad (D := D) ha hγ hθ ρ]
  rw [nu2_def]
  simp only [Matrix.cons_val_one]
  exact one_div_pos.mpr hgt

theorem nu2_two_pos (D a γ θ ρ : ℝ) : 0 < nu2 D a γ θ ρ 2 := by
  rw [nu2_def]
  simp

theorem nu2_zero_pos_iff {D a γ θ ρ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hρ : 0 < ρ) :
    0 < nu2 D a γ θ ρ 0 ↔ H1 D ρ < speedCurve D a γ θ ρ := by
  have hgt : 0 < lambda2 D a γ θ ρ + a - D * ρ ^ 2 := by
    linarith [lambda2_gt_quad (D := D) ha hγ hθ ρ]
  have hnum : 0 < lambda2 D a γ θ ρ + 1 + a - D * ρ ^ 2 := by linarith
  have hiff : 0 < lambda2 D a γ θ ρ + 1 - D * ρ ^ 2 ↔ H1 D ρ < speedCurve D a γ θ ρ := by
    rw [H1_def, speedCurve_def]
    constructor
    · intro h
      have h1 : D * ρ ^ 2 - 1 < lambda2 D a γ θ ρ := by linarith
      calc
        D * ρ - 1 / ρ = (D * ρ ^ 2 - 1) / ρ := by field_simp [hρ.ne']
        _ < lambda2 D a γ θ ρ / ρ := (div_lt_div_iff_of_pos_right hρ).mpr h1
    · intro h
      have h1 : (D * ρ ^ 2 - 1) / ρ < lambda2 D a γ θ ρ / ρ := by
        calc
          (D * ρ ^ 2 - 1) / ρ = D * ρ - 1 / ρ := by field_simp [hρ.ne']
          _ < lambda2 D a γ θ ρ / ρ := h
      have h2 := (div_lt_div_iff_of_pos_right hρ).mp h1
      linarith
  rw [nu2_def, Matrix.cons_val_zero]
  constructor
  · intro h
    have hden : 0 < (lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + 1 - D * ρ ^ 2) :=
      (div_pos_iff_of_pos_left hnum).mp h
    exact hiff.mp ((mul_pos_iff_of_pos_left hgt).mp hden)
  · intro h
    exact div_pos hnum (mul_pos hgt (hiff.mpr h))

theorem H1_lt_speedCurve_near_zero {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) :
    ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, H1 D ρ < speedCurve D a γ θ ρ := by
  let M := max D 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  refine ⟨1 / Real.sqrt M, by positivity, fun ρ hρ ↦ ?_⟩
  have hsq : ρ ^ 2 < 1 / M := by
    have hlt : ρ < 1 / Real.sqrt M := hρ.2
    have h2 : ρ ^ 2 < (1 / Real.sqrt M) ^ 2 := sq_lt_sq' (by linarith [hρ.1]) hlt
    rwa [div_pow, one_pow, Real.sq_sqrt hM.le] at h2
  have hDρ : D * ρ ^ 2 < 1 := by
    have h1 : D * ρ ^ 2 ≤ M * ρ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left D 1) (sq_nonneg ρ)
    have h2 : M * ρ ^ 2 < M * (1 / M) := mul_lt_mul_of_pos_left hsq hM
    rw [mul_one_div_cancel hM.ne'] at h2
    linarith
  have hH1_neg : H1 D ρ < 0 := by
    rw [H1_def]
    calc
      D * ρ - 1 / ρ = (D * ρ ^ 2 - 1) / ρ := by field_simp [hρ.1.ne']
      _ < 0 := div_neg_of_neg_of_pos (by linarith) hρ.1
  exact lt_trans hH1_neg (speedCurve_pos hD ha hγ hθ hρ.1)

private lemma H1_lt_speedCurve_on_Ioo_of_disjoint {D a γ θ B : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hB : 0 < B)
    (hdisj : ∀ ρ ∈ Ioo 0 B, H1 D ρ ≠ speedCurve D a γ θ ρ) :
    ∀ ρ ∈ Ioo 0 B, H1 D ρ < speedCurve D a γ θ ρ := by
  obtain ⟨δ, hδ_pos, hnear⟩ := H1_lt_speedCurve_near_zero hD ha hγ hθ
  let r₀ := min (δ / 2) (B / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_B : r₀ < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₀_near : H1 D r₀ < speedCurve D a γ θ r₀ :=
    hnear r₀ ⟨hr₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  intro ρ hρ
  by_contra hnot
  have hle : speedCurve D a γ θ ρ ≤ H1 D ρ := le_of_not_gt hnot
  have hne : speedCurve D a γ θ ρ ≠ H1 D ρ := (hdisj ρ hρ).symm
  have hlt : speedCurve D a γ θ ρ < H1 D ρ := lt_of_le_of_ne hle hne
  let g : ℝ → ℝ := fun r ↦ H1 D r - speedCurve D a γ θ r
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have hH1 : ContinuousOn (H1 D) (Ioi 0) := by
      have : H1 D = fun r ↦ D * r - 1 / r := funext fun r ↦ H1_def D r
      rw [this]
      exact (continuous_const.mul continuous_id).continuousOn.sub
        (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx)
    exact hH1.sub (continuousOn_speedCurve D a γ θ)
  have hgr₀ : g r₀ < 0 := sub_neg.mpr hr₀_near
  have hgρ : 0 < g ρ := sub_pos.mpr hlt
  obtain ⟨c, hcI, hceq⟩ : ∃ c ∈ Icc (min r₀ ρ) (max r₀ ρ), g c = 0 := by
    rcases le_total r₀ ρ with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle']
      have hsub : Icc r₀ ρ ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hr₀_pos hx.1
      exact intermediate_value_Icc hle' (hg_cont.mono hsub) ⟨hgr₀.le, hgρ.le⟩
    · rw [min_eq_right hle', max_eq_left hle']
      have hsub : Icc ρ r₀ ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hρ.1 hx.1
      exact intermediate_value_Icc' hle' (hg_cont.mono hsub) ⟨hgr₀.le, hgρ.le⟩
  have hc_mem : c ∈ Ioo 0 B := by
    refine ⟨lt_of_lt_of_le (lt_min hr₀_pos hρ.1) hcI.1,
      lt_of_le_of_lt hcI.2 (max_lt hr₀_lt_B hρ.2)⟩
  exact hdisj c hc_mem (sub_eq_zero.mp hceq)

private lemma continuousOn_H1 (D : ℝ) : ContinuousOn (H1 D) (Ioi 0) := by
  have hfun : H1 D = fun r ↦ D * r - 1 / r := funext fun r ↦ H1_def D r
  rw [hfun]
  exact (continuous_const.mul continuous_id).continuousOn.sub
    (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx)

private lemma H1_lt_speedCurve_of_empty {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hempty : { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } = ∅)
    {ρ : ℝ} (hρ : 0 < ρ) : H1 D ρ < speedCurve D a γ θ ρ := by
  refine H1_lt_speedCurve_on_Ioo_of_disjoint hD ha hγ hθ (by linarith : 0 < ρ + 1) ?_ ρ
    ⟨hρ, by linarith⟩
  intro r hr heq
  have hmem : r ∈ { x : ℝ | 0 < x ∧ H1 D x = speedCurve D a γ θ x } := ⟨hr.1, heq⟩
  rw [hempty] at hmem
  exact hmem

private lemma H1_lt_speedCurve_of_lt_critRhoStar {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ)
    (hne : { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ }.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (hlt : ρ < critRhoStar D a γ θ) :
    H1 D ρ < speedCurve D a γ θ ρ := by
  have hstar_pos : 0 < critRhoStar D a γ θ := by
    obtain ⟨δ, hδ, hnear⟩ := H1_lt_speedCurve_near_zero hD ha hγ hθ
    have hbdd : ∀ r ∈ { r : ℝ | 0 < r ∧ H1 D r = speedCurve D a γ θ r }, δ ≤ r := by
      intro r ⟨hr, heq⟩
      by_contra hlt'
      have := hnear r ⟨hr, lt_of_not_ge hlt'⟩
      linarith
    rw [critRhoStar_def]
    exact lt_of_lt_of_le hδ (le_csInf hne hbdd)
  refine H1_lt_speedCurve_on_Ioo_of_disjoint hD ha hγ hθ hstar_pos ?_ ρ ⟨hρ, hlt⟩
  intro r hr heq
  have hbdd : BddBelow { x : ℝ | 0 < x ∧ H1 D x = speedCurve D a γ θ x } :=
    ⟨0, fun x hx ↦ hx.1.le⟩
  have hle := csInf_le hbdd ⟨hr.1, heq⟩
  rw [← critRhoStar_def] at hle
  linarith [hr.2]

/-- Lemma 4 (`\label{lem:cases}`, `main.tex:618-640`, repaired): positivity of all components of
`ν₂(ρ)` in Cases (1)–(3) for `0 < ρ ≤ ρ_m` and in Case (4) for strict `0 < ρ < ρ_*`. -/
theorem lem_cases {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ)
    (hcase :
      (a ≤ 1 ∧ 0 < ρ ∧ ρ ≤ minSpeedRho D a γ θ) ∨
      (1 < a ∧ { r : ℝ | 0 < r ∧ H1 D r = speedCurve D a γ θ r } = ∅ ∧
        0 < ρ ∧ ρ ≤ minSpeedRho D a γ θ) ∨
      (1 < a ∧ { r : ℝ | 0 < r ∧ H1 D r = speedCurve D a γ θ r }.Nonempty ∧
        minSpeedRho D a γ θ < critRhoStar D a γ θ ∧ 0 < ρ ∧ ρ ≤ minSpeedRho D a γ θ) ∨
      (1 < a ∧ { r : ℝ | 0 < r ∧ H1 D r = speedCurve D a γ θ r }.Nonempty ∧
        critRhoStar D a γ θ ≤ minSpeedRho D a γ θ ∧ 0 < ρ ∧ ρ < critRhoStar D a γ θ)) :
    ∀ i : Fin 3, 0 < nu2 D a γ θ ρ i := by
  have h0 : ∀ hρ : 0 < ρ, (H1 D ρ < speedCurve D a γ θ ρ → 0 < nu2 D a γ θ ρ 0) :=
    fun hρ hlt ↦ (nu2_zero_pos_iff ha hγ hθ hρ).mpr hlt
  have hall : ∀ hρ : 0 < ρ, H1 D ρ < speedCurve D a γ θ ρ →
      ∀ i : Fin 3, 0 < nu2 D a γ θ ρ i := by
    intro hρ hlt i
    fin_cases i
    · exact h0 hρ hlt
    · exact nu2_one_pos ha hγ hθ ρ
    · exact nu2_two_pos D a γ θ ρ
  rcases hcase with ⟨ha1, hρ, _⟩ | ⟨_, hempty, hρ, _⟩ | ⟨_, hne, hlt, hρ, hle⟩ |
      ⟨_, hne, _, hρ, hlt⟩
  · have hlt : H1 D ρ < speedCurve D a γ θ ρ := by
      refine (nu2_zero_pos_iff ha hγ hθ hρ).mp ?_
      have hgt := lambda2_gt_quad (D := D) ha hγ hθ ρ
      have hgt1 : 0 < lambda2 D a γ θ ρ + 1 - D * ρ ^ 2 := by linarith
      have hnum : 0 < lambda2 D a γ θ ρ + 1 + a - D * ρ ^ 2 := by linarith
      rw [nu2_def, Matrix.cons_val_zero]
      exact div_pos hnum (mul_pos (by linarith) hgt1)
    exact hall hρ hlt
  · exact hall hρ (H1_lt_speedCurve_of_empty hD.le ha hγ hθ hempty hρ)
  · exact hall hρ (H1_lt_speedCurve_of_lt_critRhoStar hD.le ha hγ hθ hne hρ
      (lt_of_le_of_lt hle hlt))
  · exact hall hρ (H1_lt_speedCurve_of_lt_critRhoStar hD.le ha hγ hθ hne hρ hlt)

/-- Source discrepancy counterexample for `lem:cases` (`main.tex:629`): at the Case (4) boundary
`ρ = ρ_*`, `(D, a, γ, θ) = (5, 21, 1, 80)` satisfies all hypotheses with `ρ_* = 1 < ρ_m`, yet the
eigenvector denominator `λ₂(ρ_*) + 1 - D ρ_*²` vanishes (so `(ν₂ ρ_*) 0 = 0` and
positivity fails). -/
theorem lem_cases_boundary_counterexample :
    (0 : ℝ) < 5 ∧ (0 : ℝ) < 21 ∧ (0 : ℝ) < 1 ∧ (21 : ℝ) * 1 < 80 ∧ (1 : ℝ) < 21 ∧
    { r : ℝ | 0 < r ∧ H1 5 r = speedCurve 5 21 1 80 r }.Nonempty ∧
    critRhoStar 5 21 1 80 = 1 ∧
    critRhoStar 5 21 1 80 < minSpeedRho 5 21 1 80 ∧
    lambda2 5 21 1 80 (critRhoStar 5 21 1 80) + 1 -
      5 * (critRhoStar 5 21 1 80) ^ 2 = 0 ∧
    nu2 5 21 1 80 (critRhoStar 5 21 1 80) 0 = 0 ∧
    ¬ ∀ i : Fin 3, 0 < nu2 5 21 1 80 (critRhoStar 5 21 1 80) i := by
  have hD : (0 : ℝ) < 5 := by norm_num
  have ha : (0 : ℝ) < 21 := by norm_num
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hθ : (21 : ℝ) * 1 < 80 := by norm_num
  have hl1 : lambda2 5 21 1 80 1 = 4 := by
    rw [lambda2_def]
    have hs : Real.sqrt ((1 ^ 2 - 5 * 1 ^ 2 + 21 - 1) ^ 2 + 4 * 80) = 24 := by
      rw [show ((1 : ℝ) ^ 2 - 5 * 1 ^ 2 + 21 - 1) ^ 2 + 4 * 80 = 24 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs]
    norm_num
  have hset : { r : ℝ | 0 < r ∧ H1 5 r = speedCurve 5 21 1 80 r } = {1} := by
    ext r
    refine ⟨fun ⟨hr, heq⟩ ↦ ?_, fun heq ↦ ?_⟩
    · rw [Set.mem_singleton_iff]
      rw [H1_def, speedCurve_def] at heq
      have hl : lambda2 5 21 1 80 r = 5 * r ^ 2 - 1 := by
        have := congrArg (· * r) heq
        field_simp [hr.ne'] at this
        linarith
      have hchar := lambda2_char 5 21 1 80 r (by norm_num)
      rw [hl] at hchar
      have hsq : r ^ 2 = 1 := by linarith
      have : (r - 1) * (r + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    · rw [Set.mem_singleton_iff] at heq
      subst heq
      refine ⟨one_pos, ?_⟩
      rw [H1_def, speedCurve_def, hl1]
      norm_num
  have hset_ne : { r : ℝ | 0 < r ∧ H1 5 r = speedCurve 5 21 1 80 r }.Nonempty := by
    rw [hset]
    exact Set.singleton_nonempty 1
  have hstar : critRhoStar 5 21 1 80 = 1 := by
    rw [critRhoStar_def, hset, csInf_singleton]
  have hge4 : ∀ r : ℝ, 0 < r → r ≤ 1 → 4 ≤ speedCurve 5 21 1 80 r := by
    intro r hr0 hr1
    rw [speedCurve_def, le_div_iff₀ hr0, lambda2_def]
    have hpoly :
        (r ^ 2 - 5 * r ^ 2 + 21 - 1) ^ 2 + 4 * 80 - (8 * r - (r ^ 2 + 5 * r ^ 2 - 21 - 1)) ^ 2 =
          4 * (1 - r) * (5 * r ^ 3 + (59 - 19 * r ^ 2 - 29 * r)) := by
      ring
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hcub : 0 ≤ 5 * r ^ 3 + (59 - 19 * r ^ 2 - 29 * r) := by
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      have hr3 : 0 ≤ 5 * r ^ 3 := by positivity
      linarith
    have hprod : 0 ≤ 4 * (1 - r) * (5 * r ^ 3 + (59 - 19 * r ^ 2 - 29 * r)) := by positivity
    have hdiff : (8 * r - (r ^ 2 + 5 * r ^ 2 - 21 - 1)) ^ 2 ≤
        (r ^ 2 - 5 * r ^ 2 + 21 - 1) ^ 2 + 4 * 80 := by
      linarith [hpoly, hprod]
    have hsqrt : 8 * r - (r ^ 2 + 5 * r ^ 2 - 21 - 1) ≤
        Real.sqrt ((r ^ 2 - 5 * r ^ 2 + 21 - 1) ^ 2 + 4 * 80) :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt hdiff)
    rw [le_div_iff₀ (by norm_num)]
    linarith [hsqrt]
  have hlt4 : speedCurve 5 21 1 80 (11 / 10) < 4 := by
    rw [speedCurve_def, div_lt_iff₀ (by norm_num), lambda2_def]
    have hsq : Real.sqrt (((11 / 10 : ℝ) ^ 2 - 5 * (11 / 10) ^ 2 + 21 - 1) ^ 2 + 4 * 80) <
        2354 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hmin_lt4 : minSpeed 5 21 1 80 < 4 :=
    lt_of_le_of_lt (minSpeed_le hD ha hγ hθ (by norm_num)) hlt4
  have hstar_lt : 1 < minSpeedRho 5 21 1 80 := by
    obtain ⟨hmpos, hmeq⟩ := minSpeedRho_mem hD ha hγ hθ
    by_contra hle
    have hle1 : minSpeedRho 5 21 1 80 ≤ 1 := le_of_not_gt hle
    have hge := hge4 (minSpeedRho 5 21 1 80) hmpos hle1
    linarith
  have hden : lambda2 5 21 1 80 (critRhoStar 5 21 1 80) + 1 -
      5 * (critRhoStar 5 21 1 80) ^ 2 = 0 := by
    rw [hstar, hl1]
    norm_num
  have hnu : nu2 5 21 1 80 (critRhoStar 5 21 1 80) 0 = 0 := by
    rw [hstar, nu2_def, Matrix.cons_val_zero, hl1]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hset_ne, hstar, ?_, hden, hnu, fun h ↦ ?_⟩
  · linarith
  · have := h 0
    linarith

/-- Lemma 5 (`\label{lem:asymptotic}` / `\label{lem:H4>S_near_zero}`, `main.tex:832-902`):
for `ρ > 0` sufficiently small, `S(ρ) < H₄(ρ)`. -/
theorem speedCurve_lt_H4_near_zero {D a γ θ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ) :
    ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, speedCurve D a γ θ ρ < H4 D a γ θ ρ := by
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hdiff0 : lambda2 D a γ θ 0 < θ / γ - a := by
    have hsub : 0 < θ / γ - a := sub_pos.mpr ((lt_div_iff₀ hγ).mpr (by linarith))
    have hlhs : 0 < θ / γ - a / 2 + γ / 2 := by linarith
    have hsq : ((a - γ) ^ 2 + 4 * θ) < (2 * (θ / γ - a / 2 + γ / 2)) ^ 2 := by
      have hfac : (2 * (θ / γ - a / 2 + γ / 2)) ^ 2 - ((a - γ) ^ 2 + 4 * θ) =
          4 * (θ / γ) * (θ / γ - a) := by
        field_simp [hγ.ne']
        ring
      have hpos : 0 < 4 * (θ / γ) * (θ / γ - a) :=
        mul_pos (mul_pos (by norm_num) (div_pos hθ_pos hγ)) hsub
      linarith
    have hsqrt : Real.sqrt ((a - γ) ^ 2 + 4 * θ) < 2 * (θ / γ - a / 2 + γ / 2) := by
      rw [Real.sqrt_lt' (by linarith)]
      exact hsq
    rw [lambda2_def]
    have heq : ((0 : ℝ) ^ 2 - D * 0 ^ 2 + a - γ) ^ 2 + 4 * θ = (a - γ) ^ 2 + 4 * θ := by ring
    have heq2 : (0 : ℝ) ^ 2 + D * 0 ^ 2 - a - γ = -a - γ := by ring
    rw [heq, heq2]
    linarith
  let g : ℝ → ℝ := fun ρ ↦ (θ / γ - a + D * ρ ^ 2) - lambda2 D a γ θ ρ
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).sub
      (continuous_lambda2 D a γ θ)
  have hg0 : 0 < g 0 := by
    dsimp [g]
    linarith
  have hnhds : ∀ᶠ ρ in 𝓝 (0 : ℝ), 0 < g ρ :=
    hg_cont.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi hg0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
  have hmem : ρ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    exact hρ.2
  have hgρ : 0 < g ρ := hball hmem
  rw [speedCurve_def, H4_def]
  calc
    lambda2 D a γ θ ρ / ρ < (θ / γ - a + D * ρ ^ 2) / ρ :=
      (div_lt_div_iff_of_pos_right hρ.1).mpr (sub_pos.mp hgρ)
    _ = -a / ρ + θ / (γ * ρ) + D * ρ := by field_simp [hρ.1.ne', hγ.ne']; ring

theorem H3_lt_speedCurve_near_zero {D a γ θ : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) :
    ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, H3 D ρ < speedCurve D a γ θ ρ := by
  have hcont : Continuous (fun ρ : ℝ ↦ lambda2 D a γ θ ρ - D * ρ ^ 2) :=
    (continuous_lambda2 D a γ θ).sub (continuous_const.mul (continuous_pow 2))
  have h0 : 0 < lambda2 D a γ θ 0 - D * 0 ^ 2 := by
    simpa using lambda2_pos hD ha hγ hθ 0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi h0))
  refine ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
  have hmem : ρ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    exact hρ.2
  have hpos : D * ρ ^ 2 < lambda2 D a γ θ ρ := sub_pos.mp (hball hmem)
  rw [H3_def, speedCurve_def]
  calc
    D * ρ = (D * ρ ^ 2) / ρ := by field_simp [hρ.1.ne']
    _ < lambda2 D a γ θ ρ / ρ := (div_lt_div_iff_of_pos_right hρ.1).mpr hpos

private lemma admSet_bddBelow {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) :
    BddBelow ({minSpeedRho D a γ θ} ∪
      { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } ∪
      { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } ∪
      { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ }) := by
  refine ⟨0, fun x hx ↦ ?_⟩
  rcases hx with ((rfl | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩
  · exact (minSpeedRho_mem hD ha hγ hθ).1.le
  · exact hx.le
  · exact hx.le
  · exact hx.le

theorem admissibleRhoBar_pos {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) : 0 < admissibleRhoBar D a γ θ := by
  obtain ⟨hmpos, _⟩ := minSpeedRho_mem hD ha hγ hθ
  obtain ⟨δ₁, hδ₁, h1⟩ := H1_lt_speedCurve_near_zero hD.le ha hγ hθ
  obtain ⟨δ₃, hδ₃, h3⟩ := H3_lt_speedCurve_near_zero hD.le ha hγ hθ
  obtain ⟨δ₄, hδ₄, h4⟩ := speedCurve_lt_H4_near_zero ha hγ hθ
  let δ := min (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄))
  have hδ : 0 < δ := by positivity
  let Sset := ({minSpeedRho D a γ θ} ∪
    { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ })
  have hne : Sset.Nonempty := ⟨minSpeedRho D a γ θ, Or.inl (Or.inl (Or.inl rfl))⟩
  have hbdd : ∀ r ∈ Sset, δ ≤ r := by
    intro r hr
    rcases hr with ((rfl | ⟨hr, heq⟩) | ⟨hr, heq⟩) | ⟨hr, heq⟩
    · exact min_le_left _ _
    · by_contra hlt
      have hlt1 : r < δ₁ := by
        have hlt' : r < min (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)) := lt_of_not_ge hlt
        linarith [min_le_right (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)),
          min_le_left δ₁ (min δ₃ δ₄)]
      have := h1 r ⟨hr, hlt1⟩
      linarith
    · by_contra hlt
      have hlt3 : r < δ₃ := by
        have hlt' : r < min (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)) := lt_of_not_ge hlt
        linarith [min_le_right (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)),
          min_le_right δ₁ (min δ₃ δ₄), min_le_left δ₃ δ₄]
      have := h3 r ⟨hr, hlt3⟩
      linarith
    · by_contra hlt
      have hlt4 : r < δ₄ := by
        have hlt' : r < min (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)) := lt_of_not_ge hlt
        linarith [min_le_right (minSpeedRho D a γ θ) (min δ₁ (min δ₃ δ₄)),
          min_le_right δ₁ (min δ₃ δ₄), min_le_right δ₃ δ₄]
      have := h4 r ⟨hr, hlt4⟩
      linarith
  rw [admissibleRhoBar_def]
  exact lt_of_lt_of_le hδ (le_csInf hne hbdd)

theorem admissibleRhoBar_le_minSpeedRho (D a γ θ : ℝ) :
    admissibleRhoBar D a γ θ ≤ minSpeedRho D a γ θ := by
  let Sset := ({minSpeedRho D a γ θ} ∪
    { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ })
  have hbdd : BddBelow Sset := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases hr with ((rfl | ⟨hr, _⟩) | ⟨hr, _⟩) | ⟨hr, _⟩
    · rw [minSpeedRho_def]
      by_cases hne : { ρ : ℝ | 0 < ρ ∧ speedCurve D a γ θ ρ = minSpeed D a γ θ }.Nonempty
      · exact le_csInf hne fun x hx ↦ hx.1.le
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    · exact hr.le
    · exact hr.le
    · exact hr.le
  rw [admissibleRhoBar_def]
  exact csInf_le hbdd (Or.inl (Or.inl (Or.inl rfl)))

theorem admissibleSpeedBar_pos {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) : 0 < admissibleSpeedBar D a γ θ := by
  rw [admissibleSpeedBar_def]
  exact speedCurve_pos hD.le ha hγ hθ (admissibleRhoBar_pos hD ha hγ hθ)

private lemma continuousOn_H3 (D : ℝ) : ContinuousOn (H3 D) (Ioi 0) := by
  have : H3 D = fun r ↦ D * r := funext fun r ↦ H3_def D r
  rw [this]
  exact (continuous_const.mul continuous_id).continuousOn

private lemma continuousOn_H4 (D a γ θ : ℝ) (hγ : γ ≠ 0) : ContinuousOn (H4 D a γ θ) (Ioi 0) := by
  have : H4 D a γ θ = fun r ↦ -a / r + θ / (γ * r) + D * r := funext fun r ↦ H4_def D a γ θ r
  rw [this]
  exact ((continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx).add
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun x hx ↦ mul_ne_zero hγ (ne_of_gt hx))).add
    (continuous_const.mul continuous_id).continuousOn

private lemma lt_speedCurve_of_disjoint_of_near {f : ℝ → ℝ} {D a γ θ B : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hnear : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, f ρ < speedCurve D a γ θ ρ)
    (hB : 0 < B) (hdisj : ∀ ρ ∈ Ioo 0 B, f ρ ≠ speedCurve D a γ θ ρ) :
    ∀ ρ ∈ Ioo 0 B, f ρ < speedCurve D a γ θ ρ := by
  obtain ⟨δ, hδ, hlt_near⟩ := hnear
  let r₀ := min (δ / 2) (B / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₀_near : f r₀ < speedCurve D a γ θ r₀ :=
    hlt_near r₀ ⟨hr₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  intro ρ hρ
  by_contra hnot
  have hlt : speedCurve D a γ θ ρ < f ρ := lt_of_le_of_ne (le_of_not_gt hnot) (hdisj ρ hρ).symm
  let g : ℝ → ℝ := fun r ↦ f r - speedCurve D a γ θ r
  have hg_cont : ContinuousOn g (Ioi 0) := hf.sub (continuousOn_speedCurve D a γ θ)
  have hgr₀ : g r₀ < 0 := sub_neg.mpr hr₀_near
  have hgρ : 0 < g ρ := sub_pos.mpr hlt
  obtain ⟨c, hcI, hceq⟩ : ∃ c ∈ Icc (min r₀ ρ) (max r₀ ρ), g c = 0 := by
    rcases le_total r₀ ρ with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle']
      exact intermediate_value_Icc hle' (hg_cont.mono fun x hx ↦ lt_of_lt_of_le hr₀_pos hx.1)
        ⟨hgr₀.le, hgρ.le⟩
    · rw [min_eq_right hle', max_eq_left hle']
      exact intermediate_value_Icc' hle' (hg_cont.mono fun x hx ↦ lt_of_lt_of_le hρ.1 hx.1)
        ⟨hgr₀.le, hgρ.le⟩
  have hc_mem : c ∈ Ioo 0 B :=
    ⟨lt_of_lt_of_le (lt_min hr₀_pos hρ.1) hcI.1, lt_of_le_of_lt hcI.2 (max_lt hr₀_lt hρ.2)⟩
  exact hdisj c hc_mem (sub_eq_zero.mp hceq)

theorem H1_lt_speedCurve_of_lt_bar {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    H1 D ρ < speedCurve D a γ θ ρ := by
  refine lt_speedCurve_of_disjoint_of_near (continuousOn_H1 D)
    (H1_lt_speedCurve_near_zero hD.le ha hγ hθ) (admissibleRhoBar_pos hD ha hγ hθ) ?_ ρ hρ
  intro r hr heq
  have hle : admissibleRhoBar D a γ θ ≤ r := by
    rw [admissibleRhoBar_def]
    exact csInf_le (admSet_bddBelow hD ha hγ hθ) (Or.inl (Or.inl (Or.inr ⟨hr.1, heq⟩)))
  linarith [hr.2]

theorem H3_lt_speedCurve_of_lt_bar {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    H3 D ρ < speedCurve D a γ θ ρ := by
  refine lt_speedCurve_of_disjoint_of_near (continuousOn_H3 D)
    (H3_lt_speedCurve_near_zero hD.le ha hγ hθ) (admissibleRhoBar_pos hD ha hγ hθ) ?_ ρ hρ
  intro r hr heq
  have hle : admissibleRhoBar D a γ θ ≤ r := by
    rw [admissibleRhoBar_def]
    exact csInf_le (admSet_bddBelow hD ha hγ hθ) (Or.inl (Or.inr ⟨hr.1, heq⟩))
  linarith [hr.2]

theorem speedCurve_lt_H4_of_lt_bar {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    speedCurve D a γ θ ρ < H4 D a γ θ ρ := by
  obtain ⟨δ, hδ, hlt_near⟩ := speedCurve_lt_H4_near_zero ha hγ hθ
  have hbar := admissibleRhoBar_pos hD ha hγ hθ
  let r₀ := min (δ / 2) (admissibleRhoBar D a γ θ / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < admissibleRhoBar D a γ θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₀_near : speedCurve D a γ θ r₀ < H4 D a γ θ r₀ :=
    hlt_near r₀ ⟨hr₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hdisj : ∀ r ∈ Ioo 0 (admissibleRhoBar D a γ θ), speedCurve D a γ θ r ≠ H4 D a γ θ r := by
    intro r hr heq
    have hle : admissibleRhoBar D a γ θ ≤ r := by
      rw [admissibleRhoBar_def]
      exact csInf_le (admSet_bddBelow hD ha hγ hθ) (Or.inr ⟨hr.1, heq.symm⟩)
    linarith [hr.2]
  by_contra hnot
  have hlt : H4 D a γ θ ρ < speedCurve D a γ θ ρ :=
    lt_of_le_of_ne (le_of_not_gt hnot) (hdisj ρ hρ).symm
  let g : ℝ → ℝ := fun r ↦ speedCurve D a γ θ r - H4 D a γ θ r
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_speedCurve D a γ θ).sub (continuousOn_H4 D a γ θ hγ.ne')
  have hgr₀ : g r₀ < 0 := sub_neg.mpr hr₀_near
  have hgρ : 0 < g ρ := sub_pos.mpr hlt
  obtain ⟨c, hcI, hceq⟩ : ∃ c ∈ Icc (min r₀ ρ) (max r₀ ρ), g c = 0 := by
    rcases le_total r₀ ρ with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle']
      exact intermediate_value_Icc hle' (hg_cont.mono fun x hx ↦ lt_of_lt_of_le hr₀_pos hx.1)
        ⟨hgr₀.le, hgρ.le⟩
    · rw [min_eq_right hle', max_eq_left hle']
      exact intermediate_value_Icc' hle' (hg_cont.mono fun x hx ↦ lt_of_lt_of_le hρ.1 hx.1)
        ⟨hgr₀.le, hgρ.le⟩
  have hc_mem : c ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨lt_of_lt_of_le (lt_min hr₀_pos hρ.1) hcI.1, lt_of_le_of_lt hcI.2 (max_lt hr₀_lt hρ.2)⟩
  exact hdisj c hc_mem (sub_eq_zero.mp hceq)

/-- Algebraic consequences for any `ρ ∈ (0, \bar ρ)` used throughout upper/lower solution proofs. -/
theorem adm_bounds_of_lt_bar {D a γ θ ρ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ)) :
    0 < speedCurve D a γ θ ρ * ρ + a - D * ρ ^ 2 ∧
    0 < speedCurve D a γ θ ρ * ρ + 1 - D * ρ ^ 2 ∧
    0 < speedCurve D a γ θ ρ * ρ - D * ρ ^ 2 ∧
    speedCurve D a γ θ ρ * ρ + a - D * ρ ^ 2 < θ / γ := by
  have hcρ : speedCurve D a γ θ ρ * ρ = lambda2 D a γ θ ρ := by
    rw [speedCurve_def]
    exact div_mul_cancel₀ _ hρ.1.ne'
  have h1 := H1_lt_speedCurve_of_lt_bar hD ha hγ hθ hρ
  have h3 := H3_lt_speedCurve_of_lt_bar hD ha hγ hθ hρ
  have h4 := speedCurve_lt_H4_of_lt_bar hD ha hγ hθ hρ
  rw [H1_def, speedCurve_def] at h1
  rw [H3_def, speedCurve_def] at h3
  rw [H4_def, speedCurve_def] at h4
  have h1' : D * ρ ^ 2 - 1 < lambda2 D a γ θ ρ := by
    have := (lt_div_iff₀ hρ.1).mp h1
    linarith [show (D * ρ - 1 / ρ) * ρ = D * ρ ^ 2 - 1 by field_simp [hρ.1.ne']]
  have h3' : D * ρ ^ 2 < lambda2 D a γ θ ρ := by
    have := (lt_div_iff₀ hρ.1).mp h3
    linarith
  have h4' : lambda2 D a γ θ ρ < -a + θ / γ + D * ρ ^ 2 := by
    have := (div_lt_iff₀ hρ.1).mp h4
    linarith [show (-a / ρ + θ / (γ * ρ) + D * ρ) * ρ = -a + θ / γ + D * ρ ^ 2 by
      field_simp [hρ.1.ne', hγ.ne']]
  have ha_gt := lambda2_gt_quad (D := D) ha hγ hθ ρ
  rw [hcρ]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Parameter selection (`main.tex:937-966`): for any `c > \bar c`, taking
`ρ = sup { r ∈ (0, \bar ρ] | S(r) ≥ c }` gives `0 < ρ < \bar ρ`, `S(ρ) = c`, and
`S(ρ + ε) < c` for EVERY `0 < ε < \bar ρ - ρ` (circumventing the `S` monotonicity typo). -/
theorem exists_rho_eps_of_gt_admissibleSpeedBar {D a γ θ c : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hc : admissibleSpeedBar D a γ θ < c) :
    ∃ ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ), speedCurve D a γ θ ρ = c ∧
      ∀ ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ),
        ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) ∧ speedCurve D a γ θ (ρ + ε) < c := by
  have hbar := admissibleRhoBar_pos hD ha hγ hθ
  have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), c < speedCurve D a γ θ r :=
    (tendsto_speedCurve_nhdsGT_zero hD.le ha hγ hθ).eventually (eventually_gt_atTop c)
  rw [eventually_nhdsWithin_iff] at h0
  obtain ⟨δ, hδ, h0'⟩ := Metric.mem_nhds_iff.mp h0
  let r₀ := min (δ / 2) (admissibleRhoBar D a γ θ / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_bar : r₀ < admissibleRhoBar D a γ θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₀_c : c < speedCurve D a γ θ r₀ := by
    have hmem : r₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact h0' hmem hr₀_pos
  let Kset : Set ℝ := Icc r₀ (admissibleRhoBar D a γ θ) ∩ (speedCurve D a γ θ ⁻¹' Ici c)
  have hK_ne : Kset.Nonempty := ⟨r₀, ⟨le_rfl, hr₀_bar.le⟩, hr₀_c.le⟩
  have hsub : Icc r₀ (admissibleRhoBar D a γ θ) ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hr₀_pos hx.1
  have hK_closed : IsClosed Kset :=
    ((continuousOn_speedCurve D a γ θ).mono hsub).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hK_bdd : BddAbove Kset := ⟨admissibleRhoBar D a γ θ, fun r hr ↦ hr.1.2⟩
  let ρ := sSup Kset
  have hρ_mem : ρ ∈ Kset := hK_closed.csSup_mem hK_ne hK_bdd
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀_pos hρ_mem.1.1
  have hρ_lt : ρ < admissibleRhoBar D a γ θ := by
    refine lt_of_le_of_ne hρ_mem.1.2 ?_
    intro heq
    have hmem : admissibleRhoBar D a γ θ ∈ speedCurve D a γ θ ⁻¹' Ici c := heq ▸ hρ_mem.2
    rw [Set.mem_preimage, Set.mem_Ici, ← admissibleSpeedBar_def] at hmem
    linarith
  have hgt_lt : ∀ r ∈ Ioc ρ (admissibleRhoBar D a γ θ), speedCurve D a γ θ r < c := by
    intro r hr
    by_contra hnot
    have hr_in : r ∈ Kset :=
      ⟨⟨le_trans hρ_mem.1.1 hr.1.le, hr.2⟩, le_of_not_gt hnot⟩
    have hle := le_csSup hK_bdd hr_in
    linarith [hr.1]
  have hρ_eq : speedCurve D a γ θ ρ = c := by
    refine le_antisymm ?_ hρ_mem.2
    have hcont : ContinuousWithinAt (speedCurve D a γ θ) (Ioi ρ) ρ :=
      ((continuousOn_speedCurve D a γ θ).continuousWithinAt hρ_pos).mono fun x hx ↦
        lt_trans hρ_pos hx
    have hnhds : ∀ᶠ r in 𝓝[>] ρ, speedCurve D a γ θ r ≤ c := by
      filter_upwards [Ioc_mem_nhdsGT hρ_lt] with r hr
      exact (hgt_lt r hr).le
    exact le_of_tendsto hcont hnhds
  refine ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hρ_eq, fun ε hε ↦ ?_⟩
  have hmem1 : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmem2 : ρ + ε ∈ Ioc ρ (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hε.1], hmem1.2.le⟩
  exact ⟨hmem1, hgt_lt (ρ + ε) hmem2⟩

end Papers.arxiv_2601_02568
