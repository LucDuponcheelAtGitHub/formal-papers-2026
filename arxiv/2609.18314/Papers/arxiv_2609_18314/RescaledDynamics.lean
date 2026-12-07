module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2609_18314.SecondMomentSelfDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rescaled Recurrence, Fixed Points, and Jury Stability at the Right Boundary

Formalization of the momentum elimination, rescaled recurrence, nonzero fixed-point stability
ratio bound (`S_* < log 2 / 6 < 1`), sharp Jury stability equivalence (`b < 1`), and unit-circle
conjugate bifurcation (`b = 1`) in Appendix `proof:right-boundary` of *Beyond Quadratic Loss: The
Stability Phase Diagram of Adam* (`arXiv:2609.18314v2`).

## Main declarations

- `Papers.arxiv_2609_18314.limitRecurrenceA`,
  `Papers.arxiv_2609_18314.limitRecurrenceB`,
  `Papers.arxiv_2609_18314.limitRecurrenceC`,
  `Papers.arxiv_2609_18314.rescaledFixedPoint`,
  `Papers.arxiv_2609_18314.limitStabilityRatio`,
  `Papers.arxiv_2609_18314.rightBoundaryJacobian`,
  `Papers.arxiv_2609_18314.rightBoundaryCharPoly`,
  `Papers.arxiv_2609_18314.LateTrainingPowerLawAdam`.
- `Papers.arxiv_2609_18314.lateTrainingPowerLawAdam_elim`,
  `Papers.arxiv_2609_18314.lateTrainingPowerLawAdam_rescaled_recurrence`,
  `Papers.arxiv_2609_18314.rescaledFixedPoint_eq`,
  `Papers.arxiv_2609_18314.stabilityRatio_at_fixedPoint`,
  `Papers.arxiv_2609_18314.limitStabilityRatio_lt_log_two_div_six`,
  `Papers.arxiv_2609_18314.rightBoundary_jury_auto_bounds`,
  `Papers.arxiv_2609_18314.rightBoundaryJacobian_isSchurStable_iff`,
  `Papers.arxiv_2609_18314.rightBoundaryJacobian_unit_circle_at_one`,
  `Papers.arxiv_2609_18314.rightBoundaryJacobian_unstable_of_gt`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{proof:right-boundary}` (momentum elimination, rescaled recurrence, fixed points `y_*`,
  universal bound `S_* < log 2 / 6 < 1`, Jury stability equivalence `b < 1`, and unit-circle
  bifurcation `b = 1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open scoped Matrix

/-! ### Limiting rescaled coefficients, fixed points, and companion Jacobian -/

/-- Limiting first-order coefficient `a = (1 + β₁ β₂ ^ (-1 / 2)) / q` in the rescaled
recurrence. -/
noncomputable def limitRecurrenceA (β₁ β₂ n : ℝ) : ℝ :=
  (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ))) / rescaledDecayScale β₂ n

/-- Definitional unfolding of `Papers.arxiv_2609_18314.limitRecurrenceA`. -/
theorem limitRecurrenceA_def (β₁ β₂ n : ℝ) :
    limitRecurrenceA β₁ β₂ n = (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ))) / rescaledDecayScale β₂ n := by rfl

/-- Limiting second-order coefficient `b = β₁ / q ^ n` in the rescaled recurrence. -/
noncomputable def limitRecurrenceB (β₁ β₂ n : ℝ) : ℝ :=
  β₁ / (rescaledDecayScale β₂ n) ^ n

/-- Definitional unfolding of `Papers.arxiv_2609_18314.limitRecurrenceB`. -/
theorem limitRecurrenceB_def (β₁ β₂ n : ℝ) :
    limitRecurrenceB β₁ β₂ n = β₁ / (rescaledDecayScale β₂ n) ^ n := by rfl

/-- Limiting nonlinear coefficient `c = (1 - β₁) k n η / (q √V_∞)` in the rescaled recurrence. -/
noncomputable def limitRecurrenceC (β₁ β₂ k n η V_inf : ℝ) : ℝ :=
  (1 - β₁) * k * n * η / (rescaledDecayScale β₂ n * Real.sqrt V_inf)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.limitRecurrenceC`. -/
theorem limitRecurrenceC_def (β₁ β₂ k n η V_inf : ℝ) :
    limitRecurrenceC β₁ β₂ k n η V_inf =
      (1 - β₁) * k * n * η / (rescaledDecayScale β₂ n * Real.sqrt V_inf) := by rfl

/-- Nonzero fixed point `y_* = sgn * ((a - 1 - b) / c) ^ (1 / (n - 2))` of the limiting rescaled
recurrence. -/
noncomputable def rescaledFixedPoint (β₁ β₂ k n η V_inf sgn : ℝ) : ℝ :=
  sgn * ((limitRecurrenceA β₁ β₂ n - 1 - limitRecurrenceB β₁ β₂ n) /
    limitRecurrenceC β₁ β₂ k n η V_inf) ^ (1 / (n - 2))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rescaledFixedPoint`. -/
theorem rescaledFixedPoint_def (β₁ β₂ k n η V_inf sgn : ℝ) :
    rescaledFixedPoint β₁ β₂ k n η V_inf sgn =
      sgn * ((limitRecurrenceA β₁ β₂ n - 1 - limitRecurrenceB β₁ β₂ n) /
        limitRecurrenceC β₁ β₂ k n η V_inf) ^ (1 / (n - 2)) := by rfl

/-- Limiting EoS stability ratio `S_* = (n - 1)(1 - q)(1 - b q) / (2(1 + β₁))` at either nonzero
fixed point `y_*`. -/
noncomputable def limitStabilityRatio (β₁ β₂ n : ℝ) : ℝ :=
  (n - 1) * (1 - rescaledDecayScale β₂ n) *
    (1 - powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n) / (2 * (1 + β₁))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.limitStabilityRatio`. -/
theorem limitStabilityRatio_def (β₁ β₂ n : ℝ) :
    limitStabilityRatio β₁ β₂ n =
      (n - 1) * (1 - rescaledDecayScale β₂ n) *
        (1 - powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n) / (2 * (1 + β₁)) := by rfl

/-- Companion Jacobian matrix of the limiting two-dimensional map `(y_t, y_{t-1}) ↦ (y_{t+1}, y_t)`
at either nonzero fixed point `y_*`. -/
noncomputable def rightBoundaryJacobian (β₁ β₂ n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := limitRecurrenceA β₁ β₂ n
  let b := powerLawRightBoundary β₁ β₂ n
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (n - 1) * (1 + b) - (n - 2) * a
    | 0, 1 => -b
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rightBoundaryJacobian`. -/
theorem rightBoundaryJacobian_def (β₁ β₂ n : ℝ) :
    rightBoundaryJacobian β₁ β₂ n =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 =>
            (n - 1) * (1 + powerLawRightBoundary β₁ β₂ n) - (n - 2) * limitRecurrenceA β₁ β₂ n
        | 0, 1 => -powerLawRightBoundary β₁ β₂ n
        | 1, 0 => 1
        | 1, 1 => 0 := by rfl

/-- Characteristic polynomial `λ^2 - [(n - 1)(1 + b) - (n - 2) a] λ + b` of
`rightBoundaryJacobian β₁ β₂ n`. -/
noncomputable def rightBoundaryCharPoly (β₁ β₂ n : ℝ) : Polynomial ℝ :=
  let a := limitRecurrenceA β₁ β₂ n
  let b := powerLawRightBoundary β₁ β₂ n
  Polynomial.X ^ 2 - Polynomial.C ((n - 1) * (1 + b) - (n - 2) * a) * Polynomial.X +
    Polynomial.C b

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rightBoundaryCharPoly`. -/
theorem rightBoundaryCharPoly_def (β₁ β₂ n : ℝ) :
    rightBoundaryCharPoly β₁ β₂ n =
      Polynomial.X ^ 2 -
        Polynomial.C ((n - 1) * (1 + powerLawRightBoundary β₁ β₂ n) -
          (n - 2) * limitRecurrenceA β₁ β₂ n) * Polynomial.X +
        Polynomial.C (powerLawRightBoundary β₁ β₂ n) := by rfl

/-- Late-training unstabilized, bias-uncorrected Adam trajectory predicate on `L(x) = k |x|^n`:
`m_{t+1} = β₁ m_t + (1 - β₁) g_{t+1}`, `v_{t+1} = β₂ v_t + (1 - β₂) g_{t+1}^2`, and
`x_{t+1} = x_t - η m_t / √v_t` where `g_t = k n |x_t|^{n-2} x_t`. -/
def LateTrainingPowerLawAdam (β₁ β₂ k n η : ℝ) (x m v : ℕ → ℝ) : Prop :=
  ∀ t : ℕ,
    m (t + 1) = β₁ * m t + (1 - β₁) * powerLawGrad k n (x (t + 1)) ∧
    v (t + 1) = β₂ * v t + (1 - β₂) * (powerLawGrad k n (x (t + 1))) ^ 2 ∧
    x (t + 1) = x t - η * (m t / Real.sqrt (v t))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.LateTrainingPowerLawAdam`. -/
theorem lateTrainingPowerLawAdam_def (β₁ β₂ k n η : ℝ) (x m v : ℕ → ℝ) :
    LateTrainingPowerLawAdam β₁ β₂ k n η x m v ↔
      ∀ t : ℕ,
        m (t + 1) = β₁ * m t + (1 - β₁) * powerLawGrad k n (x (t + 1)) ∧
        v (t + 1) = β₂ * v t + (1 - β₂) * (powerLawGrad k n (x (t + 1))) ^ 2 ∧
        x (t + 1) = x t - η * (m t / Real.sqrt (v t)) := by rfl

/-! ### Coefficient identities and square-root perturbation bounds -/

/-- Identification `limitRecurrenceB β₁ β₂ n = powerLawRightBoundary β₁ β₂ n` for `0 < β₂`. -/
theorem limitRecurrenceB_eq_powerLawRightBoundary (β₁ : ℝ) {β₂ : ℝ} (hβ2 : 0 < β₂) (n : ℝ) :
    limitRecurrenceB β₁ β₂ n = powerLawRightBoundary β₁ β₂ n := by
  rw [limitRecurrenceB_def, powerLawRightBoundary_def, rescaledDecayScale_def,
    ← Real.rpow_mul hβ2.le, div_eq_mul_inv, ← Real.rpow_neg hβ2.le]
  congr 2
  ring

/-- Exact factorization `a - 1 - b = (1 - q)(1 - b q) / q` for `0 < β₂` and `n ≠ 2`. -/
theorem limitRecurrenceA_sub_one_sub_B (β₁ : ℝ) {β₂ n : ℝ} (hβ2 : 0 < β₂) (hn : n ≠ 2) :
    limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n =
      (1 - rescaledDecayScale β₂ n) *
        (1 - powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n) /
        rescaledDecayScale β₂ n := by
  set q := rescaledDecayScale β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2 n
  have hβ2_half : β₂ ^ (-(1 / 2 : ℝ)) = q ^ (-(n - 2)) := by
    rw [Real.rpow_neg hβ2.le, Real.rpow_neg hq_pos.le, rescaledDecayScale_pow_sub_two hβ2 hn]
  have hq_n : q ^ (-(n - 2)) = q ^ 2 * (q ^ n)⁻¹ := by
    have h1 : -(n - 2) = (2 : ℝ) + (-n) := by ring
    rw [h1, Real.rpow_add hq_pos, Real.rpow_two, Real.rpow_neg hq_pos.le]
  have hb_eq : powerLawRightBoundary β₁ β₂ n = β₁ * (q ^ n)⁻¹ := by
    rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2 n, limitRecurrenceB_def, div_eq_mul_inv]
  rw [limitRecurrenceA_def]
  change (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ))) / q - 1 - powerLawRightBoundary β₁ β₂ n =
    (1 - q) * (1 - powerLawRightBoundary β₁ β₂ n * q) / q
  rw [hβ2_half, hq_n]
  have hb_mul : β₁ * (q ^ 2 * (q ^ n)⁻¹) = powerLawRightBoundary β₁ β₂ n * q ^ 2 := by
    rw [hb_eq]; ring
  rw [hb_mul]
  field_simp [hq_pos.ne']
  ring

/-- Lipschitz bound `|√u - 1| ≤ |u - 1|` for `0 ≤ u`. -/
theorem abs_sqrt_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.sqrt u - 1| ≤ |u - 1| := by
  have h1 : 1 ≤ Real.sqrt u + 1 := by linarith [Real.sqrt_nonneg u]
  have hprod : (Real.sqrt u - 1) * (Real.sqrt u + 1) = u - 1 := by
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
    nlinarith
  have hdiv : Real.sqrt u - 1 = (u - 1) / (Real.sqrt u + 1) := by
    field_simp [(by linarith : Real.sqrt u + 1 ≠ 0)]
    linarith
  rw [hdiv, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt u + 1)]
  exact div_le_self (abs_nonneg _) h1

/-- Reciprocal square-root perturbation bound
`|(√x)⁻¹ - (√y)⁻¹| ≤ |x - y| / (2 √x √y √(min x y))` for `0 < x, y`. -/
theorem abs_inv_sqrt_sub_inv_sqrt_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x - y| / (2 * Real.sqrt x * Real.sqrt y *
      Real.sqrt (min x y)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hmin : 0 < Real.sqrt (min x y) := Real.sqrt_pos.mpr (lt_min hx hy)
  have hmin_le : 2 * Real.sqrt (min x y) ≤ Real.sqrt x + Real.sqrt y := by
    have h1 : Real.sqrt (min x y) ≤ Real.sqrt x := Real.sqrt_le_sqrt (min_le_left x y)
    have h2 : Real.sqrt (min x y) ≤ Real.sqrt y := Real.sqrt_le_sqrt (min_le_right x y)
    linarith
  have hdiff_sqrt : |Real.sqrt y - Real.sqrt x| = |x - y| / (Real.sqrt x + Real.sqrt y) := by
    have hid : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
      have hx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hy2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
      nlinarith
    have hdiv : Real.sqrt y - Real.sqrt x = (y - x) / (Real.sqrt x + Real.sqrt y) := by
      field_simp [(by linarith : Real.sqrt x + Real.sqrt y ≠ 0)]
      linarith
    rw [hdiv, abs_div, abs_sub_comm y x, abs_of_pos (by linarith : 0 < Real.sqrt x + Real.sqrt y)]
  have hinv_eq : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (Real.sqrt y - Real.sqrt x) / (Real.sqrt x * Real.sqrt y) := by
    field_simp [hsx.ne', hsy.ne']
  rw [hinv_eq, abs_div, abs_of_pos (mul_pos hsx hsy), hdiff_sqrt, div_div]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  calc 2 * Real.sqrt x * Real.sqrt y * Real.sqrt (min x y)
      = (Real.sqrt x * Real.sqrt y) * (2 * Real.sqrt (min x y)) := by ring
    _ ≤ (Real.sqrt x * Real.sqrt y) * (Real.sqrt x + Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hmin_le (mul_pos hsx hsy).le
    _ = (Real.sqrt x + Real.sqrt y) * (Real.sqrt x * Real.sqrt y) := by ring

/-! ### Momentum elimination and rescaled recurrence -/

/-- Exact momentum elimination for late-training Adam on `L(x) = k |x|^n`:
`x_{t+2} = (1 + β₁ √(v_t / v_{t+1})) x_{t+1} - β₁ √(v_t / v_{t+1}) x_t -
  (1 - β₁) k n (η / √v_{t+1}) |x_{t+1}|^{n-2} x_{t+1}`. -/
theorem lateTrainingPowerLawAdam_elim {β₁ β₂ k n η : ℝ} {x m v : ℕ → ℝ}
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv : ∀ t : ℕ, 0 < v t) (t : ℕ) :
    x (t + 2) =
      (1 + β₁ * Real.sqrt (v t / v (t + 1))) * x (t + 1) -
        β₁ * Real.sqrt (v t / v (t + 1)) * x t -
        (1 - β₁) * k * n * (η / Real.sqrt (v (t + 1))) * |x (t + 1)| ^ (n - 2) * x (t + 1) := by
  have hm_t : m (t + 1) = β₁ * m t + (1 - β₁) * powerLawGrad k n (x (t + 1)) :=
    (hadam t).1
  have hx_t1 : x (t + 2) = x (t + 1) - η * (m (t + 1) / Real.sqrt (v (t + 1))) :=
    (hadam (t + 1)).2.2
  have hx_t : x (t + 1) = x t - η * (m t / Real.sqrt (v t)) := (hadam t).2.2
  have hvt_pos : 0 < v t := hv t
  have hvt1_pos : 0 < v (t + 1) := hv (t + 1)
  have hsqrt_t : Real.sqrt (v t) ≠ 0 := (Real.sqrt_pos.mpr hvt_pos).ne'
  have hsqrt_t1 : Real.sqrt (v (t + 1)) ≠ 0 := (Real.sqrt_pos.mpr hvt1_pos).ne'
  have hsqrt_div : Real.sqrt (v t / v (t + 1)) = Real.sqrt (v t) / Real.sqrt (v (t + 1)) :=
    Real.sqrt_div hvt_pos.le (v (t + 1))
  have hmt : η * m t = Real.sqrt (v t) * (x t - x (t + 1)) := by
    rw [hx_t]
    field_simp [hsqrt_t]
    ring
  have h_idx : t + 2 = t + 1 + 1 := by omega
  rw [h_idx] at hx_t1
  rw [hx_t1, hm_t, hsqrt_div, powerLawGrad_def]
  calc x (t + 1) - η * ((β₁ * m t + (1 - β₁) * (k * n * |x (t + 1)| ^ (n - 2) * x (t + 1))) /
        Real.sqrt (v (t + 1)))
      = x (t + 1) - (β₁ * (η * m t) +
          (1 - β₁) * k * n * η * |x (t + 1)| ^ (n - 2) * x (t + 1)) /
          Real.sqrt (v (t + 1)) := by ring
    _ = x (t + 1) - (β₁ * (Real.sqrt (v t) * (x t - x (t + 1))) +
          (1 - β₁) * k * n * η * |x (t + 1)| ^ (n - 2) * x (t + 1)) /
          Real.sqrt (v (t + 1)) := by rw [hmt]
    _ = (1 + β₁ * (Real.sqrt (v t) / Real.sqrt (v (t + 1)))) * x (t + 1) -
          β₁ * (Real.sqrt (v t) / Real.sqrt (v (t + 1))) * x t -
          (1 - β₁) * k * n * (η / Real.sqrt (v (t + 1))) *
            |x (t + 1)| ^ (n - 2) * x (t + 1) := by
        field_simp [hsqrt_t1]
        ring

/-- Exact rescaled time-dependent recurrence `y_{t+2} = a_{t+1} y_{t+1} - b_{t+1} y_t -
c_{t+1} |y_{t+1}|^{n-2} y_{t+1}` for `y_t = x_t / q^t` and `V_t = β₂^{-t} v_t`. -/
theorem lateTrainingPowerLawAdam_rescaled_recurrence {β₁ β₂ k n η : ℝ} {x m v : ℕ → ℝ}
    (hβ2 : 0 < β₂) (hn : 2 < n)
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv : ∀ t : ℕ, 0 < v t) (t : ℕ) :
    let q := rescaledDecayScale β₂ n
    let y : ℕ → ℝ := fun s ↦ x s / q ^ s
    let V : ℕ → ℝ := fun s ↦ β₂⁻¹ ^ s * v s
    let R : ℝ := Real.sqrt (V t / V (t + 1))
    let a_t : ℝ := (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * R) / q
    let b_t : ℝ := β₁ * R / q ^ n
    let c_t : ℝ := (1 - β₁) * k * n * η / (q * Real.sqrt (V (t + 1)))
    y (t + 2) = a_t * y (t + 1) - b_t * y t - c_t * |y (t + 1)| ^ (n - 2) * y (t + 1) := by
  intro q y V R a_t b_t c_t
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2 n
  have hVt_pos : 0 < V t := mul_pos (pow_pos (inv_pos.mpr hβ2) t) (hv t)
  have hVt1_pos : 0 < V (t + 1) := mul_pos (pow_pos (inv_pos.mpr hβ2) (t + 1)) (hv (t + 1))
  have hvt_eq : v t = β₂ ^ t * V t := by
    dsimp [V]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2.ne', one_pow, one_mul]
  have hvt1_eq : v (t + 1) = β₂ ^ (t + 1) * V (t + 1) := by
    dsimp [V]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2.ne', one_pow, one_mul]
  have hratio_sqrt : Real.sqrt (v t / v (t + 1)) = β₂ ^ (-(1 / 2 : ℝ)) * R := by
    have hdiv : v t / v (t + 1) = β₂⁻¹ * (V t / V (t + 1)) := by
      rw [hvt_eq, hvt1_eq, pow_succ']
      have hne : β₂ ^ t ≠ 0 := (pow_pos hβ2 t).ne'
      field_simp [hβ2.ne', hne]
    rw [hdiv, Real.sqrt_mul (inv_pos.mpr hβ2).le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hβ2.le, ← Real.rpow_neg hβ2.le]
  have hsqrt_vt1 : Real.sqrt (v (t + 1)) = β₂ ^ ((t + 1 : ℝ) / 2) * Real.sqrt (V (t + 1)) := by
    rw [hvt1_eq, Real.sqrt_mul (pow_nonneg hβ2.le (t + 1))]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast β₂ (t + 1), ← Real.rpow_mul hβ2.le]
    push_cast
    ring_nf
  have hx_eq : ∀ s : ℕ, x s = q ^ s * y s := fun s ↦ by
    dsimp [y]
    field_simp [(pow_pos hq_pos s).ne']
  have habs_x : |x (t + 1)| ^ (n - 2) = q ^ ((t + 1 : ℝ) * (n - 2)) * |y (t + 1)| ^ (n - 2) := by
    rw [hx_eq (t + 1), abs_mul, abs_of_pos (pow_pos hq_pos (t + 1)),
      Real.mul_rpow (pow_nonneg hq_pos.le (t + 1)) (abs_nonneg _),
      ← Real.rpow_natCast q (t + 1), ← Real.rpow_mul hq_pos.le]
    push_cast
    rfl
  have hq_cancel : q ^ ((t + 1 : ℝ) * (n - 2)) = β₂ ^ ((t + 1 : ℝ) / 2) := by
    rw [mul_comm (t + 1 : ℝ), Real.rpow_mul hq_pos.le, rescaledDecayScale_pow_sub_two hβ2 hn.ne',
      ← Real.rpow_mul hβ2.le]
    ring_nf
  have hβ2_half_q : β₂ ^ (-(1 / 2 : ℝ)) / q ^ 2 = (q ^ n)⁻¹ := by
    rw [Real.rpow_neg hβ2.le, ← rescaledDecayScale_pow_sub_two hβ2 hn.ne',
      ← Real.rpow_natCast q 2, div_eq_mul_inv,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos,
      ← Real.rpow_neg hq_pos.le]
    congr 1
    ring
  have helim := lateTrainingPowerLawAdam_elim hadam hv t
  have hy2 : y (t + 2) = x (t + 2) / q ^ (t + 2) := rfl
  rw [hy2, helim, hratio_sqrt, hsqrt_vt1, habs_x, hq_cancel, hx_eq (t + 1), hx_eq t]
  have hqt : q ^ t ≠ 0 := (pow_pos hq_pos t).ne'
  have hqt1 : q ^ (t + 1) ≠ 0 := (pow_pos hq_pos (t + 1)).ne'
  have hβt1 : β₂ ^ ((t + 1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ2 _).ne'
  have hSV : Real.sqrt (V (t + 1)) ≠ 0 := (Real.sqrt_pos.mpr hVt1_pos).ne'
  dsimp [a_t, b_t, c_t]
  have hterm1 : (1 + β₁ * (β₂ ^ (-(1 / 2 : ℝ)) * R)) * (q ^ (t + 1) * y (t + 1)) / q ^ (t + 2) =
      ((1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * R) / q) * y (t + 1) := by
    rw [pow_succ q (t + 1)]
    field_simp [hq_pos.ne', hqt1]
  have hterm2 : β₁ * (β₂ ^ (-(1 / 2 : ℝ)) * R) * (q ^ t * y t) / q ^ (t + 2) =
      (β₁ * R / q ^ n) * y t := by
    have hq2 : q ^ (t + 2) = q ^ t * q ^ 2 := by rw [pow_add]
    rw [hq2]
    have h1 : β₁ * (β₂ ^ (-(1 / 2 : ℝ)) * R) * (q ^ t * y t) / (q ^ t * q ^ 2) =
        β₁ * R * (β₂ ^ (-(1 / 2 : ℝ)) / q ^ 2) * y t := by
      field_simp [hqt, hq_pos.ne']
    rw [h1, hβ2_half_q]
    ring
  have hterm3 : (1 - β₁) * k * n * (η / (β₂ ^ ((t + 1 : ℝ) / 2) * Real.sqrt (V (t + 1)))) *
      (β₂ ^ ((t + 1 : ℝ) / 2) * |y (t + 1)| ^ (n - 2)) * (q ^ (t + 1) * y (t + 1)) /
      q ^ (t + 2) =
      ((1 - β₁) * k * n * η / (q * Real.sqrt (V (t + 1)))) *
        |y (t + 1)| ^ (n - 2) * y (t + 1) := by
    rw [pow_succ q (t + 1)]
    field_simp [hq_pos.ne', hqt1, hβt1, hSV]
  rw [sub_div, sub_div, hterm1, hterm2, hterm3]

/-! ### Nonzero fixed points and universal stability ratio bound -/

/-- Nonzero fixed points `y_* = ± ((a - 1 - b) / c) ^ (1 / (n - 2))` solve the limiting
autonomous recurrence `y_* = a y_* - b y_* - c |y_*|^{n-2} y_*` whenever `b q < 1`. -/
theorem rescaledFixedPoint_eq {β₁ β₂ k n η V_inf : ℝ}
    (hβ1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hk : 0 < k) (hn : 2 < n)
    (hη : 0 < η) (hV : 0 < V_inf)
    (hbq : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let a := limitRecurrenceA β₁ β₂ n
    let b := powerLawRightBoundary β₁ β₂ n
    let c := limitRecurrenceC β₁ β₂ k n η V_inf
    let yStar := rescaledFixedPoint β₁ β₂ k n η V_inf sgn
    yStar ≠ 0 ∧
      c * |yStar| ^ (n - 2) = a - 1 - b ∧
      yStar = a * yStar - b * yStar - c * |yStar| ^ (n - 2) * yStar := by
  intro a b c yStar
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : rescaledDecayScale β₂ n < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hab_eq : a - 1 - b =
      (1 - rescaledDecayScale β₂ n) * (1 - b * rescaledDecayScale β₂ n) /
        rescaledDecayScale β₂ n :=
    limitRecurrenceA_sub_one_sub_B β₁ hβ2_0 hn.ne'
  have hab_pos : 0 < a - 1 - b := by
    rw [hab_eq]
    exact div_pos (mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hbq)) hq_pos
  have hc_pos : 0 < c := by
    dsimp [c, limitRecurrenceC]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) hk) (by linarith)) hη)
      (mul_pos hq_pos (Real.sqrt_pos.mpr hV))
  have hratio_pos : 0 < (a - 1 - b) / c := div_pos hab_pos hc_pos
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hy_abs : |yStar| = ((a - 1 - b) / c) ^ (1 / (n - 2)) := by
    dsimp [yStar, rescaledFixedPoint, a, b, c]
    rw [limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, abs_mul, hsgn_abs, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hratio_pos (1 / (n - 2)))]
  have hy_ne : yStar ≠ 0 := by
    rw [← abs_pos, hy_abs]
    exact Real.rpow_pos_of_pos hratio_pos _
  have hy_pow : |yStar| ^ (n - 2) = (a - 1 - b) / c := by
    rw [hy_abs, ← Real.rpow_mul hratio_pos.le]
    have hne : n - 2 ≠ 0 := sub_ne_zero.mpr hn.ne'
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hc_pow : c * |yStar| ^ (n - 2) = a - 1 - b := by
    rw [hy_pow, mul_div_cancel₀ _ hc_pos.ne']
  refine ⟨hy_ne, hc_pow, ?_⟩
  rw [hc_pow]
  ring

/-- Equality between the EoS stability ratio `powerLawStabilityRatio` at `(V_∞, y_*)` and
`limitStabilityRatio β₁ β₂ n`. -/
theorem stabilityRatio_at_fixedPoint {β₁ β₂ k n η V_inf : ℝ}
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hk : 0 < k)
    (hn : 2 < n) (hη : 0 < η) (hV : 0 < V_inf)
    (hbq : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    powerLawStabilityRatio β₁ k n η V_inf (rescaledFixedPoint β₁ β₂ k n η V_inf sgn) =
      limitStabilityRatio β₁ β₂ n := by
  obtain ⟨_, hc_pow, _⟩ := rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη hV hbq hsgn
  set q := rescaledDecayScale β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have h1pβ1_pos : 0 < 1 + β₁ := by linarith
  have hSV : 0 < Real.sqrt V_inf := Real.sqrt_pos.mpr hV
  have hc_ne : (1 - β₁) * k * n * η ≠ 0 := by positivity
  have hy_pow : |rescaledFixedPoint β₁ β₂ k n η V_inf sgn| ^ (n - 2) =
      (limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n) *
        (q * Real.sqrt V_inf) / ((1 - β₁) * k * n * η) := by
    rw [limitRecurrenceC_def] at hc_pow
    have hdiv : ((1 - β₁) * k * n * η *
        |rescaledFixedPoint β₁ β₂ k n η V_inf sgn| ^ (n - 2)) / (q * Real.sqrt V_inf) =
        limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n := by
      simpa [q, div_mul_eq_mul_div] using hc_pow
    have hmul : (1 - β₁) * k * n * η *
        |rescaledFixedPoint β₁ β₂ k n η V_inf sgn| ^ (n - 2) =
        (limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n) *
          (q * Real.sqrt V_inf) :=
      (div_eq_iff (mul_pos hq_pos hSV).ne').mp hdiv
    rw [eq_div_iff hc_ne, mul_comm]
    exact hmul
  rw [powerLawStabilityRatio_def, powerLawCurvature_def, hy_pow,
    limitRecurrenceA_sub_one_sub_B β₁ hβ2_0 hn.ne', limitStabilityRatio_def]
  dsimp [q]
  field_simp [hc_ne, hq_pos.ne', hSV.ne', h1pβ1_pos.ne']
  rw [div_eq_iff (rescaledDecayScale_pos hβ2_0 n).ne']
  ring

/-- Universal upper bound `S_* < log 2 / 6 < 1` on the fixed-point EoS stability ratio whenever
`1/2 < β₁ < 1`, `0 < β₂ < 1`, `2 < n`, and `b q < 1`. -/
theorem limitStabilityRatio_lt_log_two_div_six {β₁ β₂ n : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n)
    (hbq : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1) :
    limitStabilityRatio β₁ β₂ n < Real.log 2 / 6 ∧ limitStabilityRatio β₁ β₂ n < 1 := by
  set q := rescaledDecayScale β₂ n
  set b := powerLawRightBoundary β₁ β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hβ1_pos : 0 < β₁ := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hqn1_lt : q ^ (n - 1) < 1 := Real.rpow_lt_one hq_pos.le hq_lt hn1_pos
  have hqn1_pos : 0 < q ^ (n - 1) := Real.rpow_pos_of_pos hq_pos _
  have hbq_eq : b * q = β₁ / q ^ (n - 1) := by
    dsimp [b]
    rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
    have hqn : q ^ n = q ^ (n - 1) * q := by
      have h1 : n = (n - 1) + 1 := by ring
      conv_lhs => rw [h1]
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    rw [hqn]
    field_simp [hq_pos.ne', hqn1_pos.ne']
  have hq_gt_beta : β₁ ^ (1 / (n - 1)) < q := by
    have hlt : β₁ < q ^ (n - 1) := by
      rw [hbq_eq, div_lt_one hqn1_pos] at hbq
      exact hbq
    have hpow := Real.rpow_lt_rpow hβ1_pos.le hlt (one_div_pos.mpr hn1_pos)
    rw [← Real.rpow_mul hq_pos.le, mul_one_div_cancel hn1_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hbq_gt_beta : β₁ < b * q := by
    rw [hbq_eq, lt_div_iff₀ hqn1_pos]
    nlinarith
  have h1q_lt : 1 - q < 1 - β₁ ^ (1 / (n - 1)) := by linarith
  have h1bq_lt : 1 - b * q < 1 - β₁ := by linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1bq_pos : 0 < 1 - b * q := sub_pos.mpr hbq
  have hlog_neg : Real.log β₁ < 0 := Real.log_neg hβ1_pos hβ1_1
  have hu_pos : 0 < -Real.log β₁ / (n - 1) := div_pos (neg_pos.mpr hlog_neg) hn1_pos
  have hexp_lt : 1 - (-Real.log β₁ / (n - 1)) < β₁ ^ (1 / (n - 1)) := by
    have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')
    have h2 : Real.exp (-(-Real.log β₁ / (n - 1))) = β₁ ^ (1 / (n - 1)) := by
      rw [Real.rpow_def_of_pos hβ1_pos]
      congr 1
      ring
    linarith
  have hn_log : (n - 1) * (1 - β₁ ^ (1 / (n - 1))) < -Real.log β₁ := by
    have hsub : 1 - β₁ ^ (1 / (n - 1)) < -Real.log β₁ / (n - 1) := by linarith
    calc (n - 1) * (1 - β₁ ^ (1 / (n - 1)))
        < (n - 1) * (-Real.log β₁ / (n - 1)) := mul_lt_mul_of_pos_left hsub hn1_pos
      _ = -Real.log β₁ := mul_div_cancel₀ _ hn1_pos.ne'
  have hlog_lt2 : -Real.log β₁ < Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) < Real.log β₁ := Real.log_lt_log (by norm_num) hβ1_half
    rw [one_div, Real.log_inv] at h1
    linarith
  have hfrac_lt : (1 - β₁) / (1 + β₁) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hfrac_pos : 0 < (1 - β₁) / (1 + β₁) := div_pos (sub_pos.mpr hβ1_1) (by linarith)
  have hS_lt : limitStabilityRatio β₁ β₂ n < Real.log 2 / 6 := by
    rw [limitStabilityRatio_def]
    change (n - 1) * (1 - q) * (1 - b * q) / (2 * (1 + β₁)) < Real.log 2 / 6
    have hp1 : (n - 1) * (1 - q) < -Real.log β₁ :=
      (mul_lt_mul_of_pos_left h1q_lt hn1_pos).trans hn_log
    have hp2 : (n - 1) * (1 - q) * (1 - b * q) < (-Real.log β₁) * (1 - β₁) := by
      calc (n - 1) * (1 - q) * (1 - b * q)
          < (-Real.log β₁) * (1 - b * q) := mul_lt_mul_of_pos_right hp1 h1bq_pos
        _ < (-Real.log β₁) * (1 - β₁) := mul_lt_mul_of_pos_left h1bq_lt (neg_pos.mpr hlog_neg)
    have hp3 : (n - 1) * (1 - q) * (1 - b * q) / (2 * (1 + β₁)) <
        (1 / 2 : ℝ) * ((-Real.log β₁) * ((1 - β₁) / (1 + β₁))) := by
      have hdiv : (n - 1) * (1 - q) * (1 - b * q) / (2 * (1 + β₁)) <
          (-Real.log β₁) * (1 - β₁) / (2 * (1 + β₁)) :=
        div_lt_div_of_pos_right hp2 (by linarith)
      have hsimp : (-Real.log β₁) * (1 - β₁) / (2 * (1 + β₁)) =
          (1 / 2 : ℝ) * ((-Real.log β₁) * ((1 - β₁) / (1 + β₁))) := by
        field_simp [hfrac_pos.ne', (by linarith : (1 + β₁) ≠ 0)]
      exact hdiv.trans_eq hsimp
    have hp4 : (-Real.log β₁) * ((1 - β₁) / (1 + β₁)) < Real.log 2 * (1 / 3) :=
      mul_lt_mul' hlog_lt2.le hfrac_lt hfrac_pos.le (by positivity)
    linarith
  have hlog2_lt : Real.log 2 < 6 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hl : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2e
    linarith
  exact ⟨hS_lt, hS_lt.trans (by linarith)⟩

/-! ### Companion Jacobian, Jury stability equivalence, and unit-circle bifurcation -/

/-- Characteristic polynomial of `rightBoundaryJacobian β₁ β₂ n` equals
`rightBoundaryCharPoly β₁ β₂ n`. -/
theorem charpoly_rightBoundaryJacobian_eq (β₁ β₂ n : ℝ) :
    (rightBoundaryJacobian β₁ β₂ n).charpoly = rightBoundaryCharPoly β₁ β₂ n := by
  refine Polynomial.funext fun r ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, rightBoundaryCharPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_sub, rightBoundaryJacobian_def,
    Matrix.of_apply]
  ring

private lemma quadratic_roots_norm_lt_one_iff (τ b : ℝ) :
    (∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (b : ℂ) = 0 → ‖z‖ < 1) ↔
      b < 1 ∧ 0 < 1 - τ + b ∧ 0 < 1 + τ + b := by
  constructor
  · intro hroot
    have hpoly : ∃ z₁ z₂ : ℂ,
        (∀ z : ℂ, z ^ 2 - (τ : ℂ) * z + (b : ℂ) = (z - z₁) * (z - z₂)) ∧
        z₁ + z₂ = τ ∧ z₁ * z₂ = b := by
      by_cases hdisc : τ ^ 2 ≤ 4 * b
      · let s : ℝ := Real.sqrt (4 * b - τ ^ 2)
        have hs2 : (s : ℂ) ^ 2 = ((4 * b - τ ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hdisc)
        have hdisc2 : (Complex.I * (s : ℂ)) ^ 2 = (τ : ℂ) ^ 2 - 4 * (b : ℂ) := by
          rw [mul_pow, Complex.I_sq, hs2]; push_cast; ring
        refine ⟨((τ : ℂ) + Complex.I * s) / 2, ((τ : ℂ) - Complex.I * s) / 2, fun z ↦ ?_,
          by ring, ?_⟩
        · linear_combination (1 / 4 : ℂ) * hdisc2
        · linear_combination -(1 / 4 : ℂ) * hdisc2
      · have hs2 : (Real.sqrt (τ ^ 2 - 4 * b) : ℂ) ^ 2 = (τ : ℂ) ^ 2 - 4 * (b : ℂ) := by
          exact_mod_cast Real.sq_sqrt (sub_pos.mpr (not_le.mp hdisc)).le
        refine ⟨((τ : ℂ) + Real.sqrt (τ ^ 2 - 4 * b)) / 2,
          ((τ : ℂ) - Real.sqrt (τ ^ 2 - 4 * b)) / 2, fun z ↦ ?_, by ring, ?_⟩
        · linear_combination (1 / 4 : ℂ) * hs2
        · linear_combination -(1 / 4 : ℂ) * hs2
    obtain ⟨z₁, z₂, hfact, _, hmul⟩ := hpoly
    have hz₁ : ‖z₁‖ < 1 := hroot z₁ (by rw [hfact z₁, sub_self, zero_mul])
    have hz₂ : ‖z₂‖ < 1 := hroot z₂ (by rw [hfact z₂, sub_self, mul_zero])
    have hb_lt : b < 1 := by
      have hnb : ‖(b : ℂ)‖ < 1 := by
        rw [← hmul, norm_mul]
        calc ‖z₁‖ * ‖z₂‖ ≤ 1 * ‖z₂‖ := mul_le_mul_of_nonneg_right hz₁.le (norm_nonneg _)
          _ < 1 := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs] at hnb
      exact (abs_lt.mp hnb).2
    have hre : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w).re ∧ 0 < (1 + w).re := fun w hw ↦ by
      have ha := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)
      exact ⟨by simp; linarith, by simp; linarith⟩
    have hprod_re : ∀ u v : ℂ,
        u * v = ((u * v).re : ℂ) → 0 < u.re → 0 < v.re → 0 < (u * v).re := fun u v hr hu hv ↦ by
      by_cases him : u.im = 0
      · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl him
        have hv_im : v.im = 0 := by
          have := congrArg Complex.im hr
          simp [Complex.mul_im, him] at this
          exact this.resolve_left hu.ne'
        have hv_eq : v = (v.re : ℂ) := Complex.ext rfl hv_im
        rw [hu_eq, hv_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos hu hv
      · have hcim : u.re * v.im + u.im * v.re = 0 := by
          have := congrArg Complex.im hr
          simpa [Complex.mul_im] using this
        have hv_im : v.im = -(u.im * v.re / u.re) := by field_simp [hu.ne']; linarith
        have hcalc : (u * v).re = v.re / u.re * (u.re ^ 2 + u.im ^ 2) := by
          rw [Complex.mul_re, hv_im]; field_simp [hu.ne']; ring
        rw [hcalc]
        exact mul_pos (div_pos hv hu)
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him))
    have h1_eq : (1 - z₁) * (1 - z₂) = ((1 - τ + b : ℝ) : ℂ) := by
      have := hfact 1; push_cast; linear_combination -this
    have hm1_eq : (1 + z₁) * (1 + z₂) = ((1 + τ + b : ℝ) : ℂ) := by
      have := hfact (-1); push_cast; linear_combination -this
    refine ⟨hb_lt, ?_, ?_⟩
    · have h := hprod_re (1 - z₁) (1 - z₂) (by rw [h1_eq, Complex.ofReal_re])
        (hre z₁ hz₁).1 (hre z₂ hz₂).1
      rwa [h1_eq, Complex.ofReal_re] at h
    · have h := hprod_re (1 + z₁) (1 + z₂) (by rw [hm1_eq, Complex.ofReal_re])
        (hre z₁ hz₁).2 (hre z₂ hz₂).2
      rwa [hm1_eq, Complex.ofReal_re] at h
  · rintro ⟨hb_lt, h1_pos, hm1_pos⟩ z hz
    by_cases hdisc : τ ^ 2 ≤ 4 * b
    · have him_nn : 0 ≤ 4 * b - τ ^ 2 := sub_nonneg.mpr hdisc
      let s : ℝ := Real.sqrt (4 * b - τ ^ 2)
      have hs2 : (s : ℂ) ^ 2 = ((4 * b - τ ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt him_nn
      have hsq : (2 * z - (τ : ℂ)) ^ 2 = ((τ ^ 2 - 4 * b : ℝ) : ℂ) := by
        push_cast; linear_combination 4 * hz
      have hfac : (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s) = 0 := by
        calc (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s)
            = (2 * z - (τ : ℂ)) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
          _ = 0 := by
              rw [hsq, Complex.I_sq, hs2]
              push_cast
              ring
      have hnorm4 : ‖2 * z‖ ^ 2 = 4 * b := by
        rcases mul_eq_zero.mp hfac with hm | hp
        · rw [show 2 * z = (τ : ℂ) + (s : ℝ) * Complex.I by linear_combination hm,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; simp [s, Real.sq_sqrt him_nn]
        · rw [show 2 * z = (τ : ℂ) + ((-s : ℝ) : ℂ) * Complex.I by push_cast; linear_combination hp,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; simp [s, Real.sq_sqrt him_nn]
      rw [norm_mul, Complex.norm_ofNat, mul_pow] at hnorm4
      exact (sq_lt_one_iff₀ (norm_nonneg z)).mp (by linarith)
    · have hdisc_pos : 0 < τ ^ 2 - 4 * b := sub_pos.mpr (not_le.mp hdisc)
      let s : ℝ := Real.sqrt (τ ^ 2 - 4 * b)
      have hs2 : (s : ℂ) ^ 2 = ((τ ^ 2 - 4 * b : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hdisc_pos.le
      let r₁ : ℝ := (τ + s) / 2
      let r₂ : ℝ := (τ - s) / 2
      have hfact_real : ∀ x : ℝ, x ^ 2 - τ * x + b = (x - r₁) * (x - r₂) := fun x ↦ by
        dsimp [r₁, r₂]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hdisc_pos.le
      have hfac : (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) = 0 := by
        calc (z - (r₁ : ℂ)) * (z - (r₂ : ℂ))
            = (z ^ 2 - (τ : ℂ) * z + (b : ℂ)) -
                (1 / 4 : ℂ) * ((s : ℂ) ^ 2 - ((τ ^ 2 - 4 * b : ℝ) : ℂ)) := by
              dsimp [r₁, r₂]; push_cast; ring
          _ = 0 := by rw [hz, hs2, sub_self, mul_zero, sub_zero]
      have hr_abs : ∀ {u v : ℝ}, (1 - u) * (1 - v) = 1 - τ + b →
          (1 + u) * (1 + v) = 1 + τ + b → u * v = b → |u| < 1 := fun {u v} h1 hm1 huv ↦ by
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · by_contra! hle
          have h1u : 1 + u ≤ 0 := by linarith
          have h1v : 1 + v < 0 := by nlinarith
          have huv_gt : 1 < u * v := by nlinarith
          linarith
        · by_contra! hle
          have h1u : 1 - u ≤ 0 := by linarith
          have h1v : 1 - v < 0 := by nlinarith
          have huv_gt : 1 < u * v := by nlinarith
          linarith
      have h1_eq : (1 - r₁) * (1 - r₂) = 1 - τ + b := (hfact_real 1).symm.trans (by ring)
      have hm1_eq : (1 + r₁) * (1 + r₂) = 1 + τ + b := by have := hfact_real (-1); linarith
      have hmul_eq : r₁ * r₂ = b := by have := hfact_real 0; linarith
      rcases mul_eq_zero.mp hfac with hz1 | hz2
      · rw [sub_eq_zero.mp hz1, Complex.norm_real, Real.norm_eq_abs]
        exact hr_abs h1_eq hm1_eq hmul_eq
      · rw [sub_eq_zero.mp hz2, Complex.norm_real, Real.norm_eq_abs]
        exact hr_abs (mul_comm (1 - r₁) (1 - r₂) ▸ h1_eq)
          (mul_comm (1 + r₁) (1 + r₂) ▸ hm1_eq) (mul_comm r₁ r₂ ▸ hmul_eq)

/-- Automatic satisfaction of the non-oscillatory Jury inequalities
`0 < (n - 2)(a - 1 - b) < ((n - 2) / n)(log 2 / √2) < 2(1 + b)` whenever `1/2 < β₁ < 1`,
`0 < β₂ < 1`, `2 < n`, and `b ≤ 1` (covering both `b < 1` and the bifurcation `b = 1`). -/
theorem rightBoundary_jury_auto_bounds {β₁ β₂ n : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n)
    (hb_le : powerLawRightBoundary β₁ β₂ n ≤ 1) :
    let a := limitRecurrenceA β₁ β₂ n
    let b := powerLawRightBoundary β₁ β₂ n
    0 < b ∧
    0 < (n - 2) * (a - 1 - b) ∧
    (n - 2) * (a - 1 - b) < ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) ∧
    ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) < 2 * (1 + b) := by
  intro a b
  set q := rescaledDecayScale β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hb_pos : 0 < b := by
    dsimp [b]
    rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
    exact div_pos (by linarith) (Real.rpow_pos_of_pos hq_pos n)
  have hbq_lt : b * q < 1 := by
    calc b * q ≤ 1 * q := mul_le_mul_of_nonneg_right hb_le hq_pos.le
      _ = q := one_mul q
      _ < 1 := hq_lt
  have hqn_ge : 1 / 2 < q ^ n := by
    have hb_eq : b = β₁ / q ^ n := by
      dsimp [b]
      rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
    have hqn_pos : 0 < q ^ n := Real.rpow_pos_of_pos hq_pos n
    have hle : β₁ ≤ q ^ n := (div_le_one hqn_pos).mp (hb_eq ▸ hb_le)
    linarith
  have hq2_gt : 1 / 2 < q ^ (2 : ℝ) := by
    have hlt : q ^ n < q ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt hn
    linarith
  have hq_gt_sqrt2 : 1 / Real.sqrt 2 < q := by
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ (2 : ℝ) = 1 / 2 := by
      rw [Real.rpow_two, one_div, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hlt2 : (1 / Real.sqrt 2 : ℝ) ^ 2 < q ^ 2 := by
      have h1 : (1 / Real.sqrt 2 : ℝ) ^ (2 : ℝ) < q ^ (2 : ℝ) := by linarith
      simpa [Real.rpow_two] using h1
    exact (sq_lt_sq₀ (by positivity) hq_pos.le).mp hlt2
  have hlog_q_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have h1q_lt : 1 - q < Real.log 2 / n := by
    have hexp : Real.log q + 1 < q := by
      have h := Real.add_one_lt_exp hlog_q_neg.ne
      rwa [Real.exp_log hq_pos] at h
    have hlog_qn : n * Real.log q = Real.log (q ^ n) :=
      (Real.log_rpow hq_pos n).symm
    have hlog_gt : -Real.log 2 < Real.log (q ^ n) := by
      have h := Real.log_lt_log (by norm_num) hqn_ge
      rwa [one_div, Real.log_inv] at h
    have hneg_log_q : -Real.log q < Real.log 2 / n := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  have hbq_gt_half : 1 / 2 < b * q := by
    have hqn1_lt : q ^ (n - 1) < 1 := Real.rpow_lt_one hq_pos.le hq_lt (by linarith)
    have hqn1_pos : 0 < q ^ (n - 1) := Real.rpow_pos_of_pos hq_pos _
    have hbq_eq : b * q = β₁ / q ^ (n - 1) := by
      dsimp [b]
      rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
      have hqn : q ^ n = q ^ (n - 1) * q := by
        have h1 : n = (n - 1) + 1 := by ring
        conv_lhs => rw [h1]
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hqn]
      field_simp [hq_pos.ne', hqn1_pos.ne']
    rw [hbq_eq, lt_div_iff₀ hqn1_pos]
    nlinarith
  have h1bq_lt : 1 - b * q < 1 / 2 := by linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1bq_pos : 0 < 1 - b * q := sub_pos.mpr hbq_lt
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hexpr : (n - 2) * (a - 1 - b) = (n - 2) * ((1 - q) * (1 - b * q) / q) := by
    rw [limitRecurrenceA_sub_one_sub_B β₁ hβ2_0 hn.ne']
  have hpos_expr : 0 < (n - 2) * (a - 1 - b) := by
    rw [hexpr]
    exact mul_pos hn2_pos (div_pos (mul_pos h1q_pos h1bq_pos) hq_pos)
  have hnum_lt : (1 - q) * (1 - b * q) < (Real.log 2 / n) * (1 / 2) :=
    mul_lt_mul' h1q_lt.le h1bq_lt h1bq_pos.le (div_pos (Real.log_pos one_lt_two) (by linarith))
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hquot_lt : (1 - q) * (1 - b * q) / q < ((Real.log 2 / n) * (1 / 2)) / (1 / Real.sqrt 2) := by
    calc (1 - q) * (1 - b * q) / q
        < ((Real.log 2 / n) * (1 / 2)) / q := div_lt_div_of_pos_right hnum_lt hq_pos
      _ < ((Real.log 2 / n) * (1 / 2)) / (1 / Real.sqrt 2) :=
          div_lt_div_of_pos_left (by positivity) (one_div_pos.mpr hsqrt2_pos) hq_gt_sqrt2
  have hmid_lt : (n - 2) * (a - 1 - b) < ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) := by
    rw [hexpr]
    have hmul : (n - 2) * ((1 - q) * (1 - b * q) / q) <
        (n - 2) * (((Real.log 2 / n) * (1 / 2)) / (1 / Real.sqrt 2)) :=
      mul_lt_mul_of_pos_left hquot_lt hn2_pos
    have hsimp : (n - 2) * (((Real.log 2 / n) * (1 / 2)) / (1 / Real.sqrt 2)) =
        ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) := by
      have hn_ne : n ≠ 0 := by linarith
      have hsq2 : Real.sqrt 2 = 2 / Real.sqrt 2 := by
        rw [eq_div_iff hsqrt2_pos.ne', Real.mul_self_sqrt zero_le_two]
      calc (n - 2) * (((Real.log 2 / n) * (1 / 2)) / (1 / Real.sqrt 2))
          = ((n - 2) / n) * (Real.log 2 * Real.sqrt 2) * (1 / 2) := by
              field_simp [hn_ne, hsqrt2_pos.ne']
        _ = ((n - 2) / n) * (Real.log 2 * (2 / Real.sqrt 2)) * (1 / 2) := by
              conv_lhs => rw [hsq2]
        _ = ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) := by ring
    rw [hsimp] at hmul
    exact hmul
  have htop_lt : ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) < 2 * (1 + b) := by
    have hn2_n_lt : (n - 2) / n < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlog2_lt1 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
    have hsqrt2_gt1 : 1 < Real.sqrt 2 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hlog_div_lt1 : Real.log 2 / Real.sqrt 2 < 1 :=
      (div_lt_one (by positivity)).mpr (hlog2_lt1.trans hsqrt2_gt1)
    have hlog_div_pos : 0 < Real.log 2 / Real.sqrt 2 := by positivity
    have hprod_lt1 : ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) < 1 :=
      calc ((n - 2) / n) * (Real.log 2 / Real.sqrt 2)
          < 1 * (Real.log 2 / Real.sqrt 2) := mul_lt_mul_of_pos_right hn2_n_lt hlog_div_pos
        _ = Real.log 2 / Real.sqrt 2 := one_mul _
        _ < 1 := hlog_div_lt1
    linarith
  exact ⟨hb_pos, hpos_expr, hmid_lt, htop_lt⟩

/-- **Sharp Jury Stability Equivalence at the Right Boundary**:
For `1/2 < β₁ < 1`, `0 < β₂ < 1`, and `2 < n`, the companion Jacobian
`rightBoundaryJacobian β₁ β₂ n` is Schur stable if and only if
`β₁ β₂ ^ (-(n / (2 * (n - 2)))) < 1`. -/
theorem rightBoundaryJacobian_isSchurStable_iff {β₁ β₂ n : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n) :
    (rightBoundaryJacobian β₁ β₂ n).IsSchurStable ↔ powerLawRightBoundary β₁ β₂ n < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  set a := limitRecurrenceA β₁ β₂ n
  set b := powerLawRightBoundary β₁ β₂ n
  set τ : ℝ := (n - 1) * (1 + b) - (n - 2) * a
  have hspec : ∀ z : ℂ,
      z ∈ spectrum ℂ ((rightBoundaryJacobian β₁ β₂ n).map Complex.ofRealHom) ↔
        z ^ 2 - (τ : ℂ) * z + (b : ℂ) = 0 := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_map, charpoly_rightBoundaryJacobian_eq]
    have heval : ((rightBoundaryCharPoly β₁ β₂ n).map Complex.ofRealHom).eval z =
        z ^ 2 - (τ : ℂ) * z + (b : ℂ) := by
      simp [rightBoundaryCharPoly_def, τ, a, b]
    simpa only [Polynomial.eval_map] using iff_of_eq (congrArg (· = 0) heval)
  simp_rw [hspec]
  rw [quadratic_roots_norm_lt_one_iff τ b]
  refine ⟨fun ⟨hb, _, _⟩ ↦ hb, fun hb_lt ↦ ?_⟩
  obtain ⟨_, hpos, _, htop⟩ :=
    rightBoundary_jury_auto_bounds hβ1_half hβ1_1 hβ2_0 hβ2_1 hn hb_lt.le
  have h1 : 0 < 1 - τ + b := by
    have heq : 1 - τ + b = (n - 2) * (a - 1 - b) := by dsimp [τ]; ring
    rwa [heq]
  have hm1 : 0 < 1 + τ + b := by
    have heq : 1 + τ + b = 2 * (1 + b) - (n - 2) * (a - 1 - b) := by dsimp [τ]; ring
    linarith
  exact ⟨hb_lt, h1, hm1⟩

/-- **Unit-Circle Conjugate Bifurcation at `b = 1`**:
When `1/2 < β₁ < 1`, `0 < β₂ < 1`, `2 < n`, and `powerLawRightBoundary β₁ β₂ n = 1`, the companion
Jacobian `rightBoundaryJacobian β₁ β₂ n` is not Schur stable and every eigenvalue `z ∈ ℂ` lies
strictly on the unit circle (`‖z‖ = 1`) with non-zero imaginary part (`z.im ≠ 0`). -/
theorem rightBoundaryJacobian_unit_circle_at_one {β₁ β₂ n : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n)
    (hb_eq : powerLawRightBoundary β₁ β₂ n = 1) :
    ¬ (rightBoundaryJacobian β₁ β₂ n).IsSchurStable ∧
      ∀ z ∈ spectrum ℂ ((rightBoundaryJacobian β₁ β₂ n).map Complex.ofRealHom),
        ‖z‖ = 1 ∧ z.im ≠ 0 := by
  have hnot : ¬ (rightBoundaryJacobian β₁ β₂ n).IsSchurStable := by
    rw [rightBoundaryJacobian_isSchurStable_iff hβ1_half hβ1_1 hβ2_0 hβ2_1 hn, hb_eq]
    exact lt_irrefl 1
  refine ⟨hnot, fun z hz ↦ ?_⟩
  obtain ⟨_, hpos, hmid, htop⟩ :=
    rightBoundary_jury_auto_bounds hβ1_half hβ1_1 hβ2_0 hβ2_1 hn hb_eq.le
  have hpos' : 0 < (n - 2) * (limitRecurrenceA β₁ β₂ n - 1 - 1) := by
    simpa [hb_eq] using hpos
  have hmid' : (n - 2) * (limitRecurrenceA β₁ β₂ n - 1 - 1) <
      ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) := by
    simpa [hb_eq] using hmid
  have htop' : ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) < 4 := by
    have h1 : ((n - 2) / n) * (Real.log 2 / Real.sqrt 2) < 2 * (1 + 1) := by
      simpa [hb_eq] using htop
    linarith
  set a := limitRecurrenceA β₁ β₂ n
  set τ : ℝ := (n - 1) * (1 + 1) - (n - 2) * a
  have hτ_lt2 : τ < 2 := by
    have h1 : 2 - τ = (n - 2) * (a - 1 - 1) := by dsimp [τ]; ring
    linarith [hpos', h1]
  have hτ_gt_neg2 : -2 < τ := by
    have h1 : 2 + τ = 4 - (n - 2) * (a - 1 - 1) := by dsimp [τ]; ring
    linarith [h1, hmid', htop']
  have hdisc_pos : 0 < 4 - τ ^ 2 := by nlinarith
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_map, charpoly_rightBoundaryJacobian_eq, rightBoundaryCharPoly_def] at hz
  have hz_eq : z ^ 2 - (τ : ℂ) * z + 1 = 0 := by
    rw [Polynomial.eval_map] at hz
    have heval : Polynomial.eval₂ Complex.ofRealHom z
        (Polynomial.X ^ 2 -
          Polynomial.C ((n - 1) * (1 + powerLawRightBoundary β₁ β₂ n) -
            (n - 2) * limitRecurrenceA β₁ β₂ n) * Polynomial.X +
          Polynomial.C (powerLawRightBoundary β₁ β₂ n)) =
        z ^ 2 - (τ : ℂ) * z + 1 := by
      simp [hb_eq, τ, a]
    rwa [heval] at hz
  let s : ℝ := Real.sqrt (4 - τ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs2 : (s : ℂ) ^ 2 = ((4 - τ ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hdisc_pos.le
  have hsq : (2 * z - (τ : ℂ)) ^ 2 = ((τ ^ 2 - 4 : ℝ) : ℂ) := by
    push_cast; linear_combination 4 * hz_eq
  have hfac : (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s) = 0 := by
    calc (2 * z - (τ : ℂ) - Complex.I * s) * (2 * z - (τ : ℂ) + Complex.I * s)
        = (2 * z - (τ : ℂ)) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
      _ = 0 := by
          rw [hsq, Complex.I_sq, hs2]
          push_cast
          ring
  rcases mul_eq_zero.mp hfac with hm | hp
  · have hz_form : z = ((τ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (1 / 2 : ℂ) * hm
    have hnormSq : Complex.normSq z = 1 := by
      rw [hz_form, Complex.normSq_add_mul_I]
      have hs_sq : s ^ 2 = 4 - τ ^ 2 := Real.sq_sqrt hdisc_pos.le
      nlinarith
    have hnorm : ‖z‖ = 1 := by
      have hnorm_sq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
      nlinarith [norm_nonneg z]
    have him : z.im ≠ 0 := by
      rw [hz_form]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
      linarith
    exact ⟨hnorm, him⟩
  · have hz_form : z = ((τ / 2 : ℝ) : ℂ) + ((-s / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (1 / 2 : ℂ) * hp
    have hnormSq : Complex.normSq z = 1 := by
      rw [hz_form, Complex.normSq_add_mul_I]
      have hs_sq : s ^ 2 = 4 - τ ^ 2 := Real.sq_sqrt hdisc_pos.le
      nlinarith
    have hnorm : ‖z‖ = 1 := by
      have hnorm_sq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
      nlinarith [norm_nonneg z]
    have him : z.im ≠ 0 := by
      rw [hz_form]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
      linarith
    exact ⟨hnorm, him⟩

/-- Instability beyond the right boundary: when `1 < powerLawRightBoundary β₁ β₂ n`,
`rightBoundaryJacobian β₁ β₂ n` is not Schur stable. -/
theorem rightBoundaryJacobian_unstable_of_gt {β₁ β₂ n : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n)
    (hb_gt : 1 < powerLawRightBoundary β₁ β₂ n) :
    ¬ (rightBoundaryJacobian β₁ β₂ n).IsSchurStable := by
  rw [rightBoundaryJacobian_isSchurStable_iff hβ1_half hβ1_1 hβ2_0 hβ2_1 hn]
  exact not_lt.mpr hb_gt.le

end Papers.arxiv_2609_18314
