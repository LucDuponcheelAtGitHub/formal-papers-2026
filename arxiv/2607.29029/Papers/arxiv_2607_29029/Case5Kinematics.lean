module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.DeltaSlabHelpers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Case 5 Kinematics, Solution Fields, and Radon Measure Packaging

This module constructs the closed-form wave curves, penetrating shock trajectory, global solution
fields, uniform local bounds, and locally finite signed Radon measures for Case 5
(`0 ≤ vMinus`, `vMid = 0`, `0 < vPlus`) of the perturbed Riemann problem.

## Main declarations

* `Papers.arxiv_2607_29029.case5Tau1`, `Papers.arxiv_2607_29029.case5X1`,
  `Papers.arxiv_2607_29029.case5ShockPenetrationX`, `Papers.arxiv_2607_29029.case5Tau2`,
  `Papers.arxiv_2607_29029.case5X2`, `Papers.arxiv_2607_29029.case5PostShock2X`: interaction
  coordinates and wave curves for delta-contact splitting (`δS → S₁ + δJ₂`).
* `Papers.arxiv_2607_29029.case5SolV`, `Papers.arxiv_2607_29029.case5SolWReg`,
  `Papers.arxiv_2607_29029.case5DeltaCurve`, `Papers.arxiv_2607_29029.case5DeltaWeight`:
  global spacetime solution fields and normalized singular Dirac weight.
* `Papers.arxiv_2607_29029.case5SolVMeasure`, `Papers.arxiv_2607_29029.case5SolWMeasure`:
  locally finite signed Radon measures on `ClosedUpperHalfPlane`.

## Source correspondence

* Case 5 kinematics, delta-contact splitting `\delta S \to S_1 + \delta J_2`, rarefaction
  penetration, and Subcases 5.1–5.2 post-interaction structures: Section 3, Case 5
  (Eq. (27)–Eq. (32), `main.tex`, lines 737–887).

## Formalization Notes

* Section 3, Case 5 (Eq. (29), `main.tex` lines 810, 825, 838): writes the
  unnormalized post-interaction weight `\alpha(t_{*1}) h(t)` instead of
  `(\alpha(t_{*1}) / h(t_{*1})) h(t) = 2 \epsilon w_\sim h(t)` used in `case5DeltaWeight`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 2. Case 5 (`vMid = 0 < vPlus`): Delta-Contact Splitting and Rarefaction Penetration -/

/-- Rescaled first interaction time `τ_{*1} = 2 * ε * (1 + vPlus) / vPlus` in Case 5, where
`x + ε = τ` meets the initial delta shock `x - ε = τ / (1 + vPlus)`. -/
noncomputable def case5Tau1 (vPlus ε : ℝ) : ℝ := 2 * ε * (1 + vPlus) / vPlus

/-- Spatial first interaction coordinate `x_{*1} = ε * (2 + vPlus) / vPlus` in Case 5. -/
noncomputable def case5X1 (vPlus ε : ℝ) : ℝ := ε * (2 + vPlus) / vPlus

/-- Closed-form shock curve `x_S(τ)` penetrating `R₁^(-)` for `τ ≥ τ_{*1}` in Case 5. -/
noncomputable def case5ShockPenetrationX (vPlus ε τ : ℝ) : ℝ :=
  -ε + (1 / (1 + vPlus) ^ 2) * (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) ^ 2

/-- Rescaled exit time `τ_{*2}` at which `S₁` exits the tail of `R₁^(-)` in Subcase 5.1
(`0 < vMinus < vPlus`). -/
noncomputable def case5Tau2 (vMinus vPlus ε : ℝ) : ℝ :=
  ((1 + vMinus) ^ 2 * vPlus ^ 2 / (vPlus - vMinus) ^ 2) * case5Tau1 vPlus ε

/-- Spatial exit coordinate `x_{*2}` at which `S₁` exits the tail of `R₁^(-)` in Subcase 5.1. -/
noncomputable def case5X2 (vMinus vPlus ε : ℝ) : ℝ :=
  charCurve1 (-ε) vMinus (case5Tau2 vMinus vPlus ε)

/-- Post-penetration straight shock trajectory `S₁^(*2)` for `τ ≥ τ_{*2}` in Subcase 5.1. -/
noncomputable def case5PostShock2X (vMinus vPlus ε τ : ℝ) : ℝ :=
  case5X2 vMinus vPlus ε + (τ - case5Tau2 vMinus vPlus ε) / ((1 + vPlus) * (1 + vMinus))

theorem case5Tau1_def (vPlus ε : ℝ) :
    case5Tau1 vPlus ε = 2 * ε * (1 + vPlus) / vPlus := by unfold case5Tau1; rfl
theorem case5X1_def (vPlus ε : ℝ) :
    case5X1 vPlus ε = ε * (2 + vPlus) / vPlus := by unfold case5X1; rfl
theorem case5ShockPenetrationX_def (vPlus ε τ : ℝ) :
    case5ShockPenetrationX vPlus ε τ =
      -ε + (1 / (1 + vPlus) ^ 2) * (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) ^ 2 := by
  unfold case5ShockPenetrationX; rfl
theorem case5Tau2_def (vMinus vPlus ε : ℝ) :
    case5Tau2 vMinus vPlus ε =
      ((1 + vMinus) ^ 2 * vPlus ^ 2 / (vPlus - vMinus) ^ 2) * case5Tau1 vPlus ε := by
  unfold case5Tau2; rfl
theorem case5X2_def (vMinus vPlus ε : ℝ) :
    case5X2 vMinus vPlus ε = charCurve1 (-ε) vMinus (case5Tau2 vMinus vPlus ε) := by
  unfold case5X2; rfl
theorem case5PostShock2X_def (vMinus vPlus ε τ : ℝ) :
    case5PostShock2X vMinus vPlus ε τ =
      case5X2 vMinus vPlus ε + (τ - case5Tau2 vMinus vPlus ε) / ((1 + vPlus) * (1 + vMinus)) := by
  unfold case5PostShock2X; rfl

theorem case5Tau1_pos {vPlus ε : ℝ} (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    0 < case5Tau1 vPlus ε := by
  rw [case5Tau1_def]; positivity

/-- The composite wave front `x + ε = τ` and delta shock `x - ε = τ / (1 + vPlus)` intersect at
`(case5X1 vPlus ε, case5Tau1 vPlus ε)`. -/
theorem case5_firstInteraction_eq {vPlus : ℝ} (hvPlus : 0 < vPlus) (ε : ℝ) :
    contactCurve2 (-ε) 0 (case5Tau1 vPlus ε) = case5X1 vPlus ε ∧
      contactCurve2 ε vPlus (case5Tau1 vPlus ε) = case5X1 vPlus ε := by
  have hvp := hvPlus.ne'
  have h1vp : 1 + vPlus ≠ 0 := by linarith
  rw [contactCurve2_def, contactCurve2_def, case5Tau1_def, case5X1_def]
  constructor <;> (field_simp; ring)

theorem case5_alpha_at_tau1 (σ : ℝ → ℝ) (wMid : ℝ) {vPlus : ℝ} (hvPlus : 0 < vPlus)
    (ε : ℝ) {t₁ : ℝ} (ht₁ : rescaledTime σ t₁ = case5Tau1 vPlus ε) :
    dampingFactor σ t₁ * (wMid * vPlus / (1 + vPlus)) * rescaledTime σ t₁ =
      2 * ε * wMid * dampingFactor σ t₁ := by
  have hvp := hvPlus.ne'; have h1vp : 1 + vPlus ≠ 0 := by linarith
  rw [ht₁, case5Tau1_def]; field_simp

/-- Existence and uniqueness of the physical first interaction time `t_{*1} > 0` in Case 5 whenever
`rescaledTime σ` diverges at `+∞`. -/
theorem existsUnique_case5_t1 {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vPlus ε : ℝ}
    (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    ∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime σ t₁ = case5Tau1 vPlus ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ (case5Tau1_pos hvPlus hε)

/-- Initial-value matching `case5ShockPenetrationX vPlus ε (case5Tau1 vPlus ε) =
case5X1 vPlus ε`. -/
theorem case5ShockPenetrationX_at_tau1 {vPlus ε : ℝ} (hvPlus : 0 < vPlus) (hε : 0 ≤ ε) :
    case5ShockPenetrationX vPlus ε (case5Tau1 vPlus ε) = case5X1 vPlus ε := by
  have hvp := hvPlus.ne'
  have h1vp : 0 < 1 + vPlus := by linarith
  have hprod : 2 * ε * (1 + vPlus) * vPlus = vPlus ^ 2 * case5Tau1 vPlus ε := by
    rw [case5Tau1_def]; field_simp
  have hτ1_nn : 0 ≤ case5Tau1 vPlus ε := by rw [case5Tau1_def]; positivity
  rw [case5ShockPenetrationX_def, hprod, Real.sqrt_mul (sq_nonneg vPlus),
    Real.sqrt_sq hvPlus.le, show Real.sqrt (case5Tau1 vPlus ε) +
      vPlus * Real.sqrt (case5Tau1 vPlus ε) = (1 + vPlus) * Real.sqrt (case5Tau1 vPlus ε) by ring,
    mul_pow, Real.sq_sqrt hτ1_nn, case5Tau1_def, case5X1_def]
  field_simp [h1vp.ne']; ring

/-- Positive offset `-ε < case5ShockPenetrationX vPlus ε τ` for `0 < vPlus` and `0 < ε`. -/
theorem neg_eps_lt_case5ShockPenetrationX {vPlus ε : ℝ} (hvPlus : 0 < vPlus) (hε : 0 < ε)
    (τ : ℝ) : -ε < case5ShockPenetrationX vPlus ε τ := by
  have h1vp : 0 < 1 + vPlus := by linarith
  have hc_pos : 0 < Real.sqrt (2 * ε * (1 + vPlus) * vPlus) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hc_pos
  rw [case5ShockPenetrationX_def]
  linarith [mul_pos (one_div_pos.mpr (sq_pos_of_pos h1vp)) (sq_pos_of_pos hsum_pos)]

/-- Explicit rarefaction state `1 + V` along `case5ShockPenetrationX`. -/
theorem one_add_rarefactionStateV_case5ShockPenetrationX {vPlus ε τ : ℝ}
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    1 + rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε τ) τ =
      (1 + vPlus) * Real.sqrt τ /
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) := by
  have h1vp : 0 < 1 + vPlus := by linarith
  have hc_pos : 0 < Real.sqrt (2 * ε * (1 + vPlus) * vPlus) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hc_pos
  rw [one_add_rarefactionStateV, case5ShockPenetrationX_def]
  have hsub : -ε + 1 / (1 + vPlus) ^ 2 *
      (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) ^ 2 - -ε =
      ((Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) / (1 + vPlus)) ^ 2 := by
    field_simp [h1vp.ne']; ring
  rw [hsub, Real.sqrt_div hτ, Real.sqrt_sq (div_pos hsum_pos h1vp).le]
  field_simp [h1vp.ne', hsum_pos.ne']

/-- Nonnegativity `0 ≤ rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε τ) τ` for all
`τ ≥ case5Tau1 vPlus ε`. -/
theorem rarefactionStateV_case5ShockPenetrationX_nonneg {vPlus ε τ : ℝ}
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ : case5Tau1 vPlus ε ≤ τ) :
    0 ≤ rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε τ) τ := by
  have hτ0 : 0 ≤ τ := (case5Tau1_pos hvPlus hε).le.trans hτ
  have h1V := one_add_rarefactionStateV_case5ShockPenetrationX hvPlus hε hτ0
  have hc_pos : 0 < Real.sqrt (2 * ε * (1 + vPlus) * vPlus) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hc_pos
  have hle : Real.sqrt (2 * ε * (1 + vPlus) * vPlus) ≤ vPlus * Real.sqrt τ := by
    have heq : 2 * ε * (1 + vPlus) * vPlus = vPlus ^ 2 * case5Tau1 vPlus ε := by
      rw [case5Tau1_def]; field_simp [hvPlus.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg vPlus), Real.sqrt_sq hvPlus.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ) hvPlus.le
  have h1le : 1 ≤ (1 + vPlus) * Real.sqrt τ /
      (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) := by
    rw [one_le_div hsum_pos]; linarith
  linarith

/-- Physical-time shock penetration ODE `dx_S/dt = 1 / ((1 + vPlus) * (1 + V) * h(t))` for `t > 0`
in Case 5. -/
theorem hasDerivAt_case5ShockPenetrationX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vPlus ε t : ℝ} (hvPlus : 0 < vPlus) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ case5ShockPenetrationX vPlus ε (rescaledTime σ s))
      (1 / ((1 + vPlus) *
        (1 + rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε (rescaledTime σ t))
          (rescaledTime σ t)) * dampingFactor σ t)) t := by
  have hτ : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have h1vp : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * vPlus)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt (rescaledTime σ t) + C :=
    add_pos (Real.sqrt_pos.mpr hτ) hC
  have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt (rescaledTime σ s) + C)
      (1 / (2 * Real.sqrt (rescaledTime σ t)) * (dampingFactor σ t)⁻¹) t :=
    ((hasDerivAt_rescaledTime hσ t).sqrt hτ.ne').add_const C |>.congr_deriv (by ring)
  have hd_sq := ((hd_sqrt.pow 2).const_mul (1 / (1 + vPlus) ^ 2)).const_add (-ε)
  refine hd_sq.congr_deriv ?_
  rw [one_add_rarefactionStateV_case5ShockPenetrationX hvPlus hε hτ.le]
  have hsqrt_ne := (Real.sqrt_pos.mpr hτ).ne'
  have hh_ne := dampingFactor_ne_zero σ t
  dsimp only [C] at hsum_pos ⊢
  field_simp [h1vp.ne', hsum_pos.ne', hsqrt_ne, hh_ne]; ring

/-- Exact quadratic separation identity between the delta-contact line `contactCurve2 ε vPlus τ`
and `case5ShockPenetrationX vPlus ε τ` for `0 ≤ vPlus`, `0 ≤ ε`, and `0 ≤ τ`. -/
theorem contactCurve2_sub_case5ShockPenetrationX {vPlus ε τ : ℝ}
    (hvPlus : 0 ≤ vPlus) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
    contactCurve2 ε vPlus τ - case5ShockPenetrationX vPlus ε τ =
      (Real.sqrt vPlus * Real.sqrt τ - Real.sqrt (2 * ε * (1 + vPlus))) ^ 2 /
        (1 + vPlus) ^ 2 := by
  have h1vp : 1 + vPlus ≠ 0 := by linarith
  have hprod : Real.sqrt (2 * ε * (1 + vPlus) * vPlus) =
      Real.sqrt (2 * ε * (1 + vPlus)) * Real.sqrt vPlus :=
    Real.sqrt_mul (by positivity) vPlus
  rw [contactCurve2_def, case5ShockPenetrationX_def, hprod]
  let a := Real.sqrt τ
  let b := Real.sqrt vPlus
  let c := Real.sqrt (2 * ε * (1 + vPlus))
  have ha : a ^ 2 = τ := Real.sq_sqrt hτ
  have hb : b ^ 2 = vPlus := Real.sq_sqrt hvPlus
  have hc : c ^ 2 = 2 * ε * (1 + vPlus) := Real.sq_sqrt (by positivity)
  change ε + τ / (1 + vPlus) - (-ε + 1 / (1 + vPlus) ^ 2 * (a + c * b) ^ 2) =
    (b * a - c) ^ 2 / (1 + vPlus) ^ 2
  rw [show (a + c * b) ^ 2 = a ^ 2 + 2 * a * b * c + c ^ 2 * b ^ 2 by ring,
    show (b * a - c) ^ 2 = b ^ 2 * a ^ 2 - 2 * a * b * c + c ^ 2 by ring, ha, hb, hc]
  field_simp [h1vp]; ring

/-- Strict separation `case5ShockPenetrationX vPlus ε τ < contactCurve2 ε vPlus τ` for all
`τ > case5Tau1 vPlus ε` (`0 < vPlus`, `0 < ε`). -/
theorem case5ShockPenetrationX_lt_contactCurve2 {vPlus ε τ : ℝ}
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ : case5Tau1 vPlus ε < τ) :
    case5ShockPenetrationX vPlus ε τ < contactCurve2 ε vPlus τ := by
  have hτ0 : 0 ≤ τ := (case5Tau1_pos hvPlus hε).le.trans hτ.le
  have h1vp : 0 < 1 + vPlus := by linarith
  have hgt : Real.sqrt (2 * ε * (1 + vPlus)) < Real.sqrt vPlus * Real.sqrt τ := by
    rw [← Real.sqrt_mul hvPlus.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [case5Tau1_def, div_lt_iff₀ hvPlus] at hτ; linarith
  have hdiff := contactCurve2_sub_case5ShockPenetrationX hvPlus.le hε.le hτ0
  linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hgt)) (sq_pos_of_pos h1vp)]

/-- In Subcase 5.2 (`0 < vPlus ≤ vMinus`), the penetrating shock never reaches the tail of
`R₁^(-)`: `charCurve1 (-ε) vMinus τ < case5ShockPenetrationX vPlus ε τ` for all `τ ≥ 0`. -/
theorem charCurve1_lt_case5ShockPenetrationX_of_le {vMinus vPlus ε τ : ℝ}
    (hvPlus : 0 < vPlus) (hv : vPlus ≤ vMinus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vMinus τ < case5ShockPenetrationX vPlus ε τ := by
  have h1vp : 0 < 1 + vPlus := by linarith
  have h1vm : 0 < 1 + vMinus := by linarith
  have hc_pos : 0 < Real.sqrt (2 * ε * (1 + vPlus) * vPlus) := Real.sqrt_pos.mpr (by positivity)
  have hlt : Real.sqrt τ / (1 + vMinus) <
      (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) / (1 + vPlus) := by
    rw [div_lt_div_iff₀ h1vm h1vp]
    nlinarith [Real.sqrt_nonneg τ]
  have hsq : (Real.sqrt τ / (1 + vMinus)) ^ 2 <
      ((Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) / (1 + vPlus)) ^ 2 :=
    pow_lt_pow_left₀ hlt (div_nonneg (Real.sqrt_nonneg τ) h1vm.le) two_ne_zero
  rw [charCurve1_def, case5ShockPenetrationX_def]
  rw [div_pow, Real.sq_sqrt hτ] at hsq
  have hrew : 1 / (1 + vPlus) ^ 2 *
      (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) ^ 2 =
      ((Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) / (1 + vPlus)) ^ 2 := by
    field_simp [h1vp.ne']
  linarith

/-- In Subcase 5.1 (`0 < vMinus < vPlus`), `case5Tau1 vPlus ε < case5Tau2 vMinus vPlus ε`, the
penetrating shock stays strictly to the right of `charCurve1 (-ε) vMinus τ` on `[0, τ_{*2})`, and
meets the tail at `(case5X2 vMinus vPlus ε, case5Tau2 vMinus vPlus ε)`. -/
theorem case5Tau1_lt_case5Tau2 {vMinus vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vPlus) (hε : 0 < ε) :
    case5Tau1 vPlus ε < case5Tau2 vMinus vPlus ε := by
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv
  have hgt : 1 < (1 + vMinus) ^ 2 * vPlus ^ 2 / (vPlus - vMinus) ^ 2 := by
    rw [one_lt_div (sq_pos_of_pos hsub)]
    have h1 : vPlus - vMinus < (1 + vMinus) * vPlus := by nlinarith
    simpa [mul_pow] using pow_lt_pow_left₀ h1 hsub.le two_ne_zero
  rw [case5Tau2_def]
  exact lt_mul_of_one_lt_left (case5Tau1_pos (hvMinus.trans hv) hε) hgt

theorem case5ShockPenetrationX_at_tau2 {vMinus vPlus ε : ℝ} (hvMinus : 0 ≤ vMinus)
    (hv : vMinus < vPlus) (hε : 0 ≤ ε) :
    case5ShockPenetrationX vPlus ε (case5Tau2 vMinus vPlus ε) =
      case5X2 vMinus vPlus ε := by
  have hvPlus : 0 < vPlus := hvMinus.trans_lt hv
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv
  have h1vm : 0 < 1 + vMinus := by linarith
  have h1vp : 0 < 1 + vPlus := by linarith
  have hτ2_eq : case5Tau2 vMinus vPlus ε =
      (1 + vMinus) ^ 2 * (2 * ε * (1 + vPlus) * vPlus) / (vPlus - vMinus) ^ 2 := by
    rw [case5Tau2_def, case5Tau1_def]; field_simp [hvPlus.ne', hsub.ne']
  let C := Real.sqrt (2 * ε * (1 + vPlus) * vPlus)
  have hsqrt_τ2 : Real.sqrt (case5Tau2 vMinus vPlus ε) = (1 + vMinus) * C / (vPlus - vMinus) := by
    rw [hτ2_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h1vm.le, Real.sqrt_sq hsub.le]
  have hsum : Real.sqrt (case5Tau2 vMinus vPlus ε) + C =
      (1 + vPlus) * C / (vPlus - vMinus) := by
    rw [hsqrt_τ2]; field_simp [hsub.ne']; ring
  rw [case5ShockPenetrationX_def, case5X2_def, charCurve1_def]
  change -ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt (case5Tau2 vMinus vPlus ε) + C) ^ 2 = _
  have hC2 : C ^ 2 = 2 * ε * (1 + vPlus) * vPlus := Real.sq_sqrt (by positivity)
  rw [hsum, div_pow, mul_pow, hC2, hτ2_eq]
  field_simp [h1vp.ne', h1vm.ne', hsub.ne']

theorem charCurve1_lt_case5ShockPenetrationX_of_lt_tau2 {vMinus vPlus ε τ : ℝ}
    (hvMinus : 0 ≤ vMinus) (hv : vMinus < vPlus) (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hτ : τ < case5Tau2 vMinus vPlus ε) :
    charCurve1 (-ε) vMinus τ < case5ShockPenetrationX vPlus ε τ := by
  have hvPlus : 0 < vPlus := hvMinus.trans_lt hv
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv
  have h1vm : 0 < 1 + vMinus := by linarith
  have h1vp : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * vPlus)
  have hτ2_eq : case5Tau2 vMinus vPlus ε = ((1 + vMinus) * C / (vPlus - vMinus)) ^ 2 := by
    dsimp only [C]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), case5Tau2_def,
      case5Tau1_def]; field_simp [hvPlus.ne', hsub.ne']
  have hsqrt_lt : Real.sqrt τ < (1 + vMinus) * C / (vPlus - vMinus) := by
    rw [hτ2_eq] at hτ
    have hpos : 0 < (1 + vMinus) * C / (vPlus - vMinus) := by dsimp [C]; positivity
    exact (Real.sqrt_lt_sqrt hτ0 hτ).trans_eq (Real.sqrt_sq hpos.le)
  have hlt : Real.sqrt τ / (1 + vMinus) < (Real.sqrt τ + C) / (1 + vPlus) := by
    rw [div_lt_div_iff₀ h1vm h1vp]
    have hmul := (lt_div_iff₀ hsub).mp hsqrt_lt
    linarith
  have hsq := pow_lt_pow_left₀ hlt (div_nonneg (Real.sqrt_nonneg τ) h1vm.le) two_ne_zero
  rw [charCurve1_def, case5ShockPenetrationX_def]
  rw [div_pow, Real.sq_sqrt hτ0] at hsq
  have hrew : 1 / (1 + vPlus) ^ 2 * (Real.sqrt τ + C) ^ 2 =
      ((Real.sqrt τ + C) / (1 + vPlus)) ^ 2 := by
    field_simp [h1vp.ne']
  linarith

theorem case5PostShock2X_lt_contactCurve2 {vMinus vPlus ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vPlus) (hε : 0 < ε)
    (hτ : case5Tau2 vMinus vPlus ε ≤ τ) :
    case5PostShock2X vMinus vPlus ε τ < contactCurve2 ε vPlus τ := by
  have hvPlus : 0 < vPlus := hvMinus.trans hv
  have h1vp : 0 < 1 + vPlus := by linarith
  have h1vm : 0 < 1 + vMinus := by linarith
  have hτ12 := case5Tau1_lt_case5Tau2 hvMinus hv hε
  have hx2_lt : case5X2 vMinus vPlus ε < contactCurve2 ε vPlus (case5Tau2 vMinus vPlus ε) := by
    rw [← case5ShockPenetrationX_at_tau2 hvMinus.le hv hε.le]
    exact case5ShockPenetrationX_lt_contactCurve2 hvPlus hε hτ12
  have hstep : (τ - case5Tau2 vMinus vPlus ε) / ((1 + vPlus) * (1 + vMinus)) ≤
      (τ - case5Tau2 vMinus vPlus ε) / (1 + vPlus) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hτ) h1vp (by nlinarith)
  rw [case5PostShock2X_def, contactCurve2_def]
  rw [contactCurve2_def] at hx2_lt
  linarith [show ε + case5Tau2 vMinus vPlus ε / (1 + vPlus) +
      (τ - case5Tau2 vMinus vPlus ε) / (1 + vPlus) = ε + τ / (1 + vPlus) by ring]

/-! #### Case 5 Globally Continuous Wave-Sector Curves and Solution Packaging -/

/-- Leftmost continuous wave curve `X₀(τ)` in Case 5. -/
noncomputable def case5Curve0 (vMinus vPlus ε τ : ℝ) : ℝ :=
  if vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ then
    case5PostShock2X vMinus vPlus ε τ
  else
    charCurve1 (-ε) vMinus τ

/-- Middle continuous wave curve `X₁(τ)` in Case 5. -/
noncomputable def case5Curve1 (vMinus vPlus ε τ : ℝ) : ℝ :=
  if τ < case5Tau1 vPlus ε then
    -ε + τ
  else if vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ then
    case5PostShock2X vMinus vPlus ε τ
  else
    case5ShockPenetrationX vPlus ε τ

/-- Rightmost continuous wave curve `X₂(τ)` in Case 5. -/
noncomputable def case5Curve2 (vPlus ε τ : ℝ) : ℝ :=
  if τ < case5Tau1 vPlus ε then -ε + τ else contactCurve2 ε vPlus τ

theorem continuous_charCurve1_tau (x₀ v : ℝ) : Continuous (charCurve1 x₀ v) := by
  have heq : charCurve1 x₀ v = fun τ ↦ x₀ + τ / (1 + v) ^ 2 := funext (charCurve1_def x₀ v)
  rw [heq]; exact continuous_const.add (continuous_id.div_const _)

theorem continuous_contactCurve2_tau (x₀ v : ℝ) : Continuous (contactCurve2 x₀ v) := by
  have heq : contactCurve2 x₀ v = fun τ ↦ x₀ + τ / (1 + v) := funext (contactCurve2_def x₀ v)
  rw [heq]; exact continuous_const.add (continuous_id.div_const _)

theorem continuous_case5Curve0 (vMinus vPlus ε : ℝ) :
    Continuous (case5Curve0 vMinus vPlus ε) := by
  by_cases hv : vMinus < vPlus
  · have hfn : case5Curve0 vMinus vPlus ε = fun τ ↦
        if case5Tau2 vMinus vPlus ε ≤ τ then case5PostShock2X vMinus vPlus ε τ
        else charCurve1 (-ε) vMinus τ := funext fun τ ↦ by simp [case5Curve0, hv]
    rw [hfn]
    refine Continuous.if_le ?_ (continuous_charCurve1_tau (-ε) vMinus)
      continuous_const continuous_id fun τ hτ ↦ ?_
    · exact continuous_const.add ((continuous_id.sub continuous_const).div_const _)
    · subst hτ; simp [case5PostShock2X_def, case5X2_def]
  · have hfn : case5Curve0 vMinus vPlus ε = charCurve1 (-ε) vMinus :=
      funext fun τ ↦ by simp [case5Curve0, hv]
    rw [hfn]; exact continuous_charCurve1_tau (-ε) vMinus

theorem continuous_case5Curve1 {vMinus vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    Continuous (case5Curve1 vMinus vPlus ε) := by
  let mid : ℝ → ℝ := fun τ ↦
    if vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ then case5PostShock2X vMinus vPlus ε τ
    else case5ShockPenetrationX vPlus ε τ
  have hmid_cont : Continuous mid := by
    by_cases hv : vMinus < vPlus
    · have hfn : mid = fun τ ↦ if case5Tau2 vMinus vPlus ε ≤ τ then
          case5PostShock2X vMinus vPlus ε τ else case5ShockPenetrationX vPlus ε τ :=
        funext fun τ ↦ by simp [mid, hv]
      rw [hfn]
      refine Continuous.if_le
        (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
        (continuous_const.add (continuous_const.mul
          ((Real.continuous_sqrt.add continuous_const).pow 2)))
        continuous_const continuous_id fun τ hτ ↦ ?_
      subst hτ
      rw [case5PostShock2X_def, sub_self, zero_div, add_zero,
        case5ShockPenetrationX_at_tau2 hvMinus.le hv hε.le]
    · have hfn : mid = case5ShockPenetrationX vPlus ε := funext fun τ ↦ by simp [mid, hv]
      rw [hfn]
      exact continuous_const.add (continuous_const.mul
        ((Real.continuous_sqrt.add continuous_const).pow 2))
  have hfn : case5Curve1 vMinus vPlus ε = fun τ ↦
      if case5Tau1 vPlus ε ≤ τ then mid τ else -ε + τ := by
    ext τ; dsimp only [case5Curve1, mid]
    by_cases hlt : τ < case5Tau1 vPlus ε
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  rw [hfn]
  refine Continuous.if_le hmid_cont (continuous_const.add continuous_id)
    continuous_const continuous_id fun τ hτ ↦ ?_
  subst hτ; dsimp only [mid]
  have hnot : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ case5Tau1 vPlus ε) := by
    rintro ⟨hv, hle⟩; exact (not_le_of_gt (case5Tau1_lt_case5Tau2 hvMinus hv hε)) hle
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), case5ShockPenetrationX_at_tau1 hvPlus hε.le]
  simpa [contactCurve2_def] using (case5_firstInteraction_eq hvPlus ε).1.symm

theorem continuous_case5Curve2 {vPlus : ℝ} (hvPlus : 0 < vPlus) (ε : ℝ) :
    Continuous (case5Curve2 vPlus ε) := by
  have hfn : case5Curve2 vPlus ε = fun τ ↦
      if case5Tau1 vPlus ε ≤ τ then contactCurve2 ε vPlus τ else -ε + τ := by
    ext τ; dsimp only [case5Curve2]
    by_cases hlt : τ < case5Tau1 vPlus ε
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  rw [hfn]
  refine Continuous.if_le (continuous_contactCurve2_tau ε vPlus)
    (continuous_const.add continuous_id) continuous_const continuous_id fun τ hτ ↦ ?_
  subst hτ
  have h := (case5_firstInteraction_eq hvPlus ε).1.trans (case5_firstInteraction_eq hvPlus ε).2.symm
  simpa [contactCurve2_def] using h.symm

theorem case5Curves_mono {vMinus vPlus ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    case5Curve0 vMinus vPlus ε τ ≤ case5Curve1 vMinus vPlus ε τ ∧
      case5Curve1 vMinus vPlus ε τ ≤ case5Curve2 vPlus ε τ ∧
      case5Curve2 vPlus ε τ ≤ contactCurve2 ε vPlus τ := by
  have h1vp : 0 < 1 + vPlus := by linarith
  have h1vm : 0 < 1 + vMinus := by linarith
  by_cases hτ1 : τ < case5Tau1 vPlus ε
  · have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ) := by
      rintro ⟨hv, hle⟩; exact (not_le_of_gt (hτ1.trans (case5Tau1_lt_case5Tau2 hvMinus hv hε))) hle
    simp only [case5Curve0, case5Curve1, case5Curve2, hτ1, hnot2, ↓reduceIte]
    refine ⟨?_, le_rfl, ?_⟩
    · rw [charCurve1_def]; have : τ / (1 + vMinus) ^ 2 ≤ τ :=
        div_le_self hτ (by nlinarith); linarith
    · rw [contactCurve2_def]
      rw [case5Tau1_def, lt_div_iff₀ hvPlus] at hτ1
      have hneg : (τ * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) < 0 :=
        div_neg_of_neg_of_pos (by linarith) h1vp
      have heq : -ε + τ - (ε + τ / (1 + vPlus)) =
          (τ * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) := by field_simp [h1vp.ne']; ring
      linarith
  · have hτ1_le : case5Tau1 vPlus ε ≤ τ := not_lt.mp hτ1
    simp only [case5Curve1, case5Curve2, hτ1, ↓reduceIte]
    by_cases hv2 : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ
    · simp only [case5Curve0, hv2]
      exact ⟨le_rfl, (case5PostShock2X_lt_contactCurve2 hvMinus hv2.1 hε hv2.2).le, le_rfl⟩
    · simp only [case5Curve0, hv2, ↓reduceIte]
      refine ⟨?_, ?_, le_rfl⟩
      · by_cases hv : vMinus < vPlus
        · have hlt2 : τ < case5Tau2 vMinus vPlus ε :=
            lt_of_not_ge fun hge ↦ hv2 ⟨hv, hge⟩
          exact (charCurve1_lt_case5ShockPenetrationX_of_lt_tau2 hvMinus.le hv hε hτ hlt2).le
        · exact (charCurve1_lt_case5ShockPenetrationX_of_le hvPlus (not_lt.mp hv) hε hτ).le
      · rcases hτ1_le.eq_or_lt with rfl | hgt
        · rw [case5ShockPenetrationX_at_tau1 hvPlus hε.le, (case5_firstInteraction_eq hvPlus ε).2]
        · exact (case5ShockPenetrationX_lt_contactCurve2 hvPlus hε hgt).le

/-- Exact first-component global solution `v(x, t)` in Case 5 (`vMid = 0 < vPlus`, `0 ≤ vMinus`),
taking the right-hand limit `h(t) * vPlus` on the delta-shock / delta-contact trajectory
`x = contactCurve2 ε vPlus (rescaledTime σ t)`. -/
noncomputable def case5SolV (σ : ℝ → ℝ) (vMinus vPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if vMinus = 0 then
      if x < contactCurve2 ε vPlus τ then 0 else h * vPlus
    else
      if x < case5Curve0 vMinus vPlus ε τ then h * vMinus
      else if x < case5Curve1 vMinus vPlus ε τ then h * rarefactionStateV (-ε) x τ
      else if x < case5Curve2 vPlus ε τ then h * vPlus
      else if x < contactCurve2 ε vPlus τ then 0
      else h * vPlus
  else 0

/-- Regular bulk part `w_reg(x, t)` of the second-component global solution in Case 5. -/
noncomputable def case5SolWReg (σ : ℝ → ℝ) (vMinus wMinus wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if vMinus = 0 then
      if x < min (-ε + τ) (contactCurve2 ε vPlus τ) then h * wMinus
      else if x < contactCurve2 ε vPlus τ then h * wMid
      else h * wPlus
    else
      if x < case5Curve0 vMinus vPlus ε τ then h * wMinus
      else if x < case5Curve1 vMinus vPlus ε τ then
        h * (wMinus / vMinus * rarefactionStateV (-ε) x τ)
      else if x < case5Curve2 vPlus ε τ then h * (vPlus * wMinus / vMinus)
      else if x < contactCurve2 ε vPlus τ then h * wMid
      else h * wPlus
  else 0

/-- Singular trajectory `x_δ(t) = ε + Λ(t) / (1 + vPlus)` in Case 5. -/
noncomputable def case5DeltaCurve (σ : ℝ → ℝ) (vPlus ε t : ℝ) : ℝ :=
  if 0 < ε then contactCurve2 ε vPlus (max (rescaledTime σ t) 0) else 0

/-- Normalized singular Dirac weight `α(t)` along `case5DeltaCurve` in Case 5, equal to
`h(t) * (wMid * vPlus / (1 + vPlus)) * Λ(t)` for `0 ≤ Λ(t) < τ_{*1}` and continuing continuously
as `2 * ε * wMid * h(t)` when `0 < vMinus` (or with additional growth from `wMinus` when
`vMinus = 0`) for `Λ(t) ≥ τ_{*1}`. -/
noncomputable def case5DeltaWeight (σ : ℝ → ℝ) (vMinus wMinus wMid vPlus ε t : ℝ) : ℝ :=
  if 0 < ε ∧ 0 ≤ t then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if τ < case5Tau1 vPlus ε then
      h * (wMid * vPlus / (1 + vPlus)) * τ
    else if vMinus = 0 then
      2 * ε * wMid * h + h * (wMinus * vPlus / (1 + vPlus)) * (τ - case5Tau1 vPlus ε)
    else
      2 * ε * wMid * h
  else 0

theorem case5DeltaCurve_def (σ : ℝ → ℝ) (vPlus ε t : ℝ) :
    case5DeltaCurve σ vPlus ε t =
      if 0 < ε then contactCurve2 ε vPlus (max (rescaledTime σ t) 0) else 0 := by
  unfold case5DeltaCurve; rfl

theorem case5DeltaWeight_def (σ : ℝ → ℝ) (vMinus wMinus wMid vPlus ε t : ℝ) :
    case5DeltaWeight σ vMinus wMinus wMid vPlus ε t =
      if 0 < ε ∧ 0 ≤ t then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if τ < case5Tau1 vPlus ε then
          h * (wMid * vPlus / (1 + vPlus)) * τ
        else if vMinus = 0 then
          2 * ε * wMid * h + h * (wMinus * vPlus / (1 + vPlus)) * (τ - case5Tau1 vPlus ε)
        else
          2 * ε * wMid * h
      else 0 := by
  unfold case5DeltaWeight; rfl

theorem case5SolV_zero (σ : ℝ → ℝ) {vMinus vPlus ε : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (x : ℝ) :
    case5SolV σ vMinus vPlus ε x 0 = perturbedInitV vMinus 0 vPlus ε x := by
  have hτ1 : 0 < case5Tau1 vPlus ε := case5Tau1_pos hvPlus hε
  simp only [case5SolV, perturbedInitV_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, contactCurve2_zero, one_mul]
  rcases hvMinus.eq_or_lt with rfl | hvm
  · simp only [↓reduceIte]
    by_cases hx1 : x < -ε
    · have hx2 : x < ε := by linarith
      simp [hx1, hx2]
    · by_cases hx2 : x < ε <;> simp [hx1, hx2]
  · have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ 0) := by
      rintro ⟨hv, hle⟩
      exact (not_le_of_gt (hτ1.trans (case5Tau1_lt_case5Tau2 hvm hv hε))) hle
    simp only [hvm.ne', ↓reduceIte, case5Curve0, case5Curve1, case5Curve2, hnot2, hτ1,
      charCurve1_zero, add_zero]
    by_cases hx1 : x < -ε
    · simp [hx1]
    · by_cases hx2 : x < ε <;> simp [hx1, hx2]

theorem case5SolWReg_zero (σ : ℝ → ℝ) {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) {ε : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε) (x : ℝ) :
    case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x 0 =
      perturbedInitW wMinus wMid wPlus ε x := by
  have hτ1 : 0 < case5Tau1 vPlus ε := case5Tau1_pos hvPlus hε
  simp only [case5SolWReg, perturbedInitW_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, contactCurve2_zero, one_mul, add_zero]
  rcases hvMinus.eq_or_lt with rfl | hvm
  · simp [min_eq_left (by linarith : -ε ≤ ε)]
  · have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ 0) := by
      rintro ⟨hv, hle⟩
      exact (not_le_of_gt (hτ1.trans (case5Tau1_lt_case5Tau2 hvm hv hε))) hle
    simp only [hvm.ne', ↓reduceIte, case5Curve0, case5Curve1, case5Curve2, hnot2, hτ1,
      charCurve1_zero, add_zero]
    by_cases hx1 : x < -ε
    · simp [hx1]
    · by_cases hx2 : x < ε <;> simp [hx1, hx2]

@[simp] theorem case5DeltaWeight_zero (σ : ℝ → ℝ) (vMinus wMinus wMid : ℝ) {vPlus : ℝ}
    (hvPlus : 0 < vPlus) (ε : ℝ) :
    case5DeltaWeight σ vMinus wMinus wMid vPlus ε 0 = 0 := by
  by_cases hε : 0 < ε
  · simp [case5DeltaWeight, hε, case5Tau1_pos hvPlus hε]
  · simp [case5DeltaWeight, hε]

theorem case5SolV_on_deltaCurve (σ : ℝ → ℝ) {vMinus vPlus ε : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (t : ℝ) :
    case5SolV σ vMinus vPlus ε (case5DeltaCurve σ vPlus ε t) t =
      dampingFactor σ t * vPlus := by
  have hτ : 0 ≤ max (rescaledTime σ t) 0 := le_max_right _ _
  simp only [case5SolV, case5DeltaCurve, hε, ↓reduceIte]
  rcases hvMinus.eq_or_lt with rfl | hvm
  · simp
  · have hm := case5Curves_mono hvm hvPlus hε hτ
    simp only [hvm.ne', ↓reduceIte, lt_irrefl]
    split_ifs with h0 h1
    · exfalso; linarith [hm.1, hm.2.1, hm.2.2]
    · exfalso; linarith [hm.2.1, hm.2.2]
    · rfl
    · rfl

/-- Post-exit wave evaluation in Subcase 5.1 (`0 < vMinus < vPlus`, `τ ≥ case5Tau2`): the solution
consists of `(h v_-, h w_-) + S₁^(*2) + (h v_+, h v_+ w_- / v_-) + δJ₂ + (h v_+, h w_+)` with
normalized Dirac weight `2 ε w_~ h(t)`. -/
theorem case5Sol_postExit_subcase51 {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ}
    (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vPlus) (hε : 0 < ε)
    (hτ : case5Tau2 vMinus vPlus ε ≤ rescaledTime σ t) :
    (case5SolV σ vMinus vPlus ε x t =
      if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t) then dampingFactor σ t * vMinus
      else dampingFactor σ t * vPlus) ∧
    (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t =
      if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t) then dampingFactor σ t * wMinus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMinus / vMinus)
      else dampingFactor σ t * wPlus) ∧
    case5DeltaWeight σ vMinus wMinus wMid vPlus ε t = 2 * ε * wMid * dampingFactor σ t := by
  have hvPlus : 0 < vPlus := hvMinus.trans hv
  have hτ12 := case5Tau1_lt_case5Tau2 hvMinus hv hε
  have hτ1_lt : case5Tau1 vPlus ε < rescaledTime σ t := hτ12.trans_le hτ
  have hτ_pos : 0 < rescaledTime σ t := (case5Tau1_pos hvPlus hε).trans hτ1_lt
  have ht_nn : 0 ≤ t := (rescaledTime_nonneg_iff hσ).mp hτ_pos.le
  have hmax : max (rescaledTime σ t) 0 = rescaledTime σ t := max_eq_left hτ_pos.le
  have hv2 : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ t := ⟨hv, hτ⟩
  have hnot1 : ¬ rescaledTime σ t < case5Tau1 vPlus ε := not_lt.mpr hτ1_lt.le
  have hlt_c2 := case5PostShock2X_lt_contactCurve2 hvMinus hv hε hτ
  simp only [case5SolV, case5SolWReg, case5DeltaWeight, hε, ht_nn, and_self, hmax,
    hvMinus.ne', ↓reduceIte, case5Curve0, case5Curve1, case5Curve2, hv2, hnot1]
  refine ⟨?_, ⟨?_, trivial⟩⟩
  · by_cases hx1 : x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t)
    · simp [hx1]
    · by_cases hx2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx1, hx2]
  · by_cases hx1 : x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t)
    · simp [hx1]
    · by_cases hx2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx1, hx2]

/-- Post-splitting wave evaluation in Subcase 5.2 (`0 < vPlus ≤ vMinus`, `τ ≥ case5Tau1`): the
shock `S₁` penetrates `R₁^(-)` forever without reaching its tail, separated from `δJ₂` by the
intermediate state `(h v_+, h v_+ w_- / v_-)`. -/
theorem case5Sol_postSplit_subcase52 {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ}
    (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ}
    (hvPlus : 0 < vPlus) (hv : vPlus ≤ vMinus) (hε : 0 < ε)
    (hτ : case5Tau1 vPlus ε ≤ rescaledTime σ t) :
    (case5SolV σ vMinus vPlus ε x t =
      if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * vMinus
      else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * rarefactionStateV (-ε) x (rescaledTime σ t)
      else dampingFactor σ t * vPlus) ∧
    (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t =
      if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
      else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * (wMinus / vMinus * rarefactionStateV (-ε) x (rescaledTime σ t))
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMinus / vMinus)
      else dampingFactor σ t * wPlus) ∧
    case5DeltaWeight σ vMinus wMinus wMid vPlus ε t = 2 * ε * wMid * dampingFactor σ t := by
  have hvMinus : 0 < vMinus := hvPlus.trans_le hv
  have hτ_pos : 0 < rescaledTime σ t := (case5Tau1_pos hvPlus hε).trans_le hτ
  have ht_nn : 0 ≤ t := (rescaledTime_nonneg_iff hσ).mp hτ_pos.le
  have hmax : max (rescaledTime σ t) 0 = rescaledTime σ t := max_eq_left hτ_pos.le
  have hnot1 : ¬ rescaledTime σ t < case5Tau1 vPlus ε := not_lt.mpr hτ
  have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ t) :=
    fun h ↦ (not_lt.mpr hv) h.1
  simp only [case5SolV, case5SolWReg, case5DeltaWeight, hε, ht_nn, and_self, hmax,
    hvMinus.ne', ↓reduceIte, case5Curve0, case5Curve1, case5Curve2, hnot1, hnot2]
  refine ⟨?_, ⟨?_, trivial⟩⟩
  · by_cases hx0 : x < charCurve1 (-ε) vMinus (rescaledTime σ t)
    · simp [hx0]
    · by_cases hx1 : x < case5ShockPenetrationX vPlus ε (rescaledTime σ t)
      · simp [hx0, hx1]
      · by_cases hx2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx0, hx1, hx2]
  · by_cases hx0 : x < charCurve1 (-ε) vMinus (rescaledTime σ t)
    · simp [hx0]
    · by_cases hx1 : x < case5ShockPenetrationX vPlus ε (rescaledTime σ t)
      · simp [hx0, hx1]
      · by_cases hx2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx0, hx1, hx2]

/-! ### 3. Local Boundedness and Radon Measure Packaging in Case 5 -/

private lemma rarefactionStateV_case5_sector_bounds {vMinus vPlus ε x τ : ℝ}
    (hvMinus : 0 < vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hx0 : case5Curve0 vMinus vPlus ε τ ≤ x) (hx1 : x < case5Curve1 vMinus vPlus ε τ) :
    0 ≤ rarefactionStateV (-ε) x τ ∧ rarefactionStateV (-ε) x τ ≤ vMinus := by
  have h1vm : 0 < 1 + vMinus := by linarith
  have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ) := by
    intro hv2
    by_cases hlt1 : τ < case5Tau1 vPlus ε
    · exact (not_le_of_gt (hlt1.trans (case5Tau1_lt_case5Tau2 hvMinus hv2.1 hε))) hv2.2
    · simp only [case5Curve0, case5Curve1, hlt1, hv2, ↓reduceIte] at hx0 hx1
      exact (not_lt_of_ge hx0) hx1
  simp only [case5Curve0, hnot2, ↓reduceIte] at hx0
  have hτ_pos : 0 < τ := by
    by_contra hle; have hτ0 : τ = 0 := le_antisymm (not_lt.mp hle) hτ
    subst hτ0
    simp only [charCurve1_zero, case5Curve1, case5Tau1_pos hvPlus hε, ↓reduceIte, add_zero]
      at hx0 hx1
    linarith
  have hx_lo : τ / (1 + vMinus) ^ 2 ≤ x - -ε := by rw [charCurve1_def] at hx0; linarith
  have hx_pos : 0 < x - -ε := (div_pos hτ_pos (sq_pos_of_pos h1vm)).trans_le hx_lo
  have hhi : Real.sqrt (τ / (x - -ε)) ≤ 1 + vMinus := by
    rw [← Real.sqrt_sq h1vm.le]; refine Real.sqrt_le_sqrt ((div_le_iff₀ hx_pos).mpr ?_)
    linarith [(div_le_iff₀ (sq_pos_of_pos h1vm)).mp hx_lo]
  have hlo : 1 ≤ Real.sqrt (τ / (x - -ε)) := by
    by_cases hlt1 : τ < case5Tau1 vPlus ε
    · simp only [case5Curve1, hlt1, ↓reduceIte] at hx1
      rw [Real.le_sqrt zero_le_one (div_nonneg hτ hx_pos.le), one_pow, le_div_iff₀ hx_pos]
      linarith
    · simp only [case5Curve1, hlt1, hnot2, ↓reduceIte] at hx1
      have hV_nn := rarefactionStateV_case5ShockPenetrationX_nonneg hvPlus hε (not_lt.mp hlt1)
      have h1V : 1 ≤ Real.sqrt (τ / (case5ShockPenetrationX vPlus ε τ - -ε)) := by
        linarith [one_add_rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε τ) τ]
      exact h1V.trans (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left hτ hx_pos (by linarith)))
  rw [rarefactionStateV_def]; exact ⟨by linarith, by linarith⟩

theorem case5SolV_nonneg (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 < vPlus) (ε x t : ℝ) : 0 ≤ case5SolV σ vMinus vPlus ε x t := by
  have hh := dampingFactor_nonneg σ t
  by_cases hε : 0 < ε
  · simp only [case5SolV, hε, ↓reduceIte]
    rcases hvMinus.eq_or_lt with rfl | hvm
    · simp only [↓reduceIte]; split_ifs <;> positivity
    · simp only [hvm.ne', ↓reduceIte]
      by_cases hx0 : x < case5Curve0 vMinus vPlus ε (max (rescaledTime σ t) 0)
      · simp only [hx0, ↓reduceIte]; positivity
      · by_cases hx1 : x < case5Curve1 vMinus vPlus ε (max (rescaledTime σ t) 0)
        · simp only [hx0, hx1, ↓reduceIte]; exact mul_nonneg hh
            (rarefactionStateV_case5_sector_bounds hvm hvPlus hε (le_max_right _ _)
              (not_lt.mp hx0) hx1).1
        · simp only [hx0, hx1, ↓reduceIte]; split_ifs <;> positivity
  · simp [case5SolV, hε]

theorem abs_case5SolV_le (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 < vPlus) (ε x t : ℝ) :
    |case5SolV σ vMinus vPlus ε x t| ≤ dampingFactor σ t * max vMinus vPlus := by
  rw [abs_of_nonneg (case5SolV_nonneg σ hvMinus hvPlus ε x t)]
  have hh := dampingFactor_nonneg σ t
  by_cases hε : 0 < ε
  · simp only [case5SolV, hε, ↓reduceIte]
    rcases hvMinus.eq_or_lt with rfl | hvm
    · simp only [↓reduceIte]; split_ifs
      · exact mul_nonneg hh (hvPlus.le.trans (le_max_right _ _))
      · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh
    · simp only [hvm.ne', ↓reduceIte]
      by_cases hx0 : x < case5Curve0 vMinus vPlus ε (max (rescaledTime σ t) 0)
      · simp only [hx0, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh
      · by_cases hx1 : x < case5Curve1 vMinus vPlus ε (max (rescaledTime σ t) 0)
        · simp only [hx0, hx1, ↓reduceIte]; exact mul_le_mul_of_nonneg_left
            ((rarefactionStateV_case5_sector_bounds hvm hvPlus hε (le_max_right _ _)
              (not_lt.mp hx0) hx1).2.trans (le_max_left _ _)) hh
        · simp only [hx0, hx1, ↓reduceIte]; split_ifs
          · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh
          · exact mul_nonneg hh (hvPlus.le.trans (le_max_right _ _))
          · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh
  · simp only [case5SolV, hε, ↓reduceIte]; exact mul_nonneg hh (hvMinus.trans (le_max_left _ _))

theorem abs_case5SolWReg_le (σ : ℝ → ℝ) {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε x t : ℝ) :
    |case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t| ≤
      dampingFactor σ t * max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMinus / vMinus|)) := by
  let B := max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMinus / vMinus|))
  have hh := dampingFactor_nonneg σ t
  have hB0 : 0 ≤ B := (abs_nonneg wMinus).trans (le_max_left _ _)
  have hmul {c : ℝ} (hc : |c| ≤ B) : |dampingFactor σ t * c| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hc hh
  have hw1 := hmul (le_max_left _ _)
  have hw2 := hmul ((le_max_left _ _).trans (le_max_right _ _))
  have hw3 := hmul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hw4 := hmul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  by_cases hε : 0 < ε
  · simp only [case5SolWReg, hε, ↓reduceIte]
    rcases hvMinus.eq_or_lt with rfl | hvm
    · simp only [↓reduceIte]; split_ifs <;> assumption
    · simp only [hvm.ne', ↓reduceIte]
      by_cases hx0 : x < case5Curve0 vMinus vPlus ε (max (rescaledTime σ t) 0)
      · simp only [hx0, ↓reduceIte]; exact hw1
      · by_cases hx1 : x < case5Curve1 vMinus vPlus ε (max (rescaledTime σ t) 0)
        · simp only [hx0, hx1, ↓reduceIte]
          have hbds := rarefactionStateV_case5_sector_bounds hvm hvPlus hε (le_max_right _ _)
            (not_lt.mp hx0) hx1
          have hrat : rarefactionStateV (-ε) x (max (rescaledTime σ t) 0) / vMinus ≤ 1 :=
            (div_le_one hvm).mpr hbds.2
          have hle_w : |wMinus / vMinus * rarefactionStateV (-ε) x (max (rescaledTime σ t) 0)| ≤
              |wMinus| := by
            rw [show wMinus / vMinus * rarefactionStateV (-ε) x (max (rescaledTime σ t) 0) =
              wMinus * (rarefactionStateV (-ε) x (max (rescaledTime σ t) 0) / vMinus) by ring,
              abs_mul, abs_of_nonneg (div_nonneg hbds.1 hvm.le)]
            exact mul_le_of_le_one_right (abs_nonneg _) hrat
          exact hmul (hle_w.trans (le_max_left _ _))
        · simp only [hx0, hx1, ↓reduceIte]; split_ifs <;> assumption
  · simp only [case5SolWReg, hε, ↓reduceIte, abs_zero]; exact mul_nonneg hh hB0

private lemma measurable_rarefaction_max {σ : ℝ → ℝ} (hσ : Continuous σ) (x₀ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ rarefactionStateV x₀ p.1 (max (rescaledTime σ p.2) 0)) := by
  have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
    ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
      measurable_const
  have heq : (fun p : ℝ × ℝ ↦ rarefactionStateV x₀ p.1 (max (rescaledTime σ p.2) 0)) =
      fun p ↦ Real.sqrt (max (rescaledTime σ p.2) 0 / (p.1 - x₀)) - 1 :=
    funext fun p ↦ rarefactionStateV_def _ _ _
  rw [heq]; exact (Real.continuous_sqrt.measurable.comp
    (mτ.div (measurable_fst.sub_const x₀))).sub_const 1

theorem isLocallyBoundedOnHalfPlane_case5SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case5SolV σ vMinus vPlus ε) := by
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case5SolV σ vMinus vPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc2 := (continuous_contactCurve2_tau ε vPlus).measurable.comp mτ
      rcases hvMinus.eq_or_lt with rfl | hvm
      · simp only [case5SolV, hε, ↓reduceIte]
        exact Measurable.ite (measurableSet_lt measurable_fst mc2) measurable_const
          (mh.mul_const vPlus)
      · simp only [case5SolV, hε, hvm.ne', ↓reduceIte]
        exact Measurable.ite (measurableSet_lt measurable_fst
            ((continuous_case5Curve0 vMinus vPlus ε).measurable.comp mτ)) (mh.mul_const vMinus)
          (Measurable.ite (measurableSet_lt measurable_fst
              ((continuous_case5Curve1 hvm hvPlus hε).measurable.comp mτ))
            (mh.mul (measurable_rarefaction_max hσ (-ε)))
            (Measurable.ite (measurableSet_lt measurable_fst
                ((continuous_case5Curve2 hvPlus ε).measurable.comp mτ)) (mh.mul_const vPlus)
              (Measurable.ite (measurableSet_lt measurable_fst mc2) measurable_const
                (mh.mul_const vPlus))))
    · simp only [case5SolV, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      (hvMinus.trans (le_max_left vMinus vPlus)) R hT
    exact ⟨M, hM0, fun x hx t ht ↦ (abs_case5SolV_le σ hvMinus hvPlus ε x t).trans (hM x hx t ht)⟩

theorem isLocallyBoundedOnHalfPlane_case5SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε) := by
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc2 := (continuous_contactCurve2_tau ε vPlus).measurable.comp mτ
      rcases hvMinus.eq_or_lt with rfl | hvm
      · simp only [case5SolWReg, hε, ↓reduceIte]
        exact Measurable.ite (measurableSet_lt measurable_fst ((measurable_const.add mτ).min mc2))
          (mh.mul_const wMinus)
          (Measurable.ite (measurableSet_lt measurable_fst mc2) (mh.mul_const wMid)
            (mh.mul_const wPlus))
      · simp only [case5SolWReg, hε, hvm.ne', ↓reduceIte]
        exact Measurable.ite (measurableSet_lt measurable_fst
            ((continuous_case5Curve0 vMinus vPlus ε).measurable.comp mτ)) (mh.mul_const wMinus)
          (Measurable.ite (measurableSet_lt measurable_fst
              ((continuous_case5Curve1 hvm hvPlus hε).measurable.comp mτ))
            (mh.mul ((measurable_rarefaction_max hσ (-ε)).const_mul (wMinus / vMinus)))
            (Measurable.ite (measurableSet_lt measurable_fst
                ((continuous_case5Curve2 hvPlus ε).measurable.comp mτ))
              (mh.mul_const (vPlus * wMinus / vMinus))
              (Measurable.ite (measurableSet_lt measurable_fst mc2) (mh.mul_const wMid)
                (mh.mul_const wPlus))))
    · simp only [case5SolWReg, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMinus / vMinus|)))) R hT
    exact ⟨M, hM0, fun x hx t ht ↦
      (abs_case5SolWReg_le σ wMinus wMid wPlus hvMinus hvPlus ε x t).trans (hM x hx t ht)⟩

theorem continuous_case5DeltaCurve {σ : ℝ → ℝ} (hσ : Continuous σ) (vPlus ε : ℝ) :
    Continuous (case5DeltaCurve σ vPlus ε) := by
  by_cases hε : 0 < ε
  · have hfn : case5DeltaCurve σ vPlus ε =
        fun t ↦ contactCurve2 ε vPlus (max (rescaledTime σ t) 0) :=
      funext fun t ↦ by simp [case5DeltaCurve, hε]
    rw [hfn]; exact (continuous_contactCurve2_tau ε vPlus).comp
      ((continuous_rescaledTime hσ).max continuous_const)
  · have hfn : case5DeltaCurve σ vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp [case5DeltaCurve, hε]
    rw [hfn]; exact continuous_const

theorem continuous_case5DeltaWeight {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus wMid : ℝ) {vPlus : ℝ} (hvPlus : 0 < vPlus) (ε : ℝ) :
    Continuous (case5DeltaWeight σ vMinus wMinus wMid vPlus ε) := by
  by_cases hε : 0 < ε
  · let h := dampingFactor σ; let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
    have hh : Continuous h := continuous_dampingFactor hσ
    have hτ : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
    let post : ℝ → ℝ := fun t ↦
      if vMinus = 0 then
        2 * ε * wMid * h t + h t * (wMinus * vPlus / (1 + vPlus)) * (τ t - case5Tau1 vPlus ε)
      else 2 * ε * wMid * h t
    have hpost : Continuous post := by
      by_cases hvm : vMinus = 0
      · have hfn : post = fun t ↦ 2 * ε * wMid * h t +
            h t * (wMinus * vPlus / (1 + vPlus)) * (τ t - case5Tau1 vPlus ε) :=
          funext fun t ↦ by simp [post, hvm]
        rw [hfn]; exact (continuous_const.mul hh).add
          ((hh.mul continuous_const).mul (hτ.sub continuous_const))
      · have hfn : post = fun t ↦ 2 * ε * wMid * h t := funext fun t ↦ by simp [post, hvm]
        rw [hfn]; exact continuous_const.mul hh
    let posPart : ℝ → ℝ := fun t ↦
      if case5Tau1 vPlus ε ≤ τ t then post t else h t * (wMid * vPlus / (1 + vPlus)) * τ t
    have hposPart : Continuous posPart := by
      refine Continuous.if_le hpost ((hh.mul continuous_const).mul hτ) continuous_const hτ ?_
      intro t ht_eq; dsimp only [post]
      rw [← ht_eq, sub_self, mul_zero, add_zero, ite_self, case5Tau1_def]
      have h1vp : 1 + vPlus ≠ 0 := by linarith
      field_simp [hvPlus.ne', h1vp]
    have hfn : case5DeltaWeight σ vMinus wMinus wMid vPlus ε =
        fun t ↦ if 0 ≤ t then posPart t else 0 := by
      ext t; dsimp only [case5DeltaWeight, posPart, post, h, τ]
      by_cases ht : 0 ≤ t
      · simp only [hε, ht, and_self, ↓reduceIte]
        by_cases hlt : max (rescaledTime σ t) 0 < case5Tau1 vPlus ε
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
      · simp [hε, ht]
    rw [hfn]; refine Continuous.if_le hposPart continuous_const continuous_const continuous_id ?_
    rintro t rfl; have hτ0 : τ 0 = 0 := by simp [τ]
    simp [posPart, hτ0, not_le_of_gt (case5Tau1_pos hvPlus hε)]
  · have hfn : case5DeltaWeight σ vMinus wMinus wMid vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp [case5DeltaWeight, hε]
    rw [hfn]; exact continuous_const

theorem isLocallyBoundedCurveWeight_case5Delta {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus wMid : ℝ) {vPlus : ℝ} (hvPlus : 0 < vPlus) (ε : ℝ) :
    IsLocallyBoundedCurveWeight (Set.Ici 0) (case5DeltaCurve σ vPlus ε)
      (case5DeltaWeight σ vMinus wMinus wMid vPlus ε) := by
  refine ⟨measurableSet_Ici, Subset.rfl, (continuous_case5DeltaCurve hσ vPlus ε).measurable,
    (continuous_case5DeltaWeight hσ vMinus wMinus wMid hvPlus ε).measurable, fun T _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_case5DeltaWeight hσ vMinus wMinus wMid hvPlus ε).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hle : |case5DeltaWeight σ vMinus wMinus wMid vPlus ε t| ≤ C := by
    simpa [Real.norm_eq_abs] using hC t ht.2
  exact hle.trans (le_max_left C 0)

/-- Locally finite signed Radon measure associated with `case5SolV` (total in `ε : ℝ`). -/
noncomputable def case5SolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case5SolV σ vMinus vPlus ε)
    (isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε)

theorem case5SolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    case5SolVMeasure hσ hvMinus hvPlus ε =
      radonOfSpacetimeFun (case5SolV σ vMinus vPlus ε)
        (isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε) := by
  unfold case5SolVMeasure; rfl

/-- Locally finite signed Radon measure associated with the second component `w` in Case 5,
combining `case5SolWReg` and the weighted Dirac curve mass `case5DeltaWeight` along
`case5DeltaCurve` (total in `ε : ℝ`). -/
noncomputable def case5SolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ}
    (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε)
      (isLocallyBoundedOnHalfPlane_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus ε) +
    radonOfSpacetimeCurve (Set.Ici 0) (case5DeltaCurve σ vPlus ε)
      (case5DeltaWeight σ vMinus wMinus wMid vPlus ε)
      (isLocallyBoundedCurveWeight_case5Delta hσ vMinus wMinus wMid hvPlus ε)

theorem case5SolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ}
    (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (ε : ℝ) :
    case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε =
      radonOfSpacetimeFun (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε)
          (isLocallyBoundedOnHalfPlane_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus ε) +
        radonOfSpacetimeCurve (Set.Ici 0) (case5DeltaCurve σ vPlus ε)
          (case5DeltaWeight σ vMinus wMinus wMid vPlus ε)
          (isLocallyBoundedCurveWeight_case5Delta hσ vMinus wMinus wMid hvPlus ε) := by
  unfold case5SolWMeasure; rfl


theorem case5Curve0_def (vMinus vPlus ε τ : ℝ) :
    case5Curve0 vMinus vPlus ε τ =
      if vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ then
        case5PostShock2X vMinus vPlus ε τ
      else charCurve1 (-ε) vMinus τ := by
  unfold case5Curve0; rfl

theorem case5Curve1_def (vMinus vPlus ε τ : ℝ) :
    case5Curve1 vMinus vPlus ε τ =
      if τ < case5Tau1 vPlus ε then -ε + τ
      else if vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ then
        case5PostShock2X vMinus vPlus ε τ
      else case5ShockPenetrationX vPlus ε τ := by
  unfold case5Curve1; rfl

theorem case5Curve2_def (vPlus ε τ : ℝ) :
    case5Curve2 vPlus ε τ =
      if τ < case5Tau1 vPlus ε then -ε + τ else contactCurve2 ε vPlus τ := by
  unfold case5Curve2; rfl

theorem case5SolV_def (σ : ℝ → ℝ) (vMinus vPlus ε x t : ℝ) :
    case5SolV σ vMinus vPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if vMinus = 0 then
          if x < contactCurve2 ε vPlus τ then 0 else h * vPlus
        else
          if x < case5Curve0 vMinus vPlus ε τ then h * vMinus
          else if x < case5Curve1 vMinus vPlus ε τ then h * rarefactionStateV (-ε) x τ
          else if x < case5Curve2 vPlus ε τ then h * vPlus
          else if x < contactCurve2 ε vPlus τ then 0
          else h * vPlus
      else 0 := by
  unfold case5SolV; rfl

theorem case5SolWReg_def (σ : ℝ → ℝ) (vMinus wMinus wMid vPlus wPlus ε x t : ℝ) :
    case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if vMinus = 0 then
          if x < min (-ε + τ) (contactCurve2 ε vPlus τ) then h * wMinus
          else if x < contactCurve2 ε vPlus τ then h * wMid
          else h * wPlus
        else
          if x < case5Curve0 vMinus vPlus ε τ then h * wMinus
          else if x < case5Curve1 vMinus vPlus ε τ then
            h * (wMinus / vMinus * rarefactionStateV (-ε) x τ)
          else if x < case5Curve2 vPlus ε τ then h * (vPlus * wMinus / vMinus)
          else if x < contactCurve2 ε vPlus τ then h * wMid
          else h * wPlus
      else 0 := by
  unfold case5SolWReg; rfl

end Papers.arxiv_2607_29029
