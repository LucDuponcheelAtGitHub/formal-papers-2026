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

public import Papers.arxiv_2607_29029.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Classical Shock Interaction Kinematics (`0 < vMinus`, `0 < vMid`, `vMid < vPlus`)

Develops the complete wave-interaction geometry, collision coordinates, curved rarefaction-shock
penetration trajectories, exact state-time ODEs, wave-ordering inequalities, and asymptotic ray
limits for the perturbed Riemann problem of the nonautonomous Langmuir chromatography system across
all classical regimes where `0 < vMinus`, `0 < vMid`, and `vMid < vPlus` (`0 < ε`), under standard
Lean axioms.

The regime `0 < vMinus`, `0 < vMid`, `vMid < vPlus` encompasses:
- **Case 1** (`0 < vMinus < vMid < vPlus`): collision of $J_2^{(\ast 1)}$ with $S_1^{(\sim)}$ at
  $(x_{\ast 1}, t_{\ast 1})$ producing $S_1^{(\ast 1)} + J_2^{(\ast 3)}$ parallel to
  $J_2^{(\ast 2)}$, followed by overtaking of $S_1^{(\ast 1)}$ by $S_1^{(-)}$ at
  $(x_{\ast 2}, t_{\ast 2})$ producing $S_1^{(\ast 3)}$, together with the equality boundary
  `0 < vMinus = vMid < vPlus` where `case1Shock3X` reduces identically to `shockCurve1`.
- **Case 2** (`0 < vMid < vMinus` and `vMid < vPlus`): collision of $J_2^{(\ast 1)}$ with
  $S_1^{(\sim)}$ at $(x_{\ast 1}, t_{\ast 1})$, collision of the rarefaction head of $R_1^{(-)}$
  with $S_1^{(\ast 1)}$ at $(x_{\ast 2}, t_{\ast 2})$, closed-form curved shock penetration of
  $R_1^{(-)}$, full overtaking at $(x_{\ast 3}, t_{\ast 3})$ in **Subcase 2.1**
  (`vMinus < vPlus`), and infinite-time asymptotic penetration in **Subcase 2.2**
  (`vPlus ≤ vMinus`).

## Main declarations

* `Papers.arxiv_2607_29029.intermW1`, `Papers.arxiv_2607_29029.intermW2`,
  `Papers.arxiv_2607_29029.intermW3`: rescaled intermediate `W`-states across classical wave
  interactions.
* `Papers.arxiv_2607_29029.shockRightTau1`, `Papers.arxiv_2607_29029.shockRightX1`,
  `Papers.arxiv_2607_29029.j2Star3Curve`: first interaction coordinates and emerging contact
  curve $J_2^{(\ast 3)}$ parallel to $J_2^{(\ast 2)}$.
* `Papers.arxiv_2607_29029.case1Tau2`, `Papers.arxiv_2607_29029.case1X2`,
  `Papers.arxiv_2607_29029.case1Shock3X`: second interaction coordinates and final shock curve
  $S_1^{(\ast 3)}$ for `vMinus ≤ vMid < vPlus`.
* `Papers.arxiv_2607_29029.case2Tau2`, `Papers.arxiv_2607_29029.case2X2`,
  `Papers.arxiv_2607_29029.case2PenetrationX`, `Papers.arxiv_2607_29029.case2Tau3`,
  `Papers.arxiv_2607_29029.case2X3`, `Papers.arxiv_2607_29029.case2Shock3X`: rarefaction-shock
  penetration trajectory, exact ODE and algebraic state-time law, Subcase 2.1 exit shock, and
  Subcase 2.2 asymptotic ray limits.

## Source correspondence

* Section 3 (Case 1) and Case 1 post-interaction solution (`main.tex`, line 367) — Case 1
  (`0 < vMinus < vMid < vPlus`) and boundary `0 < vMinus = vMid < vPlus`.
* Eq. (12), Eq. (19) —
  Case 2 (`0 < vMid < vMinus`, `vMid < vPlus`), curved shock penetration ODE, Subcase 2.1, and
  Subcase 2.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Intermediate States, First Interaction, and Case 1 Kinematics -/

/-- Rescaled intermediate second component `W_{*1} = vMid * wMinus / vMinus`. -/
def intermW1 (vMinus wMinus vMid : ℝ) : ℝ := vMid * wMinus / vMinus

/-- Rescaled intermediate second component `W_{*2} = vPlus * wMid / vMid`. -/
def intermW2 (vMid wMid vPlus : ℝ) : ℝ := vPlus * wMid / vMid

/-- Rescaled intermediate second component `W_{*3} = vPlus * wMinus / vMinus`. -/
def intermW3 (vMinus wMinus vPlus : ℝ) : ℝ := vPlus * wMinus / vMinus

/-- Explicit formula for `intermW1`. -/
theorem intermW1_def (vMinus wMinus vMid : ℝ) :
    intermW1 vMinus wMinus vMid = vMid * wMinus / vMinus := by rfl

/-- Explicit formula for `intermW2`. -/
theorem intermW2_def (vMid wMid vPlus : ℝ) :
    intermW2 vMid wMid vPlus = vPlus * wMid / vMid := by rfl

/-- Explicit formula for `intermW3`. -/
theorem intermW3_def (vMinus wMinus vPlus : ℝ) :
    intermW3 vMinus wMinus vPlus = vPlus * wMinus / vMinus := by rfl

/-- Consistency relation `vPlus * W_{*1} / vMid = W_{*3}` for `vMid ≠ 0`. -/
theorem intermW3_eq_mul_intermW1_div {vMid : ℝ} (hvMid : vMid ≠ 0) (vMinus wMinus vPlus : ℝ) :
    vPlus * intermW1 vMinus wMinus vMid / vMid = intermW3 vMinus wMinus vPlus := by
  rw [intermW1_def, intermW3_def]; field_simp [hvMid]

/-- Non-strict ordering `shockCurve1 x₀ v₁ v₂ τ ≤ contactCurve2 x₀ v₂ τ` for `0 ≤ v₁`, `-1 < v₂`,
and `0 ≤ τ`. -/
theorem shockCurve1_le_contactCurve2_right {x₀ v₁ v₂ τ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : -1 < v₂)
    (hτ : 0 ≤ τ) : shockCurve1 x₀ v₁ v₂ τ ≤ contactCurve2 x₀ v₂ τ := by
  rw [shockCurve1_def, contactCurve2_def]
  have h1 : 1 ≤ 1 + v₁ := by linarith
  have h2 : 0 < 1 + v₂ := by linarith
  have hdiv : τ / ((1 + v₁) * (1 + v₂)) ≤ τ / (1 + v₂) :=
    div_le_div_of_nonneg_left hτ h2 (by nlinarith)
  linarith

/-- Rescaled time `τ_{*1} = 2 * ε * (1 + vMid) * (1 + vPlus) / vPlus` of the first interaction
between the left 2-contact discontinuity `J₂^(*1)` and the right 1-shock `S₁^(~)`. -/
def shockRightTau1 (vMid vPlus ε : ℝ) : ℝ :=
  2 * ε * (1 + vMid) * (1 + vPlus) / vPlus

/-- Spatial coordinate `x_{*1} = ε * (2 + vPlus) / vPlus` of the first interaction. -/
def shockRightX1 (vPlus ε : ℝ) : ℝ :=
  ε * (2 + vPlus) / vPlus

/-- Trajectory in rescaled time `τ` of the 2-contact discontinuity `J₂^(*3)` emerging from
`(x_{*1}, τ_{*1})` with speed `1 / ((1 + vPlus) * h(t))`. -/
def j2Star3Curve (vMid vPlus ε τ : ℝ) : ℝ :=
  shockRightX1 vPlus ε + (τ - shockRightTau1 vMid vPlus ε) / (1 + vPlus)

/-- Explicit formula for `shockRightTau1`. -/
theorem shockRightTau1_def (vMid vPlus ε : ℝ) :
    shockRightTau1 vMid vPlus ε = 2 * ε * (1 + vMid) * (1 + vPlus) / vPlus := by rfl

/-- Explicit formula for `shockRightX1`. -/
theorem shockRightX1_def (vPlus ε : ℝ) :
    shockRightX1 vPlus ε = ε * (2 + vPlus) / vPlus := by rfl

/-- Explicit formula for `j2Star3Curve`. -/
theorem j2Star3Curve_def (vMid vPlus ε τ : ℝ) :
    j2Star3Curve vMid vPlus ε τ =
      shockRightX1 vPlus ε + (τ - shockRightTau1 vMid vPlus ε) / (1 + vPlus) := by rfl

/-- Positivity of the first rescaled interaction time `τ_{*1}` for `0 ≤ vMid`, `0 < vPlus`,
and `0 < ε`. -/
theorem shockRightTau1_pos {vMid vPlus ε : ℝ} (hvMid : 0 ≤ vMid) (hvPlus : 0 < vPlus)
    (hε : 0 < ε) : 0 < shockRightTau1 vMid vPlus ε := by
  rw [shockRightTau1_def]; positivity

/-- Relative speed identity `σ₂^(*1) - s₁^(~) = vPlus / ((1 + vMid) * (1 + vPlus) * h)`. -/
theorem charSpeed2_sub_shockSpeed_right_eq {h vMid vPlus : ℝ} (hh : h ≠ 0)
    (hvMid : -1 < vMid) (hvPlus : -1 < vPlus) :
    charSpeed2 h vMid - 1 / ((1 + vMid) * (1 + vPlus) * h) =
      vPlus / ((1 + vMid) * (1 + vPlus) * h) := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  rw [charSpeed2_def]; field_simp [hh, h1m, h1p]; ring

/-- Strict positivity of `σ₂^(*1) - s₁^(~)` driving the collision of `J₂^(*1)` with `S₁^(~)`. -/
theorem charSpeed2_sub_shockSpeed_right_pos {h vMid vPlus : ℝ} (hh : 0 < h)
    (hvMid : -1 < vMid) (hvPlus : 0 < vPlus) :
    0 < charSpeed2 h vMid - 1 / ((1 + vMid) * (1 + vPlus) * h) := by
  rw [charSpeed2_sub_shockSpeed_right_eq hh.ne' hvMid (by linarith)]
  exact div_pos hvPlus (mul_pos (mul_pos (by linarith) (by linarith)) hh)

/-- The left 2-contact curve `J₂^(*1)` passes through `x_{*1}` at `τ = τ_{*1}`. -/
theorem contactCurve2_at_shockRightTau1 {vMid vPlus : ℝ} (ε : ℝ) (hvMid : -1 < vMid)
    (hvPlus : 0 < vPlus) :
    contactCurve2 (-ε) vMid (shockRightTau1 vMid vPlus ε) = shockRightX1 vPlus ε := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [contactCurve2_def, shockRightTau1_def, shockRightX1_def]
  field_simp [h1m, hvp]; ring

/-- The right 1-shock curve `S₁^(~)` passes through `x_{*1}` at `τ = τ_{*1}`. -/
theorem shockCurve1_at_shockRightTau1 {vMid vPlus : ℝ} (ε : ℝ) (hvMid : -1 < vMid)
    (hvPlus : 0 < vPlus) :
    shockCurve1 ε vMid vPlus (shockRightTau1 vMid vPlus ε) = shockRightX1 vPlus ε := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [shockCurve1_def, shockRightTau1_def, shockRightX1_def]
  field_simp [h1m, h1p, hvp]; ring

/-- Ordering `contactCurve2 (-ε) vMid τ < shockCurve1 ε vMid vPlus τ` holds iff `τ < τ_{*1}`. -/
theorem contactCurve2_lt_shockCurve1_iff {vMid vPlus ε τ : ℝ} (hvMid : -1 < vMid)
    (hvPlus : 0 < vPlus) :
    contactCurve2 (-ε) vMid τ < shockCurve1 ε vMid vPlus τ ↔
      τ < shockRightTau1 vMid vPlus ε := by
  have h1m : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hprod : 0 < (1 + vMid) * (1 + vPlus) := mul_pos h1m h1p
  rw [contactCurve2_def, shockCurve1_def, shockRightTau1_def]
  constructor <;> intro h
  · rw [lt_div_iff₀ hvPlus]
    have hmul := mul_lt_mul_of_pos_right h hprod
    have hsim1 : (-ε + τ / (1 + vMid)) * ((1 + vMid) * (1 + vPlus)) =
        -ε * (1 + vMid) * (1 + vPlus) + τ * (1 + vPlus) := by field_simp [h1m.ne']
    have hsim2 : (ε + τ / ((1 + vMid) * (1 + vPlus))) * ((1 + vMid) * (1 + vPlus)) =
        ε * (1 + vMid) * (1 + vPlus) + τ := by field_simp [hprod.ne']
    linarith
  · rw [lt_div_iff₀ hvPlus] at h
    have hdiff : ((-ε + τ / (1 + vMid)) - (ε + τ / ((1 + vMid) * (1 + vPlus)))) *
        ((1 + vMid) * (1 + vPlus)) = τ * vPlus - 2 * ε * (1 + vMid) * (1 + vPlus) := by
      field_simp [h1m.ne', hprod.ne']; ring
    have hneg : ((-ε + τ / (1 + vMid)) - (ε + τ / ((1 + vMid) * (1 + vPlus)))) *
        ((1 + vMid) * (1 + vPlus)) < 0 := by linarith
    have hsub := neg_of_mul_neg_left hneg hprod.le
    linarith

/-- Whenever `rescaledTime σ` diverges to `+∞`, there is a unique physical interaction time
`t_{*1} > 0` satisfying `rescaledTime σ t_{*1} = shockRightTau1 vMid vPlus ε`. -/
theorem existsUnique_pos_shockRightTime1 {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vMid vPlus ε : ℝ}
    (hvMid : 0 ≤ vMid) (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    ∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime σ t₁ = shockRightTau1 vMid vPlus ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ (shockRightTau1_pos hvMid hvPlus hε)

/-- The post-interaction 1-shock `S₁^(*1)` from `(x_{*1}, τ_{*1})` has the same slope as `S₁^(~)`
and therefore coincides identically with `shockCurve1 ε vMid vPlus τ`. -/
theorem s1Star1_eq_shockCurve1 {vMid vPlus : ℝ} (ε τ : ℝ) (hvMid : -1 < vMid)
    (hvPlus : 0 < vPlus) :
    shockRightX1 vPlus ε + (τ - shockRightTau1 vMid vPlus ε) / ((1 + vPlus) * (1 + vMid)) =
      shockCurve1 ε vMid vPlus τ := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [shockRightX1_def, shockRightTau1_def, shockCurve1_def]
  field_simp [h1m, h1p, hvp]; ring

/-- Value of `j2Star3Curve` at the first interaction time `τ_{*1}`. -/
@[simp] theorem j2Star3Curve_at_tau1 (vMid vPlus ε : ℝ) :
    j2Star3Curve vMid vPlus ε (shockRightTau1 vMid vPlus ε) = shockRightX1 vPlus ε := by
  simp [j2Star3Curve_def]

/-- Physical-time ODE `dx/dt = charSpeed2 (dampingFactor σ t) vPlus` for `J₂^(*3)`, matching the
propagation speed of `J₂^(*2)`. -/
theorem hasDerivAt_j2Star3Curve_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ j2Star3Curve vMid vPlus ε (rescaledTime σ s))
      (charSpeed2 (dampingFactor σ t) vPlus) t := by
  have hd := (((hasDerivAt_rescaledTime hσ t).sub_const
    (shockRightTau1 vMid vPlus ε)).div_const (1 + vPlus)).const_add (shockRightX1 vPlus ε)
  exact hd.congr_deriv (by rw [charSpeed2_def, inv_eq_one_div, div_div, mul_comm])

/-- Exact affine perturbation shift `j2Star3Curve vMid vPlus ε τ = contactCurve2 0 vPlus τ +
ε * (vPlus - 2 * vMid) / vPlus` for `0 < vPlus`. -/
theorem j2Star3Curve_eq_contactCurve2_zero_add {vPlus : ℝ} (vMid ε τ : ℝ) (hvPlus : 0 < vPlus) :
    j2Star3Curve vMid vPlus ε τ =
      contactCurve2 0 vPlus τ + ε * (vPlus - 2 * vMid) / vPlus := by
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [j2Star3Curve_def, shockRightX1_def, shockRightTau1_def, contactCurve2_def]
  field_simp [h1p, hvp]; ring

/-- Parallel constant spatial separation `contactCurve2 ε vPlus τ - j2Star3Curve vMid vPlus ε τ =
2 * ε * vMid / vPlus` between `J₂^(*2)` and `J₂^(*3)` for all `τ : ℝ`. -/
theorem contactCurve2_sub_j2Star3Curve {vPlus : ℝ} (vMid ε τ : ℝ) (hvPlus : 0 < vPlus) :
    contactCurve2 ε vPlus τ - j2Star3Curve vMid vPlus ε τ = 2 * ε * vMid / vPlus := by
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [contactCurve2_def, j2Star3Curve_def, shockRightX1_def, shockRightTau1_def]
  field_simp [h1p, hvp]; ring

/-- Strict separation `j2Star3Curve vMid vPlus ε τ < contactCurve2 ε vPlus τ` for `0 < vMid`,
`0 < vPlus`, and `0 < ε`. -/
theorem j2Star3Curve_lt_contactCurve2 {vMid vPlus ε : ℝ} (τ : ℝ) (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    j2Star3Curve vMid vPlus ε τ < contactCurve2 ε vPlus τ := by
  have hsub := contactCurve2_sub_j2Star3Curve vMid ε τ hvPlus
  have hpos : 0 < 2 * ε * vMid / vPlus := by positivity
  linarith

/-- Strict separation `shockCurve1 ε vMid vPlus τ < j2Star3Curve vMid vPlus ε τ` for
`τ > τ_{*1}`. -/
theorem shockCurve1_lt_j2Star3Curve {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hτ : shockRightTau1 vMid vPlus ε < τ) :
    shockCurve1 ε vMid vPlus τ < j2Star3Curve vMid vPlus ε τ := by
  rw [← s1Star1_eq_shockCurve1 ε τ (by linarith) hvPlus, j2Star3Curve_def]
  simp only [add_lt_add_iff_left]
  exact div_lt_div_of_pos_left (sub_pos.mpr hτ) (by linarith) (by nlinarith)

/-- Non-strict separation `shockCurve1 ε vMid vPlus τ ≤ j2Star3Curve vMid vPlus ε τ` for
`τ ≥ τ_{*1}`. -/
theorem shockCurve1_le_j2Star3Curve {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hτ : shockRightTau1 vMid vPlus ε ≤ τ) :
    shockCurve1 ε vMid vPlus τ ≤ j2Star3Curve vMid vPlus ε τ := by
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · rw [shockCurve1_at_shockRightTau1 ε (by linarith) hvPlus, j2Star3Curve_at_tau1]
  · exact (shockCurve1_lt_j2Star3Curve hvMid hvPlus hlt).le

/-! #### Case 1 second interaction (`0 < vMinus < vMid < vPlus`) and `vMinus = vMid` boundary -/

/-- Rescaled time `τ_{*2} = 2 * ε * (1 + vMid) * (1 + vMinus) * (1 + vPlus) / (vPlus - vMinus)`
where `S₁^(-)` overtakes `S₁^(*1)` in Case 1. -/
def case1Tau2 (vMinus vMid vPlus ε : ℝ) : ℝ :=
  2 * ε * (1 + vMid) * (1 + vMinus) * (1 + vPlus) / (vPlus - vMinus)

/-- Spatial coordinate `x_{*2}` of the second interaction in Case 1. -/
def case1X2 (vMinus vMid vPlus ε : ℝ) : ℝ :=
  -ε + case1Tau2 vMinus vMid vPlus ε / ((1 + vMid) * (1 + vMinus))

/-- Trajectory in rescaled time `τ` of the final 1-shock `S₁^(*3)` for `τ ≥ τ_{*2}` in Case 1. -/
def case1Shock3X (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  case1X2 vMinus vMid vPlus ε +
    (τ - case1Tau2 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus))

/-- Explicit formula for `case1Tau2`. -/
theorem case1Tau2_def (vMinus vMid vPlus ε : ℝ) :
    case1Tau2 vMinus vMid vPlus ε =
      2 * ε * (1 + vMid) * (1 + vMinus) * (1 + vPlus) / (vPlus - vMinus) := by rfl

/-- Explicit formula for `case1X2`. -/
theorem case1X2_def (vMinus vMid vPlus ε : ℝ) :
    case1X2 vMinus vMid vPlus ε =
      -ε + case1Tau2 vMinus vMid vPlus ε / ((1 + vMid) * (1 + vMinus)) := by rfl

/-- Explicit formula for `case1Shock3X`. -/
theorem case1Shock3X_def (vMinus vMid vPlus ε τ : ℝ) :
    case1Shock3X vMinus vMid vPlus ε τ =
      case1X2 vMinus vMid vPlus ε +
        (τ - case1Tau2 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) := by rfl

/-- Speed difference identity `s₁^(-) - s₁^(*1)` in Case 1. -/
theorem case1_shockSpeed_minus_sub_star1 {h vMinus vMid vPlus : ℝ} (hh : h ≠ 0)
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hvPlus : -1 < vPlus) :
    1 / ((1 + vMid) * (1 + vMinus) * h) - 1 / ((1 + vPlus) * (1 + vMid) * h) =
      (vPlus - vMinus) / ((1 + vMid) * (1 + vMinus) * (1 + vPlus) * h) := by
  have h1min : 1 + vMinus ≠ 0 := by linarith
  have h1mid : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  field_simp [hh, h1min, h1mid, h1p]; ring

/-- Strict speed inequality `s₁^(*1) < s₁^(-)` driving the overtaking of `S₁^(*1)` by `S₁^(-)`. -/
theorem case1_shockSpeed_minus_gt_star1 {h vMinus vMid vPlus : ℝ} (hh : 0 < h)
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hv : vMinus < vPlus) :
    1 / ((1 + vPlus) * (1 + vMid) * h) < 1 / ((1 + vMid) * (1 + vMinus) * h) := by
  have hsub := case1_shockSpeed_minus_sub_star1 hh.ne' hvMinus hvMid (by linarith)
  have hpos : 0 < (vPlus - vMinus) / ((1 + vMid) * (1 + vMinus) * (1 + vPlus) * h) :=
    div_pos (by linarith)
      (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hh)
  linarith

/-- Strict temporal ordering `τ_{*1} < τ_{*2}` for `0 < vMinus`, `-1 < vMid`, `vMinus < vPlus`,
and `0 < ε`. -/
theorem shockRightTau1_lt_case1Tau2 {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hvMid : -1 < vMid) (hv : vMinus < vPlus) (hε : 0 < ε) :
    shockRightTau1 vMid vPlus ε < case1Tau2 vMinus vMid vPlus ε := by
  have hvp : 0 < vPlus := hvMinus.trans hv
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv
  rw [shockRightTau1_def, case1Tau2_def, div_lt_div_iff₀ hvp hsub]
  have hfac : 0 < 2 * ε * (1 + vMid) * (1 + vPlus) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hmul : (2 * ε * (1 + vMid) * (1 + vPlus)) * (vPlus - vMinus) <
      (2 * ε * (1 + vMid) * (1 + vPlus)) * ((1 + vMinus) * vPlus) :=
    mul_lt_mul_of_pos_left (by nlinarith) hfac
  linarith

/-- The left shock `S₁^(-)` passes through `case1X2` at `τ = case1Tau2`. -/
theorem shockCurve1_minus_at_case1Tau2 (vMinus vMid vPlus ε : ℝ) :
    shockCurve1 (-ε) vMinus vMid (case1Tau2 vMinus vMid vPlus ε) =
      case1X2 vMinus vMid vPlus ε := by
  rw [shockCurve1_def, case1X2_def, mul_comm (1 + vMinus) (1 + vMid)]

/-- The intermediate shock `S₁^(*1)` passes through `case1X2` at `τ = case1Tau2`. -/
theorem shockCurve1_star1_at_case1Tau2 {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hv : vMinus < vPlus) :
    shockCurve1 ε vMid vPlus (case1Tau2 vMinus vMid vPlus ε) =
      case1X2 vMinus vMid vPlus ε := by
  have h1min : 1 + vMinus ≠ 0 := by linarith
  have h1mid : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hsub : vPlus - vMinus ≠ 0 := (sub_pos.mpr hv).ne'
  rw [shockCurve1_def, case1X2_def, case1Tau2_def]
  field_simp [h1min, h1mid, h1p, hsub]; ring

/-- Ordering `shockCurve1 (-ε) vMinus vMid τ < shockCurve1 ε vMid vPlus τ` iff `τ < case1Tau2`. -/
theorem shockCurve1_minus_lt_star1_iff {vMinus vMid vPlus ε τ : ℝ}
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hv : vMinus < vPlus) :
    shockCurve1 (-ε) vMinus vMid τ < shockCurve1 ε vMid vPlus τ ↔
      τ < case1Tau2 vMinus vMid vPlus ε := by
  have h1min : 0 < 1 + vMinus := by linarith
  have h1mid : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv
  have hprod : 0 < (1 + vMid) * (1 + vMinus) * (1 + vPlus) := mul_pos (mul_pos h1mid h1min) h1p
  rw [shockCurve1_def, shockCurve1_def, case1Tau2_def, lt_div_iff₀ hsub]
  have hident : ((-ε + τ / ((1 + vMinus) * (1 + vMid))) - (ε + τ / ((1 + vMid) * (1 + vPlus)))) *
      ((1 + vMid) * (1 + vMinus) * (1 + vPlus)) =
      τ * (vPlus - vMinus) - 2 * ε * (1 + vMid) * (1 + vMinus) * (1 + vPlus) := by
    field_simp [h1min.ne', h1mid.ne', h1p.ne']; ring
  constructor <;> intro h
  · have hneg : ((-ε + τ / ((1 + vMinus) * (1 + vMid))) -
        (ε + τ / ((1 + vMid) * (1 + vPlus)))) * ((1 + vMid) * (1 + vMinus) * (1 + vPlus)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hprod
    linarith
  · have hneg : ((-ε + τ / ((1 + vMinus) * (1 + vMid))) -
        (ε + τ / ((1 + vMid) * (1 + vPlus)))) * ((1 + vMid) * (1 + vMinus) * (1 + vPlus)) < 0 := by
      linarith
    have hlt := neg_of_mul_neg_left hneg hprod.le
    linarith

/-- Whenever `rescaledTime σ` diverges to `+∞`, there is a unique second physical interaction
time `t_{*2} > 0` satisfying `rescaledTime σ t_{*2} = case1Tau2 vMinus vMid vPlus ε`. -/
theorem existsUnique_pos_case1Time2 {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vMinus vMid vPlus ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 ≤ vMid) (hv : vMinus < vPlus) (hε : 0 < ε) :
    ∃! t₂ : ℝ, 0 < t₂ ∧ rescaledTime σ t₂ = case1Tau2 vMinus vMid vPlus ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ
    ((shockRightTau1_pos hvMid (hvMinus.trans hv) hε).trans
      (shockRightTau1_lt_case1Tau2 hvMinus (by linarith : -1 < vMid) hv hε))

/-- Value of `case1Shock3X` at the second interaction time `case1Tau2`. -/
@[simp] theorem case1Shock3X_at_tau2 (vMinus vMid vPlus ε : ℝ) :
    case1Shock3X vMinus vMid vPlus ε (case1Tau2 vMinus vMid vPlus ε) =
      case1X2 vMinus vMid vPlus ε := by
  simp [case1Shock3X_def]

/-- Exact affine perturbation shift `case1Shock3X vMinus vMid vPlus ε τ =
shockCurve1 0 vMinus vPlus τ + ε * (vPlus + vMinus - 2 * vMid) / (vPlus - vMinus)`. -/
theorem case1Shock3X_eq_shockCurve1_zero_add {vMinus vMid vPlus : ℝ} (ε τ : ℝ)
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hv : vMinus < vPlus) :
    case1Shock3X vMinus vMid vPlus ε τ =
      shockCurve1 0 vMinus vPlus τ + ε * (vPlus + vMinus - 2 * vMid) / (vPlus - vMinus) := by
  have h1min : 1 + vMinus ≠ 0 := by linarith
  have h1mid : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hsub : vPlus - vMinus ≠ 0 := (sub_pos.mpr hv).ne'
  rw [case1Shock3X_def, case1X2_def, case1Tau2_def, shockCurve1_def]
  field_simp [h1min, h1mid, h1p, hsub]; ring

/-- Physical-time ODE `dx/dt = 1 / ((1 + vPlus) * (1 + vMinus) * h(t))` for `S₁^(*3)`. -/
theorem hasDerivAt_case1Shock3X_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ case1Shock3X vMinus vMid vPlus ε (rescaledTime σ s))
      (1 / ((1 + vPlus) * (1 + vMinus) * dampingFactor σ t)) t := by
  have hd := (((hasDerivAt_rescaledTime hσ t).sub_const
    (case1Tau2 vMinus vMid vPlus ε)).div_const ((1 + vPlus) * (1 + vMinus))).const_add
    (case1X2 vMinus vMid vPlus ε)
  exact hd.congr_deriv (by rw [inv_eq_one_div, div_div, mul_comm])

/-- Speed difference identity `s₁^(*3) - σ₂^(*3) = -vMinus / ((1 + vMinus) * (1 + vPlus) * h)`. -/
theorem shockSpeed3_sub_charSpeed2_eq {h vMinus vPlus : ℝ} (hh : h ≠ 0)
    (hvMinus : -1 < vMinus) (hvPlus : -1 < vPlus) :
    1 / ((1 + vPlus) * (1 + vMinus) * h) - charSpeed2 h vPlus =
      -vMinus / ((1 + vMinus) * (1 + vPlus) * h) := by
  have h1min : 1 + vMinus ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  rw [charSpeed2_def]; field_simp [hh, h1min, h1p]; ring

/-- Strict speed inequality `s₁^(*3) < σ₂^(*3)`, confirming no further wave interactions occur
after `t_{*2}` (or `t_{*3}` in Subcase 2.1). -/
theorem shockSpeed3_lt_charSpeed2 {h vMinus vPlus : ℝ} (hh : 0 < h)
    (hvMinus : 0 < vMinus) (hvPlus : -1 < vPlus) :
    1 / ((1 + vPlus) * (1 + vMinus) * h) < charSpeed2 h vPlus := by
  have hsub := shockSpeed3_sub_charSpeed2_eq (vMinus := vMinus) hh.ne' (by linarith) hvPlus
  have hneg : -vMinus / ((1 + vMinus) * (1 + vPlus) * h) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) hh)
  linarith

/-- Strict separation `case1Shock3X vMinus vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ` for all
`τ ≥ case1Tau2` when `0 < vMinus`, `0 < vMid`, `vMinus < vPlus`, `0 < ε`. -/
theorem case1Shock3X_lt_j2Star3Curve {vMinus vMid vPlus ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hv : vMinus < vPlus) (hε : 0 < ε)
    (hτ : case1Tau2 vMinus vMid vPlus ε ≤ τ) :
    case1Shock3X vMinus vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ := by
  have hvp : 0 < vPlus := hvMinus.trans hv
  have hτ12 := shockRightTau1_lt_case1Tau2 hvMinus (by linarith : -1 < vMid) hv hε
  have h_at_2 : case1X2 vMinus vMid vPlus ε <
      j2Star3Curve vMid vPlus ε (case1Tau2 vMinus vMid vPlus ε) := by
    rw [← shockCurve1_star1_at_case1Tau2 ε (by linarith : -1 < vMinus) (by linarith : -1 < vMid) hv]
    exact shockCurve1_lt_j2Star3Curve hvMid hvp hτ12
  have hslope : (τ - case1Tau2 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) ≤
      (τ - case1Tau2 vMinus vMid vPlus ε) / (1 + vPlus) := by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · simp
    · exact (div_lt_div_of_pos_left (sub_pos.mpr hlt) (by linarith) (by nlinarith)).le
  have hj2_split : j2Star3Curve vMid vPlus ε τ =
      j2Star3Curve vMid vPlus ε (case1Tau2 vMinus vMid vPlus ε) +
        (τ - case1Tau2 vMinus vMid vPlus ε) / (1 + vPlus) := by
    simp only [j2Star3Curve_def]; ring
  rw [case1Shock3X_def, hj2_split]; linarith

/-- Boundary reduction (`vMinus = vMid < vPlus`): when `vMinus = vMid`, `case1Shock3X` coincides
identically with `shockCurve1 ε vMid vPlus τ`, so `S₁^(*1)` continues straight from
`(x_{*1}, τ_{*1})` without a second shock kink. -/
theorem case1Shock3X_eq_shockCurve1_of_eq {vMid vPlus : ℝ} (ε τ : ℝ)
    (hvMid : -1 < vMid) (hv : vMid < vPlus) :
    case1Shock3X vMid vMid vPlus ε τ = shockCurve1 ε vMid vPlus τ := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hsub : vPlus - vMid ≠ 0 := (sub_pos.mpr hv).ne'
  rw [case1Shock3X_def, case1X2_def, case1Tau2_def, shockCurve1_def]
  field_simp [h1m, h1p, hsub]; ring

/-! ### 2. Case 2 Kinematics and Closed-Form Shock Penetration of `R₁^(-)` -/

/-- Rescaled time `τ_{*2} = 2 * ε * (1 + vMid) ^ 2 * (1 + vPlus) / (vPlus - vMid)` where the head
of `R₁^(-)` meets `S₁^(*1)` in Case 2 (`0 < vMid < vMinus`, `vMid < vPlus`). -/
def case2Tau2 (vMid vPlus ε : ℝ) : ℝ :=
  2 * ε * (1 + vMid) ^ 2 * (1 + vPlus) / (vPlus - vMid)

/-- Spatial coordinate `x_{*2} = -ε + τ_{*2} / (1 + vMid) ^ 2` where penetration begins. -/
def case2X2 (vMid vPlus ε : ℝ) : ℝ :=
  -ε + case2Tau2 vMid vPlus ε / (1 + vMid) ^ 2

/-- Closed-form curved 1-shock trajectory `S₁^(*1)` penetrating the 1-rarefaction wave `R₁^(-)`
for `τ ≥ case2Tau2 vMid vPlus ε`. -/
def case2PenetrationX (vMid vPlus ε τ : ℝ) : ℝ :=
  -ε + (1 / (1 + vPlus) ^ 2) *
    (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2

/-- Rescaled time `τ_{*3}` at which `S₁^(*1)` completely overtakes `R₁^(-)` in Subcase 2.1
(`0 < vMid < vMinus < vPlus`). -/
def case2Tau3 (vMinus vMid vPlus ε : ℝ) : ℝ :=
  ((1 + vMinus) ^ 2 * (vPlus - vMid) ^ 2 / ((1 + vMid) ^ 2 * (vPlus - vMinus) ^ 2)) *
    case2Tau2 vMid vPlus ε

/-- Spatial coordinate `x_{*3} = -ε + τ_{*3} / (1 + vMinus) ^ 2` of full penetration in
Subcase 2.1. -/
def case2X3 (vMinus vMid vPlus ε : ℝ) : ℝ :=
  -ε + case2Tau3 vMinus vMid vPlus ε / (1 + vMinus) ^ 2

/-- Straight post-penetration 1-shock trajectory `S₁^(*3)` for `τ ≥ τ_{*3}` in Subcase 2.1. -/
def case2Shock3X (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  case2X3 vMinus vMid vPlus ε +
    (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus))

/-- Explicit formula for `case2Tau2`. -/
theorem case2Tau2_def (vMid vPlus ε : ℝ) :
    case2Tau2 vMid vPlus ε = 2 * ε * (1 + vMid) ^ 2 * (1 + vPlus) / (vPlus - vMid) := by rfl

/-- Explicit formula for `case2X2`. -/
theorem case2X2_def (vMid vPlus ε : ℝ) :
    case2X2 vMid vPlus ε = -ε + case2Tau2 vMid vPlus ε / (1 + vMid) ^ 2 := by rfl

/-- Explicit formula for `case2PenetrationX`. -/
theorem case2PenetrationX_def (vMid vPlus ε τ : ℝ) :
    case2PenetrationX vMid vPlus ε τ =
      -ε + (1 / (1 + vPlus) ^ 2) *
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2 := by rfl

/-- Explicit formula for `case2Tau3`. -/
theorem case2Tau3_def (vMinus vMid vPlus ε : ℝ) :
    case2Tau3 vMinus vMid vPlus ε =
      ((1 + vMinus) ^ 2 * (vPlus - vMid) ^ 2 / ((1 + vMid) ^ 2 * (vPlus - vMinus) ^ 2)) *
        case2Tau2 vMid vPlus ε := by rfl

/-- Explicit formula for `case2X3`. -/
theorem case2X3_def (vMinus vMid vPlus ε : ℝ) :
    case2X3 vMinus vMid vPlus ε = -ε + case2Tau3 vMinus vMid vPlus ε / (1 + vMinus) ^ 2 := by rfl

/-- Explicit formula for `case2Shock3X`. -/
theorem case2Shock3X_def (vMinus vMid vPlus ε τ : ℝ) :
    case2Shock3X vMinus vMid vPlus ε τ =
      case2X3 vMinus vMid vPlus ε +
        (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) := by rfl

/-- Specialization identity `case2Tau2 vMid vPlus ε = case1Tau2 vMid vMid vPlus ε`. -/
theorem case2Tau2_eq_case1Tau2_self (vMid vPlus ε : ℝ) :
    case2Tau2 vMid vPlus ε = case1Tau2 vMid vMid vPlus ε := by
  rw [case2Tau2_def, case1Tau2_def]; ring

/-- Speed difference identity `θ₁^(*1) - s₁^(*1)` between the rarefaction head of `R₁^(-)` and
`S₁^(*1)`. -/
theorem charSpeed1_sub_shockSpeed_star1 {h vMid vPlus : ℝ} (hh : h ≠ 0)
    (hvMid : -1 < vMid) (hvPlus : -1 < vPlus) :
    charSpeed1 h vMid - 1 / ((1 + vPlus) * (1 + vMid) * h) =
      (vPlus - vMid) / ((1 + vPlus) * (1 + vMid) ^ 2 * h) := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  rw [charSpeed1_def]; field_simp [hh, h1m, h1p]; ring

/-- Strict speed inequality `s₁^(*1) < θ₁^(*1)` driving rarefaction-head collision with
`S₁^(*1)`. -/
theorem charSpeed1_gt_shockSpeed_star1 {h vMid vPlus : ℝ} (hh : 0 < h)
    (hvMid : -1 < vMid) (hv : vMid < vPlus) :
    1 / ((1 + vPlus) * (1 + vMid) * h) < charSpeed1 h vMid := by
  have hsub := charSpeed1_sub_shockSpeed_star1 hh.ne' hvMid (by linarith)
  have hpos : 0 < (vPlus - vMid) / ((1 + vPlus) * (1 + vMid) ^ 2 * h) :=
    div_pos (by linarith) (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) hh)
  linarith

/-- Strict temporal ordering `shockRightTau1 vMid vPlus ε < case2Tau2 vMid vPlus ε` for
`0 < vMid < vPlus` and `0 < ε`. -/
theorem shockRightTau1_lt_case2Tau2 {vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hv : vMid < vPlus) (hε : 0 < ε) :
    shockRightTau1 vMid vPlus ε < case2Tau2 vMid vPlus ε := by
  rw [case2Tau2_eq_case1Tau2_self]
  exact shockRightTau1_lt_case1Tau2 hvMid (by linarith) hv hε

/-- Strict positivity of `case2Tau2 vMid vPlus ε` for `0 < vMid < vPlus` and `0 < ε`. -/
theorem case2Tau2_pos {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) :
    0 < case2Tau2 vMid vPlus ε :=
  (shockRightTau1_pos hvMid.le (hvMid.trans hv) hε).trans
    (shockRightTau1_lt_case2Tau2 hvMid hv hε)

/-- The rarefaction head `charCurve1 (-ε) vMid` passes through `case2X2` at `case2Tau2`. -/
theorem charCurve1_at_case2Tau2 (vMid vPlus ε : ℝ) :
    charCurve1 (-ε) vMid (case2Tau2 vMid vPlus ε) = case2X2 vMid vPlus ε := by
  rw [charCurve1_def, case2X2_def]

/-- The intermediate shock `shockCurve1 ε vMid vPlus` passes through `case2X2` at `case2Tau2`. -/
theorem shockCurve1_at_case2Tau2 {vMid vPlus : ℝ} (ε : ℝ) (hvMid : -1 < vMid)
    (hv : vMid < vPlus) :
    shockCurve1 ε vMid vPlus (case2Tau2 vMid vPlus ε) = case2X2 vMid vPlus ε := by
  rw [case2X2_def, sq, case2Tau2_eq_case1Tau2_self, ← case1X2_def]
  exact shockCurve1_star1_at_case1Tau2 ε hvMid hvMid hv

/-- Ordering `charCurve1 (-ε) vMid τ < shockCurve1 ε vMid vPlus τ` holds iff `τ < case2Tau2`. -/
theorem charCurve1_lt_shockCurve1_star1_iff {vMid vPlus ε τ : ℝ} (hvMid : -1 < vMid)
    (hv : vMid < vPlus) :
    charCurve1 (-ε) vMid τ < shockCurve1 ε vMid vPlus τ ↔ τ < case2Tau2 vMid vPlus ε := by
  rw [← shockCurve1_self (-ε) vMid τ, case2Tau2_eq_case1Tau2_self]
  exact shockCurve1_minus_lt_star1_iff hvMid hvMid hv

private lemma sqrt_case2Tau2_eq {vMid vPlus ε : ℝ} (hvMid : -1 < vMid)
    (hv : vMid < vPlus) (hε : 0 ≤ ε) :
    Real.sqrt (case2Tau2 vMid vPlus ε) =
      Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) * (1 + vMid) / (vPlus - vMid) := by
  have h1m : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hsub : 0 < vPlus - vMid := sub_pos.mpr hv
  have hC_nn : 0 ≤ 2 * ε * (1 + vPlus) * (vPlus - vMid) := by positivity
  have hrewrite : case2Tau2 vMid vPlus ε =
      (2 * ε * (1 + vPlus) * (vPlus - vMid)) * ((1 + vMid) / (vPlus - vMid)) ^ 2 := by
    rw [case2Tau2_def]; field_simp [hsub.ne']
  rw [hrewrite, Real.sqrt_mul hC_nn, Real.sqrt_sq (div_pos h1m hsub).le, mul_div_assoc]

/-- Initial condition `case2PenetrationX vMid vPlus ε τ_{*2} = x_{*2}` at the start of
rarefaction penetration. -/
theorem case2PenetrationX_at_tau2 {vMid vPlus ε : ℝ} (hvMid : -1 < vMid)
    (hv : vMid < vPlus) (hε : 0 ≤ ε) :
    case2PenetrationX vMid vPlus ε (case2Tau2 vMid vPlus ε) = case2X2 vMid vPlus ε := by
  have h1m : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hsub : 0 < vPlus - vMid := sub_pos.mpr hv
  have hC_nn : 0 ≤ 2 * ε * (1 + vPlus) * (vPlus - vMid) := by positivity
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hsum : Real.sqrt (case2Tau2 vMid vPlus ε) + C = C * (1 + vPlus) / (vPlus - vMid) := by
    rw [sqrt_case2Tau2_eq hvMid hv hε]; dsimp only [C]; field_simp [hsub.ne']; ring
  rw [case2PenetrationX_def]
  change -ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt (case2Tau2 vMid vPlus ε) + C) ^ 2 = _
  rw [hsum]
  have hC_sq : C ^ 2 = 2 * ε * (1 + vPlus) * (vPlus - vMid) := Real.sq_sqrt hC_nn
  rw [case2X2_def, case2Tau2_def]
  calc -ε + 1 / (1 + vPlus) ^ 2 * (C * (1 + vPlus) / (vPlus - vMid)) ^ 2
      = -ε + C ^ 2 / (vPlus - vMid) ^ 2 := by field_simp [h1p.ne', hsub.ne']
    _ = -ε + 2 * ε * (1 + vMid) ^ 2 * (1 + vPlus) / (vPlus - vMid) / (1 + vMid) ^ 2 := by
        rw [hC_sq]; field_simp [h1m.ne', hsub.ne']

/-- Strict inequality `-ε < case2PenetrationX vMid vPlus ε τ` for `vMid < vPlus`,
`0 < ε`, `-1 < vMid`, and all `τ : ℝ`. -/
theorem neg_eps_lt_case2PenetrationX {vMid vPlus ε : ℝ} (τ : ℝ) (hvMid : -1 < vMid)
    (hv : vMid < vPlus) (hε : 0 < ε) :
    -ε < case2PenetrationX vMid vPlus ε τ := by
  have h1p : 0 < 1 + vPlus := by linarith
  have hC : 0 < Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hsum : 0 < Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC
  rw [case2PenetrationX_def]
  linarith [mul_pos (one_div_pos.mpr (sq_pos_of_pos h1p)) (sq_pos_of_pos hsum)]

/-- Closed-form expression for `1 + V(τ)` along the penetrating shock `x = case2PenetrationX`:
`1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ =
Real.sqrt τ * (1 + vPlus) / (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)))`. -/
theorem one_add_rarefactionStateV_case2PenetrationX {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ =
      Real.sqrt τ * (1 + vPlus) /
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) := by
  have h1p : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hsum : 0 < Real.sqrt τ + C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC
  rw [one_add_rarefactionStateV]
  have hdiff : case2PenetrationX vMid vPlus ε τ - (-ε) =
      ((Real.sqrt τ + C) / (1 + vPlus)) ^ 2 := by
    rw [case2PenetrationX_def]; dsimp only [C]; field_simp [h1p.ne']; ring
  have hquot : τ / (case2PenetrationX vMid vPlus ε τ - (-ε)) =
      (Real.sqrt τ * (1 + vPlus) / (Real.sqrt τ + C)) ^ 2 := by
    rw [hdiff]
    have hsq_τ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
    field_simp [h1p.ne', hsum.ne']; rw [hsq_τ]
  rw [hquot, Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg τ) h1p.le) hsum.le)]

/-- Closed-form difference `vPlus - V(τ)` along the penetrating shock `x = case2PenetrationX`. -/
theorem vPlus_sub_rarefactionStateV_case2PenetrationX {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    vPlus - rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ =
      (1 + vPlus) * Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) /
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) := by
  have h1 := one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hτ
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) (by linarith))
    (sub_pos.mpr hv))
  have hsum : Real.sqrt τ + C ≠ 0 := (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC).ne'
  have hv_eq : vPlus - rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ =
      (1 + vPlus) - (1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ) := by ring
  rw [hv_eq, h1]; change (1 + vPlus) - Real.sqrt τ * (1 + vPlus) / (Real.sqrt τ + C) =
    (1 + vPlus) * C / (Real.sqrt τ + C)
  field_simp [hsum]; ring

/-- Strict upper bound `rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ < vPlus`
along the penetrating shock for all `τ ≥ 0`. -/
theorem rarefactionStateV_case2PenetrationX_lt_vPlus {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ < vPlus := by
  have hsub := vPlus_sub_rarefactionStateV_case2PenetrationX hvMid hv hε hτ
  have h1p : 0 < 1 + vPlus := by linarith
  have hC : 0 < Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hpos : 0 < (1 + vPlus) * Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) /
      (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) :=
    div_pos (mul_pos h1p hC) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC)
  linarith

/-- Lower bound `vMid ≤ rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ` along the
penetrating shock for `τ ≥ case2Tau2 vMid vPlus ε`. -/
theorem vMid_le_rarefactionStateV_case2PenetrationX {vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv : vMid < vPlus) (hε : 0 < ε)
    (hτ : case2Tau2 vMid vPlus ε ≤ τ) :
    vMid ≤ rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ := by
  have hτ2_pos := case2Tau2_pos hvMid hv hε
  have hτ_nn : 0 ≤ τ := (hτ2_pos.trans_le hτ).le
  have hsub := vPlus_sub_rarefactionStateV_case2PenetrationX (by linarith) hv hε hτ_nn
  have hsub2 := vPlus_sub_rarefactionStateV_case2PenetrationX (by linarith) hv hε hτ2_pos.le
  rw [case2PenetrationX_at_tau2 (by linarith) hv hε.le,
    ← charCurve1_at_case2Tau2,
    rarefactionStateV_charCurve1 (-ε) hvMid.le hτ2_pos] at hsub2
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) (by linarith))
    (sub_pos.mpr hv))
  have hle : (1 + vPlus) * C / (Real.sqrt τ + C) ≤
      (1 + vPlus) * C / (Real.sqrt (case2Tau2 vMid vPlus ε) + C) :=
    div_le_div_of_nonneg_left (mul_pos (by linarith) hC).le
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hC)
      (by linarith [Real.sqrt_le_sqrt hτ])
  change vPlus - _ = (1 + vPlus) * C / (Real.sqrt τ + C) at hsub
  change vPlus - vMid = (1 + vPlus) * C / (Real.sqrt (case2Tau2 vMid vPlus ε) + C) at hsub2
  linarith

/-- Characteristic identity `charCurve1 (-ε) (V(τ)) τ = case2PenetrationX vMid vPlus ε τ` along
the penetrating shock for `0 < τ`. -/
theorem charCurve1_rarefactionStateV_case2PenetrationX {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 < τ) :
    charCurve1 (-ε) (rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ) τ =
      case2PenetrationX vMid vPlus ε τ := by
  have hx := neg_eps_lt_case2PenetrationX τ hvMid hv hε
  have hsub : 0 < case2PenetrationX vMid vPlus ε τ - (-ε) := sub_pos.mpr hx
  rw [charCurve1_def, one_add_rarefactionStateV, Real.sq_sqrt (div_nonneg hτ.le hsub.le)]
  field_simp [hτ.ne', hsub.ne']; ring

/-- Exact algebraic state-time relation along the penetrating shock:
`τ = ((1 + V(τ)) ^ 2 * (vPlus - vMid) ^ 2 / ((1 + vMid) ^ 2 * (vPlus - V(τ)) ^ 2)) * τ_{*2}`. -/
theorem rescaledTime_eq_case2Penetration_formula {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    let V := rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ
    τ = ((1 + V) ^ 2 * (vPlus - vMid) ^ 2 / ((1 + vMid) ^ 2 * (vPlus - V) ^ 2)) *
      case2Tau2 vMid vPlus ε := by
  intro V
  have h1m : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hsub : 0 < vPlus - vMid := sub_pos.mpr hv
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) hsub)
  have hsum : 0 < Real.sqrt τ + C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC
  have h1V : 1 + V = Real.sqrt τ * (1 + vPlus) / (Real.sqrt τ + C) :=
    one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hτ
  have vpV : vPlus - V = (1 + vPlus) * C / (Real.sqrt τ + C) :=
    vPlus_sub_rarefactionStateV_case2PenetrationX hvMid hv hε hτ
  have hratio : (1 + V) / (vPlus - V) = Real.sqrt τ / C := by
    rw [h1V, vpV]; field_simp [h1p.ne', hC.ne', hsum.ne']
  have hvpV_ne : vPlus - V ≠ 0 :=
    (sub_pos.mpr (rarefactionStateV_case2PenetrationX_lt_vPlus hvMid hv hε hτ)).ne'
  have hsq_C : C ^ 2 = 2 * ε * (1 + vPlus) * (vPlus - vMid) := Real.sq_sqrt (by positivity)
  have hsq_τ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
  have hrew : (1 + V) ^ 2 * (vPlus - vMid) ^ 2 / ((1 + vMid) ^ 2 * (vPlus - V) ^ 2) *
      case2Tau2 vMid vPlus ε = ((1 + V) / (vPlus - V)) ^ 2 *
      ((vPlus - vMid) ^ 2 / (1 + vMid) ^ 2 * case2Tau2 vMid vPlus ε) := by
    field_simp [h1m.ne', hvpV_ne]
  rw [hrew, hratio, case2Tau2_def]
  field_simp [hC.ne', h1m.ne', hsub.ne']
  rw [hsq_C, hsq_τ]; ring

/-- Rescaled-time derivative `dx/dτ = 1 / ((1 + vPlus) * (1 + V(τ)))` of `case2PenetrationX`
for `0 < τ`. -/
theorem hasDerivAt_case2PenetrationX_tau {vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 < τ) :
    HasDerivAt (case2PenetrationX vMid vPlus ε)
      (1 / ((1 + vPlus) *
        (1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ))) τ := by
  have h1p : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hsum : 0 < Real.sqrt τ + C := add_pos (Real.sqrt_pos.mpr hτ) hC
  have hsqrt_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hd_inner : HasDerivAt (fun s ↦ Real.sqrt s + C) (1 / (2 * Real.sqrt τ)) τ :=
    ((hasDerivAt_id τ).sqrt hτ.ne').add_const C
  have hd_sq : HasDerivAt (fun s ↦ (Real.sqrt s + C) ^ 2)
      (((2 : ℕ) : ℝ) * (Real.sqrt τ + C) ^ (2 - 1) * (1 / (2 * Real.sqrt τ))) τ :=
    hd_inner.pow 2
  have hfn : case2PenetrationX vMid vPlus ε =
      fun s ↦ -ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt s + C) ^ 2 :=
    funext fun s ↦ case2PenetrationX_def vMid vPlus ε s
  have hd_full : HasDerivAt (case2PenetrationX vMid vPlus ε)
      (1 / (1 + vPlus) ^ 2 *
        (((2 : ℕ) : ℝ) * (Real.sqrt τ + C) ^ (2 - 1) * (1 / (2 * Real.sqrt τ)))) τ := by
    rw [hfn]; exact (hd_sq.const_mul (1 / (1 + vPlus) ^ 2)).const_add (-ε)
  refine hd_full.congr_deriv ?_
  rw [one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hτ.le]
  change _ = 1 / ((1 + vPlus) * (Real.sqrt τ * (1 + vPlus) / (Real.sqrt τ + C)))
  field_simp [h1p.ne', hsum.ne', hsqrt_ne]; ring

/-- Physical-time shock ODE `dx/dt = 1 / ((1 + vPlus) * (1 + V(Λ(t))) * h(t))` along the
penetrating shock curve for `0 < t`. -/
theorem hasDerivAt_case2PenetrationX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus ε t : ℝ} (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ case2PenetrationX vMid vPlus ε (rescaledTime σ s))
      (1 / ((1 + vPlus) *
        (1 + rarefactionStateV (-ε)
          (case2PenetrationX vMid vPlus ε (rescaledTime σ t)) (rescaledTime σ t)) *
        dampingFactor σ t)) t := by
  have hτ : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have hd := (hasDerivAt_case2PenetrationX_tau hvMid hv hε hτ).comp t
    (hasDerivAt_rescaledTime hσ t)
  exact hd.congr_deriv (by rw [inv_eq_one_div, div_mul_div_comm, one_mul])

/-- Physical-time ODE `dV/dt = (vPlus - V) * (1 + V) / (2 * (1 + vPlus) * h(t) * Λ(t)) > 0`
governing the growth of `V` along the penetrating shock curve for `0 < t`. -/
theorem hasDerivAt_rarefactionStateV_case2Penetration {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus ε t : ℝ} (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (ht : 0 < t) :
    let V := fun s ↦ rarefactionStateV (-ε)
      (case2PenetrationX vMid vPlus ε (rescaledTime σ s)) (rescaledTime σ s)
    HasDerivAt V ((vPlus - V t) * (1 + V t) /
      (2 * (1 + vPlus) * dampingFactor σ t * rescaledTime σ t)) t ∧
    0 < (vPlus - V t) * (1 + V t) /
      (2 * (1 + vPlus) * dampingFactor σ t * rescaledTime σ t) := by
  intro V
  have hτ : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have h1p : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
    (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ)
  have hev_eq : V =ᶠ[𝓝 t] fun s ↦ Real.sqrt (rescaledTime σ s) * (1 + vPlus) /
      (Real.sqrt (rescaledTime σ s) + C) - 1 := by
    filter_upwards [hev_pos] with s hs
    have h := one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hs.le
    change 1 + V s = _ at h; linarith
  let sτ := Real.sqrt (rescaledTime σ t)
  have hsτ_pos : 0 < sτ := Real.sqrt_pos.mpr hτ
  have hsum_pos : 0 < sτ + C := add_pos hsτ_pos hC
  have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt (rescaledTime σ s))
      ((dampingFactor σ t)⁻¹ / (2 * sτ)) t := by
    simpa [sτ, one_div, mul_comm, div_eq_mul_inv] using
      (hasDerivAt_rescaledTime hσ t).sqrt hτ.ne'
  have hd_quot := ((hd_sqrt.mul_const (1 + vPlus)).div (hd_sqrt.add_const C)
    hsum_pos.ne').sub_const 1
  have hd_V : HasDerivAt V ((vPlus - V t) * (1 + V t) /
      (2 * (1 + vPlus) * dampingFactor σ t * rescaledTime σ t)) t := by
    refine (hd_quot.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    have h1Vt : 1 + V t = sτ * (1 + vPlus) / (sτ + C) :=
      one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hτ.le
    have hvpVt : vPlus - V t = (1 + vPlus) * C / (sτ + C) :=
      vPlus_sub_rarefactionStateV_case2PenetrationX hvMid hv hε hτ.le
    have hsτ_sq : sτ ^ 2 = rescaledTime σ t := Real.sq_sqrt hτ.le
    rw [h1Vt, hvpVt]
    have hh_ne := dampingFactor_ne_zero σ t
    field_simp [hsum_pos.ne', hsτ_pos.ne', h1p.ne', hh_ne, hτ.ne']
    rw [hsτ_sq]; ring
  have h1V_pos : 0 < 1 + V t := by
    rw [one_add_rarefactionStateV_case2PenetrationX hvMid hv hε hτ.le]; positivity
  have hvpV_pos : 0 < vPlus - V t :=
    sub_pos.mpr (rarefactionStateV_case2PenetrationX_lt_vPlus hvMid hv hε hτ.le)
  exact ⟨hd_V, div_pos (mul_pos hvpV_pos h1V_pos)
    (mul_pos (mul_pos (by linarith) (dampingFactor_pos σ t)) hτ)⟩

/-- Strict separation `case2PenetrationX vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ` for all
`τ ≥ case2Tau2 vMid vPlus ε` when `0 < vMid < vPlus` and `0 < ε`. -/
theorem case2PenetrationX_lt_j2Star3Curve {vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv : vMid < vPlus) (hε : 0 < ε)
    (hτ : case2Tau2 vMid vPlus ε ≤ τ) :
    case2PenetrationX vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ := by
  have hvp : 0 < vPlus := hvMid.trans hv
  have hτ2_pos := case2Tau2_pos hvMid hv hε
  have h_at_2 : case2PenetrationX vMid vPlus ε (case2Tau2 vMid vPlus ε) <
      j2Star3Curve vMid vPlus ε (case2Tau2 vMid vPlus ε) := by
    rw [case2PenetrationX_at_tau2 (by linarith) hv hε.le,
      ← shockCurve1_at_case2Tau2 ε (by linarith) hv]
    exact shockCurve1_lt_j2Star3Curve hvMid hvp (shockRightTau1_lt_case2Tau2 hvMid hv hε)
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · exact h_at_2
  · let D : ℝ → ℝ := fun s ↦ j2Star3Curve vMid vPlus ε s - case2PenetrationX vMid vPlus ε s
    have hfn_j : j2Star3Curve vMid vPlus ε =
        fun s ↦ shockRightX1 vPlus ε + (s - shockRightTau1 vMid vPlus ε) / (1 + vPlus) :=
      funext fun s ↦ j2Star3Curve_def vMid vPlus ε s
    have hfn_p : case2PenetrationX vMid vPlus ε =
        fun s ↦ -ε + 1 / (1 + vPlus) ^ 2 *
          (Real.sqrt s + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2 :=
      funext fun s ↦ case2PenetrationX_def vMid vPlus ε s
    have hmono : StrictMonoOn D (Set.Ici (case2Tau2 vMid vPlus ε)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun s hs ↦ ?_
      · refine ContinuousOn.sub ?_ ?_
        · rw [hfn_j]
          exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const _)
        · rw [hfn_p]
          exact continuousOn_const.add (continuousOn_const.mul
            ((Real.continuous_sqrt.continuousOn.add continuousOn_const).pow 2))
      · have hs_ge : case2Tau2 vMid vPlus ε ≤ s := by
          rw [interior_Ici] at hs; exact hs.le
        have hs_pos : 0 < s := hτ2_pos.trans_le hs_ge
        have hd_j : HasDerivAt (j2Star3Curve vMid vPlus ε) (1 / (1 + vPlus)) s := by
          rw [hfn_j]
          exact ((((hasDerivAt_id s).sub_const (shockRightTau1 vMid vPlus ε)).div_const
            (1 + vPlus)).const_add (shockRightX1 vPlus ε)).congr_deriv (by simp [one_div])
        have hd_p := hasDerivAt_case2PenetrationX_tau (by linarith) hv hε hs_pos
        have hd_D : HasDerivAt D (1 / (1 + vPlus) -
            1 / ((1 + vPlus) *
              (1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε s) s))) s :=
          hd_j.sub hd_p
        rw [hd_D.deriv]
        have hV_ge := vMid_le_rarefactionStateV_case2PenetrationX hvMid hv hε hs_ge
        have hlt_d : 1 / ((1 + vPlus) *
            (1 + rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε s) s)) <
            1 / (1 + vPlus) :=
          one_div_lt_one_div_of_lt (by linarith) (by nlinarith)
        linarith
    have hD_lt : D (case2Tau2 vMid vPlus ε) < D τ := hmono le_rfl hτ hlt
    dsimp only [D] at hD_lt; linarith

/-- Master comparison between the rarefaction tail `charCurve1 (-ε) vMinus τ` and the penetrating
shock `case2PenetrationX vMid vPlus ε τ` for `τ ≥ 0`:
`charCurve1 (-ε) vMinus τ < case2PenetrationX vMid vPlus ε τ ↔
Real.sqrt τ * (vPlus - vMinus) < Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) *
  (1 + vMinus)`. -/
theorem charCurve1_lt_case2PenetrationX_iff {vMinus vMid vPlus ε τ : ℝ}
    (hvMinus : -1 < vMinus) (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vMinus τ < case2PenetrationX vMid vPlus ε τ ↔
      Real.sqrt τ * (vPlus - vMinus) <
        Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) * (1 + vMinus) := by
  have h1min : 0 < 1 + vMinus := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) h1p) (sub_pos.mpr hv))
  have hL_nn : 0 ≤ Real.sqrt τ / (1 + vMinus) := div_nonneg (Real.sqrt_nonneg τ) h1min.le
  have hR_pos : 0 < (Real.sqrt τ + C) / (1 + vPlus) :=
    div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg τ) hC) h1p
  have hsq_τ : (Real.sqrt τ / (1 + vMinus)) ^ 2 = τ / (1 + vMinus) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hτ]
  rw [charCurve1_def, case2PenetrationX_def]
  change -ε + τ / (1 + vMinus) ^ 2 < -ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt τ + C) ^ 2 ↔
    Real.sqrt τ * (vPlus - vMinus) < C * (1 + vMinus)
  have hrhs : 1 / (1 + vPlus) ^ 2 * (Real.sqrt τ + C) ^ 2 =
      ((Real.sqrt τ + C) / (1 + vPlus)) ^ 2 := by field_simp [h1p.ne']
  rw [add_lt_add_iff_left, ← hsq_τ, hrhs, sq_lt_sq₀ hL_nn hR_pos.le,
    div_lt_div_iff₀ h1min h1p]
  constructor <;> intro h <;> linarith

/-! #### Subcase 2.1 (`0 < vMid < vMinus < vPlus`) and Subcase 2.2 (`0 < vMid < vPlus ≤ vMinus`) -/

/-- Strict ordering `case2Tau2 vMid vPlus ε < case2Tau3 vMinus vMid vPlus ε` in Subcase 2.1
(`0 < vMid < vMinus < vPlus`, `0 < ε`). -/
theorem case2Tau2_lt_case2Tau3 {vMinus vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 < ε) :
    case2Tau2 vMid vPlus ε < case2Tau3 vMinus vMid vPlus ε := by
  have hτ2 := case2Tau2_pos hvMid (hv1.trans hv2) hε
  have hgt1 : 1 < (1 + vMinus) ^ 2 * (vPlus - vMid) ^ 2 /
      ((1 + vMid) ^ 2 * (vPlus - vMinus) ^ 2) := by
    rw [one_lt_div (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))]
    have hprod : (1 + vMid) * (vPlus - vMinus) < (1 + vMinus) * (vPlus - vMid) := by nlinarith
    nlinarith [mul_pos (by linarith : 0 < 1 + vMid) (by linarith : 0 < vPlus - vMinus)]
  rw [case2Tau3_def]; exact lt_mul_of_one_lt_left hτ2 hgt1

/-- Explicit formula `Real.sqrt (case2Tau3 ...) = C * (1 + vMinus) / (vPlus - vMinus)` in
Subcase 2.1. -/
theorem sqrt_case2Tau3_eq {vMinus vMid vPlus ε : ℝ} (hvMid : -1 < vMid)
    (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 ≤ ε) :
    Real.sqrt (case2Tau3 vMinus vMid vPlus ε) =
      Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) * (1 + vMinus) / (vPlus - vMinus) := by
  have h1m : 0 < 1 + vMid := by linarith
  have h1min : 0 < 1 + vMinus := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hsub_m : 0 < vPlus - vMid := by linarith
  have hsub_min : 0 < vPlus - vMinus := by linarith
  have hC_nn : 0 ≤ 2 * ε * (1 + vPlus) * (vPlus - vMid) := by positivity
  have hrew : case2Tau3 vMinus vMid vPlus ε =
      (2 * ε * (1 + vPlus) * (vPlus - vMid)) * ((1 + vMinus) / (vPlus - vMinus)) ^ 2 := by
    rw [case2Tau3_def, case2Tau2_def]; field_simp [h1m.ne', hsub_m.ne', hsub_min.ne']
  rw [hrew, Real.sqrt_mul hC_nn, Real.sqrt_sq (div_pos h1min hsub_min).le, mul_div_assoc]

/-- In Subcase 2.1 (`vMinus < vPlus`), `charCurve1 (-ε) vMinus τ < case2PenetrationX vMid vPlus ε τ`
holds for `τ ≥ 0` if and only if `τ < case2Tau3 vMinus vMid vPlus ε`. -/
theorem charCurve1_lt_case2PenetrationX_iff_lt_tau3 {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : -1 < vMid) (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vMinus τ < case2PenetrationX vMid vPlus ε τ ↔
      τ < case2Tau3 vMinus vMid vPlus ε := by
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv2
  rw [charCurve1_lt_case2PenetrationX_iff (by linarith) hvMid (hv1.trans hv2) hε hτ,
    ← lt_div_iff₀ hsub, ← sqrt_case2Tau3_eq hvMid hv1 hv2 hε.le]
  have hτ3_nn : 0 ≤ case2Tau3 vMinus vMid vPlus ε := by
    rw [case2Tau3_def, case2Tau2_def]
    have : 0 < 1 + vMinus := by linarith
    have : 0 < 1 + vMid := by linarith
    have : 0 < 1 + vPlus := by linarith
    have : 0 < vPlus - vMid := by linarith
    positivity
  refine ⟨fun h ↦ ?_, fun h ↦ Real.sqrt_lt_sqrt hτ h⟩
  nlinarith [Real.sq_sqrt hτ, Real.sq_sqrt hτ3_nn, Real.sqrt_nonneg τ,
    Real.sqrt_nonneg (case2Tau3 vMinus vMid vPlus ε)]

/-- The rarefaction tail `charCurve1 (-ε) vMinus` passes through `case2X3` at `case2Tau3`. -/
theorem charCurve1_minus_at_tau3 (vMinus vMid vPlus ε : ℝ) :
    charCurve1 (-ε) vMinus (case2Tau3 vMinus vMid vPlus ε) = case2X3 vMinus vMid vPlus ε := by
  rw [charCurve1_def, case2X3_def]

/-- Full overtaking identity `case2PenetrationX vMid vPlus ε τ_{*3} = case2X3 vMinus vMid vPlus ε`
in Subcase 2.1. -/
theorem case2PenetrationX_at_tau3 {vMinus vMid vPlus ε : ℝ} (hvMid : -1 < vMid)
    (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 < ε) :
    case2PenetrationX vMid vPlus ε (case2Tau3 vMinus vMid vPlus ε) =
      case2X3 vMinus vMid vPlus ε := by
  have hτ3_nn : 0 ≤ case2Tau3 vMinus vMid vPlus ε := by
    rw [case2Tau3_def, case2Tau2_def]
    have : 0 < 1 + vMinus := by linarith
    have : 0 < 1 + vMid := by linarith
    have : 0 < 1 + vPlus := by linarith
    have : 0 < vPlus - vMid := by linarith
    positivity
  have h1p : 0 < 1 + vPlus := by linarith
  have h1min : 0 < 1 + vMinus := by linarith
  have hsub : 0 < vPlus - vMinus := sub_pos.mpr hv2
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hsum : Real.sqrt (case2Tau3 vMinus vMid vPlus ε) + C =
      C * (1 + vPlus) / (vPlus - vMinus) := by
    rw [sqrt_case2Tau3_eq hvMid hv1 hv2 hε.le]; dsimp only [C]; field_simp [hsub.ne']; ring
  have hsq : Real.sqrt (case2Tau3 vMinus vMid vPlus ε) ^ 2 = case2Tau3 vMinus vMid vPlus ε :=
    Real.sq_sqrt hτ3_nn
  have hC_rel : C ^ 2 / (vPlus - vMinus) ^ 2 =
      case2Tau3 vMinus vMid vPlus ε / (1 + vMinus) ^ 2 := by
    have h2 := sqrt_case2Tau3_eq hvMid hv1 hv2 hε.le
    change Real.sqrt (case2Tau3 vMinus vMid vPlus ε) = C * (1 + vMinus) / (vPlus - vMinus) at h2
    have hsq2 : Real.sqrt (case2Tau3 vMinus vMid vPlus ε) ^ 2 =
        (C * (1 + vMinus) / (vPlus - vMinus)) ^ 2 := congrArg (fun z ↦ z ^ 2) h2
    rw [hsq] at hsq2
    field_simp [h1min.ne', hsub.ne'] at hsq2 ⊢; linarith
  rw [case2PenetrationX_def, case2X3_def]
  change -ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt (case2Tau3 vMinus vMid vPlus ε) + C) ^ 2 = _
  rw [hsum]
  have hsim : 1 / (1 + vPlus) ^ 2 * (C * (1 + vPlus) / (vPlus - vMinus)) ^ 2 =
      C ^ 2 / (vPlus - vMinus) ^ 2 := by field_simp [h1p.ne', hsub.ne']
  rw [hsim, hC_rel]

/-- Value of `case2Shock3X` at the third interaction time `case2Tau3`. -/
@[simp] theorem case2Shock3X_at_tau3 (vMinus vMid vPlus ε : ℝ) :
    case2Shock3X vMinus vMid vPlus ε (case2Tau3 vMinus vMid vPlus ε) =
      case2X3 vMinus vMid vPlus ε := by
  simp [case2Shock3X_def]

/-- Exact mass-conservation identity `case2Shock3X vMinus vMid vPlus ε τ =
case1Shock3X vMinus vMid vPlus ε τ` in Subcase 2.1 (`-1 < vMid`, `vMid < vMinus`,
`vMinus < vPlus`). -/
theorem case2Shock3X_eq_case1Shock3X {vMinus vMid vPlus : ℝ} (ε τ : ℝ)
    (hvMid : -1 < vMid) (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) :
    case2Shock3X vMinus vMid vPlus ε τ = case1Shock3X vMinus vMid vPlus ε τ := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1min : 1 + vMinus ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hsub_m : vPlus - vMid ≠ 0 := by linarith
  have hsub_min : vPlus - vMinus ≠ 0 := by linarith
  rw [case2Shock3X_def, case2X3_def, case2Tau3_def, case2Tau2_def,
    case1Shock3X_def, case1X2_def, case1Tau2_def]
  field_simp [h1m, h1min, h1p, hsub_m, hsub_min]; ring

/-- Physical-time ODE `dx/dt = 1 / ((1 + vPlus) * (1 + vMinus) * h(t))` for `case2Shock3X`. -/
theorem hasDerivAt_case2Shock3X_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ case2Shock3X vMinus vMid vPlus ε (rescaledTime σ s))
      (1 / ((1 + vPlus) * (1 + vMinus) * dampingFactor σ t)) t := by
  have hd := (((hasDerivAt_rescaledTime hσ t).sub_const
    (case2Tau3 vMinus vMid vPlus ε)).div_const ((1 + vPlus) * (1 + vMinus))).const_add
    (case2X3 vMinus vMid vPlus ε)
  exact hd.congr_deriv (by rw [inv_eq_one_div, div_div, mul_comm])

/-- Strict separation `case2Shock3X vMinus vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ` for all
`τ ≥ case2Tau3` in Subcase 2.1 (`0 < vMid < vMinus < vPlus`, `0 < ε`). -/
theorem case2Shock3X_lt_j2Star3Curve {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 < ε)
    (hτ : case2Tau3 vMinus vMid vPlus ε ≤ τ) :
    case2Shock3X vMinus vMid vPlus ε τ < j2Star3Curve vMid vPlus ε τ := by
  have hvMinus : 0 < vMinus := hvMid.trans hv1
  have hvp : 0 < vPlus := hvMinus.trans hv2
  have hτ23 := case2Tau2_lt_case2Tau3 hvMid hv1 hv2 hε
  have h_at_3 : case2X3 vMinus vMid vPlus ε <
      j2Star3Curve vMid vPlus ε (case2Tau3 vMinus vMid vPlus ε) := by
    rw [← case2PenetrationX_at_tau3 (by linarith) hv1 hv2 hε]
    exact case2PenetrationX_lt_j2Star3Curve hvMid (hv1.trans hv2) hε hτ23.le
  have hslope : (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) ≤
      (τ - case2Tau3 vMinus vMid vPlus ε) / (1 + vPlus) := by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · simp
    · exact (div_lt_div_of_pos_left (sub_pos.mpr hlt) (by linarith) (by nlinarith)).le
  have hj2_split : j2Star3Curve vMid vPlus ε τ =
      j2Star3Curve vMid vPlus ε (case2Tau3 vMinus vMid vPlus ε) +
        (τ - case2Tau3 vMinus vMid vPlus ε) / (1 + vPlus) := by
    simp only [j2Star3Curve_def]; ring
  rw [case2Shock3X_def, hj2_split]; linarith

/-- Subcase 2.2 (`0 < vMid < vPlus ≤ vMinus`): the penetrating shock never overtakes the tail
`charCurve1 (-ε) vMinus τ` in finite time. -/
theorem charCurve1_minus_lt_case2PenetrationX_of_vPlus_le {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv : vMid < vPlus) (hle : vPlus ≤ vMinus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vMinus τ < case2PenetrationX vMid vPlus ε τ := by
  have hvMinus : 0 < vMinus := (hvMid.trans hv).trans_le hle
  rw [charCurve1_lt_case2PenetrationX_iff (by linarith) (by linarith) hv hε hτ]
  have hnonpos : Real.sqrt τ * (vPlus - vMinus) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg τ) (sub_nonpos.mpr hle)
  have hpos : 0 < Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid)) * (1 + vMinus) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hv)))
      (by linarith)
  linarith

/-- The penetrating shock stays strictly to the right of the asymptotic characteristic ray
`charCurve1 (-ε) vPlus τ` for all `τ ≥ 0`. -/
theorem charCurve1_plus_lt_case2PenetrationX {vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vPlus τ < case2PenetrationX vMid vPlus ε τ :=
  charCurve1_minus_lt_case2PenetrationX_of_vPlus_le hvMid hv le_rfl hε hτ

/-- Asymptotic similarity-speed convergence `case2PenetrationX vMid vPlus ε τ / τ →
1 / (1 + vPlus) ^ 2` and `(case2PenetrationX - charCurve1 (-ε) vPlus τ) / τ → 0` as `τ → +∞`,
together with state convergence `V(τ) → vPlus`. -/
theorem tendsto_case2Penetration_asymptotics {vMid vPlus ε : ℝ}
    (hvMid : -1 < vMid) (hv : vMid < vPlus) (hε : 0 < ε) :
    Tendsto (fun τ ↦ case2PenetrationX vMid vPlus ε τ / τ) atTop (𝓝 (1 / (1 + vPlus) ^ 2)) ∧
    Tendsto (fun τ ↦ (case2PenetrationX vMid vPlus ε τ - charCurve1 (-ε) vPlus τ) / τ)
      atTop (𝓝 0) ∧
    Tendsto (fun τ ↦ rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ)
      atTop (𝓝 vPlus) := by
  have h1p : 0 < 1 + vPlus := by linarith
  let C := Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))
  have hinv_τ : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv_sqrt : Tendsto (fun τ : ℝ ↦ (Real.sqrt τ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hev_pos : ∀ᶠ τ : ℝ in atTop, 0 < τ := eventually_gt_atTop 0
  have h1 : Tendsto (fun τ ↦ case2PenetrationX vMid vPlus ε τ / τ) atTop
      (𝓝 (1 / (1 + vPlus) ^ 2)) := by
    have heq : (fun τ ↦ case2PenetrationX vMid vPlus ε τ / τ) =ᶠ[atTop]
        fun τ ↦ -ε * τ⁻¹ + 1 / (1 + vPlus) ^ 2 * (1 + C * (Real.sqrt τ)⁻¹) ^ 2 := by
      filter_upwards [hev_pos] with τ hτ
      have hs_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
      rw [case2PenetrationX_def]
      change (-ε + 1 / (1 + vPlus) ^ 2 * (Real.sqrt τ + C) ^ 2) / τ = _
      have hsq_div : (Real.sqrt τ + C) ^ 2 / τ = (1 + C * (Real.sqrt τ)⁻¹) ^ 2 := by
        calc (Real.sqrt τ + C) ^ 2 / τ
            = (Real.sqrt τ + C) ^ 2 / Real.sqrt τ ^ 2 := by rw [hsq]
          _ = ((Real.sqrt τ + C) / Real.sqrt τ) ^ 2 := (div_pow _ _ _).symm
          _ = (1 + C * (Real.sqrt τ)⁻¹) ^ 2 := by
              congr 1; rw [add_div, div_self hs_ne, div_eq_mul_inv]
      rw [add_div, mul_div_assoc, hsq_div, div_eq_mul_inv]
    have hlim : Tendsto (fun τ ↦ -ε * τ⁻¹ +
        1 / (1 + vPlus) ^ 2 * (1 + C * (Real.sqrt τ)⁻¹) ^ 2) atTop
        (𝓝 (-ε * 0 + 1 / (1 + vPlus) ^ 2 * (1 + C * 0) ^ 2)) :=
      (tendsto_const_nhds.mul hinv_τ).add (tendsto_const_nhds.mul
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_sqrt)).pow 2))
    rw [tendsto_congr' heq]; simpa using hlim
  have h2 : Tendsto (fun τ ↦ (case2PenetrationX vMid vPlus ε τ - charCurve1 (-ε) vPlus τ) / τ)
      atTop (𝓝 0) := by
    have heq : (fun τ ↦ (case2PenetrationX vMid vPlus ε τ - charCurve1 (-ε) vPlus τ) / τ) =ᶠ[atTop]
        fun τ ↦ case2PenetrationX vMid vPlus ε τ / τ - ((-ε) * τ⁻¹ + 1 / (1 + vPlus) ^ 2) := by
      filter_upwards [hev_pos] with τ hτ
      rw [charCurve1_def]; field_simp [hτ.ne', h1p.ne']
    rw [tendsto_congr' heq]
    have hsub : Tendsto (fun τ ↦ case2PenetrationX vMid vPlus ε τ / τ -
        ((-ε) * τ⁻¹ + 1 / (1 + vPlus) ^ 2)) atTop
        (𝓝 (1 / (1 + vPlus) ^ 2 - ((-ε) * 0 + 1 / (1 + vPlus) ^ 2))) :=
      h1.sub ((tendsto_const_nhds.mul hinv_τ).add tendsto_const_nhds)
    simpa using hsub
  have h3 : Tendsto (fun τ ↦ rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ)
      atTop (𝓝 vPlus) := by
    have heq : (fun τ ↦ rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ) =ᶠ[atTop]
        fun τ ↦ vPlus - (1 + vPlus) * C * (Real.sqrt τ + C)⁻¹ := by
      filter_upwards [hev_pos] with τ hτ
      have hsub := vPlus_sub_rarefactionStateV_case2PenetrationX hvMid hv hε hτ.le
      change vPlus - _ = (1 + vPlus) * C / (Real.sqrt τ + C) at hsub
      rw [div_eq_mul_inv] at hsub; linarith
    have hlim : Tendsto (fun τ ↦ vPlus - (1 + vPlus) * C * (Real.sqrt τ + C)⁻¹) atTop
        (𝓝 (vPlus - (1 + vPlus) * C * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.atTop_add tendsto_const_nhds)))
    rw [tendsto_congr' heq]; simpa using hlim
  exact ⟨h1, h2, h3⟩

/-! ### 4. Unified Case 2 Rarefaction Boundary Curves -/

/-- Right boundary curve of the left 1-rarefaction wave `R₁^(-)` in Case 2 (`vMid < vMinus`):
follows the rarefaction head `charCurve1 (-ε) vMid τ` before `case2Tau2`, the curved penetrating
shock `case2PenetrationX` during penetration, and the straight exit shock `case2Shock3X` after
`case2Tau3` when `vMinus < vPlus`. -/
def case2RightOfRareCurve (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  if τ < case2Tau2 vMid vPlus ε then charCurve1 (-ε) vMid τ
  else if vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ then
    case2Shock3X vMinus vMid vPlus ε τ
  else case2PenetrationX vMid vPlus ε τ

/-- Left boundary curve of the surviving 1-rarefaction fan in Case 2 (`vMid < vMinus`), given by
`min (charCurve1 (-ε) vMinus τ) (case2RightOfRareCurve vMinus vMid vPlus ε τ)`. -/
def case2LeftOfRareCurve (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  min (charCurve1 (-ε) vMinus τ) (case2RightOfRareCurve vMinus vMid vPlus ε τ)

/-- Explicit formula for `case2RightOfRareCurve`. -/
theorem case2RightOfRareCurve_def (vMinus vMid vPlus ε τ : ℝ) :
    case2RightOfRareCurve vMinus vMid vPlus ε τ =
      if τ < case2Tau2 vMid vPlus ε then charCurve1 (-ε) vMid τ
      else if vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ then
        case2Shock3X vMinus vMid vPlus ε τ
      else case2PenetrationX vMid vPlus ε τ := by rfl

/-- Explicit formula for `case2LeftOfRareCurve`. -/
theorem case2LeftOfRareCurve_def (vMinus vMid vPlus ε τ : ℝ) :
    case2LeftOfRareCurve vMinus vMid vPlus ε τ =
      min (charCurve1 (-ε) vMinus τ) (case2RightOfRareCurve vMinus vMid vPlus ε τ) := by rfl

private lemma case2Shock3X_le_charCurve1_minus {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus)
    (hτ : case2Tau3 vMinus vMid vPlus ε ≤ τ) :
    case2Shock3X vMinus vMid vPlus ε τ ≤ charCurve1 (-ε) vMinus τ := by
  have hvMinus : 0 < vMinus := hvMid.trans hv1
  rw [case2Shock3X_def, ← charCurve1_minus_at_tau3 vMinus vMid vPlus ε, charCurve1_def,
    charCurve1_def]
  have hslope : (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) ≤
      (τ - case2Tau3 vMinus vMid vPlus ε) / (1 + vMinus) ^ 2 := by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · simp
    · exact (div_lt_div_of_pos_left (sub_pos.mpr hlt) (sq_pos_of_pos (by linarith))
        (by nlinarith)).le
  have hsplit : -ε + τ / (1 + vMinus) ^ 2 =
      (-ε + case2Tau3 vMinus vMid vPlus ε / (1 + vMinus) ^ 2) +
        (τ - case2Tau3 vMinus vMid vPlus ε) / (1 + vMinus) ^ 2 := by ring
  rw [hsplit]; linarith

/-- Before full overtaking (`¬ (vMinus < vPlus ∧ case2Tau3 ≤ τ)`), the left boundary of the Case 2
rarefaction fan coincides with the left characteristic ray `charCurve1 (-ε) vMinus τ`. -/
theorem case2Left_eq_charCurve1_before {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hnot3 : ¬ (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ)) :
    case2LeftOfRareCurve vMinus vMid vPlus ε τ = charCurve1 (-ε) vMinus τ := by
  rw [case2LeftOfRareCurve_def, min_eq_left_iff, case2RightOfRareCurve_def]
  by_cases hτ2 : τ < case2Tau2 vMid vPlus ε
  · simp only [hτ2, ↓reduceIte]
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · exact (charCurve1_lt_charCurve1 (by linarith) hv1 hτ_pos).le
  · simp only [hτ2, hnot3, ↓reduceIte]
    by_cases hv2 : vMinus < vPlus
    · have hlt3 : τ < case2Tau3 vMinus vMid vPlus ε :=
        lt_of_not_ge fun hge ↦ hnot3 ⟨hv2, hge⟩
      exact ((charCurve1_lt_case2PenetrationX_iff_lt_tau3 (by linarith) hv1 hv2 hε hτ).mpr hlt3).le
    · exact (charCurve1_minus_lt_case2PenetrationX_of_vPlus_le hvMid hv (not_lt.mp hv2) hε hτ).le

/-- After full overtaking in Subcase 2.1 (`vMinus < vPlus` and `case2Tau3 ≤ τ`), both boundaries of
the Case 2 rarefaction fan collapse onto `case2Shock3X`. -/
theorem case2Left_eq_right_after_tau3 {vMinus vMid vPlus ε τ : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv2 : vMinus < vPlus) (hε : 0 < ε)
    (hτ3 : case2Tau3 vMinus vMid vPlus ε ≤ τ) :
    case2LeftOfRareCurve vMinus vMid vPlus ε τ = case2Shock3X vMinus vMid vPlus ε τ ∧
      case2RightOfRareCurve vMinus vMid vPlus ε τ = case2Shock3X vMinus vMid vPlus ε τ := by
  have hτ2 : ¬ τ < case2Tau2 vMid vPlus ε :=
    not_lt.mpr ((case2Tau2_lt_case2Tau3 hvMid hv1 hv2 hε).le.trans hτ3)
  have hR : case2RightOfRareCurve vMinus vMid vPlus ε τ = case2Shock3X vMinus vMid vPlus ε τ := by
    simp [case2RightOfRareCurve_def, hτ2, hv2, hτ3]
  refine ⟨?_, hR⟩
  rw [case2LeftOfRareCurve_def, hR]
  exact min_eq_right (case2Shock3X_le_charCurve1_minus hvMid hv1 hv2 hτ3)

/-- Positivity of `τ`, spatial lower bound `-ε < x`, and state bounds `vMid ≤ V ≤ vMinus` throughout
the open Case 2 rarefaction sector `case2LeftOfRareCurve ≤ x < case2RightOfRareCurve`. -/
theorem rarefactionStateV_bounds_in_case2Fan {vMinus vMid vPlus ε x τ : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv : vMid < vPlus) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hxL : case2LeftOfRareCurve vMinus vMid vPlus ε τ ≤ x)
    (hxR : x < case2RightOfRareCurve vMinus vMid vPlus ε τ) :
    0 < τ ∧ -ε < x ∧ vMid ≤ rarefactionStateV (-ε) x τ ∧
      rarefactionStateV (-ε) x τ ≤ vMinus := by
  by_cases h3 : vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ
  · obtain ⟨hL_eq, hR_eq⟩ := case2Left_eq_right_after_tau3 hvMid hv1 h3.1 hε h3.2
    linarith
  · rw [case2Left_eq_charCurve1_before hvMid hv1 hv hε hτ h3] at hxL
    have hτ_pos : 0 < τ := by
      rcases eq_or_lt_of_le hτ with rfl | hp
      · have h0 : case2RightOfRareCurve vMinus vMid vPlus ε 0 = -ε := by
          simp [case2RightOfRareCurve_def, case2Tau2_pos hvMid hv hε]
        rw [h0] at hxR; simp at hxL; linarith
      · exact hp
    have hx_gt : -ε < x := by
      have h1min : 0 < 1 + vMinus := by linarith
      have hc_gt : -ε < charCurve1 (-ε) vMinus τ := by
        rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos h1min)]
      exact hc_gt.trans_le hxL
    by_cases hτ2 : τ < case2Tau2 vMid vPlus ε
    · have hR_eq : case2RightOfRareCurve vMinus vMid vPlus ε τ = charCurve1 (-ε) vMid τ := by
        simp [case2RightOfRareCurve_def, hτ2]
      rw [hR_eq] at hxR
      have hb := rarefactionStateV_bounds hxL hxR.le hvMid.le hv1.le hτ_pos
      exact ⟨hτ_pos, hx_gt, hb.1, hb.2⟩
    · have hR_eq : case2RightOfRareCurve vMinus vMid vPlus ε τ =
          case2PenetrationX vMid vPlus ε τ := by
        simp [case2RightOfRareCurve_def, hτ2, h3]
      rw [hR_eq] at hxR
      let Vp := rarefactionStateV (-ε) (case2PenetrationX vMid vPlus ε τ) τ
      have hVp_ge : vMid ≤ Vp :=
        vMid_le_rarefactionStateV_case2PenetrationX hvMid hv hε (not_lt.mp hτ2)
      have hxR_char : x ≤ charCurve1 (-ε) Vp τ := by
        rw [charCurve1_rarefactionStateV_case2PenetrationX (by linarith) hv hε hτ_pos]
        exact hxR.le
      have hVp_le : Vp ≤ vMinus := by
        have hc_lt : charCurve1 (-ε) vMinus τ < charCurve1 (-ε) Vp τ := hxL.trans_lt (by
          rwa [charCurve1_rarefactionStateV_case2PenetrationX (by linarith) hv hε hτ_pos])
        by_contra hgt; push Not at hgt
        have hrev := charCurve1_lt_charCurve1 (x₀ := -ε) (by linarith : -1 < vMinus) hgt hτ_pos
        linarith
      have hb := rarefactionStateV_bounds hxL hxR_char (hvMid.le.trans hVp_ge) hVp_le hτ_pos
      exact ⟨hτ_pos, hx_gt, hVp_ge.trans hb.1, hb.2⟩

/-- Continuity of `τ ↦ case2RightOfRareCurve vMinus vMid vPlus ε τ` on `[0, ∞)` when
`0 < vMid`, `vMid < vMinus`, `vMid < vPlus`, `0 < ε`. -/
theorem continuousOn_case2RightOfRareCurve {vMinus vMid vPlus ε : ℝ}
    (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv : vMid < vPlus) (hε : 0 < ε) :
    ContinuousOn (case2RightOfRareCurve vMinus vMid vPlus ε) (Set.Ici 0) := by
  have hc_mid : Continuous (charCurve1 (-ε) vMid) := by
    have hfn : charCurve1 (-ε) vMid = fun τ ↦ -ε + τ / (1 + vMid) ^ 2 :=
      funext fun τ ↦ charCurve1_def (-ε) vMid τ
    rw [hfn]; exact continuous_const.add (continuous_id.div_const _)
  have hc_pen : Continuous (case2PenetrationX vMid vPlus ε) := by
    have hfn : case2PenetrationX vMid vPlus ε = fun τ ↦ -ε + 1 / (1 + vPlus) ^ 2 *
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2 :=
      funext fun τ ↦ case2PenetrationX_def vMid vPlus ε τ
    rw [hfn]
    exact continuous_const.add (continuous_const.mul
      ((Real.continuous_sqrt.add continuous_const).pow 2))
  have hc_s3 : Continuous (case2Shock3X vMinus vMid vPlus ε) := by
    have hfn : case2Shock3X vMinus vMid vPlus ε = fun τ ↦ case2X3 vMinus vMid vPlus ε +
        (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) :=
      funext fun τ ↦ case2Shock3X_def vMinus vMid vPlus ε τ
    rw [hfn]
    exact continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  let inner : ℝ → ℝ := fun τ ↦
    if vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ then
      case2Shock3X vMinus vMid vPlus ε τ
    else case2PenetrationX vMid vPlus ε τ
  have hc_inner : Continuous inner := by
    by_cases hv2 : vMinus < vPlus
    · have hfn : inner = fun τ ↦ if case2Tau3 vMinus vMid vPlus ε ≤ τ then
          case2Shock3X vMinus vMid vPlus ε τ else case2PenetrationX vMid vPlus ε τ :=
        funext fun τ ↦ by simp [inner, hv2]
      rw [hfn]
      refine Continuous.if_le hc_s3 hc_pen continuous_const continuous_id ?_
      rintro τ rfl
      rw [case2Shock3X_at_tau3, case2PenetrationX_at_tau3 (by linarith) hv1 hv2 hε]
    · have hfn : inner = case2PenetrationX vMid vPlus ε :=
        funext fun τ ↦ by simp [inner, hv2]
      rw [hfn]; exact hc_pen
  have hc_all : Continuous (case2RightOfRareCurve vMinus vMid vPlus ε) := by
    have hfn : case2RightOfRareCurve vMinus vMid vPlus ε = fun τ ↦
        if τ ≤ case2Tau2 vMid vPlus ε then charCurve1 (-ε) vMid τ else inner τ := by
      ext τ; rw [case2RightOfRareCurve_def]
      rcases lt_trichotomy τ (case2Tau2 vMid vPlus ε) with hlt | rfl | hgt
      · simp [hlt, hlt.le]
      · simp only [lt_irrefl, ↓reduceIte, le_rfl]
        by_cases hv2 : vMinus < vPlus
        · have hnot3 : ¬ case2Tau3 vMinus vMid vPlus ε ≤ case2Tau2 vMid vPlus ε :=
            not_le.mpr (case2Tau2_lt_case2Tau3 hvMid hv1 hv2 hε)
          simp only [hv2, hnot3, and_false, ↓reduceIte]
          rw [charCurve1_at_case2Tau2, case2PenetrationX_at_tau2 (by linarith) hv hε.le]
        · simp only [hv2, false_and, ↓reduceIte]
          rw [charCurve1_at_case2Tau2, case2PenetrationX_at_tau2 (by linarith) hv hε.le]
      · simp [not_lt.mpr hgt.le, not_le.mpr hgt, inner]
    rw [hfn]
    refine Continuous.if_le hc_mid hc_inner continuous_id continuous_const ?_
    rintro τ rfl
    by_cases hv2 : vMinus < vPlus
    · have hnot3 : ¬ case2Tau3 vMinus vMid vPlus ε ≤ case2Tau2 vMid vPlus ε :=
        not_le.mpr (case2Tau2_lt_case2Tau3 hvMid hv1 hv2 hε)
      simp only [inner, hv2, hnot3, and_false, ↓reduceIte]
      rw [charCurve1_at_case2Tau2, case2PenetrationX_at_tau2 (by linarith) hv hε.le]
    · simp only [inner, hv2, false_and, ↓reduceIte]
      rw [charCurve1_at_case2Tau2, case2PenetrationX_at_tau2 (by linarith) hv hε.le]
  exact hc_all.continuousOn

/-- Borel measurability of `case2RightOfRareCurve vMinus vMid vPlus ε`. -/
theorem measurable_case2RightOfRareCurve (vMinus vMid vPlus ε : ℝ) :
    Measurable (case2RightOfRareCurve vMinus vMid vPlus ε) := by
  have mc : Measurable (charCurve1 (-ε) vMid) := by
    have hfn : charCurve1 (-ε) vMid = fun τ ↦ -ε + τ / (1 + vMid) ^ 2 :=
      funext fun τ ↦ charCurve1_def (-ε) vMid τ
    rw [hfn]; exact measurable_const.add (measurable_id.div_const _)
  have ms : Measurable (case2Shock3X vMinus vMid vPlus ε) := by
    have hfn : case2Shock3X vMinus vMid vPlus ε = fun τ ↦ case2X3 vMinus vMid vPlus ε +
        (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) :=
      funext fun τ ↦ case2Shock3X_def vMinus vMid vPlus ε τ
    rw [hfn]; exact measurable_const.add ((measurable_id.sub_const _).div_const _)
  have mp : Measurable (case2PenetrationX vMid vPlus ε) := by
    have hfn : case2PenetrationX vMid vPlus ε = fun τ ↦ -ε + 1 / (1 + vPlus) ^ 2 *
        (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2 :=
      funext fun τ ↦ case2PenetrationX_def vMid vPlus ε τ
    rw [hfn]
    exact measurable_const.add (measurable_const.mul
      ((Real.continuous_sqrt.measurable.add_const _).pow_const 2))
  have hfn : case2RightOfRareCurve vMinus vMid vPlus ε = fun τ ↦
      if τ < case2Tau2 vMid vPlus ε then charCurve1 (-ε) vMid τ
      else if vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ then
        case2Shock3X vMinus vMid vPlus ε τ
      else case2PenetrationX vMid vPlus ε τ :=
    funext fun τ ↦ case2RightOfRareCurve_def vMinus vMid vPlus ε τ
  rw [hfn]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) mc ?_
  by_cases hv2 : vMinus < vPlus
  · simp_rw [show ∀ τ, (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ τ) ↔
      case2Tau3 vMinus vMid vPlus ε ≤ τ from fun _ ↦ and_iff_right hv2]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) ms mp
  · simp only [hv2, false_and, ↓reduceIte]
    exact mp

/-- Borel measurability of `case2LeftOfRareCurve vMinus vMid vPlus ε`. -/
theorem measurable_case2LeftOfRareCurve (vMinus vMid vPlus ε : ℝ) :
    Measurable (case2LeftOfRareCurve vMinus vMid vPlus ε) := by
  have mc : Measurable (charCurve1 (-ε) vMinus) := by
    have hfn : charCurve1 (-ε) vMinus = fun τ ↦ -ε + τ / (1 + vMinus) ^ 2 :=
      funext fun τ ↦ charCurve1_def (-ε) vMinus τ
    rw [hfn]; exact measurable_const.add (measurable_id.div_const _)
  have hfn : case2LeftOfRareCurve vMinus vMid vPlus ε = fun τ ↦
      min (charCurve1 (-ε) vMinus τ) (case2RightOfRareCurve vMinus vMid vPlus ε τ) :=
    funext fun τ ↦ case2LeftOfRareCurve_def vMinus vMid vPlus ε τ
  rw [hfn]; exact mc.min (measurable_case2RightOfRareCurve vMinus vMid vPlus ε)

end Papers.arxiv_2607_29029
