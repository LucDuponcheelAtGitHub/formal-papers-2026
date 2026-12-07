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

public import Papers.arxiv_2607_29029.ShockKinematics
public import Papers.arxiv_2607_29029.WeakFormulation

/-!
# Global Explicit Spacetime Solutions for Classical Right-Shock Interactions

Constructs the global explicit spacetime solution `(classicalShockSolV, classicalShockSolW)` of
the perturbed Riemann problem for the nonautonomous Langmuir chromatography system across the
entire regime `0 < vMinus`, `0 < vMid`, `vMid < vPlus` (`0 < ε`), proves its exact initial-value
trace, post-interaction wave-zone formulas, pointwise $\epsilon$-independent bounds, and joint
local boundedness/measurability, and packages its components as locally finite signed Radon
measures `(classicalShockSolVMeasure, classicalShockSolWMeasure)` on `ClosedUpperHalfPlane` under
standard Lean axioms.

The unified construction covers all subregimes without gaps:
- **Case 1** (`0 < vMinus < vMid < vPlus`) and the equality boundary `0 < vMinus = vMid < vPlus`.
- **Case 2, Subcase 2.1** (`0 < vMid < vMinus < vPlus`), with curved shock penetration of
  $R_1^{(-)}$ followed by full overtaking at $\tau_{\ast 3}$.
- **Case 2, Subcase 2.2** (`0 < vMid < vPlus ≤ vMinus`, including `vPlus = vMinus`), with
  all-time curved shock penetration approaching the characteristic ray of `vPlus`.

## Main declarations

* `Papers.arxiv_2607_29029.classicalShockAuxV`, `Papers.arxiv_2607_29029.classicalShockAuxW`,
  `Papers.arxiv_2607_29029.classicalShockSolV`, `Papers.arxiv_2607_29029.classicalShockSolW`:
  auxiliary and physical global spacetime solutions (total in `ε : ℝ`).
* `Papers.arxiv_2607_29029.classicalShockSol_zero`,
  `Papers.arxiv_2607_29029.classicalShockSol_case1_post`,
  `Papers.arxiv_2607_29029.classicalShockSol_case21_post`,
  `Papers.arxiv_2607_29029.classicalShockSol_case22_post`: initial-trace and post-interaction
  wave-zone evaluation formulas.
* `Papers.arxiv_2607_29029.classicalShockSolV_bounds`,
  `Papers.arxiv_2607_29029.abs_classicalShockSolW_le`,
  `Papers.arxiv_2607_29029.isLocallyBoundedOnHalfPlane_classicalShockSolV`,
  `Papers.arxiv_2607_29029.isLocallyBoundedOnHalfPlane_classicalShockSolW`: pointwise bounds,
  joint Borel measurability, and compact-set local boundedness.
* `Papers.arxiv_2607_29029.classicalShockSolVMeasure`,
  `Papers.arxiv_2607_29029.classicalShockSolWMeasure`: locally finite signed Radon measures on
  `ClosedUpperHalfPlane`.

## Source correspondence

* Section 3 (Case 1) and Case 1 post-interaction solution (`main.tex`, line 367) — Case 1
  global solution construction and post-interaction profile.
* Case 2 pre-interaction solution (`main.tex`, line 438), Eq. (19) — Case 2 (Subcases 2.1 and 2.2)
  global solution construction and post-interaction profiles.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

/-! ### 1. Unified Global Spacetime Solution and Radon Measures -/

/-- Rescaled auxiliary first component `V(x, τ)` across Regime A (`0 < vMinus`, `0 < vMid`,
`vMid < vPlus`). -/
def classicalShockAuxV (vMinus vMid vPlus ε x τ : ℝ) : ℝ :=
  if vMinus < vMid then
    if τ < case1Tau2 vMinus vMid vPlus ε then
      if x < shockCurve1 (-ε) vMinus vMid τ then vMinus
      else if x < shockCurve1 ε vMid vPlus τ then vMid
      else vPlus
    else
      if x < case1Shock3X vMinus vMid vPlus ε τ then vMinus else vPlus
  else if vMinus = vMid then
    if x < shockCurve1 ε vMid vPlus τ then vMid else vPlus
  else
    if x < case2LeftOfRareCurve vMinus vMid vPlus ε τ then vMinus
    else if x < case2RightOfRareCurve vMinus vMid vPlus ε τ then rarefactionStateV (-ε) x τ
    else if τ < case2Tau2 vMid vPlus ε ∧ x < shockCurve1 ε vMid vPlus τ then vMid
    else vPlus

/-- Rescaled auxiliary second component `W(x, τ)` across Regime A (`0 < vMinus`, `0 < vMid`,
`vMid < vPlus`). -/
def classicalShockAuxW (vMinus wMinus vMid wMid vPlus wPlus ε x τ : ℝ) : ℝ :=
  if vMinus < vMid then
    if τ < shockRightTau1 vMid vPlus ε then
      if x < shockCurve1 (-ε) vMinus vMid τ then wMinus
      else if x < contactCurve2 (-ε) vMid τ then intermW1 vMinus wMinus vMid
      else if x < shockCurve1 ε vMid vPlus τ then wMid
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
    else if τ < case1Tau2 vMinus vMid vPlus ε then
      if x < shockCurve1 (-ε) vMinus vMid τ then wMinus
      else if x < shockCurve1 ε vMid vPlus τ then intermW1 vMinus wMinus vMid
      else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
    else
      if x < case1Shock3X vMinus vMid vPlus ε τ then wMinus
      else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
  else if vMinus = vMid then
    if τ < shockRightTau1 vMid vPlus ε then
      if x < contactCurve2 (-ε) vMid τ then wMinus
      else if x < shockCurve1 ε vMid vPlus τ then wMid
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
    else
      if x < shockCurve1 ε vMid vPlus τ then wMinus
      else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMid wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
  else
    if x < case2LeftOfRareCurve vMinus vMid vPlus ε τ then wMinus
    else if x < case2RightOfRareCurve vMinus vMid vPlus ε τ then
      wMinus / vMinus * rarefactionStateV (-ε) x τ
    else if τ < shockRightTau1 vMid vPlus ε then
      if x < contactCurve2 (-ε) vMid τ then intermW1 vMinus wMinus vMid
      else if x < shockCurve1 ε vMid vPlus τ then wMid
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
    else if τ < case2Tau2 vMid vPlus ε then
      if x < shockCurve1 ε vMid vPlus τ then intermW1 vMinus wMinus vMid
      else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus
    else
      if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
      else wPlus

/-- Global physical first component `v_ε(x, t)` of the perturbed Riemann solution for
`0 < vMinus`, `0 < vMid`, `vMid < vPlus`, defined totally for all `ε, x, t : ℝ` (returning `0`
outside `0 < ε ∧ 0 ≤ t`). -/
def classicalShockSolV (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) : ℝ :=
  if 0 < ε ∧ 0 ≤ t then
    dampingFactor σ t * classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ t)
  else 0

/-- Global physical second component `w_ε(x, t)` of the perturbed Riemann solution for
`0 < vMinus`, `0 < vMid`, `vMid < vPlus`, defined totally for all `ε, x, t : ℝ` (returning `0`
outside `0 < ε ∧ 0 ≤ t`). -/
def classicalShockSolW (σ : ℝ → ℝ) (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < ε ∧ 0 ≤ t then
    dampingFactor σ t *
      classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t)
  else 0

/-- Explicit formula for `classicalShockAuxV`. -/
theorem classicalShockAuxV_def (vMinus vMid vPlus ε x τ : ℝ) :
    classicalShockAuxV vMinus vMid vPlus ε x τ =
      if vMinus < vMid then
        if τ < case1Tau2 vMinus vMid vPlus ε then
          if x < shockCurve1 (-ε) vMinus vMid τ then vMinus
          else if x < shockCurve1 ε vMid vPlus τ then vMid
          else vPlus
        else
          if x < case1Shock3X vMinus vMid vPlus ε τ then vMinus else vPlus
      else if vMinus = vMid then
        if x < shockCurve1 ε vMid vPlus τ then vMid else vPlus
      else
        if x < case2LeftOfRareCurve vMinus vMid vPlus ε τ then vMinus
        else if x < case2RightOfRareCurve vMinus vMid vPlus ε τ then rarefactionStateV (-ε) x τ
        else if τ < case2Tau2 vMid vPlus ε ∧ x < shockCurve1 ε vMid vPlus τ then vMid
        else vPlus := by unfold classicalShockAuxV; rfl

/-- Explicit formula for `classicalShockAuxW`. -/
theorem classicalShockAuxW_def (vMinus wMinus vMid wMid vPlus wPlus ε x τ : ℝ) :
    classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x τ =
      if vMinus < vMid then
        if τ < shockRightTau1 vMid vPlus ε then
          if x < shockCurve1 (-ε) vMinus vMid τ then wMinus
          else if x < contactCurve2 (-ε) vMid τ then intermW1 vMinus wMinus vMid
          else if x < shockCurve1 ε vMid vPlus τ then wMid
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
        else if τ < case1Tau2 vMinus vMid vPlus ε then
          if x < shockCurve1 (-ε) vMinus vMid τ then wMinus
          else if x < shockCurve1 ε vMid vPlus τ then intermW1 vMinus wMinus vMid
          else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
        else
          if x < case1Shock3X vMinus vMid vPlus ε τ then wMinus
          else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
      else if vMinus = vMid then
        if τ < shockRightTau1 vMid vPlus ε then
          if x < contactCurve2 (-ε) vMid τ then wMinus
          else if x < shockCurve1 ε vMid vPlus τ then wMid
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
        else
          if x < shockCurve1 ε vMid vPlus τ then wMinus
          else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMid wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
      else
        if x < case2LeftOfRareCurve vMinus vMid vPlus ε τ then wMinus
        else if x < case2RightOfRareCurve vMinus vMid vPlus ε τ then
          wMinus / vMinus * rarefactionStateV (-ε) x τ
        else if τ < shockRightTau1 vMid vPlus ε then
          if x < contactCurve2 (-ε) vMid τ then intermW1 vMinus wMinus vMid
          else if x < shockCurve1 ε vMid vPlus τ then wMid
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
        else if τ < case2Tau2 vMid vPlus ε then
          if x < shockCurve1 ε vMid vPlus τ then intermW1 vMinus wMinus vMid
          else if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus
        else
          if x < j2Star3Curve vMid vPlus ε τ then intermW3 vMinus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus
          else wPlus := by unfold classicalShockAuxW; rfl

/-- Explicit formula for `classicalShockSolV`. -/
theorem classicalShockSolV_def (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) :
    classicalShockSolV σ vMinus vMid vPlus ε x t =
      if 0 < ε ∧ 0 ≤ t then
        dampingFactor σ t * classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ t)
      else 0 := by unfold classicalShockSolV; rfl

/-- Explicit formula for `classicalShockSolW`. -/
theorem classicalShockSolW_def (σ : ℝ → ℝ) (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      if 0 < ε ∧ 0 ≤ t then
        dampingFactor σ t *
          classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t)
      else 0 := by unfold classicalShockSolW; rfl

/-! #### Diagonal Specialization `w := v`, Initial Trace, Bounds, and Post-Interaction Profiles -/

private lemma classicalShockAuxV_eq_auxW_self {vMinus vMid vPlus ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε) (x τ : ℝ) :
    classicalShockAuxV vMinus vMid vPlus ε x τ =
      classicalShockAuxW vMinus vMinus vMid vMid vPlus vPlus ε x τ := by
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hw1 : intermW1 vMinus vMinus vMid = vMid := by
    rw [intermW1_def, mul_div_cancel_right₀ _ hvMinus.ne']
  have hw2 : intermW2 vMid vMid vPlus = vPlus := by
    rw [intermW2_def, mul_div_cancel_right₀ _ hvMid.ne']
  have hw3 : intermW3 vMinus vMinus vPlus = vPlus := by
    rw [intermW3_def, mul_div_cancel_right₀ _ hvMinus.ne']
  have hc_lt_s {τ₀ : ℝ} (hτ1 : τ₀ < shockRightTau1 vMid vPlus ε) :
      contactCurve2 (-ε) vMid τ₀ < shockCurve1 ε vMid vPlus τ₀ :=
    (contactCurve2_lt_shockCurve1_iff (by linarith) hvp).mpr hτ1
  rw [classicalShockAuxV_def, classicalShockAuxW_def, hw1, hw2, hw3, div_self hvMinus.ne', one_mul]
  rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    by_cases hτ1 : τ < shockRightTau1 vMid vPlus ε
    · have hτ2 : τ < case1Tau2 vMinus vMid vPlus ε :=
        hτ1.trans (shockRightTau1_lt_case1Tau2 hvMinus (by linarith) (hlt.trans hvPlus) hε)
      have hcs := hc_lt_s hτ1
      simp only [hτ1, hτ2, ↓reduceIte]
      split_ifs <;> first | rfl | linarith
    · simp only [hτ1, ↓reduceIte]
      split_ifs <;> rfl
  · rw [hw3]
    simp only [lt_irrefl, ↓reduceIte]
    by_cases hτ1 : τ < shockRightTau1 vMinus vPlus ε
    · have hcs := hc_lt_s hτ1
      simp only [hτ1, ↓reduceIte]
      split_ifs <;> first | rfl | linarith
    · simp only [hτ1, ↓reduceIte]
      split_ifs <;> rfl
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    by_cases hτ1 : τ < shockRightTau1 vMid vPlus ε
    · have hτ2 : τ < case2Tau2 vMid vPlus ε :=
        hτ1.trans (shockRightTau1_lt_case2Tau2 hvMid hvPlus hε)
      have hcs := hc_lt_s hτ1
      simp only [hτ1, hτ2, true_and, ↓reduceIte]
      split_ifs <;> first | rfl | linarith
    · by_cases hτ2 : τ < case2Tau2 vMid vPlus ε
      · simp only [hτ1, hτ2, true_and, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [hτ1, hτ2, false_and, ↓reduceIte]
        split_ifs <;> rfl

/-- Diagonal specialization `classicalShockSolV = classicalShockSolW` when `w := v`. -/
theorem classicalShockSolV_eq_solW_self (σ : ℝ → ℝ) {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε x t : ℝ) :
    classicalShockSolV σ vMinus vMid vPlus ε x t =
      classicalShockSolW σ vMinus vMinus vMid vMid vPlus vPlus ε x t := by
  rw [classicalShockSolV_def, classicalShockSolW_def]
  split_ifs with hεt
  · rw [classicalShockAuxV_eq_auxW_self hvMinus hvMid hvPlus hεt.1]
  · rfl

/-- Exact initial-value trace `(v_ε(x, 0), w_ε(x, 0)) = (perturbedInitV, perturbedInitW)` for all
`0 < vMinus`, `0 < vMid`, `vMid < vPlus`, `0 < ε`, and `x : ℝ`. -/
theorem classicalShockSol_zero (σ : ℝ → ℝ) {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ)
    {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ} (hvMinus : 0 < vMinus) (hvMid : 0 < vMid)
    (hvPlus : vMid < vPlus) (hε : 0 < ε) (x : ℝ) :
    classicalShockSolV σ vMinus vMid vPlus ε x 0 = perturbedInitV vMinus vMid vPlus ε x ∧
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x 0 =
        perturbedInitW wMinus wMid wPlus ε x := by
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hτ1 : 0 < shockRightTau1 vMid vPlus ε := shockRightTau1_pos hvMid.le hvp hε
  have hτ2_2 : 0 < case2Tau2 vMid vPlus ε := case2Tau2_pos hvMid hvPlus hε
  rw [classicalShockSolV_eq_solW_self σ hvMinus hvMid hvPlus, classicalShockSolW_def,
    classicalShockSolW_def, perturbedInitV_def, perturbedInitW_def]
  simp only [hε, le_refl, and_self, ↓reduceIte, dampingFactor_zero, rescaledTime_zero, one_mul]
  rw [classicalShockAuxW_def, classicalShockAuxW_def]
  rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
  · simp only [hlt, hτ1, ↓reduceIte, shockCurve1_zero, contactCurve2_zero]
    constructor <;> split_ifs <;> rfl
  · simp only [lt_irrefl, hτ1, ↓reduceIte, shockCurve1_zero, contactCurve2_zero]
    constructor <;> split_ifs <;> rfl
  · have hnot_lt : ¬ vMinus < vMid := not_lt.mpr hgt.le
    have hne : vMinus ≠ vMid := hgt.ne'
    have hR0 : case2RightOfRareCurve vMinus vMid vPlus ε 0 = -ε := by
      simp [case2RightOfRareCurve_def, hτ2_2]
    have hL0 : case2LeftOfRareCurve vMinus vMid vPlus ε 0 = -ε := by
      rw [case2LeftOfRareCurve_def, hR0, charCurve1_zero, min_self]
    simp only [hnot_lt, hne, hR0, hL0, hτ1, ↓reduceIte, shockCurve1_zero, contactCurve2_zero]
    constructor <;> split_ifs <;> rfl

/-- Post-interaction explicit wave-zone formula for Case 1 (`0 < vMinus ≤ vMid < vPlus`) whenever
`case1Tau2 vMinus vMid vPlus ε ≤ rescaledTime σ t` (`0 < ε`, `0 ≤ t`). -/
theorem classicalShockSol_case1_post (σ : ℝ → ℝ) {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ)
    {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ} (hvMinus : 0 < vMinus) (hvMid : 0 < vMid)
    (hle : vMinus ≤ vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hτ : case1Tau2 vMinus vMid vPlus ε ≤ rescaledTime σ t) :
    classicalShockSolV σ vMinus vMid vPlus ε x t =
      (if x < case1Shock3X vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * vMinus else dampingFactor σ t * vPlus) ∧
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      (if x < case1Shock3X vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * wMinus
      else if x < j2Star3Curve vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * intermW2 vMid wMid vPlus
      else dampingFactor σ t * wPlus) := by
  have hnot2 : ¬ rescaledTime σ t < case1Tau2 vMinus vMid vPlus ε := not_lt.mpr hτ
  have hnot1 : ¬ rescaledTime σ t < shockRightTau1 vMid vPlus ε := not_lt.mpr
    ((shockRightTau1_lt_case1Tau2 hvMinus (by linarith) (hle.trans_lt hvPlus) hε).le.trans hτ)
  rw [classicalShockSolV_def, classicalShockSolW_def, classicalShockAuxV_def,
    classicalShockAuxW_def]
  rcases lt_or_eq_of_le hle with hlt | rfl
  · simp only [hε, ht, and_self, hlt, hnot1, hnot2, ↓reduceIte]
    constructor <;> split_ifs <;> rfl
  · rw [case1Shock3X_eq_shockCurve1_of_eq ε (rescaledTime σ t) (by linarith) hvPlus]
    simp only [hε, ht, and_self, lt_irrefl, hnot1, ↓reduceIte]
    constructor <;> split_ifs <;> rfl

/-- Post-interaction explicit wave-zone formula for Case 2, Subcase 2.1
(`0 < vMid < vMinus < vPlus`) whenever `case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ t`. -/
theorem classicalShockSol_case21_post (σ : ℝ → ℝ) {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ)
    {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ} (hvMid : 0 < vMid) (hv1 : vMid < vMinus)
    (hv2 : vMinus < vPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hτ : case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ t) :
    classicalShockSolV σ vMinus vMid vPlus ε x t =
      (if x < case2Shock3X vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * vMinus else dampingFactor σ t * vPlus) ∧
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      (if x < case2Shock3X vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * wMinus
      else if x < j2Star3Curve vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * intermW2 vMid wMid vPlus
      else dampingFactor σ t * wPlus) := by
  have hnot_lt : ¬ vMinus < vMid := not_lt.mpr hv1.le
  have hne : vMinus ≠ vMid := hv1.ne'
  have hτ2_lt := case2Tau2_lt_case2Tau3 hvMid hv1 hv2 hε
  have hnot2 : ¬ rescaledTime σ t < case2Tau2 vMid vPlus ε := not_lt.mpr (hτ2_lt.le.trans hτ)
  have hnot1 : ¬ rescaledTime σ t < shockRightTau1 vMid vPlus ε := not_lt.mpr
    ((shockRightTau1_lt_case2Tau2 hvMid (hv1.trans hv2) hε).le.trans (hτ2_lt.le.trans hτ))
  obtain ⟨hL, hR⟩ := case2Left_eq_right_after_tau3 hvMid hv1 hv2 hε hτ
  rw [classicalShockSolV_def, classicalShockSolW_def, classicalShockAuxV_def,
    classicalShockAuxW_def]
  simp only [hε, ht, and_self, hnot_lt, hne, hL, hR, hnot1, hnot2, false_and, ↓reduceIte]
  constructor <;> split_ifs <;> rfl

/-- Post-interaction explicit wave-zone formula for Case 2, Subcase 2.2
(`0 < vMid < vPlus ≤ vMinus`) whenever `case2Tau2 vMid vPlus ε ≤ rescaledTime σ t`. -/
theorem classicalShockSol_case22_post {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ} (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ} (hvMid : 0 < vMid)
    (hv : vMid < vPlus) (hle : vPlus ≤ vMinus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hτ : case2Tau2 vMid vPlus ε ≤ rescaledTime σ t) :
    classicalShockSolV σ vMinus vMid vPlus ε x t =
      (if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * vMinus
      else if x < case2PenetrationX vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * rarefactionStateV (-ε) x (rescaledTime σ t)
      else dampingFactor σ t * vPlus) ∧
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      (if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
      else if x < case2PenetrationX vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * (wMinus / vMinus * rarefactionStateV (-ε) x (rescaledTime σ t))
      else if x < j2Star3Curve vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * intermW2 vMid wMid vPlus
      else dampingFactor σ t * wPlus) := by
  have hv1 : vMid < vMinus := hv.trans_le hle
  have hnot_lt : ¬ vMinus < vMid := not_lt.mpr hv1.le
  have hne : vMinus ≠ vMid := hv1.ne'
  have hnot3 : ¬ (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ t) :=
    fun h ↦ (not_lt.mpr hle) h.1
  have hnot2 : ¬ rescaledTime σ t < case2Tau2 vMid vPlus ε := not_lt.mpr hτ
  have hnot1 : ¬ rescaledTime σ t < shockRightTau1 vMid vPlus ε :=
    not_lt.mpr ((shockRightTau1_lt_case2Tau2 hvMid hv hε).le.trans hτ)
  have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr ht
  have hL := case2Left_eq_charCurve1_before hvMid hv1 hv hε hτ_nn hnot3
  have hR : case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t) =
      case2PenetrationX vMid vPlus ε (rescaledTime σ t) := by
    simp [case2RightOfRareCurve_def, hnot2, hnot3]
  rw [classicalShockSolV_def, classicalShockSolW_def, classicalShockAuxV_def,
    classicalShockAuxW_def]
  simp only [hε, ht, and_self, hnot_lt, hne, hL, hR, hnot1, hnot2, false_and, ↓reduceIte]
  constructor <;> split_ifs <;> rfl

/-- Nonnegativity and ε-independent pointwise upper bound on `classicalShockSolV`. -/
theorem classicalShockSolV_bounds {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε x t : ℝ) :
    0 ≤ classicalShockSolV σ vMinus vMid vPlus ε x t ∧
      |classicalShockSolV σ vMinus vMid vPlus ε x t| ≤
        dampingFactor σ t * max vMinus (max vMid vPlus) := by
  have hh := dampingFactor_nonneg σ t
  let B := max vMinus (max vMid vPlus)
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hB1 : vMinus ≤ B := le_max_left _ _
  have hB2 : vMid ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : vPlus ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB_nn : 0 ≤ B := hvMinus.le.trans hB1
  rw [classicalShockSolV_def]
  split_ifs with hεt
  · have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr hεt.2
    have haux : 0 ≤ classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ t) ∧
        classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ t) ≤ B := by
      rw [classicalShockAuxV_def]
      rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> first | exact ⟨hvMinus.le, hB1⟩ | exact ⟨hvMid.le, hB2⟩ | exact ⟨hvp.le, hB3⟩
      · simp only [lt_irrefl, ↓reduceIte]
        split_ifs <;> first | exact ⟨hvMid.le, hB2⟩ | exact ⟨hvp.le, hB3⟩
      · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
        split_ifs with hxL hxR hmid
        · exact ⟨hvMinus.le, hB1⟩
        · obtain ⟨_, _, hlo, hhi⟩ := rarefactionStateV_bounds_in_case2Fan hvMid hgt
            hvPlus hεt.1 hτ_nn (not_lt.mp hxL) hxR
          exact ⟨hvMid.le.trans hlo, hhi.trans hB1⟩
        · exact ⟨hvMid.le, hB2⟩
        · exact ⟨hvp.le, hB3⟩
    have hnn : 0 ≤ dampingFactor σ t *
        classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ t) := mul_nonneg hh haux.1
    exact ⟨hnn, (abs_of_nonneg hnn).trans_le (mul_le_mul_of_nonneg_left haux.2 hh)⟩
  · rw [abs_zero]; exact ⟨le_rfl, mul_nonneg hh hB_nn⟩

/-- ε-independent pointwise bound constant for `classicalShockAuxW`. -/
def classicalShockWBound (vMinus wMinus vMid wMid vPlus wPlus : ℝ) : ℝ :=
  max (max |wMinus| |wMid|) (max |wPlus|
    (max |intermW1 vMinus wMinus vMid|
      (max |intermW2 vMid wMid vPlus| |intermW3 vMinus wMinus vPlus|)))

/-- Explicit formula for `classicalShockWBound`. -/
theorem classicalShockWBound_def (vMinus wMinus vMid wMid vPlus wPlus : ℝ) :
    classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus =
      max (max |wMinus| |wMid|) (max |wPlus|
        (max |intermW1 vMinus wMinus vMid|
          (max |intermW2 vMid wMid vPlus| |intermW3 vMinus wMinus vPlus|))) := by
  unfold classicalShockWBound; rfl

/-- Nonnegativity of `classicalShockWBound`. -/
theorem classicalShockWBound_nonneg (vMinus wMinus vMid wMid vPlus wPlus : ℝ) :
    0 ≤ classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus := by
  rw [classicalShockWBound_def]
  exact (abs_nonneg wMinus).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Pointwise ε-independent bound on `|classicalShockSolW|`. -/
theorem abs_classicalShockSolW_le {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε x t : ℝ) :
    |classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t| ≤
      dampingFactor σ t * classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus := by
  have hh := dampingFactor_nonneg σ t
  let B := classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus
  have hB1 : |wMinus| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hB2 : |wMid| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hB3 : |wPlus| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hB4 : |intermW1 vMinus wMinus vMid| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB5 : |intermW2 vMid wMid vPlus| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hB6 : |intermW3 vMinus wMinus vPlus| ≤ B := by
    dsimp only [B]; rw [classicalShockWBound_def]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hB0 : 0 ≤ B := classicalShockWBound_nonneg vMinus wMinus vMid wMid vPlus wPlus
  rw [classicalShockSolW_def]
  split_ifs with hεt
  · rw [abs_mul, abs_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ?_ hh
    have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr hεt.2
    rw [classicalShockAuxW_def]
    rcases lt_trichotomy vMinus vMid with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> assumption
    · subst heq
      simp only [lt_irrefl, ↓reduceIte]
      split_ifs <;> assumption
    · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
      by_cases hxL : x < case2LeftOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t)
      · simp only [hxL, ↓reduceIte]; exact hB1
      · simp only [hxL, ↓reduceIte]
        by_cases hxR : x < case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t)
        · simp only [hxR, ↓reduceIte]
          obtain ⟨_, _, hlo, hhi⟩ := rarefactionStateV_bounds_in_case2Fan hvMid hgt
            hvPlus hεt.1 hτ_nn (not_lt.mp hxL) hxR
          have hr_nn : 0 ≤ rarefactionStateV (-ε) x (rescaledTime σ t) := hvMid.le.trans hlo
          have hrat : rarefactionStateV (-ε) x (rescaledTime σ t) / vMinus ≤ 1 :=
            (div_le_one hvMinus).mpr hhi
          have heq : wMinus / vMinus * rarefactionStateV (-ε) x (rescaledTime σ t) =
              wMinus * (rarefactionStateV (-ε) x (rescaledTime σ t) / vMinus) := by ring
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg hr_nn hvMinus.le)]
          exact (mul_le_of_le_one_right (abs_nonneg wMinus) hrat).trans hB1
        · simp only [hxR, ↓reduceIte]
          split_ifs <;> assumption
  · rw [abs_zero]; exact mul_nonneg hh hB0

/-! #### Measurability, Local Boundedness, and Radon Measures -/

private lemma measurable_uncurry_classicalShockAuxW
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ) :
    Measurable (uncurry (classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε)) := by
  have ms1 (x₀ v₁ v₂ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ shockCurve1 x₀ v₁ v₂ p.2) :=
    (funext fun p : ℝ × ℝ ↦ shockCurve1_def x₀ v₁ v₂ p.2) ▸
      measurable_const.add (measurable_snd.div_const _)
  have mc2 (x₀ v : ℝ) : Measurable (fun p : ℝ × ℝ ↦ contactCurve2 x₀ v p.2) :=
    (funext fun p : ℝ × ℝ ↦ contactCurve2_def x₀ v p.2) ▸
      measurable_const.add (measurable_snd.div_const _)
  have mj3 : Measurable (fun p : ℝ × ℝ ↦ j2Star3Curve vMid vPlus ε p.2) :=
    (funext fun p : ℝ × ℝ ↦ j2Star3Curve_def vMid vPlus ε p.2) ▸
      measurable_const.add ((measurable_snd.sub_const _).div_const _)
  have ms3 : Measurable (fun p : ℝ × ℝ ↦ case1Shock3X vMinus vMid vPlus ε p.2) :=
    (funext fun p : ℝ × ℝ ↦ case1Shock3X_def vMinus vMid vPlus ε p.2) ▸
      measurable_const.add ((measurable_snd.sub_const _).div_const _)
  have mr : Measurable (fun p : ℝ × ℝ ↦ rarefactionStateV (-ε) p.1 p.2) :=
    (funext fun p : ℝ × ℝ ↦ rarefactionStateV_def (-ε) p.1 p.2) ▸
      (Real.continuous_sqrt.measurable.comp
        (measurable_snd.div (measurable_fst.sub_const _))).sub_const 1
  have mL : Measurable (fun p : ℝ × ℝ ↦ case2LeftOfRareCurve vMinus vMid vPlus ε p.2) :=
    (measurable_case2LeftOfRareCurve vMinus vMid vPlus ε).comp measurable_snd
  have mR : Measurable (fun p : ℝ × ℝ ↦ case2RightOfRareCurve vMinus vMid vPlus ε p.2) :=
    (measurable_case2RightOfRareCurve vMinus vMid vPlus ε).comp measurable_snd
  have mlf (g : ℝ × ℝ → ℝ) (hg : Measurable g) := measurableSet_lt measurable_fst hg
  have mls (c : ℝ) : MeasurableSet {p : ℝ × ℝ | p.2 < c} :=
    measurableSet_lt measurable_snd measurable_const
  have m3 (c : ℝ) : Measurable (fun p : ℝ × ℝ ↦ if p.1 < j2Star3Curve vMid vPlus ε p.2 then c
      else if p.1 < contactCurve2 ε vPlus p.2 then intermW2 vMid wMid vPlus else wPlus) :=
    Measurable.ite (mlf _ mj3) measurable_const
      (Measurable.ite (mlf _ (mc2 _ _)) measurable_const measurable_const)
  have mp1 (c : ℝ) : Measurable (fun p : ℝ × ℝ ↦ if p.1 < contactCurve2 (-ε) vMid p.2 then c
      else if p.1 < shockCurve1 ε vMid vPlus p.2 then wMid
      else if p.1 < contactCurve2 ε vPlus p.2 then intermW2 vMid wMid vPlus else wPlus) :=
    Measurable.ite (mlf _ (mc2 _ _)) measurable_const
      (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const
        (Measurable.ite (mlf _ (mc2 _ _)) measurable_const measurable_const))
  change Measurable fun p : ℝ × ℝ ↦
    classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε p.1 p.2
  simp_rw [classicalShockAuxW_def]
  rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    exact Measurable.ite (mls _) (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const (mp1 _))
      (Measurable.ite (mls _) (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const
        (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const (m3 _)))
        (Measurable.ite (mlf _ ms3) measurable_const (m3 _)))
  · simp only [lt_irrefl, ↓reduceIte]
    exact Measurable.ite (mls _) (mp1 _)
      (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const (m3 _))
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    exact Measurable.ite (mlf _ mL) measurable_const (Measurable.ite (mlf _ mR) (mr.const_mul _)
      (Measurable.ite (mls _) (mp1 _) (Measurable.ite (mls _)
        (Measurable.ite (mlf _ (ms1 _ _ _)) measurable_const (m3 _)) (m3 _))))

/-- Local boundedness and joint measurability of `classicalShockSolW` on the closed upper
half-plane for every `ε : ℝ`. -/
theorem isLocallyBoundedOnHalfPlane_classicalShockSolW {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane
      (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε) := by
  refine ⟨?_, fun R T _ _ ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε p.1 p.2
    simp_rw [classicalShockSolW_def]
    by_cases hε : 0 < ε
    · simp_rw [show ∀ t : ℝ, (0 < ε ∧ 0 ≤ t) ↔ 0 ≤ t from fun _ ↦ and_iff_right hε]
      exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
        (((continuous_dampingFactor hσ).measurable.comp measurable_snd).mul
          ((measurable_uncurry_classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε).comp
            (measurable_fst.prodMk ((continuous_rescaledTime hσ).measurable.comp measurable_snd))))
        measurable_const
    · simp only [hε, false_and, ↓reduceIte]
      exact measurable_const
  · let B := classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus
    have hB_nn : 0 ≤ B := classicalShockWBound_nonneg vMinus wMinus vMid wMid vPlus wPlus
    obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
      (continuous_dampingFactor hσ).continuousOn
    refine ⟨max 0 Ch * B, by positivity, fun x _ t ht ↦ ?_⟩
    have hh_le : dampingFactor σ t ≤ max 0 Ch :=
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hCh t ht)).trans (le_max_right 0 Ch)
    exact (abs_classicalShockSolW_le hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε x t).trans
      (mul_le_mul_of_nonneg_right hh_le hB_nn)

/-- Local boundedness and joint measurability of `classicalShockSolV` on the closed upper
half-plane for every `ε : ℝ`. -/
theorem isLocallyBoundedOnHalfPlane_classicalShockSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ} (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus)
    (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (classicalShockSolV σ vMinus vMid vPlus ε) := by
  have hfn : uncurry (classicalShockSolV σ vMinus vMid vPlus ε) =
      uncurry (classicalShockSolW σ vMinus vMinus vMid vMid vPlus vPlus ε) :=
    funext fun p ↦ classicalShockSolV_eq_solW_self σ hvMinus hvMid hvPlus ε p.1 p.2
  have hw := isLocallyBoundedOnHalfPlane_classicalShockSolW hσ vMinus vMid vPlus
    hvMinus hvMid hvPlus ε
  refine ⟨hfn ▸ hw.1, fun R T hR hT ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := hw.2 R T hR hT
  exact ⟨M, hM0, fun x hx t ht ↦ by
    rw [classicalShockSolV_eq_solW_self σ hvMinus hvMid hvPlus]; exact hM x hx t ht⟩

/-- Locally finite signed Radon measure associated with `classicalShockSolV` (total in `ε : ℝ`). -/
def classicalShockSolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (classicalShockSolV σ vMinus vMid vPlus ε)
    (isLocallyBoundedOnHalfPlane_classicalShockSolV hσ hvMinus hvMid hvPlus ε)

/-- Locally finite signed Radon measure associated with `classicalShockSolW` (total in `ε : ℝ`). -/
def classicalShockSolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ} (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvMinus : 0 < vMinus) (hvMid : 0 < vMid)
    (hvPlus : vMid < vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε)
    (isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε)

/-- Explicit formula for `classicalShockSolVMeasure`. -/
theorem classicalShockSolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ε : ℝ) :
    classicalShockSolVMeasure hσ hvMinus hvMid hvPlus ε =
      radonOfSpacetimeFun (classicalShockSolV σ vMinus vMid vPlus ε)
        (isLocallyBoundedOnHalfPlane_classicalShockSolV hσ hvMinus hvMid hvPlus ε) := by
  unfold classicalShockSolVMeasure; rfl

/-- Explicit formula for `classicalShockSolWMeasure`. -/
theorem classicalShockSolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ} (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvMinus : 0 < vMinus) (hvMid : 0 < vMid)
    (hvPlus : vMid < vPlus) (ε : ℝ) :
    classicalShockSolWMeasure hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε =
      radonOfSpacetimeFun (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε)
        (isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus
          hvMinus hvMid hvPlus ε) := by
  unfold classicalShockSolWMeasure; rfl

end Papers.arxiv_2607_29029
