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

public import Papers.arxiv_2607_29029.RadonSpaces
public import Papers.arxiv_2607_29029.RarefactionKinematics

import Mathlib.Topology.Order.Basic

/-!
# Classical Rarefaction Interaction Solutions, Normal Forms, and Bounds

Constructs the global weak solution `(classicalRareSolV, classicalRareSolW)` and associated signed
Radon measures `(classicalRareSolVMeasure, classicalRareSolWMeasure)` across all classical
rarefaction interaction regimes (Case 3: `0 < vMinus < vMid` and `0 ≤ vPlus ≤ vMid`; Case 4:
`0 ≤ vPlus ≤ vMid ≤ vMinus`, including vacuum `vMinus = vMid = vPlus = 0`) under standard Lean
axioms, together with initial-data verification, post-interaction normal forms, joint Borel
measurability, and uniform bounds.

## Main declarations

* `Papers.arxiv_2607_29029.classicalRareAuxV`,
  `Papers.arxiv_2607_29029.classicalRareAuxW`: rescaled global solution fields `(V, W)`.
* `Papers.arxiv_2607_29029.classicalRareSolV`, `Papers.arxiv_2607_29029.classicalRareSolW`,
  `Papers.arxiv_2607_29029.classicalRareSolVMeasure`,
  `Papers.arxiv_2607_29029.classicalRareSolWMeasure`: global physical solution and Radon measures.
* `Papers.arxiv_2607_29029.classicalRareSolV_subcase31_after_exit`,
  `Papers.arxiv_2607_29029.classicalRareSolW_subcase31_after_exit`,
  `Papers.arxiv_2607_29029.classicalRareSolV_subcase32_after_entry`,
  `Papers.arxiv_2607_29029.classicalRareSolW_subcase32_after_entry`,
  `Papers.arxiv_2607_29029.classicalRareSolV_case4_after_exit`,
  `Papers.arxiv_2607_29029.classicalRareSolW_case4_after_exit`: post-interaction normal forms.
* `Papers.arxiv_2607_29029.isLocallyBoundedOnHalfPlane_classicalRareSolV`,
  `Papers.arxiv_2607_29029.isLocallyBoundedOnHalfPlane_classicalRareSolW`: local boundedness.

## Source correspondence

* Eq. (24), Eq. (26) — post-interaction formulas.
* Theorem 3.1 — global solution construction in Cases 3 and 4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Function MeasureTheory Set

/-! ### 1. Global Perturbed Solution Field, Normal Forms, and Uniform Bounds -/

/-- Auxiliary rescaled first-component state `V(x, τ)` across all classical rarefaction regimes
(`(0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)`). -/
def classicalRareAuxV (vMinus vMid vPlus ε x τ : ℝ) : ℝ :=
  if vMinus < vMid then
    if x < case3ShockCurve vMinus vMid vPlus ε τ then vMinus
    else if x < charCurve1 ε vMid τ then vMid
    else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus
  else
    if x < charCurve1 (-ε) vMinus τ then vMinus
    else if x < charCurve1 (-ε) vMid τ then rarefactionStateV (-ε) x τ
    else if x < charCurve1 ε vMid τ then vMid
    else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus

/-- Auxiliary rescaled second-component state `W(x, τ)` across all classical rarefaction regimes,
determined from `V = classicalRareAuxV` via invariant Riemann ratios on the three sectors
separated by `leftContactCurve vMid vPlus ε τ` and `contactCurve2 ε vPlus τ`. -/
def classicalRareAuxW (vMinus wMinus vMid wMid vPlus wPlus ε x τ : ℝ) : ℝ :=
  let V := classicalRareAuxV vMinus vMid vPlus ε x τ
  if x < leftContactCurve vMid vPlus ε τ then if vMinus = 0 then wMinus else wMinus / vMinus * V
  else if x < contactCurve2 ε vPlus τ then if vPlus < vMid then wMid / vMid * V else wMid
  else wPlus

/-- Global physical first-component solution `v_ε(x, t) = h(t) * V(x, Λ(t))` in the classical
rarefaction interaction regimes. -/
def classicalRareSolV (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) : ℝ :=
  dampingFactor σ t * classicalRareAuxV vMinus vMid vPlus ε x (rescaledTime σ t)

/-- Global physical second-component solution `w_ε(x, t) = h(t) * W(x, Λ(t))` in the classical
rarefaction interaction regimes. -/
def classicalRareSolW (σ : ℝ → ℝ) (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  dampingFactor σ t * classicalRareAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t)

theorem classicalRareAuxV_def (vMinus vMid vPlus ε x τ : ℝ) :
    classicalRareAuxV vMinus vMid vPlus ε x τ =
      if vMinus < vMid then
        if x < case3ShockCurve vMinus vMid vPlus ε τ then vMinus
        else if x < charCurve1 ε vMid τ then vMid
        else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus
      else
        if x < charCurve1 (-ε) vMinus τ then vMinus
        else if x < charCurve1 (-ε) vMid τ then rarefactionStateV (-ε) x τ
        else if x < charCurve1 ε vMid τ then vMid
        else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus := by
  unfold classicalRareAuxV
  rfl

theorem classicalRareAuxW_def (vMinus wMinus vMid wMid vPlus wPlus ε x τ : ℝ) :
    classicalRareAuxW vMinus wMinus vMid wMid vPlus wPlus ε x τ =
      let V := classicalRareAuxV vMinus vMid vPlus ε x τ
      if x < leftContactCurve vMid vPlus ε τ then
        if vMinus = 0 then wMinus else wMinus / vMinus * V
      else if x < contactCurve2 ε vPlus τ then
        if vPlus < vMid then wMid / vMid * V else wMid
      else wPlus := by
  unfold classicalRareAuxW
  rfl

theorem classicalRareSolV_def (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) :
    classicalRareSolV σ vMinus vMid vPlus ε x t =
      dampingFactor σ t * classicalRareAuxV vMinus vMid vPlus ε x (rescaledTime σ t) := by
  unfold classicalRareSolV
  rfl

theorem classicalRareSolW_def (σ : ℝ → ℝ) (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      dampingFactor σ t *
        classicalRareAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t) := by
  unfold classicalRareSolW
  rfl

/-- Nonnegativity of `vMinus` under the standing classical rarefaction regime hypothesis. -/
theorem vMinus_nonneg_of_classicalRare {vMinus vMid vPlus : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    0 ≤ vMinus := by rcases hreg with ⟨h, _⟩ | ⟨rfl, _⟩; exacts [h.le, le_rfl]

/-- Nonnegativity of `vPlus` under the standing classical rarefaction regime hypothesis. -/
theorem vPlus_nonneg_of_classicalRare {vMinus vMid vPlus : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    0 ≤ vPlus := by rcases hreg with ⟨_, h, _⟩ | ⟨_, _, rfl⟩; exacts [h, le_rfl]

/-- Initial-data verification `classicalRareSolV σ vMinus vMid vPlus ε x 0 = perturbedInitV ...`
for `0 < ε` under the classical rarefaction hypothesis. -/
@[simp] theorem classicalRareSolV_zero (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) (x : ℝ) :
    classicalRareSolV σ vMinus vMid vPlus ε x 0 = perturbedInitV vMinus vMid vPlus ε x := by
  rw [classicalRareSolV_def, classicalRareAuxV_def, perturbedInitV_def, dampingFactor_zero,
    rescaledTime_zero, one_mul]
  rcases hreg with ⟨hvMinus, _, _⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hlt : vMinus < vMid
    · simp only [hlt, ↓reduceIte, case3ShockCurve_zero hvMinus hlt hε, charCurve1_zero]
      split_ifs <;> rfl
    · simp only [hlt, ↓reduceIte, charCurve1_zero]; split_ifs <;> rfl
  · simp only [lt_irrefl, ↓reduceIte, charCurve1_zero]; split_ifs <;> rfl

/-- Initial-data verification `classicalRareSolW σ ... ε x 0 = perturbedInitW ...` for `0 < ε`
under the classical rarefaction hypothesis. -/
@[simp] theorem classicalRareSolW_zero (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) (x : ℝ) :
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x 0 =
      perturbedInitW wMinus wMid wPlus ε x := by
  have hv0 := classicalRareSolV_zero σ hreg hε x
  rw [classicalRareSolV_def, dampingFactor_zero, rescaledTime_zero, one_mul] at hv0
  rw [classicalRareSolW_def, classicalRareAuxW_def, dampingFactor_zero, rescaledTime_zero,
    one_mul]
  dsimp only; rw [hv0, leftContactCurve_zero (vPlus_nonneg_of_classicalRare hreg) hε,
    contactCurve2_zero, perturbedInitV_def, perturbedInitW_def]
  rcases hreg with ⟨hvMinus, hvPlus, _⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hx1 : x < -ε
    · simp only [hx1, hvMinus.ne', ↓reduceIte]; field_simp [hvMinus.ne']
    · simp only [hx1, ↓reduceIte]
      by_cases hx2 : x < ε
      · simp only [hx2, ↓reduceIte]; split_ifs with hpm
        · field_simp [(hvPlus.trans_lt hpm).ne']
        · rfl
      · simp [hx2]
  · simp only [lt_irrefl, ↓reduceIte]

/-- Monotonicity of `charCurve1 x₀ · τ` for `-1 < v₂ ≤ v₁` and `0 ≤ τ`. -/
theorem classicalRare_charCurve1_le_charCurve1 (x₀ : ℝ) {v₁ v₂ τ : ℝ} (hv₂ : -1 < v₂)
    (hv : v₂ ≤ v₁) (hτ : 0 ≤ τ) : charCurve1 x₀ v₁ τ ≤ charCurve1 x₀ v₂ τ := by
  rw [charCurve1_def, charCurve1_def]
  exact add_le_add_right
    (div_le_div_of_nonneg_left hτ (sq_pos_of_pos (by linarith)) (by nlinarith)) x₀

/-- Ordering `charCurve1 x₀ v τ ≤ contactCurve2 x₀ v τ` for `0 ≤ v` and `0 ≤ τ`. -/
theorem classicalRare_charCurve1_le_contactCurve2 (x₀ : ℝ) {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 ≤ τ) :
    charCurve1 x₀ v τ ≤ contactCurve2 x₀ v τ := by
  rw [charCurve1_def, contactCurve2_def]
  exact add_le_add_right (div_le_div_of_nonneg_left hτ (by linarith) (by nlinarith)) x₀

/-! #### Post-interaction asymptotic normal forms (Subcase 3.1, Subcase 3.2, and Case 4) -/

/-- In Subcase 3.1 (`0 < vMinus < vPlus < vMid`) after shock exit (`rescaledTime σ t ≥ τ_{*4}`),
`classicalRareSolV` simplifies to a single 1-shock jump along `case3ShockAfterExitX`. -/
theorem classicalRareSolV_subcase31_after_exit (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (hvMinus : 0 < vMinus) (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε)
    {x t : ℝ} (hτ : case3ShockExitTau vMinus vMid vPlus ε ≤ rescaledTime σ t) :
    classicalRareSolV σ vMinus vMid vPlus ε x t =
      if x < case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * vMinus
      else dampingFactor σ t * vPlus := by
  set τ := rescaledTime σ t with hτ_eq
  have hlt : vMinus < vMid := hv1.trans hv2
  have hτ34 := case3ShockEntryTau_lt_case3ShockExitTau hvMinus hv1 hv2 hε
  have hτ_pos : 0 < τ := (case3ShockEntryTau_pos hvMinus hlt hε).trans (hτ34.trans_le hτ)
  have hsc : case3ShockCurve vMinus vMid vPlus ε τ = case3ShockAfterExitX vMinus vMid vPlus ε τ :=
    by simp [case3ShockCurve_def, hv2, not_lt.mpr (hτ34.le.trans hτ), hv1, hτ]
  have hfront_le : charCurve1 ε vPlus τ ≤ case3ShockAfterExitX vMinus vMid vPlus ε τ := by
    rcases hτ.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, case3ShockAfterExitX_def, sub_self, zero_div, add_zero,
        charCurve1_case3ShockExitTau]
    · exact (charCurve1_lt_case3ShockAfterExitX hvMinus hv1 h_gt).le
  have htail_le :=
    (classicalRare_charCurve1_le_charCurve1 ε (by linarith) hv2.le hτ_pos.le).trans hfront_le
  rw [classicalRareSolV_def, ← hτ_eq, classicalRareAuxV_def]; simp only [hlt, hsc, ↓reduceIte]
  by_cases hx : x < case3ShockAfterExitX vMinus vMid vPlus ε τ <;>
    [simp [hx]; simp [hx, not_lt.mpr (htail_le.trans (not_lt.mp hx)),
      not_lt.mpr (hfront_le.trans (not_lt.mp hx))]]

/-- In Subcase 3.1 (`0 < vMinus < vPlus < vMid`) after shock exit (`rescaledTime σ t ≥ τ_{*4}`),
`classicalRareSolW` simplifies to the four-state piecewise constant profile across `S₁^(*3)`,
`J₂^(*3)`, and `J₂^(*2)`. -/
theorem classicalRareSolW_subcase31_after_exit (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (wMinus wMid wPlus : ℝ)
    (hvMinus : 0 < vMinus) (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε)
    {x t : ℝ} (hτ : case3ShockExitTau vMinus vMid vPlus ε ≤ rescaledTime σ t) :
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      if x < case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * wMinus
      else if x < contactAfterExitX vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMinus / vMinus)
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMid / vMid)
      else dampingFactor σ t * wPlus := by
  set τ := rescaledTime σ t with hτ_eq
  have hvp : 0 < vPlus := hvMinus.trans hv1
  have hτ24 := contactExitTau_lt_case3ShockExitTau hvMinus hv1 hv2 hε
  have hτ12 := contactEntryTau_lt_contactExitTau hvp hv2 hε
  have hτ_pos : 0 < τ :=
    (contactEntryTau_pos (hvp.trans hv2) hε).trans (hτ12.trans (hτ24.trans_le hτ))
  have hlc : leftContactCurve vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
    simp [leftContactCurve_def, hv2, not_lt.mpr (hτ12.le.trans (hτ24.le.trans hτ)), hvp,
      hτ24.le.trans hτ]
  have hsc : case3ShockCurve vMinus vMid vPlus ε τ = case3ShockAfterExitX vMinus vMid vPlus ε τ :=
    by simp [case3ShockCurve_def, hv2,
      not_lt.mpr ((case3ShockEntryTau_lt_case3ShockExitTau hvMinus hv1 hv2 hε).le.trans hτ), hv1,
      hτ]
  have hsep := hsc ▸ hlc ▸
    case3ShockCurve_lt_leftContactCurve hvMinus (hv1.trans hv2) hvp.le hv2.le hε hτ_pos
  have hv_eq := classicalRareSolV_subcase31_after_exit σ hvMinus hv1 hv2 hε hτ (x := x)
  rw [classicalRareSolV_def, ← hτ_eq] at hv_eq
  have hV : classicalRareAuxV vMinus vMid vPlus ε x τ =
      if x < case3ShockAfterExitX vMinus vMid vPlus ε τ then vMinus else vPlus :=
    mul_left_cancel₀ (dampingFactor_ne_zero σ t) (by simpa only [mul_ite] using hv_eq)
  rw [classicalRareSolW_def, ← hτ_eq, classicalRareAuxW_def]; dsimp only; rw [hV, hlc]
  by_cases hxs : x < case3ShockAfterExitX vMinus vMid vPlus ε τ
  · simp only [hxs, hxs.trans hsep, hvMinus.ne', ↓reduceIte]; field_simp [hvMinus.ne']
  · simp only [hxs, hvMinus.ne', hv2, ↓reduceIte]; split_ifs <;> ring

/-- In Subcase 3.2 (`0 ≤ vPlus ≤ vMinus < vMid`) after shock entry (`rescaledTime σ t ≥ τ_{*3}`),
`classicalRareSolV` takes the three-sector `S₁` + `R₁^(*1)` + constant form. -/
theorem classicalRareSolV_subcase32_after_entry (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (hvMinus : 0 < vMinus) (hv1 : vPlus ≤ vMinus) (hv2 : vMinus < vMid) (hε : 0 < ε)
    {x t : ℝ} (hτ : case3ShockEntryTau vMinus vMid ε ≤ rescaledTime σ t) :
    classicalRareSolV σ vMinus vMid vPlus ε x t =
      if x < case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t) then
        dampingFactor σ t * vMinus
      else if x < charCurve1 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * rarefactionStateV ε x (rescaledTime σ t)
      else dampingFactor σ t * vPlus := by
  set τ := rescaledTime σ t with hτ_eq
  have hsc : case3ShockCurve vMinus vMid vPlus ε τ = case3ShockPenetrationX vMinus vMid ε τ := by
    simp [case3ShockCurve_def, hv1.trans_lt hv2, not_lt.mpr hτ, not_lt.mpr hv1]
  have htail_le : charCurve1 ε vMid τ ≤ case3ShockPenetrationX vMinus vMid ε τ := by
    rcases hτ.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, charCurve1_case3ShockEntryTau, case3ShockPenetrationX_entry hvMinus hv2 hε]
    · exact (charCurve1_lt_case3ShockPenetrationX hvMinus hv2 hε h_gt).le
  rw [classicalRareSolV_def, ← hτ_eq, classicalRareAuxV_def]; simp only [hv2, hsc, ↓reduceIte]
  by_cases hxs : x < case3ShockPenetrationX vMinus vMid ε τ <;>
    [simp [hxs]; simp [hxs, not_lt.mpr (htail_le.trans (not_lt.mp hxs))]]

/-- In Subcase 3.2 (`0 < vPlus ≤ vMinus < vMid`) once both `τ ≥ τ_{*3}` and `τ ≥ τ_{*2}`,
`classicalRareSolW` takes the five-sector form across the penetrating shock, `R₁^(*1)`, `J₂^(*3)`,
and `J₂^(*2)`. -/
theorem classicalRareSolW_subcase32_after_entry (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (wMinus wMid wPlus : ℝ)
    (hvPlus : 0 < vPlus) (hv1 : vPlus ≤ vMinus) (hv2 : vMinus < vMid) (hε : 0 < ε)
    {x t : ℝ} (hτ3 : case3ShockEntryTau vMinus vMid ε ≤ rescaledTime σ t)
    (hτ2 : contactExitTau vMid vPlus ε ≤ rescaledTime σ t) :
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      if x < case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t) then
        dampingFactor σ t * wMinus
      else if x < charCurve1 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (wMinus / vMinus * rarefactionStateV ε x (rescaledTime σ t))
      else if x < contactAfterExitX vMid vPlus ε (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMinus / vMinus)
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMid / vMid)
      else dampingFactor σ t * wPlus := by
  set τ := rescaledTime σ t with hτ_eq
  have hvMinus : 0 < vMinus := hvPlus.trans_le hv1
  have hpm : vPlus < vMid := hv1.trans_lt hv2
  have hτ_pos : 0 < τ := (case3ShockEntryTau_pos hvMinus hv2 hε).trans_le hτ3
  have hlc : leftContactCurve vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
    simp [leftContactCurve_def, hpm,
      not_lt.mpr ((contactEntryTau_lt_contactExitTau hvPlus hpm hε).le.trans hτ2), hvPlus, hτ2]
  have hfront_le : charCurve1 ε vPlus τ ≤ contactAfterExitX vMid vPlus ε τ := by
    rcases hτ2.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, contactAfterExitX_def, sub_self, zero_div, add_zero,
        charCurve1_contactExitTau hvPlus]
    · exact (charCurve1_lt_contactAfterExitX hvPlus h_gt).le
  have hpen_lt_front : case3ShockPenetrationX vMinus vMid ε τ < charCurve1 ε vPlus τ :=
    (case3ShockPenetrationX_lt_charCurve1_asymptote hvMinus hv2 hε
      ((rad_lt_case3ShockEntryTau hvMinus hv2 hε).trans_le hτ3)).trans_le
      (classicalRare_charCurve1_le_charCurve1 ε (by linarith) hv1 hτ_pos.le)
  have hv_eq := classicalRareSolV_subcase32_after_entry σ hvMinus hv1 hv2 hε hτ3 (x := x)
  rw [classicalRareSolV_def, ← hτ_eq] at hv_eq
  have hV : classicalRareAuxV vMinus vMid vPlus ε x τ =
      if x < case3ShockPenetrationX vMinus vMid ε τ then vMinus
      else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus :=
    mul_left_cancel₀ (dampingFactor_ne_zero σ t) (by simpa only [mul_ite] using hv_eq)
  rw [classicalRareSolW_def, ← hτ_eq, classicalRareAuxW_def]; dsimp only; rw [hV, hlc]
  by_cases hxs : x < case3ShockPenetrationX vMinus vMid ε τ
  · simp only [hxs, (hxs.trans hpen_lt_front).trans_le hfront_le, hvMinus.ne', ↓reduceIte]
    field_simp [hvMinus.ne']
  · simp only [hxs, hvMinus.ne', hpm, ↓reduceIte]
    by_cases hxf : x < charCurve1 ε vPlus τ
    · simp [hxf, hxf.trans_le hfront_le]
    · simp only [hxf, ↓reduceIte]; split_ifs <;> ring

/-- In Case 4 (`vMid ≤ vMinus`), `classicalRareSolV` takes the exact five-sector two-rarefaction
form for all times `t`. -/
theorem classicalRareSolV_case4_after_exit (σ : ℝ → ℝ) {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hv : vMid ≤ vMinus) (x t : ℝ) :
    classicalRareSolV σ vMinus vMid vPlus ε x t =
      let τ := rescaledTime σ t
      if x < charCurve1 (-ε) vMinus τ then dampingFactor σ t * vMinus
      else if x < charCurve1 (-ε) vMid τ then dampingFactor σ t * rarefactionStateV (-ε) x τ
      else if x < charCurve1 ε vMid τ then dampingFactor σ t * vMid
      else if x < charCurve1 ε vPlus τ then dampingFactor σ t * rarefactionStateV ε x τ
      else dampingFactor σ t * vPlus := by
  rw [classicalRareSolV_def, classicalRareAuxV_def,
    ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hv hlt).elim]
  dsimp only; split_ifs <;> rfl

/-- In Case 4 (`0 < vPlus < vMid ≤ vMinus`) after contact exit (`rescaledTime σ t ≥ τ_{*2}`),
`classicalRareSolW` takes the seven-sector form across `R₁^(-)`, `R₁^(*3)`, `J₂^(*3)`, and
`J₂^(*2)`. -/
theorem classicalRareSolW_case4_after_exit (σ : ℝ → ℝ) {vMinus vMid vPlus ε : ℝ}
    (wMinus wMid wPlus : ℝ)
    (hvPlus : 0 < vPlus) (hv1 : vPlus < vMid) (hv2 : vMid ≤ vMinus) (hε : 0 < ε)
    {x t : ℝ} (hτ : contactExitTau vMid vPlus ε ≤ rescaledTime σ t) :
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      let τ := rescaledTime σ t
      let h := dampingFactor σ t
      if x < charCurve1 (-ε) vMinus τ then h * wMinus
      else if x < charCurve1 (-ε) vMid τ then h * (wMinus / vMinus * rarefactionStateV (-ε) x τ)
      else if x < charCurve1 ε vMid τ then h * (vMid * wMinus / vMinus)
      else if x < charCurve1 ε vPlus τ then h * (wMinus / vMinus * rarefactionStateV ε x τ)
      else if x < contactAfterExitX vMid vPlus ε τ then h * (vPlus * wMinus / vMinus)
      else if x < contactCurve2 ε vPlus τ then h * (vPlus * wMid / vMid)
      else h * wPlus := by
  set τ := rescaledTime σ t with hτ_eq
  have hvMid : 0 < vMid := hvPlus.trans hv1
  have hvMinus : 0 < vMinus := hvMid.trans_le hv2
  have hτ12 := contactEntryTau_lt_contactExitTau hvPlus hv1 hε
  have hτ_pos : 0 < τ := (contactEntryTau_pos hvMid hε).trans (hτ12.trans_le hτ)
  have hlc : leftContactCurve vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
    simp [leftContactCurve_def, hv1, not_lt.mpr (hτ12.le.trans hτ), hvPlus, hτ]
  have h01 := classicalRare_charCurve1_le_charCurve1 (-ε) (by linarith) hv2 hτ_pos.le
  have h12 : charCurve1 (-ε) vMid τ < charCurve1 ε vMid τ := by
    rw [charCurve1_def, charCurve1_def]; linarith
  have h23 := charCurve1_lt_charCurve1 (x₀ := ε) (by linarith) hv1 hτ_pos
  have h34 : charCurve1 ε vPlus τ ≤ contactAfterExitX vMid vPlus ε τ := by
    rcases hτ.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, contactAfterExitX_def, sub_self, zero_div, add_zero,
        charCurve1_contactExitTau hvPlus]
    · exact (charCurve1_lt_contactAfterExitX hvPlus h_gt).le
  rw [classicalRareSolW_def, ← hτ_eq, classicalRareAuxW_def, classicalRareAuxV_def]; dsimp only
  simp only [not_lt.mpr hv2, hlc, hvMinus.ne', hv1, ↓reduceIte]
  by_cases hx0 : x < charCurve1 (-ε) vMinus τ
  · simp only [hx0, (((hx0.trans_le h01).trans h12).trans h23).trans_le h34, ↓reduceIte]
    field_simp [hvMinus.ne']
  · simp only [hx0, ↓reduceIte]
    by_cases hx1 : x < charCurve1 (-ε) vMid τ
    · simp [hx1, ((hx1.trans h12).trans h23).trans_le h34]
    · simp only [hx1, ↓reduceIte]
      by_cases hx2 : x < charCurve1 ε vMid τ
      · simp only [hx2, (hx2.trans h23).trans_le h34, ↓reduceIte]; ring
      · simp only [hx2, ↓reduceIte]
        by_cases hx3 : x < charCurve1 ε vPlus τ
        · simp [hx3, hx3.trans_le h34]
        · simp only [hx3, ↓reduceIte]; split_ifs <;> ring

/-! #### Joint Borel measurability, nonnegativity, uniform bounds, and Radon packaging -/

private lemma measurable_leftContactCurve_tau (vMid vPlus ε : ℝ) :
    Measurable (leftContactCurve vMid vPlus ε) := by
  rw [funext (leftContactCurve_def vMid vPlus ε)]
  have mc2 : Measurable (contactCurve2 (-ε) vMid) := by
    rw [funext (contactCurve2_def (-ε) vMid)]
    exact measurable_const.add (measurable_id.div_const _)
  have mpen : Measurable (contactPenetrationX vMid ε) := by
    rw [funext (contactPenetrationX_def vMid ε)]
    exact measurable_const.add
      ((Real.continuous_sqrt.measurable.sub measurable_const).pow_const 2)
  have mpost : Measurable (contactAfterExitX vMid vPlus ε) := by
    rw [funext (contactAfterExitX_def vMid vPlus ε)]
    exact measurable_const.add ((measurable_id.sub_const _).div_const _)
  by_cases hv : vPlus < vMid
  · simp only [hv, ↓reduceIte]
    by_cases hvp : 0 < vPlus
    · simp only [hvp, true_and]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) mc2
        (Measurable.ite (measurableSet_le measurable_const measurable_id) mpost mpen)
    · simp only [hvp, false_and, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) mc2 mpen
  · simp [hv, mc2]

private lemma measurable_case3ShockCurve_tau (vMinus vMid vPlus ε : ℝ) :
    Measurable (case3ShockCurve vMinus vMid vPlus ε) := by
  rw [funext (case3ShockCurve_def vMinus vMid vPlus ε)]
  have ms1 : Measurable (shockCurve1 (-ε) vMinus vMid) := by
    rw [funext (shockCurve1_def (-ε) vMinus vMid)]
    exact measurable_const.add (measurable_id.div_const _)
  have mpen : Measurable (case3ShockPenetrationX vMinus vMid ε) := by
    rw [funext (case3ShockPenetrationX_def vMinus vMid ε)]
    exact measurable_const.add (measurable_const.mul
      ((Real.continuous_sqrt.measurable.sub measurable_const).pow_const 2))
  have mpost : Measurable (case3ShockAfterExitX vMinus vMid vPlus ε) := by
    rw [funext (case3ShockAfterExitX_def vMinus vMid vPlus ε)]
    exact measurable_const.add ((measurable_id.sub_const _).div_const _)
  by_cases hpm : vPlus < vMid
  · simp only [hpm, ↓reduceIte]
    by_cases hmp : vMinus < vPlus
    · simp only [hmp, true_and]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ms1
        (Measurable.ite (measurableSet_le measurable_const measurable_id) mpost mpen)
    · simp only [hmp, false_and, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ms1 mpen
  · simp [hpm, ms1]

private lemma measurable_uncurry_classicalRareAuxV (vMinus vMid vPlus ε : ℝ) :
    Measurable (Function.uncurry (classicalRareAuxV vMinus vMid vPlus ε)) := by
  have mc1 : ∀ x₀ v : ℝ, Measurable (fun p : ℝ × ℝ ↦ charCurve1 x₀ v p.2) := fun x₀ v ↦ by
    rw [show (fun p : ℝ × ℝ ↦ charCurve1 x₀ v p.2) = fun p ↦ x₀ + p.2 / (1 + v) ^ 2 from
      funext fun _ ↦ charCurve1_def _ _ _]
    exact measurable_const.add (measurable_snd.div_const _)
  have mrare : ∀ x₀ : ℝ, Measurable (fun p : ℝ × ℝ ↦ rarefactionStateV x₀ p.1 p.2) := fun x₀ ↦ by
    rw [show (fun p : ℝ × ℝ ↦ rarefactionStateV x₀ p.1 p.2) =
      fun p ↦ Real.sqrt (p.2 / (p.1 - x₀)) - 1 from funext fun _ ↦ rarefactionStateV_def _ _ _]
    exact (Real.continuous_sqrt.measurable.comp
      (measurable_snd.div (measurable_fst.sub_const x₀))).sub_const 1
  have msc : Measurable (fun p : ℝ × ℝ ↦ case3ShockCurve vMinus vMid vPlus ε p.2) :=
    (measurable_case3ShockCurve_tau vMinus vMid vPlus ε).comp measurable_snd
  change Measurable (fun p : ℝ × ℝ ↦ classicalRareAuxV vMinus vMid vPlus ε p.1 p.2)
  rw [funext fun p : ℝ × ℝ ↦ classicalRareAuxV_def vMinus vMid vPlus ε p.1 p.2]
  split_ifs
  · exact Measurable.ite (measurableSet_lt measurable_fst msc) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst (mc1 ε vMid)) measurable_const
        (Measurable.ite (measurableSet_lt measurable_fst (mc1 ε vPlus)) (mrare ε)
          measurable_const))
  · exact Measurable.ite (measurableSet_lt measurable_fst (mc1 (-ε) vMinus)) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst (mc1 (-ε) vMid)) (mrare (-ε))
        (Measurable.ite (measurableSet_lt measurable_fst (mc1 ε vMid)) measurable_const
          (Measurable.ite (measurableSet_lt measurable_fst (mc1 ε vPlus)) (mrare ε)
            measurable_const)))

/-- Joint Borel measurability of `(x, t) ↦ classicalRareSolV σ vMinus vMid vPlus ε x t` for
continuous `σ`. -/
theorem measurable_uncurry_classicalRareSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus ε : ℝ) :
    Measurable (Function.uncurry (classicalRareSolV σ vMinus vMid vPlus ε)) := by
  rw [show Function.uncurry (classicalRareSolV σ vMinus vMid vPlus ε) =
    fun p : ℝ × ℝ ↦ dampingFactor σ p.2 *
      Function.uncurry (classicalRareAuxV vMinus vMid vPlus ε) (p.1, rescaledTime σ p.2) from
    funext fun p ↦ classicalRareSolV_def _ _ _ _ _ p.1 p.2]
  exact ((continuous_dampingFactor hσ).measurable.comp measurable_snd).mul
    ((measurable_uncurry_classicalRareAuxV vMinus vMid vPlus ε).comp
      (measurable_fst.prodMk ((continuous_rescaledTime hσ).measurable.comp measurable_snd)))

/-- Joint Borel measurability of `(x, t) ↦ classicalRareSolW σ ... ε x t` for continuous `σ`. -/
theorem measurable_uncurry_classicalRareSolW {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ) :
    Measurable
      (Function.uncurry (classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε)) := by
  have mτ : Measurable (fun p : ℝ × ℝ ↦ rescaledTime σ p.2) :=
    (continuous_rescaledTime hσ).measurable.comp measurable_snd
  have mV := (measurable_uncurry_classicalRareAuxV vMinus vMid vPlus ε).comp
    (measurable_fst.prodMk mτ)
  have mc2 : Measurable (fun p : ℝ × ℝ ↦ contactCurve2 ε vPlus (rescaledTime σ p.2)) := by
    rw [show (fun p : ℝ × ℝ ↦ contactCurve2 ε vPlus (rescaledTime σ p.2)) =
      fun p ↦ ε + rescaledTime σ p.2 / (1 + vPlus) from funext fun _ ↦ contactCurve2_def _ _ _]
    exact measurable_const.add (mτ.div_const _)
  have mL : Measurable (fun p : ℝ × ℝ ↦ if vMinus = 0 then wMinus
      else wMinus / vMinus * classicalRareAuxV vMinus vMid vPlus ε p.1 (rescaledTime σ p.2)) := by
    split_ifs <;> [exact measurable_const; exact mV.const_mul _]
  have mM : Measurable (fun p : ℝ × ℝ ↦ if vPlus < vMid then
      wMid / vMid * classicalRareAuxV vMinus vMid vPlus ε p.1 (rescaledTime σ p.2)
      else wMid) := by
    split_ifs <;> [exact mV.const_mul _; exact measurable_const]
  change Measurable (fun p : ℝ × ℝ ↦
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε p.1 p.2)
  rw [funext fun p : ℝ × ℝ ↦ (classicalRareSolW_def _ _ _ _ _ _ _ _ p.1 p.2).trans
    (congrArg (dampingFactor σ p.2 * ·)
      (classicalRareAuxW_def vMinus wMinus vMid wMid vPlus wPlus ε p.1 (rescaledTime σ p.2)))]
  exact ((continuous_dampingFactor hσ).measurable.comp measurable_snd).mul
    (Measurable.ite (measurableSet_lt measurable_fst
      ((measurable_leftContactCurve_tau vMid vPlus ε).comp mτ)) mL
      (Measurable.ite (measurableSet_lt measurable_fst mc2) mM measurable_const))

/-- Positivity of rescaled time `τ` inferred from `charCurve1 x₀ v₁ τ < charCurve1 x₀ v₂ τ` when
`0 ≤ v₂ < v₁`. -/
theorem classicalRare_tau_pos_of_charCurve1_lt {x₀ v₁ v₂ τ : ℝ} (hv₂ : 0 ≤ v₂) (hv : v₂ < v₁)
    (hlt : charCurve1 x₀ v₁ τ < charCurve1 x₀ v₂ τ) : 0 < τ := by
  by_contra hle; push Not at hle
  have h1 : (1 + v₂) ^ 2 < (1 + v₁) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have h2 : τ / (1 + v₂) ^ 2 ≤ τ / (1 + v₁) ^ 2 := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonpos_left (inv_anti₀ (by positivity) h1.le) hle
  rw [charCurve1_def, charCurve1_def] at hlt; linarith

/-- Pointwise interval enclosure `min vMinus vPlus ≤ classicalRareAuxV ≤ max vMinus vMid` across
all classical rarefaction regimes. -/
theorem classicalRareAuxV_mem_Icc {vMinus vMid vPlus : ℝ} (ε x τ : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    min vMinus vPlus ≤ classicalRareAuxV vMinus vMid vPlus ε x τ ∧
      classicalRareAuxV vMinus vMid vPlus ε x τ ≤ max vMinus vMid := by
  rcases hreg with ⟨hvMinus, hvPlus, hvpm⟩ | ⟨rfl, rfl, rfl⟩
  · rw [classicalRareAuxV_def]
    have hm_lo : min vMinus vPlus ≤ vMinus := min_le_left _ _
    have hp_lo : min vMinus vPlus ≤ vPlus := min_le_right _ _
    have hd_lo : min vMinus vPlus ≤ vMid := hp_lo.trans hvpm
    have hm_hi : vMinus ≤ max vMinus vMid := le_max_left _ _
    have hd_hi : vMid ≤ max vMinus vMid := le_max_right _ _
    have hp_hi : vPlus ≤ max vMinus vMid := hvpm.trans hd_hi
    have hrare : ∀ {x₀ v₁ v₂ : ℝ}, 0 ≤ v₂ → v₂ ≤ v₁ → charCurve1 x₀ v₁ τ ≤ x →
        x < charCurve1 x₀ v₂ τ → v₂ ≤ rarefactionStateV x₀ x τ ∧
          rarefactionStateV x₀ x τ ≤ v₁ := fun hv₂ hv₁₂ hx_lo hx_hi ↦
      rarefactionStateV_bounds hx_lo hx_hi.le hv₂ hv₁₂
        (classicalRare_tau_pos_of_charCurve1_lt hv₂ (by
          by_contra hge
          exact lt_irrefl _ (le_antisymm hv₁₂ (not_lt.mp hge) ▸ hx_lo.trans_lt hx_hi))
          (hx_lo.trans_lt hx_hi))
    by_cases hlt : vMinus < vMid <;> simp only [hlt, ↓reduceIte]
    · split_ifs with hx1 hx2 hx3
      · exact ⟨hm_lo, hm_hi⟩
      · exact ⟨hd_lo, hd_hi⟩
      · exact ⟨hp_lo.trans (hrare hvPlus hvpm (not_lt.mp hx2) hx3).1,
          (hrare hvPlus hvpm (not_lt.mp hx2) hx3).2.trans hd_hi⟩
      · exact ⟨hp_lo, hp_hi⟩
    · have hdm := not_lt.mp hlt
      split_ifs with hx1 hx2 hx3 hx4
      · exact ⟨hm_lo, hm_hi⟩
      · exact ⟨hd_lo.trans (hrare (hvPlus.trans hvpm) hdm (not_lt.mp hx1) hx2).1,
          (hrare (hvPlus.trans hvpm) hdm (not_lt.mp hx1) hx2).2.trans hm_hi⟩
      · exact ⟨hd_lo, hd_hi⟩
      · exact ⟨hp_lo.trans (hrare hvPlus hvpm (not_lt.mp hx3) hx4).1,
          (hrare hvPlus hvpm (not_lt.mp hx3) hx4).2.trans hd_hi⟩
      · exact ⟨hp_lo, hp_hi⟩
  · rw [classicalRareAuxV_def]; simp only [lt_irrefl, ↓reduceIte, min_self, max_self]
    split_ifs <;> exact ⟨le_rfl, le_rfl⟩

/-- Global nonnegativity `0 ≤ classicalRareSolV` for all `ε, x, t : ℝ` across all classical
rarefaction regimes. -/
theorem classicalRareSolV_nonneg (σ : ℝ → ℝ) {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (x t : ℝ) : 0 ≤ classicalRareSolV σ vMinus vMid vPlus ε x t :=
  (classicalRareSolV_def _ _ _ _ _ _ _).symm ▸ mul_nonneg (dampingFactor_nonneg σ t)
    ((le_min (vMinus_nonneg_of_classicalRare hreg) (vPlus_nonneg_of_classicalRare hreg)).trans
      (classicalRareAuxV_mem_Icc ε x (rescaledTime σ t) hreg).1)

/-- Pointwise spatial bound on `|classicalRareSolV|` independent of `ε`. -/
theorem abs_classicalRareSolV_le (σ : ℝ → ℝ) {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (x t : ℝ) :
    |classicalRareSolV σ vMinus vMid vPlus ε x t| ≤ dampingFactor σ t * max vMinus vMid := by
  rw [abs_of_nonneg (classicalRareSolV_nonneg σ ε hreg x t), classicalRareSolV_def]
  exact mul_le_mul_of_nonneg_left
    (classicalRareAuxV_mem_Icc ε x (rescaledTime σ t) hreg).2 (dampingFactor_nonneg σ t)

/-- Pointwise spatial bound on `|classicalRareSolW|` independent of `ε`. -/
theorem abs_classicalRareSolW_le (σ : ℝ → ℝ) {vMinus vMid vPlus : ℝ} (wMinus wMid wPlus ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (x t : ℝ) :
    |classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t| ≤
      dampingFactor σ t * max (max |wMinus| |wMid|)
        (max |wPlus| (max |wMinus / vMinus| |wMid / vMid| * max vMinus vMid)) := by
  have hh := dampingFactor_nonneg σ t
  rw [classicalRareSolW_def, abs_mul, abs_of_nonneg hh]; refine mul_le_mul_of_nonneg_left ?_ hh
  rw [classicalRareAuxW_def]; dsimp only
  have hV_bds := classicalRareAuxV_mem_Icc ε x (rescaledTime σ t) hreg
  have hV_nn := (le_min (vMinus_nonneg_of_classicalRare hreg)
    (vPlus_nonneg_of_classicalRare hreg)).trans hV_bds.1
  split_ifs with hx1 hv0 hx2 hpm
  · exact (le_max_left |wMinus| |wMid|).trans (le_max_left _ _)
  · rw [abs_mul, abs_of_nonneg hV_nn]
    exact (mul_le_mul (le_max_left _ _) hV_bds.2 hV_nn (le_max_of_le_left (abs_nonneg _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [abs_mul, abs_of_nonneg hV_nn]
    exact (mul_le_mul (le_max_right _ _) hV_bds.2 hV_nn (le_max_of_le_right (abs_nonneg _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right |wMinus| |wMid|).trans (le_max_left _ _)
  · exact (le_max_left |wPlus| _).trans (le_max_right _ _)

/-- Uniform bound on `dampingFactor σ t * B` over compact intervals `t ∈ Icc 0 T`. -/
theorem classicalRare_exists_dampingFactor_mul_bound {σ : ℝ → ℝ} (hσ : Continuous σ) (B T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, dampingFactor σ t * B ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    ((continuous_dampingFactor hσ).mul_const B).continuousOn
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦ (le_abs_self _).trans
    ((Real.norm_eq_abs _ ▸ hC t ht : |dampingFactor σ t * B| ≤ C).trans (le_max_left C 0))⟩

/-- Local boundedness on `[0, ∞)` of `classicalRareSolV` for all `ε : ℝ`. -/
theorem isLocallyBoundedOnHalfPlane_classicalRareSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    IsLocallyBoundedOnHalfPlane (classicalRareSolV σ vMinus vMid vPlus ε) :=
  ⟨measurable_uncurry_classicalRareSolV hσ vMinus vMid vPlus ε, fun _ T _ _ ↦
    let ⟨M, hM0, hM⟩ := classicalRare_exists_dampingFactor_mul_bound hσ (max vMinus vMid) T
    ⟨M, hM0, fun x _ t ht ↦ (abs_classicalRareSolV_le σ ε hreg x t).trans (hM t ht)⟩⟩

/-- Local boundedness on `[0, ∞)` of `classicalRareSolW` for all `ε : ℝ`. -/
theorem isLocallyBoundedOnHalfPlane_classicalRareSolW {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ} (wMinus wMid wPlus ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    IsLocallyBoundedOnHalfPlane (classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε) :=
  ⟨measurable_uncurry_classicalRareSolW hσ vMinus wMinus vMid wMid vPlus wPlus ε, fun _ T _ _ ↦
    let ⟨M, hM0, hM⟩ := classicalRare_exists_dampingFactor_mul_bound hσ (max (max |wMinus| |wMid|)
      (max |wPlus| (max |wMinus / vMinus| |wMid / vMid| * max vMinus vMid))) T
    ⟨M, hM0, fun x _ t ht ↦
      (abs_classicalRareSolW_le σ wMinus wMid wPlus ε hreg x t).trans (hM t ht)⟩⟩

/-- Locally finite signed Radon measure associated with `classicalRareSolV`. -/
def classicalRareSolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ} (ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (classicalRareSolV σ vMinus vMid vPlus ε)
    (isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg)

/-- Locally finite signed Radon measure associated with `classicalRareSolW`. -/
def classicalRareSolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (wMinus wMid wPlus ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε)
    (isLocallyBoundedOnHalfPlane_classicalRareSolW hσ wMinus wMid wPlus ε hreg)

theorem classicalRareSolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    classicalRareSolVMeasure hσ ε hreg =
      radonOfSpacetimeFun (classicalRareSolV σ vMinus vMid vPlus ε)
        (isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg) := by
  unfold classicalRareSolVMeasure
  rfl

theorem classicalRareSolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus : ℝ}
    (wMinus wMid wPlus ε : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    classicalRareSolWMeasure hσ wMinus wMid wPlus ε hreg =
      radonOfSpacetimeFun (classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε)
        (isLocallyBoundedOnHalfPlane_classicalRareSolW hσ wMinus wMid wPlus ε hreg) := by
  unfold classicalRareSolWMeasure
  rfl

end Papers.arxiv_2607_29029
