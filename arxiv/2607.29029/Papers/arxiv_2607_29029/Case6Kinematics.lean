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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2607_29029.Case5Kinematics

/-!
# Case 6 Delta-Shock Kinematics, Split-Delta RH Equations, and Radon Measures

This module formalizes the kinematic interaction geometry, split-delta Rankine–Hugoniot
equations, unified spacetime solution fields, compact-set bounds, and Radon measure packaging for
Regime D1 (`vMinus = 0`, `0 < vMid`, `vMid ≤ vPlus`), covering both strict Case 6
(`0 = vMinus < vMid < vPlus`) where the left delta shock `δS` overtakes the right 1-shock
`S₁^(~)` to form a new delta shock `δS₁` parallel to `J₂^(*1)`, and the non-interacting boundary
`vMid = vPlus > 0`.

## Main declarations

* `Papers.arxiv_2607_29029.case6Tau1`, `Papers.arxiv_2607_29029.case6X1`,
  `Papers.arxiv_2607_29029.case6PostDeltaX`: interaction coordinates and post-interaction
  delta-shock trajectory `x_{δ₁}(τ)` for Case 6.
* `Papers.arxiv_2607_29029.case6_splitDelta_rh_pairing_eq`,
  `Papers.arxiv_2607_29029.case6_splitCurveDelta_flux_eq`,
  `case6_splitDelta_rh_solve`: split-delta Rankine–Hugoniot equations forcing
  `α₋ = 0` and the exact formula for `α₊(t)`.
* `Papers.arxiv_2607_29029.case6SolV`, `Papers.arxiv_2607_29029.case6SolWReg`,
  `Papers.arxiv_2607_29029.case6DeltaCurve`, `Papers.arxiv_2607_29029.case6DeltaWeight`,
  `Papers.arxiv_2607_29029.case6SolVMeasure`, `Papers.arxiv_2607_29029.case6SolWMeasure`,
  `Papers.arxiv_2607_29029.case6Sol_postInteraction`: unified solution fields, locally finite
  signed Radon measures on `ClosedUpperHalfPlane`, and post-interaction wave structure
  Eq. (40).

## Source correspondence

* Case 6 kinematics, split-delta Rankine–Hugoniot equations, and post-interaction solution
  Eq. (40): Section 3, Case 6 (Eq. (33)–Eq. (40), `main.tex`, lines 892–978).

## Formalization Notes

* Section 4, Case 6 numerical example (`main.tex`, line 1484 on Table 8 data): prints leading
  weight `(4 / 3) h(t)` instead of `(8 / 3) h(t)` given by `case6DeltaWeight`; refuted in
  `NumericalScheme.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Topology ENNReal NNReal

/-! ### 1. Case 6 Kinematics, Interaction Point, and Curve Ordering -/

/-- Rescaled first interaction time `τ_{*1} = 2 * ε * (1 + vMid) * (1 + vPlus) / vPlus` in Case 6,
where `δS` along `-ε + τ / (1 + vMid)` catches `S₁^(~)` along `ε + τ / ((1 + vMid) * (1 + vPlus))`.
-/
noncomputable def case6Tau1 (vMid vPlus ε : ℝ) : ℝ :=
  2 * ε * (1 + vMid) * (1 + vPlus) / vPlus

/-- Spatial first interaction coordinate `x_{*1} = ε * (2 + vPlus) / vPlus` in Case 6. -/
noncomputable def case6X1 (vPlus ε : ℝ) : ℝ := ε * (2 + vPlus) / vPlus

/-- Post-interaction delta-shock curve `x_{δ₁}(τ)` for `τ ≥ τ_{*1}` in strict Case 6. -/
noncomputable def case6PostDeltaX (vMid vPlus ε τ : ℝ) : ℝ :=
  case6X1 vPlus ε + (τ - case6Tau1 vMid vPlus ε) / (1 + vPlus)

/-- Unified delta-shock trajectory in rescaled time `τ` covering both `vMid < vPlus` and the
non-interacting boundary `vMid = vPlus`. -/
noncomputable def case6DeltaCurveTau (vMid vPlus ε τ : ℝ) : ℝ :=
  if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ τ then case6PostDeltaX vMid vPlus ε τ
  else contactCurve2 (-ε) vMid τ

/-- Unified middle shock/contact wave curve in rescaled time `τ` for `0 < vMid ≤ vPlus`. -/
noncomputable def case6ShockCurveTau (vMid vPlus ε τ : ℝ) : ℝ :=
  if vMid < vPlus ∧ τ < case6Tau1 vMid vPlus ε then shockCurve1 ε vMid vPlus τ
  else if vMid < vPlus then case6PostDeltaX vMid vPlus ε τ
  else contactCurve2 ε vPlus τ

theorem case6Tau1_def (vMid vPlus ε : ℝ) :
    case6Tau1 vMid vPlus ε = 2 * ε * (1 + vMid) * (1 + vPlus) / vPlus := by
  unfold case6Tau1; rfl

theorem case6X1_def (vPlus ε : ℝ) :
    case6X1 vPlus ε = ε * (2 + vPlus) / vPlus := by
  unfold case6X1; rfl

theorem case6PostDeltaX_def (vMid vPlus ε τ : ℝ) :
    case6PostDeltaX vMid vPlus ε τ =
      case6X1 vPlus ε + (τ - case6Tau1 vMid vPlus ε) / (1 + vPlus) := by
  unfold case6PostDeltaX; rfl

theorem case6DeltaCurveTau_def (vMid vPlus ε τ : ℝ) :
    case6DeltaCurveTau vMid vPlus ε τ =
      if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ τ then case6PostDeltaX vMid vPlus ε τ
      else contactCurve2 (-ε) vMid τ := by
  unfold case6DeltaCurveTau; rfl

theorem case6ShockCurveTau_def (vMid vPlus ε τ : ℝ) :
    case6ShockCurveTau vMid vPlus ε τ =
      if vMid < vPlus ∧ τ < case6Tau1 vMid vPlus ε then shockCurve1 ε vMid vPlus τ
      else if vMid < vPlus then case6PostDeltaX vMid vPlus ε τ
      else contactCurve2 ε vPlus τ := by
  unfold case6ShockCurveTau; rfl

theorem case6Tau1_pos {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    0 < case6Tau1 vMid vPlus ε := by
  rw [case6Tau1_def]; positivity

/-- The initial delta shock `δS` and 1-shock `S₁^(~)` intersect at
`(case6X1 vPlus ε, case6Tau1 vMid vPlus ε)`. -/
theorem case6_firstInteraction_eq {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus)
    (ε : ℝ) :
    contactCurve2 (-ε) vMid (case6Tau1 vMid vPlus ε) = case6X1 vPlus ε ∧
      shockCurve1 ε vMid vPlus (case6Tau1 vMid vPlus ε) = case6X1 vPlus ε := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [contactCurve2_def, shockCurve1_def, case6Tau1_def, case6X1_def]
  constructor <;> (field_simp; ring)

/-- Exact strength of the initial delta shock `δS` at the first interaction time `t_{*1}`:
`α(t_{*1}) = 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * h(t_{*1})`. -/
theorem case6_alpha_at_tau1 (σ : ℝ → ℝ) (wMinus : ℝ) {vMid vPlus : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (ε : ℝ) {t₁ : ℝ} (ht₁ : rescaledTime σ t₁ = case6Tau1 vMid vPlus ε) :
    dampingFactor σ t₁ * (wMinus * vMid / (1 + vMid)) * rescaledTime σ t₁ =
      2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t₁ := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [ht₁, case6Tau1_def]; field_simp

/-- Existence and uniqueness of the physical first interaction time `t_{*1} > 0` in Case 6 whenever
`rescaledTime σ` diverges at `+∞`. -/
theorem existsUnique_case6_t1 {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vMid vPlus ε : ℝ}
    (hvMid : 0 < vMid) (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    ∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime σ t₁ = case6Tau1 vMid vPlus ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ (case6Tau1_pos hvMid hvPlus hε)

theorem case6PostDeltaX_at_tau1 (vMid vPlus ε : ℝ) :
    case6PostDeltaX vMid vPlus ε (case6Tau1 vMid vPlus ε) = case6X1 vPlus ε := by
  simp [case6PostDeltaX_def]

/-- Constant spatial separation `2 * ε * vMid / vPlus` between `J₂^(*1)` and `δS₁` for all `τ`. -/
theorem contactCurve2_sub_case6PostDeltaX {vMid vPlus : ℝ} (hvPlus : 0 < vPlus) (ε τ : ℝ) :
    contactCurve2 ε vPlus τ - case6PostDeltaX vMid vPlus ε τ = 2 * ε * vMid / vPlus := by
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hvp : vPlus ≠ 0 := hvPlus.ne'
  rw [contactCurve2_def, case6PostDeltaX_def, case6X1_def, case6Tau1_def]
  field_simp; ring

theorem case6PostDeltaX_lt_contactCurve2 {vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (τ : ℝ) :
    case6PostDeltaX vMid vPlus ε τ < contactCurve2 ε vPlus τ := by
  have hdiff := contactCurve2_sub_case6PostDeltaX (vMid := vMid) hvPlus ε τ
  have hpos : 0 < 2 * ε * vMid / vPlus := by positivity
  linarith

theorem contactCurve2_lt_shockCurve1_of_lt_tau1 {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hτ : τ < case6Tau1 vMid vPlus ε) :
    contactCurve2 (-ε) vMid τ < shockCurve1 ε vMid vPlus τ := by
  have h1m : 0 < 1 + vMid := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  rw [contactCurve2_def, shockCurve1_def]
  rw [case6Tau1_def, lt_div_iff₀ hvPlus] at hτ
  have heq : shockCurve1 ε vMid vPlus τ - contactCurve2 (-ε) vMid τ =
      (2 * ε * (1 + vMid) * (1 + vPlus) - τ * vPlus) / ((1 + vMid) * (1 + vPlus)) := by
    rw [shockCurve1_def, contactCurve2_def]; field_simp [h1m.ne', h1p.ne']; ring
  rw [shockCurve1_def, contactCurve2_def] at heq
  have hpos : 0 < (2 * ε * (1 + vMid) * (1 + vPlus) - τ * vPlus) / ((1 + vMid) * (1 + vPlus)) :=
    div_pos (by linarith) (mul_pos h1m h1p)
  linarith

theorem hasDerivAt_case6PostDeltaX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ case6PostDeltaX vMid vPlus ε (rescaledTime σ s))
      (charSpeed2 (dampingFactor σ t) vPlus) t := by
  have heq : (fun s ↦ case6PostDeltaX vMid vPlus ε (rescaledTime σ s)) =
      fun s ↦ case6X1 vPlus ε + (rescaledTime σ s - case6Tau1 vMid vPlus ε) / (1 + vPlus) :=
    funext fun s ↦ case6PostDeltaX_def _ _ _ _
  rw [heq]
  exact (((hasDerivAt_rescaledTime hσ t).sub_const _).div_const _).const_add _ |>.congr_deriv
    (by rw [charSpeed2_def, inv_eq_one_div, div_div, mul_comm])

theorem continuous_case6DeltaCurveTau {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus) :
    Continuous (case6DeltaCurveTau vMid vPlus ε) := by
  by_cases hv : vMid < vPlus
  · have hfn : case6DeltaCurveTau vMid vPlus ε = fun τ ↦
        if case6Tau1 vMid vPlus ε ≤ τ then case6PostDeltaX vMid vPlus ε τ
        else contactCurve2 (-ε) vMid τ :=
      funext fun τ ↦ by simp [case6DeltaCurveTau, hv]
    rw [hfn]
    refine Continuous.if_le
      (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
      (continuous_contactCurve2_tau (-ε) vMid) continuous_const continuous_id fun τ hτ ↦ ?_
    subst hτ; rw [case6PostDeltaX_at_tau1, (case6_firstInteraction_eq hvMid hvPlus ε).1]
  · have hfn : case6DeltaCurveTau vMid vPlus ε = contactCurve2 (-ε) vMid :=
      funext fun τ ↦ by simp [case6DeltaCurveTau, hv]
    rw [hfn]; exact continuous_contactCurve2_tau (-ε) vMid

theorem continuous_case6ShockCurveTau {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus) :
    Continuous (case6ShockCurveTau vMid vPlus ε) := by
  by_cases hv : vMid < vPlus
  · have hfn : case6ShockCurveTau vMid vPlus ε = fun τ ↦
        if case6Tau1 vMid vPlus ε ≤ τ then case6PostDeltaX vMid vPlus ε τ
        else shockCurve1 ε vMid vPlus τ := by
      ext τ; dsimp only [case6ShockCurveTau]
      by_cases hlt : τ < case6Tau1 vMid vPlus ε
      · simp [hv, hlt, not_le.mpr hlt]
      · simp [hv, hlt, not_lt.mp hlt]
    rw [hfn]
    have hs1_cont : Continuous (shockCurve1 ε vMid vPlus) := by
      have heq : shockCurve1 ε vMid vPlus = fun τ ↦ ε + τ / ((1 + vMid) * (1 + vPlus)) :=
        funext (shockCurve1_def ε vMid vPlus)
      rw [heq]; exact continuous_const.add (continuous_id.div_const _)
    refine Continuous.if_le
      (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
      hs1_cont continuous_const continuous_id fun τ hτ ↦ ?_
    subst hτ; rw [case6PostDeltaX_at_tau1, (case6_firstInteraction_eq hvMid hvPlus ε).2]
  · have hfn : case6ShockCurveTau vMid vPlus ε = contactCurve2 ε vPlus :=
      funext fun τ ↦ by simp [case6ShockCurveTau, hv]
    rw [hfn]; exact continuous_contactCurve2_tau ε vPlus

theorem case6Curves_mono {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus)
    (hε : 0 < ε) (hτ : 0 ≤ τ) :
    case6DeltaCurveTau vMid vPlus ε τ ≤ case6ShockCurveTau vMid vPlus ε τ ∧
      case6ShockCurveTau vMid vPlus ε τ ≤ contactCurve2 ε vPlus τ := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  rcases hv.eq_or_lt with rfl | hv_lt
  · simp only [case6DeltaCurveTau, case6ShockCurveTau, lt_irrefl, false_and, ↓reduceIte,
      contactCurve2_def]
    exact ⟨by linarith, le_rfl⟩
  · by_cases hlt : τ < case6Tau1 vMid vPlus ε
    · simp only [case6DeltaCurveTau, case6ShockCurveTau, hv_lt, hlt, not_le_of_gt hlt,
        and_false, and_self, ↓reduceIte]
      exact ⟨(contactCurve2_lt_shockCurve1_of_lt_tau1 hvMid hvPlus hlt).le, by
        rcases hτ.eq_or_lt with rfl | hτ_pos
        · simp
        · exact (shockCurve1_lt_contactCurve2_right hvMid (by linarith) hτ_pos).le⟩
    · have hle := not_lt.mp hlt
      simp only [case6DeltaCurveTau, case6ShockCurveTau, hv_lt, hlt, hle, and_false, and_self,
        ↓reduceIte]
      exact ⟨le_rfl, (case6PostDeltaX_lt_contactCurve2 hvMid hvPlus hε τ).le⟩

/-! ### 2. Split-Delta Rankine–Hugoniot Equations -/

/-- Exact split-delta Rankine–Hugoniot pairing decomposition along `γ(s) = x_{δ₁}(Λ(s))` on
`t > t₁`: pairing the split delta `(αMinus D⁻, αPlus D⁺)` against a test function `ψ` using the
split-delta product `m(G · D)` (`G₀ = 1 / (h + 0)`, `G₁ = 1 / (h + h * vPlus)`) and moving the
bulk jump residual across `(0, h wMinus)` and `(h vPlus, h (vPlus * wMid / vMid))` to the RHS
equates the temporal derivative of `(αMinus + αPlus) ψ` to the curve pairing minus the bulk jump
residual plus the singular `δ` and `δ'` residuals. -/
theorem case6_splitDelta_rh_pairing_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    {wMinus vMid wMid vPlus : ℝ} (_hvMid : 0 < vMid) (hvPlus : 0 < vPlus) (ε : ℝ)
    {αMinus αPlus αMinus' αPlus' : ℝ → ℝ} {t : ℝ}
    (hαM : HasDerivAt αMinus (αMinus' t) t) (hαP : HasDerivAt αPlus (αPlus' t) t)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    let γ : ℝ → ℝ := fun s ↦ case6PostDeltaX vMid vPlus ε (rescaledTime σ s)
    let W₁ : ℝ := vPlus * wMid / vMid
    HasDerivAt (fun s ↦ (αMinus s + αPlus s) * ψ (γ s, s))
      ((αMinus t + αPlus t) * (partialT ψ (γ t) t - σ t * ψ (γ t, t)) +
        (αMinus t / (dampingFactor σ t * (1 + 0)) +
          αPlus t / (dampingFactor σ t * (1 + vPlus))) * partialX ψ (γ t) t -
        ((langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * W₁) -
          langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus)) -
          charSpeed2 (dampingFactor σ t) vPlus *
            (dampingFactor σ t * W₁ - dampingFactor σ t * wMinus)) * ψ (γ t, t) +
        (wMinus / (1 + vPlus) - wMinus + αMinus' t + αPlus' t +
          σ t * (αMinus t + αPlus t)) * ψ (γ t, t) -
        ((αMinus t / dampingFactor σ t) * (1 / (1 + 0) - 1 / (1 + vPlus))) *
          partialX ψ (γ t) t) t := by
  intro γ W₁
  have hh_ne := dampingFactor_ne_zero σ t
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hd_γ := hasDerivAt_case6PostDeltaX_rescaledTime hσ vMid vPlus ε t
  have hd_sum := (hαM.add hαP).mul (hasDerivAt_comp_curve hψ hd_γ)
  refine hd_sum.congr_deriv ?_
  have hfluxL : langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus) = wMinus := by
    simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMinus
  rw [langmuirFluxW_mul_eq hh_ne vPlus W₁, hfluxL, auxFluxW_def, charSpeed2_def]
  change (αMinus' t + αPlus' t) * ψ (γ t, t) +
      (αMinus t + αPlus t) * (partialT ψ (γ t) t +
        (1 / ((1 + vPlus) * dampingFactor σ t)) * partialX ψ (γ t) t) = _
  field_simp [h1p, hh_ne]; ring

/-- Connection to `splitCurveDelta` in `M_Γ`: for locally bounded split weights
`αMinus, αPlus` along `Υ = case6DeltaCurve σ vMid vPlus ε`, evaluating the split-delta product
`m(G · D)` on the piecewise continuous flux factor `(1 / (h + v))` gives the curve weight
`αMinus(t) / h(t) + αPlus(t) / (h(t) * (1 + vPlus))`. -/
theorem case6_splitCurveDelta_flux_eq (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus)
    (G : SplitContinuousSpace (curvePartition Υ))
    {σ : ℝ → ℝ} {vPlus : ℝ}
    (hG₀ : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      G 0 ⟨(Υ t, t), mem_closure_curvePartition_zero Υ hΥ ht⟩ = 1 / dampingFactor σ t)
    (hG₁ : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      G 1 ⟨(Υ t, t), mem_closure_curvePartition_one Υ hΥ ht⟩ =
        1 / ((1 + vPlus) * dampingFactor σ t))
    (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    splitSum (curvePartition_subset_closedUpperHalfPlane Υ)
        (splitMul G (splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus)) f =
      ∫ t in Ici (0 : ℝ),
        (αMinus t / dampingFactor σ t + αPlus t / ((1 + vPlus) * dampingFactor σ t)) *
          extendClosedHalfPlane f (Υ t, t) := by
  rw [splitSum_splitMul_splitCurveDelta, radonOfSpacetimeCurve_apply]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  rw [splitMulCurveWeight_of_nonneg Υ hΥ αMinus αPlus G ht, hG₀ t ht, hG₁ t ht]
  ring

/-- Solution of the Case 6 split-delta Rankine–Hugoniot equations: vanishing of the `δ'`
coefficient forces `αMinus(t) = 0`, and vanishing of the `δ` coefficient forces
`(αPlus / h)' = (wMinus * vPlus / (1 + vPlus)) / h`, yielding the closed-form weight `αPlus(t)`.
-/
theorem case6_splitDelta_rh_solve {σ : ℝ → ℝ} (hσ : Continuous σ)
    {wMinus vMid vPlus ε t₁ : ℝ} (hvMid : 0 < vMid) (hv : vMid < vPlus) (_hε : 0 < ε)
    (_ht₁ : 0 < t₁) (hτ₁ : rescaledTime σ t₁ = case6Tau1 vMid vPlus ε)
    {αMinus αPlus αMinus' αPlus' : ℝ → ℝ}
    (hcontM : ContinuousOn αMinus (Ici t₁)) (hcontP : ContinuousOn αPlus (Ici t₁))
    (hderiv : ∀ t : ℝ, t₁ < t →
      HasDerivAt αMinus (αMinus' t) t ∧ HasDerivAt αPlus (αPlus' t) t)
    (hinit : αMinus t₁ + αPlus t₁ =
      2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t₁)
    (hcoeff₁ : ∀ t : ℝ, t₁ < t →
      wMinus / (1 + vPlus) - wMinus + αMinus' t + αPlus' t +
        σ t * (αMinus t + αPlus t) = 0)
    (hcoeff₂ : ∀ t : ℝ, t₁ < t →
      (αMinus t / dampingFactor σ t) * (1 - 1 / (1 + vPlus)) = 0) :
    (∀ t : ℝ, t₁ ≤ t → αMinus t = 0) ∧
      (∀ t : ℝ, t₁ < t →
        HasDerivAt (fun s ↦ αPlus s / dampingFactor σ s)
          ((wMinus * vPlus / (1 + vPlus)) / dampingFactor σ t) t) ∧
      (∀ t : ℝ, t₁ ≤ t →
        αPlus t = 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t +
          (wMinus * vPlus / (1 + vPlus)) * dampingFactor σ t *
            (rescaledTime σ t - case6Tau1 vMid vPlus ε)) := by
  have hvPlus : 0 < vPlus := hvMid.trans hv
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hfac : 1 - 1 / (1 + vPlus) ≠ 0 := by
    rw [show 1 - 1 / (1 + vPlus) = vPlus / (1 + vPlus) by field_simp; ring]
    exact div_ne_zero hvPlus.ne' h1p
  have hM_pos : ∀ t : ℝ, t₁ < t → αMinus t = 0 := fun t ht ↦ by
    have h0 := (mul_eq_zero.mp (hcoeff₂ t ht)).resolve_right hfac
    exact (div_eq_zero_iff.mp h0).resolve_right (dampingFactor_ne_zero σ t)
  have hM_ge : ∀ t : ℝ, t₁ ≤ t → αMinus t = 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · have htend : Tendsto αMinus (𝓝[>] t₁) (𝓝 (αMinus t₁)) :=
        (hcontM t₁ le_rfl).mono_left (nhdsWithin_mono _ fun _ h ↦ h.le)
      have hev : αMinus =ᶠ[𝓝[>] t₁] fun _ ↦ 0 :=
        eventually_nhdsWithin_of_forall fun s (hs : t₁ < s) ↦ hM_pos s hs
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
    · exact hM_pos t hgt
  have hM'_pos : ∀ t : ℝ, t₁ < t → αMinus' t = 0 := fun t ht ↦ by
    have hev : αMinus =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hM_pos s hs
    exact (hderiv t ht).1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hP_deriv : ∀ t : ℝ, t₁ < t →
      HasDerivAt (fun s ↦ αPlus s / dampingFactor σ s)
        ((wMinus * vPlus / (1 + vPlus)) / dampingFactor σ t) t := fun t ht ↦ by
    have hh_ne := dampingFactor_ne_zero σ t
    have hd := (hderiv t ht).2.div (hasDerivAt_dampingFactor hσ t) hh_ne
    refine hd.congr_deriv ?_
    have hc1 := hcoeff₁ t ht
    rw [hM_pos t ht, hM'_pos t ht] at hc1
    have hα' : αPlus' t + σ t * αPlus t = wMinus * vPlus / (1 + vPlus) := by
      have heq : wMinus - wMinus / (1 + vPlus) = wMinus * vPlus / (1 + vPlus) := by
        field_simp; ring
      linarith
    have hquot : (αPlus' t * dampingFactor σ t -
        αPlus t * (-σ t * dampingFactor σ t)) / dampingFactor σ t ^ 2 =
        (αPlus' t + σ t * αPlus t) / dampingFactor σ t := by
      field_simp; ring
    rw [hquot, hα']
  have hP_eq : ∀ t : ℝ, t₁ ≤ t →
      αPlus t = 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t +
        (wMinus * vPlus / (1 + vPlus)) * dampingFactor σ t *
          (rescaledTime σ t - case6Tau1 vMid vPlus ε) := fun t ht ↦ by
    let c := wMinus * vPlus / (1 + vPlus)
    let F : ℝ → ℝ := fun s ↦ αPlus s / dampingFactor σ s - c * rescaledTime σ s
    have hF_cont : ContinuousOn F (Icc t₁ t) :=
      (hcontP.mono Icc_subset_Ici_self |>.div
        (continuous_dampingFactor hσ).continuousOn (fun s _ ↦ dampingFactor_ne_zero σ s)).sub
        (continuousOn_const.mul (continuous_rescaledTime hσ).continuousOn)
    have hF_deriv : ∀ s ∈ Ioo t₁ t, HasDerivAt F 0 s := fun s hs ↦ by
      refine ((hP_deriv s hs.1).sub ((hasDerivAt_rescaledTime hσ s).const_mul c)).congr_deriv ?_
      dsimp only [c]; rw [inv_eq_one_div]; ring
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hconst
    have hFt1 : F t₁ = 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) -
        c * case6Tau1 vMid vPlus ε := by
      have hαP_t1 : αPlus t₁ = 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) *
          dampingFactor σ t₁ := by
        linarith [hM_ge t₁ le_rfl]
      dsimp only [F]; rw [hαP_t1, hτ₁, mul_div_cancel_right₀ _ (dampingFactor_ne_zero σ t₁)]
    have hFt : αPlus t / dampingFactor σ t =
        2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) +
          c * (rescaledTime σ t - case6Tau1 vMid vPlus ε) := by
      dsimp only [F] at hconst hFt1; linarith
    have hh_ne := dampingFactor_ne_zero σ t
    rw [div_eq_iff hh_ne] at hFt; rw [hFt]; dsimp only [c]; ring
  exact ⟨hM_ge, hP_deriv, hP_eq⟩

/-! ### 3. Unified Case 6 Solution Fields, Bounds, and Radon Measures -/

/-- First-component global solution `v(x, t)` in Regime D1 (`vMinus = 0 < vMid ≤ vPlus`), taking the
right-hand limit along the delta-shock trajectory. -/
noncomputable def case6SolV (σ : ℝ → ℝ) (vMid vPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if x < case6DeltaCurveTau vMid vPlus ε τ then 0
    else if x < case6ShockCurveTau vMid vPlus ε τ then h * vMid
    else h * vPlus
  else 0

/-- Regular bulk part `w_reg(x, t)` of the second-component global solution in Regime D1. -/
noncomputable def case6SolWReg (σ : ℝ → ℝ) (wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if x < case6DeltaCurveTau vMid vPlus ε τ then h * wMinus
    else if x < case6ShockCurveTau vMid vPlus ε τ then h * wMid
    else if x < contactCurve2 ε vPlus τ then h * (vPlus * wMid / vMid)
    else h * wPlus
  else 0

/-- Singular delta-shock curve `case6DeltaCurve` in Regime D1 (`0 < vMid ≤ vPlus`). -/
noncomputable def case6DeltaCurve (σ : ℝ → ℝ) (vMid vPlus ε t : ℝ) : ℝ :=
  if 0 < ε then case6DeltaCurveTau vMid vPlus ε (max (rescaledTime σ t) 0) else 0

/-- Singular Dirac weight `α(t)` along `case6DeltaCurve` in Regime D1 (`0 < vMid ≤ vPlus`). -/
noncomputable def case6DeltaWeight (σ : ℝ → ℝ) (wMinus vMid vPlus ε t : ℝ) : ℝ :=
  if 0 < ε ∧ 0 ≤ t then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ τ then
      2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * h +
        h * (wMinus * vPlus / (1 + vPlus)) * (τ - case6Tau1 vMid vPlus ε)
    else
      h * (wMinus * vMid / (1 + vMid)) * τ
  else 0

theorem case6SolV_def (σ : ℝ → ℝ) (vMid vPlus ε x t : ℝ) :
    case6SolV σ vMid vPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if x < case6DeltaCurveTau vMid vPlus ε τ then 0
        else if x < case6ShockCurveTau vMid vPlus ε τ then h * vMid
        else h * vPlus
      else 0 := by
  unfold case6SolV; rfl

theorem case6SolWReg_def (σ : ℝ → ℝ) (wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if x < case6DeltaCurveTau vMid vPlus ε τ then h * wMinus
        else if x < case6ShockCurveTau vMid vPlus ε τ then h * wMid
        else if x < contactCurve2 ε vPlus τ then h * (vPlus * wMid / vMid)
        else h * wPlus
      else 0 := by
  unfold case6SolWReg; rfl

theorem case6DeltaCurve_def (σ : ℝ → ℝ) (vMid vPlus ε t : ℝ) :
    case6DeltaCurve σ vMid vPlus ε t =
      if 0 < ε then case6DeltaCurveTau vMid vPlus ε (max (rescaledTime σ t) 0) else 0 := by
  unfold case6DeltaCurve; rfl

theorem case6DeltaWeight_def (σ : ℝ → ℝ) (wMinus vMid vPlus ε t : ℝ) :
    case6DeltaWeight σ wMinus vMid vPlus ε t =
      if 0 < ε ∧ 0 ≤ t then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ τ then
          2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * h +
            h * (wMinus * vPlus / (1 + vPlus)) * (τ - case6Tau1 vMid vPlus ε)
        else
          h * (wMinus * vMid / (1 + vMid)) * τ
      else 0 := by
  unfold case6DeltaWeight; rfl

theorem case6SolV_zero (σ : ℝ → ℝ) {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus)
    (hε : 0 < ε) (x : ℝ) :
    case6SolV σ vMid vPlus ε x 0 = perturbedInitV 0 vMid vPlus ε x := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  have hnot1 : ¬ (vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ 0) := by
    rintro ⟨_, hle⟩; exact (not_le_of_gt (case6Tau1_pos hvMid hvPlus hε)) hle
  have hs0 : case6ShockCurveTau vMid vPlus ε 0 = ε := by
    by_cases hlt : vMid < vPlus
    · simp [case6ShockCurveTau, hlt, case6Tau1_pos hvMid hvPlus hε]
    · simp [case6ShockCurveTau, hlt]
  simp only [case6SolV, perturbedInitV_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, case6DeltaCurveTau, hnot1, contactCurve2_zero, hs0, one_mul]

theorem case6SolWReg_zero (σ : ℝ → ℝ) (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) {ε : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε) (x : ℝ) :
    case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x 0 =
      perturbedInitW wMinus wMid wPlus ε x := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  have hnot1 : ¬ (vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ 0) := by
    rintro ⟨_, hle⟩; exact (not_le_of_gt (case6Tau1_pos hvMid hvPlus hε)) hle
  have hs0 : case6ShockCurveTau vMid vPlus ε 0 = ε := by
    by_cases hlt : vMid < vPlus
    · simp [case6ShockCurveTau, hlt, case6Tau1_pos hvMid hvPlus hε]
    · simp [case6ShockCurveTau, hlt]
  simp only [case6SolWReg, perturbedInitW_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, case6DeltaCurveTau, hnot1, contactCurve2_zero, hs0, one_mul]
  by_cases hx1 : x < -ε
  · simp [hx1]
  · by_cases hx2 : x < ε <;> simp [hx1, hx2]

@[simp] theorem case6DeltaWeight_zero (σ : ℝ → ℝ) (wMinus : ℝ) {vMid vPlus : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    case6DeltaWeight σ wMinus vMid vPlus ε 0 = 0 := by
  by_cases hε : 0 < ε
  · have hvPlus : 0 < vPlus := hvMid.trans_le hv
    have hnot1 : ¬ (vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ 0) := by
      rintro ⟨_, hle⟩; exact (not_le_of_gt (case6Tau1_pos hvMid hvPlus hε)) hle
    simp [case6DeltaWeight, hε, hnot1]
  · simp [case6DeltaWeight, hε]

/-- Post-interaction wave structure for `0 < vMid < vPlus`, `0 < ε`, and `τ ≥ case6Tau1`:
`(0, h wMinus) + δS₁ + (h vPlus, h W_{*1}) + J₂^(*1) + (h vPlus, h wPlus)`. -/
theorem case6Sol_postInteraction {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ}
    (hvMid : 0 < vMid) (hv : vMid < vPlus) (hε : 0 < ε)
    (hτ : case6Tau1 vMid vPlus ε ≤ rescaledTime σ t) :
    (case6SolV σ vMid vPlus ε x t =
      if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t) then 0
      else dampingFactor σ t * vPlus) ∧
    (case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t =
      if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t) then dampingFactor σ t * wMinus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMid / vMid)
      else dampingFactor σ t * wPlus) ∧
    case6DeltaCurve σ vMid vPlus ε t = case6PostDeltaX vMid vPlus ε (rescaledTime σ t) ∧
    case6DeltaWeight σ wMinus vMid vPlus ε t =
      2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t +
        dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
          (rescaledTime σ t - case6Tau1 vMid vPlus ε) := by
  have hvPlus : 0 < vPlus := hvMid.trans hv
  have hτ_pos : 0 < rescaledTime σ t := (case6Tau1_pos hvMid hvPlus hε).trans_le hτ
  have ht_nn : 0 ≤ t := (rescaledTime_nonneg_iff hσ).mp hτ_pos.le
  have hmax : max (rescaledTime σ t) 0 = rescaledTime σ t := max_eq_left hτ_pos.le
  have hnot : ¬ rescaledTime σ t < case6Tau1 vMid vPlus ε := not_lt.mpr hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [case6SolV, hε, hmax, case6DeltaCurveTau, case6ShockCurveTau, hv, hτ, hnot,
      and_false, and_self, ↓reduceIte]
    by_cases hx : x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t) <;> simp [hx]
  · simp only [case6SolWReg, hε, hmax, case6DeltaCurveTau, case6ShockCurveTau, hv, hτ, hnot,
      and_false, and_self, ↓reduceIte]
    by_cases hx1 : x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t)
    · simp [hx1]
    · by_cases hx2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx1, hx2]
  · simp [case6DeltaCurve, hε, hmax, case6DeltaCurveTau, hv, hτ]
  · simp [case6DeltaWeight, hε, ht_nn, hmax, hv, hτ]

theorem case6SolV_nonneg (σ : ℝ → ℝ) {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus)
    (ε x t : ℝ) : 0 ≤ case6SolV σ vMid vPlus ε x t := by
  have hh := dampingFactor_nonneg σ t
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  by_cases hε : 0 < ε
  · simp only [case6SolV, hε, ↓reduceIte]; split_ifs <;> positivity
  · simp [case6SolV, hε]

theorem abs_case6SolV_le (σ : ℝ → ℝ) {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus)
    (ε x t : ℝ) : |case6SolV σ vMid vPlus ε x t| ≤ dampingFactor σ t * vPlus := by
  rw [abs_of_nonneg (case6SolV_nonneg σ hvMid hv ε x t)]
  have hh := dampingFactor_nonneg σ t
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  by_cases hε : 0 < ε
  · simp only [case6SolV, hε, ↓reduceIte]; split_ifs
    · exact mul_nonneg hh hvPlus.le
    · exact mul_le_mul_of_nonneg_left hv hh
    · exact le_rfl
  · simp only [case6SolV, hε, ↓reduceIte]; exact mul_nonneg hh hvPlus.le

theorem abs_case6SolWReg_le (σ : ℝ → ℝ) (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) (ε x t : ℝ) :
    |case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t| ≤
      dampingFactor σ t * max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)) := by
  let B := max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMid / vMid|))
  have hh := dampingFactor_nonneg σ t
  have hB0 : 0 ≤ B := (abs_nonneg wMinus).trans (le_max_left _ _)
  have hmul {c : ℝ} (hc : |c| ≤ B) : |dampingFactor σ t * c| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hc hh
  by_cases hε : 0 < ε
  · simp only [case6SolWReg, hε, ↓reduceIte]; split_ifs
    · exact hmul (le_max_left _ _)
    · exact hmul ((le_max_left _ _).trans (le_max_right _ _))
    · exact hmul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact hmul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · simp only [case6SolWReg, hε, ↓reduceIte, abs_zero]; exact mul_nonneg hh hB0

theorem isLocallyBoundedOnHalfPlane_case6SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case6SolV σ vMid vPlus ε) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case6SolV σ vMid vPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc0 := (continuous_case6DeltaCurveTau (ε := ε) hvMid hvPlus).measurable.comp mτ
      have mc1 := (continuous_case6ShockCurveTau (ε := ε) hvMid hvPlus).measurable.comp mτ
      simp only [case6SolV, hε, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_fst mc0) measurable_const
        (Measurable.ite (measurableSet_lt measurable_fst mc1) (mh.mul_const vMid)
          (mh.mul_const vPlus))
    · simp only [case6SolV, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ hvPlus.le R hT
    exact ⟨M, hM0, fun x hx t ht ↦ (abs_case6SolV_le σ hvMid hv ε x t).trans (hM x hx t ht)⟩

theorem isLocallyBoundedOnHalfPlane_case6SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case6SolWReg σ wMinus vMid wMid vPlus wPlus ε) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case6SolWReg σ wMinus vMid wMid vPlus wPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc0 := (continuous_case6DeltaCurveTau (ε := ε) hvMid hvPlus).measurable.comp mτ
      have mc1 := (continuous_case6ShockCurveTau (ε := ε) hvMid hvPlus).measurable.comp mτ
      have mc2 := (continuous_contactCurve2_tau ε vPlus).measurable.comp mτ
      simp only [case6SolWReg, hε, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_fst mc0) (mh.mul_const wMinus)
        (Measurable.ite (measurableSet_lt measurable_fst mc1) (mh.mul_const wMid)
          (Measurable.ite (measurableSet_lt measurable_fst mc2)
            (mh.mul_const (vPlus * wMid / vMid)) (mh.mul_const wPlus)))
    · simp only [case6SolWReg, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)))) R hT
    exact ⟨M, hM0, fun x hx t ht ↦
      (abs_case6SolWReg_le σ wMinus wMid wPlus ε x t).trans (hM x hx t ht)⟩

theorem continuous_case6DeltaCurve {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    Continuous (case6DeltaCurve σ vMid vPlus ε) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  by_cases hε : 0 < ε
  · have hfn : case6DeltaCurve σ vMid vPlus ε =
        fun t ↦ case6DeltaCurveTau vMid vPlus ε (max (rescaledTime σ t) 0) :=
      funext fun t ↦ by simp [case6DeltaCurve, hε]
    rw [hfn]; exact (continuous_case6DeltaCurveTau hvMid hvPlus).comp
      ((continuous_rescaledTime hσ).max continuous_const)
  · have hfn : case6DeltaCurve σ vMid vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp [case6DeltaCurve, hε]
    rw [hfn]; exact continuous_const

theorem continuous_case6DeltaWeight {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    Continuous (case6DeltaWeight σ wMinus vMid vPlus ε) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  by_cases hε : 0 < ε
  · let h := dampingFactor σ; let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
    have hh : Continuous h := continuous_dampingFactor hσ
    have hτ : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
    let pre : ℝ → ℝ := fun t ↦ h t * (wMinus * vMid / (1 + vMid)) * τ t
    have hpre : Continuous pre := (hh.mul continuous_const).mul hτ
    let posPart : ℝ → ℝ := fun t ↦
      if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ τ t then
        2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * h t +
          h t * (wMinus * vPlus / (1 + vPlus)) * (τ t - case6Tau1 vMid vPlus ε)
      else pre t
    have hposPart : Continuous posPart := by
      by_cases hlt : vMid < vPlus
      · have hfn : posPart = fun t ↦
            if case6Tau1 vMid vPlus ε ≤ τ t then
              2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * h t +
                h t * (wMinus * vPlus / (1 + vPlus)) * (τ t - case6Tau1 vMid vPlus ε)
            else pre t := funext fun t ↦ by simp [posPart, hlt]
        rw [hfn]
        refine Continuous.if_le ((continuous_const.mul hh).add
            ((hh.mul continuous_const).mul (hτ.sub continuous_const)))
          hpre continuous_const hτ fun t ht_eq ↦ ?_
        dsimp only [pre]
        rw [← ht_eq, sub_self, mul_zero, add_zero, case6Tau1_def]
        have h1m : 1 + vMid ≠ 0 := by linarith
        have hvp : vPlus ≠ 0 := hvPlus.ne'
        field_simp
      · have hfn : posPart = pre := funext fun t ↦ by simp [posPart, hlt]
        rw [hfn]; exact hpre
    have hfn : case6DeltaWeight σ wMinus vMid vPlus ε = fun t ↦ if 0 ≤ t then posPart t else 0 := by
      ext t; dsimp only [case6DeltaWeight, posPart, pre, h, τ]
      by_cases ht : 0 ≤ t <;> simp [hε, ht]
    rw [hfn]
    refine Continuous.if_le hposPart continuous_const continuous_const continuous_id fun t h0 ↦ ?_
    subst h0
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hnot : ¬ (vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ 0) :=
      fun ⟨_, hle⟩ ↦ (not_le_of_gt (case6Tau1_pos hvMid hvPlus hε)) hle
    dsimp only [posPart, pre]; simp [hτ0, hnot]
  · have hfn : case6DeltaWeight σ wMinus vMid vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp [case6DeltaWeight, hε]
    rw [hfn]; exact continuous_const

theorem isLocallyBoundedCurveWeight_case6Delta {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid vPlus : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    IsLocallyBoundedCurveWeight (Set.Ici 0) (case6DeltaCurve σ vMid vPlus ε)
      (case6DeltaWeight σ wMinus vMid vPlus ε) := by
  refine ⟨measurableSet_Ici, Subset.rfl,
    (continuous_case6DeltaCurve hσ hvMid hv ε).measurable,
    (continuous_case6DeltaWeight hσ wMinus hvMid hv ε).measurable, fun T _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_case6DeltaWeight hσ wMinus hvMid hv ε).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  exact ((Real.norm_eq_abs _ ▸ hC t ht.2)).trans (le_max_left C 0)

/-- Locally finite signed Radon measure associated with `case6SolV` (total in `ε : ℝ`). -/
noncomputable def case6SolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case6SolV σ vMid vPlus ε)
    (isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε)

theorem case6SolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    case6SolVMeasure hσ hvMid hv ε =
      radonOfSpacetimeFun (case6SolV σ vMid vPlus ε)
        (isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε) := by
  unfold case6SolVMeasure; rfl

/-- Locally finite signed Radon measure associated with `w` in Regime D1 (`0 < vMid ≤ vPlus`),
combining `case6SolWReg` and the singular Dirac curve mass `case6DeltaWeight`. -/
noncomputable def case6SolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case6SolWReg σ wMinus vMid wMid vPlus wPlus ε)
      (isLocallyBoundedOnHalfPlane_case6SolWReg hσ wMinus wMid wPlus hvMid hv ε) +
    radonOfSpacetimeCurve (Set.Ici 0) (case6DeltaCurve σ vMid vPlus ε)
      (case6DeltaWeight σ wMinus vMid vPlus ε)
      (isLocallyBoundedCurveWeight_case6Delta hσ wMinus hvMid hv ε)

theorem case6SolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (ε : ℝ) :
    case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε =
      radonOfSpacetimeFun (case6SolWReg σ wMinus vMid wMid vPlus wPlus ε)
          (isLocallyBoundedOnHalfPlane_case6SolWReg hσ wMinus wMid wPlus hvMid hv ε) +
        radonOfSpacetimeCurve (Set.Ici 0) (case6DeltaCurve σ vMid vPlus ε)
          (case6DeltaWeight σ wMinus vMid vPlus ε)
          (isLocallyBoundedCurveWeight_case6Delta hσ wMinus hvMid hv ε) := by
  unfold case6SolWMeasure; rfl

end Papers.arxiv_2607_29029
