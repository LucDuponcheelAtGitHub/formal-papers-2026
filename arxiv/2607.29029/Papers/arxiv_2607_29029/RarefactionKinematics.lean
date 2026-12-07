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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic

/-!
# Rarefaction Penetration Kinematics and Trajectory Asymptotics

Develops the closed-form wave-interaction kinematics, penetration differential equations, global
curve-ordering inequalities, and vanishing-perturbation (`ε → 0⁺`) trajectory limits for the
classical rarefaction interaction regimes (Cases 3 and 4, plus degenerate boundary subcases) of
the nonautonomous two-component Langmuir chromatography system under standard Lean axioms.

When `0 ≤ vPlus < vMid` and `0 < vMinus`, the right Riemann problem at `x = ε` emits the centered
1-rarefaction fan `R₁^(~)` while the left Riemann problem at `x = -ε` emits a 2-contact
discontinuity `J₂^(*1)` alongside either a 1-shock `S₁^(-)` (`0 < vMinus < vMid`) or a
1-rarefaction fan `R₁^(-)` (`vMid ≤ vMinus`). Because `V` is continuous across every 2-contact
discontinuity, `J₂^(*1)` penetrates `R₁^(~)` along an explicit square-root trajectory without
altering `V`. In the shock-rarefaction subregime `0 < vMinus < vMid`, `S₁^(-)` penetrates the
resulting rarefaction fan along a second closed-form trajectory that remains strictly to the left of
the contact discontinuity for all positive times, exiting at finite rescaled time when
`vMinus < vPlus` and approaching the `vMinus` characteristic ray asymptotically when
`vPlus ≤ vMinus`.

## Main declarations

* `Papers.arxiv_2607_29029.contactEntryTau`, `Papers.arxiv_2607_29029.contactEntryX`,
  `Papers.arxiv_2607_29029.contactPenetrationX`, `Papers.arxiv_2607_29029.contactExitTau`,
  `Papers.arxiv_2607_29029.contactExitX`, `Papers.arxiv_2607_29029.contactAfterExitX`,
  `Papers.arxiv_2607_29029.leftContactCurve`: closed-form 2-contact rarefaction penetration
  trajectory, state ODE, exit parameters, and unified left contact curve.
* `Papers.arxiv_2607_29029.case3ShockEntryTau`, `Papers.arxiv_2607_29029.case3ShockEntryX`,
  `Papers.arxiv_2607_29029.case3ShockPenetrationX`,
  `Papers.arxiv_2607_29029.case3ShockExitTau`, `Papers.arxiv_2607_29029.case3ShockExitX`,
  `Papers.arxiv_2607_29029.case3ShockAfterExitX`, `Papers.arxiv_2607_29029.case3ShockCurve`:
  closed-form 1-shock rarefaction penetration trajectory, Rankine–Hugoniot ODE, strict separation
  `Papers.arxiv_2607_29029.case3ShockCurve_lt_leftContactCurve`, and unified shock curve.
* `Papers.arxiv_2607_29029.tendsto_leftContactCurve_eps_zero`,
  `Papers.arxiv_2607_29029.tendsto_case3ShockCurve_eps_zero`: pointwise `ε → 0⁺` convergence of
  the unified contact and shock trajectories to the unperturbed Riemann wave curves.

## Source correspondence

* Eq. (20) — `contactEntryTau`, `contactEntryX`,
  `contactCurve2_contactEntryTau`, `charCurve1_contactEntryTau`.
* Eq. (21) — `contactPenetrationX`, `contactPenetrationX_entry`,
  `hasDerivAt_contactPenetrationX_rescaledTime`.
* Eq. (22) — `hasDerivAt_rarefactionStateV_contactPenetrationX`,
  `deriv_rarefactionStateV_contactPenetrationX_neg`.
* Eq. (23) — `rescaledTime_eq_along_contactPenetrationX`.
* Eq. (24), Eq. (26) — post-interaction shock and
  contact trajectories, separation bounds, and `ε → 0⁺` wave-curve convergence.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Set
open scoped Topology

/-! ### 1. Contact Discontinuity Penetration Across the Right 1-Rarefaction Fan -/

/-- Rescaled interaction time `τ_{*1} = 2 * ε * (1 + vMid) ^ 2 / vMid` at which the left 2-contact
discontinuity `x = -ε + τ / (1 + vMid)` meets the tail `x = ε + τ / (1 + vMid) ^ 2` of the right
1-rarefaction fan. -/
def contactEntryTau (vMid ε : ℝ) : ℝ := 2 * ε * (1 + vMid) ^ 2 / vMid

/-- Spatial position `x_{*1} = ε * (2 + vMid) / vMid` where the left 2-contact discontinuity
enters the right 1-rarefaction fan. -/
def contactEntryX (vMid ε : ℝ) : ℝ := ε * (2 + vMid) / vMid

/-- Closed-form trajectory `x(τ) = ε + (√τ - √(2 * ε * vMid)) ^ 2` of the 2-contact discontinuity
while penetrating the centered 1-rarefaction fan emanating from `(ε, 0)`. -/
def contactPenetrationX (vMid ε τ : ℝ) : ℝ := ε + (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) ^ 2

/-- Rescaled exit time `τ_{*2} = 2 * ε * vMid * ((1 + vPlus) / vPlus) ^ 2` at which the penetrating
2-contact discontinuity reaches the wave front `x = ε + τ / (1 + vPlus) ^ 2` when `0 < vPlus`. -/
def contactExitTau (vMid vPlus ε : ℝ) : ℝ := 2 * ε * vMid * ((1 + vPlus) / vPlus) ^ 2

/-- Spatial exit position `x_{*2} = ε + 2 * ε * vMid / vPlus ^ 2` where the penetrating 2-contact
discontinuity emerges from the right 1-rarefaction fan when `0 < vPlus`. -/
def contactExitX (vMid vPlus ε : ℝ) : ℝ := ε + 2 * ε * vMid / vPlus ^ 2

/-- Post-penetration 2-contact trajectory `x_{*2} + (τ - τ_{*2}) / (1 + vPlus)` propagating with
rescaled speed `1 / (1 + vPlus)` for `τ ≥ τ_{*2}`. -/
def contactAfterExitX (vMid vPlus ε τ : ℝ) : ℝ :=
  contactExitX vMid vPlus ε + (τ - contactExitTau vMid vPlus ε) / (1 + vPlus)

/-- Unified trajectory in rescaled time `τ` of the left 2-contact discontinuity across all stages
(pre-interaction ray, square-root fan penetration, and post-exit ray). -/
def leftContactCurve (vMid vPlus ε τ : ℝ) : ℝ :=
  if vPlus < vMid then
    if τ < contactEntryTau vMid ε then
      contactCurve2 (-ε) vMid τ
    else if 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ then
      contactAfterExitX vMid vPlus ε τ
    else
      contactPenetrationX vMid ε τ
  else
    contactCurve2 (-ε) vMid τ

theorem contactEntryTau_def (vMid ε : ℝ) :
    contactEntryTau vMid ε = 2 * ε * (1 + vMid) ^ 2 / vMid := by rfl

theorem contactEntryX_def (vMid ε : ℝ) :
    contactEntryX vMid ε = ε * (2 + vMid) / vMid := by rfl

theorem contactPenetrationX_def (vMid ε τ : ℝ) :
    contactPenetrationX vMid ε τ = ε + (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) ^ 2 := by rfl

theorem contactExitTau_def (vMid vPlus ε : ℝ) :
    contactExitTau vMid vPlus ε = 2 * ε * vMid * ((1 + vPlus) / vPlus) ^ 2 := by rfl

theorem contactExitX_def (vMid vPlus ε : ℝ) :
    contactExitX vMid vPlus ε = ε + 2 * ε * vMid / vPlus ^ 2 := by rfl

theorem contactAfterExitX_def (vMid vPlus ε τ : ℝ) :
    contactAfterExitX vMid vPlus ε τ =
      contactExitX vMid vPlus ε + (τ - contactExitTau vMid vPlus ε) / (1 + vPlus) := by rfl

theorem leftContactCurve_def (vMid vPlus ε τ : ℝ) :
    leftContactCurve vMid vPlus ε τ =
      if vPlus < vMid then
        if τ < contactEntryTau vMid ε then
          contactCurve2 (-ε) vMid τ
        else if 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ then
          contactAfterExitX vMid vPlus ε τ
        else
          contactPenetrationX vMid ε τ
      else
        contactCurve2 (-ε) vMid τ := by rfl

theorem contactEntryTau_pos {vMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) :
    0 < contactEntryTau vMid ε := by
  rw [contactEntryTau_def]; positivity

theorem two_mul_eps_mul_lt_contactEntryTau {vMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) :
    2 * ε * vMid < contactEntryTau vMid ε := by
  rw [contactEntryTau_def, lt_div_iff₀ hvMid]; nlinarith

/-- First defining relation `contactCurve2 (-ε) vMid τ_{*1} = x_{*1}` at the contact-fan entry
point. -/
theorem contactCurve2_contactEntryTau {vMid : ℝ} (hvMid : 0 < vMid) (ε : ℝ) :
    contactCurve2 (-ε) vMid (contactEntryTau vMid ε) = contactEntryX vMid ε := by
  have hv0 : vMid ≠ 0 := hvMid.ne'
  have h1v : 1 + vMid ≠ 0 := by linarith
  rw [contactCurve2_def, contactEntryTau_def, contactEntryX_def]
  field_simp [hv0, h1v]; ring

/-- Second defining relation `charCurve1 ε vMid τ_{*1} = x_{*1}` at the contact-fan entry point. -/
theorem charCurve1_contactEntryTau {vMid : ℝ} (hvMid : 0 < vMid) (ε : ℝ) :
    charCurve1 ε vMid (contactEntryTau vMid ε) = contactEntryX vMid ε := by
  have hv0 : vMid ≠ 0 := hvMid.ne'
  have h1v : 1 + vMid ≠ 0 := by linarith
  rw [charCurve1_def, contactEntryTau_def, contactEntryX_def]
  field_simp [hv0, h1v]; ring

/-- Whenever `rescaledTime σ` diverges to `+∞`, there is a unique physical entry time `t_{*1} > 0`
at which `rescaledTime σ t_{*1} = contactEntryTau vMid ε`. -/
theorem existsUnique_contactEntryTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) :
    ∃! t : ℝ, 0 < t ∧ rescaledTime σ t = contactEntryTau vMid ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ (contactEntryTau_pos hvMid hε)

theorem sqrt_contactEntryTau_sub {vMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) :
    Real.sqrt (contactEntryTau vMid ε) - Real.sqrt (2 * ε * vMid) =
      Real.sqrt (2 * ε / vMid) := by
  have hq : 0 ≤ 2 * ε / vMid := by positivity
  have h1 : contactEntryTau vMid ε = (2 * ε / vMid) * (1 + vMid) ^ 2 := by
    rw [contactEntryTau_def]; field_simp [hvMid.ne']
  have h2 : 2 * ε * vMid = (2 * ε / vMid) * vMid ^ 2 := by field_simp [hvMid.ne']
  rw [h1, h2, Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq (by linarith),
    Real.sqrt_sq hvMid.le]
  ring

/-- Initial-value matching `contactPenetrationX vMid ε τ_{*1} = x_{*1}` at entry into the fan. -/
theorem contactPenetrationX_entry {vMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) :
    contactPenetrationX vMid ε (contactEntryTau vMid ε) = contactEntryX vMid ε := by
  rw [contactPenetrationX_def, sqrt_contactEntryTau_sub hvMid hε,
    Real.sq_sqrt (by positivity), contactEntryX_def]
  field_simp [hvMid.ne']; ring

theorem sqrt_sub_sqrt_contact_pos {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) hτ)

theorem eps_lt_contactPenetrationX {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    ε < contactPenetrationX vMid ε τ := by
  rw [contactPenetrationX_def]
  linarith [sq_pos_of_pos (sqrt_sub_sqrt_contact_pos hvMid hε hτ)]

/-- Explicit rarefaction state `V_r(τ) = √(2 * ε * vMid) / (√τ - √(2 * ε * vMid))` along the
penetrating 2-contact trajectory for `2 * ε * vMid < τ`. -/
theorem rarefactionStateV_contactPenetrationX {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    rarefactionStateV ε (contactPenetrationX vMid ε τ) τ =
      Real.sqrt (2 * ε * vMid) / (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) := by
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) := sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have hτ0 : 0 ≤ τ := by linarith [mul_pos (mul_pos two_pos hε) hvMid]
  rw [rarefactionStateV_def, contactPenetrationX_def, add_sub_cancel_left,
    Real.sqrt_div hτ0, Real.sqrt_sq hs.le]
  field_simp [hs.ne']; ring

theorem rarefactionStateV_contactPenetrationX_pos {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    0 < rarefactionStateV ε (contactPenetrationX vMid ε τ) τ := by
  rw [rarefactionStateV_contactPenetrationX hvMid hε hτ]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (sqrt_sub_sqrt_contact_pos hvMid hε hτ)

/-- Exact rescaled-time relation `τ = 2 * ε * vMid * ((1 + V_r) / V_r) ^ 2` along the penetrating
2-contact discontinuity for `τ ≥ τ_{*1}`. -/
theorem rescaledTime_eq_along_contactPenetrationX {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : contactEntryTau vMid ε ≤ τ) :
    let Vr := rarefactionStateV ε (contactPenetrationX vMid ε τ) τ
    τ = 2 * ε * vMid * ((1 + Vr) / Vr) ^ 2 := by
  intro Vr
  have hτ_gt : 2 * ε * vMid < τ := (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans_le hτ
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) :=
    sqrt_sub_sqrt_contact_pos hvMid hε hτ_gt
  have ha_pos : 0 < Real.sqrt (2 * ε * vMid) := Real.sqrt_pos.mpr (by positivity)
  have hτ_nn : 0 ≤ τ := by linarith [mul_pos (mul_pos two_pos hε) hvMid]
  have hVr : Vr = Real.sqrt (2 * ε * vMid) / (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) :=
    rarefactionStateV_contactPenetrationX hvMid hε hτ_gt
  have hquot : (1 + Vr) / Vr = Real.sqrt τ / Real.sqrt (2 * ε * vMid) := by
    rw [hVr]; field_simp [hs.ne', ha_pos.ne']; ring
  rw [hquot, div_pow, Real.sq_sqrt hτ_nn, Real.sq_sqrt (by positivity)]
  field_simp [(by positivity : 2 * ε * vMid ≠ 0)]

/-- Rescaled-time derivative `dx/dτ = 1 / (1 + V_r)` of `contactPenetrationX` on
`2 * ε * vMid < τ`. -/
theorem hasDerivAt_contactPenetrationX_tau {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    HasDerivAt (contactPenetrationX vMid ε)
      (1 / (1 + rarefactionStateV ε (contactPenetrationX vMid ε τ) τ)) τ := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) := sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have hd := (((Real.hasDerivAt_sqrt hτ_pos.ne').sub_const
    (Real.sqrt (2 * ε * vMid))).fun_pow 2).const_add ε
  have h1V : 1 + rarefactionStateV ε (contactPenetrationX vMid ε τ) τ =
      Real.sqrt τ / (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) := by
    rw [rarefactionStateV_contactPenetrationX hvMid hε hτ]
    field_simp [hs.ne']; ring
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (contactPenetrationX_def vMid ε u).symm)).congr_deriv ?_
  rw [h1V]
  have hsq0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
  field_simp [hs.ne', hsq0]; ring

/-- Physical-time ODE `dx/dt = 1 / ((1 + V_r) * h(t))` along the penetrating 2-contact
discontinuity. -/
theorem hasDerivAt_contactPenetrationX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid ε t : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < rescaledTime σ t) :
    let Vr := rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
      (rescaledTime σ t)
    HasDerivAt (fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s))
      (1 / ((1 + Vr) * dampingFactor σ t)) t := by
  intro Vr
  refine ((hasDerivAt_contactPenetrationX_tau hvMid hε hτ).comp t
    (hasDerivAt_rescaledTime hσ t)).congr_deriv ?_
  dsimp only [Vr]
  have hh := dampingFactor_ne_zero σ t
  have h1V : 1 + rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
      (rescaledTime σ t) ≠ 0 := by
    linarith [rarefactionStateV_contactPenetrationX_pos hvMid hε hτ]
  field_simp [hh, h1V]

/-- Physical-time state ODE `dV_r/dt = -V_r * (1 + V_r) / (2 * h(t) * Λ(t))` along the penetrating
2-contact trajectory. -/
theorem hasDerivAt_rarefactionStateV_contactPenetrationX {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid ε t : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < rescaledTime σ t) :
    let Vr := rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
      (rescaledTime σ t)
    HasDerivAt
      (fun s ↦ rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ s))
        (rescaledTime σ s))
      (-Vr * (1 + Vr) / (2 * dampingFactor σ t * rescaledTime σ t)) t := by
  intro Vr
  set τ := rescaledTime σ t
  set a := Real.sqrt (2 * ε * vMid)
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hs : 0 < Real.sqrt τ - a := sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have hev : (fun u ↦ rarefactionStateV ε (contactPenetrationX vMid ε u) u) =ᶠ[𝓝 τ]
      fun u ↦ a / (Real.sqrt u - a) := by
    filter_upwards [Ioi_mem_nhds hτ] with u hu
    exact rarefactionStateV_contactPenetrationX hvMid hε hu
  have hd_tau : HasDerivAt (fun u ↦ a / (Real.sqrt u - a)) (-Vr * (1 + Vr) / (2 * τ)) τ := by
    have hd0 := HasDerivAt.fun_div (hasDerivAt_const τ a)
      ((Real.hasDerivAt_sqrt hτ_pos.ne').sub_const a) hs.ne'
    refine hd0.congr_deriv ?_
    have hVr : Vr = a / (Real.sqrt τ - a) := rarefactionStateV_contactPenetrationX hvMid hε hτ
    have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ_pos.le
    have hsq0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    rw [hVr]; field_simp [hs.ne', hsq0, hτ_pos.ne']
    linear_combination a * hsq
  have hd_comp := (hd_tau.congr_of_eventuallyEq hev).comp t (hasDerivAt_rescaledTime hσ t)
  exact hd_comp.congr_deriv (by
    have hh := dampingFactor_ne_zero σ t
    field_simp [hh, hτ_pos.ne'])

/-- Strict negativity `dV_r/dt < 0` of the rarefaction state along the penetrating 2-contact
discontinuity. -/
theorem deriv_rarefactionStateV_contactPenetrationX_neg {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid ε t : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < rescaledTime σ t) :
    deriv (fun s ↦ rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ s))
      (rescaledTime σ s)) t < 0 := by
  rw [(hasDerivAt_rarefactionStateV_contactPenetrationX hσ hvMid hε hτ).deriv]
  have hVr : 0 < rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
      (rescaledTime σ t) := rarefactionStateV_contactPenetrationX_pos hvMid hε hτ
  have hτ_pos : 0 < rescaledTime σ t := lt_trans (by positivity) hτ
  have hh_pos : 0 < dampingFactor σ t := dampingFactor_pos σ t
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem contactEntryTau_lt_contactExitTau {vMid vPlus ε : ℝ} (hvPlus : 0 < vPlus)
    (hv : vPlus < vMid) (hε : 0 < ε) :
    contactEntryTau vMid ε < contactExitTau vMid vPlus ε := by
  have hvMid : 0 < vMid := hvPlus.trans hv
  rw [contactEntryTau_def, contactExitTau_def]
  have h1 : (1 + vMid) / vMid < (1 + vPlus) / vPlus := by
    rw [div_lt_div_iff₀ hvMid hvPlus]; nlinarith
  have hsq : ((1 + vMid) / vMid) ^ 2 < ((1 + vPlus) / vPlus) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have hrew : 2 * ε * (1 + vMid) ^ 2 / vMid = 2 * ε * vMid * ((1 + vMid) / vMid) ^ 2 := by
    field_simp [hvMid.ne']
  rw [hrew]
  exact mul_lt_mul_of_pos_left hsq (mul_pos (mul_pos two_pos hε) hvMid)

theorem sqrt_contactExitTau_sub {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus)
    (hε : 0 < ε) :
    Real.sqrt (contactExitTau vMid vPlus ε) - Real.sqrt (2 * ε * vMid) =
      Real.sqrt (2 * ε * vMid) / vPlus := by
  have hq : 0 ≤ 2 * ε * vMid := by positivity
  have hfrac : 0 ≤ (1 + vPlus) / vPlus := by positivity
  rw [contactExitTau_def, Real.sqrt_mul hq, Real.sqrt_sq hfrac]
  field_simp [hvPlus.ne']; ring

/-- Exit matching `contactPenetrationX vMid ε τ_{*2} = contactExitX vMid vPlus ε` when
`0 < vPlus`. -/
theorem contactPenetrationX_exit {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hvPlus : 0 < vPlus)
    (hε : 0 < ε) :
    contactPenetrationX vMid ε (contactExitTau vMid vPlus ε) = contactExitX vMid vPlus ε := by
  rw [contactPenetrationX_def, sqrt_contactExitTau_sub hvMid hvPlus hε, div_pow,
    Real.sq_sqrt (by positivity), contactExitX_def]

/-- Wave-front matching `charCurve1 ε vPlus τ_{*2} = contactExitX vMid vPlus ε` when
`0 < vPlus`. -/
theorem charCurve1_contactExitTau {vMid vPlus : ℝ} (hvPlus : 0 < vPlus) (ε : ℝ) :
    charCurve1 ε vPlus (contactExitTau vMid vPlus ε) = contactExitX vMid vPlus ε := by
  have h1p : 1 + vPlus ≠ 0 := by linarith
  rw [charCurve1_def, contactExitTau_def, contactExitX_def]
  field_simp [hvPlus.ne', h1p]

/-- Algebraic simplification
`contactAfterExitX vMid vPlus ε τ = contactCurve2 (ε - 2 * ε * vMid / vPlus) vPlus τ`
for `0 < vPlus`. -/
theorem contactAfterExitX_eq_contactCurve2 {vMid vPlus : ℝ} (hvPlus : 0 < vPlus) (ε τ : ℝ) :
    contactAfterExitX vMid vPlus ε τ =
      contactCurve2 (ε - 2 * ε * vMid / vPlus) vPlus τ := by
  have h1p : 1 + vPlus ≠ 0 := by linarith
  rw [contactAfterExitX_def, contactExitX_def, contactExitTau_def, contactCurve2_def]
  field_simp [hvPlus.ne', h1p]; ring

/-- Physical-time ODE `dx/dt = charSpeed2 (dampingFactor σ t) vPlus` for `contactAfterExitX`. -/
theorem hasDerivAt_contactAfterExitX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ s))
      (charSpeed2 (dampingFactor σ t) vPlus) t := by
  have heq : (fun s ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ s)) =
      fun s ↦ contactExitX vMid vPlus ε +
        (rescaledTime σ s - contactExitTau vMid vPlus ε) / (1 + vPlus) :=
    funext fun s ↦ contactAfterExitX_def vMid vPlus ε (rescaledTime σ s)
  rw [heq]
  exact ((((hasDerivAt_rescaledTime hσ t).sub_const _).div_const (1 + vPlus)).const_add
    _).congr_deriv (by rw [charSpeed2_def, inv_eq_one_div, div_div, mul_comm])

/-- Parallel separation `contactCurve2 ε vPlus τ - contactAfterExitX vMid vPlus ε τ =
2 * ε * vMid / vPlus` between `J₂^(*2)` and `J₂^(*3)` for `0 < vPlus`. -/
theorem contactCurve2_sub_contactAfterExitX {vMid vPlus : ℝ} (hvPlus : 0 < vPlus) (ε τ : ℝ) :
    contactCurve2 ε vPlus τ - contactAfterExitX vMid vPlus ε τ = 2 * ε * vMid / vPlus := by
  rw [contactAfterExitX_eq_contactCurve2 hvPlus, contactCurve2_def, contactCurve2_def]; ring

/-- Position inequality `charCurve1 ε vMid τ < contactPenetrationX vMid ε τ` for `τ > τ_{*1}`. -/
theorem charCurve1_lt_contactPenetrationX {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : contactEntryTau vMid ε < τ) :
    charCurve1 ε vMid τ < contactPenetrationX vMid ε τ := by
  rw [charCurve1_def, contactPenetrationX_def, add_lt_add_iff_left]
  have h1v : 0 < 1 + vMid := by linarith
  have hdiff : 0 < vMid * Real.sqrt τ - (1 + vMid) * Real.sqrt (2 * ε * vMid) := by
    have hroot : (1 + vMid) * Real.sqrt (2 * ε * vMid) =
        vMid * Real.sqrt (contactEntryTau vMid ε) := by
      have hq : 0 ≤ 2 * ε / vMid := by positivity
      have he1 : contactEntryTau vMid ε = (2 * ε / vMid) * (1 + vMid) ^ 2 := by
        rw [contactEntryTau_def]; field_simp [hvMid.ne']
      have he2 : 2 * ε * vMid = (2 * ε / vMid) * vMid ^ 2 := by field_simp [hvMid.ne']
      rw [he1, he2, Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq h1v.le, Real.sqrt_sq hvMid.le]
      ring
    rw [hroot]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (contactEntryTau_pos hvMid hε).le hτ) hvMid)
  have hlin : Real.sqrt τ / (1 + vMid) < Real.sqrt τ - Real.sqrt (2 * ε * vMid) := by
    rw [div_lt_iff₀ h1v]; linarith
  have hτ_pos : 0 < τ := lt_trans (contactEntryTau_pos hvMid hε) hτ
  have hsq := pow_lt_pow_left₀ hlin (by positivity) two_ne_zero
  rwa [div_pow, Real.sq_sqrt hτ_pos.le] at hsq

/-- Before exit (`τ < τ_{*2}` when `0 < vPlus`), `contactPenetrationX` stays strictly to the left
of the wave front `charCurve1 ε vPlus τ`. -/
theorem contactPenetrationX_lt_charCurve1_front {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (hτ_lo : 2 * ε * vMid < τ)
    (hτ_hi : τ < contactExitTau vMid vPlus ε) :
    contactPenetrationX vMid ε τ < charCurve1 ε vPlus τ := by
  have h1p : 0 < 1 + vPlus := by linarith
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ_lo
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) := sqrt_sub_sqrt_contact_pos hvMid hε hτ_lo
  have hroot : (1 + vPlus) * Real.sqrt (2 * ε * vMid) =
      vPlus * Real.sqrt (contactExitTau vMid vPlus ε) := by
    have hq : 0 ≤ 2 * ε * vMid := by positivity
    rw [contactExitTau_def, Real.sqrt_mul hq, Real.sqrt_sq (by positivity)]
    field_simp [hvPlus.ne']
  have hdiff : vPlus * Real.sqrt τ < (1 + vPlus) * Real.sqrt (2 * ε * vMid) := by
    rw [hroot]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hτ_pos.le hτ_hi) hvPlus
  have hlin : Real.sqrt τ - Real.sqrt (2 * ε * vMid) < Real.sqrt τ / (1 + vPlus) := by
    rw [lt_div_iff₀ h1p]; linarith
  rw [contactPenetrationX_def, charCurve1_def, add_lt_add_iff_left]
  have hsq := pow_lt_pow_left₀ hlin hs.le two_ne_zero
  rwa [div_pow, Real.sq_sqrt hτ_pos.le] at hsq

/-- When `vPlus = 0 < vMid`, the penetrating contact curve never exits the fan:
`contactPenetrationX vMid ε τ < contactCurve2 ε 0 τ` for all `τ > 2 * ε * vMid`. -/
theorem contactPenetrationX_lt_contactCurve2_zero {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    contactPenetrationX vMid ε τ < contactCurve2 ε 0 τ := by
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) := sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have ha : 0 < Real.sqrt (2 * ε * vMid) := Real.sqrt_pos.mpr (by positivity)
  have hτ_nn : 0 ≤ τ := by linarith [mul_pos (mul_pos two_pos hε) hvMid]
  rw [contactPenetrationX_def, contactCurve2_def, add_zero, div_one, add_lt_add_iff_left]
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ_nn
  have hlt : Real.sqrt τ - Real.sqrt (2 * ε * vMid) < Real.sqrt τ := by linarith
  linarith [pow_lt_pow_left₀ hlt hs.le two_ne_zero]

/-- After exit (`τ > τ_{*2}` with `0 < vPlus`), `contactAfterExitX` lies strictly to the right of
the fan front `charCurve1 ε vPlus τ`. -/
theorem charCurve1_lt_contactAfterExitX {vMid vPlus ε τ : ℝ} (hvPlus : 0 < vPlus)
    (hτ : contactExitTau vMid vPlus ε < τ) :
    charCurve1 ε vPlus τ < contactAfterExitX vMid vPlus ε τ := by
  have h1p : 0 < 1 + vPlus := by linarith
  have heq := charCurve1_contactExitTau (vMid := vMid) hvPlus ε
  rw [contactAfterExitX_def, ← heq, charCurve1_def, charCurve1_def]
  have hdiff : (τ - contactExitTau vMid vPlus ε) / (1 + vPlus) ^ 2 <
      (τ - contactExitTau vMid vPlus ε) / (1 + vPlus) :=
    div_lt_div_of_pos_left (sub_pos.mpr hτ) h1p (by nlinarith)
  rw [sub_div] at hdiff; linarith

@[simp] theorem leftContactCurve_zero {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    leftContactCurve vMid vPlus ε 0 = -ε := by
  rw [leftContactCurve_def]
  split_ifs with hv h1
  · simp
  · exfalso; exact h1 (contactEntryTau_pos (hvPlus.trans_lt hv) hε)
  · exfalso; exact h1 (contactEntryTau_pos (hvPlus.trans_lt hv) hε)
  · simp

private lemma continuous_if_lt {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (heq : f c = g c) : Continuous (fun τ ↦ if τ < c then f τ else g τ) := by
  have hfn : (fun τ ↦ if τ < c then f τ else g τ) = fun τ ↦ if c ≤ τ then g τ else f τ := by
    ext τ; rcases lt_trichotomy τ c with hlt | rfl | hgt
    · simp [hlt, not_le.mpr hlt]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.le]
  rw [hfn]; exact Continuous.if_le hg hf continuous_const continuous_id fun τ hτ ↦ (hτ ▸ heq).symm

/-- Continuity of `τ ↦ leftContactCurve vMid vPlus ε τ` on `ℝ` for `0 ≤ vPlus` and `0 < ε`. -/
theorem continuous_leftContactCurve {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    Continuous (leftContactCurve vMid vPlus ε) := by
  rw [funext (leftContactCurve_def vMid vPlus ε)]
  have hc_pre : Continuous (contactCurve2 (-ε) vMid) := by
    rw [funext (contactCurve2_def (-ε) vMid)]; fun_prop
  by_cases hv : vPlus < vMid
  · simp only [hv, ↓reduceIte]
    have hvMid : 0 < vMid := hvPlus.trans_lt hv
    have hc_pen : Continuous (contactPenetrationX vMid ε) := by
      rw [funext (contactPenetrationX_def vMid ε)]
      exact continuous_const.add ((Real.continuous_sqrt.sub continuous_const).pow 2)
    have hc_post : Continuous (contactAfterExitX vMid vPlus ε) := by
      rw [funext (contactAfterExitX_def vMid vPlus ε)]; fun_prop
    by_cases hvp : 0 < vPlus
    · simp only [hvp, true_and]
      have hinner : Continuous (fun τ ↦ if contactExitTau vMid vPlus ε ≤ τ then
          contactAfterExitX vMid vPlus ε τ else contactPenetrationX vMid ε τ) := by
        refine Continuous.if_le hc_post hc_pen continuous_const continuous_id fun τ hτ ↦ ?_
        subst hτ; rw [contactAfterExitX_def, sub_self, zero_div, add_zero,
          contactPenetrationX_exit hvMid hvp hε]
      refine continuous_if_lt hc_pre hinner ?_
      have hnot := not_le.mpr (contactEntryTau_lt_contactExitTau hvp hv hε)
      simp [hnot, contactCurve2_contactEntryTau hvMid ε, contactPenetrationX_entry hvMid hε]
    · simp only [hvp, false_and, ↓reduceIte]
      exact continuous_if_lt hc_pre hc_pen
        (by rw [contactCurve2_contactEntryTau hvMid ε, contactPenetrationX_entry hvMid hε])
  · simp only [hv, ↓reduceIte]; exact hc_pre

/-- For `vPlus < vMid` and `τ ≥ τ_{*1}`, `leftContactCurve` stays on or to the right of
`charCurve1 ε vMid τ`. -/
theorem charCurve1_le_leftContactCurve {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus < vMid) (hε : 0 < ε) (hτ : contactEntryTau vMid ε ≤ τ) :
    charCurve1 ε vMid τ ≤ leftContactCurve vMid vPlus ε τ := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hnot1 : ¬ τ < contactEntryTau vMid ε := not_lt.mpr hτ
  rw [leftContactCurve_def]
  simp only [hv, hnot1, ↓reduceIte]
  split_ifs with h2
  · have hτ_pos : 0 < τ := (contactEntryTau_pos hvMid hε).trans_le hτ
    have h12 : charCurve1 ε vMid τ < charCurve1 ε vPlus τ :=
      charCurve1_lt_charCurve1 (by linarith) hv hτ_pos
    rcases h2.2.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, contactAfterExitX_def, sub_self, zero_div, add_zero,
        ← charCurve1_contactExitTau h2.1]
      exact (charCurve1_lt_charCurve1 (by linarith) hv (h_eq ▸ hτ_pos)).le
    · exact (h12.trans (charCurve1_lt_contactAfterExitX h2.1 h_gt)).le
  · rcases hτ.eq_or_lt with h_eq | h_gt
    · rw [← h_eq, charCurve1_contactEntryTau hvMid, contactPenetrationX_entry hvMid hε]
    · exact (charCurve1_lt_contactPenetrationX hvMid hε h_gt).le

/-- Across all `0 ≤ vPlus ≤ vMid`, `0 < ε`, and `0 ≤ τ`, `charCurve1 (-ε) vMid τ` lies on or to the
left of `leftContactCurve vMid vPlus ε τ`. -/
theorem charCurve1_neg_le_leftContactCurve {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus ≤ vMid) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    charCurve1 (-ε) vMid τ ≤ leftContactCurve vMid vPlus ε τ := by
  have hvMid : 0 ≤ vMid := hvPlus.trans hv
  have hc_le : charCurve1 (-ε) vMid τ ≤ contactCurve2 (-ε) vMid τ := by
    rw [charCurve1_def, contactCurve2_def]
    exact add_le_add_right (div_le_div_of_nonneg_left hτ (by linarith) (by nlinarith)) (-ε)
  by_cases hlt : vPlus < vMid
  · by_cases h1 : τ < contactEntryTau vMid ε
    · simp only [leftContactCurve_def, hlt, h1, ↓reduceIte]; exact hc_le
    · have hneg_lt_pos : charCurve1 (-ε) vMid τ < charCurve1 ε vMid τ := by
        rw [charCurve1_def, charCurve1_def]; linarith
      exact hneg_lt_pos.le.trans (charCurve1_le_leftContactCurve hvPlus hlt hε (not_lt.mp h1))
  · simp only [leftContactCurve_def, hlt, ↓reduceIte]; exact hc_le

/-- Global strict ordering `leftContactCurve vMid vPlus ε τ < contactCurve2 ε vPlus τ` for all
`0 ≤ vPlus ≤ vMid`, `0 < ε`, and `0 ≤ τ`. -/
theorem leftContactCurve_lt_contactCurve2 {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus ≤ vMid) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    leftContactCurve vMid vPlus ε τ < contactCurve2 ε vPlus τ := by
  rw [leftContactCurve_def]
  rcases hv.eq_or_lt with rfl | hvlt
  · simp only [lt_irrefl, ↓reduceIte, contactCurve2_def]; linarith
  · have hvMid : 0 < vMid := hvPlus.trans_lt hvlt
    simp only [hvlt, ↓reduceIte]
    split_ifs with h1 h2
    · have hle1 : contactCurve2 (-ε) vMid τ ≤ charCurve1 ε vMid τ := by
        have h1m : 0 < 1 + vMid := by linarith
        have heq1 := contactCurve2_contactEntryTau hvMid ε
        have heq2 := charCurve1_contactEntryTau hvMid ε
        rw [contactCurve2_def] at heq1 ⊢
        rw [charCurve1_def] at heq2 ⊢
        have hslope : (contactEntryTau vMid ε - τ) / (1 + vMid) ^ 2 ≤
            (contactEntryTau vMid ε - τ) / (1 + vMid) :=
          div_le_div_of_nonneg_left (by linarith) h1m (by nlinarith)
        rw [sub_div, sub_div] at hslope; linarith
      have hle3 : charCurve1 ε vPlus τ ≤ contactCurve2 ε vPlus τ := by
        rw [charCurve1_def, contactCurve2_def]
        exact add_le_add_right (div_le_div_of_nonneg_left hτ (by linarith) (by nlinarith)) ε
      rcases hτ.eq_or_lt with rfl | hτ_pos
      · simp only [contactCurve2_zero]; linarith
      · exact hle1.trans_lt ((charCurve1_lt_charCurve1 (by linarith) hvlt hτ_pos).trans_le hle3)
    · have hsep := contactCurve2_sub_contactAfterExitX (vMid := vMid) h2.1 ε τ
      have hpos : 0 < 2 * ε * vMid / vPlus := div_pos (by positivity) h2.1
      linarith
    · have hτ_ge : contactEntryTau vMid ε ≤ τ := not_lt.mp h1
      have hτ_gt : 2 * ε * vMid < τ := (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans_le hτ_ge
      rcases hvPlus.eq_or_lt with rfl | hvp
      · exact contactPenetrationX_lt_contactCurve2_zero hvMid hε hτ_gt
      · have hτ_lt : τ < contactExitTau vMid vPlus ε := by
          by_contra hge; exact h2 ⟨hvp, not_lt.mp hge⟩
        exact (contactPenetrationX_lt_charCurve1_front hvMid hvp hε hτ_gt hτ_lt).trans
          (charCurve1_lt_contactCurve2 hvp (lt_trans (by positivity) hτ_gt))

/-! ### 2. Case 3 Shock-Rarefaction Penetration and Separation -/

/-- Rescaled interaction time `τ_{*3} = 2 * ε * (1 + vMid) ^ 2 * (1 + vMinus) / (vMid - vMinus)` at
which the left 1-shock `S₁^(-)` meets the tail `charCurve1 ε vMid τ` when `0 < vMinus < vMid`. -/
def case3ShockEntryTau (vMinus vMid ε : ℝ) : ℝ :=
  2 * ε * (1 + vMid) ^ 2 * (1 + vMinus) / (vMid - vMinus)

/-- Spatial entry position `x_{*3} = ε + τ_{*3} / (1 + vMid) ^ 2` where `S₁^(-)` enters the
`+ε`-centered rarefaction fan. -/
def case3ShockEntryX (vMinus vMid ε : ℝ) : ℝ :=
  ε + case3ShockEntryTau vMinus vMid ε / (1 + vMid) ^ 2

/-- Closed-form trajectory of the 1-shock penetrating the `+ε`-centered rarefaction fan in Case 3:
`ε + (1 / (1 + vMinus) ^ 2) * (√τ - √(2 * ε * (1 + vMinus) * (vMid - vMinus))) ^ 2`. -/
def case3ShockPenetrationX (vMinus vMid ε τ : ℝ) : ℝ :=
  ε + (1 / (1 + vMinus) ^ 2) *
    (Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))) ^ 2

/-- Rescaled exit time
`τ_{*4} = 2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2` at which
the penetrating 1-shock reaches `charCurve1 ε vPlus τ` in Subcase 3.1 (`0 < vMinus < vPlus <
vMid`). -/
def case3ShockExitTau (vMinus vMid vPlus ε : ℝ) : ℝ :=
  2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2

/-- Spatial exit position `x_{*4} = ε + τ_{*4} / (1 + vPlus) ^ 2` in Subcase 3.1. -/
def case3ShockExitX (vMinus vMid vPlus ε : ℝ) : ℝ :=
  ε + case3ShockExitTau vMinus vMid vPlus ε / (1 + vPlus) ^ 2

/-- Post-penetration 1-shock trajectory `x_{*4} + (τ - τ_{*4}) / ((1 + vMinus) * (1 + vPlus))` in
Subcase 3.1 (`τ ≥ τ_{*4}`). -/
def case3ShockAfterExitX (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  case3ShockExitX vMinus vMid vPlus ε +
    (τ - case3ShockExitTau vMinus vMid vPlus ε) / ((1 + vMinus) * (1 + vPlus))

/-- Unified 1-shock trajectory in rescaled time `τ` for `vMinus < vMid` across all stages. -/
def case3ShockCurve (vMinus vMid vPlus ε τ : ℝ) : ℝ :=
  if vPlus < vMid then
    if τ < case3ShockEntryTau vMinus vMid ε then
      shockCurve1 (-ε) vMinus vMid τ
    else if vMinus < vPlus ∧ case3ShockExitTau vMinus vMid vPlus ε ≤ τ then
      case3ShockAfterExitX vMinus vMid vPlus ε τ
    else
      case3ShockPenetrationX vMinus vMid ε τ
  else
    shockCurve1 (-ε) vMinus vMid τ

theorem case3ShockEntryTau_def (vMinus vMid ε : ℝ) :
    case3ShockEntryTau vMinus vMid ε =
      2 * ε * (1 + vMid) ^ 2 * (1 + vMinus) / (vMid - vMinus) := by rfl

theorem case3ShockEntryX_def (vMinus vMid ε : ℝ) :
    case3ShockEntryX vMinus vMid ε =
      ε + case3ShockEntryTau vMinus vMid ε / (1 + vMid) ^ 2 := by rfl

theorem case3ShockPenetrationX_def (vMinus vMid ε τ : ℝ) :
    case3ShockPenetrationX vMinus vMid ε τ =
      ε + (1 / (1 + vMinus) ^ 2) *
        (Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))) ^ 2 := by rfl

theorem case3ShockExitTau_def (vMinus vMid vPlus ε : ℝ) :
    case3ShockExitTau vMinus vMid vPlus ε =
      2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2 := by rfl

theorem case3ShockExitX_def (vMinus vMid vPlus ε : ℝ) :
    case3ShockExitX vMinus vMid vPlus ε =
      ε + case3ShockExitTau vMinus vMid vPlus ε / (1 + vPlus) ^ 2 := by rfl

theorem case3ShockAfterExitX_def (vMinus vMid vPlus ε τ : ℝ) :
    case3ShockAfterExitX vMinus vMid vPlus ε τ =
      case3ShockExitX vMinus vMid vPlus ε +
        (τ - case3ShockExitTau vMinus vMid vPlus ε) / ((1 + vMinus) * (1 + vPlus)) := by rfl

theorem case3ShockCurve_def (vMinus vMid vPlus ε τ : ℝ) :
    case3ShockCurve vMinus vMid vPlus ε τ =
      if vPlus < vMid then
        if τ < case3ShockEntryTau vMinus vMid ε then
          shockCurve1 (-ε) vMinus vMid τ
        else if vMinus < vPlus ∧ case3ShockExitTau vMinus vMid vPlus ε ≤ τ then
          case3ShockAfterExitX vMinus vMid vPlus ε τ
        else
          case3ShockPenetrationX vMinus vMid ε τ
      else
        shockCurve1 (-ε) vMinus vMid τ := by rfl

theorem case3ShockEntryTau_pos {vMinus vMid ε : ℝ} (hvMinus : 0 < vMinus) (hv : vMinus < vMid)
    (hε : 0 < ε) :
    0 < case3ShockEntryTau vMinus vMid ε := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have hvMid : 0 < vMid := hvMinus.trans hv
  rw [case3ShockEntryTau_def]; positivity

theorem contactEntryTau_lt_case3ShockEntryTau {vMinus vMid ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) :
    contactEntryTau vMid ε < case3ShockEntryTau vMinus vMid ε := by
  have hvMid : 0 < vMid := hvMinus.trans hv
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  rw [contactEntryTau_def, case3ShockEntryTau_def, div_lt_div_iff₀ hvMid hsub]
  have hpos : 0 < 2 * ε * (1 + vMid) ^ 2 := by positivity
  have hlt : vMid - vMinus < (1 + vMinus) * vMid := by nlinarith [mul_pos hvMinus hvMid]
  linarith [mul_lt_mul_of_pos_left hlt hpos]

theorem rad_lt_case3ShockEntryTau {vMinus vMid ε : ℝ} (hvMinus : 0 < vMinus) (hv : vMinus < vMid)
    (hε : 0 < ε) :
    2 * ε * (1 + vMinus) * (vMid - vMinus) < case3ShockEntryTau vMinus vMid ε := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  rw [case3ShockEntryTau_def, lt_div_iff₀ hsub]
  have h1 : (vMid - vMinus) ^ 2 < (1 + vMid) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hsub.le two_ne_zero
  have hc : 0 < 2 * ε * (1 + vMinus) := by positivity
  nlinarith

/-- Matching `shockCurve1 (-ε) vMinus vMid τ_{*3} = case3ShockEntryX` at entry into the fan. -/
theorem shockCurve1_case3ShockEntryTau {vMinus vMid : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (ε : ℝ) :
    shockCurve1 (-ε) vMinus vMid (case3ShockEntryTau vMinus vMid ε) =
      case3ShockEntryX vMinus vMid ε := by
  have hsub : vMid - vMinus ≠ 0 := (sub_pos.mpr hv).ne'
  have h1m : 1 + vMinus ≠ 0 := by linarith
  have h1d : 1 + vMid ≠ 0 := by linarith
  rw [shockCurve1_def, case3ShockEntryX_def, case3ShockEntryTau_def]
  field_simp [hsub, h1m, h1d]; ring

/-- Matching `charCurve1 ε vMid τ_{*3} = case3ShockEntryX` at entry into the fan. -/
theorem charCurve1_case3ShockEntryTau (vMinus vMid ε : ℝ) :
    charCurve1 ε vMid (case3ShockEntryTau vMinus vMid ε) = case3ShockEntryX vMinus vMid ε := by
  rw [charCurve1_def, case3ShockEntryX_def]

/-- Initial-value matching `case3ShockPenetrationX vMinus vMid ε τ_{*3} = case3ShockEntryX`. -/
theorem case3ShockPenetrationX_entry {vMinus vMid ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) :
    case3ShockPenetrationX vMinus vMid ε (case3ShockEntryTau vMinus vMid ε) =
      case3ShockEntryX vMinus vMid ε := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have h1d : 0 < 1 + vMid := by linarith
  have hq : 0 ≤ 2 * ε * (1 + vMinus) / (vMid - vMinus) := by positivity
  have he1 : case3ShockEntryTau vMinus vMid ε =
      (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (1 + vMid) ^ 2 := by
    rw [case3ShockEntryTau_def]; field_simp [hsub.ne']
  have he2 : 2 * ε * (1 + vMinus) * (vMid - vMinus) =
      (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (vMid - vMinus) ^ 2 := by
    field_simp [hsub.ne']
  rw [case3ShockPenetrationX_def, case3ShockEntryX_def, he1, he2,
    Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq h1d.le, Real.sqrt_sq hsub.le]
  have hdiff : Real.sqrt (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (1 + vMid) -
      Real.sqrt (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (vMid - vMinus) =
      Real.sqrt (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (1 + vMinus) := by ring
  rw [hdiff, mul_pow, Real.sq_sqrt hq]
  field_simp [h1m.ne', h1d.ne', hsub.ne']

theorem sqrt_sub_sqrt_shock_pos {vMinus vMid ε τ : ℝ} (hvMinus : 0 < vMinus) (hv : vMinus < vMid)
    (hε : 0 < ε) (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    0 < Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  exact sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) hτ)

theorem eps_lt_case3ShockPenetrationX {vMinus vMid ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    ε < case3ShockPenetrationX vMinus vMid ε τ := by
  have h1m : 0 < 1 + vMinus := by linarith
  have hs := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
  rw [case3ShockPenetrationX_def]
  linarith [mul_pos (one_div_pos.mpr (sq_pos_of_pos h1m)) (sq_pos_of_pos hs)]

/-- Explicit formula for `1 + V_S(τ)` along `case3ShockPenetrationX` for `τ` above the radicand
threshold. -/
theorem one_add_rarefactionStateV_case3ShockPenetrationX {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    1 + rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ =
      (1 + vMinus) * Real.sqrt τ /
        (Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))) := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
  have hden : case3ShockPenetrationX vMinus vMid ε τ - ε =
      ((Real.sqrt τ - b) / (1 + vMinus)) ^ 2 := by
    rw [case3ShockPenetrationX_def]
    change ε + 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2 - ε = _
    field_simp [h1m.ne']; ring
  rw [one_add_rarefactionStateV, hden, Real.sqrt_div hτ_pos.le,
    Real.sqrt_sq (div_pos hs h1m).le]
  field_simp [hs.ne', h1m.ne']

/-- Along `case3ShockPenetrationX`, `V_S(τ) - vMinus` is strictly positive for all `τ` above the
radicand threshold (and hence for all `τ ≥ τ_{*3}`). -/
theorem vMinus_lt_rarefactionStateV_case3ShockPenetrationX {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    vMinus < rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have h1V := one_add_rarefactionStateV_case3ShockPenetrationX hvMinus hv hε hτ
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hdiff : rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ - vMinus =
      (1 + vMinus) * b / (Real.sqrt τ - b) := by
    have hrew : rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ - vMinus =
        (1 + rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ) - (1 + vMinus) := by
      ring
    rw [hrew, h1V]; change (1 + vMinus) * Real.sqrt τ / (Real.sqrt τ - b) - (1 + vMinus) = _
    field_simp [hs.ne']; ring
  linarith [div_pos (mul_pos h1m hb) hs]

/-- Exact rescaled-time relation
`τ = 2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + V_S) / (V_S - vMinus)) ^ 2` along
`case3ShockPenetrationX` for `τ ≥ τ_{*3}`. -/
theorem rescaledTime_eq_along_case3ShockPenetrationX {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : case3ShockEntryTau vMinus vMid ε ≤ τ) :
    let VS := rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ
    τ = 2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + VS) / (VS - vMinus)) ^ 2 := by
  intro VS
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have hτ_gt := (rad_lt_case3ShockEntryTau hvMinus hv hε).trans_le hτ
  have hK_pos : 0 < 2 * ε * (1 + vMinus) * (vMid - vMinus) := by positivity
  have hτ_nn : 0 ≤ τ := le_trans hK_pos.le hτ_gt.le
  have h1V := one_add_rarefactionStateV_case3ShockPenetrationX hvMinus hv hε hτ_gt
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ_gt
  have hb : 0 < b := Real.sqrt_pos.mpr hK_pos
  have h1V' : 1 + VS = (1 + vMinus) * Real.sqrt τ / (Real.sqrt τ - b) := h1V
  have hVsub : VS - vMinus = (1 + vMinus) * b / (Real.sqrt τ - b) := by
    have hrew : VS - vMinus = (1 + VS) - (1 + vMinus) := by ring
    rw [hrew, h1V']; field_simp [hs.ne']; ring
  have hquot : (1 + VS) / (VS - vMinus) = Real.sqrt τ / b := by
    rw [h1V', hVsub]; field_simp [hs.ne', h1m.ne', hb.ne']
  rw [hquot, div_pow, Real.sq_sqrt hτ_nn]; dsimp only [b]; rw [Real.sq_sqrt hK_pos.le]
  field_simp [hK_pos.ne']

/-- Rescaled-time derivative `dx_S/dτ = 1 / ((1 + vMinus) * (1 + V_S))` of
`case3ShockPenetrationX`. -/
theorem hasDerivAt_case3ShockPenetrationX_tau {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    HasDerivAt (case3ShockPenetrationX vMinus vMid ε)
      (1 / ((1 + vMinus) *
        (1 + rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε τ) τ))) τ := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have h1V := one_add_rarefactionStateV_case3ShockPenetrationX hvMinus hv hε hτ
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
  have hd := ((((Real.hasDerivAt_sqrt hτ_pos.ne').sub_const b).fun_pow 2).const_mul
    (1 / (1 + vMinus) ^ 2)).const_add ε
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (case3ShockPenetrationX_def vMinus vMid ε u).symm)).congr_deriv ?_
  rw [h1V]
  have hsq0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
  field_simp [h1m.ne', hs.ne', hsq0]; ring

/-- Physical-time Rankine–Hugoniot ODE `dx_S/dt = 1 / ((1 + vMinus) * (1 + V_S) * h(t))` along the
penetrating 1-shock in Case 3. -/
theorem hasDerivAt_case3ShockPenetrationX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid ε t : ℝ} (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < rescaledTime σ t) :
    let VS := rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t))
      (rescaledTime σ t)
    HasDerivAt (fun s ↦ case3ShockPenetrationX vMinus vMid ε (rescaledTime σ s))
      (1 / ((1 + vMinus) * (1 + VS) * dampingFactor σ t)) t := by
  intro VS
  refine ((hasDerivAt_case3ShockPenetrationX_tau hvMinus hv hε hτ).comp t
    (hasDerivAt_rescaledTime hσ t)).congr_deriv ?_
  dsimp only [VS]
  have hh := dampingFactor_ne_zero σ t
  have h1m : 1 + vMinus ≠ 0 := by linarith
  have h1V : 1 + rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t))
      (rescaledTime σ t) ≠ 0 := by
    linarith [vMinus_lt_rarefactionStateV_case3ShockPenetrationX hvMinus hv hε hτ]
  field_simp [hh, h1m, h1V]

/-- Physical-time Rankine–Hugoniot ODE `dx_S/dt = 1 / ((1 + vMinus) * (1 + vPlus) * h(t))` for the
post-exit 1-shock trajectory `case3ShockAfterExitX`. -/
theorem hasDerivAt_case3ShockAfterExitX_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ s))
      (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t)) t := by
  have heq : (fun s ↦ case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ s)) =
      fun s ↦ case3ShockExitX vMinus vMid vPlus ε +
        (rescaledTime σ s - case3ShockExitTau vMinus vMid vPlus ε) /
          ((1 + vMinus) * (1 + vPlus)) :=
    funext fun s ↦ case3ShockAfterExitX_def vMinus vMid vPlus ε (rescaledTime σ s)
  rw [heq]
  exact ((((hasDerivAt_rescaledTime hσ t).sub_const _).div_const
    ((1 + vMinus) * (1 + vPlus))).const_add _).congr_deriv
    (by rw [inv_eq_one_div, div_div, mul_comm])

/-- State-parameterized separation inequality: for every `V ∈ Set.Ioc vMinus vMid` with
`0 < vMinus < vMid` and `0 < ε`, the rescaled time at which the penetrating 1-shock attains right
state `V` strictly exceeds the rescaled time at which the penetrating 2-contact attains state
`V`. -/
theorem contactTau_lt_shockTau_of_mem_Ioc {vMinus vMid ε V : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) (hV : V ∈ Set.Ioc vMinus vMid) :
    2 * ε * vMid * ((1 + V) / V) ^ 2 <
      2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + V) / (V - vMinus)) ^ 2 := by
  rcases hV with ⟨hV_lo, hV_hi⟩
  have hV_pos : 0 < V := hvMinus.trans hV_lo
  have hvMid_pos : 0 < vMid := hV_pos.trans_le hV_hi
  have hsubV : 0 < V - vMinus := sub_pos.mpr hV_lo
  have hsubM : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1V : 0 < 1 + V := by linarith
  have hfrac_le : (V - vMinus) / V ≤ (vMid - vMinus) / vMid := by
    rw [div_le_div_iff₀ hV_pos hvMid_pos]; nlinarith
  have hsq_le : ((V - vMinus) / V) ^ 2 ≤ ((vMid - vMinus) / vMid) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfrac_le 2
  have hlt_rhs : ((vMid - vMinus) / vMid) ^ 2 < (1 + vMinus) * (vMid - vMinus) / vMid := by
    have h1 : (vMid - vMinus) / vMid < 1 + vMinus := by
      rw [div_lt_iff₀ hvMid_pos]; nlinarith
    have hpos : 0 < (vMid - vMinus) / vMid := div_pos hsubM hvMid_pos
    calc ((vMid - vMinus) / vMid) ^ 2
        = ((vMid - vMinus) / vMid) * ((vMid - vMinus) / vMid) := sq _
      _ < (1 + vMinus) * ((vMid - vMinus) / vMid) := mul_lt_mul_of_pos_right h1 hpos
      _ = (1 + vMinus) * (vMid - vMinus) / vMid := by ring
  have hmain := hsq_le.trans_lt hlt_rhs
  rw [div_pow, lt_div_iff₀ hvMid_pos] at hmain
  have hmain' : vMid * (V - vMinus) ^ 2 < (1 + vMinus) * (vMid - vMinus) * V ^ 2 := by
    have := mul_lt_mul_of_pos_right hmain (sq_pos_of_pos hV_pos)
    field_simp [hV_pos.ne'] at this; linarith
  have hscale : 0 < 2 * ε * (1 + V) ^ 2 / (V ^ 2 * (V - vMinus) ^ 2) := by positivity
  have hmul := mul_lt_mul_of_pos_left hmain' hscale
  field_simp [hV_pos.ne', hsubV.ne'] at hmul ⊢
  linarith

/-- Spatial separation inequality `case3ShockPenetrationX vMinus vMid ε τ < contactPenetrationX
vMid ε τ` for every `τ ≥ case3ShockEntryTau vMinus vMid ε`. -/
theorem case3ShockPenetrationX_lt_contactPenetrationX {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : case3ShockEntryTau vMinus vMid ε ≤ τ) :
    case3ShockPenetrationX vMinus vMid ε τ < contactPenetrationX vMid ε τ := by
  have hvMid : 0 < vMid := hvMinus.trans hv
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have h1d : 0 < 1 + vMid := by linarith
  set a := Real.sqrt (2 * ε * vMid)
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  set τ₃ := case3ShockEntryTau vMinus vMid ε
  have hτ_gt_b : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ :=
    (rad_lt_case3ShockEntryTau hvMinus hv hε).trans_le hτ
  have hb_sub : 0 < (Real.sqrt τ - b) / (1 + vMinus) :=
    div_pos (sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ_gt_b) h1m
  have h_at_τ₃ : (1 + vMinus) * a < vMinus * Real.sqrt τ₃ + b := by
    have hq : 0 ≤ 2 * ε * (1 + vMinus) / (vMid - vMinus) := by positivity
    have he1 : τ₃ = (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (1 + vMid) ^ 2 := by
      dsimp [τ₃]; rw [case3ShockEntryTau_def]; field_simp [hsub.ne']
    have he2 : 2 * ε * (1 + vMinus) * (vMid - vMinus) =
        (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (vMid - vMinus) ^ 2 := by
      field_simp [hsub.ne']
    have hrhs : vMinus * Real.sqrt τ₃ + b =
        (1 + vMinus) * (vMid * Real.sqrt (2 * ε * (1 + vMinus) / (vMid - vMinus))) := by
      dsimp [b]; rw [he1, he2, Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq h1d.le,
        Real.sqrt_sq hsub.le]; ring
    rw [hrhs]
    refine mul_lt_mul_of_pos_left ?_ h1m
    have hsq_lt : 2 * ε * vMid < vMid ^ 2 * (2 * ε * (1 + vMinus) / (vMid - vMinus)) := by
      rw [mul_div_assoc', lt_div_iff₀ hsub]
      have hlt_v : vMid - vMinus < vMid * (1 + vMinus) := by nlinarith [mul_pos hvMid hvMinus]
      have hc : 0 < 2 * ε * vMid := by positivity
      linarith [mul_lt_mul_of_pos_left hlt_v hc]
    calc a = Real.sqrt (2 * ε * vMid) := rfl
      _ < Real.sqrt (vMid ^ 2 * (2 * ε * (1 + vMinus) / (vMid - vMinus))) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = vMid * Real.sqrt (2 * ε * (1 + vMinus) / (vMid - vMinus)) := by
          rw [Real.sqrt_mul (sq_nonneg vMid), Real.sqrt_sq hvMid.le]
  have hmono : Real.sqrt τ₃ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
  have hlin : (Real.sqrt τ - b) / (1 + vMinus) < Real.sqrt τ - a := by
    rw [div_lt_iff₀ h1m]; nlinarith
  have hsq := pow_lt_pow_left₀ hlin hb_sub.le two_ne_zero
  rw [case3ShockPenetrationX_def, contactPenetrationX_def]
  have hrew : (1 / (1 + vMinus) ^ 2) * (Real.sqrt τ - b) ^ 2 =
      ((Real.sqrt τ - b) / (1 + vMinus)) ^ 2 := by field_simp [h1m.ne']
  change ε + 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2 < ε + (Real.sqrt τ - a) ^ 2
  linarith

theorem contactExitTau_lt_case3ShockExitTau {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε) :
    contactExitTau vMid vPlus ε < case3ShockExitTau vMinus vMid vPlus ε := by
  simpa only [contactExitTau_def, case3ShockExitTau_def] using
    contactTau_lt_shockTau_of_mem_Ioc hvMinus (hv1.trans hv2) hε ⟨hv1, hv2.le⟩

theorem case3ShockEntryTau_lt_case3ShockExitTau {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε) :
    case3ShockEntryTau vMinus vMid ε < case3ShockExitTau vMinus vMid vPlus ε := by
  have hsub1 : 0 < vPlus - vMinus := sub_pos.mpr hv1
  have hsub2 : 0 < vMid - vMinus := sub_pos.mpr (hv1.trans hv2)
  have hrew : case3ShockEntryTau vMinus vMid ε =
      2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vMid) / (vMid - vMinus)) ^ 2 := by
    rw [case3ShockEntryTau_def]; field_simp [hsub2.ne']
  rw [hrew, case3ShockExitTau_def]
  have h1 : (1 + vMid) / (vMid - vMinus) < (1 + vPlus) / (vPlus - vMinus) := by
    rw [div_lt_div_iff₀ hsub2 hsub1]; nlinarith
  have h1d : 0 < 1 + vMid := by linarith
  have hsq : ((1 + vMid) / (vMid - vMinus)) ^ 2 < ((1 + vPlus) / (vPlus - vMinus)) ^ 2 :=
    pow_lt_pow_left₀ h1 (div_nonneg h1d.le hsub2.le) two_ne_zero
  exact mul_lt_mul_of_pos_left hsq (by positivity)

/-- Exit matching `case3ShockPenetrationX vMinus vMid ε τ_{*4} = case3ShockExitX` in
Subcase 3.1. -/
theorem case3ShockPenetrationX_exit {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε) :
    case3ShockPenetrationX vMinus vMid ε (case3ShockExitTau vMinus vMid vPlus ε) =
      case3ShockExitX vMinus vMid vPlus ε := by
  have hsub1 : 0 < vPlus - vMinus := sub_pos.mpr hv1
  have hsub2 : 0 < vMid - vMinus := sub_pos.mpr (hv1.trans hv2)
  have h1m : 0 < 1 + vMinus := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hK : 0 ≤ 2 * ε * (1 + vMinus) * (vMid - vMinus) := by positivity
  have hfrac : 0 ≤ (1 + vPlus) / (vPlus - vMinus) := by positivity
  rw [case3ShockPenetrationX_def, case3ShockExitX_def, case3ShockExitTau_def,
    Real.sqrt_mul hK, Real.sqrt_sq hfrac]
  have hdiff : Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) *
        ((1 + vPlus) / (vPlus - vMinus)) -
      Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) =
      Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) * ((1 + vMinus) / (vPlus - vMinus)) := by
    field_simp [hsub1.ne']; ring
  rw [hdiff, mul_pow, Real.sq_sqrt hK]
  field_simp [h1m.ne', h1p.ne', hsub1.ne']

/-- Wave-front matching `charCurve1 ε vPlus τ_{*4} = case3ShockExitX` in Subcase 3.1. -/
theorem charCurve1_case3ShockExitTau (vMinus vMid vPlus ε : ℝ) :
    charCurve1 ε vPlus (case3ShockExitTau vMinus vMid vPlus ε) =
      case3ShockExitX vMinus vMid vPlus ε := by
  rw [charCurve1_def, case3ShockExitX_def]

/-- Position inequality `charCurve1 ε vMid τ < case3ShockPenetrationX vMinus vMid ε τ` for
`τ > τ_{*3}`. -/
theorem charCurve1_lt_case3ShockPenetrationX {vMinus vMid ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) (hτ : case3ShockEntryTau vMinus vMid ε < τ) :
    charCurve1 ε vMid τ < case3ShockPenetrationX vMinus vMid ε τ := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have h1d : 0 < 1 + vMid := by linarith
  have hτ_pos : 0 < τ := lt_trans (case3ShockEntryTau_pos hvMinus hv hε) hτ
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hroot : (1 + vMid) * b =
      (vMid - vMinus) * Real.sqrt (case3ShockEntryTau vMinus vMid ε) := by
    have hq : 0 ≤ 2 * ε * (1 + vMinus) / (vMid - vMinus) := by positivity
    have he1 : case3ShockEntryTau vMinus vMid ε =
        (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (1 + vMid) ^ 2 := by
      rw [case3ShockEntryTau_def]; field_simp [hsub.ne']
    have he2 : 2 * ε * (1 + vMinus) * (vMid - vMinus) =
        (2 * ε * (1 + vMinus) / (vMid - vMinus)) * (vMid - vMinus) ^ 2 := by
      field_simp [hsub.ne']
    dsimp only [b]
    rw [he1, he2, Real.sqrt_mul hq, Real.sqrt_mul hq, Real.sqrt_sq h1d.le, Real.sqrt_sq hsub.le]
    ring
  have hlt_sq : (1 + vMid) * b < (vMid - vMinus) * Real.sqrt τ := by
    rw [hroot]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt
      (case3ShockEntryTau_pos hvMinus hv hε).le hτ) hsub
  have hlin : Real.sqrt τ / (1 + vMid) < (Real.sqrt τ - b) / (1 + vMinus) := by
    rw [div_lt_div_iff₀ h1d h1m]; nlinarith
  have hsq := pow_lt_pow_left₀ hlin (by positivity) two_ne_zero
  rw [div_pow, Real.sq_sqrt hτ_pos.le] at hsq
  rw [charCurve1_def, case3ShockPenetrationX_def]
  change ε + τ / (1 + vMid) ^ 2 < ε + 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2
  have hrew : 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2 =
      ((Real.sqrt τ - b) / (1 + vMinus)) ^ 2 := by field_simp [h1m.ne']
  linarith

/-- In Subcase 3.2 (`vPlus ≤ vMinus < vMid`), `case3ShockPenetrationX` never reaches the asymptote
ray `charCurve1 ε vMinus τ` (and hence never reaches `charCurve1 ε vPlus τ`) for any `τ` above the
radicand threshold. -/
theorem case3ShockPenetrationX_lt_charCurve1_asymptote {vMinus vMid ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv : vMinus < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ) :
    case3ShockPenetrationX vMinus vMid ε τ < charCurve1 ε vMinus τ := by
  have hsub : 0 < vMid - vMinus := sub_pos.mpr hv
  have h1m : 0 < 1 + vMinus := by linarith
  have hs := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
  have hK : 0 < Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hsq : (Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))) ^ 2 < τ := by
    have hlt : Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus)) < Real.sqrt τ := by
      linarith
    have := pow_lt_pow_left₀ hlt hs.le two_ne_zero
    rwa [Real.sq_sqrt hτ_pos.le] at this
  rw [case3ShockPenetrationX_def, charCurve1_def, add_lt_add_iff_left, one_div_mul_eq_div]
  exact div_lt_div_of_pos_right hsq (sq_pos_of_pos h1m)

/-- Asymptotic rescaled speed `deriv (case3ShockPenetrationX vMinus vMid ε) τ → 1 / (1 + vMinus) ^
2` as `τ → +∞` in Subcase 3.2. -/
theorem tendsto_deriv_case3ShockPenetrationX_atTop {vMinus vMid ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) :
    Tendsto (deriv (case3ShockPenetrationX vMinus vMid ε)) atTop (𝓝 (1 / (1 + vMinus) ^ 2)) := by
  have h1m : 0 < 1 + vMinus := by linarith
  set K := 2 * ε * (1 + vMinus) * (vMid - vMinus)
  set b := Real.sqrt K
  have hK : 0 < K := by have := sub_pos.mpr hv; positivity
  have hev : deriv (case3ShockPenetrationX vMinus vMid ε) =ᶠ[atTop]
      fun τ ↦ (1 - b / Real.sqrt τ) / (1 + vMinus) ^ 2 := by
    filter_upwards [eventually_gt_atTop K] with τ hτ
    rw [(hasDerivAt_case3ShockPenetrationX_tau hvMinus hv hε hτ).deriv,
      one_add_rarefactionStateV_case3ShockPenetrationX hvMinus hv hε hτ]
    change 1 / ((1 + vMinus) * ((1 + vMinus) * Real.sqrt τ / (Real.sqrt τ - b))) =
      (1 - b / Real.sqrt τ) / (1 + vMinus) ^ 2
    have hτ_pos : 0 < τ := lt_trans hK hτ
    have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus hv hε hτ
    have hsq0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
    field_simp [h1m.ne', hs.ne', hsq0]
  refine Tendsto.congr' hev.symm ?_
  have hlim0 : Tendsto (fun τ ↦ b / Real.sqrt τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlim1 : Tendsto (fun τ ↦ (1 - b / Real.sqrt τ) / (1 + vMinus) ^ 2) atTop
      (𝓝 ((1 - 0) / (1 + vMinus) ^ 2)) :=
    (tendsto_const_nhds.sub hlim0).div_const _
  simpa using hlim1

/-- Before exit (`τ < τ_{*4}` in Subcase 3.1), `case3ShockPenetrationX` stays strictly to the left
of `charCurve1 ε vPlus τ`. -/
theorem case3ShockPenetrationX_lt_charCurve1_front {vMinus vMid vPlus ε τ : ℝ}
    (hvMinus : 0 < vMinus) (hv1 : vMinus < vPlus) (hv2 : vPlus < vMid) (hε : 0 < ε)
    (hτ_lo : 2 * ε * (1 + vMinus) * (vMid - vMinus) < τ)
    (hτ_hi : τ < case3ShockExitTau vMinus vMid vPlus ε) :
    case3ShockPenetrationX vMinus vMid ε τ < charCurve1 ε vPlus τ := by
  have hsub1 : 0 < vPlus - vMinus := sub_pos.mpr hv1
  have hsub2 : 0 < vMid - vMinus := sub_pos.mpr (hv1.trans hv2)
  have h1m : 0 < 1 + vMinus := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ_lo
  set b := Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))
  have hs : 0 < Real.sqrt τ - b := sqrt_sub_sqrt_shock_pos hvMinus (hv1.trans hv2) hε hτ_lo
  have hroot : (1 + vPlus) * b =
      (vPlus - vMinus) * Real.sqrt (case3ShockExitTau vMinus vMid vPlus ε) := by
    have hK : 0 ≤ 2 * ε * (1 + vMinus) * (vMid - vMinus) := by positivity
    dsimp only [b]
    rw [case3ShockExitTau_def, Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
    field_simp [hsub1.ne']
  have hlt_sq : (vPlus - vMinus) * Real.sqrt τ < (1 + vPlus) * b := by
    rw [hroot]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hτ_pos.le hτ_hi) hsub1
  have hlin : (Real.sqrt τ - b) / (1 + vMinus) < Real.sqrt τ / (1 + vPlus) := by
    rw [div_lt_div_iff₀ h1m h1p]; nlinarith
  have hsq := pow_lt_pow_left₀ hlin (div_pos hs h1m).le two_ne_zero
  rw [div_pow, div_pow, Real.sq_sqrt hτ_pos.le] at hsq
  rw [case3ShockPenetrationX_def, charCurve1_def]
  change ε + 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2 < ε + τ / (1 + vPlus) ^ 2
  have hrew : 1 / (1 + vMinus) ^ 2 * (Real.sqrt τ - b) ^ 2 =
      (Real.sqrt τ - b) ^ 2 / (1 + vMinus) ^ 2 := one_div_mul_eq_div _ _
  linarith

/-- After exit (`τ > τ_{*4}` in Subcase 3.1), `case3ShockAfterExitX` lies strictly to the right of
`charCurve1 ε vPlus τ`. -/
theorem charCurve1_lt_case3ShockAfterExitX {vMinus vMid vPlus ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hv1 : vMinus < vPlus) (hτ : case3ShockExitTau vMinus vMid vPlus ε < τ) :
    charCurve1 ε vPlus τ < case3ShockAfterExitX vMinus vMid vPlus ε τ := by
  have h1m : 0 < 1 + vMinus := by linarith
  have h1p : 0 < 1 + vPlus := by linarith
  rw [case3ShockAfterExitX_def, case3ShockExitX_def, charCurve1_def]
  have hslope : (τ - case3ShockExitTau vMinus vMid vPlus ε) / (1 + vPlus) ^ 2 <
      (τ - case3ShockExitTau vMinus vMid vPlus ε) / ((1 + vMinus) * (1 + vPlus)) :=
    div_lt_div_of_pos_left (sub_pos.mpr hτ) (mul_pos h1m h1p) (by nlinarith)
  rw [sub_div] at hslope; linarith

/-- Before entry (`τ < τ_{*3}`), `shockCurve1 (-ε) vMinus vMid τ < charCurve1 ε vMid τ`. -/
theorem shockCurve1_lt_charCurve1_before_entry {vMinus vMid ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hτ : τ < case3ShockEntryTau vMinus vMid ε) :
    shockCurve1 (-ε) vMinus vMid τ < charCurve1 ε vMid τ := by
  have h1m : 0 < 1 + vMinus := by linarith
  have h1d : 0 < 1 + vMid := by linarith
  have heq := shockCurve1_case3ShockEntryTau hvMinus hv ε
  rw [case3ShockEntryX_def] at heq
  rw [shockCurve1_def] at heq ⊢
  rw [charCurve1_def]
  have hslope : (case3ShockEntryTau vMinus vMid ε - τ) / (1 + vMid) ^ 2 <
      (case3ShockEntryTau vMinus vMid ε - τ) / ((1 + vMinus) * (1 + vMid)) :=
    div_lt_div_of_pos_left (sub_pos.mpr hτ) (mul_pos h1m h1d) (by nlinarith)
  rw [sub_div, sub_div] at hslope; linarith

@[simp] theorem case3ShockCurve_zero {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) :
    case3ShockCurve vMinus vMid vPlus ε 0 = -ε := by
  rw [case3ShockCurve_def]
  split_ifs with h1 h2
  · simp
  · exfalso; exact h2 (case3ShockEntryTau_pos hvMinus hv hε)
  · exfalso; exact h2 (case3ShockEntryTau_pos hvMinus hv hε)
  · simp

/-- Continuity of `τ ↦ case3ShockCurve vMinus vMid vPlus ε τ` on `ℝ` for `0 < vMinus < vMid` and
`0 < ε`. -/
theorem continuous_case3ShockCurve {vMinus vMid vPlus ε : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hε : 0 < ε) :
    Continuous (case3ShockCurve vMinus vMid vPlus ε) := by
  rw [funext (case3ShockCurve_def vMinus vMid vPlus ε)]
  have hc_pre : Continuous (shockCurve1 (-ε) vMinus vMid) := by
    rw [funext (shockCurve1_def (-ε) vMinus vMid)]; fun_prop
  by_cases hpm : vPlus < vMid
  · simp only [hpm, ↓reduceIte]
    have hc_pen : Continuous (case3ShockPenetrationX vMinus vMid ε) := by
      rw [funext (case3ShockPenetrationX_def vMinus vMid ε)]
      exact continuous_const.add (continuous_const.mul
        ((Real.continuous_sqrt.sub continuous_const).pow 2))
    have hc_post : Continuous (case3ShockAfterExitX vMinus vMid vPlus ε) := by
      rw [funext (case3ShockAfterExitX_def vMinus vMid vPlus ε)]; fun_prop
    by_cases hmp : vMinus < vPlus
    · simp only [hmp, true_and]
      have hinner : Continuous (fun τ ↦ if case3ShockExitTau vMinus vMid vPlus ε ≤ τ then
          case3ShockAfterExitX vMinus vMid vPlus ε τ else
          case3ShockPenetrationX vMinus vMid ε τ) := by
        refine Continuous.if_le hc_post hc_pen continuous_const continuous_id fun τ hτ ↦ ?_
        subst hτ; rw [case3ShockAfterExitX_def, sub_self, zero_div, add_zero,
          case3ShockPenetrationX_exit hvMinus hmp hpm hε]
      refine continuous_if_lt hc_pre hinner ?_
      have hnot := not_le.mpr (case3ShockEntryTau_lt_case3ShockExitTau hvMinus hmp hpm hε)
      simp [hnot, shockCurve1_case3ShockEntryTau hvMinus hv ε,
        case3ShockPenetrationX_entry hvMinus hv hε]
    · simp only [hmp, false_and, ↓reduceIte]
      exact continuous_if_lt hc_pre hc_pen
        (by rw [shockCurve1_case3ShockEntryTau hvMinus hv ε,
          case3ShockPenetrationX_entry hvMinus hv hε])
  · simp only [hpm, ↓reduceIte]; exact hc_pre

/-- **Global Shock-Contact Separation Theorem**: across the entire Case 3 regime (`0 < vMinus <
vMid` and `0 ≤ vPlus ≤ vMid`), `case3ShockCurve` remains strictly to the left of
`leftContactCurve` at every positive rescaled time `0 < τ`. -/
theorem case3ShockCurve_lt_leftContactCurve {vMinus vMid vPlus ε τ : ℝ} (hvMinus : 0 < vMinus)
    (hv : vMinus < vMid) (hvPlus : 0 ≤ vPlus) (hvpm : vPlus ≤ vMid) (hε : 0 < ε) (hτ : 0 < τ) :
    case3ShockCurve vMinus vMid vPlus ε τ < leftContactCurve vMid vPlus ε τ := by
  have hvMid : 0 < vMid := hvMinus.trans hv
  rcases hvpm.eq_or_lt with rfl | hpm
  · simp only [case3ShockCurve_def, leftContactCurve_def, lt_irrefl, ↓reduceIte]
    exact shockCurve1_lt_contactCurve2_right hvMinus (by linarith) hτ
  · simp only [case3ShockCurve_def, leftContactCurve_def, hpm, ↓reduceIte]
    by_cases hc1 : τ < contactEntryTau vMid ε
    · have hs1 : τ < case3ShockEntryTau vMinus vMid ε :=
        hc1.trans (contactEntryTau_lt_case3ShockEntryTau hvMinus hv hε)
      simp only [hc1, hs1, ↓reduceIte]
      exact shockCurve1_lt_contactCurve2_right hvMinus (by linarith) hτ
    · simp only [hc1, ↓reduceIte]
      have hτ_ge1 : contactEntryTau vMid ε ≤ τ := not_lt.mp hc1
      by_cases hc2 : 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ
      · rcases hc2 with ⟨hvp, hτ_ge2⟩
        simp only [hvp, hτ_ge2, and_self, ↓reduceIte]
        have hfront_le : charCurve1 ε vPlus τ ≤ contactAfterExitX vMid vPlus ε τ := by
          rcases hτ_ge2.eq_or_lt with h_eq | h_gt
          · rw [← h_eq, contactAfterExitX_def, sub_self, zero_div, add_zero,
              charCurve1_contactExitTau hvp]
          · exact (charCurve1_lt_contactAfterExitX hvp h_gt).le
        split_ifs with hs1 hs2
        · exact (shockCurve1_lt_charCurve1_before_entry hvMinus hv hs1).trans
            ((charCurve1_lt_charCurve1 (by linarith) hpm hτ).trans_le hfront_le)
        · rcases hs2 with ⟨hmp, hτ_ge4⟩
          have hτ24 := contactExitTau_lt_case3ShockExitTau hvMinus hmp hpm hε
          have hx4_lt := charCurve1_lt_contactAfterExitX hvp hτ24
          rw [charCurve1_case3ShockExitTau] at hx4_lt
          have h1m : 0 < 1 + vMinus := by linarith
          have h1p : 0 < 1 + vPlus := by linarith
          have hslope : (τ - case3ShockExitTau vMinus vMid vPlus ε) /
              ((1 + vMinus) * (1 + vPlus)) ≤
              (τ - case3ShockExitTau vMinus vMid vPlus ε) / (1 + vPlus) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hτ_ge4) h1p (by nlinarith)
          have hshift : contactAfterExitX vMid vPlus ε τ =
              contactAfterExitX vMid vPlus ε (case3ShockExitTau vMinus vMid vPlus ε) +
                (τ - case3ShockExitTau vMinus vMid vPlus ε) / (1 + vPlus) := by
            simp only [contactAfterExitX_def]; ring
          rw [case3ShockAfterExitX_def, hshift]
          linarith
        · have hτ_ge3 : case3ShockEntryTau vMinus vMid ε ≤ τ := not_lt.mp hs1
          have hτ_rad := (rad_lt_case3ShockEntryTau hvMinus hv hε).trans_le hτ_ge3
          by_cases hmp : vMinus < vPlus
          · have hτ_lt4 : τ < case3ShockExitTau vMinus vMid vPlus ε := by
              by_contra hge4; exact hs2 ⟨hmp, not_lt.mp hge4⟩
            exact (case3ShockPenetrationX_lt_charCurve1_front hvMinus hmp hpm hε hτ_rad
              hτ_lt4).trans_le hfront_le
          · have hvp_le : vPlus ≤ vMinus := not_lt.mp hmp
            have hle_c : charCurve1 ε vMinus τ ≤ charCurve1 ε vPlus τ := by
              rw [charCurve1_def, charCurve1_def]
              exact add_le_add_right (div_le_div_of_nonneg_left hτ.le (by positivity)
                (by nlinarith)) ε
            exact ((case3ShockPenetrationX_lt_charCurve1_asymptote hvMinus hv hε
              hτ_rad).trans_le hle_c).trans_le hfront_le
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
        have hc_tail : charCurve1 ε vMid τ ≤ contactPenetrationX vMid ε τ := by
          rcases hτ_ge1.eq_or_lt with h_eq | h_gt
          · rw [← h_eq, charCurve1_contactEntryTau hvMid, contactPenetrationX_entry hvMid hε]
          · exact (charCurve1_lt_contactPenetrationX hvMid hε h_gt).le
        split_ifs with hs1 hs2
        · exact (shockCurve1_lt_charCurve1_before_entry hvMinus hv hs1).trans_le hc_tail
        · exfalso
          rcases hs2 with ⟨hmp, hτ_ge4⟩
          have hvp : 0 < vPlus := hvMinus.trans hmp
          exact hc2 ⟨hvp, (contactExitTau_lt_case3ShockExitTau hvMinus hmp hpm hε).le.trans
            hτ_ge4⟩
        · exact case3ShockPenetrationX_lt_contactPenetrationX hvMinus hv hε (not_lt.mp hs1)

/-! ### 3. Vanishing-Perturbation (`ε → 0⁺`) Limits of Trajectories -/

theorem tendsto_charCurve1_eps_zero (c v τ : ℝ) :
    Tendsto (fun ε ↦ charCurve1 (c * ε) v τ) (𝓝[>] 0) (𝓝 (charCurve1 0 v τ)) := by
  simp_rw [charCurve1_def]
  have hcont : Continuous (fun ε : ℝ ↦ c * ε + τ / (1 + v) ^ 2) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_shockCurve1_eps_zero (c v₁ v₂ τ : ℝ) :
    Tendsto (fun ε ↦ shockCurve1 (c * ε) v₁ v₂ τ) (𝓝[>] 0) (𝓝 (shockCurve1 0 v₁ v₂ τ)) := by
  simp_rw [shockCurve1_def]
  have hcont : Continuous (fun ε : ℝ ↦ c * ε + τ / ((1 + v₁) * (1 + v₂))) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_contactCurve2_eps_zero (c v τ : ℝ) :
    Tendsto (fun ε ↦ contactCurve2 (c * ε) v τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 v τ)) := by
  simp_rw [contactCurve2_def]
  have hcont : Continuous (fun ε : ℝ ↦ c * ε + τ / (1 + v)) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_rarefactionStateV_eps_zero (c : ℝ) {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    Tendsto (fun ε ↦ rarefactionStateV (c * ε) x τ) (𝓝[>] 0) (𝓝 (rarefactionStateV 0 x τ)) := by
  simp_rw [rarefactionStateV_def]
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (τ / (x - c * ε)) - 1) 0 := by
    refine ContinuousAt.sub (Real.continuous_sqrt.continuousAt.comp ?_) continuousAt_const
    exact continuousAt_const.div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simpa using hx)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_contactEntryTau_eps_zero (vMid : ℝ) :
    Tendsto (contactEntryTau vMid) (𝓝[>] 0) (𝓝 0) := by
  rw [funext (contactEntryTau_def vMid)]
  have hcont : Continuous (fun ε : ℝ ↦ 2 * ε * (1 + vMid) ^ 2 / vMid) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_contactExitTau_eps_zero (vMid vPlus : ℝ) :
    Tendsto (contactExitTau vMid vPlus) (𝓝[>] 0) (𝓝 0) := by
  rw [funext (contactExitTau_def vMid vPlus)]
  have hcont : Continuous (fun ε : ℝ ↦ 2 * ε * vMid * ((1 + vPlus) / vPlus) ^ 2) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For every `0 ≤ vPlus ≤ vMid` and `0 < τ`, `leftContactCurve vMid vPlus ε τ` converges to the
unperturbed 2-contact ray `contactCurve2 0 vPlus τ` as `ε → 0⁺`. -/
theorem tendsto_leftContactCurve_eps_zero {vMid vPlus τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus ≤ vMid) (hτ : 0 < τ) :
    Tendsto (fun ε ↦ leftContactCurve vMid vPlus ε τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 vPlus τ)) := by
  rcases hv.eq_or_lt with rfl | hlt
  · have heq : (fun ε ↦ leftContactCurve vPlus vPlus ε τ) =
        fun ε ↦ contactCurve2 ((-1) * ε) vPlus τ :=
      funext fun ε ↦ by simp only [leftContactCurve_def, lt_irrefl, ↓reduceIte, neg_one_mul]
    rw [heq]; exact tendsto_contactCurve2_eps_zero (-1) vPlus τ
  · have hev1 : ∀ᶠ ε in 𝓝[>] 0, ¬ τ < contactEntryTau vMid ε :=
      ((tendsto_contactEntryTau_eps_zero vMid).eventually (Iio_mem_nhds hτ)).mono
        fun _ h ↦ not_lt.mpr h.le
    rcases hvPlus.eq_or_lt with rfl | hvp
    · have hev : (fun ε ↦ leftContactCurve vMid 0 ε τ) =ᶠ[𝓝[>] 0]
          fun ε ↦ contactPenetrationX vMid ε τ :=
        hev1.mono fun ε h1 ↦ by simp [leftContactCurve_def, hlt, h1]
      refine Tendsto.congr' hev.symm ?_
      simp_rw [contactPenetrationX_def, contactCurve2_def, zero_add, add_zero, div_one]
      have hcont : Continuous (fun ε : ℝ ↦
          ε + (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) ^ 2) :=
        continuous_id.add ((continuous_const.sub
          (Real.continuous_sqrt.comp (by fun_prop))).pow 2)
      simpa [Real.sq_sqrt hτ.le] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hev2 : ∀ᶠ ε in 𝓝[>] 0, contactExitTau vMid vPlus ε ≤ τ :=
        ((tendsto_contactExitTau_eps_zero vMid vPlus).eventually (Iio_mem_nhds hτ)).mono
          fun _ h ↦ h.le
      have hev : (fun ε ↦ leftContactCurve vMid vPlus ε τ) =ᶠ[𝓝[>] 0]
          fun ε ↦ contactCurve2 ((1 - 2 * vMid / vPlus) * ε) vPlus τ :=
        (hev1.and hev2).mono fun ε ⟨h1, h2⟩ ↦ by
          simp only [leftContactCurve_def, hlt, h1, hvp, h2, and_self, ↓reduceIte,
            contactAfterExitX_eq_contactCurve2 hvp]
          congr 1; ring
      exact (tendsto_contactCurve2_eps_zero (1 - 2 * vMid / vPlus) vPlus τ).congr' hev.symm

theorem tendsto_case3ShockEntryTau_eps_zero (vMinus vMid : ℝ) :
    Tendsto (case3ShockEntryTau vMinus vMid) (𝓝[>] 0) (𝓝 0) := by
  rw [funext (case3ShockEntryTau_def vMinus vMid)]
  have hcont : Continuous (fun ε : ℝ ↦
      2 * ε * (1 + vMid) ^ 2 * (1 + vMinus) / (vMid - vMinus)) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_case3ShockExitTau_eps_zero (vMinus vMid vPlus : ℝ) :
    Tendsto (case3ShockExitTau vMinus vMid vPlus) (𝓝[>] 0) (𝓝 0) := by
  rw [funext (case3ShockExitTau_def vMinus vMid vPlus)]
  have hcont : Continuous (fun ε : ℝ ↦
      2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2) := by
    fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For every `0 < vMinus < vMid`, `0 ≤ vPlus ≤ vMid`, and `0 < τ`, `case3ShockCurve` converges as
`ε → 0⁺` to `charCurve1 0 vMinus τ` when `vPlus < vMinus` and to `shockCurve1 0 vMinus vPlus τ`
when `vMinus ≤ vPlus`. -/
theorem tendsto_case3ShockCurve_eps_zero {vMinus vMid vPlus τ : ℝ}
    (hv : vMinus < vMid) (hvpm : vPlus ≤ vMid) (hτ : 0 < τ) :
    Tendsto (fun ε ↦ case3ShockCurve vMinus vMid vPlus ε τ) (𝓝[>] 0)
      (𝓝 (if vPlus < vMinus then charCurve1 0 vMinus τ else shockCurve1 0 vMinus vPlus τ)) := by
  rcases hvpm.eq_or_lt with rfl | hpm
  · simp only [not_lt.mpr hv.le, ↓reduceIte]
    have heq : (fun ε ↦ case3ShockCurve vMinus vPlus vPlus ε τ) =
        fun ε ↦ shockCurve1 ((-1) * ε) vMinus vPlus τ :=
      funext fun ε ↦ by simp only [case3ShockCurve_def, lt_irrefl, ↓reduceIte, neg_one_mul]
    rw [heq]; exact tendsto_shockCurve1_eps_zero (-1) vMinus vPlus τ
  · have hev1 : ∀ᶠ ε in 𝓝[>] 0, ¬ τ < case3ShockEntryTau vMinus vMid ε :=
      ((tendsto_case3ShockEntryTau_eps_zero vMinus vMid).eventually (Iio_mem_nhds hτ)).mono
        fun _ h ↦ not_lt.mpr h.le
    by_cases hmp : vMinus < vPlus
    · simp only [not_lt.mpr hmp.le, ↓reduceIte]
      have hev2 : ∀ᶠ ε in 𝓝[>] 0, case3ShockExitTau vMinus vMid vPlus ε ≤ τ :=
        ((tendsto_case3ShockExitTau_eps_zero vMinus vMid vPlus).eventually (Iio_mem_nhds hτ)).mono
          fun _ h ↦ h.le
      have hev : (fun ε ↦ case3ShockCurve vMinus vMid vPlus ε τ) =ᶠ[𝓝[>] 0]
          fun ε ↦ case3ShockAfterExitX vMinus vMid vPlus ε τ :=
        (hev1.and hev2).mono fun ε ⟨h1, h2⟩ ↦ by
          simp [case3ShockCurve_def, hpm, h1, hmp, h2]
      refine Tendsto.congr' hev.symm ?_
      simp_rw [case3ShockAfterExitX_def, case3ShockExitX_def, case3ShockExitTau_def,
        shockCurve1_def]
      have hcont : Continuous (fun ε : ℝ ↦
          ε + 2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2 /
              (1 + vPlus) ^ 2 +
            (τ - 2 * ε * (1 + vMinus) * (vMid - vMinus) * ((1 + vPlus) / (vPlus - vMinus)) ^ 2) /
              ((1 + vMinus) * (1 + vPlus))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hvp_le : vPlus ≤ vMinus := not_lt.mp hmp
      have htarget : (if vPlus < vMinus then charCurve1 0 vMinus τ
          else shockCurve1 0 vMinus vPlus τ) = charCurve1 0 vMinus τ := by
        rcases hvp_le.eq_or_lt with rfl | hlt
        · simp
        · simp [hlt]
      rw [htarget]
      have hev : (fun ε ↦ case3ShockCurve vMinus vMid vPlus ε τ) =ᶠ[𝓝[>] 0]
          fun ε ↦ case3ShockPenetrationX vMinus vMid ε τ :=
        hev1.mono fun ε h1 ↦ by simp [case3ShockCurve_def, hpm, h1, hmp]
      refine Tendsto.congr' hev.symm ?_
      simp_rw [case3ShockPenetrationX_def, charCurve1_def, zero_add]
      have hcont : Continuous (fun ε : ℝ ↦ ε + (1 / (1 + vMinus) ^ 2) *
          (Real.sqrt τ - Real.sqrt (2 * ε * (1 + vMinus) * (vMid - vMinus))) ^ 2) :=
        continuous_id.add (continuous_const.mul ((continuous_const.sub
          (Real.continuous_sqrt.comp (by fun_prop))).pow 2))
      simpa [Real.sq_sqrt hτ.le, inv_mul_eq_div] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end Papers.arxiv_2607_29029
