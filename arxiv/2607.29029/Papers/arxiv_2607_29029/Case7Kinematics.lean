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
public import Papers.arxiv_2607_29029.RarefactionKinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case 7 Delta-Shock Penetration Kinematics, Split-Delta RH Equations, and Radon Measures

This module formalizes the Case 7 (`vMinus = 0`, `0 ≤ vPlus < vMid`) kinematics, penetration
acceleration (`d²x_{δ₁}/dt² > 0`), split-delta Rankine–Hugoniot equations, unified spacetime
solution fields (`case7SolV`, `case7SolWReg`, `case7DeltaCurve`, `case7DeltaWeight`), compact
bounds, and locally finite signed Radon measures (`case7SolVMeasure`, `case7SolWMeasure`).

## Main declarations

* `Papers.arxiv_2607_29029.case7_alpha_at_tau1`,
  `Papers.arxiv_2607_29029.case7_alpha_at_tau2`: delta-shock weights at `t₁` and `t₂`.
* `Papers.arxiv_2607_29029.hasDerivAt_case7_penetration_speed`,
  `Papers.arxiv_2607_29029.case7_penetration_accel_pos`,
  `Papers.arxiv_2607_29029.not_case7_penetration_accel_pos_of_neg_sigma`: closed-form
  acceleration, positivity `d²x_{δ₁}/dt² > 0` under `0 ≤ σ t`, and negative-`σ` counterexample.
* `Papers.arxiv_2607_29029.case7_splitDelta_rh_pairing_eq`,
  `Papers.arxiv_2607_29029.case7_splitCurveDelta_flux_eq`,
  `Papers.arxiv_2607_29029.case7_splitDelta_rh_solve`: split-delta Rankine–Hugoniot equations
  forcing `α₋ = 0` and the exact formula for `α₊(t)`.
* `Papers.arxiv_2607_29029.case7SolV`, `Papers.arxiv_2607_29029.case7SolWReg`,
  `Papers.arxiv_2607_29029.case7DeltaCurve`, `Papers.arxiv_2607_29029.case7DeltaWeight`,
  `Papers.arxiv_2607_29029.case7SolVMeasure`, `Papers.arxiv_2607_29029.case7SolWMeasure`:
  unified solution fields and post-exit wave structure (Section 3, Eq. (51)).

## Source correspondence

* Case 7 delta-shock penetration kinematics, positive acceleration (Section 3, Eqs. (42), (44) and
  unnumbered acceleration display at `main.tex` line 1030), split-delta Rankine–Hugoniot
  equations, and post-exit solution (Section 3, Case 7, Eqs. (41)–(51), `main.tex` lines 988–1103).

## Formalization Notes

* Section 3, Case 7 (`main.tex` line 1030): asserts `d²x/dt² > 0` along the penetrating delta
  shock without explicitly stating `0 ≤ σ(t)`. `case7_penetration_accel_pos` makes `0 ≤ σ t`
  explicit, and `not_case7_penetration_accel_pos_of_neg_sigma` constructs a concrete negative-`σ`
  counterexample (`σ(t) ≡ -(1 / 100)`) strictly inside the Case 7 penetration region where
  `d²x/dt² < 0`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Topology ENNReal NNReal

/-! ### 1. Case 7 Interaction Coordinates, Speeds, and Penetration Acceleration -/

/-- Exact strength of the initial delta shock `δS` at the entry time `t_{*1}` in Case 7:
`α(t_{*1}) = 2 * ε * wMinus * (1 + vMid) * h(t_{*1})`. -/
theorem case7_alpha_at_tau1 (σ : ℝ → ℝ) (wMinus : ℝ) {vMid : ℝ} (hvMid : 0 < vMid) (ε t₁ : ℝ)
    (ht₁ : rescaledTime σ t₁ = contactEntryTau vMid ε) :
    dampingFactor σ t₁ * (wMinus * vMid / (1 + vMid)) * rescaledTime σ t₁ =
      2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₁ := by
  have h1m : 1 + vMid ≠ 0 := by linarith
  rw [ht₁, contactEntryTau_def]; field_simp [hvMid.ne', h1m]

/-- Exact value of the penetrating delta-shock strength at the exit time `t_{*2}` when
`0 < vPlus < vMid`:
`α₁(t_{*2}) = 2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * h(t_{*2})`. -/
theorem case7_alpha_at_tau2 (σ : ℝ → ℝ) (wMinus : ℝ) {vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) (t₂ : ℝ)
    (ht₂ : rescaledTime σ t₂ = contactExitTau vMid vPlus ε) :
    2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t₂ * Real.sqrt (rescaledTime σ t₂) -
        2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₂ =
      2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) *
        dampingFactor σ t₂ := by
  have ha : 0 ≤ 2 * ε * vMid := by positivity
  have hq : 0 ≤ (1 + vPlus) / vPlus := by positivity
  rw [ht₂, contactExitTau_def, Real.sqrt_mul ha, Real.sqrt_sq hq]
  have hsq : Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid) = 2 * ε * vMid :=
    Real.mul_self_sqrt ha
  calc
    2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t₂ *
        (Real.sqrt (2 * ε * vMid) * ((1 + vPlus) / vPlus)) -
        2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₂
      = 2 * wMinus * (Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid)) *
          ((1 + vPlus) / vPlus) * dampingFactor σ t₂ -
          2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₂ := by ring
    _ = 2 * wMinus * (2 * ε * vMid) * ((1 + vPlus) / vPlus) * dampingFactor σ t₂ -
          2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₂ := by rw [hsq]
    _ = 2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) *
          dampingFactor σ t₂ := by ring

/-- Existence and uniqueness of the physical exit time `t_{*2} > 0` in Case 7 when `0 < vPlus`
and `rescaledTime σ` diverges at `+∞`. -/
theorem existsUnique_case7_t2 {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Tendsto (rescaledTime σ) atTop atTop) {vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    ∃! t₂ : ℝ, 0 < t₂ ∧ rescaledTime σ t₂ = contactExitTau vMid vPlus ε :=
  existsUnique_pos_rescaledTime_eq hσ hΛ (by rw [contactExitTau_def]; positivity)

/-- Closed-form speed identity along `x = contactPenetrationX`:
`1 / ((1 + V_r) * h(t)) = (1 / h(t)) * √((x - ε) / Λ(t)) = (1 / h(t)) * (1 - √(2ε vMid / Λ(t)))`.
-/
theorem case7_penetration_speed_eq (σ : ℝ → ℝ) {vMid ε t : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < rescaledTime σ t) :
    let γ := contactPenetrationX vMid ε (rescaledTime σ t)
    let Vr := rarefactionStateV ε γ (rescaledTime σ t)
    1 / ((1 + Vr) * dampingFactor σ t) =
        (1 / dampingFactor σ t) * Real.sqrt ((γ - ε) / rescaledTime σ t) ∧
      Real.sqrt ((γ - ε) / rescaledTime σ t) =
        1 - Real.sqrt (2 * ε * vMid) / Real.sqrt (rescaledTime σ t) := by
  intro γ Vr
  set τ := rescaledTime σ t
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hsq_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) :=
    sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have hVr : Vr = Real.sqrt (2 * ε * vMid) / (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) :=
    rarefactionStateV_contactPenetrationX hvMid hε hτ
  have hsqrt : Real.sqrt ((γ - ε) / τ) =
      1 - Real.sqrt (2 * ε * vMid) / Real.sqrt τ := by
    dsimp only [γ]
    rw [contactPenetrationX_def, add_sub_cancel_left, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hs.le]
    field_simp [hsq_pos.ne']
  refine ⟨?_, hsqrt⟩
  rw [hsqrt, hVr]
  have hh := dampingFactor_ne_zero σ t
  field_simp [hs.ne', hsq_pos.ne', hh]; ring

/-- Closed-form derivative (`d²x_{δ₁}/dt²`) of the penetrating delta-shock propagation speed
`σ_{δ₁}(t) = 1 / ((1 + V_r(t)) * h(t))`. -/
theorem hasDerivAt_case7_penetration_speed {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid ε t : ℝ}
    (hvMid : 0 < vMid) (hε : 0 < ε) (hτ : 2 * ε * vMid < rescaledTime σ t) :
    let γ : ℝ → ℝ := fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s)
    let speed : ℝ → ℝ := fun s ↦
      1 / ((1 + rarefactionStateV ε (γ s) (rescaledTime σ s)) * dampingFactor σ s)
    HasDerivAt speed
      (σ t / dampingFactor σ t * Real.sqrt ((γ t - ε) / rescaledTime σ t) +
        (1 / (2 * dampingFactor σ t ^ 2)) *
          (Real.sqrt (2 * ε * vMid) / rescaledTime σ t ^ ((3 : ℝ) / 2))) t := by
  intro γ speed
  let a := Real.sqrt (2 * ε * vMid)
  let F : ℝ → ℝ := fun s ↦
    (dampingFactor σ s)⁻¹ * (1 - a * (Real.sqrt (rescaledTime σ s))⁻¹)
  have hev_τ : ∀ᶠ s in 𝓝 t, 2 * ε * vMid < rescaledTime σ s :=
    (continuous_rescaledTime hσ).continuousAt.eventually (Ioi_mem_nhds hτ)
  have hev_eq : speed =ᶠ[𝓝 t] F := hev_τ.mono fun s hs ↦ by
    obtain ⟨h1, h2⟩ := case7_penetration_speed_eq σ hvMid hε hs
    dsimp only [speed, γ, F, a]
    rw [h1, h2, one_div, sub_eq_add_neg, div_eq_mul_inv]
    ring
  have hτ_pos : 0 < rescaledTime σ t := lt_trans (by positivity) hτ
  have hsq_pos : 0 < Real.sqrt (rescaledTime σ t) := Real.sqrt_pos.mpr hτ_pos
  have hh_pos : 0 < dampingFactor σ t := dampingFactor_pos σ t
  have hh_ne : dampingFactor σ t ≠ 0 := hh_pos.ne'
  have hd_hinv := hasDerivAt_inv_dampingFactor hσ t
  have hd_sq : HasDerivAt (fun s ↦ Real.sqrt (rescaledTime σ s))
      ((1 / dampingFactor σ t) / (2 * Real.sqrt (rescaledTime σ t))) t := by
    have hd1 := (Real.hasDerivAt_sqrt hτ_pos.ne').comp t (hasDerivAt_rescaledTime hσ t)
    exact hd1.congr_deriv (by rw [inv_eq_one_div]; ring)
  have hd_sqinv : HasDerivAt (fun s ↦ (Real.sqrt (rescaledTime σ s))⁻¹)
      (-((1 / dampingFactor σ t) / (2 * Real.sqrt (rescaledTime σ t))) /
        Real.sqrt (rescaledTime σ t) ^ 2) t := hd_sq.fun_inv hsq_pos.ne'
  have hd_fac : HasDerivAt (fun s ↦ 1 - a * (Real.sqrt (rescaledTime σ s))⁻¹)
      (0 - a * (-((1 / dampingFactor σ t) / (2 * Real.sqrt (rescaledTime σ t))) /
        Real.sqrt (rescaledTime σ t) ^ 2)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hd_sqinv.const_mul a)
  have hd_F := hd_hinv.mul hd_fac
  refine (hd_F.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hsqrt_t : Real.sqrt ((γ t - ε) / rescaledTime σ t) =
      1 - a / Real.sqrt (rescaledTime σ t) := (case7_penetration_speed_eq σ hvMid hε hτ).2
  have hsq2 : Real.sqrt (rescaledTime σ t) ^ 2 = rescaledTime σ t := Real.sq_sqrt hτ_pos.le
  have hrpow : rescaledTime σ t ^ ((3 : ℝ) / 2) =
      rescaledTime σ t * Real.sqrt (rescaledTime σ t) := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hτ_pos, Real.rpow_one]
  rw [hsqrt_t, hrpow]
  field_simp [hh_ne, hsq_pos.ne', hτ_pos.ne']
  rw [hsq2]; ring

/-- Strict positivity `d²x_{δ₁}/dt² > 0` whenever `0 ≤ σ t`, showing that the penetrating delta
shock accelerates across `R₁^(~)`. -/
theorem case7_penetration_accel_pos {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid ε t : ℝ}
    (hvMid : 0 < vMid) (hε : 0 < ε) (hτ : 2 * ε * vMid < rescaledTime σ t) (hσt : 0 ≤ σ t) :
    0 < deriv (fun s ↦ 1 / ((1 + rarefactionStateV ε (contactPenetrationX vMid ε
      (rescaledTime σ s)) (rescaledTime σ s)) * dampingFactor σ s)) t := by
  rw [(hasDerivAt_case7_penetration_speed hσ hvMid hε hτ).deriv]
  have hτ_pos : 0 < rescaledTime σ t := lt_trans (by positivity) hτ
  have hh_pos : 0 < dampingFactor σ t := dampingFactor_pos σ t
  have h1 : 0 ≤ σ t / dampingFactor σ t *
      Real.sqrt ((contactPenetrationX vMid ε (rescaledTime σ t) - ε) / rescaledTime σ t) :=
    mul_nonneg (div_nonneg hσt hh_pos.le) (Real.sqrt_nonneg _)
  have h2 : 0 < (1 / (2 * dampingFactor σ t ^ 2)) *
      (Real.sqrt (2 * ε * vMid) / rescaledTime σ t ^ ((3 : ℝ) / 2)) :=
    mul_pos (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos hh_pos)))
      (div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hτ_pos _))
  linarith

/-! ### 2. Split-Delta Rankine–Hugoniot Equations -/

/-- Exact algebraic identities simplifying the Case 7 split-delta Rankine–Hugoniot coefficients:
`1 / (1 + V_r) = 1 - √(2ε vMid / Λ(t))` and `1 - 1 / (1 + V_r) = √(2ε vMid / Λ(t))`. -/
theorem case7_rh_factor_eq {vMid ε τ : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (hτ : 2 * ε * vMid < τ) :
    let Vr := rarefactionStateV ε (contactPenetrationX vMid ε τ) τ
    1 / (1 + Vr) = 1 - Real.sqrt (2 * ε * vMid / τ) ∧
      1 - 1 / (1 + Vr) = Real.sqrt (2 * ε * vMid / τ) := by
  intro Vr
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hsq_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  have hs : 0 < Real.sqrt τ - Real.sqrt (2 * ε * vMid) :=
    sqrt_sub_sqrt_contact_pos hvMid hε hτ
  have hVr : Vr = Real.sqrt (2 * ε * vMid) / (Real.sqrt τ - Real.sqrt (2 * ε * vMid)) :=
    rarefactionStateV_contactPenetrationX hvMid hε hτ
  have h1 : 1 / (1 + Vr) = 1 - Real.sqrt (2 * ε * vMid / τ) := by
    rw [hVr, Real.sqrt_div (by positivity)]
    field_simp [hs.ne', hsq_pos.ne']; ring
  exact ⟨h1, by linarith⟩

/-- Exact split-delta Rankine–Hugoniot pairing decomposition along
`γ(s) = contactPenetrationX vMid ε (rescaledTime σ s)` for `2ε vMid < Λ(t)`:
pairing `(αMinus D⁻, αPlus D⁺)` against a test function `ψ` using `G₀ = 1 / h(t)` and
`G₁ = 1 / (h(t) * (1 + V_r(t)))` isolates the bulk jump residual across `(0, h wMinus)` and
`(h V_r, h (wMid / vMid * V_r))` plus the singular `δ` and `δ'` residuals. -/
theorem case7_splitDelta_rh_pairing_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    {wMinus vMid wMid ε : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    {αMinus αPlus αMinus' αPlus' : ℝ → ℝ} {t : ℝ}
    (hτ : 2 * ε * vMid < rescaledTime σ t)
    (hαM : HasDerivAt αMinus (αMinus' t) t) (hαP : HasDerivAt αPlus (αPlus' t) t)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    let γ : ℝ → ℝ := fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s)
    let Vr := rarefactionStateV ε (γ t) (rescaledTime σ t)
    let Wr := (wMid / vMid) * Vr
    let γ' := 1 / ((1 + Vr) * dampingFactor σ t)
    HasDerivAt (fun s ↦ (αMinus s + αPlus s) * ψ (γ s, s))
      ((αMinus t + αPlus t) * (partialT ψ (γ t) t - σ t * ψ (γ t, t)) +
        (αMinus t / (dampingFactor σ t * (1 + 0)) +
          αPlus t / (dampingFactor σ t * (1 + Vr))) * partialX ψ (γ t) t -
        ((langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * Vr)
            (dampingFactor σ t * Wr) -
          langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus)) -
          γ' * (dampingFactor σ t * Wr - dampingFactor σ t * wMinus)) * ψ (γ t, t) +
        (-wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t) + αMinus' t + αPlus' t +
          σ t * (αMinus t + αPlus t)) * ψ (γ t, t) -
        ((αMinus t / dampingFactor σ t) * Real.sqrt (2 * ε * vMid / rescaledTime σ t)) *
          partialX ψ (γ t) t) t := by
  intro γ Vr Wr γ'
  have hh_ne := dampingFactor_ne_zero σ t
  have hVr_pos : 0 < Vr := rarefactionStateV_contactPenetrationX_pos hvMid hε hτ
  have h1V : 1 + Vr ≠ 0 := by linarith
  obtain ⟨_, hdiff⟩ := case7_rh_factor_eq hvMid hε hτ
  change 1 - 1 / (1 + Vr) = Real.sqrt (2 * ε * vMid / rescaledTime σ t) at hdiff
  have hd_γ := hasDerivAt_contactPenetrationX_rescaledTime hσ hvMid hε hτ
  have hd_sum := (hαM.add hαP).mul (hasDerivAt_comp_curve hψ hd_γ)
  refine hd_sum.congr_deriv ?_
  have hfluxL : langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus) = wMinus := by
    simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMinus
  rw [langmuirFluxW_mul_eq hh_ne Vr Wr, hfluxL, auxFluxW_def, ← hdiff]
  change (αMinus' t + αPlus' t) * ψ (γ t, t) +
      (αMinus t + αPlus t) * (partialT ψ (γ t) t + γ' * partialX ψ (γ t) t) = _
  dsimp only [γ']
  field_simp [h1V, hh_ne]; ring

/-- Connection to `splitCurveDelta` in `M_Γ`: evaluating `m(G · D)` on the Case 7 penetration
flux multiplier `(G₀ = 1/h, G₁ = 1/((1 + V_r) h))` along `Υ` yields the `δ'` curve weight
`αMinus / h + αPlus / ((1 + V_r) h)`. -/
theorem case7_splitCurveDelta_flux_eq (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus)
    (G : SplitContinuousSpace (curvePartition Υ))
    {σ : ℝ → ℝ} {Vr : ℝ → ℝ}
    (hG₀ : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      G 0 ⟨(Υ t, t), mem_closure_curvePartition_zero Υ hΥ ht⟩ = 1 / dampingFactor σ t)
    (hG₁ : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      G 1 ⟨(Υ t, t), mem_closure_curvePartition_one Υ hΥ ht⟩ =
        1 / ((1 + Vr t) * dampingFactor σ t))
    (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    splitSum (curvePartition_subset_closedUpperHalfPlane Υ)
        (splitMul G (splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus)) f =
      ∫ t in Ici (0 : ℝ),
        (αMinus t / dampingFactor σ t + αPlus t / ((1 + Vr t) * dampingFactor σ t)) *
          extendClosedHalfPlane f (Υ t, t) := by
  rw [splitSum_splitMul_splitCurveDelta, radonOfSpacetimeCurve_apply]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  rw [splitMulCurveWeight_of_nonneg Υ hΥ αMinus αPlus G ht, hG₀ t ht, hG₁ t ht]
  ring

/-- Solution of the Case 7 split-delta Rankine–Hugoniot equations on any closed interval `[t₁, T]`
with `t₁ < T`: vanishing of the `δ'` coefficient forces `αMinus = 0`, and vanishing of the `δ`
coefficient gives the penetration weight
`αPlus t = 2 wMinus √(2ε vMid) h(t) √(Λ(t)) - 2ε wMinus (1 + vMid) h(t)`. -/
theorem case7_splitDelta_rh_solve {σ : ℝ → ℝ} (hσ : Continuous σ)
    {wMinus vMid ε t₁ T : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε) (_ht₁ : 0 < t₁)
    (hT : t₁ < T) (hτ₁ : rescaledTime σ t₁ = contactEntryTau vMid ε)
    {αMinus αPlus αMinus' αPlus' : ℝ → ℝ}
    (hcontM : ContinuousOn αMinus (Icc t₁ T)) (hcontP : ContinuousOn αPlus (Icc t₁ T))
    (hderiv : ∀ t : ℝ, t ∈ Ioo t₁ T →
      HasDerivAt αMinus (αMinus' t) t ∧ HasDerivAt αPlus (αPlus' t) t)
    (hinit : αMinus t₁ + αPlus t₁ = 2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₁)
    (hcoeff₁ : ∀ t : ℝ, t ∈ Ioo t₁ T →
      -wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t) + αMinus' t + αPlus' t +
        σ t * (αMinus t + αPlus t) = 0)
    (hcoeff₂ : ∀ t : ℝ, t ∈ Ioo t₁ T →
      (αMinus t / dampingFactor σ t) * Real.sqrt (2 * ε * vMid / rescaledTime σ t) = 0) :
    (∀ t ∈ Icc t₁ T, αMinus t = 0) ∧
      (∀ t ∈ Ioo t₁ T,
        HasDerivAt (fun s ↦ αPlus s / dampingFactor σ s)
          (wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t) / dampingFactor σ t) t) ∧
      (∀ t ∈ Icc t₁ T,
        αPlus t = 2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t *
            Real.sqrt (rescaledTime σ t) -
          2 * ε * wMinus * (1 + vMid) * dampingFactor σ t) := by
  have hτ_pos_t1 : 0 < rescaledTime σ t₁ := by rw [hτ₁]; exact contactEntryTau_pos hvMid hε
  have hM_open : ∀ t ∈ Ioo t₁ T, αMinus t = 0 := fun t ht ↦ by
    have hτ_pos : 0 < rescaledTime σ t :=
      hτ_pos_t1.trans ((strictMono_rescaledTime hσ) ht.1)
    have hfac : Real.sqrt (2 * ε * vMid / rescaledTime σ t) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h0 := (mul_eq_zero.mp (hcoeff₂ t ht)).resolve_right hfac
    exact (div_eq_zero_iff.mp h0).resolve_right (dampingFactor_ne_zero σ t)
  have hM_closed : ∀ t ∈ Icc t₁ T, αMinus t = 0 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hgt
    · have htend : Tendsto αMinus (𝓝[Ioo t₁ T] t₁) (𝓝 (αMinus t₁)) :=
        (hcontM t₁ ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      have : NeBot (𝓝[Ioo t₁ T] t₁) := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hT]; infer_instance
      have hev : αMinus =ᶠ[𝓝[Ioo t₁ T] t₁] fun _ ↦ 0 :=
        eventually_nhdsWithin_of_forall hM_open
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
    · rcases ht.2.eq_or_lt with h_eq | hlt
      · rw [h_eq]
        have htend : Tendsto αMinus (𝓝[Ioo t₁ T] T) (𝓝 (αMinus T)) :=
          (hcontM T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
        have : NeBot (𝓝[Ioo t₁ T] T) := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hT]; infer_instance
        have hev : αMinus =ᶠ[𝓝[Ioo t₁ T] T] fun _ ↦ 0 :=
          eventually_nhdsWithin_of_forall hM_open
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
      · exact hM_open t ⟨hgt, hlt⟩
  have hM'_open : ∀ t ∈ Ioo t₁ T, αMinus' t = 0 := fun t ht ↦ by
    have hev : αMinus =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hM_open
    exact (hderiv t ht).1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hP_deriv : ∀ t ∈ Ioo t₁ T,
      HasDerivAt (fun s ↦ αPlus s / dampingFactor σ s)
        (wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t) / dampingFactor σ t) t :=
    fun t ht ↦ by
      have hh_ne := dampingFactor_ne_zero σ t
      have hd := (hderiv t ht).2.div (hasDerivAt_dampingFactor hσ t) hh_ne
      refine hd.congr_deriv ?_
      have hc1 := hcoeff₁ t ht
      rw [hM_open t ht, hM'_open t ht] at hc1
      have hα' : αPlus' t + σ t * αPlus t =
          wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t) := by linarith
      have hquot : (αPlus' t * dampingFactor σ t -
          αPlus t * (-σ t * dampingFactor σ t)) / dampingFactor σ t ^ 2 =
          (αPlus' t + σ t * αPlus t) / dampingFactor σ t := by
        field_simp; ring
      rw [hquot, hα']
  have hP_eq : ∀ t ∈ Icc t₁ T,
      αPlus t = 2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t *
          Real.sqrt (rescaledTime σ t) -
        2 * ε * wMinus * (1 + vMid) * dampingFactor σ t := fun t ht ↦ by
    let F : ℝ → ℝ := fun s ↦
      αPlus s / dampingFactor σ s -
        2 * wMinus * Real.sqrt (2 * ε * vMid) * Real.sqrt (rescaledTime σ s)
    have hF_cont : ContinuousOn F (Icc t₁ t) :=
      ((hcontP.mono (Icc_subset_Icc_right ht.2)).div
        (continuous_dampingFactor hσ).continuousOn (fun s _ ↦ dampingFactor_ne_zero σ s)).sub
        (continuousOn_const.mul ((continuous_rescaledTime hσ).sqrt).continuousOn)
    have hF_deriv : ∀ s ∈ Ioo t₁ t, HasDerivAt F 0 s := fun s hs ↦ by
      have hs_mem : s ∈ Ioo t₁ T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hτ_pos : 0 < rescaledTime σ s :=
        hτ_pos_t1.trans ((strictMono_rescaledTime hσ) hs.1)
      have hsq_pos : 0 < Real.sqrt (rescaledTime σ s) := Real.sqrt_pos.mpr hτ_pos
      have hh_ne := dampingFactor_ne_zero σ s
      have hd_sq : HasDerivAt (fun u ↦ Real.sqrt (rescaledTime σ u))
          ((1 / dampingFactor σ s) / (2 * Real.sqrt (rescaledTime σ s))) s := by
        exact ((Real.hasDerivAt_sqrt hτ_pos.ne').comp s
          (hasDerivAt_rescaledTime hσ s)).congr_deriv (by rw [inv_eq_one_div]; ring)
      refine ((hP_deriv s hs_mem).sub (hd_sq.const_mul _)).congr_deriv ?_
      rw [Real.sqrt_div (by positivity)]
      field_simp [hh_ne, hsq_pos.ne']; ring
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hconst
    have hFt1 : F t₁ = -2 * ε * wMinus * (1 + vMid) := by
      have hαP_t1 : αPlus t₁ = 2 * ε * wMinus * (1 + vMid) * dampingFactor σ t₁ := by
        linarith [hM_closed t₁ ⟨le_rfl, hT.le⟩]
      have hsqrt_prod : Real.sqrt (2 * ε * vMid) * Real.sqrt (rescaledTime σ t₁) =
          2 * ε * (1 + vMid) := by
        have ha : 0 ≤ 2 * ε * vMid := by positivity
        have hsq1 : Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid) = 2 * ε * vMid :=
          Real.mul_self_sqrt ha
        rw [hτ₁, contactEntryTau_def, show 2 * ε * (1 + vMid) ^ 2 / vMid =
            (2 * ε * vMid) * ((1 + vMid) / vMid) ^ 2 by field_simp [hvMid.ne'],
          Real.sqrt_mul ha, Real.sqrt_sq (by positivity)]
        calc Real.sqrt (2 * ε * vMid) * (Real.sqrt (2 * ε * vMid) * ((1 + vMid) / vMid))
            = (Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid)) * ((1 + vMid) / vMid) := by
              ring
          _ = (2 * ε * vMid) * ((1 + vMid) / vMid) := by rw [hsq1]
          _ = 2 * ε * (1 + vMid) := by field_simp [hvMid.ne']
      dsimp only [F]
      rw [hαP_t1, mul_div_cancel_right₀ _ (dampingFactor_ne_zero σ t₁)]
      linear_combination -2 * wMinus * hsqrt_prod
    have hFt : αPlus t / dampingFactor σ t =
        2 * wMinus * Real.sqrt (2 * ε * vMid) * Real.sqrt (rescaledTime σ t) -
          2 * ε * wMinus * (1 + vMid) := by
      dsimp only [F] at hconst hFt1; linarith
    rw [div_eq_iff (dampingFactor_ne_zero σ t)] at hFt
    rw [hFt]; ring
  exact ⟨hM_closed, hP_deriv, hP_eq⟩

/-! ### 3. Unified Case 7 Curves, Solution Fields, Bounds, and Radon Measures -/

/-- Left delta-shock curve `c₀(τ)` in Regime D2 (`0 ≤ vPlus < vMid`), matching `leftContactCurve`
across pre-entry, square-root penetration, and post-exit. -/
noncomputable def case7Curve0 (vMid vPlus ε τ : ℝ) : ℝ :=
  leftContactCurve vMid vPlus ε τ

/-- Collapsed 1-rarefaction tail curve `c₁(τ) = max c₀(τ) (ε + τ / (1 + vMid)^2)` in Regime D2.
-/
noncomputable def case7Curve1 (vMid vPlus ε τ : ℝ) : ℝ :=
  max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vMid τ)

/-- Collapsed 1-rarefaction front curve `c₂(τ) = max c₀(τ) (ε + τ / (1 + vPlus)^2)` in Regime D2.
-/
noncomputable def case7Curve2 (vMid vPlus ε τ : ℝ) : ℝ :=
  max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vPlus τ)

/-- Right 2-contact discontinuity curve `c₃(τ) = ε + τ / (1 + vPlus)` in Regime D2. -/
noncomputable def case7Curve3 (vPlus ε τ : ℝ) : ℝ :=
  contactCurve2 ε vPlus τ

theorem case7Curve0_def (vMid vPlus ε τ : ℝ) :
    case7Curve0 vMid vPlus ε τ = leftContactCurve vMid vPlus ε τ := by
  unfold case7Curve0; rfl

theorem case7Curve1_def (vMid vPlus ε τ : ℝ) :
    case7Curve1 vMid vPlus ε τ = max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vMid τ) := by
  unfold case7Curve1; rfl

theorem case7Curve2_def (vMid vPlus ε τ : ℝ) :
    case7Curve2 vMid vPlus ε τ = max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vPlus τ) := by
  unfold case7Curve2; rfl

theorem case7Curve3_def (vPlus ε τ : ℝ) :
    case7Curve3 vPlus ε τ = contactCurve2 ε vPlus τ := by
  unfold case7Curve3; rfl

theorem continuous_case7Curve0 {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (_hv : vPlus < vMid)
    (hε : 0 < ε) : Continuous (case7Curve0 vMid vPlus ε) := by
  rw [show case7Curve0 vMid vPlus ε = leftContactCurve vMid vPlus ε from
    funext fun τ ↦ case7Curve0_def vMid vPlus ε τ]
  exact continuous_leftContactCurve hvPlus hε

theorem continuous_case7Curve1 {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (_hv : vPlus < vMid)
    (hε : 0 < ε) : Continuous (case7Curve1 vMid vPlus ε) := by
  rw [show case7Curve1 vMid vPlus ε =
      fun τ ↦ max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vMid τ) from
    funext fun τ ↦ case7Curve1_def vMid vPlus ε τ]
  have hc1 : Continuous (charCurve1 ε vMid) := by
    rw [show charCurve1 ε vMid = fun τ ↦ ε + τ / (1 + vMid) ^ 2 from
      funext fun τ ↦ charCurve1_def ε vMid τ]
    exact continuous_const.add (continuous_id.div_const _)
  exact (continuous_leftContactCurve hvPlus hε).max hc1

theorem continuous_case7Curve2 {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (_hv : vPlus < vMid)
    (hε : 0 < ε) : Continuous (case7Curve2 vMid vPlus ε) := by
  rw [show case7Curve2 vMid vPlus ε =
      fun τ ↦ max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vPlus τ) from
    funext fun τ ↦ case7Curve2_def vMid vPlus ε τ]
  have hc2 : Continuous (charCurve1 ε vPlus) := by
    rw [show charCurve1 ε vPlus = fun τ ↦ ε + τ / (1 + vPlus) ^ 2 from
      funext fun τ ↦ charCurve1_def ε vPlus τ]
    exact continuous_const.add (continuous_id.div_const _)
  exact (continuous_leftContactCurve hvPlus hε).max hc2

theorem continuous_case7Curve3 (vPlus ε : ℝ) : Continuous (case7Curve3 vPlus ε) := by
  rw [show case7Curve3 vPlus ε = fun τ ↦ ε + τ / (1 + vPlus) from
    funext fun τ ↦ by rw [case7Curve3_def, contactCurve2_def]]
  exact continuous_const.add (continuous_id.div_const _)

/-- Global monotonicity `c₀ ≤ c₁ ≤ c₂ ≤ c₃` of the four Case 7 wave curves for all
`0 ≤ vPlus < vMid`, `0 < ε`, and `0 ≤ τ`. -/
theorem case7Curves_mono {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ : 0 ≤ τ) :
    case7Curve0 vMid vPlus ε τ ≤ case7Curve1 vMid vPlus ε τ ∧
      case7Curve1 vMid vPlus ε τ ≤ case7Curve2 vMid vPlus ε τ ∧
      case7Curve2 vMid vPlus ε τ ≤ case7Curve3 vPlus ε τ := by
  rw [case7Curve0_def, case7Curve1_def, case7Curve2_def, case7Curve3_def]
  have h12 : charCurve1 ε vMid τ ≤ charCurve1 ε vPlus τ := by
    rw [charCurve1_def, charCurve1_def, add_le_add_iff_left]
    exact div_le_div_of_nonneg_left hτ (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hc0_3 : leftContactCurve vMid vPlus ε τ < contactCurve2 ε vPlus τ :=
    leftContactCurve_lt_contactCurve2 hvPlus hv.le hε hτ
  have hc2_3 : charCurve1 ε vPlus τ ≤ contactCurve2 ε vPlus τ := by
    rw [charCurve1_def, contactCurve2_def, add_le_add_iff_left, sq]
    exact div_le_div_of_nonneg_left hτ (by linarith) (by nlinarith)
  exact ⟨le_max_left _ _, max_le (le_max_left _ _) (h12.trans (le_max_right _ _)),
    max_le hc0_3.le hc2_3⟩

theorem eps_le_case7Curve1 {vMid vPlus ε τ : ℝ} (hτ : 0 ≤ τ) :
    ε ≤ case7Curve1 vMid vPlus ε τ := by
  rw [case7Curve1_def]
  have h1 : ε ≤ charCurve1 ε vMid τ := by
    rw [charCurve1_def]; linarith [div_nonneg hτ (sq_nonneg (1 + vMid))]
  exact h1.trans (le_max_right _ _)

theorem case7Curve0_preEntry {vMid vPlus ε τ : ℝ} (hv : vPlus < vMid)
    (hτ : τ < contactEntryTau vMid ε) :
    case7Curve0 vMid vPlus ε τ = contactCurve2 (-ε) vMid τ := by
  simp only [case7Curve0_def, leftContactCurve_def, hv, hτ, ↓reduceIte]

theorem case7Curve1_preEntry {vMid vPlus ε τ : ℝ} (hvMid : 0 < vMid) (hv : vPlus < vMid)
    (hτ : τ < contactEntryTau vMid ε) :
    case7Curve1 vMid vPlus ε τ = charCurve1 ε vMid τ := by
  rw [case7Curve1_def, show leftContactCurve vMid vPlus ε τ = contactCurve2 (-ε) vMid τ from by
    rw [← case7Curve0_def, case7Curve0_preEntry hv hτ]]
  have hdiff : contactCurve2 (-ε) vMid τ < charCurve1 ε vMid τ := by
    rw [contactCurve2_def, charCurve1_def]
    rw [contactEntryTau_def] at hτ
    have h1m : 0 < 1 + vMid := by linarith
    have hle : τ * vMid < 2 * ε * (1 + vMid) ^ 2 := (lt_div_iff₀ hvMid).mp hτ
    have hsub : (ε + τ / (1 + vMid) ^ 2) - (-ε + τ / (1 + vMid)) =
        (2 * ε * (1 + vMid) ^ 2 - τ * vMid) / (1 + vMid) ^ 2 := by
      field_simp [h1m.ne']; ring
    linarith [div_pos (by linarith : 0 < 2 * ε * (1 + vMid) ^ 2 - τ * vMid) (sq_pos_of_pos h1m)]
  exact max_eq_right hdiff.le

theorem case7Curve2_preEntry {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ) (hτ : τ < contactEntryTau vMid ε) :
    case7Curve2 vMid vPlus ε τ = charCurve1 ε vPlus τ := by
  have h01 := (case7Curves_mono hvPlus hv hε hτ0).2.1
  have h1 := case7Curve1_preEntry (hvPlus.trans_lt hv) hv hτ
  have hc1 : charCurve1 ε vMid τ ≤ charCurve1 ε vPlus τ := by
    rw [charCurve1_def, charCurve1_def, add_le_add_iff_left]
    exact div_le_div_of_nonneg_left hτ0 (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hc0 : leftContactCurve vMid vPlus ε τ ≤ charCurve1 ε vPlus τ := by
    rw [← case7Curve0_def]; exact ((case7Curves_mono hvPlus hv hε hτ0).1.trans_eq h1).trans hc1
  rw [case7Curve2_def]; exact max_eq_right hc0

theorem case7Curve0_penetration {vMid vPlus ε τ : ℝ} (hv : vPlus < vMid)
    (hτ₁ : contactEntryTau vMid ε ≤ τ)
    (hτ₂ : ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ)) :
    case7Curve0 vMid vPlus ε τ = contactPenetrationX vMid ε τ := by
  simp only [case7Curve0_def, leftContactCurve_def, hv, not_lt.mpr hτ₁, hτ₂, ↓reduceIte]

theorem case7Curve1_penetration {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ₁ : contactEntryTau vMid ε ≤ τ)
    (hτ₂ : ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ)) :
    case7Curve1 vMid vPlus ε τ = contactPenetrationX vMid ε τ := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  rw [case7Curve1_def, show leftContactCurve vMid vPlus ε τ = contactPenetrationX vMid ε τ from by
    rw [← case7Curve0_def, case7Curve0_penetration hv hτ₁ hτ₂]]
  rcases hτ₁.eq_or_lt with rfl | hgt
  · rw [charCurve1_contactEntryTau hvMid ε, contactPenetrationX_entry hvMid hε, max_self]
  · exact max_eq_left (charCurve1_lt_contactPenetrationX hvMid hε hgt).le

theorem case7Curve2_penetration {vMid vPlus ε τ : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ₁ : contactEntryTau vMid ε ≤ τ)
    (hτ₂ : ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ)) :
    case7Curve2 vMid vPlus ε τ = charCurve1 ε vPlus τ := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hτ_gt : 2 * ε * vMid < τ := (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans_le hτ₁
  rw [case7Curve2_def, show leftContactCurve vMid vPlus ε τ = contactPenetrationX vMid ε τ from by
    rw [← case7Curve0_def, case7Curve0_penetration hv hτ₁ hτ₂]]
  rcases hvPlus.eq_or_lt with rfl | hvp
  · have heq : charCurve1 ε 0 τ = contactCurve2 ε 0 τ := by
      rw [charCurve1_def, contactCurve2_def]; ring
    rw [heq]
    exact max_eq_right (contactPenetrationX_lt_contactCurve2_zero hvMid hε hτ_gt).le
  · have hlt2 : τ < contactExitTau vMid vPlus ε := by
      by_contra hge; exact hτ₂ ⟨hvp, not_lt.mp hge⟩
    exact max_eq_right (contactPenetrationX_lt_charCurve1_front hvMid hvp hε hτ_gt hlt2).le

theorem case7Curve0_postExit {vMid vPlus ε τ : ℝ} (hvPlus : 0 < vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ₂ : contactExitTau vMid vPlus ε ≤ τ) :
    case7Curve0 vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
  have hτ₁ : contactEntryTau vMid ε < τ :=
    (contactEntryTau_lt_contactExitTau hvPlus hv hε).trans_le hτ₂
  simp only [case7Curve0_def, leftContactCurve_def, hv, not_lt.mpr hτ₁.le, hvPlus, hτ₂,
    and_self, ↓reduceIte]

theorem case7Curve1_postExit {vMid vPlus ε τ : ℝ} (hvPlus : 0 < vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ₂ : contactExitTau vMid vPlus ε ≤ τ) :
    case7Curve1 vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
  have hvMid : 0 < vMid := hvPlus.trans hv
  have hexit_pos : 0 < contactExitTau vMid vPlus ε := by
    rw [contactExitTau_def]; positivity
  rw [case7Curve1_def, show leftContactCurve vMid vPlus ε τ =
      contactAfterExitX vMid vPlus ε τ from by
    rw [← case7Curve0_def, case7Curve0_postExit hvPlus hv hε hτ₂]]
  rcases hτ₂.eq_or_lt with rfl | hgt
  · have h12 : charCurve1 ε vMid (contactExitTau vMid vPlus ε) <
        charCurve1 ε vPlus (contactExitTau vMid vPlus ε) :=
      charCurve1_lt_charCurve1 (by linarith) hv hexit_pos
    rw [contactAfterExitX_def, sub_self, zero_div, add_zero,
      ← charCurve1_contactExitTau (vMid := vMid) hvPlus ε]
    exact max_eq_left h12.le
  · have h12 : charCurve1 ε vMid τ < charCurve1 ε vPlus τ :=
      charCurve1_lt_charCurve1 (by linarith) hv (hexit_pos.trans hgt)
    exact max_eq_left (h12.trans (charCurve1_lt_contactAfterExitX hvPlus hgt)).le

theorem case7Curve2_postExit {vMid vPlus ε τ : ℝ} (hvPlus : 0 < vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (hτ₂ : contactExitTau vMid vPlus ε ≤ τ) :
    case7Curve2 vMid vPlus ε τ = contactAfterExitX vMid vPlus ε τ := by
  rw [case7Curve2_def, show leftContactCurve vMid vPlus ε τ =
      contactAfterExitX vMid vPlus ε τ from by
    rw [← case7Curve0_def, case7Curve0_postExit hvPlus hv hε hτ₂]]
  rcases hτ₂.eq_or_lt with rfl | hgt
  · rw [charCurve1_contactExitTau hvPlus ε, contactAfterExitX_def, sub_self, zero_div, add_zero,
      max_self]
  · exact max_eq_left (charCurve1_lt_contactAfterExitX hvPlus hgt).le

/-- Counterexample showing that `0 ≤ σ t` is genuinely needed in `case7_penetration_accel_pos`
(`main.tex` line 1030): for the smooth constant negative rate `σ(t) ≡ -(1 / 100)`, `vMid = 1`,
`vPlus = 1 / 4`, `ε = 1 / 2`, and `t = 100 * Real.log (5 / 4)`, the trajectory lies strictly
inside the physical Case 7 penetration region (`contactEntryTau vMid ε = 4 < rescaledTime σ t = 20
< 25 = contactExitTau vMid vPlus ε`, `case7Curve0 = contactPenetrationX`, and
`vPlus < V_r < vMid`), yet the penetrating delta shock decelerates (`d²x_{δ₁}/dt² < 0`). -/
theorem not_case7_penetration_accel_pos_of_neg_sigma :
    let σ : ℝ → ℝ := fun _ ↦ -(1 / 100 : ℝ)
    let vMid : ℝ := 1
    let vPlus : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let t : ℝ := 100 * Real.log (5 / 4)
    Continuous σ ∧ 0 < vPlus ∧ vPlus < vMid ∧ 0 < ε ∧ 0 < t ∧
      contactEntryTau vMid ε < rescaledTime σ t ∧
      rescaledTime σ t < contactExitTau vMid vPlus ε ∧
      case7Curve0 vMid vPlus ε (rescaledTime σ t) =
        contactPenetrationX vMid ε (rescaledTime σ t) ∧
      vPlus < rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
        (rescaledTime σ t) ∧
      rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
        (rescaledTime σ t) < vMid ∧
      deriv (fun s ↦ 1 / ((1 + rarefactionStateV ε (contactPenetrationX vMid ε
        (rescaledTime σ s)) (rescaledTime σ s)) * dampingFactor σ s)) t < 0 := by
  intro σ vMid vPlus ε t
  have hσ : Continuous σ := continuous_const
  have hvPlus : (0 : ℝ) < vPlus := by norm_num [vPlus]
  have hv : vPlus < vMid := by norm_num [vPlus, vMid]
  have hvMid : (0 : ℝ) < vMid := hvPlus.trans hv
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have ht : 0 < t := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hh_val : ∀ s : ℝ, dampingFactor σ s = Real.exp (s / 100) := fun s ↦ by
    rw [dampingFactor_def, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  have hht : dampingFactor σ t = 5 / 4 := by
    rw [hh_val t]
    dsimp only [t]
    rw [show 100 * Real.log (5 / 4) / 100 = Real.log (5 / 4) by ring,
      Real.exp_log (by norm_num)]
  have hτ_val : rescaledTime σ t = 20 := by
    rw [rescaledTime_def]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -100 * Real.exp (-u / 100)) (dampingFactor σ s)⁻¹ s := by
      intro s _
      rw [hh_val s, ← Real.exp_neg]
      have h1 : HasDerivAt (fun u : ℝ ↦ -u / 100) (-(1 / 100 : ℝ)) s :=
        ((hasDerivAt_id s).neg.div_const (100 : ℝ)).congr_deriv (by ring)
      have h2 := (Real.hasDerivAt_exp _).comp s h1
      exact (h2.const_mul (-100 : ℝ)).congr_deriv (by
        rw [show -(s / 100) = -s / 100 by ring]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_dampingFactor hσ).inv₀
        (fun s ↦ dampingFactor_ne_zero σ s)).intervalIntegrable 0 t)]
    dsimp only [t]
    rw [show -(100 * Real.log (5 / 4)) / 100 = -Real.log (5 / 4) by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    simp only [neg_zero, zero_div, Real.exp_zero]
    norm_num
  have hentry : contactEntryTau vMid ε = 4 := by
    rw [contactEntryTau_def]; norm_num [vMid, ε]
  have hexit : contactExitTau vMid vPlus ε = 25 := by
    rw [contactExitTau_def]; norm_num [vMid, vPlus, ε]
  have hτ_entry : contactEntryTau vMid ε < rescaledTime σ t := by
    rw [hentry, hτ_val]; norm_num
  have hτ_exit : rescaledTime σ t < contactExitTau vMid vPlus ε := by
    rw [hexit, hτ_val]; norm_num
  have hτ : 2 * ε * vMid < rescaledTime σ t := by
    rw [hτ_val]; norm_num [ε, vMid]
  have hcurve : case7Curve0 vMid vPlus ε (rescaledTime σ t) =
      contactPenetrationX vMid ε (rescaledTime σ t) :=
    case7Curve0_penetration hv hτ_entry.le (fun h ↦ not_le_of_gt hτ_exit h.2)
  have h2ev : 2 * ε * vMid = 1 := by norm_num [ε, vMid]
  have hsq2ev : Real.sqrt (2 * ε * vMid) = 1 := by rw [h2ev, Real.sqrt_one]
  have hsq20_gt4 : (4 : ℝ) < Real.sqrt 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq20_lt5 : Real.sqrt 20 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hVr_eq :
      rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t)) (rescaledTime σ t) =
        1 / (Real.sqrt 20 - 1) := by
    rw [rarefactionStateV_contactPenetrationX hvMid hε hτ, hsq2ev, hτ_val]
  have hVr_gt :
      vPlus <
        rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t)) (rescaledTime σ t) := by
    rw [hVr_eq, show vPlus = 1 / 4 by rfl, lt_div_iff₀ (by linarith)]
    linarith
  have hVr_lt :
      rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t)) (rescaledTime σ t) <
        vMid := by
    rw [hVr_eq, show vMid = 1 by rfl, div_lt_one (by linarith)]
    linarith
  refine ⟨hσ, hvPlus, hv, hε, ht, hτ_entry, hτ_exit, hcurve, hVr_gt, hVr_lt, ?_⟩
  rw [(hasDerivAt_case7_penetration_speed hσ hvMid hε hτ).deriv]
  have hsqrt_eq := (case7_penetration_speed_eq σ hvMid hε hτ).2
  rw [hsqrt_eq, hsq2ev, hτ_val, hht]
  have hsq20_pos : 0 < Real.sqrt 20 := by linarith
  have hrpow : (20 : ℝ) ^ ((3 : ℝ) / 2) = 20 * Real.sqrt 20 := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hrpow]
  have hσt : σ t = -(1 / 100 : ℝ) := rfl
  rw [hσt]
  have hsimp :
      -(1 / 100 : ℝ) / (5 / 4) * (1 - 1 / Real.sqrt 20) +
          1 / (2 * (5 / 4) ^ 2) * (1 / (20 * Real.sqrt 20)) =
        (3 - Real.sqrt 20) / (125 * Real.sqrt 20) := by
    field_simp [hsq20_pos.ne']; ring
  rw [hsimp]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- First-component global solution `v(x, t)` in Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`),
taking the right-hand limit along the delta-shock trajectory `case7Curve0`. -/
noncomputable def case7SolV (σ : ℝ → ℝ) (vMid vPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if x < case7Curve0 vMid vPlus ε τ then 0
    else if x < case7Curve1 vMid vPlus ε τ then h * vMid
    else if x < case7Curve2 vMid vPlus ε τ then h * (1 * rarefactionStateV ε x τ)
    else h * vPlus
  else 0

/-- Regular bulk part `w_reg(x, t)` of the second-component global solution in Regime D2. -/
noncomputable def case7SolWReg (σ : ℝ → ℝ) (wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < ε then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if x < case7Curve0 vMid vPlus ε τ then h * wMinus
    else if x < case7Curve1 vMid vPlus ε τ then h * wMid
    else if x < case7Curve2 vMid vPlus ε τ then h * ((wMid / vMid) * rarefactionStateV ε x τ)
    else if x < case7Curve3 vPlus ε τ then h * (vPlus * wMid / vMid)
    else h * wPlus
  else 0

/-- Singular delta-shock curve `case7DeltaCurve` in Regime D2 (`0 ≤ vPlus < vMid`). -/
noncomputable def case7DeltaCurve (σ : ℝ → ℝ) (vMid vPlus ε t : ℝ) : ℝ :=
  if 0 < ε then case7Curve0 vMid vPlus ε (max (rescaledTime σ t) 0) else 0

/-- Singular Dirac weight `α(t)` along `case7DeltaCurve` in Regime D2 (`0 ≤ vPlus < vMid`),
piecing together the linear pre-entry weight, parabolic penetration weight, and post-exit linear
weight. -/
noncomputable def case7DeltaWeight (σ : ℝ → ℝ) (wMinus vMid vPlus ε t : ℝ) : ℝ :=
  if 0 < ε ∧ 0 ≤ t then
    let h := dampingFactor σ t
    let τ := max (rescaledTime σ t) 0
    if τ < contactEntryTau vMid ε then
      h * (wMinus * vMid / (1 + vMid)) * τ
    else if 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ then
      2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * h +
        h * (wMinus * vPlus / (1 + vPlus)) * (τ - contactExitTau vMid vPlus ε)
    else
      2 * wMinus * Real.sqrt (2 * ε * vMid) * h * Real.sqrt τ -
        2 * ε * wMinus * (1 + vMid) * h
  else 0

theorem case7SolV_def (σ : ℝ → ℝ) (vMid vPlus ε x t : ℝ) :
    case7SolV σ vMid vPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if x < case7Curve0 vMid vPlus ε τ then 0
        else if x < case7Curve1 vMid vPlus ε τ then h * vMid
        else if x < case7Curve2 vMid vPlus ε τ then h * (1 * rarefactionStateV ε x τ)
        else h * vPlus
      else 0 := by
  unfold case7SolV; rfl

theorem case7SolWReg_def (σ : ℝ → ℝ) (wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t =
      if 0 < ε then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if x < case7Curve0 vMid vPlus ε τ then h * wMinus
        else if x < case7Curve1 vMid vPlus ε τ then h * wMid
        else if x < case7Curve2 vMid vPlus ε τ then h * ((wMid / vMid) * rarefactionStateV ε x τ)
        else if x < case7Curve3 vPlus ε τ then h * (vPlus * wMid / vMid)
        else h * wPlus
      else 0 := by
  unfold case7SolWReg; rfl

theorem case7DeltaCurve_def (σ : ℝ → ℝ) (vMid vPlus ε t : ℝ) :
    case7DeltaCurve σ vMid vPlus ε t =
      if 0 < ε then case7Curve0 vMid vPlus ε (max (rescaledTime σ t) 0) else 0 := by
  unfold case7DeltaCurve; rfl

theorem case7DeltaWeight_def (σ : ℝ → ℝ) (wMinus vMid vPlus ε t : ℝ) :
    case7DeltaWeight σ wMinus vMid vPlus ε t =
      if 0 < ε ∧ 0 ≤ t then
        let h := dampingFactor σ t
        let τ := max (rescaledTime σ t) 0
        if τ < contactEntryTau vMid ε then
          h * (wMinus * vMid / (1 + vMid)) * τ
        else if 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ then
          2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * h +
            h * (wMinus * vPlus / (1 + vPlus)) * (τ - contactExitTau vMid vPlus ε)
        else
          2 * wMinus * Real.sqrt (2 * ε * vMid) * h * Real.sqrt τ -
            2 * ε * wMinus * (1 + vMid) * h
      else 0 := by
  unfold case7DeltaWeight; rfl

theorem case7SolV_zero (σ : ℝ → ℝ) {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (hε : 0 < ε) (x : ℝ) :
    case7SolV σ vMid vPlus ε x 0 = perturbedInitV 0 vMid vPlus ε x := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hτ1 : 0 < contactEntryTau vMid ε := contactEntryTau_pos hvMid hε
  have hc0 : case7Curve0 vMid vPlus ε 0 = -ε := by
    rw [case7Curve0_preEntry hv hτ1, contactCurve2_zero]
  have hc1 : case7Curve1 vMid vPlus ε 0 = ε := by
    rw [case7Curve1_preEntry hvMid hv hτ1, charCurve1_zero]
  have hc2 : case7Curve2 vMid vPlus ε 0 = ε := by
    rw [case7Curve2_preEntry hvPlus hv hε le_rfl hτ1, charCurve1_zero]
  simp only [case7SolV_def, perturbedInitV_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, hc0, hc1, hc2, one_mul]
  by_cases h1 : x < -ε
  · simp [h1]
  · by_cases h2 : x < ε <;> simp [h1, h2]

theorem case7SolWReg_zero (σ : ℝ → ℝ) (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) {ε : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε) (x : ℝ) :
    case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x 0 =
      perturbedInitW wMinus wMid wPlus ε x := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hτ1 : 0 < contactEntryTau vMid ε := contactEntryTau_pos hvMid hε
  have hc0 : case7Curve0 vMid vPlus ε 0 = -ε := by
    rw [case7Curve0_preEntry hv hτ1, contactCurve2_zero]
  have hc1 : case7Curve1 vMid vPlus ε 0 = ε := by
    rw [case7Curve1_preEntry hvMid hv hτ1, charCurve1_zero]
  have hc2 : case7Curve2 vMid vPlus ε 0 = ε := by
    rw [case7Curve2_preEntry hvPlus hv hε le_rfl hτ1, charCurve1_zero]
  have hc3 : case7Curve3 vPlus ε 0 = ε := by
    rw [case7Curve3_def, contactCurve2_zero]
  simp only [case7SolWReg_def, perturbedInitW_def, hε, ↓reduceIte, dampingFactor_zero,
    rescaledTime_zero, max_self, hc0, hc1, hc2, hc3, one_mul]
  by_cases h1 : x < -ε
  · simp [h1]
  · by_cases h2 : x < ε <;> simp [h1, h2]

@[simp] theorem case7DeltaWeight_zero (σ : ℝ → ℝ) (wMinus : ℝ) {vMid vPlus : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    case7DeltaWeight σ wMinus vMid vPlus ε 0 = 0 := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  by_cases hε : 0 < ε
  · simp [case7DeltaWeight_def, hε, contactEntryTau_pos hvMid hε]
  · simp [case7DeltaWeight_def, hε]

/-- Post-exit wave structure for `0 < vPlus < vMid`, `0 < ε`, and `τ ≥ contactExitTau vMid vPlus ε`:
`(0, h wMinus) + δS₂ + (h vPlus, h (vPlus * wMid / vMid)) + J₂^(*1) + (h vPlus, h wPlus)`. -/
theorem case7Sol_postExit {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ)
    {vPlus : ℝ} (wPlus : ℝ) {ε x t : ℝ} (hvPlus : 0 < vPlus) (hv : vPlus < vMid) (hε : 0 < ε)
    (hτ : contactExitTau vMid vPlus ε ≤ rescaledTime σ t) :
    (case7SolV σ vMid vPlus ε x t =
      if x < contactAfterExitX vMid vPlus ε (rescaledTime σ t) then 0
      else dampingFactor σ t * vPlus) ∧
    (case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t =
      if x < contactAfterExitX vMid vPlus ε (rescaledTime σ t) then dampingFactor σ t * wMinus
      else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
        dampingFactor σ t * (vPlus * wMid / vMid)
      else dampingFactor σ t * wPlus) ∧
    case7DeltaCurve σ vMid vPlus ε t = contactAfterExitX vMid vPlus ε (rescaledTime σ t) ∧
    case7DeltaWeight σ wMinus vMid vPlus ε t =
      2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * dampingFactor σ t +
        dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
          (rescaledTime σ t - contactExitTau vMid vPlus ε) := by
  have hτ_pos : 0 < rescaledTime σ t :=
    (contactEntryTau_pos (hvPlus.trans hv) hε).trans
      ((contactEntryTau_lt_contactExitTau hvPlus hv hε).trans_le hτ)
  have ht_nn : 0 ≤ t := (rescaledTime_nonneg_iff hσ).mp hτ_pos.le
  have hmax : max (rescaledTime σ t) 0 = rescaledTime σ t := max_eq_left hτ_pos.le
  have hc0 := case7Curve0_postExit hvPlus hv hε hτ
  have hc1 := case7Curve1_postExit hvPlus hv hε hτ
  have hc2 := case7Curve2_postExit hvPlus hv hε hτ
  have hnot1 : ¬ rescaledTime σ t < contactEntryTau vMid ε :=
    not_lt.mpr ((contactEntryTau_lt_contactExitTau hvPlus hv hε).le.trans hτ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [case7SolV_def, hε, ↓reduceIte, hmax, hc0, hc1, hc2]
    by_cases hx : x < contactAfterExitX vMid vPlus ε (rescaledTime σ t) <;> simp [hx]
  · simp only [case7SolWReg_def, hε, ↓reduceIte, hmax, hc0, hc1, hc2, case7Curve3_def]
    by_cases hx0 : x < contactAfterExitX vMid vPlus ε (rescaledTime σ t)
    · simp [hx0]
    · by_cases hx3 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx0, hx3]
  · simp only [case7DeltaCurve_def, hε, ↓reduceIte, hmax, hc0]
  · simp only [case7DeltaWeight_def, hε, ht_nn, and_self, ↓reduceIte, hmax, hnot1, hvPlus, hτ]

private lemma rarefactionStateV_case7_bounds {vMid vPlus ε x τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus < vMid) (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hx₁ : case7Curve1 vMid vPlus ε τ ≤ x) (hx₂ : x < case7Curve2 vMid vPlus ε τ) :
    vPlus ≤ rarefactionStateV ε x τ ∧ rarefactionStateV ε x τ ≤ vMid := by
  have hτ_pos : 0 < τ := by
    rcases hτ0.eq_or_lt with rfl | hlt
    · exfalso
      have h1 : charCurve1 ε vMid 0 ≤ x := by
        rw [charCurve1_zero]; exact (eps_le_case7Curve1 le_rfl).trans hx₁
      have hc0 : leftContactCurve vMid vPlus ε 0 = -ε := by
        rw [← case7Curve0_def,
          case7Curve0_preEntry hv (contactEntryTau_pos (hvPlus.trans_lt hv) hε),
          contactCurve2_zero]
      have h2 : case7Curve2 vMid vPlus ε 0 = ε := by
        rw [case7Curve2_def, hc0, charCurve1_zero]; exact max_eq_right (by linarith)
      rw [h2] at hx₂; rw [charCurve1_zero] at h1; linarith
    · exact hlt
  have hc2_eq : case7Curve2 vMid vPlus ε τ = charCurve1 ε vPlus τ := by
    have hlt_max : leftContactCurve vMid vPlus ε τ <
        max (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vPlus τ) :=
      (le_max_left _ _ |>.trans hx₁).trans_lt (by simpa only [case7Curve1_def, case7Curve2_def]
        using hx₂)
    rw [case7Curve2_def, max_eq_right (lt_max_iff.mp hlt_max |>.resolve_left (lt_irrefl _)).le]
  have hc1_ge : charCurve1 ε vMid τ ≤ x :=
    ((le_max_right (leftContactCurve vMid vPlus ε τ) (charCurve1 ε vMid τ)).trans_eq
      (case7Curve1_def vMid vPlus ε τ).symm).trans hx₁
  rw [hc2_eq] at hx₂
  exact rarefactionStateV_bounds hc1_ge hx₂.le hvPlus hv.le hτ_pos

theorem case7SolV_nonneg (σ : ℝ → ℝ) {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (ε x t : ℝ) : 0 ≤ case7SolV σ vMid vPlus ε x t := by
  have hh := dampingFactor_nonneg σ t
  by_cases hε : 0 < ε
  · simp only [case7SolV_def, hε, ↓reduceIte, one_mul]
    split_ifs with h0 h1 h2
    · exact le_rfl
    · exact mul_nonneg hh (hvPlus.trans hv.le)
    · have hb := rarefactionStateV_case7_bounds hvPlus hv hε (le_max_right _ _)
        (not_lt.mp h1) h2
      exact mul_nonneg hh (hvPlus.trans hb.1)
    · exact mul_nonneg hh hvPlus
  · simp [case7SolV_def, hε]

theorem abs_case7SolV_le (σ : ℝ → ℝ) {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    (ε x t : ℝ) : |case7SolV σ vMid vPlus ε x t| ≤ dampingFactor σ t * vMid := by
  rw [abs_of_nonneg (case7SolV_nonneg σ hvPlus hv ε x t)]
  have hh := dampingFactor_nonneg σ t
  have hvMid : 0 ≤ vMid := hvPlus.trans hv.le
  by_cases hε : 0 < ε
  · simp only [case7SolV_def, hε, ↓reduceIte, one_mul]
    split_ifs with h0 h1 h2
    · exact mul_nonneg hh hvMid
    · exact le_rfl
    · have hb := rarefactionStateV_case7_bounds hvPlus hv hε (le_max_right _ _)
        (not_lt.mp h1) h2
      exact mul_le_mul_of_nonneg_left hb.2 hh
    · exact mul_le_mul_of_nonneg_left hv.le hh
  · simp only [case7SolV_def, hε, ↓reduceIte]; exact mul_nonneg hh hvMid

theorem abs_case7SolWReg_le (σ : ℝ → ℝ) (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε x t : ℝ) :
    |case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t| ≤
      dampingFactor σ t * max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)) := by
  let B := max |wMinus| (max |wMid| (max |wPlus| |vPlus * wMid / vMid|))
  have hh := dampingFactor_nonneg σ t
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hB0 : 0 ≤ B := (abs_nonneg wMinus).trans (le_max_left _ _)
  have hmul {c : ℝ} (hc : |c| ≤ B) : |dampingFactor σ t * c| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hc hh
  by_cases hε : 0 < ε
  · simp only [case7SolWReg_def, hε, ↓reduceIte]
    split_ifs with h0 h1 h2 h3
    · exact hmul (le_max_left _ _)
    · exact hmul ((le_max_left _ _).trans (le_max_right _ _))
    · have hb := rarefactionStateV_case7_bounds hvPlus hv hε (le_max_right _ _)
        (not_lt.mp h1) h2
      have hr_nn : 0 ≤ rarefactionStateV ε x (max (rescaledTime σ t) 0) := hvPlus.trans hb.1
      have hrat : |rarefactionStateV ε x (max (rescaledTime σ t) 0) / vMid| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hr_nn hvMid.le)]
        exact (div_le_one hvMid).mpr hb.2
      have hfac : |(wMid / vMid) * rarefactionStateV ε x (max (rescaledTime σ t) 0)| ≤ |wMid| := by
        rw [show (wMid / vMid) * rarefactionStateV ε x (max (rescaledTime σ t) 0) =
            wMid * (rarefactionStateV ε x (max (rescaledTime σ t) 0) / vMid) by ring, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hrat
      exact hmul (hfac.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact hmul ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact hmul ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · simp only [case7SolWReg_def, hε, ↓reduceIte, abs_zero]; exact mul_nonneg hh hB0

theorem isLocallyBoundedOnHalfPlane_case7SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case7SolV σ vMid vPlus ε) := by
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case7SolV σ vMid vPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc0 := (continuous_case7Curve0 hvPlus hv hε).measurable.comp mτ
      have mc1 := (continuous_case7Curve1 hvPlus hv hε).measurable.comp mτ
      have mc2 := (continuous_case7Curve2 hvPlus hv hε).measurable.comp mτ
      have mrare : Measurable (fun p : ℝ × ℝ ↦
          rarefactionStateV ε p.1 (max (rescaledTime σ p.2) 0)) := by
        simp_rw [rarefactionStateV_def]
        exact ((mτ.div (measurable_fst.sub_const ε)).sqrt).sub_const 1
      simp only [case7SolV_def, hε, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_fst mc0) measurable_const
        (Measurable.ite (measurableSet_lt measurable_fst mc1) (mh.mul_const vMid)
          (Measurable.ite (measurableSet_lt measurable_fst mc2)
            (mh.mul (mrare.const_mul 1)) (mh.mul_const vPlus)))
    · simp only [case7SolV_def, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ (hvPlus.trans hv.le) R hT
    exact ⟨M, hM0, fun x hx t ht ↦ (abs_case7SolV_le σ hvPlus hv ε x t).trans (hM x hx t ht)⟩

theorem isLocallyBoundedOnHalfPlane_case7SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    IsLocallyBoundedOnHalfPlane (case7SolWReg σ wMinus vMid wMid vPlus wPlus ε) := by
  refine ⟨?_, fun R T _ hT ↦ ?_⟩
  · change Measurable fun p : ℝ × ℝ ↦ case7SolWReg σ wMinus vMid wMid vPlus wPlus ε p.1 p.2
    by_cases hε : 0 < ε
    · have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
        (continuous_dampingFactor hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))
      have mτ : Measurable (fun p : ℝ × ℝ ↦ max (rescaledTime σ p.2) 0) :=
        ((continuous_rescaledTime hσ).measurable.comp (measurable_snd (α := ℝ) (β := ℝ))).max
          measurable_const
      have mc0 := (continuous_case7Curve0 hvPlus hv hε).measurable.comp mτ
      have mc1 := (continuous_case7Curve1 hvPlus hv hε).measurable.comp mτ
      have mc2 := (continuous_case7Curve2 hvPlus hv hε).measurable.comp mτ
      have mc3 := (continuous_case7Curve3 vPlus ε).measurable.comp mτ
      have mrare : Measurable (fun p : ℝ × ℝ ↦
          rarefactionStateV ε p.1 (max (rescaledTime σ p.2) 0)) := by
        simp_rw [rarefactionStateV_def]
        exact ((mτ.div (measurable_fst.sub_const ε)).sqrt).sub_const 1
      simp only [case7SolWReg_def, hε, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt measurable_fst mc0) (mh.mul_const wMinus)
        (Measurable.ite (measurableSet_lt measurable_fst mc1) (mh.mul_const wMid)
          (Measurable.ite (measurableSet_lt measurable_fst mc2)
            (mh.mul (mrare.const_mul (wMid / vMid)))
            (Measurable.ite (measurableSet_lt measurable_fst mc3)
              (mh.mul_const (vPlus * wMid / vMid)) (mh.mul_const wPlus))))
    · simp only [case7SolWReg_def, hε, ↓reduceIte]; exact measurable_const
  · obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)))) R hT
    exact ⟨M, hM0, fun x hx t ht ↦
      (abs_case7SolWReg_le σ wMinus wMid wPlus hvPlus hv ε x t).trans (hM x hx t ht)⟩

theorem continuous_case7DeltaCurve {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    Continuous (case7DeltaCurve σ vMid vPlus ε) := by
  by_cases hε : 0 < ε
  · have hfn : case7DeltaCurve σ vMid vPlus ε =
        fun t ↦ case7Curve0 vMid vPlus ε (max (rescaledTime σ t) 0) :=
      funext fun t ↦ by simp only [case7DeltaCurve_def, hε, ↓reduceIte]
    rw [hfn]
    exact (continuous_case7Curve0 hvPlus hv hε).comp
      ((continuous_rescaledTime hσ).max continuous_const)
  · have hfn : case7DeltaCurve σ vMid vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp only [case7DeltaCurve_def, hε, ↓reduceIte]
    rw [hfn]; exact continuous_const

theorem continuous_case7DeltaWeight {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    Continuous (case7DeltaWeight σ wMinus vMid vPlus ε) := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  by_cases hε : 0 < ε
  · let h := dampingFactor σ
    let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
    have hh : Continuous h := continuous_dampingFactor hσ
    have hτ : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
    let pre : ℝ → ℝ := fun t ↦ h t * (wMinus * vMid / (1 + vMid)) * τ t
    let pen : ℝ → ℝ := fun t ↦
      2 * wMinus * Real.sqrt (2 * ε * vMid) * h t * Real.sqrt (τ t) -
        2 * ε * wMinus * (1 + vMid) * h t
    let post : ℝ → ℝ := fun t ↦
      2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * h t +
        h t * (wMinus * vPlus / (1 + vPlus)) * (τ t - contactExitTau vMid vPlus ε)
    have hpre : Continuous pre := (hh.mul continuous_const).mul hτ
    have hpen : Continuous pen :=
      ((continuous_const.mul hh).mul hτ.sqrt).sub (continuous_const.mul hh)
    have hpost : Continuous post :=
      (continuous_const.mul hh).add ((hh.mul continuous_const).mul (hτ.sub continuous_const))
    let tail : ℝ → ℝ := fun t ↦
      if 0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ t then post t else pen t
    have htail : Continuous tail := by
      rcases hvPlus.eq_or_lt with rfl | hvp
      · have hfn : tail = pen := funext fun t ↦ by simp [tail]
        rw [hfn]; exact hpen
      · have hfn : tail = fun t ↦
            if contactExitTau vMid vPlus ε ≤ τ t then post t else pen t :=
          funext fun t ↦ by simp [tail, hvp]
        rw [hfn]
        refine Continuous.if_le hpost hpen continuous_const hτ fun t ht_eq ↦ ?_
        have ha : 0 ≤ 2 * ε * vMid := by positivity
        have hq : 0 ≤ (1 + vPlus) / vPlus := by positivity
        have hsq : Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid) = 2 * ε * vMid :=
          Real.mul_self_sqrt ha
        dsimp only [post, pen]
        rw [← ht_eq, sub_self, mul_zero, add_zero, contactExitTau_def, Real.sqrt_mul ha,
          Real.sqrt_sq hq]
        calc
          2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) * h t
            = 2 * wMinus * (2 * ε * vMid) * ((1 + vPlus) / vPlus) * h t -
                2 * ε * wMinus * (1 + vMid) * h t := by ring
          _ = 2 * wMinus * (Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid)) *
                  ((1 + vPlus) / vPlus) * h t -
                2 * ε * wMinus * (1 + vMid) * h t := by rw [hsq]
          _ = 2 * wMinus * Real.sqrt (2 * ε * vMid) * h t *
                  (Real.sqrt (2 * ε * vMid) * ((1 + vPlus) / vPlus)) -
                2 * ε * wMinus * (1 + vMid) * h t := by ring
    let posPart : ℝ → ℝ := fun t ↦ if contactEntryTau vMid ε ≤ τ t then tail t else pre t
    have hposPart : Continuous posPart := by
      refine Continuous.if_le htail hpre continuous_const hτ fun t ht_eq ↦ ?_
      have hnot : ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ τ t) := by
        rintro ⟨hvp, hle⟩
        have hlt := contactEntryTau_lt_contactExitTau hvp hv hε
        linarith
      have hsqrt_prod : Real.sqrt (2 * ε * vMid) * Real.sqrt (τ t) = 2 * ε * (1 + vMid) := by
        have ha : 0 ≤ 2 * ε * vMid := by positivity
        have hsq1 : Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid) = 2 * ε * vMid :=
          Real.mul_self_sqrt ha
        rw [← ht_eq, contactEntryTau_def, show 2 * ε * (1 + vMid) ^ 2 / vMid =
            (2 * ε * vMid) * ((1 + vMid) / vMid) ^ 2 by field_simp [hvMid.ne'],
          Real.sqrt_mul ha, Real.sqrt_sq (by positivity)]
        calc Real.sqrt (2 * ε * vMid) * (Real.sqrt (2 * ε * vMid) * ((1 + vMid) / vMid))
            = (Real.sqrt (2 * ε * vMid) * Real.sqrt (2 * ε * vMid)) * ((1 + vMid) / vMid) := by
              ring
          _ = (2 * ε * vMid) * ((1 + vMid) / vMid) := by rw [hsq1]
          _ = 2 * ε * (1 + vMid) := by field_simp [hvMid.ne']
      dsimp only [tail, pen, pre]
      simp only [hnot, ↓reduceIte]
      have h1m : 1 + vMid ≠ 0 := by linarith
      calc
        2 * wMinus * Real.sqrt (2 * ε * vMid) * h t * Real.sqrt (τ t) -
            2 * ε * wMinus * (1 + vMid) * h t
          = 2 * wMinus * h t * (Real.sqrt (2 * ε * vMid) * Real.sqrt (τ t)) -
              2 * ε * wMinus * (1 + vMid) * h t := by ring
        _ = 2 * wMinus * h t * (2 * ε * (1 + vMid)) - 2 * ε * wMinus * (1 + vMid) * h t := by
            rw [hsqrt_prod]
        _ = h t * (wMinus * vMid / (1 + vMid)) * contactEntryTau vMid ε := by
            rw [contactEntryTau_def]; field_simp [hvMid.ne', h1m]; ring
        _ = h t * (wMinus * vMid / (1 + vMid)) * τ t := by rw [ht_eq]
    have hfn : case7DeltaWeight σ wMinus vMid vPlus ε = fun t ↦ if 0 ≤ t then posPart t else 0 := by
      ext t
      dsimp only [case7DeltaWeight, posPart, tail, pre, post, pen, h, τ]
      by_cases ht : 0 ≤ t
      · simp only [hε, ht, and_self, ↓reduceIte]
        by_cases h1 : max (rescaledTime σ t) 0 < contactEntryTau vMid ε
        · simp [h1, not_le.mpr h1]
        · simp [h1, not_lt.mp h1]
      · simp [ht]
    rw [hfn]
    refine Continuous.if_le hposPart continuous_const continuous_const continuous_id fun t h0 ↦ ?_
    subst h0
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hτ1 : 0 < contactEntryTau vMid ε := contactEntryTau_pos hvMid hε
    dsimp only [posPart, pre]
    simp [hτ0, not_le.mpr hτ1]
  · have hfn : case7DeltaWeight σ wMinus vMid vPlus ε = fun _ ↦ 0 :=
      funext fun t ↦ by simp [case7DeltaWeight_def, hε]
    rw [hfn]; exact continuous_const

theorem isLocallyBoundedCurveWeight_case7Delta {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    IsLocallyBoundedCurveWeight (Set.Ici 0) (case7DeltaCurve σ vMid vPlus ε)
      (case7DeltaWeight σ wMinus vMid vPlus ε) := by
  refine ⟨measurableSet_Ici, Subset.rfl,
    (continuous_case7DeltaCurve hσ hvPlus hv ε).measurable,
    (continuous_case7DeltaWeight hσ wMinus hvPlus hv ε).measurable, fun T _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_case7DeltaWeight hσ wMinus hvPlus hv ε).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  exact ((Real.norm_eq_abs _ ▸ hC t ht.2)).trans (le_max_left C 0)

/-- Locally finite signed Radon measure associated with `case7SolV` (total in `ε : ℝ`). -/
noncomputable def case7SolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case7SolV σ vMid vPlus ε)
    (isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε)

theorem case7SolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    case7SolVMeasure hσ hvPlus hv ε =
      radonOfSpacetimeFun (case7SolV σ vMid vPlus ε)
        (isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε) := by
  unfold case7SolVMeasure; rfl

/-- Locally finite signed Radon measure associated with `w` in Regime D2 (`0 ≤ vPlus < vMid`),
combining `case7SolWReg` and the singular Dirac curve mass `case7DeltaWeight`. -/
noncomputable def case7SolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case7SolWReg σ wMinus vMid wMid vPlus wPlus ε)
      (isLocallyBoundedOnHalfPlane_case7SolWReg hσ wMinus wMid wPlus hvPlus hv ε) +
    radonOfSpacetimeCurve (Set.Ici 0) (case7DeltaCurve σ vMid vPlus ε)
      (case7DeltaWeight σ wMinus vMid vPlus ε)
      (isLocallyBoundedCurveWeight_case7Delta hσ wMinus hvPlus hv ε)

theorem case7SolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (ε : ℝ) :
    case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε =
      radonOfSpacetimeFun (case7SolWReg σ wMinus vMid wMid vPlus wPlus ε)
          (isLocallyBoundedOnHalfPlane_case7SolWReg hσ wMinus wMid wPlus hvPlus hv ε) +
        radonOfSpacetimeCurve (Set.Ici 0) (case7DeltaCurve σ vMid vPlus ε)
          (case7DeltaWeight σ wMinus vMid vPlus ε)
          (isLocallyBoundedCurveWeight_case7Delta hσ wMinus hvPlus hv ε) := by
  unfold case7SolWMeasure; rfl

end Papers.arxiv_2607_29029
