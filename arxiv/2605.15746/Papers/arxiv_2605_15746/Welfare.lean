module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nakamura, "The Privacy Subsidy: Kyle's
   $λ$ under Noise-Perturbed Order-Flow Observation", arXiv:2605.15746 (v5),
   https://arxiv.org/abs/2605.15746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15746.Equilibrium

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Welfare Decomposition, Privacy Subsidy, and Fee Neutrality

This module formalizes the welfare decomposition for the single-period Kyle market with additive
Gaussian privacy noise, the privacy subsidy theorem, canonical-measure bridges for the subsidy's
asymptotics, convexity/concavity regimes, and welfare incidence, and the volume-proportional
break-even fee neutrality analysis, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_15746.informedProfit`, `Papers.arxiv_2605_15746.noiseProfit`,
  `Papers.arxiv_2605_15746.mmProfit`, and the zero-sum identities
  `informedProfit_add_noiseProfit_add_mmProfit` and
  `informedProfit_add_noiseProfit_add_mmProfit_linear`.
* Closed-form equilibrium expected payoffs: `informedProfit_eq_equilibrium`,
  `noiseProfit_eq_equilibrium`, `mmProfit_eq_equilibrium`, and
  `perAgent_profits_of_isLinearEquilibrium`.
* Privacy subsidy theorem and protocol break-even fee threshold: `abs_mmProfit_eq_privacySubsidy`,
  `abs_mmProfit_of_isLinearEquilibrium`, `abs_mmProfit_eq_zero_iff`,
  `abs_mmProfit_eq_zero_iff_of_isLinearEquilibrium`, `breakEven_fees_iff`,
  `breakEven_fees_iff_privacySubsidy`, and their `IsLinearEquilibrium` counterparts.
* Canonical-measure bridges for subsidy asymptotics, inflection regimes, and welfare incidence:
  `canonical_abs_mmProfit_eq`, `canonical_noiseProfit_eq`, `canonical_informedProfit_eq`,
  monotonicity, strict convexity/concavity, low-privacy and high-privacy asymptotics, and positive
  marginal noise-trader and informed-trader privacy gains.
* Volume-proportional break-even fee analysis: `totalExpectedVolume`, `breakEvenFeeRate`,
  `integral_abs_eqStrategy`, `integral_abs_noiseFlow`, `totalExpectedVolume_eq`,
  `breakEvenFeeRate_eq_abs_mmProfit_div_volume`, `breakEvenFeeRate_mul_informedVolume`,
  `breakEvenFeeRate_mul_noiseVolume`, `informedProfit_net_of_fees`, `noiseProfit_net_of_fees`, and
  `mmProfit_add_breakEvenFees`.

## Source correspondence

* Section "Welfare decomposition: the privacy subsidy" (Subsection "Per-agent expected P&L"):
  `informedProfit`, `noiseProfit`, `mmProfit`, `informedProfit_add_noiseProfit_add_mmProfit`,
  `informedProfit_eq_equilibrium`, `noiseProfit_eq_equilibrium`, `mmProfit_eq_equilibrium`, and
  `perAgent_profits_of_isLinearEquilibrium`.
* Subsection "The privacy subsidy": `abs_mmProfit_eq_privacySubsidy`, `abs_mmProfit_eq_zero_iff`,
  and `breakEven_fees_iff`.
* Subsection "Comparative statics of the subsidy": `canonical_abs_mmProfit_isBigO_zero`,
  `canonical_abs_mmProfit_isBigO_atTop`, `canonical_abs_mmProfit_strictMonoOn`,
  `canonical_abs_mmProfit_strictConvexOn`, and `canonical_abs_mmProfit_strictConcaveOn`.
* Subsection "Welfare incidence": `canonical_noiseProfit_deriv_pos`,
  `canonical_noiseProfit_strictMonoOn`, `canonical_informedProfit_deriv_pos`,
  `canonical_informedProfit_strictMonoOn`, `canonical_noiseProfit_sub_zero_isBigO_nhdsWithin`,
  `canonical_informedProfit_sub_zero_isBigO_nhdsWithin`, `canonical_noiseProfit_tendsto_atTop`,
  `canonical_noiseProfit_sub_zero_tendsto_atTop`, `canonical_informedProfit_tendsto_div_atTop`, and
  the volume-proportional fee neutrality results (`totalExpectedVolume`, `breakEvenFeeRate`,
  `informedProfit_net_of_fees`, `noiseProfit_net_of_fees`, `mmProfit_add_breakEvenFees`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2605_15746

/-! ### 1. Per-Agent Expected P&L and Zero-Sum Identity -/

section ExpectedProfit

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Informed trader's per-period expected profit `E[(v - p) * x]`. -/
@[expose] def informedProfit (P : Measure Ω) (v p x : Ω → ℝ) : ℝ :=
  ∫ ω, informedPayoff v p x ω ∂P

/-- Definitional unfolding of `informedProfit`. -/
theorem informedProfit_def (P : Measure Ω) (v p x : Ω → ℝ) :
    informedProfit P v p x = ∫ ω, informedPayoff v p x ω ∂P :=
  rfl

/-- Noise traders' aggregate per-period expected P&L `E[(v - p) * u]`. -/
@[expose] def noiseProfit (P : Measure Ω) (v p u : Ω → ℝ) : ℝ :=
  ∫ ω, noisePayoff v p u ω ∂P

/-- Definitional unfolding of `noiseProfit`. -/
theorem noiseProfit_def (P : Measure Ω) (v p u : Ω → ℝ) :
    noiseProfit P v p u = ∫ ω, noisePayoff v p u ω ∂P :=
  rfl

/-- Market maker / protocol per-period expected profit `E[(p - v) * (x + u)]` against true
executed order flow. -/
@[expose] def mmProfit (P : Measure Ω) (v p x u : Ω → ℝ) : ℝ :=
  ∫ ω, mmPayoff v p x u ω ∂P

/-- Definitional unfolding of `mmProfit`. -/
theorem mmProfit_def (P : Measure Ω) (v p x u : Ω → ℝ) :
    mmProfit P v p x u = ∫ ω, mmPayoff v p x u ω ∂P :=
  rfl

/-- Expected zero-sum decomposition across informed trader, noise traders, and market maker
when all four observables lie in `L²(P)`. -/
theorem informedProfit_add_noiseProfit_add_mmProfit {P : Measure Ω} {v p x u : Ω → ℝ}
    (hv : MemLp v 2 P) (hp : MemLp p 2 P) (hx : MemLp x 2 P) (hu : MemLp u 2 P) :
    informedProfit P v p x + noiseProfit P v p u + mmProfit P v p x u = 0 := by
  rw [informedProfit_def, noiseProfit_def, mmProfit_def]
  have hi : Integrable (informedPayoff v p x) P := integrable_informedPayoff hv hp hx
  have hn : Integrable (noisePayoff v p u) P := integrable_noisePayoff hv hp hu
  have hm : Integrable (mmPayoff v p x u) P := integrable_mmPayoff hv hp hx hu
  have hzero : (fun ω ↦ informedPayoff v p x ω + noisePayoff v p u ω + mmPayoff v p x u ω) =
      fun _ ↦ (0 : ℝ) := by
    ext ω
    exact informedPayoff_add_noisePayoff_add_mmPayoff v p x u ω
  have h12 : ∫ ω, (informedPayoff v p x ω + noisePayoff v p u ω) ∂P =
      (∫ ω, informedPayoff v p x ω ∂P) + ∫ ω, noisePayoff v p u ω ∂P :=
    integral_add hi hn
  have h123 : ∫ ω, (informedPayoff v p x ω + noisePayoff v p u ω + mmPayoff v p x u ω) ∂P =
      (∫ ω, (informedPayoff v p x ω + noisePayoff v p u ω) ∂P) + ∫ ω, mmPayoff v p x u ω ∂P :=
    integral_add (hi.add hn) hm
  rw [hzero, integral_zero] at h123
  linarith

/-- Zero-sum expected profit identity under `IsNoisyKylePrimitives` for any linear strategy
slope `β` and linear pricing slope `lam`. -/
theorem informedProfit_add_noiseProfit_add_mmProfit_linear {P : Measure Ω} {v u ε : Ω → ℝ}
    {p₀ σv σu σε : ℝ} (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    informedProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) +
      noiseProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) u +
      mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u = 0 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hx_lp : MemLp (linearStrategy v p₀ β) 2 P :=
    memLp_two_linearStrategy h.memLp_two_v p₀ β
  have hy_lp : MemLp (noisySignal (linearStrategy v p₀ β) u ε) 2 P :=
    memLp_two_noisySignal hx_lp h.memLp_two_u h.memLp_two_eps
  have hp_lp : MemLp (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) 2 P :=
    memLp_two_linearPrice p₀ lam hy_lp
  exact informedProfit_add_noiseProfit_add_mmProfit h.memLp_two_v hp_lp hx_lp h.memLp_two_u

/-- Closed-form expected informed-trader profit for any linear strategy slope `β` and linear
pricing slope `lam`. -/
theorem informedProfit_linear {P : Measure Ω} {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    informedProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) =
      (1 - lam * β) * β * σv ^ 2 := by
  rw [informedProfit_def]
  have hexp :
      informedPayoff v
          (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
          (linearStrategy v p₀ β) =
        fun ω ↦ ((1 - lam * β) * β * (v ω - p₀) ^ 2 -
            lam * β * ((v ω - p₀) * u ω)) -
          lam * β * ((v ω - p₀) * ε ω) := by
    ext ω
    simp only [informedPayoff_apply, linearPrice_apply, noisySignal_apply, linearStrategy_apply]
    ring
  have h1 : Integrable (fun ω ↦ (1 - lam * β) * β * (v ω - p₀) ^ 2) P :=
    h.memLp_two_v_sub_prior.integrable_sq.const_mul _
  have h2 : Integrable (fun ω ↦ lam * β * ((v ω - p₀) * u ω)) P :=
    (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_u).const_mul _
  have h12 : Integrable (fun ω ↦ (1 - lam * β) * β * (v ω - p₀) ^ 2 -
      lam * β * ((v ω - p₀) * u ω)) P :=
    h1.sub h2
  have h3 : Integrable (fun ω ↦ lam * β * ((v ω - p₀) * ε ω)) P :=
    (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_eps).const_mul _
  rw [hexp, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, h.integral_sq_v_sub_prior, h.integral_v_sub_prior_mul_u,
    h.integral_v_sub_prior_mul_eps]
  ring

/-- Closed-form expected noise-trader P&L for any linear strategy slope `β` and linear pricing
slope `lam`. -/
theorem noiseProfit_linear {P : Measure Ω} {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    noiseProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) u =
      -(lam * σu ^ 2) := by
  rw [noiseProfit_def]
  have hexp :
      noisePayoff v
          (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) u =
        fun ω ↦ ((1 - lam * β) * ((v ω - p₀) * u ω) - lam * u ω ^ 2) -
          lam * (u ω * ε ω) := by
    ext ω
    simp only [noisePayoff_apply, linearPrice_apply, noisySignal_apply, linearStrategy_apply]
    ring
  have h1 : Integrable (fun ω ↦ (1 - lam * β) * ((v ω - p₀) * u ω)) P :=
    (h.memLp_two_v_sub_prior.integrable_mul h.memLp_two_u).const_mul _
  have h2 : Integrable (fun ω ↦ lam * u ω ^ 2) P := h.memLp_two_u.integrable_sq.const_mul _
  have h12 : Integrable (fun ω ↦ (1 - lam * β) * ((v ω - p₀) * u ω) - lam * u ω ^ 2) P :=
    h1.sub h2
  have h3 : Integrable (fun ω ↦ lam * (u ω * ε ω)) P :=
    (h.memLp_two_u.integrable_mul h.memLp_two_eps).const_mul _
  rw [hexp, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, h.integral_v_sub_prior_mul_u, h.integral_sq_u, h.integral_u_mul_eps]
  ring

/-- Closed-form expected market-maker profit for any linear strategy slope `β` and linear pricing
slope `lam`. -/
theorem mmProfit_linear {P : Measure Ω} {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (β lam : ℝ) :
    mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u =
      (lam * β - 1) * β * σv ^ 2 + lam * σu ^ 2 := by
  rw [mmProfit_def]
  exact integral_mmPayoff_linear h β lam

end ExpectedProfit

/-! ### 2. Equilibrium Per-Agent P&L Formulas -/

section EquilibriumProfit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- At the closed-form equilibrium, expected informed-trader profit equals
`eqInformedProfit σv σu σε`. -/
theorem informedProfit_eq_equilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    informedProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) =
      eqInformedProfit σv σu σε := by
  rw [informedProfit_linear h, eqLambda_mul_eqBeta h.sigmaV_pos.ne' h.sigmaU_pos,
    eqInformedProfit_eq_half_eqBeta_mul_sq h.sigmaV_pos.ne' σu σε]
  ring

/-- At the closed-form equilibrium, expected noise-trader P&L equals `eqNoiseProfit σv σu σε`. -/
theorem noiseProfit_eq_equilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    noiseProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε)) u =
      eqNoiseProfit σv σu σε := by
  rw [noiseProfit_linear h, eqNoiseProfit_eq_neg_eqLambda_mul_sq]
  ring

/-- At the closed-form equilibrium, expected market-maker profit equals `eqMMProfit σv σu σε`. -/
theorem mmProfit_eq_equilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u =
      eqMMProfit σv σu σε := by
  rw [mmProfit_def, mmProfit_eq_neg_privacySubsidy h, eqMMProfit_eq_neg_privacySubsidy]

/-- For every linear equilibrium `(β, lam)` under `IsNoisyKylePrimitives`, the three per-agent
expected P&Ls match the closed-form equilibrium formulas. -/
theorem perAgent_profits_of_isLinearEquilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    informedProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) = eqInformedProfit σv σu σε ∧
      noiseProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) u =
        eqNoiseProfit σv σu σε ∧
      mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u = eqMMProfit σv σu σε := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact ⟨informedProfit_eq_equilibrium h, noiseProfit_eq_equilibrium h,
    mmProfit_eq_equilibrium h⟩

end EquilibriumProfit

/-! ### 3. Privacy Subsidy and Break-Even Fee Bound -/

section PrivacySubsidy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

/-- At the closed-form equilibrium, expected market-maker profit is nonpositive. -/
theorem mmProfit_nonpos (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ≤ 0 := by
  rw [mmProfit_eq_equilibrium h, eqMMProfit_eq_neg_privacySubsidy]
  linarith [privacySubsidy_nonneg h.sigmaV_pos.le σu σε]

/-- For every linear equilibrium `(β, lam)`, expected market-maker profit is nonpositive. -/
theorem mmProfit_nonpos_of_isLinearEquilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u ≤ 0 := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact mmProfit_nonpos h

/-- At the closed-form equilibrium, `|mmProfit ...|` equals `privacySubsidy σv σu σε`. -/
theorem abs_mmProfit_eq_privacySubsidy (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    |mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u| =
      privacySubsidy σv σu σε := by
  rw [mmProfit_eq_equilibrium h, abs_eqMMProfit_eq_privacySubsidy h.sigmaV_pos.le σu σε]

/-- Nonnegativity of `|mmProfit P v p x u|`. -/
theorem abs_mmProfit_nonneg (P : Measure Ω) (v p x u : Ω → ℝ) :
    0 ≤ |mmProfit P v p x u| :=
  abs_nonneg _

/-- For every linear equilibrium `(β, lam)`, `|mmProfit ...|` equals `privacySubsidy σv σu σε`. -/
theorem abs_mmProfit_of_isLinearEquilibrium (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    |mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u| =
      privacySubsidy σv σu σε := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact abs_mmProfit_eq_privacySubsidy h

/-- At the closed-form equilibrium, the privacy subsidy vanishes if and only if `σε = 0`. -/
theorem abs_mmProfit_eq_zero_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    |mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u| = 0 ↔
      σε = 0 := by
  rw [abs_mmProfit_eq_privacySubsidy h, privacySubsidy_eq_zero_iff h.sigmaV_pos h.sigmaU_pos]

/-- For every linear equilibrium `(β, lam)`, the privacy subsidy vanishes if and only if
`σε = 0`. -/
theorem abs_mmProfit_eq_zero_iff_of_isLinearEquilibrium
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    |mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u| = 0 ↔
      σε = 0 := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact abs_mmProfit_eq_zero_iff h

/-- Protocol break-even fee condition at the closed-form equilibrium in terms of `|mmProfit|`. -/
theorem breakEven_fees_iff (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) (fees : ℝ) :
    0 ≤ fees + mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ↔
      |mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u| ≤ fees := by
  rw [abs_of_nonpos (mmProfit_nonpos h)]
  constructor <;> intro hle <;> linarith

/-- Protocol break-even fee condition at the closed-form equilibrium in terms of
`privacySubsidy σv σu σε`. -/
theorem breakEven_fees_iff_privacySubsidy (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    (fees : ℝ) :
    0 ≤ fees + mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u ↔
      privacySubsidy σv σu σε ≤ fees := by
  rw [breakEven_fees_iff h fees, abs_mmProfit_eq_privacySubsidy h]

/-- Protocol break-even fee condition for any linear equilibrium `(β, lam)` in terms of
`|mmProfit|`. -/
theorem breakEven_fees_iff_of_isLinearEquilibrium
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) (fees : ℝ) :
    0 ≤ fees + mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u ↔
      |mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u| ≤ fees := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact breakEven_fees_iff h fees

/-- Protocol break-even fee condition for any linear equilibrium `(β, lam)` in terms of
`privacySubsidy σv σu σε`. -/
theorem breakEven_fees_iff_privacySubsidy_of_isLinearEquilibrium
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) (fees : ℝ) :
    0 ≤ fees + mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u ↔
      privacySubsidy σv σu σε ≤ fees := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact breakEven_fees_iff_privacySubsidy h fees

end PrivacySubsidy

/-! ### 4. Canonical-Measure Bridges for Asymptotics, Shape, and Welfare Incidence -/

section CanonicalBridges

/-- Over `canonicalKyleMeasure p₀ σv σu s` (with `0 ≤ s`), equilibrium `|mmProfit|` equals
`privacySubsidy σv σu s`. -/
theorem canonical_abs_mmProfit_eq (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 ≤ s) :
    |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)| =
      privacySubsidy σv σu s :=
  abs_mmProfit_eq_privacySubsidy (canonicalKylePrimitives p₀ hσv hσu hs)

/-- Over `canonicalKyleMeasure p₀ σv σu s` (with `0 ≤ s`), equilibrium `noiseProfit` equals
`eqNoiseProfit σv σu s`. -/
theorem canonical_noiseProfit_eq (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 ≤ s) :
    noiseProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1) =
      eqNoiseProfit σv σu s :=
  noiseProfit_eq_equilibrium (canonicalKylePrimitives p₀ hσv hσu hs)

/-- Over `canonicalKyleMeasure p₀ σv σu s` (with `0 ≤ s`), equilibrium `informedProfit` equals
`eqInformedProfit σv σu s`. -/
theorem canonical_informedProfit_eq (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 ≤ s) :
    informedProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) =
      eqInformedProfit σv σu s :=
  informedProfit_eq_equilibrium (canonicalKylePrimitives p₀ hσv hσu hs)

/-- Derivative of canonical-measure equilibrium `|mmProfit|` with respect to `s > 0`. -/
theorem hasDerivAt_canonical_abs_mmProfit (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 < s) :
    HasDerivAt
      (fun t ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t)) (fun ω ↦ ω.2.1)|)
      (σv * s * (2 * σu ^ 2 + s ^ 2) / (2 * √(σu ^ 2 + s ^ 2) ^ 3)) s := by
  refine (hasDerivAt_privacySubsidy σv hσu s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact canonical_abs_mmProfit_eq p₀ hσv hσu ht.le

/-- Positivity of the derivative of canonical-measure equilibrium `|mmProfit|` for `0 < s`. -/
theorem canonical_abs_mmProfit_deriv_pos (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 < s) :
    0 < deriv
      (fun t ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t)) (fun ω ↦ ω.2.1)|) s := by
  rw [(hasDerivAt_canonical_abs_mmProfit p₀ hσv hσu hs).deriv]
  have hr : 0 < √(σu ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Canonical-measure equilibrium `|mmProfit|` is strictly increasing on `[0, ∞)`. -/
theorem canonical_abs_mmProfit_strictMonoOn (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn
      (fun s ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)|)
      (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [canonical_abs_mmProfit_eq p₀ hσv hσu ha, canonical_abs_mmProfit_eq p₀ hσv hσu hb]
  exact strictMonoOn_privacySubsidy hσv hσu ha hb hab

/-- Canonical-measure equilibrium `|mmProfit|` is strictly convex on
`[0, inflectionThreshold σu]`. -/
theorem canonical_abs_mmProfit_strictConvexOn (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    StrictConvexOn ℝ (Set.Icc 0 (inflectionThreshold σu))
      (fun s ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)|) := by
  refine (strictConvexOn_privacySubsidy hσv hσu).congr ?_
  intro s hs
  exact (canonical_abs_mmProfit_eq p₀ hσv hσu hs.1).symm

/-- Canonical-measure equilibrium `|mmProfit|` is strictly concave on
`[inflectionThreshold σu, ∞)`. -/
theorem canonical_abs_mmProfit_strictConcaveOn (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    StrictConcaveOn ℝ (Set.Ici (inflectionThreshold σu))
      (fun s ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)|) := by
  refine (strictConcaveOn_privacySubsidy hσv hσu).congr ?_
  intro s hs
  have h0 : 0 ≤ inflectionThreshold σu := by
    rw [inflectionThreshold_def]
    positivity
  exact (canonical_abs_mmProfit_eq p₀ hσv hσu (h0.trans hs)).symm

/-- Low-privacy asymptotic expansion of canonical-measure equilibrium `|mmProfit|` as `s ↓ 0`. -/
theorem canonical_abs_mmProfit_isBigO_zero (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    (fun s ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)| -
      (σv / (2 * σu)) * s ^ 2) =O[𝓝[≥] 0] (fun s ↦ s ^ 4) := by
  refine (privacySubsidy_isBigO_nhdsWithin σv hσu).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [canonical_abs_mmProfit_eq p₀ hσv hσu hs]

/-- High-privacy asymptotic expansion of canonical-measure equilibrium `|mmProfit|` as
`s → ∞`. -/
theorem canonical_abs_mmProfit_isBigO_atTop (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    (fun s ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) (fun ω ↦ ω.2.1)| -
      (1 / 2) * σv * s) =O[Filter.atTop] (fun s ↦ s⁻¹) := by
  refine (privacySubsidy_isBigO_atTop σv hσu).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  rw [canonical_abs_mmProfit_eq p₀ hσv hσu hs]

/-- Derivative of canonical-measure equilibrium `noiseProfit` with respect to `s > 0`. -/
theorem hasDerivAt_canonical_noiseProfit (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 < s) :
    HasDerivAt
      (fun t ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1))
      (σv * σu ^ 2 * s / (2 * √(σu ^ 2 + s ^ 2) ^ 3)) s := by
  refine (hasDerivAt_eqNoiseProfit σv hσu s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact canonical_noiseProfit_eq p₀ hσv hσu ht.le

/-- Noise traders benefit from privacy: the derivative of canonical-measure equilibrium
`noiseProfit` with respect to `s > 0` is strictly positive. -/
theorem canonical_noiseProfit_deriv_pos (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 < s) :
    0 < deriv
      (fun t ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1)) s := by
  rw [(hasDerivAt_canonical_noiseProfit p₀ hσv hσu hs).deriv]
  have hr : 0 < √(σu ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Canonical-measure equilibrium `noiseProfit` is strictly increasing on `[0, ∞)`. -/
theorem canonical_noiseProfit_strictMonoOn (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    StrictMonoOn
      (fun s ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1))
      (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [canonical_noiseProfit_eq p₀ hσv hσu ha, canonical_noiseProfit_eq p₀ hσv hσu hb]
  exact strictMonoOn_eqNoiseProfit hσv hσu ha hb hab

/-- Derivative of canonical-measure equilibrium `informedProfit` with respect to `s > 0`. -/
theorem hasDerivAt_canonical_informedProfit (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) (hs : 0 < s) :
    HasDerivAt
      (fun t ↦ informedProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t)))
      (σv * s / (2 * √(σu ^ 2 + s ^ 2))) s := by
  refine (hasDerivAt_eqInformedProfit σv hσu s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact canonical_informedProfit_eq p₀ hσv hσu ht.le

/-- Positivity of the derivative of canonical-measure equilibrium `informedProfit` for
`0 < s`. -/
theorem canonical_informedProfit_deriv_pos (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv) (hσu : 0 < σu)
    (hs : 0 < s) :
    0 < deriv
      (fun t ↦ informedProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu t)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))) s := by
  rw [(hasDerivAt_canonical_informedProfit p₀ hσv hσu hs).deriv]
  have hr : 0 < √(σu ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Canonical-measure equilibrium `informedProfit` is strictly increasing on `[0, ∞)`. -/
theorem canonical_informedProfit_strictMonoOn (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    StrictMonoOn
      (fun s ↦ informedProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)))
      (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [canonical_informedProfit_eq p₀ hσv hσu ha, canonical_informedProfit_eq p₀ hσv hσu hb]
  exact strictMonoOn_eqInformedProfit hσv hσu ha hb hab

/-- Marginal privacy subsidy equals the sum of marginal informed-trader and noise-trader gains
over the canonical measure family for `0 < s`. -/
theorem canonical_abs_mmProfit_deriv_eq_add (p₀ : ℝ) {σv σu s : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) (hs : 0 < s) :
    deriv
        (fun t ↦ |mmProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
          (linearPrice p₀ (eqLambda σv σu t)
            (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
              (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
          (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t)) (fun ω ↦ ω.2.1)|) s =
      deriv
          (fun t ↦ informedProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu t)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))) s +
        deriv
          (fun t ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu t) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu t)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu t))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (fun ω ↦ ω.2.1)) s := by
  rw [(hasDerivAt_canonical_abs_mmProfit p₀ hσv hσu hs).deriv,
    (hasDerivAt_canonical_informedProfit p₀ hσv hσu hs).deriv,
    (hasDerivAt_canonical_noiseProfit p₀ hσv hσu hs).deriv]
  have h := deriv_privacySubsidy_eq_add σv hσu s
  rw [(hasDerivAt_privacySubsidy σv hσu s).deriv, (hasDerivAt_eqInformedProfit σv hσu s).deriv,
    (hasDerivAt_eqNoiseProfit σv hσu s).deriv] at h
  exact h

/-- Low-privacy quadratic expansion of noise traders' incremental privacy gain as `s ↓ 0`. -/
theorem canonical_noiseProfit_sub_zero_isBigO_nhdsWithin (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    (fun s ↦
        (noiseProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu s)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (fun ω ↦ ω.2.1) -
          noiseProfit (canonicalKyleMeasure p₀ σv σu 0) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu 0)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu 0))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (fun ω ↦ ω.2.1)) -
        (σv / (4 * σu)) * s ^ 2) =O[𝓝[≥] 0] (fun s ↦ s ^ 4) := by
  refine ((eqNoiseProfit_sub_zero_isBigO_zero σv hσu).mono nhdsWithin_le_nhds).congr' ?_
    Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [canonical_noiseProfit_eq p₀ hσv hσu hs, canonical_noiseProfit_eq p₀ hσv hσu le_rfl]

/-- Low-privacy quadratic expansion of the informed trader's incremental privacy gain as
`s ↓ 0`. -/
theorem canonical_informedProfit_sub_zero_isBigO_nhdsWithin (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    (fun s ↦
        (informedProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu s)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) -
          informedProfit (canonicalKyleMeasure p₀ σv σu 0) (fun ω ↦ ω.1)
            (linearPrice p₀ (eqLambda σv σu 0)
              (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu 0))
                (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
            (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu 0))) -
        (σv / (4 * σu)) * s ^ 2) =O[𝓝[≥] 0] (fun s ↦ s ^ 4) := by
  refine ((eqInformedProfit_sub_zero_isBigO_zero σv hσu).mono nhdsWithin_le_nhds).congr' ?_
    Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [canonical_informedProfit_eq p₀ hσv hσu hs, canonical_informedProfit_eq p₀ hσv hσu le_rfl]

/-- High-privacy asymptotic expansion of canonical-measure `informedProfit` as `s → ∞`. -/
theorem canonical_informedProfit_isBigO_atTop (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    (fun s ↦ informedProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) -
      (1 / 2) * σv * s) =O[Filter.atTop] (fun s ↦ s⁻¹) := by
  refine (eqInformedProfit_isBigO_atTop σv hσu).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  rw [canonical_informedProfit_eq p₀ hσv hσu hs]

/-- Ratio equivalence of canonical-measure `informedProfit` to `(1 / 2) * σv * s` as
`s → ∞`. -/
theorem canonical_informedProfit_tendsto_div_atTop (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    Filter.Tendsto
      (fun s ↦ informedProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
          (linearPrice p₀ (eqLambda σv σu s)
            (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
              (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
          (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s)) /
        ((1 / 2) * σv * s))
      Filter.atTop (𝓝 1) := by
  refine (tendsto_eqInformedProfit_div_atTop hσv.ne' hσu).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  rw [canonical_informedProfit_eq p₀ hσv hσu hs]

/-- In the high-privacy limit `s → ∞`, canonical-measure `noiseProfit` vanishes. -/
theorem canonical_noiseProfit_tendsto_atTop (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv) (hσu : 0 < σu) :
    Filter.Tendsto
      (fun s ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
        (linearPrice p₀ (eqLambda σv σu s)
          (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
            (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
        (fun ω ↦ ω.2.1))
      Filter.atTop (𝓝 0) := by
  refine (tendsto_eqNoiseProfit_atTop σv hσu).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  rw [canonical_noiseProfit_eq p₀ hσv hσu hs]

/-- In the high-privacy limit `s → ∞`, noise traders' incremental gain over the no-privacy
baseline saturates at `σv * σu / 2`. -/
theorem canonical_noiseProfit_sub_zero_tendsto_atTop (p₀ : ℝ) {σv σu : ℝ} (hσv : 0 < σv)
    (hσu : 0 < σu) :
    Filter.Tendsto
      (fun s ↦ noiseProfit (canonicalKyleMeasure p₀ σv σu s) (fun ω ↦ ω.1)
          (linearPrice p₀ (eqLambda σv σu s)
            (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu s))
              (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
          (fun ω ↦ ω.2.1) -
        noiseProfit (canonicalKyleMeasure p₀ σv σu 0) (fun ω ↦ ω.1)
          (linearPrice p₀ (eqLambda σv σu 0)
            (noisySignal (linearStrategy (fun ω ↦ ω.1) p₀ (eqBeta σv σu 0))
              (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)))
          (fun ω ↦ ω.2.1))
      Filter.atTop (𝓝 (σv * σu / 2)) := by
  refine (tendsto_eqNoiseProfit_sub_zero_atTop σv hσu).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  rw [canonical_noiseProfit_eq p₀ hσv hσu hs, canonical_noiseProfit_eq p₀ hσv hσu le_rfl]

end CanonicalBridges

/-! ### 5. Volume-Proportional Break-Even Fees and Welfare Neutrality -/

section VolumeNeutrality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total expected absolute trading volume `E|x| + E|u|` across informed and noise flow. -/
@[expose] def totalExpectedVolume (P : Measure Ω) (x u : Ω → ℝ) : ℝ :=
  (∫ ω, |x ω| ∂P) + ∫ ω, |u ω| ∂P

/-- Definitional unfolding of `totalExpectedVolume`. -/
theorem totalExpectedVolume_def (P : Measure Ω) (x u : Ω → ℝ) :
    totalExpectedVolume P x u = (∫ ω, |x ω| ∂P) + ∫ ω, |u ω| ∂P :=
  rfl

/-- Volume-proportional break-even fee rate
$f = |\pi_M| / (\sqrt{2/\pi}(\sqrt{\sigma_u^2 + \sigma_\varepsilon^2} + \sigma_u))$. -/
@[expose] def breakEvenFeeRate (σv σu σε : ℝ) : ℝ :=
  privacySubsidy σv σu σε / (√(2 / Real.pi) * (√(σu ^ 2 + σε ^ 2) + σu))

/-- Definitional unfolding of `breakEvenFeeRate`. -/
theorem breakEvenFeeRate_def (σv σu σε : ℝ) :
    breakEvenFeeRate σv σu σε =
      privacySubsidy σv σu σε / (√(2 / Real.pi) * (√(σu ^ 2 + σε ^ 2) + σu)) :=
  rfl

variable {P : Measure Ω} {v u ε : Ω → ℝ} {p₀ σv σu σε : ℝ}

private lemma integral_abs_v_sub_prior (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, |v ω - p₀| ∂P = σv * √(2 / Real.pi) := by
  have hcomp : (fun ω ↦ |v ω - p₀|) = (fun x : ℝ ↦ |x|) ∘ (fun ω ↦ v ω - p₀) := rfl
  rw [hcomp, h.hasLaw_v_sub_prior.integral_comp (by fun_prop),
    TauCeti.Probability.integral_abs_gaussianReal]
  simp only [NNReal.coe_mk]
  rw [show 2 * σv ^ 2 / Real.pi = σv ^ 2 * (2 / Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg σv), Real.sqrt_sq h.sigmaV_pos.le]

/-- Expected absolute volume of the informed trader's equilibrium strategy equals
`√(σu ^ 2 + σε ^ 2) * √(2 / Real.pi)`. -/
theorem integral_abs_eqStrategy (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, |linearStrategy v p₀ (eqBeta σv σu σε) ω| ∂P =
      √(σu ^ 2 + σε ^ 2) * √(2 / Real.pi) := by
  have hβ_pos : 0 < eqBeta σv σu σε := eqBeta_pos h.sigmaV_pos h.sigmaU_pos
  have hcomp : (fun ω ↦ |linearStrategy v p₀ (eqBeta σv σu σε) ω|) =
      fun ω ↦ eqBeta σv σu σε * |v ω - p₀| := by
    ext ω
    rw [linearStrategy_apply, abs_mul, abs_of_pos hβ_pos]
  rw [hcomp, integral_const_mul, integral_abs_v_sub_prior h, eqBeta_def]
  have hσv : σv ≠ 0 := h.sigmaV_pos.ne'
  field_simp

/-- Expected absolute volume of the informed trader's equilibrium strategy expressed via
`eqLambda`: `(σv / (2 * eqLambda σv σu σε)) * √(2 / Real.pi)`. -/
theorem integral_abs_eqStrategy_eq_div_eqLambda
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, |linearStrategy v p₀ (eqBeta σv σu σε) ω| ∂P =
      (σv / (2 * eqLambda σv σu σε)) * √(2 / Real.pi) := by
  rw [integral_abs_eqStrategy h, eqLambda_def]
  have hσv : σv ≠ 0 := h.sigmaV_pos.ne'
  have hσu : 0 < σu := h.sigmaU_pos
  have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- Expected absolute volume of the aggregate noise flow equals `σu * √(2 / Real.pi)`. -/
theorem integral_abs_noiseFlow (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    ∫ ω, |u ω| ∂P = σu * √(2 / Real.pi) := by
  have hcomp : (fun ω ↦ |u ω|) = (fun x : ℝ ↦ |x|) ∘ u := rfl
  rw [hcomp, h.hasLaw_u.integral_comp (by fun_prop), TauCeti.Probability.integral_abs_gaussianReal]
  simp only [NNReal.coe_mk]
  rw [show 2 * σu ^ 2 / Real.pi = σu ^ 2 * (2 / Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg σu), Real.sqrt_sq h.sigmaU_pos.le]

/-- Closed-form total expected trading volume `E|x| + E|u|` at equilibrium. -/
theorem totalExpectedVolume_eq (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    totalExpectedVolume P (linearStrategy v p₀ (eqBeta σv σu σε)) u =
      √(2 / Real.pi) * (√(σu ^ 2 + σε ^ 2) + σu) := by
  rw [totalExpectedVolume_def, integral_abs_eqStrategy h, integral_abs_noiseFlow h]
  ring

/-- The break-even fee rate equals `|mmProfit ...| / totalExpectedVolume ...`. -/
theorem breakEvenFeeRate_eq_abs_mmProfit_div_volume
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    breakEvenFeeRate σv σu σε =
      |mmProfit P v
          (linearPrice p₀ (eqLambda σv σu σε)
            (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
          (linearStrategy v p₀ (eqBeta σv σu σε)) u| /
        totalExpectedVolume P (linearStrategy v p₀ (eqBeta σv σu σε)) u := by
  rw [breakEvenFeeRate_def, abs_mmProfit_eq_privacySubsidy h, totalExpectedVolume_eq h]

private lemma breakEvenFeeRate_eq_simplified {σv σu σε : ℝ} (hσu : 0 < σu) :
    breakEvenFeeRate σv σu σε =
      σv * (√(σu ^ 2 + σε ^ 2) - σu) / (2 * √(σu ^ 2 + σε ^ 2) * √(2 / Real.pi)) := by
  rw [breakEvenFeeRate_def, privacySubsidy_def]
  have hr : 0 < √(σu ^ 2 + σε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsum : √(σu ^ 2 + σε ^ 2) + σu ≠ 0 := by linarith
  have hpi : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)
  have hr2 : √(σu ^ 2 + σε ^ 2) ^ 2 = σu ^ 2 + σε ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  calc σv * σε ^ 2
      = σv * (σu ^ 2 + σε ^ 2 - σu ^ 2) := by ring
    _ = σv * (√(σu ^ 2 + σε ^ 2) ^ 2 - σu ^ 2) := by rw [hr2]
    _ = σv * (√(σu ^ 2 + σε ^ 2) + σu) * (√(σu ^ 2 + σε ^ 2) - σu) := by ring

/-- Informed trader's fee payment under the volume-proportional break-even fee equals
`σv * (√(σu ^ 2 + σε ^ 2) - σu) / 2`. -/
theorem breakEvenFeeRate_mul_informedVolume (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    breakEvenFeeRate σv σu σε * (∫ ω, |linearStrategy v p₀ (eqBeta σv σu σε) ω| ∂P) =
      σv * (√(σu ^ 2 + σε ^ 2) - σu) / 2 := by
  rw [integral_abs_eqStrategy h, breakEvenFeeRate_eq_simplified h.sigmaU_pos]
  have hσu : 0 < σu := h.sigmaU_pos
  have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hpi : √(2 / Real.pi) ≠ 0 := (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)).ne'
  field_simp

/-- Informed trader's fee payment under the volume-proportional break-even fee equals the
informed trader's incremental profit gain over the no-privacy baseline. -/
theorem breakEvenFeeRate_mul_informedVolume_eq_sub
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    breakEvenFeeRate σv σu σε * (∫ ω, |linearStrategy v p₀ (eqBeta σv σu σε) ω| ∂P) =
      informedProfit P v
          (linearPrice p₀ (eqLambda σv σu σε)
            (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
          (linearStrategy v p₀ (eqBeta σv σu σε)) -
        eqInformedProfit σv σu 0 := by
  rw [breakEvenFeeRate_mul_informedVolume h, informedProfit_eq_equilibrium h, eqInformedProfit_def,
    eqInformedProfit_zero h.sigmaU_pos]
  ring

/-- Noise traders' aggregate fee payment under the volume-proportional break-even fee equals
`σv * σu * (√(σu ^ 2 + σε ^ 2) - σu) / (2 * √(σu ^ 2 + σε ^ 2))`. -/
theorem breakEvenFeeRate_mul_noiseVolume (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    breakEvenFeeRate σv σu σε * (∫ ω, |u ω| ∂P) =
      σv * σu * (√(σu ^ 2 + σε ^ 2) - σu) / (2 * √(σu ^ 2 + σε ^ 2)) := by
  rw [integral_abs_noiseFlow h, breakEvenFeeRate_eq_simplified h.sigmaU_pos]
  have hσu : 0 < σu := h.sigmaU_pos
  have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hpi : √(2 / Real.pi) ≠ 0 := (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)).ne'
  field_simp

/-- Noise traders' aggregate fee payment under the volume-proportional break-even fee equals the
noise traders' incremental P&L gain over the no-privacy baseline. -/
theorem breakEvenFeeRate_mul_noiseVolume_eq_sub
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    breakEvenFeeRate σv σu σε * (∫ ω, |u ω| ∂P) =
      noiseProfit P v
          (linearPrice p₀ (eqLambda σv σu σε)
            (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε)) u -
        eqNoiseProfit σv σu 0 := by
  rw [breakEvenFeeRate_mul_noiseVolume h, noiseProfit_eq_equilibrium h, eqNoiseProfit_def,
    eqNoiseProfit_zero h.sigmaU_pos]
  have hσu : 0 < σu := h.sigmaU_pos
  have hr : √(σu ^ 2 + σε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

/-- Net of the volume-proportional break-even fee, the informed trader's expected profit reverts to
the classical Kyle baseline `σv * σu / 2`. -/
theorem informedProfit_net_of_fees (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    informedProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) -
      breakEvenFeeRate σv σu σε * (∫ ω, |linearStrategy v p₀ (eqBeta σv σu σε) ω| ∂P) =
      σv * σu / 2 := by
  rw [breakEvenFeeRate_mul_informedVolume_eq_sub h, eqInformedProfit_zero h.sigmaU_pos]
  ring

/-- Net of the volume-proportional break-even fee, the noise traders' expected P&L reverts to the
classical Kyle baseline `-(σv * σu) / 2`. -/
theorem noiseProfit_net_of_fees (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    noiseProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε)) u -
      breakEvenFeeRate σv σu σε * (∫ ω, |u ω| ∂P) =
      -(σv * σu) / 2 := by
  rw [breakEvenFeeRate_mul_noiseVolume_eq_sub h, eqNoiseProfit_zero h.sigmaU_pos]
  ring

/-- The volume-proportional break-even fee revenue exactly offsets the market maker's equilibrium
adverse-selection loss. -/
theorem mmProfit_add_breakEvenFees (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε) :
    mmProfit P v
        (linearPrice p₀ (eqLambda σv σu σε)
          (noisySignal (linearStrategy v p₀ (eqBeta σv σu σε)) u ε))
        (linearStrategy v p₀ (eqBeta σv σu σε)) u +
      breakEvenFeeRate σv σu σε *
        totalExpectedVolume P (linearStrategy v p₀ (eqBeta σv σu σε)) u = 0 := by
  rw [breakEvenFeeRate_eq_abs_mmProfit_div_volume h]
  have hvol : 0 < totalExpectedVolume P (linearStrategy v p₀ (eqBeta σv σu σε)) u := by
    rw [totalExpectedVolume_eq h]
    have hpi : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)
    have hσu : 0 < σu := h.sigmaU_pos
    have hr : 0 < √(σu ^ 2 + σε ^ 2) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [div_mul_cancel₀ _ hvol.ne', abs_of_nonpos (mmProfit_nonpos h)]
  ring

/-- Full welfare neutrality package for any linear equilibrium `(β, lam)` under the
volume-proportional break-even fee rate. -/
theorem welfare_neutrality_of_isLinearEquilibrium
    (h : IsNoisyKylePrimitives P v u ε p₀ σv σu σε)
    {β lam : ℝ} (heq : IsLinearEquilibrium P v u ε p₀ β lam) :
    informedProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) -
      breakEvenFeeRate σv σu σε * (∫ ω, |linearStrategy v p₀ β ω| ∂P) = σv * σu / 2 ∧
    noiseProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε)) u -
      breakEvenFeeRate σv σu σε * (∫ ω, |u ω| ∂P) = -(σv * σu) / 2 ∧
    mmProfit P v
        (linearPrice p₀ lam (noisySignal (linearStrategy v p₀ β) u ε))
        (linearStrategy v p₀ β) u +
      breakEvenFeeRate σv σu σε * totalExpectedVolume P (linearStrategy v p₀ β) u = 0 := by
  rcases (isLinearEquilibrium_iff h β lam).1 heq with ⟨rfl, rfl⟩
  exact ⟨informedProfit_net_of_fees h, noiseProfit_net_of_fees h,
    mmProfit_add_breakEvenFees h⟩

end VolumeNeutrality

end Papers.arxiv_2605_15746

end
