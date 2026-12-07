module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08111.BranchExistence
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Explicit Bogomol'nyi Branches (`σ = 1, 1/2`) and Kruglov Limits

This module formalizes Section 5.1 and Sections 2 / 6 of Prasetyo--Ubaydillah--Ramadhan
(`arXiv:2609.08111v5`) on the closed-form Bogomol'nyi auxiliary variable `Y(f)`, gauge-field
ratio `a'/r`, and Higgs potential `V(f)` for the Maxwell (`σ = 1`) and Born--Infeld (`σ = 1/2`)
limits, together with smoothness, derivative consistency `V'(f) = 2 f (a'/r)`, Fig. 1 potential
shape and `β`-monotonicity, critical cusp and domain termination at `β = 1 / e^2`, `β → 0⁺`
Maxwell--Higgs limits, BPS stressless / Euler--Lagrange sufficiency, and the Kruglov Lagrangian
limits (`σ = 1`, `σ = 1/2`, covariant purely electric bound, and `σ → ∞` exponential
electrodynamics).

## Main declarations

* `maxwellY`, `maxwellGaugeRatio`, `maxwellPotential`, `one_le_maxwellY`,
  `constitutivePhi_maxwellY`, `maxwell_gaugeRatio_eq`, `bpsPotentialOfY_maxwellY`,
  `hasDerivAt_maxwellPotential`: Section 5.1 Maxwell (`σ = 1`) branch.
* `bornInfeldY`, `bornInfeldGaugeRatio`, `bornInfeldPotential`,
  `bornInfeld_sq_lt_one_of_mem_Icc`, `bornInfeld_radicand_pos_of_mem_Icc`, `one_le_bornInfeldY`,
  `one_le_bornInfeldY_of_mem_Icc`, `constitutivePhi_bornInfeldY`, `bornInfeld_gaugeRatio_eq`,
  `bpsPotentialOfY_bornInfeldY`, `hasDerivAt_bornInfeldPotential`,
  `tendsto_bornInfeldGaugeRatio_zero`, `tendsto_bornInfeldPotential_zero`,
  `bornInfeldPotential_one`, `bornInfeldPotential_neg_one`, `bornInfeldPotential_nonneg`,
  `strictMonoOn_bornInfeldPotential_beta`, `strictMonoOn_bornInfeldPotential_zero_beta`,
  `maxwellPotential_lt_bornInfeldPotential`, `contDiffOn_bornInfeldPotential_Icc`,
  `not_differentiableAt_bornInfeldPotential_critical_zero`,
  `bornInfeld_critical_domain_boundary`: Section 5.1 Born--Infeld (`σ = 1/2`) branch, `[0, 1]`
  domain positivity, Fig. 1 potential properties and critical cusp at `β = 1 / e^2`, and
  `β → 0⁺` limit to Maxwell--Higgs.
* `kruglovLagrangian_sigma_one`, `kruglovLagrangian_sigma_half_bornInfeld`,
  `kruglovLagrangian_electricField_bound`, `kruglovLagrangian_pureElectric_radicand_nonneg_iff`,
  `kruglovLagrangian_pureElectric_abs_bound_iff`, `tendsto_kruglovLagrangian_atTop_exponential`,
  `tendsto_kruglovLagrangian_gaugeChoice_atTop_exponential`: Section 2 and Section 6 limits.
* `maxwell_bps_implies_stressless_and_eulerLagrange`,
  `bornInfeld_bps_implies_stressless_and_eulerLagrange`: stressless and radial Euler--Lagrange
  sufficiency for the explicit `σ = 1` and `σ = 1/2` BPS systems.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 2 / Section 6 (`\label{sec2}`, `\label{sec6}`): Kruglov limits and purely electric
    bound (`main.tex:149`).
  - Section 5.1 (`\label{sec5:maxwellBI}`, Fig. 1 `\label{fig:Vsigma1p2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Filter
open scoped ContDiff Topology

/-! ### Section 5.1: Maxwell (`σ = 1`) and Born--Infeld (`σ = 1/2`) Limits -/

/-- Auxiliary gauge variable `Y` in the Maxwell--Higgs (`σ = 1`) limit. -/
def maxwellY (β e f : ℝ) : ℝ :=
  1 + (β * e ^ 2 / 2) * (f ^ 2 - 1) ^ 2

/-- Definitional unfolding of `maxwellY`. -/
theorem maxwellY_def :
    maxwellY = fun β e f : ℝ ↦ 1 + (β * e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `maxwellY`. -/
@[simp]
theorem maxwellY_apply (β e f : ℝ) :
    maxwellY β e f = 1 + (β * e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by rfl

/-- Gauge-field Bogomol'nyi ratio `a' / r` in the Maxwell--Higgs (`σ = 1`) limit. -/
def maxwellGaugeRatio (e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1)

/-- Definitional unfolding of `maxwellGaugeRatio`. -/
theorem maxwellGaugeRatio_def :
    maxwellGaugeRatio = fun e f : ℝ ↦ e ^ 2 * (f ^ 2 - 1) := by rfl

/-- Pointwise evaluation of `maxwellGaugeRatio`. -/
@[simp]
theorem maxwellGaugeRatio_apply (e f : ℝ) :
    maxwellGaugeRatio e f = e ^ 2 * (f ^ 2 - 1) := by rfl

/-- Mexican-hat BPS Higgs potential `V(f)` in the Maxwell--Higgs (`σ = 1`) limit. -/
def maxwellPotential (e f : ℝ) : ℝ :=
  (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2

/-- Definitional unfolding of `maxwellPotential`. -/
theorem maxwellPotential_def :
    maxwellPotential = fun e f : ℝ ↦ (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `maxwellPotential`. -/
@[simp]
theorem maxwellPotential_apply (e f : ℝ) :
    maxwellPotential e f = (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by rfl

/-- For `β ≥ 0`, the Maxwell auxiliary variable satisfies `1 ≤ maxwellY β e f`. -/
theorem one_le_maxwellY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    1 ≤ maxwellY β e f := by
  rw [maxwellY_apply]
  have hnonneg : 0 ≤ (β * e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by positivity
  linarith

/-- Constitutive relation `Φ(maxwellY β e f; 1) = G(f)`. -/
theorem constitutivePhi_maxwellY (β e f : ℝ) :
    constitutivePhi 1 (maxwellY β e f) = higgsSourceG β 1 e f := by
  rw [constitutivePhi_apply, maxwellY_apply, higgsSourceG_apply]
  have hexp : 2 * (1 : ℝ) - 2 = 0 := by norm_num
  rw [hexp, Real.rpow_zero]
  ring

/-- Gauge-field ratio `e^2 (f^2 - 1) Y^(1 - 1) = maxwellGaugeRatio e f` for `σ = 1`. -/
theorem maxwell_gaugeRatio_eq (β e f : ℝ) :
    e ^ 2 * (f ^ 2 - 1) * maxwellY β e f ^ (1 - (1 : ℝ)) = maxwellGaugeRatio e f := by
  rw [sub_self, Real.rpow_zero, mul_one, maxwellGaugeRatio_apply]

/-- BPS potential formula `bpsPotentialOfY β 1 (maxwellY β e f) = maxwellPotential e f`. -/
theorem bpsPotentialOfY_maxwellY {β : ℝ} (hβ : β ≠ 0) (e f : ℝ) :
    bpsPotentialOfY β 1 (maxwellY β e f) = maxwellPotential e f := by
  rw [bpsPotentialOfY_def, maxwellY_apply, maxwellPotential_apply]
  rw [Real.rpow_one, sub_self, Real.rpow_zero]
  field_simp [hβ]
  ring

/-- Derivative identity `d/df (maxwellPotential e f) = 2 f * maxwellGaugeRatio e f`. -/
theorem hasDerivAt_maxwellPotential (e f : ℝ) :
    HasDerivAt (maxwellPotential e) (2 * f * maxwellGaugeRatio e f) f := by
  have hfn : maxwellPotential e = fun x : ℝ ↦ (e ^ 2 / 2) * (x ^ 2 - 1) ^ 2 :=
    funext (maxwellPotential_apply e)
  rw [hfn, maxwellGaugeRatio_apply]
  have hf2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * f) f := by
    simpa using ((hasDerivAt_pow 2 f).sub_const 1)
  have hsq : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (2 * (f ^ 2 - 1) * (2 * f)) f := by
    simpa [mul_comm, mul_assoc] using hf2.fun_pow 2
  refine (hsq.const_mul (e ^ 2 / 2)).congr_deriv ?_
  ring

/-- Auxiliary gauge variable `Y` in the Born--Infeld (`σ = 1/2`) limit. -/
def bornInfeldY (β e f : ℝ) : ℝ :=
  (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)⁻¹

/-- Definitional unfolding of `bornInfeldY`. -/
theorem bornInfeldY_def :
    bornInfeldY = fun β e f : ℝ ↦ (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `bornInfeldY`. -/
@[simp]
theorem bornInfeldY_apply (β e f : ℝ) :
    bornInfeldY β e f = (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)⁻¹ := by rfl

/-- Gauge-field ratio `a' / r` in the Born--Infeld (`σ = 1/2`) limit. -/
def bornInfeldGaugeRatio (β e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1) / Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)

/-- Definitional unfolding of `bornInfeldGaugeRatio`. -/
theorem bornInfeldGaugeRatio_def :
    bornInfeldGaugeRatio = fun β e f : ℝ ↦
      e ^ 2 * (f ^ 2 - 1) / Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) := by rfl

/-- Pointwise evaluation of `bornInfeldGaugeRatio`. -/
@[simp]
theorem bornInfeldGaugeRatio_apply (β e f : ℝ) :
    bornInfeldGaugeRatio β e f =
      e ^ 2 * (f ^ 2 - 1) / Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) := by rfl

/-- BPS Higgs potential `V(f)` in the Born--Infeld (`σ = 1/2`) limit. -/
def bornInfeldPotential (β e f : ℝ) : ℝ :=
  (1 / β) * (1 - Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2))

/-- Definitional unfolding of `bornInfeldPotential`. -/
theorem bornInfeldPotential_def :
    bornInfeldPotential = fun β e f : ℝ ↦
      (1 / β) * (1 - Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)) := by rfl

/-- Pointwise evaluation of `bornInfeldPotential`. -/
@[simp]
theorem bornInfeldPotential_apply (β e f : ℝ) :
    bornInfeldPotential β e f =
      (1 / β) * (1 - Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)) := by rfl

/-- On `f ∈ [0, 1]` with `e ≠ 0` and `0 ≤ β < 1 / e^2`, `β e^2 (f^2 - 1)^2 < 1`. -/
theorem bornInfeld_sq_lt_one_of_mem_Icc {β e f : ℝ} (hβ0 : 0 ≤ β) (he : e ≠ 0)
    (hβ1 : β < 1 / e ^ 2) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    β * e ^ 2 * (f ^ 2 - 1) ^ 2 < 1 := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hbe2 : β * e ^ 2 < 1 := by
    have h := (lt_div_iff₀ he2).mp hβ1
    simpa [one_div] using h
  have hsq : f ^ 2 ≤ 1 := by nlinarith [hf.1, hf.2]
  have h0 : 0 ≤ f ^ 2 := sq_nonneg f
  have hbound : (f ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
  have hle : β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ β * e ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hbound (mul_nonneg hβ0 he2.le)
  linarith

/-- On `f ∈ [0, 1]` with `e ≠ 0` and `0 ≤ β < 1 / e^2`, the Born--Infeld radicand is positive. -/
theorem bornInfeld_radicand_pos_of_mem_Icc {β e f : ℝ} (hβ0 : 0 ≤ β) (he : e ≠ 0)
    (hβ1 : β < 1 / e ^ 2) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by
  linarith [bornInfeld_sq_lt_one_of_mem_Icc hβ0 he hβ1 hf]

/-- For `β ≥ 0` and `β e^2 (f^2 - 1)^2 < 1`, `1 ≤ bornInfeldY β e f`. -/
theorem one_le_bornInfeldY {β e f : ℝ} (hβ : 0 ≤ β)
    (hdom : β * e ^ 2 * (f ^ 2 - 1) ^ 2 < 1) :
    1 ≤ bornInfeldY β e f := by
  rw [bornInfeldY_apply]
  have hpos : 0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by linarith
  have hle : 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
    linarith
  exact (one_le_inv₀ hpos).mpr hle

/-- On `f ∈ [0, 1]` with `e ≠ 0` and `0 ≤ β < 1 / e^2`, `1 ≤ bornInfeldY β e f`. -/
theorem one_le_bornInfeldY_of_mem_Icc {β e f : ℝ} (hβ0 : 0 ≤ β) (he : e ≠ 0)
    (hβ1 : β < 1 / e ^ 2) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ bornInfeldY β e f :=
  one_le_bornInfeldY hβ0 (bornInfeld_sq_lt_one_of_mem_Icc hβ0 he hβ1 hf)

/-- Constitutive relation `Φ(bornInfeldY β e f; 1/2) = G(f)`. -/
theorem constitutivePhi_bornInfeldY {β e f : ℝ}
    (hdom : 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≠ 0) :
    constitutivePhi (1 / 2) (bornInfeldY β e f) = higgsSourceG β (1 / 2) e f := by
  have hYne : bornInfeldY β e f ≠ 0 := by
    rw [bornInfeldY_apply]
    exact inv_ne_zero hdom
  rw [constitutivePhi_half hYne, bornInfeldY_apply, inv_inv, higgsSourceG_apply]
  ring

/-- Gauge-field ratio `e^2 (f^2 - 1) Y^(1 - 1/2) = bornInfeldGaugeRatio β e f` for `σ = 1/2`. -/
theorem bornInfeld_gaugeRatio_eq {β e f : ℝ}
    (hdom : 0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) :
    e ^ 2 * (f ^ 2 - 1) * bornInfeldY β e f ^ (1 - (1 / 2 : ℝ)) =
      bornInfeldGaugeRatio β e f := by
  set d : ℝ := 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2
  have hexp : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [bornInfeldY_apply, bornInfeldGaugeRatio_apply, hexp]
  change e ^ 2 * (f ^ 2 - 1) * (d⁻¹) ^ (1 / 2 : ℝ) = e ^ 2 * (f ^ 2 - 1) / Real.sqrt d
  rw [Real.inv_rpow hdom.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- BPS potential formula `bpsPotentialOfY β (1/2) (bornInfeldY β e f) =
bornInfeldPotential β e f` for `β ≠ 0`. -/
theorem bpsPotentialOfY_bornInfeldY {β e f : ℝ} (hβ : β ≠ 0)
    (hdom : 0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) :
    bpsPotentialOfY β (1 / 2) (bornInfeldY β e f) = bornInfeldPotential β e f := by
  set d : ℝ := 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2
  rw [bpsPotentialOfY_def, bornInfeldY_apply, bornInfeldPotential_apply]
  have h1 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have h2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h3 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  change ((2 * (1 / 2 : ℝ) - 1) * (d⁻¹) ^ (1 / 2 : ℝ) -
      2 * (1 / 2 : ℝ) * (d⁻¹) ^ ((1 / 2 : ℝ) - 1) + 1) / β =
    (1 / β) * (1 - Real.sqrt d)
  rw [h1, zero_mul, zero_sub, h2, one_mul, h3, Real.rpow_neg (inv_nonneg.mpr hdom.le),
    Real.inv_rpow hdom.le, inv_inv, ← Real.sqrt_eq_rpow]
  field_simp [hβ]; ring

/-- Derivative identity `d/df (bornInfeldPotential β e f) = 2 f * bornInfeldGaugeRatio β e f`
under `β ≠ 0` and positivity of the Born--Infeld radicand. -/
theorem hasDerivAt_bornInfeldPotential {β e f : ℝ} (hβ : β ≠ 0)
    (hdom : 0 < 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) :
    HasDerivAt (bornInfeldPotential β e) (2 * f * bornInfeldGaugeRatio β e f) f := by
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 - β * e ^ 2 * (x ^ 2 - 1) ^ 2) f := by fun_prop
  have hdom_nhds : ∀ᶠ x in 𝓝 f, 0 < 1 - β * e ^ 2 * (x ^ 2 - 1) ^ 2 :=
    hcont.tendsto.eventually (Ioi_mem_nhds hdom)
  have hYpos : 0 < bornInfeldY β e f := by
    rw [bornInfeldY_apply]
    exact inv_pos.mpr hdom
  have hYdiff : DifferentiableAt ℝ (bornInfeldY β e) f := by
    have hfn : bornInfeldY β e = fun x : ℝ ↦ (1 - β * e ^ 2 * (x ^ 2 - 1) ^ 2)⁻¹ :=
      funext (bornInfeldY_apply β e)
    rw [hfn]
    have hpoly : DifferentiableAt ℝ (fun x : ℝ ↦ 1 - β * e ^ 2 * (x ^ 2 - 1) ^ 2) f := by
      fun_prop
    exact hpoly.inv hdom.ne'
  have hrel : ∀ᶠ x in 𝓝 f,
      constitutivePhi (1 / 2) (bornInfeldY β e x) = higgsSourceG β (1 / 2) e x :=
    hdom_nhds.mono fun _ hx ↦ constitutivePhi_bornInfeldY hx.ne'
  have hVeq : ∀ᶠ x in 𝓝 f,
      bornInfeldPotential β e x = bpsPotentialOfY β (1 / 2) (bornInfeldY β e x) :=
    hdom_nhds.mono fun _ hx ↦ (bpsPotentialOfY_bornInfeldY hβ hx).symm
  have hd := hasDerivAt_of_bpsPotentialOfY hβ (by norm_num) hYpos hYdiff hrel hVeq
  rwa [bornInfeld_gaugeRatio_eq hdom] at hd

/-- As `β → 0⁺`, `bornInfeldGaugeRatio β e f` tends to `maxwellGaugeRatio e f`. -/
theorem tendsto_bornInfeldGaugeRatio_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ bornInfeldGaugeRatio β e f) (𝓝[>] 0)
      (𝓝 (maxwellGaugeRatio e f)) := by
  have hfn : (fun β ↦ bornInfeldGaugeRatio β e f) =
      fun β ↦ e ^ 2 * (f ^ 2 - 1) / Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) :=
    funext fun β ↦ bornInfeldGaugeRatio_apply β e f
  rw [hfn, maxwellGaugeRatio_apply]
  have hcont : Continuous (fun β : ℝ ↦ 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) := by fun_prop
  have hrad : Filter.Tendsto (fun β : ℝ ↦ 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt : Filter.Tendsto (fun β : ℝ ↦ Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hrad
  have hdiv : Filter.Tendsto
      (fun β ↦ e ^ 2 * (f ^ 2 - 1) / Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (e ^ 2 * (f ^ 2 - 1) / 1)) :=
    Filter.Tendsto.div (tendsto_const_nhds (x := e ^ 2 * (f ^ 2 - 1))) hsqrt one_ne_zero
  simpa using hdiv

/-- As `β → 0⁺`, `bornInfeldPotential β e f` tends to `maxwellPotential e f`. -/
theorem tendsto_bornInfeldPotential_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ bornInfeldPotential β e f) (𝓝[>] 0) (𝓝 (maxwellPotential e f)) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  have hcont : Continuous (fun β : ℝ ↦ 1 - β * c) := by fun_prop
  have hrad : Filter.Tendsto (fun β : ℝ ↦ 1 - β * c) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), 0 < 1 - β * c :=
    hrad.eventually (Ioi_mem_nhds one_pos)
  have hev : (fun β ↦ bornInfeldPotential β e f) =ᶠ[𝓝[>] (0 : ℝ)]
      fun β ↦ c / (1 + Real.sqrt (1 - β * c)) := by
    filter_upwards [self_mem_nhdsWithin, hpos] with β hβ0 h1
    have hβne : β ≠ 0 := hβ0.ne'
    have hs : Real.sqrt (1 - β * c) ^ 2 = 1 - β * c := Real.sq_sqrt h1.le
    have hden : 1 + Real.sqrt (1 - β * c) ≠ 0 := by
      have : 0 ≤ Real.sqrt (1 - β * c) := Real.sqrt_nonneg _
      linarith
    rw [bornInfeldPotential_apply]
    have hbc : β * e ^ 2 * (f ^ 2 - 1) ^ 2 = β * c := by dsimp [c]; ring
    rw [hbc]
    field_simp [hβne, hden]
    nlinarith [hs]
  have hsqrt : Filter.Tendsto (fun β : ℝ ↦ 1 + Real.sqrt (1 - β * c)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have ht := (Real.continuous_sqrt.tendsto 1).comp hrad
    simpa [Function.comp_def, one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ht
  have hlim : Filter.Tendsto (fun β : ℝ ↦ c / (1 + Real.sqrt (1 - β * c)))
      (𝓝[>] (0 : ℝ)) (𝓝 (maxwellPotential e f)) := by
    rw [maxwellPotential_apply]
    have hdiv : c / 2 = (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by dsimp [c]; ring
    rw [← hdiv]
    exact Filter.Tendsto.div (tendsto_const_nhds (x := c)) hsqrt (by norm_num)
  exact hlim.congr' hev.symm

/-- Vacuum zero at `f = 1`: `bornInfeldPotential β e 1 = 0`. -/
theorem bornInfeldPotential_one (β e : ℝ) :
    bornInfeldPotential β e 1 = 0 := by
  simp [bornInfeldPotential_apply]

/-- Vacuum zero at `f = -1`: `bornInfeldPotential β e (-1) = 0`. -/
theorem bornInfeldPotential_neg_one (β e : ℝ) :
    bornInfeldPotential β e (-1) = 0 := by
  simp [bornInfeldPotential_apply]

/-- Global nonnegativity of the Born--Infeld BPS potential for `β ≥ 0`. -/
theorem bornInfeldPotential_nonneg {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    0 ≤ bornInfeldPotential β e f := by
  rw [bornInfeldPotential_apply]
  have hle : 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
    linarith
  have hsq : Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hle
  exact mul_nonneg (one_div_nonneg.mpr hβ) (sub_nonneg.mpr hsq)

private lemma bornInfeldPotential_eq_div {β e f : ℝ} (hβ : 0 < β)
    (hdom : β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1) :
    bornInfeldPotential β e f =
      e ^ 2 * (f ^ 2 - 1) ^ 2 / (1 + Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)) := by
  have hs : Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) ^ 2 =
      1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2 := Real.sq_sqrt (by linarith)
  have hden : 1 + Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) ≠ 0 := by
    linarith [Real.sqrt_nonneg (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)]
  rw [bornInfeldPotential_apply]
  field_simp [hβ.ne', hden]
  nlinarith [hs]

/-- On `β ∈ (0, 1 / (e^2 (f^2 - 1)^2)]` with `e ≠ 0` and `f^2 ≠ 1`, the Born--Infeld BPS
potential `bornInfeldPotential β e f` is strictly increasing in `β` (`Fig. 1`). -/
theorem strictMonoOn_bornInfeldPotential_beta {e f : ℝ} (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    StrictMonoOn (fun β ↦ bornInfeldPotential β e f)
      (Set.Ioc 0 (1 / (e ^ 2 * (f ^ 2 - 1) ^ 2))) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  have hc : 0 < c := mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hf))
  have hdom₁ : β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1 := by
    have h := (le_div_iff₀ hc).mp hβ₁.2
    linarith [show β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 = β₁ * c by dsimp [c]; ring]
  have hdom₂ : β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1 := by
    have h := (le_div_iff₀ hc).mp hβ₂.2
    linarith [show β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 = β₂ * c by dsimp [c]; ring]
  dsimp only
  rw [bornInfeldPotential_eq_div hβ₁.1 hdom₁, bornInfeldPotential_eq_div hβ₂.1 hdom₂]
  have hbc₁ : β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 = β₁ * c := by dsimp [c]; ring
  have hbc₂ : β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 = β₂ * c := by dsimp [c]; ring
  have hce : e ^ 2 * (f ^ 2 - 1) ^ 2 = c := rfl
  rw [hbc₁, hbc₂, hce]
  have hlt_c : β₁ * c < β₂ * c := mul_lt_mul_of_pos_right hlt hc
  have hdom₂' : β₂ * c ≤ 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - β₂ * c) < Real.sqrt (1 - β₁ * c) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact div_lt_div_of_pos_left hc (by linarith [Real.sqrt_nonneg (1 - β₂ * c)]) (by linarith)

/-- On `β ∈ (0, 1 / e^2]` with `e ≠ 0`, the central barrier height `bornInfeldPotential β e 0`
is strictly increasing in `β` (`Fig. 1`, rising from `e^2 / 2` toward `e^2`). -/
theorem strictMonoOn_bornInfeldPotential_zero_beta {e : ℝ} (he : e ≠ 0) :
    StrictMonoOn (fun β ↦ bornInfeldPotential β e 0) (Set.Ioc 0 (1 / e ^ 2)) := by
  have h := strictMonoOn_bornInfeldPotential_beta he (by norm_num : (0 : ℝ) ^ 2 ≠ 1)
  rwa [show ((0 : ℝ) ^ 2 - 1) ^ 2 = 1 by norm_num, mul_one] at h

/-- Strict super-Maxwellian domination (`Fig. 1`): for `β > 0`, `e ≠ 0`, `f^2 ≠ 1`, and
`β e^2 (f^2 - 1)^2 ≤ 1`, `maxwellPotential e f < bornInfeldPotential β e f`. -/
theorem maxwellPotential_lt_bornInfeldPotential {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hdom : β * e ^ 2 * (f ^ 2 - 1) ^ 2 ≤ 1) (hf : f ^ 2 ≠ 1) :
    maxwellPotential e f < bornInfeldPotential β e f := by
  have hc : 0 < e ^ 2 * (f ^ 2 - 1) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hf))
  have hbc_pos : 0 < β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rw [mul_assoc]; exact mul_pos hβ hc
  have hsqrt_lt : Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) (show 1 - β * e ^ 2 * (f ^ 2 -
      1) ^ 2 < 1 by linarith)
  rw [bornInfeldPotential_eq_div hβ hdom, maxwellPotential_apply,
    show (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 = e ^ 2 * (f ^ 2 - 1) ^ 2 / 2 by ring]
  exact div_lt_div_of_pos_left hc (by linarith [Real.sqrt_nonneg (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)])
    (by linarith)

/-- Smoothness of `bornInfeldPotential β e` on `[0, 1]` for `0 < β < 1 / e^2` (`e ≠ 0`). -/
theorem contDiffOn_bornInfeldPotential_Icc {β e : ℝ} (hβ0 : 0 < β) (he : e ≠ 0)
    (hβ1 : β < 1 / e ^ 2) :
    ContDiffOn ℝ ∞ (bornInfeldPotential β e) (Set.Icc 0 1) := by
  rw [show bornInfeldPotential β e = fun f : ℝ ↦
      (1 / β) * (1 - Real.sqrt (1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2)) from
    funext fun f ↦ bornInfeldPotential_apply β e f]
  have hrad : ContDiff ℝ ∞ (fun f : ℝ ↦ 1 - β * e ^ 2 * (f ^ 2 - 1) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 2))
  refine contDiffOn_const.mul (contDiffOn_const.sub fun f hf ↦ ?_)
  have hpos := bornInfeld_radicand_pos_of_mem_Icc hβ0.le he hβ1 hf
  exact ((Real.contDiffAt_sqrt hpos.ne').comp f hrad.contDiffAt).contDiffWithinAt

/-- At the critical coupling `β = 1 / e^2` (`e ≠ 0`), `bornInfeldPotential (1 / e^2) e` develops a
non-differentiable cusp at `f = 0` (`Fig. 1`). -/
theorem not_differentiableAt_bornInfeldPotential_critical_zero {e : ℝ} (he : e ≠ 0) :
    ¬ DifferentiableAt ℝ (bornInfeldPotential (1 / e ^ 2) e) 0 := by
  intro hdiff
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hV : ∀ f : ℝ,
      bornInfeldPotential (1 / e ^ 2) e f = e ^ 2 * (1 - |f| * Real.sqrt (2 - f ^ 2)) := by
    intro f
    have hrad : 1 - (1 / e ^ 2) * e ^ 2 * (f ^ 2 - 1) ^ 2 = f ^ 2 * (2 - f ^ 2) := by
      field_simp [he2]; ring
    rw [bornInfeldPotential_apply, one_div_one_div, hrad, Real.sqrt_mul (sq_nonneg f),
      Real.sqrt_sq_eq_abs]
  have hV0 : bornInfeldPotential (1 / e ^ 2) e 0 = e ^ 2 := by rw [hV]; simp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hcont : Continuous (fun f : ℝ ↦ e ^ 2 * Real.sqrt (2 - f ^ 2)) := by fun_prop
  have hpos_lim : Filter.Tendsto (slope (bornInfeldPotential (1 / e ^ 2) e) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (-(e ^ 2 * Real.sqrt 2))) := by
    have hev : slope (bornInfeldPotential (1 / e ^ 2) e) 0 =ᶠ[𝓝[>] (0 : ℝ)]
        fun f ↦ -(e ^ 2 * Real.sqrt (2 - f ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      rw [slope_def_field, hV, hV0, sub_zero, abs_of_pos hf]; field_simp [hf.ne']; ring
    refine Filter.Tendsto.congr' hev.symm (Filter.Tendsto.neg ?_)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg_lim : Filter.Tendsto (slope (bornInfeldPotential (1 / e ^ 2) e) 0) (𝓝[<] (0 : ℝ))
      (𝓝 (e ^ 2 * Real.sqrt 2)) := by
    have hev : slope (bornInfeldPotential (1 / e ^ 2) e) 0 =ᶠ[𝓝[<] (0 : ℝ)]
        fun f ↦ e ^ 2 * Real.sqrt (2 - f ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : f < 0)
      rw [slope_def_field, hV, hV0, sub_zero, abs_of_neg hf]; field_simp [hf.ne]; ring
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq : -(e ^ 2 * Real.sqrt 2) = e ^ 2 * Real.sqrt 2 :=
    (tendsto_nhds_unique hpos_lim
      (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))).trans
      (tendsto_nhds_unique
        (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)) hneg_lim)
  have hpos : 0 < e ^ 2 * Real.sqrt 2 := mul_pos (sq_pos_of_ne_zero he) (by positivity)
  linarith

/-- At the critical coupling `β = 1 / e^2` (`e ≠ 0`), the Born--Infeld radicand is nonnegative iff
`f^2 ≤ 2` (`|f| ≤ √2`, the `Fig. 1` domain boundary). -/
theorem bornInfeld_critical_domain_boundary {e : ℝ} (he : e ≠ 0) (f : ℝ) :
    0 ≤ 1 - (1 / e ^ 2) * e ^ 2 * (f ^ 2 - 1) ^ 2 ↔ f ^ 2 ≤ 2 := by
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hrad : 1 - (1 / e ^ 2) * e ^ 2 * (f ^ 2 - 1) ^ 2 = f ^ 2 * (2 - f ^ 2) := by
    field_simp [he2]; ring
  rw [hrad]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hneg : f ^ 2 * (2 - f ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · intro h
    exact mul_nonneg (sq_nonneg f) (by linarith)

/-! ### Kruglov Lagrangian Limits (Section 2 and Section 6) -/

/-- At `σ = 1`, the Kruglov Lagrangian reduces to Maxwell electrodynamics `-ℱ + (γ / 2) 𝒢^2`
(and to `-ℱ` when `𝒢 = 0`). -/
theorem kruglovLagrangian_sigma_one {β : ℝ} (hβ : β ≠ 0) (γ Fcal Gcal : ℝ) :
    kruglovLagrangian β γ 1 Fcal Gcal = -Fcal + (γ / 2) * Gcal ^ 2 ∧
      kruglovLagrangian β γ 1 Fcal 0 = -Fcal := by
  simp only [kruglovLagrangian_def, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · field_simp [hβ]; ring
  · field_simp [hβ]; ring

/-- At `σ = 1/2` and `β = γ` with `β ≠ 0`, the Kruglov Lagrangian reduces to Born--Infeld
electrodynamics `(1 / β) (1 - √(1 + 2 β ℱ - β^2 𝒢^2))`. -/
theorem kruglovLagrangian_sigma_half_bornInfeld {β : ℝ} (hβ : β ≠ 0) (Fcal Gcal : ℝ) :
    kruglovLagrangian β β (1 / 2) Fcal Gcal =
      (1 / β) * (1 - Real.sqrt (1 + 2 * β * Fcal - β ^ 2 * Gcal ^ 2)) := by
  rw [kruglovLagrangian_def, ← Real.sqrt_eq_rpow]
  field_simp [hβ]

/-- Purely electric field bound (`main.tex:149`): for `β > 0` and `σ > 0`, the Kruglov radicand
with `ℱ = -E^2 / 2` and `𝒢 = 0` is nonnegative iff `E^2 ≤ 2 σ / β`. -/
theorem kruglovLagrangian_electricField_bound {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (E : ℝ) :
    0 ≤ 1 + β * (-(E ^ 2 / 2)) / σ - β * (β / (2 * σ)) * (0 : ℝ) ^ 2 / (2 * σ) ↔
      E ^ 2 ≤ 2 * σ / β := by
  have hid : 1 + β * (-(E ^ 2 / 2)) / σ - β * (β / (2 * σ)) * (0 : ℝ) ^ 2 / (2 * σ) =
      1 - β / (2 * σ) * E ^ 2 := by ring
  rw [hid, sub_nonneg, ← le_div_iff₀' (div_pos hβ (mul_pos two_pos hσ)), one_div, inv_div]

/-- Covariant purely electric field bound (`main.tex:149`): on `pureElectricA φE` with
`φE'(x 1) = -E` and `x 1 ≠ 0`, the Kruglov radicand is nonnegative iff `E^2 ≤ 2 σ / β`. -/
theorem kruglovLagrangian_pureElectric_radicand_nonneg_iff {β γ σ E : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) {φE : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hφ : HasDerivAt φE (-E) (x 1)) :
    0 ≤ 1 + β * maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (pureElectricA φE) x / σ -
        β * γ * (dualInvariantG cylMetricAt (pureElectricA φE) x) ^ 2 / (2 * σ) ↔
      E ^ 2 ≤ 2 * σ / β := by
  rw [maxwellInvariantF_pureElectric hφ, dualInvariantG_pureElectric hx hφ]
  have hid : 1 + β * (-(E ^ 2 / 2)) / σ - β * γ * (0 : ℝ) ^ 2 / (2 * σ) =
      1 - β / (2 * σ) * E ^ 2 := by ring
  rw [hid, sub_nonneg, ← le_div_iff₀' (div_pos hβ (mul_pos two_pos hσ)), one_div, inv_div]

/-- Covariant purely electric field amplitude bound (`main.tex:149`): on `pureElectricA φE` with
`φE'(x 1) = -E` and `x 1 ≠ 0`, the Kruglov radicand is nonnegative iff `|E| ≤ √(2 σ / β)`. -/
theorem kruglovLagrangian_pureElectric_abs_bound_iff {β γ σ E : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) {φE : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hφ : HasDerivAt φE (-E) (x 1)) :
    0 ≤ 1 + β * maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (pureElectricA φE) x / σ -
        β * γ * (dualInvariantG cylMetricAt (pureElectricA φE) x) ^ 2 / (2 * σ) ↔
      |E| ≤ Real.sqrt (2 * σ / β) := by
  rw [kruglovLagrangian_pureElectric_radicand_nonneg_iff hβ hσ hx hφ]
  have hnonneg : 0 ≤ 2 * σ / β := by positivity
  constructor
  · intro h
    calc |E| = Real.sqrt (E ^ 2) := (Real.sqrt_sq_eq_abs E).symm
      _ ≤ Real.sqrt (2 * σ / β) := Real.sqrt_le_sqrt h
  · intro h
    calc E ^ 2 = |E| ^ 2 := (sq_abs E).symm
      _ ≤ (Real.sqrt (2 * σ / β)) ^ 2 := by gcongr
      _ = 2 * σ / β := Real.sq_sqrt hnonneg

private lemma tendsto_one_add_rpow_exp {t : ℝ → ℝ} {L : ℝ}
    (ht : Filter.Tendsto t Filter.atTop (𝓝 0))
    (hmul : Filter.Tendsto (fun σ : ℝ ↦ σ * t σ) Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun σ : ℝ ↦ (1 + t σ) ^ σ) Filter.atTop (𝓝 (Real.exp L)) := by
  let q : ℝ → ℝ := fun u ↦ if u = 0 then 1 else Real.log (1 + u) / u
  have hlog : HasDerivAt Real.log 1 (1 : ℝ) := by
    simpa using Real.hasDerivAt_log one_ne_zero
  have hslope : Filter.Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [one_add_one_eq_two, div_eq_inv_mul] using hlog.tendsto_slope_zero
  have hq_lim : Filter.Tendsto q (𝓝 (0 : ℝ)) (𝓝 1) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε with ⟨δ, hδ, hmem⟩
    refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · simpa [q, hu0] using hε
    · simpa [q, hu0] using hmem hu0 hu
  have hpos : ∀ᶠ σ : ℝ in Filter.atTop, 0 < 1 + t σ := by
    have ht1 : Filter.Tendsto (fun σ : ℝ ↦ 1 + t σ) Filter.atTop (𝓝 1) := by
      simpa using ht.const_add 1
    exact ht1.eventually (Ioi_mem_nhds one_pos)
  have hev : (fun σ : ℝ ↦ (1 + t σ) ^ σ) =ᶠ[Filter.atTop]
      fun σ ↦ Real.exp ((σ * t σ) * q (t σ)) := by
    filter_upwards [hpos] with σ hσ
    rw [Real.rpow_def_of_pos hσ]
    have hlog_eq : Real.log (1 + t σ) = t σ * q (t σ) := by
      by_cases h0 : t σ = 0
      · simp [h0]
      · dsimp [q]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        field_simp [h0]
    rw [hlog_eq]
    ring_nf
  have hlim : Filter.Tendsto (fun σ : ℝ ↦ Real.exp ((σ * t σ) * q (t σ)))
      Filter.atTop (𝓝 (Real.exp (L * 1))) :=
    (Real.continuous_exp.tendsto (L * 1)).comp (hmul.mul (hq_lim.comp ht))
  rw [mul_one] at hlim
  exact hlim.congr' hev.symm

/-- Exponential electrodynamics limit as `σ → ∞` for fixed `γ` and `β ≠ 0`:
`kruglovLagrangian β γ σ ℱ 𝒢 → (1 / β) (1 - exp (β ℱ - β γ 𝒢^2 / 2))`. -/
theorem tendsto_kruglovLagrangian_atTop_exponential {β : ℝ} (hβ : β ≠ 0) (γ Fcal Gcal : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ kruglovLagrangian β γ σ Fcal Gcal) Filter.atTop
      (𝓝 ((1 / β) * (1 - Real.exp (β * Fcal - β * γ * Gcal ^ 2 / 2)))) := by
  let a : ℝ := β * Fcal - β * γ * Gcal ^ 2 / 2
  have ht : Filter.Tendsto (fun σ : ℝ ↦ a / σ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hmul : Filter.Tendsto (fun σ : ℝ ↦ σ * (a / σ)) Filter.atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with σ hσ
    field_simp [hσ]
  have hrpow : Filter.Tendsto (fun σ : ℝ ↦ (1 + a / σ) ^ σ) Filter.atTop (𝓝 (Real.exp a)) :=
    tendsto_one_add_rpow_exp ht hmul
  have heq : (fun σ : ℝ ↦ kruglovLagrangian β γ σ Fcal Gcal) =
      fun σ ↦ (1 / β) * (1 - (1 + a / σ) ^ σ) := by
    ext σ
    have hrad : 1 + β * Fcal / σ - β * γ * Gcal ^ 2 / (2 * σ) = 1 + a / σ := by
      dsimp [a]; ring
    rw [kruglovLagrangian_def, mul_right_inj' (one_div_ne_zero hβ), hrad]
  rw [heq]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hrpow)

/-- Exponential electrodynamics limit as `σ → ∞` under the paper's coupling `γ = β / (2 σ)` for
`β ≠ 0`: `kruglovLagrangian β (β / (2 σ)) σ ℱ 𝒢 → (1 / β) (1 - exp (β ℱ))`. -/
theorem tendsto_kruglovLagrangian_gaugeChoice_atTop_exponential {β : ℝ} (hβ : β ≠ 0)
    (Fcal Gcal : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ kruglovLagrangian β (β / (2 * σ)) σ Fcal Gcal) Filter.atTop
      (𝓝 ((1 / β) * (1 - Real.exp (β * Fcal)))) := by
  let t : ℝ → ℝ := fun σ ↦ (β * Fcal) / σ - (β ^ 2 * Gcal ^ 2 / 4) / σ ^ 2
  have ht1 : Filter.Tendsto (fun σ : ℝ ↦ (β * Fcal) / σ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht2 : Filter.Tendsto (fun σ : ℝ ↦ (β ^ 2 * Gcal ^ 2 / 4) / σ ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht : Filter.Tendsto t Filter.atTop (𝓝 0) := by
    simpa [t] using ht1.sub ht2
  have hdiv : Filter.Tendsto (fun σ : ℝ ↦ (β ^ 2 * Gcal ^ 2 / 4) / σ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hmul : Filter.Tendsto (fun σ : ℝ ↦ σ * t σ) Filter.atTop (𝓝 (β * Fcal)) := by
    have hlim : Filter.Tendsto (fun σ : ℝ ↦ β * Fcal - (β ^ 2 * Gcal ^ 2 / 4) / σ)
        Filter.atTop (𝓝 (β * Fcal - 0)) := tendsto_const_nhds.sub hdiv
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with σ hσ
    dsimp [t]; field_simp [hσ]
  have hrpow : Filter.Tendsto (fun σ : ℝ ↦ (1 + t σ) ^ σ) Filter.atTop
      (𝓝 (Real.exp (β * Fcal))) := tendsto_one_add_rpow_exp ht hmul
  have heq : (fun σ : ℝ ↦ kruglovLagrangian β (β / (2 * σ)) σ Fcal Gcal) =
      fun σ ↦ (1 / β) * (1 - (1 + t σ) ^ σ) := by
    ext σ
    have hrad : 1 + β * Fcal / σ - β * (β / (2 * σ)) * Gcal ^ 2 / (2 * σ) = 1 + t σ := by
      dsimp [t]; ring
    rw [kruglovLagrangian_def, mul_right_inj' (one_div_ne_zero hβ), hrad]
  rw [heq]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hrpow)

/-! ### BPS Stressless and Euler--Lagrange Sufficiency (`σ ∈ {1, 1/2}`) -/

/-- Stressless and radial Euler--Lagrange sufficiency for the Maxwell (`σ = 1`) BPS system. -/
theorem maxwell_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0) {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = maxwellGaugeRatio e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ 1 e (maxwellPotential e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ 1 e (maxwellPotential e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ 1 e (maxwellPotential e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
          μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D (higgsRadialLagrangian β 1 e (maxwellPotential e) a (deriv a))
        f r = 0 ∧
      TauCeti.eulerLagrange1D (gaugeRadialLagrangian β 1 e (maxwellPotential e) f (deriv f))
        a r = 0 := by
  have haux : ∀ s ∈ Set.Ioi (0 : ℝ), auxY β 1 e (deriv a s) s = maxwellY β e (f s) := by
    intro s hs
    rw [auxY_def, show deriv a s ^ 2 / (2 * (e * s) ^ 2) = (deriv a s / s) ^ 2 / (2 * e ^ 2) by
      field_simp [he, hs.ne'], ha_bps s hs, maxwellGaugeRatio_apply, maxwellY_apply]
    field_simp [he]
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' one_ne_zero he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps
      (by rw [maxwellGaugeRatio_def]; fun_prop) (hf_bps r hr).continuousAt)
    (fun s hs ↦ by rw [haux s hs]; exact lt_of_lt_of_le one_pos (one_le_maxwellY hβ.le e (f s)))
    (fun s hs ↦ by rw [haux s hs, maxwell_gaugeRatio_eq]; exact ha_bps s hs)
    (fun s hs ↦ by rw [haux s hs, bpsPotentialOfY_maxwellY hβ.ne'])
    ((hasDerivAt_maxwellPotential e (f r)).congr_deriv (by rw [ha_bps r hr]))

/-- Stressless and radial Euler--Lagrange sufficiency for the Born--Infeld (`σ = 1/2`) BPS system
on profiles inside the positive-radicand domain `1 - β e^2 (f(s)^2 - 1)^2 > 0`. -/
theorem bornInfeld_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0) {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hdom : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < 1 - β * e ^ 2 * (f s ^ 2 - 1) ^ 2)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = bornInfeldGaugeRatio β e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (1 / 2) e (bornInfeldPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (1 / 2) e (bornInfeldPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ (1 / 2) e (bornInfeldPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
          μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D
        (higgsRadialLagrangian β (1 / 2) e (bornInfeldPotential β e) a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D
        (gaugeRadialLagrangian β (1 / 2) e (bornInfeldPotential β e) f (deriv f)) a r = 0 := by
  have haux : ∀ s ∈ Set.Ioi (0 : ℝ), auxY β (1 / 2) e (deriv a s) s = bornInfeldY β e (f s) := by
    intro s hs
    have hd := hdom s hs
    rw [auxY_def, show deriv a s ^ 2 / (2 * (e * s) ^ 2) = (deriv a s / s) ^ 2 / (2 * e ^ 2) by
      field_simp [he, hs.ne'], ha_bps s hs, bornInfeldGaugeRatio_apply, bornInfeldY_apply,
      div_pow, Real.sq_sqrt hd.le]
    field_simp [he, hd.ne']; ring
  have hGcont : ContinuousAt (bornInfeldGaugeRatio β e) (f r) := by
    rw [bornInfeldGaugeRatio_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_pos.mpr (hdom r hr)).ne'
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' (by norm_num) he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps hGcont (hf_bps r hr).continuousAt)
    (fun s hs ↦ by rw [haux s hs, bornInfeldY_apply]; exact inv_pos.mpr (hdom s hs))
    (fun s hs ↦ by rw [haux s hs, bornInfeld_gaugeRatio_eq (hdom s hs)]; exact ha_bps s hs)
    (fun s hs ↦ by rw [haux s hs, bpsPotentialOfY_bornInfeldY hβ.ne' (hdom s hs)])
    ((hasDerivAt_bornInfeldPotential hβ.ne' (hdom r hr)).congr_deriv (by rw [ha_bps r hr]))

end Papers.arxiv_2609_08111
end
