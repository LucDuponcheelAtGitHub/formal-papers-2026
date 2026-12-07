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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_08111.BranchExistence
public import Papers.arxiv_2609_08111.ExplicitCases

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# The Explicit `σ = 3/4` Bogomol'nyi Branch (Section 5.2)

This module formalizes Section 5.2 (`σ = 3/4`) of Prasetyo--Ubaydillah--Ramadhan
(`arXiv:2609.08111v5`) under standard Lean axioms, constructing the closed-form auxiliary
variable `threeFourthsY`, gauge-field ratio `threeFourthsGaugeRatio`, and BPS Higgs potential
`threeFourthsPotential`, together with smoothness, derivative compatibility, `β → 0⁺` asymptotic
expansions, vacuum zeros and global nonnegativity, Fig. 2 super-Maxwellian domination and
`β`-monotonicity, and stressless / radial Euler--Lagrange sufficiency.

## Main declarations

* `threeFourthsU`, `threeFourthsY`, `threeFourthsGaugeRatio`, `threeFourthsPotential`:
  closed-form `σ = 3/4` auxiliary functions, gauge ratio `a'/r`, and Higgs potential `V(f)`.
* `threeFourthsY_eq_sq`, `three_le_threeFourthsU`, `one_le_threeFourthsY`,
  `constitutivePhi_threeFourthsY`, `threeFourths_gaugeRatio_eq`,
  `bpsPotentialOfY_threeFourthsY`, `contDiff_threeFourthsY`, `contDiffOn_threeFourthsY`,
  `contDiff_threeFourthsPotential`, `hasDerivAt_threeFourthsPotential`:
  algebraic identities, constitutive verification, `C^∞` regularity, and derivative consistency.
* `threeFourthsGaugeRatio_isBigO`, `threeFourthsPotential_isBigO`,
  `tendsto_threeFourthsGaugeRatio_zero`, `tendsto_threeFourthsPotential_zero`:
  `O(β^3)` asymptotic expansions and `β → 0⁺` Maxwell--Higgs limits.
* `threeFourthsPotential_one`, `threeFourthsPotential_neg_one`, `threeFourthsPotential_nonneg`,
  `maxwellPotential_lt_threeFourthsPotential`, `strictMonoOn_threeFourthsPotential_beta`:
  vacuum zeros, global nonnegativity, strict super-Maxwellian domination, and strict
  `β`-monotonicity (`Fig. 2`, `Vsigma3p4.pdf`).
* `threeFourths_bps_implies_stressless_and_eulerLagrange`:
  stressless and radial Euler--Lagrange sufficiency for the `σ = 3/4` BPS system.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 5.2 (`\label{sec5:3p4}`, Fig. 2 `\label{fig:Vsigma3p4}`, `Vsigma3p4.pdf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Asymptotics Filter
open scoped ContDiff Topology

/-! ### Section 5.2: The `σ = 3/4` Case -/

/-- Auxiliary function `U(f) = √(β^2 e^4 (f^2 - 1)^4 + 9) + β e^2 (f^2 - 1)^2` for `σ = 3/4`. -/
def threeFourthsU (β e f : ℝ) : ℝ :=
  Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) + β * e ^ 2 * (f ^ 2 - 1) ^ 2

/-- Definitional unfolding of `threeFourthsU`. -/
theorem threeFourthsU_def :
    threeFourthsU = fun β e f : ℝ ↦
      Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) + β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `threeFourthsU`. -/
@[simp]
theorem threeFourthsU_apply (β e f : ℝ) :
    threeFourthsU β e f =
      Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) + β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rfl

/-- Auxiliary gauge variable `Y(f)` in the `σ = 3/4` model. -/
def threeFourthsY (β e f : ℝ) : ℝ :=
  1 + (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f

/-- Definitional unfolding of `threeFourthsY`. -/
theorem threeFourthsY_def :
    threeFourthsY = fun β e f : ℝ ↦
      1 + (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f := by rfl

/-- Pointwise evaluation of `threeFourthsY`. -/
@[simp]
theorem threeFourthsY_apply (β e f : ℝ) :
    threeFourthsY β e f =
      1 + (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f := by rfl

/-- Gauge-field ratio `a' / r` in the `σ = 3/4` model. -/
def threeFourthsGaugeRatio (β e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1) * threeFourthsY β e f ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `threeFourthsGaugeRatio`. -/
theorem threeFourthsGaugeRatio_def :
    threeFourthsGaugeRatio = fun β e f : ℝ ↦
      e ^ 2 * (f ^ 2 - 1) * threeFourthsY β e f ^ ((1 : ℝ) / 4) := by rfl

/-- Pointwise evaluation of `threeFourthsGaugeRatio`. -/
@[simp]
theorem threeFourthsGaugeRatio_apply (β e f : ℝ) :
    threeFourthsGaugeRatio β e f =
      e ^ 2 * (f ^ 2 - 1) * threeFourthsY β e f ^ ((1 : ℝ) / 4) := by rfl

/-- BPS Higgs potential `V(f)` in the `σ = 3/4` model. -/
def threeFourthsPotential (β e f : ℝ) : ℝ :=
  (1 / β) * ((1 / 2 : ℝ) * threeFourthsY β e f ^ ((3 : ℝ) / 4) -
    3 / (2 * threeFourthsY β e f ^ ((1 : ℝ) / 4)) + 1)

/-- Definitional unfolding of `threeFourthsPotential`. -/
theorem threeFourthsPotential_def :
    threeFourthsPotential = fun β e f : ℝ ↦
      (1 / β) * ((1 / 2 : ℝ) * threeFourthsY β e f ^ ((3 : ℝ) / 4) -
        3 / (2 * threeFourthsY β e f ^ ((1 : ℝ) / 4)) + 1) := by rfl

/-- Pointwise evaluation of `threeFourthsPotential`. -/
@[simp]
theorem threeFourthsPotential_apply (β e f : ℝ) :
    threeFourthsPotential β e f =
      (1 / β) * ((1 / 2 : ℝ) * threeFourthsY β e f ^ ((3 : ℝ) / 4) -
        3 / (2 * threeFourthsY β e f ^ ((1 : ℝ) / 4)) + 1) := by rfl

/-- Exact algebraic square identity `threeFourthsY β e f = (threeFourthsU β e f / 3) ^ 2`. -/
theorem threeFourthsY_eq_sq (β e f : ℝ) :
    threeFourthsY β e f = (threeFourthsU β e f / 3) ^ 2 := by
  rw [threeFourthsY_apply, threeFourthsU_apply]
  set x : ℝ := β * e ^ 2 * (f ^ 2 - 1) ^ 2
  have hx1 : (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 = (2 / 9 : ℝ) * x := by
    dsimp [x]; ring
  have hx2 : β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 = x ^ 2 := by dsimp [x]; ring
  have hs : Real.sqrt (x ^ 2 + 9) * Real.sqrt (x ^ 2 + 9) = x ^ 2 + 9 :=
    Real.mul_self_sqrt (by positivity)
  rw [hx2, hx1]
  nlinarith [hs]

/-- For `β ≥ 0`, `3 ≤ threeFourthsU β e f`. -/
theorem three_le_threeFourthsU {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    3 ≤ threeFourthsU β e f := by
  rw [threeFourthsU_apply]
  have hnonneg : 0 ≤ β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
  have hsq : (9 : ℝ) ≤ β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9 := by
    have h0 : 0 ≤ β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 := by positivity
    linarith
  have h3 : (3 : ℝ) ≤ Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) := by
    have hs := Real.sqrt_le_sqrt hsq
    simpa [show (9 : ℝ) = 3 ^ 2 by norm_num] using hs
  linarith

/-- For `β ≥ 0`, `1 ≤ threeFourthsY β e f`. -/
theorem one_le_threeFourthsY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    1 ≤ threeFourthsY β e f := by
  rw [threeFourthsY_apply]
  have hU : 0 ≤ threeFourthsU β e f := le_trans (by norm_num) (three_le_threeFourthsU hβ e f)
  have hnonneg : 0 ≤ (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f := by
    positivity
  linarith

private lemma sqrt_threeFourthsY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    Real.sqrt (threeFourthsY β e f) = threeFourthsU β e f / 3 := by
  rw [threeFourthsY_eq_sq]
  have hU0 : 0 ≤ threeFourthsU β e f / 3 := by
    linarith [three_le_threeFourthsU hβ e f]
  exact Real.sqrt_sq hU0

/-- Constitutive relation `Φ(threeFourthsY β e f; 3/4) = G(f)` for `β ≥ 0`. -/
theorem constitutivePhi_threeFourthsY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    constitutivePhi (3 / 4) (threeFourthsY β e f) = higgsSourceG β (3 / 4) e f := by
  have hYpos : 0 < threeFourthsY β e f := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ e f)
  have hUpos : threeFourthsU β e f ≠ 0 := by linarith [three_le_threeFourthsU hβ e f]
  have hexp : 2 * (3 / 4 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
  have hrpow : threeFourthsY β e f ^ (-(1 / 2 : ℝ)) = 3 / threeFourthsU β e f := by
    rw [Real.rpow_neg hYpos.le, ← Real.sqrt_eq_rpow, sqrt_threeFourthsY hβ e f, inv_div]
  rw [constitutivePhi_apply, hexp, hrpow, threeFourthsY_apply, higgsSourceG_apply]
  field_simp [hUpos]
  ring

/-- Gauge-field ratio `e^2 (f^2 - 1) Y^(1 - 3/4) = threeFourthsGaugeRatio β e f` for `σ = 3/4`. -/
theorem threeFourths_gaugeRatio_eq (β e f : ℝ) :
    e ^ 2 * (f ^ 2 - 1) * threeFourthsY β e f ^ (1 - (3 / 4 : ℝ)) =
      threeFourthsGaugeRatio β e f := by
  rw [threeFourthsGaugeRatio_apply, show (1 - (3 / 4 : ℝ) : ℝ) = (1 : ℝ) / 4 by norm_num]

/-- BPS potential formula `bpsPotentialOfY β (3/4) (threeFourthsY β e f) =
threeFourthsPotential β e f` for `β > 0`. -/
theorem bpsPotentialOfY_threeFourthsY {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    bpsPotentialOfY β (3 / 4) (threeFourthsY β e f) = threeFourthsPotential β e f := by
  have hYpos : 0 < threeFourthsY β e f := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e f)
  have hY4 : threeFourthsY β e f ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
  rw [bpsPotentialOfY_def, threeFourthsPotential_apply,
    show (2 * (3 / 4 : ℝ) - 1 : ℝ) = 1 / 2 by norm_num,
    show (2 * (3 / 4 : ℝ) : ℝ) = 3 / 2 by norm_num,
    show ((3 / 4 : ℝ) - 1 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hYpos.le]
  field_simp [hβ.ne', hY4]

/-- Global `C^∞` smoothness of `threeFourthsY β e` for all `β, e`. -/
theorem contDiff_threeFourthsY (β e : ℝ) :
    ContDiff ℝ ∞ (threeFourthsY β e) := by
  have hfn : threeFourthsY β e = fun f : ℝ ↦
      1 + (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 *
        (Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) + β * e ^ 2 * (f ^ 2 - 1) ^ 2) :=
    funext fun f ↦ by simp [threeFourthsY_apply, threeFourthsU_apply]
  rw [hfn]
  have hrad : ContDiff ℝ ∞ (fun f : ℝ ↦ β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) :=
    (contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 4)).add contDiff_const
  have hsqrt : ContDiff ℝ ∞ (fun f : ℝ ↦ Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9)) :=
    hrad.sqrt fun f ↦ by positivity
  have hpoly : ContDiff ℝ ∞ (fun f : ℝ ↦ β * e ^ 2 * (f ^ 2 - 1) ^ 2) :=
    contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 2)
  exact contDiff_const.add ((contDiff_const.mul (((contDiff_id.pow 2).sub
    contDiff_const).pow 2)).mul (hsqrt.add hpoly))

/-- Smoothness of `threeFourthsY β e` on `[0, 1]`. -/
theorem contDiffOn_threeFourthsY (β e : ℝ) :
    ContDiffOn ℝ ∞ (threeFourthsY β e) (Set.Icc 0 1) :=
  (contDiff_threeFourthsY β e).contDiffOn

/-- Global `C^∞` smoothness of `threeFourthsPotential β e` on `ℝ` for `β > 0`. -/
theorem contDiff_threeFourthsPotential {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiff ℝ ∞ (threeFourthsPotential β e) := by
  have hrpow : ∀ p : ℝ, ContDiff ℝ ∞ (fun f : ℝ ↦ threeFourthsY β e f ^ p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro f
    have hYne : threeFourthsY β e f ≠ 0 :=
      (lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e f)).ne'
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) hYne).comp f
      (contDiff_threeFourthsY β e).contDiffAt
  have hfn : threeFourthsPotential β e = fun f : ℝ ↦
      (1 / β) * ((1 / 2 : ℝ) * threeFourthsY β e f ^ ((3 : ℝ) / 4) -
        3 / (2 * threeFourthsY β e f ^ ((1 : ℝ) / 4)) + 1) :=
    funext fun f ↦ threeFourthsPotential_apply β e f
  rw [hfn]
  have hden : ∀ f : ℝ, 2 * threeFourthsY β e f ^ ((1 : ℝ) / 4) ≠ 0 := fun f ↦
    mul_ne_zero two_ne_zero
      (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e f)) _).ne'
  exact contDiff_const.mul
    (((contDiff_const.mul (hrpow ((3 : ℝ) / 4))).sub
      (contDiff_const.div (contDiff_const.mul (hrpow ((1 : ℝ) / 4))) hden)).add contDiff_const)

/-- Derivative identity `d/df (threeFourthsPotential β e f) = 2 f * threeFourthsGaugeRatio β e f`
for `β > 0`. -/
theorem hasDerivAt_threeFourthsPotential {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    HasDerivAt (threeFourthsPotential β e) (2 * f * threeFourthsGaugeRatio β e f) f := by
  have hYpos : 0 < threeFourthsY β e f := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e f)
  have hYdiff : DifferentiableAt ℝ (threeFourthsY β e) f :=
    (contDiff_threeFourthsY β e).differentiable (by decide) f
  have hrel : ∀ᶠ x in 𝓝 f,
      constitutivePhi (3 / 4) (threeFourthsY β e x) = higgsSourceG β (3 / 4) e x :=
    Filter.Eventually.of_forall fun x ↦ constitutivePhi_threeFourthsY hβ.le e x
  have hVeq : ∀ᶠ x in 𝓝 f,
      threeFourthsPotential β e x = bpsPotentialOfY β (3 / 4) (threeFourthsY β e x) :=
    Filter.Eventually.of_forall fun x ↦ (bpsPotentialOfY_threeFourthsY hβ e x).symm
  have hd := hasDerivAt_of_bpsPotentialOfY hβ.ne' (by norm_num) hYpos hYdiff hrel hVeq
  rwa [threeFourths_gaugeRatio_eq] at hd

private lemma threeFourths_Srem_bound {Q r p : ℝ} (hQ0 : 0 ≤ Q) (hQ2 : Q ≤ 2)
    (hr : |r| ≤ 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |4 * Q ^ 3 + 6 * Q ^ 2 * r + 4 * Q * r ^ 2 + r ^ 3 + 2 - 2 * p| ≤ 199 := by
  have hQabs : |Q| ≤ 2 := by rwa [abs_of_nonneg hQ0]
  have hQ2_abs : |Q ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg Q]
  have hQ3_abs : |Q ^ 3| ≤ 8 := by rw [abs_pow]; nlinarith [abs_nonneg Q, sq_nonneg |Q|]
  have hr2_abs : |r ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hr3_abs : |r ^ 3| ≤ 8 := by rw [abs_pow]; nlinarith [abs_nonneg r, sq_nonneg |r|]
  have hQ2r : |Q ^ 2 * r| ≤ 8 := by
    rw [abs_mul]; linarith [mul_le_mul hQ2_abs hr (abs_nonneg _) (by norm_num)]
  have hQr2 : |Q * r ^ 2| ≤ 8 := by
    rw [abs_mul]; linarith [mul_le_mul hQabs hr2_abs (abs_nonneg _) (by norm_num)]
  have h4Q3 : |4 * Q ^ 3| ≤ 32 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have h6Q2r : |6 * Q ^ 2 * r| ≤ 48 := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have h4Qr2 : |4 * Q * r ^ 2| ≤ 32 := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hp_abs : |2 * p| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hp0]; linarith
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  linarith [abs_sub (4 * Q ^ 3 + 6 * Q ^ 2 * r + 4 * Q * r ^ 2 + r ^ 3 + 2) (2 * p),
    abs_add_le (4 * Q ^ 3 + 6 * Q ^ 2 * r + 4 * Q * r ^ 2 + r ^ 3) 2,
    abs_add_le (4 * Q ^ 3 + 6 * Q ^ 2 * r + 4 * Q * r ^ 2) (r ^ 3),
    abs_add_le (4 * Q ^ 3 + 6 * Q ^ 2 * r) (4 * Q * r ^ 2),
    abs_add_le (4 * Q ^ 3) (6 * Q ^ 2 * r)]

private lemma threeFourths_w_approx {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {w : ℝ} (hw1 : 1 ≤ w)
    (hw2 : w ^ 2 = (Real.sqrt (x ^ 2 + 9) + x) / 3) :
    |w - (1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432)| ≤ 2 * x ^ 4 := by
  set Q : ℝ := 1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432
  have hQ_ge : (1 / 2 : ℝ) ≤ Q := by
    have h1 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
    have h2 : 0 ≤ x / 6 + x ^ 2 / 72 := by positivity
    dsimp [Q]; linarith
  have hU_bound : |w ^ 2 - (1 + x / 3 + x ^ 2 / 18)| ≤ x ^ 4 := by
    have hs : Real.sqrt (x ^ 2 + 9) ^ 2 = x ^ 2 + 9 := Real.sq_sqrt (by positivity)
    have hden_ge : 6 ≤ Real.sqrt (x ^ 2 + 9) + (3 + x ^ 2 / 6) := by
      have h3 : (3 : ℝ) ≤ Real.sqrt (x ^ 2 + 9) := by
        simpa [show (9 : ℝ) = 3 ^ 2 by norm_num] using
          Real.sqrt_le_sqrt (show (9 : ℝ) ≤ x ^ 2 + 9 by linarith [sq_nonneg x])
      nlinarith [sq_nonneg x]
    have hid : w ^ 2 - (1 + x / 3 + x ^ 2 / 18) =
        -(x ^ 4 / 108) / (Real.sqrt (x ^ 2 + 9) + (3 + x ^ 2 / 6)) := by
      rw [hw2]
      have hden0 : Real.sqrt (x ^ 2 + 9) + (3 + x ^ 2 / 6) ≠ 0 := by linarith
      field_simp [hden0]
      nlinarith [hs]
    rw [hid]
    refine abs_div_le_of_one_le (by linarith) ?_
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg hx0 4]
  have hQ2_bound : |(1 + x / 3 + x ^ 2 / 18) - Q ^ 2| ≤ x ^ 4 := by
    have hid : (1 + x / 3 + x ^ 2 / 18) - Q ^ 2 =
        x ^ 4 * (1 / 1728 + 1 / 15552 * x + -(1 / 186624) * x ^ 2) := by
      dsimp [Q]; ring
    rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hx0 4)]
    have hfac : |1 / 1728 + 1 / 15552 * x + -(1 / 186624) * x ^ 2| ≤ 1 :=
      abs_poly2_le hx0 hx1 (by norm_num)
    nlinarith [pow_nonneg hx0 4]
  have hwQ2 : |w ^ 2 - Q ^ 2| ≤ 2 * x ^ 4 := by
    have htri := abs_sub_le (w ^ 2) (1 + x / 3 + x ^ 2 / 18) (Q ^ 2)
    linarith
  have hsum : 1 ≤ w + Q := by linarith
  have hdiv : w - Q = (w ^ 2 - Q ^ 2) / (w + Q) := by
    have hne : w + Q ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hdiv]
  exact abs_div_le_of_one_le hsum hwQ2

private lemma threeFourthsY_rpow_quarter_sq {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    (threeFourthsY β e f ^ ((1 : ℝ) / 4)) ^ 2 =
      (Real.sqrt (β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9) + β * e ^ 2 * (f ^ 2 - 1) ^ 2) / 3 := by
  have hYpos : 0 < threeFourthsY β e f := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ e f)
  have hsq : (threeFourthsY β e f ^ ((1 : ℝ) / 4)) ^ 2 = threeFourthsY β e f ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  rw [hsq, ← Real.sqrt_eq_rpow, sqrt_threeFourthsY hβ e f, threeFourthsU_apply]

private lemma threeFourths_pot_num_bound {x w : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hw1 : 1 ≤ w) (hw2 : w ^ 2 = (Real.sqrt (x ^ 2 + 9) + x) / 3) :
    |w ^ 4 + 2 * w - 3 - 2 * w * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432)| ≤ 400 * x ^ 4 := by
  have hr := threeFourths_w_approx hx0 hx1 hw1 hw2
  set Q : ℝ := 1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432
  set r : ℝ := w - Q
  have hQ_ge : 0 ≤ Q := by
    have h1 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
    have h2 : 0 ≤ x / 6 + x ^ 2 / 72 := by positivity
    dsimp [Q]; linarith
  have hQ_le : Q ≤ 2 := by
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    have h2 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    dsimp [Q]; linarith
  have hr_le : |r| ≤ 2 := by
    have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
    linarith
  set P_rem : ℝ := Q ^ 4 + 2 * Q - 3 - 2 * Q * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432)
  set S_rem : ℝ := 4 * Q ^ 3 + 6 * Q ^ 2 * r + 4 * Q * r ^ 2 + r ^ 3 +
    2 - 2 * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432)
  have hsplit : w ^ 4 + 2 * w - 3 - 2 * w * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432) =
      P_rem + r * S_rem := by
    have hwQ : w = Q + r := by dsimp [r]; ring
    rw [hwQ]
    dsimp [P_rem, S_rem]
    ring
  have hPrem : |P_rem| ≤ x ^ 4 := by
    set q0 : ℝ := 1 / 432 + -(1 / 2592) * x + -(1 / 11664) * x ^ 2 +
      -(1 / 279936) * x ^ 3 + 25 / 26873856 * x ^ 4
    set q1 : ℝ := 1 / 13436928 + -(1 / 483729408) * x + -(1 / 1451188224) * x ^ 2 +
      1 / 34828517376 * x ^ 3
    have hfact : P_rem = x ^ 4 * (q0 + q1 * x ^ 5) := by
      dsimp [P_rem, Q, q0, q1]
      ring
    have hq0 : |q0| ≤ 1 / 2 := abs_poly4_le hx0 hx1 (by norm_num)
    have hq1 : |q1| ≤ 1 / 2 := abs_poly3_le hx0 hx1 (by norm_num)
    have hq1x : |q1 * x ^ 5| ≤ 1 / 2 := le_trans (abs_mul_pow_le_abs q1 hx0 hx1 5) hq1
    have hsum : |q0 + q1 * x ^ 5| ≤ 1 := le_trans (abs_add_le q0 (q1 * x ^ 5)) (by linarith)
    rw [hfact, abs_mul, abs_of_nonneg (pow_nonneg hx0 4)]
    nlinarith [pow_nonneg hx0 4]
  have hSrem : |S_rem| ≤ 199 := by
    have hp0 : 0 ≤ x / 2 + x ^ 2 / 24 + x ^ 3 / 432 := by positivity
    have hp1 : x / 2 + x ^ 2 / 24 + x ^ 3 / 432 ≤ 1 := by
      have hx_2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
      have hx_3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
      linarith
    exact threeFourths_Srem_bound hQ_ge hQ_le hr_le hp0 hp1
  rw [hsplit]
  have htri := abs_add_le P_rem (r * S_rem)
  rw [abs_mul] at htri
  have hrS : |r| * |S_rem| ≤ (2 * x ^ 4) * 199 :=
    mul_le_mul hr hSrem (abs_nonneg _) (by positivity)
  linarith [pow_nonneg hx0 4]

/-- Small-`β` asymptotic expansion of `threeFourthsGaugeRatio` to order `O(β^3)` as `β → 0⁺`. -/
theorem threeFourthsGaugeRatio_isBigO (e f : ℝ) :
    (fun β ↦ threeFourthsGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) + (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
        (1 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 3) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  refine isBigO_nhdsGT_zero_of_bound c (3 * |e ^ 2 * (f ^ 2 - 1)| * c ^ 3) ?_
  intro β hβ0 hβ1
  set x : ℝ := β * c
  have hx0 : 0 ≤ x := by dsimp [x, c]; positivity
  have hw1 : 1 ≤ threeFourthsY β e f ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (one_le_threeFourthsY hβ0.le e f) (by norm_num)
  have hw2 : (threeFourthsY β e f ^ ((1 : ℝ) / 4)) ^ 2 = (Real.sqrt (x ^ 2 + 9) + x) / 3 := by
    have hx1 : β * e ^ 2 * (f ^ 2 - 1) ^ 2 = x := by dsimp [x, c]; ring
    have hx2 : β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 = x ^ 2 := by dsimp [x, c]; ring
    rw [threeFourthsY_rpow_quarter_sq hβ0.le e f, hx2, hx1]
  have hQ := threeFourths_w_approx hx0 hβ1 hw1 hw2
  have hx43 : x ^ 4 ≤ x ^ 3 := by nlinarith [pow_nonneg hx0 3]
  have hw_lin : |threeFourthsY β e f ^ ((1 : ℝ) / 4) - (1 + x / 6 + x ^ 2 / 72)| ≤ 3 * x ^ 3 := by
    have htri := abs_sub_le (threeFourthsY β e f ^ ((1 : ℝ) / 4))
      (1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432) (1 + x / 6 + x ^ 2 / 72)
    have htail : |(1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432) - (1 + x / 6 + x ^ 2 / 72)| =
        x ^ 3 / 432 := by
      rw [show (1 + x / 6 + x ^ 2 / 72 - x ^ 3 / 432) - (1 + x / 6 + x ^ 2 / 72) =
        -(x ^ 3 / 432) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [htail] at htri
    linarith [pow_nonneg hx0 3]
  have hid : threeFourthsGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) + (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
        (1 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5) =
      e ^ 2 * (f ^ 2 - 1) *
        (threeFourthsY β e f ^ ((1 : ℝ) / 4) - (1 + x / 6 + x ^ 2 / 72)) := by
    rw [threeFourthsGaugeRatio_apply]
    dsimp [x, c]
    ring
  rw [hid, abs_mul]
  have hmul := mul_le_mul_of_nonneg_left hw_lin (abs_nonneg (e ^ 2 * (f ^ 2 - 1)))
  have hrhs : |e ^ 2 * (f ^ 2 - 1)| * (3 * x ^ 3) =
      (3 * |e ^ 2 * (f ^ 2 - 1)| * c ^ 3) * β ^ 3 := by
    dsimp [x]; ring
  linarith

/-- Small-`β` asymptotic expansion of `threeFourthsPotential` to order `O(β^3)` as `β → 0⁺`. -/
theorem threeFourthsPotential_isBigO (e f : ℝ) :
    (fun β ↦ threeFourthsPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 + (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
        (1 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 3) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  refine isBigO_nhdsGT_zero_of_bound c (200 * c ^ 4) ?_
  intro β hβ0 hβ1
  set x : ℝ := β * c
  have hx0 : 0 ≤ x := by dsimp [x, c]; positivity
  set w : ℝ := threeFourthsY β e f ^ ((1 : ℝ) / 4)
  have hYpos : 0 < threeFourthsY β e f := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ0.le e f)
  have hw1 : 1 ≤ w := Real.one_le_rpow (one_le_threeFourthsY hβ0.le e f) (by norm_num)
  have hw2 : w ^ 2 = (Real.sqrt (x ^ 2 + 9) + x) / 3 := by
    have hx1 : β * e ^ 2 * (f ^ 2 - 1) ^ 2 = x := by dsimp [x, c]; ring
    have hx2 : β ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 = x ^ 2 := by dsimp [x, c]; ring
    dsimp [w]
    rw [threeFourthsY_rpow_quarter_sq hβ0.le e f, hx2, hx1]
  have hw3 : threeFourthsY β e f ^ ((3 : ℝ) / 4) = w ^ 3 := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hw_def : threeFourthsY β e f ^ ((1 : ℝ) / 4) = w := rfl
  have hV_num : threeFourthsPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 + (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
        (1 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6) =
      (w ^ 4 + 2 * w - 3 - 2 * w * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432)) / (2 * β * w) := by
    rw [threeFourthsPotential_apply, hw3, hw_def]
    have hwne : w ≠ 0 := by linarith
    have hβne : β ≠ 0 := hβ0.ne'
    have h1 : (1 / 2 : ℝ) * w ^ 3 - 3 / (2 * w) + 1 = (w ^ 4 + 2 * w - 3) / (2 * w) := by
      field_simp [hwne]
      ring
    rw [h1]
    dsimp [x, c]
    field_simp [hβne, hwne]
  have hnum_abs := threeFourths_pot_num_bound hx0 hβ1 hw1 hw2
  rw [hV_num, abs_div, abs_of_pos (show 0 < 2 * β * w by positivity)]
  have hden : 2 * β ≤ 2 * β * w := by nlinarith
  have hle : |w ^ 4 + 2 * w - 3 - 2 * w * (x / 2 + x ^ 2 / 24 + x ^ 3 / 432)| / (2 * β * w) ≤
      (400 * x ^ 4) / (2 * β) :=
    div_le_div₀ (by positivity) hnum_abs (by positivity) hden
  have hsimp : (400 * x ^ 4) / (2 * β) = (200 * c ^ 4) * β ^ 3 := by
    have hβne : β ≠ 0 := hβ0.ne'
    dsimp [x]
    field_simp [hβne]
    ring
  linarith [pow_nonneg hx0 4]

/-- As `β → 0⁺`, `threeFourthsGaugeRatio β e f` tends to `maxwellGaugeRatio e f`. -/
theorem tendsto_threeFourthsGaugeRatio_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ threeFourthsGaugeRatio β e f) (𝓝[>] 0)
      (𝓝 (maxwellGaugeRatio e f)) := by
  rw [maxwellGaugeRatio_apply]
  refine tendsto_of_isBigO_cube (b₁ := (1 / 6 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 3)
    (b₂ := (1 / 72 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 5) ?_
  have heq : (fun β ↦ threeFourthsGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) + (1 / 6 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 3 * β +
        (1 / 72 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 5 * β ^ 2)) =
      fun β ↦ threeFourthsGaugeRatio β e f -
        (e ^ 2 * (f ^ 2 - 1) + (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
          (1 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5) := by
    ext β; ring
  rw [heq]
  exact threeFourthsGaugeRatio_isBigO e f

/-- As `β → 0⁺`, `threeFourthsPotential β e f` tends to `maxwellPotential e f`. -/
theorem tendsto_threeFourthsPotential_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ threeFourthsPotential β e f) (𝓝[>] 0)
      (𝓝 (maxwellPotential e f)) := by
  rw [maxwellPotential_apply]
  refine tendsto_of_isBigO_cube (b₁ := (1 / 24 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 4)
    (b₂ := (1 / 432 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 6) ?_
  have heq : (fun β ↦ threeFourthsPotential β e f -
      ((e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 + (1 / 24 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 4 * β +
        (1 / 432 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 6 * β ^ 2)) =
      fun β ↦ threeFourthsPotential β e f -
        ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 + (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
          (1 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6) := by
    ext β; ring
  rw [heq]
  exact threeFourthsPotential_isBigO e f

/-- Vacuum zero at `f = 1`: `threeFourthsPotential β e 1 = 0` (`Fig. 2`, `Vsigma3p4.pdf`). -/
theorem threeFourthsPotential_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    threeFourthsPotential β e 1 = 0 := by
  have hY1 : threeFourthsY β e 1 = 1 := by
    rw [threeFourthsY_apply]
    norm_num
  rw [threeFourthsPotential_apply, hY1, Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  norm_num

/-- Vacuum zero at `f = -1`: `threeFourthsPotential β e (-1) = 0` (`Fig. 2`, `Vsigma3p4.pdf`). -/
theorem threeFourthsPotential_neg_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    threeFourthsPotential β e (-1) = 0 := by
  have hY1 : threeFourthsY β e (-1) = 1 := by
    rw [threeFourthsY_apply]
    norm_num
  rw [threeFourthsPotential_apply, hY1, Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  norm_num

/-- Global nonnegativity of the `σ = 3/4` BPS potential for `β > 0` (`Fig. 2`, `Vsigma3p4.pdf`). -/
theorem threeFourthsPotential_nonneg {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    0 ≤ threeFourthsPotential β e f := by
  rw [← bpsPotentialOfY_threeFourthsY hβ e f]
  exact bpsPotentialOfY_nonneg_of_ge_half hβ (by norm_num) (one_le_threeFourthsY hβ.le e f)

private lemma one_lt_threeFourthsY {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    1 < threeFourthsY β e f := by
  have hc : 0 < e ^ 2 * (f ^ 2 - 1) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hf))
  have hU : 0 < threeFourthsU β e f :=
    lt_of_lt_of_le (by norm_num) (three_le_threeFourthsU hβ.le e f)
  rw [threeFourthsY_apply]
  have hpos : 0 < (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f := by
    have : (2 / 9 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 * threeFourthsU β e f =
        ((2 / 9 : ℝ) * β) * (e ^ 2 * (f ^ 2 - 1) ^ 2) * threeFourthsU β e f := by ring
    rw [this]; positivity
  linarith

private lemma threeFourths_u_relations {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    let u : ℝ := threeFourthsY β e f ^ ((1 : ℝ) / 4)
    1 < u ∧
      threeFourthsY β e f ^ ((3 : ℝ) / 4) = u ^ 3 ∧
      β * (e ^ 2 * (f ^ 2 - 1) ^ 2) * (2 * u ^ 2) = 3 * (u ^ 4 - 1) := by
  intro u
  set Y : ℝ := threeFourthsY β e f
  have hY1 : 1 < Y := one_lt_threeFourthsY hβ he hf
  have hYpos : 0 < Y := lt_trans zero_lt_one hY1
  have hu1 : 1 < u := by
    simpa [u, Y] using Real.rpow_lt_rpow zero_le_one hY1 (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
  have hu_pos : 0 < u := lt_trans zero_lt_one hu1
  have hu4 : u ^ 4 = Y := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have hu3 : Y ^ ((3 : ℝ) / 4) = u ^ 3 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have hYm12 : Y ^ (-(1 / 2 : ℝ)) = (u ^ 2)⁻¹ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
      ← Real.rpow_neg hYpos.le]; norm_num
  have hphi := constitutivePhi_threeFourthsY hβ.le e f
  rw [constitutivePhi_apply, higgsSourceG_apply,
    show 2 * (3 / 4 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num] at hphi
  change (Y - 1) * Y ^ (-(1 / 2 : ℝ)) = (β * e ^ 2 / (2 * (3 / 4 : ℝ))) * (f ^ 2 - 1) ^ 2 at hphi
  rw [hYm12, ← hu4] at hphi
  refine ⟨hu1, hu3, ?_⟩
  field_simp [hu_pos.ne'] at hphi
  linarith

/-- Strict super-Maxwellian domination (`Fig. 2`, `Vsigma3p4.pdf`): for `β > 0`, `e ≠ 0`, and
`f^2 ≠ 1`, `maxwellPotential e f < threeFourthsPotential β e f`. -/
theorem maxwellPotential_lt_threeFourthsPotential {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 ≠ 1) :
    maxwellPotential e f < threeFourthsPotential β e f := by
  set u : ℝ := threeFourthsY β e f ^ ((1 : ℝ) / 4)
  obtain ⟨hu1, hu3, hbeta⟩ := threeFourths_u_relations hβ he hf
  have hu_pos : 0 < u := lt_trans zero_lt_one hu1
  have hmax : maxwellPotential e f = (3 / 4 : ℝ) * (u ^ 4 - 1) / (β * u ^ 2) := by
    rw [maxwellPotential_apply]; field_simp [hβ.ne', hu_pos.ne']; linarith
  set t : ℝ := u - 1
  have ht : 0 < t := sub_pos.mpr hu1
  have hdiff : threeFourthsPotential β e f - maxwellPotential e f =
      (6 * t ^ 2 + 8 * t ^ 3 + 7 * t ^ 4 + 2 * t ^ 5) / (4 * β * u ^ 2) := by
    rw [threeFourthsPotential_apply, hmax, hu3]
    change (1 / β) * ((1 / 2 : ℝ) * u ^ 3 - 3 / (2 * u) + 1) - _ = _
    have hu_eq : u = 1 + t := by dsimp [t]; ring
    field_simp [hβ.ne', hu_pos.ne']; rw [hu_eq]; ring
  have hdiff_pos : 0 < (6 * t ^ 2 + 8 * t ^ 3 + 7 * t ^ 4 + 2 * t ^ 5) / (4 * β * u ^ 2) := by
    positivity
  linarith

private lemma threeFourthsPotential_eq_u_rat {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 ≠ 1) :
    let u : ℝ := threeFourthsY β e f ^ ((1 : ℝ) / 4)
    threeFourthsPotential β e f =
      (e ^ 2 * (f ^ 2 - 1) ^ 2 / 3) *
        (u * (u ^ 3 + u ^ 2 + u + 3) / (u ^ 3 + u ^ 2 + u + 1)) := by
  intro u
  obtain ⟨hu1, hu3, hbeta⟩ := threeFourths_u_relations hβ he hf
  have hu_pos : 0 < u := lt_trans zero_lt_one hu1
  have hD : 0 < u ^ 3 + u ^ 2 + u + 1 := by positivity
  rw [threeFourthsPotential_apply, hu3]
  change (1 / β) * ((1 / 2 : ℝ) * u ^ 3 - 3 / (2 * u) + 1) = _
  have hnum : (1 / 2 : ℝ) * u ^ 3 - 3 / (2 * u) + 1 =
      (u - 1) * (u ^ 3 + u ^ 2 + u + 3) / (2 * u) := by field_simp [hu_pos.ne']; ring
  rw [hnum]
  field_simp [hβ.ne', hu_pos.ne', hD.ne']
  have h1 : (u - 1) * 3 * (u * (u * (u + 1) + 1) + 1) = 3 * (u ^ 4 - 1) := by ring
  have h2 : β * u ^ 2 * 2 * e ^ 2 * (f ^ 2 - 1) ^ 2 =
      β * (e ^ 2 * (f ^ 2 - 1) ^ 2) * (2 * u ^ 2) := by ring
  linarith [hbeta]

/-- Strict `β`-monotonicity (`Fig. 2`, `Vsigma3p4.pdf`): for `e ≠ 0` and `f^2 ≠ 1`,
`β ↦ threeFourthsPotential β e f` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_threeFourthsPotential_beta {e f : ℝ} (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    StrictMonoOn (fun β ↦ threeFourthsPotential β e f) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hc : 0 < e ^ 2 * (f ^ 2 - 1) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hf))
  have hx1 : 0 < β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rw [mul_assoc]; exact mul_pos hβ₁ hc
  have hx_lt : β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 < β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 := by
    rw [mul_assoc, mul_assoc]; exact mul_lt_mul_of_pos_right hlt hc
  have hU_lt : threeFourthsU β₁ e f < threeFourthsU β₂ e f := by
    rw [threeFourthsU_apply, threeFourthsU_apply]
    have hsq_lt : β₁ ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9 <
        β₂ ^ 2 * e ^ 4 * (f ^ 2 - 1) ^ 4 + 9 := by nlinarith
    linarith [Real.sqrt_lt_sqrt (by positivity) hsq_lt]
  have hY_lt : threeFourthsY β₁ e f < threeFourthsY β₂ e f := by
    rw [threeFourthsY_eq_sq, threeFourthsY_eq_sq]
    nlinarith [three_le_threeFourthsU hβ₁.le e f]
  set u₁ : ℝ := threeFourthsY β₁ e f ^ ((1 : ℝ) / 4)
  set u₂ : ℝ := threeFourthsY β₂ e f ^ ((1 : ℝ) / 4)
  have hu1 : 1 < u₁ := (threeFourths_u_relations hβ₁ he hf).1
  have hu_lt : u₁ < u₂ :=
    Real.rpow_lt_rpow (lt_trans zero_lt_one (one_lt_threeFourthsY hβ₁ he hf)).le hY_lt (by norm_num)
  have hu2 : 1 < u₂ := lt_trans hu1 hu_lt
  dsimp only
  rw [threeFourthsPotential_eq_u_rat hβ₁ he hf, threeFourthsPotential_eq_u_rat hβ₂ he hf]
  refine mul_lt_mul_of_pos_left ?_ (div_pos hc (by norm_num))
  set D₁ : ℝ := u₁ ^ 3 + u₁ ^ 2 + u₁ + 1
  set D₂ : ℝ := u₂ ^ 3 + u₂ ^ 2 + u₂ + 1
  rw [div_lt_div_iff₀ (by dsimp [D₁]; positivity) (by dsimp [D₂]; positivity)]
  have hnum_id :
      u₂ * (u₂ ^ 3 + u₂ ^ 2 + u₂ + 3) * D₁ - u₁ * (u₁ ^ 3 + u₁ ^ 2 + u₁ + 3) * D₂ =
        (u₂ - u₁) * (u₁ ^ 3 * u₂ ^ 3 + u₁ ^ 3 * u₂ + u₁ * u₂ ^ 3 + u₁ ^ 3 + u₂ ^ 3 +
          u₁ ^ 2 + u₂ ^ 2 + u₁ + u₂ + 3 + u₁ * u₂ * (u₁ + u₂) * (u₁ * u₂ - 1) +
          u₁ * u₂ * (u₁ * u₂ - 1)) := by dsimp [D₁, D₂]; ring
  have hprod_gt : 0 < u₁ * u₂ - 1 := by nlinarith
  have hsub_pos : 0 < u₂ - u₁ := sub_pos.mpr hu_lt
  linarith [show 0 < u₂ * (u₂ ^ 3 + u₂ ^ 2 + u₂ + 3) * D₁ -
      u₁ * (u₁ ^ 3 + u₁ ^ 2 + u₁ + 3) * D₂ by rw [hnum_id]; positivity]

/-- Stressless and radial Euler--Lagrange sufficiency for the `σ = 3/4` BPS system. -/
theorem threeFourths_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0) {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = threeFourthsGaugeRatio β e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (3 / 4) e (threeFourthsPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (3 / 4) e (threeFourthsPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ (3 / 4) e (threeFourthsPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
          μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D
        (higgsRadialLagrangian β (3 / 4) e (threeFourthsPotential β e) a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D
        (gaugeRadialLagrangian β (3 / 4) e (threeFourthsPotential β e) f (deriv f)) a r = 0 := by
  have haux : ∀ s ∈ Set.Ioi (0 : ℝ),
      auxY β (3 / 4) e (deriv a s) s = threeFourthsY β e (f s) := by
    intro s hs
    set Y : ℝ := threeFourthsY β e (f s)
    have hYpos : 0 < Y := lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e (f s))
    have hphi := constitutivePhi_threeFourthsY hβ.le e (f s)
    rw [constitutivePhi_apply, higgsSourceG_apply,
      show 2 * (3 / 4 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num] at hphi
    change (Y - 1) * Y ^ (-(1 / 2 : ℝ)) =
      (β * e ^ 2 / (2 * (3 / 4 : ℝ))) * (f s ^ 2 - 1) ^ 2 at hphi
    have hpow : (Y ^ ((1 : ℝ) / 4)) ^ 2 = Y ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
    have hcancel : Y ^ (-(1 / 2 : ℝ)) * Y ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hYpos]; norm_num
    rw [auxY_def, show deriv a s ^ 2 / (2 * (e * s) ^ 2) = (deriv a s / s) ^ 2 / (2 * e ^ 2) by
      field_simp [he, hs.ne'], ha_bps s hs, threeFourthsGaugeRatio_apply]
    have h1 : (β / (3 / 4 : ℝ)) * ((e ^ 2 * (f s ^ 2 - 1) * Y ^ ((1 : ℝ) / 4)) ^ 2 /
        (2 * e ^ 2)) = ((β * e ^ 2 / (2 * (3 / 4 : ℝ))) * (f s ^ 2 - 1) ^ 2) *
          (Y ^ ((1 : ℝ) / 4)) ^ 2 := by field_simp [he]
    change 1 + (β / (3 / 4 : ℝ)) * ((e ^ 2 * (f s ^ 2 - 1) * Y ^ ((1 : ℝ) / 4)) ^ 2 /
      (2 * e ^ 2)) = Y
    rw [h1, hpow, ← hphi, mul_assoc, hcancel, mul_one]; ring
  have hYpos : ∀ s, 0 < threeFourthsY β e (f s) := fun s ↦
    lt_of_lt_of_le one_pos (one_le_threeFourthsY hβ.le e (f s))
  have hGcont : ContinuousAt (threeFourthsGaugeRatio β e) (f r) := by
    rw [threeFourthsGaugeRatio_def]
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).mul
      (((contDiff_threeFourthsY β e).continuous.continuousAt).rpow_const (Or.inl (hYpos r).ne'))
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' (by norm_num) he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps hGcont (hf_bps r hr).continuousAt)
    (fun s hs ↦ by rw [haux s hs]; exact hYpos s)
    (fun s hs ↦ by rw [haux s hs, threeFourths_gaugeRatio_eq]; exact ha_bps s hs)
    (fun s hs ↦ by rw [haux s hs, bpsPotentialOfY_threeFourthsY hβ])
    ((hasDerivAt_threeFourthsPotential hβ e (f r)).congr_deriv (by rw [ha_bps r hr]))

end Papers.arxiv_2609_08111
end
