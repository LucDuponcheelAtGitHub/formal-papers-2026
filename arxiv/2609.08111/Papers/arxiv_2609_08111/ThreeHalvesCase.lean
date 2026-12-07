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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Section 5.4: The `σ = 3/2` Bogomol'nyi Branch

This module formalizes Section 5.4 of Prasetyo--Ubaydillah--Ramadhan (`arXiv:2609.08111v5`) on
the analytically tractable `σ = 3/2` Kruglov--Higgs Bogomol'nyi model.

## Main declarations

* `threeHalvesY`, `threeHalvesGaugeRatio`, `threeHalvesGaugeRatioExplicit`,
  `threeHalvesPotential`: closed-form auxiliary gauge variable `Y(f)`, gauge-field ratio `a' / r`,
  explicit nested-radical gauge ratio, and BPS Higgs potential `V(f)`.
* `one_le_threeHalvesY`, `constitutivePhi_threeHalvesY`, `threeHalves_gaugeRatio_eq`,
  `threeHalvesGaugeRatio_eq_explicit`, `bpsPotentialOfY_threeHalvesY`: algebraic constitutive
  and potential identities on `[1, ∞)`.
* `contDiff_threeHalvesY`, `contDiffOn_threeHalvesY`, `contDiff_threeHalvesPotential`,
  `hasDerivAt_threeHalvesPotential`: global `C^∞` smoothness of `Y` and `V` and the derivative
  consistency relation `V'(f) = 2 f (a' / r)`.
* `threeHalvesGaugeRatio_isBigO`, `threeHalvesPotential_isBigO`,
  `tendsto_threeHalvesGaugeRatio_zero`, `tendsto_threeHalvesPotential_zero`: small-`β` `O(β^3)`
  asymptotic expansions and `β → 0⁺` Maxwell--Higgs limits.
* `threeHalvesPotential_one`, `threeHalvesPotential_neg_one`, `threeHalvesPotential_nonneg`,
  `threeHalvesPotential_lt_maxwellPotential`, `strictAntiOn_threeHalvesPotential_beta`: Fig. 4
  (`Vsigma3p2.pdf`) vacuum zeros at `f = ±1`, global nonnegativity, strict sub-Maxwellian
  domination `V(f) < (e^2 / 2)(f^2 - 1)^2` away from `f = ±1`, and strict decrease in `β > 0`.
* `threeHalves_bps_implies_stressless_and_eulerLagrange`: wiring of the `σ = 3/2` first-order
  Bogomol'nyi system to vanishing radial/angular stresses, covariant conservation, and both
  radial Euler--Lagrange equations.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 5.4 (`\label{sec5:threehalves}`), lines 699--761, and Fig. 4 (`Vsigma3p2.pdf`).

## Formalization notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Asymptotics Filter
open scoped ContDiff Topology

/-! ### Private Algebraic Helper -/

private lemma threeHalves_Srem_bound {Q r : ℝ} (hQ0 : 0 ≤ Q) (hQ2 : Q ≤ 2) (hr : |r| ≤ 2) :
    |6 * Q ^ 2 + 6 * Q * r + 2 * r ^ 2 - 3| ≤ 99 := by
  have hQabs : |Q| ≤ 2 := by rw [abs_of_nonneg hQ0]; exact hQ2
  have hQ2_abs : |Q ^ 2| ≤ 4 := by
    rw [abs_pow]
    nlinarith [abs_nonneg Q]
  have hr2_abs : |r ^ 2| ≤ 4 := by
    rw [abs_pow]
    nlinarith [abs_nonneg r]
  have hQr : |Q * r| ≤ 4 := by
    rw [abs_mul]
    linarith [mul_le_mul hQabs hr (abs_nonneg _) (by norm_num)]
  have h6Q2 : |6 * Q ^ 2| ≤ 24 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have h6Qr : |6 * Q * r| ≤ 24 := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have h2r2 : |2 * r ^ 2| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have t1 := abs_sub (6 * Q ^ 2 + 6 * Q * r + 2 * r ^ 2) 3
  have t2 := abs_add_le (6 * Q ^ 2 + 6 * Q * r) (2 * r ^ 2)
  have t3 := abs_add_le (6 * Q ^ 2) (6 * Q * r)
  have h3_abs : |(3 : ℝ)| = 3 := by norm_num
  linarith

/-! ### Closed-Form `σ = 3/2` Bogomol'nyi Branch and Smoothness -/

/-- Auxiliary gauge variable `Y(f)` in the `σ = 3/2` model. -/
def threeHalvesY (β e f : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) + 3)

/-- Definitional unfolding of `threeHalvesY`. -/
theorem threeHalvesY_def :
    threeHalvesY = fun β e f : ℝ ↦
      (1 / 6 : ℝ) * (Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) + 3) := by rfl

/-- Pointwise evaluation of `threeHalvesY`. -/
@[simp]
theorem threeHalvesY_apply (β e f : ℝ) :
    threeHalvesY β e f =
      (1 / 6 : ℝ) * (Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) + 3) := by rfl

/-- Gauge-field ratio `a' / r` in the `σ = 3/2` model. -/
def threeHalvesGaugeRatio (β e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1) * threeHalvesY β e f ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `threeHalvesGaugeRatio`. -/
theorem threeHalvesGaugeRatio_def :
    threeHalvesGaugeRatio = fun β e f : ℝ ↦
      e ^ 2 * (f ^ 2 - 1) * threeHalvesY β e f ^ (-(1 / 2 : ℝ)) := by rfl

/-- Pointwise evaluation of `threeHalvesGaugeRatio`. -/
@[simp]
theorem threeHalvesGaugeRatio_apply (β e f : ℝ) :
    threeHalvesGaugeRatio β e f =
      e ^ 2 * (f ^ 2 - 1) * threeHalvesY β e f ^ (-(1 / 2 : ℝ)) := by rfl

/-- Explicit nested-radical form of the `σ = 3/2` gauge-field ratio. -/
def threeHalvesGaugeRatioExplicit (β e f : ℝ) : ℝ :=
  (Real.sqrt 6 * e ^ 2 * (f ^ 2 - 1)) /
    Real.sqrt (Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3)

/-- Definitional unfolding of `threeHalvesGaugeRatioExplicit`. -/
theorem threeHalvesGaugeRatioExplicit_def :
    threeHalvesGaugeRatioExplicit = fun β e f : ℝ ↦
      (Real.sqrt 6 * e ^ 2 * (f ^ 2 - 1)) /
        Real.sqrt (Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3) := by rfl

/-- Pointwise evaluation of `threeHalvesGaugeRatioExplicit`. -/
@[simp]
theorem threeHalvesGaugeRatioExplicit_apply (β e f : ℝ) :
    threeHalvesGaugeRatioExplicit β e f =
      (Real.sqrt 6 * e ^ 2 * (f ^ 2 - 1)) /
        Real.sqrt (Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3) := by rfl

/-- BPS Higgs potential `V(f)` in the `σ = 3/2` model. -/
def threeHalvesPotential (β e f : ℝ) : ℝ :=
  (1 / β) * (2 * threeHalvesY β e f ^ ((3 : ℝ) / 2) -
    3 * threeHalvesY β e f ^ ((1 : ℝ) / 2) + 1)

/-- Definitional unfolding of `threeHalvesPotential`. -/
theorem threeHalvesPotential_def :
    threeHalvesPotential = fun β e f : ℝ ↦
      (1 / β) * (2 * threeHalvesY β e f ^ ((3 : ℝ) / 2) -
        3 * threeHalvesY β e f ^ ((1 : ℝ) / 2) + 1) := by rfl

/-- Pointwise evaluation of `threeHalvesPotential`. -/
@[simp]
theorem threeHalvesPotential_apply (β e f : ℝ) :
    threeHalvesPotential β e f =
      (1 / β) * (2 * threeHalvesY β e f ^ ((3 : ℝ) / 2) -
        3 * threeHalvesY β e f ^ ((1 : ℝ) / 2) + 1) := by rfl

/-- For `β ≥ 0`, `1 ≤ threeHalvesY β e f`. -/
theorem one_le_threeHalvesY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    1 ≤ threeHalvesY β e f := by
  rw [threeHalvesY_apply]
  have hle : (3 : ℝ) ≤ 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 := by
    have h0 : 0 ≤ 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
    linarith
  have hs : Real.sqrt 3 ≤ Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
    Real.sqrt_le_sqrt hle
  have hprod : 3 ≤ Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- Constitutive relation `Φ(threeHalvesY β e f; 3/2) = G(f)` for `β ≥ 0`. -/
theorem constitutivePhi_threeHalvesY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    constitutivePhi (3 / 2) (threeHalvesY β e f) = higgsSourceG β (3 / 2) e f := by
  rw [constitutivePhi_apply, higgsSourceG_apply, threeHalvesY_apply]
  have hexp : 2 * (3 / 2 : ℝ) - 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  set x : ℝ := β * e ^ 2 * (f ^ 2 - 1) ^ 2
  have hx1 : 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 = 4 * x + 3 := by dsimp [x]; ring
  have hx0 : 0 ≤ 4 * x + 3 := by dsimp [x]; positivity
  have hs : Real.sqrt (4 * x + 3) ^ 2 = 4 * x + 3 := Real.sq_sqrt hx0
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 3 * Real.sqrt (4 * x + 3)) ^ 2 = 3 * (4 * x + 3) := by
    rw [mul_pow, h3, hs]
  have hrhs : (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 = x / 3 := by
    dsimp [x]; ring
  rw [hx1, hrhs]
  nlinarith [hsq]

/-- Gauge-field ratio `e^2 (f^2 - 1) Y^(1 - 3/2) = threeHalvesGaugeRatio β e f` for `β ≥ 0`. -/
theorem threeHalves_gaugeRatio_eq {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    e ^ 2 * (f ^ 2 - 1) * threeHalvesY β e f ^ (1 - (3 / 2 : ℝ)) =
      threeHalvesGaugeRatio β e f := by
  have hYpos : 0 < threeHalvesY β e f := lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ e f)
  have hYp : threeHalvesY β e f ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
  rw [threeHalvesGaugeRatio_apply, Real.rpow_sub hYpos, Real.rpow_neg hYpos.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hYpos, Real.rpow_one]
  field_simp [hYpos.ne', hYp]

/-- Equivalence between `threeHalvesGaugeRatio` and `threeHalvesGaugeRatioExplicit` for `β ≥ 0`. -/
theorem threeHalvesGaugeRatio_eq_explicit {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    threeHalvesGaugeRatio β e f = threeHalvesGaugeRatioExplicit β e f := by
  have hYpos : 0 < threeHalvesY β e f := lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ e f)
  have hrad : Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) =
      Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hY_eq : threeHalvesY β e f =
      (Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3) / 6 := by
    rw [threeHalvesY_apply, hrad]
    ring
  have hnum0 : 0 ≤ Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3 := by positivity
  have hrpow : threeHalvesY β e f ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 6 / Real.sqrt (Real.sqrt (12 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 9) + 3) := by
    rw [Real.rpow_neg hYpos.le, ← Real.sqrt_eq_rpow, hY_eq, Real.sqrt_div hnum0, inv_div]
  rw [threeHalvesGaugeRatio_apply, threeHalvesGaugeRatioExplicit_apply, hrpow]
  ring

/-- BPS potential formula `bpsPotentialOfY β (3/2) (threeHalvesY β e f) =
threeHalvesPotential β e f` for `β > 0`. -/
theorem bpsPotentialOfY_threeHalvesY {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    bpsPotentialOfY β (3 / 2) (threeHalvesY β e f) = threeHalvesPotential β e f := by
  rw [bpsPotentialOfY_def, threeHalvesPotential_apply,
    show (2 * (3 / 2 : ℝ) - 1 : ℝ) = 2 by norm_num,
    show (2 * (3 / 2 : ℝ) : ℝ) = 3 by norm_num,
    show ((3 / 2 : ℝ) - 1 : ℝ) = 1 / 2 by norm_num]
  field_simp [hβ.ne']

/-- Global `C^∞` smoothness of `threeHalvesY β e` for `β ≥ 0`. -/
theorem contDiff_threeHalvesY {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) :
    ContDiff ℝ ∞ (threeHalvesY β e) := by
  have hfn : threeHalvesY β e = fun f : ℝ ↦
      (1 / 6 : ℝ) * (Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) + 3) :=
    funext fun f ↦ threeHalvesY_apply β e f
  rw [hfn]
  have hrad : ContDiff ℝ ∞ (fun f : ℝ ↦ 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
    (contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 2)).add contDiff_const
  have hsqrt : ContDiff ℝ ∞ (fun f : ℝ ↦ Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3)) :=
    hrad.sqrt fun f ↦ by
      have h0 : 0 ≤ 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
      linarith
  exact contDiff_const.mul ((contDiff_const.mul hsqrt).add contDiff_const)

/-- Smoothness of `threeHalvesY β e` on `[0, 1]` for `β ≥ 0`. -/
theorem contDiffOn_threeHalvesY {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) :
    ContDiffOn ℝ ∞ (threeHalvesY β e) (Set.Icc 0 1) :=
  (contDiff_threeHalvesY hβ e).contDiffOn

/-- Global `C^∞` smoothness of `threeHalvesPotential β e` on `ℝ` for `β > 0`. -/
theorem contDiff_threeHalvesPotential {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiff ℝ ∞ (threeHalvesPotential β e) := by
  have hrpow : ∀ p : ℝ, ContDiff ℝ ∞ (fun f : ℝ ↦ threeHalvesY β e f ^ p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro f
    have hYne : threeHalvesY β e f ≠ 0 :=
      (lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ.le e f)).ne'
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) hYne).comp f
      (contDiff_threeHalvesY hβ.le e).contDiffAt
  have hfn : threeHalvesPotential β e = fun f : ℝ ↦
      (1 / β) * (2 * threeHalvesY β e f ^ ((3 : ℝ) / 2) -
        3 * threeHalvesY β e f ^ ((1 : ℝ) / 2) + 1) :=
    funext fun f ↦ threeHalvesPotential_apply β e f
  rw [hfn]
  exact contDiff_const.mul
    (((contDiff_const.mul (hrpow ((3 : ℝ) / 2))).sub
      (contDiff_const.mul (hrpow ((1 : ℝ) / 2)))).add contDiff_const)

/-- Derivative identity `d/df (threeHalvesPotential β e f) = 2 f * threeHalvesGaugeRatio β e f`
for `β > 0`. -/
theorem hasDerivAt_threeHalvesPotential {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    HasDerivAt (threeHalvesPotential β e) (2 * f * threeHalvesGaugeRatio β e f) f := by
  have hYpos : 0 < threeHalvesY β e f := lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ.le e f)
  have hYdiff : DifferentiableAt ℝ (threeHalvesY β e) f :=
    (contDiff_threeHalvesY hβ.le e).differentiable (by decide) f
  have hrel :
      (fun x ↦ (threeHalvesY β e x - 1) * threeHalvesY β e x ^ (2 * (3 / 2 : ℝ) - 2)) =ᶠ[𝓝 f]
        fun x ↦ (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (x ^ 2 - 1) ^ 2 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa [constitutivePhi_apply, higgsSourceG_apply] using constitutivePhi_threeHalvesY hβ.le e x
  have hd := hasDerivAt_bpsPotential_of_constitutive hβ.ne' (by norm_num) hYpos hYdiff hrel
  have hVeq : (fun x ↦ bpsPotentialOfY β (3 / 2) (threeHalvesY β e x)) =
      threeHalvesPotential β e := by
    ext x
    exact bpsPotentialOfY_threeHalvesY hβ e x
  rw [hVeq, threeHalves_gaugeRatio_eq hβ.le] at hd
  exact hd

/-! ### Small-`β` Asymptotics and Maxwell--Higgs Limits -/

private lemma threeHalves_w_approx {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {Y w : ℝ} (hY1 : 1 ≤ Y) (hw1 : 1 ≤ w) (hw2 : w ^ 2 = Y)
    (hYeq : Y ^ 2 - Y = x / 3) :
    |w - (1 + x / 6 - 5 * x ^ 2 / 72 + 7 * x ^ 3 / 144)| ≤ 2 * x ^ 4 := by
  set R : ℝ := 1 + x / 3 - x ^ 2 / 9 + 2 * x ^ 3 / 27
  set Q : ℝ := 1 + x / 6 - 5 * x ^ 2 / 72 + 7 * x ^ 3 / 144
  have hR_ge : 1 ≤ R := by
    have h0 : 0 ≤ 2 * x ^ 3 / 27 := by positivity
    have h1 : x ^ 2 ≤ x := by nlinarith
    dsimp [R]; linarith
  have hYR_bound : |Y - R| ≤ x ^ 4 := by
    have hden : 1 ≤ Y + R - 1 := by linarith
    have hid : (Y - R) * (Y + R - 1) = x / 3 - (R ^ 2 - R) := by
      rw [← hYeq]; ring
    have hpoly : x / 3 - (R ^ 2 - R) =
        x ^ 4 * (-(5 / 81) + 4 / 243 * x + -(4 / 729) * x ^ 2) := by
      dsimp [R]; ring
    have hdiv : Y - R = (x / 3 - (R ^ 2 - R)) / (Y + R - 1) := by
      have hne : Y + R - 1 ≠ 0 := by linarith
      rw [← hid]
      field_simp [hne]
    rw [hdiv]
    refine abs_div_le_of_one_le hden ?_
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hx0 4)]
    have hfac : |-(5 / 81) + 4 / 243 * x + -(4 / 729) * x ^ 2| ≤ 1 :=
      abs_poly2_le hx0 hx1 (by norm_num)
    nlinarith [pow_nonneg hx0 4]
  have hRQ_bound : |R - Q ^ 2| ≤ x ^ 4 := by
    have hpoly : R - Q ^ 2 =
        x ^ 4 * (-(109 / 5184) + 35 / 5184 * x + -(49 / 20736) * x ^ 2) := by
      dsimp [R, Q]; ring
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hx0 4)]
    have hfac : |-(109 / 5184) + 35 / 5184 * x + -(49 / 20736) * x ^ 2| ≤ 1 :=
      abs_poly2_le hx0 hx1 (by norm_num)
    nlinarith [pow_nonneg hx0 4]
  have hwQ2 : |w ^ 2 - Q ^ 2| ≤ 2 * x ^ 4 := by
    rw [hw2]
    have htri := abs_sub_le Y R (Q ^ 2)
    linarith
  have hQ_ge : (1 / 2 : ℝ) ≤ Q := by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    dsimp [Q]; linarith
  have hsum : 1 ≤ w + Q := by linarith
  have hdiv : w - Q = (w ^ 2 - Q ^ 2) / (w + Q) := by
    have hne : w + Q ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hdiv]
  exact abs_div_le_of_one_le hsum hwQ2

private lemma threeHalves_pot_num_bound {x Y w : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hY1 : 1 ≤ Y) (hw1 : 1 ≤ w) (hw2 : w ^ 2 = Y) (hYeq : Y ^ 2 - Y = x / 3) :
    |2 * w ^ 3 - 3 * w + 1 - (x / 2 - x ^ 2 / 24 + 7 * x ^ 3 / 432)| ≤ 200 * x ^ 4 := by
  have hr := threeHalves_w_approx hx0 hx1 hY1 hw1 hw2 hYeq
  set Q : ℝ := 1 + x / 6 - 5 * x ^ 2 / 72 + 7 * x ^ 3 / 144
  set r : ℝ := w - Q
  have hQ_ge : 0 ≤ Q := by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    dsimp [Q]; linarith
  have hQ_le : Q ≤ 2 := by
    have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    dsimp [Q]; linarith
  have hr_le : |r| ≤ 2 := by
    have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
    linarith
  set P_rem : ℝ := 2 * Q ^ 3 - 3 * Q + 1 - (x / 2 - x ^ 2 / 24 + 7 * x ^ 3 / 432)
  set S_rem : ℝ := 6 * Q ^ 2 + 6 * Q * r + 2 * r ^ 2 - 3
  have hsplit : 2 * w ^ 3 - 3 * w + 1 - (x / 2 - x ^ 2 / 24 + 7 * x ^ 3 / 432) =
      P_rem + r * S_rem := by
    have hwQ : w = Q + r := by dsimp [r]; ring
    rw [hwQ]
    dsimp [P_rem, S_rem]
    ring
  have hPrem : |P_rem| ≤ x ^ 4 := by
    set q0 : ℝ := 11 / 96 + -(143 / 5184) * x + 1261 / 186624 * x ^ 2 +
      469 / 124416 * x ^ 3 + -(245 / 248832) * x ^ 4
    have hpoly : P_rem = x ^ 4 * (q0 + 343 / 1492992 * x ^ 5) := by
      dsimp [P_rem, Q, q0]
      ring
    have hq0 : |q0| ≤ 1 / 2 := abs_poly4_le hx0 hx1 (by norm_num)
    have hq1 : |343 / 1492992 * x ^ 5| ≤ 1 / 2 := by
      have h := abs_mul_pow_le_abs (a := (343 / 1492992 : ℝ)) hx0 hx1 5
      linarith [show |(343 / 1492992 : ℝ)| ≤ 1 / 2 by norm_num]
    have hsum : |q0 + 343 / 1492992 * x ^ 5| ≤ 1 :=
      le_trans (abs_add_le q0 _) (by linarith)
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hx0 4)]
    nlinarith [pow_nonneg hx0 4]
  have hSrem : |S_rem| ≤ 99 := threeHalves_Srem_bound hQ_ge hQ_le hr_le
  rw [hsplit]
  have htri := abs_add_le P_rem (r * S_rem)
  rw [abs_mul] at htri
  have hrS : |r| * |S_rem| ≤ (2 * x ^ 4) * 99 :=
    mul_le_mul hr hSrem (abs_nonneg _) (by positivity)
  linarith [pow_nonneg hx0 4]

/-- Small-`β` asymptotic expansion of `threeHalvesGaugeRatio` to order `O(β^3)` as `β → 0⁺`. -/
theorem threeHalvesGaugeRatio_isBigO (e f : ℝ) :
    (fun β ↦ threeHalvesGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) - (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
        (7 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 3) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  refine isBigO_nhdsGT_zero_of_bound c (5 * |e ^ 2 * (f ^ 2 - 1)| * c ^ 3) ?_
  intro β hβ0 hβ1
  set x : ℝ := β * c
  have hx0 : 0 ≤ x := by dsimp [x, c]; positivity
  set Y : ℝ := threeHalvesY β e f
  set w : ℝ := Y ^ (1 / 2 : ℝ)
  have hY1 : 1 ≤ Y := one_le_threeHalvesY hβ0.le e f
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hw1 : 1 ≤ w := Real.one_le_rpow hY1 (by norm_num)
  have hw2 : w ^ 2 = Y := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hYeq : Y ^ 2 - Y = x / 3 := by
    have hphi := constitutivePhi_threeHalvesY hβ0.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply] at hphi
    have hexp : 2 * (3 / 2 : ℝ) - 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hphi
    have hrhs : (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 = x / 3 := by
      dsimp [x, c]; ring
    nlinarith [hphi, hrhs]
  have hr := threeHalves_w_approx hx0 hβ1 hY1 hw1 hw2 hYeq
  set Q : ℝ := 1 + x / 6 - 5 * x ^ 2 / 72 + 7 * x ^ 3 / 144
  set r : ℝ := w - Q
  have hP0 : |1 - Q * (1 - x / 6 + 7 * x ^ 2 / 72)| ≤ x ^ 3 := by
    have hpoly : 1 - Q * (1 - x / 6 + 7 * x ^ 2 / 72) =
        x ^ 3 * (-(11 / 144) + 77 / 5184 * x + -(49 / 10368) * x ^ 2) := by
      dsimp [Q]; ring
    rw [hpoly, abs_mul, abs_of_nonneg (pow_nonneg hx0 3)]
    have hfac : |-(11 / 144) + 77 / 5184 * x + -(49 / 10368) * x ^ 2| ≤ 1 :=
      abs_poly2_le hx0 hβ1 (by norm_num)
    nlinarith [pow_nonneg hx0 3]
  have hlin_abs : |1 - x / 6 + 7 * x ^ 2 / 72| ≤ 2 := by
    rw [abs_le]
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hβ1
    constructor <;> linarith [sq_nonneg x]
  have hinv_bound : |w⁻¹ - (1 - x / 6 + 7 * x ^ 2 / 72)| ≤ 5 * x ^ 3 := by
    have hdiv : w⁻¹ - (1 - x / 6 + 7 * x ^ 2 / 72) =
        ((1 - Q * (1 - x / 6 + 7 * x ^ 2 / 72)) - r * (1 - x / 6 + 7 * x ^ 2 / 72)) / w := by
      have hwQ : w = Q + r := by dsimp [r]; ring
      have hwne : w ≠ 0 := by linarith
      rw [hwQ] at hwne ⊢
      field_simp [hwne]
      ring
    rw [hdiv]
    refine abs_div_le_of_one_le hw1 ?_
    have hr3 : |r| ≤ 2 * x ^ 3 := by
      have hx43 : x ^ 4 ≤ x ^ 3 := by nlinarith [pow_nonneg hx0 3]
      linarith
    have htri := abs_sub (1 - Q * (1 - x / 6 + 7 * x ^ 2 / 72))
      (r * (1 - x / 6 + 7 * x ^ 2 / 72))
    rw [abs_mul] at htri
    have hprod : |r| * |1 - x / 6 + 7 * x ^ 2 / 72| ≤ (2 * x ^ 3) * 2 :=
      mul_le_mul hr3 hlin_abs (abs_nonneg _) (by positivity)
    linarith
  have hYpow : Y ^ (-(1 / 2 : ℝ)) = w⁻¹ := by
    dsimp [w]
    exact Real.rpow_neg hYpos.le (1 / 2 : ℝ)
  have hid : threeHalvesGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) - (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
        (7 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5) =
      e ^ 2 * (f ^ 2 - 1) * (w⁻¹ - (1 - x / 6 + 7 * x ^ 2 / 72)) := by
    rw [threeHalvesGaugeRatio_apply]
    change e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 2 : ℝ)) - _ = _
    rw [hYpow]
    dsimp [x, c]
    ring
  rw [hid, abs_mul]
  have hmul := mul_le_mul_of_nonneg_left hinv_bound (abs_nonneg (e ^ 2 * (f ^ 2 - 1)))
  have hrhs : |e ^ 2 * (f ^ 2 - 1)| * (5 * x ^ 3) =
      (5 * |e ^ 2 * (f ^ 2 - 1)| * c ^ 3) * β ^ 3 := by
    dsimp [x]; ring
  linarith

/-- Small-`β` asymptotic expansion of `threeHalvesPotential` to order `O(β^3)` as `β → 0⁺`. -/
theorem threeHalvesPotential_isBigO (e f : ℝ) :
    (fun β ↦ threeHalvesPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
        (7 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 3) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  refine isBigO_nhdsGT_zero_of_bound c (200 * c ^ 4) ?_
  intro β hβ0 hβ1
  set x : ℝ := β * c
  have hx0 : 0 ≤ x := by dsimp [x, c]; positivity
  set Y : ℝ := threeHalvesY β e f
  set w : ℝ := Y ^ (1 / 2 : ℝ)
  have hY1 : 1 ≤ Y := one_le_threeHalvesY hβ0.le e f
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hw1 : 1 ≤ w := Real.one_le_rpow hY1 (by norm_num)
  have hw2 : w ^ 2 = Y := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hYeq : Y ^ 2 - Y = x / 3 := by
    have hphi := constitutivePhi_threeHalvesY hβ0.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply] at hphi
    have hexp : 2 * (3 / 2 : ℝ) - 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hphi
    have hrhs : (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 = x / 3 := by
      dsimp [x, c]; ring
    nlinarith [hphi, hrhs]
  have hw3 : Y ^ ((3 : ℝ) / 2) = w ^ 3 := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hV_num : threeHalvesPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
        (7 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6) =
      (2 * w ^ 3 - 3 * w + 1 - (x / 2 - x ^ 2 / 24 + 7 * x ^ 3 / 432)) / β := by
    rw [threeHalvesPotential_apply]
    change (1 / β) * (2 * Y ^ ((3 : ℝ) / 2) - 3 * Y ^ ((1 : ℝ) / 2) + 1) - _ = _
    rw [hw3]
    change (1 / β) * (2 * w ^ 3 - 3 * w + 1) - _ = _
    have hβne : β ≠ 0 := hβ0.ne'
    dsimp [x, c]
    field_simp [hβne]
  have hnum_abs := threeHalves_pot_num_bound hx0 hβ1 hY1 hw1 hw2 hYeq
  rw [hV_num, abs_div, abs_of_pos hβ0]
  have hx4 : x ^ 4 = c ^ 4 * β ^ 4 := by dsimp [x]; ring
  have hle : |2 * w ^ 3 - 3 * w + 1 - (x / 2 - x ^ 2 / 24 + 7 * x ^ 3 / 432)| / β ≤
      (200 * x ^ 4) / β :=
    div_le_div_of_nonneg_right hnum_abs hβ0.le
  have hsimp : (200 * x ^ 4) / β = (200 * c ^ 4) * β ^ 3 := by
    rw [hx4]
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp [hβne]
  linarith [pow_nonneg hx0 4]

/-- As `β → 0⁺`, `threeHalvesGaugeRatio β e f` tends to the Maxwell--Higgs gauge ratio
`e^2 (f^2 - 1)`. -/
theorem tendsto_threeHalvesGaugeRatio_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ threeHalvesGaugeRatio β e f) (𝓝[>] 0)
      (𝓝 (e ^ 2 * (f ^ 2 - 1))) := by
  refine tendsto_of_isBigO_cube (b₁ := -(1 / 6 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 3)
    (b₂ := (7 / 72 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 5) ?_
  have heq : (fun β ↦ threeHalvesGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) + -(1 / 6 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 3 * β +
        (7 / 72 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 5 * β ^ 2)) =
      fun β ↦ threeHalvesGaugeRatio β e f -
        (e ^ 2 * (f ^ 2 - 1) - (1 / 6 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 +
          (7 / 72 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 5) := by
    ext β; ring
  rw [heq]
  exact threeHalvesGaugeRatio_isBigO e f

/-- As `β → 0⁺`, `threeHalvesPotential β e f` tends to the Maxwell--Higgs potential
`(e^2 / 2) (f^2 - 1)^2`. -/
theorem tendsto_threeHalvesPotential_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ threeHalvesPotential β e f) (𝓝[>] 0)
      (𝓝 ((e ^ 2 / 2) * (f ^ 2 - 1) ^ 2)) := by
  refine tendsto_of_isBigO_cube (b₁ := -(1 / 24 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 4)
    (b₂ := (7 / 432 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 6) ?_
  have heq : (fun β ↦ threeHalvesPotential β e f -
      ((e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 + -(1 / 24 : ℝ) * e ^ 4 * (f ^ 2 - 1) ^ 4 * β +
        (7 / 432 : ℝ) * e ^ 6 * (f ^ 2 - 1) ^ 6 * β ^ 2)) =
      fun β ↦ threeHalvesPotential β e f -
        ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 24 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 +
          (7 / 432 : ℝ) * β ^ 2 * e ^ 6 * (f ^ 2 - 1) ^ 6) := by
    ext β; ring
  rw [heq]
  exact threeHalvesPotential_isBigO e f

/-! ### Fig. 4 (`Vsigma3p2.pdf`): Vacuum Zeros, Nonnegativity, and Sub-Maxwellian Domination -/

private lemma threeHalvesY_eq_one_of_sq_eq_one {β e f : ℝ} (hf : f ^ 2 = 1) :
    threeHalvesY β e f = 1 := by
  rw [threeHalvesY_apply, hf]
  have hrad : 4 * β * e ^ 2 * ((1 : ℝ) - 1) ^ 2 + 3 = 3 := by ring
  rw [hrad, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Vacuum zero at `f = 1`: `threeHalvesPotential β e 1 = 0` (`Fig. 4`). -/
theorem threeHalvesPotential_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    threeHalvesPotential β e 1 = 0 := by
  rw [threeHalvesPotential_apply, threeHalvesY_eq_one_of_sq_eq_one (one_pow 2),
    Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  ring

/-- Vacuum zero at `f = -1`: `threeHalvesPotential β e (-1) = 0` (`Fig. 4`). -/
theorem threeHalvesPotential_neg_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    threeHalvesPotential β e (-1) = 0 := by
  rw [threeHalvesPotential_apply, threeHalvesY_eq_one_of_sq_eq_one neg_one_sq,
    Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  ring

private lemma threeHalvesPotential_t_identities {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    let t : ℝ := threeHalvesY β e f ^ (1 / 2 : ℝ) - 1
    0 ≤ t ∧
      threeHalvesPotential β e f = (3 * t + 6 * t ^ 2 + 2 * t ^ 3) / β ∧
      (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 - threeHalvesPotential β e f =
        ((3 / 2 : ℝ) * t ^ 2 + 4 * t ^ 3 + (3 / 2 : ℝ) * t ^ 4) / β := by
  intro t
  set Y : ℝ := threeHalvesY β e f
  set w : ℝ := Y ^ (1 / 2 : ℝ)
  have hY1 : 1 ≤ Y := one_le_threeHalvesY hβ.le e f
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hw1 : 1 ≤ w := Real.one_le_rpow hY1 (by norm_num)
  have ht0 : 0 ≤ t := by dsimp [t, w]; linarith
  have hw_eq : w = 1 + t := by dsimp [t, w]; ring
  have hw2 : w ^ 2 = Y := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hw3 : Y ^ ((3 : ℝ) / 2) = w ^ 3 := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hV : threeHalvesPotential β e f = (3 * t + 6 * t ^ 2 + 2 * t ^ 3) / β := by
    rw [threeHalvesPotential_apply]
    change (1 / β) * (2 * Y ^ ((3 : ℝ) / 2) - 3 * w + 1) = _
    rw [hw3, hw_eq]
    field_simp [hβ.ne']
    ring
  have hphi := constitutivePhi_threeHalvesY hβ.le e f
  rw [constitutivePhi_apply, higgsSourceG_apply,
    show 2 * (3 / 2 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hphi
  have hmax : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 = (3 / 2 : ℝ) * Y * (Y - 1) / β := by
    have hβne : β ≠ 0 := hβ.ne'
    field_simp [hβne]
    nlinarith [hphi]
  have hdiff : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 - threeHalvesPotential β e f =
      ((3 / 2 : ℝ) * t ^ 2 + 4 * t ^ 3 + (3 / 2 : ℝ) * t ^ 4) / β := by
    rw [hmax, hV, ← hw2, hw_eq]
    field_simp [hβ.ne']
    ring
  exact ⟨ht0, hV, hdiff⟩

/-- Global nonnegativity of the `σ = 3/2` BPS Higgs potential for `β > 0` (`Fig. 4`). -/
theorem threeHalvesPotential_nonneg {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    0 ≤ threeHalvesPotential β e f := by
  obtain ⟨ht0, hV, _⟩ := threeHalvesPotential_t_identities hβ e f
  rw [hV]
  positivity

/-- Strict sub-Maxwellian domination (`Fig. 4`, `Vsigma3p2.pdf`): for `β > 0`, `e ≠ 0`, and
`f^2 ≠ 1`, `threeHalvesPotential β e f < (e^2 / 2) * (f^2 - 1)^2`. -/
theorem threeHalvesPotential_lt_maxwellPotential {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 ≠ 1) :
    threeHalvesPotential β e f < (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by
  obtain ⟨_, _, hdiff⟩ := threeHalvesPotential_t_identities hβ e f
  have hsub_ne : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
  have hpos_term : 0 < 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by positivity
  have hlt3 : (3 : ℝ) < 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 := by linarith
  have hsqrt_lt : Real.sqrt 3 < Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
    Real.sqrt_lt_sqrt (by norm_num) hlt3
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hmul_lt : 3 < Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) := by
    calc
      (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
      _ < Real.sqrt 3 * Real.sqrt (4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
        mul_lt_mul_of_pos_left hsqrt_lt hsqrt3_pos
  have hY_gt : 1 < threeHalvesY β e f := by
    rw [threeHalvesY_apply]
    linarith
  have hw_gt : 1 < threeHalvesY β e f ^ (1 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) < threeHalvesY β e f ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow zero_le_one hY_gt (by norm_num)
    simpa using h1
  set t : ℝ := threeHalvesY β e f ^ (1 / 2 : ℝ) - 1
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hdiff_pos : 0 < ((3 / 2 : ℝ) * t ^ 2 + 4 * t ^ 3 + (3 / 2 : ℝ) * t ^ 4) / β := by
    positivity
  change (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 - threeHalvesPotential β e f =
      ((3 / 2 : ℝ) * t ^ 2 + 4 * t ^ 3 + (3 / 2 : ℝ) * t ^ 4) / β at hdiff
  linarith

/-- For `e ≠ 0` and `f^2 ≠ 1`, the `σ = 3/2` BPS Higgs potential `threeHalvesPotential β e f`
is strictly decreasing in `β` on `(0, ∞)` (`Fig. 4`, `Vsigma3p2.pdf`). -/
theorem strictAntiOn_threeHalvesPotential_beta {e f : ℝ} (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    StrictAntiOn (fun β ↦ threeHalvesPotential β e f) (Set.Ioi 0) := by
  set c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  have hsub_ne : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℝ := fun w ↦ (2 * w ^ 2 + 2 * w - 1) / (w ^ 3 + w ^ 2)
  have hg_deriv : ∀ w ∈ Set.Ioi (1 : ℝ),
      HasDerivAt g ((-(w * (w + 2) * (2 * w ^ 2 - 1))) / (w ^ 3 + w ^ 2) ^ 2) w := by
    intro w hw
    have hw1 : 1 < w := Set.mem_Ioi.mp hw
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 2 * t - 1) (4 * w + 2) w := by
      have hd :=
        (((hasDerivAt_pow 2 w).const_mul 2).add ((hasDerivAt_id w).const_mul 2)).sub_const 1
      exact hd.congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t ^ 2) (3 * w ^ 2 + 2 * w) w := by
      exact ((hasDerivAt_pow 3 w).add (hasDerivAt_pow 2 w)).congr_deriv (by ring)
    have hden_pos : 0 < w ^ 3 + w ^ 2 := by positivity
    exact (hnum.div hden hden_pos.ne').congr_deriv (by ring)
  have hg_anti : StrictAntiOn g (Set.Ioi (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ)) ?_ ?_
    · exact fun w hw ↦ (hg_deriv w hw).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ioi] at hw
      have hw1 : 1 < w := Set.mem_Ioi.mp hw
      rw [(hg_deriv w hw).deriv]
      have h2w : 0 < 2 * w ^ 2 - 1 := by nlinarith
      have hnum_neg : -(w * (w + 2) * (2 * w ^ 2 - 1)) < 0 := by nlinarith
      have hden_pos : 0 < (w ^ 3 + w ^ 2) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hw_gt_one : ∀ β : ℝ, 0 < β → 1 < threeHalvesY β e f ^ (1 / 2 : ℝ) := by
    intro β hβ
    have hlt3 : (3 : ℝ) < 4 * β * c + 3 := by dsimp [c]; linarith [mul_pos hβ hc]
    have hsqrt_lt : Real.sqrt 3 < Real.sqrt (4 * β * c + 3) :=
      Real.sqrt_lt_sqrt (by norm_num) hlt3
    have hmul_lt : 3 < Real.sqrt 3 * Real.sqrt (4 * β * c + 3) := by
      calc (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
        _ < Real.sqrt 3 * Real.sqrt (4 * β * c + 3) :=
          mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
    have hY_gt : 1 < threeHalvesY β e f := by
      rw [threeHalvesY_apply]
      have hbc : 4 * β * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 = 4 * β * c + 3 := by dsimp [c]; ring
      rw [hbc]
      linarith
    simpa using Real.rpow_lt_rpow zero_le_one hY_gt (by norm_num : (0 : ℝ) < 1 / 2)
  have hV_eq : ∀ β : ℝ, 0 < β →
      threeHalvesPotential β e f = (c / 3) * g (threeHalvesY β e f ^ (1 / 2 : ℝ)) := by
    intro β hβ
    set Y : ℝ := threeHalvesY β e f
    set w : ℝ := Y ^ (1 / 2 : ℝ)
    have hY1 : 1 ≤ Y := one_le_threeHalvesY hβ.le e f
    have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
    have hw_gt : 1 < w := hw_gt_one β hβ
    have hw2 : w ^ 2 = Y := by
      dsimp [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      norm_num
    have hw3 : Y ^ ((3 : ℝ) / 2) = w ^ 3 := by
      dsimp [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      norm_num
    have hphi := constitutivePhi_threeHalvesY hβ.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply,
      show 2 * (3 / 2 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hphi
    have hcb : c * β = 3 * (w ^ 4 - w ^ 2) := by
      have hrhs : (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 = c * β / 3 := by
        dsimp [c]; ring
      have hw4 : Y ^ 2 = w ^ 4 := by rw [← hw2]; ring
      nlinarith [hphi, hrhs, hw2, hw4]
    have hden_ne : w ^ 3 + w ^ 2 ≠ 0 := by positivity
    rw [threeHalvesPotential_apply]
    change (1 / β) * (2 * Y ^ ((3 : ℝ) / 2) - 3 * w + 1) = (c / 3) * g w
    rw [hw3]
    dsimp only [g]
    field_simp [hβ.ne', hden_ne]
    linear_combination -(2 * w * (w + 1) - 1) * hcb
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₁0 : 0 < β₁ := Set.mem_Ioi.mp hβ₁
  have hβ₂0 : 0 < β₂ := Set.mem_Ioi.mp hβ₂
  have hrad_lt : 4 * β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 < 4 * β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 := by
    have h1 : 4 * β₁ * c + 3 < 4 * β₂ * c + 3 := by nlinarith
    have he1 : 4 * β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 = 4 * β₁ * c + 3 := by dsimp [c]; ring
    have he2 : 4 * β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3 = 4 * β₂ * c + 3 := by dsimp [c]; ring
    linarith
  have hY0 : 0 ≤ threeHalvesY β₁ e f := (one_le_threeHalvesY hβ₁0.le e f).trans' zero_le_one
  have hY_lt : threeHalvesY β₁ e f < threeHalvesY β₂ e f := by
    rw [threeHalvesY_apply, threeHalvesY_apply]
    have hsqrt_lt : Real.sqrt (4 * β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) <
        Real.sqrt (4 * β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
      Real.sqrt_lt_sqrt (by positivity) hrad_lt
    have hmul : Real.sqrt 3 * Real.sqrt (4 * β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) <
        Real.sqrt 3 * Real.sqrt (4 * β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 + 3) :=
      mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
    linarith
  have hw_lt : threeHalvesY β₁ e f ^ (1 / 2 : ℝ) < threeHalvesY β₂ e f ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hY0 hY_lt (by norm_num)
  dsimp only
  rw [hV_eq β₁ hβ₁0, hV_eq β₂ hβ₂0]
  exact mul_lt_mul_of_pos_left (hg_anti (hw_gt_one β₁ hβ₁0) (hw_gt_one β₂ hβ₂0) hw_lt)
    (div_pos hc (by norm_num))

/-! ### BPS Stressless and Euler--Lagrange Wiring (`σ = 3/2`) -/

/-- When `a' / r = threeHalvesGaugeRatio β e f` with `β ≥ 0` and `e, r ≠ 0`, the general
auxiliary variable `auxY β (3 / 2) e a' r` equals `threeHalvesY β e f`. -/
theorem auxY_threeHalves_eq_of_gaugeRatio {β e f a' r : ℝ} (hβ : 0 ≤ β) (he : e ≠ 0)
    (hr : r ≠ 0) (ha' : a' / r = threeHalvesGaugeRatio β e f) :
    auxY β (3 / 2) e a' r = threeHalvesY β e f := by
  set Y : ℝ := threeHalvesY β e f
  have hY1 : 1 ≤ Y := one_le_threeHalvesY hβ e f
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hYne : Y ≠ 0 := hYpos.ne'
  have hphi := constitutivePhi_threeHalvesY hβ e f
  rw [constitutivePhi_apply, higgsSourceG_apply,
    show 2 * (3 / 2 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hphi
  have hpow : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = Y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
    exact Real.rpow_neg_one Y
  rw [auxY_def]
  have ha'_sq : a' ^ 2 / (2 * (e * r) ^ 2) = (a' / r) ^ 2 / (2 * e ^ 2) := by
    field_simp [he, hr]
  rw [ha'_sq, ha', threeHalvesGaugeRatio_apply]
  change 1 + (β / (3 / 2)) * ((e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 2 : ℝ))) ^ 2 / (2 * e ^ 2)) =
    Y
  have hsq : (e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 2 : ℝ))) ^ 2 = e ^ 4 * (f ^ 2 - 1) ^ 2 * Y⁻¹ := by
    calc
      (e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 2 : ℝ))) ^ 2
          = e ^ 4 * (f ^ 2 - 1) ^ 2 * (Y ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
      _ = e ^ 4 * (f ^ 2 - 1) ^ 2 * Y⁻¹ := by rw [hpow]
  rw [hsq]
  field_simp [he, hYne]
  nlinarith [hphi]

/-- Sufficiency of the first-order `σ = 3/2` Bogomol'nyi equations: any nonnegative radial
profile `(f, a)` satisfying `f' = a f / s` and `a' / s = threeHalvesGaugeRatio β e (f s)` on
`(0, ∞)` has vanishing spatial stresses (`T^r_r = T^θ_θ = 0`), vanishing radial covariant
divergence (`∇_μ T^μ_r = 0`), and satisfies both radial Euler--Lagrange equations at `r`. -/
theorem threeHalves_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = threeHalvesGaugeRatio β e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (3 / 2) e (threeHalvesPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (3 / 2) e (threeHalvesPotential β e) (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
        2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ (3 / 2) e (threeHalvesPotential β e) (nielsenOlesenA n e a)
          (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D
        (higgsRadialLagrangian β (3 / 2) e (threeHalvesPotential β e) a (deriv a))
        f r = 0 ∧
      TauCeti.eulerLagrange1D
        (gaugeRadialLagrangian β (3 / 2) e (threeHalvesPotential β e) f (deriv f))
        a r = 0 := by
  have haux : ∀ s ∈ Set.Ioi (0 : ℝ),
      auxY β (3 / 2) e (deriv a s) s = threeHalvesY β e (f s) :=
    fun s hs ↦ auxY_threeHalves_eq_of_gaugeRatio hβ.le he hs.ne' (ha_bps s hs)
  have hGcont : ContinuousAt (threeHalvesGaugeRatio β e) (f r) := by
    have hfn : threeHalvesGaugeRatio β e =
        fun x ↦ e ^ 2 * (x ^ 2 - 1) * threeHalvesY β e x ^ (-(1 / 2 : ℝ)) :=
      funext (threeHalvesGaugeRatio_apply β e)
    have hYne : threeHalvesY β e (f r) ≠ 0 :=
      (lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ.le e (f r))).ne'
    rw [hfn]
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).mul
      (((contDiff_threeHalvesY hβ.le e).continuous.continuousAt).rpow_const (Or.inl hYne))
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' (by norm_num) he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps hGcont (hf_bps r hr).continuousAt)
    (fun s hs ↦ by
      rw [haux s hs]
      exact lt_of_lt_of_le one_pos (one_le_threeHalvesY hβ.le e (f s)))
    (fun s hs ↦ by
      rw [haux s hs, threeHalves_gaugeRatio_eq hβ.le]
      exact ha_bps s hs)
    (fun s hs ↦ by rw [haux s hs, bpsPotentialOfY_threeHalvesY hβ])
    ((hasDerivAt_threeHalvesPotential hβ e (f r)).congr_deriv (by rw [ha_bps r hr]))

end Papers.arxiv_2609_08111
end
