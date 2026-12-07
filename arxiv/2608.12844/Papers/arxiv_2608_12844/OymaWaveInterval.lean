module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaWaveLift

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Circle.Metric

/-!
# Quantitative Circle-Lift Estimates for Separated Tail and Cut Intervals

This module supplies the single-step angular lifting, $C^1$-distortion, and cut-interval
capture lemmas used by `Papers.«arxiv-2608.12844».OymaWaveSweep`:

1. `oymaLiftRotG` and its circle-lift image/monotonicity properties (`oymaLiftRotG_apply`,
   `oymaLiftRotG_exp_eq`, `oymaLiftRotG_image_Icc`).
2. Stepwise quantitative bounds `oymaStepDrift`, `oymaStepLen`, `oymaStepCurve`, and
   `oymaStepEtaPsi`.
3. `oymaLiftRotG_interval_separated`: lifts any interval `[u, v]` at distance `≥ n * (s / 8)`
   from `t₀` with exact drift, expansion (`1 ≤ v' - u'`), and length distortion `exp δ_len`.
4. `oymaLiftRotG_cut_interval`: lifts the active interval `[lo, hi]` around midpoint `t₀`,
   producing left/right surviving subintervals and a compact interior curve `C_set` capturing
   `(1 - 5 * ε₁) * (π / 2)` of the consumed arc length.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Circle lift of `oymaRotG` and elementary step bounds -/

/-- Real angular lift in `(0, 2π)` of `oymaRotG (Circle.exp t₀) θ a (Circle.exp t)` when
unimodular, defaulting to `0` otherwise. -/
def oymaLiftRotG (t₀ θ a t : ℝ) : ℝ :=
  if h : ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1 then
    circleLift ⟨oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr h⟩
  else 0

/-- Definitional formula for `oymaLiftRotG`. -/
theorem oymaLiftRotG_def (t₀ θ a t : ℝ) :
    oymaLiftRotG t₀ θ a t =
      if h : ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1 then
        circleLift ⟨oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ),
          mem_sphere_zero_iff_norm.mpr h⟩
      else 0 := by simp only [oymaLiftRotG]

/-- Evaluation of `oymaLiftRotG` when the boundary value is unimodular. -/
theorem oymaLiftRotG_apply {t₀ θ a t : ℝ}
    (h1 : ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1) :
    oymaLiftRotG t₀ θ a t =
      circleLift ⟨oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ),
        mem_sphere_zero_iff_norm.mpr h1⟩ := by
  dsimp only [oymaLiftRotG]
  simp only [h1, ↓reduceDIte]

/-- Lifted angle membership in `(0, 2π)` and exponential reconstruction for `oymaLiftRotG`. -/
theorem oymaLiftRotG_exp_eq {t₀ θ a t : ℝ}
    (h1 : ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1)
    (hne : oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) ≠ 1) :
    oymaLiftRotG t₀ θ a t ∈ Ioo 0 (2 * π) ∧
      (Circle.exp (oymaLiftRotG t₀ θ a t) : ℂ) =
        oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) := by
  rw [oymaLiftRotG_apply h1]
  have hne_c : (⟨oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ),
      mem_sphere_zero_iff_norm.mpr h1⟩ : Circle) ≠ 1 := fun hc ↦
    hne (by simpa using congrArg ((↑) : Circle → ℂ) hc)
  obtain ⟨hm, he⟩ := circleLift_properties.2.1 _ hne_c
  exact ⟨hm, congrArg ((↑) : Circle → ℂ) he⟩

/-- Step `n` angular drift budget at scale `(c₀, η₀, s)`. -/
def oymaStepDrift (c₀ η₀ s : ℝ) (n : ℕ) : ℝ :=
  4 * π * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀)

/-- Definitional formula for `oymaStepDrift`. -/
theorem oymaStepDrift_def (c₀ η₀ s : ℝ) (n : ℕ) :
    oymaStepDrift c₀ η₀ s n =
      4 * π * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) := by rfl

/-- Step `n` arc-length distortion budget at scale `(c₀, η₀, s)`. -/
def oymaStepLen (c₀ η₀ s : ℝ) (n : ℕ) : ℝ :=
  8 * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) +
    16 * (2 * c₀ * s) ^ 2 * (256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2)

/-- Definitional formula for `oymaStepLen`. -/
theorem oymaStepLen_def (c₀ η₀ s : ℝ) (n : ℕ) :
    oymaStepLen c₀ η₀ s n =
      8 * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) +
        16 * (2 * c₀ * s) ^ 2 * (256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) := by rfl

/-- Step `n` curve-ball and curve-length distortion budget at scale `(c₀, η₀, s)`. -/
def oymaStepCurve (c₀ η₀ s : ℝ) (n : ℕ) : ℝ :=
  8 * (2 * c₀ * s) ^ 2 * (32 / ((n : ℝ) * s) + 2 / η₀) +
    16 * (2 * c₀ * s) ^ 2 * (1024 / ((n : ℝ) ^ 2 * s ^ 2) + 4 / η₀ ^ 2)

/-- Definitional formula for `oymaStepCurve`. -/
theorem oymaStepCurve_def (c₀ η₀ s : ℝ) (n : ℕ) :
    oymaStepCurve c₀ η₀ s n =
      8 * (2 * c₀ * s) ^ 2 * (32 / ((n : ℝ) * s) + 2 / η₀) +
        16 * (2 * c₀ * s) ^ 2 * (1024 / ((n : ℝ) ^ 2 * s ^ 2) + 4 / η₀ ^ 2) := by rfl

/-- Step `n` inverse-domain ball shrinkage budget at scale `(θ, c₀, η₀, s)`. -/
def oymaStepEtaPsi (θ c₀ η₀ s : ℝ) (n : ℕ) : ℝ :=
  64 * (2 * c₀ * s) ^ 2 / (θ / 1024) * (256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2)

/-- Definitional formula for `oymaStepEtaPsi`. -/
theorem oymaStepEtaPsi_def (θ c₀ η₀ s : ℝ) (n : ℕ) :
    oymaStepEtaPsi θ c₀ η₀ s n =
      64 * (2 * c₀ * s) ^ 2 / (θ / 1024) * (256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) := by rfl

/-- Upper bound `Real.exp x ≤ (1 - x)⁻¹` on `[0, 1)`. -/
theorem exp_le_inv_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - x)⁻¹ := inv_anti₀ h1mx hexp

/-- Linear upper bound `Real.exp x ≤ 1 + 2 * x` on `[0, 1 / 2]`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 := exp_le_inv_one_sub hx0 (by linarith)
  refine h1.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [sq_nonneg x]

/-- Lower bound `θ / 4 ≤ Real.tan (θ / 2)` for `θ ∈ (0, π / 8]`. -/
theorem tan_half_ge_quarter {θ : ℝ} (hθ0 : 0 < θ) (hθle : θ ≤ π / 8) :
    θ / 4 ≤ Real.tan (θ / 2) := by
  have hx0 : 0 < θ / 2 := half_pos hθ0
  have hx1 : θ / 2 ≤ 1 / 4 := by linarith [Real.pi_lt_four]
  have hsin := Real.sin_gt_sub_cube hx0
  have hcos_le : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsq : (θ / 2) ^ 2 ≤ 1 / 16 := by nlinarith only [hx0, hx1]
  have hcube : (θ / 2) ^ 3 / 6 ≤ θ / 4 := by
    have h1 : (θ / 2) ^ 3 = (θ / 2) * (θ / 2) ^ 2 := by ring
    have h2 : (θ / 2) * (θ / 2) ^ 2 ≤ (θ / 2) * (1 / 16) :=
      mul_le_mul_of_nonneg_left hsq hx0.le
    linarith only [h1, h2, hx0]
  have hsin_lb : θ / 4 ≤ Real.sin (θ / 2) := by linarith only [hsin, hcube]
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
  exact (mul_le_of_le_one_right (by positivity) hcos_le).trans hsin_lb

private lemma inv_min_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / min x y ≤ 1 / x + 1 / y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

private lemma inv_min_sq_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (min x y) ^ 2 ≤ 1 / x ^ 2 + 1 / y ^ 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

private lemma oymaLiftRotG_image_Icc {t₀ θ a u v : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (huv : u ≤ v)
    (harc : ∀ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a)
    (h1 : ∀ t ∈ Icc u v, ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1)
    (hne1 : ∀ t ∈ Icc u v, oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) ≠ 1)
    (hmono : StrictMonoOn (oymaLiftRotG t₀ θ a) (Icc u v)) :
    oymaLiftRotG t₀ θ a '' Icc u v = Icc (oymaLiftRotG t₀ θ a u) (oymaLiftRotG t₀ θ a v) := by
  obtain ⟨_, ⟨W, _, hUW, hg_diff⟩, _⟩ := oymaRotG_properties (Circle.exp t₀) hθ ha
  let fc : Circle → Circle := fun ξ ↦
    if h : ‖oymaRotG (Circle.exp t₀) θ a (ξ : ℂ)‖ = 1 then
      ⟨oymaRotG (Circle.exp t₀) θ a (ξ : ℂ), mem_sphere_zero_iff_norm.mpr h⟩
    else 1
  have hfc_eq : ∀ t ∈ Icc u v, (fc (Circle.exp t) : ℂ) =
      oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) := fun t ht ↦
    congrArg ((↑) : Circle → ℂ) (dite_eq_left (h1 t ht))
  have hfc_cont : ContinuousOn fc (Circle.exp '' Icc u v) := by
    refine (Topology.IsInducing.subtypeVal (Y := ℂ)).continuousOn_iff.mpr ?_
    have hcont_g : ContinuousOn (fun ξ : Circle ↦ oymaRotG (Circle.exp t₀) θ a (ξ : ℂ))
        (Circle.exp '' Icc u v) :=
      hg_diff.continuousOn.comp continuous_subtype_val.continuousOn
        fun ξ ⟨t, ht, hteq⟩ ↦ hUW (Or.inr ⟨ξ, hteq ▸ harc t ht, rfl⟩)
    exact hcont_g.congr fun ξ ⟨t, ht, hteq⟩ ↦ hteq ▸ hfc_eq t ht
  have hne_c : ∀ ξ ∈ Circle.exp '' Icc u v, fc ξ ≠ 1 := by
    rintro _ ⟨t, ht, rfl⟩ hc
    have hc' := congrArg ((↑) : Circle → ℂ) hc
    rw [hfc_eq t ht, Circle.coe_one] at hc'
    exact hne1 t ht hc'
  have hcomp : ContinuousOn (fun t ↦ circleLift (fc (Circle.exp t))) (Icc u v) :=
    circleLift_properties.2.2.comp
      (hfc_cont.comp Circle.exp.continuous.continuousOn (mapsTo_image _ _))
      fun t ht ↦ hne_c _ (mem_image_of_mem _ ht)
  have hcont : ContinuousOn (oymaLiftRotG t₀ θ a) (Icc u v) := hcomp.congr fun t ht ↦ by
    rw [oymaLiftRotG_apply (h1 t ht)]
    congr 1; apply Subtype.ext; exact (hfc_eq t ht).symm
  refine Subset.antisymm ?_ (intermediate_value_Icc huv hcont)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hmono.monotoneOn (left_mem_Icc.mpr huv) ht ht.1,
    hmono.monotoneOn ht (right_mem_Icc.mpr huv) ht.2⟩

private lemma oymaParams_a_max_bounds {ε₁ θ c₀ s : ℝ} (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2)) (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hs_half : s ≤ 1 / 2) :
    0 < θ ∧ θ ≤ π / 8 ∧ θ < π / 4 ∧ 0 < c₀ ∧ c₀ < 1 / 2 ^ 28 ∧
      2 * c₀ * s ≤ Real.tan (θ / 2) / 2 ∧ 2 * c₀ * s ≤ θ / 1024 ∧ 2 * c₀ * s ≤ 1 / 2 := by
  have hε₁_pos : 0 < ε₁ := hε₁.1
  have hθ_pos : 0 < θ := by rw [hθ_def]; exact lt_min (by positivity) (by positivity)
  have hθ_le : θ ≤ π / 8 := hθ_def ▸ min_le_left _ _
  have hθ4 : θ < π / 4 := lt_of_le_of_lt hθ_le (by linarith only [Real.pi_pos])
  have hθ_half : θ < 1 / 2 := hθ_le.trans_lt (by linarith only [Real.pi_lt_four])
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  have hc₀_lt : c₀ < 1 / 2 ^ 28 := by
    rw [hc₀_def]; have hsq : θ ^ 2 < 1 / 4 := by nlinarith only [hθ_pos, hθ_half]
    nlinarith only [hε₁.1, hε₁.2, hsq]
  have ha_le_theta : 2 * c₀ * s ≤ θ / 1024 := by
    rw [hc₀_def]
    have hθsq : θ ^ 2 ≤ θ := by nlinarith only [hθ_pos, hθ_half]
    have hε1 : ε₁ * θ ^ 2 ≤ θ := by nlinarith only [hε₁.2, hθ_pos, hθsq]
    by_cases hs_nn : 0 ≤ s
    · have hprod' : ε₁ * θ ^ 2 * s ≤ θ * (1 / 2) := mul_le_mul hε1 hs_half hs_nn hθ_pos.le
      linarith only [hprod', hθ_pos]
    · have hs_neg : s < 0 := lt_of_not_ge hs_nn
      have hneg : 2 * (ε₁ * θ ^ 2 / 2 ^ 22) * s < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hs_neg
      linarith only [hneg, hθ_pos]
  have htan := tan_half_ge_quarter hθ_pos hθ_le
  exact ⟨hθ_pos, hθ_le, hθ4, hc₀_pos, hc₀_lt, ha_le_theta.trans (by linarith only [htan, hθ_pos]),
    ha_le_theta, by linarith only [ha_le_theta, hθ_half]⟩

/-! ### Section 2: Separated interval lifting under `oymaRotG` -/

/-- Lifts a closed interval `[u, v] ⊆ [η₀, 2π - η₀]` separated from `t₀` by `n * (s / 8)` under
`oymaLiftRotG t₀ θ a`, proving unimodularity avoiding `1`, drift `oymaStepDrift`, strict
monotonicity, length expansion `v - u ≤ v' - u'`, and length distortion `exp (oymaStepLen)`. -/
theorem oymaLiftRotG_interval_separated {η₀ ε₁ θ c₀ s t₀ a u v : ℝ} {n : ℕ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2)) (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hs_pos : 0 < s) (hs_half : s ≤ 1 / 2) (hs_eta : s ≤ η₀ / 8)
    (ha_pos : 0 < a) (ha_le : a ≤ 2 * c₀ * s)
    (ht₀_mem : t₀ ∈ Icc η₀ (2 * π - η₀))
    (huv_lt : u < v) (huv_bd : η₀ ≤ u ∧ v ≤ 2 * π - η₀)
    (hn_pos : 1 ≤ n)
    (hsep : ∀ t ∈ Icc u v, (n : ℝ) * (s / 8) ≤ |t - t₀|)
    (hwid : s / 8 ≤ v - u) :
    let g := oymaRotG (Circle.exp t₀) θ a
    let u' := oymaLiftRotG t₀ θ a u
    let v' := oymaLiftRotG t₀ θ a v
    (∀ t ∈ Icc u v, ‖g (Circle.exp t : ℂ)‖ = 1 ∧ g (Circle.exp t : ℂ) ≠ 1) ∧
    (∀ t ∈ Icc u v,
      ‖g (Circle.exp t : ℂ) - (Circle.exp t : ℂ)‖ ≤ oymaStepDrift c₀ η₀ s n / (π / 2) ∧
      |oymaLiftRotG t₀ θ a t - t| ≤ oymaStepDrift c₀ η₀ s n) ∧
    (∀ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a ∧
      (Circle.exp (oymaLiftRotG t₀ θ a t) : ℂ) = g (Circle.exp t : ℂ) ∧
      oymaLiftRotG t₀ θ a t ∈ Ioo 0 (2 * π)) ∧
    u' < v' ∧ v - u ≤ v' - u' ∧
    v' - u' ≤ Real.exp (oymaStepLen c₀ η₀ s n) * (v - u) ∧
    StrictMonoOn (oymaLiftRotG t₀ θ a) (Icc u v) := by
  intro g u' v'
  obtain ⟨hθ_pos, _, hθ4_lt, hc₀_pos, hc₀_lt, ha_tan, _, ha_half⟩ :=
    oymaParams_a_max_bounds hε₁ hθ_def hc₀_def hs_half
  have ha_tan' : a ≤ Real.tan (θ / 2) / 2 := ha_le.trans ha_tan
  have ha_half' : a ≤ 1 / 2 := ha_le.trans ha_half
  have hθ4 : θ ∈ Ioo 0 (π / 4) := ⟨hθ_pos, hθ4_lt⟩
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4_lt (by linarith only [Real.pi_pos])⟩
  let d : ℝ := min ((n : ℝ) * s / 16) η₀
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hd_pos : 0 < d := lt_min (by positivity) hη₀.1
  have h4a_d : 4 * a ≤ d := by
    have hc8 : 8 * c₀ * s ≤ s / 16 := by nlinarith only [hc₀_pos, hc₀_lt, hs_pos]
    have hc8_eta : 8 * c₀ * s ≤ η₀ := by
      have : 8 * c₀ * s ≤ s := by nlinarith only [hc₀_pos, hc₀_lt, hs_pos]
      linarith only [this, hs_eta, hs_pos]
    exact le_min (by nlinarith only [ha_le, hc8, hn_ge, hs_pos]) (by linarith only [ha_le, hc8_eta])
  have hd_ge_s16 : s / 16 ≤ d :=
    le_min (by nlinarith only [hn_ge, hs_pos]) (by linarith only [hs_eta, hs_pos])
  have hd_inv : 1 / d ≤ 16 / ((n : ℝ) * s) + 1 / η₀ := by
    have h1 := inv_min_le_add (by positivity : 0 < (n : ℝ) * s / 16) hη₀.1
    rwa [show 1 / ((n : ℝ) * s / 16) = 16 / ((n : ℝ) * s) by ring] at h1
  have hd_inv_sq : 1 / d ^ 2 ≤ 256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2 := by
    have h1 := inv_min_sq_le_add (by positivity : 0 < (n : ℝ) * s / 16) hη₀.1
    rwa [show 1 / ((n : ℝ) * s / 16) ^ 2 = 256 / ((n : ℝ) ^ 2 * s ^ 2) by ring] at h1
  have h2pi_gt_half : (1 / 2 : ℝ) < 2 / π := by
    rw [div_lt_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
  have h8a2_eta : 8 * a ^ 2 / d < (2 / π) * η₀ := by
    have h1 : 8 * a ^ 2 / d ≤ 8 * (2 * c₀ * s) ^ 2 / (s / 16) := by gcongr
    have h2 : 8 * (2 * c₀ * s) ^ 2 / (s / 16) = 512 * c₀ ^ 2 * s := by
      field_simp [hs_pos.ne']; ring
    have hc : 512 * c₀ ^ 2 ≤ 1 := by nlinarith only [hc₀_pos, hc₀_lt]
    have h3 : 512 * c₀ ^ 2 * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
    have h4 : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
    linarith only [h1, h2, h3, h4, hs_eta, hs_pos]
  have ha_eta : 40 * a < (2 / π) * η₀ := by
    have h1 : 40 * a ≤ 80 * c₀ * s := by linarith only [ha_le]
    have hc : 80 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
    have h2 : 80 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
    have h3 : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
    linarith only [h1, h2, h3, hs_eta, hs_pos]
  have h_pt : ∀ t ∈ Icc u v,
      t ∈ Icc η₀ (2 * π - η₀) ∧
      2 * Real.arctan a < |t - t₀| ∧ |t - t₀| < 2 * π - 2 * Real.arctan a ∧
      d ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ ∧
      ‖g (Circle.exp t : ℂ)‖ = 1 ∧ g (Circle.exp t : ℂ) ≠ 1 ∧
      ‖g (Circle.exp t : ℂ) - (Circle.exp t : ℂ)‖ ≤ oymaStepDrift c₀ η₀ s n / (π / 2) ∧
      |oymaLiftRotG t₀ θ a t - t| ≤ oymaStepDrift c₀ η₀ s n := by
    intro t ht
    have ht_bd : t ∈ Icc η₀ (2 * π - η₀) := ⟨huv_bd.1.trans ht.1, ht.2.trans huv_bd.2⟩
    have hsep_t : (n : ℝ) * (s / 8) ≤ |t - t₀| := hsep t ht
    have hcut1 : 2 * Real.arctan a < |t - t₀| := by
      have h1 : 2 * Real.arctan a ≤ 2 * a := by linarith only [Real.arctan_le_self ha_pos.le]
      have h2 : 2 * a ≤ 4 * c₀ * s := by linarith only [ha_le]
      have hc : 4 * c₀ < 1 / 8 := by linarith only [hc₀_pos, hc₀_lt]
      have h3 : 4 * c₀ * s < s / 8 := by nlinarith only [hc, hs_pos]
      have h4 : s / 8 ≤ (n : ℝ) * (s / 8) := le_mul_of_one_le_left (by positivity) hn_ge
      linarith only [h1, h2, h3, h4, hsep_t]
    have hcut2 : |t - t₀| < 2 * π - 2 * Real.arctan a := by
      have hsub : |t - t₀| ≤ 2 * π - 2 * η₀ :=
        abs_sub_le_iff.mpr
          ⟨by linarith only [ht_bd.2, ht₀_mem.1], by linarith only [ht_bd.1, ht₀_mem.2]⟩
      have h1 : 2 * Real.arctan a ≤ 4 * c₀ * s := by
        linarith only [Real.arctan_le_self ha_pos.le, ha_le]
      have hc : 4 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
      have h2 : 4 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
      linarith only [hsub, h1, h2, hs_eta, hη₀.1, hs_pos]
    have hd_chord : d ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ := by
      obtain ⟨hle, hgt⟩ := circleExp_dist_ge_of_mem_Icc hη₀.1.le ht₀_mem ht_bd
      rw [abs_sub_comm] at hle hgt
      rcases le_or_gt |t - t₀| π with hpi | hpi
      · have h1 : (2 / π) * ((n : ℝ) * (s / 8)) ≤ (2 / π) * |t - t₀| :=
          mul_le_mul_of_nonneg_left hsep_t (by positivity)
        have h2 : (1 / 2 : ℝ) ≤ 2 / π := by
          rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
        have h3 : (n : ℝ) * s / 16 ≤ (2 / π) * ((n : ℝ) * (s / 8)) := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n : ℝ) * (s / 8))
          linarith
        exact (min_le_left _ _).trans (h3.trans (h1.trans (hle hpi)))
      · have h1 : η₀ ≤ (4 / π) * η₀ := by
          have : 1 ≤ 4 / π := by rw [one_le_div Real.pi_pos]; linarith only [Real.pi_lt_four]
          exact le_mul_of_one_le_left hη₀.1.le this
        exact (min_le_right _ _).trans (h1.trans (hgt hpi))
    obtain ⟨h1, hne1⟩ := oymaRotG_arc_avoid_one_and_bound hθ4 ha_pos ha_tan' ha_half' ht_bd
      ht₀_mem hcut1 hcut2 ha_eta hd_pos (Or.inl ⟨h4a_d, hd_chord, h8a2_eta⟩)
    obtain ⟨hstab, _⟩ := oymaRotG_c1_stability (Circle.exp t₀) hθ2 ha_pos ha_tan' ha_half'
      hd_pos h4a_d (by rw [Circle.norm_coe]) hd_chord
    have hdrift_norm : ‖g (Circle.exp t : ℂ) - (Circle.exp t : ℂ)‖ ≤
        oymaStepDrift c₀ η₀ s n / (π / 2) := by
      have hdiv : oymaStepDrift c₀ η₀ s n / (π / 2) =
          8 * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) := by
        dsimp [oymaStepDrift]; field_simp [Real.pi_pos.ne']; ring
      rw [hdiv]
      calc ‖g (Circle.exp t : ℂ) - (Circle.exp t : ℂ)‖
          ≤ 8 * a ^ 2 / d := hstab
        _ = 8 * a ^ 2 * (1 / d) := by ring
        _ ≤ 8 * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) := by gcongr
    let ζ : Circle := ⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr h1⟩
    have hang := (circleLift_sub_angle_le (ζ := ζ) ht_bd h8a2_eta hstab).2
    have hdrift_ang : |oymaLiftRotG t₀ θ a t - t| ≤ oymaStepDrift c₀ η₀ s n := by
      rw [oymaLiftRotG_apply h1]
      calc |circleLift ζ - t|
          ≤ (π / 2) * (8 * a ^ 2 / d) := hang
        _ = 4 * π * a ^ 2 * (1 / d) := by ring
        _ ≤ 4 * π * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) := by gcongr
        _ = oymaStepDrift c₀ η₀ s n := rfl
    exact ⟨ht_bd, hcut1, hcut2, hd_chord, h1, hne1, hdrift_norm, hdrift_ang⟩
  have hu'v' : u' < v' := by
    have hu_mem : u ∈ Icc u v := left_mem_Icc.mpr huv_lt.le
    have hv_mem : v ∈ Icc u v := right_mem_Icc.mpr huv_lt.le
    have hdu := (h_pt u hu_mem).2.2.2.2.2.2.2
    have hdv := (h_pt v hv_mem).2.2.2.2.2.2.2
    have hη_pos : 0 < η₀ := hη₀.1
    have hδ_lt_s32 : oymaStepDrift c₀ η₀ s n < s / 32 := by
      have hs_le_ns : s ≤ (n : ℝ) * s := le_mul_of_one_le_left hs_pos.le hn_ge
      have hpi2 : oymaStepDrift c₀ η₀ s n ≤
          4 * π * (2 * c₀ * s) ^ 2 * (16 / s + 1 / η₀) := by
        dsimp [oymaStepDrift]; gcongr
      have hinv_eta : 1 / η₀ ≤ 1 / (8 * s) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hs_eta])
      have h18 : 1 / (8 * s) ≤ 1 / s :=
        one_div_le_one_div_of_le hs_pos (by linarith only [hs_pos])
      have hsum_inv : 16 / s + 1 / η₀ ≤ 17 / s := by
        have h17 : 16 / s + 1 / s = 17 / s := by ring
        linarith only [hinv_eta, h18, h17]
      have hmul : 4 * π * (2 * c₀ * s) ^ 2 * (16 / s + 1 / η₀) ≤
          4 * π * (4 * c₀ ^ 2 * s ^ 2) * (17 / s) := by
        rw [show (2 * c₀ * s) ^ 2 = 4 * c₀ ^ 2 * s ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      have heq : 4 * π * (4 * c₀ ^ 2 * s ^ 2) * (17 / s) =
          272 * π * c₀ ^ 2 * s := by field_simp [hs_pos.ne']; ring
      have hc : 272 * 4 * c₀ ^ 2 < 1 / 32 := by nlinarith only [hc₀_pos, hc₀_lt]
      have hpi_c : 272 * π * c₀ ^ 2 < 1 / 32 := by
        nlinarith only [hc, hc₀_pos, Real.pi_lt_four]
      have hfin : 272 * π * c₀ ^ 2 * s < s / 32 := by nlinarith only [hpi_c, hs_pos]
      linarith only [hpi2, hmul, heq, hfin]
    rw [abs_sub_le_iff] at hdu hdv
    dsimp only [u', v']
    linarith only [hdu.1, hdu.2, hdv.1, hdv.2, hδ_lt_s32, hwid]
  have harc_all : ∀ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a := fun t ht ↦
    oymaRot_mem_rotArc_of_abs_sub ha_pos (h_pt t ht).2.1 (h_pt t ht).2.2.1
  obtain ⟨_, ⟨W, hW_open, hUW, hg_diff⟩, _⟩ := oymaRotG_properties (Circle.exp t₀) hθ2 ha_pos
  obtain ⟨_, _, _, _, _, _, _, hg_inj, _, _, _⟩ :=
    oymaRotPsi_properties (Circle.exp t₀) hθ2 ha_pos ha_tan'
  have harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc u v) ⊆
      ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp t₀) a) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact Or.inr ⟨Circle.exp t, harc_all t ht, rfl⟩
  have hu0 : 0 < u := lt_of_lt_of_le hη₀.1 huv_bd.1
  have hv2 : v < 2 * π := lt_of_le_of_lt huv_bd.2 (by linarith only [hη₀.1])
  have h1_all : ∀ t ∈ Icc u v, ‖g (Circle.exp t : ℂ)‖ = 1 := fun t ht ↦ (h_pt t ht).2.2.2.2.1
  have hne1_all : ∀ t ∈ Icc u v, g (Circle.exp t : ℂ) ≠ 1 :=
    fun t ht ↦ (h_pt t ht).2.2.2.2.2.1
  have hord : circleLift ⟨g (Circle.exp u : ℂ),
        mem_sphere_zero_iff_norm.mpr (h1_all u (left_mem_Icc.mpr huv_lt.le))⟩ <
      circleLift ⟨g (Circle.exp v : ℂ),
        mem_sphere_zero_iff_norm.mpr (h1_all v (right_mem_Icc.mpr huv_lt.le))⟩ := by
    rw [← oymaLiftRotG_apply (h1_all u (left_mem_Icc.mpr huv_lt.le)),
      ← oymaLiftRotG_apply (h1_all v (right_mem_Icc.mpr huv_lt.le))]
    exact hu'v'
  obtain ⟨hstrict, hψ_prop⟩ := oymaRotG_lift_strictMonoOn huv_lt hu0 hv2 le_rfl huv_lt le_rfl
    (harc_sub.trans hUW) hg_diff (hg_inj.mono harc_sub) h1_all hne1_all hord
  have hstrict' : StrictMonoOn (oymaLiftRotG t₀ θ a) (Icc u v) := by
    refine fun x hx y hy hxy ↦ ?_
    rw [oymaLiftRotG_apply (h1_all x hx), oymaLiftRotG_apply (h1_all y hy)]
    have hlt := hstrict hx hy hxy
    dsimp only at hlt
    rwa [dite_eq_left_of_eq_true (eq_true (h1_all x hx)),
      dite_eq_left_of_eq_true (eq_true (h1_all y hy))] at hlt
  have hψ_prop' : ∀ t ∈ Icc u v, oymaLiftRotG t₀ θ a t ∈ Ioo 0 (2 * π) ∧
      (Circle.exp (oymaLiftRotG t₀ θ a t) : ℂ) = g (Circle.exp t : ℂ) := fun t ht ↦ by
    have hp := hψ_prop t ht
    dsimp only at hp
    rw [dite_eq_left_of_eq_true (eq_true (h1_all t ht))] at hp
    rwa [oymaLiftRotG_apply (h1_all t ht)]
  have hderiv_ge : ∀ t ∈ Ioo u v, 1 ≤ ‖deriv g (Circle.exp t : ℂ)‖ := fun t ht ↦
    oymaRotG_norm_deriv_ge_one (Circle.exp t₀) hθ2 ha_pos ha_tan'
      (harc_all t (Ioo_subset_Icc_self ht))
  obtain ⟨hu'0, hu'v'_e, hv'2, himg, hexp_len⟩ :=
    circleExp_image_Ioo_expand_of_lt huv_lt hu0 hv2 hW_open (harc_sub.trans hUW) hg_diff
      (hg_inj.mono harc_sub) h1_all hne1_all hderiv_ge hord
  have hu'_eq : circleLift ⟨g (Circle.exp u : ℂ),
      mem_sphere_zero_iff_norm.mpr (h1_all u (left_mem_Icc.mpr huv_lt.le))⟩ = u' :=
    (oymaLiftRotG_apply (h1_all u (left_mem_Icc.mpr huv_lt.le))).symm
  have hv'_eq : circleLift ⟨g (Circle.exp v : ℂ),
      mem_sphere_zero_iff_norm.mpr (h1_all v (right_mem_Icc.mpr huv_lt.le))⟩ = v' :=
    (oymaLiftRotG_apply (h1_all v (right_mem_Icc.mpr huv_lt.le))).symm
  dsimp only [g] at hu'_eq hv'_eq
  rw [hu'_eq] at hu'0 hu'v'_e himg hexp_len
  rw [hv'_eq] at hu'v'_e hv'2 himg hexp_len
  have hderiv_err : ∀ t ∈ Ioo u v, ‖deriv g (Circle.exp t : ℂ) - 1‖ ≤ oymaStepLen c₀ η₀ s n := by
    intro t ht
    have hstab := (oymaRotG_c1_stability (Circle.exp t₀) hθ2 ha_pos ha_tan' ha_half'
      hd_pos h4a_d (by rw [Circle.norm_coe]) (h_pt t (Ioo_subset_Icc_self ht)).2.2.2.1).2
    calc ‖deriv g (Circle.exp t : ℂ) - 1‖
        ≤ 8 * a ^ 2 * (1 / d) + 16 * a ^ 2 * (1 / d ^ 2) := by
          simpa [div_eq_mul_inv] using hstab
      _ ≤ 8 * (2 * c₀ * s) ^ 2 * (16 / ((n : ℝ) * s) + 1 / η₀) +
            16 * (2 * c₀ * s) ^ 2 * (256 / ((n : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) := by
          have hη_pos : 0 < η₀ := hη₀.1
          gcongr
      _ = oymaStepLen c₀ η₀ s n := rfl
  have hδlen_nn : 0 ≤ oymaStepLen c₀ η₀ s n := by
    have hη_pos : 0 < η₀ := hη₀.1
    dsimp [oymaStepLen]; positivity
  have hlen_le : v' - u' ≤ (1 + oymaStepLen c₀ η₀ s n) * (v - u) :=
    circleExp_image_Ioo_length_le huv_lt (by linarith only [hu0, hv2])
      (by linarith only [hu'0, hv'2]) (by linarith only [hδlen_nn])
      hW_open (harc_sub.trans hUW) hg_diff (hg_inj.mono (image_mono (image_mono Ioo_subset_Icc_self)
        |>.trans harc_sub)) himg hderiv_err
  have hlen_exp : v' - u' ≤ Real.exp (oymaStepLen c₀ η₀ s n) * (v - u) := by
    refine hlen_le.trans ?_
    have hexp1 : 1 + oymaStepLen c₀ η₀ s n ≤ Real.exp (oymaStepLen c₀ η₀ s n) := by
      linarith only [Real.add_one_le_exp (oymaStepLen c₀ η₀ s n)]
    exact mul_le_mul_of_nonneg_right hexp1 (sub_nonneg.mpr huv_lt.le)
  refine ⟨fun t ht ↦ ⟨h1_all t ht, hne1_all t ht⟩,
    fun t ht ↦ ⟨(h_pt t ht).2.2.2.2.2.2.1, (h_pt t ht).2.2.2.2.2.2.2⟩,
    fun t ht ↦ ⟨harc_all t ht, (hψ_prop' t ht).2, (hψ_prop' t ht).1⟩,
    hu'v', hexp_len, hlen_exp, hstrict'⟩

/-! ### Section 3: Cut-interval lifting and compact interior curve capture -/

/-- Executes the single-interval mushroom cut on `[lo, hi]` around midpoint `t₀ = (lo + hi) / 2`
with parameter `a = c₀ * (hi - lo)`, returning the left and right lifted boundary arms
`[l_lo, l_hi]` and `[r_lo, r_hi]` together with a compact curve `C_set ⊆ ball 0 1 ∩ closedBall
(Circle.exp t₀) (4 * c₀ * s)` capturing `(1 - 5 * ε₁) * (π / 2)` of the consumed boundary
length. -/
theorem oymaLiftRotG_cut_interval {η₀ ε₁ θ c₀ c_cut s lo₀ hi₀ lo hi initLen H_drift H_len : ℝ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2))
    (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hc_cut_def : c_cut = ε₁ ^ 2 / 512)
    (hs_pos : 0 < s) (hs_half : s ≤ 1 / 2) (hs_eta : s ≤ η₀ / 8)
    (hH_drift_nn : 0 ≤ H_drift)
    (hlo_gt : η₀ + 3 * H_drift ≤ lo₀) (hhi_lt : hi₀ + 3 * H_drift ≤ 2 * π - η₀)
    (hH_len_nn : 0 ≤ H_len) (hH_len_le : H_len ≤ c₀ / 32)
    (hlo_lt : lo < hi) (hlo_bd : lo₀ - H_drift ≤ lo) (hhi_bd : hi ≤ hi₀ + H_drift)
    (hwid : s / 2 < hi - lo) (hinit_pos : 0 < initLen) (hinit_le : initLen ≤ s)
    (hlen_bd : hi - lo ≤ Real.exp H_len * initLen) :
    let t₀ := (lo + hi) / 2
    let ζ₀ := Circle.exp t₀
    let a := c₀ * (hi - lo)
    let g := oymaRotG ζ₀ θ a
    let ψ := oymaRotPsi ζ₀ θ a
    0 < a ∧ a ≤ 2 * c₀ * s ∧ t₀ ∈ Icc η₀ (2 * π - η₀) ∧
      ∃ l_lo l_hi r_lo r_hi base : ℝ, ∃ C_set : Set ℂ,
        l_lo = oymaLiftRotG t₀ θ a lo ∧
        r_hi = oymaLiftRotG t₀ θ a hi ∧
        l_lo < l_hi ∧ l_hi < t₀ ∧ t₀ < r_lo ∧ r_lo < r_hi ∧
        |l_lo - lo| ≤ 32 * π * a ^ 2 / s ∧
        |r_hi - hi| ≤ 32 * π * a ^ 2 / s ∧
        s / 8 ≤ l_hi - l_lo ∧ s / 8 ≤ r_hi - r_lo ∧
        (l_hi - l_lo) + (r_hi - r_lo) ≤ (1 - (5 / 3) * c₀) * Real.exp H_len * initLen ∧
        IsCompact C_set ∧ C_set ⊆ ball (0 : ℂ) 1 ∧
        C_set ⊆ closedBall (ζ₀ : ℂ) (4 * c₀ * s) ∧
        0 ≤ base ∧ ENNReal.ofReal base ≤ μH[1] C_set ∧
        (∀ t' ∈ Icc l_lo l_hi,
          ∃ t ∈ Icc lo hi, Circle.exp t ∈ oymaRotArc ζ₀ a ∧
            (Circle.exp t' : ℂ) = g (Circle.exp t : ℂ)) ∧
        (∀ t' ∈ Icc r_lo r_hi,
          ∃ t ∈ Icc lo hi, Circle.exp t ∈ oymaRotArc ζ₀ a ∧
            (Circle.exp t' : ℂ) = g (Circle.exp t : ℂ)) ∧
        ψ '' C_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Icc lo hi)) ∧
        (1 - 5 * ε₁) * (π / 2) *
          ((hi - lo) - ((l_hi - l_lo) + (r_hi - r_lo))) ≤ base := by
  intro t₀ ζ₀ a g ψ
  obtain ⟨hθ_pos, hθ_le, hθ4_lt, hc₀_pos, hc₀_lt, ha_tan, ha_theta, ha_half⟩ :=
    oymaParams_a_max_bounds hε₁ hθ_def hc₀_def hs_half
  have hθ4 : θ ∈ Ioo 0 (π / 4) := ⟨hθ_pos, hθ4_lt⟩
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4_lt (by linarith only [Real.pi_pos])⟩
  have hH_len_half : H_len ≤ 1 / 2 := by
    have : c₀ / 32 ≤ 1 / 2 := by linarith only [hc₀_pos, hc₀_lt]
    linarith only [hH_len_le, this]
  have hexp_H_98 : Real.exp H_len ≤ 9 / 8 := by
    have h1 := exp_le_one_add_two_mul hH_len_nn hH_len_half
    have hc : 2 * (c₀ / 32) ≤ 1 / 8 := by linarith only [hc₀_pos, hc₀_lt]
    linarith only [h1, hH_len_le, hc]
  have hL_le_98 : hi - lo ≤ (9 / 8) * s := by
    calc hi - lo ≤ Real.exp H_len * initLen := hlen_bd
      _ ≤ (9 / 8) * s := mul_le_mul hexp_H_98 hinit_le hinit_pos.le (by norm_num)
  have hL_le_2s : hi - lo ≤ 2 * s := hL_le_98.trans (by linarith only [hs_pos])
  have ha_pos : 0 < a := mul_pos hc₀_pos (by linarith only [hwid, hs_pos])
  have ha_ub : a ≤ 2 * c₀ * s := (mul_le_mul_of_nonneg_left hL_le_2s hc₀_pos.le).trans_eq (by ring)
  have hI₀_lo_bd : η₀ ≤ lo := by linarith only [hlo_gt, hlo_bd, hH_drift_nn]
  have hI₀_hi_bd : hi ≤ 2 * π - η₀ := by linarith only [hhi_lt, hhi_bd, hH_drift_nn]
  have ht₀_mem : t₀ ∈ Icc η₀ (2 * π - η₀) :=
    ⟨by dsimp [t₀]; linarith only [hI₀_lo_bd, hlo_lt],
     by dsimp [t₀]; linarith only [hI₀_hi_bd, hlo_lt]⟩
  have h_end_drift : ∀ t ∈ ({lo, hi} : Set ℝ),
      ‖g (Circle.exp t : ℂ)‖ = 1 ∧ g (Circle.exp t : ℂ) ≠ 1 ∧
      |oymaLiftRotG t₀ θ a t - t| ≤ 32 * π * a ^ 2 / s := by
    intro t ht
    have ht_bd : t ∈ Icc η₀ (2 * π - η₀) := by
      rcases ht with rfl | rfl
      · exact ⟨hI₀_lo_bd, hlo_lt.le.trans hI₀_hi_bd⟩
      · exact ⟨hI₀_lo_bd.trans hlo_lt.le, hI₀_hi_bd⟩
    have hsep_t : s / 4 ≤ |t - t₀| := by
      rcases ht with rfl | rfl <;> dsimp [t₀]
      · rw [abs_of_neg (by linarith only [hlo_lt])]; linarith only [hwid]
      · rw [abs_of_nonneg (by linarith only [hlo_lt])]; linarith only [hwid]
    have hd_pos : 0 < s / 8 := by positivity
    have hd_chord : s / 8 ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ := by
      obtain ⟨hle, hgt⟩ := circleExp_dist_ge_of_mem_Icc hη₀.1.le ht₀_mem ht_bd
      rw [abs_sub_comm] at hle hgt
      rcases le_or_gt |t - t₀| π with hpi | hpi
      · have h1 : (2 / π) * (s / 4) ≤ (2 / π) * |t - t₀| :=
          mul_le_mul_of_nonneg_left hsep_t (by positivity)
        have h2 : (1 / 2 : ℝ) ≤ 2 / π := by
          rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
        have h3 : s / 8 ≤ (2 / π) * (s / 4) := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ s / 4)
          linarith only [this]
        exact h3.trans (h1.trans (hle hpi))
      · have h1 : η₀ ≤ (4 / π) * η₀ := by
          have : 1 ≤ 4 / π := by rw [one_le_div Real.pi_pos]; linarith only [Real.pi_lt_four]
          exact le_mul_of_one_le_left hη₀.1.le this
        exact (by linarith only [hs_eta, hs_pos] : s / 8 ≤ η₀).trans (h1.trans (hgt hpi))
    have h4a_d : 4 * a ≤ s / 8 := by
      have hc8 : 8 * c₀ * s ≤ s / 8 := by nlinarith only [hc₀_pos, hc₀_lt, hs_pos]
      have h4a : 4 * a ≤ 8 * c₀ * s := by linarith only [ha_ub]
      linarith only [hc8, h4a]
    have h2pi_gt_half : (1 / 2 : ℝ) < 2 / π := by
      rw [div_lt_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
    have hd_eta : 8 * a ^ 2 / (s / 8) < (2 / π) * η₀ := by
      have h1 : 8 * a ^ 2 / (s / 8) ≤ 8 * (2 * c₀ * s) ^ 2 / (s / 8) := by gcongr
      have h2 : 8 * (2 * c₀ * s) ^ 2 / (s / 8) = 256 * c₀ ^ 2 * s := by
        field_simp [hs_pos.ne']; ring
      have hc : 256 * c₀ ^ 2 ≤ 1 := by nlinarith only [hc₀_pos, hc₀_lt]
      have h3 : 256 * c₀ ^ 2 * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
      have h4 : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
      linarith only [h1, h2, h3, h4, hs_eta, hs_pos]
    have ha_eta : 40 * a < (2 / π) * η₀ := by
      have h1 : 40 * a ≤ 80 * c₀ * s := by linarith only [ha_ub]
      have hc : 80 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
      have h2 : 80 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
      have h3 : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
      linarith only [h1, h2, h3, hs_eta, hs_pos]
    have hcut1 : 2 * Real.arctan a < |t - t₀| := by
      have h1 : 2 * Real.arctan a ≤ 2 * a := by linarith only [Real.arctan_le_self ha_pos.le]
      have hc : 4 * c₀ < 1 / 4 := by linarith only [hc₀_pos, hc₀_lt]
      have h2 : 2 * a ≤ 4 * c₀ * s := by linarith only [ha_ub]
      have h3 : 4 * c₀ * s < s / 4 := by nlinarith only [hc, hs_pos]
      linarith only [h1, h2, h3, hsep_t]
    have hcut2 : |t - t₀| < 2 * π - 2 * Real.arctan a := by
      have hsub : |t - t₀| ≤ 2 * π - 2 * η₀ :=
        abs_sub_le_iff.mpr
          ⟨by linarith only [ht_bd.2, ht₀_mem.1], by linarith only [ht_bd.1, ht₀_mem.2]⟩
      have h1 : 2 * Real.arctan a ≤ 4 * c₀ * s := by
        linarith only [Real.arctan_le_self ha_pos.le, ha_ub]
      have hc : 4 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
      have h2 : 4 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
      linarith only [hsub, h1, h2, hs_eta, hη₀.1, hs_pos]
    obtain ⟨h1, hne1⟩ := oymaRotG_arc_avoid_one_and_bound hθ4 ha_pos (ha_ub.trans ha_tan)
      (ha_ub.trans ha_half) ht_bd ht₀_mem hcut1 hcut2 ha_eta hd_pos
      (Or.inl ⟨h4a_d, hd_chord, hd_eta⟩)
    obtain ⟨hstab, _⟩ := oymaRotG_c1_stability (Circle.exp t₀) hθ2 ha_pos (ha_ub.trans ha_tan)
      (ha_ub.trans ha_half) hd_pos h4a_d (by rw [Circle.norm_coe]) hd_chord
    let ζ : Circle := ⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr h1⟩
    have hang := (circleLift_sub_angle_le (ζ := ζ) ht_bd hd_eta hstab).2
    have h32 : |oymaLiftRotG t₀ θ a t - t| ≤ 32 * π * a ^ 2 / s := by
      rw [oymaLiftRotG_apply h1]
      have heq : (π / 2) * (8 * a ^ 2 / (s / 8)) = 32 * π * a ^ 2 / s := by
        field_simp [hs_pos.ne']; ring
      linarith only [hang, heq]
    exact ⟨h1, hne1, h32⟩
  have hθ_le_min : θ ≤ min (π / 8) (ε₁ * π / 2) := by rw [hθ_def]
  have hε₁_pos : 0 < ε₁ := hε₁.1
  have hc_cut_mem : c_cut ∈ Ioo 0 (1 / 16) := by
    rw [hc_cut_def]
    refine ⟨by positivity, ?_⟩
    have hsq : ε₁ ^ 2 ≤ 1 := by nlinarith only [hε₁.1, hε₁.2]
    linarith only [hsq]
  have hcc_eps : 4 * Real.sqrt (c_cut / 2) ≤ ε₁ / 4 := by
    have hsq : c_cut / 2 = (ε₁ / 32) ^ 2 := by rw [hc_cut_def]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]; linarith only [hε₁.1]
  have hca : (1 + c_cut) * a ≤ 1 / 2 := by
    have h1 : 1 + c_cut ≤ 2 := by linarith only [hc_cut_mem.2]
    have h2 : 2 * (2 * c₀ * s) ≤ 1 / 2 := by
      have : θ ≤ 1 / 2 := hθ_le.trans (by linarith only [Real.pi_lt_four])
      linarith only [ha_theta, this]
    have h3 : (1 + c_cut) * a ≤ 2 * (2 * c₀ * s) :=
      mul_le_mul h1 ha_ub ha_pos.le zero_le_two
    linarith only [h2, h3]
  have hβ_le_815 : oymaBeta θ ≤ 8 / 15 := by
    rw [oymaBeta_def, div_le_iff₀ (by linarith only [hθ_le, Real.pi_pos])]
    linarith only [hθ_le]
  have hβ_le : oymaBeta θ ≤ 1 := hβ_le_815.trans (by norm_num)
  have hδ_le_2a : oymaDelta θ a ≤ 2 * a := by
    rw [oymaDelta_def]
    have harctan : Real.arctan a ≤ a := Real.arctan_le_self ha_pos.le
    calc 2 * oymaBeta θ * Real.arctan a ≤ 2 * 1 * a :=
          mul_le_mul (mul_le_mul_of_nonneg_left hβ_le zero_le_two) harctan
            (Real.arctan_nonneg.mpr ha_pos.le) (by norm_num)
      _ = 2 * a := by ring
  have hδ_eps : oymaDelta θ a ≤ ε₁ / 8 := by
    have hc₀_eps : c₀ ≤ ε₁ / 2 ^ 22 := by
      rw [hc₀_def]
      have hθsq : θ ^ 2 ≤ 1 := by
        have : θ ≤ 1 := hθ_le.trans (by linarith only [Real.pi_lt_four])
        nlinarith only [hθ_pos, this]
      have := mul_le_mul_of_nonneg_left hθsq hε₁.1.le
      linarith only [this]
    have h2a_le : 2 * a ≤ 4 * c₀ * s := by linarith only [ha_ub]
    have hs1 : 4 * c₀ * s ≤ 4 * c₀ :=
      mul_le_of_le_one_right (by positivity) (hs_half.trans (by norm_num))
    linarith only [hδ_le_2a, h2a_le, hs1, hc₀_eps, hε₁.1]
  have hδ_sq : oymaDelta θ a ^ 2 / 6 ≤ ε₁ := by
    have hδ_nn : 0 ≤ oymaDelta θ a := by
      rw [oymaDelta_def, oymaBeta_def]
      exact mul_nonneg (mul_nonneg zero_le_two
        (div_nonneg Real.pi_pos.le (by linarith only [hθ_le, Real.pi_pos])))
        (Real.arctan_nonneg.mpr ha_pos.le)
    have h1 : oymaDelta θ a ≤ 1 := hδ_eps.trans (by linarith only [hε₁.2])
    have h2 : oymaDelta θ a ^ 2 ≤ oymaDelta θ a := by nlinarith only [hδ_nn, h1]
    linarith only [h2, hδ_eps, hε₁.1]
  have hj_cut : 2 * (1 + c_cut) * a ≤ (hi - lo) / 4 := by
    have h1 : 1 + c_cut ≤ 2 := by linarith only [hc_cut_mem.2]
    have h2 : 4 * c₀ ≤ 1 / 4 := by linarith only [hc₀_pos, hc₀_lt]
    have h3 : 2 * (1 + c_cut) * (c₀ * (hi - lo)) ≤ 4 * c₀ * (hi - lo) := by
      have : 2 * (1 + c_cut) * (c₀ * (hi - lo)) ≤ 2 * 2 * (c₀ * (hi - lo)) := by gcongr
      linarith only [this]
    have h4 : 4 * c₀ * (hi - lo) ≤ (1 / 4) * (hi - lo) := by nlinarith only [h2, hlo_lt]
    linarith only [h3, h4]
  have hη_cut : 2 * Real.sin (Real.arctan a) < (2 / π) * min lo (2 * π - hi) := by
    have hsin : 2 * Real.sin (Real.arctan a) ≤ 2 * a := by
      linarith only [Real.sin_le (Real.arctan_nonneg.mpr ha_pos.le), Real.arctan_le_self ha_pos.le]
    have ha_s : 2 * a ≤ 4 * c₀ * s := by linarith only [ha_ub]
    have hc : 4 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
    have hs1 : 4 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
    have hmin : η₀ ≤ min lo (2 * π - hi) := le_min hI₀_lo_bd (by linarith only [hI₀_hi_bd])
    have h2pi_gt_half : (1 / 2 : ℝ) < 2 / π := by
      rw [div_lt_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
    have hpi : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
    have hpi2 : (2 / π) * η₀ ≤ (2 / π) * min lo (2 * π - hi) := by gcongr
    linarith only [hsin, ha_s, hs1, hs_eta, hpi, hpi2, hs_pos]
  obtain ⟨hcut_gt, hcut_le, α, β, hδα, hαub, hδβ, hβub, hα_eq, hβ_eq,
      C_set, hC_comp, hC_ball, hC_cb, hC_psi, hmeas_ge⟩ :=
    oymaRotCurve_cut_capture hθ_pos hθ_le_min hε₁ ha_pos (ha_ub.trans ha_tan)
      hc_cut_mem hcc_eps hca hδ_eps hδ_sq hj_cut hη_cut hlo_lt
  set cut := 2 * Real.arctan ((1 + c_cut) * a)
  set δ := oymaDelta θ a
  have hδ_lt_eta8 : δ < η₀ / 8 := by
    have h1 : 2 * a ≤ 4 * c₀ * s := by linarith only [ha_ub]
    have hc : 4 * c₀ < 1 / 2 := by linarith only [hc₀_pos, hc₀_lt]
    have h2 : 4 * c₀ * s < s / 2 := by nlinarith only [hc, hs_pos]
    linarith only [hδ_le_2a, h1, h2, hs_eta, hη₀.1]
  have hα_lt_eta4 : α < η₀ / 4 := by
    have h1 : 1 + ε₁ ≤ 2 := by linarith only [hε₁.2]
    have hδ_nn : 0 ≤ δ := by
      dsimp [δ]; rw [oymaDelta_def, oymaBeta_def]
      exact mul_nonneg (mul_nonneg zero_le_two
        (div_nonneg Real.pi_pos.le (by linarith only [hθ_le, Real.pi_pos])))
        (Real.arctan_nonneg.mpr ha_pos.le)
    nlinarith only [hαub, h1, hδ_lt_eta8, hδ_nn]
  have hβ_lt_eta4 : β < η₀ / 4 := by
    have h1 : 1 + ε₁ ≤ 2 := by linarith only [hε₁.2]
    have hδ_nn : 0 ≤ δ := by
      dsimp [δ]; rw [oymaDelta_def, oymaBeta_def]
      exact mul_nonneg (mul_nonneg zero_le_two
        (div_nonneg Real.pi_pos.le (by linarith only [hθ_le, Real.pi_pos])))
        (Real.arctan_nonneg.mpr ha_pos.le)
    nlinarith only [hβub, h1, hδ_lt_eta8, hδ_nn]
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [oymaDelta_def, oymaBeta_def]
    exact mul_pos (mul_pos two_pos (div_pos Real.pi_pos (by linarith only [hθ_le, Real.pi_pos])))
      (Real.arctan_pos.mpr ha_pos)
  have hα_pos : 0 < α := hδ_pos.trans hδα
  have hβ_pos : 0 < β := hδ_pos.trans hδβ
  have ht₀α_mem : t₀ - α ∈ Ioo 0 (2 * π) :=
    ⟨by linarith only [ht₀_mem.1, hα_lt_eta4, hη₀.1],
     by linarith only [ht₀_mem.2, hα_pos, hη₀.1]⟩
  have ht₀β_mem : t₀ + β ∈ Ioo 0 (2 * π) :=
    ⟨by linarith only [ht₀_mem.1, hβ_pos, hη₀.1],
     by linarith only [ht₀_mem.2, hβ_lt_eta4, hη₀.1]⟩
  have h1_left_cut : ‖g (Circle.exp (t₀ - cut) : ℂ)‖ = 1 := by
    change ‖oymaRotG ζ₀ θ a (Circle.exp (t₀ - cut) : ℂ)‖ = 1
    rw [hα_eq, Circle.norm_coe]
  have h1_right_cut : ‖g (Circle.exp (t₀ + cut) : ℂ)‖ = 1 := by
    change ‖oymaRotG ζ₀ θ a (Circle.exp (t₀ + cut) : ℂ)‖ = 1
    rw [hβ_eq, Circle.norm_coe]
  have hl_cut_eq : oymaLiftRotG t₀ θ a (t₀ - cut) = t₀ - α := by
    rw [oymaLiftRotG_apply h1_left_cut]
    have hsub : (⟨oymaRotG ζ₀ θ a (Circle.exp (t₀ - cut) : ℂ),
        mem_sphere_zero_iff_norm.mpr h1_left_cut⟩ : Circle) = Circle.exp (t₀ - α) :=
      Circle.coe_injective hα_eq
    rw [hsub]
    exact circleLift_properties.1 _ ht₀α_mem
  have hr_cut_eq : oymaLiftRotG t₀ θ a (t₀ + cut) = t₀ + β := by
    rw [oymaLiftRotG_apply h1_right_cut]
    have hsub : (⟨oymaRotG ζ₀ θ a (Circle.exp (t₀ + cut) : ℂ),
        mem_sphere_zero_iff_norm.mpr h1_right_cut⟩ : Circle) = Circle.exp (t₀ + β) :=
      Circle.coe_injective hβ_eq
    rw [hsub]
    exact circleLift_properties.1 _ ht₀β_mem
  obtain ⟨hl_lo1, hl_lone, hl_lo32⟩ := h_end_drift lo (by simp)
  obtain ⟨hr_hi1, hr_hine, hr_hi32⟩ := h_end_drift hi (by simp)
  let l_lo := oymaLiftRotG t₀ θ a lo
  let r_hi := oymaLiftRotG t₀ θ a hi
  have h_32s : 32 * π * a ^ 2 / s ≤ s / 32 := by
    have h1 : 32 * π * a ^ 2 / s ≤ 32 * π * (2 * c₀ * s) ^ 2 / s := by gcongr
    have h2 : 32 * π * (2 * c₀ * s) ^ 2 / s = 128 * π * c₀ ^ 2 * s := by
      field_simp [hs_pos.ne']; ring
    have hc : 128 * 4 * c₀ ^ 2 ≤ 1 / 32 := by nlinarith only [hc₀_pos, hc₀_lt]
    have hpi : 128 * π * c₀ ^ 2 ≤ 1 / 32 := by nlinarith only [hc, hc₀_pos, Real.pi_lt_four]
    nlinarith only [h1, h2, hpi, hs_pos]
  have hα_s32 : α ≤ s / 32 := by
    have h1 : α ≤ 2 * δ := by nlinarith only [hαub, hδ_pos, hε₁.2]
    have h2 : 2 * δ ≤ 4 * a := by linarith only [hδ_le_2a]
    have h3 : 4 * a ≤ 8 * c₀ * s := by linarith only [ha_ub]
    have hc : 8 * c₀ ≤ 1 / 32 := by linarith only [hc₀_pos, hc₀_lt]
    nlinarith only [h1, h2, h3, hc, hs_pos]
  have hβ_s32 : β ≤ s / 32 := by
    have h1 : β ≤ 2 * δ := by nlinarith only [hβub, hδ_pos, hε₁.2]
    have h2 : 2 * δ ≤ 4 * a := by linarith only [hδ_le_2a]
    have h3 : 4 * a ≤ 8 * c₀ * s := by linarith only [ha_ub]
    have hc : 8 * c₀ ≤ 1 / 32 := by linarith only [hc₀_pos, hc₀_lt]
    nlinarith only [h1, h2, h3, hc, hs_pos]
  have hl_wid : s / 8 ≤ (t₀ - α) - l_lo := by
    rw [abs_sub_le_iff] at hl_lo32
    dsimp only [t₀, l_lo] at hl_lo32 ⊢
    linarith only [hwid, hl_lo32.1, h_32s, hα_s32, hs_pos]
  have hr_wid : s / 8 ≤ r_hi - (t₀ + β) := by
    rw [abs_sub_le_iff] at hr_hi32
    dsimp only [t₀, r_hi] at hr_hi32 ⊢
    linarith only [hwid, hr_hi32.2, h_32s, hβ_s32, hs_pos]
  have hl_lt : l_lo < t₀ - α := by linarith only [hl_wid, hs_pos]
  have hr_lt : t₀ + β < r_hi := by linarith only [hr_wid, hs_pos]
  have h_arm_lift : ∀ u v : ℝ, u < v → η₀ ≤ u → v ≤ 2 * π - η₀ →
      (∀ t ∈ Icc u v, cut ≤ |t - t₀|) →
      oymaLiftRotG t₀ θ a u < oymaLiftRotG t₀ θ a v →
      ∀ t' ∈ Icc (oymaLiftRotG t₀ θ a u) (oymaLiftRotG t₀ θ a v),
        ∃ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc ζ₀ a ∧
          (Circle.exp t' : ℂ) = g (Circle.exp t : ℂ) := by
    intro u v huv_lt hu_bd hv_bd hcut_uv huv'_lt t' ht'
    have hd_pos : 0 < min ((16 / π) * a) η₀ := lt_min (by positivity) hη₀.1
    have h2pi_gt_half : (1 / 2 : ℝ) < 2 / π := by
      rw [div_lt_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
    have ha_eta : 40 * a < (2 / π) * η₀ := by
      have h1 : 40 * a ≤ 80 * c₀ * s := by linarith only [ha_ub]
      have hc : 80 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
      have h2 : 80 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
      have h3 : η₀ / 2 < (2 / π) * η₀ := by nlinarith only [h2pi_gt_half, hη₀.1]
      linarith only [h1, h2, h3, hs_eta, hs_pos]
    have harc_uv : ∀ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc ζ₀ a ∧
        ‖g (Circle.exp t : ℂ)‖ = 1 ∧ g (Circle.exp t : ℂ) ≠ 1 := by
      intro t ht
      have ht_bd : t ∈ Icc η₀ (2 * π - η₀) := ⟨hu_bd.trans ht.1, ht.2.trans hv_bd⟩
      have hc1 : 2 * Real.arctan a < |t - t₀| := hcut_gt.trans_le (hcut_uv t ht)
      have hc2 : |t - t₀| < 2 * π - 2 * Real.arctan a := by
        have hsub : |t - t₀| ≤ 2 * π - 2 * η₀ :=
          abs_sub_le_iff.mpr
            ⟨by linarith only [ht_bd.2, ht₀_mem.1], by linarith only [ht_bd.1, ht₀_mem.2]⟩
        have h1 : 2 * Real.arctan a ≤ 4 * c₀ * s := by
          linarith only [Real.arctan_le_self ha_pos.le, ha_ub]
        have hc : 4 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
        have h2 : 4 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
        linarith only [hsub, h1, h2, hs_eta, hη₀.1, hs_pos]
      have harc_t := oymaRot_mem_rotArc_of_abs_sub ha_pos hc1 hc2
      refine ⟨harc_t, oymaRotG_arc_avoid_one_and_bound hθ4 ha_pos (ha_ub.trans ha_tan)
        (ha_ub.trans ha_half) ht_bd ht₀_mem hc1 hc2 ha_eta hd_pos ?_⟩
      rcases le_or_gt |t - t₀| (8 * a) with hnear | hfar
      · exact Or.inr hnear
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · have h1 : 4 * a ≤ (16 / π) * a := by
            have : (4 : ℝ) ≤ 16 / π := by
              rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_four]
            exact mul_le_mul_of_nonneg_right this ha_pos.le
          have h2 : 4 * a ≤ 8 * c₀ * s := by linarith only [ha_ub]
          have hc : 8 * c₀ ≤ 1 := by linarith only [hc₀_pos, hc₀_lt]
          have h3 : 8 * c₀ * s ≤ s := mul_le_of_le_one_left hs_pos.le hc
          exact le_min h1 (by linarith only [h2, h3, hs_eta, hs_pos])
        · obtain ⟨hle, hgt⟩ := circleExp_dist_ge_of_mem_Icc hη₀.1.le ht₀_mem ht_bd
          rw [abs_sub_comm] at hle hgt
          rcases le_or_gt |t - t₀| π with hpi | hpi
          · have h1 : (2 / π) * (8 * a) ≤ (2 / π) * |t - t₀| :=
              mul_le_mul_of_nonneg_left hfar.le (by positivity)
            have heq16 : (2 / π) * (8 * a) = (16 / π) * a := by ring
            exact (min_le_left _ _).trans (by linarith only [h1, hle hpi, heq16])
          · have h1 : η₀ ≤ (4 / π) * η₀ := by
              have : 1 ≤ 4 / π := by rw [one_le_div Real.pi_pos]; linarith only [Real.pi_lt_four]
              exact le_mul_of_one_le_left hη₀.1.le this
            exact (min_le_right _ _).trans (h1.trans (hgt hpi))
        · rcases le_or_gt ((16 / π) * a) η₀ with hd_l | hd_r
          · rw [min_eq_left hd_l]
            have hsimp : 8 * a ^ 2 / ((16 / π) * a) = (π / 2) * a := by
              field_simp [ha_pos.ne', Real.pi_pos.ne']; ring
            rw [hsimp]
            have hpi2 : (π / 2) * a < 40 * a := by nlinarith only [Real.pi_lt_four, ha_pos]
            exact hpi2.trans ha_eta
          · rw [min_eq_right hd_r.le]
            have h1 : 8 * a < 40 * a := by linarith only [ha_pos]
            have ha_eta2 : a ≤ η₀ := by
              have : 40 * a ≤ 2 * η₀ := by
                have : (2 / π) * η₀ ≤ 2 * η₀ := by
                  have : 2 / π ≤ 2 := div_le_self zero_le_two (by linarith only [Real.pi_gt_three])
                  nlinarith only [this, hη₀.1]
                linarith only [ha_eta, this]
              linarith only [this, ha_pos]
            have h2 : 8 * a ^ 2 / η₀ ≤ 8 * a := by
              rw [div_le_iff₀ hη₀.1]; nlinarith only [ha_eta2, ha_pos]
            exact h2.trans_lt (h1.trans ha_eta)
    obtain ⟨_, ⟨W, _, hUW, hg_diff⟩, _⟩ := oymaRotG_properties ζ₀ hθ2 ha_pos
    obtain ⟨_, _, _, _, _, _, _, hg_inj, _, _, _⟩ :=
      oymaRotPsi_properties ζ₀ hθ2 ha_pos (ha_ub.trans ha_tan)
    have harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc u v) ⊆
        ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc ζ₀ a) := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact Or.inr ⟨Circle.exp t, (harc_uv t ht).1, rfl⟩
    have h1_all : ∀ t ∈ Icc u v, ‖g (Circle.exp t : ℂ)‖ = 1 := fun t ht ↦ (harc_uv t ht).2.1
    have hne1_all : ∀ t ∈ Icc u v, g (Circle.exp t : ℂ) ≠ 1 := fun t ht ↦ (harc_uv t ht).2.2
    have hord : circleLift ⟨g (Circle.exp u : ℂ),
          mem_sphere_zero_iff_norm.mpr (h1_all u (left_mem_Icc.mpr huv_lt.le))⟩ <
        circleLift ⟨g (Circle.exp v : ℂ),
          mem_sphere_zero_iff_norm.mpr (h1_all v (right_mem_Icc.mpr huv_lt.le))⟩ := by
      rw [← oymaLiftRotG_apply (h1_all u (left_mem_Icc.mpr huv_lt.le)),
        ← oymaLiftRotG_apply (h1_all v (right_mem_Icc.mpr huv_lt.le))]
      exact huv'_lt
    obtain ⟨hstrict, _⟩ := oymaRotG_lift_strictMonoOn huv_lt (lt_of_lt_of_le hη₀.1 hu_bd)
      (lt_of_le_of_lt hv_bd (by linarith only [hη₀.1])) le_rfl huv_lt le_rfl
      (harc_sub.trans hUW) hg_diff (hg_inj.mono harc_sub) h1_all hne1_all hord
    have hstrict' : StrictMonoOn (oymaLiftRotG t₀ θ a) (Icc u v) := fun x hx y hy hxy ↦ by
      rw [oymaLiftRotG_apply (h1_all x hx), oymaLiftRotG_apply (h1_all y hy)]
      have hlt := hstrict hx hy hxy
      dsimp only at hlt
      rwa [dite_eq_left_of_eq_true (eq_true (h1_all x hx)),
        dite_eq_left_of_eq_true (eq_true (h1_all y hy))] at hlt
    have himg_eq := oymaLiftRotG_image_Icc hθ2 ha_pos huv_lt.le (fun t ht ↦ (harc_uv t ht).1)
      h1_all hne1_all hstrict'
    have ht'_img : t' ∈ oymaLiftRotG t₀ θ a '' Icc u v := himg_eq.symm ▸ ht'
    obtain ⟨t, ht, rfl⟩ := ht'_img
    exact ⟨t, ht, (harc_uv t ht).1, (oymaLiftRotG_exp_eq (h1_all t ht) (hne1_all t ht)).2⟩
  have hcut_sub_L : cut < (hi - lo) / 2 := by
    have hLpos : 0 < hi - lo := sub_pos.mpr hlo_lt
    linarith only [hcut_le, hLpos]
  have hl_arm := h_arm_lift lo (t₀ - cut) (by dsimp [t₀]; linarith only [hcut_sub_L])
    hI₀_lo_bd (by
      have := Real.arctan_pos.mpr ha_pos
      dsimp [t₀]; linarith only [hI₀_hi_bd, hcut_gt, this, hlo_lt])
    (fun t ht ↦ by
      have := Real.arctan_pos.mpr ha_pos
      rw [abs_of_neg (by linarith only [ht.2, hcut_gt, this])]; linarith only [ht.2])
    (by rw [hl_cut_eq]; exact hl_lt)
  have hr_arm := h_arm_lift (t₀ + cut) hi (by dsimp [t₀]; linarith only [hcut_sub_L])
    (by
      have := Real.arctan_pos.mpr ha_pos
      dsimp [t₀]; linarith only [hI₀_lo_bd, hcut_gt, this, hlo_lt])
    hI₀_hi_bd
    (fun t ht ↦ by
      have := Real.arctan_pos.mpr ha_pos
      rw [abs_of_nonneg (by linarith only [ht.1, hcut_gt, this])]; linarith only [ht.1])
    (by rw [hr_cut_eq]; exact hr_lt)
  rw [hl_cut_eq] at hl_arm
  rw [hr_cut_eq] at hr_arm
  have hαβ_lb : (7 / 4 : ℝ) * a ≤ α + β := by
    have hβgt : 1 / 2 < oymaBeta θ := by
      rw [oymaBeta_def, one_div, lt_div_iff₀ (by linarith only [hθ_le, Real.pi_pos])]
      linarith only [hθ_pos, Real.pi_pos]
    have harc_lb : (7 / 8 : ℝ) * a ≤ Real.arctan a := by
      have ha_sq : a ^ 2 / 3 ≤ 1 / 8 := by
        have : a ≤ 1 / 2 := ha_ub.trans ha_half
        nlinarith only [ha_pos, this]
      have harc := arctan_ge_sub_cube ha_pos.le
      have h1 : (7 / 8 : ℝ) * a ≤ a - a * (1 / 8) := by linarith only [ha_pos]
      have h2 : a * (a ^ 2 / 3) ≤ a * (1 / 8) := mul_le_mul_of_nonneg_left ha_sq ha_pos.le
      nlinarith only [harc, h1, h2, show a ^ 3 / 3 = a * (a ^ 2 / 3) by ring]
    have hδ_lb : (7 / 8 : ℝ) * a ≤ δ := by
      dsimp [δ]; rw [oymaDelta_def]
      nlinarith only [hβgt, harc_lb, ha_pos]
    linarith only [hδα, hδβ, hδ_lb]
  have h64_small : 64 * π * a ^ 2 / s ≤ (ε₁ / 2 ^ 12) * a := by
    have h1 : 64 * π * a / s ≤ 128 * π * c₀ := by
      have ha_s : a / s ≤ 2 * c₀ := by rw [div_le_iff₀ hs_pos]; exact ha_ub
      have : 64 * π * (a / s) ≤ 64 * π * (2 * c₀) := by gcongr
      have hring : 64 * π * a / s = 64 * π * (a / s) := by ring
      linarith only [this, hring]
    have hc₀_eps : c₀ ≤ ε₁ / 2 ^ 22 := by
      rw [hc₀_def]
      have hθsq : θ ^ 2 ≤ 1 := by
        have : θ ≤ 1 := hθ_le.trans (by linarith only [Real.pi_lt_four])
        nlinarith only [hθ_pos, this]
      have := mul_le_mul_of_nonneg_left hθsq hε₁.1.le
      linarith only [this]
    have h2 : 128 * π * c₀ ≤ ε₁ / 2 ^ 12 := by
      have hpi : 128 * π ≤ 512 := by linarith only [Real.pi_lt_four]
      have : 128 * π * c₀ ≤ 512 * c₀ := mul_le_mul_of_nonneg_right hpi hc₀_pos.le
      linarith only [this, hc₀_eps, hε₁.1]
    calc 64 * π * a ^ 2 / s = (64 * π * a / s) * a := by ring
      _ ≤ (128 * π * c₀) * a := mul_le_mul_of_nonneg_right h1 ha_pos.le
      _ ≤ (ε₁ / 2 ^ 12) * a := mul_le_mul_of_nonneg_right h2 ha_pos.le
  have hlen_red : ((t₀ - α - l_lo) + (r_hi - (t₀ + β))) ≤
      (1 - (5 / 3) * c₀) * Real.exp H_len * initLen := by
    rw [abs_sub_le_iff] at hl_lo32 hr_hi32
    dsimp only [t₀, l_lo, r_hi] at hl_lo32 hr_hi32 ⊢
    have hdiff_le : ((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
        (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β)) ≤
        (hi - lo) + 64 * π * a ^ 2 / s - (α + β) := by
      have h32_add : 32 * π * a ^ 2 / s + 32 * π * a ^ 2 / s = 64 * π * a ^ 2 / s := by ring
      linarith only [hl_lo32.2, hr_hi32.1, h32_add]
    have h112 : ε₁ / 2 ^ 12 ≤ 1 / 12 := by linarith only [hε₁.2]
    have h64_12 : 64 * π * a ^ 2 / s ≤ (1 / 12) * a :=
      h64_small.trans (mul_le_mul_of_nonneg_right h112 ha_pos.le)
    have hsub_le : ((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
        (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β)) ≤
        (1 - (5 / 3) * c₀) * (hi - lo) := by
      have ha_def : a = c₀ * (hi - lo) := rfl
      linarith only [hdiff_le, h64_12, hαβ_lb, ha_def]
    have h1mc_nn : 0 ≤ 1 - (5 / 3) * c₀ := by linarith only [hc₀_pos, hc₀_lt]
    calc ((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
          (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β))
        ≤ (1 - (5 / 3) * c₀) * (hi - lo) := hsub_le
      _ ≤ (1 - (5 / 3) * c₀) * (Real.exp H_len * initLen) :=
            mul_le_mul_of_nonneg_left hlen_bd h1mc_nn
      _ = (1 - (5 / 3) * c₀) * Real.exp H_len * initLen := by ring
  let base := (1 - 4 * ε₁) * (π / 2) * (α + β)
  have hbase_nn : 0 ≤ base :=
    mul_nonneg (mul_nonneg (by linarith only [hε₁.2]) (by positivity))
      (by linarith only [hα_pos, hβ_pos])
  have hbase_step : (1 - 5 * ε₁) * (π / 2) *
      ((hi - lo) - ((t₀ - α - l_lo) + (r_hi - (t₀ + β)))) ≤ base := by
    rw [abs_sub_le_iff] at hl_lo32 hr_hi32
    dsimp only [t₀, l_lo, r_hi] at hl_lo32 hr_hi32 ⊢
    have hcons : (hi - lo) - (((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
        (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β))) ≤
        (α + β) + 64 * π * a ^ 2 / s := by
      have h32_add : 32 * π * a ^ 2 / s + 32 * π * a ^ 2 / s = 64 * π * a ^ 2 / s := by ring
      linarith only [hl_lo32.1, hr_hi32.2, h32_add]
    have hε₁_212 : ε₁ / 2 ^ 12 ≤ ε₁ := by linarith only [hε₁.1]
    have ha_ab : a ≤ α + β := by linarith only [hαβ_lb, ha_pos]
    have h64_eps : 64 * π * a ^ 2 / s ≤ ε₁ * (α + β) :=
      h64_small.trans (mul_le_mul hε₁_212 ha_ab ha_pos.le hε₁.1.le)
    have hcons2 : (hi - lo) - (((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
        (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β))) ≤
        (1 + ε₁) * (α + β) := by linarith only [hcons, h64_eps]
    have h1m5 : 0 ≤ (1 - 5 * ε₁) * (π / 2) :=
      mul_nonneg (by linarith only [hε₁.2]) (by positivity)
    have hquad : (1 - 5 * ε₁) * (1 + ε₁) ≤ 1 - 4 * ε₁ := by nlinarith only [sq_nonneg ε₁]
    calc (1 - 5 * ε₁) * (π / 2) *
          ((hi - lo) - (((lo + hi) / 2 - α - oymaLiftRotG ((lo + hi) / 2) θ a lo) +
            (oymaLiftRotG ((lo + hi) / 2) θ a hi - ((lo + hi) / 2 + β))))
        ≤ (1 - 5 * ε₁) * (π / 2) * ((1 + ε₁) * (α + β)) :=
            mul_le_mul_of_nonneg_left hcons2 h1m5
      _ = ((1 - 5 * ε₁) * (1 + ε₁)) * (π / 2) * (α + β) := by ring
      _ ≤ base := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hquad (by positivity)) (by linarith only [hα_pos, hβ_pos])
  have h2δ_le_4c : 2 * δ ≤ 4 * c₀ * s := by
    have h1 : Real.arctan a ≤ c₀ * ((9 / 8) * s) :=
      (Real.arctan_le_self ha_pos.le).trans (mul_le_mul_of_nonneg_left hL_le_98 hc₀_pos.le)
    have hβ_nn : 0 ≤ oymaBeta θ := by
      rw [oymaBeta_def]; exact div_nonneg Real.pi_pos.le (by linarith only [hθ_le, Real.pi_pos])
    have h2 : 2 * δ = 4 * oymaBeta θ * Real.arctan a := by
      dsimp [δ]; rw [oymaDelta_def]; ring
    have h3 : 4 * oymaBeta θ * Real.arctan a ≤ 4 * (8 / 15) * (c₀ * ((9 / 8) * s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hβ_le_815 (by norm_num)) h1
        (Real.arctan_nonneg.mpr ha_pos.le) (by norm_num)
    have h4 : 4 * (8 / 15) * (c₀ * ((9 / 8) * s)) = (12 / 5) * c₀ * s := by ring
    linarith only [h2, h3, h4, show 0 ≤ c₀ * s from mul_nonneg hc₀_pos.le hs_pos.le]
  have hcut_nn : 0 ≤ cut := by
    have := Real.arctan_pos.mpr ha_pos
    linarith only [hcut_gt, this]
  have hl_arm' : ∀ t' ∈ Icc l_lo (t₀ - α), ∃ t ∈ Icc lo hi,
      Circle.exp t ∈ oymaRotArc ζ₀ a ∧ (Circle.exp t' : ℂ) = g (Circle.exp t : ℂ) := by
    intro t' ht'
    obtain ⟨t, ht, ha, he⟩ := hl_arm t' ht'
    exact ⟨t, ⟨ht.1, ht.2.trans (by dsimp [t₀]; linarith only [hcut_nn, hlo_lt])⟩, ha, he⟩
  have hr_arm' : ∀ t' ∈ Icc (t₀ + β) r_hi, ∃ t ∈ Icc lo hi,
      Circle.exp t ∈ oymaRotArc ζ₀ a ∧ (Circle.exp t' : ℂ) = g (Circle.exp t : ℂ) := by
    intro t' ht'
    obtain ⟨t, ht, ha, he⟩ := hr_arm t' ht'
    exact ⟨t, ⟨(by dsimp [t₀]; linarith only [hcut_nn, hlo_lt] : lo ≤ t₀ + cut).trans ht.1, ht.2⟩,
      ha, he⟩
  exact ⟨ha_pos, ha_ub, ht₀_mem, l_lo, t₀ - α, t₀ + β, r_hi, base, C_set, rfl, rfl,
    hl_lt, by linarith only [hα_pos], by linarith only [hβ_pos], hr_lt, hl_lo32, hr_hi32,
    hl_wid, hr_wid, hlen_red, hC_comp, hC_ball,
    hC_cb.trans (Metric.closedBall_subset_closedBall h2δ_le_4c),
    hbase_nn, hmeas_ge, hl_arm', hr_arm', hC_psi, hbase_step⟩

end Papers.arxiv_2608_12844
