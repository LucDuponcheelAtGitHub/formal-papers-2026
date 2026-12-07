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
public import Papers.arxiv_2608_12844.OymaStep

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.Metric

/-!
# Circle Lifting, Distortion, and Cut-Arc Bounds for Mushroom Maps

This module provides angle lifting from `Circle \ {1}` to `(0, 2π)` (`circleLift`), Jordan chord
bounds (`circleExp_chord_bounds`), bi-Lipschitz `μH[1]` lower bounds under maps with
`‖f' - 1‖ ≤ ε < 1`, open-arc image endpoint tracking (`circleLift_image_Ioo_eq` and
`circleLift_image_Ioo_eq_of_lt`), and the cut-arc endpoint and near-cut distance bounds
(`oymaBaseG_cut_bounds` and `oymaBaseG_near_cut_dist_le`) for `oymaBaseG θ a`.

## Main declarations

* `Papers.«arxiv-2608.12844».circleLift`: lift from `Circle \ {1}` to `(0, 2π)`.
* `Papers.«arxiv-2608.12844».circleLift_image_Ioo_eq_of_lt`: order-preserving endpoint tracking.
* `Papers.«arxiv-2608.12844».hausdorffMeasure_one_image_ge_of_norm_deriv_sub_one_le`: bi-Lipschitz
  `μH[1]` lower bound.
* `Papers.«arxiv-2608.12844».oymaBaseG_cut_bounds`: cut-arc boundary mapping for `oymaBaseG θ a`.
* `Papers.«arxiv-2608.12844».oymaBaseG_near_cut_dist_le`: uniform distance bound near the cut.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

private lemma conj_ne0 {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 :=
  fun h ↦ hz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2); have hsc := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h; linarith

private lemma norm_circle_sq_eq (ξ : Circle) : (ξ : ℂ).re ^ 2 + (ξ : ℂ).im ^ 2 = 1 := by
  have h : ‖(ξ : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith

/-! ### Section 1: Circle lifting, chord bounds, and `μH[1]` distortion -/

/-- Lift from `Circle \ {1}` to `(0, 2π)` via `π + arg (-ζ)`. -/
def circleLift (ζ : Circle) : ℝ := π + (-(ζ : ℂ)).arg

/-- Definitional formula for `circleLift`. -/
theorem circleLift_def (ζ : Circle) : circleLift ζ = π + (-(ζ : ℂ)).arg := by rfl

/-- Left-inverse, right-inverse, and continuity properties of `circleLift`. -/
theorem circleLift_properties :
    (∀ t ∈ Ioo 0 (2 * π), circleLift (Circle.exp t) = t) ∧
      (∀ ζ : Circle, ζ ≠ 1 → circleLift ζ ∈ Ioo 0 (2 * π) ∧ Circle.exp (circleLift ζ) = ζ) ∧
      ContinuousOn circleLift {ζ : Circle | ζ ≠ 1} := by
  have hnot_pi : ∀ ζ : Circle, ζ ≠ 1 → (-(ζ : ℂ)).arg ≠ π := fun ζ hζ hpi ↦ by
    have hcs := Complex.norm_mul_cos_add_sin_mul_I (-(ζ : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul, hpi, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi] at hcs
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
      add_zero] at hcs
    exact hζ (Subtype.ext (neg_inj.mp hcs.symm))
  refine ⟨fun t ht ↦ ?_, fun ζ hζ ↦ ?_, ?_⟩
  · have hneg : -((Circle.exp t : ℂ)) =
        (1 : ℂ) * (Complex.cos ((t - π : ℝ) : ℂ) + Complex.sin ((t - π : ℝ) : ℂ) * I) := by
      rw [Circle.coe_exp, one_mul,
        show (t : ℂ) * I = ((t - π : ℝ) : ℂ) * I + (π : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_neg, Complex.exp_mul_I]
    have harg : (-(Circle.exp t : ℂ)).arg = t - π :=
      hneg ▸ Complex.arg_mul_cos_add_sin_mul_I one_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [circleLift, harg]; ring
  · have hm := Complex.arg_mem_Ioc (-(ζ : ℂ))
    have harg_Ioo : (-(ζ : ℂ)).arg ∈ Ioo (-π) π := ⟨hm.1, lt_of_le_of_ne hm.2 (hnot_pi ζ hζ)⟩
    refine ⟨⟨by rw [circleLift]; linarith [harg_Ioo.1], by rw [circleLift]; linarith [harg_Ioo.2]⟩,
      Subtype.ext ?_⟩
    rw [Circle.coe_exp, circleLift, show ((π + (-(ζ : ℂ)).arg : ℝ) : ℂ) * I =
      (π : ℂ) * I + (((-(ζ : ℂ)).arg : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I, neg_mul, one_mul]
    have hcs := Complex.norm_mul_cos_add_sin_mul_I (-(ζ : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at hcs
    linear_combination -hcs
  · have hmaps : MapsTo (fun ζ : Circle ↦ -(ζ : ℂ)) {ζ : Circle | ζ ≠ 1} Complex.slitPlane :=
      fun ζ hζ ↦ Complex.mem_slitPlane_iff_arg.mpr
        ⟨hnot_pi ζ hζ, neg_ne_zero.mpr (Circle.coe_ne_zero ζ)⟩
    exact continuousOn_const.add
      (Complex.continuousOn_arg.comp continuous_subtype_val.neg.continuousOn hmaps)

/-- Upper and lower Jordan chord bounds on `Circle.exp`. -/
theorem circleExp_chord_bounds {a b : ℝ} (ha : a ≤ b) (hba : b - a ≤ π) :
    2 / π * (b - a) ≤ ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ∧
      ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ b - a := by
  have hdist : ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ = 2 * Real.sin ((b - a) / 2) := by
    have hs := TauCeti.dist_circleExp_eq_two_mul_abs_sin a b
    have hsd : dist (Circle.exp a) (Circle.exp b) = ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ :=
      (Subtype.dist_eq (Circle.exp a) (Circle.exp b)).trans (Complex.dist_eq _ _)
    rw [hsd] at hs
    rw [hs, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  rw [hdist]
  exact ⟨by linarith [Real.mul_le_sin (by linarith : 0 ≤ (b - a) / 2) (by linarith)],
    by linarith [Real.sin_le (by linarith : 0 ≤ (b - a) / 2)]⟩

/-- Bi-Lipschitz `μH[1]` lower bound under maps with `‖f' - 1‖ ≤ ε < 1` on a convex domain. -/
theorem hausdorffMeasure_one_image_ge_of_norm_deriv_sub_one_le {f : ℂ → ℂ} {B s : Set ℂ}
    {ε : ℝ} (hε1 : ε < 1) (hB : Convex ℝ B) (hsB : s ⊆ B)
    (hf : ∀ z ∈ B, DifferentiableAt ℂ f z) (hbd : ∀ z ∈ B, ‖deriv f z - 1‖ ≤ ε)
    (hinj : InjOn f s) :
    ENNReal.ofReal (1 - ε) * μH[1] s ≤ μH[1] (f '' s) := by
  let g : ℂ → ℂ := fun z ↦ f z - z
  have hg_diff : ∀ z ∈ B, DifferentiableAt ℂ g z := fun z hz ↦ (hf z hz).sub differentiableAt_id
  have hg_bd : ∀ z ∈ B, ‖deriv g z‖ ≤ ε := fun z hz ↦ by
    rw [show deriv g z = deriv f z - 1 from ((hf z hz).hasDerivAt.sub (hasDerivAt_id z)).deriv]
    exact hbd z hz
  have hdiff_ge : ∀ x ∈ s, ∀ y ∈ s, (1 - ε) * ‖x - y‖ ≤ ‖f x - f y‖ := fun x hx y hy ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bd hB (hsB hy) (hsB hx)
    have htri := norm_sub_le (f x - f y) (g x - g y)
    rw [show (f x - f y) - (g x - g y) = x - y by dsimp [g]; ring] at htri; nlinarith
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  let K : ℝ≥0 := ⟨(1 - ε)⁻¹, inv_nonneg.mpr h1mε_pos.le⟩
  let f_inv : ℂ → ℂ := Function.invFunOn f s
  have hinv_eq : ∀ x ∈ s, f_inv (f x) = x := fun x hx ↦
    hinj (Function.invFunOn_mem (⟨x, hx, rfl⟩ : f x ∈ f '' s)) hx
      (Function.invFunOn_eq (⟨x, hx, rfl⟩ : f x ∈ f '' s))
  have hlip : LipschitzOnWith K f_inv (f '' s) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinv_eq x hx, hinv_eq y hy, Complex.dist_eq, Complex.dist_eq]
    calc ‖x - y‖ = (1 - ε)⁻¹ * ((1 - ε) * ‖x - y‖) := by field_simp [h1mε_pos.ne']
      _ ≤ (1 - ε)⁻¹ * ‖f x - f y‖ := mul_le_mul_of_nonneg_left (hdiff_ge x hx y hy) (by positivity)
  have himg_eq : f_inv '' (f '' s) = s := by
    ext x; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ (h.symm.trans (hinv_eq y hy)) ▸ hy,
      fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hinv_eq x hx⟩⟩
  have hmeas := hlip.hausdorffMeasure_image_le zero_le_one
  rw [himg_eq, ENNReal.rpow_one,
    show (K : ℝ≥0∞) = ENNReal.ofReal (1 - ε)⁻¹ from
      (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr h1mε_pos.le)).symm] at hmeas
  have hmul : ENNReal.ofReal (1 - ε) * μH[1] s ≤
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 - ε)⁻¹ * μH[1] (f '' s)) := by gcongr
  rwa [← mul_assoc, ← ENNReal.ofReal_mul h1mε_pos.le, mul_inv_cancel₀ h1mε_pos.ne',
    ENNReal.ofReal_one, one_mul] at hmul

/-- Exact `1`-dimensional Hausdorff measure of an open arc `Circle.exp '' Ioo a b`
(`b - a ≤ 2π`). -/
theorem circleExp_image_Ioo_hausdorffMeasure_one {a b : ℝ} (hba : b - a ≤ 2 * π) :
    μH[1] (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) = ENNReal.ofReal (b - a) := by
  have himg : (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) = circleMap (0 : ℂ) 1 '' Ioo a b := by
    ext z; simp only [mem_image, circleMap]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by simpa [Circle.coe_exp] using h⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨Circle.exp t, ⟨t, ht, rfl⟩, by simpa [Circle.coe_exp] using h⟩⟩
  rw [himg]
  have hdiff : DifferentiableOn ℝ (circleMap (0 : ℂ) 1) (Ioo a b) :=
    (differentiable_circleMap 0 1).differentiableOn
  have hcont : ContinuousOn (deriv (circleMap (0 : ℂ) 1)) (Ioo a b) := by
    rw [show deriv (circleMap (0 : ℂ) 1) = fun t ↦ circleMap 0 1 t * I from
      funext (deriv_circleMap 0 1)]
    exact (by fun_prop : Continuous fun t ↦ circleMap 0 1 t * I).continuousOn
  have hinj : InjOn (circleMap (0 : ℂ) 1) (Ioo a b) :=
    (injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)).mono Ioo_subset_Ico_self
  rw [MeasureTheory.hausdorffMeasure_one_image_Ioo hdiff hcont hinj]
  have hnorm : ∀ t : ℝ, ‖deriv (circleMap (0 : ℂ) 1) t‖ₑ = 1 := fun t ↦ by
    rw [deriv_circleMap, ← ofReal_norm, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
      abs_one, ENNReal.ofReal_one]
  simp_rw [hnorm, setLIntegral_const, Real.volume_Ioo, one_mul]

/-- Any continuous injective circle map avoiding `1` sends an open arc onto an open arc with the
set of endpoints preserved. -/
theorem circleLift_image_Ioo_eq {f : Circle → Circle} {a b : ℝ} (hab : a < b)
    (ha0 : 0 < a) (hb2 : b < 2 * π) (hcont : ContinuousOn f (Circle.exp '' Icc a b))
    (hinj : InjOn f (Circle.exp '' Icc a b)) (hne1 : ∀ t ∈ Icc a b, f (Circle.exp t) ≠ 1) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < b' ∧ b' < 2 * π ∧
      f '' (Circle.exp '' Ioo a b) = Circle.exp '' Ioo a' b' ∧
      ({circleLift (f (Circle.exp a)), circleLift (f (Circle.exp b))} : Set ℝ) = {a', b'} := by
  let ψ : ℝ → ℝ := fun t ↦ circleLift (f (Circle.exp t))
  have hψ_cont : ContinuousOn ψ (Icc a b) := circleLift_properties.2.2.comp
    (hcont.comp Circle.exp.continuous.continuousOn (mapsTo_image _ _)) fun t ht ↦ hne1 t ht
  have hψ_inj : InjOn ψ (Icc a b) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 := (circleLift_properties.2.1 _ (hne1 t₁ ht₁)).2
    have h2 := (circleLift_properties.2.1 _ (hne1 t₂ ht₂)).2
    have hf_eq : f (Circle.exp t₁) = f (Circle.exp t₂) := by
      change Circle.exp (ψ t₁) = f (Circle.exp t₁) at h1
      change Circle.exp (ψ t₂) = f (Circle.exp t₂) at h2; rw [← h1, ← h2, heq]
    exact (Circle.exp_injOn_Ico (show (2 * π) - 0 ≤ 2 * π by linarith))
      ⟨ha0.le.trans ht₁.1, ht₁.2.trans_lt hb2⟩ ⟨ha0.le.trans ht₂.1, ht₂.2.trans_lt hb2⟩
      (hinj (mem_image_of_mem _ ht₁) (mem_image_of_mem _ ht₂) hf_eq)
  have hmem_Ioo : ∀ t ∈ Icc a b, ψ t ∈ Ioo 0 (2 * π) := fun t ht ↦
    (circleLift_properties.2.1 _ (hne1 t ht)).1
  have himg_exp : f '' (Circle.exp '' Ioo a b) = Circle.exp '' (ψ '' Ioo a b) := by
    ext ζ; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨ψ t, ⟨t, ht, rfl⟩,
        h ▸ (circleLift_properties.2.1 _ (hne1 t (Ioo_subset_Icc_self ht))).2⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨Circle.exp t, ⟨t, ht, rfl⟩,
        h ▸ ((circleLift_properties.2.1 _ (hne1 t (Ioo_subset_Icc_self ht))).2).symm⟩⟩
  rcases hψ_cont.strictMonoOn_of_injOn_Icc' hab.le hψ_inj with hstr | hanti
  · exact ⟨ψ a, ψ b, (hmem_Ioo a (left_mem_Icc.mpr hab.le)).1,
      hstr (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab,
      (hmem_Ioo b (right_mem_Icc.mpr hab.le)).2,
      by rw [himg_exp, hψ_cont.image_Ioo_of_strictMonoOn hab.le hstr], rfl⟩
  · exact ⟨ψ b, ψ a, (hmem_Ioo b (right_mem_Icc.mpr hab.le)).1,
      hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab,
      (hmem_Ioo a (left_mem_Icc.mpr hab.le)).2,
      by rw [himg_exp, hψ_cont.image_Ioo_of_strictAntiOn hab.le hanti],
      by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩

/-- Order-preserving specialization of `circleLift_image_Ioo_eq` when the lifted left endpoint
lies strictly below the lifted right endpoint. -/
theorem circleLift_image_Ioo_eq_of_lt {f : Circle → Circle} {a b : ℝ} (hab : a < b)
    (ha0 : 0 < a) (hb2 : b < 2 * π) (hcont : ContinuousOn f (Circle.exp '' Icc a b))
    (hinj : InjOn f (Circle.exp '' Icc a b)) (hne1 : ∀ t ∈ Icc a b, f (Circle.exp t) ≠ 1)
    (hord : circleLift (f (Circle.exp a)) < circleLift (f (Circle.exp b))) :
    let a' := circleLift (f (Circle.exp a))
    let b' := circleLift (f (Circle.exp b))
    0 < a' ∧ a' < b' ∧ b' < 2 * π ∧
      f '' (Circle.exp '' Ioo a b) = Circle.exp '' Ioo a' b' := by
  obtain ⟨c, d, hc0, hcd, hd2, himg, hset⟩ :=
    circleLift_image_Ioo_eq hab ha0 hb2 hcont hinj hne1
  have hca : c = circleLift (f (Circle.exp a)) ∨ c = circleLift (f (Circle.exp b)) := by
    have hc_mem : c ∈ ({c, d} : Set ℝ) := by simp
    rw [← hset] at hc_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc_mem
  have hda : d = circleLift (f (Circle.exp a)) ∨ d = circleLift (f (Circle.exp b)) := by
    have hd_mem : d ∈ ({c, d} : Set ℝ) := by simp
    rw [← hset] at hd_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hd_mem
  rcases hca with hc_eq | hc_eq <;> rcases hda with hd_eq | hd_eq
  · exact absurd (hc_eq.trans hd_eq.symm) hcd.ne
  · exact ⟨hc_eq ▸ hc0, hord, hd_eq ▸ hd2, hc_eq ▸ hd_eq ▸ himg⟩
  · exact absurd (by linarith [hord, hcd, hc_eq, hd_eq] : False) id
  · exact absurd (hc_eq.trans hd_eq.symm) hcd.ne

/-! ### Section 2: Cut-arc boundary mapping and near-cut distance bounds -/

private lemma oymaBaseG_mobius_circle {a t : ℝ} :
    ((1 + (Circle.exp (π + t) : ℂ)) - I * (a : ℂ) * (1 - (Circle.exp (π + t) : ℂ))) /
      ((1 + (Circle.exp (π + t) : ℂ)) + I * (a : ℂ) * (1 - (Circle.exp (π + t) : ℂ))) =
      (((Real.sin (t / 2) + a * Real.cos (t / 2)) /
        (Real.sin (t / 2) - a * Real.cos (t / 2)) : ℝ) : ℂ) := by
  let u : ℂ := Complex.exp (I * ((t / 2 : ℝ) : ℂ))
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hexp_t : (Circle.exp (π + t) : ℂ) = -(u ^ 2) := by
    rw [Circle.coe_exp, show ((π + t : ℝ) : ℂ) * I =
      (π : ℂ) * I + (I * ((t / 2 : ℝ) : ℂ) + I * ((t / 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, sq]; ring
  have hcs : u = (Real.cos (t / 2) : ℂ) + I * (Real.sin (t / 2) : ℂ) := by
    dsimp [u]; rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hinv : u⁻¹ = (Real.cos (t / 2) : ℂ) - I * (Real.sin (t / 2) : ℂ) := by
    rw [hcs]; refine inv_eq_of_mul_eq_one_right ?_
    calc ((Real.cos (t / 2) : ℂ) + I * (Real.sin (t / 2) : ℂ)) *
          ((Real.cos (t / 2) : ℂ) - I * (Real.sin (t / 2) : ℂ))
        = (((Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 : ℝ) : ℂ)) := by
            rw [← sq_sub_sq, mul_pow, Complex.I_sq]; push_cast; ring
      _ = 1 := by rw [add_comm, Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  have h1p : (1 : ℂ) + (Circle.exp (π + t) : ℂ) = -2 * I * (Real.sin (t / 2) : ℂ) * u := by
    rw [hexp_t, ← sub_eq_add_neg, show (1 : ℂ) - u ^ 2 = (u⁻¹ - u) * u by field_simp [hu_ne],
      hinv, hcs]; ring
  have h1m : (1 : ℂ) - (Circle.exp (π + t) : ℂ) = 2 * (Real.cos (t / 2) : ℂ) * u := by
    rw [hexp_t, sub_neg_eq_add, show (1 : ℂ) + u ^ 2 = (u⁻¹ + u) * u by field_simp [hu_ne],
      hinv, hcs]; ring
  have h2iu_ne : -2 * I * u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hu_ne
  rw [h1p, h1m, show (-2 * I * ↑(Real.sin (t / 2)) * u - I * ↑a * (2 * ↑(Real.cos (t / 2)) * u)) =
    (-2 * I * u) * ↑(Real.sin (t / 2) + a * Real.cos (t / 2)) by push_cast; ring,
    show (-2 * I * ↑(Real.sin (t / 2)) * u + I * ↑a * (2 * ↑(Real.cos (t / 2)) * u)) =
    (-2 * I * u) * ↑(Real.sin (t / 2) - a * Real.cos (t / 2)) by push_cast; ring,
    mul_div_mul_left _ _ h2iu_ne, Complex.ofReal_div]

private lemma oymaBaseG_cut_eval {θ a t r : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (hδπ : oymaDelta θ a < π) (hr : 0 < r)
    (hm : ((1 + (Circle.exp (π + t) : ℂ)) - I * (a : ℂ) * (1 - (Circle.exp (π + t) : ℂ))) /
      ((1 + (Circle.exp (π + t) : ℂ)) + I * (a : ℂ) * (1 - (Circle.exp (π + t) : ℂ))) =
        (r : ℂ)) :
    let δ := oymaDelta θ a; let y := r ^ oymaBeta θ
    let D : ℂ := (Real.sin δ : ℂ) + I * ((y - Real.cos δ : ℝ) : ℂ)
    ‖oymaBaseG θ a (Circle.exp (π + t) : ℂ)‖ = 1 ∧ D ≠ 0 ∧
      1 + oymaBaseG θ a (Circle.exp (π + t) : ℂ) =
        (((1 + y : ℝ) : ℂ) * ((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))) / D ∧
      (oymaBaseG θ a (Circle.exp (π + t) : ℂ)).im =
        (1 + y) * (1 - y) * Real.sin δ / ‖D‖ ^ 2 := by
  intro δ y D
  have hβpos : 0 < oymaBeta θ := by
    rw [oymaBeta_def]; exact div_pos Real.pi_pos (by linarith [hθ.2, Real.pi_pos])
  have hδpos : 0 < δ := by
    dsimp [δ]; rw [oymaDelta_def]; exact mul_pos (mul_pos two_pos hβpos) (Real.arctan_pos.mpr ha)
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos hδπ
  have hp_eq : Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (r : ℂ) =
      (r : ℂ) * (Complex.cos ((π - θ / 2 : ℝ) : ℂ) + Complex.sin ((π - θ / 2 : ℝ) : ℂ) * I) := by
    rw [mul_comm, mul_comm I, Complex.exp_mul_I]
  have hp_arg : (Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (r : ℂ)).arg = π - θ / 2 :=
    hp_eq ▸ Complex.arg_mul_cos_add_sin_mul_I hr
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
  have hp_norm : ‖Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (r : ℂ)‖ = r := by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hp_ne : Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (r : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hp_norm]; exact hr.ne'
  have hv_eq : (Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (r : ℂ)) ^
      ((oymaBeta θ : ℝ) : ℂ) = (y : ℂ) * I := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.re_add_im (Complex.log _), Complex.log_re,
      Complex.log_im, hp_norm, hp_arg]
    have hbmul : oymaBeta θ * (π - θ / 2) = π / 2 := by
      have hden : 2 * π - θ ≠ 0 := by linarith [hθ.2, Real.pi_pos]
      rw [oymaBeta_def, div_mul_eq_mul_div, div_eq_iff hden]; ring
    rw [show (((Real.log r : ℝ) : ℂ) + ((π - θ / 2 : ℝ) : ℂ) * I) * (oymaBeta θ : ℂ) =
        ((Real.log r * oymaBeta θ : ℝ) : ℂ) + I * ((oymaBeta θ * (π - θ / 2) : ℝ) : ℂ) by
          push_cast; ring, hbmul, Complex.exp_add, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hr, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [y]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [D, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_zero, add_zero, zero_re] at hre; linarith
  let v₀ : ℂ := (Real.sin δ : ℂ) + I * (Real.cos δ : ℂ)
  have hv₀_sq : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      have hsc := Real.sin_sq_add_cos_sq δ
      dsimp [v₀]; simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re,
        mul_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hD_eq_add : (y : ℂ) * I + starRingEnd ℂ v₀ = D := by
    dsimp [v₀, D]; refine Complex.ext ?_ ?_ <;>
      simp only [add_re, add_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
        I_re, I_im] <;> ring
  have hg_eq : oymaBaseG θ a (Circle.exp (π + t) : ℂ) =
      (-I * starRingEnd ℂ v₀) * (((y : ℂ) * I - v₀) / D) := by
    rw [oymaBaseG_def]; dsimp only; rw [hm, hv_eq, hD_eq_add]
  have h1g : 1 + oymaBaseG θ a (Circle.exp (π + t) : ℂ) =
      (((1 + y : ℝ) : ℂ) * ((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))) / D := by
    rw [hg_eq, ← mul_div_assoc, one_add_div hD_ne]; congr 1
    have hsc := Real.sin_sq_add_cos_sq δ
    refine Complex.ext ?_ ?_ <;>
      simp only [D, v₀, add_re, add_im, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im,
        conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    · ring
    · linear_combination hsc
  have hnorm1 : ‖oymaBaseG θ a (Circle.exp (π + t) : ℂ)‖ = 1 := by
    have h1 : ‖(-I * starRingEnd ℂ v₀)‖ = 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj, hv₀_sq]
    have h2 : ‖(y : ℂ) * I - v₀‖ = ‖D‖ := by
      have hsq : ‖(y : ℂ) * I - v₀‖ ^ 2 = ‖D‖ ^ 2 := by
        dsimp [D, v₀]; simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, add_re,
          add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hg_eq, norm_mul, h1, one_mul, norm_div, h2, div_self (norm_ne_zero_iff.mpr hD_ne)]
  have him : (oymaBaseG θ a (Circle.exp (π + t) : ℂ)).im =
      (1 + y) * (1 - y) * Real.sin δ / ‖D‖ ^ 2 := by
    rw [show (oymaBaseG θ a (Circle.exp (π + t) : ℂ)).im =
      (1 + oymaBaseG θ a (Circle.exp (π + t) : ℂ)).im by simp, h1g]
    rw [← mul_div_mul_right _ _ (conj_ne0 hD_ne), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.div_ofReal_im]
    dsimp [D]; simp only [mul_im, mul_re, conj_re, conj_im, add_re, add_im, ofReal_re,
      ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul, add_zero, one_mul]; congr 1; ring
  exact ⟨hnorm1, hD_ne, h1g, him⟩

private lemma oymaBaseG_norm_one_add_le {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ < π)
    (hy : 0 < y) (hy1 : y ≠ 1) :
    ‖(((1 + y : ℝ) : ℂ) * ((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))) /
      ((Real.sin δ : ℂ) + I * ((y - Real.cos δ : ℝ) : ℂ))‖ ≤
      ((1 + y) / |1 - y|) * (2 * Real.sin (δ / 2)) := by
  let D : ℂ := (Real.sin δ : ℂ) + I * ((y - Real.cos δ : ℝ) : ℂ)
  have hsinδ_nn : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hN : ‖((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))‖ = 2 * Real.sin (δ / 2) := by
    have hsc := Real.sin_sq_add_cos_sq δ; have hcos := one_sub_cos_eq δ
    have hsq : ‖((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))‖ ^ 2 =
        (2 * Real.sin (δ / 2)) ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im]; nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hsinδ_nn)).mp hsq
  have hD_ge : |1 - y| ≤ ‖D‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have hsc := Real.sin_sq_add_cos_sq δ
    have hD_sq : ‖D‖ ^ 2 = (1 - y) ^ 2 + 2 * y * (1 - Real.cos δ) := by
      dsimp [D]; simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im]; nlinarith
    rw [sq_abs, hD_sq]; nlinarith [mul_nonneg hy.le (sub_nonneg.mpr (Real.cos_le_one δ))]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hN,
    show (1 + y) * (2 * Real.sin (δ / 2)) / ‖D‖ =
      ((1 + y) / ‖D‖) * (2 * Real.sin (δ / 2)) by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (abs_pos.mpr (sub_ne_zero.mpr hy1.symm)) hD_ge) (mul_nonneg zero_le_two hsinδ_nn)

private lemma oymaBaseG_circle_to_angle {δ ε_c : ℝ} (hδpos : 0 < δ) (hδ_eps : δ ≤ ε_c / 8)
    (hε_c : ε_c ∈ Ioo 0 (1 / 4)) {ζ : Circle} {s_sgn : ℝ} (hs_sgn : s_sgn = 1 ∨ s_sgn = -1)
    (him_pos : 0 < s_sgn * (ζ : ℂ).im) (hlb : 2 * Real.sin (δ / 2) < ‖1 + (ζ : ℂ)‖)
    (hbd : ‖1 + (ζ : ℂ)‖ ≤ (1 + ε_c / 4) * (2 * Real.sin (δ / 2))) :
    ∃ α : ℝ, δ < α ∧ α ≤ (1 + ε_c) * δ ∧ (ζ : ℂ) = (Circle.exp (π - s_sgn * α) : ℂ) := by
  have h_lt4 : ‖1 + (ζ : ℂ)‖ < 2 * Real.sin (π / 4) := by
    have hsin := Real.sin_le (show 0 ≤ δ / 2 by positivity)
    have h1 : (1 + ε_c / 4) * (2 * Real.sin (δ / 2)) ≤ (5 / 4) * δ := by
      nlinarith [hε_c.1, hε_c.2, hδpos, hsin]
    have h2 : (5 / 4) * δ < 1 := by linarith [hδ_eps, hε_c.2]
    have h3 : 1 < 2 * Real.sin (π / 4) := by
      rw [Real.sin_pi_div_four]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
    linarith
  let γ : ℝ := s_sgn * (π - circleLift ζ)
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by rw [h1] at him_pos; simp at him_pos
  obtain ⟨hlift_mem, hexp_lift⟩ := circleLift_properties.2.1 ζ hζ_ne1
  have him_sin : (ζ : ℂ).im = Real.sin (circleLift ζ) := by
    rw [show (ζ : ℂ) = (Circle.exp (circleLift ζ) : ℂ) by rw [hexp_lift],
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hre_cos : (ζ : ℂ).re = Real.cos (circleLift ζ) := by
    rw [show (ζ : ℂ) = (Circle.exp (circleLift ζ) : ℂ) by rw [hexp_lift],
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hcos_neg : (ζ : ℂ).re < 0 := by
    have h1 := pow_lt_pow_left₀ h_lt4 (norm_nonneg _) two_ne_zero
    have hsin4 : (2 * Real.sin (π / 4)) ^ 2 = 2 := by
      rw [mul_pow, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq : ‖1 + (ζ : ℂ)‖ ^ 2 = 2 + 2 * (ζ : ℂ).re := by
      have hz := norm_circle_sq_eq ζ
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im]
      nlinarith
    linarith
  have hγ_bounds : 0 < γ ∧ γ < π / 2 := by
    rcases hs_sgn with rfl | rfl
    · have hlt_pi : circleLift ζ < π := by
        by_contra! hge; have hle : Real.sin (circleLift ζ) ≤ 0 := by
          rw [← neg_nonneg, ← Real.sin_sub_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hlift_mem.2])
        linarith [him_sin, him_pos]
      have hgt_half : π / 2 < circleLift ζ := by
        by_contra! hle
        linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlift_mem.1], hle⟩, hre_cos, hcos_neg]
      exact ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    · have hgt_pi : π < circleLift ζ := by
        by_contra! hle
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi hlift_mem.1.le hle, him_sin, him_pos]
      have hlt_3half : circleLift ζ < 3 * π / 2 := by
        by_contra! hge; have hnn : 0 ≤ Real.cos (circleLift ζ) := by
          rw [← Real.cos_two_pi_sub]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlift_mem.2], by linarith⟩
        linarith [hre_cos, hcos_neg]
      exact ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  have hexp_eq : (ζ : ℂ) = (Circle.exp (π - s_sgn * γ) : ℂ) := by
    have harg_eq : π - s_sgn * γ = circleLift ζ := by
      rcases hs_sgn with rfl | rfl <;> dsimp [γ] <;> ring
    rw [harg_eq, hexp_lift]
  have hnorm_eq : 2 * Real.sin (γ / 2) = ‖1 + (ζ : ℂ)‖ := by
    have h1 : Real.cos (circleLift ζ) = -Real.cos γ := by
      rcases hs_sgn with rfl | rfl <;> simp [γ, Real.cos_pi_sub]
    have hsq : ‖1 + (ζ : ℂ)‖ ^ 2 = (2 * Real.sin (γ / 2)) ^ 2 := by
      have h1z : ‖1 + (ζ : ℂ)‖ ^ 2 = 2 + 2 * (ζ : ℂ).re := by
        have hz := norm_circle_sq_eq ζ
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im]
        nlinarith
      rw [h1z, hre_cos, h1]; linarith [one_sub_cos_eq γ]
    exact (sq_eq_sq₀ (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hγ_bounds.1]) (by linarith [hγ_bounds.2]))) (norm_nonneg _)).mp hsq.symm
  have hδ_lt_γ : δ < γ := by
    rw [← hnorm_eq] at hlb; by_contra! hle
    have hsin_le := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hγ_bounds.1, Real.pi_pos], by linarith [hγ_bounds.2, Real.pi_pos]⟩
      ⟨by linarith [hδpos, Real.pi_pos], by linarith [hδ_eps, hε_c.2, Real.pi_gt_three]⟩
      (by linarith : γ / 2 ≤ δ / 2)
    linarith
  have hsin_ub : Real.sin (γ / 2) ≤ (1 + ε_c / 4) * (δ / 2) := by
    nlinarith [hnorm_eq ▸ hbd, Real.sin_le (show 0 ≤ δ / 2 by positivity), hε_c.1]
  have hγ_le : γ ≤ (1 + ε_c) * δ := by
    by_contra! hgt; let x : ℝ := (1 + ε_c) * δ / 2
    have hx_pos : 0 < x := div_pos (mul_pos (by linarith [hε_c.1]) hδpos) two_pos
    have h1 : Real.sin x < Real.sin (γ / 2) := Real.strictMonoOn_sin
      ⟨by linarith [hx_pos, Real.pi_pos],
        by dsimp [x]; nlinarith [hδ_eps, hε_c.2, Real.pi_gt_three]⟩
      ⟨by linarith [hγ_bounds.1, Real.pi_pos], by linarith [hγ_bounds.2]⟩ (by dsimp [x]; linarith)
    have hcube := Real.sin_gt_sub_cube hx_pos
    have hx2 : x ^ 2 ≤ ε_c / 2 := by
      have : x ≤ δ := by dsimp [x]; nlinarith [hε_c.2, hδpos]
      nlinarith [show δ ^ 2 ≤ ε_c / 4 by nlinarith [hδpos, hδ_eps, hε_c.1, hε_c.2], hx_pos]
    have h2 : x ^ 3 / 6 ≤ x * (ε_c / 12) := by
      have : x ^ 3 = x * x ^ 2 := by ring
      nlinarith [hx_pos, hx2]
    have h1'' : (1 + ε_c / 4) * (δ / 2) ≤ x * (1 - ε_c / 12) := by
      rw [show x = (1 + ε_c) * (δ / 2) by dsimp [x]; ring]
      nlinarith [mul_le_mul_of_nonneg_right
        (by nlinarith [hε_c.1, hε_c.2] : 1 + ε_c / 4 ≤ (1 + ε_c) * (1 - ε_c / 12))
        (by positivity : 0 ≤ δ / 2)]
    linarith
  exact ⟨γ, hδ_lt_γ, hγ_le, hexp_eq⟩

private lemma oymaBaseG_cut_ratio_bound {θ c_cut ε_c : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (hc_cut : c_cut ∈ Ioo 0 (1 / 16)) (hε_c : ε_c ∈ Ioo 0 (1 / 4))
    (hcc_eps : 4 * Real.sqrt (c_cut / 2) ≤ ε_c / 4) :
    let r_p : ℝ := (2 + c_cut) / c_cut
    let y_p : ℝ := r_p ^ oymaBeta θ
    1 < y_p ∧ (1 + y_p) / |1 - y_p| ≤ 1 + ε_c / 4 ∧
      (1 + y_p⁻¹) / |1 - y_p⁻¹| ≤ 1 + ε_c / 4 := by
  intro r_p y_p
  have hβlo : 1 / 2 < oymaBeta θ := by
    rw [oymaBeta_def, div_lt_div_iff₀ zero_lt_two (by linarith [hθ.2, Real.pi_pos])]
    linarith [hθ.1]
  have hrp_pos : 0 < r_p := div_pos (by linarith [hc_cut.1]) hc_cut.1
  have hrp_gt : 1 < r_p := by dsimp [r_p]; rw [one_lt_div hc_cut.1]; linarith
  have hyp_gt : 1 < y_p := Real.one_lt_rpow hrp_gt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (c_cut / 2) := Real.sqrt_pos.mpr (by linarith [hc_cut.1])
  have hyp_lb : 1 + 1 / (2 * Real.sqrt (c_cut / 2)) ≤ y_p := by
    have hsqrt_p : 1 + 1 / (2 * Real.sqrt (c_cut / 2)) ≤ Real.sqrt r_p := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg r_p) ?_
      have hsq_l : (1 + 1 / (2 * Real.sqrt (c_cut / 2))) ^ 2 =
          1 + 1 / Real.sqrt (c_cut / 2) + 1 / (2 * c_cut) := by
        rw [add_sq, one_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (half_pos hc_cut.1).le]
        ring_nf
      have hrp_eq : r_p = 1 + 1 / c_cut + 1 / c_cut := by
        dsimp [r_p]; field_simp [hc_cut.1.ne']; ring
      have h1 : 1 / Real.sqrt (c_cut / 2) ≤ 1 / c_cut := by
        rw [div_le_div_iff₀ hsqrt_pos hc_cut.1, one_mul, one_mul]
        refine le_of_pow_le_pow_left₀ two_ne_zero hsqrt_pos.le ?_
        rw [Real.sq_sqrt (half_pos hc_cut.1).le]; nlinarith [hc_cut.1, hc_cut.2]
      have h2 : 1 / (2 * c_cut) ≤ 1 / c_cut :=
        div_le_div_of_nonneg_left zero_le_one hc_cut.1 (by linarith [hc_cut.1])
      rw [Real.sq_sqrt hrp_pos.le, hsq_l, hrp_eq]; linarith
    exact hsqrt_p.trans (by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hrp_gt.le hβlo.le)
  have hratio : (1 + y_p) / |1 - y_p| ≤ 1 + ε_c / 4 := by
    rw [abs_of_neg (by linarith), neg_sub, div_le_iff₀ (by linarith)]
    have h1 : 2 / (ε_c / 4) ≤ 1 / (2 * Real.sqrt (c_cut / 2)) := by
      rw [div_le_div_iff₀ (div_pos hε_c.1 (by norm_num)) (mul_pos two_pos hsqrt_pos)]
      nlinarith [mul_le_mul_of_nonneg_left hcc_eps hsqrt_pos.le, hε_c.1]
    have h2 : 8 / ε_c ≤ y_p - 1 := by linarith [show 8 / ε_c = 2 / (ε_c / 4) by ring]
    have h3 : 2 ≤ (ε_c / 4) * (y_p - 1) := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith [hε_c.1] : 0 ≤ ε_c / 4)
      have hcancel : (ε_c / 4) * (8 / ε_c) = 2 := by field_simp [hε_c.1.ne']; norm_num
      linarith
    linarith
  refine ⟨hyp_gt, hratio, ?_⟩
  have heq : (1 + y_p⁻¹) / |1 - y_p⁻¹| = (1 + y_p) / |1 - y_p| := by
    rw [abs_of_pos (by linarith [inv_lt_one_of_one_lt₀ hyp_gt]), abs_of_neg (by linarith), neg_sub]
    field_simp [(by linarith : 0 < y_p).ne']; ring
  exact heq ▸ hratio

/-- Exact cut-arc boundary mapping for `oymaBaseG θ a`: the circle points `exp (π ± cut)` map into
`oymaBaseNewArc θ a` at angles `π - α` and `π + β` with `δ < α, β ≤ (1 + ε_c) * δ`. -/
theorem oymaBaseG_cut_bounds {θ a c_cut ε_c : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (hc_cut : c_cut ∈ Ioo 0 (1 / 16)) (hca : (1 + c_cut) * a ≤ 1 / 2)
    (hε_c : ε_c ∈ Ioo 0 (1 / 4)) (hcc_eps : 4 * Real.sqrt (c_cut / 2) ≤ ε_c / 4)
    (hδ_eps : oymaDelta θ a ≤ ε_c / 8) :
    let cut := 2 * Real.arctan ((1 + c_cut) * a); let δ := oymaDelta θ a
    2 * Real.arctan a < cut ∧ cut ≤ 2 * (1 + c_cut) * a ∧
      ∃ α β : ℝ, δ < α ∧ α ≤ (1 + ε_c) * δ ∧ δ < β ∧ β ≤ (1 + ε_c) * δ ∧
        oymaBaseG θ a (Circle.exp (π - cut)) = (Circle.exp (π - α) : ℂ) ∧
        oymaBaseG θ a (Circle.exp (π + cut)) = (Circle.exp (π + β) : ℂ) := by
  intro cut δ
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hβpos : 0 < oymaBeta θ := by
    rw [oymaBeta_def]; exact div_pos Real.pi_pos (by linarith [hθ2.2, Real.pi_pos])
  have hδpos : 0 < δ := by
    dsimp [δ]; rw [oymaDelta_def]; exact mul_pos (mul_pos two_pos hβpos) (Real.arctan_pos.mpr ha)
  have hδπ : δ < π := by linarith [hδ_eps, hε_c.2, Real.pi_gt_three]
  have hcut_gt : 2 * Real.arctan a < cut :=
    mul_lt_mul_of_pos_left (Real.arctan_strictMono (by nlinarith [hc_cut.1, ha])) two_pos
  have hcut_le : cut ≤ 2 * (1 + c_cut) * a := by
    have := Real.arctan_le_self (mul_nonneg (by linarith [hc_cut.1]) ha.le : 0 ≤ (1 + c_cut) * a)
    dsimp [cut]; linarith
  have hcut_lt : cut / 2 < π / 4 := by
    rw [show cut / 2 = Real.arctan ((1 + c_cut) * a) by dsimp [cut]; ring]
    exact (Real.arctan_le_self (mul_nonneg (by linarith [hc_cut.1]) ha.le)).trans_lt
      (hca.trans_lt (by linarith [Real.pi_gt_three]))
  have hcos_cut : 0 < Real.cos (cut / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hcut_gt, Real.arctan_pos.mpr ha, Real.pi_pos], by linarith [hcut_lt, Real.pi_pos]⟩
  have hsin_cut : Real.sin (cut / 2) = (1 + c_cut) * a * Real.cos (cut / 2) := by
    have htan : Real.tan (cut / 2) = (1 + c_cut) * a := by
      rw [show cut / 2 = Real.arctan ((1 + c_cut) * a) by dsimp [cut]; ring, Real.tan_arctan]
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_cut.ne']
  have hsinδ_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [hδ_eps, hε_c.2, Real.pi_gt_three])
  have hsin_cut_nn : 0 ≤ Real.sin (cut / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hcut_gt, Real.arctan_pos.mpr ha]) (by linarith [hcut_lt, Real.pi_pos])
  have hmem_arc : ∀ t : ℝ, (t = -cut ∨ t = cut) →
      Circle.exp (π + t) ∈ oymaBaseArc a := fun t ht ↦ by
    rw [oymaBaseArc_def, mem_ofPred_eq]
    have hnorm : ‖1 + (Circle.exp (π + t) : ℂ)‖ = 2 * Real.sin (cut / 2) := by
      have hre : (Circle.exp (π + t) : ℂ).re = -Real.cos cut := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm π t, Real.cos_add_pi]
        rcases ht with rfl | rfl <;> [rw [Real.cos_neg]; rfl]
      have hsq : ‖1 + (Circle.exp (π + t) : ℂ)‖ ^ 2 = (2 * Real.sin (cut / 2)) ^ 2 := by
        have h1c : ‖1 + (Circle.exp (π + t) : ℂ)‖ ^ 2 =
            2 + 2 * (Circle.exp (π + t) : ℂ).re := by
          have hz := norm_circle_sq_eq (Circle.exp (π + t))
          simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im]
          nlinarith
        rw [h1c, hre]; linarith [one_sub_cos_eq cut]
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hsin_cut_nn)).mp hsq
    have hsin_lt := Real.strictMonoOn_sin
      ⟨by linarith [Real.arctan_pos.mpr ha, Real.pi_pos],
        by linarith [Real.arctan_lt_pi_div_two a, Real.pi_pos]⟩
      ⟨by linarith [hcut_gt, Real.arctan_pos.mpr ha, Real.pi_pos],
        by linarith [hcut_lt, Real.pi_pos]⟩ (by linarith : Real.arctan a < cut / 2)
    linarith
  let r_p : ℝ := (2 + c_cut) / c_cut; let r_m : ℝ := c_cut / (2 + c_cut)
  have hm_plus : ((1 + (Circle.exp (π + cut) : ℂ)) -
        I * (a : ℂ) * (1 - (Circle.exp (π + cut) : ℂ))) /
      ((1 + (Circle.exp (π + cut) : ℂ)) +
        I * (a : ℂ) * (1 - (Circle.exp (π + cut) : ℂ))) = (r_p : ℂ) := by
    rw [oymaBaseG_mobius_circle, hsin_cut]
    congr 1; dsimp [r_p]; field_simp [ha.ne', hc_cut.1.ne', hcos_cut.ne']; ring
  have hm_minus : ((1 + (Circle.exp (π + (-cut)) : ℂ)) -
        I * (a : ℂ) * (1 - (Circle.exp (π + (-cut)) : ℂ))) /
      ((1 + (Circle.exp (π + (-cut)) : ℂ)) +
        I * (a : ℂ) * (1 - (Circle.exp (π + (-cut)) : ℂ))) = (r_m : ℂ) := by
    rw [oymaBaseG_mobius_circle, neg_div, Real.sin_neg, Real.cos_neg, hsin_cut]
    have h2c : 0 < 2 + c_cut := by linarith [hc_cut.1]
    congr 1; dsimp [r_m]
    rw [show -((1 + c_cut) * a * Real.cos (cut / 2)) + a * Real.cos (cut / 2) =
      -(c_cut * a * Real.cos (cut / 2)) by ring,
      show -((1 + c_cut) * a * Real.cos (cut / 2)) - a * Real.cos (cut / 2) =
      -((2 + c_cut) * a * Real.cos (cut / 2)) by ring, neg_div_neg_eq]
    field_simp [ha.ne', hcos_cut.ne', h2c.ne']
  have hrp_pos : 0 < r_p := div_pos (by linarith [hc_cut.1]) hc_cut.1
  have hrm_pos : 0 < r_m := div_pos hc_cut.1 (by linarith [hc_cut.1])
  obtain ⟨hyp_gt, hratio_p, hratio_m⟩ := oymaBaseG_cut_ratio_bound hθ hc_cut hε_c hcc_eps
  have hyp_gt' : 1 < r_p ^ oymaBeta θ := hyp_gt
  have hym_eq : r_m ^ oymaBeta θ = (r_p ^ oymaBeta θ)⁻¹ := by
    dsimp [r_m, r_p]; rw [← inv_div, Real.inv_rpow hrp_pos.le]
  have hym_pos : 0 < r_m ^ oymaBeta θ := Real.rpow_pos_of_pos hrm_pos _
  have hym_lt : r_m ^ oymaBeta θ < 1 := hym_eq ▸ inv_lt_one_of_one_lt₀ hyp_gt
  obtain ⟨hnp_norm, hDp_ne, h1gp, him_p⟩ := oymaBaseG_cut_eval hθ2 ha hδπ hrp_pos hm_plus
  obtain ⟨hnm_norm, hDm_ne, h1gm, him_m⟩ := oymaBaseG_cut_eval hθ2 ha hδπ hrm_pos hm_minus
  let ζ_p : Circle := ⟨oymaBaseG θ a (Circle.exp (π + cut) : ℂ),
    mem_sphere_zero_iff_norm.mpr hnp_norm⟩
  let ζ_m : Circle := ⟨oymaBaseG θ a (Circle.exp (π - cut) : ℂ),
    mem_sphere_zero_iff_norm.mpr (by simpa [sub_eq_add_neg] using hnm_norm)⟩
  have hsinδ_pos := Real.sin_pos_of_pos_of_lt_pi hδpos hδπ
  have him_p_neg : 0 < (-1 : ℝ) * (ζ_p : ℂ).im := by
    change 0 < (-1 : ℝ) * (oymaBaseG θ a (Circle.exp (π + cut) : ℂ)).im
    rw [him_p]
    have hden_pos : 0 < ‖(Real.sin δ : ℂ) + I * ((r_p ^ oymaBeta θ - Real.cos δ : ℝ) : ℂ)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hDp_ne)
    have hnum_neg : (1 + r_p ^ oymaBeta θ) * (1 - r_p ^ oymaBeta θ) * Real.sin δ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hyp_gt']) (by linarith [hyp_gt']))
        hsinδ_pos
    have hdiv := div_neg_of_neg_of_pos hnum_neg hden_pos; linarith
  have him_m_pos : 0 < (1 : ℝ) * (ζ_m : ℂ).im := by
    change 0 < (1 : ℝ) * (oymaBaseG θ a (Circle.exp (π - cut) : ℂ)).im
    rw [show π - cut = π + (-cut) by ring, him_m, one_mul]
    exact div_pos (mul_pos (mul_pos (by linarith [hym_pos]) (by linarith [hym_lt])) hsinδ_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hDm_ne))
  have himg_new := oymaBaseG_image_baseArc hθ2 ha
  have hzp_new : ζ_p ∈ oymaBaseNewArc θ a := by
    have hmem : (ζ_p : ℂ) ∈ oymaBaseG θ a '' (((↑) : Circle → ℂ) '' oymaBaseArc a) :=
      ⟨(Circle.exp (π + cut) : ℂ), ⟨_, hmem_arc cut (Or.inr rfl), rfl⟩, rfl⟩
    rw [himg_new] at hmem; obtain ⟨η, hη, hη_eq⟩ := hmem; rwa [Circle.coe_injective hη_eq] at hη
  have hzm_new : ζ_m ∈ oymaBaseNewArc θ a := by
    have hmem : (ζ_m : ℂ) ∈ oymaBaseG θ a '' (((↑) : Circle → ℂ) '' oymaBaseArc a) :=
      ⟨(Circle.exp (π - cut) : ℂ), ⟨_, hmem_arc (-cut) (Or.inl rfl), rfl⟩, rfl⟩
    rw [himg_new] at hmem; obtain ⟨η, hη, hη_eq⟩ := hmem; rwa [Circle.coe_injective hη_eq] at hη
  have hzp_ub : ‖1 + (ζ_p : ℂ)‖ ≤ (1 + ε_c / 4) * (2 * Real.sin (δ / 2)) := by
    change ‖1 + oymaBaseG θ a (Circle.exp (π + cut) : ℂ)‖ ≤ _; rw [h1gp]
    exact (oymaBaseG_norm_one_add_le hδpos.le hδπ (by linarith [hyp_gt']) hyp_gt'.ne').trans
      (mul_le_mul_of_nonneg_right hratio_p (mul_nonneg zero_le_two hsinδ_nn))
  have hzm_ub : ‖1 + (ζ_m : ℂ)‖ ≤ (1 + ε_c / 4) * (2 * Real.sin (δ / 2)) := by
    change ‖1 + oymaBaseG θ a (Circle.exp (π + (-cut)) : ℂ)‖ ≤ _; rw [h1gm]
    exact (oymaBaseG_norm_one_add_le hδpos.le hδπ hym_pos hym_lt.ne).trans
      (mul_le_mul_of_nonneg_right (hym_eq ▸ hratio_m) (mul_nonneg zero_le_two hsinδ_nn))
  obtain ⟨α, hδα, hαub, hα_eq⟩ := oymaBaseG_circle_to_angle hδpos hδ_eps hε_c (Or.inl rfl)
    him_m_pos (by simpa [oymaBaseNewArc_def] using hzm_new) hzm_ub
  obtain ⟨β, hδβ, hβub, hβ_eq⟩ := oymaBaseG_circle_to_angle hδpos hδ_eps hε_c (Or.inr rfl)
    him_p_neg (by simpa [oymaBaseNewArc_def] using hzp_new) hzp_ub
  refine ⟨hcut_gt, hcut_le, α, β, hδα, hαub, hδβ, hβub, ?_, ?_⟩
  · simpa [ζ_m, one_mul] using hα_eq
  · simpa [ζ_p, neg_one_mul, sub_neg_eq_add] using hβ_eq

/-- Uniform near-cut boundary displacement bound: for `2 * arctan a < |u| ≤ π / 2`,
`‖1 + oymaBaseG θ a (Circle.exp (π + u) : ℂ)‖ ≤ 5 * |u|`. -/
theorem oymaBaseG_near_cut_dist_le {θ a u : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (hcut : 2 * Real.arctan a < |u|) (hu : |u| ≤ π / 2) :
    ‖1 + oymaBaseG θ a (Circle.exp (π + u) : ℂ)‖ ≤ 5 * |u| := by
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hβ_lo : 1 / 2 < oymaBeta θ := by
    rw [oymaBeta_def, div_lt_div_iff₀ zero_lt_two (by linarith [hθ.2, Real.pi_pos])]
    linarith [hθ.1]
  have hβ_hi : oymaBeta θ < 4 / 7 := by
    rw [oymaBeta_def, div_lt_div_iff₀ (by linarith [hθ.2, Real.pi_pos]) (by norm_num)]
    linarith [hθ.2]
  let δ : ℝ := oymaDelta θ a
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [oymaDelta_def]
    exact mul_pos (mul_pos two_pos (by linarith)) (Real.arctan_pos.mpr ha)
  have harc_lt : Real.arctan a < π / 4 := by linarith
  have hδπ : δ < π := by
    dsimp [δ]; rw [oymaDelta_def]; nlinarith [Real.arctan_pos.mpr ha]
  have hδ_le : δ ≤ (8 / 7) * a := by
    dsimp [δ]; rw [oymaDelta_def]; nlinarith [Real.arctan_le_self ha.le, Real.arctan_pos.mpr ha]
  have hsinδ_le : 2 * Real.sin (δ / 2) ≤ (8 / 7) * a :=
    (mul_le_mul_of_nonneg_left (Real.sin_le (half_pos hδ_pos).le) zero_le_two).trans (by linarith)
  have hu_pos : 0 < |u| := (mul_pos two_pos (Real.arctan_pos.mpr ha)).trans hcut
  let s : ℝ := Real.sin (|u| / 2)
  let c : ℝ := Real.cos (|u| / 2)
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (half_pos hu_pos) (by linarith [Real.pi_pos])
  have hs_le : s ≤ |u| / 2 := Real.sin_le (half_pos hu_pos).le
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_pos, Real.pi_pos], by linarith [hu, Real.pi_pos]⟩
  have hc_ge : 1 / 2 ≤ c := by
    have hcos_le : Real.cos (π / 4) ≤ c := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos hu_pos).le
      (by linarith [Real.pi_pos]) (by linarith)
    have h12 : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    exact h12.trans (Real.cos_pi_div_four ▸ hcos_le)
  have hac_lt_s : a * c < s := by
    have htan : Real.tan (Real.arctan a) < Real.tan (|u| / 2) := Real.strictMonoOn_tan
      ⟨by linarith [Real.arctan_pos.mpr ha, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu_pos, Real.pi_pos], by linarith [hu, Real.pi_pos]⟩ (by linarith)
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos] at htan
    exact (lt_div_iff₀ hc_pos).mp htan
  let r₀ : ℝ := (s - a * c) / (s + a * c)
  have hr₀_pos : 0 < r₀ := div_pos (by linarith) (by positivity)
  have hr₀_lt : r₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith [mul_pos ha hc_pos])
  let r : ℝ := (Real.sin (u / 2) + a * Real.cos (u / 2)) /
    (Real.sin (u / 2) - a * Real.cos (u / 2))
  have hr_cases : r = r₀ ∨ r = r₀⁻¹ := by
    rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_gt
    · left
      have hs_eq : Real.sin (u / 2) = -s := by
        rw [show s = Real.sin (-u / 2) by dsimp [s]; rw [abs_of_neg hu_neg], neg_div, Real.sin_neg]
        ring
      have hc_eq : Real.cos (u / 2) = c := by
        dsimp [c]; rw [abs_of_neg hu_neg, neg_div, Real.cos_neg]
      dsimp [r, r₀]; rw [hs_eq, hc_eq]
      rw [show -s + a * c = -(s - a * c) by ring, show -s - a * c = -(s + a * c) by ring,
        neg_div_neg_eq]
    · exact absurd hu_zero (abs_pos.mp hu_pos)
    · right
      have hs_eq : Real.sin (u / 2) = s := by dsimp [s]; rw [abs_of_pos hu_gt]
      have hc_eq : Real.cos (u / 2) = c := by dsimp [c]; rw [abs_of_pos hu_gt]
      dsimp [r, r₀]; rw [hs_eq, hc_eq, inv_div]
  have hr_pos : 0 < r := by
    rcases hr_cases with h | h <;> rw [h]
    exacts [hr₀_pos, inv_pos.mpr hr₀_pos]
  let y : ℝ := r ^ oymaBeta θ
  let y₀ : ℝ := r₀ ^ oymaBeta θ
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos hr₀_pos _
  have hy₀_lt : y₀ < 1 := Real.rpow_lt_one hr₀_pos.le hr₀_lt (by linarith)
  have hy_cases : y = y₀ ∨ y = y₀⁻¹ := by
    rcases hr_cases with h | h
    · left; dsimp [y, y₀]; rw [h]
    · right; dsimp [y, y₀]; rw [h, Real.inv_rpow hr₀_pos.le]
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hr_pos _
  have hy_ne : y ≠ 1 := by
    rcases hy_cases with h | h <;> rw [h]
    exacts [hy₀_lt.ne, (one_lt_inv_iff₀.mpr ⟨hy₀_pos, hy₀_lt⟩).ne']
  have hratio_eq : (1 + y) / |1 - y| = (1 + y₀) / (1 - y₀) := by
    rcases hy_cases with h | h <;> rw [h]
    · rw [abs_of_pos (sub_pos.mpr hy₀_lt)]
    · rw [abs_of_neg (sub_neg.mpr (one_lt_inv_iff₀.mpr ⟨hy₀_pos, hy₀_lt⟩)), neg_sub]
      field_simp [hy₀_pos.ne']; ring
  obtain ⟨_, _, h1g, _⟩ := oymaBaseG_cut_eval hθ2 ha hδπ hr_pos (oymaBaseG_mobius_circle (a := a)
    (t := u))
  have hbd_g : ‖1 + oymaBaseG θ a (Circle.exp (π + u) : ℂ)‖ ≤
      ((1 + y) / |1 - y|) * (2 * Real.sin (δ / 2)) := by
    rw [h1g]; exact oymaBaseG_norm_one_add_le hδ_pos.le hδπ hy_pos hy_ne
  have hy₀_le_sqrt : y₀ ≤ Real.sqrt r₀ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr₀_pos hr₀_lt.le hβ_lo.le
  have h1mr₀_ge : a / |u| ≤ 1 - r₀ := by
    have hsub : 1 - r₀ = 2 * a * c / (s + a * c) := by
      dsimp [r₀]; field_simp [(by positivity : 0 < s + a * c).ne']; ring
    have hdiv1 : a * c / s ≤ 2 * a * c / (s + a * c) := by
      rw [show a * c / s = 2 * a * c / (2 * s) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hdiv2 : a / |u| ≤ a * c / s := by
      rw [show a / |u| = a * (1 / 2) / (|u| / 2) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc_ge ha.le) hs_pos hs_le
    linarith
  have h1my₀_ge : a / (2 * |u|) ≤ 1 - y₀ := by
    have hsqrt_le : Real.sqrt r₀ ≤ 1 := Real.sqrt_le_one.mpr hr₀_lt.le
    have hmul : (1 - Real.sqrt r₀) * (1 + Real.sqrt r₀) = 1 - r₀ := by
      have hsq := Real.sq_sqrt hr₀_pos.le; linarith [show (1 - Real.sqrt r₀) * (1 + Real.sqrt r₀) =
        1 - (Real.sqrt r₀) ^ 2 by ring]
    have h1 : (1 - r₀) / 2 ≤ 1 - Real.sqrt r₀ := by nlinarith
    have hdiv : a / (2 * |u|) = (a / |u|) / 2 := by ring
    linarith
  have hratio_bd : (1 + y) / |1 - y| ≤ 4 * |u| / a := by
    rw [hratio_eq]
    have h1 : (1 + y₀) / (1 - y₀) ≤ 2 / (a / (2 * |u|)) :=
      div_le_div₀ zero_le_two (by linarith) (by positivity) h1my₀_ge
    refine h1.trans_eq ?_; field_simp [ha.ne', hu_pos.ne']; ring
  have hsinδ_nn : 0 ≤ 2 * Real.sin (δ / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
  calc ‖1 + oymaBaseG θ a (Circle.exp (π + u) : ℂ)‖
      ≤ ((1 + y) / |1 - y|) * (2 * Real.sin (δ / 2)) := hbd_g
    _ ≤ (4 * |u| / a) * ((8 / 7) * a) := mul_le_mul hratio_bd hsinδ_le hsinδ_nn (by positivity)
    _ = (32 / 7) * |u| := by field_simp [ha.ne']; ring
    _ ≤ 5 * |u| := by linarith

end Papers.arxiv_2608_12844
