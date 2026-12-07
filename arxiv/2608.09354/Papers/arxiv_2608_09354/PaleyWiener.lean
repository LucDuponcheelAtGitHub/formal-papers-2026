module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "A new example of
   crystalline-type measure with unit masses and an application to tiling of the real line by
   translates of a function", arXiv:2608.09354v1, https://arxiv.org/abs/2608.09354. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import PaperLib.Analysis.TranslationalTiling.Periodicity
public import Papers.arxiv_2608_09354.Defs

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entire Paley--Wiener Extension, Horizontal Contour Shift, and Denominator Bounds

Entire Fourier--Laplace extension `F(z) = ∫_ℝ exp(2 π i x z) f(x) dx` of a compactly supported
Schwartz function `f ∈ 𝓢(ℝ, ℂ)`, polynomial strip decay `|F(z)| ≤ C / (1 + ‖z‖²)`, Cauchy
horizontal contour shift, and upper/lower trigonometric denominator bounds for
`Φ(z) = sin(π ω₁ z) sin(π ω₂ z) sin(π ω₃ z)` in Anton Tselishchev's proof (`arXiv:2608.09354v1`).

## Main declarations

* `Papers.«arxiv-2608.09354».paleyWienerExt`, `paleyWienerExt_apply`,
  `differentiable_paleyWienerExt`, `paleyWienerExt_ofReal`: entire Fourier--Laplace extension of
  `f ∈ 𝓢(ℝ, ℂ)` agreeing with `𝓕⁻ f` on `ℝ`.
* `Papers.«arxiv-2608.09354».neg_four_pi_sq_mul_sq_mul_paleyWienerExt`,
  `exists_bound_paleyWienerExt_strip`: twice integration by parts and `O((1 + ‖z‖²)⁻¹)` decay on
  horizontal strips `|Im z| ≤ T`.
* `Papers.«arxiv-2608.09354».integral_paleyWienerExt_mul_exp_add_I_mul_of_nonneg`,
  `integral_paleyWienerExt_mul_exp_sub_I_mul_of_nonpos`: horizontal contour shifts from `ℝ ± i T`
  to `ℝ` via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
* `Papers.«arxiv-2608.09354».phiTrig`, `differentiable_phiTrig`, `phiTrig_eq_zero_iff`,
  `inv_phiTrig_eq_upper`, `inv_phiTrig_eq_lower`, `norm_phiTrig_horiz_ge`,
  `exists_good_contour_radius`: entire trigonometric denominator `Φ`, pole characterization `S`,
  geometric-series rational forms on upper/lower half-planes, horizontal lower bound on `Im z = ±T`,
  and pigeonhole vertical contour radii `M ∈ (n, n + 1)` with `‖Φ(±M + i y)‖ ≥ 1 / 729`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 2.2 (lines 325–361): `paleyWienerExt` (`\label{eq:fourier_transform}`),
  `neg_four_pi_sq_mul_sq_mul_paleyWienerExt`, `exists_bound_paleyWienerExt_strip`
  (`\label{eq:F_decay}`, `\label{eq:F_decay_strip}`), `phiTrig`, `inv_phiTrig_eq_upper`
  (`\label{eq:Phi_1}`), `inv_phiTrig_eq_lower` (`\label{eq:Phi_2}`), and
  `exists_good_contour_radius` (`\label{eq:Phi_est}`).
* Section 2.2.1 (lines 419–443): `norm_phiTrig_horiz_ge`,
  `integral_paleyWienerExt_mul_exp_add_I_mul_of_nonneg`, and
  `integral_paleyWienerExt_mul_exp_sub_I_mul_of_nonpos`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Interval SchwartzMap Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Entire Paley--Wiener Extension and Strip Decay -/

/-- Entire Fourier--Laplace extension `z ↦ ∫ x : ℝ, exp(2 π i x z) f(x) dx` of `f ∈ 𝓢(ℝ, ℂ)`. -/
def paleyWienerExt (f : 𝓢(ℝ, ℂ)) (z : ℂ) : ℂ :=
  MeasureTheory.complexFourierIntegral f (-z)

/-- Definitional equation for `paleyWienerExt`. -/
theorem paleyWienerExt_def (f : 𝓢(ℝ, ℂ)) :
    paleyWienerExt f = fun z : ℂ ↦ MeasureTheory.complexFourierIntegral f (-z) := rfl

/-- Integral representation `paleyWienerExt f z = ∫ x : ℝ, exp(2 π i x z) f(x) dx`. -/
@[simp, grind =]
theorem paleyWienerExt_apply (f : 𝓢(ℝ, ℂ)) (z : ℂ) :
    paleyWienerExt f z =
      ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z) * f x := by
  rw [paleyWienerExt, MeasureTheory.complexFourierIntegral_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  ring

/-- For any compactly supported `f ∈ 𝓢(ℝ, ℂ)`, `paleyWienerExt f` is entire on `ℂ`. -/
theorem differentiable_paleyWienerExt {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) :
    Differentiable ℂ (paleyWienerExt f) :=
  (MeasureTheory.differentiable_complexFourierIntegral (f.integrable (μ := volume)) hf).comp
    differentiable_neg

/-- Restriction of `paleyWienerExt f` to `ℝ` coincides with the inverse Fourier transform `𝓕⁻ f`. -/
theorem paleyWienerExt_ofReal (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    paleyWienerExt f (t : ℂ) = (𝓕⁻ f) t := by
  rw [paleyWienerExt, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring,
    MeasureTheory.complexFourierIntegral_ofReal, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg]

private lemma norm_exp_two_pi_I_mul_ofReal_mul (x : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z)‖ =
      Real.exp (-2 * Real.pi * x * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma hasDerivAt_exp_two_pi_I_mul (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z))
      ((2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * z)
      (2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * z) x :=
    (Complex.ofRealCLM.hasDerivAt.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul_const z
  refine h1.cexp.congr_deriv ?_
  ring

private lemma hasCompactSupport_derivCLM {g : 𝓢(ℝ, ℂ)} (hg : HasCompactSupport (g : ℝ → ℂ)) :
    HasCompactSupport ((SchwartzMap.derivCLM ℂ ℂ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  convert hg.deriv using 1
  ext x
  exact SchwartzMap.derivCLM_apply ℂ g x

private lemma integrable_exp_mul_of_hasCompactSupport {h : 𝓢(ℝ, ℂ)}
    (hh : HasCompactSupport (h : ℝ → ℂ)) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z) * h x) volume := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hh.isCompact.isBounded
  set R' : ℝ := max R 1
  have hh_out {x : ℝ} (hx : R' < |x|) : h x = 0 := Function.notMem_support.mp fun hm ↦ by
    have hcb := hR (subset_tsupport (h : ℝ → ℂ) hm)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left R 1]
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z) * h x) :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).mul h.continuous
  refine ((h.integrable (μ := volume)).norm.const_mul
    (Real.exp (2 * Real.pi * |z.im| * R'))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : |x| ≤ R'
  · rw [norm_mul, norm_exp_two_pi_I_mul_ofReal_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc -2 * Real.pi * x * z.im ≤ |-2 * Real.pi * x * z.im| := le_abs_self _
      _ = |-2 * Real.pi| * |x| * |z.im| := by rw [abs_mul, abs_mul]
      _ = 2 * Real.pi * |x| * |z.im| := by
          rw [abs_of_neg (by linarith [Real.pi_pos])]
          ring
      _ ≤ 2 * Real.pi * R' * |z.im| := by gcongr
      _ = 2 * Real.pi * |z.im| * R' := by ring
  · push Not at hx
    simp [hh_out hx]

private lemma paleyWienerExt_derivCLM_eq {g : 𝓢(ℝ, ℂ)} (hg : HasCompactSupport (g : ℝ → ℂ))
    (z : ℂ) :
    paleyWienerExt (SchwartzMap.derivCLM ℂ ℂ g) z =
      -(2 * Real.pi * Complex.I * z) * paleyWienerExt g z := by
  let u : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z)
  let u' : ℝ → ℂ := fun x ↦ (2 * Real.pi * Complex.I * z) * u x
  let v : ℝ → ℂ := fun x ↦ g x
  let v' : ℝ → ℂ := fun x ↦ SchwartzMap.derivCLM ℂ ℂ g x
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦ hasDerivAt_exp_two_pi_I_mul z x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦ by
    have hd : HasDerivAt v (deriv (g : ℝ → ℂ) x) x := g.differentiable.differentiableAt.hasDerivAt
    rwa [← SchwartzMap.derivCLM_apply ℂ g x] at hd
  have huv' : Integrable (u * v') volume :=
    integrable_exp_mul_of_hasCompactSupport (hasCompactSupport_derivCLM hg) z
  have hu'v : Integrable (u' * v) volume := by
    have hcongr_u'v : (u' * v) = fun x : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I * z) *
          (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z) * g x) :=
      funext fun x ↦ by dsimp only [u', u, v, Pi.mul_apply]; ring
    rw [hcongr_u'v]
    exact (integrable_exp_mul_of_hasCompactSupport hg z).const_mul _
  have huv : Integrable (u * v) volume := integrable_exp_mul_of_hasCompactSupport hg z
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  rw [paleyWienerExt_apply, paleyWienerExt_apply]
  change ∫ x : ℝ, u x * v' x = -(2 * Real.pi * Complex.I * z) * ∫ x : ℝ, u x * v x
  rw [hibp]
  have hcongr : (∫ x : ℝ, u' x * v x) =
      (2 * Real.pi * Complex.I * z) * ∫ x : ℝ, u x * v x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [u']
    ring
  rw [hcongr]
  ring

/-- Twice integration by parts on `paleyWienerExt f` for compactly supported `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem neg_four_pi_sq_mul_sq_mul_paleyWienerExt {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) (z : ℂ) :
    -(4 * (Real.pi : ℂ) ^ 2 * z ^ 2) * paleyWienerExt f z =
      paleyWienerExt (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)) z := by
  rw [paleyWienerExt_derivCLM_eq (hasCompactSupport_derivCLM hf) z,
    paleyWienerExt_derivCLM_eq hf z]
  have hsq : -(2 * (Real.pi : ℂ) * Complex.I * z) * (-(2 * (Real.pi : ℂ) * Complex.I * z)) =
      -(4 * (Real.pi : ℂ) ^ 2 * z ^ 2) := by
    calc -(2 * (Real.pi : ℂ) * Complex.I * z) * (-(2 * (Real.pi : ℂ) * Complex.I * z))
        = 4 * (Real.pi : ℂ) ^ 2 * z ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * (Real.pi : ℂ) ^ 2 * z ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = -(4 * (Real.pi : ℂ) ^ 2 * z ^ 2) := by ring
  rw [← mul_assoc, hsq]

private lemma exists_uniform_bound_paleyWienerExt_strip {g : 𝓢(ℝ, ℂ)}
    (hg : HasCompactSupport (g : ℝ → ℂ)) {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ z : ℂ, |z.im| ≤ T → ‖paleyWienerExt g z‖ ≤ C := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hg.isCompact.isBounded
  set R' : ℝ := max R 1
  have hg_out {x : ℝ} (hx : R' < |x|) : g x = 0 := Function.notMem_support.mp fun hm ↦ by
    have hcb := hR (subset_tsupport (g : ℝ → ℂ) hm)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    linarith [le_max_left R 1]
  set M : ℝ := Real.exp (2 * Real.pi * R' * T)
  have hM_pos : 0 < M := Real.exp_pos _
  have hT_nonneg : 0 ≤ T := hT.le
  set I0 : ℝ := ∫ x : ℝ, ‖g x‖
  refine ⟨M * I0 + 1, by positivity, fun z hz ↦ ?_⟩
  rw [paleyWienerExt_apply]
  have hbd : ‖∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * z) * g x‖ ≤
      ∫ x : ℝ, M * ‖g x‖ := by
    refine norm_integral_le_of_norm_le ((g.integrable (μ := volume)).norm.const_mul M)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : |x| ≤ R'
    · rw [norm_mul, norm_exp_two_pi_I_mul_ofReal_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      calc -2 * Real.pi * x * z.im ≤ |-2 * Real.pi * x * z.im| := le_abs_self _
        _ = |-2 * Real.pi| * |x| * |z.im| := by rw [abs_mul, abs_mul]
        _ = 2 * Real.pi * |x| * |z.im| := by
            rw [abs_of_neg (by linarith [Real.pi_pos])]
            ring
        _ ≤ 2 * Real.pi * R' * T := by gcongr
    · push Not at hx
      simp [hg_out hx]
  rw [MeasureTheory.integral_const_mul] at hbd
  linarith

/-- Quadratic decay `‖paleyWienerExt f z‖ ≤ C / (1 + ‖z‖²)` on any horizontal strip `|Im z| ≤ T`. -/
theorem exists_bound_paleyWienerExt_strip {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ))
    {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ z : ℂ, |z.im| ≤ T → ‖paleyWienerExt f z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
  let f2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)
  have hf2_supp : HasCompactSupport (f2 : ℝ → ℂ) :=
    hasCompactSupport_derivCLM (hasCompactSupport_derivCLM hf)
  obtain ⟨C1, hC1, hbd1⟩ := exists_uniform_bound_paleyWienerExt_strip hf hT
  obtain ⟨C2, hC2, hbd2⟩ := exists_uniform_bound_paleyWienerExt_strip hf2_supp hT
  have hpi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  refine ⟨C1 + C2 / (4 * Real.pi ^ 2), by positivity, fun z hz ↦ ?_⟩
  have hden_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hsq_bd : ‖z‖ ^ 2 * ‖paleyWienerExt f z‖ ≤ C2 / (4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ hpi2_pos]
    have heq := congrArg norm (neg_four_pi_sq_mul_sq_mul_paleyWienerExt hf z)
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow] at heq
    have hle2 : ‖paleyWienerExt f2 z‖ ≤ C2 := hbd2 z hz
    linarith [show (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * ‖paleyWienerExt f z‖ =
      (‖z‖ ^ 2 * ‖paleyWienerExt f z‖) * (4 * Real.pi ^ 2) by ring]
  have h1 := hbd1 z hz
  linarith [show ‖paleyWienerExt f z‖ * (1 + ‖z‖ ^ 2) =
    ‖paleyWienerExt f z‖ + ‖z‖ ^ 2 * ‖paleyWienerExt f z‖ by ring]

/-! ### 2. Horizontal Contour Shift for `paleyWienerExt` -/

private lemma integral_paleyWienerExt_mul_exp_add_I_mul_of_mul_nonneg {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {y₀ r : ℝ} (hry : 0 ≤ r * y₀) :
    (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))) =
      𝓕 (𝓕⁻ f) (-r) := by
  let G : ℂ → ℂ := fun z ↦
    paleyWienerExt f z * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)
  have hG_diff : Differentiable ℂ G :=
    (differentiable_paleyWienerExt hf).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  set T : ℝ := |y₀| + 1
  have hT_pos : 0 < T := by positivity
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_bound_paleyWienerExt_strip hf hT_pos
  have hG_strip_bd {z : ℂ} (hz_im : |z.im| ≤ T) (hr_im : 0 ≤ r * z.im) :
      ‖G z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp]
    have hexp_le : Real.exp ((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * z).re) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * z).re = -2 * Real.pi * (r * z.im) := by
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [hre]
      nlinarith [Real.pi_pos]
    calc ‖paleyWienerExt f z‖ * Real.exp ((2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * z).re)
        ≤ ‖paleyWienerExt f z‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = ‖paleyWienerExt f z‖ := mul_one _
      _ ≤ C / (1 + ‖z‖ ^ 2) := hC_bd z hz_im
  have hhoriz_int (y : ℝ) (hy_im : |y| ≤ T) (hr_y : 0 ≤ r * y) :
      Integrable (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hG_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    refine ((integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_))
    have him_eq : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hnorm_sq : x ^ 2 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add]
      nlinarith [sq_nonneg y]
    calc ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C / (1 + ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) :=
          hG_strip_bd (by simpa only [him_eq] using hy_im) (by simpa only [him_eq] using hr_y)
      _ ≤ C / (1 + x ^ 2) :=
          div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith)
      _ = C * (1 + x ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hbot_int : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (0 : ℝ) * Complex.I)) volume :=
    hhoriz_int 0 (by simp [hT_pos.le]) (by simp)
  have htop_int : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume :=
    hhoriz_int y₀ (by dsimp only [T]; linarith) hry
  have hrect (L : ℝ) :
      (∫ x : ℝ in (-L)..L, G ((x : ℂ) + (0 : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-L)..L, G ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..y₀, G ((L : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..y₀, G (((-L : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-L : ℝ) : ℂ) ((L : ℂ) + (y₀ : ℂ) * Complex.I) hG_diff.differentiableOn
    simpa only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add] using h
  have hbot_lim := MeasureTheory.intervalIntegral_tendsto_integral
    hbot_int tendsto_neg_atTop_atBot tendsto_id
  have htop_lim := MeasureTheory.intervalIntegral_tendsto_integral
    htop_int tendsto_neg_atTop_atBot tendsto_id
  have hvert_lim (x₀ : ℝ → ℝ) (hx₀ : ∀ L : ℝ, (x₀ L) ^ 2 = L ^ 2) :
      Tendsto (fun L : ℝ ↦
        Complex.I • (∫ y : ℝ in (0 : ℝ)..y₀, G (((x₀ L : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqueeze : Tendsto (fun L : ℝ ↦ (C / (1 + L ^ 2)) * |y₀ - 0|) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun L : ℝ ↦ 1 + L ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (tendsto_const_nhds.div_atTop hsq_top).mul_const |y₀ - 0|
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) hsqueeze
    rw [norm_smul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy_uIcc := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy)
    have hy_abs : |y| ≤ |y₀| := by
      rcases hy_uIcc with ⟨h0, hyy₀⟩ | ⟨hy₀y, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hyy₀)]; exact hyy₀
      · rw [abs_of_nonpos h0, abs_of_nonpos (hy₀y.trans h0)]; linarith
    have hr_y : 0 ≤ r * y := by
      rcases hy_uIcc with ⟨h0, hyy₀⟩ | ⟨hy₀y, h0⟩
      · rcases le_or_gt 0 r with hr | hr
        · exact mul_nonneg hr h0
        · nlinarith
      · rcases le_or_gt r 0 with hr | hr
        · exact mul_nonneg_of_nonpos_of_nonpos hr h0
        · nlinarith
    have him_eq : (((x₀ L : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hnorm_sq : L ^ 2 ≤ ‖((x₀ L : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add]
      nlinarith [hx₀ L, sq_nonneg y]
    calc ‖G (((x₀ L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C / (1 + ‖((x₀ L : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) :=
          hG_strip_bd (by simpa only [him_eq] using (by dsimp only [T]; linarith : |y| ≤ T))
            (by simpa only [him_eq] using hr_y)
      _ ≤ C / (1 + L ^ 2) :=
          div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith)
  have hall_lim := ((hbot_lim.sub htop_lim).add (hvert_lim (fun L ↦ L) (fun _ ↦ rfl))).sub
    (hvert_lim (fun L ↦ -L) (fun L ↦ neg_sq L))
  have hlim_zero :
      (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I)) -
        (∫ x : ℝ, G ((x : ℂ) + (y₀ : ℂ) * Complex.I)) + 0 - 0 = 0 :=
    tendsto_nhds_unique hall_lim (tendsto_const_nhds.congr fun L ↦ (hrect L).symm)
  have hshift_eq :
      (∫ x : ℝ, G ((x : ℂ) + (y₀ : ℂ) * Complex.I)) = ∫ x : ℝ, G (x : ℂ) := by
    have h0 : (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I)) = ∫ x : ℝ, G (x : ℂ) := by simp
    linear_combination -hlim_zero + h0
  rw [show (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))) =
      ∫ x : ℝ, G ((x : ℂ) + (y₀ : ℂ) * Complex.I) from rfl, hshift_eq,
    SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [G]
  rw [paleyWienerExt_ofReal, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Horizontal contour shift from `ℝ + i T` to `ℝ` when `T > 0` and `λ_ ≥ 0`. -/
theorem integral_paleyWienerExt_mul_exp_add_I_mul_of_nonneg {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T «λ_» : ℝ} (hT : 0 < T) (hLam : 0 ≤ «λ_») :
    (∫ x : ℝ, paleyWienerExt f ((x : ℂ) + (T : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * («λ_» : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I))) =
      𝓕 (𝓕⁻ f) (-«λ_») :=
  integral_paleyWienerExt_mul_exp_add_I_mul_of_mul_nonneg hf (mul_nonneg hLam hT.le)

/-- Horizontal contour shift from `ℝ - i T` to `ℝ` when `T > 0` and `λ_ ≤ 0`. -/
theorem integral_paleyWienerExt_mul_exp_sub_I_mul_of_nonpos {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) {T «λ_» : ℝ} (hT : 0 < T) (hLam : «λ_» ≤ 0) :
    (∫ x : ℝ, paleyWienerExt f ((x : ℂ) - (T : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * («λ_» : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I))) =
      𝓕 (𝓕⁻ f) (-«λ_») := by
  have h := integral_paleyWienerExt_mul_exp_add_I_mul_of_mul_nonneg hf
    (mul_nonneg_of_nonpos_of_nonpos hLam (neg_nonpos.mpr hT.le))
  simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h

/-! ### 3. Entire Denominator `Φ(z)` and Horizontal / Vertical Lower Bounds -/

/-- The trigonometric denominator `Φ(z) = sin(π ω₁ z) sin(π ω₂ z) sin(π ω₃ z)`. -/
def phiTrig (z : ℂ) : ℂ :=
  Complex.sin (Real.pi * omega1 * z) * Complex.sin (Real.pi * omega2 * z) *
    Complex.sin (Real.pi * omega3 * z)

/-- Definitional equation for `phiTrig`. -/
theorem phiTrig_def :
    phiTrig = fun z : ℂ ↦
      Complex.sin (Real.pi * omega1 * z) * Complex.sin (Real.pi * omega2 * z) *
        Complex.sin (Real.pi * omega3 * z) := rfl

/-- `Φ` is an entire function on `ℂ`. -/
theorem differentiable_phiTrig : Differentiable ℂ phiTrig :=
  ((Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)).mul
    (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id))).mul
    (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id))

private lemma sin_pi_mul_omega_mul_eq_zero_iff {ω : ℝ} (hω : 0 < ω) (z : ℂ) :
    Complex.sin (Real.pi * (ω : ℂ) * z) = 0 ↔ ∃ k : ℤ, z = (((k : ℝ) / ω : ℝ) : ℂ) := by
  rw [Complex.sin_eq_zero_iff]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · push_cast
    rw [eq_div_iff hω_ne]
    apply mul_left_cancel₀ hpi_ne
    calc (Real.pi : ℂ) * (z * (ω : ℂ)) = (Real.pi : ℂ) * (ω : ℂ) * z := by ring
      _ = (k : ℂ) * (Real.pi : ℂ) := hk
      _ = (Real.pi : ℂ) * (k : ℂ) := mul_comm _ _
  · rw [hk]
    push_cast
    calc (Real.pi : ℂ) * (ω : ℂ) * ((k : ℂ) / (ω : ℂ)) =
          (k : ℂ) * (Real.pi : ℂ) * ((ω : ℂ) / (ω : ℂ)) := by ring
      _ = (k : ℂ) * (Real.pi : ℂ) := by rw [div_self hω_ne, mul_one]

/-- The zeros of `Φ` in `ℂ` are precisely the points of `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ`. -/
theorem phiTrig_eq_zero_iff (z : ℂ) :
    phiTrig z = 0 ↔ ∃ x ∈ spectrumS, z = (x : ℂ) := by
  rw [phiTrig, mul_eq_zero, mul_eq_zero,
    sin_pi_mul_omega_mul_eq_zero_iff omega_pos.1,
    sin_pi_mul_omega_mul_eq_zero_iff omega_pos.2.1,
    sin_pi_mul_omega_mul_eq_zero_iff omega_pos.2.2.1, or_assoc]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(k : ℝ) / omega1, mem_spectrumS_iff.mpr (Or.inl ⟨k, rfl⟩), rfl⟩
    · exact ⟨(k : ℝ) / omega2, mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩)), rfl⟩
    · exact ⟨(k : ℝ) / omega3, mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩)), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases mem_spectrumS_iff.mp hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, rfl⟩)

private lemma sin_eq_exp_mul_one_sub (s : ℂ) (w : ℂ) (hs : s ^ 2 = 1) :
    Complex.sin w =
      s * Complex.exp (-s * w * Complex.I) * (1 - Complex.exp (2 * s * w * Complex.I)) *
        Complex.I / 2 := by
  rw [Complex.sin]
  have hexp : Complex.exp (-s * w * Complex.I) * Complex.exp (2 * s * w * Complex.I) =
      Complex.exp (s * w * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hpair : s * (Complex.exp (-s * w * Complex.I) - Complex.exp (s * w * Complex.I)) =
      Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I) := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring_nf
  calc (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2
      = (s * (Complex.exp (-s * w * Complex.I) - Complex.exp (s * w * Complex.I))) *
          Complex.I / 2 := by rw [hpair]
    _ = (s * (Complex.exp (-s * w * Complex.I) -
          Complex.exp (-s * w * Complex.I) * Complex.exp (2 * s * w * Complex.I))) *
          Complex.I / 2 := by rw [hexp]
    _ = s * Complex.exp (-s * w * Complex.I) * (1 - Complex.exp (2 * s * w * Complex.I)) *
          Complex.I / 2 := by ring

private lemma inv_phiTrig_eq_signed {s : ℂ} (hs : s ^ 2 = 1) {z : ℂ} (hz : phiTrig z ≠ 0) :
    (phiTrig z)⁻¹ =
      s * 8 * Complex.I * Complex.exp (2 * s * Real.pi * Complex.I * shiftA * z) /
        ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z))) := by
  have hphi : phiTrig z =
      Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) *
        ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z))) /
        (s * 8 * Complex.I) := by
    rw [phiTrig, sin_eq_exp_mul_one_sub s _ hs, sin_eq_exp_mul_one_sub s _ hs,
      sin_eq_exp_mul_one_sub s _ hs]
    have hprod_exp :
        Complex.exp (-s * (Real.pi * omega1 * z) * Complex.I) *
          Complex.exp (-s * (Real.pi * omega2 * z) * Complex.I) *
          Complex.exp (-s * (Real.pi * omega3 * z) * Complex.I) =
        Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [shiftA_def]
      push_cast
      ring
    have hexp1 : 2 * s * (Real.pi * omega1 * z) * Complex.I =
        2 * s * Real.pi * Complex.I * omega1 * z := by ring
    have hexp2 : 2 * s * (Real.pi * omega2 * z) * Complex.I =
        2 * s * Real.pi * Complex.I * omega2 * z := by ring
    have hexp3 : 2 * s * (Real.pi * omega3 * z) * Complex.I =
        2 * s * Real.pi * Complex.I * omega3 * z := by ring
    rw [hexp1, hexp2, hexp3]
    have h8I : s * 8 * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fun h0 ↦ by simp [h0] at hs) (by norm_num)) Complex.I_ne_zero
    rw [eq_div_iff h8I]
    calc (s * Complex.exp (-s * (Real.pi * omega1 * z) * Complex.I) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) * Complex.I / 2) *
          (s * Complex.exp (-s * (Real.pi * omega2 * z) * Complex.I) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) * Complex.I / 2) *
          (s * Complex.exp (-s * (Real.pi * omega3 * z) * Complex.I) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z)) * Complex.I / 2) *
          (s * 8 * Complex.I)
        = (Complex.exp (-s * (Real.pi * omega1 * z) * Complex.I) *
            Complex.exp (-s * (Real.pi * omega2 * z) * Complex.I) *
            Complex.exp (-s * (Real.pi * omega3 * z) * Complex.I)) *
          ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z))) *
          ((s ^ 2) ^ 2 * (Complex.I ^ 2) ^ 2) := by ring
      _ = Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) *
          ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z))) := by
        rw [hprod_exp, hs, Complex.I_sq]
        ring
  have hD_ne :
      (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
        (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
        (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z)) ≠ 0 := by
    intro h0
    apply hz
    rw [hphi, h0, mul_zero, zero_div]
  rw [hphi, inv_div, div_eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) hD_ne) hD_ne]
  have hexp_cancel :
      Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) *
        Complex.exp (2 * s * Real.pi * Complex.I * shiftA * z) = 1 := by
    rw [← Complex.exp_add, show -2 * s * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) * z +
      2 * s * (Real.pi : ℂ) * Complex.I * (shiftA : ℂ) * z = 0 by ring, Complex.exp_zero]
  calc s * 8 * Complex.I *
        ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
          (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z)))
      = s * 8 * Complex.I *
          (Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) *
            Complex.exp (2 * s * Real.pi * Complex.I * shiftA * z)) *
          ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
            (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z))) := by
        rw [hexp_cancel, mul_one]
    _ = s * 8 * Complex.I * Complex.exp (2 * s * Real.pi * Complex.I * shiftA * z) *
          (Complex.exp (-2 * s * Real.pi * Complex.I * shiftA * z) *
            ((1 - Complex.exp (2 * s * Real.pi * Complex.I * omega1 * z)) *
              (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega2 * z)) *
              (1 - Complex.exp (2 * s * Real.pi * Complex.I * omega3 * z)))) := by ring

/-- Rational exponential representation `\eqref{eq:Phi_1}` of `1 / Φ(z)` away from `S`. -/
theorem inv_phiTrig_eq_upper {z : ℂ} (hz : phiTrig z ≠ 0) :
    (phiTrig z)⁻¹ =
      8 * Complex.I * Complex.exp (2 * Real.pi * Complex.I * shiftA * z) /
        ((1 - Complex.exp (2 * Real.pi * Complex.I * omega1 * z)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * omega2 * z)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * omega3 * z))) := by
  simpa only [one_mul, mul_one] using inv_phiTrig_eq_signed (s := 1) (one_pow 2) hz

/-- Rational exponential representation `\eqref{eq:Phi_2}` of `1 / Φ(z)` away from `S`. -/
theorem inv_phiTrig_eq_lower {z : ℂ} (hz : phiTrig z ≠ 0) :
    (phiTrig z)⁻¹ =
      -8 * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * shiftA * z) /
        ((1 - Complex.exp (-2 * Real.pi * Complex.I * omega1 * z)) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * omega2 * z)) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * omega3 * z))) := by
  have h := inv_phiTrig_eq_signed (s := -1) (by ring) hz
  simpa only [neg_one_mul, mul_neg, neg_mul, one_mul, mul_one] using h

private lemma norm_sin_sq_eq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sin_eq, Complex.normSq_apply]
  have hre : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).re =
      Real.sin z.re * Real.cosh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have him : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).im =
      Real.cos z.re * Real.sinh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hre, him]
  have htrig := Real.sin_sq_add_cos_sq z.re
  have hhyp := Real.cosh_sq_sub_sinh_sq z.im
  nlinarith

private lemma abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sin z.re| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq]
    linarith [sq_nonneg (Real.sinh z.im)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sinh z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq]
    linarith [sq_nonneg (Real.sin z.re)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_le_norm_sin_horiz {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) (x : ℝ) :
    Real.sinh (Real.pi * ω * T) ≤
      ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I))‖ ∧
    Real.sinh (Real.pi * ω * T) ≤
      ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I))‖ := by
  have hs : 0 < Real.sinh (Real.pi * ω * T) := sinh_pos_of_pos (by positivity)
  refine ⟨?_, ?_⟩
  · have him : (Real.pi * (ω : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I)).im =
        Real.pi * ω * T := by simp [mul_assoc]
    calc Real.sinh (Real.pi * ω * T) = |Real.sinh (Real.pi * ω * T)| := (abs_of_pos hs).symm
      _ = |Real.sinh (Real.pi * (ω : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I)).im| := by rw [him]
      _ ≤ ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I))‖ :=
          abs_sinh_im_le_norm_sin _
  · have him : (Real.pi * (ω : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I)).im =
        -(Real.pi * ω * T) := by simp [mul_assoc]
    calc Real.sinh (Real.pi * ω * T) = |Real.sinh (-(Real.pi * ω * T))| := by
          rw [Real.sinh_neg, abs_neg, abs_of_pos hs]
      _ = |Real.sinh (Real.pi * (ω : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I)).im| := by rw [him]
      _ ≤ ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) - (T : ℂ) * Complex.I))‖ :=
          abs_sinh_im_le_norm_sin _

/-- Uniform positive lower bound for `‖Φ(x ± i T)‖` on horizontal lines `Im z = ±T` (`T > 0`). -/
theorem norm_phiTrig_horiz_ge {T : ℝ} (hT : 0 < T) :
    ∃ δ > 0, ∀ x : ℝ,
      δ ≤ ‖phiTrig ((x : ℂ) + (T : ℂ) * Complex.I)‖ ∧
      δ ≤ ‖phiTrig ((x : ℂ) - (T : ℂ) * Complex.I)‖ := by
  obtain ⟨hω1, hω2, hω3, _⟩ := omega_pos
  set s1 : ℝ := Real.sinh (Real.pi * omega1 * T)
  set s2 : ℝ := Real.sinh (Real.pi * omega2 * T)
  set s3 : ℝ := Real.sinh (Real.pi * omega3 * T)
  have hs1 : 0 < s1 := sinh_pos_of_pos (by positivity)
  have hs2 : 0 < s2 := sinh_pos_of_pos (by positivity)
  have hs3 : 0 < s3 := sinh_pos_of_pos (by positivity)
  refine ⟨s1 * s2 * s3, by positivity, fun x ↦ ?_⟩
  have hb1 := sinh_le_norm_sin_horiz hω1 hT x
  have hb2 := sinh_le_norm_sin_horiz hω2 hT x
  have hb3 := sinh_le_norm_sin_horiz hω3 hT x
  refine ⟨?_, ?_⟩ <;>
  · rw [phiTrig, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by tauto) (by tauto) hs2.le (norm_nonneg _)) (by tauto)
      hs3.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma one_ninth_le_norm_sin_pi_mul_omega {ω x : ℝ} (hω : 1 ≤ ω)
    (hspec : ∀ k : ℤ, (k : ℝ) / ω ∈ spectrumS)
    (hdist : ∀ s ∈ spectrumS, (1 : ℝ) / 18 ≤ |x - s|) (y : ℝ) :
    (1 : ℝ) / 9 ≤ ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω
  set m : ℤ := round (ω * x)
  have hm_half : |ω * x - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (ω * x)
  have hm_dist : (1 : ℝ) / 18 ≤ |x - (m : ℝ) / ω| := hdist ((m : ℝ) / ω) (hspec m)
  have hm_lo : (1 : ℝ) / 18 ≤ |ω * x - (m : ℝ)| := by
    have hmul_eq : ω * |x - (m : ℝ) / ω| = |ω * x - (m : ℝ)| := by
      rw [← abs_of_pos hω_pos, ← abs_mul, abs_of_pos hω_pos]
      congr 1
      field_simp [hω_pos.ne']
    nlinarith
  have hsin_real : (1 : ℝ) / 9 ≤ |Real.sin (Real.pi * (ω * x))| := by
    have hj := two_mul_abs_sub_le_abs_sin_pi hm_half
    linarith
  have hre : (Real.pi * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = Real.pi * (ω * x) := by
    simp [mul_assoc]
  calc (1 : ℝ) / 9 ≤ |Real.sin (Real.pi * (ω * x))| := hsin_real
    _ = |Real.sin (Real.pi * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re| := by rw [hre]
    _ ≤ ‖Complex.sin (Real.pi * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ :=
        abs_sin_re_le_norm_sin _

private lemma one_div_729_le_norm_phiTrig_of_dist_spectrumS {x : ℝ}
    (hdist : ∀ s ∈ spectrumS, (1 : ℝ) / 18 ≤ |x - s|) (y : ℝ) :
    (1 : ℝ) / 729 ≤ ‖phiTrig ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨hω1, hω2, hω3, _⟩ := one_le_omega
  have h1 := one_ninth_le_norm_sin_pi_mul_omega hω1
    (fun k ↦ mem_spectrumS_iff.mpr (Or.inl ⟨k, rfl⟩)) hdist y
  have h2 := one_ninth_le_norm_sin_pi_mul_omega hω2
    (fun k ↦ mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩))) hdist y
  have h3 := one_ninth_le_norm_sin_pi_mul_omega hω3
    (fun k ↦ mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩))) hdist y
  rw [phiTrig, norm_mul, norm_mul]
  calc (1 : ℝ) / 729 = ((1 : ℝ) / 9 * ((1 : ℝ) / 9)) * ((1 : ℝ) / 9) := by norm_num
    _ ≤ (‖Complex.sin (Real.pi * (omega1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖Complex.sin (Real.pi * (omega2 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖) *
        ‖Complex.sin (Real.pi * (omega3 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ :=
      mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3 (by positivity)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pigeonhole choice of `M ∈ (n, n + 1)` separated from `S` by at least `1 / 18`, yielding the
uniform vertical lower bound `‖Φ(±M + i y)‖ ≥ 1 / 729` for all `y ∈ ℝ`. -/
theorem exists_good_contour_radius (n : ℕ) :
    ∃ M : ℝ, (n : ℝ) < M ∧ M < (n : ℝ) + 1 ∧
      (∀ s ∈ spectrumS, (1 : ℝ) / 18 ≤ |M - s| ∧ (1 : ℝ) / 18 ≤ |-M - s|) ∧
      ∀ y : ℝ,
        (1 : ℝ) / 729 ≤ ‖phiTrig ((M : ℂ) + (y : ℂ) * Complex.I)‖ ∧
        (1 : ℝ) / 729 ≤ ‖phiTrig ((-M : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let A : Set ℝ := spectrumS ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  obtain ⟨hA_fin, hA_card⟩ := spectrumS_inter_Icc_unit_ncard_le n
  let subI : Fin 9 → Set ℝ := fun k ↦
    Set.Ioo ((n : ℝ) + (k.1 : ℝ) / 9) ((n : ℝ) + ((k.1 : ℝ) + 1) / 9)
  have hex_empty : ∃ k : Fin 9, A ∩ subI k = ∅ := by
    by_contra! hall
    choose f hf using hall
    have hf_inj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hj_hi : f j < (n : ℝ) + ((j.1 : ℝ) + 1) / 9 := (hf j).2.2
        have hk_lo : (n : ℝ) + (k.1 : ℝ) / 9 < f k := (hf k).2.1
        have hjk_cast : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hjk]
      · have hk_hi : f k < (n : ℝ) + ((k.1 : ℝ) + 1) / 9 := (hf k).2.2
        have hj_lo : (n : ℝ) + (j.1 : ℝ) / 9 < f j := (hf j).2.1
        have hkj_cast : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hjk]
    have hrange_sub : Set.range f ⊆ A := by
      rintro _ ⟨k, rfl⟩
      exact (hf k).1
    have hcard_le := Set.ncard_le_ncard hrange_sub hA_fin
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_le
    change A.ncard ≤ 8 at hA_card
    omega
  obtain ⟨k, hk_empty⟩ := hex_empty
  let M : ℝ := (n : ℝ) + ((k.1 : ℝ) + 1 / 2) / 9
  have hk_le8 : (k.1 : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk_nonneg : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hM_gt : (n : ℝ) < M := by dsimp only [M]; linarith
  have hM_lt : M < (n : ℝ) + 1 := by dsimp only [M]; linarith
  have hdist_M {s : ℝ} (hs : s ∈ spectrumS) : (1 : ℝ) / 18 ≤ |M - s| := by
    have hs_not_sub : s ∉ subI k := by
      intro hs_in
      have hs_A : s ∈ A := ⟨hs, by linarith [hs_in.1], by linarith [hs_in.2]⟩
      have hmem_empty : s ∈ (∅ : Set ℝ) := hk_empty ▸ ⟨hs_A, hs_in⟩
      exact Set.notMem_empty s hmem_empty
    simp only [subI, Set.mem_Ioo, not_and_or, not_lt] at hs_not_sub
    rcases hs_not_sub with hlo | hhi
    · have hpos : (1 : ℝ) / 18 ≤ M - s := by dsimp only [M]; linarith
      exact hpos.trans (le_abs_self _)
    · have hneg : (1 : ℝ) / 18 ≤ s - M := by dsimp only [M]; linarith
      rw [abs_sub_comm]
      exact hneg.trans (le_abs_self _)
  have hdist_both : ∀ s ∈ spectrumS, (1 : ℝ) / 18 ≤ |M - s| ∧ (1 : ℝ) / 18 ≤ |-M - s| := by
    intro s hs
    refine ⟨hdist_M hs, ?_⟩
    have hns : -s ∈ spectrumS := by
      rw [← neg_spectrumS_eq]
      exact Set.mem_neg.mpr (by simpa using hs)
    have h1 := hdist_M hns
    calc (1 : ℝ) / 18 ≤ |M - -s| := h1
      _ = |-(-M - s)| := by ring_nf
      _ = |-M - s| := abs_neg _
  refine ⟨M, hM_gt, hM_lt, hdist_both, fun y ↦ ?_⟩
  refine ⟨one_div_729_le_norm_phiTrig_of_dist_spectrumS (fun s hs ↦ (hdist_both s hs).1) y, ?_⟩
  have hnegM : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I = -(M : ℂ) + (y : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← hnegM]
  exact one_div_729_le_norm_phiTrig_of_dist_spectrumS (fun s hs ↦ (hdist_both s hs).2) y

end Papers.arxiv_2608_09354
