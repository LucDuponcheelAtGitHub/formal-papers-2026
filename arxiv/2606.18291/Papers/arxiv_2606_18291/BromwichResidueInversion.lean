module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18291.GeneralizedLaplace
public import Papers.arxiv_2606_18291.MuScaledTransform
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Contour.JordanLemma
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Affine
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding

/-!
# Bromwich Inversion and Residue Inversion Formulas

Formalizes Sections 7–8 and Appendix A of Lopez, Carmenate, and Correa-Morris (`arXiv:2606.18291`):
Bromwich inversion for $CC_{T,\mu}^\alpha$, residue inversion for $\mathcal{L}_T^\alpha$ and
$CC_{T,\mu}^\alpha$, Jordan-lemma semicircle decay, and a concrete rational two-pole
verification (under standard Lean axioms).

## Source correspondence

Sections 7–8 and Appendix A:
* `\label{t:inverse_mu}`: `IsGenLaplaceKernel.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace`,
  `IsGenLaplaceKernel.tendsto_bromwichPV_muGenLaplace`.
* `\label{t:residue_generalized_transform}`: `tendsto_bromwichPV_genEigenfuncℂ_mul_residue`,
  `IsGenLaplaceKernel.genLaplace_residue_inversion`,
  `IsGenLaplaceKernel.genLaplace_residue_inversion_of_decay`.
* `\label{t:residue_mu_transform}`: `tendsto_bromwichPV_exp_muTimeScale_mul_residue`,
  `IsGenLaplaceKernel.muGenLaplace_residue_inversion`,
  `IsGenLaplaceKernel.muGenLaplace_residue_inversion_of_decay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Symmetric Bromwich Principal Value and Left-Closing Semicircle Contour -/

section BromwichContour

/-- Symmetric Bromwich principal-value integral along `Re(s) = a` truncated to `[-R, R]`. -/
noncomputable def bromwichPV (a R : ℝ) (G : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ y in (-R)..R, Complex.I * G ((a : ℂ) + (y : ℂ) * Complex.I)

/-- Definitional unfolding lemma for `bromwichPV`. -/
theorem bromwichPV_def (a R : ℝ) (G : ℂ → ℂ) : bromwichPV a R G =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-R)..R, Complex.I * G ((a : ℂ) + (y : ℂ) * Complex.I) := by rfl

/-- Pointwise evaluation formula for `bromwichPV`. -/
@[grind =] theorem bromwichPV_apply (a R : ℝ) (G : ℂ → ℂ) : bromwichPV a R G =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-R)..R, Complex.I * G ((a : ℂ) + (y : ℂ) * Complex.I) := by rfl

/-- Factoring `i` out of `bromwichPV` gives `(2π)⁻¹ ∫_{-R}^{R} G(a + iy) dy`. -/
theorem bromwichPV_eq (a R : ℝ) (G : ℂ → ℂ) : bromwichPV a R G =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, G ((a : ℂ) + (y : ℂ) * Complex.I) := by
  rw [bromwichPV_apply, intervalIntegral.integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

/-- Multiplying `bromwichPV a R G` by `2πi` recovers the vertical segment integral. -/
theorem two_pi_I_mul_bromwichPV (a R : ℝ) (G : ℂ → ℂ) :
    2 * (Real.pi : ℂ) * Complex.I * bromwichPV a R G =
      ∫ y in (-R)..R, Complex.I * G ((a : ℂ) + (y : ℂ) * Complex.I) := by
  rw [bromwichPV_apply, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- `bromwichPV` of the zero function vanishes. -/
@[simp] theorem bromwichPV_zero (a R : ℝ) : bromwichPV a R (fun _ ↦ 0) = 0 := by
  simp [bromwichPV_eq]

/-- Constant left scalar multiplication factors out of `bromwichPV`. -/
theorem bromwichPV_const_mul (a R : ℝ) (c : ℂ) (G : ℂ → ℂ) :
    bromwichPV a R (fun s ↦ c * G s) = c * bromwichPV a R G := by
  rw [bromwichPV_eq, bromwichPV_eq, intervalIntegral.integral_const_mul]; ring

/-- Congruence along the vertical line `Re(s) = a` for `bromwichPV`. -/
theorem bromwichPV_congr {a R : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h : ∀ y : ℝ, G₁ ((a : ℂ) + (y : ℂ) * Complex.I) = G₂ ((a : ℂ) + (y : ℂ) * Complex.I)) :
    bromwichPV a R G₁ = bromwichPV a R G₂ := by simp only [bromwichPV_eq, h]

/-- For vertically integrable `G` on `Re(s) = a`, `bromwichPV a R G → verticalLineIntegral a G`. -/
theorem tendsto_bromwichPV_verticalLineIntegral {a : ℝ} {G : ℂ → ℂ}
    (hG : Integrable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I))) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R G) atTop (𝓝 (verticalLineIntegral a G)) := by
  rw [verticalLineIntegral_def, one_div]
  have hint := MeasureTheory.intervalIntegral_tendsto_integral hG tendsto_neg_atTop_atBot tendsto_id
  exact (hint.const_mul (2 * (Real.pi : ℂ))⁻¹).congr fun R ↦ (bromwichPV_eq a R G).symm

/-- Left-closing Bromwich semicircle contour of radius `R` centered at `a`, on `[-R, R + π]`. -/
noncomputable def bromwichContour (a R u : ℝ) : ℂ :=
  (a : ℂ) + Complex.I * TauCeti.Contour.halfDiscBoundary R u

/-- Definitional unfolding lemma for `bromwichContour`. -/
theorem bromwichContour_def (a R : ℝ) : bromwichContour a R =
    fun u ↦ (a : ℂ) + Complex.I * TauCeti.Contour.halfDiscBoundary R u := by rfl

/-- Pointwise evaluation formula for `bromwichContour`. -/
@[grind =] theorem bromwichContour_apply (a R u : ℝ) : bromwichContour a R u =
    (a : ℂ) + Complex.I * TauCeti.Contour.halfDiscBoundary R u := by rfl

/-- On the vertical diameter branch `u ≤ R`, `bromwichContour a R u = a + u * i`. -/
theorem bromwichContour_of_le (a : ℝ) {R u : ℝ} (hu : u ≤ R) :
    bromwichContour a R u = (a : ℂ) + (u : ℂ) * Complex.I := by
  rw [bromwichContour_apply, TauCeti.Contour.halfDiscBoundary_of_le hu]; ring

/-- On the semicircular branch `R < u`, `bromwichContour` is `a + i * circleMap 0 R (u - R)`. -/
theorem bromwichContour_of_lt (a : ℝ) {R u : ℝ} (hu : R < u) :
    bromwichContour a R u = (a : ℂ) + Complex.I * circleMap 0 R (u - R) := by
  rw [bromwichContour_apply, TauCeti.Contour.halfDiscBoundary_of_lt hu]

/-- `bromwichContour a R` is continuous on `ℝ`. -/
theorem continuous_bromwichContour (a R : ℝ) : Continuous (bromwichContour a R) :=
  continuous_const.add (continuous_const.mul (TauCeti.Contour.continuous_halfDiscBoundary R))

/-- For `0 < R`, `bromwichContour a R` is piecewise `C¹` on `[-R, R + π]`. -/
theorem isPiecewiseC1On_bromwichContour (a : ℝ) {R : ℝ} (hR : 0 < R) :
    TauCeti.IsPiecewiseC1On (bromwichContour a R) (-R) (R + Real.pi) := by
  rw [bromwichContour_def]
  exact (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
    ((TauCeti.Contour.isPwC1ImmersionOn_halfDiscBoundary hR).isPiecewiseC1On.const_smul Complex.I)

/-- For `0 ≤ R`, `bromwichContour a R` is a closed contour on `[-R, R + π]`. -/
theorem bromwichContour_closed (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    bromwichContour a R (-R) = bromwichContour a R (R + Real.pi) := by
  rw [bromwichContour_apply, bromwichContour_apply,
    TauCeti.Contour.halfDiscBoundary_left hR, TauCeti.Contour.halfDiscBoundary_right]

/-- Every point on `bromwichContour a R` for `0 ≤ R` lies in `{z | z.re ≤ a}`. -/
theorem bromwichContour_mem_leftHalfPlane (a : ℝ) {R u : ℝ} (hR : 0 ≤ R)
    (hu : u ∈ uIcc (-R) (R + Real.pi)) : (bromwichContour a R u).re ≤ a := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
  have him := TauCeti.Contour.im_halfDiscBoundary_nonneg hR hu.2
  rw [bromwichContour_apply, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re]; linarith

/-- Every point on `bromwichContour a R` for `0 ≤ R` stays within distance `R` of `(a : ℂ)`. -/
theorem norm_bromwichContour_sub_le (a : ℝ) {R u : ℝ} (hR : 0 ≤ R)
    (hu : u ∈ uIcc (-R) (R + Real.pi)) : ‖bromwichContour a R u - (a : ℂ)‖ ≤ R := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
  rw [bromwichContour_apply, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  exact TauCeti.Contour.norm_halfDiscBoundary_le hR hu.1

private lemma bromwichContour_eq_affine (a R : ℝ) :
    bromwichContour a R = fun u ↦ Complex.I * TauCeti.Contour.halfDiscBoundary R u + (a : ℂ) :=
  funext fun u ↦ by rw [bromwichContour_apply, add_comm]

private lemma neg_I_mul_sub_im (a : ℝ) (s : ℂ) : (-Complex.I * (s - (a : ℂ))).im = a - s.re := by
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero, zero_mul, neg_one_mul, zero_add, Complex.sub_re, Complex.ofReal_re]; ring

/-- Points strictly inside the left half-disc avoid `bromwichContour a R`. -/
theorem bromwichContour_ne_of_re_lt_of_norm_lt {a R : ℝ} {s : ℂ} (hs_re : s.re < a)
    (hs_norm : ‖s - (a : ℂ)‖ < R) (u : ℝ) : bromwichContour a R u ≠ s := fun h ↦ by
  have h1 : TauCeti.Contour.halfDiscBoundary R u = -Complex.I * (s - (a : ℂ)) := by
    rw [← h, bromwichContour_apply, add_sub_cancel_left, ← mul_assoc, neg_mul,
      Complex.I_mul_I, neg_neg, one_mul]
  exact TauCeti.Contour.halfDiscBoundary_ne_of_im_pos_of_norm_lt
    (by rw [neg_I_mul_sub_im]; linarith)
    (by simpa [norm_mul, norm_neg, Complex.norm_I] using hs_norm) u h1

/-- Points strictly to the right of `Re(s) = a` avoid `bromwichContour a R`. -/
theorem bromwichContour_ne_of_lt_re {a R u : ℝ} (hR : 0 ≤ R) {s : ℂ} (hs_re : a < s.re)
    (hu : u ∈ uIcc (-R) (R + Real.pi)) : bromwichContour a R u ≠ s := fun h ↦ by
  have hle := bromwichContour_mem_leftHalfPlane a hR hu; rw [h] at hle; linarith

/-- Winding number of `bromwichContour a R` is `1` at points with `s.re < a` and `‖s - a‖ < R`. -/
theorem windingNumber_bromwichContour_eq_one {a R : ℝ} {s : ℂ} (hs_re : s.re < a)
    (hs_norm : ‖s - (a : ℂ)‖ < R) :
    TauCeti.Contour.windingNumber (bromwichContour a R) (-R) (R + Real.pi) s = 1 := by
  rw [bromwichContour_eq_affine, TauCeti.Contour.windingNumber_affine_preimage Complex.I_ne_zero]
  exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_one
    (by rw [inv_I, neg_I_mul_sub_im]; linarith)
    (by simpa [norm_mul, Complex.norm_I] using hs_norm)

/-- Winding number of `bromwichContour a R` is `0` for `a < s.re`. -/
theorem windingNumber_bromwichContour_eq_zero_of_lt_re {a R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs_re : a < s.re) :
    TauCeti.Contour.windingNumber (bromwichContour a R) (-R) (R + Real.pi) s = 0 := by
  rw [bromwichContour_eq_affine, TauCeti.Contour.windingNumber_affine_preimage Complex.I_ne_zero]
  exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_zero_of_im_neg hR
    (by rw [inv_I, neg_I_mul_sub_im]; linarith)

/-- Winding number of `bromwichContour a R` is `0` outside the closed disc `‖s - a‖ > R`. -/
theorem windingNumber_bromwichContour_eq_zero_of_lt_norm {a R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs_norm : R < ‖s - (a : ℂ)‖) :
    TauCeti.Contour.windingNumber (bromwichContour a R) (-R) (R + Real.pi) s = 0 := by
  rw [bromwichContour_eq_affine, TauCeti.Contour.windingNumber_affine_preimage Complex.I_ne_zero]
  exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hR
    (by simpa [norm_mul, Complex.norm_I] using hs_norm)

/-- Contour integral along the closing left semicircle of radius `R` centered at `a`. -/
noncomputable def bromwichArcIntegral (a R : ℝ) (G : ℂ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    deriv (fun θ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R θ) θ *
      G ((a : ℂ) + Complex.I * circleMap 0 R θ)

/-- Definitional unfolding lemma for `bromwichArcIntegral`. -/
theorem bromwichArcIntegral_def (a R : ℝ) (G : ℂ → ℂ) : bromwichArcIntegral a R G =
    ∫ θ in (0 : ℝ)..Real.pi,
      deriv (fun θ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R θ) θ *
        G ((a : ℂ) + Complex.I * circleMap 0 R θ) := by rfl

/-- Pointwise evaluation formula for `bromwichArcIntegral`. -/
@[grind =] theorem bromwichArcIntegral_apply (a R : ℝ) (G : ℂ → ℂ) : bromwichArcIntegral a R G =
    ∫ θ in (0 : ℝ)..Real.pi,
      deriv (fun θ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R θ) θ *
        G ((a : ℂ) + Complex.I * circleMap 0 R θ) := by rfl

private lemma hasDerivAt_arc_param (a R θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R φ)
      (Complex.I * deriv (circleMap 0 R) θ) θ := by
  rw [deriv_circleMap]
  simpa using ((hasDerivAt_circleMap 0 R θ).const_mul Complex.I).const_add (a : ℂ)

private lemma deriv_bromwichContour_of_lt_radius (a R : ℝ) {u : ℝ} (hu : u < R) :
    deriv (bromwichContour a R) u = Complex.I := by
  have hev : bromwichContour a R =ᶠ[𝓝 u] fun v : ℝ ↦ (a : ℂ) + (v : ℂ) * Complex.I := by
    filter_upwards [Iio_mem_nhds hu] with v hv; exact bromwichContour_of_le a hv.le
  have hd : HasDerivAt (fun v : ℝ ↦ (a : ℂ) + (v : ℂ) * Complex.I) Complex.I u := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).const_add (a : ℂ)
  rw [hev.deriv_eq, hd.deriv]

private lemma deriv_bromwichContour_of_gt_radius (a R : ℝ) {u : ℝ} (hu : R < u) :
    deriv (bromwichContour a R) u =
      deriv (fun θ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R θ) (u - R) := by
  have hev : bromwichContour a R =ᶠ[𝓝 u]
      (fun θ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R θ) ∘ (fun v : ℝ ↦ v - R) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv; exact bromwichContour_of_lt a hv
  have hcomp := (hasDerivAt_arc_param a R (u - R)).scomp u ((hasDerivAt_id u).sub_const R)
  rw [hev.deriv_eq]
  exact hcomp.deriv.trans (by rw [one_smul, (hasDerivAt_arc_param a R (u - R)).deriv])

/-- Decomposition of the Bromwich contour integral into vertical PV and left semicircular arc. -/
theorem integral_bromwichContour_eq_add {a R : ℝ} {G : ℂ → ℂ} (hR : 0 < R)
    (hG : ContinuousOn G (bromwichContour a R '' uIcc (-R) (R + Real.pi))) :
    ∫ u in (-R)..(R + Real.pi),
        deriv (bromwichContour a R) u • G (bromwichContour a R u) =
      2 * (Real.pi : ℂ) * Complex.I * bromwichPV a R G + bromwichArcIntegral a R G := by
  have hpi := Real.pi_pos
  have hint : IntervalIntegrable
      (fun u ↦ deriv (bromwichContour a R) u • G (bromwichContour a R u))
      volume (-R) (R + Real.pi) := by
    have hmul := (isPiecewiseC1On_bromwichContour a hR).intervalIntegrable_deriv.continuousOn_mul
      (hG.comp (continuous_bromwichContour a R).continuousOn fun _ hu ↦ mem_image_of_mem _ hu)
    rwa [show (fun u ↦ deriv (bromwichContour a R) u • G (bromwichContour a R u)) =
      fun u ↦ G (bromwichContour a R u) * deriv (bromwichContour a R) u from
      funext fun _ ↦ by simp [smul_eq_mul, mul_comm] ]
  have hsub₁ : uIcc (-R) R ⊆ uIcc (-R) (R + Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : uIcc R (R + Real.pi) ⊆ uIcc (-R) (R + Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub₁) (hint.mono_set hsub₂)]
  have hvert : ∫ u in (-R)..R, deriv (bromwichContour a R) u • G (bromwichContour a R u) =
      2 * (Real.pi : ℂ) * Complex.I * bromwichPV a R G := by
    rw [two_pi_I_mul_bromwichPV]
    have hne : ∀ᵐ u ∂volume, u ≠ R := by rw [ae_iff]; simp [measure_singleton]
    refine intervalIntegral.integral_congr_ae' ?_ ?_
    · filter_upwards [hne] with u hu_ne hu
      have hlt : u < R := lt_of_le_of_ne hu.2 hu_ne
      rw [smul_eq_mul, deriv_bromwichContour_of_lt_radius a R hlt, bromwichContour_of_le a hlt.le]
    · filter_upwards with u hu; exact absurd (hu.1.trans_le hu.2) (by linarith)
  have harc : ∫ u in R..(R + Real.pi),
        deriv (bromwichContour a R) u • G (bromwichContour a R u) = bromwichArcIntegral a R G := by
    refine Eq.trans (intervalIntegral.integral_congr_ae' (Eventually.of_forall fun u hu ↦ by
        rw [smul_eq_mul, deriv_bromwichContour_of_gt_radius a R hu.1,
          bromwichContour_of_lt a hu.1])
      (Eventually.of_forall fun u hu ↦ absurd (hu.1.trans_le hu.2) (by linarith))) ?_
    simpa [bromwichArcIntegral_apply] using intervalIntegral.integral_comp_sub_right
      (fun θ ↦ deriv (fun φ : ℝ ↦ (a : ℂ) + Complex.I * circleMap 0 R φ) θ *
        G ((a : ℂ) + Complex.I * circleMap 0 R θ)) R (a := R) (b := R + Real.pi)
  rw [hvert, harc]

/-- **Jordan's lemma on the left-closing Bromwich semicircle**: for `r > 0` and uniform
left-semicircle decay `‖F (a + i R e^{iθ})‖ ≤ M R → 0`, `bromwichArcIntegral` tends to `0`. -/
theorem tendsto_bromwichArcIntegral_zero_of_decay {a r : ℝ} {F : ℂ → ℂ} {M : ℝ → ℝ}
    (hr : 0 < r) (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R) (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichArcIntegral a R (fun s ↦ Complex.exp (s * (r : ℂ)) * F s))
      atTop (𝓝 0) := by
  have hj := (TauCeti.Contour.tendsto_integral_semicircle_exp_mul_nhds_zero
    (f := fun w : ℂ ↦ F ((a : ℂ) + Complex.I * w)) (a := r) (l := atTop) (M := M)
    hr (eventually_ge_atTop (0 : ℝ)) hM hM0).const_mul
    (Complex.I * Complex.exp ((a : ℂ) * (r : ℂ)))
  rw [mul_zero] at hj; refine hj.congr' (Eventually.of_forall fun R ↦ ?_)
  dsimp only; rw [bromwichArcIntegral_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [(hasDerivAt_arc_param a R θ).deriv, smul_eq_mul,
    show (((a : ℂ) + Complex.I * circleMap 0 R θ) * (r : ℂ)) =
      (a : ℂ) * (r : ℂ) + Complex.I * (r : ℂ) * circleMap 0 R θ by ring, Complex.exp_add]
  ring

end BromwichContour

/-! ### 2. General Left-Closing Bromwich Residue Theorem -/

section GeneralResidueTheorem

/-- Any open half-plane `{z : ℂ | z.re < b}` is open in `ℂ`. -/
theorem isOpen_halfPlane_re_lt (b : ℝ) : IsOpen {z : ℂ | z.re < b} :=
  isOpen_lt Complex.continuous_re continuous_const

/-- Any open half-plane `{z : ℂ | z.re < b}` is convex over `ℝ`. -/
theorem convex_halfPlane_re_lt (b : ℝ) : Convex ℝ {z : ℂ | z.re < b} := by
  intro x hx y hy u v hu hv huv
  have hx' : x.re < b := hx; have hy' : y.re < b := hy
  change (u • x + v • y).re < b
  simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [show v = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy'
  · have hb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
    linarith [mul_pos hu_pos (sub_pos.mpr hx'), mul_nonneg hv (sub_pos.mpr hy').le]

/-- Finite-radius Bromwich contour residue identity for `G` holomorphic on `Ω \ S` and
meromorphic on `S ∩ Ω`, with `Ω` open star-convex containing `{Re ≤ a}` and `∀ s ∈ S, s.re ≠ a`. -/
theorem bromwichContour_residue_eq {Ω : Set ℂ} {x : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) {a R : ℝ} (hR : 0 < R) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS_re : ∀ s ∈ S, s.re ≠ a) (hS_norm : ∀ s ∈ S, s.re < a → ‖s - (a : ℂ)‖ < R)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Ω \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt G s) :
    bromwichPV a R G = (∑ s ∈ S with s.re < a, TauCeti.Contour.residue G s) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * bromwichArcIntegral a R G := by
  have hγΩ : ∀ u ∈ uIcc (-R) (R + Real.pi), bromwichContour a R u ∈ Ω := fun u hu ↦
    hΩ (bromwichContour_mem_leftHalfPlane a hR.le hu)
  have hoff : ∀ u ∈ uIcc (-R) (R + Real.pi), bromwichContour a R u ∉ (S : Set ℂ) := fun u hu hs ↦
    (lt_or_gt_of_ne (hS_re _ hs)).elim
      (fun hlt ↦ bromwichContour_ne_of_re_lt_of_norm_lt hlt (hS_norm _ hs hlt) u rfl)
      (fun hgt ↦ bromwichContour_ne_of_lt_re hR.le hgt hu rfl)
  have hres := TauCeti.Contour.classicalResidueTheorem_starConvex hstar hopen hG hmero
    (isPiecewiseC1On_bromwichContour a hR) hγΩ (bromwichContour_closed a hR.le) hoff
  rw [integral_bromwichContour_eq_add hR (hG.continuousOn.mono
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hγΩ u hu, hoff u hu⟩))] at hres
  have hsum : (∑ s ∈ S, TauCeti.Contour.windingNumber (bromwichContour a R) (-R) (R + Real.pi) s *
        TauCeti.Contour.residue G s) = ∑ s ∈ S with s.re < a, TauCeti.Contour.residue G s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    by_cases hlt : s.re < a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        windingNumber_bromwichContour_eq_one hlt (hS_norm s hs hlt), one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, windingNumber_bromwichContour_eq_zero_of_lt_re
        hR (lt_of_le_of_ne (not_lt.mp hlt) (hS_re s hs).symm), zero_mul]
  rw [hsum] at hres
  have hdiv := congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hres
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul] at hdiv
  exact eq_sub_of_add_eq hdiv

/-- Finite-radius Bromwich contour residue identity when all poles of `S` lie in `{Re < a}` and
within radius `R` of `a`. -/
theorem bromwichContour_residue_eq_of_re_lt {Ω : Set ℂ} {x : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) {a R : ℝ} (hR : 0 < R) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a) (hS_norm : ∀ s ∈ S, ‖s - (a : ℂ)‖ < R)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Ω \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt G s) :
    bromwichPV a R G = (∑ s ∈ S, TauCeti.Contour.residue G s) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * bromwichArcIntegral a R G := by
  simpa only [Finset.filter_true_of_mem fun s hs ↦ hS s hs] using bromwichContour_residue_eq
    hstar hopen hR hΩ (fun s hs ↦ (hS s hs).ne) (fun s hs _ ↦ hS_norm s hs) hG hmero

private lemma exists_radius_gt_norm_sub (a : ℝ) (S : Finset ℂ) :
    ∃ R₀ > 0, ∀ s ∈ S, ‖s - (a : ℂ)‖ < R₀ :=
  ⟨((S.sup fun s ↦ ‖s - (a : ℂ)‖₊ : NNReal) : ℝ) + 1, by positivity, fun s hs ↦ by
    have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun s : ℂ ↦ ‖s - (a : ℂ)‖₊) hs)
    change ‖s - (a : ℂ)‖ ≤ ((S.sup fun s ↦ ‖s - (a : ℂ)‖₊ : NNReal) : ℝ) at h
    linarith⟩

/-- General Bromwich residue limit theorem when the closing-arc integral vanishes as `R → ∞`. -/
theorem tendsto_bromwichPV_residue {Ω : Set ℂ} {x : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) {a : ℝ} (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS_re : ∀ s ∈ S, s.re ≠ a) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Ω \ (S : Set ℂ))) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt G s)
    (harc : Tendsto (fun R : ℝ ↦ bromwichArcIntegral a R G) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R G) atTop
      (𝓝 (∑ s ∈ S with s.re < a, TauCeti.Contour.residue G s)) := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_radius_gt_norm_sub a S
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds.sub (harc.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).congr' (by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      exact (bromwichContour_residue_eq hstar hopen (hR₀_pos.trans_le hR) hΩ hS_re
        (fun s hs _ ↦ (hR₀ s hs).trans_le hR) hG hmero).symm)

/-- Bromwich residue limit theorem when all poles in `S` satisfy `s.re < a`. -/
theorem tendsto_bromwichPV_residue_of_re_lt {Ω : Set ℂ} {x : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) {a : ℝ} (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Ω \ (S : Set ℂ))) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt G s)
    (harc : Tendsto (fun R : ℝ ↦ bromwichArcIntegral a R G) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R G) atTop (𝓝 (∑ s ∈ S, TauCeti.Contour.residue G s)) := by
  simpa only [Finset.filter_true_of_mem fun s hs ↦ hS s hs] using
    tendsto_bromwichPV_residue hstar hopen hΩ (fun s hs ↦ (hS s hs).ne) hG hmero harc

private lemma differentiableOn_cexp_mul {Ω : Set ℂ} {S : Set ℂ} (r : ℝ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Ω \ S)) :
    DifferentiableOn ℂ (fun s ↦ Complex.exp (s * (r : ℂ)) * F s) (Ω \ S) :=
  ((differentiable_id.mul_const (r : ℂ)).cexp.differentiableOn).mul hF

private lemma meromorphicAt_cexp_mul {r : ℝ} {F : ℂ → ℂ} {s : ℂ} (hF : MeromorphicAt F s) :
    MeromorphicAt (fun s ↦ Complex.exp (s * (r : ℂ)) * F s) s :=
  ((analyticAt_id.mul analyticAt_const).cexp.meromorphicAt).mul hF

/-- Jordan-lemma residue limit theorem for `s ↦ exp (s * r) * F s` (`r > 0`) under uniform
left-semicircle decay `‖F (a + i R e^{iθ})‖ ≤ M R → 0`. -/
theorem tendsto_bromwichPV_exp_mul_residue_of_decay {Ω : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a r : ℝ} (hr : 0 < r)
    (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s) {M : ℝ → ℝ}
    (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R) (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ Complex.exp (s * (r : ℂ)) * F s)) atTop
      (𝓝 (∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ Complex.exp (s * (r : ℂ)) * F s) s)) :=
  tendsto_bromwichPV_residue_of_re_lt hstar hopen hΩ hS (differentiableOn_cexp_mul r hF)
    (fun s hs hsΩ ↦ meromorphicAt_cexp_mul (hmero s hs hsΩ))
    (tendsto_bromwichArcIntegral_zero_of_decay hr hM hM0)

end GeneralResidueTheorem

/-! ### 3. Inverse Theorem for $CC_{T,\mu}^\alpha$ -/

section InverseMuTheorem

variable {T : ℝ → ℝ → ℝ} {α μ : ℝ}

/-- Monotonicity in `Re(s)` of `HasMuGenLaplace`: convergence at `s₀` implies convergence at `s`
with `s₀.re ≤ s.re`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_of_re_le (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {f : ℝ → ℝ} {s₀ s : ℂ} (hf : HasMuGenLaplace T α μ f s₀) (hs : s₀.re ≤ s.re) :
    HasMuGenLaplace T α μ f s := by
  rw [hasMuGenLaplace_iff] at hf ⊢
  have hcont : ContinuousOn (fun t ↦ Complex.exp (-(s - s₀) * (muTimeScale T α μ t : ℂ)))
      (Ioi 0) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((hK.continuousOn_muTimeScale hμ).mono Ioi_subset_Ici_self))).cexp
  refine MeasureTheory.Integrable.mono hf
    (((hcont.aestronglyMeasurable measurableSet_Ioi).mul hf.aestronglyMeasurable).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        simp only [Pi.mul_apply, muEigenfuncℂ_apply]
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hy_nn := hK.muTimeScale_nonneg hμ (mem_Ioi.mp ht).le
  simp only [norm_mul, muEigenfuncℂ_apply, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
    Complex.norm_real, Real.norm_eq_abs, norm_inv]
  gcongr

/-- Schwarz conjugate symmetry of `muGenLaplace` for real-valued `f`. -/
theorem muGenLaplace_conj {f : ℝ → ℝ} {s : ℂ} :
    muGenLaplace T α μ f (star s) = star (muGenLaplace T α μ f s) := by
  change muGenLaplace T α μ f (starRingEnd ℂ s) = starRingEnd ℂ (muGenLaplace T α μ f s)
  rw [muGenLaplace_apply, muGenLaplace_apply, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal, muEigenfuncℂ_apply,
    muEigenfuncℂ_apply, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]

/-- Congruence of `HasHalfPlaneDecay σ₀ m` for functions agreeing on `{z | σ₀ < z.re}`. -/
theorem hasHalfPlaneDecay_congr {σ₀ : ℝ} {m : ℕ} {F₁ F₂ : ℂ → ℂ}
    (hF₁ : HasHalfPlaneDecay σ₀ m F₁) (heq : ∀ z : ℂ, σ₀ < z.re → F₁ z = F₂ z) :
    HasHalfPlaneDecay σ₀ m F₂ := by
  refine ⟨hF₁.differentiableOn.congr fun z hz ↦ (heq z hz).symm, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF₁.bound hσ₁
  exact ⟨C, hC, fun z hz ↦ (heq z (hσ₁.trans_le hz)).symm ▸ hb z hz⟩

private lemma im_bromwichHalfPlane_inv_mu_muGenLaplace_eq_zero {σ₀ a : ℝ} {f : ℝ → ℝ}
    (ha : σ₀ < a) (r : ℝ) :
    (bromwichHalfPlane a (fun z ↦ (μ : ℂ)⁻¹ * muGenLaplace T α μ f z) r).im = 0 := by
  refine im_bromwichHalfPlane_eq_zero_of_conj ha (fun z _ ↦ ?_) r
  change (μ : ℂ)⁻¹ * muGenLaplace T α μ f (star z) =
    starRingEnd ℂ ((μ : ℂ)⁻¹ * muGenLaplace T α μ f z)
  rw [map_mul, Complex.conj_inv, Complex.conj_ofReal]
  exact congrArg ((μ : ℂ)⁻¹ * ·) muGenLaplace_conj

/-- **Inverse Theorem (`\label{t:inverse_mu}`, vertical line integral form)**: for `f`
continuous on `[0, ∞)` with `HasHalfPlaneDecay σ₀ 0 (CC_{T,\mu}^\alpha[f])`, `HasMuGenLaplace`
at `σ₁ > σ₀`, and `σ₀ < a`,
`f(t) = μ⁻¹ * verticalLineIntegral a (fun s ↦ exp(s y_μ(t)) CC_{T,\mu}^\alpha[f](s))`. -/
theorem IsGenLaplaceKernel.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace
    {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f (Ici 0)) (hF : HasHalfPlaneDecay σ₀ 0 (muGenLaplace T α μ f))
    (hσ₁ : σ₀ < σ₁) (hf_int : HasMuGenLaplace T α μ f (σ₁ : ℂ)) (ha : σ₀ < a)
    {t : ℝ} (ht : 0 ≤ t) :
    (f t : ℂ) = (μ : ℂ)⁻¹ * verticalLineIntegral a
      (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * muGenLaplace T α μ f s) := by
  have hreal := hK.eqOn_bromwichHalfPlaneReal_comp_muTimeScale hμ hf_cont hF ha hσ₁ hf_int
    (fun _ _ ↦ rfl) (mem_Ici.mpr ht)
  have hc : ((f t : ℝ) : ℂ) = bromwichHalfPlane a
      (fun z ↦ (μ : ℂ)⁻¹ * muGenLaplace T α μ f z) (muTimeScale T α μ t) := by
    apply Complex.ext
    · simpa [bromwichHalfPlaneReal_def] using hreal
    · simpa using im_bromwichHalfPlane_inv_mu_muGenLaplace_eq_zero ha (muTimeScale T α μ t)
  rwa [bromwichHalfPlane_const_mul, bromwichHalfPlane_def] at hc

/-- **Inverse Theorem (`\label{t:inverse_mu}`, Bromwich PV limit form)**:
`(μ : ℂ)⁻¹ * bromwichPV a R (fun s ↦ exp (s * y_μ(t)) * CC_{T,\mu}^\alpha[f](s, μ)) → f(t)` for
`t ≥ 0`. -/
theorem IsGenLaplaceKernel.tendsto_bromwichPV_muGenLaplace
    {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f (Ici 0)) (hF : HasHalfPlaneDecay σ₀ 0 (muGenLaplace T α μ f))
    (hσ₁ : σ₀ < σ₁) (hf_int : HasMuGenLaplace T α μ f (σ₁ : ℂ)) (ha : σ₀ < a)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
      (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * muGenLaplace T α μ f s))
      atTop (𝓝 (f t : ℂ)) := by
  rw [hK.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace hμ hf_cont hF hσ₁ hf_int ha ht]
  have hint : Integrable (fun y : ℝ ↦
      Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (muTimeScale T α μ t : ℂ)) *
        muGenLaplace T α μ f ((a : ℂ) + (y : ℂ) * Complex.I)) :=
    hF.verticalIntegrable_cexp_mul ha (muTimeScale T α μ t)
  exact (tendsto_bromwichPV_verticalLineIntegral hint).const_mul (μ : ℂ)⁻¹

/-- Bromwich vertical line inversion for `genLaplace` (`μ = 1` specialization). -/
theorem IsGenLaplaceKernel.eq_verticalLineIntegral_genLaplace
    {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hf_cont : ContinuousOn f (Ici 0))
    (hF : HasHalfPlaneDecay σ₀ 0 (genLaplace T α f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasGenLaplace T α f (σ₁ : ℂ)) (ha : σ₀ < a) {t : ℝ} (ht : 0 ≤ t) :
    (f t : ℂ) = verticalLineIntegral a (fun s ↦ genEigenfuncℂ T α s t * genLaplace T α f s) := by
  have hinv := hK.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace one_pos hf_cont
    (hasHalfPlaneDecay_congr hF fun z _ ↦ (muGenLaplace_one T α f z).symm) hσ₁
    ((hasMuGenLaplace_one_iff T α f _).mpr hf_int) ha ht
  simpa only [Complex.ofReal_one, inv_one, one_mul, muTimeScale_one, muGenLaplace_one,
    genEigenfuncℂ_apply] using hinv

/-- Bromwich PV limit inversion for `genLaplace` (`μ = 1` specialization). -/
theorem IsGenLaplaceKernel.tendsto_bromwichPV_genLaplace
    {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hf_cont : ContinuousOn f (Ici 0))
    (hF : HasHalfPlaneDecay σ₀ 0 (genLaplace T α f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasGenLaplace T α f (σ₁ : ℂ)) (ha : σ₀ < a) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * genLaplace T α f s))
      atTop (𝓝 (f t : ℂ)) := by
  rw [hK.eq_verticalLineIntegral_genLaplace hf_cont hF hσ₁ hf_int ha ht]
  have hint : Integrable (fun y : ℝ ↦
      Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (genTimeScale T α t : ℂ)) *
        genLaplace T α f ((a : ℂ) + (y : ℂ) * Complex.I)) :=
    hF.verticalIntegrable_cexp_mul ha (genTimeScale T α t)
  simpa only [genEigenfuncℂ_apply] using tendsto_bromwichPV_verticalLineIntegral hint

end InverseMuTheorem

/-! ### 4. Residue Theorem for $\mathcal{L}_T^\alpha$ -/

section ResidueGenLaplace

variable {T : ℝ → ℝ → ℝ} {α : ℝ}

/-- Finite-radius Bromwich contour residue identity for `s ↦ genEigenfuncℂ T α s t * F s`. -/
theorem bromwichContour_genEigenfuncℂ_mul_residue_eq {Ω : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a R : ℝ} (hR : 0 < R)
    (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a)
    (hS_norm : ∀ s ∈ S, ‖s - (a : ℂ)‖ < R) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s) (t : ℝ) :
    bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s) =
      (∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ genEigenfuncℂ T α s t * F s) s) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          bromwichArcIntegral a R (fun s ↦ genEigenfuncℂ T α s t * F s) := by
  simp only [genEigenfuncℂ_apply]
  exact bromwichContour_residue_eq_of_re_lt hstar hopen hR hΩ hS hS_norm
    (differentiableOn_cexp_mul (genTimeScale T α t) hF)
    (fun s hs hsΩ ↦ meromorphicAt_cexp_mul (hmero s hs hsΩ))

/-- Residue limit theorem for `genEigenfuncℂ T α · t * F` under vanishing closing-arc integral. -/
theorem tendsto_bromwichPV_genEigenfuncℂ_mul_residue {Ω : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a : ℝ} (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s) (t : ℝ)
    (harc : Tendsto (fun R : ℝ ↦ bromwichArcIntegral a R (fun s ↦ genEigenfuncℂ T α s t * F s))
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s)) atTop
      (𝓝 (∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ genEigenfuncℂ T α s t * F s) s)) := by
  simp only [genEigenfuncℂ_apply] at harc ⊢
  exact tendsto_bromwichPV_residue_of_re_lt hstar hopen hΩ hS
    (differentiableOn_cexp_mul (genTimeScale T α t) hF)
    (fun s hs hsΩ ↦ meromorphicAt_cexp_mul (hmero s hs hsΩ)) harc

/-- Jordan-lemma residue limit theorem for `genEigenfuncℂ T α · t * F` (`0 < t`) under uniform
semicircle decay `‖F (a + i R e^{iθ})‖ ≤ M R → 0`. -/
theorem tendsto_bromwichPV_genEigenfuncℂ_mul_residue_of_decay {Ω : Set ℂ} {x : ℂ}
    (hK : IsGenLaplaceKernel T α) (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a t : ℝ}
    (ht : 0 < t) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {M : ℝ → ℝ} (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R) (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s)) atTop
      (𝓝 (∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ genEigenfuncℂ T α s t * F s) s)) := by
  simpa only [genEigenfuncℂ_apply] using tendsto_bromwichPV_exp_mul_residue_of_decay
    hstar hopen (hK.genTimeScale_pos ht) hΩ hS hF hmero hM hM0

/-- **Residue Inversion Theorem for $\mathcal{L}_T^\alpha$**: for `F` agreeing with
`genLaplace T α f` on `{Re > σ₀}`, meromorphic on `Ω ⊇ {Re ≤ a}` with poles `S ⊆ {Re < a}`,
and vanishing closing-arc integral,
`f(t) = lim bromwichPV a R (E_α(s,t) F(s)) = ∑ Res(E_α(·,t) F, s)`. -/
theorem IsGenLaplaceKernel.genLaplace_residue_inversion
    {Ω : Set ℂ} {x : ℂ} {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ} {S : Finset ℂ}
    (hK : IsGenLaplaceKernel T α) (hf_cont : ContinuousOn f (Ici 0))
    (hdecay : HasHalfPlaneDecay σ₀ 0 (genLaplace T α f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasGenLaplace T α f (σ₁ : ℂ)) (ha : σ₀ < a)
    (hext : ∀ z : ℂ, σ₀ < z.re → F z = genLaplace T α f z) (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) (hS : ∀ s ∈ S, s.re < a)
    (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {t : ℝ} (ht : 0 ≤ t) (harc : Tendsto (fun R : ℝ ↦
      bromwichArcIntegral a R (fun s ↦ genEigenfuncℂ T α s t * F s)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s)) atTop
        (𝓝 (f t : ℂ)) ∧
      (f t : ℂ) = ∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ genEigenfuncℂ T α s t * F s) s := by
  have hlim_pv : Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s))
      atTop (𝓝 (f t : ℂ)) :=
    (hK.tendsto_bromwichPV_genLaplace hf_cont hdecay hσ₁ hf_int ha ht).congr
      fun R ↦ bromwichPV_congr fun y ↦ by rw [hext _ (by simpa using ha)]
  exact ⟨hlim_pv, tendsto_nhds_unique hlim_pv
    (tendsto_bromwichPV_genEigenfuncℂ_mul_residue hstar hopen hΩ hS hF hmero t harc)⟩

/-- **Residue Inversion Theorem for $\mathcal{L}_T^\alpha$ via Jordan's lemma (`0 < t`)**:
automatic closing-arc vanishing from uniform left-semicircle decay `M R → 0`. -/
theorem IsGenLaplaceKernel.genLaplace_residue_inversion_of_decay
    {Ω : Set ℂ} {x : ℂ} {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ} {S : Finset ℂ}
    (hK : IsGenLaplaceKernel T α) (hf_cont : ContinuousOn f (Ici 0))
    (hdecay : HasHalfPlaneDecay σ₀ 0 (genLaplace T α f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasGenLaplace T α f (σ₁ : ℂ)) (ha : σ₀ < a)
    (hext : ∀ z : ℂ, σ₀ < z.re → F z = genLaplace T α f z) (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) (hS : ∀ s ∈ S, s.re < a)
    (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {M : ℝ → ℝ} (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R)
    (hM0 : Tendsto M atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ bromwichPV a R (fun s ↦ genEigenfuncℂ T α s t * F s)) atTop
        (𝓝 (f t : ℂ)) ∧
      (f t : ℂ) = ∑ s ∈ S, TauCeti.Contour.residue (fun s ↦ genEigenfuncℂ T α s t * F s) s :=
  hK.genLaplace_residue_inversion hf_cont hdecay hσ₁ hf_int ha hext hstar hopen hΩ hS hF hmero
    ht.le (by simpa only [genEigenfuncℂ_apply] using
      tendsto_bromwichArcIntegral_zero_of_decay (hK.genTimeScale_pos ht) hM hM0)

end ResidueGenLaplace

/-! ### 5. Residue Inversion Formula for $CC_{T,\mu}^\alpha$ -/

section ResidueMuLaplace

variable {T : ℝ → ℝ → ℝ} {α μ : ℝ}

/-- Finite-radius Bromwich contour residue identity for `s ↦ exp (s * y_μ(t)) * F s`. -/
theorem bromwichContour_exp_muTimeScale_mul_residue_eq {Ω : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a R : ℝ} (hR : 0 < R)
    (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a)
    (hS_norm : ∀ s ∈ S, ‖s - (a : ℂ)‖ < R) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s) (t : ℝ) :
    bromwichPV a R (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) =
      (∑ s ∈ S, TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) s) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          bromwichArcIntegral a R (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) :=
  bromwichContour_residue_eq_of_re_lt hstar hopen hR hΩ hS hS_norm
    (differentiableOn_cexp_mul (muTimeScale T α μ t) hF)
    (fun s hs hsΩ ↦ meromorphicAt_cexp_mul (hmero s hs hsΩ))

/-- Residue limit theorem for `μ⁻¹ * bromwichPV a R (fun s ↦ exp (s * y_μ(t)) * F s)` under
vanishing closing-arc integral. -/
theorem tendsto_bromwichPV_exp_muTimeScale_mul_residue {Ω : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) {a : ℝ} (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω)
    {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S))
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s) (t : ℝ) (harc : Tendsto (fun R : ℝ ↦
      bromwichArcIntegral a R (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s))
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s)) atTop
      (𝓝 ((μ : ℂ)⁻¹ * ∑ s ∈ S, TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) s)) :=
  (tendsto_bromwichPV_residue_of_re_lt hstar hopen hΩ hS
    (differentiableOn_cexp_mul (muTimeScale T α μ t) hF)
    (fun s hs hsΩ ↦ meromorphicAt_cexp_mul (hmero s hs hsΩ)) harc).const_mul (μ : ℂ)⁻¹

/-- Jordan-lemma residue limit theorem for `μ⁻¹ * bromwichPV a R (fun s ↦ exp (s * y_μ(t)) * F s)`
with `0 < t` under uniform left-semicircle decay `‖F (a + i R e^{iθ})‖ ≤ M R → 0`. -/
theorem tendsto_bromwichPV_exp_muTimeScale_mul_residue_of_decay {Ω : Set ℂ} {x : ℂ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω)
    {a t : ℝ} (ht : 0 < t) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) {S : Finset ℂ} (hS : ∀ s ∈ S, s.re < a)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {M : ℝ → ℝ} (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R) (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s)) atTop
      (𝓝 ((μ : ℂ)⁻¹ * ∑ s ∈ S, TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) s)) :=
  (tendsto_bromwichPV_exp_mul_residue_of_decay
    hstar hopen (hK.muTimeScale_pos hμ ht) hΩ hS hF hmero hM hM0).const_mul (μ : ℂ)⁻¹

/-- **Residue Inversion Theorem for $CC_{T,\mu}^\alpha$**: for `F` agreeing with
`CC_{T,\mu}^\alpha[f]` on `{Re > σ₀}`, meromorphic on `Ω ⊇ {Re ≤ a}` with poles `S ⊆ {Re < a}`,
and vanishing closing-arc integral,
`f(t) = μ⁻¹ lim bromwichPV a R (e^{s y_μ(t)} F(s)) = μ⁻¹ ∑ Res`. -/
theorem IsGenLaplaceKernel.muGenLaplace_residue_inversion
    {Ω : Set ℂ} {x : ℂ} {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ} {S : Finset ℂ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hdecay : HasHalfPlaneDecay σ₀ 0 (muGenLaplace T α μ f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasMuGenLaplace T α μ f (σ₁ : ℂ)) (ha : σ₀ < a)
    (hext : ∀ z : ℂ, σ₀ < z.re → F z = muGenLaplace T α μ f z) (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) (hS : ∀ s ∈ S, s.re < a)
    (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {t : ℝ} (ht : 0 ≤ t) (harc : Tendsto (fun R : ℝ ↦
      bromwichArcIntegral a R (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s))
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s)) atTop (𝓝 (f t : ℂ)) ∧
      (f t : ℂ) = (μ : ℂ)⁻¹ * ∑ s ∈ S, TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) s := by
  have hlim_pv : Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
      (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s)) atTop (𝓝 (f t : ℂ)) :=
    ((hK.tendsto_bromwichPV_muGenLaplace hμ hf_cont hdecay hσ₁ hf_int ha ht).congr fun R ↦
      congrArg ((μ : ℂ)⁻¹ * ·)
        (bromwichPV_congr fun y ↦ by rw [hext _ (by simpa using ha)]))
  exact ⟨hlim_pv, tendsto_nhds_unique hlim_pv
    (tendsto_bromwichPV_exp_muTimeScale_mul_residue hstar hopen hΩ hS hF hmero t harc)⟩

/-- **Residue Inversion Theorem for $CC_{T,\mu}^\alpha$ via Jordan's lemma (`0 < t`)**:
automatic closing-arc vanishing from uniform left-semicircle decay `M R → 0`. -/
theorem IsGenLaplaceKernel.muGenLaplace_residue_inversion_of_decay
    {Ω : Set ℂ} {x : ℂ} {σ₀ σ₁ a : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ} {S : Finset ℂ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hdecay : HasHalfPlaneDecay σ₀ 0 (muGenLaplace T α μ f)) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasMuGenLaplace T α μ f (σ₁ : ℂ)) (ha : σ₀ < a)
    (hext : ∀ z : ℂ, σ₀ < z.re → F z = muGenLaplace T α μ f z) (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hΩ : {z : ℂ | z.re ≤ a} ⊆ Ω) (hS : ∀ s ∈ S, s.re < a)
    (hF : DifferentiableOn ℂ F (Ω \ S)) (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt F s)
    {M : ℝ → ℝ} (hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ M R)
    (hM0 : Tendsto M atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s)) atTop (𝓝 (f t : ℂ)) ∧
      (f t : ℂ) = (μ : ℂ)⁻¹ * ∑ s ∈ S, TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * F s) s :=
  hK.muGenLaplace_residue_inversion hμ hf_cont hdecay hσ₁ hf_int ha hext hstar hopen hΩ hS hF hmero
    ht.le (tendsto_bromwichArcIntegral_zero_of_decay (hK.muTimeScale_pos hμ ht) hM hM0)

end ResidueMuLaplace

/-! ### 6. Concrete Rational Residue Verification -/

section ConcreteRationalExample

variable {T : ℝ → ℝ → ℝ} {α μ : ℝ}

private lemma add_ofReal_ne_zero {c : ℝ} {z : ℂ} (h : -c < z.re) : z + (c : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith

private lemma norm_sub_le_norm_add_const (z : ℂ) (c : ℝ) : ‖z‖ - |c| ≤ ‖z + (c : ℂ)‖ := by
  have h := norm_sub_le (z + (c : ℂ)) (c : ℂ)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h; linarith

/-- For `f(t) = E_α(-μ, t/μ) - E_α(-2μ, t/μ)`, `CC_{T,\mu}^\alpha[f](s, μ)` exists and equals
`μ / ((s + 1) * (s + 2))` for every `s` with `-1 < Re(s)`. -/
theorem hasMuGenLaplace_and_eq_rationalTwoPole (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {s : ℂ} (hs : (-1 : ℝ) < s.re) :
    HasMuGenLaplace T α μ (fun t ↦ muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t) s ∧
      muGenLaplace T α μ (fun t ↦ muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t) s =
        (μ : ℂ) / ((s + 1) * (s + 2)) := by
  have h1 := hK.hasMuGenLaplace_muEigenfunc hμ (c := -1) hs
  have h2 := hK.hasMuGenLaplace_muEigenfunc hμ (c := -2) (by linarith)
  have hfun : (fun t ↦ muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t) =
      fun t ↦ 1 * muEigenfunc T α μ (-1) t + (-1) * muEigenfunc T α μ (-2) t := by ext t; ring
  refine ⟨by rw [hfun]; exact hasMuGenLaplace_linear_comb hμ.ne' h1 h2, ?_⟩
  rw [hfun, muGenLaplace_linear_comb hμ.ne' h1 h2, hK.muGenLaplace_muEigenfunc hμ hs,
    hK.muGenLaplace_muEigenfunc hμ (by linarith)]
  have hs1 : s + 1 ≠ 0 := add_ofReal_ne_zero (c := 1) (by simpa using hs)
  have hs2 : s + 2 ≠ 0 := add_ofReal_ne_zero (c := 2) (by simpa using by linarith)
  push_cast; field_simp [hs1, hs2]; ring

private lemma one_add_norm_le_mul_norm_add_const {c : ℝ} (hc : 0 ≤ c) {σ₁ : ℝ}
    (hσ : 0 < σ₁ + c) {z : ℂ} (hz : σ₁ ≤ z.re) :
    1 + ‖z‖ ≤ ((1 + c) * (σ₁ + c)⁻¹ + 1) * ‖z + (c : ℂ)‖ := by
  have h1 : 1 ≤ (σ₁ + c)⁻¹ * ‖z + (c : ℂ)‖ := by
    rw [← inv_mul_cancel₀ hσ.ne']
    exact mul_le_mul_of_nonneg_left
      (le_trans (by simpa using add_le_add_right hz c) (Complex.re_le_norm _)) (inv_pos.mpr hσ).le
  have htri := norm_sub_le_norm_add_const z c
  rw [abs_of_nonneg hc] at htri
  calc 1 + ‖z‖ ≤ (1 + c) * 1 + ‖z + (c : ℂ)‖ := by linarith
    _ ≤ (1 + c) * ((σ₁ + c)⁻¹ * ‖z + (c : ℂ)‖) + ‖z + (c : ℂ)‖ := by gcongr
    _ = ((1 + c) * (σ₁ + c)⁻¹ + 1) * ‖z + (c : ℂ)‖ := by ring

private lemma differentiableAt_rationalTwoPole {z : ℂ} (h1 : z + 1 ≠ 0) (h2 : z + 2 ≠ 0) :
    DifferentiableAt ℂ (fun s : ℂ ↦ (μ : ℂ) / ((s + 1) * (s + 2))) z :=
  (differentiableAt_const _).div
    ((differentiableAt_id.add_const _).mul (differentiableAt_id.add_const _)) (mul_ne_zero h1 h2)

/-- The rational transform `s ↦ μ / ((s + 1) * (s + 2))` satisfies `HasHalfPlaneDecay (-1/2) 0`. -/
theorem hasHalfPlaneDecay_rationalTwoPole (μ : ℝ) :
    HasHalfPlaneDecay (-(1 / 2 : ℝ)) 0 (fun s : ℂ ↦ (μ : ℂ) / ((s + 1) * (s + 2))) := by
  refine ⟨fun z hz ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hzre : -(1 / 2 : ℝ) < z.re := hz
    exact (differentiableAt_rationalTwoPole
      (add_ofReal_ne_zero (c := 1) (by simpa using by linarith))
      (add_ofReal_ne_zero (c := 2) (by simpa using by linarith))).differentiableWithinAt
  · have hσ1 : 0 < σ₁ + 1 := by linarith
    have hσ2 : 0 < σ₁ + 2 := by linarith
    let K₁ : ℝ := 2 * (σ₁ + 1)⁻¹ + 1; let K₂ : ℝ := 3 * (σ₁ + 2)⁻¹ + 1
    have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
    refine ⟨|μ| * K₁ * K₂, by positivity, fun z hz ↦ ?_⟩
    have hb1 : 1 + ‖z‖ ≤ K₁ * ‖z + 1‖ := by
      convert one_add_norm_le_mul_norm_add_const zero_le_one hσ1 hz using 2; norm_num [K₁]
    have hb2 : 1 + ‖z‖ ≤ K₂ * ‖z + 2‖ := by
      convert one_add_norm_le_mul_norm_add_const (by norm_num) hσ2 hz using 2; norm_num [K₂]
    have hpos (c : ℝ) (hc : 0 < σ₁ + c) : 0 < ‖z + (c : ℂ)‖ :=
      lt_of_lt_of_le hc (le_trans (by simpa using add_le_add_right hz c) (Complex.re_le_norm _))
    have hden_pos : 0 < ‖(z + 1) * (z + 2)‖ := by
      rw [norm_mul]; exact mul_pos (by simpa using hpos 1 hσ1) (by simpa using hpos 2 hσ2)
    have hprod : (1 + ‖z‖) ^ 2 ≤ K₁ * K₂ * ‖(z + 1) * (z + 2)‖ := by
      rw [norm_mul]; nlinarith [mul_le_mul hb1 hb2 (by positivity) (by positivity)]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ hden_pos (by positivity)]
    simp only [Nat.zero_add]; linarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg μ)]

private lemma residue_exp_mul_div_linear_mul (μ : ℝ) (r c d : ℂ) (hcd : c ≠ d) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s - c) * (s - d)))) c =
      (μ : ℂ) * Complex.exp (c * r) / (c - d) := by
  let g : ℂ → ℂ := fun s ↦ Complex.exp (s * r) * ((μ : ℂ) / (s - d))
  have hg : AnalyticAt ℂ g c := ((analyticAt_id.mul analyticAt_const).cexp).mul
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hcd))
  rw [show (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s - c) * (s - d)))) =
      fun s ↦ g s / (s - c) ^ (0 + 1) from by
        ext s; simp only [g, div_eq_mul_inv, mul_inv, mul_assoc]; ring,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, g]; ring

/-- Residue of `s ↦ exp (s * r) * (μ / ((s + 1) * (s + 2)))` at the simple pole `s = -1`. -/
theorem residue_exp_mul_rationalTwoPole_neg_one (μ : ℝ) (r : ℂ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s + 1) * (s + 2)))) (-1) =
      (μ : ℂ) * Complex.exp (-r) := by
  rw [show (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s + 1) * (s + 2)))) =
      fun s ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s - (-1)) * (s - (-2)))) from by
        ext s; simp only [sub_neg_eq_add],
    residue_exp_mul_div_linear_mul μ r (-1) (-2) (by norm_num),
    show (-1 : ℂ) - (-2 : ℂ) = 1 by norm_num, div_one, neg_one_mul]

/-- Residue of `s ↦ exp (s * r) * (μ / ((s + 1) * (s + 2)))` at the simple pole `s = -2`. -/
theorem residue_exp_mul_rationalTwoPole_neg_two (μ : ℝ) (r : ℂ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s + 1) * (s + 2)))) (-2) =
      -((μ : ℂ) * Complex.exp (-2 * r)) := by
  rw [show (fun s : ℂ ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s + 1) * (s + 2)))) =
      fun s ↦ Complex.exp (s * r) * ((μ : ℂ) / ((s - (-2)) * (s - (-1)))) from by
        ext s; simp only [sub_neg_eq_add, mul_comm],
    residue_exp_mul_div_linear_mul μ r (-2) (-1) (by norm_num),
    show (-2 : ℂ) - (-1 : ℂ) = -1 by norm_num, div_neg, div_one]

/-- Exact residue sum over `{-1, -2}` for `exp(s * y_μ(t)) * (μ / ((s + 1) * (s + 2)))`. -/
theorem sum_residue_exp_muTimeScale_rationalTwoPole (T : ℝ → ℝ → ℝ) (α μ t : ℝ) :
    ∑ k ∈ ({(-1 : ℂ), (-2 : ℂ)} : Finset ℂ),
        TauCeti.Contour.residue (fun s : ℂ ↦
          Complex.exp (s * (muTimeScale T α μ t : ℂ)) * ((μ : ℂ) / ((s + 1) * (s + 2)))) k =
      (μ : ℂ) * ((muEigenfunc T α μ (-1) t : ℂ) - (muEigenfunc T α μ (-2) t : ℂ)) := by
  rw [Finset.sum_insert (by norm_num : (-1 : ℂ) ∉ ({(-2 : ℂ)} : Finset ℂ)), Finset.sum_singleton,
    residue_exp_mul_rationalTwoPole_neg_one, residue_exp_mul_rationalTwoPole_neg_two,
    ← muEigenfuncℂ_ofReal, ← muEigenfuncℂ_ofReal, muEigenfuncℂ_apply, muEigenfuncℂ_apply]
  push_cast; ring_nf

/-- End-to-end concrete verification of `\label{t:residue_mu_transform}` and Jordan-lemma arc
decay on `f(t) = muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t` and
`F(s) = μ / ((s + 1)(s + 2))`. -/
theorem tendsto_bromwichPV_rationalTwoPole (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {a t : ℝ} (ha : -(1 / 2 : ℝ) < a) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ (μ : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) * ((μ : ℂ) / ((s + 1) * (s + 2)))))
      atTop (𝓝 ((muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t : ℝ) : ℂ)) ∧
      ((muEigenfunc T α μ (-1) t - muEigenfunc T α μ (-2) t : ℝ) : ℂ) =
        (μ : ℂ)⁻¹ * ∑ k ∈ ({(-1 : ℂ), (-2 : ℂ)} : Finset ℂ), TauCeti.Contour.residue
          (fun s : ℂ ↦ Complex.exp (s * (muTimeScale T α μ t : ℂ)) *
            ((μ : ℂ) / ((s + 1) * (s + 2)))) k := by
  let f : ℝ → ℝ := fun u ↦ muEigenfunc T α μ (-1) u - muEigenfunc T α μ (-2) u
  let F : ℂ → ℂ := fun s ↦ (μ : ℂ) / ((s + 1) * (s + 2))
  let S : Finset ℂ := {(-1 : ℂ), (-2 : ℂ)}
  have hf_cont : ContinuousOn f (Ici 0) := by
    have hc (c : ℝ) : ContinuousOn (muEigenfunc T α μ c) (Ici 0) := by
      rw [muEigenfunc_def]; exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hK.continuousOn_muTimeScale hμ))
    exact (hc (-1)).sub (hc (-2))
  have hext : ∀ z : ℂ, -(1 / 2 : ℝ) < z.re → F z = muGenLaplace T α μ f z := fun z hz ↦
    ((hasMuGenLaplace_and_eq_rationalTwoPole hK hμ (by linarith)).2).symm
  have hS : ∀ s ∈ S, s.re < a := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num <;> linarith
  have hF_diff : DifferentiableOn ℂ F (univ \ (S : Set ℂ)) := fun z hz ↦
    (differentiableAt_rationalTwoPole (fun h ↦ hz.2 (by simp [S, eq_neg_of_add_eq_zero_left h]))
      (fun h ↦ hz.2 (by simp [S, eq_neg_of_add_eq_zero_left h]))).differentiableWithinAt
  have hF_mero : ∀ s ∈ S, s ∈ (univ : Set ℂ) → MeromorphicAt F s := fun s _ _ ↦
    (analyticAt_const.meromorphicAt).div (((analyticAt_id.add analyticAt_const).mul
      (analyticAt_id.add analyticAt_const)).meromorphicAt)
  have hM : ∀ᶠ R in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖F ((a : ℂ) + Complex.I * circleMap 0 R θ)‖ ≤ (4 * μ) / R ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 * (|a| + 2) + 1)] with R hR θ _
    set z : ℂ := (a : ℂ) + Complex.I * circleMap 0 R θ
    have hRpos : 0 < R := by linarith [abs_nonneg a]
    have htri : R ≤ ‖z‖ + |a| := by
      simpa [z, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_I, norm_circleMap_zero, abs_of_pos hRpos] using norm_sub_le z (a : ℂ)
    have hzc (c : ℝ) (hc : |c| ≤ 2) : R / 2 ≤ ‖z + (c : ℂ)‖ := by
      have h := norm_sub_le_norm_add_const z c; linarith
    have hz1 : R / 2 ≤ ‖z + 1‖ := by simpa using hzc 1 (by norm_num)
    have hz2 : R / 2 ≤ ‖z + 2‖ := by simpa using hzc 2 (by norm_num)
    have hden : R ^ 2 / 4 ≤ ‖(z + 1) * (z + 2)‖ := by rw [norm_mul]; nlinarith
    dsimp [F]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le,
      div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hden hμ.le]
  have hM0 : Tendsto (fun R : ℝ ↦ (4 * μ) / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul (4 * μ)
  have hres := hK.muGenLaplace_residue_inversion_of_decay hμ hf_cont
    (hasHalfPlaneDecay_congr (hasHalfPlaneDecay_rationalTwoPole μ) hext)
    (by linarith : -(1 / 2 : ℝ) < a + 1)
    (hasMuGenLaplace_and_eq_rationalTwoPole hK hμ (by simp; linarith)).1 ha hext
    (convex_univ.starConvex (mem_univ (0 : ℂ))) isOpen_univ (subset_univ _) hS hF_diff hF_mero
    hM hM0 ht
  refine ⟨hres.1, ?_⟩
  rw [sum_residue_exp_muTimeScale_rationalTwoPole]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hμ.ne']

end ConcreteRationalExample

end Papers.arxiv_2606_18291
