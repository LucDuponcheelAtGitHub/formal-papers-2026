module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.LaplaceInversion
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.SemicircularResidue
import TauCeti.Analysis.Contour.JordanLemma
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Non-Hydrodynamic Residues, Lower-Half-Plane Vanishing, and Shifted-Strip Remainder

Lower-half-plane Cauchy integral vanishing for $(x - \mathrm{i} Y)^{-1} e^{-\mathrm{i} a x}$,
simple-pole meromorphicity and residue formulas for $W_j^+$ and $Q_j^+$ at the non-hydrodynamic
root $\hat{\zeta}_\beta = -\mathrm{i} y_\beta$, and the
shifted-strip integrable remainder $Q_2^{\mathrm{rem}}$ along $\mathrm{Im}\,\zeta = -Y$ for
`arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.tendsto_integral_sub_I_mul_exp_neg_I_zero`:
  $\lim_{S\to\infty} \int_{-S}^S (x - \mathrm{i} Y)^{-1} e^{-\mathrm{i} a x}\,dx = 0$ for
  $Y, a > 0$.
* `Papers.arxiv_2601_15259.meromorphicAt_bgkW1BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.meromorphicAt_bgkW2BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.residue_bgkW1BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.residue_bgkW2BranchPos_nonhydro_root_eq`,
  `Papers.arxiv_2601_15259.residue_bgkW2BranchPos_nonhydro_root`:
  simple-pole residues of $W_j^+(\beta, \cdot)$ at $\hat{\zeta}_\beta$.
* `Papers.arxiv_2601_15259.meromorphicAt_bgkQ1BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.meromorphicAt_bgkQ2BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.residue_bgkQ1BranchPos_nonhydro_root`,
  `Papers.arxiv_2601_15259.residue_bgkQ2BranchPos_nonhydro_root_eq`,
  `Papers.arxiv_2601_15259.residue_bgkQ2BranchPos_nonhydro_root`:
  simple-pole residues of $Q_j^+(r, \tau, t, \cdot)$ at $\hat{\zeta}_{\tau r}$.
* `Papers.arxiv_2601_15259.bgkQ2StripRemainder`,
  `Papers.arxiv_2601_15259.norm_bgkQ1BranchPos_shifted_eq`,
  `Papers.arxiv_2601_15259.norm_bgkQ2StripRemainder_eq`,
  `Papers.arxiv_2601_15259.exp_shifted_strip_factor`:
  shifted-strip integrable remainder for $Q_2^+$ and exponential factorization helpers.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 5.2
  (`\label{ResWp}`, lines 614--625).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

/-! ### 1. Lower-Half-Plane Cauchy Vanishing for $(x - \mathrm{i} Y)^{-1} e^{-\mathrm{i} a x}$ -/

private lemma exp_pi_div_two_mul_I_nhr :
    Complex.exp (((Real.pi : ℂ) / 2) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp

/-- Lower-half-plane Cauchy integral vanishing:
$\lim_{S \to \infty} \int_{-S}^{S} (x - \mathrm{i} Y)^{-1} e^{-\mathrm{i} a x}\,dx = 0$
for all $Y > 0$ and $a > 0$. -/
theorem tendsto_integral_sub_I_mul_exp_neg_I_zero {Y a : ℝ} (hY : 0 < Y) (ha : 0 < a) :
    Tendsto (fun S : ℝ ↦ ∫ x in (-S)..S,
      ((x : ℂ) - Complex.I * (Y : ℂ))⁻¹ * Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))
      atTop (𝓝 0) := by
  let f : ℂ → ℂ := fun z ↦
    (z - Complex.I * (Y : ℂ))⁻¹ * Complex.exp (-Complex.I * (a : ℂ) * z)
  let g : ℂ → ℂ := fun w ↦ f (Complex.I * w)
  let U : Set ℂ := {w : ℂ | w.re < Y}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hg_diff : DifferentiableOn ℂ g U := fun w hw ↦ by
    have hw_ne : Complex.I * w - Complex.I * (Y : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_add, Complex.ofReal_re, Complex.ofReal_im, mul_zero] at him
      exact absurd him (ne_of_lt (sub_neg.mpr hw))
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.I * z - Complex.I * (Y : ℂ))⁻¹) w :=
      ((differentiableAt_id.const_mul Complex.I).sub_const _).inv hw_ne
    have h2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.exp (-Complex.I * (a : ℂ) * (Complex.I * z))) w :=
      ((differentiableAt_id.const_mul Complex.I).const_mul (-Complex.I * (a : ℂ))).cexp
    exact (h1.mul h2).differentiableWithinAt
  have h_cauchy : ∀ R : ℝ, 0 < R →
      TauCeti.Contour.verticalSegmentIntegral 0 R g +
        TauCeti.Contour.leftSemicircleIntegral 0 R g = 0 := fun R hR ↦ by
    have hsub : TauCeti.Contour.closedLeftHalfDisc 0 R ⊆ U := fun w hw ↦ by
      rw [TauCeti.Contour.mem_closedLeftHalfDisc] at hw; exact lt_of_le_of_lt hw.1 hY
    exact TauCeti.Contour.leftSemicircular_contour_integral_eq_zero hR hU hsub hg_diff
  have harc : Tendsto (fun R : ℝ ↦ TauCeti.Contour.leftSemicircleIntegral 0 R g)
      atTop (𝓝 0) := by
    have hjor := TauCeti.Contour.tendsto_integral_semicircle_exp_mul_nhds_zero
      (f := fun z : ℂ ↦ (-z - Complex.I * (Y : ℂ))⁻¹) (l := atTop)
      (M := fun R : ℝ ↦ (R - Y)⁻¹) ha (eventually_ge_atTop (0 : ℝ)) ?_ ?_
    · have harc_i : Tendsto (fun R : ℝ ↦ Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (a : ℂ) * circleMap 0 R θ) *
            deriv (circleMap 0 R) θ) • (-circleMap 0 R θ - Complex.I * (Y : ℂ))⁻¹)
          atTop (𝓝 0) := by
        simpa using hjor.const_mul Complex.I
      refine harc_i.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
      rw [TauCeti.Contour.leftSemicircleIntegral_apply, Complex.ofReal_zero,
        ← intervalIntegral.integral_const_mul]
      have hshift := intervalIntegral.integral_comp_add_right
        (f := fun θ : ℝ ↦ g (0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (a := 0) (b := Real.pi) (Real.pi / 2)
      rw [zero_add, show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      have hexp_pi : Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * Complex.exp ((α : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div,
          Complex.ofReal_ofNat, exp_pi_div_two_mul_I_nhr]; ring
      have hc : (0 : ℂ) + (R : ℂ) * Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * circleMap 0 R α := by
        rw [hexp_pi]; simp [circleMap]; ring
      have hd : (R : ℂ) * Complex.I * Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * deriv (circleMap 0 R) α := by
        rw [hexp_pi, deriv_circleMap]; simp [circleMap]; ring
      have hii : Complex.I * (Complex.I * circleMap 0 R α) = -circleMap 0 R α := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      have hexp_neg : -Complex.I * (a : ℂ) * (-circleMap 0 R α) =
          Complex.I * (a : ℂ) * circleMap 0 R α := by ring
      simp only [g, f, hc, hd, hii, hexp_neg, smul_eq_mul]; ring
    · filter_upwards [eventually_gt_atTop Y] with R hR θ _
      have hR0 : 0 < R := hY.trans hR
      have hnorm_c : ‖-circleMap 0 R θ‖ = R := by
        rw [norm_neg, norm_circleMap_zero, abs_of_pos hR0]
      have hden_ge : R - Y ≤ ‖-circleMap 0 R θ - Complex.I * (Y : ℂ)‖ := by
        have htri := norm_sub_norm_le (-circleMap 0 R θ) (Complex.I * (Y : ℂ))
        have hIY : ‖Complex.I * (Y : ℂ)‖ = Y := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
        rw [hnorm_c, hIY] at htri; exact htri
      rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hR) hden_ge
    · simpa [Function.comp_def, sub_eq_add_neg] using
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -Y)))
  have hseg : Tendsto (fun R : ℝ ↦ TauCeti.Contour.verticalSegmentIntegral 0 R g)
      atTop (𝓝 0) := by
    have h0 := harc.neg; rw [neg_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (eq_neg_of_add_eq_zero_left (h_cauchy R hR)).symm
  have hdiv : Tendsto (fun R : ℝ ↦
      Complex.I⁻¹ * TauCeti.Contour.verticalSegmentIntegral 0 R g) atTop (𝓝 0) := by
    simpa using hseg.const_mul Complex.I⁻¹
  refine hdiv.congr fun S ↦ ?_
  rw [TauCeti.Contour.verticalSegmentIntegral_apply, Complex.ofReal_zero,
    ← intervalIntegral.integral_const_mul]
  have heq : (∫ t in (-S)..S, Complex.I⁻¹ * (g ((0 : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) =
      ∫ t in (-S)..S, f (-(t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hii : Complex.I * ((0 : ℂ) + (t : ℂ) * Complex.I) = -(t : ℂ) := by
      rw [zero_add, mul_comm (t : ℂ), ← mul_assoc, Complex.I_mul_I]; ring
    dsimp only [g]; rw [hii]; field_simp [Complex.I_ne_zero]
  rw [heq]
  have hneg := intervalIntegral.integral_comp_neg (a := -S) (b := S) (fun x : ℝ ↦ f (x : ℂ))
  simpa [neg_neg, Complex.ofReal_neg, f] using hneg

/-! ### 2. Simple-Pole Residues at $\hat{\zeta}_\beta = -\mathrm{i} y_\beta$ -/

private lemma hasDerivAt_bgkW_denom {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun ζ : ℂ ↦ Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ)
      ((1 + β * zetaImagCoord β : ℝ) : ℂ) (plasmaDispersionRoot β) :=
  hasDerivAt_sub_plasmaDispersionBranchPos_root hβ

private lemma tendsto_sub_div_bgkW_denom {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦
      (ζ - plasmaDispersionRoot β) / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ))
      (𝓝[≠] (plasmaDispersionRoot β)) (𝓝 (((1 + β * zetaImagCoord β : ℝ) : ℂ)⁻¹)) := by
  let g : ℂ → ℂ := fun ζ ↦ Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ
  have hg0 : g (plasmaDispersionRoot β) = 0 := by
    dsimp only [g]; rw [plasmaDispersionBranchPos_plasmaDispersionRoot hβ, sub_self]
  have hslope : Tendsto (fun ζ : ℂ ↦ (g ζ - g (plasmaDispersionRoot β)) /
      (ζ - plasmaDispersionRoot β)) (𝓝[≠] (plasmaDispersionRoot β))
      (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_bgkW_denom hβ)).congr fun ζ ↦ by
      simp [slope_def_field, g]
  have hinv := hslope.inv₀ (Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne')
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ _
  rw [hg0, sub_zero, inv_div]

private lemma differentiableOn_punctured_bgkW_denom {β : ℝ} (hβ : 0 < β) :
    ∃ r > 0, ∀ ζ ∈ Metric.ball (plasmaDispersionRoot β) r \ {plasmaDispersionRoot β},
      Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 := by
  obtain ⟨δ, hδ, huniq⟩ :=
    exists_strip_unique_root_plasmaDispersionBranchPos hβ (inv_pos.mpr hβ).le
  have hlt_inv : (plasmaDispersionRoot β).im < β⁻¹ := plasmaDispersionRoot_im_lt_inv hβ
  let r : ℝ := min (δ / 2) ((β⁻¹ - (plasmaDispersionRoot β).im) / 2)
  have hr : 0 < r := lt_min (half_pos hδ.1) (half_pos (sub_pos.mpr hlt_inv))
  refine ⟨r, hr, fun ζ ⟨hball, hne⟩ h0 ↦ hne ?_⟩
  have him_diff : |ζ.im - (plasmaDispersionRoot β).im| < r :=
    (Complex.abs_im_le_norm (ζ - plasmaDispersionRoot β)).trans_lt (mem_ball_iff_norm.mp hball)
  have him_low : -(zetaImagCoord β + δ) ≤ ζ.im := by
    have := (abs_lt.mp him_diff).1
    have h1 : r ≤ δ / 2 := min_le_left _ _
    rw [plasmaDispersionRoot_im] at this; linarith [hδ.1]
  have him_high : ζ.im ≤ β⁻¹ := by
    have := (abs_lt.mp him_diff).2
    have h2 : r ≤ (β⁻¹ - (plasmaDispersionRoot β).im) / 2 := min_le_right _ _
    linarith
  exact huniq ζ him_low him_high (sub_eq_zero.mp h0).symm

private lemma tendsto_sub_mul_bgkW1 {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot β) * bgkW1BranchPos β ζ)
      (𝓝[≠] (plasmaDispersionRoot β)) (𝓝 1) := by
  have hnum : Tendsto (fun ζ : ℂ ↦ ζ * plasmaDispersionBranchPos ζ + 1)
      (𝓝[≠] (plasmaDispersionRoot β))
      (𝓝 ((plasmaDispersionRoot β) * (Complex.I * (β : ℂ)) + 1)) := by
    have hc : ContinuousAt (fun ζ : ℂ ↦ ζ * plasmaDispersionBranchPos ζ + 1)
        (plasmaDispersionRoot β) :=
      (continuousAt_id.mul differentiable_plasmaDispersionBranchPos.continuous.continuousAt).add
        continuousAt_const
    have h0 : Tendsto (fun ζ : ℂ ↦ ζ * plasmaDispersionBranchPos ζ + 1)
        (𝓝[≠] (plasmaDispersionRoot β))
        (𝓝 ((plasmaDispersionRoot β) * plasmaDispersionBranchPos (plasmaDispersionRoot β) + 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [plasmaDispersionBranchPos_plasmaDispersionRoot hβ] at h0
  have hprod := hnum.mul (tendsto_sub_div_bgkW_denom hβ)
  have hval : ((plasmaDispersionRoot β) * (Complex.I * (β : ℂ)) + 1) *
      ((1 + β * zetaImagCoord β : ℝ) : ℂ)⁻¹ = 1 := by
    rw [plasmaDispersionRoot_def]
    have hid : -(zetaImagCoord β : ℂ) * Complex.I * (Complex.I * (β : ℂ)) + 1 =
        ((1 + β * zetaImagCoord β : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hid, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne')]
  rw [hval] at hprod
  exact hprod.congr fun ζ ↦ by rw [bgkW1BranchPos_apply]; ring

private lemma tendsto_sub_mul_bgkW2 {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℂ ↦ (ζ - plasmaDispersionRoot β) * bgkW2BranchPos β ζ)
      (𝓝[≠] (plasmaDispersionRoot β))
      (𝓝 (Complex.I * (β : ℂ) / ((1 + β * zetaImagCoord β : ℝ) : ℂ))) := by
  have hnum : Tendsto plasmaDispersionBranchPos (𝓝[≠] (plasmaDispersionRoot β))
      (𝓝 (Complex.I * (β : ℂ))) := by
    have h0 : Tendsto plasmaDispersionBranchPos (𝓝[≠] (plasmaDispersionRoot β))
        (𝓝 (plasmaDispersionBranchPos (plasmaDispersionRoot β))) :=
      differentiable_plasmaDispersionBranchPos.continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [plasmaDispersionBranchPos_plasmaDispersionRoot hβ] at h0
  refine (hnum.mul (tendsto_sub_div_bgkW_denom hβ)).congr fun ζ ↦ ?_
  rw [bgkW2BranchPos_apply]; ring

/-- Meromorphicity of $W_1^+(\beta, \cdot)$ at the non-hydrodynamic root $\hat{\zeta}_\beta$. -/
theorem meromorphicAt_bgkW1BranchPos_nonhydro_root {β : ℝ} (hβ : 0 < β) :
    MeromorphicAt (bgkW1BranchPos β) (plasmaDispersionRoot β) := by
  obtain ⟨r, hr, hne⟩ := differentiableOn_punctured_bgkW_denom hβ
  have hd : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot β), DifferentiableAt ℂ (bgkW1BranchPos β) ζ := by
    filter_upwards [mem_nhdsWithin_iff.mpr ⟨r, hr, fun _ hz ↦ hz⟩] with ζ hζ
    rw [bgkW1BranchPos_def]
    refine ((differentiableAt_id.mul (differentiable_plasmaDispersionBranchPos ζ)).add
      (differentiableAt_const 1)).div
      ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) (hne ζ hζ)
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd (tendsto_sub_mul_bgkW1 hβ)

/-- Meromorphicity of $W_2^+(\beta, \cdot)$ at the non-hydrodynamic root $\hat{\zeta}_\beta$. -/
theorem meromorphicAt_bgkW2BranchPos_nonhydro_root {β : ℝ} (hβ : 0 < β) :
    MeromorphicAt (bgkW2BranchPos β) (plasmaDispersionRoot β) := by
  obtain ⟨r, hr, hne⟩ := differentiableOn_punctured_bgkW_denom hβ
  have hd : ∀ᶠ ζ in 𝓝[≠] (plasmaDispersionRoot β), DifferentiableAt ℂ (bgkW2BranchPos β) ζ := by
    filter_upwards [mem_nhdsWithin_iff.mpr ⟨r, hr, fun _ hz ↦ hz⟩] with ζ hζ
    rw [bgkW2BranchPos_def]
    refine (differentiable_plasmaDispersionBranchPos ζ).div
      ((differentiableAt_const _).sub (differentiable_plasmaDispersionBranchPos ζ)) (hne ζ hζ)
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd (tendsto_sub_mul_bgkW2 hβ)

/-- Simple-pole residue: $\mathrm{Res}(W_1^+(\beta, \cdot), \hat{\zeta}_\beta) =
1$ for $\beta > 0$. -/
theorem residue_bgkW1BranchPos_nonhydro_root {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW1BranchPos β) (plasmaDispersionRoot β) = 1 :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_bgkW1BranchPos_nonhydro_root hβ) (tendsto_sub_mul_bgkW1 hβ)

/-- Simplified residue $\mathrm{Res}(W_2^+(\beta, \cdot), \hat{\zeta}_\beta) =
\frac{\mathrm{i}\beta}{1 + \beta y_\beta}$ for $\beta > 0$. -/
theorem residue_bgkW2BranchPos_nonhydro_root_eq {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW2BranchPos β) (plasmaDispersionRoot β) =
      Complex.I * (β : ℂ) / ((1 + β * zetaImagCoord β : ℝ) : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_bgkW2BranchPos_nonhydro_root hβ) (tendsto_sub_mul_bgkW2 hβ)

/-- Simple-pole residue: $\mathrm{Res}(W_2^+(\beta, \cdot), \hat{\zeta}_\beta) =
-\frac{\mathrm{i}\beta}{(Z^+)'(\hat{\zeta}_\beta)}$ for $\beta > 0$. -/
theorem residue_bgkW2BranchPos_nonhydro_root {β : ℝ} (hβ : 0 < β) :
    TauCeti.Contour.residue (bgkW2BranchPos β) (plasmaDispersionRoot β) =
      -Complex.I * (β : ℂ) / deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) := by
  rw [residue_bgkW2BranchPos_nonhydro_root_eq hβ,
    deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ,
    show -Complex.I * (β : ℂ) = -(Complex.I * (β : ℂ)) by ring, neg_div_neg_eq]

private lemma bgkQ_exp_at_root (r : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Complex.exp (-(((τ * r : ℝ) : ℂ) * plasmaDispersionRoot (τ * r) * Complex.I + 1) *
        (t : ℂ) / (τ : ℂ)) =
      (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) := by
  rw [plasmaDispersionRoot_def, Complex.ofReal_exp]
  congr 1
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  push_cast; field_simp [hτc]; ring_nf; rw [Complex.I_sq]; ring

/-- Meromorphicity of $Q_1^+(r, \tau, t, \cdot)$ at $\hat{\zeta}_{\tau r}$. -/
theorem meromorphicAt_bgkQ1BranchPos_nonhydro_root {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (t : ℝ) :
    MeromorphicAt (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) := by
  rw [show bgkQ1BranchPos r τ t = fun ζ : ℂ ↦ bgkW1BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) from
    funext (bgkQ1BranchPos_apply r τ t)]
  exact (meromorphicAt_bgkW1BranchPos_nonhydro_root (mul_pos hτ hr)).mul
    (AnalyticAt.meromorphicAt (by fun_prop))

/-- Meromorphicity of $Q_2^+(r, \tau, t, \cdot)$ at $\hat{\zeta}_{\tau r}$. -/
theorem meromorphicAt_bgkQ2BranchPos_nonhydro_root {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (t : ℝ) :
    MeromorphicAt (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) := by
  rw [show bgkQ2BranchPos r τ t = fun ζ : ℂ ↦ bgkW2BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) from
    funext (bgkQ2BranchPos_apply r τ t)]
  exact (meromorphicAt_bgkW2BranchPos_nonhydro_root (mul_pos hτ hr)).mul
    (AnalyticAt.meromorphicAt (by fun_prop))

private lemma residue_mul_analyticAt {f g : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (hg : AnalyticAt ℂ g z₀) {L : ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 L)) :
    TauCeti.Contour.residue (fun z : ℂ ↦ f z * g z) z₀ = L * g z₀ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hf.mul hg.meromorphicAt) ?_
  exact (hlim.mul (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr fun z ↦ by ring

/-- Simple-pole residue:
$\mathrm{Res}(Q_1^+, \hat{\zeta}_{\tau r}) = e^{-(1 + (\tau r) y_{\tau r}) t / \tau}$. -/
theorem residue_bgkQ1BranchPos_nonhydro_root {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (t : ℝ) :
    TauCeti.Contour.residue (bgkQ1BranchPos r τ t) (plasmaDispersionRoot (τ * r)) =
      (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hres := residue_mul_analyticAt (meromorphicAt_bgkW1BranchPos_nonhydro_root hβ)
    (g := fun ζ : ℂ ↦ Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)))
    (by fun_prop) (tendsto_sub_mul_bgkW1 hβ)
  rw [one_mul, bgkQ_exp_at_root r hτ t] at hres
  have hfun : bgkQ1BranchPos r τ t = fun ζ : ℂ ↦ bgkW1BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) :=
    funext (bgkQ1BranchPos_apply r τ t)
  rwa [← hfun] at hres

/-- Simplified residue
$\mathrm{Res}(Q_2^+, \hat{\zeta}_{\tau r}) =
\frac{\mathrm{i}(\tau r)}{1 + (\tau r) y_{\tau r}} e^{-(1 + (\tau r) y_{\tau r}) t / \tau}$. -/
theorem residue_bgkQ2BranchPos_nonhydro_root_eq {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (t : ℝ) :
    TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) =
      (Complex.I * ((τ * r : ℝ) : ℂ) / ((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)) *
        (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hres := residue_mul_analyticAt (meromorphicAt_bgkW2BranchPos_nonhydro_root hβ)
    (g := fun ζ : ℂ ↦ Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)))
    (by fun_prop) (tendsto_sub_mul_bgkW2 hβ)
  rw [bgkQ_exp_at_root r hτ t] at hres
  have hfun : bgkQ2BranchPos r τ t = fun ζ : ℂ ↦ bgkW2BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) :=
    funext (bgkQ2BranchPos_apply r τ t)
  rwa [← hfun] at hres

/-- Simple-pole residue:
$\mathrm{Res}(Q_2^+, \hat{\zeta}_{\tau r}) =
\left(-\frac{\mathrm{i}(\tau r)}{(Z^+)'(\hat{\zeta}_{\tau r})}\right)
e^{-(1 + (\tau r) y_{\tau r}) t / \tau}$. -/
theorem residue_bgkQ2BranchPos_nonhydro_root {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (t : ℝ) :
    TauCeti.Contour.residue (bgkQ2BranchPos r τ t) (plasmaDispersionRoot (τ * r)) =
      (-Complex.I * ((τ * r : ℝ) : ℂ) /
        deriv plasmaDispersionBranchPos (plasmaDispersionRoot (τ * r))) *
        (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ) := by
  rw [residue_bgkQ2BranchPos_nonhydro_root_eq hr hτ t,
    deriv_plasmaDispersionBranchPos_plasmaDispersionRoot (mul_pos hτ hr),
    show -Complex.I * ((τ * r : ℝ) : ℂ) = -(Complex.I * ((τ * r : ℝ) : ℂ)) by ring,
    neg_div_neg_eq]

/-! ### 3. Shifted-Strip Remainder $Q_2^{\mathrm{rem}}$ and Exponential/Norm Helpers -/

/-- Shifted-strip integrable remainder for $Q_2^+$ along $\mathrm{Im}\,\zeta = -Y$:
$(W_2^+(\tau r, x - \mathrm{i} Y) + (\mathrm{i}\tau r (x - \mathrm{i} Y))^{-1})
\exp(-(\tau r (x - \mathrm{i} Y) \mathrm{i} + 1) t / \tau)$. -/
def bgkQ2StripRemainder (r τ t Y x : ℝ) : ℂ :=
  (bgkW2BranchPos (τ * r) ((x : ℂ) - (Y : ℂ) * Complex.I) +
    1 / (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))) *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I) * Complex.I + 1) *
      (t : ℂ) / (τ : ℂ))

theorem bgkQ2StripRemainder_def :
    bgkQ2StripRemainder = fun (r τ t Y x : ℝ) ↦
      (bgkW2BranchPos (τ * r) ((x : ℂ) - (Y : ℂ) * Complex.I) +
        1 / (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I) * Complex.I + 1) *
          (t : ℂ) / (τ : ℂ)) := (rfl)

theorem bgkQ2StripRemainder_apply (r τ t Y x : ℝ) :
    bgkQ2StripRemainder r τ t Y x =
      (bgkW2BranchPos (τ * r) ((x : ℂ) - (Y : ℂ) * Complex.I) +
        1 / (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))) *
        Complex.exp (-(((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I) * Complex.I + 1) *
          (t : ℂ) / (τ : ℂ)) := (rfl)

theorem norm_bgkQ1BranchPos_shifted_eq (r τ t Y x : ℝ) :
    ‖bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖ =
      ‖bgkW1BranchPos (τ * r) ((x : ℂ) - (Y : ℂ) * Complex.I)‖ *
        Real.exp (-(1 + τ * r * Y) * t / τ) := by
  rw [norm_bgkQ1BranchPos_eq]; congr 2; simp; ring

theorem norm_bgkQ2StripRemainder_eq (r τ t Y x : ℝ) :
    ‖bgkQ2StripRemainder r τ t Y x‖ =
      ‖bgkW2BranchPos (τ * r) ((x : ℂ) - (Y : ℂ) * Complex.I) +
        1 / (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - (Y : ℂ) * Complex.I))‖ *
        Real.exp (-(1 + τ * r * Y) * t / τ) := by
  rw [bgkQ2StripRemainder_apply, norm_mul, norm_bgkQ_exp_factor]; congr 2; simp; ring

theorem exp_shifted_strip_factor (β y Y t : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    Real.exp (-(1 + β * Y) * t / τ) =
      Real.exp (-(1 + β * y) * t / τ) * Real.exp (-(β * (Y - y)) * t / τ) := by
  rw [← Real.exp_add]; congr 1; field_simp [hτ]; ring

end Papers.arxiv_2601_15259
end
end
