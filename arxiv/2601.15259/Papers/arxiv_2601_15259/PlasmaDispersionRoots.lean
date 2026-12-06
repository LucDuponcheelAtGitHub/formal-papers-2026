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

public import Papers.arxiv_2601_15259.PlasmaDispersionAsymptotics

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Plasma Dispersion Roots, Spectral Gap, and Hydrodynamic Eigenvalues

Imaginary-axis profile $\Phi(y) = -\mathrm{i} Z^+(-\mathrm{i} y)$, Stokes-line blowup as
$y \to +\infty$, unique roots $\hat{\zeta}_\beta$ of $Z^+(\zeta) = \mathrm{i}\beta$,
horizontal-strip spectral gap, and BGK hydrodynamic eigenvalue $\lambda(r, \tau)$ with
small-Knudsen asymptotic expansion for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.plasmaDispersionImagAxis`: imaginary-axis profile $\Phi(y)$,
  positivity, strict monotonicity, and Stokes-ray asymptotics
  `tendsto_plasmaDispersionImagAxis_div_asymp_atTop`.
* `Papers.arxiv_2601_15259.zetaImagCoord`, `Papers.arxiv_2601_15259.plasmaDispersionRoot`:
  unique imaginary root $\hat{\zeta}_\beta = -\mathrm{i} y_\beta$ of
  $Z^+(\zeta) = \mathrm{i}\beta$.
* `Papers.arxiv_2601_15259.plasmaDispersion_eq_I_mul_iff_of_im_pos`,
  `Papers.arxiv_2601_15259.exists_strip_unique_root_plasmaDispersionBranchPos`: upper
  half-plane classification and horizontal-strip spectral gap around $\hat{\zeta}_\beta$.
* `Papers.arxiv_2601_15259.bgkEigenvalue`, `Papers.arxiv_2601_15259.bgkEigenvalue_mem_Ioo`,
  `Papers.arxiv_2601_15259.isBigO_bgkEigenvalue_sub`: BGK eigenvalue $\lambda(|k|, \tau)$ and
  small-Knudsen asymptotic expansion.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.1, and Section 5.2
  (`\label{defzetabeta}`, Figure 2 `\label{Zimaginary}`, lines 557--590, 625--635).

## Formalization Notes

* **Imaginary-axis figure label (`arXiv:2601.15259v1`, Section 5.2, Figure 2 `\label{Zimaginary}`,
  line 588)**: the figure plots the exponentially growing Stokes-line profile
  $y \mapsto \mathrm{i} Z^+(-\mathrm{i} y) \sim -2\sqrt{\pi/2}\,e^{y^2/2}$ (matching line 630),
  while writing $\mathrm{i} Z(\mathrm{i} y)$ in the caption and axis label.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

private lemma re_I_mul_sub_half_sq_roots (ζ : ℂ) (r : ℝ) :
    (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2).re = -ζ.im * r - r ^ 2 / 2 := by
  rw [Complex.sub_re, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, mul_comm ζ (r : ℂ), Complex.im_ofReal_mul, ← Complex.ofReal_pow,
    Complex.div_ofNat_re, Complex.ofReal_re]; ring

private lemma ofReal_setIntegral_Ioi_roots {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    ((∫ r in Set.Ioi (0 : ℝ), f r : ℝ) : ℂ) = ∫ r in Set.Ioi (0 : ℝ), (f r : ℂ) :=
  (Complex.ofRealCLM.integral_comp_comm hf).symm

private lemma integrableOn_Ioi_rexp_mul_sub_half_sq_roots (y : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (y * r - r ^ 2 / 2)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 0 (-(y : ℂ) * Complex.I)).norm
    (fun _ _ ↦ by rw [pow_zero, one_mul, Complex.norm_exp, re_I_mul_sub_half_sq_roots]; simp)
    measurableSet_Ioi

private lemma integral_Ioi_cexp_I_mul_ofReal_roots (y : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (Complex.I * (y : ℂ)) * (r : ℂ) -
      (r : ℂ) ^ 2 / 2) =
      ((∫ r in Set.Ioi (0 : ℝ), Real.exp ((-y) * r - r ^ 2 / 2) : ℝ) : ℂ) := by
  rw [ofReal_setIntegral_Ioi_roots (integrableOn_Ioi_rexp_mul_sub_half_sq_roots (-y))]
  congr 1; ext r; rw [Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp

private lemma continuous_cexp_I_mul_sub_half_sq_roots (ζ : ℂ) :
    Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) :=
  Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).sub
    ((Complex.continuous_ofReal.pow 2).div_const 2))

private lemma eq_zero_of_integral_eq_zero_of_isOpen {s : Set ℝ} (hs : IsOpen s) {h : ℝ → ℝ}
    (hc : Continuous h) (hnn : ∀ x, 0 ≤ h x) (hint : IntegrableOn h s)
    (hz : ∫ x in s, h x = 0) {x : ℝ} (hx : x ∈ s) : h x = 0 := by
  by_contra hne
  have hae := ae_iff.mp ((integral_eq_zero_iff_of_nonneg hnn hint).mp hz)
  have h0 : volume.restrict s (h ⁻¹' {0}ᶜ ∩ s) = 0 := measure_mono_null Set.inter_subset_left hae
  rw [Measure.restrict_apply' hs.measurableSet, Set.inter_assoc, Set.inter_self] at h0
  exact ((isOpen_compl_singleton.preimage hc).inter hs).measure_pos volume ⟨x, hne, hx⟩ |>.ne' h0

/-- Imaginary-axis profile $\Phi(y) = \mathrm{Re}(-\mathrm{i} Z^+(-\mathrm{i} y)) =
\int_0^\infty e^{y r - r^2 / 2}\,dr$. -/
def plasmaDispersionImagAxis (y : ℝ) : ℝ :=
  (-Complex.I * plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)).re
theorem plasmaDispersionImagAxis_def : plasmaDispersionImagAxis = fun y : ℝ ↦
    (-Complex.I * plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)).re := (rfl)
theorem plasmaDispersionImagAxis_apply (y : ℝ) : plasmaDispersionImagAxis y =
    (-Complex.I * plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)).re := (rfl)

theorem plasmaDispersionImagAxis_eq_integral (y : ℝ) :
    plasmaDispersionImagAxis y = ∫ r in Set.Ioi (0 : ℝ), Real.exp (y * r - r ^ 2 / 2) := by
  rw [plasmaDispersionImagAxis_apply, plasmaDispersionBranchPos_eq_I_mul_integral,
    show -(y : ℂ) * Complex.I = Complex.I * ((-y : ℝ) : ℂ) by push_cast; ring,
    integral_Ioi_cexp_I_mul_ofReal_roots (-y), neg_neg, ← mul_assoc, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, Complex.ofReal_re]
theorem plasmaDispersionBranchPos_neg_mul_I (y : ℝ) :
    plasmaDispersionBranchPos (-(y : ℂ) * Complex.I) =
      Complex.I * (plasmaDispersionImagAxis y : ℂ) := by
  rw [plasmaDispersionImagAxis_eq_integral, plasmaDispersionBranchPos_eq_I_mul_integral,
    show -(y : ℂ) * Complex.I = Complex.I * ((-y : ℝ) : ℂ) by push_cast; ring,
    integral_Ioi_cexp_I_mul_ofReal_roots (-y), neg_neg]
theorem plasmaDispersionBranchPos_I_mul (y : ℝ) :
    plasmaDispersionBranchPos (Complex.I * (y : ℂ)) =
      Complex.I * (plasmaDispersionImagAxis (-y) : ℂ) := by
  simpa [mul_comm Complex.I] using plasmaDispersionBranchPos_neg_mul_I (-y)
theorem plasmaDispersionImagAxis_eq_erf (y : ℝ) :
    plasmaDispersionImagAxis y = Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) *
      (1 + TauCeti.Real.erf (y / Real.sqrt 2)) := by
  rw [plasmaDispersionImagAxis_eq_integral, integral_Ioi_real_exp_mul_sub_half_sq]
theorem plasmaDispersionImagAxis_eq_erfc (y : ℝ) :
    plasmaDispersionImagAxis y =
      Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) * TauCeti.Real.erfc (-y / Real.sqrt 2) := by
  rw [plasmaDispersionImagAxis_eq_erf, neg_div, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
  ring
theorem plasmaDispersionImagAxis_pos (y : ℝ) : 0 < plasmaDispersionImagAxis y := by
  rw [plasmaDispersionImagAxis_eq_erf]
  have h1 : 0 < 1 + TauCeti.Real.erf (y / Real.sqrt 2) := by
    linarith [TauCeti.Real.neg_one_lt_erf (y / Real.sqrt 2)]
  positivity
@[simp] theorem plasmaDispersionImagAxis_zero :
    plasmaDispersionImagAxis 0 = Real.sqrt (Real.pi / 2) := by
  rw [plasmaDispersionImagAxis_eq_erf]; simp

private lemma integrableOn_Ioi_mul_rexp_mul_sub_half_sq (y : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (y * r - r ^ 2 / 2)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 1 (-(y : ℂ) * Complex.I)).norm
    (fun r hr ↦ by rw [norm_mul, pow_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
      Complex.norm_exp, re_I_mul_sub_half_sq_roots]; simp) measurableSet_Ioi

theorem one_add_mul_plasmaDispersionImagAxis_eq_integral (y : ℝ) :
    1 + y * plasmaDispersionImagAxis y =
      ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (y * r - r ^ 2 / 2) := by
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.exp (y * s - s ^ 2 / 2))
        ((y - r) * Real.exp (y * r - r ^ 2 / 2)) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ y * s - s ^ 2 / 2) (y - r) r := by
      convert ((hasDerivAt_id' r).const_mul y).sub ((hasDerivAt_pow 2 r).div_const 2) using 1
      ring
    exact hlin.exp.congr_deriv (by ring)
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (y * r - r ^ 2 / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    refine (eventually_ge_atTop (2 * |y| + 2)).mono fun r hr ↦ Real.exp_le_exp.mpr ?_
    nlinarith [le_abs_self y, neg_le_abs y]
  have h0 := (integrableOn_Ioi_rexp_mul_sub_half_sq_roots y).const_mul y
  have h1 := integrableOn_Ioi_mul_rexp_mul_sub_half_sq y
  have hint : IntegrableOn (fun r : ℝ ↦ (y - r) * Real.exp (y * r - r ^ 2 / 2)) (Set.Ioi 0) :=
    (h0.sub h1).congr (Eventually.of_forall fun r ↦ by dsimp only [Pi.sub_apply]; ring)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.exp_zero, zero_sub] at hval
  rw [show (fun r : ℝ ↦ (y - r) * Real.exp (y * r - r ^ 2 / 2)) =
      fun r : ℝ ↦ y * Real.exp (y * r - r ^ 2 / 2) - r * Real.exp (y * r - r ^ 2 / 2) from
      funext fun r ↦ by ring,
    integral_sub h0 h1, integral_const_mul, ← plasmaDispersionImagAxis_eq_integral y] at hval
  linarith

theorem one_add_mul_plasmaDispersionImagAxis_pos (y : ℝ) :
    0 < 1 + y * plasmaDispersionImagAxis y := by
  rw [one_add_mul_plasmaDispersionImagAxis_eq_integral]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun r hr ↦ mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)
    (integrableOn_Ioi_mul_rexp_mul_sub_half_sq y)]
  exact (by simp : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ))).trans_le (measure_mono fun r hr ↦
    ⟨mul_ne_zero (ne_of_gt hr) (Real.exp_ne_zero _), hr⟩)

theorem hasDerivAt_plasmaDispersionImagAxis (y : ℝ) :
    HasDerivAt plasmaDispersionImagAxis (1 + y * plasmaDispersionImagAxis y) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I) (-Complex.I) y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).neg).mul_const Complex.I
  have hc := ((hasDerivAt_plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)).comp y hlin).const_mul
    (-Complex.I)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc).congr_deriv ?_
  rw [plasmaDispersionBranchPos_neg_mul_I]; simp [Complex.reCLM_apply, mul_assoc]; ring
theorem differentiable_plasmaDispersionImagAxis : Differentiable ℝ plasmaDispersionImagAxis :=
  fun y ↦ (hasDerivAt_plasmaDispersionImagAxis y).differentiableAt
theorem continuous_plasmaDispersionImagAxis : Continuous plasmaDispersionImagAxis :=
  differentiable_plasmaDispersionImagAxis.continuous
theorem strictMono_plasmaDispersionImagAxis : StrictMono plasmaDispersionImagAxis :=
  strictMono_of_deriv_pos fun y ↦ by
    rw [(hasDerivAt_plasmaDispersionImagAxis y).deriv]
    exact one_add_mul_plasmaDispersionImagAxis_pos y

theorem tendsto_plasmaDispersionImagAxis_atBot :
    Tendsto plasmaDispersionImagAxis atBot (𝓝 0) := by
  have hupp : ∀ᶠ y : ℝ in atBot, plasmaDispersionImagAxis y ≤ 2 * (-y)⁻¹ := by
    refine eventually_lt_atBot 0 |>.mono fun y hy ↦ ?_
    have hb := norm_plasmaDispersionBranchPos_le_of_im_nonneg (mul_ne_zero (neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr hy.ne)) Complex.I_ne_zero) (by simp [hy.le])
    rw [plasmaDispersionBranchPos_neg_mul_I, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (plasmaDispersionImagAxis_pos y).le, norm_mul, norm_neg,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_neg hy] at hb; exact hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).const_mul (2 : ℝ))
    (Eventually.of_forall fun y ↦ (plasmaDispersionImagAxis_pos y).le) hupp

theorem tendsto_plasmaDispersionImagAxis_atTop :
    Tendsto plasmaDispersionImagAxis atTop atTop := by
  have hlow : ∀ᶠ y : ℝ in atTop, Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) ≤
      plasmaDispersionImagAxis y := eventually_ge_atTop (0 : ℝ) |>.mono fun y hy ↦ by
    rw [plasmaDispersionImagAxis_eq_erf]
    have herf : 1 ≤ 1 + TauCeti.Real.erf (y / Real.sqrt 2) := by
      linarith [TauCeti.Real.erf_nonneg (div_nonneg hy (Real.sqrt_nonneg 2))]
    simpa using mul_le_mul_of_nonneg_left herf (by positivity)
  exact tendsto_atTop_mono' atTop hlow ((Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop
    (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)).const_mul_atTop
    (Real.sqrt_pos.mpr (by positivity)))

theorem tendsto_plasmaDispersionImagAxis_div_asymp_atTop :
    Tendsto (fun y : ℝ ↦ plasmaDispersionImagAxis y /
      (2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2))) atTop (𝓝 1) := by
  have heq : (fun y : ℝ ↦ plasmaDispersionImagAxis y /
      (2 * Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2))) =
      fun y ↦ (1 + TauCeti.Real.erf (y / Real.sqrt 2)) / 2 := by
    ext y; rw [plasmaDispersionImagAxis_eq_erf]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne',
      (Real.exp_pos (y ^ 2 / 2)).ne']
  rw [heq]; have herf := TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const
    (Real.sqrt_pos.mpr zero_lt_two))
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add herf).div_const 2

theorem tendsto_norm_plasmaDispersionBranchPos_neg_mul_I_atTop :
    Tendsto (fun y : ℝ ↦ ‖plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)‖) atTop atTop := by
  have heq : (fun y : ℝ ↦ ‖plasmaDispersionBranchPos (-(y : ℂ) * Complex.I)‖) =
      plasmaDispersionImagAxis := funext fun y ↦ by
    rw [plasmaDispersionBranchPos_neg_mul_I, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (plasmaDispersionImagAxis_pos y).le]
  rw [heq]; exact tendsto_plasmaDispersionImagAxis_atTop

/-- Sharp modulus bound $\lVert Z^+(\zeta) \rVert \le \Phi(-\mathrm{Im}\,\zeta)$ for all
$\zeta \in \mathbb{C}$. -/
theorem norm_plasmaDispersionBranchPos_le (ζ : ℂ) :
    ‖plasmaDispersionBranchPos ζ‖ ≤ plasmaDispersionImagAxis (-ζ.im) := by
  rw [plasmaDispersionBranchPos_eq_I_mul_integral, plasmaDispersionImagAxis_eq_integral, norm_mul,
    Complex.norm_I, one_mul]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (setIntegral_congr_fun
    measurableSet_Ioi fun r _ ↦ by rw [Complex.norm_exp, re_I_mul_sub_half_sq_roots]))

/-- Strict modulus inequality $\lVert Z^+(\zeta) \rVert < \Phi(-\mathrm{Im}\,\zeta)$ whenever
$\mathrm{Re}\,\zeta \neq 0$. -/
theorem norm_plasmaDispersionBranchPos_lt {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    ‖plasmaDispersionBranchPos ζ‖ < plasmaDispersionImagAxis (-ζ.im) := by
  refine lt_of_le_of_ne (norm_plasmaDispersionBranchPos_le ζ) fun heq ↦ hζ ?_
  let g : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  let w : ℂ := ∫ r in Set.Ioi (0 : ℝ), g r
  have hw_eq : ‖w‖ = plasmaDispersionImagAxis (-ζ.im) := by
    simpa [w, g, plasmaDispersionBranchPos_eq_I_mul_integral] using heq
  have hw_pos : 0 < ‖w‖ := hw_eq.symm ▸ plasmaDispersionImagAxis_pos (-ζ.im)
  let u : ℂ := star (w / (‖w‖ : ℂ))
  have hu_norm : ‖u‖ = 1 := by simp [u, div_self hw_pos.ne']
  have hu_w : (u * w).re = ‖w‖ := by
    have hmul : u * w = (‖w‖ : ℂ) := by
      dsimp only [u]; rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← Complex.ofReal_pow, sq, ← Complex.ofReal_div,
        mul_div_cancel_right₀ _ hw_pos.ne']
    rw [hmul, Complex.ofReal_re]
  have hint_g : IntegrableOn g (Set.Ioi 0) := by
    simpa [g] using integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 0 ζ
  have hint_re : IntegrableOn (fun r : ℝ ↦ (u * g r).re) (Set.Ioi 0) :=
    Complex.reCLM.integrable_comp (hint_g.const_mul u)
  let h : ℝ → ℝ := fun r ↦ ‖g r‖ - (u * g r).re
  have hh_nonneg : ∀ r : ℝ, 0 ≤ h r := fun r ↦ by
    have h1 : (u * g r).re ≤ ‖u * g r‖ := Complex.re_le_norm _
    rw [norm_mul, hu_norm, one_mul] at h1; dsimp only [h]; linarith
  have hh_zero : ∫ r in Set.Ioi (0 : ℝ), h r = 0 := by
    have hcm : (∫ r in Set.Ioi (0 : ℝ), (u * g r).re) = (u * w).re := by
      simpa [Complex.reCLM_apply, w, integral_const_mul] using
        Complex.reCLM.integral_comp_comm (hint_g.const_mul u)
    have hgn : ∫ r in Set.Ioi (0 : ℝ), ‖g r‖ = plasmaDispersionImagAxis (-ζ.im) := by
      rw [plasmaDispersionImagAxis_eq_integral]; exact setIntegral_congr_fun measurableSet_Ioi
        fun r _ ↦ by simp only [g]; rw [Complex.norm_exp, re_I_mul_sub_half_sq_roots]
    dsimp only [h]; rw [integral_sub hint_g.norm hint_re, hgn, hcm, hu_w, hw_eq, sub_self]
  have hh_cont : Continuous h := (continuous_cexp_I_mul_sub_half_sq_roots ζ).norm.sub
    (Complex.continuous_re.comp
      (continuous_const.mul (continuous_cexp_I_mul_sub_half_sq_roots ζ)))
  have hconst_r : ∀ r : ℝ, 0 < r → u * Complex.exp (Complex.I * (ζ.re : ℂ) * (r : ℂ)) = 1 := by
    intro r hr
    have h0 := eq_zero_of_integral_eq_zero_of_isOpen isOpen_Ioi hh_cont hh_nonneg
      (hint_g.norm.sub hint_re) hh_zero hr
    have hre_eq : (u * g r).re = ‖u * g r‖ := by
      dsimp only [h] at h0; rw [norm_mul, hu_norm, one_mul]; linarith
    have him_zero : (u * g r).im = 0 := by
      have hsq := Complex.normSq_apply (u * g r)
      rw [Complex.normSq_eq_norm_sq, hre_eq] at hsq; nlinarith [sq_nonneg (u * g r).im]
    have hu_g : u * g r = (‖g r‖ : ℂ) :=
      Complex.ext (by dsimp only [h] at h0; simp [sub_eq_zero.mp h0]) (by simp [him_zero])
    have hgn : ‖g r‖ = Real.exp (-ζ.im * r - r ^ 2 / 2) := by
      simp only [g]; rw [Complex.norm_exp, re_I_mul_sub_half_sq_roots]
    have hsplit : g r = (Real.exp (-ζ.im * r - r ^ 2 / 2) : ℂ) *
        Complex.exp (Complex.I * (ζ.re : ℂ) * (r : ℂ)) := by
      dsimp only [g]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im]; ring)
    rw [hgn, hsplit, ← mul_assoc, mul_comm u _, mul_assoc] at hu_g
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-ζ.im * r - r ^ 2 / 2)))
      (by simpa [mul_one] using hu_g)
  have hd : HasDerivAt (fun r : ℝ ↦ u * Complex.exp (Complex.I * (ζ.re : ℂ) * (r : ℂ)))
      (u * ((Complex.I * (ζ.re : ℂ)) * Complex.exp (Complex.I * (ζ.re : ℂ) * (1 : ℂ)))) 1 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (ζ.re : ℂ) * (r : ℂ))
        (Complex.I * (ζ.re : ℂ)) 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).const_mul (Complex.I * (ζ.re : ℂ))
    exact (hlin.cexp.const_mul u).congr_deriv (by rw [Complex.ofReal_one]; ring)
  have hev : (fun r : ℝ ↦ u * Complex.exp (Complex.I * (ζ.re : ℂ) * (r : ℂ))) =ᶠ[𝓝 1] fun _ ↦ 1 :=
    eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun r hr ↦ hconst_r r hr
  have hzero := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 1 1)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hu_norm])
  by_contra hne
  simp [hu_ne, Complex.I_ne_zero, Complex.exp_ne_zero, Complex.ofReal_eq_zero, hne] at hzero

private lemma exists_unique_plasmaDispersionImagAxis {β : ℝ} (hβ : 0 < β) :
    ∃! y : ℝ, plasmaDispersionImagAxis y = β := by
  obtain ⟨y₁, hy₁⟩ := (tendsto_plasmaDispersionImagAxis_atBot.eventually (Iio_mem_nhds hβ)).exists
  obtain ⟨y₂, hy₂⟩ := (tendsto_plasmaDispersionImagAxis_atTop.eventually
    (eventually_gt_atTop β)).exists
  have hy₁₂ : y₁ ≤ y₂ := by
    by_contra! hgt
    exact absurd (hy₁.trans hy₂) (not_lt.mpr (strictMono_plasmaDispersionImagAxis hgt).le)
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc hy₁₂
    continuous_plasmaDispersionImagAxis.continuousOn ⟨hy₁.le, hy₂.le⟩
  exact ⟨y, hy, fun z hz ↦ strictMono_plasmaDispersionImagAxis.injective (hz.trans hy.symm)⟩

/-- Unique real coordinate $y_\beta$ satisfying $\Phi(y_\beta) = \beta$ for $\beta > 0$
(with default $0$ for $\beta \le 0$). -/
def zetaImagCoord (β : ℝ) : ℝ :=
  if h : 0 < β then Classical.choose (exists_unique_plasmaDispersionImagAxis h).exists else 0
theorem zetaImagCoord_of_nonpos {β : ℝ} (hβ : β ≤ 0) : zetaImagCoord β = 0 := by
  simp only [zetaImagCoord, not_lt.mpr hβ, ↓reduceDIte]
@[simp] theorem plasmaDispersionImagAxis_zetaImagCoord {β : ℝ} (hβ : 0 < β) :
    plasmaDispersionImagAxis (zetaImagCoord β) = β := by
  rw [zetaImagCoord]; split_ifs
  exact Classical.choose_spec (exists_unique_plasmaDispersionImagAxis hβ).exists
theorem zetaImagCoord_eq_iff {β y : ℝ} (hβ : 0 < β) :
    zetaImagCoord β = y ↔ plasmaDispersionImagAxis y = β :=
  ⟨fun h ↦ h ▸ plasmaDispersionImagAxis_zetaImagCoord hβ, fun h ↦
    strictMono_plasmaDispersionImagAxis.injective
      ((plasmaDispersionImagAxis_zetaImagCoord hβ).trans h.symm)⟩
@[simp] theorem zetaImagCoord_plasmaDispersionImagAxis (y : ℝ) :
    zetaImagCoord (plasmaDispersionImagAxis y) = y :=
  (zetaImagCoord_eq_iff (plasmaDispersionImagAxis_pos y)).mpr rfl
theorem zetaImagCoord_lt_iff {β y : ℝ} (hβ : 0 < β) :
    zetaImagCoord β < y ↔ β < plasmaDispersionImagAxis y := by
  rw [← strictMono_plasmaDispersionImagAxis.lt_iff_lt, plasmaDispersionImagAxis_zetaImagCoord hβ]
theorem lt_zetaImagCoord_iff {β y : ℝ} (hβ : 0 < β) :
    y < zetaImagCoord β ↔ plasmaDispersionImagAxis y < β := by
  rw [← strictMono_plasmaDispersionImagAxis.lt_iff_lt, plasmaDispersionImagAxis_zetaImagCoord hβ]
theorem zetaImagCoord_le_iff {β y : ℝ} (hβ : 0 < β) :
    zetaImagCoord β ≤ y ↔ β ≤ plasmaDispersionImagAxis y := by
  rw [← strictMono_plasmaDispersionImagAxis.le_iff_le, plasmaDispersionImagAxis_zetaImagCoord hβ]
theorem le_zetaImagCoord_iff {β y : ℝ} (hβ : 0 < β) :
    y ≤ zetaImagCoord β ↔ plasmaDispersionImagAxis y ≤ β := by
  rw [← strictMono_plasmaDispersionImagAxis.le_iff_le, plasmaDispersionImagAxis_zetaImagCoord hβ]
theorem strictMonoOn_zetaImagCoord : StrictMonoOn zetaImagCoord (Set.Ioi 0) :=
  fun _ h₁ _ h₂ h₁₂ ↦ (lt_zetaImagCoord_iff h₂).mpr <| by
    rw [plasmaDispersionImagAxis_zetaImagCoord h₁]; exact h₁₂
/-- At the critical parameter $\beta = \sqrt{\pi/2}$, $y_{\sqrt{\pi/2}} = 0$. -/
theorem zetaImagCoord_sqrt_pi_div_two : zetaImagCoord (Real.sqrt (Real.pi / 2)) = 0 :=
  (zetaImagCoord_eq_iff (Real.sqrt_pos.mpr (by positivity))).mpr plasmaDispersionImagAxis_zero
theorem zetaImagCoord_lt_zero_iff {β : ℝ} (hβ : 0 < β) :
    zetaImagCoord β < 0 ↔ β < Real.sqrt (Real.pi / 2) := by
  rw [zetaImagCoord_lt_iff hβ, plasmaDispersionImagAxis_zero]
theorem zero_le_zetaImagCoord_iff {β : ℝ} (hβ : 0 < β) :
    0 ≤ zetaImagCoord β ↔ Real.sqrt (Real.pi / 2) ≤ β := by
  rw [le_zetaImagCoord_iff hβ, plasmaDispersionImagAxis_zero]
theorem zero_lt_zetaImagCoord_iff {β : ℝ} (hβ : 0 < β) :
    0 < zetaImagCoord β ↔ Real.sqrt (Real.pi / 2) < β := by
  rw [lt_zetaImagCoord_iff hβ, plasmaDispersionImagAxis_zero]
theorem zetaImagCoord_eq_zero_iff {β : ℝ} (hβ : 0 < β) :
    zetaImagCoord β = 0 ↔ β = Real.sqrt (Real.pi / 2) := by
  rw [zetaImagCoord_eq_iff hβ, plasmaDispersionImagAxis_zero, eq_comm]
theorem tendsto_neg_zetaImagCoord_nhdsGT_zero :
    Tendsto (fun β : ℝ ↦ -zetaImagCoord β) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (plasmaDispersionImagAxis_pos (-M))] with β hβ
  linarith [(zetaImagCoord_le_iff hβ.1).mpr hβ.2.le]

/-- Distinguished root $\hat{\zeta}_\beta = -\mathrm{i} y_\beta$ of
$Z^+(\zeta) = \mathrm{i}\beta$ for $\beta > 0$. -/
def plasmaDispersionRoot (β : ℝ) : ℂ := -(zetaImagCoord β : ℂ) * Complex.I
theorem plasmaDispersionRoot_def :
    plasmaDispersionRoot = fun β : ℝ ↦ -(zetaImagCoord β : ℂ) * Complex.I := (rfl)
@[simp] theorem plasmaDispersionRoot_re (β : ℝ) : (plasmaDispersionRoot β).re = 0 := by
  simp [plasmaDispersionRoot]
@[simp] theorem plasmaDispersionRoot_im (β : ℝ) :
    (plasmaDispersionRoot β).im = -zetaImagCoord β := by simp [plasmaDispersionRoot]
theorem plasmaDispersionBranchPos_plasmaDispersionRoot {β : ℝ} (hβ : 0 < β) :
    plasmaDispersionBranchPos (plasmaDispersionRoot β) = Complex.I * (β : ℂ) := by
  rw [plasmaDispersionRoot, plasmaDispersionBranchPos_neg_mul_I,
    plasmaDispersionImagAxis_zetaImagCoord hβ]
theorem plasmaDispersion_plasmaDispersionRoot {β : ℝ} (hβ : 0 < β)
    (hβ_lt : β < Real.sqrt (Real.pi / 2)) :
    plasmaDispersion (plasmaDispersionRoot β) = Complex.I * (β : ℂ) := by
  have him : 0 < (plasmaDispersionRoot β).im := by
    rw [plasmaDispersionRoot_im, neg_pos, zetaImagCoord_lt_zero_iff hβ]; exact hβ_lt
  rw [plasmaDispersion_of_im_pos him, plasmaDispersionBranchPos_plasmaDispersionRoot hβ]
theorem plasmaDispersionRoot_im_pos_iff {β : ℝ} (hβ : 0 < β) :
    0 < (plasmaDispersionRoot β).im ↔ β < Real.sqrt (Real.pi / 2) := by
  rw [plasmaDispersionRoot_im, neg_pos, zetaImagCoord_lt_zero_iff hβ]
theorem plasmaDispersionRoot_im_nonpos_iff {β : ℝ} (hβ : 0 < β) :
    (plasmaDispersionRoot β).im ≤ 0 ↔ Real.sqrt (Real.pi / 2) ≤ β := by
  rw [plasmaDispersionRoot_im, neg_nonpos, zero_le_zetaImagCoord_iff hβ]
theorem plasmaDispersionRoot_im_neg_iff {β : ℝ} (hβ : 0 < β) :
    (plasmaDispersionRoot β).im < 0 ↔ Real.sqrt (Real.pi / 2) < β := by
  rw [plasmaDispersionRoot_im, neg_lt_zero, zero_lt_zetaImagCoord_iff hβ]

/-- Global half-plane uniqueness: if $\beta > 0$,
$\mathrm{Im}\,\zeta \ge \mathrm{Im}\,\hat{\zeta}_\beta$, and $Z^+(\zeta) = \mathrm{i}\beta$,
then $\zeta = \hat{\zeta}_\beta$. -/
theorem eq_plasmaDispersionRoot_of_im_ge {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    (hζ_im : (plasmaDispersionRoot β).im ≤ ζ.im)
    (hζ : plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ)) :
    ζ = plasmaDispersionRoot β := by
  have him : -ζ.im ≤ zetaImagCoord β := by rw [plasmaDispersionRoot_im] at hζ_im; linarith
  have hle : plasmaDispersionImagAxis (-ζ.im) ≤ β := (le_zetaImagCoord_iff hβ).mp him
  by_cases hre : ζ.re = 0
  · have hζ_eq : ζ = -((-ζ.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    rw [hζ_eq, plasmaDispersionBranchPos_neg_mul_I] at hζ
    have hphi : plasmaDispersionImagAxis (-ζ.im) = β := by
      simpa [← mul_assoc] using congrArg (fun z : ℂ ↦ (-Complex.I * z).re) hζ
    rw [hζ_eq, ((zetaImagCoord_eq_iff hβ).mpr hphi).symm]; rfl
  · exfalso; have hlt := norm_plasmaDispersionBranchPos_lt hre
    rw [hζ, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le] at hlt; linarith

private lemma re_plasmaDispersion_neg_of_pos {ζ : ℂ} (hre : 0 < ζ.re) (him : 0 < ζ.im) :
    (plasmaDispersion ζ).re < 0 := by
  rw [plasmaDispersion_eq_integral him.ne', plasmaDispersionIntegral_apply]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)
  have hint := integrable_cexp_neg_half_sq_div him.ne'
  have hre_int : (∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).re =
      ∫ v : ℝ, ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [show (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) = (c : ℂ) by simp [c],
    Complex.re_ofReal_mul, hre_int]
  refine mul_neg_of_pos_of_neg hc ?_
  let g : ℝ → ℝ := fun w ↦ Real.exp (-(w + ζ.re) ^ 2 / 2) * w / (w ^ 2 + ζ.im ^ 2)
  have hfun : (fun v : ℝ ↦ ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).re) =
      fun v ↦ g (v - ζ.re) := funext fun v ↦ by
    have hdiv : ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).re =
        Real.exp (-v ^ 2 / 2) * (v - ζ.re) / ((v - ζ.re) ^ 2 + ζ.im ^ 2) := by
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
      simp [sub_re, sub_im]; ring
    rw [hdiv]; dsimp only [g]; rw [show -v ^ 2 / 2 = -((v - ζ.re) + ζ.re) ^ 2 / 2 by ring]
  have hg_int : Integrable g := by
    have hr : Integrable (fun v ↦ g (v - ζ.re)) :=
      (Complex.reCLM.integrable_comp hint).congr (Eventually.of_forall fun v ↦ congrFun hfun v)
    simpa using hr.comp_add_right ζ.re
  rw [show (∫ v : ℝ, ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).re) = ∫ w : ℝ, g w by
    rw [hfun]; simpa using integral_sub_right_eq_self g ζ.re]
  let h : ℝ → ℝ := fun w ↦ -(g w + g (-w))
  have hh_fac : ∀ w : ℝ, h w = (w / (w ^ 2 + ζ.im ^ 2)) *
      (Real.exp (-(-w + ζ.re) ^ 2 / 2) - Real.exp (-(w + ζ.re) ^ 2 / 2)) := fun w ↦ by
    dsimp only [h, g]; ring
  have hh_nonneg : ∀ w : ℝ, 0 ≤ h w := fun w ↦ by
    have hden : 0 < w ^ 2 + ζ.im ^ 2 := by positivity
    rw [hh_fac w]; rcases lt_trichotomy w 0 with hw | rfl | hw
    · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw.le hden.le)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    · simp
    · exact mul_nonneg (div_nonneg hw.le hden.le)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hh_cont : Continuous h := by
    have hg_cont : Continuous g := ((Real.continuous_exp.comp (by fun_prop)).mul
      continuous_id).div (by fun_prop) (fun w ↦ by positivity)
    exact (hg_cont.add (hg_cont.comp continuous_neg)).neg
  have hh1 : 0 < h 1 := by
    rw [hh_fac 1]; exact mul_pos (div_pos one_pos (by positivity))
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
  have hh_pos : 0 < ∫ w : ℝ, h w := lt_of_le_of_ne (integral_nonneg hh_nonneg) fun heq ↦
    hh1.ne' (eq_zero_of_integral_eq_zero_of_isOpen isOpen_univ hh_cont hh_nonneg
      (hg_int.add hg_int.comp_neg).neg.integrableOn (by simpa using heq.symm) (Set.mem_univ 1))
  have h2 : ∫ w : ℝ, h w = -(2 * ∫ w : ℝ, g w) := by
    dsimp only [h]; rw [integral_neg, integral_add hg_int hg_int.comp_neg, integral_neg_eq_self g]
    ring
  linarith

/-- Complete characterization of $Z(\zeta) = \mathrm{i}\beta$ in the upper half-plane
$\mathrm{Im}\,\zeta > 0$ for $\beta > 0$: a solution exists iff $\beta < \sqrt{\pi/2}$, and
it is uniquely $\hat{\zeta}_\beta$. -/
theorem plasmaDispersion_eq_I_mul_iff_of_im_pos {β : ℝ} (hβ : 0 < β) {ζ : ℂ} (hζ : 0 < ζ.im) :
    plasmaDispersion ζ = Complex.I * (β : ℂ) ↔
      β < Real.sqrt (Real.pi / 2) ∧ ζ = plasmaDispersionRoot β := by
  constructor
  · intro h
    have hre0 : (plasmaDispersion ζ).re = 0 := by rw [h]; simp
    have hre : ζ.re = 0 := by
      rcases lt_trichotomy ζ.re 0 with hlt | heq | hgt
      · exfalso
        have hlt' := re_plasmaDispersion_neg_of_pos (by simp [hlt] : 0 < (-star ζ).re)
          (by simp [hζ] : 0 < (-star ζ).im)
        rw [plasmaDispersion_neg, plasmaDispersion_conj] at hlt'; simp [hre0] at hlt'
      · exact heq
      · exact absurd hre0 (re_plasmaDispersion_neg_of_pos hgt hζ).ne
    have hζ_eq : ζ = -((-ζ.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    rw [plasmaDispersion_of_im_pos hζ] at h; rw [hζ_eq, plasmaDispersionBranchPos_neg_mul_I] at h
    have hphi : plasmaDispersionImagAxis (-ζ.im) = β := by
      simpa [← mul_assoc] using congrArg (fun z : ℂ ↦ (-Complex.I * z).re) h
    have hy : -ζ.im = zetaImagCoord β := ((zetaImagCoord_eq_iff hβ).mpr hphi).symm
    refine ⟨(zetaImagCoord_lt_zero_iff hβ).mp (by linarith), ?_⟩; rw [hζ_eq, hy]; rfl
  · rintro ⟨hlt, rfl⟩; exact plasmaDispersion_plasmaDispersionRoot hβ hlt

theorem one_add_mul_zetaImagCoord_pos {β : ℝ} (hβ : 0 < β) : 0 < 1 + β * zetaImagCoord β := by
  have h := one_add_mul_plasmaDispersionImagAxis_pos (zetaImagCoord β)
  rw [plasmaDispersionImagAxis_zetaImagCoord hβ] at h; linarith
theorem one_le_one_add_mul_zetaImagCoord {β : ℝ} (hβ : Real.sqrt (Real.pi / 2) ≤ β) :
    1 ≤ 1 + β * zetaImagCoord β := by
  have hβpos : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ
  linarith [mul_nonneg hβpos.le ((zero_le_zetaImagCoord_iff hβpos).mpr hβ)]
theorem deriv_plasmaDispersionBranchPos_plasmaDispersionRoot {β : ℝ} (hβ : 0 < β) :
    deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) =
      -((1 + β * zetaImagCoord β : ℝ) : ℂ) := by
  rw [deriv_plasmaDispersionBranchPos, plasmaDispersionBranchPos_plasmaDispersionRoot hβ,
    plasmaDispersionRoot]; push_cast
  rw [show -1 - -(zetaImagCoord β : ℂ) * Complex.I * (Complex.I * (β : ℂ)) =
      -1 + (Complex.I ^ 2) * ((β : ℂ) * (zetaImagCoord β : ℂ)) by ring, Complex.I_sq]; ring
theorem deriv_plasmaDispersionBranchPos_plasmaDispersionRoot_ne_zero {β : ℝ} (hβ : 0 < β) :
    deriv plasmaDispersionBranchPos (plasmaDispersionRoot β) ≠ 0 := by
  rw [deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ, neg_ne_zero]
  exact Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'
theorem hasDerivAt_sub_plasmaDispersionBranchPos_root {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun ζ : ℂ ↦ Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ)
      ((1 + β * zetaImagCoord β : ℝ) : ℂ) (plasmaDispersionRoot β) := by
  have hd := (hasDerivAt_plasmaDispersionBranchPos (plasmaDispersionRoot β)).const_sub
    (Complex.I * (β : ℂ))
  have hval : -(deriv plasmaDispersionBranchPos (plasmaDispersionRoot β)) =
      ((1 + β * zetaImagCoord β : ℝ) : ℂ) := by
    rw [deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ, neg_neg]
  rw [← hval, deriv_plasmaDispersionBranchPos]; exact hd

/-- **Horizontal-strip spectral gap**: for every $\beta > 0$ and $M \ge 0$, there exists
$\delta \in (0, 1)$ such that $\hat{\zeta}_\beta$ is the unique root of
$Z^+(\zeta) = \mathrm{i}\beta$ in the strip $-(y_\beta + \delta) \le \mathrm{Im}\,\zeta \le M$. -/
theorem exists_strip_unique_root_plasmaDispersionBranchPos {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ζ : ℂ, -(zetaImagCoord β + δ) ≤ ζ.im → ζ.im ≤ M →
      plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) → ζ = plasmaDispersionRoot β := by
  let ζ₀ : ℂ := plasmaDispersionRoot β
  let g : ℂ → ℂ := fun ζ ↦ plasmaDispersionBranchPos ζ - Complex.I * (β : ℂ)
  have hg0 : g ζ₀ = 0 := by
    dsimp only [g, ζ₀]; rw [plasmaDispersionBranchPos_plasmaDispersionRoot hβ, sub_self]
  have hg_deriv : HasDerivAt g (-((1 + β * zetaImagCoord β : ℝ) : ℂ)) ζ₀ := by
    have hd := (hasDerivAt_plasmaDispersionBranchPos ζ₀).sub_const (Complex.I * (β : ℂ))
    rwa [← deriv_plasmaDispersionBranchPos,
      deriv_plasmaDispersionBranchPos_plasmaDispersionRoot hβ] at hd
  have hd_ne : -((1 + β * zetaImagCoord β : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne')
  have hlim : Tendsto (fun ζ : ℂ ↦ (g ζ - g ζ₀) / (ζ - ζ₀)) (𝓝[≠] ζ₀)
      (𝓝 (-((1 + β * zetaImagCoord β : ℝ) : ℂ))) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv |>.congr (fun ζ ↦ by simp [slope_def_field])
  obtain ⟨r, hr0, hr_ne⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (isOpen_compl_singleton.mem_nhds hd_ne))
  let Y : ℝ := M + |zetaImagCoord β| + 1
  obtain ⟨C, _, hC⟩ := norm_plasmaDispersionBranchPos_le_of_strip Y
  let R : ℝ := max (C / β + 1) 1
  have hfar : ∀ ζ : ℂ, R ≤ ‖ζ‖ → |ζ.im| ≤ Y → g ζ ≠ 0 := fun ζ hζR hζY h0 ↦ by
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith [le_max_right (C / β + 1) 1])
    have hZ := hC ζ hζ0 hζY
    rw [sub_eq_zero.mp h0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le] at hZ
    have hCβ : C / β < ‖ζ‖ := lt_of_lt_of_le (by linarith [le_max_left (C / β + 1) 1]) hζR
    have hle : C * ‖ζ‖⁻¹ < β := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (norm_pos_iff.mpr hζ0)]
      rw [div_lt_iff₀ hβ] at hCβ; linarith
    linarith
  by_contra! hbad
  have hchoose : ∀ n : ℕ, ∃ ζ : ℂ,
      -(zetaImagCoord β + ((n : ℝ) + 2)⁻¹) ≤ ζ.im ∧ ζ.im ≤ M ∧ g ζ = 0 ∧ ζ ≠ ζ₀ := fun n ↦ by
    obtain ⟨ζ, h1, h2, h3, h4⟩ := hbad ((n : ℝ) + 2)⁻¹
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    exact ⟨ζ, h1, h2, sub_eq_zero.mpr h3, h4⟩
  choose ζ hζ_low hζ_high hζ_g hζ_ne using hchoose
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩
    ({ζ : ℂ | -(zetaImagCoord β + 1) ≤ ζ.im ∧ ζ.im ≤ M} ∩ (Metric.ball ζ₀ r)ᶜ)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right <|
    IsClosed.inter ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)) isOpen_ball.isClosed_compl
  have hζ_mem : ∀ n : ℕ, ζ n ∈ K := fun n ↦ by
    have h1 : -(zetaImagCoord β + 1) ≤ (ζ n).im := by
      have : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith [hζ_low n]
    have hY : |(ζ n).im| ≤ Y := abs_le.mpr ⟨by linarith [hM, le_abs_self (zetaImagCoord β)],
      by linarith [hζ_high n, abs_nonneg (zetaImagCoord β)]⟩
    have hball : ζ n ∈ Metric.closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff]; by_contra! hgt; exact hfar (ζ n) hgt.le hY (hζ_g n)
    have hnot : ζ n ∉ Metric.ball ζ₀ r := fun hmem ↦ by
      have hdiv := hr_ne ⟨hmem, hζ_ne n⟩
      change ¬ (g (ζ n) - g ζ₀) / (ζ n - ζ₀) = 0 at hdiv
      rw [hζ_g n, hg0, sub_self, zero_div] at hdiv; exact hdiv rfl
    exact ⟨hball, ⟨h1, hζ_high n⟩, hnot⟩
  obtain ⟨ζs, hζsK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hζ_mem
  have hg_s : g ζs = 0 := tendsto_nhds_unique
    (((differentiable_plasmaDispersionBranchPos.continuous).sub
      continuous_const).continuousAt.tendsto.comp hφ_lim)
    (tendsto_const_nhds.congr fun n ↦ (hζ_g (φ n)).symm)
  have him_s : ζ₀.im ≤ ζs.im := by
    have ht1 : Tendsto (fun n : ℕ ↦ -(zetaImagCoord β + ((φ n : ℝ) + 2)⁻¹)) atTop
        (𝓝 (-zetaImagCoord β)) := by
      simpa using ((tendsto_const_nhds (x := zetaImagCoord β)).add (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
          tendsto_const_nhds))).neg
    simpa [ζ₀] using le_of_tendsto_of_tendsto ht1
      (Complex.continuous_im.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun n ↦ hζ_low (φ n))
  exact hζsK.2.2
    ((eq_plasmaDispersionRoot_of_im_ge hβ him_s (sub_eq_zero.mp hg_s)) ▸ mem_ball_self hr0)

/-- The BGK hydrodynamic / damped mode eigenvalue
$\lambda(r, \tau) = -\tau^{-1}(1 + (\tau r)\,y_{\tau r})$. -/
def bgkEigenvalue (r τ : ℝ) : ℝ := -τ⁻¹ * (1 + (τ * r) * zetaImagCoord (τ * r))
theorem bgkEigenvalue_def :
    bgkEigenvalue = fun r τ : ℝ ↦ -τ⁻¹ * (1 + (τ * r) * zetaImagCoord (τ * r)) := (rfl)
theorem bgkEigenvalue_apply (r τ : ℝ) :
    bgkEigenvalue r τ = -τ⁻¹ * (1 + (τ * r) * zetaImagCoord (τ * r)) := (rfl)

/-- Spectral confinement $-\tau^{-1} < \lambda(r, \tau) < 0$ in the subcritical regime
$0 < r < k_c(\tau)$ ($\tau > 0$). -/
theorem bgkEigenvalue_mem_Ioo {r τ : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) :
    -τ⁻¹ < bgkEigenvalue r τ ∧ bgkEigenvalue r τ < 0 := by
  have hβ : 0 < τ * r := mul_pos hτ hr
  have hy_neg : zetaImagCoord (τ * r) < 0 :=
    (zetaImagCoord_lt_zero_iff hβ).mpr ((lt_criticalWaveNumber_iff hτ).mp hr_crit)
  have h1_pos : 0 < 1 + (τ * r) * zetaImagCoord (τ * r) := one_add_mul_zetaImagCoord_pos hβ
  have h1_lt : 1 + (τ * r) * zetaImagCoord (τ * r) < 1 := by
    nlinarith [mul_neg_of_pos_of_neg hβ hy_neg]
  rw [bgkEigenvalue_apply]; have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Supercritical bound $\lambda(r, \tau) \le -\tau^{-1}$ for $k_c(\tau) \le r$ ($\tau > 0$). -/
theorem bgkEigenvalue_le_neg_inv {r τ : ℝ} (hτ : 0 < τ) (hr_crit : criticalWaveNumber τ ≤ r) :
    bgkEigenvalue r τ ≤ -τ⁻¹ := by
  have h1 := one_le_one_add_mul_zetaImagCoord ((criticalWaveNumber_le_iff hτ).mp hr_crit)
  rw [bgkEigenvalue_apply]; have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ; nlinarith

theorem plasmaDispersionRoot_mul_eq_bgk_coord {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) :
    Complex.I * ((τ * bgkEigenvalue r τ + 1 : ℝ) : ℂ) / ((r * τ : ℝ) : ℂ) =
      plasmaDispersionRoot (τ * r) := by
  rw [bgkEigenvalue_apply, plasmaDispersionRoot]
  have hτ1 : τ * (-τ⁻¹ * (1 + (τ * r) * zetaImagCoord (τ * r))) + 1 =
      -((τ * r) * zetaImagCoord (τ * r)) := by field_simp [hτ]; ring
  rw [hτ1]; push_cast; field_simp [hr, hτ]
theorem bgkEigenvalue_eq_of_plasmaDispersionRoot (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    (bgkEigenvalue r τ : ℂ) =
      -(Complex.I * ((r * τ : ℝ) : ℂ) * plasmaDispersionRoot (τ * r) + 1) / (τ : ℂ) := by
  rw [bgkEigenvalue_apply, plasmaDispersionRoot]; push_cast
  field_simp [hτ]; rw [Complex.I_sq]; ring
theorem plasmaDispersion_bgkEigenvalue {r τ : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hr_crit : r < criticalWaveNumber τ) :
    plasmaDispersion (Complex.I * ((τ * bgkEigenvalue r τ + 1) / (r * τ) : ℝ)) =
      Complex.I * ((τ * r : ℝ) : ℂ) := by
  have h1 : Complex.I * ((τ * bgkEigenvalue r τ + 1) / (r * τ) : ℝ) =
      plasmaDispersionRoot (τ * r) := by
    simpa [Complex.ofReal_div, mul_div_assoc] using
      plasmaDispersionRoot_mul_eq_bgk_coord hr.ne' hτ.ne'
  rw [h1]; exact plasmaDispersion_plasmaDispersionRoot (mul_pos hτ hr)
    ((lt_criticalWaveNumber_iff hτ).mp hr_crit)

private lemma small_u_erfc_asymp3 {t : ℝ} (ht : 0 < t) :
    let u := t⁻¹; let x := t / Real.sqrt 2
    Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * TauCeti.Real.erfcAsympSum 3 x =
        u - u ^ 3 + 3 * u ^ 5 ∧
      |Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * TauCeti.Real.erfc x -
          (u - u ^ 3 + 3 * u ^ 5)| ≤ 15 * u ^ 7 := by
  intro u x; have hx0 : 0 < x := div_pos ht (Real.sqrt_pos.mpr zero_lt_two)
  have hx2 : x ^ 2 = t ^ 2 / 2 := by dsimp only [x]; rw [div_pow, Real.sq_sqrt zero_le_two]
  have hexp : Real.exp (t ^ 2 / 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, hx2, show t ^ 2 / 2 + -(t ^ 2 / 2) = 0 by ring, Real.exp_zero]
  have hpi : Real.sqrt (Real.pi / 2) / (Real.sqrt Real.pi * x) = u := by
    rw [Real.sqrt_div Real.pi_pos.le]; dsimp only [x, u]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', ht.ne']
  have hc1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  have hc2 : TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, hc1]; norm_num
  have hc3 : TauCeti.Real.erfcAsympCoeff 3 = 15 / 8 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, hc2]; norm_num
  have hsum : Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) *
      TauCeti.Real.erfcAsympSum 3 x = u - u ^ 3 + 3 * u ^ 5 := by
    rw [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      TauCeti.Real.erfcAsympCoeff_zero, hc1, hc2]
    have hx4 : x ^ 4 = t ^ 4 / 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2]; ring
    calc Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * (Real.exp (-x ^ 2) /
          (Real.sqrt Real.pi * x) * ((-1 : ℝ) ^ 0 * 1 / x ^ (2 * 0) + (-1 : ℝ) ^ 1 * (1 / 2) /
          x ^ (2 * 1) + (-1 : ℝ) ^ 2 * (3 / 4) / x ^ (2 * 2)))
        = (Real.sqrt (Real.pi / 2) / (Real.sqrt Real.pi * x)) * (Real.exp (t ^ 2 / 2) *
            Real.exp (-x ^ 2)) * (1 - 1 / (2 * x ^ 2) + 3 / (4 * x ^ 4)) := by
          simp only [mul_zero, pow_zero, one_mul, mul_one, div_one, pow_one, neg_mul,
            Nat.reduceMul]; ring
      _ = u - u ^ 3 + 3 * u ^ 5 := by
          rw [hexp, hpi, mul_one, hx2, hx4]; dsimp only [u]; field_simp [ht.ne']
  refine ⟨hsum, ?_⟩
  have hpos : 0 < Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) := by positivity
  rw [← hsum, ← mul_sub, abs_mul, abs_of_pos hpos]
  have hcoeff : Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * (Real.exp (-x ^ 2) /
      (Real.sqrt Real.pi * x) * (TauCeti.Real.erfcAsympCoeff 3 / x ^ (2 * 3))) = 15 * u ^ 7 := by
    have hx6 : x ^ (2 * 3) = t ^ 6 / 8 := by rw [pow_mul, hx2]; ring
    rw [hc3]
    calc Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * (Real.exp (-x ^ 2) /
          (Real.sqrt Real.pi * x) * ((15 / 8) / x ^ (2 * 3)))
        = (Real.sqrt (Real.pi / 2) / (Real.sqrt Real.pi * x)) * (Real.exp (t ^ 2 / 2) *
            Real.exp (-x ^ 2)) * ((15 / 8) / x ^ (2 * 3)) := by ring
      _ = 15 * u ^ 7 := by rw [hexp, hpi, hx6]; dsimp only [u]; field_simp [ht.ne']
  exact ((mul_lt_mul_of_pos_left (TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 3 hx0)
    hpos).trans_eq hcoeff).le

/-- Small-parameter asymptotic expansion
$-1 - \beta y_\beta + \beta^2 - \beta^4 = \mathcal{O}(\beta^6)$ as $\beta \to 0^+$. -/
theorem isBigO_one_add_mul_zetaImagCoord :
    (fun β : ℝ ↦ -1 - β * zetaImagCoord β + β ^ 2 - β ^ 4) =O[𝓝[>] 0] (fun β : ℝ ↦ β ^ 6) := by
  refine IsBigO.of_bound (64 * (1000 : ℝ)) ?_
  filter_upwards [Ioo_mem_nhdsGT (plasmaDispersionImagAxis_pos (-2))] with β hβ
  have ht2 : 2 < -zetaImagCoord β := by linarith [(zetaImagCoord_lt_iff hβ.1).mpr hβ.2]
  let t : ℝ := -zetaImagCoord β; let u : ℝ := t⁻¹
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := inv_pos.mpr ht0
  have hu_half : u < 1 / 2 := (inv_lt_comm₀ ht0 (by positivity)).mpr (by linarith)
  let p : ℝ := u - u ^ 3 + 3 * u ^ 5; let δ : ℝ := β - p
  have hβ_eq :
      β = Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * TauCeti.Real.erfc (t / √2) := by
    have h := (plasmaDispersionImagAxis_zetaImagCoord hβ.1).symm
    rwa [plasmaDispersionImagAxis_eq_erfc, show -zetaImagCoord β / Real.sqrt 2 = t / √2 by rfl,
      show zetaImagCoord β ^ 2 / 2 = t ^ 2 / 2 by dsimp only [t]; ring] at h
  have hδ : |δ| ≤ 15 * u ^ 7 := by
    have h2 := (small_u_erfc_asymp3 ht0).2
    change |Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) * TauCeti.Real.erfc (t / √2) - p| ≤
      15 * u ^ 7 at h2; rwa [← hβ_eq] at h2
  have hu_le_2β : u ≤ 2 * β := by
    have h1 : p - 15 * u ^ 7 ≤ β := by linarith [(abs_le.mp hδ).1]
    have h6 : u ^ 6 ≤ 1 / 64 := (pow_le_pow_left₀ (by positivity) (by nlinarith : u ^ 2 ≤ 1 / 4)
      3).trans_eq (by norm_num) |>.trans_eq' (by ring)
    have : 0 ≤ 3 * u ^ 5 := by positivity
    calc u ≤ 2 * (u * (1 - 1 / 4 - 15 * (1 / 64)) + 0) := by linarith
      _ ≤ 2 * (u * (1 - u ^ 2 - 15 * u ^ 6) + 3 * u ^ 5) := by gcongr; nlinarith
      _ = 2 * (p - 15 * u ^ 7) := by dsimp only [p]; ring
      _ ≤ 2 * β := by gcongr
  have hpoly_norm : |(p * u⁻¹ - 1) + p ^ 2 - p ^ 4| ≤ 700 * u ^ 6 := by
    have hp_id : (p * u⁻¹ - 1) + p ^ 2 - p ^ 4 = u ^ 6 * (11 - 24 * u ^ 2 + 49 * u ^ 4 -
        91 * u ^ 6 + 120 * u ^ 8 - 162 * u ^ 10 + 108 * u ^ 12 - 81 * u ^ 14) := by
      dsimp only [p]; field_simp [hu0.ne']; ring
    have hpow : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu0.le (hu_half.le.trans (by norm_num))
    have hpos : ∀ k : ℕ, 0 ≤ u ^ k := fun k ↦ pow_nonneg hu0.le k
    have hbd : |11 - 24 * u ^ 2 + 49 * u ^ 4 - 91 * u ^ 6 + 120 * u ^ 8 - 162 * u ^ 10 +
        108 * u ^ 12 - 81 * u ^ 14| ≤ 700 := by
      rw [abs_le]; constructor <;> linarith [hpow 2, hpow 4, hpow 6, hpow 8, hpow 10, hpow 12,
        hpow 14, hpos 2, hpos 4, hpos 6, hpos 8, hpos 10, hpos 12, hpos 14]
    rw [hp_id, abs_mul, abs_of_pos (pow_pos hu0 6)]
    exact (mul_le_mul_of_nonneg_left hbd (pow_nonneg hu0.le 6)).trans_eq (mul_comm _ _)
  have hp_bd : |p| ≤ 1 := by
    have : u ^ 3 ≤ u := by nlinarith [pow_nonneg hu0.le 2]
    have : u ^ 5 ≤ 1 / 32 := (pow_le_pow_left₀ hu0.le hu_half.le 5).trans_eq (by norm_num)
    rw [abs_le]; dsimp only [p]
    constructor <;> linarith [pow_nonneg hu0.le 3, pow_nonneg hu0.le 5]
  have hβ_bd : |β| ≤ 5 / 4 := by
    have : u ^ 7 ≤ 1 / 128 := (pow_le_pow_left₀ hu0.le hu_half.le 7).trans_eq (by norm_num)
    rw [show β = p + δ by ring]; linarith [abs_add_le p δ]
  have hsplit : -1 - β * zetaImagCoord β + β ^ 2 - β ^ 4 =
      ((p * u⁻¹ - 1) + p ^ 2 - p ^ 4) + δ * u⁻¹ + δ * (β + p) * (1 - (β ^ 2 + p ^ 2)) := by
    have hζ : zetaImagCoord β = -u⁻¹ := by dsimp only [u, t]; simp
    rw [hζ, show β = p + δ by ring]; ring
  have hrest : |δ * (β + p) * (1 - (β ^ 2 + p ^ 2))| ≤ 90 * u ^ 6 := by
    have : β ^ 2 ≤ (5 / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
    have : p ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg p]
    have h12 : |1 - (β ^ 2 + p ^ 2)| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg β, sq_nonneg p]
    have hbp : |β + p| ≤ 3 := (abs_add_le β p).trans (by linarith)
    rw [abs_mul, abs_mul]
    calc |δ| * |β + p| * |1 - (β ^ 2 + p ^ 2)| ≤ (15 * u ^ 7) * 3 * 4 := by gcongr
      _ = 180 * (u ^ 6 * u) := by ring
      _ ≤ 180 * (u ^ 6 * (1 / 2)) := by gcongr
      _ = 90 * u ^ 6 := by ring
  have hδu_inv : |δ * u⁻¹| ≤ 15 * u ^ 6 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hu0)]
    exact (mul_le_mul_of_nonneg_right hδ (inv_nonneg.mpr hu0.le)).trans_eq (by
      field_simp [hu0.ne'])
  have htot : |-1 - β * zetaImagCoord β + β ^ 2 - β ^ 4| ≤ 1000 * u ^ 6 := by
    rw [hsplit]
    calc |((p * u⁻¹ - 1) + p ^ 2 - p ^ 4) + δ * u⁻¹ + δ * (β + p) * (1 - (β ^ 2 + p ^ 2))|
        ≤ (|((p * u⁻¹ - 1) + p ^ 2 - p ^ 4)| + |δ * u⁻¹|) +
            |δ * (β + p) * (1 - (β ^ 2 + p ^ 2))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (700 * u ^ 6 + 15 * u ^ 6) + 90 * u ^ 6 := by gcongr
      _ ≤ 1000 * u ^ 6 := by linarith [pow_pos hu0 6]
  have hu6 : u ^ 6 ≤ 64 * β ^ 6 := (pow_le_pow_left₀ hu0.le hu_le_2β 6).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ.1.le 6)]
  exact htot.trans (by linarith)

/-- Small-Knudsen asymptotic expansion
$\lambda(r, \tau) - (-\tau r^2 + \tau^3 r^4) = \mathcal{O}(\tau^5 r^6)$ as $\tau \to 0^+$ for
fixed $r > 0$. -/
theorem isBigO_bgkEigenvalue_sub {r : ℝ} (hr : 0 < r) :
    (fun τ : ℝ ↦ bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4)) =O[𝓝[>] 0]
      (fun τ : ℝ ↦ τ ^ 5 * r ^ 6) := by
  have hcomp : Tendsto (fun τ : ℝ ↦ τ * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const r,
      eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) ↦ mul_pos hτ hr⟩
  obtain ⟨C, hC⟩ := (isBigO_one_add_mul_zetaImagCoord.comp_tendsto hcomp).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_mem_nhdsWithin] with τ hτ (hτpos : 0 < τ)
  have hid : bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4) =
      τ⁻¹ * (-1 - (τ * r) * zetaImagCoord (τ * r) + (τ * r) ^ 2 - (τ * r) ^ 4) := by
    rw [bgkEigenvalue_apply]; field_simp [hτpos.ne']; ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hτpos)]
  calc τ⁻¹ * |-1 - (τ * r) * zetaImagCoord (τ * r) + (τ * r) ^ 2 - (τ * r) ^ 4|
      ≤ τ⁻¹ * (C * ‖(τ * r) ^ 6‖) := by gcongr; simpa [Real.norm_eq_abs] using hτ
    _ = C * ‖τ ^ 5 * r ^ 6‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (mul_pos hτpos hr) 6),
          abs_of_pos (mul_pos (pow_pos hτpos 5) (pow_pos hr 6))]; field_simp [hτpos.ne']

/-- Leading-order hydrodynamic limit $\lambda(r, \tau) / (\tau r^2) \to -1$ as $\tau \to 0^+$. -/
theorem tendsto_bgkEigenvalue_div {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℝ ↦ bgkEigenvalue r τ / (τ * r ^ 2)) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨C, hC⟩ := (isBigO_bgkEigenvalue_sub hr).bound
  have herr : Tendsto (fun τ : ℝ ↦ (bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4)) /
      (τ * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        ‖(bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4)) / (τ * r ^ 2)‖ ≤
          C * r ^ 4 * τ ^ 4 := by
      filter_upwards [hC, eventually_mem_nhdsWithin] with τ hτ (hτpos : 0 < τ)
      rw [norm_div, Real.norm_eq_abs (τ * r ^ 2), abs_of_pos (mul_pos hτpos (sq_pos_of_pos hr))]
      calc ‖bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4)‖ / (τ * r ^ 2)
          ≤ (C * ‖τ ^ 5 * r ^ 6‖) / (τ * r ^ 2) := by gcongr
        _ = C * r ^ 4 * τ ^ 4 := by
            rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hτpos 5) (pow_pos hr 6))]
            field_simp [hτpos.ne', hr.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).pow 4).const_mul
        (C * r ^ 4))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  have hmain : Tendsto (fun τ : ℝ ↦ (-τ * r ^ 2 + τ ^ 3 * r ^ 4) / (τ * r ^ 2))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hrew : (fun τ : ℝ ↦ (-τ * r ^ 2 + τ ^ 3 * r ^ 4) / (τ * r ^ 2)) =ᶠ[𝓝[>] 0]
        (fun τ : ℝ ↦ -1 + τ ^ 2 * r ^ 2) := by
      filter_upwards [eventually_mem_nhdsWithin] with τ (hτpos : 0 < τ)
      field_simp [hτpos.ne', hr.ne']
    rw [tendsto_congr' hrew]
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
      ((((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).pow 2).mul_const (r ^ 2))
  rw [show (fun τ : ℝ ↦ bgkEigenvalue r τ / (τ * r ^ 2)) = fun τ : ℝ ↦
      (bgkEigenvalue r τ - (-τ * r ^ 2 + τ ^ 3 * r ^ 4)) / (τ * r ^ 2) +
        (-τ * r ^ 2 + τ ^ 3 * r ^ 4) / (τ * r ^ 2) by ext τ; ring]
  simpa using herr.add hmain

end Papers.arxiv_2601_15259
end
end
