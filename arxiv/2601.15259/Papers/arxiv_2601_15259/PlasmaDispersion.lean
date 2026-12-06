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

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2601_15259.BGKModel

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Plasma Dispersion Function, Analytic Branches, ODE, and Integral Representations

Cauchy integral and error-function branches $Z, Z^{\pm}$ of the plasma dispersion function,
symmetries, complex ODE $Z' = -1 - \zeta Z$, Laplace/Fourier-Gaussian representation, and Cauchy
integral agreement off the real axis for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.plasmaDispersionIntegral`,
  `Papers.arxiv_2601_15259.plasmaDispersionBranchPos`,
  `Papers.arxiv_2601_15259.plasmaDispersionBranchNeg`,
  `Papers.arxiv_2601_15259.plasmaDispersion`: integral and explicit error-function forms.
* `Papers.arxiv_2601_15259.hasDerivAt_plasmaDispersionBranchPos`,
  `Papers.arxiv_2601_15259.hasDerivAt_plasmaDispersionBranchNeg`,
  `Papers.arxiv_2601_15259.hasDerivAt_plasmaDispersion`: complex ODE $Z' = -1 - \zeta Z$ and
  entire analyticity of $Z^\pm$.
* `Papers.arxiv_2601_15259.integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq`,
  `Papers.arxiv_2601_15259.integral_Ioi_real_exp_mul_sub_half_sq`,
  `Papers.arxiv_2601_15259.plasmaDispersionBranchPos_eq_I_mul_integral`,
  `Papers.arxiv_2601_15259.plasmaDispersion_eq_integral`: Gaussian half-line integrals,
  Laplace/Gaussian representation, and Cauchy integral agreement off the real axis.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 2.2
  (`\label{defZ}`,
  lines 130--150).

## Formalization Notes

* None in this module (asymptotics, roots, and Figure 2 erratum are covered in
  `PlasmaDispersionAsymptotics.lean` and `PlasmaDispersionRoots.lean`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Plasma Dispersion Integral, Branches, and Basic Identities -/

/-- Cauchy integral form of the plasma dispersion function
$Z(\zeta) = (2\pi)^{-1/2} \int_{\mathbb{R}} \frac{e^{-v^2/2}}{v - \zeta}\,dv$. -/
def plasmaDispersionIntegral (ζ : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)
theorem plasmaDispersionIntegral_def : plasmaDispersionIntegral = fun ζ : ℂ ↦
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ) := (rfl)
theorem plasmaDispersionIntegral_apply (ζ : ℂ) : plasmaDispersionIntegral ζ =
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ) := (rfl)

/-- Entire upper-half-plane branch
$Z^+(\zeta) = \mathrm{i}\sqrt{\pi/2}\,e^{-\zeta^2/2}
(1 - \mathrm{erf}(-\mathrm{i}\zeta/\sqrt{2}))$. -/
def plasmaDispersionBranchPos (ζ : ℂ) : ℂ :=
  Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
    (1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ)))
theorem plasmaDispersionBranchPos_def : plasmaDispersionBranchPos = fun ζ : ℂ ↦
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      (1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)
theorem plasmaDispersionBranchPos_apply (ζ : ℂ) : plasmaDispersionBranchPos ζ =
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      (1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)

/-- Entire lower-half-plane branch
$Z^-(\zeta) = \mathrm{i}\sqrt{\pi/2}\,e^{-\zeta^2/2}
(-1 - \mathrm{erf}(-\mathrm{i}\zeta/\sqrt{2}))$. -/
def plasmaDispersionBranchNeg (ζ : ℂ) : ℂ :=
  Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
    (-1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ)))
theorem plasmaDispersionBranchNeg_def : plasmaDispersionBranchNeg = fun ζ : ℂ ↦
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      (-1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)
theorem plasmaDispersionBranchNeg_apply (ζ : ℂ) : plasmaDispersionBranchNeg ζ =
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      (-1 - Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)

/-- Plasma dispersion function $Z(\zeta)$ with signum branch selector in $\mathrm{Im}\,\zeta$. -/
def plasmaDispersion (ζ : ℂ) : ℂ :=
  Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
    ((if 0 < ζ.im then 1 else if ζ.im < 0 then -1 else 0 : ℂ) -
      Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ)))
theorem plasmaDispersion_def : plasmaDispersion = fun ζ : ℂ ↦
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      ((if 0 < ζ.im then 1 else if ζ.im < 0 then -1 else 0 : ℂ) -
        Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)
theorem plasmaDispersion_apply (ζ : ℂ) : plasmaDispersion ζ =
    Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      ((if 0 < ζ.im then 1 else if ζ.im < 0 then -1 else 0 : ℂ) -
        Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ))) := (rfl)

@[simp] theorem plasmaDispersion_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    plasmaDispersion ζ = plasmaDispersionBranchPos ζ := by
  rw [plasmaDispersion_apply, plasmaDispersionBranchPos_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hζ h]
@[simp] theorem plasmaDispersion_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    plasmaDispersion ζ = plasmaDispersionBranchNeg ζ := by
  rw [plasmaDispersion_apply, plasmaDispersionBranchNeg_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd hζ (lt_asymm h), ite_eq_left_iff.mpr fun h ↦ absurd hζ h]
/-- Real-axis reduction of `plasmaDispersion` when $\mathrm{Im}\,\zeta = 0$. -/
theorem plasmaDispersion_of_im_eq_zero {ζ : ℂ} (hζ : ζ.im = 0) :
    plasmaDispersion ζ = -Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
      Complex.erf (-Complex.I * ζ / (Real.sqrt 2 : ℂ)) := by rw [plasmaDispersion_apply, hζ]; simp
@[simp] theorem plasmaDispersionBranchPos_zero :
    plasmaDispersionBranchPos 0 = Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) := by
  rw [plasmaDispersionBranchPos_apply]; simp
@[simp] theorem plasmaDispersionBranchNeg_zero :
    plasmaDispersionBranchNeg 0 = -Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) := by
  rw [plasmaDispersionBranchNeg_apply]; simp
@[simp] theorem plasmaDispersion_zero : plasmaDispersion 0 = 0 := by
  rw [plasmaDispersion_of_im_eq_zero Complex.zero_im]; simp

/-- Symmetry $Z^-(\zeta) = -Z^+(-\zeta)$ relating the two entire branches. -/
theorem plasmaDispersionBranchNeg_eq_neg_comp_neg (ζ : ℂ) :
    plasmaDispersionBranchNeg ζ = -plasmaDispersionBranchPos (-ζ) := by
  rw [plasmaDispersionBranchNeg_apply, plasmaDispersionBranchPos_apply, neg_sq,
    show -Complex.I * -ζ / (Real.sqrt 2 : ℂ) = -(-Complex.I * ζ / (Real.sqrt 2 : ℂ)) by ring,
    Complex.erf_neg]; ring
/-- Dual symmetry $Z^+(\zeta) = -Z^-(-\zeta)$ between the two entire branches. -/
theorem plasmaDispersionBranchPos_eq_neg_branchNeg_neg (ζ : ℂ) :
    plasmaDispersionBranchPos ζ = -plasmaDispersionBranchNeg (-ζ) := by
  simpa using congrArg Neg.neg (plasmaDispersionBranchNeg_eq_neg_comp_neg (-ζ)).symm

private lemma two_mul_sqrt_pi_div_two :
    2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (Real.pi / 2)), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1; ring

/-- Jump relation $Z^+(\zeta) - Z^-(\zeta) = \mathrm{i}\sqrt{2\pi}\,e^{-\zeta^2/2}$. -/
theorem plasmaDispersionBranchPos_sub_branchNeg (ζ : ℂ) :
    plasmaDispersionBranchPos ζ - plasmaDispersionBranchNeg ζ =
      Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2) := by
  rw [plasmaDispersionBranchPos_apply, plasmaDispersionBranchNeg_apply, ← two_mul_sqrt_pi_div_two]
  push_cast; ring
/-- Reflection-jump identity $Z^+(\zeta) = -Z^+(-\zeta) +
\mathrm{i}\sqrt{2\pi}\,e^{-\zeta^2/2}$. -/
theorem plasmaDispersionBranchPos_eq_neg_comp_neg_add (ζ : ℂ) :
    plasmaDispersionBranchPos ζ = -plasmaDispersionBranchPos (-ζ) +
      Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2) := by
  rw [← plasmaDispersionBranchNeg_eq_neg_comp_neg, ← plasmaDispersionBranchPos_sub_branchNeg]
  ring

/-! ### 2. Symmetries, Analyticity, and Complex Differential Equation -/

private lemma erf_conj (z : ℂ) : Complex.erf (star z) = star (Complex.erf z) := by
  have hs := (Complex.hasSum_erf z).map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
  rw [Complex.star_def]; exact (Complex.hasSum_erf (star z)).unique <|
    hs.congr_fun fun _ ↦ by simp [Complex.conj_ofReal, h2]

private lemma star_cexp_neg_half_sq (z : ℂ) :
    star (Complex.exp (-z ^ 2 / 2)) = Complex.exp (-(star z) ^ 2 / 2) := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
  rw [Complex.star_def, ← Complex.exp_conj]; simp [h2]

/-- Odd symmetry $Z(-\zeta) = -Z(\zeta)$ on all of $\mathbb{C}$. -/
theorem plasmaDispersion_neg (ζ : ℂ) : plasmaDispersion (-ζ) = -plasmaDispersion ζ := by
  rw [plasmaDispersion_apply, plasmaDispersion_apply, Complex.neg_im, neg_sq,
    show -Complex.I * -ζ / (Real.sqrt 2 : ℂ) = -(-Complex.I * ζ / (Real.sqrt 2 : ℂ)) by ring,
    Complex.erf_neg]; split_ifs <;> first | linarith | ring
/-- Conjugation symmetry $(Z^+(\zeta))^* = Z^-(\zeta^*)$ for all $\zeta \in \mathbb{C}$. -/
theorem plasmaDispersionBranchPos_conj (ζ : ℂ) :
    star (plasmaDispersionBranchPos ζ) = plasmaDispersionBranchNeg (star ζ) := by
  have h1 : star (-Complex.I * ζ / (Real.sqrt 2 : ℂ)) =
      -(-Complex.I * star ζ / (Real.sqrt 2 : ℂ)) := by simp; ring
  rw [plasmaDispersionBranchPos_apply, plasmaDispersionBranchNeg_apply, star_mul, star_mul,
    star_mul, star_sub, star_one, ← erf_conj, h1, Complex.erf_neg, star_cexp_neg_half_sq]
  simp [Complex.conj_ofReal]; ring
/-- Conjugation symmetry $(Z^-(\zeta))^* = Z^+(\zeta^*)$ for all $\zeta \in \mathbb{C}$. -/
theorem plasmaDispersionBranchNeg_conj (ζ : ℂ) :
    star (plasmaDispersionBranchNeg ζ) = plasmaDispersionBranchPos (star ζ) := by
  simpa using (congrArg star (plasmaDispersionBranchPos_conj (star ζ))).symm
/-- Conjugation symmetry $Z(\zeta^*) = (Z(\zeta))^*$ for all $\zeta \in \mathbb{C}$. -/
theorem plasmaDispersion_conj (ζ : ℂ) :
    plasmaDispersion (star ζ) = star (plasmaDispersion ζ) := by
  rcases lt_trichotomy ζ.im 0 with h | h | h
  · rw [plasmaDispersion_of_im_pos (by simp [h]), plasmaDispersion_of_im_neg h,
      plasmaDispersionBranchNeg_conj]
  · have h1 : star (-Complex.I * ζ / (Real.sqrt 2 : ℂ)) =
        -(-Complex.I * star ζ / (Real.sqrt 2 : ℂ)) := by simp; ring
    rw [plasmaDispersion_of_im_eq_zero (by simp [h]), plasmaDispersion_of_im_eq_zero h, star_mul,
      star_mul, star_mul, ← erf_conj, h1, Complex.erf_neg, star_cexp_neg_half_sq]
    simp [Complex.conj_ofReal]; ring
  · rw [plasmaDispersion_of_im_neg (by simp [h]), plasmaDispersion_of_im_pos h,
      plasmaDispersionBranchPos_conj]

/-- Complex ODE $(Z^+)'(\zeta) = -1 - \zeta\,Z^+(\zeta)$ everywhere on $\mathbb{C}$. -/
theorem hasDerivAt_plasmaDispersionBranchPos (ζ : ℂ) :
    HasDerivAt plasmaDispersionBranchPos (-1 - ζ * plasmaDispersionBranchPos ζ) ζ := by
  let c : ℂ := Complex.I * (Real.sqrt (Real.pi / 2) : ℂ)
  let e : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2 / 2)
  let g : ℂ → ℂ := fun z ↦ 1 - Complex.erf (-Complex.I * z / (Real.sqrt 2 : ℂ))
  have he : HasDerivAt e (-ζ * e ζ) ζ :=
    ((hasDerivAt_pow 2 ζ).neg.div_const (2 : ℂ)).cexp.congr_deriv (by norm_num; ring)
  have harg : HasDerivAt (fun z : ℂ ↦ -Complex.I * z / (Real.sqrt 2 : ℂ))
      (-Complex.I / (Real.sqrt 2 : ℂ)) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (-Complex.I)).div_const (Real.sqrt 2 : ℂ)
  have hsq : -(-Complex.I * ζ / (Real.sqrt 2 : ℂ)) ^ 2 = ζ ^ 2 / 2 := by
    rw [div_pow, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    push_cast; ring
  have hg : HasDerivAt g (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (ζ ^ 2 / 2) *
      (-Complex.I / (Real.sqrt 2 : ℂ)))) ζ := by
    simpa only [g, Function.comp_def, hsq] using
      ((Complex.hasDerivAt_erf _).comp ζ harg).const_sub 1
  have hs : Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi / Real.sqrt 2) = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [Real.sq_sqrt zero_le_two]
  have hconst : c * ((2 / Real.sqrt Real.pi : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ))) = 1 := by
    calc c * ((2 / Real.sqrt Real.pi : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ)))
        = (-Complex.I * Complex.I) *
            ((Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi / Real.sqrt 2) : ℝ) : ℂ) := by
          dsimp only [c]; push_cast; ring
      _ = 1 := by rw [hs]; simp
  have hcancel : e ζ * Complex.exp (ζ ^ 2 / 2) = 1 := by
    dsimp only [e]; rw [← Complex.exp_add]
    rw [show -ζ ^ 2 / 2 + ζ ^ 2 / 2 = 0 by ring, Complex.exp_zero]
  rw [show plasmaDispersionBranchPos = fun z ↦ c * (e z * g z) from funext fun z ↦ by
    dsimp only [c, e, g]; rw [plasmaDispersionBranchPos_apply]; ring]
  refine ((he.mul hg).const_mul c).congr_deriv ?_
  rw [show c * (-ζ * e ζ * g ζ + e ζ * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (ζ ^ 2 / 2) *
      (-Complex.I / (Real.sqrt 2 : ℂ)))) = -(c * ((2 / Real.sqrt Real.pi : ℂ) *
      (-Complex.I / (Real.sqrt 2 : ℂ))) * (e ζ * Complex.exp (ζ ^ 2 / 2))) -
      ζ * (c * (e ζ * g ζ)) by ring, hconst, hcancel, mul_one]

/-- Complex ODE $(Z^-)'(\zeta) = -1 - \zeta\,Z^-(\zeta)$ everywhere on $\mathbb{C}$. -/
theorem hasDerivAt_plasmaDispersionBranchNeg (ζ : ℂ) :
    HasDerivAt plasmaDispersionBranchNeg (-1 - ζ * plasmaDispersionBranchNeg ζ) ζ := by
  rw [show plasmaDispersionBranchNeg = fun z ↦ -plasmaDispersionBranchPos (-z) from
    funext plasmaDispersionBranchNeg_eq_neg_comp_neg]
  exact ((hasDerivAt_plasmaDispersionBranchPos (-ζ)).comp ζ (hasDerivAt_neg ζ)).neg.congr_deriv
    (by ring)
theorem differentiable_plasmaDispersionBranchPos : Differentiable ℂ plasmaDispersionBranchPos :=
  fun ζ ↦ (hasDerivAt_plasmaDispersionBranchPos ζ).differentiableAt
theorem differentiable_plasmaDispersionBranchNeg : Differentiable ℂ plasmaDispersionBranchNeg :=
  fun ζ ↦ (hasDerivAt_plasmaDispersionBranchNeg ζ).differentiableAt
theorem analyticOnNhd_plasmaDispersionBranchPos :
    AnalyticOnNhd ℂ plasmaDispersionBranchPos Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr differentiable_plasmaDispersionBranchPos
theorem analyticOnNhd_plasmaDispersionBranchNeg :
    AnalyticOnNhd ℂ plasmaDispersionBranchNeg Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr differentiable_plasmaDispersionBranchNeg
theorem deriv_plasmaDispersionBranchPos (ζ : ℂ) :
    deriv plasmaDispersionBranchPos ζ = -1 - ζ * plasmaDispersionBranchPos ζ :=
  (hasDerivAt_plasmaDispersionBranchPos ζ).deriv
theorem deriv_plasmaDispersionBranchNeg (ζ : ℂ) :
    deriv plasmaDispersionBranchNeg ζ = -1 - ζ * plasmaDispersionBranchNeg ζ :=
  (hasDerivAt_plasmaDispersionBranchNeg ζ).deriv
/-- Off the real axis, `plasmaDispersion` satisfies $Z'(\zeta) = -1 - \zeta\,Z(\zeta)$. -/
theorem hasDerivAt_plasmaDispersion {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    HasDerivAt plasmaDispersion (-1 - ζ * plasmaDispersion ζ) ζ := by
  rcases hζ.lt_or_gt with h | h
  · rw [plasmaDispersion_of_im_neg h]
    exact (hasDerivAt_plasmaDispersionBranchNeg ζ).congr_of_eventuallyEq <| eventually_of_mem
      ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds h)
      fun _ hz ↦ plasmaDispersion_of_im_neg hz
  · rw [plasmaDispersion_of_im_pos h]
    exact (hasDerivAt_plasmaDispersionBranchPos ζ).congr_of_eventuallyEq <| eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h)
      fun _ hz ↦ plasmaDispersion_of_im_pos hz
theorem deriv_plasmaDispersion {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    deriv plasmaDispersion ζ = -1 - ζ * plasmaDispersion ζ :=
  (hasDerivAt_plasmaDispersion hζ).deriv

/-! ### 3. Laplace/Fourier-Gaussian Representation and Cauchy Integral Agreement -/

private lemma re_I_mul_sub_half_sq (ζ : ℂ) (r : ℝ) :
    (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2).re = -ζ.im * r - r ^ 2 / 2 := by
  rw [Complex.sub_re, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, mul_comm ζ (r : ℂ), Complex.im_ofReal_mul, ← Complex.ofReal_pow,
    Complex.div_ofNat_re, Complex.ofReal_re]; ring

private lemma continuous_cexp_I_mul_sub_half_sq (ζ : ℂ) :
    Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) :=
  Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).sub
    ((Complex.continuous_ofReal.pow 2).div_const 2))

private lemma ofReal_setIntegral_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    ((∫ r in Set.Ioi (0 : ℝ), f r : ℝ) : ℂ) = ∫ r in Set.Ioi (0 : ℝ), (f r : ℂ) :=
  (Complex.ofRealCLM.integral_comp_comm hf).symm

private lemma integrableOn_rpow_half_sq_dom (k : ℕ) (B : ℝ) : IntegrableOn
    (fun r : ℝ ↦ Real.exp (B ^ 2) * (r ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * r ^ 2)))
    (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < k)).const_mul _

private lemma norm_pow_mul_cexp_I_mul_sub_half_sq_le (k : ℕ) (ζ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) ^ k * Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)‖ ≤
      Real.exp (ζ.im ^ 2) * (r ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * r ^ 2)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp,
    re_I_mul_sub_half_sq, ← Real.rpow_natCast r k, mul_comm (Real.exp (ζ.im ^ 2)), mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [sq_nonneg (r / 2 - (-ζ.im))])) (Real.rpow_nonneg hr _)

/-- Integrability of $r^k \exp(\mathrm{i}\zeta r - r^2/2)$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq (k : ℕ) (ζ : ℂ) :
    IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ k *
      Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) (Set.Ioi 0) :=
  (integrableOn_rpow_half_sq_dom k ζ.im).mono' ((Complex.continuous_ofReal.pow k).mul
    (continuous_cexp_I_mul_sub_half_sq ζ)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
      norm_pow_mul_cexp_I_mul_sub_half_sq_le k ζ (le_of_lt hr))

private lemma integrableOn_Ioi_cexp_I_mul_sub_half_sq (ζ : ℂ) :
    IntegrableOn (fun r : ℝ ↦
      Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) (Set.Ioi 0) := by
  simpa using integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 0 ζ

private lemma hasDerivAt_integral_Ioi_cexp_I_mul_sub_half_sq (ζ₀ : ℂ) : HasDerivAt
    (fun ζ : ℂ ↦ ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2))
    (∫ r in Set.Ioi (0 : ℝ), Complex.I * (r : ℂ) *
      Complex.exp (Complex.I * ζ₀ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) ζ₀ := by
  let B : ℝ := ‖ζ₀‖ + 1
  let F : ℂ → ℝ → ℂ := fun ζ r ↦ Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := F) (F' := fun ζ r ↦ Complex.I * (r : ℂ) * F ζ r) (ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ ↦ (continuous_cexp_I_mul_sub_half_sq ζ).aestronglyMeasurable)
    (integrableOn_Ioi_cexp_I_mul_sub_half_sq ζ₀) (((continuous_const.mul
      Complex.continuous_ofReal).mul (continuous_cexp_I_mul_sub_half_sq ζ₀)).aestronglyMeasurable)
    ?_ (integrableOn_rpow_half_sq_dom 1 B) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr ζ hζ
    have hr0 : 0 ≤ r := le_of_lt (Set.mem_Ioi.mp hr)
    have hζB : |ζ.im| ≤ B := (Complex.abs_im_le_norm ζ).trans <|
      (norm_le_norm_sub_add ζ ζ₀).trans (by linarith [mem_ball_iff_norm.mp hζ])
    have him : -ζ.im * r ≤ B * r :=
      mul_le_mul_of_nonneg_right (neg_le.mp (neg_le_of_abs_le hζB)) hr0
    dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, Complex.norm_exp, re_I_mul_sub_half_sq]
    rw [Nat.cast_one, Real.rpow_one, mul_comm (Real.exp (B ^ 2)), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r / 2 - B)])) hr0
  · refine Eventually.of_forall fun r ζ _ ↦ ?_
    have harg : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (r : ℂ) - (r : ℂ) ^ 2 / 2)
        (Complex.I * (r : ℂ)) ζ := by
      simpa using (((hasDerivAt_id ζ).const_mul Complex.I).mul_const (r : ℂ)).sub_const
        ((r : ℂ) ^ 2 / 2)
    simpa [F, mul_comm (Complex.I * (r : ℂ))] using harg.cexp

/-- Half-line Gaussian moment identity
$\int_0^\infty e^{y r - r^2 / 2}\,dr = \sqrt{\pi/2}\,e^{y^2/2}(1 + \mathrm{erf}(y/\sqrt{2}))$. -/
theorem integral_Ioi_real_exp_mul_sub_half_sq (y : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (y * r - r ^ 2 / 2) = Real.sqrt (Real.pi / 2) *
      Real.exp (y ^ 2 / 2) * (1 + TauCeti.Real.erf (y / Real.sqrt 2)) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hshift : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-((r - y) / Real.sqrt 2) ^ 2) =
      ∫ w in Set.Ioi (-y), Real.exp (-(w / Real.sqrt 2) ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      show (fun r : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-((s - y) / Real.sqrt 2)
        ^ 2)) r) = fun r ↦ (Set.Ioi (-y)).indicator (fun w ↦ Real.exp (-(w / Real.sqrt 2) ^ 2))
        (r + (-y)) by ext r; by_cases hr : 0 < r <;> simp [hr, ← sub_eq_add_neg],
      integral_add_right_eq_self]
  have hscale : ∫ w in Set.Ioi (-y), Real.exp (-(w / Real.sqrt 2) ^ 2) =
      Real.sqrt 2 * ∫ u in Set.Ioi (-y / Real.sqrt 2), Real.exp (-u ^ 2) := by
    have hc := integral_comp_mul_right_Ioi (fun w : ℝ ↦ Real.exp (-(w / Real.sqrt 2) ^ 2))
      (-y / Real.sqrt 2) h2
    simp only [div_mul_cancel₀ _ h2.ne', mul_div_cancel_right₀ _ h2.ne', smul_eq_mul] at hc
    rw [hc, mul_inv_cancel_left₀ h2.ne']
  have hcomp : (fun r : ℝ ↦ Real.exp (y * r - r ^ 2 / 2)) =
      fun r ↦ Real.exp (y ^ 2 / 2) * Real.exp (-((r - y) / Real.sqrt 2) ^ 2) := by
    ext r; rw [← Real.exp_add]; congr 1; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  have hsqrt : Real.sqrt 2 * (Real.sqrt Real.pi / 2) = Real.sqrt (Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le]; field_simp [h2.ne']; rw [Real.sq_sqrt zero_le_two]
  rw [hcomp, integral_const_mul, hshift, hscale, TauCeti.Real.integral_Ioi_exp_neg_sq, neg_div,
    TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def,
    show Real.exp (y ^ 2 / 2) * (Real.sqrt 2 * (Real.sqrt Real.pi / 2 *
      (2 - (1 - TauCeti.Real.erf (y / Real.sqrt 2))))) = Real.sqrt 2 * (Real.sqrt Real.pi / 2) *
      Real.exp (y ^ 2 / 2) * (1 + TauCeti.Real.erf (y / Real.sqrt 2)) by ring, hsqrt]

private lemma integrableOn_Ioi_rexp_mul_sub_half_sq (y : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (y * r - r ^ 2 / 2)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 0 (-(y : ℂ) * Complex.I)).norm
    (fun _ _ ↦ by rw [pow_zero, one_mul, Complex.norm_exp, re_I_mul_sub_half_sq]; simp)
    measurableSet_Ioi

private lemma integral_Ioi_cexp_I_mul_ofReal (y : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (Complex.I * (y : ℂ)) * (r : ℂ) -
      (r : ℂ) ^ 2 / 2) =
      ((∫ r in Set.Ioi (0 : ℝ), Real.exp ((-y) * r - r ^ 2 / 2) : ℝ) : ℂ) := by
  rw [ofReal_setIntegral_Ioi (integrableOn_Ioi_rexp_mul_sub_half_sq (-y))]
  congr 1; ext r; rw [Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp

/-- Laplace/Fourier-Gaussian integral representation for all $\zeta \in \mathbb{C}$:
$Z^+(\zeta) = \mathrm{i} \int_0^\infty e^{\mathrm{i}\zeta r - r^2 / 2}\,dr$. -/
theorem plasmaDispersionBranchPos_eq_I_mul_integral (ζ : ℂ) :
    plasmaDispersionBranchPos ζ = Complex.I *
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2) := by
  let F : ℂ → ℂ := fun z ↦ Complex.I *
    ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  have hF_ana : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_univ_iff_differentiable.mpr fun z ↦
    ((hasDerivAt_integral_Ioi_cexp_I_mul_sub_half_sq z).const_mul Complex.I).differentiableAt
  have him : ∀ y : ℝ, plasmaDispersionBranchPos (Complex.I * (y : ℂ)) =
      F (Complex.I * (y : ℂ)) := fun y ↦ by
    have harg : -Complex.I * (Complex.I * (y : ℂ)) / (Real.sqrt 2 : ℂ) =
        ((y / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, show -Complex.I * (Complex.I * (y : ℂ)) / (Real.sqrt 2 : ℂ) =
        (-Complex.I * Complex.I) * (y : ℂ) / (Real.sqrt 2 : ℂ) by ring]; simp
    have hexp : Complex.exp (-(Complex.I * (y : ℂ)) ^ 2 / 2) = (Real.exp ((-y) ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; rw [mul_pow, Complex.I_sq]; push_cast; ring
    dsimp only [F]; rw [plasmaDispersionBranchPos_apply, integral_Ioi_cexp_I_mul_ofReal y,
      integral_Ioi_real_exp_mul_sub_half_sq (-y), harg, Complex.erf_ofReal,
      show -y / Real.sqrt 2 = -(y / Real.sqrt 2) by ring, TauCeti.Real.erf_neg, hexp]
    push_cast; ring
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun n : ℕ ↦ Complex.I * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using Tendsto.const_mul Complex.I ((Complex.continuous_ofReal.tendsto 0).comp h0),
      Eventually.of_forall fun _ ↦
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))⟩
  exact analyticOnNhd_plasmaDispersionBranchPos.eqOn_of_preconnected_of_frequently_eq hF_ana
    isPreconnected_univ (Set.mem_univ 0)
    (ht.frequently (Eventually.of_forall fun n : ℕ ↦ him ((n : ℝ) + 1)⁻¹).frequently)
    (Set.mem_univ ζ)

/-- Integrability of $v \mapsto e^{-v^2/2} / (v - \zeta)$ on $\mathbb{R}$ when
$\mathrm{Im}\,\zeta \neq 0$. -/
theorem integrable_cexp_neg_half_sq_div {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    Integrable (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |ζ.im|⁻¹).mono'
    ((continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).div
      (continuous_ofReal.sub continuous_const) fun v hsub ↦
        hζ (by simpa using (congrArg Complex.im (sub_eq_zero.mp hsub)).symm)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hnorm : |ζ.im| ≤ ‖(v : ℂ) - ζ‖ :=
    (show |((v : ℂ) - ζ).im| = |ζ.im| by simp [abs_neg]) ▸ Complex.abs_im_le_norm ((v : ℂ) - ζ)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv,
    mul_comm, show -v ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hζ) hnorm) (Real.exp_pos _).le

/-- Odd symmetry $Z_{\mathrm{int}}(-\zeta) = -Z_{\mathrm{int}}(\zeta)$ of the Cauchy integral. -/
theorem plasmaDispersionIntegral_neg (ζ : ℂ) :
    plasmaDispersionIntegral (-ζ) = -plasmaDispersionIntegral ζ := by
  rw [plasmaDispersionIntegral_apply, plasmaDispersionIntegral_apply, ← mul_neg]; congr 1
  rw [← integral_neg, ← integral_neg_eq_self
    (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - (-ζ))) volume]
  congr 1; ext v; rw [neg_sq]; push_cast
  rw [show (-(v : ℂ) - (-ζ)) = -((v : ℂ) - ζ) by ring, div_neg]

/-- Conjugation symmetry $Z_{\mathrm{int}}(\zeta^*) = (Z_{\mathrm{int}}(\zeta))^*$. -/
theorem plasmaDispersionIntegral_conj (ζ : ℂ) :
    plasmaDispersionIntegral (star ζ) = star (plasmaDispersionIntegral ζ) := by
  have hc : star ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by simp [Complex.conj_ofReal]
  rw [plasmaDispersionIntegral_apply, plasmaDispersionIntegral_apply, star_mul, mul_comm, hc]
  congr 1; by_cases hi : Integrable (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ))
  · have heq : (starRingEnd ℂ) (∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) =
        ∫ v : ℝ, (starRingEnd ℂ) ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi).symm
    rw [Complex.star_def, heq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [map_div₀, map_sub, Complex.conj_ofReal])
  · have hi' : ¬ Integrable (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - star ζ)) := by
      intro h; refine hi ((Complex.conjCLE.toContinuousLinearMap.integrable_comp h).congr
        (Eventually.of_forall fun v ↦ ?_))
      change star ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - star ζ)) = _
      rw [star_div₀, star_sub, star_star, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
    rw [integral_undef hi, integral_undef hi', star_zero]

private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-c * r)) (Set.Ioi 0) := by
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ c⁻¹ * Real.exp (-c * s)) (-Real.exp (-c * r)) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) r := by
      simpa using (hasDerivAt_id' r).const_mul (-c)
    convert (hlin.exp.const_mul c⁻¹) using 1
    field_simp [hc.ne']
  simpa using (integrableOn_Ioi_deriv_of_nonpos' (a := (0 : ℝ)) hderiv
    (fun r _ ↦ neg_nonpos.mpr (Real.exp_pos _).le) (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul c⁻¹)).neg

private lemma inv_sub_eq_I_mul_integral_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) (v : ℝ) :
    1 / ((v : ℂ) - ζ) = Complex.I *
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (ζ - (v : ℂ)) * (r : ℂ)) := by
  let a : ℂ := Complex.I * (ζ - (v : ℂ))
  have ha_re : a.re < 0 := by simpa [a, Complex.mul_re] using hζ
  have ha_ne : a ≠ 0 := fun h ↦ by linarith [show a.re = 0 by rw [h]; simp]
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ a⁻¹ * Complex.exp (a * (s : ℂ)))
      (Complex.exp (a * (r : ℂ))) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul a
    convert (hlin.cexp.const_mul a⁻¹) using 1; field_simp [ha_ne]
  have htend : Tendsto (fun r : ℝ ↦ a⁻¹ * Complex.exp (a * (r : ℂ))) atTop (𝓝 0) := by
    rw [← mul_zero a⁻¹]; refine Tendsto.const_mul _ (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    rw [show (fun r : ℝ ↦ ‖Complex.exp (a * (r : ℂ))‖) = fun r ↦ Real.exp (a.re * r) from
      funext fun r ↦ by rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha_re)
  have hint_exp : IntegrableOn (fun r : ℝ ↦ Complex.exp (a * (r : ℂ))) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul (neg_pos.mpr ha_re)).mono' (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, neg_neg, mul_comm])
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp htend
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at hval
  rw [hval]
  have hvζ : (v : ℂ) - ζ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hIζ : ζ - (v : ℂ) ≠ 0 := fun h ↦ hvζ (by rw [← neg_sub, h, neg_zero])
  dsimp only [a]; field_simp [hvζ, hIζ]; simp

/-- Cauchy integral agreement $Z_{\mathrm{int}}(\zeta) = Z^+(\zeta)$ on
$\mathrm{Im}\,\zeta > 0$. -/
theorem plasmaDispersionIntegral_eq_branchPos {ζ : ℂ} (hζ : 0 < ζ.im) :
    plasmaDispersionIntegral ζ = plasmaDispersionBranchPos ζ := by
  let μ : Measure ℝ := volume; let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℂ := fun v r ↦
    (Real.exp (-v ^ 2 / 2) : ℂ) * Complex.exp (Complex.I * (ζ - (v : ℂ)) * (r : ℂ))
  have hv : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) μ :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun v ↦ by ring_nf)
  have hcont : Continuous (Function.uncurry F) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (continuous_const.sub
        (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp continuous_snd)))
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) :=
    (hv.mul_prod (integrableOn_Ioi_exp_neg_mul hζ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry, F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [Complex.norm_exp, show (Complex.I * (ζ - (p.1 : ℂ)) * (p.2 : ℂ)).re = -ζ.im * p.2 by
            simp [Complex.mul_re]])
  have hlhs : ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ) =
      Complex.I * ∫ v : ℝ, ∫ r in Set.Ioi (0 : ℝ), F v r := by
    rw [← integral_const_mul]; congr 1; ext v
    rw [div_eq_mul_one_div, inv_sub_eq_I_mul_integral_Ioi hζ v, mul_left_comm _ Complex.I,
      ← integral_const_mul]
  have hrhs : ∫ r in Set.Ioi (0 : ℝ), ∫ v : ℝ, F v r = (Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2) := by
    rw [← integral_const_mul]; congr 1; ext r
    have hgauss := fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) (-(r : ℂ))
    have hrew : (fun v : ℝ ↦ F v r) = fun v : ℝ ↦ Complex.exp (Complex.I * ζ * (r : ℂ)) *
        (Complex.exp (Complex.I * (-(r : ℂ)) * (v : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2)) := by
      ext v; dsimp only [F]; rw [Complex.ofReal_exp]; simp_rw [← Complex.exp_add]; congr 1
      push_cast; ring
    have hsq : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow Real.two_pi_pos.le, ← Real.sqrt_eq_rpow]
    rw [hrew, integral_const_mul, hgauss, hsq,
      show -(-(r : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)) = -((r : ℂ) ^ 2 / 2) by ring, ← mul_assoc,
      mul_comm (Complex.exp (Complex.I * ζ * (r : ℂ))), mul_assoc, ← Complex.exp_add,
      ← sub_eq_add_neg]
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  rw [plasmaDispersionIntegral_apply, hlhs, integral_integral_swap hF_int, hrhs,
    mul_left_comm Complex.I, ← plasmaDispersionBranchPos_eq_I_mul_integral]; field_simp [hc]

/-- Cauchy integral agreement $Z_{\mathrm{int}}(\zeta) = Z^-(\zeta)$ on
$\mathrm{Im}\,\zeta < 0$. -/
theorem plasmaDispersionIntegral_eq_branchNeg {ζ : ℂ} (hζ : ζ.im < 0) :
    plasmaDispersionIntegral ζ = plasmaDispersionBranchNeg ζ := by
  rw [← neg_neg (plasmaDispersionIntegral ζ), ← plasmaDispersionIntegral_neg,
    plasmaDispersionIntegral_eq_branchPos (by simp [hζ] : 0 < (-ζ).im),
    ← plasmaDispersionBranchNeg_eq_neg_comp_neg]

/-- Agreement $Z(\zeta) = Z_{\mathrm{int}}(\zeta)$ everywhere off the real axis. -/
theorem plasmaDispersion_eq_integral {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    plasmaDispersion ζ = plasmaDispersionIntegral ζ := by
  rcases hζ.lt_or_gt with h | h
  · rw [plasmaDispersion_of_im_neg h, plasmaDispersionIntegral_eq_branchNeg h]
  · rw [plasmaDispersion_of_im_pos h, plasmaDispersionIntegral_eq_branchPos h]

end Papers.arxiv_2601_15259
end
end
