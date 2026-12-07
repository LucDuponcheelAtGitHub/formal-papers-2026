module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1,
   https://arxiv.org/abs/2603.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02354.PeriodicOseen

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Fourier Analysis of the Heat Kernel, Oseen Kernel, and Leray Divergence-Free Modes

This module computes the Fourier coefficients of the periodic heat kernel `periodicHeatKernel` and
the periodic Oseen tensor kernel `periodicOseenKernel` on `𝕋² = ℝ² / ℤ²`, establishes the exact
Fourier multiplier identity for the `L¹ → L²` periodic Oseen convolution operator `oseenConvL1T2`
(`Eq. (8)` / `eq:kernel-form`), proves that `oseenConvL1T2 t F` is distributionally divergence-free
(`IsDistributionalDivFreeT2`) for every `F ∈ L¹(𝕋²; ℝ^{2×2})` and `t > 0`, and shows that
constant `L²` velocity fields are distributionally divergence-free.

## Main declarations

* `Papers.arxiv_2603_02354.mFourier_neg_eq_exp_repVec2`:
  coordinate exponential representation of `UnitAddTorus.mFourier (-k)` via `repVec2`.
* `Papers.arxiv_2603_02354.fourierCoeff_periodicHeatKernel`:
  exact Fourier coefficient `exp(-4π² t |k|²)` of `periodicHeatKernel t`.
* `Papers.arxiv_2603_02354.fourierCoeff_periodicOseenKernel`:
  exact Fourier coefficient `(2π i k_l) exp(-4π² t |k|²) ℙ̂(k)_{jm}` of
  `periodicOseenKernel j m l t`.
* `Papers.arxiv_2603_02354.fourierCoeff_oseenConvL1T2`:
  Fourier-mode representation of `oseenConvL1T2 t F` (`Eq. (8)` / `eq:kernel-form`).
* `Papers.arxiv_2603_02354.isDistributionalDivFreeT2_oseenConvL1T2`,
  `Papers.arxiv_2603_02354.const_isDistributionalDivFreeT2`:
  distributional divergence-free property of the Oseen Duhamel integrand and of constant velocity
  fields on `𝕋²`.

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2.1–2.3):
  * `Eq. (5)` (`eq:NS-torus`), `Eq. (8)` (`eq:kernel-form`):
    `fourierCoeff_periodicHeatKernel`, `fourierCoeff_periodicOseenKernel`,
    `fourierCoeff_oseenConvL1T2`, `isDistributionalDivFreeT2_oseenConvL1T2`,
    `const_isDistributionalDivFreeT2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open Complex ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped ComplexConjugate ENNReal FourierTransform NNReal Real RealInnerProductSpace

private lemma norm_latticeVec2_sq_eq (k : Fin 2 → ℤ) :
    ‖latticeVec2 k‖ ^ 2 = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [latticeVec2_apply, Real.norm_eq_abs]

private lemma inner_latticeVec2_eq (k : Fin 2 → ℤ) (z : Vec2) :
    ⟪z, latticeVec2 k⟫ = ∑ j : Fin 2, z.ofLp j * (k j : ℝ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, latticeVec2_apply, mul_comm]

private lemma exp_neg_two_pi_I_inner_eq (k : Fin 2 → ℤ) (z : Vec2) :
    Complex.exp (-2 * Real.pi * Complex.I *
        ∑ j : Fin 2, ((k j : ℝ) : ℂ) * (z.ofLp j : ℂ)) =
      ((Real.cos (-2 * Real.pi * ⟪z, latticeVec2 k⟫) : ℝ) : ℂ) +
        ((Real.sin (-2 * Real.pi * ⟪z, latticeVec2 k⟫) : ℝ) : ℂ) * Complex.I := by
  have hsum : ∑ j : Fin 2, ((k j : ℝ) : ℂ) * (z.ofLp j : ℂ) =
      ((⟪z, latticeVec2 k⟫ : ℝ) : ℂ) := by
    rw [inner_latticeVec2_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hsum]
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((⟪z, latticeVec2 k⟫ : ℝ) : ℂ) =
      (((-2 * Real.pi * ⟪z, latticeVec2 k⟫ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Coordinate exponential representation of `UnitAddTorus.mFourier (-k)` via `repVec2`. -/
theorem mFourier_neg_eq_exp_repVec2 (k : Fin 2 → ℤ) (x : Torus2) :
    UnitAddTorus.mFourier (-k) x =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) := by
  rw [UnitAddTorus.mFourier]
  simp only [ContinuousMap.coe_mk, Pi.neg_apply]
  have hfac (j : Fin 2) :
      fourier (-k j) (x j) =
        Complex.exp (-2 * Real.pi * Complex.I * ((k j : ℝ) : ℂ) *
          ((repVec2 x).ofLp j : ℂ)) := by
    have hcoe : (((repVec2 x).ofLp j : ℝ) : UnitAddCircle) = x j := by
      rw [repVec2_apply]
      exact AddCircle.coe_equivIoc
    rw [← hcoe, fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [hfac, ← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mFourier_neg_eq_exp_repVec2_add_lattice (k n : Fin 2 → ℤ) (x : Torus2) :
    UnitAddTorus.mFourier (-k) x =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x + latticeVec2 n).ofLp j : ℂ)) := by
  rw [mFourier_neg_eq_exp_repVec2]
  have hdiff :
      -2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x + latticeVec2 n).ofLp j : ℂ) =
      (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) +
      ((-∑ j : Fin 2, k j * n j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsum :
        (∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x + latticeVec2 n).ofLp j : ℂ)) =
          (∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) +
            ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((n j : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [PiLp.add_apply, latticeVec2_apply, mul_add]
    rw [hsum]
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma integrable_cexp_neg_two_pi_I_smul_ofReal {g : Vec2 → ℝ}
    (hg : Integrable g volume) (k : Fin 2 → ℤ) :
    Integrable (fun z : Vec2 ↦
      Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) • (g z : ℂ)) volume := by
  have hc : Continuous (fun z : Vec2 ↦
      Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  exact (hg.ofReal.bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)).congr
    (ae_of_all _ fun z ↦ (smul_eq_mul _ _).symm)

private lemma periodize2D_real_fourier_integrand {f : Vec2 → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f volume) (k : Fin 2 → ℤ) :
    ((∫ x : Torus2, periodize2D f x *
        Real.cos (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) ∂μT2 : ℝ) : ℂ) +
      ((∫ x : Torus2, periodize2D f x *
          Real.sin (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) ∂μT2 : ℝ) : ℂ) * Complex.I =
      𝓕 (fun z : Vec2 ↦ (f z : ℂ)) (latticeVec2 k) := by
  let gRe : Vec2 → ℝ := fun z ↦ f z * Real.cos (-2 * Real.pi * ⟪z, latticeVec2 k⟫)
  let gIm : Vec2 → ℝ := fun z ↦ f z * Real.sin (-2 * Real.pi * ⟪z, latticeVec2 k⟫)
  have hgRe_meas : Measurable gRe :=
    hf_meas.mul (Real.continuous_cos.measurable.comp
      (measurable_const.mul (continuous_id.inner continuous_const).measurable))
  have hgIm_meas : Measurable gIm :=
    hf_meas.mul (Real.continuous_sin.measurable.comp
      (measurable_const.mul (continuous_id.inner continuous_const).measurable))
  have hgRe_int : Integrable gRe volume := by
    refine hf_int.norm.mono' hgRe_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hgIm_int : Integrable gIm volume := by
    refine hf_int.norm.mono' hgIm_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hae_fin : ∀ᵐ x ∂μT2,
      ∑' n : Fin 2 → ℤ, ENNReal.ofReal |f (repVec2 x + latticeVec2 n)| < ∞ := by
    refine ae_lt_top (Measurable.tsum fun n ↦
      (hf_meas.comp (measurable_repVec2.add measurable_const)).norm.ennreal_ofReal) ?_
    have hm_abs : Measurable (fun z : Vec2 ↦ ENNReal.ofReal |f z|) :=
      hf_meas.norm.ennreal_ofReal
    rw [lintegral_tsum_tile_eq hm_abs]
    have hfin : ∫⁻ z : Vec2, ‖f z‖ₑ < ∞ := hf_int.hasFiniteIntegral
    simpa only [Real.eNorm_eq_ofReal_abs] using hfin.ne
  have hcos_shift (x : Torus2) (n : Fin 2 → ℤ) :
      Real.cos (-2 * Real.pi * ⟪repVec2 x + latticeVec2 n, latticeVec2 k⟫) =
        Real.cos (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) := by
    have hinner : ⟪repVec2 x + latticeVec2 n, latticeVec2 k⟫ =
        ⟪repVec2 x, latticeVec2 k⟫ + ((∑ j : Fin 2, n j * k j : ℤ) : ℝ) := by
      simp only [inner_latticeVec2_eq, PiLp.add_apply, latticeVec2_apply, Int.cast_sum,
        Int.cast_mul, add_mul, Finset.sum_add_distrib]
    rw [hinner, mul_add, show -2 * Real.pi * ((∑ j : Fin 2, n j * k j : ℤ) : ℝ) =
      ((-(∑ j : Fin 2, n j * k j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsin_shift (x : Torus2) (n : Fin 2 → ℤ) :
      Real.sin (-2 * Real.pi * ⟪repVec2 x + latticeVec2 n, latticeVec2 k⟫) =
        Real.sin (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) := by
    have hinner : ⟪repVec2 x + latticeVec2 n, latticeVec2 k⟫ =
        ⟪repVec2 x, latticeVec2 k⟫ + ((∑ j : Fin 2, n j * k j : ℤ) : ℝ) := by
      simp only [inner_latticeVec2_eq, PiLp.add_apply, latticeVec2_apply, Int.cast_sum,
        Int.cast_mul, add_mul, Finset.sum_add_distrib]
    rw [hinner, mul_add, show -2 * Real.pi * ((∑ j : Fin 2, n j * k j : ℤ) : ℝ) =
      ((-(∑ j : Fin 2, n j * k j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  have haeRe : (fun x : Torus2 ↦ periodize2D f x *
      Real.cos (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫)) =ᵐ[μT2] periodize2D gRe := by
    filter_upwards [hae_fin] with x hx
    have hsum : Summable (fun n : Fin 2 → ℤ ↦ f (repVec2 x + latticeVec2 n)) := by
      have hs := (ENNReal.summable_toReal hx.ne).congr fun n ↦
        ENNReal.toReal_ofReal (abs_nonneg _)
      exact Summable.of_abs hs
    rw [periodize2D_apply, periodize2D_apply, ← hsum.tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [gRe, hcos_shift x n]
  have haeIm : (fun x : Torus2 ↦ periodize2D f x *
      Real.sin (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫)) =ᵐ[μT2] periodize2D gIm := by
    filter_upwards [hae_fin] with x hx
    have hsum : Summable (fun n : Fin 2 → ℤ ↦ f (repVec2 x + latticeVec2 n)) := by
      have hs := (ENNReal.summable_toReal hx.ne).congr fun n ↦
        ENNReal.toReal_ofReal (abs_nonneg _)
      exact Summable.of_abs hs
    rw [periodize2D_apply, periodize2D_apply, ← hsum.tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [gIm, hsin_shift x n]
  rw [integral_congr_ae haeRe, integral_congr_ae haeIm,
    integral_periodize2D hgRe_meas hgRe_int, integral_periodize2D hgIm_meas hgIm_int]
  have hfc_int : Integrable (fun z : Vec2 ↦
      Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) • (f z : ℂ)) volume :=
    integrable_cexp_neg_two_pi_I_smul_ofReal hf_int k
  have hre_eq : gRe = fun z : Vec2 ↦
      RCLike.re (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) • (f z : ℂ)) := by
    ext z
    simp only [gRe, smul_eq_mul, RCLike.re_to_complex, Complex.mul_re, Complex.exp_mul_I,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, mul_comm (f z)]
  have him_eq : gIm = fun z : Vec2 ↦
      RCLike.im (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) • (f z : ℂ)) := by
    ext z
    simp only [gIm, smul_eq_mul, RCLike.im_to_complex, Complex.mul_im, Complex.exp_mul_I,
      Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
      Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
      Complex.ofReal_im, mul_comm (f z)]
  rw [hre_eq, him_eq]
  dsimp only
  calc ((∫ z : Vec2, RCLike.re (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
          (f z : ℂ)) : ℝ) : ℂ) +
        ((∫ z : Vec2, RCLike.im (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
          (f z : ℂ)) : ℝ) : ℂ) * Complex.I
      = ∫ z : Vec2, Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
          (f z : ℂ) := by
        simpa [RCLike.I_to_complex] using integral_re_add_im hfc_int
    _ = 𝓕 (fun z : Vec2 ↦ (f z : ℂ)) (latticeVec2 k) := by
        rw [Real.fourier_eq']

private lemma integral_periodize2D_mul_mFourier_neg {f : Vec2 → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f volume) (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (periodize2D f x : ℂ) * UnitAddTorus.mFourier (-k) x ∂μT2) =
      𝓕 (fun z : Vec2 ↦ (f z : ℂ)) (latticeVec2 k) := by
  have hint : Integrable (fun x : Torus2 ↦
      (periodize2D f x : ℂ) * UnitAddTorus.mFourier (-k) x) μT2 := by
    refine (integrable_periodize2D hf_meas hf_int).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((integrable_periodize2D hf_meas hf_int).ofReal.aestronglyMeasurable).mul
        (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
    · rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one, Complex.norm_real]
  have heq : (fun x : Torus2 ↦ (periodize2D f x : ℂ) * UnitAddTorus.mFourier (-k) x) =
      fun x : Torus2 ↦
        ((periodize2D f x * Real.cos (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) : ℝ) : ℂ) +
          ((periodize2D f x * Real.sin (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) : ℝ) : ℂ) *
            Complex.I := by
    ext x
    rw [mFourier_neg_eq_exp_repVec2, exp_neg_two_pi_I_inner_eq]
    push_cast; ring
  have hre : (fun x : Torus2 ↦ RCLike.re ((periodize2D f x : ℂ) * UnitAddTorus.mFourier (-k) x)) =
      fun x : Torus2 ↦ periodize2D f x * Real.cos (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) := by
    ext x
    rw [congrFun heq x]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
  have him : (fun x : Torus2 ↦ RCLike.im ((periodize2D f x : ℂ) * UnitAddTorus.mFourier (-k) x)) =
      fun x : Torus2 ↦ periodize2D f x * Real.sin (-2 * Real.pi * ⟪repVec2 x, latticeVec2 k⟫) := by
    ext x
    rw [congrFun heq x]
    simp only [RCLike.im_to_complex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [← integral_re_add_im hint, hre, him]
  exact periodize2D_real_fourier_integrand hf_meas hf_int k

/-- **Fourier coefficients of the periodic heat kernel**: for `t > 0` and `k ∈ ℤ²`,
`∫_{𝕋²} G_t(x) e^{-2πi k·x} dx = exp(-4π² t |k|²)`. -/
theorem fourierCoeff_periodicHeatKernel {t : ℝ} (ht : 0 < t) (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (periodicHeatKernel t x : ℂ) * UnitAddTorus.mFourier (-k) x ∂μT2) =
      Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) := by
  have hpk : periodicHeatKernel t = periodize2D (TauCeti.heatKernel t) :=
    funext (periodicHeatKernel_apply t)
  rw [hpk, integral_periodize2D_mul_mFourier_neg
    (TauCeti.contDiff_heatKernel (k := 0) t).continuous.measurable
    (TauCeti.integrable_heatKernel ht) k,
    TauCeti.fourier_heatKernel ht (latticeVec2 k), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private lemma fourier_fderiv_heatKernel_single (l : Fin 2) {t : ℝ} (ht : 0 < t)
    (k : Fin 2 → ℤ) :
    𝓕 (fun z : Vec2 ↦ (fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) : ℂ))
        (latticeVec2 k) =
      (2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
        Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) := by
  have hf_cont : ContDiff ℝ (1 : ℕ∞) (fun z : Vec2 ↦ (TauCeti.heatKernel t z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (TauCeti.contDiff_heatKernel (E := Vec2) t)
  have hf_int : ∀ n : ℕ, n ≤ (1 : ℕ∞) →
      Integrable (iteratedFDeriv ℝ n (fun z : Vec2 ↦ (TauCeti.heatKernel t z : ℂ))) volume := by
    intro n _
    have heq : (fun z : Vec2 ↦ (TauCeti.heatKernel t z : ℂ)) =
        Complex.ofRealCLM ∘ TauCeti.heatKernel t := rfl
    have heq_iter : iteratedFDeriv ℝ n (fun z : Vec2 ↦ (TauCeti.heatKernel t z : ℂ)) =
        fun z ↦ Complex.ofRealCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (TauCeti.heatKernel t) z) := by
      ext z v
      rw [heq, Complex.ofRealCLM.iteratedFDeriv_comp_left
        (TauCeti.contDiff_heatKernel (E := Vec2) (k := ⊤) t).contDiffAt
        (by exact_mod_cast le_top)]
    rw [heq_iter]
    have hint_real := TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec2) ht n
    exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin n ↦ Vec2) ℝ ℂ) Complex.ofRealCLM).integrable_comp hint_real
  have h1 := Real.fourier_iteratedFDeriv hf_cont hf_int (n := 1) le_rfl
  have heval := congrArg (fun F ↦ F (latticeVec2 k) ![EuclideanSpace.single l (1 : ℝ)]) h1
  have h_lhs :
      𝓕 (iteratedFDeriv ℝ 1 (fun z : Vec2 ↦ (TauCeti.heatKernel t z : ℂ))) (latticeVec2 k)
        ![EuclideanSpace.single l (1 : ℝ)] =
      𝓕 (fun z : Vec2 ↦ (fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) : ℂ))
        (latticeVec2 k) := by
    rw [Real.fourier_continuousMultilinearMap_apply (hf_int 1 le_rfl)]
    simp only [Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hd : DifferentiableAt ℝ (TauCeti.heatKernel t) z :=
      (TauCeti.contDiff_heatKernel (E := Vec2) (k := ⊤) t).differentiable (by simp) z
    have hfd := (Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    change _ • iteratedFDeriv ℝ 1 (Complex.ofRealCLM ∘ TauCeti.heatKernel t) z
      ![EuclideanSpace.single l 1] = _
    rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    change _ • fderiv ℝ (Complex.ofRealCLM ∘ TauCeti.heatKernel t) z (EuclideanSpace.single l 1) = _
    rw [hfd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  rw [h_lhs] at heval
  rw [heval, VectorFourier.fourierPowSMulRight_apply]
  simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero, neg_apply,
    TauCeti.fourier_heatKernel ht (latticeVec2 k), Complex.ofReal_exp]
  have hinner :
      innerSL ℝ (latticeVec2 k) (EuclideanSpace.single l (1 : ℝ)) = (k l : ℝ) := by
    change ⟪latticeVec2 k, EuclideanSpace.single l (1 : ℝ)⟫ = (k l : ℝ)
    simp [EuclideanSpace.inner_single_right, latticeVec2_apply]
  rw [hinner]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_intCast]
  push_cast
  ring

private lemma fourier_iteratedFDeriv_three_heatKernel (j m l : Fin 2) {s : ℝ} (hs : 0 < s)
    (k : Fin 2 → ℤ) :
    𝓕 (fun z : Vec2 ↦ (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z
        ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single m 1] : ℂ))
        (latticeVec2 k) =
      ((2 * Real.pi * Complex.I) ^ 3 *
        ((k l : ℝ) : ℂ) * ((k j : ℝ) : ℂ) * ((k m : ℝ) : ℂ)) *
        Complex.exp (-4 * Real.pi ^ 2 * s * ‖latticeVec2 k‖ ^ 2) := by
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single m 1]
  have hf_cont : ContDiff ℝ (3 : ℕ∞) (fun z : Vec2 ↦ (TauCeti.heatKernel s z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (TauCeti.contDiff_heatKernel (E := Vec2) s)
  have hf_int : ∀ n : ℕ, n ≤ (3 : ℕ∞) →
      Integrable (iteratedFDeriv ℝ n (fun z : Vec2 ↦ (TauCeti.heatKernel s z : ℂ))) volume := by
    intro n _
    have heq : (fun z : Vec2 ↦ (TauCeti.heatKernel s z : ℂ)) =
        Complex.ofRealCLM ∘ TauCeti.heatKernel s := rfl
    have heq_iter : iteratedFDeriv ℝ n (fun z : Vec2 ↦ (TauCeti.heatKernel s z : ℂ)) =
        fun z ↦ Complex.ofRealCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (TauCeti.heatKernel s) z) := by
      ext z w
      rw [heq, Complex.ofRealCLM.iteratedFDeriv_comp_left
        (TauCeti.contDiff_heatKernel (E := Vec2) (k := ⊤) s).contDiffAt
        (by exact_mod_cast le_top)]
    rw [heq_iter]
    exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin n ↦ Vec2) ℝ ℂ) Complex.ofRealCLM).integrable_comp
      (TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec2) hs n)
  have h3 := Real.fourier_iteratedFDeriv hf_cont hf_int (n := 3) le_rfl
  have heval := congrArg (fun F ↦ F (latticeVec2 k) v) h3
  have h_lhs :
      𝓕 (iteratedFDeriv ℝ 3 (fun z : Vec2 ↦ (TauCeti.heatKernel s z : ℂ))) (latticeVec2 k) v =
      𝓕 (fun z : Vec2 ↦ (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℂ)) (latticeVec2 k) := by
    rw [Real.fourier_continuousMultilinearMap_apply (hf_int 3 le_rfl)]
    simp only [Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    change _ • (iteratedFDeriv ℝ 3 (Complex.ofRealCLM ∘ TauCeti.heatKernel s) z) v = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
      (TauCeti.contDiff_heatKernel (E := Vec2) (k := ⊤) s).contDiffAt
      (by exact_mod_cast le_top)]
    rfl
  rw [h_lhs] at heval
  rw [heval, VectorFourier.fourierPowSMulRight_apply]
  have hv0 : v 0 = EuclideanSpace.single l 1 := rfl
  have hv1 : v 1 = EuclideanSpace.single j 1 := rfl
  have hv2 : v 2 = EuclideanSpace.single m 1 := rfl
  have hinner (i : Fin 2) :
      innerSL ℝ (latticeVec2 k) (EuclideanSpace.single i (1 : ℝ)) = (k i : ℝ) := by
    change ⟪latticeVec2 k, EuclideanSpace.single i (1 : ℝ)⟫ = (k i : ℝ)
    simp [EuclideanSpace.inner_single_right, latticeVec2_apply]
  simp only [Fin.prod_univ_three, hv0, hv1, hv2, neg_apply, hinner,
    TauCeti.fourier_heatKernel hs (latticeVec2 k), Complex.ofReal_exp]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private lemma fourier_oseenKernel2D (j m l : Fin 2) {t : ℝ} (ht : 0 < t) (k : Fin 2 → ℤ) :
    𝓕 (fun z : Vec2 ↦ (oseenKernel2D j m l t z : ℂ)) (latticeVec2 k) =
      (2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
        Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
        (lerayProjFourierCoeff k j m : ℂ) := by
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single m 1]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, Fin.prod_univ_three]
  have hint1_real : Integrable (fun z : Vec2 ↦
      if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) else 0)
      volume := by
    split_ifs
    · have h1 := TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec2) ht 1
      have heq : (fun z : Vec2 ↦ fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1)) =
          fun z ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) z ![EuclideanSpace.single l 1] := by
        ext z; simp [iteratedFDeriv_one_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ
        ![EuclideanSpace.single l 1]).integrable_comp h1
    · exact integrable_zero _ _ _
  have hint1 : Integrable (fun z : Vec2 ↦
      Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
        ((if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1)
          else 0 : ℝ) : ℂ)) volume :=
    integrable_cexp_neg_two_pi_I_smul_ofReal hint1_real k
  obtain ⟨C₃, hC₃⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Vec2) 3
  set M₃ := max C₃ 1
  let G : Vec2 × ℝ → ℝ := fun p ↦
    p.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
      iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (p.2 ^ (-1 / 2 : ℝ) • p.1) v
  have hG_eq {x : Vec2} {s : ℝ} (hs : 0 < s) :
      G (x, s) = iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v := by
    dsimp only [G]
    have h := congrArg (fun L ↦ L v)
      (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := Vec2) hs.le 3 x)
    simpa [finrank_euclideanSpace, Fintype.card_fin] using h.symm
  have hG_meas : Measurable G := by
    have hcont : Continuous (fun z : Vec2 ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) z v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v).continuous.comp
        ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 3) 1).continuous_iteratedFDeriv le_rfl)
    exact (measurable_snd.pow_const _).mul
      (hcont.measurable.comp ((measurable_snd.pow_const (-1 / 2 : ℝ)).smul measurable_fst))
  have hG_int : Integrable G (volume.prod (volume.restrict (Ioi t))) := by
    have hGs_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 ↦ G (q.2, q.1))
        ((volume.restrict (Ioi t)).prod volume) :=
      (hG_meas.comp measurable_swap).aestronglyMeasurable
    have hswap_int : Integrable (fun q : ℝ × Vec2 ↦ G (q.2, q.1))
        ((volume.restrict (Ioi t)).prod volume) := by
      refine (integrable_prod_iff hGs_meas).2 ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hspos : 0 < s := ht.trans hs
        have hint_x : Integrable (fun x : Vec2 ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v)
            volume :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v).integrable_comp
            (TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec2) hspos 3)
        exact hint_x.congr (ae_of_all _ fun x ↦ (hG_eq hspos).symm)
      · refine ((integrableOn_Ioi_rpow_of_lt (a := -3 / 2) (by norm_num) ht).const_mul M₃).mono'
          hGs_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hspos : 0 < s := ht.trans hs
        have h1 : ∀ x : Vec2, ‖G (x, s)‖ ≤ ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ := by
          intro x
          rw [hG_eq hspos, Real.norm_eq_abs]
          simpa [hv1] using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
        have hint_x : Integrable (fun x : Vec2 ↦ ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖)
            volume :=
          (TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec2) hspos 3).norm
        have hle1 : ∫ x : Vec2, ‖G (x, s)‖ ≤
            ∫ x : Vec2, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_x (ae_of_all _ h1)
        have hle2 : ∫ x : Vec2, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ ≤
            M₃ * s ^ (-3 / 2 : ℝ) := by
          have hb := hC₃ s hspos
          rw [show -((3 : ℕ) : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 1) (by positivity))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hle1.trans hle2
    exact hswap_int.swap.congr (ae_of_all _ fun ⟨x, s⟩ ↦ rfl)
  let Gc : Vec2 × ℝ → ℂ := fun p ↦
    Complex.exp ((↑(-2 * Real.pi * ⟪p.1, latticeVec2 k⟫) * Complex.I)) • (G p : ℂ)
  have hGc_int : Integrable Gc (volume.prod (volume.restrict (Ioi t))) := by
    refine hG_int.norm.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_id.inner continuous_const).comp
          continuous_fst))).mul continuous_const)).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hG_meas.aestronglyMeasurable))
    · dsimp only [Gc]
      rw [smul_eq_mul, norm_mul]
      have hnorm1 : ‖Complex.exp ((↑(-2 * Real.pi * ⟪p.1, latticeVec2 k⟫) * Complex.I))‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [hnorm1, one_mul, Complex.norm_real]
  have hint2_real : Integrable (fun z : Vec2 ↦
      ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v) volume := by
    refine hG_int.integral_prod_left.congr (ae_of_all _ fun z ↦ ?_)
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hG_eq (ht.trans hs)
  have hint2 : Integrable (fun z : Vec2 ↦
      Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
        ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ)) volume :=
    integrable_cexp_neg_two_pi_I_smul_ofReal hint2_real k
  have hsplit :
      (fun z : Vec2 ↦ (oseenKernel2D j m l t z : ℂ)) =
        fun z : Vec2 ↦
          ((if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) else 0 : ℝ)
            : ℂ) +
          ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ) := by
    ext z
    simp [oseenKernel2D_apply, v]
  rw [hsplit, Real.fourier_eq',
    show (fun z : Vec2 ↦ Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
        (((if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) else 0 : ℝ)
          : ℂ) +
          ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ))) =
      fun z : Vec2 ↦
        (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
          ((if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) else 0 : ℝ)
            : ℂ)) +
        (Complex.exp (↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I) •
          ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ)) by
      ext z; simp only [smul_eq_mul, mul_add],
    integral_add hint1 hint2]
  have hterm1 :
      (∫ z : Vec2, Complex.exp ((↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I)) •
        ((if j = m then fderiv ℝ (TauCeti.heatKernel t) z (EuclideanSpace.single l 1) else 0 : ℝ)
          : ℂ)) =
      (if j = m then (1 : ℂ) else 0) *
        ((2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2)) := by
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte, one_mul]
      rw [← Real.fourier_eq']
      exact fourier_fderiv_heatKernel_single l ht k
    · simp [hjm]
  have hterm2 :
      (∫ z : Vec2, Complex.exp ((↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I)) •
        ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ)) =
      ∫ s in Ioi t,
        ((2 * Real.pi * Complex.I) ^ 3 *
          ((k l : ℝ) : ℂ) * ((k j : ℝ) : ℂ) * ((k m : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * s * ‖latticeVec2 k‖ ^ 2) := by
    have hpull : (fun z : Vec2 ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪z, latticeVec2 k⟫) * Complex.I)) •
          ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ)) =
        fun z : Vec2 ↦ ∫ s in Ioi t, Gc (z, s) := by
      ext z
      have hint_z : Integrable (fun s ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v)
          (volume.restrict (Ioi t)) := by
        obtain ⟨K₃, hK₃⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 3
        have hm : AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v)
            (volume.restrict (Ioi t)) := by
          have hmG : AEStronglyMeasurable (fun s ↦ G (z, s)) (volume.restrict (Ioi t)) :=
            (hG_meas.comp measurable_prodMk_left).aestronglyMeasurable
          exact hmG.congr ((ae_restrict_iff' measurableSet_Ioi).2
            (ae_of_all _ fun s hs ↦ hG_eq (ht.trans hs)))
        refine ((integrableOn_Ioi_rpow_of_lt (a := -5 / 2) (by norm_num) ht).const_mul
          (max K₃ 1)).mono' hm ((ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun s hs ↦ ?_))
        have hspos : 0 < s := ht.trans hs
        have h1 : ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v‖ ≤
            ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z‖ := by
          simpa [hv1] using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z).le_opNorm v
        have h2 := hK₃ s hspos z
        simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
        have h3 : Real.exp (-‖z‖ ^ 2 / (8 * s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpow : -(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2 = (-5 / 2 : ℝ) := by norm_num
        rw [hpow] at h2
        calc ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v‖
            ≤ K₃ * s ^ (-5 / 2 : ℝ) * Real.exp (-‖z‖ ^ 2 / (8 * s)) := h1.trans h2
          _ ≤ max K₃ 1 * s ^ (-5 / 2 : ℝ) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
                h3 (Real.exp_pos _).le (by positivity)
          _ = max K₃ 1 * s ^ (-5 / 2 : ℝ) := mul_one _
      have hcomm : ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℝ) : ℂ) =
          ∫ s in Ioi t, (G (z, s) : ℂ) := by
        rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_z]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [Complex.ofRealCLM_apply, hG_eq (ht.trans hs)]
      rw [hcomm, smul_eq_mul, ← integral_const_mul]
      rfl
    rw [hpull, integral_integral_swap hGc_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hspos : 0 < s := ht.trans hs
    have hinner :
        (∫ z : Vec2, Gc (z, s)) =
        𝓕 (fun z : Vec2 ↦ (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) z v : ℂ))
          (latticeVec2 k) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [Gc, hG_eq hspos]
    rw [hinner]
    exact fourier_iteratedFDeriv_three_heatKernel j m l hspos k
  rw [hterm1, hterm2]
  by_cases hk : k = 0
  · subst hk
    simp [lerayProjFourierCoeff_zero, Matrix.one_apply]
  · have hk_norm_pos : 0 < ‖latticeVec2 k‖ ^ 2 := by
      have hk_ne : latticeVec2 k ≠ 0 := by
        intro h0
        apply hk
        ext i
        have hi := congrArg (fun u : Vec2 ↦ u.ofLp i) h0
        simpa [latticeVec2_apply] using hi
      exact sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    set a : ℂ := -(((4 * Real.pi ^ 2 * ‖latticeVec2 k‖ ^ 2 : ℝ) : ℂ))
    have ha_re : a.re < 0 := by
      simp only [a, Complex.neg_re, Complex.ofReal_re]
      linarith [mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2) hk_norm_pos]
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at ha_re
      exact lt_irrefl 0 ha_re
    have hexp_int :
        (∫ s in Ioi t,
          ((2 * Real.pi * Complex.I) ^ 3 *
            ((k l : ℝ) : ℂ) * ((k j : ℝ) : ℂ) * ((k m : ℝ) : ℂ)) *
            Complex.exp (-4 * Real.pi ^ 2 * s * ‖latticeVec2 k‖ ^ 2)) =
        ((2 * Real.pi * Complex.I) ^ 3 *
            ((k l : ℝ) : ℂ) * ((k j : ℝ) : ℂ) * ((k m : ℝ) : ℂ)) *
          (-Complex.exp (a * t) / a) := by
      rw [integral_const_mul, ← integral_exp_mul_complex_Ioi ha_re t]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      congr 1
      simp only [a]
      push_cast; ring
    rw [hexp_int]
    have hleray : (lerayProjFourierCoeff k j m : ℂ) =
        (if j = m then (1 : ℂ) else 0) -
          ((k j : ℝ) : ℂ) * ((k m : ℝ) : ℂ) / ((‖latticeVec2 k‖ ^ 2 : ℝ) : ℂ) := by
      rw [lerayProjFourierCoeff_eq_of_ne_zero hk j m]
      have h1 := TauCeti.PDE.lerayMatrixSymbol_eq_ofReal 2 j m (latticeVec2 k)
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re, latticeVec2_apply] at h2
      rw [h2]
      push_cast
      split_ifs <;> simp
    rw [hleray]
    have hexp_eq : Complex.exp (a * t) =
        Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) := by
      congr 1; simp only [a]; push_cast; ring
    rw [hexp_eq]
    have hden_ne : ((‖latticeVec2 k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hk_norm_pos.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ha_val : a = -4 * (Real.pi : ℂ) ^ 2 * ((‖latticeVec2 k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [a]; push_cast; ring
    rw [ha_val]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hden_ne, hpi_ne]
    rw [hI2]
    ring

/-- **Fourier coefficients of the periodic Oseen kernel**: for `j, m, l ∈ Fin 2`, `t > 0`, and
`k ∈ ℤ²`,
`∫_{𝕋²} K_{per, jml}(t, x) e^{-2πi k·x} dx = (2πi k_l) exp(-4π² t |k|²) ℙ̂(k)_{jm}`. -/
theorem fourierCoeff_periodicOseenKernel (j m l : Fin 2) {t : ℝ} (ht : 0 < t)
    (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (periodicOseenKernel j m l t x : ℂ) * UnitAddTorus.mFourier (-k) x ∂μT2) =
      (2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
        Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
        (lerayProjFourierCoeff k j m : ℂ) := by
  have hpo : periodicOseenKernel j m l t = periodize2D (oseenKernel2D j m l t) :=
    funext (periodicOseenKernel_apply j m l t)
  rw [hpo, integral_periodize2D_mul_mFourier_neg (measurable_oseenKernel2D j m l ht)
    (integrable_oseenKernel2D j m l ht) k]
  exact fourier_oseenKernel2D j m l ht k

private lemma measurePreserving_sub_left_μT2_fourier (x : Torus2) :
    MeasurePreserving (fun y : Torus2 ↦ x - y) μT2 μT2 := by
  have hcoord (i : Fin 2) :
      MeasurePreserving (fun yi : UnitAddCircle ↦ x i - yi)
        AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    have h := (measurePreserving_add_left AddCircle.haarAddCircle (x i)).comp
      (Measure.measurePreserving_neg AddCircle.haarAddCircle)
    simpa only [Function.comp_def, ← sub_eq_add_neg] using h
  refine ⟨by fun_prop, ?_⟩
  rw [μT2_eq_pi]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin 2 ↦ AddCircle.haarAddCircle)
    (fun i ↦ (hcoord i).measurable.aemeasurable)
  simp only [(hcoord _).map_eq] at hpi
  simpa only [Pi.sub_def] using hpi

private lemma mFourier_sub_add (k : Fin 2 → ℤ) (x y : Torus2) :
    UnitAddTorus.mFourier k x =
      UnitAddTorus.mFourier k (x - y) * UnitAddTorus.mFourier k y := by
  simpa [sub_add_cancel] using UnitAddTorus.mFourier_apply_add k (x - y) y

/-- **Fourier multiplier identity for the periodic Oseen convolution operator**
(`Eq. (8)` / `eq:kernel-form`): for `t > 0`, `F ∈ L¹(𝕋²; ℝ^{2×2})`, `j ∈ Fin 2`, and `k ∈ ℤ²`,
the `k`-th Fourier coefficient of `(oseenConvL1T2 t F)_j` equals
`∑_{m,l} (2πi k_l) exp(-4π² t |k|²) ℙ̂(k)_{jm} F̂_{ml}(k)`. -/
theorem fourierCoeff_oseenConvL1T2 {t : ℝ} (ht : 0 < t) (F : Lp Mat2 1 μT2)
    (j : Fin 2) (k : Fin 2 → ℤ) :
    (∫ x : Torus2, (((oseenConvL1T2 t F x).ofLp j : ℝ) : ℂ) *
        UnitAddTorus.mFourier (-k) x ∂μT2) =
      ∑ m : Fin 2, ∑ l : Fin 2,
        (2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
          (lerayProjFourierCoeff k j m : ℂ) *
          ∫ y : Torus2, (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y ∂μT2 := by
  have hF_int (m l : Fin 2) : Integrable (fun y : Torus2 ↦ (F y).ofLp (m, l)) μT2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (m, l) : Mat2 →L[ℝ] ℝ).integrable_comp
      (memLp_one_iff_integrable.mp (Lp.memLp F))
  have hae : (fun x : Torus2 ↦ (((oseenConvL1T2 t F x).ofLp j : ℝ) : ℂ) *
        UnitAddTorus.mFourier (-k) x) =ᵐ[μT2]
      fun x : Torus2 ↦
        ∑ m : Fin 2, ∑ l : Fin 2,
          (∫ y : Torus2,
            (periodicOseenKernel j m l t (x - y) : ℂ) *
              (((F y).ofLp (m, l) : ℝ) : ℂ) ∂μT2) *
            UnitAddTorus.mFourier (-k) x := by
    filter_upwards [coeFn_oseenConvL1T2 ht F] with x hx
    rw [hx]
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hprod_int_x : Integrable (fun y : Torus2 ↦
        periodicOseenKernel j m l t (x - y) * (F y).ofLp (m, l)) μT2 := by
      have hK_top := memLp_top_periodicOseenKernel j m l ht
      have hK_shift : MemLp (fun y : Torus2 ↦ periodicOseenKernel j m l t (x - y)) ∞ μT2 :=
        hK_top.comp_measurePreserving (measurePreserving_sub_left_μT2_fourier x)
      exact ((hF_int m l).smul_of_top_left hK_shift).congr (ae_of_all _ fun y ↦ mul_comm _ _)
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hprod_int_x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [Complex.ofRealCLM_apply]
  rw [integral_congr_ae hae]
  have hprod_int (m l : Fin 2) : Integrable (Function.uncurry fun x y : Torus2 ↦
      (periodicOseenKernel j m l t (x - y) : ℂ) * (((F y).ofLp (m, l) : ℝ) : ℂ) *
        UnitAddTorus.mFourier (-k) x) (μT2.prod μT2) := by
    have hconv_real : Integrable (fun p : Torus2 × Torus2 ↦
        periodicOseenKernel j m l t (p.1 - p.2) * (F p.2).ofLp (m, l)) (μT2.prod μT2) := by
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hF_int m l).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ).flip
          (integrable_periodicOseenKernel j m l ht)
    have hconv_c : Integrable (fun p : Torus2 × Torus2 ↦
        (periodicOseenKernel j m l t (p.1 - p.2) : ℂ) * (((F p.2).ofLp (m, l) : ℝ) : ℂ))
        (μT2.prod μT2) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hconv_real
    have hmul := hconv_c.bdd_mul
      ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (UnitAddTorus.norm_mFourier_apply (-k) p.1).le)
    exact hmul.congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hint_term (m l : Fin 2) : Integrable (fun x : Torus2 ↦
      (∫ y : Torus2, (periodicOseenKernel j m l t (x - y) : ℂ) *
        (((F y).ofLp (m, l) : ℝ) : ℂ) ∂μT2) * UnitAddTorus.mFourier (-k) x) μT2 := by
    refine (hprod_int m l).integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.uncurry]
    exact integral_mul_const (UnitAddTorus.mFourier (-k) x) _
  rw [integral_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_term m l]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term m l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (∫ x : Torus2,
        (∫ y : Torus2, (periodicOseenKernel j m l t (x - y) : ℂ) *
          (((F y).ofLp (m, l) : ℝ) : ℂ) ∂μT2) * UnitAddTorus.mFourier (-k) x ∂μT2)
      = ∫ x : Torus2, ∫ y : Torus2, (periodicOseenKernel j m l t (x - y) : ℂ) *
          (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) x ∂μT2 ∂μT2 := by
        simp_rw [← integral_mul_const]
    _ = ∫ y : Torus2, ∫ x : Torus2, (periodicOseenKernel j m l t (x - y) : ℂ) *
          (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) x ∂μT2 ∂μT2 :=
        integral_integral_swap (hprod_int m l)
    _ = ∫ y : Torus2, ∫ x : Torus2,
          ((periodicOseenKernel j m l t (x - y) : ℂ) * UnitAddTorus.mFourier (-k) (x - y)) *
            ((((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y) ∂μT2 ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        dsimp only
        rw [mFourier_sub_add (-k) x y]
        ring
    _ = ∫ y : Torus2,
          (∫ x : Torus2, (periodicOseenKernel j m l t (x - y) : ℂ) *
            UnitAddTorus.mFourier (-k) (x - y) ∂μT2) *
            ((((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y) ∂μT2 := by
        simp_rw [integral_mul_const]
    _ = ∫ y : Torus2,
          ((2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
            Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
            (lerayProjFourierCoeff k j m : ℂ)) *
            ((((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y) ∂μT2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [integral_sub_right_eq_self (μ := μT2)
          (fun z : Torus2 ↦ (periodicOseenKernel j m l t z : ℂ) *
            UnitAddTorus.mFourier (-k) z) y,
          fourierCoeff_periodicOseenKernel j m l ht k]
    _ = (2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
          (lerayProjFourierCoeff k j m : ℂ) *
          ∫ y : Torus2, (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y ∂μT2 :=
        integral_const_mul _ _

private lemma divFree_integral_oseenConvL1T2 {t : ℝ} (ht : 0 < t) (F : Lp Mat2 1 μT2)
    (k : Fin 2 → ℤ) :
    (∫ x : Torus2,
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (((oseenConvL1T2 t F x).ofLp j : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) ∂μT2) = 0 := by
  simp_rw [← mFourier_neg_eq_exp_repVec2 k, Finset.sum_mul, mul_assoc]
  have hint (j : Fin 2) : Integrable (fun x : Torus2 ↦
      ((k j : ℝ) : ℂ) * ((((oseenConvL1T2 t F x).ofLp j : ℝ) : ℂ) *
        UnitAddTorus.mFourier (-k) x)) μT2 := by
    have hu_j : Integrable (fun x : Torus2 ↦ (oseenConvL1T2 t F x).ofLp j) μT2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j : Vec2 →L[ℝ] ℝ).integrable_comp
        ((Lp.memLp (oseenConvL1T2 t F)).integrable one_le_two)
    have hu_c : Integrable (fun x : Torus2 ↦ (((oseenConvL1T2 t F x).ofLp j : ℝ) : ℂ)) μT2 := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hu_j
    have hmul := hu_c.bdd_mul (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (UnitAddTorus.norm_mFourier_apply (-k) x).le)
    exact (hmul.congr (ae_of_all _ fun x ↦ mul_comm _ _)).const_mul _
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  simp_rw [integral_const_mul, fourierCoeff_oseenConvL1T2 ht F _ k, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hfac : (∑ j : Fin 2,
      ((k j : ℝ) : ℂ) *
        ((2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
          (lerayProjFourierCoeff k j m : ℂ) *
          ∫ y : Torus2, (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y ∂μT2)) =
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (lerayProjFourierCoeff k j m : ℂ)) *
        ((2 * Real.pi * Complex.I * ((k l : ℝ) : ℂ)) *
          Complex.exp (-4 * Real.pi ^ 2 * t * ‖latticeVec2 k‖ ^ 2) *
          ∫ y : Torus2, (((F y).ofLp (m, l) : ℝ) : ℂ) * UnitAddTorus.mFourier (-k) y ∂μT2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfac]
  have hsum_zero : (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (lerayProjFourierCoeff k j m : ℂ)) = 0 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_mul_lerayProjFourierCoeff k m)
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h
  rw [hsum_zero, zero_mul]

private lemma divFree_integral_const (c : Vec2) (k : Fin 2 → ℤ) :
    (∫ x : Torus2,
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (((Lp.const 2 μT2 c x).ofLp j : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) ∂μT2) = 0 := by
  simp_rw [← mFourier_neg_eq_exp_repVec2 k]
  have hae : (fun x : Torus2 ↦
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (((Lp.const 2 μT2 c x).ofLp j : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (-k) x) =ᵐ[μT2]
      fun x : Torus2 ↦
        (∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((c.ofLp j : ℝ) : ℂ)) *
          UnitAddTorus.mFourier (-k) x := by
    filter_upwards [Lp.coeFn_const 2 μT2 c] with x hx
    simp only [hx, Function.const_apply]
  rw [integral_congr_ae hae, integral_const_mul]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hvol : (volume : Measure Torus2) = μT2 :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.trans μT2_eq_pi.symm
    have hint0 : (∫ x : Torus2, UnitAddTorus.mFourier (-k) x ∂μT2) = 0 := by
      rw [← hvol, TauCeti.UnitAddTorus.integral_mFourier (-k),
        ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hk)]
    rw [hint0, mul_zero]

/-- Every Oseen Duhamel output `oseenConvL1T2 t F` for `t > 0` and `F ∈ L¹(𝕋²; ℝ^{2×2})` is
distributionally divergence-free on `𝕋²`. -/
theorem isDistributionalDivFreeT2_oseenConvL1T2 {t : ℝ} (ht : 0 < t) (F : Lp Mat2 1 μT2) :
    IsDistributionalDivFreeT2 (oseenConvL1T2 t F) :=
  (isDistributionalDivFreeT2_iff _).2 (divFree_integral_oseenConvL1T2 ht F)

/-- Every constant `L²` velocity field on `𝕋²` is distributionally divergence-free. -/
theorem const_isDistributionalDivFreeT2 (c : Vec2) :
    IsDistributionalDivFreeT2 (Lp.const 2 μT2 c) :=
  (isDistributionalDivFreeT2_iff _).2 (divFree_integral_const c)

end Papers.arxiv_2603_02354
