module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elad Parnes, Nir Barnea, "Improving the
   accuracy of the Lorentz Integral Transform method using complex kernels", arXiv:2609.05887
   (v1), https://arxiv.org/abs/2609.05887v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2609_05887.Kernels

import PaperLib.Analysis.Fourier.ExponentialKernel
import PaperLib.Analysis.StokesOseenExterior.NormalFourier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Analysis of Inversion Stability for Complex LIT Kernels

Formalizes the angular-frequency Fourier analysis of the Lorentzian (`litKernel`), complex
Stieltjes (`csKernel`), and double-pole (`doublePoleKernel`) integral-transform kernels:
exact Fourier transforms (including both the Cauchy principal value and the `L²` Plancherel
transform for `csKernel`), the convolution representation and Fourier multiplication laws (including
the `L²` Plancherel multiplication law for `csKernel`), the convolution argument-order witnesses,
Hermitian symmetry and one-sided invertibility for real responses, non-uniqueness for complex
responses (for both `csKernel` and `doublePoleKernel`), spectral amplitude comparison and
high-frequency stability ordering, and constant insensitivity of the double-pole transform.

## Main declarations

- `angFourier`, `heaviside`, `angFourier_eq_realFourierIntegral`: angular-frequency Fourier
  transform and its bridge to Mathlib's `Real.fourierIntegral`.
- `angFourier_litKernel`, `angFourier_doublePoleKernel`, `angFourierPV_csKernel`,
  `angFourierPV_csKernel_zero`, `fourier_lp_csKernel`: exact Fourier transforms of all three
  kernels.
- `responseTransform`, `reflectedKernel`, `responseTransform_eq_convolution`,
  `angFourier_responseTransform_lit`, `angFourier_responseTransform_doublePole`,
  `responseTransform_cs_eq_fourierInv`, `memLp_responseTransform_cs`,
  `fourier_lp_responseTransform_cs`: convolution representation and Fourier multiplication
  identities.
- `erratum_convolution_sign_counterexample`, `erratum_convolution_sign_counterexample_cs`:
  explicit counterexamples showing that `K(ω; σ, Γ) ≠ K(σ - ω; 0, Γ)` flips the sign of `k` in
  the convolution multipliers `K̃₂(-k)` and `K̃_CS(-k)` relative to `K̃₂(k)` and `K̃_CS(k)`.
- `fourier_inversion_lit`, `im_responseTransform_cs_eq_lit`, `real_response_unique_of_csTransform`,
  `angFourier_neg_eq_star_of_real`, `real_response_unique_of_doublePoleTransform`,
  `exists_nonzero_complex_response_csTransform_eq_zero`,
  `exists_nonzero_complex_response_doublePoleTransform_eq_zero`: explicit LIT Fourier
  deconvolution, local LIT recovery and injectivity from `K_CS`, Hermitian symmetry, injectivity
  of `K₂` on real responses, and non-injectivity of `K_CS` and `K₂` on complex responses.
- `litFourierAmp`, `csFourierAmp`, `doublePoleFourierAmp`, `stability_ordering_high_freq`,
  `deconvolution_amplification_ordering_high_freq`, `doublePoleTransform_add_const`:
  spectral amplitude ordering and constant insensitivity.

## Source correspondence

Formalizes Table I and Section II.D of `PRC_Fable_8.tex` (`arXiv:2609.05887v1`).

## Formalization Notes

Documents via `erratum_convolution_sign_counterexample` and
`erratum_convolution_sign_counterexample_cs` the convolution argument-order discrepancy in Eqs.
(17)–(18) (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform Convolution

namespace Papers.arxiv_2609_05887

/-! ### Angular-frequency Fourier transform and bridge to Mathlib -/

/-- Angular-frequency Fourier transform
`f̃(k) = ∫ ω, f(ω) exp(-i k ω) dω`. -/
def angFourier (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ ω : ℝ, f ω * Complex.exp (-I * (k : ℂ) * (ω : ℂ))

/-- Defining formula for `angFourier`. -/
theorem angFourier_def (f : ℝ → ℂ) (k : ℝ) :
    angFourier f k = ∫ ω : ℝ, f ω * Complex.exp (-I * (k : ℂ) * (ω : ℂ)) := by
  rfl

/-- Heaviside step function `Θ(k) = 1` for `k > 0` and `0` otherwise. -/
def heaviside (k : ℝ) : ℝ :=
  if 0 < k then 1 else 0

/-- Defining formula for `heaviside`. -/
theorem heaviside_def (k : ℝ) :
    heaviside k = if 0 < k then 1 else 0 := by
  rfl

/-- Bridge between `angFourier` and Mathlib's unit-frequency Fourier transform `𝓕`:
`angFourier f k = 𝓕 f (k / (2 π))`. -/
theorem angFourier_eq_realFourierIntegral (f : ℝ → ℂ) (k : ℝ) :
    angFourier f k = 𝓕 f (k / (2 * Real.pi)) := by
  rw [angFourier_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Continuity of `angFourier f` for any integrable function `f : ℝ → ℂ`. -/
theorem continuous_angFourier {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (angFourier f) := by
  have hcont : Continuous (𝓕 f) := by
    have hmem : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
    have h := (Real.Lp.fourierTransform hmem.toLp).continuous
    simpa [Real.fourierTransform_toLp hmem] using h
  have heq : angFourier f = fun k : ℝ ↦ 𝓕 f (k / (2 * Real.pi)) :=
    funext (angFourier_eq_realFourierIntegral f)
  rw [heq]
  exact hcont.comp (continuous_id.div_const (2 * Real.pi))

/-- Reflection law for `angFourier`: `angFourier (f ∘ neg) k = angFourier f (-k)`. -/
theorem angFourier_comp_neg (f : ℝ → ℂ) (k : ℝ) :
    angFourier (fun ω ↦ f (-ω)) k = angFourier f (-k) := by
  rw [angFourier_def, angFourier_def]
  have h := MeasureTheory.integral_neg_eq_self
    (fun ω : ℝ ↦ f ω * Complex.exp (-I * ((-k : ℝ) : ℂ) * (ω : ℂ))) volume
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-! ### Exact Fourier transforms of the three kernels (Table I) -/

/-- Exact angular-frequency Fourier transform of the Lorentzian kernel:
`∫ ω, K_LIT(ω; 0, Γ) e^{-i k ω} dω = (π / Γ) e^{-Γ |k|}` for `Γ > 0`. -/
theorem angFourier_litKernel {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ)) k =
      ((Real.pi / Γ * Real.exp (-Γ * |k|) : ℝ) : ℂ) := by
  have h := Fourier.exp_neg_mul_abs_eq_integral hΓ (-k)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΓ.ne'
  have hint :
      (∫ x : ℝ, Complex.exp (I * ((x * (-k) : ℝ) : ℂ)) / ((x ^ 2 + Γ ^ 2 : ℝ) : ℂ)) =
        angFourier (fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ)) k := by
    rw [angFourier_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [litKernel_def, sub_zero]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
    congr 2
    ring
  rw [hint, abs_neg] at h
  have hmul := congrArg (fun z : ℂ ↦ ((Real.pi / Γ : ℝ) : ℂ) * z) h
  rw [← mul_assoc] at hmul
  have hcancel : ((Real.pi / Γ : ℝ) : ℂ) * ((Γ / Real.pi : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hpi, hΓc]
  rw [hcancel, one_mul] at hmul
  rw [← hmul]
  push_cast
  congr 2
  ring

/-- Helper one-sided exponential function `t ↦ t e^{-Γ t} 1_{t > 0}` used in Fourier inversion
for the double-pole kernel. -/
private def oneSidedExpMul (Γ t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) * Complex.exp (-(Γ : ℂ) * (t : ℂ)) else 0

private lemma continuous_oneSidedExpMul (Γ : ℝ) : Continuous (oneSidedExpMul Γ) := by
  have heq : oneSidedExpMul Γ =
      fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ) * Complex.exp (-(Γ : ℂ) * (t : ℂ)) := by
    ext t
    unfold oneSidedExpMul
    split_ifs with ht
    · rw [max_eq_left ht.le]
    · rw [max_eq_right (not_lt.1 ht), Complex.ofReal_zero, zero_mul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma integrable_oneSidedExpMul {Γ : ℝ} (hΓ : 0 < Γ) :
    Integrable (oneSidedExpMul Γ) volume := by
  have heq : oneSidedExpMul Γ =
      Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-((Γ : ℂ) * (t : ℂ)))) := by
    ext t
    unfold oneSidedExpMul
    by_cases ht : 0 < t
    · simp [ht, Set.indicator_of_mem, neg_mul]
    · simp [ht, Set.indicator_of_notMem]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact TauCeti.PDE.integrableOn_Ioi_mul_exp_neg_mul_complex (by simpa using hΓ)

private lemma fourierInv_oneSidedExpMul {Γ : ℝ} (hΓ : 0 < Γ) (ξ : ℝ) :
    𝓕⁻ (oneSidedExpMul Γ) ξ = doublePoleKernel (2 * Real.pi * ξ) 0 Γ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have heq :
      (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * (-ξ)) * I) • oneSidedExpMul Γ t) =
        Set.indicator (Ioi (0 : ℝ))
          (fun t : ℝ ↦
            (t : ℂ) * Complex.exp (-(((Γ : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (t : ℂ)))) := by
    ext t
    unfold oneSidedExpMul
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem, smul_eq_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _) (t : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [ht, Set.indicator_of_notMem]
  rw [heq, integral_indicator measurableSet_Ioi]
  set z : ℂ := (Γ : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ)
  have hz : 0 < z.re := by
    have hre : z.re = Γ := by
      simp [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    linarith
  rw [TauCeti.PDE.integral_Ioi_mul_exp_neg_mul_complex hz, doublePoleKernel_def, sub_zero]
  have hz_sq : z ^ 2 = -((((2 * Real.pi * ξ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2) := by
    simp only [z]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hz_sq, inv_neg]

/-- Exact angular-frequency Fourier transform of the double-pole kernel:
`∫ ω, K₂(ω; 0, Γ) e^{-i k ω} dω = 2 π k e^{-Γ k} Θ(k)` for `Γ > 0`. -/
theorem angFourier_doublePoleKernel {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k =
      if 0 < k then ((2 * Real.pi * k * Real.exp (-Γ * k) : ℝ) : ℂ) else 0 := by
  have hg_cont : Continuous (oneSidedExpMul Γ) := continuous_oneSidedExpMul Γ
  have hg_int : Integrable (oneSidedExpMul Γ) volume := integrable_oneSidedExpMul hΓ
  have hFinv_eq : 𝓕⁻ (oneSidedExpMul Γ) = fun ξ : ℝ ↦ doublePoleKernel (2 * Real.pi * ξ) 0 Γ :=
    funext (fourierInv_oneSidedExpMul hΓ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hFinv_int : Integrable (𝓕⁻ (oneSidedExpMul Γ)) volume := by
    rw [hFinv_eq]
    exact (integrable_doublePoleKernel 0 hΓ.ne').comp_mul_left' h2pi_pos.ne'
  have hF_int : Integrable (𝓕 (oneSidedExpMul Γ)) volume := by
    have heq : 𝓕 (oneSidedExpMul Γ) = fun ξ : ℝ ↦ 𝓕⁻ (oneSidedExpMul Γ) (-ξ) := by
      ext ξ
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hFinv_int.comp_neg
  have hinv := congrFun (hg_cont.fourier_fourierInv_eq hg_int hF_int) k
  rw [hFinv_eq, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hsub :
      (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * k) * I) •
          doublePoleKernel (2 * Real.pi * ξ) 0 Γ) =
        ((2 * Real.pi)⁻¹ : ℝ) •
          angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k := by
    have hcomp := Measure.integral_comp_mul_left
      (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ)))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.2 h2pi_pos)] at hcomp
    rw [angFourier_def, ← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  rw [hsub] at hinv
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) hinv
  rw [Complex.real_smul, ← mul_assoc] at hmul
  have hcancel : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    have h2pic : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2pi_pos.ne'
    push_cast
    field_simp [h2pic]
  rw [hcancel, one_mul] at hmul
  rw [hmul]
  unfold oneSidedExpMul
  split_ifs with hk
  · push_cast
    ring
  · simp

/-- Equivalent expression of `angFourier_doublePoleKernel` using `heaviside`. -/
theorem angFourier_doublePoleKernel_eq_heaviside {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k =
      ((2 * Real.pi * k * Real.exp (-Γ * k) * heaviside k : ℝ) : ℂ) := by
  rw [angFourier_doublePoleKernel hΓ k, heaviside_def]
  split_ifs <;> simp

private lemma integrable_doublePoleKernel_mul_cexp {Γ : ℝ} (hΓ : Γ ≠ 0) (k : ℝ) :
    Integrable (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ)))
      volume := by
  refine (integrable_litKernel 0 hΓ).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact ((continuous_doublePoleKernel 0 hΓ).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · rw [norm_mul, norm_doublePoleKernel_eq_litKernel]
    have hnorm : ‖Complex.exp (-I * (k : ℂ) * (ω : ℂ))‖ = 1 := by
      have heq : -I * (k : ℂ) * (ω : ℂ) = ((-(k * ω) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]

private lemma tendsto_inv_add_I_mul_mul_cexp_atTop (Γ k : ℝ) :
    Tendsto
      (fun x : ℝ ↦ (((x : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (x : ℂ))))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun x : ℝ ↦ (|x|)⁻¹) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_mul, norm_inv]
    have hnorm : ‖Complex.exp (-I * (k : ℂ) * (x : ℂ))‖ = 1 := by
      have heq : -I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
    have hre : |x| ≤ ‖(x : ℂ) + I * (Γ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + I * (Γ : ℂ))
    exact inv_anti₀ (abs_pos.2 hx.ne') hre
  · exact tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop

private lemma tendsto_inv_add_I_mul_mul_cexp_atBot (Γ k : ℝ) :
    Tendsto
      (fun x : ℝ ↦ (((x : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (x : ℂ))))
      atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun x : ℝ ↦ (|x|)⁻¹) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [norm_mul, norm_inv]
    have hnorm : ‖Complex.exp (-I * (k : ℂ) * (x : ℂ))‖ = 1 := by
      have heq : -I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
    have hre : |x| ≤ ‖(x : ℂ) + I * (Γ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + I * (Γ : ℂ))
    exact inv_anti₀ (abs_pos.2 hx.ne) hre
  · exact tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop

/-- Cauchy principal value Fourier transform of the complex Stieltjes kernel for `k ≠ 0`:
`lim_{R → ∞} ∫_{-R}^R K_CS(ω; 0, Γ) e^{-i k ω} dω = (2 π i / Γ) e^{-Γ k} Θ(k)` for `Γ > 0`. -/
theorem angFourierPV_csKernel {Γ : ℝ} (hΓ : 0 < Γ) {k : ℝ} (hk : k ≠ 0) :
    Tendsto
      (fun R : ℝ ↦ ∫ ω in -R..R, csKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ)))
      atTop
      (𝓝 (if 0 < k then
        (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(Γ : ℂ) * (k : ℂ)) else 0)) := by
  have hΓ0 : Γ ≠ 0 := hΓ.ne'
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΓ0
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have hIkc : (-I * (k : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hkc
  let F : ℝ → ℂ := fun ω ↦
    ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ)))
  have hderiv : ∀ ω : ℝ, HasDerivAt F
      (doublePoleKernel ω 0 Γ * (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ))) +
        ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) ω := by
    intro ω
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) + I * (Γ : ℂ))⁻¹)
        (doublePoleKernel ω 0 Γ) ω := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + I * (Γ : ℂ)) 1 ω := by
        have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
        have hadd := hx.add (hasDerivAt_const ω (I * (Γ : ℂ)))
        rwa [add_zero] at hadd
      have hinv := hlin.inv (by simpa using sub_add_I_mul_ne_zero ω 0 hΓ0)
      convert hinv using 1
      rw [doublePoleKernel_def, sub_zero, neg_div, one_div]
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-I * (k : ℂ) * (x : ℂ)) / (-I * (k : ℂ)))
        (Complex.exp (-I * (k : ℂ) * (ω : ℂ))) ω := by
      have hexp_arg : HasDerivAt (fun x : ℝ ↦ -I * (k : ℂ) * (x : ℂ)) (-I * (k : ℂ)) ω := by
        have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
        have hmul := hx.const_mul (-I * (k : ℂ))
        rwa [mul_one] at hmul
      have hexp := hexp_arg.cexp
      have hdiv := hexp.div_const (-I * (k : ℂ))
      convert hdiv using 1
      field_simp [hIkc]
    exact h1.mul h2
  have hcont_inv : Continuous (fun ω : ℝ ↦
      ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) :=
    ((Complex.continuous_ofReal.add continuous_const).inv₀ fun ω ↦ by
      simpa using sub_add_I_mul_ne_zero ω 0 hΓ0).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont_dp : Continuous (fun ω : ℝ ↦
      doublePoleKernel ω 0 Γ * (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ)))) :=
    (continuous_doublePoleKernel 0 hΓ0).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const _)
  have h_ibp : ∀ R : ℝ,
      (∫ ω in -R..R, csKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) =
        -((Γ : ℂ)⁻¹) * (F R - F (-R)) +
          ((Γ : ℂ)⁻¹ / (-I * (k : ℂ))) *
            (∫ ω in -R..R, doublePoleKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) := by
    intro R
    have hcont_sum : Continuous (fun ω : ℝ ↦
        doublePoleKernel ω 0 Γ * (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ))) +
          ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) :=
      hcont_dp.add hcont_inv
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ω _ ↦ hderiv ω) (hcont_sum.intervalIntegrable (-R) R)
    rw [intervalIntegral.integral_add (hcont_dp.intervalIntegrable (-R) R)
      (hcont_inv.intervalIntegrable (-R) R)] at hftc
    have h_inv_int :
        (∫ ω in -R..R, ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) =
          (F R - F (-R)) -
            (∫ ω in -R..R, doublePoleKernel ω 0 Γ *
              (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ)))) :=
      eq_sub_of_add_eq' hftc
    have h_cs :
        (∫ ω in -R..R, csKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) =
          -((Γ : ℂ)⁻¹) *
            (∫ ω in -R..R, ((ω : ℂ) + I * (Γ : ℂ))⁻¹ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [csKernel_def, sub_zero, mul_assoc]
    have h_dp_pull :
        (∫ ω in -R..R, doublePoleKernel ω 0 Γ *
            (Complex.exp (-I * (k : ℂ) * (ω : ℂ)) / (-I * (k : ℂ)))) =
          (-I * (k : ℂ))⁻¹ *
            (∫ ω in -R..R, doublePoleKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      ring
    rw [h_cs, h_inv_int, h_dp_pull]
    ring
  simp_rw [h_ibp]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_inv_add_I_mul_mul_cexp_atTop Γ k).div_const (-I * (k : ℂ))
    simpa [F, mul_div_assoc] using h
  have hF_bot : Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_add_I_mul_mul_cexp_atBot Γ k).comp tendsto_neg_atTop_atBot).div_const
      (-I * (k : ℂ))
    simpa [F, mul_div_assoc] using h
  have hbd : Tendsto (fun R : ℝ ↦ -((Γ : ℂ)⁻¹) * (F R - F (-R))) atTop (𝓝 0) := by
    have h := (hF_top.sub hF_bot).const_mul (-((Γ : ℂ)⁻¹))
    simpa using h
  have hdp :
      Tendsto
        (fun R : ℝ ↦ ∫ ω in -R..R, doublePoleKernel ω 0 Γ * Complex.exp (-I * (k : ℂ) * (ω : ℂ)))
        atTop (𝓝 (angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k)) := by
    rw [angFourier_def]
    exact intervalIntegral_tendsto_integral (integrable_doublePoleKernel_mul_cexp hΓ0 k)
      tendsto_neg_atTop_atBot tendsto_id
  have hmain := hbd.add (hdp.const_mul ((Γ : ℂ)⁻¹ / (-I * (k : ℂ))))
  rw [zero_add, angFourier_doublePoleKernel hΓ k] at hmain
  have hlim_eq :
      ((Γ : ℂ)⁻¹ / (-I * (k : ℂ))) *
          (if 0 < k then ((2 * Real.pi * k * Real.exp (-Γ * k) : ℝ) : ℂ) else 0) =
        if 0 < k then (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(Γ : ℂ) * (k : ℂ)) else 0 := by
    split_ifs with hkp
    · push_cast
      field_simp [hΓc, hkc, I_ne_zero]
      ring_nf
      rw [I_sq]
    · simp
  rwa [hlim_eq] at hmain

/-- Cauchy principal value of the complex Stieltjes kernel at `k = 0`:
`lim_{R → ∞} ∫_{-R}^R K_CS(ω; 0, Γ) dω = i π / Γ` for `Γ > 0`
(reflecting the symmetric Heaviside convention `Θ(0) = 1/2`). -/
theorem angFourierPV_csKernel_zero {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun R : ℝ ↦ ∫ ω in -R..R, csKernel ω 0 Γ) atTop
      (𝓝 ((Real.pi * I / (Γ : ℂ)))) := by
  have hΓ0 : Γ ≠ 0 := hΓ.ne'
  have h_eq : ∀ R : ℝ,
      (∫ ω in -R..R, csKernel ω 0 Γ) = I * ((∫ ω in -R..R, litKernel ω 0 Γ : ℝ) : ℂ) := by
    intro R
    have hcont_re : Continuous (fun ω : ℝ ↦ ((csKernel ω 0 Γ).re : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_csKernel 0 hΓ0))
    have hcont_im : Continuous (fun ω : ℝ ↦ I * ((litKernel ω 0 Γ : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_litKernel 0 hΓ0))
    have hdecomp :
        (∫ ω in -R..R, csKernel ω 0 Γ) =
          (∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) +
            (∫ ω in -R..R, I * ((litKernel ω 0 Γ : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_add (hcont_re.intervalIntegrable (-R) R)
        (hcont_im.intervalIntegrable (-R) R)]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [← im_csKernel_eq_litKernel ω 0 hΓ0, mul_comm I, Complex.re_add_im]
    have hre_zero : (∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := -R) (b := R)
        (f := fun ω : ℝ ↦ ((csKernel ω 0 Γ).re : ℂ))
      rw [neg_neg] at hneg
      have hanti :
          (∫ ω in -R..R, ((csKernel (-ω) 0 Γ).re : ℂ)) =
            -(∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ω _ ↦ ?_
        have h := re_csKernel_antisymm ω 0 hΓ0
        simp only [mul_zero, zero_sub] at h
        rw [h, Complex.ofReal_neg]
      have h2 : (∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) =
          -(∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) := hneg.symm.trans hanti
      have h3 : (2 : ℂ) * (∫ ω in -R..R, ((csKernel ω 0 Γ).re : ℂ)) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
    rw [hdecomp, hre_zero, zero_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  simp_rw [h_eq]
  have hlit : Tendsto (fun R : ℝ ↦ ∫ ω in -R..R, litKernel ω 0 Γ) atTop (𝓝 (Real.pi / Γ)) := by
    rw [← integral_litKernel 0 hΓ]
    exact intervalIntegral_tendsto_integral (integrable_litKernel 0 hΓ0)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ ↦ ((∫ ω in -R..R, litKernel ω 0 Γ : ℝ) : ℂ)) atTop
      (𝓝 ((Real.pi / Γ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hlit
  have hmul := hlim.const_mul I
  have hval : (Real.pi * I / (Γ : ℂ)) = I * ((Real.pi / Γ : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [hval]

private def csFourierHat (Γ ξ : ℝ) : ℂ :=
  if 0 < ξ then
    (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(2 * Real.pi * (Γ : ℂ) * (ξ : ℂ)))
  else 0

private lemma measurable_csFourierHat (Γ : ℝ) : Measurable (csFourierHat Γ) := by
  have heq : csFourierHat Γ = Set.indicator (Ioi (0 : ℝ)) (fun ξ : ℝ ↦
      (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(2 * Real.pi * (Γ : ℂ) * (ξ : ℂ)))) := by
    ext ξ
    simp [csFourierHat, Set.indicator_apply]
  rw [heq]
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact measurable_const.mul (Complex.continuous_exp.comp (by fun_prop)).measurable

private lemma fourierInv_real_eq_integral (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ξ * x) * I) * f ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma integrable_csFourierHat {Γ : ℝ} (hΓ : 0 < Γ) :
    Integrable (csFourierHat Γ) volume := by
  have heq : csFourierHat Γ = Set.indicator (Ioi (0 : ℝ)) (fun ξ : ℝ ↦
      (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp ((-(2 * Real.pi * (Γ : ℂ))) * (ξ : ℂ))) := by
    ext ξ
    by_cases hξ : 0 < ξ
    · simp [csFourierHat, hξ, Set.indicator_of_mem, neg_mul]
    · simp [csFourierHat, hξ, Set.indicator_of_notMem]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  have ha : (-(2 * Real.pi * (Γ : ℂ))).re < 0 := by
    have hre : (-(2 * Real.pi * (Γ : ℂ))).re = -(2 * Real.pi * Γ) := by
      have : -(2 * Real.pi * (Γ : ℂ)) = ((-(2 * Real.pi * Γ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    linarith [mul_pos Real.two_pi_pos hΓ]
  exact (integrableOn_exp_mul_complex_Ioi ha 0).const_mul _

private lemma memLp_csFourierHat {Γ : ℝ} (hΓ : 0 < Γ) :
    MemLp (csFourierHat Γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_csFourierHat Γ).aestronglyMeasurable).2 ?_
  have heq : (fun ξ : ℝ ↦ ‖csFourierHat Γ ξ‖ ^ 2) =
      Set.indicator (Ioi (0 : ℝ)) (fun ξ : ℝ ↦
        (2 * Real.pi / Γ) ^ 2 * Real.exp (-(4 * Real.pi * Γ) * ξ)) := by
    ext ξ
    by_cases hξ : 0 < ξ
    · simp only [csFourierHat, hξ, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem, norm_mul,
        norm_div, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hΓ]
      have hre : (-(2 * Real.pi * (Γ : ℂ) * (ξ : ℂ))).re = -(2 * Real.pi * Γ * ξ) := by
        have : -(2 * Real.pi * (Γ : ℂ) * (ξ : ℂ)) = ((-(2 * Real.pi * Γ * ξ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [Complex.norm_exp, hre, mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · simp [csFourierHat, hξ, Set.indicator_of_notMem]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_Ioi (by linarith [mul_pos Real.two_pi_pos hΓ]) 0).const_mul _

private lemma fourierInv_csFourierHat {Γ : ℝ} (hΓ : 0 < Γ) (ω : ℝ) :
    𝓕⁻ (csFourierHat Γ) ω = csKernel ω 0 Γ := by
  rw [fourierInv_real_eq_integral]
  set a : ℂ := -((2 * Real.pi : ℂ) * ((Γ : ℂ) - I * (ω : ℂ)))
  have heq :
      (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ξ * ω) * I) * csFourierHat Γ ξ) =
        Set.indicator (Ioi (0 : ℝ)) (fun ξ : ℝ ↦
          (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (a * (ξ : ℂ))) := by
    ext ξ
    by_cases hξ : 0 < ξ
    · simp only [csFourierHat, hξ, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [a]
      push_cast
      ring
    · simp [csFourierHat, hξ, Set.indicator_of_notMem]
  have ha_re : a.re < 0 := by
    have hre : a.re = -(2 * Real.pi * Γ) := by
      simp [a, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    rw [hre]
    linarith [mul_pos Real.two_pi_pos hΓ]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi ha_re 0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΓ.ne'
  have hden : ((ω : ℂ) + I * (Γ : ℂ)) ≠ 0 := by simpa using sub_add_I_mul_ne_zero ω 0 hΓ.ne'
  have ha_eq : a = 2 * (Real.pi : ℂ) * I * ((ω : ℂ) + I * (Γ : ℂ)) := by
    simp only [a]
    ring_nf
    rw [I_sq]
    ring
  rw [csKernel_def, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ha_eq]
  field_simp [hpi, hΓc, hden, I_ne_zero]

private lemma coeFn_fourierInv_toLp {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    hg.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

/-- `L²` Plancherel Fourier transform of the complex Stieltjes kernel:
`𝓕 (K_CS(·; 0, Γ)) = (2 π i / Γ) e^{-2 π Γ ξ} Θ(ξ)` almost everywhere for `Γ > 0`
(in unit-frequency variable `ξ = k / (2 π)`). -/
theorem fourier_lp_csKernel {Γ : ℝ} (hΓ : 0 < Γ) :
    ⇑(𝓕 ((memLp_csKernel 0 hΓ.ne').toLp (fun ω : ℝ ↦ csKernel ω 0 Γ)) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦
        if 0 < ξ then
          (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(2 * Real.pi * (Γ : ℂ) * (ξ : ℂ)))
        else 0 := by
  have hg₁ : Integrable (csFourierHat Γ) volume := integrable_csFourierHat hΓ
  have hg₂ : MemLp (csFourierHat Γ) 2 volume := memLp_csFourierHat hΓ
  have hinv_ae :
      ⇑(𝓕⁻ (hg₂.toLp (csFourierHat Γ)) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ω : ℝ ↦ csKernel ω 0 Γ := by
    filter_upwards [coeFn_fourierInv_toLp hg₁ hg₂] with ω hω
    rw [hω, fourierInv_csFourierHat hΓ ω]
  have hinv_eq :
      (𝓕⁻ (hg₂.toLp (csFourierHat Γ)) : Lp ℂ 2 (volume : Measure ℝ)) =
        (memLp_csKernel 0 hΓ.ne').toLp (fun ω : ℝ ↦ csKernel ω 0 Γ) :=
    Lp.ext (hinv_ae.trans (memLp_csKernel 0 hΓ.ne').coeFn_toLp.symm)
  have hF_eq :
      (𝓕 ((memLp_csKernel 0 hΓ.ne').toLp (fun ω : ℝ ↦ csKernel ω 0 Γ)) :
          Lp ℂ 2 (volume : Measure ℝ)) =
        hg₂.toLp (csFourierHat Γ) := by
    rw [← hinv_eq, FourierTransform.fourier_fourierInv_eq]
  rw [hF_eq]
  exact hg₂.coeFn_toLp

/-! ### Convolution representation, Fourier multiplication, and argument-order erratum -/

/-- Integral transform of a response function `R` against a kernel `K`:
`L(σ) = ∫ ω, K(ω; σ, Γ) R(ω) dω`. -/
def responseTransform (K : ℝ → ℝ → ℝ → ℂ) (R : ℝ → ℂ) (Γ σ : ℝ) : ℂ :=
  ∫ ω : ℝ, K ω σ Γ * R ω

/-- Defining formula for `responseTransform`. -/
theorem responseTransform_def (K : ℝ → ℝ → ℝ → ℂ) (R : ℝ → ℂ) (Γ σ : ℝ) :
    responseTransform K R Γ σ = ∫ ω : ℝ, K ω σ Γ * R ω := by
  rfl

/-- Reflected single-argument kernel `x ↦ K(-x; 0, Γ)` entering the convolution
representation `L = (reflectedKernel K Γ) * R`. -/
def reflectedKernel (K : ℝ → ℝ → ℝ → ℂ) (Γ x : ℝ) : ℂ :=
  K (-x) 0 Γ

/-- Defining formula for `reflectedKernel`. -/
theorem reflectedKernel_def (K : ℝ → ℝ → ℝ → ℂ) (Γ x : ℝ) :
    reflectedKernel K Γ x = K (-x) 0 Γ := by
  rfl

/-- For any translation-invariant kernel `K(ω; σ, Γ) = K(ω - σ; 0, Γ)`, the integral
transform `responseTransform K R Γ` is the exact convolution of `reflectedKernel K Γ` with `R`. -/
theorem responseTransform_eq_convolution (K : ℝ → ℝ → ℝ → ℂ) (R : ℝ → ℂ) (Γ σ : ℝ)
    (hshift : ∀ ω σ', K ω σ' Γ = K (ω - σ') 0 Γ) :
    responseTransform K R Γ σ =
      MeasureTheory.convolution (reflectedKernel K Γ) R (ContinuousLinearMap.mul ℂ ℂ) volume σ := by
  rw [responseTransform_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply', reflectedKernel_def]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t : ℝ ↦ K (-t) 0 Γ * R (σ - t)) volume σ
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have h1 : -(σ - ω) = ω - σ := by ring
  have h2 : σ - (σ - ω) = ω := by ring
  rw [h1, h2, hshift ω σ]

/-- Fourier multiplication law for a convolution `f ⋆ g` under `angFourier`. -/
theorem angFourier_convolution {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (k : ℝ) :
    angFourier (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) k =
      angFourier f k * angFourier g k := by
  rw [angFourier_eq_realFourierIntegral, angFourier_eq_realFourierIntegral,
    angFourier_eq_realFourierIntegral]
  exact Real.fourier_mul_convolution_eq hf hg (k / (2 * Real.pi))

/-- Fourier multiplication law for the Lorentzian integral transform:
since `K_LIT` is even, `L̃_LIT(k) = (π / Γ) e^{-Γ |k|} R̃(k)`. -/
theorem angFourier_responseTransform_lit {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (responseTransform (fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)) R Γ) k =
      ((Real.pi / Γ * Real.exp (-Γ * |k|) : ℝ) : ℂ) * angFourier R k := by
  let K : ℝ → ℝ → ℝ → ℂ := fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)
  have hconv : responseTransform K R Γ =
      MeasureTheory.convolution (reflectedKernel K Γ) R (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun σ ↦ responseTransform_eq_convolution K R Γ σ fun ω σ' ↦ by
      exact congrArg Complex.ofReal (litKernel_shift ω σ' Γ)
  have hrefl : reflectedKernel K Γ = fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ) := by
    ext ω
    simp only [reflectedKernel_def, K, litKernel_def, sub_zero, neg_sq]
  have hK_int : Integrable (reflectedKernel K Γ) volume := by
    rw [hrefl]
    exact (integrable_litKernel 0 hΓ.ne').ofReal
  rw [hconv, angFourier_convolution hK_int hR k, hrefl, angFourier_litKernel hΓ k]

/-- Fourier multiplication law for the double-pole integral transform:
because `K₂(ω; σ, Γ) = K₂(ω - σ; 0, Γ)` is not even, the convolution multiplier is
`K̃₂(-k)` rather than `K̃₂(k)`. -/
theorem angFourier_responseTransform_doublePole {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (responseTransform doublePoleKernel R Γ) k =
      angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) (-k) * angFourier R k := by
  have hconv : responseTransform doublePoleKernel R Γ =
      MeasureTheory.convolution (reflectedKernel doublePoleKernel Γ) R
        (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun σ ↦ responseTransform_eq_convolution doublePoleKernel R Γ σ fun ω σ' ↦
      doublePoleKernel_shift ω σ' Γ
  have hrefl : reflectedKernel doublePoleKernel Γ = fun ω : ℝ ↦ doublePoleKernel (-ω) 0 Γ :=
    funext (reflectedKernel_def doublePoleKernel Γ)
  have hK_int : Integrable (reflectedKernel doublePoleKernel Γ) volume := by
    rw [hrefl]
    exact (integrable_doublePoleKernel 0 hΓ.ne').comp_neg
  rw [hconv, angFourier_convolution hK_int hR k, hrefl]
  rw [angFourier_comp_neg (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k]

/-- Explicit form of `angFourier_responseTransform_doublePole`:
supported on `k < 0` with multiplier `-2 π k e^{Γ k}`. -/
theorem angFourier_responseTransform_doublePole_eq {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    angFourier (responseTransform doublePoleKernel R Γ) k =
      (if k < 0 then ((-2 * Real.pi * k * Real.exp (Γ * k) : ℝ) : ℂ) else 0) * angFourier R k := by
  rw [angFourier_responseTransform_doublePole hR hΓ k, angFourier_doublePoleKernel hΓ (-k)]
  congr 1
  by_cases hk : k < 0
  · have hpos : 0 < -k := neg_pos.2 hk
    simp only [hk, hpos, ↓reduceIte]
    congr 1
    ring_nf
  · have hnpos : ¬ (0 < -k) := by linarith
    simp [hk, hnpos]

/-- Convolution argument-order counterexample: for the integrable response
`R(ω) = K_LIT(ω; 0, 1)` at `Γ = 1` and `k = 1`, the actual transform satisfies `L̃₂(1) = 0`,
whereas `K̃₂(1) R̃(1) ≠ 0`. This demonstrates that `K₂(ω; σ, Γ) = K₂(ω - σ; 0, Γ)` produces
the reflected Fourier multiplier `K̃₂(-k)` in the convolution product rather than `K̃₂(k)`. -/
theorem erratum_convolution_sign_counterexample :
    let R : ℝ → ℂ := fun ω ↦ (litKernel ω 0 1 : ℂ)
    angFourier (responseTransform doublePoleKernel R 1) 1 = 0 ∧
      angFourier (responseTransform doublePoleKernel R 1) 1 ≠
        angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 1) 1 * angFourier R 1 := by
  intro R
  have hR_int : Integrable R volume := (integrable_litKernel 0 one_ne_zero).ofReal
  have hL : angFourier (responseTransform doublePoleKernel R 1) 1 = 0 := by
    rw [angFourier_responseTransform_doublePole hR_int zero_lt_one 1,
      angFourier_doublePoleKernel zero_lt_one (-1)]
    norm_num
  refine ⟨hL, ?_⟩
  rw [hL, angFourier_doublePoleKernel zero_lt_one 1, angFourier_litKernel zero_lt_one 1]
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  simp only [h1, ↓reduceIte]
  refine (mul_ne_zero ?_ ?_).symm
  · exact Complex.ofReal_ne_zero.2 (by positivity)
  · exact Complex.ofReal_ne_zero.2 (by positivity)

private def csTransformMultiplier (Γ : ℝ) (R : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (if ξ < 0 then
    (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (2 * Real.pi * (Γ : ℂ) * (ξ : ℂ))
  else 0) * angFourier R (2 * Real.pi * ξ)

private lemma csTransformMultiplier_eq (Γ : ℝ) (R : ℝ → ℂ) (ξ : ℝ) :
    csTransformMultiplier Γ R ξ = csFourierHat Γ (-ξ) * angFourier R (2 * Real.pi * ξ) := by
  unfold csTransformMultiplier csFourierHat
  by_cases hξ : ξ < 0
  · have hneg : 0 < -ξ := neg_pos.2 hξ
    simp only [hξ, hneg, ↓reduceIte]
    congr 3
    push_cast
    ring
  · have hnpos : ¬ (0 < -ξ) := by linarith
    simp [hξ, hnpos]

private lemma integrable_csTransformMultiplier {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    Integrable (csTransformMultiplier Γ R) volume := by
  have hneg : Integrable (fun ξ : ℝ ↦ csFourierHat Γ (-ξ)) volume :=
    (integrable_csFourierHat hΓ).comp_neg
  have hcont_ang : Continuous (fun ξ : ℝ ↦ angFourier R (2 * Real.pi * ξ)) :=
    (continuous_angFourier hR).comp (continuous_const.mul continuous_id)
  have hmeas : AEStronglyMeasurable (csTransformMultiplier Γ R) volume := by
    have heq : csTransformMultiplier Γ R =
        fun ξ : ℝ ↦ csFourierHat Γ (-ξ) * angFourier R (2 * Real.pi * ξ) :=
      funext (csTransformMultiplier_eq Γ R)
    rw [heq]
    exact hneg.aestronglyMeasurable.mul hcont_ang.aestronglyMeasurable
  refine (hneg.norm.const_mul (∫ ω : ℝ, ‖R ω‖)).mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  rw [csTransformMultiplier_eq, norm_mul, mul_comm (∫ ω : ℝ, ‖R ω‖)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [angFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hnorm : ‖Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (ω : ℂ))‖ = 1 := by
    have heq : -I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (ω : ℂ) =
        ((-(2 * Real.pi * ξ * ω) : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm, mul_one]

private lemma memLp_csTransformMultiplier {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    MemLp (csTransformMultiplier Γ R) 2 volume := by
  have hneg_sq : Integrable (fun ξ : ℝ ↦ ‖csFourierHat Γ (-ξ)‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm
      (measurable_csFourierHat Γ).aestronglyMeasurable).1 (memLp_csFourierHat hΓ)).comp_neg
  have hneg : MemLp (fun ξ : ℝ ↦ csFourierHat Γ (-ξ)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((measurable_csFourierHat Γ).comp measurable_neg).aestronglyMeasurable).2 hneg_sq
  have hcont_ang : Continuous (fun ξ : ℝ ↦ angFourier R (2 * Real.pi * ξ)) :=
    (continuous_angFourier hR).comp (continuous_const.mul continuous_id)
  have hmeas : AEStronglyMeasurable (csTransformMultiplier Γ R) volume := by
    have heq : csTransformMultiplier Γ R =
        fun ξ : ℝ ↦ csFourierHat Γ (-ξ) * angFourier R (2 * Real.pi * ξ) :=
      funext (csTransformMultiplier_eq Γ R)
    rw [heq]
    exact hneg.aestronglyMeasurable.mul hcont_ang.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  refine (hneg_sq.const_mul ((∫ ω : ℝ, ‖R ω‖) ^ 2)).mono'
    (hmeas.norm.pow 2) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), csTransformMultiplier_eq, norm_mul, mul_pow,
    mul_comm ((∫ ω : ℝ, ‖R ω‖) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hbd : ‖angFourier R (2 * Real.pi * ξ)‖ ≤ ∫ ω : ℝ, ‖R ω‖ := by
    rw [angFourier_def]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hnorm : ‖Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (ω : ℂ))‖ = 1 := by
      have heq : -I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (ω : ℂ) =
          ((-(2 * Real.pi * ξ * ω) : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hbd 2

/-- Exact inverse-Fourier integral representation of the complex Stieltjes transform for any
integrable response `R`:
`L_CS(σ) = 𝓕⁻ [ ξ ↦ K̃_CS(-2 π ξ) R̃(2 π ξ) ](σ)`. -/
theorem responseTransform_cs_eq_fourierInv {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) (σ : ℝ) :
    responseTransform csKernel R Γ σ =
      𝓕⁻ (fun ξ : ℝ ↦
        (if ξ < 0 then
          (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (2 * Real.pi * (Γ : ℂ) * (ξ : ℂ))
        else 0) * angFourier R (2 * Real.pi * ξ)) σ := by
  rw [responseTransform_def]
  let F : ℝ → ℝ → ℂ := fun ω ξ ↦
    (Complex.exp (↑(2 * Real.pi * ξ * (ω - σ)) * I) * csFourierHat Γ ξ) * R ω
  have hcs : ∀ ω : ℝ,
      csKernel ω σ Γ * R ω = ∫ ξ : ℝ, F ω ξ := by
    intro ω
    rw [csKernel_shift, ← fourierInv_csFourierHat hΓ (ω - σ),
      fourierInv_real_eq_integral, ← integral_mul_const]
  simp_rw [hcs]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hexp : Continuous (fun z : ℝ × ℝ ↦
        Complex.exp (↑(2 * Real.pi * z.2 * (z.1 - σ)) * I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
    have hhat : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ csFourierHat Γ z.2) (volume.prod volume) :=
      (measurable_csFourierHat Γ).aestronglyMeasurable.comp_snd
    have hR1 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ R z.1) (volume.prod volume) :=
      hR.aestronglyMeasurable.comp_fst
    exact ((hexp.aestronglyMeasurable.mul hhat).mul hR1).congr (Eventually.of_forall fun z ↦ rfl)
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hR.norm.mul_prod (integrable_csFourierHat hΓ).norm).mono' hF_meas
      (Eventually.of_forall fun z ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_comm ‖csFourierHat Γ z.2‖]
  rw [integral_integral_swap hF_int]
  have h_inner : ∀ ξ : ℝ,
      (∫ ω : ℝ, F ω ξ) =
        Complex.exp (↑(-2 * Real.pi * ξ * σ) * I) *
          (csFourierHat Γ ξ * angFourier R (-(2 * Real.pi * ξ))) := by
    intro ξ
    have heq : (fun ω : ℝ ↦ F ω ξ) =
        fun ω : ℝ ↦
          (Complex.exp (↑(-2 * Real.pi * ξ * σ) * I) * csFourierHat Γ ξ) *
            (R ω * Complex.exp (-I * ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * (ω : ℂ))) := by
      ext ω
      dsimp only [F]
      have hexp : Complex.exp (↑(2 * Real.pi * ξ * (ω - σ)) * I) =
          Complex.exp (↑(-2 * Real.pi * ξ * σ) * I) *
            Complex.exp (-I * ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * (ω : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [heq, integral_const_mul, ← angFourier_def, mul_assoc]
  simp_rw [h_inner]
  rw [← MeasureTheory.integral_neg_eq_self _ volume, fourierInv_real_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have heq_ang : -(2 * Real.pi * (-ξ)) = 2 * Real.pi * ξ := by ring
  have heq_exp : Complex.exp (↑(-2 * Real.pi * (-ξ) * σ) * I) =
      Complex.exp (↑(2 * Real.pi * ξ * σ) * I) := by
    congr 1
    push_cast
    ring
  rw [heq_ang, ← csTransformMultiplier_eq Γ R ξ, csTransformMultiplier, heq_exp]

/-- For any integrable response `R` and width `Γ > 0`, the complex Stieltjes transform
`responseTransform csKernel R Γ` belongs to `L²(ℝ)`. -/
theorem memLp_responseTransform_cs {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    MemLp (responseTransform csKernel R Γ) 2 volume := by
  have hm₁ := integrable_csTransformMultiplier hR hΓ
  have hm₂ := memLp_csTransformMultiplier hR hΓ
  have hae : (⇑(𝓕⁻ (hm₂.toLp (csTransformMultiplier Γ R)) : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume]
      responseTransform csKernel R Γ := by
    filter_upwards [coeFn_fourierInv_toLp hm₁ hm₂] with σ hσ
    rw [hσ, responseTransform_cs_eq_fourierInv hR hΓ σ]
    rfl
  exact (Lp.memLp _).ae_eq hae

/-- `L²` Plancherel Fourier multiplication law for the complex Stieltjes transform:
because `K_CS(ω; σ, Γ) = K_CS(ω - σ; 0, Γ)` is not even, the multiplier is `K̃_CS(-k)` rather
than `K̃_CS(k)` (in unit-frequency variable `ξ = k / (2 π)`, supported on `ξ < 0`). -/
theorem fourier_lp_responseTransform_cs {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    ⇑(𝓕 ((memLp_responseTransform_cs hR hΓ).toLp (responseTransform csKernel R Γ)) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦
        (if ξ < 0 then
          (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (2 * Real.pi * (Γ : ℂ) * (ξ : ℂ))
        else 0) * angFourier R (2 * Real.pi * ξ) := by
  have hm₁ := integrable_csTransformMultiplier hR hΓ
  have hm₂ := memLp_csTransformMultiplier hR hΓ
  have hinv_ae :
      ⇑(𝓕⁻ (hm₂.toLp (csTransformMultiplier Γ R)) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        responseTransform csKernel R Γ := by
    filter_upwards [coeFn_fourierInv_toLp hm₁ hm₂] with σ hσ
    rw [hσ, responseTransform_cs_eq_fourierInv hR hΓ σ]
    rfl
  have hinv_eq :
      (𝓕⁻ (hm₂.toLp (csTransformMultiplier Γ R)) : Lp ℂ 2 (volume : Measure ℝ)) =
        (memLp_responseTransform_cs hR hΓ).toLp (responseTransform csKernel R Γ) :=
    Lp.ext (hinv_ae.trans (memLp_responseTransform_cs hR hΓ).coeFn_toLp.symm)
  have hF_eq :
      (𝓕 ((memLp_responseTransform_cs hR hΓ).toLp (responseTransform csKernel R Γ)) :
          Lp ℂ 2 (volume : Measure ℝ)) =
        hm₂.toLp (csTransformMultiplier Γ R) := by
    rw [← hinv_eq, FourierTransform.fourier_fourierInv_eq]
  rw [hF_eq]
  exact hm₂.coeFn_toLp

/-- Convolution argument-order counterexample for `csKernel`: for `R(ω) = K_LIT(ω; 0, 1)` at
`Γ = 1`, the `L²` Fourier transform of `responseTransform csKernel R 1` vanishes almost
everywhere on `{ξ | 0 < ξ}`, whereas the unreflected product `K̃_CS(2πξ) R̃(2πξ)` is nonzero for
every `ξ > 0`. -/
theorem erratum_convolution_sign_counterexample_cs :
    let R : ℝ → ℂ := fun ω ↦ (litKernel ω 0 1 : ℂ)
    have hR : Integrable R volume := (integrable_litKernel 0 one_ne_zero).ofReal
    (∀ᵐ ξ ∂volume, 0 < ξ →
      ⇑(𝓕 ((memLp_responseTransform_cs hR zero_lt_one).toLp
        (responseTransform csKernel R 1)) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0) ∧
      ∀ ξ : ℝ, 0 < ξ →
        (if 0 < ξ then
          (2 * Real.pi * I / (1 : ℂ)) * Complex.exp (-(2 * Real.pi * (1 : ℂ) * (ξ : ℂ)))
        else 0) * angFourier R (2 * Real.pi * ξ) ≠ 0 := by
  intro R hR
  refine ⟨?_, ?_⟩
  · filter_upwards [fourier_lp_responseTransform_cs hR zero_lt_one] with ξ hξ hpos
    rw [hξ]
    have hnot : ¬ (ξ < 0) := not_lt.2 hpos.le
    simp [hnot]
  · intro ξ hpos
    rw [angFourier_litKernel zero_lt_one (2 * Real.pi * ξ)]
    simp only [hpos, ↓reduceIte]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2
        Real.pi_ne_zero)) I_ne_zero) one_ne_zero
    · exact Complex.ofReal_ne_zero.2 (by positivity)

/-! ### Real-response Hermitian symmetry, Fourier inversion, and one-sided invertibility -/

/-- Explicit Fourier deconvolution identity for the Lorentzian integral transform: for any
continuous integrable response `R` whose Fourier transform is integrable, `R` is recovered via
`𝓕⁻ [ L̃_LIT(2πξ) / K̃_LIT(2πξ) ]`. -/
theorem fourier_inversion_lit {Γ : ℝ} (hΓ : 0 < Γ) {R : ℝ → ℂ}
    (hR_cont : Continuous R) (hR_int : Integrable R volume)
    (hF_int : Integrable (angFourier R) volume) :
    R = 𝓕⁻ (fun ξ : ℝ ↦
      angFourier (responseTransform (fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)) R Γ) (2 * Real.pi * ξ) /
        angFourier (fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ)) (2 * Real.pi * ξ)) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFf_eq : (fun ξ : ℝ ↦
      angFourier (responseTransform (fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)) R Γ) (2 * Real.pi * ξ) /
        angFourier (fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ)) (2 * Real.pi * ξ)) = 𝓕 R := by
    ext ξ
    rw [angFourier_responseTransform_lit hR_int hΓ (2 * Real.pi * ξ),
      angFourier_litKernel hΓ (2 * Real.pi * ξ)]
    have hc_ne : ((Real.pi / Γ * Real.exp (-Γ * |2 * Real.pi * ξ|) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity)
    rw [mul_div_cancel_left₀ _ hc_ne, angFourier_eq_realFourierIntegral,
      mul_div_cancel_left₀ ξ h2pi_ne]
  have hFf_int : Integrable (𝓕 R) volume := by
    have hcomp : 𝓕 R = fun ξ : ℝ ↦ angFourier R (2 * Real.pi * ξ) := by
      ext ξ
      rw [angFourier_eq_realFourierIntegral, mul_div_cancel_left₀ ξ h2pi_ne]
    rw [hcomp]
    exact hF_int.comp_mul_left' h2pi_ne
  rw [hFf_eq]
  exact (hR_cont.fourierInv_fourier_eq hR_int hFf_int).symm

/-- Local recovery of the Lorentzian integral transform from the imaginary part of the complex
Stieltjes transform for any real-valued integrable response `R`. -/
theorem im_responseTransform_cs_eq_lit {Γ : ℝ} (hΓ : 0 < Γ) {R : ℝ → ℝ}
    (hR_int : Integrable R volume) (σ : ℝ) :
    (responseTransform csKernel (fun ω : ℝ ↦ (R ω : ℂ)) Γ σ).im =
      ∫ ω : ℝ, litKernel ω σ Γ * R ω := by
  rw [responseTransform_def]
  have hint : Integrable (fun ω : ℝ ↦ csKernel ω σ Γ * (R ω : ℂ)) volume := by
    refine (hR_int.norm.const_mul (Γ ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (continuous_csKernel σ hΓ.ne').aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hR_int.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (norm_csKernel_le ω σ hΓ.ne') (norm_nonneg _)
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp [im_csKernel_eq_litKernel ω σ hΓ.ne']

/-- Injectivity of the complex Stieltjes transform on real-valued responses via its imaginary part
and Fourier deconvolution of `K_LIT`. -/
theorem real_response_unique_of_csTransform {Γ : ℝ} (hΓ : 0 < Γ)
    {R₁ R₂ : ℝ → ℝ}
    (hR₁_cont : Continuous R₁) (hR₂_cont : Continuous R₂)
    (hR₁_int : Integrable R₁ volume) (hR₂_int : Integrable R₂ volume)
    (hF₁_int : Integrable (angFourier fun ω : ℝ ↦ (R₁ ω : ℂ)) volume)
    (hF₂_int : Integrable (angFourier fun ω : ℝ ↦ (R₂ ω : ℂ)) volume)
    (heq : responseTransform csKernel (fun ω : ℝ ↦ (R₁ ω : ℂ)) Γ =
      responseTransform csKernel (fun ω : ℝ ↦ (R₂ ω : ℂ)) Γ) :
    R₁ = R₂ := by
  have hlit_eq :
      responseTransform (fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)) (fun ω : ℝ ↦ (R₁ ω : ℂ)) Γ =
        responseTransform (fun ω σ Γ ↦ (litKernel ω σ Γ : ℂ)) (fun ω : ℝ ↦ (R₂ ω : ℂ)) Γ := by
    ext σ
    have him := congrArg Complex.im (congrFun heq σ)
    rw [im_responseTransform_cs_eq_lit hΓ hR₁_int σ,
      im_responseTransform_cs_eq_lit hΓ hR₂_int σ] at him
    have hint1 : Integrable (fun ω : ℝ ↦ litKernel ω σ Γ * R₁ ω) volume := by
      refine (hR₁_int.norm.const_mul (Γ ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact (continuous_litKernel σ hΓ.ne').aestronglyMeasurable.mul hR₁_int.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (litKernel_pos ω σ hΓ.ne')]
        exact mul_le_mul_of_nonneg_right (litKernel_le_peak ω σ hΓ.ne') (norm_nonneg _)
    have hint2 : Integrable (fun ω : ℝ ↦ litKernel ω σ Γ * R₂ ω) volume := by
      refine (hR₂_int.norm.const_mul (Γ ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact (continuous_litKernel σ hΓ.ne').aestronglyMeasurable.mul hR₂_int.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (litKernel_pos ω σ hΓ.ne')]
        exact mul_le_mul_of_nonneg_right (litKernel_le_peak ω σ hΓ.ne') (norm_nonneg _)
    rw [responseTransform_def, responseTransform_def]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofRealCLM_apply]
    rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint1,
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint2, him]
  have h1 := fourier_inversion_lit hΓ (R := fun ω : ℝ ↦ (R₁ ω : ℂ))
    (Complex.continuous_ofReal.comp hR₁_cont) hR₁_int.ofReal hF₁_int
  have h2 := fourier_inversion_lit hΓ (R := fun ω : ℝ ↦ (R₂ ω : ℂ))
    (Complex.continuous_ofReal.comp hR₂_cont) hR₂_int.ofReal hF₂_int
  rw [hlit_eq] at h1
  ext ω
  exact Complex.ofReal_injective (congrFun (h1.trans h2.symm) ω)

/-- Hermitian symmetry of the angular-frequency Fourier transform of a real-valued function:
`R̃(-k) = star (R̃(k))`. -/
theorem angFourier_neg_eq_star_of_real (R : ℝ → ℝ) (k : ℝ) :
    angFourier (fun ω : ℝ ↦ (R ω : ℂ)) (-k) = star (angFourier (fun ω : ℝ ↦ (R ω : ℂ)) k) := by
  rw [angFourier_def, angFourier_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Injectivity of the double-pole transform on real-valued responses:
although the convolution multiplier `K̃₂(-k)` vanishes for all `k ≥ 0`, Hermitian symmetry
of real responses allows unique recovery of `R` from `responseTransform doublePoleKernel R Γ`. -/
theorem real_response_unique_of_doublePoleTransform {Γ : ℝ} (hΓ : 0 < Γ)
    {R₁ R₂ : ℝ → ℝ}
    (hR₁_cont : Continuous R₁) (hR₂_cont : Continuous R₂)
    (hR₁_int : Integrable R₁ volume) (hR₂_int : Integrable R₂ volume)
    (hF₁_int : Integrable (angFourier fun ω : ℝ ↦ (R₁ ω : ℂ)) volume)
    (hF₂_int : Integrable (angFourier fun ω : ℝ ↦ (R₂ ω : ℂ)) volume)
    (heq : responseTransform doublePoleKernel (fun ω : ℝ ↦ (R₁ ω : ℂ)) Γ =
      responseTransform doublePoleKernel (fun ω : ℝ ↦ (R₂ ω : ℂ)) Γ) :
    R₁ = R₂ := by
  let f₁ : ℝ → ℂ := fun ω ↦ (R₁ ω : ℂ)
  let f₂ : ℝ → ℂ := fun ω ↦ (R₂ ω : ℂ)
  have hf₁_int : Integrable f₁ volume := hR₁_int.ofReal
  have hf₂_int : Integrable f₂ volume := hR₂_int.ofReal
  have hneg_eq : Set.EqOn (angFourier f₁) (angFourier f₂) (Iio (0 : ℝ)) := by
    intro k hk
    have h := congrFun (congrArg angFourier heq) k
    rw [angFourier_responseTransform_doublePole_eq hf₁_int hΓ k,
      angFourier_responseTransform_doublePole_eq hf₂_int hΓ k] at h
    have hk' : k < 0 := hk
    simp only [hk', ↓reduceIte] at h
    have hc_ne : ((-2 * Real.pi * k * Real.exp (Γ * k) : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 ?_
      have hpos : 0 < -k := neg_pos.2 hk'
      have hval : -2 * Real.pi * k * Real.exp (Γ * k) =
          2 * Real.pi * (-k) * Real.exp (Γ * k) := by ring
      rw [hval]
      positivity
    exact mul_left_cancel₀ hc_ne h
  have hpos_eq : ∀ k : ℝ, 0 < k → angFourier f₁ k = angFourier f₂ k := by
    intro k hk
    have h1 := angFourier_neg_eq_star_of_real R₁ (-k)
    have h2 := angFourier_neg_eq_star_of_real R₂ (-k)
    rw [neg_neg] at h1 h2
    rw [h1, h2, hneg_eq (neg_lt_zero.2 hk)]
  have hzero_eq : angFourier f₁ 0 = angFourier f₂ 0 := by
    have hcont₁ : Continuous (angFourier f₁) := continuous_angFourier hf₁_int
    have hcont₂ : Continuous (angFourier f₂) := continuous_angFourier hf₂_int
    have hmem : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
      rw [closure_Iio]
      exact le_rfl
    exact hneg_eq.closure hcont₁ hcont₂ hmem
  have hall_eq : angFourier f₁ = angFourier f₂ := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · exact hneg_eq hk
    · exact hzero_eq
    · exact hpos_eq k hk
  have hF_eq : 𝓕 f₁ = 𝓕 f₂ := by
    ext ξ
    have h := congrFun hall_eq (2 * Real.pi * ξ)
    rw [angFourier_eq_realFourierIntegral, angFourier_eq_realFourierIntegral] at h
    have hdiv : 2 * Real.pi * ξ / (2 * Real.pi) = ξ :=
      mul_div_cancel_left₀ ξ (by positivity)
    rwa [hdiv] at h
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFf₁_int : Integrable (𝓕 f₁) volume := by
    have hcomp : (𝓕 f₁) = fun ξ : ℝ ↦ angFourier f₁ (2 * Real.pi * ξ) := by
      ext ξ
      rw [angFourier_eq_realFourierIntegral, mul_div_cancel_left₀ ξ h2pi_ne]
    rw [hcomp]
    exact hF₁_int.comp_mul_left' h2pi_ne
  have hFf₂_int : Integrable (𝓕 f₂) volume := by
    have hcomp : (𝓕 f₂) = fun ξ : ℝ ↦ angFourier f₂ (2 * Real.pi * ξ) := by
      ext ξ
      rw [angFourier_eq_realFourierIntegral, mul_div_cancel_left₀ ξ h2pi_ne]
    rw [hcomp]
    exact hF₂_int.comp_mul_left' h2pi_ne
  have hf₁_inv := (Complex.continuous_ofReal.comp hR₁_cont).fourierInv_fourier_eq hf₁_int hFf₁_int
  have hf₂_inv := (Complex.continuous_ofReal.comp hR₂_cont).fourierInv_fourier_eq hf₂_int hFf₂_int
  have hf_eq : f₁ = f₂ := by
    calc f₁ = 𝓕⁻ (𝓕 f₁) := hf₁_inv.symm
      _ = 𝓕⁻ (𝓕 f₂) := by rw [hF_eq]
      _ = f₂ := hf₂_inv
  ext ω
  exact Complex.ofReal_injective (congrFun hf_eq ω)

/-- Non-uniqueness for complex-valued responses: there exists an explicit nonzero continuous,
integrable complex response `R : ℝ → ℂ` (namely `R(ω) = K₂(ω; 0, 1)`) whose double-pole
transform vanishes identically for every width `Γ > 0`. This formalizes the remark that
without reality of the response, the one-sided kernel renders inversion impossible. -/
theorem exists_nonzero_complex_response_doublePoleTransform_eq_zero :
    ∃ R : ℝ → ℂ, Continuous R ∧ Integrable R volume ∧ R ≠ 0 ∧
      ∀ {Γ : ℝ}, 0 < Γ → responseTransform doublePoleKernel R Γ = 0 := by
  refine ⟨fun ω : ℝ ↦ doublePoleKernel ω 0 1,
    continuous_doublePoleKernel 0 one_ne_zero,
    integrable_doublePoleKernel 0 one_ne_zero, ?_, ?_⟩
  · intro h0
    have hval := congrArg Complex.re (congrFun h0 0)
    rw [re_doublePoleKernel_peak 0 one_ne_zero] at hval
    norm_num at hval
  · intro Γ hΓ
    let R : ℝ → ℂ := fun ω ↦ doublePoleKernel ω 0 1
    let L : ℝ → ℂ := responseTransform doublePoleKernel R Γ
    have hR_int : Integrable R volume := integrable_doublePoleKernel 0 one_ne_zero
    have hL_conv : L =
        MeasureTheory.convolution (reflectedKernel doublePoleKernel Γ) R
          (ContinuousLinearMap.mul ℂ ℂ) volume :=
      funext fun σ ↦ responseTransform_eq_convolution doublePoleKernel R Γ σ fun ω σ' ↦
        doublePoleKernel_shift ω σ' Γ
    have hrefl : reflectedKernel doublePoleKernel Γ = fun ω : ℝ ↦ doublePoleKernel (-ω) 0 Γ :=
      funext (reflectedKernel_def doublePoleKernel Γ)
    have hK_int : Integrable (reflectedKernel doublePoleKernel Γ) volume := by
      rw [hrefl]
      exact (integrable_doublePoleKernel 0 hΓ.ne').comp_neg
    have hL_int : Integrable L volume := by
      rw [hL_conv]
      exact hK_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hR_int
    have hL_cont : Continuous L := by
      refine continuous_of_dominated (bound := fun ω : ℝ ↦ (Γ ^ 2)⁻¹ * ‖R ω‖) ?_ ?_ ?_ ?_
      · intro σ
        exact ((continuous_doublePoleKernel σ hΓ.ne').mul
          (continuous_doublePoleKernel 0 one_ne_zero)).aestronglyMeasurable
      · intro σ
        refine Eventually.of_forall fun ω ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_doublePoleKernel_le ω σ hΓ.ne') (norm_nonneg _)
      · exact hR_int.norm.const_mul (Γ ^ 2)⁻¹
      · refine Eventually.of_forall fun ω ↦ ?_
        have hcont_σ : Continuous (fun σ : ℝ ↦ doublePoleKernel ω σ Γ) := by
          have heq : (fun σ : ℝ ↦ doublePoleKernel ω σ Γ) =
              fun σ : ℝ ↦ doublePoleKernel (ω - σ) 0 Γ :=
            funext fun σ ↦ doublePoleKernel_shift ω σ Γ
          rw [heq]
          exact (continuous_doublePoleKernel 0 hΓ.ne').comp (continuous_const.sub continuous_id)
        exact hcont_σ.mul continuous_const
    have hFL_zero : 𝓕 L = 0 := by
      ext ξ
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hang : angFourier L (2 * Real.pi * ξ) = 0 := by
        rw [angFourier_responseTransform_doublePole hR_int hΓ (2 * Real.pi * ξ),
          angFourier_doublePoleKernel hΓ (-(2 * Real.pi * ξ)),
          angFourier_doublePoleKernel zero_lt_one (2 * Real.pi * ξ)]
        by_cases hk : 0 < 2 * Real.pi * ξ
        · have hnk : ¬ (0 < -(2 * Real.pi * ξ)) := by linarith
          simp [hk, hnk]
        · simp [hk]
      rw [angFourier_eq_realFourierIntegral, mul_div_cancel_left₀ ξ h2pi_ne] at hang
      exact hang
    have hFL_int : Integrable (𝓕 L) volume := by
      rw [hFL_zero]
      exact integrable_zero _ _ _
    have hinv := hL_cont.fourierInv_fourier_eq hL_int hFL_int
    rw [hFL_zero] at hinv
    have hinv0 : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by
      ext x
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      simp
    rw [hinv0] at hinv
    exact hinv.symm

/-- Non-uniqueness for complex-valued responses under the complex Stieltjes transform:
there exists an explicit nonzero continuous, integrable complex response `R : ℝ → ℂ`
(namely `R(ω) = K₂(ω; 0, 1)`) whose complex Stieltjes transform vanishes identically for every
width `Γ > 0`. This formalizes the remark that without reality of the response, the one-sided
complex Stieltjes kernel also renders inversion impossible. -/
theorem exists_nonzero_complex_response_csTransform_eq_zero :
    ∃ R : ℝ → ℂ, Continuous R ∧ Integrable R volume ∧ R ≠ 0 ∧
      ∀ {Γ : ℝ}, 0 < Γ → responseTransform csKernel R Γ = 0 := by
  refine ⟨fun ω : ℝ ↦ doublePoleKernel ω 0 1,
    continuous_doublePoleKernel 0 one_ne_zero,
    integrable_doublePoleKernel 0 one_ne_zero, ?_, ?_⟩
  · intro h0
    have hval := congrArg Complex.re (congrFun h0 0)
    rw [re_doublePoleKernel_peak 0 one_ne_zero] at hval
    norm_num at hval
  · intro Γ hΓ
    ext σ
    rw [responseTransform_cs_eq_fourierInv (integrable_doublePoleKernel 0 one_ne_zero) hΓ σ]
    have hzero : (fun ξ : ℝ ↦
        (if ξ < 0 then
          (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (2 * Real.pi * (Γ : ℂ) * (ξ : ℂ))
        else 0) * angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 1) (2 * Real.pi * ξ)) = 0 := by
      ext ξ
      rw [angFourier_doublePoleKernel zero_lt_one (2 * Real.pi * ξ)]
      by_cases hξ : ξ < 0
      · have hnpos : ¬ (0 < 2 * Real.pi * ξ) := by nlinarith [Real.pi_pos]
        simp [hξ, hnpos]
      · simp [hξ]
    rw [hzero, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    simp

/-! ### Spectral amplitude comparison, stability ordering, and constant insensitivity -/

/-- Spectral amplitude `|K̃_LIT(k)| = (π / Γ) e^{-Γ |k|}` of the Lorentzian kernel. -/
def litFourierAmp (Γ k : ℝ) : ℝ :=
  Real.pi / Γ * Real.exp (-Γ * |k|)

/-- Defining formula for `litFourierAmp`. -/
theorem litFourierAmp_def (Γ k : ℝ) :
    litFourierAmp Γ k = Real.pi / Γ * Real.exp (-Γ * |k|) := by
  rfl

/-- Spectral amplitude `|K̃_CS(k)| = (2 π / Γ) e^{-Γ k} Θ(k)` of the complex Stieltjes kernel. -/
def csFourierAmp (Γ k : ℝ) : ℝ :=
  if 0 < k then 2 * Real.pi / Γ * Real.exp (-Γ * k) else 0

/-- Defining formula for `csFourierAmp`. -/
theorem csFourierAmp_def (Γ k : ℝ) :
    csFourierAmp Γ k = if 0 < k then 2 * Real.pi / Γ * Real.exp (-Γ * k) else 0 := by
  rfl

/-- Spectral amplitude `|K̃₂(k)| = 2 π k e^{-Γ k} Θ(k)` of the double-pole kernel. -/
def doublePoleFourierAmp (Γ k : ℝ) : ℝ :=
  if 0 < k then 2 * Real.pi * k * Real.exp (-Γ * k) else 0

/-- Defining formula for `doublePoleFourierAmp`. -/
theorem doublePoleFourierAmp_def (Γ k : ℝ) :
    doublePoleFourierAmp Γ k = if 0 < k then 2 * Real.pi * k * Real.exp (-Γ * k) else 0 := by
  rfl

/-- Norm of `angFourier` of the Lorentzian kernel equals `litFourierAmp`. -/
theorem norm_angFourier_litKernel {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    ‖angFourier (fun ω : ℝ ↦ (litKernel ω 0 Γ : ℂ)) k‖ = litFourierAmp Γ k := by
  rw [angFourier_litKernel hΓ k, litFourierAmp_def, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

/-- Norm of `angFourier` of the double-pole kernel equals `doublePoleFourierAmp`. -/
theorem norm_angFourier_doublePoleKernel {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    ‖angFourier (fun ω : ℝ ↦ doublePoleKernel ω 0 Γ) k‖ = doublePoleFourierAmp Γ k := by
  rw [angFourier_doublePoleKernel hΓ k, doublePoleFourierAmp_def]
  split_ifs with hk
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  · simp

/-- Norm of the Cauchy principal value Fourier limit of `csKernel` equals `csFourierAmp`. -/
theorem norm_angFourierPV_csKernel_limit {Γ : ℝ} (hΓ : 0 < Γ) (k : ℝ) :
    ‖(if 0 < k then (2 * Real.pi * I / (Γ : ℂ)) * Complex.exp (-(Γ : ℂ) * (k : ℂ)) else 0)‖ =
      csFourierAmp Γ k := by
  rw [csFourierAmp_def]
  split_ifs with hk
  · have hexp : Complex.exp (-(Γ : ℂ) * (k : ℂ)) = ((Real.exp (-Γ * k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hexp, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hΓ, abs_of_pos (Real.exp_pos _)]
  · simp

/-- Factor-of-two gain of the complex Stieltjes kernel over the Lorentzian kernel for `k > 0`:
`|K̃_CS(k)| = 2 |K̃_LIT(k)|`. -/
theorem csFourierAmp_eq_two_mul_litFourierAmp {Γ k : ℝ} (hk : 0 < k) :
    csFourierAmp Γ k = 2 * litFourierAmp Γ k := by
  rw [csFourierAmp_def, litFourierAmp_def, abs_of_pos hk]
  simp only [hk, ↓reduceIte]
  ring

/-- Strict spectral dominance of the complex Stieltjes kernel over the Lorentzian kernel
at all positive frequencies `k > 0`. -/
theorem litFourierAmp_lt_csFourierAmp {Γ k : ℝ} (hΓ : 0 < Γ) (hk : 0 < k) :
    litFourierAmp Γ k < csFourierAmp Γ k := by
  rw [csFourierAmp_eq_two_mul_litFourierAmp hk]
  have hpos : 0 < litFourierAmp Γ k := by
    rw [litFourierAmp_def]
    positivity
  linarith

/-- Ratio between the double-pole and complex Stieltjes spectral amplitudes for `k > 0`:
`|K̃₂(k)| = (Γ k) |K̃_CS(k)|`. -/
theorem doublePoleFourierAmp_eq_mul_csFourierAmp {Γ k : ℝ} (hΓ : 0 < Γ) (hk : 0 < k) :
    doublePoleFourierAmp Γ k = (Γ * k) * csFourierAmp Γ k := by
  rw [doublePoleFourierAmp_def, csFourierAmp_def]
  simp only [hk, ↓reduceIte]
  field_simp [hΓ.ne']

/-- High-frequency stability ordering `|K̃_LIT(k)| < |K̃_CS(k)| < |K̃₂(k)|` for `Γ > 0`
and `k > Γ⁻¹`. -/
theorem stability_ordering_high_freq {Γ k : ℝ} (hΓ : 0 < Γ) (hk : Γ⁻¹ < k) :
    litFourierAmp Γ k < csFourierAmp Γ k ∧ csFourierAmp Γ k < doublePoleFourierAmp Γ k := by
  have hk_pos : 0 < k := lt_trans (inv_pos.2 hΓ) hk
  refine ⟨litFourierAmp_lt_csFourierAmp hΓ hk_pos, ?_⟩
  rw [doublePoleFourierAmp_eq_mul_csFourierAmp hΓ hk_pos]
  have hcs_pos : 0 < csFourierAmp Γ k := by
    rw [csFourierAmp_def]
    simp only [hk_pos, ↓reduceIte]
    positivity
  have hΓk : 1 < Γ * k := by
    calc (1 : ℝ) = Γ * Γ⁻¹ := (mul_inv_cancel₀ hΓ.ne').symm
      _ < Γ * k := mul_lt_mul_of_pos_left hk hΓ
  nlinarith

/-- Corresponding error-amplification ordering `1 / |K̃₂(k)| < 1 / |K̃_CS(k)| < 1 / |K̃_LIT(k)|`
for deconvolution stability at high frequencies `k > Γ⁻¹`. -/
theorem deconvolution_amplification_ordering_high_freq {Γ k : ℝ} (hΓ : 0 < Γ) (hk : Γ⁻¹ < k) :
    (doublePoleFourierAmp Γ k)⁻¹ < (csFourierAmp Γ k)⁻¹ ∧
      (csFourierAmp Γ k)⁻¹ < (litFourierAmp Γ k)⁻¹ := by
  obtain ⟨h1, h2⟩ := stability_ordering_high_freq hΓ hk
  have hlit_pos : 0 < litFourierAmp Γ k := by
    rw [litFourierAmp_def]
    positivity
  have hcs_pos : 0 < csFourierAmp Γ k := lt_trans hlit_pos h1
  exact ⟨inv_strictAnti₀ hcs_pos h2, inv_strictAnti₀ hlit_pos h1⟩

/-- Constant insensitivity of the double-pole transform: adding any constant `c : ℂ` to an
integrable response `R` leaves `responseTransform doublePoleKernel R Γ σ` unchanged. -/
theorem doublePoleTransform_add_const {R : ℝ → ℂ} (hR : Integrable R volume)
    {Γ : ℝ} (hΓ : 0 < Γ) (c : ℂ) (σ : ℝ) :
    responseTransform doublePoleKernel (fun ω ↦ R ω + c) Γ σ =
      responseTransform doublePoleKernel R Γ σ := by
  rw [responseTransform_def, responseTransform_def]
  have hmul_int : Integrable (fun ω : ℝ ↦ doublePoleKernel ω σ Γ * R ω) volume := by
    refine (hR.norm.const_mul (Γ ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (continuous_doublePoleKernel σ hΓ.ne').aestronglyMeasurable.mul hR.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_doublePoleKernel_le ω σ hΓ.ne') (norm_nonneg _)
  have hconst_int : Integrable (fun ω : ℝ ↦ doublePoleKernel ω σ Γ * c) volume :=
    (integrable_doublePoleKernel σ hΓ.ne').mul_const c
  have hsplit :
      (∫ ω : ℝ, doublePoleKernel ω σ Γ * (R ω + c)) =
        (∫ ω : ℝ, doublePoleKernel ω σ Γ * R ω) + (∫ ω : ℝ, doublePoleKernel ω σ Γ * c) := by
    rw [← integral_add hmul_int hconst_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [hsplit, integral_mul_const, integral_doublePoleKernel_eq_zero σ hΓ.ne', zero_mul, add_zero]

end Papers.arxiv_2609_05887
