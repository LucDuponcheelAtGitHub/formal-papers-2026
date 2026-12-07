module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SobolevInverseL1
public import Papers.arxiv_2608_25997.Model

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Deconvolution Framework and Admissible Deconvolution Kernel

Formalizes the Fourier-analytic deconvolution setup of Section 4 and Appendix B of Yifei Xiong,
Nianqiao Phyllis Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace
Noise" (`arXiv:2608.25997`):

1. **Paper Fourier normalization bridge**: `paperFourier`, `paperFourierInv`, `paperFourierInvL2`,
   `norm_exp_neg_I_mul`, bridges to `𝓕`/`𝓕⁻`, Fourier inversion,
   `paperFourierInvL2_ae_eq_paperFourierInv`, $H^1(\mathbb{R})$ $L^1$ inversion bounds
   (`fourier_L1_estimate_of_hasWeakLineDerivOn`, `fourier_L1_estimate_of_w1p`,
   `integral_norm_paperFourierInvL2_le`) via `SobolevInverseL1`, and the Laplace characteristic
   function `paperFourier_laplaceKernel`.
2. **Admissible deconvolution kernel and cutoff**: `AdmissibleDeconvKernel` (`k`, `χ`) and its
   explicit `ContDiffBump` / Schwartz witness `canonicalDeconvKernel`.
3. **Frequency-split multipliers and kernels**: `scaledKernel`, `w1`, `w2`, `k1`, `k2`, `K2`, and
   `biasFunc`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  - Section 4 (L422–466) and Appendix B (Lemma B.1, L1029–1058, L1113–1155).

## Formalization notes

None. Appendix B, Lemma B.1 (`main.tex` L1029–1058) is
formalized directly in `namespace Papers.arxiv_2608_25997` without an extra `Integrable`
hypothesis via `fourier_L1_estimate_of_hasWeakLineDerivOn`, `fourier_L1_estimate_of_w1p`, and the
paper-normalized $L^2$ inverse Fourier estimate `integral_norm_paperFourierInvL2_le` (for
`paperFourierInvL2`, which agrees a.e. with `paperFourierInv` on `L¹ ∩ L²` by
`paperFourierInvL2_ae_eq_paperFourierInv`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Paper Fourier normalization bridge -/

section FourierBridge

private lemma continuous_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  (show deriv f = fun x ↦ fderiv ℝ f x 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm) ▸
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Paper-normalized Fourier transform `(𝔉 f)(t) = ∫ x, exp(i t x) f(x) dx`. -/
def paperFourier (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * t * x) * f x

/-- Definitional unfolding of `paperFourier`. -/
theorem paperFourier_def (f : ℝ → ℂ) (t : ℝ) :
    paperFourier f t = ∫ x : ℝ, Complex.exp (Complex.I * t * x) * f x := by rfl

/-- Paper-normalized inverse Fourier transform
`(𝔉⁻¹ φ)(x) = (2π)⁻¹ ∫ t, exp(-i t x) φ(t) dt`. -/
def paperFourierInv (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * t * x) * φ t

/-- Definitional unfolding of `paperFourierInv`. -/
theorem paperFourierInv_def (φ : ℝ → ℂ) (x : ℝ) :
    paperFourierInv φ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * t * x) * φ t := by rfl

/-- Bridge from `paperFourier` to Mathlib's inverse Fourier integral `𝓕⁻`. -/
theorem paperFourier_eq_fourierInv (f : ℝ → ℂ) (t : ℝ) :
    paperFourier f t = 𝓕⁻ f (t / (2 * Real.pi)) := by
  rw [paperFourier_def, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; field_simp [Real.pi_ne_zero]

/-- Bridge from `paperFourierInv` to Mathlib's Fourier integral `𝓕`. -/
theorem paperFourierInv_eq_fourier (φ : ℝ → ℂ) (x : ℝ) :
    paperFourierInv φ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 φ (x / (2 * Real.pi)) := by
  rw [paperFourierInv_def, Real.fourier_eq']; congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; field_simp [Real.pi_ne_zero]

/-- Bridge from `paperFourierInv` to Mathlib's `𝓕⁻` evaluated on `t ↦ φ (-t)`. -/
theorem paperFourierInv_eq_fourierInv_neg (φ : ℝ → ℂ) (x : ℝ) :
    paperFourierInv φ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕⁻ (fun t ↦ φ (-t)) (x / (2 * Real.pi)) := by
  rw [paperFourierInv_eq_fourier, Real.fourierInv_eq_fourier_comp_neg]; simp

/-- Unit-circle norm of `Complex.exp (Complex.I * a * b)`. -/
theorem norm_exp_I_mul (a b : ℝ) : ‖Complex.exp (Complex.I * a * b)‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Unit-circle norm of `Complex.exp (-Complex.I * a * b)`. -/
theorem norm_exp_neg_I_mul (a b : ℝ) : ‖Complex.exp (-Complex.I * a * b)‖ = 1 := by
  simpa [neg_mul] using norm_exp_I_mul (-a) b

private lemma paperFourierInv_comp_div_two_pi (g : ℝ → ℂ) (x : ℝ) :
    paperFourierInv (fun t ↦ g (t / (2 * Real.pi))) x = 𝓕 g x := by
  rw [paperFourierInv_def, Real.fourier_eq']
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-Complex.I * t * x) * g (t / (2 * Real.pi))) (2 * Real.pi)
  rw [abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv] at hsub
  rw [← hsub]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [smul_eq_mul, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  congr 2; push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma paperFourier_const_mul_comp_div_two_pi (g : ℝ → ℂ) (t : ℝ) :
    paperFourier (fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * g (x / (2 * Real.pi))) t = 𝓕⁻ g t := by
  rw [paperFourier_def, Real.fourierInv_eq']
  simp_rw [mul_left_comm (Complex.exp _) (((2 * Real.pi : ℝ) : ℂ)⁻¹), integral_const_mul]
  have hsub := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * g (x / (2 * Real.pi))) (2 * Real.pi)
  rw [abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_inv] at hsub
  rw [← hsub]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [smul_eq_mul, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  congr 2; push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma integrable_fourier_of_integrable_paperFourier {f : ℝ → ℂ}
    (hFf : Integrable (paperFourier f)) : Integrable (𝓕 f) := by
  have h1 : Integrable (fun t : ℝ ↦ 𝓕⁻ f ((2 * Real.pi)⁻¹ * t)) :=
    hFf.congr (ae_of_all _ fun t ↦ by rw [paperFourier_eq_fourierInv, div_eq_inv_mul])
  simpa [Real.fourierInv_eq_fourier_neg, neg_neg] using
    ((integrable_comp_mul_left_iff (𝓕⁻ f) (inv_ne_zero (by positivity))).mp h1).comp_neg

private lemma integrable_fourier_of_integrable_paperFourierInv {φ : ℝ → ℂ}
    (hFφ : Integrable (paperFourierInv φ)) : Integrable (𝓕 φ) := by
  have h1 : Integrable (fun x : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 φ ((2 * Real.pi)⁻¹ * x)) :=
    hFφ.congr (ae_of_all _ fun x ↦ by rw [paperFourierInv_eq_fourier, div_eq_inv_mul])
  have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : Integrable (fun x : ℝ ↦ 𝓕 φ ((2 * Real.pi)⁻¹ * x)) :=
    (h1.const_mul ((2 * Real.pi : ℝ) : ℂ)).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul])
  exact (integrable_comp_mul_left_iff (𝓕 φ) (inv_ne_zero (by positivity))).mp h2

/-- Fourier inversion for `paperFourierInv (paperFourier f)`. -/
theorem paperFourierInv_paperFourier_eq {f : ℝ → ℂ} {x : ℝ}
    (hf : Integrable f) (hFf : Integrable (paperFourier f)) (hcont : ContinuousAt f x) :
    paperFourierInv (paperFourier f) x = f x := by
  rw [show paperFourier f = fun t ↦ 𝓕⁻ f (t / (2 * Real.pi)) from
    funext (paperFourier_eq_fourierInv f), paperFourierInv_comp_div_two_pi]
  exact hf.fourier_fourierInv_eq (integrable_fourier_of_integrable_paperFourier hFf) hcont

/-- Fourier inversion for `paperFourier (paperFourierInv φ)`. -/
theorem paperFourier_paperFourierInv_eq {φ : ℝ → ℂ} {t : ℝ}
    (hφ : Integrable φ) (hFφ : Integrable (paperFourierInv φ)) (hcont : ContinuousAt φ t) :
    paperFourier (paperFourierInv φ) t = φ t := by
  rw [show paperFourierInv φ = fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 φ (x / (2 * Real.pi)) from
    funext (paperFourierInv_eq_fourier φ), paperFourier_const_mul_comp_div_two_pi]
  exact hφ.fourierInv_fourier_eq (integrable_fourier_of_integrable_paperFourierInv hFφ) hcont

/-- Almost-everywhere Fourier inversion in `L¹ ∩ L²` for `paperFourierInv (paperFourier f)`. -/
theorem paperFourierInv_paperFourier_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hFf : Integrable (paperFourier f)) :
    paperFourierInv (paperFourier f) =ᵐ[volume] f := by
  have hF_int : Integrable (𝓕⁻ f) := by
    rw [show (𝓕⁻ f : ℝ → ℂ) = fun t ↦ 𝓕 f (-t) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (integrable_fourier_of_integrable_paperFourier hFf).comp_neg
  have hF2 : MemLp (𝓕⁻ f) 2 volume := hf.memLp_fourierInv_two hf2
  have hLp_eq : hF2.toLp (𝓕⁻ f) = 𝓕⁻ (hf2.toLp f) := Lp.ext <|
    hF2.coeFn_toLp.trans (hf.coeFn_fourierInv_toLp hf2).symm
  have hL : (𝓕 (hF2.toLp (𝓕⁻ f)) : Lp ℂ 2 volume) = hf2.toLp f := by
    rw [hLp_eq]; exact (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply (hf2.toLp f)
  have hinv_ae : 𝓕 (𝓕⁻ f) =ᵐ[volume] f := by
    calc 𝓕 (𝓕⁻ f) =ᵐ[volume] ⇑(𝓕 (hF2.toLp (𝓕⁻ f)) : Lp ℂ 2 volume) :=
          (hF_int.coeFn_fourier_toLp hF2).symm
      _ = ⇑(hf2.toLp f) := by rw [hL]
      _ =ᵐ[volume] f := hf2.coeFn_toLp
  have heq : paperFourierInv (paperFourier f) = 𝓕 (𝓕⁻ f) := funext fun x ↦ by
    rw [show paperFourier f = fun t ↦ 𝓕⁻ f (t / (2 * Real.pi)) from
      funext (paperFourier_eq_fourierInv f), paperFourierInv_comp_div_two_pi]
  exact heq ▸ hinv_ae

/-- Paper-normalized `(2 * π)⁻¹`-scaled $L^2(\mathbb{R}; \mathbb{C})$ inverse Fourier transform
extending `paperFourierInv` to all `φ ∈ L²(ℝ; ℂ)` via `(Lp.fourierTransformₗᵢ ℝ ℂ).symm`. -/
def paperFourierInvL2 (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume) : ℝ → ℂ :=
  let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ.toLp φ)
  fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (v (-(x / (2 * Real.pi))) : ℂ)

/-- Definitional unfolding of `paperFourierInvL2`. -/
theorem paperFourierInvL2_def (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume) :
    paperFourierInvL2 φ hφ =
      let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ.toLp φ)
      fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (v (-(x / (2 * Real.pi))) : ℂ) := by rfl

/-- Pointwise evaluation of `paperFourierInvL2`. -/
theorem paperFourierInvL2_apply (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume) (x : ℝ) :
    paperFourierInvL2 φ hφ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ.toLp φ) : ℝ → ℂ) (-(x / (2 * Real.pi)))) := by
  rfl

/-- Agreement almost everywhere between `paperFourierInvL2` and `paperFourierInv` on `L¹ ∩ L²`. -/
theorem paperFourierInvL2_ae_eq_paperFourierInv {φ : ℝ → ℂ}
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume) :
    paperFourierInvL2 φ hφ2 =ᵐ[volume] paperFourierInv φ := by
  let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ2.toLp φ)
  have hv_ae : (v : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ φ := hφ1.coeFn_fourierInv_toLp hφ2
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ (-(2 * Real.pi)⁻¹) • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.mpr (inv_ne_zero hpi.ne'))
  filter_upwards [hqmp.ae hv_ae] with x hx
  have hx' : (v (-(x / (2 * Real.pi))) : ℂ) = 𝓕⁻ φ (-(x / (2 * Real.pi))) := by
    rwa [show -(x / (2 * Real.pi)) = (-(2 * Real.pi)⁻¹) • x by
      rw [smul_eq_mul, neg_mul, inv_mul_eq_div]]
  rw [paperFourierInvL2_apply, hx', Real.fourierInv_eq_fourier_neg, neg_neg,
    ← paperFourierInv_eq_fourier]

private lemma hasWeakLineDerivOn_comp_neg {φ φ' : ℝ → ℂ}
    (hφ1 : Integrable φ) (hφ'2 : MemLp φ' 2)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) φ φ' 1) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) (fun t ↦ φ (-t)) (fun t ↦ -φ' (-t)) 1 := by
  have hloc : LocallyIntegrableOn (fun t ↦ -φ' (-t)) (⊤ : Opens ℝ) volume :=
    ((hφ'2.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg.locallyIntegrable
      one_le_two).locallyIntegrableOn _
  refine (TauCeti.hasWeakLineDerivOn_iff (hφ1.comp_neg.locallyIntegrable.locallyIntegrableOn _)
    hloc).mpr fun η hη hηc _ ↦ ?_
  let η_neg : ℝ → ℝ := fun x ↦ η (-x)
  have hη_neg_c : ContDiff ℝ ∞ η_neg := hη.comp contDiff_neg
  have hline : ∀ x : ℝ, lineDeriv ℝ η (-x) 1 = -lineDeriv ℝ η_neg x 1 := fun x ↦ by
    have hd2 : deriv η_neg x = -(deriv η (-x)) := by
      rw [show η_neg = η ∘ Neg.neg from rfl,
        deriv_comp x (hη.differentiable (by simp) (-x)) (hasDerivAt_neg x).differentiableAt,
        (hasDerivAt_neg x).deriv, mul_neg_one]
    rw [((hη.differentiable (by simp) (-x)).hasFDerivAt.hasLineDerivAt 1).lineDeriv,
      fderiv_apply_one_eq_deriv,
      ((hη_neg_c.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt 1).lineDeriv,
      fderiv_apply_one_eq_deriv, hd2, neg_neg]
  have hw_id := ((TauCeti.hasWeakLineDerivOn_iff hw.locallyIntegrableOn
    hw.locallyIntegrableOn_deriv).mp hw) η_neg hη_neg_c
    (hηc.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding) (Set.subset_univ _)
  calc ∫ x : ℝ, lineDeriv ℝ η x 1 • φ (-x)
      = ∫ x : ℝ, lineDeriv ℝ η (-x) 1 • φ x := by
        rw [← integral_neg_eq_self (fun x ↦ lineDeriv ℝ η (-x) 1 • φ x) volume]; simp
    _ = -∫ x : ℝ, lineDeriv ℝ η_neg x 1 • φ x := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [hline x])
    _ = ∫ x : ℝ, η_neg x • φ' x := by rw [hw_id, neg_neg]
    _ = -∫ x : ℝ, η x • (-φ' (-x)) := by
        rw [← integral_neg_eq_self (fun x ↦ η x • (-φ' (-x))) volume, ← integral_neg]; simp [η_neg]

/-- Paper-normalized $H^1(\mathbb{R})$ $L^1$ Fourier inversion estimate from weak derivatives. -/
theorem integral_norm_paperFourierInv_le {φ φ' : ℝ → ℂ}
    (hφ1 : Integrable φ) (hφ2 : MemLp φ 2) (hφ'2 : MemLp φ' 2)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) φ φ' 1) :
    Integrable (paperFourierInv φ) ∧
      ∫ x : ℝ, ‖paperFourierInv φ x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * ((eLpNorm φ 2 volume).toReal + (eLpNorm φ' 2 volume).toReal) := by
  let ψ : ℝ → ℂ := fun t ↦ φ (-t); let ψ' : ℝ → ℂ := fun t ↦ -φ' (-t)
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hψ2 : MemLp ψ 2 := hφ2.comp_measurePreserving hneg
  have hψ'2 : MemLp ψ' 2 := (hφ'2.comp_measurePreserving hneg).neg
  obtain ⟨hF_int, hF_bd⟩ := integral_norm_fourierInv_le_of_memLp_two hφ1.comp_neg hψ2 hψ'2
    (hasWeakLineDerivOn_comp_neg hφ1 hφ'2 hw)
  have heq : paperFourierInv φ =
      fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕⁻ ψ ((2 * Real.pi)⁻¹ * x) :=
    funext fun x ↦ by rw [paperFourierInv_eq_fourierInv_neg, div_eq_inv_mul]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨heq ▸ ((integrable_comp_mul_left_iff (𝓕⁻ ψ)
    (inv_ne_zero hpi.ne')).mpr hF_int).const_mul _, ?_⟩
  have hnorm : ∫ x : ℝ, ‖paperFourierInv φ x‖ = ∫ u : ℝ, ‖𝓕⁻ ψ u‖ := by
    rw [show (fun x : ℝ ↦ ‖paperFourierInv φ x‖) =
        fun x ↦ (2 * Real.pi)⁻¹ * ‖𝓕⁻ ψ ((2 * Real.pi)⁻¹ * x)‖ from funext fun x ↦ by
      rw [heq]; dsimp only; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le],
      integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ ‖𝓕⁻ ψ u‖) (2 * Real.pi)⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos hpi, inv_mul_cancel_left₀ hpi.ne']
  rw [hnorm, ← eLpNorm_comp_measurePreserving hφ2.aestronglyMeasurable hneg,
    ← show eLpNorm ψ' 2 volume = eLpNorm φ' 2 volume from by
      rw [show ψ' = -fun t ↦ φ' (-t) from rfl, eLpNorm_neg]
      exact eLpNorm_comp_measurePreserving hφ'2.aestronglyMeasurable hneg]
  exact hF_bd

/-- Paper-normalized $H^1(\mathbb{R})$ $L^1$ Fourier inversion estimate for $C^1$ functions in
`L¹ ∩ H¹`. -/
theorem integral_norm_paperFourierInv_le_of_contDiff {φ : ℝ → ℂ}
    (hφ1 : Integrable φ) (hφ2 : MemLp φ 2) (hφc : ContDiff ℝ 1 φ)
    (hφ'2 : MemLp (deriv φ) 2) :
    Integrable (paperFourierInv φ) ∧
      ∫ x : ℝ, ‖paperFourierInv φ x‖ ≤
        (Real.sqrt Real.pi)⁻¹ *
          ((eLpNorm φ 2 volume).toReal + (eLpNorm (deriv φ) 2 volume).toReal) :=
  integral_norm_paperFourierInv_le hφ1 hφ2 hφ'2
    (TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (hφ1.locallyIntegrable.locallyIntegrableOn _)
      ((continuous_deriv hφc).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
        rw [← fderiv_apply_one_eq_deriv]
        exact (hφc.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt 1)

/-- Paper-normalized $L^1$ Fourier inversion estimate for compactly supported $C^1$ functions. -/
theorem integral_norm_paperFourierInv_le_of_testFunction {φ : ℝ → ℂ}
    (hφc : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    Integrable (paperFourierInv φ) ∧
      ∫ x : ℝ, ‖paperFourierInv φ x‖ ≤
        (Real.sqrt Real.pi)⁻¹ *
          ((eLpNorm φ 2 volume).toReal + (eLpNorm (deriv φ) 2 volume).toReal) :=
  integral_norm_paperFourierInv_le_of_contDiff
    (hφc.continuous.integrable_of_hasCompactSupport hφs)
    (hφc.continuous.memLp_of_hasCompactSupport hφs) hφc
    ((continuous_deriv hφc).memLp_of_hasCompactSupport hφs.deriv)

/-- **Fourier $L^1$ estimate (Appendix B, Lemma B.1):** for `f ∈ L²(ℝ; ℂ)` weakly
differentiable with `f' ∈ L²(ℝ; ℂ)`, the `L²` inverse Fourier transform
`v := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hf.toLp f)` is integrable on `ℝ` and satisfies
`‖v‖₁ ≤ π⁻¹/² (‖f‖₂ + ‖f'‖₂)` without an extra `Integrable` hypothesis on `f`. -/
theorem fourier_L1_estimate_of_hasWeakLineDerivOn {f f' : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) f f' 1) :
    let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hf.toLp f)
    Integrable (v : ℝ → ℂ) volume ∧
      ∫ x : ℝ, ‖v x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2 volume).toReal + (eLpNorm f' 2 volume).toReal) :=
  MeasureTheory.integral_norm_fourierInv_le_of_hasWeakLineDerivOn hf hf' hw

/-- **Fourier $L^1$ estimate (Appendix B, Lemma B.1, `TauCeti.W1p` form):** for
`u ∈ W^{1,2}(ℝ)` with complexification `uC`, the `L²` inverse Fourier transform
`v := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC` is integrable on `ℝ` and satisfies
`‖v‖₁ ≤ π⁻¹/² (‖u‖₂ + ‖u'‖₂)`. -/
theorem fourier_L1_estimate_of_w1p
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    let uC : Lp ℂ 2 (volume : Measure ℝ) :=
      Complex.ofRealCLM.compLpL 2 volume
        ((TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u))
    let v : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC
    Integrable (v : ℝ → ℂ) volume ∧
      ∫ x : ℝ, ‖v x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) :=
  MeasureTheory.integral_norm_fourierInv_le_of_w1p u

/-- Paper-normalized **Fourier $L^1$ estimate (Appendix B, Lemma B.1):** for
`φ ∈ L²(ℝ; ℂ)` weakly differentiable with `φ' ∈ L²(ℝ; ℂ)`, the paper-normalized `L²` inverse
Fourier transform `paperFourierInvL2 φ hφ2` is integrable on `ℝ` and satisfies
`∫ x, ‖paperFourierInvL2 φ hφ2 x‖ ≤ π⁻¹/² * (‖φ‖₂ + ‖φ'‖₂)` without an `Integrable φ`
hypothesis. -/
theorem integral_norm_paperFourierInvL2_le {φ φ' : ℝ → ℂ}
    (hφ2 : MemLp φ 2 volume) (hφ'2 : MemLp φ' 2 volume)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) φ φ' 1) :
    Integrable (paperFourierInvL2 φ hφ2) volume ∧
      ∫ x : ℝ, ‖paperFourierInvL2 φ hφ2 x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * ((eLpNorm φ 2 volume).toReal + (eLpNorm φ' 2 volume).toReal) := by
  let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ2.toLp φ)
  obtain ⟨hv_int, hv_bd⟩ := fourier_L1_estimate_of_hasWeakLineDerivOn hφ2 hφ'2 hw
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hpi.ne')
  have heq : paperFourierInvL2 φ hφ2 =
      fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (v : ℝ → ℂ) (c * x) :=
    funext fun x ↦ by
      rw [paperFourierInvL2_apply, show -(x / (2 * Real.pi)) = c * x by dsimp [c]; ring]
  have hint : Integrable (paperFourierInvL2 φ hφ2) volume :=
    heq ▸ ((integrable_comp_mul_left_iff (v : ℝ → ℂ) hc).mpr hv_int).const_mul _
  have hnorm : ∫ x : ℝ, ‖paperFourierInvL2 φ hφ2 x‖ = ∫ u : ℝ, ‖v u‖ := by
    have hnorm_fun : (fun x : ℝ ↦ ‖paperFourierInvL2 φ hφ2 x‖) =
        fun x ↦ (2 * Real.pi)⁻¹ * ‖(v : ℝ → ℂ) (c * x)‖ := funext fun x ↦ by
      rw [heq]; dsimp only
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    rw [hnorm_fun, integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖v u‖) c,
      smul_eq_mul, show |c⁻¹| = 2 * Real.pi by
        dsimp [c]; rw [inv_neg, inv_inv, abs_neg, abs_of_pos hpi],
      ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  exact ⟨hint, hnorm.symm ▸ hv_bd⟩

/-- Characteristic function of the centered Laplace density:
`paperFourier (fun x ↦ (laplaceKernel b x : ℂ)) t = (1 + b ^ 2 * t ^ 2)⁻¹` for `b > 0`. -/
theorem paperFourier_laplaceKernel {b : ℝ} (hb : 0 < b) (t : ℝ) :
    paperFourier (fun x ↦ (laplaceKernel b x : ℂ)) t =
      (((1 + b ^ 2 * t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [paperFourier_def,
    show (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * (laplaceKernel b x : ℂ)) =
      fun x : ℝ ↦ ((2 * b : ℝ) : ℂ)⁻¹ *
        (Complex.exp ((t : ℂ) * x * Complex.I) * (Real.exp (-(b⁻¹ * |x|)) : ℂ)) from
      funext fun x ↦ by
        rw [laplaceKernel_of_pos hb, Complex.ofReal_mul, Complex.ofReal_inv,
          show Complex.I * (t : ℂ) * (x : ℂ) = (t : ℂ) * (x : ℂ) * Complex.I by ring,
          show -|x| / b = -(b⁻¹ * |x|) by ring]; ring,
    integral_const_mul, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (inv_pos.mpr hb) t,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1; field_simp [hb.ne']

end FourierBridge

/-! ### 2. Admissible deconvolution kernel, cutoff, and concrete Schwartz witness -/

section AdmissibleKernel

/-- Admissible kernel and smooth frequency cutoff `(k, χ)` for Laplace deconvolution. -/
structure AdmissibleDeconvKernel where
  /-- Smoothing kernel `k : ℝ → ℝ`. -/
  k : ℝ → ℝ
  /-- Smooth frequency-splitting cutoff `χ : ℝ → ℝ`. -/
  χ : ℝ → ℝ
  /-- Compact Fourier support radius `R_k > 0` for `𝔉 k`. -/
  Rk : ℝ
  /-- Positivity of the Fourier support radius `R_k`. -/
  hRk : 0 < Rk
  /-- Symmetry `k(-x) = k(x)`. -/
  k_even : ∀ x, k (-x) = k x
  /-- `k ∈ L¹(ℝ)`. -/
  k_integrable : Integrable k
  /-- `k ∈ L²(ℝ)`. -/
  k_memLp_two : MemLp k 2
  /-- Unit mass `∫ x, k(x) dx = 1`. -/
  k_integral_one : ∫ x, k x = 1
  /-- Finite first absolute moment `∫ |x| |k(x)| dx < ∞`. -/
  k_first_moment : Integrable (fun x ↦ |x| * |k x|)
  /-- Compact support of `𝔉 k` inside `[-R_k, R_k]`. -/
  fourier_k_supp : ∀ t, Rk < |t| → paperFourier (fun x ↦ (k x : ℂ)) t = 0
  /-- `C¹` regularity of the frequency cutoff `χ`. -/
  χ_contDiff : ContDiff ℝ 1 χ
  /-- Evenness `χ(-t) = χ(t)`. -/
  χ_even : ∀ t, χ (-t) = χ t
  /-- Nonnegativity `0 ≤ χ(t)`. -/
  χ_nonneg : ∀ t, 0 ≤ χ t
  /-- Upper bound `χ(t) ≤ 1`. -/
  χ_le_one : ∀ t, χ t ≤ 1
  /-- Unit plateau `χ(t) = 1` for `|t| ≤ 1`. -/
  χ_eq_one : ∀ t, |t| ≤ 1 → χ t = 1
  /-- Vanishing `χ(t) = 0` for `|t| ≥ 2`. -/
  χ_eq_zero : ∀ t, 2 ≤ |t| → χ t = 0

private lemma paperFourier_ofReal_even_neg {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) (t : ℝ) :
    paperFourier (fun x ↦ (f x : ℂ)) (-t) = paperFourier (fun x ↦ (f x : ℂ)) t := by
  rw [paperFourier_def, paperFourier_def, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [heven x]; congr 2; push_cast; ring

private lemma paperFourier_ofReal_even_im {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) (t : ℝ) :
    (paperFourier (fun x ↦ (f x : ℂ)) t).im = 0 := by
  rw [← Complex.conj_eq_iff_im, paperFourier_def, ← integral_conj, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, heven x]
  congr 2; push_cast; ring

private lemma paperFourierInv_ofReal_even_neg {φ : ℝ → ℝ} (heven : ∀ t, φ (-t) = φ t) (x : ℝ) :
    paperFourierInv (fun t ↦ (φ t : ℂ)) (-x) = paperFourierInv (fun t ↦ (φ t : ℂ)) x := by
  rw [paperFourierInv_def, paperFourierInv_def]; congr 1
  rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [heven t]; congr 2; push_cast; ring

private lemma paperFourierInv_im_zero_of_conj_neg {φ : ℝ → ℂ}
    (hφ : ∀ t, starRingEnd ℂ (φ (-t)) = φ t) (x : ℝ) :
    (paperFourierInv φ x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, paperFourierInv_def, map_mul, ← integral_conj,
    show (starRingEnd ℂ) (((2 * Real.pi : ℝ) : ℂ)⁻¹) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ from by
      rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _]
  congr 1; rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, hφ t]
  congr 2; push_cast; ring

private lemma complex_ofReal_re_eq_of_im_zero {z : ℂ} (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl hz.symm

/-- `canonicalDeconvKernel` constructs an explicit admissible deconvolution kernel and smooth
cutoff via `ContDiffBump` and `SchwartzMap`: `k₀ = 𝔉⁻¹(φ₀)` for a smooth compactly supported
bump `φ₀` on `[-1, 1]` with `φ₀(0) = 1`, and `χ₀` is a smooth bump equal to `1` on `[-1, 1]` and
`0` outside `(-2, 2)`. -/
def canonicalDeconvKernel : AdmissibleDeconvKernel :=
  let b1 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b2 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ0 : 𝓢(ℝ, ℂ) :=
    (b1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b1.contDiff : ContDiff ℝ ∞ b1))
  let L : ℝ →L[ℝ] ℝ := ((2 * Real.pi)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let K : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  let k0C_pre : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (g := L) (K := K) L.hasTemperateGrowth (fun x y ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hle : ‖x - y‖ ≤ (2 * Real.pi) * ‖L x - L y‖ := by
        simp only [L, smul_apply, ContinuousLinearMap.id_apply, ← smul_sub, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpi), ← mul_assoc, mul_inv_cancel₀ hpi.ne',
          one_mul, le_refl]
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq <| by
        rw [ENNReal.ofReal_mul hpi.le]; exact congrArg (· * _) (ENNReal.ofReal_coe_nnreal (p := K)))
      (𝓕 φ0)
  let k0C : 𝓢(ℝ, ℂ) := (((2 * Real.pi : ℝ) : ℂ)⁻¹) • k0C_pre
  let k0S : 𝓢(ℝ, ℝ) := k0C.postcompCLM Complex.reCLM
  have hk0C_eq : ∀ x : ℝ, (k0C : ℝ → ℂ) x = paperFourierInv (φ0 : ℝ → ℂ) x := fun x ↦ by
    rw [paperFourierInv_eq_fourier]; simp only [k0C, k0C_pre, smul_apply, L, div_eq_inv_mul]; rfl
  have hk0S_eq : ∀ x : ℝ, (k0S : ℝ → ℝ) x = (paperFourierInv (fun t ↦ (b1 t : ℂ)) x).re :=
    fun x ↦ by change Complex.reCLM ((k0C : ℝ → ℂ) x) = _; rw [hk0C_eq x, Complex.reCLM_apply]; rfl
  have hk0_ofReal : ∀ x : ℝ, ((k0S x : ℝ) : ℂ) = paperFourierInv (fun t ↦ (b1 t : ℂ)) x :=
    fun x ↦ hk0S_eq x ▸ complex_ofReal_re_eq_of_im_zero
      (paperFourierInv_im_zero_of_conj_neg (fun t ↦ by simp [b1.neg]) x)
  have hFk0 : ∀ t : ℝ, paperFourier (fun x ↦ ((k0S x : ℝ) : ℂ)) t = (b1 t : ℂ) := fun t ↦ by
    rw [show (fun x : ℝ ↦ ((k0S x : ℝ) : ℂ)) = paperFourierInv (fun u ↦ (b1 u : ℂ)) from
      funext hk0_ofReal]
    exact paperFourier_paperFourierInv_eq φ0.integrable (k0C.integrable.congr (ae_of_all _ hk0C_eq))
      (Complex.continuous_ofReal.comp b1.continuous).continuousAt
  { k := k0S, χ := b2, Rk := 1, hRk := zero_lt_one
    k_even := fun x ↦ by rw [hk0S_eq (-x), hk0S_eq x, paperFourierInv_ofReal_even_neg b1.neg x]
    k_integrable := k0S.integrable, k_memLp_two := k0S.memLp 2
    k_integral_one := Complex.ofReal_injective <| by
      have h0 : ((∫ x : ℝ, (k0S : ℝ → ℝ) x : ℝ) : ℂ) =
          paperFourier (fun x ↦ ((k0S x : ℝ) : ℂ)) 0 := by
        symm; rw [paperFourier_def]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
        exact integral_ofReal (f := fun x ↦ (k0S x : ℝ))
      rw [h0, hFk0 0, b1.one_of_mem_closedBall (by simp [b1]), Complex.ofReal_one]
    k_first_moment := by
      simpa only [pow_one, Real.norm_eq_abs] using k0S.integrable_pow_mul volume 1
    fourier_k_supp := fun t ht ↦ by
      rw [hFk0 t, b1.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using ht.le),
        Complex.ofReal_zero]
    χ_contDiff := b2.contDiff, χ_even := b2.neg, χ_nonneg := fun _ ↦ b2.nonneg
    χ_le_one := fun _ ↦ b2.le_one
    χ_eq_one := fun t ht ↦ b2.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, b2] using ht)
    χ_eq_zero := fun t ht ↦ b2.zero_of_le_dist (by
      simpa [dist_zero_right, Real.norm_eq_abs, b2] using ht) }

end AdmissibleKernel

/-! ### 3. Frequency-split decomposition and smoothing-bias estimate -/

section FrequencySplit

private lemma lt_abs_of_notMem_Icc {R u : ℝ} (hu : u ∉ Set.Icc (-R) R) : R < |u| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  exact hu.elim (fun h ↦ lt_of_lt_of_le (by linarith) (neg_le_abs u))
    fun h ↦ lt_of_lt_of_le h (le_abs_self u)

/-- Integrability of `t ↦ exp(-I * t * x) * φ t`. -/
theorem integrable_exp_neg_I_mul {φ : ℝ → ℂ} (hφ : Integrable φ) (x : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * t * x) * φ t) :=
  hφ.bdd_mul (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ (norm_exp_neg_I_mul t x).le)

/-- Dilation identity for `paperFourierInv`. -/
theorem paperFourierInv_comp_mul_left {φ : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (x : ℝ) :
    paperFourierInv (fun t ↦ φ (c * t)) x = ((c : ℝ) : ℂ)⁻¹ * paperFourierInv φ (x / c) := by
  rw [paperFourierInv_def, paperFourierInv_def,
    show (fun t : ℝ ↦ Complex.exp (-Complex.I * t * x) * φ (c * t)) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * (c⁻¹ * (c * t) : ℝ) * x) * φ (c * t) from
      funext fun t ↦ by congr 3; field_simp [hc.ne'],
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (c⁻¹ * u : ℝ) * x) * φ u) c,
    abs_inv, abs_of_pos hc, Complex.real_smul, Complex.ofReal_inv]
  rw [show (fun u : ℝ ↦ Complex.exp (-Complex.I * (c⁻¹ * u : ℝ) * x) * φ u) =
      fun u : ℝ ↦ Complex.exp (-Complex.I * u * (x / c : ℝ)) * φ u from
      funext fun u ↦ by congr 2; push_cast; ring]; ring

private lemma paperFourier_comp_div_left {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (t : ℝ) :
    paperFourier (fun x ↦ ((c : ℝ) : ℂ)⁻¹ * f (x / c)) t = paperFourier f (c * t) := by
  rw [paperFourier_def, paperFourier_def, show (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) *
      (((c : ℝ) : ℂ)⁻¹ * f (x / c))) = fun x : ℝ ↦ ((c : ℝ) : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (c * t : ℝ) * (c⁻¹ * x : ℝ)) * f (c⁻¹ * x)) from funext fun x ↦ by
        rw [mul_left_comm (Complex.exp _) (((c : ℝ) : ℂ)⁻¹), div_eq_inv_mul x c]
        congr 1; congr 2; push_cast; field_simp [hc.ne'],
    integral_const_mul, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (Complex.I * (c * t : ℝ) * u) * f u) c⁻¹,
    inv_inv, abs_of_pos hc, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

private lemma integrable_x_mul_k_complex (d : AdmissibleDeconvKernel) :
    Integrable (fun x : ℝ ↦ Complex.I * x * (d.k x : ℂ)) :=
  Integrable.mono' d.k_first_moment
    ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable d.k_integrable.aestronglyMeasurable))
    (ae_of_all _ fun x ↦ by simp [Complex.norm_real, Real.norm_eq_abs])

/-- Derivative of `𝔉 k`. -/
theorem hasDerivAt_paperFourier_k (d : AdmissibleDeconvKernel) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s)
      (paperFourier (fun x ↦ Complex.I * x * (d.k x : ℂ)) t) t := by
  let f : ℝ → ℂ := fun x ↦ (d.k x : ℂ)
  have hf' : Integrable (fun x : ℝ ↦ x • f x) := Integrable.mono' d.k_first_moment
    (continuous_id.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable d.k_integrable.aestronglyMeasurable))
    (ae_of_all _ fun x ↦ by simp [f, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs])
  have hcomp := (Real.hasDerivAt_fourier d.k_integrable.ofReal hf' (-(2 * Real.pi)⁻¹ * t)).scomp t
    ((hasDerivAt_id t).const_mul (-(2 * Real.pi)⁻¹))
  rw [show 𝓕 f ∘ (fun s : ℝ ↦ -(2 * Real.pi)⁻¹ * s) = fun s ↦ paperFourier f s from
    funext fun s ↦ by simp only [Function.comp_def, paperFourier_eq_fourierInv,
      Real.fourierInv_eq_fourier_neg]; ring_nf] at hcomp
  convert hcomp using 1
  rw [paperFourier_eq_fourierInv, Real.fourierInv_eq_fourier_neg, Real.fourier_eq',
    Real.fourier_eq',
    mul_one, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [smul_eq_mul, show (-(2 * Real.pi)⁻¹ * t : ℝ) = -(t / (2 * Real.pi)) by ring]
  push_cast; field_simp [hpi]; ring

/-- Chain-rule derivative of `v ↦ 𝔉 k (η * v)`. -/
theorem hasDerivAt_paperFourier_k_mul (d : AdmissibleDeconvKernel) (η u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ paperFourier (fun x ↦ (d.k x : ℂ)) (η * v))
      (deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u) * η) u := by
  have h := (hasDerivAt_paperFourier_k d (η * u)).scomp u ((hasDerivAt_id u).const_mul η)
  rwa [← (hasDerivAt_paperFourier_k d (η * u)).deriv, mul_one, Complex.real_smul, mul_comm] at h

/-- `C¹` regularity of `𝔉 k`. -/
theorem contDiff_paperFourier_k (d : AdmissibleDeconvKernel) :
    ContDiff ℝ 1 (fun t : ℝ ↦ paperFourier (fun x ↦ (d.k x : ℂ)) t) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_paperFourier_k d t).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) =
      fun t : ℝ ↦ 𝓕⁻ (fun x ↦ Complex.I * x * (d.k x : ℂ)) ((2 * Real.pi)⁻¹ * t) from
    funext fun t ↦ by rw [(hasDerivAt_paperFourier_k d t).deriv, paperFourier_eq_fourierInv,
      div_eq_inv_mul]]
  exact (integrable_x_mul_k_complex d).continuous_fourierInv.comp
    (continuous_const.mul continuous_id)

/-- Uniform bound `‖𝔉 k(t)‖ ≤ ∫ |k(x)| dx`. -/
theorem norm_paperFourier_k_le (d : AdmissibleDeconvKernel) (t : ℝ) :
    ‖paperFourier (fun x ↦ (d.k x : ℂ)) t‖ ≤ ∫ x : ℝ, |d.k x| :=
  (norm_integral_le_integral_norm
    (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * (d.k x : ℂ))).trans_eq <|
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [norm_mul, norm_exp_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs])

/-- Uniform derivative bound `‖(𝔉 k)'(t)‖ ≤ ∫ |x| |k(x)| dx`. -/
theorem norm_deriv_paperFourier_k_le (d : AdmissibleDeconvKernel) (t : ℝ) :
    ‖deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) t‖ ≤ ∫ x : ℝ, |x| * |d.k x| := by
  rw [(hasDerivAt_paperFourier_k d t).deriv, paperFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [norm_mul, norm_exp_I_mul, one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma deriv_eq_zero_on_closure_of_open {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : Set ℝ}
    (hs : IsOpen s) (hc : ∃ c : ℝ, ∀ t ∈ s, f t = c) {u : ℝ} (hu : u ∈ closure s) :
    deriv f u = 0 := by
  obtain ⟨c, hfc⟩ := hc
  exact (isClosed_eq (continuous_deriv hf) continuous_const).closure_subset_iff.mpr (fun t ht ↦ by
    simpa using Filter.EventuallyEq.deriv_eq
      (Eventually.mono (hs.mem_nhds ht) fun y hy ↦ hfc y hy)) hu

/-- Vanishing of `deriv d.χ u` for `|u| ≤ 1`. -/
theorem deriv_χ_eq_zero_of_abs_le_one (d : AdmissibleDeconvKernel) {u : ℝ} (hu : |u| ≤ 1) :
    deriv d.χ u = 0 :=
  deriv_eq_zero_on_closure_of_open d.χ_contDiff isOpen_Ioo
    ⟨1, fun t ht ↦ d.χ_eq_one t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)⟩
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact abs_le.mp hu)

/-- Vanishing of `deriv d.χ u` for `|u| ≥ 2`. -/
theorem deriv_χ_eq_zero_of_two_le_abs (d : AdmissibleDeconvKernel) {u : ℝ} (hu : 2 ≤ |u|) :
    deriv d.χ u = 0 := by
  rcases le_abs.mp hu with h | h
  · exact deriv_eq_zero_on_closure_of_open d.χ_contDiff isOpen_Ioi
      ⟨0, fun t ht ↦ d.χ_eq_zero t (le_trans ht.le (le_abs_self t))⟩ (by rwa [closure_Ioi])
  · exact deriv_eq_zero_on_closure_of_open d.χ_contDiff isOpen_Iio
      ⟨0, fun t ht ↦ d.χ_eq_zero t (le_trans (by linarith [mem_Iio.mp ht]) (neg_le_abs t))⟩
      (by rw [closure_Iio]; exact mem_Iic.mpr (by linarith))

/-- Bandwidth-rescaled smoothing kernel `k_h(x) = h⁻¹ k(x / h)`. -/
def scaledKernel (d : AdmissibleDeconvKernel) (h x : ℝ) : ℝ := h⁻¹ * d.k (x / h)

/-- Definitional unfolding of `scaledKernel`. -/
theorem scaledKernel_def (d : AdmissibleDeconvKernel) (h x : ℝ) :
    scaledKernel d h x = h⁻¹ * d.k (x / h) := by rfl

/-- Integrability of `scaledKernel d h`. -/
theorem integrable_scaledKernel (d : AdmissibleDeconvKernel) (h : ℝ) :
    Integrable (scaledKernel d h) := by
  by_cases hh : h = 0
  · rw [show scaledKernel d h = 0 from funext fun x ↦ by simp [scaledKernel_def, hh]]
    exact integrable_zero _ _ _
  · rw [show scaledKernel d h = fun x ↦ h⁻¹ * d.k (h⁻¹ * x) from
      funext fun x ↦ by rw [scaledKernel_def, div_eq_inv_mul]]
    exact (d.k_integrable.comp_mul_left' (inv_ne_zero hh)).const_mul h⁻¹

/-- Square-integrability of `scaledKernel d h`. -/
theorem memLp_two_scaledKernel (d : AdmissibleDeconvKernel) (h : ℝ) :
    MemLp (scaledKernel d h) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (integrable_scaledKernel d h).aestronglyMeasurable).mpr ?_
  by_cases hh : h = 0
  · rw [show (fun x : ℝ ↦ ‖scaledKernel d h x‖ ^ 2) = 0 from
      funext fun x ↦ by simp [scaledKernel_def, hh]]
    exact integrable_zero _ _ _
  · have hk2 : Integrable (fun x : ℝ ↦ ‖d.k x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm d.k_integrable.aestronglyMeasurable).mp d.k_memLp_two
    have heq : (fun x : ℝ ↦ ‖scaledKernel d h x‖ ^ 2) =
        fun x ↦ (h⁻¹) ^ 2 * ‖d.k (h⁻¹ * x)‖ ^ 2 := funext fun x ↦ by
      rw [scaledKernel_def, div_eq_inv_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (hk2.comp_mul_left' (inv_ne_zero hh)).const_mul _

/-- Unit-mass integral `∫ x, scaledKernel d h x = 1` for `h > 0`. -/
theorem integral_scaledKernel (d : AdmissibleDeconvKernel) {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, scaledKernel d h x = 1 := by
  rw [show (fun x : ℝ ↦ scaledKernel d h x) = fun x ↦ h⁻¹ * d.k (h⁻¹ * x) from
      funext fun x ↦ by rw [scaledKernel_def, div_eq_inv_mul],
    integral_const_mul, Measure.integral_comp_mul_left d.k h⁻¹, smul_eq_mul, inv_inv,
    abs_of_pos hh, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, d.k_integral_one]

/-- `paperFourier` of `scaledKernel d h` equals `t ↦ paperFourier d.k (h * t)` for `h > 0`. -/
theorem paperFourier_scaledKernel (d : AdmissibleDeconvKernel) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    paperFourier (fun x ↦ (scaledKernel d h x : ℂ)) t =
      paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) := by
  rw [show (fun x : ℝ ↦ (scaledKernel d h x : ℂ)) =
      fun x : ℝ ↦ ((h : ℝ) : ℂ)⁻¹ * ((d.k (x / h) : ℝ) : ℂ) from
      funext fun x ↦ by rw [scaledKernel_def, Complex.ofReal_mul, Complex.ofReal_inv]]
  exact paperFourier_comp_div_left (f := fun y ↦ (d.k y : ℂ)) hh t

/-- Low-frequency Fourier multiplier `w_{1,h,b}(t) = 𝔉k(ht) χ(bt) (1 + b² t²)`. -/
def w1 (d : AdmissibleDeconvKernel) (h b t : ℝ) : ℂ :=
  paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) * (d.χ (b * t) : ℂ) * ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `w1`. -/
theorem w1_def (d : AdmissibleDeconvKernel) (h b t : ℝ) :
    w1 d h b t = paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) * (d.χ (b * t) : ℂ) *
      ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ) := by rfl

/-- High-frequency Fourier multiplier `w_{2,h,b}(t) = 𝔉k(ht) (1 - χ(bt)) (1 + b² t²)`. -/
def w2 (d : AdmissibleDeconvKernel) (h b t : ℝ) : ℂ :=
  paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) * ((1 - d.χ (b * t) : ℝ) : ℂ) *
    ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `w2`. -/
theorem w2_def (d : AdmissibleDeconvKernel) (h b t : ℝ) :
    w2 d h b t = paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) * ((1 - d.χ (b * t) : ℝ) : ℂ) *
      ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ) := by rfl

/-- Low-frequency deconvolution kernel `k_{1,h,b}(x) = (𝔉⁻¹ w_{1,h,b})(x)`. -/
def k1 (d : AdmissibleDeconvKernel) (h b x : ℝ) : ℝ := (paperFourierInv (w1 d h b) x).re

/-- Definitional unfolding of `k1`. -/
theorem k1_def (d : AdmissibleDeconvKernel) (h b x : ℝ) :
    k1 d h b x = (paperFourierInv (w1 d h b) x).re := by rfl

/-- High-frequency deconvolution kernel `k_{2,h,b}(x) = (𝔉⁻¹ w_{2,h,b})(x)`. -/
def k2 (d : AdmissibleDeconvKernel) (h b x : ℝ) : ℝ := (paperFourierInv (w2 d h b) x).re

/-- Definitional unfolding of `k2`. -/
theorem k2_def (d : AdmissibleDeconvKernel) (h b x : ℝ) :
    k2 d h b x = (paperFourierInv (w2 d h b) x).re := by rfl

/-- Integrated high-frequency deconvolution kernel `K_{2,h,b}(x) = ∫_{-∞}^x k_{2,h,b}(v) dv`. -/
def K2 (d : AdmissibleDeconvKernel) (h b x : ℝ) : ℝ := ∫ v in Set.Iic x, k2 d h b v

/-- Definitional unfolding of `K2`. -/
theorem K2_def (d : AdmissibleDeconvKernel) (h b x : ℝ) :
    K2 d h b x = ∫ v in Set.Iic x, k2 d h b v := by rfl

/-- Kernel smoothing bias `B_{g,h}(x) = G(x) - (G ∗ k_h)(x)` for a measure `g` on `ℝ`. -/
def probBiasFunc (d : AdmissibleDeconvKernel) (h : ℝ) (g : Measure ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf g x - ∫ y : ℝ, ProbabilityTheory.cdf g (x - y) * scaledKernel d h y

/-- Definitional unfolding of `probBiasFunc`. -/
theorem probBiasFunc_def (d : AdmissibleDeconvKernel) (h : ℝ) (g : Measure ℝ) (x : ℝ) :
    probBiasFunc d h g x =
      ProbabilityTheory.cdf g x - ∫ y : ℝ, ProbabilityTheory.cdf g (x - y) * scaledKernel d h y :=
  by rfl

/-- Kernel smoothing bias `B_{g,h}(x) = G(x) - (G ∗ k_h)(x)` on `WassersteinIcc 1 (-a) a`. -/
def biasFunc {a : ℝ} (d : AdmissibleDeconvKernel) (h : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) : ℝ :=
  probBiasFunc d h g.toMeasure x

/-- Bridge relating `biasFunc` to `probBiasFunc`. -/
theorem biasFunc_eq_probBiasFunc {a : ℝ} (d : AdmissibleDeconvKernel) (h : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    biasFunc d h g x = probBiasFunc d h g.toMeasure x := by rfl

/-- Definitional unfolding of `biasFunc`. -/
theorem biasFunc_def {a : ℝ} (d : AdmissibleDeconvKernel) (h : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    biasFunc d h g x = g.cdf x - ∫ y : ℝ, g.cdf (x - y) * scaledKernel d h y := by
  simp only [biasFunc_eq_probBiasFunc d h g x, probBiasFunc_def d h g.toMeasure x,
    MeasureTheory.WassersteinIcc.cdf_apply]

private lemma conj_paperFourier_k_neg (d : AdmissibleDeconvKernel) (t : ℝ) :
    starRingEnd ℂ (paperFourier (fun x ↦ (d.k x : ℂ)) (-t)) =
      paperFourier (fun x ↦ (d.k x : ℂ)) t := by
  rw [paperFourier_ofReal_even_neg d.k_even t, Complex.conj_eq_iff_im]
  exact paperFourier_ofReal_even_im d.k_even t

/-- Real-valuedness of `paperFourierInv (w1 d h b)`. -/
theorem ofReal_k1 (d : AdmissibleDeconvKernel) (h b x : ℝ) :
    ((k1 d h b x : ℝ) : ℂ) = paperFourierInv (w1 d h b) x := by
  rw [k1_def]
  refine complex_ofReal_re_eq_of_im_zero (paperFourierInv_im_zero_of_conj_neg (fun t ↦ ?_) x)
  simp only [w1_def, map_mul, mul_neg, conj_paperFourier_k_neg,
    Complex.conj_ofReal, d.χ_even, neg_sq]

/-- Real-valuedness of `paperFourierInv (w2 d h b)`. -/
theorem ofReal_k2 (d : AdmissibleDeconvKernel) (h b x : ℝ) :
    ((k2 d h b x : ℝ) : ℂ) = paperFourierInv (w2 d h b) x := by
  rw [k2_def]
  refine complex_ofReal_re_eq_of_im_zero (paperFourierInv_im_zero_of_conj_neg (fun t ↦ ?_) x)
  simp only [w2_def, map_mul, mul_neg, conj_paperFourier_k_neg,
    Complex.conj_ofReal, d.χ_even, neg_sq]


/-- Continuity of `paperFourierInv φ` for integrable `φ`. -/
theorem continuous_paperFourierInv {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Continuous (paperFourierInv φ) := by
  rw [show paperFourierInv φ = fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 φ (x / (2 * Real.pi)) from
    funext (paperFourierInv_eq_fourier φ)]
  exact continuous_const.mul (hφ.continuous_fourier.comp (continuous_id.div_const _))


end FrequencySplit

end Papers.arxiv_2608_25997
