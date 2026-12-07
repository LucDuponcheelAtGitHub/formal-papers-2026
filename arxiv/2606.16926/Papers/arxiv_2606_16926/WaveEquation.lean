module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2606_16926.Convergence
public import Papers.arxiv_2606_16926.WaveTraces

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Closed-Form Fourier Transform of the Wave Equation Functional Gradient

This module proves Fréchet differentiability, $K$-smoothness, and the closed-form frequency-space
formula for the $H^2(\mathbb{R} \times \mathbb{R}^2)$ Hilbert functional gradient
$\nabla L_{\mathrm{PDE}}(f)$ of the physics-informed wave-equation loss functional, under standard
Lean axioms, formalizing Proposition 4.2 and Appendix A.1.3 of
`arXiv:2606.16926v1`, together with a smooth Gaussian non-vacuity witness.

## Main declarations

* `Papers.arxiv_2606_16926.hasFDerivAt_wavePDELoss`,
  `Papers.arxiv_2606_16926.differentiable_wavePDELoss`,
  `Papers.arxiv_2606_16926.fderiv_wavePDELoss_apply`,
  `Papers.arxiv_2606_16926.lineDeriv_wavePDELoss`,
  `Papers.arxiv_2606_16926.isKSmooth_wavePDELoss`: Fréchet derivative, directional derivative,
  and explicit $(3 + c^4)$-smoothness of `wavePDELoss c h` on `SobolevH2Spacetime`.
* `Papers.arxiv_2606_16926.waveFreqSymbol`: wave dispersion symbol
  $\omega = \tau^2 - c^2 (\xi^2 + \zeta^2)$.
* `Papers.arxiv_2606_16926.fourierH2_gradient_wavePDELoss_ae`: closed-form angular-frequency
  Bochner–Fourier transform of $\nabla L_{\mathrm{PDE}}(f)$ on `SobolevH2Spacetime` for arbitrary
  wave speed `c : ℝ`, initial data `h : Lp ℝ 2 (volume : Measure WavePlane)`, and
  `f : SobolevH2Spacetime`.
* `Papers.arxiv_2606_16926.gaussianSpacetimeH2`,
  `Papers.arxiv_2606_16926.gaussianSpacetimeH2_ne_zero`,
  `Papers.arxiv_2606_16926.fourierH2_gradient_wavePDELoss_gaussianSpacetimeH2_ae`,
  `Papers.arxiv_2606_16926.gradient_wavePDELoss_gaussianSpacetimeH2_ne_zero`: smooth Gaussian
  element in `SobolevH2Spacetime`, explicit evaluation of its functional-gradient Fourier
  transform, and proof that both the element and its functional gradient are nonzero.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Proposition 4.2 (`main.tex:491–508`) and proof in Appendix A.1.3 (`main.tex:850–925`):
    `hasFDerivAt_wavePDELoss`, `differentiable_wavePDELoss`, `fderiv_wavePDELoss_apply`,
    `lineDeriv_wavePDELoss`, `isKSmooth_wavePDELoss`, `waveFreqSymbol`,
    `fourierH2_gradient_wavePDELoss_ae`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexInnerProductSpace ENNReal FourierTransform Gradient
  InnerProductSpace LineDeriv SchwartzMap Topology

namespace Papers.arxiv_2606_16926

/-! ### Fréchet differentiability and $K$-smoothness of `wavePDELoss` -/

private def wavePDELossFDerivCLM (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) : SobolevH2Spacetime →L[ℝ] ℝ :=
  ((innerSL ℝ (waveOperatorL c f)).comp (waveOperatorL c)) +
    ((innerSL ℝ (initialPositionTraceL f - h)).comp initialPositionTraceL) +
    ((innerSL ℝ (initialVelocityTraceL f)).comp initialVelocityTraceL)

private lemma wavePDELossFDerivCLM_apply (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f v : SobolevH2Spacetime) :
    wavePDELossFDerivCLM c h f v =
      ⟪waveOperatorL c f, waveOperatorL c v⟫_ℝ +
        ⟪initialPositionTraceL f - h, initialPositionTraceL v⟫_ℝ +
        ⟪initialVelocityTraceL f, initialVelocityTraceL v⟫_ℝ := by
  unfold wavePDELossFDerivCLM
  simp only [add_apply, comp_apply, innerSL_apply_apply]

private lemma wavePDELoss_sub_linear_eq_half_quad (c : ℝ)
    (h : Lp ℝ 2 (volume : Measure WavePlane)) (f g : SobolevH2Spacetime) :
    wavePDELoss c h g - wavePDELoss c h f - wavePDELossFDerivCLM c h f (g - f) =
      (1 / 2) * (‖waveOperatorL c (g - f)‖ ^ 2 +
        ‖initialPositionTraceL (g - f)‖ ^ 2 +
        ‖initialVelocityTraceL (g - f)‖ ^ 2) := by
  have hg_eq : g = f + (g - f) := (add_sub_cancel f g).symm
  have hw : waveOperatorL c g = waveOperatorL c f + waveOperatorL c (g - f) := by
    conv_lhs => rw [hg_eq]
    exact map_add (waveOperatorL c) f (g - f)
  have hp : initialPositionTraceL g - h =
      (initialPositionTraceL f - h) + initialPositionTraceL (g - f) := by
    conv_lhs => rw [hg_eq]
    rw [map_add]
    abel
  have hv : initialVelocityTraceL g =
      initialVelocityTraceL f + initialVelocityTraceL (g - f) := by
    conv_lhs => rw [hg_eq]
    exact map_add initialVelocityTraceL f (g - f)
  rw [wavePDELoss_apply c h g, wavePDELoss_apply c h f, wavePDELossFDerivCLM_apply, hw, hp, hv,
    norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  ring

private lemma quad_wavePDELoss_le (c : ℝ) (v : SobolevH2Spacetime) :
    ‖waveOperatorL c v‖ ^ 2 + ‖initialPositionTraceL v‖ ^ 2 + ‖initialVelocityTraceL v‖ ^ 2 ≤
      (3 + c ^ 4) * ‖v‖ ^ 2 := by
  have h1 := norm_waveOperatorL_sq_le c v
  have h2 : ‖initialPositionTraceL v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_initialPositionTraceL_le v) 2
  have h3 : ‖initialVelocityTraceL v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_initialVelocityTraceL_le v) 2
  linarith

/-- Fréchet derivative of `wavePDELoss c h` at `f : SobolevH2Spacetime`. -/
theorem hasFDerivAt_wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) :
    HasFDerivAt (wavePDELoss c h)
      (((innerSL ℝ (waveOperatorL c f)).comp (waveOperatorL c)) +
        ((innerSL ℝ (initialPositionTraceL f - h)).comp initialPositionTraceL) +
        ((innerSL ℝ (initialVelocityTraceL f)).comp initialVelocityTraceL)) f := by
  change HasFDerivAt (wavePDELoss c h) (wavePDELossFDerivCLM c h f) f
  rw [hasFDerivAt_iff_tendsto]
  have hnorm_tendsto : Tendsto (fun g : SobolevH2Spacetime => ‖g - f‖) (𝓝 f) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  have hupper_tendsto :
      Tendsto (fun g : SobolevH2Spacetime => ((3 + c ^ 4) / 2) * ‖g - f‖) (𝓝 f) (𝓝 0) := by
    simpa only [mul_zero] using hnorm_tendsto.const_mul ((3 + c ^ 4) / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
    (fun _ => by positivity) fun g => ?_
  rw [wavePDELoss_sub_linear_eq_half_quad, Real.norm_of_nonneg (by positivity)]
  by_cases hgf : ‖g - f‖ = 0
  · simp [hgf]
  · have hgf_pos : 0 < ‖g - f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgf)
    have hq := quad_wavePDELoss_le c (g - f)
    calc ‖g - f‖⁻¹ * ((1 / 2) * (‖waveOperatorL c (g - f)‖ ^ 2 +
          ‖initialPositionTraceL (g - f)‖ ^ 2 + ‖initialVelocityTraceL (g - f)‖ ^ 2))
        ≤ ‖g - f‖⁻¹ * ((1 / 2) * ((3 + c ^ 4) * ‖g - f‖ ^ 2)) := by
          gcongr
      _ = ((3 + c ^ 4) / 2) * ‖g - f‖ := by
          field_simp [hgf]

/-- `wavePDELoss c h` is everywhere Fréchet differentiable on `SobolevH2Spacetime`. -/
theorem differentiable_wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane)) :
    Differentiable ℝ (wavePDELoss c h) :=
  fun f => (hasFDerivAt_wavePDELoss c h f).differentiableAt

/-- Explicit inner-product formula for the Fréchet derivative `fderiv ℝ (wavePDELoss c h) f v`. -/
theorem fderiv_wavePDELoss_apply (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f v : SobolevH2Spacetime) :
    fderiv ℝ (wavePDELoss c h) f v =
      ⟪waveOperatorL c f, waveOperatorL c v⟫_ℝ +
        ⟪initialPositionTraceL f - h, initialPositionTraceL v⟫_ℝ +
        ⟪initialVelocityTraceL f, initialVelocityTraceL v⟫_ℝ := by
  rw [(hasFDerivAt_wavePDELoss c h f).fderiv]
  simp only [add_apply, comp_apply, innerSL_apply_apply]

/-- Explicit inner-product formula for the directional derivative
`lineDeriv ℝ (wavePDELoss c h) f v`. -/
theorem lineDeriv_wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f v : SobolevH2Spacetime) :
    lineDeriv ℝ (wavePDELoss c h) f v =
      ⟪waveOperatorL c f, waveOperatorL c v⟫_ℝ +
        ⟪initialPositionTraceL f - h, initialPositionTraceL v⟫_ℝ +
        ⟪initialVelocityTraceL f, initialVelocityTraceL v⟫_ℝ := by
  rw [(differentiable_wavePDELoss c h f).lineDeriv_eq_fderiv, fderiv_wavePDELoss_apply]

/-- Riesz representation of the Hilbert functional gradient `gradient (wavePDELoss c h) f`. -/
theorem inner_gradient_wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f v : SobolevH2Spacetime) :
    ⟪gradient (wavePDELoss c h) f, v⟫_ℝ =
      ⟪waveOperatorL c f, waveOperatorL c v⟫_ℝ +
        ⟪initialPositionTraceL f - h, initialPositionTraceL v⟫_ℝ +
        ⟪initialVelocityTraceL f, initialVelocityTraceL v⟫_ℝ := by
  rw [← fderiv_apply_eq_inner_gradient, fderiv_wavePDELoss_apply]

/-- `wavePDELoss c h` satisfies `IsKSmooth` on `SobolevH2Spacetime` with explicit smoothness
constant `3 + c ^ 4`. -/
theorem isKSmooth_wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane)) :
    IsKSmooth (wavePDELoss c h) (3 + c ^ 4) := by
  rw [isKSmooth_iff]
  refine ⟨differentiable_wavePDELoss c h, fun f f' ↦ ?_⟩
  have hquad := wavePDELoss_sub_linear_eq_half_quad c h f' f
  rw [wavePDELossFDerivCLM_apply, ← fderiv_wavePDELoss_apply c h f' (f - f')] at hquad
  have hle := quad_wavePDELoss_le c (f - f')
  linarith

/-! ### Wave dispersion symbol and Proposition 4.2 -/

/-- Wave dispersion frequency symbol $\omega := \tau^2 - c^2 (\xi^2 + \zeta^2)$. -/
def waveFreqSymbol (c τ ξ ζ : ℝ) : ℝ :=
  τ ^ 2 - c ^ 2 * (ξ ^ 2 + ζ ^ 2)

/-- Definitional unfolding of `waveFreqSymbol`. -/
theorem waveFreqSymbol_def :
    waveFreqSymbol = fun c τ ξ ζ => τ ^ 2 - c ^ 2 * (ξ ^ 2 + ζ ^ 2) := by
  unfold waveFreqSymbol
  rfl

/-- Evaluation of `waveFreqSymbol c τ ξ ζ`. -/
@[simp, grind =]
theorem waveFreqSymbol_apply (c τ ξ ζ : ℝ) :
    waveFreqSymbol c τ ξ ζ = τ ^ 2 - c ^ 2 * (ξ ^ 2 + ζ ^ 2) := by
  unfold waveFreqSymbol
  rfl

private lemma rpow_neg_half_two_pi :
    (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (2 * Real.pi) := by
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_eq_one_div]

private lemma ofReal_inner_wavePlane_eq_integral_fourierPlane
    (u v : Lp ℝ 2 (volume : Measure WavePlane)) :
    (⟪u, v⟫_ℝ : ℂ) =
      ∫ κ : WavePlane, starRingEnd ℂ (fourierPlane u κ) * fourierPlane v κ := by
  let uc := Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane) u
  let vc := Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane) v
  have hplanch : ⟪fourierPlane u, fourierPlane v⟫_ℂ = ⟪uc, vc⟫_ℂ := by
    rw [fourierPlane_def, fourierPlane_def]
    exact MeasureTheory.Lp.inner_bochnerPlancherelEquiv uc vc
  have hlhs : ⟪fourierPlane u, fourierPlane v⟫_ℂ =
      ∫ κ : WavePlane, starRingEnd ℂ (fourierPlane u κ) * fourierPlane v κ := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun κ => by
      dsimp only
      rw [RCLike.inner_apply, mul_comm])
  have hrhs : ⟪uc, vc⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
    rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,
      Complex.ofRealCLM.coeFn_compLpL v] with x hux hvx
    rw [hux, hvx, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
      RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
  rw [← hrhs, ← hplanch, hlhs]

private lemma ae_spacetime_of_ae_wavePlane {P : WavePlane → Prop}
    (hP : ∀ᵐ κ ∂(volume : Measure WavePlane), P κ) :
    ∀ᵐ Ξ ∂(volume : Measure WaveSpacetime), P (WithLp.ofLp Ξ).2 := by
  have hqmp : QuasiMeasurePreserving (fun Ξ : WaveSpacetime => (WithLp.ofLp Ξ).2)
      (volume : Measure WaveSpacetime) (volume : Measure WavePlane) :=
    Measure.quasiMeasurePreserving_snd.comp
      (WithLp.volume_preserving_ofLp ℝ WavePlane).quasiMeasurePreserving
  exact hqmp.ae hP

private def gradWaveNum₁ (c : ℝ) (f : SobolevH2Spacetime) (Ξ : WaveSpacetime) : ℂ :=
  (((waveFreqSymbol c (WithLp.ofLp Ξ).1 ((WithLp.ofLp Ξ).2 0)
    ((WithLp.ofLp Ξ).2 1)) ^ 2 : ℝ) : ℂ) * fourierH2 f Ξ

private def gradWaveNum₂ (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) (Ξ : WaveSpacetime) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ τ' : ℝ, fourierH2 f (WithLp.toLp 2 (τ', (WithLp.ofLp Ξ).2))) -
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierPlane h (WithLp.ofLp Ξ).2

private def gradWaveNum₃ (f : SobolevH2Spacetime) (Ξ : WaveSpacetime) : ℂ :=
  (((WithLp.ofLp Ξ).1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 f (WithLp.toLp 2 (τ', (WithLp.ofLp Ξ).2)))

private lemma inv_sqrt_two_pi_sq :
    (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) = 1 / (2 * Real.pi) := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]

private lemma gradWaveNum₂_ae_eq (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) :
    gradWaveNum₂ h f =ᵐ[volume]
      fun Ξ : WaveSpacetime =>
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          fourierPlane (initialPositionTraceL f - h) (WithLp.ofLp Ξ).2 := by
  have hplane : ∀ᵐ κ ∂(volume : Measure WavePlane),
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ τ' : ℝ, fourierH2 f (WithLp.toLp 2 (τ', κ))) -
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierPlane h κ =
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          fourierPlane (initialPositionTraceL f - h) κ := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (fourierPlane (initialPositionTraceL f)) (fourierPlane h),
      fourierPlane_initialPositionTraceL_ae f] with κ hsub hpos
    rw [hsub, Pi.sub_apply, hpos, rpow_neg_half_two_pi, Complex.real_smul, mul_sub, ← mul_assoc,
      ← Complex.ofReal_mul, inv_sqrt_two_pi_sq]
  exact ae_spacetime_of_ae_wavePlane hplane

private lemma gradWaveNum₃_ae_eq (f : SobolevH2Spacetime) :
    gradWaveNum₃ f =ᵐ[volume]
      fun Ξ : WaveSpacetime =>
        (-Complex.I * ((WithLp.ofLp Ξ).1 : ℂ) *
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          fourierPlane (initialVelocityTraceL f) (WithLp.ofLp Ξ).2 := by
  have hplane : ∀ᵐ κ ∂(volume : Measure WavePlane),
      (∫ τ' : ℝ, (Complex.I * (τ' : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ', κ))) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          fourierPlane (initialVelocityTraceL f) κ := by
    filter_upwards [fourierPlane_initialVelocityTraceL_ae f] with κ hvel
    rw [hvel, rpow_neg_half_two_pi, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_one_div_cancel (by positivity : Real.sqrt (2 * Real.pi) ≠ 0),
      Complex.ofReal_one, one_mul]
  filter_upwards [ae_spacetime_of_ae_wavePlane hplane] with Ξ hΞ
  dsimp only [gradWaveNum₃]
  have hint_I :
      (∫ τ' : ℝ, (Complex.I * (τ' : ℂ)) *
        fourierH2 f (WithLp.toLp 2 (τ', (WithLp.ofLp Ξ).2))) =
        Complex.I * ∫ τ' : ℝ, (τ' : ℂ) *
          fourierH2 f (WithLp.toLp 2 (τ', (WithLp.ofLp Ξ).2)) := by
    simp_rw [mul_assoc Complex.I]
    exact integral_const_mul Complex.I _
  rw [hint_I] at hΞ
  have hslice :
      (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 f (WithLp.toLp 2 (τ', (WithLp.ofLp Ξ).2))) =
        (-Complex.I) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          fourierPlane (initialVelocityTraceL f) (WithLp.ofLp Ξ).2) := by
    rw [← hΞ, ← mul_assoc]
    have hI : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_sq
    rw [hI, one_mul]
  have hdiv : (WithLp.ofLp Ξ).1 / (2 * Real.pi) * Real.sqrt (2 * Real.pi) =
      (WithLp.ofLp Ξ).1 * (1 / Real.sqrt (2 * Real.pi)) := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hne2 : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hne, hne2]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hslice]
  have hdiv_c := congrArg Complex.ofReal hdiv
  push_cast at hdiv_c ⊢
  linear_combination
    (-Complex.I) * fourierPlane (initialVelocityTraceL f) (WithLp.ofLp Ξ).2 * hdiv_c

private lemma waveOperatorL_inner_eq_integral_fourier (c : ℝ)
    (f φ : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ) volume ∧
    (∫ Ξ : WaveSpacetime, starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ) =
      (⟪waveOperatorL c f, waveOperatorL c φ⟫_ℝ : ℂ) := by
  let fc := Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (waveOperatorL c f)
  let φc := Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (waveOperatorL c φ)
  let Wf := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ fc
  let Wφ := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ φc
  have hae : (fun Ξ : WaveSpacetime => ⟪Wf Ξ, Wφ Ξ⟫_ℂ) =ᵐ[volume]
      fun Ξ : WaveSpacetime => starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ := by
    filter_upwards [bochnerFourier_waveOperatorL_ae c f,
      bochnerFourier_waveOperatorL_ae c φ] with Ξ hfΞ hφΞ
    dsimp only [Wf, Wφ, fc, φc, gradWaveNum₁] at hfΞ hφΞ ⊢
    rw [hfΞ, hφΞ, waveFreqSymbol_apply, RCLike.inner_apply]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  refine ⟨(L2.integrable_inner Wf Wφ).congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← L2.inner_def,
    MeasureTheory.Lp.inner_bochnerPlancherelEquiv, L2.inner_def, L2.inner_def,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (waveOperatorL c f),
    Complex.ofRealCLM.coeFn_compLpL (waveOperatorL c φ)] with x hfx hφx
  rw [hfx, hφx, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]

private lemma initialPosition_inner_eq_integral_fourier
    (h : Lp ℝ 2 (volume : Measure WavePlane)) (f φ : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ) volume ∧
    (∫ Ξ : WaveSpacetime, starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ) =
      (⟪initialPositionTraceL f - h, initialPositionTraceL φ⟫_ℝ : ℂ) := by
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  let u := initialPositionTraceL f - h
  let α : ℝ := 1 / Real.sqrt (2 * Real.pi)
  let P : ℝ × WavePlane → ℂ := fun p =>
    starRingEnd ℂ ((α : ℂ) * fourierPlane u p.2) * fourierH2 φ (WithLp.toLp 2 p)
  have hP_meas : AEStronglyMeasurable P
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × WavePlane =>
        starRingEnd ℂ ((α : ℂ) * fourierPlane u p.2))
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul
          ((Lp.aestronglyMeasurable (fourierPlane u)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have h2 : AEStronglyMeasurable (fun p : ℝ × WavePlane => fourierH2 φ (WithLp.toLp 2 p))
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
      (Lp.aestronglyMeasurable (fourierH2 φ)).comp_quasiMeasurePreserving
        (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving
    exact h1.mul h2
  have hP_int : Integrable P ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
    rw [integrable_prod_iff' hP_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_integrable_fourierH2_slice φ] with κ hκ
      dsimp only [P]
      exact hκ.const_mul _
    · have hdom : Integrable (fun κ : WavePlane =>
          (|α| * ‖fourierPlane u κ‖) *
            ∫ τ : ℝ, ‖fourierH2 φ (WithLp.toLp 2 (τ, κ))‖) volume :=
        (((Lp.memLp (fourierPlane u)).norm.const_mul |α|).integrable_mul
          (memLp_norm_fourierH2_slice φ))
      refine hdom.congr (.of_forall fun κ => ?_)
      dsimp only [P, Pi.mul_apply]
      have hpt (τ : ℝ) :
          ‖starRingEnd ℂ ((α : ℂ) * fourierPlane u κ) *
            fourierH2 φ (WithLp.toLp 2 (τ, κ))‖ =
            (|α| * ‖fourierPlane u κ‖) * ‖fourierH2 φ (WithLp.toLp 2 (τ, κ))‖ := by
        simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hpt]
      exact (integral_const_mul _ _).symm
  have hsp_int : Integrable (fun Ξ : WaveSpacetime =>
      starRingEnd ℂ ((α : ℂ) * fourierPlane u (WithLp.ofLp Ξ).2) * fourierH2 φ Ξ) volume := by
    have hemb := ((WithLp.volume_preserving_toLp ℝ WavePlane).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding (g := fun Ξ : WaveSpacetime =>
        starRingEnd ℂ ((α : ℂ) * fourierPlane u (WithLp.ofLp Ξ).2) * fourierH2 φ Ξ)).mp
    exact hemb (hP_int.congr (.of_forall fun p => by simp [P, Function.comp_apply]))
  have hae_integrand :
      (fun Ξ : WaveSpacetime =>
        starRingEnd ℂ ((α : ℂ) * fourierPlane u (WithLp.ofLp Ξ).2) * fourierH2 φ Ξ) =ᵐ[volume]
        fun Ξ : WaveSpacetime => starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ := by
    filter_upwards [gradWaveNum₂_ae_eq h f] with Ξ hΞ
    rw [hΞ]
  refine ⟨hsp_int.congr hae_integrand, ?_⟩
  rw [← integral_congr_ae hae_integrand,
    ← (WithLp.volume_preserving_toLp ℝ WavePlane).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding]
  have hp_eq : (∫ p : ℝ × WavePlane,
      starRingEnd ℂ ((α : ℂ) * fourierPlane u (WithLp.ofLp (WithLp.toLp 2 p)).2) *
        fourierH2 φ (WithLp.toLp 2 p)) = ∫ p : ℝ × WavePlane, P p ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod]
  rw [hp_eq, integral_prod_symm P hP_int, ofReal_inner_wavePlane_eq_integral_fourierPlane]
  refine integral_congr_ae ?_
  filter_upwards [fourierPlane_initialPositionTraceL_ae φ] with κ hφκ
  dsimp only [P, u, α]
  rw [integral_const_mul, hφκ, rpow_neg_half_two_pi, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  ring

private lemma initialVelocity_inner_eq_integral_fourier (f φ : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      starRingEnd ℂ (gradWaveNum₃ f Ξ) * fourierH2 φ Ξ) volume ∧
    (∫ Ξ : WaveSpacetime, starRingEnd ℂ (gradWaveNum₃ f Ξ) * fourierH2 φ Ξ) =
      (⟪initialVelocityTraceL f, initialVelocityTraceL φ⟫_ℝ : ℂ) := by
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  let u := initialVelocityTraceL f
  let α : ℝ := 1 / Real.sqrt (2 * Real.pi)
  let P : ℝ × WavePlane → ℂ := fun p =>
    starRingEnd ℂ (fourierPlane u p.2) *
      ((α : ℂ) * ((Complex.I * (p.1 : ℂ)) * fourierH2 φ (WithLp.toLp 2 p)))
  have hP_meas : AEStronglyMeasurable P
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × WavePlane => starRingEnd ℂ (fourierPlane u p.2))
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (fourierPlane u)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have h2 : AEStronglyMeasurable (fun p : ℝ × WavePlane =>
        (α : ℂ) * ((Complex.I * (p.1 : ℂ)) * fourierH2 φ (WithLp.toLp 2 p)))
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
      aestronglyMeasurable_const.mul
        (((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_fst)).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable (fourierH2 φ)).comp_quasiMeasurePreserving
            (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving))
    exact h1.mul h2
  have hP_int : Integrable P ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
    rw [integrable_prod_iff' hP_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_integrable_mul_fourierH2_slice φ] with κ hκ
      dsimp only [P]
      exact (hκ.const_mul (α : ℂ)).const_mul _
    · have hdom : Integrable (fun κ : WavePlane =>
          (|α| * ‖fourierPlane u κ‖) *
            ∫ τ : ℝ, |τ| * ‖fourierH2 φ (WithLp.toLp 2 (τ, κ))‖) volume :=
        (((Lp.memLp (fourierPlane u)).norm.const_mul |α|).integrable_mul
          (memLp_norm_mul_fourierH2_slice φ))
      refine hdom.congr (.of_forall fun κ => ?_)
      dsimp only [P, Pi.mul_apply]
      have hpt (τ : ℝ) :
          ‖starRingEnd ℂ (fourierPlane u κ) *
            ((α : ℂ) * ((Complex.I * (τ : ℂ)) * fourierH2 φ (WithLp.toLp 2 (τ, κ))))‖ =
            (|α| * ‖fourierPlane u κ‖) * (|τ| * ‖fourierH2 φ (WithLp.toLp 2 (τ, κ))‖) := by
        simp only [norm_mul, RCLike.norm_conj, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
        ring
      simp_rw [hpt]
      exact (integral_const_mul _ _).symm
  have hsp_int : Integrable (fun Ξ : WaveSpacetime =>
      starRingEnd ℂ (fourierPlane u (WithLp.ofLp Ξ).2) *
        ((α : ℂ) * ((Complex.I * ((WithLp.ofLp Ξ).1 : ℂ)) * fourierH2 φ Ξ))) volume := by
    have hemb := ((WithLp.volume_preserving_toLp ℝ WavePlane).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding
      (g := fun Ξ : WaveSpacetime =>
        starRingEnd ℂ (fourierPlane u (WithLp.ofLp Ξ).2) *
          ((α : ℂ) * ((Complex.I * ((WithLp.ofLp Ξ).1 : ℂ)) * fourierH2 φ Ξ)))).mp
    exact hemb (hP_int.congr (.of_forall fun p => by simp [P, Function.comp_apply]))
  have hae_integrand :
      (fun Ξ : WaveSpacetime =>
        starRingEnd ℂ (fourierPlane u (WithLp.ofLp Ξ).2) *
          ((α : ℂ) * ((Complex.I * ((WithLp.ofLp Ξ).1 : ℂ)) * fourierH2 φ Ξ))) =ᵐ[volume]
        fun Ξ : WaveSpacetime => starRingEnd ℂ (gradWaveNum₃ f Ξ) * fourierH2 φ Ξ := by
    filter_upwards [gradWaveNum₃_ae_eq f] with Ξ hΞ
    rw [hΞ]
    dsimp only [u, α]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  refine ⟨hsp_int.congr hae_integrand, ?_⟩
  rw [← integral_congr_ae hae_integrand,
    ← (WithLp.volume_preserving_toLp ℝ WavePlane).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding]
  have hp_eq : (∫ p : ℝ × WavePlane,
      starRingEnd ℂ (fourierPlane u (WithLp.ofLp (WithLp.toLp 2 p)).2) *
        ((α : ℂ) * ((Complex.I * ((WithLp.ofLp (WithLp.toLp 2 p)).1 : ℂ)) *
          fourierH2 φ (WithLp.toLp 2 p)))) =
      ∫ p : ℝ × WavePlane, P p ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod]
  rw [hp_eq, integral_prod_symm P hP_int, ofReal_inner_wavePlane_eq_integral_fourierPlane]
  refine integral_congr_ae ?_
  filter_upwards [fourierPlane_initialVelocityTraceL_ae φ] with κ hφκ
  dsimp only [P, u, α]
  rw [integral_const_mul, integral_const_mul, hφκ, rpow_neg_half_two_pi, Complex.real_smul]

private lemma locallyIntegrable_snd_wavePlane (ψ : Lp ℂ 2 (volume : Measure WavePlane)) :
    LocallyIntegrable (fun Ξ : WaveSpacetime => ψ (WithLp.ofLp Ξ).2) volume := by
  have hprod : LocallyIntegrable (fun p : ℝ × WavePlane => (1 : ℂ) * ψ p.2)
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
    rw [locallyIntegrable_iff]
    intro K hK
    let K₁ : Set ℝ := Prod.fst '' K
    let K₂ : Set WavePlane := Prod.snd '' K
    have hK₁ : IsCompact K₁ := hK.image continuous_fst
    have hK₂ : IsCompact K₂ := hK.image continuous_snd
    have hsub : K ⊆ K₁ ×ˢ K₂ := fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    have h1 : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict K₁) :=
      integrableOn_const hK₁.measure_lt_top.ne
    have h2 : Integrable ψ (volume.restrict K₂) :=
      ((Lp.memLp ψ).locallyIntegrable (by norm_num)).integrableOn_isCompact hK₂
    have hrect : IntegrableOn (fun p : ℝ × WavePlane => (1 : ℂ) * ψ p.2) (K₁ ×ˢ K₂)
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact h1.mul_prod h2
    exact hrect.mono_set hsub
  have hmap : Measure.map (WithLp.homeomorphProd 2 ℝ WavePlane)
      (volume : Measure WaveSpacetime) =
      (volume : Measure ℝ).prod (volume : Measure WavePlane) := by
    rw [← Measure.volume_eq_prod]
    exact (WithLp.volume_preserving_ofLp ℝ WavePlane).map_eq
  have hcomp : LocallyIntegrable
      ((fun p : ℝ × WavePlane => (1 : ℂ) * ψ p.2) ∘ WithLp.homeomorphProd 2 ℝ WavePlane)
      (volume : Measure WaveSpacetime) := by
    rw [← locallyIntegrable_map_homeomorph (WithLp.homeomorphProd 2 ℝ WavePlane), hmap]
    exact hprod
  exact hcomp.congr (.of_forall fun Ξ => one_mul _)

/-- Closed-form angular-frequency Bochner–Fourier transform of the
$H^2(\mathbb{R} \times \mathbb{R}^2)$ functional gradient $\nabla L_{\mathrm{PDE}}(f)$ for
arbitrary wave speed `c : ℝ`, initial displacement `h : Lp ℝ 2 (volume : Measure WavePlane)`, and
`f : SobolevH2Spacetime`. -/
theorem fourierH2_gradient_wavePDELoss_ae (c : ℝ)
    (h : Lp ℝ 2 (volume : Measure WavePlane)) (f : SobolevH2Spacetime) :
    ∀ᵐ Ξ ∂(volume : Measure WaveSpacetime),
      let τ := (WithLp.ofLp Ξ).1
      let κ := (WithLp.ofLp Ξ).2
      let ξ := κ 0
      let ζ := κ 1
      let ω := waveFreqSymbol c τ ξ ζ
      fourierH2 (gradient (wavePDELoss c h) f) Ξ =
        (((ω ^ 2 : ℝ) : ℂ) * fourierH2 f Ξ +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ τ' : ℝ, fourierH2 f (WithLp.toLp 2 (τ', κ))) -
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierPlane h κ +
          ((τ / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 f (WithLp.toLp 2 (τ', κ)))) /
        ((1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 : ℝ) : ℂ) := by
  let g := gradient (wavePDELoss c h) f
  let N : WaveSpacetime → ℂ := fun Ξ =>
    gradWaveNum₁ c f Ξ + gradWaveNum₂ h f Ξ + gradWaveNum₃ f Ξ
  let D : WaveSpacetime → ℂ := fun Ξ =>
    ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * fourierH2 g Ξ - N Ξ
  have hfor_all_phi (φ : SobolevH2Spacetime) :
      Integrable (fun Ξ : WaveSpacetime => starRingEnd ℂ (D Ξ) * fourierH2 φ Ξ) volume ∧
      (∫ Ξ : WaveSpacetime, starRingEnd ℂ (D Ξ) * fourierH2 φ Ξ) = 0 := by
    have hIg := integrable_weight_mul_inner_fourierH2 g φ
    obtain ⟨hI1, hEq1⟩ := waveOperatorL_inner_eq_integral_fourier c f φ
    obtain ⟨hI2, hEq2⟩ := initialPosition_inner_eq_integral_fourier h f φ
    obtain ⟨hI3, hEq3⟩ := initialVelocity_inner_eq_integral_fourier f φ
    have hD_eq : (fun Ξ : WaveSpacetime => starRingEnd ℂ (D Ξ) * fourierH2 φ Ξ) =
        fun Ξ : WaveSpacetime =>
          ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 g Ξ, fourierH2 φ Ξ⟫_ℂ -
            ((starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ +
              starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ) +
              starRingEnd ℂ (gradWaveNum₃ f Ξ) * fourierH2 φ Ξ) := by
      ext Ξ
      dsimp only [D, N]
      rw [RCLike.inner_apply]
      simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]
      ring
    have hI12 : Integrable (fun Ξ : WaveSpacetime =>
        starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ +
          starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ) volume :=
      hI1.add hI2
    have hIN : Integrable (fun Ξ : WaveSpacetime =>
        (starRingEnd ℂ (gradWaveNum₁ c f Ξ) * fourierH2 φ Ξ +
          starRingEnd ℂ (gradWaveNum₂ h f Ξ) * fourierH2 φ Ξ) +
          starRingEnd ℂ (gradWaveNum₃ f Ξ) * fourierH2 φ Ξ) volume :=
      hI12.add hI3
    refine ⟨hD_eq ▸ hIg.sub hIN, ?_⟩
    rw [hD_eq, integral_sub hIg hIN, integral_add hI12 hI3, integral_add hI1 hI2,
      integral_weight_mul_inner_fourierH2 g φ, hEq1, hEq2, hEq3,
      inner_gradient_wavePDELoss c h f φ]
    push_cast
    ring
  have hD_loc : LocallyIntegrable (fun Ξ : WaveSpacetime => starRingEnd ℂ (D Ξ)) volume := by
    have hloc_g : LocallyIntegrable
        (fun Ξ : WaveSpacetime => ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * fourierH2 g Ξ) volume :=
      ((Lp.memLp (fourierH2 g)).locallyIntegrable (by norm_num)).continuous_mul (by fun_prop)
    have hloc_1 : LocallyIntegrable (gradWaveNum₁ c f) volume := by
      have hcont : Continuous (fun Ξ : WaveSpacetime =>
          (((waveFreqSymbol c (WithLp.ofLp Ξ).1 ((WithLp.ofLp Ξ).2 0)
            ((WithLp.ofLp Ξ).2 1)) ^ 2 : ℝ) : ℂ)) := by
        simp only [waveFreqSymbol_apply]
        have hτ : Continuous (fun Ξ : WaveSpacetime => (WithLp.ofLp Ξ).1) :=
          continuous_fst.comp (WithLp.homeomorphProd 2 ℝ WavePlane).continuous
        have hξ : Continuous (fun Ξ : WaveSpacetime => (WithLp.ofLp Ξ).2 0) :=
          (PiLp.continuous_apply 2 _ 0).comp
            (continuous_snd.comp (WithLp.homeomorphProd 2 ℝ WavePlane).continuous)
        have hζ : Continuous (fun Ξ : WaveSpacetime => (WithLp.ofLp Ξ).2 1) :=
          (PiLp.continuous_apply 2 _ 1).comp
            (continuous_snd.comp (WithLp.homeomorphProd 2 ℝ WavePlane).continuous)
        fun_prop
      exact ((Lp.memLp (fourierH2 f)).locallyIntegrable (by norm_num)).continuous_mul hcont
    have hloc_2 : LocallyIntegrable (gradWaveNum₂ h f) volume :=
      ((locallyIntegrable_snd_wavePlane
        (fourierPlane (initialPositionTraceL f - h))).continuous_mul continuous_const).congr
        (gradWaveNum₂_ae_eq h f).symm
    have hloc_3 : LocallyIntegrable (gradWaveNum₃ f) volume := by
      have hcont3 : Continuous (fun Ξ : WaveSpacetime =>
          -Complex.I * ((WithLp.ofLp Ξ).1 : ℂ) *
            ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
        have hτ : Continuous (fun Ξ : WaveSpacetime => (WithLp.ofLp Ξ).1) :=
          continuous_fst.comp (WithLp.homeomorphProd 2 ℝ WavePlane).continuous
        fun_prop
      exact ((locallyIntegrable_snd_wavePlane
        (fourierPlane (initialVelocityTraceL f))).continuous_mul hcont3).congr
        (gradWaveNum₃_ae_eq f).symm
    have hD_raw : LocallyIntegrable D volume := hloc_g.sub ((hloc_1.add hloc_2).add hloc_3)
    exact locallyIntegrableOn_univ.mp
      (Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp
        (locallyIntegrableOn_univ.mpr hD_raw))
  have hD_ae : ∀ᵐ Ξ ∂(volume : Measure WaveSpacetime), starRingEnd ℂ (D Ξ) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hD_loc fun φ_test hφ_diff hφ_cs => ?_
    let ψ : 𝓢(WaveSpacetime, ℂ) := (hφ_cs.toSchwartzMap hφ_diff).postcompCLM Complex.ofRealCLM
    obtain ⟨φ₁, φ₂, hcomb⟩ := exists_fourierH2_add_I_smul_eq_schwartz ψ
    have hΦ_ae : (fun Ξ : WaveSpacetime => fourierH2 φ₁ Ξ + Complex.I * fourierH2 φ₂ Ξ) =ᵐ[volume]
        fun Ξ : WaveSpacetime => (φ_test Ξ : ℂ) := by
      filter_upwards [Lp.coeFn_add (fourierH2 φ₁) (Complex.I • fourierH2 φ₂),
        Lp.coeFn_smul Complex.I (fourierH2 φ₂),
        ψ.coeFn_toLp 2 volume] with Ξ ha hs hψ
      have hcombΞ := congrFun
        (congrArg (fun q : Lp ℂ 2 (volume : Measure WaveSpacetime) => (q : WaveSpacetime → ℂ))
          hcomb) Ξ
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul] at hcombΞ
      rw [hcombΞ, hψ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        HasCompactSupport.toSchwartzMap_toFun]
    obtain ⟨h1_int, h1_zero⟩ := hfor_all_phi φ₁
    obtain ⟨h2_int, h2_zero⟩ := hfor_all_phi φ₂
    have hcomb_int :
        (∫ Ξ : WaveSpacetime, φ_test Ξ • starRingEnd ℂ (D Ξ)) =
          ∫ Ξ : WaveSpacetime,
            (starRingEnd ℂ (D Ξ) * fourierH2 φ₁ Ξ +
              Complex.I * (starRingEnd ℂ (D Ξ) * fourierH2 φ₂ Ξ)) := by
      refine integral_congr_ae (hΦ_ae.mono fun Ξ hΞ => ?_)
      simp only [Complex.real_smul, ← hΞ]
      ring
    rw [hcomb_int, integral_add h1_int (h2_int.const_mul Complex.I), integral_const_mul,
      h1_zero, h2_zero, mul_zero, add_zero]
  filter_upwards [hD_ae] with Ξ hΞ
  dsimp only
  let τ := (WithLp.ofLp Ξ).1
  let κ := (WithLp.ofLp Ξ).2
  let ξ := κ 0
  let ζ := κ 1
  let ω := waveFreqSymbol c τ ξ ζ
  change fourierH2 g Ξ =
    (((ω ^ 2 : ℝ) : ℂ) * fourierH2 f Ξ +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ τ' : ℝ, fourierH2 f (WithLp.toLp 2 (τ', κ))) -
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierPlane h κ +
      ((τ / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 f (WithLp.toLp 2 (τ', κ)))) /
    ((1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 : ℝ) : ℂ)
  have hD0 : D Ξ = 0 := by simpa using congrArg (starRingEnd ℂ) hΞ
  have hnorm_eq : ‖Ξ‖ ^ 2 = τ ^ 2 + ξ ^ 2 + ζ ^ 2 := norm_waveSpacetime_sq Ξ
  have hnorm4_eq : ‖Ξ‖ ^ 4 = (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 := by
    have h4 : ‖Ξ‖ ^ 4 = (‖Ξ‖ ^ 2) ^ 2 := by ring
    rw [h4, hnorm_eq]
  have hdenom_pos : 0 < 1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 := by
    positivity
  have hdenom_c : ((1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mod_cast hdenom_pos.ne'
  have heq : ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * fourierH2 g Ξ = N Ξ := sub_eq_zero.mp hD0
  rw [hnorm_eq, hnorm4_eq] at heq
  rw [eq_div_iff hdenom_c, mul_comm (fourierH2 g Ξ), heq]
  dsimp only [N, gradWaveNum₁, gradWaveNum₂, gradWaveNum₃, τ, κ, ξ, ζ, ω]
  ring

/-! ### Smooth Gaussian non-vacuity witness in `SobolevH2Spacetime` -/

private def gaussianSpacetimeSchwartz : 𝓢(WaveSpacetime, ℝ) :=
  (SchwartzMap.gaussian (V := WaveSpacetime) (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM
    Complex.reCLM

private lemma gaussianSpacetimeSchwartz_apply (x : WaveSpacetime) :
    gaussianSpacetimeSchwartz x = Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussianSpacetimeSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  have heq : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

/-- Smooth Gaussian witness $x \mapsto \exp(-\|x\|^2 / 2)$ in `SobolevH2Spacetime`. -/
def gaussianSpacetimeH2 : SobolevH2Spacetime :=
  realSchwartzToH2 gaussianSpacetimeSchwartz

/-- Almost everywhere on `WaveSpacetime`, `gaussianSpacetimeH2.valueLp` equals
`x ↦ Real.exp (-‖x‖² / 2)`. -/
theorem valueLp_gaussianSpacetimeH2_ae :
    (⇑gaussianSpacetimeH2.valueLp : WaveSpacetime → ℝ) =ᵐ[volume]
      fun x : WaveSpacetime => Real.exp (-‖x‖ ^ 2 / 2) := by
  unfold gaussianSpacetimeH2
  filter_upwards [valueLp_realSchwartzToH2_ae gaussianSpacetimeSchwartz] with x hx
  rw [hx, gaussianSpacetimeSchwartz_apply]

/-- The angular-frequency Bochner–Fourier transform fixes the unit-variance spacetime Gaussian:
`fourierH2 gaussianSpacetimeH2 Ξ = exp(-‖Ξ‖² / 2)` almost everywhere on `WaveSpacetime`. -/
theorem fourierH2_gaussianSpacetimeH2_ae :
    (⇑(fourierH2 gaussianSpacetimeH2) : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ : WaveSpacetime => (Real.exp (-‖Ξ‖ ^ 2 / 2) : ℂ) := by
  unfold gaussianSpacetimeH2
  filter_upwards [fourierH2_realSchwartzToH2_ae gaussianSpacetimeSchwartz] with Ξ hΞ
  rw [hΞ]
  have hfun : (fun x : WaveSpacetime => (gaussianSpacetimeSchwartz x : ℂ)) =
      fun x : WaveSpacetime => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [gaussianSpacetimeSchwartz_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hfun, MeasureTheory.bochnerFourier_eq_smul_fourier,
    fourier_gaussian_innerProductSpace (by norm_num : 0 < (1 / 2 : ℂ).re), finrank_waveSpacetime]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  have hpref :
      (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((3 : ℕ) / 2 : ℂ)) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    have hexp : ((3 : ℕ) / 2 : ℂ) = (((3 : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hdiv, hexp, ← Complex.ofReal_cpow h2pi_pos.le]
  have hexp_arg :
      -(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • Ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ) =
        ((-‖Ξ‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
    push_cast
    field_simp [hpi_ne]
  rw [hpref, hexp_arg, ← Complex.ofReal_exp, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos,
    show -((3 : ℕ) : ℝ) / 2 + (3 : ℝ) / 2 = 0 by norm_num,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The smooth Gaussian witness `gaussianSpacetimeH2` is nonzero in `SobolevH2Spacetime`. -/
theorem gaussianSpacetimeH2_ne_zero : gaussianSpacetimeH2 ≠ 0 := by
  intro hzero
  have hf0 : (⇑(fourierH2 gaussianSpacetimeH2) : WaveSpacetime → ℂ) =ᵐ[volume] 0 := by
    rw [hzero, map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure WaveSpacetime)
  have hae : (fun Ξ : WaveSpacetime => (Real.exp (-‖Ξ‖ ^ 2 / 2) : ℂ)) =ᵐ[volume]
      (0 : WaveSpacetime → ℂ) :=
    fourierH2_gaussianSpacetimeH2_ae.symm.trans hf0
  obtain ⟨Ξ, hΞ⟩ := hae.exists
  dsimp only [Pi.zero_apply] at hΞ
  exact (Real.exp_pos (-‖Ξ‖ ^ 2 / 2)).ne' (Complex.ofReal_eq_zero.mp hΞ)

/-- Explicit closed-form evaluation of `fourierH2 (gradient (wavePDELoss 1 0) gaussianSpacetimeH2)`
derived from `fourierH2_gradient_wavePDELoss_ae`. -/
theorem fourierH2_gradient_wavePDELoss_gaussianSpacetimeH2_ae :
    ∀ᵐ Ξ ∂(volume : Measure WaveSpacetime),
      let τ := (WithLp.ofLp Ξ).1
      let κ := (WithLp.ofLp Ξ).2
      let ξ := κ 0
      let ζ := κ 1
      let ω := waveFreqSymbol 1 τ ξ ζ
      fourierH2 (gradient (wavePDELoss 1 0) gaussianSpacetimeH2) Ξ =
        ((((ω ^ 2 * Real.exp (-‖Ξ‖ ^ 2 / 2) +
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2)) /
          (1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2)) : ℝ) : ℂ) := by
  have hslice_ae : ∀ᵐ κ ∂(volume : Measure WavePlane),
      (fun τ' : ℝ => fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ))) =ᵐ[volume]
        fun τ' : ℝ => (Real.exp (-‖WithLp.toLp 2 (τ', κ)‖ ^ 2 / 2) : ℂ) := by
    have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure WavePlane)),
        fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 p) =
          (Real.exp (-‖WithLp.toLp 2 p‖ ^ 2 / 2) : ℂ) :=
      (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving.ae_eq_comp
        fourierH2_gaussianSpacetimeH2_ae
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap.quasiMeasurePreserving).ae hprod)
  have hzero_plane : (⇑(fourierPlane (0 : Lp ℝ 2 (volume : Measure WavePlane))) :
      WavePlane → ℂ) =ᵐ[volume] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure WavePlane)
  filter_upwards [fourierH2_gradient_wavePDELoss_ae 1 0 gaussianSpacetimeH2,
    fourierH2_gaussianSpacetimeH2_ae,
    ae_spacetime_of_ae_wavePlane hslice_ae,
    ae_spacetime_of_ae_wavePlane hzero_plane] with Ξ hgrad hg hκ_slice hκ0
  dsimp only at hgrad ⊢
  let τ := (WithLp.ofLp Ξ).1
  let κ := (WithLp.ofLp Ξ).2
  let ξ := κ 0
  let ζ := κ 1
  let ω := waveFreqSymbol 1 τ ξ ζ
  change fourierH2 (gradient (wavePDELoss 1 0) gaussianSpacetimeH2) Ξ =
    ((((ω ^ 2 * Real.exp (-‖Ξ‖ ^ 2 / 2) +
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2)) /
      (1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2)) : ℝ) : ℂ)
  have hslice1 :
      (∫ τ' : ℝ, fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ))) =
        ((Real.sqrt (2 * Real.pi) * Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2) : ℝ) : ℂ) := by
    have hsplit (τ' : ℝ) :
        (Real.exp (-‖WithLp.toLp 2 (τ', κ)‖ ^ 2 / 2) : ℂ) =
          ((Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2) : ℝ) : ℂ) *
            (Real.exp (-(1 / 2 : ℝ) * τ' ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, norm_toLp_waveSpacetime_sq]
      congr 2
      ring
    rw [integral_congr_ae (hκ_slice.trans (.of_forall hsplit)),
      integral_const_mul, integral_complex_ofReal, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    push_cast
    ring
  have hslice2 :
      (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ))) = 0 := by
    have hcongr :
        (fun τ' : ℝ => (τ' : ℂ) * fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ))) =ᵐ[volume]
          fun τ' : ℝ => ((τ' * Real.exp (-‖WithLp.toLp 2 (τ', κ)‖ ^ 2 / 2) : ℝ) : ℂ) := by
      filter_upwards [hκ_slice] with τ' hτ'
      rw [hτ', Complex.ofReal_mul]
    rw [integral_congr_ae hcongr, integral_complex_ofReal]
    let oddFun : ℝ → ℝ := fun τ' => τ' * Real.exp (-‖WithLp.toLp 2 (τ', κ)‖ ^ 2 / 2)
    have hodd (τ' : ℝ) : oddFun (-τ') = -oddFun τ' := by
      dsimp only [oddFun]
      rw [norm_toLp_waveSpacetime_sq, norm_toLp_waveSpacetime_sq, neg_sq]
      ring
    have hneg_int : ∫ τ' : ℝ, oddFun τ' = -∫ τ' : ℝ, oddFun τ' := by
      calc ∫ τ' : ℝ, oddFun τ'
          = ∫ τ' : ℝ, oddFun (-τ') := (integral_neg_eq_self oddFun volume).symm
        _ = ∫ τ' : ℝ, -oddFun τ' := by simp_rw [hodd]
        _ = -∫ τ' : ℝ, oddFun τ' := integral_neg oddFun
    have hzero_real : ∫ τ' : ℝ, oddFun τ' = 0 := by linarith
    exact Complex.ofReal_eq_zero.mpr hzero_real
  have hgrad' :
      fourierH2 (gradient (wavePDELoss 1 0) gaussianSpacetimeH2) Ξ =
        (((ω ^ 2 : ℝ) : ℂ) * fourierH2 gaussianSpacetimeH2 Ξ +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ τ' : ℝ, fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ))) -
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierPlane 0 κ +
          ((τ / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ τ' : ℝ, (τ' : ℂ) * fourierH2 gaussianSpacetimeH2 (WithLp.toLp 2 (τ', κ)))) /
        ((1 + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) + (τ ^ 2 + ξ ^ 2 + ζ ^ 2) ^ 2 : ℝ) : ℂ) := hgrad
  have hκ0' : fourierPlane (0 : Lp ℝ 2 (volume : Measure WavePlane)) κ = 0 := by
    simpa only [Pi.zero_apply] using hκ0
  rw [hgrad', hg, hslice1, hslice2, hκ0', ← inv_sqrt_two_pi_sq]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [Complex.ofReal_div]
  push_cast
  congr 1
  field_simp [hsqrt_ne]
  ring

/-- Non-vacuity witness: the Hilbert functional gradient
`gradient (wavePDELoss 1 0) gaussianSpacetimeH2` is nonzero in `SobolevH2Spacetime`. -/
theorem gradient_wavePDELoss_gaussianSpacetimeH2_ne_zero :
    gradient (wavePDELoss 1 0) gaussianSpacetimeH2 ≠ 0 := by
  intro hzero
  have hf0 : (⇑(fourierH2 (gradient (wavePDELoss 1 0) gaussianSpacetimeH2)) :
      WaveSpacetime → ℂ) =ᵐ[volume] 0 := by
    rw [hzero, map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure WaveSpacetime)
  have hfalse : ∀ᵐ _ : WaveSpacetime ∂(volume : Measure WaveSpacetime), False := by
    filter_upwards [hf0, fourierH2_gradient_wavePDELoss_gaussianSpacetimeH2_ae] with Ξ h0 hgrad
    dsimp only [Pi.zero_apply] at h0 hgrad
    rw [h0] at hgrad
    have hpos :
        0 < ((waveFreqSymbol 1 (WithLp.ofLp Ξ).1 ((WithLp.ofLp Ξ).2 0)
            ((WithLp.ofLp Ξ).2 1)) ^ 2 * Real.exp (-‖Ξ‖ ^ 2 / 2) +
            (1 / Real.sqrt (2 * Real.pi)) *
              Real.exp (-(((WithLp.ofLp Ξ).2 0) ^ 2 + ((WithLp.ofLp Ξ).2 1) ^ 2) / 2)) /
          (1 + ((WithLp.ofLp Ξ).1 ^ 2 + ((WithLp.ofLp Ξ).2 0) ^ 2 +
            ((WithLp.ofLp Ξ).2 1) ^ 2) +
            ((WithLp.ofLp Ξ).1 ^ 2 + ((WithLp.ofLp Ξ).2 0) ^ 2 +
              ((WithLp.ofLp Ξ).2 1) ^ 2) ^ 2) :=
      div_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (by positivity)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hgrad.symm)
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

end Papers.arxiv_2606_16926
