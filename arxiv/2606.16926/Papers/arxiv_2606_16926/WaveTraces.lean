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

public import Papers.arxiv_2606_16926.SobolevSpacetime
public import TauCeti.Analysis.Sobolev.Trace.Hyperplane

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Wave Operator, Hyperplane Initial Traces, and Fourier Slice Theorems

This module formalizes the continuous linear weak wave operator, hyperplane initial position and
initial velocity trace operators, the $L^2$ physics-informed PDE residual loss functional, and the
spatial angular-frequency Fourier slice theorems on $H^2(\mathbb{R} \times \mathbb{R}^2)$ under
standard Lean axioms, following Section 4.2 and Appendix A.1.3 of `arXiv:2606.16926v1`.

## Main declarations

* `Papers.arxiv_2606_16926.timeSecondDerivL`, `Papers.arxiv_2606_16926.spatialLaplacianL`,
  `Papers.arxiv_2606_16926.waveOperatorL`: continuous linear weak differential operators
  $\partial_t^2$, $\Delta_{x,y} = \partial_x^2 + \partial_y^2$, and
  $\partial_t^2 - c^2 \Delta_{x,y}$ from `SobolevH2Spacetime` to
  $L^2(\mathbb{R} \times \mathbb{R}^2)$, together with classical agreement on smooth compactly
  supported test functions and the Fourier symbol identity `bochnerFourier_waveOperatorL_ae`.
* `Papers.arxiv_2606_16926.initialPositionTraceL`,
  `Papers.arxiv_2606_16926.initialVelocityTraceL`: continuous linear hyperplane trace operators
  $f \mapsto f(0, \cdot)$ and $f \mapsto \partial_t f(0, \cdot)$ into $L^2(\mathbb{R}^2)$, with
  classical restriction and time-derivative agreement on test functions.
* `Papers.arxiv_2606_16926.wavePDELoss`, `Papers.arxiv_2606_16926.wavePDELoss_nonneg`,
  `Papers.arxiv_2606_16926.wavePDELoss_eq_zero_iff`: the $L^2$ residual loss functional
  $L_{\mathrm{PDE}}(f)$ and its exact zero-loss characterization of weak solutions to the Cauchy
  problem.
* `Papers.arxiv_2606_16926.fourierPlane`,
  `Papers.arxiv_2606_16926.ae_integrable_fourierH2_slice`,
  `Papers.arxiv_2606_16926.ae_integrable_mul_fourierH2_slice`,
  `Papers.arxiv_2606_16926.fourierPlane_initialPositionTraceL_ae`,
  `Papers.arxiv_2606_16926.fourierPlane_initialVelocityTraceL_ae`: spatial angular-frequency
  Fourier transform on $L^2(\mathbb{R}^2)$ and the Fourier slice formulas for initial position and
  initial velocity traces.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 4.2 (`main.tex:462–485`):
    `timeSecondDerivL`, `spatialLaplacianL`, `waveOperatorL`, `initialPositionTraceL`,
    `initialVelocityTraceL`, `wavePDELoss`, `wavePDELoss_nonneg`, `wavePDELoss_eq_zero_iff`.
  * Appendix A.1.3 (`main.tex:873–894`): `bochnerFourier_waveOperatorL_ae`,
    `ae_integrable_fourierH2_slice`, `ae_integrable_mul_fourierH2_slice`,
    `fourierPlane_initialPositionTraceL_ae`, `fourierPlane_initialVelocityTraceL_ae`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal FourierTransform Gradient
  InnerProductSpace LineDeriv SchwartzMap Topology

namespace Papers.arxiv_2606_16926

/-! ### Wave operator, hyperplane initial traces, and $L_{\mathrm{PDE}}$ loss -/

/-- Continuous linear weak second time-derivative operator
$\partial_t^2 : H^2(\mathbb{R} \times \mathbb{R}^2) \to L^2(\mathbb{R} \times \mathbb{R}^2)$. -/
def timeSecondDerivL :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  SobolevH2Spacetime.secondPartialCLM 0 0

/-- Definitional unfolding of `timeSecondDerivL`. -/
theorem timeSecondDerivL_def :
    timeSecondDerivL = SobolevH2Spacetime.secondPartialCLM 0 0 := by
  unfold timeSecondDerivL
  rfl

/-- Evaluation of `timeSecondDerivL` on `f : SobolevH2Spacetime`. -/
@[simp, grind =]
theorem timeSecondDerivL_apply (f : SobolevH2Spacetime) :
    timeSecondDerivL f = f.secondPartialLp 0 0 := by
  unfold timeSecondDerivL
  exact SobolevH2Spacetime.secondPartialCLM_apply 0 0 f

/-- Continuous linear weak spatial Laplacian operator
$\Delta_{x,y} = \partial_x^2 + \partial_y^2 :
H^2(\mathbb{R} \times \mathbb{R}^2) \to L^2(\mathbb{R} \times \mathbb{R}^2)$. -/
def spatialLaplacianL :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  SobolevH2Spacetime.secondPartialCLM 1 1 + SobolevH2Spacetime.secondPartialCLM 2 2

/-- Definitional unfolding of `spatialLaplacianL`. -/
theorem spatialLaplacianL_def :
    spatialLaplacianL =
      SobolevH2Spacetime.secondPartialCLM 1 1 + SobolevH2Spacetime.secondPartialCLM 2 2 := by
  unfold spatialLaplacianL
  rfl

/-- Evaluation of `spatialLaplacianL` on `f : SobolevH2Spacetime`. -/
@[simp, grind =]
theorem spatialLaplacianL_apply (f : SobolevH2Spacetime) :
    spatialLaplacianL f = f.secondPartialLp 1 1 + f.secondPartialLp 2 2 := by
  unfold spatialLaplacianL
  simp only [add_apply, SobolevH2Spacetime.secondPartialCLM_apply]

/-- Continuous linear wave operator
$\partial_t^2 - c^2 \Delta_{x,y} :
H^2(\mathbb{R} \times \mathbb{R}^2) \to L^2(\mathbb{R} \times \mathbb{R}^2)$. -/
def waveOperatorL (c : ℝ) :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  timeSecondDerivL - (c ^ 2) • spatialLaplacianL

/-- Definitional unfolding of `waveOperatorL`. -/
theorem waveOperatorL_def (c : ℝ) :
    waveOperatorL c = timeSecondDerivL - (c ^ 2) • spatialLaplacianL := by
  unfold waveOperatorL
  rfl

/-- Evaluation of `waveOperatorL c` on `f : SobolevH2Spacetime`. -/
@[simp, grind =]
theorem waveOperatorL_apply (c : ℝ) (f : SobolevH2Spacetime) :
    waveOperatorL c f = timeSecondDerivL f - (c ^ 2) • spatialLaplacianL f := by
  unfold waveOperatorL
  rfl

/-- Continuous linear initial-position hyperplane trace operator
$f \mapsto f(0, \cdot) : H^2(\mathbb{R} \times \mathbb{R}^2) \to L^2(\mathbb{R}^2)$. -/
def initialPositionTraceL :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WavePlane) :=
  (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0).comp
    SobolevH2Spacetime.firstOrderCLM

/-- Definitional unfolding of `initialPositionTraceL`. -/
theorem initialPositionTraceL_def :
    initialPositionTraceL =
      (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0).comp
        SobolevH2Spacetime.firstOrderCLM := by
  unfold initialPositionTraceL
  rfl

/-- Evaluation of `initialPositionTraceL` on `f : SobolevH2Spacetime`. -/
@[simp, grind =]
theorem initialPositionTraceL_apply (f : SobolevH2Spacetime) :
    initialPositionTraceL f =
      TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
        f.firstOrder := by
  unfold initialPositionTraceL
  rw [ContinuousLinearMap.comp_apply, SobolevH2Spacetime.firstOrderCLM_apply]

/-- Continuous linear initial-velocity hyperplane trace operator
$f \mapsto \partial_t f(0, \cdot) : H^2(\mathbb{R} \times \mathbb{R}^2) \to L^2(\mathbb{R}^2)$. -/
def initialVelocityTraceL :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WavePlane) :=
  (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0).comp
    (SobolevH2Spacetime.dirDerivW1pCLM (spacetimeBasisVec 0))

/-- Definitional unfolding of `initialVelocityTraceL`. -/
theorem initialVelocityTraceL_def :
    initialVelocityTraceL =
      (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0).comp
        (SobolevH2Spacetime.dirDerivW1pCLM (spacetimeBasisVec 0)) := by
  unfold initialVelocityTraceL
  rfl

/-- Evaluation of `initialVelocityTraceL` on `f : SobolevH2Spacetime`. -/
@[simp, grind =]
theorem initialVelocityTraceL_apply (f : SobolevH2Spacetime) :
    initialVelocityTraceL f =
      TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
        (SobolevH2Spacetime.dirDerivW1pCLM (spacetimeBasisVec 0) f) := by
  unfold initialVelocityTraceL
  rfl

/-- On any smooth compactly supported test function `φ`, `timeSecondDerivL` agrees almost
everywhere with the classical iterated directional derivative along `(1, 0)`. -/
theorem timeSecondDerivL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    (⇑(timeSecondDerivL (SobolevH2Spacetime.ofTestFunction φ)) : WaveSpacetime → ℝ) =ᵐ[volume]
      fun p => lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 0))
        p (spacetimeBasisVec 0) := by
  rw [timeSecondDerivL_apply]
  exact SobolevH2Spacetime.secondPartial_ofTestFunction_ae 0 0 φ

/-- On any smooth compactly supported test function `φ`, `spatialLaplacianL` agrees almost
everywhere with the classical spatial Laplacian $\partial_x^2 \varphi + \partial_y^2 \varphi$. -/
theorem spatialLaplacianL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    (⇑(spatialLaplacianL (SobolevH2Spacetime.ofTestFunction φ)) : WaveSpacetime → ℝ) =ᵐ[volume]
      fun p =>
        lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 1))
          p (spacetimeBasisVec 1) +
        lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 2))
          p (spacetimeBasisVec 2) := by
  let u := SobolevH2Spacetime.ofTestFunction φ
  rw [spatialLaplacianL_apply]
  filter_upwards [Lp.coeFn_add (u.secondPartialLp 1 1) (u.secondPartialLp 2 2),
    SobolevH2Spacetime.secondPartial_ofTestFunction_ae 1 1 φ,
    SobolevH2Spacetime.secondPartial_ofTestFunction_ae 2 2 φ] with p hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

/-- On any smooth compactly supported test function `φ`, `waveOperatorL c` agrees almost
everywhere with the classical wave operator $\partial_t^2 \varphi - c^2 \Delta_{x,y} \varphi$. -/
theorem waveOperatorL_ofTestFunction_ae (c : ℝ) (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    (⇑(waveOperatorL c (SobolevH2Spacetime.ofTestFunction φ)) : WaveSpacetime → ℝ) =ᵐ[volume]
      fun p =>
        lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 0))
          p (spacetimeBasisVec 0) -
        c ^ 2 *
          (lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 1))
            p (spacetimeBasisVec 1) +
          lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec 2))
            p (spacetimeBasisVec 2)) := by
  let u := SobolevH2Spacetime.ofTestFunction φ
  filter_upwards [Lp.coeFn_sub (timeSecondDerivL u) ((c ^ 2) • spatialLaplacianL u),
    Lp.coeFn_smul (c ^ 2) (spatialLaplacianL u),
    timeSecondDerivL_ofTestFunction_ae φ,
    spatialLaplacianL_ofTestFunction_ae φ] with p hsub hsmul ht hs
  rw [waveOperatorL_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, ht, hs]

/-- On any smooth compactly supported test function `φ`, `initialPositionTraceL` agrees almost
everywhere on $\mathbb{R}^2$ with classical restriction $x \mapsto \varphi(0, x)$. -/
theorem initialPositionTraceL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    ∀ᵐ x ∂(volume : Measure WavePlane),
      initialPositionTraceL (SobolevH2Spacetime.ofTestFunction φ) x =
        φ (WithLp.toLp 2 (0, x)) := by
  rw [initialPositionTraceL_apply, SobolevH2Spacetime.firstOrder_ofTestFunction_eq φ]
  exact TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 φ

/-- On any smooth compactly supported test function `φ`, `initialVelocityTraceL` agrees almost
everywhere on $\mathbb{R}^2$ with the classical initial time derivative
$x \mapsto \partial_t \varphi(0, x)$. -/
theorem initialVelocityTraceL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    ∀ᵐ x ∂(volume : Measure WavePlane),
      initialVelocityTraceL (SobolevH2Spacetime.ofTestFunction φ) x =
        deriv (fun t : ℝ => φ (WithLp.toLp 2 (t, x))) 0 := by
  rw [initialVelocityTraceL_apply,
    SobolevH2Spacetime.dirDerivW1pCLM_ofTestFunction_eq (spacetimeBasisVec 0) φ]
  have hφ1 : ContDiff ℝ 1 (φ : WaveSpacetime → ℝ) := φ.contDiff.of_le (by simp)
  filter_upwards [TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top
    0 (TestFunction.lineDerivCLM ℝ (spacetimeBasisVec 0) φ)] with x hx
  rw [hx, TestFunction.lineDerivCLM_apply_of_le le_top,
    (hφ1.differentiable one_ne_zero _).lineDeriv_eq_fderiv]
  have hp : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 (t, x) : WaveSpacetime))
      (spacetimeBasisVec 0) 0 := by
    rw [spacetimeBasisVec_zero]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).symm.hasFDerivAt).comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  exact (((hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hp).deriv).symm

/-- Physics-informed $L^2$ residual loss functional for the Cauchy problem of the wave equation on
$H^2(\mathbb{R} \times \mathbb{R}^2)$ with wave speed `c : ℝ` and initial displacement
`h : Lp ℝ 2 (volume : Measure WavePlane)`. -/
def wavePDELoss (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) : ℝ :=
  (1 / 2) * ‖waveOperatorL c f‖ ^ 2 +
    (1 / 2) * ‖initialPositionTraceL f - h‖ ^ 2 +
    (1 / 2) * ‖initialVelocityTraceL f‖ ^ 2

/-- Definitional unfolding of `wavePDELoss`. -/
theorem wavePDELoss_def :
    wavePDELoss = fun c h f =>
      (1 / 2) * ‖waveOperatorL c f‖ ^ 2 +
        (1 / 2) * ‖initialPositionTraceL f - h‖ ^ 2 +
        (1 / 2) * ‖initialVelocityTraceL f‖ ^ 2 := by
  unfold wavePDELoss
  rfl

/-- Evaluation of `wavePDELoss c h f`. -/
@[simp, grind =]
theorem wavePDELoss_apply (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) :
    wavePDELoss c h f =
      (1 / 2) * ‖waveOperatorL c f‖ ^ 2 +
        (1 / 2) * ‖initialPositionTraceL f - h‖ ^ 2 +
        (1 / 2) * ‖initialVelocityTraceL f‖ ^ 2 := by
  unfold wavePDELoss
  rfl

/-- The wave PDE loss functional is everywhere non-negative. -/
theorem wavePDELoss_nonneg (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) :
    0 ≤ wavePDELoss c h f := by
  rw [wavePDELoss_apply]
  positivity

/-- Exact zero-loss characterization: `wavePDELoss c h f = 0` if and only if `f` satisfies the
weak wave equation $\partial_t^2 f = c^2 \Delta_{x,y} f$ together with initial conditions
$f(0, \cdot) = h$ and $\partial_t f(0, \cdot) = 0$. -/
theorem wavePDELoss_eq_zero_iff (c : ℝ) (h : Lp ℝ 2 (volume : Measure WavePlane))
    (f : SobolevH2Spacetime) :
    wavePDELoss c h f = 0 ↔
      timeSecondDerivL f = (c ^ 2) • spatialLaplacianL f ∧
        initialPositionTraceL f = h ∧
        initialVelocityTraceL f = 0 := by
  rw [wavePDELoss_apply]
  constructor
  · intro hzero
    have h1 : ‖waveOperatorL c f‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖waveOperatorL c f‖, sq_nonneg ‖initialPositionTraceL f - h‖,
        sq_nonneg ‖initialVelocityTraceL f‖]
    have h2 : ‖initialPositionTraceL f - h‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖waveOperatorL c f‖, sq_nonneg ‖initialPositionTraceL f - h‖,
        sq_nonneg ‖initialVelocityTraceL f‖]
    have h3 : ‖initialVelocityTraceL f‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖waveOperatorL c f‖, sq_nonneg ‖initialPositionTraceL f - h‖,
        sq_nonneg ‖initialVelocityTraceL f‖]
    have hw : waveOperatorL c f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    rw [waveOperatorL_apply, sub_eq_zero] at hw
    exact ⟨hw, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h3)⟩
  · rintro ⟨hw, hp, hv⟩
    have hw' : waveOperatorL c f = 0 := by
      rw [waveOperatorL_apply, hw, sub_self]
    rw [hw', hp, sub_self, hv]
    simp

@[irreducible]
private def realLpBochnerFun (u : Lp ℝ 2 (volume : Measure WaveSpacetime)) :
    Lp ℂ 2 (volume : Measure WaveSpacetime) :=
  MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
    (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) u)

private lemma realLpBochnerFun_apply (u : Lp ℝ 2 (volume : Measure WaveSpacetime)) :
    realLpBochnerFun u =
      MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
        (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) u) := by
  unfold realLpBochnerFun
  rfl

private lemma realLpBochnerFun_add (u v : Lp ℝ 2 (volume : Measure WaveSpacetime)) :
    realLpBochnerFun (u + v) = realLpBochnerFun u + realLpBochnerFun v := by
  rw [realLpBochnerFun_apply, realLpBochnerFun_apply, realLpBochnerFun_apply, map_add, map_add]

private lemma realLpBochnerFun_sub (u v : Lp ℝ 2 (volume : Measure WaveSpacetime)) :
    realLpBochnerFun (u - v) = realLpBochnerFun u - realLpBochnerFun v := by
  rw [realLpBochnerFun_apply, realLpBochnerFun_apply, realLpBochnerFun_apply, map_sub, map_sub]

private lemma realLpBochnerFun_smul (r : ℝ) (u : Lp ℝ 2 (volume : Measure WaveSpacetime)) :
    realLpBochnerFun (r • u) = (r : ℂ) • realLpBochnerFun u := by
  have hsmul_C :
      Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (r • u) =
        (r : ℂ) • Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) u := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (r • u),
      Lp.coeFn_smul r u,
      Lp.coeFn_smul (r : ℂ) (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) u),
      Complex.ofRealCLM.coeFn_compLpL u] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  rw [realLpBochnerFun_apply, realLpBochnerFun_apply, hsmul_C, map_smul]

/-- Angular-frequency Bochner–Fourier transform of `waveOperatorL c f` equals
`-(τ² - c² (ξ² + ζ²)) * fourierH2 f Ξ` almost everywhere on `WaveSpacetime`. -/
theorem bochnerFourier_waveOperatorL_ae (c : ℝ) (f : SobolevH2Spacetime) :
    (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
      (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime)
        (waveOperatorL c f))) : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ =>
        -((((WithLp.ofLp Ξ).1 ^ 2 -
          c ^ 2 * ((WithLp.ofLp Ξ).2 0 ^ 2 + (WithLp.ofLp Ξ).2 1 ^ 2) : ℝ) : ℂ)) *
          fourierH2 f Ξ := by
  rw [← realLpBochnerFun_apply, waveOperatorL_apply, timeSecondDerivL_apply,
    spatialLaplacianL_apply, realLpBochnerFun_sub, realLpBochnerFun_smul, realLpBochnerFun_add]
  let F0 := realLpBochnerFun (f.secondPartialLp 0 0)
  let F1 := realLpBochnerFun (f.secondPartialLp 1 1)
  let F2 := realLpBochnerFun (f.secondPartialLp 2 2)
  have h0_ae : (⇑F0 : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => -(((WithLp.ofLp Ξ).1 * (WithLp.ofLp Ξ).1 : ℝ) : ℂ) * fourierH2 f Ξ := by
    dsimp only [F0]
    rw [realLpBochnerFun_apply]
    filter_upwards [bochnerFourier_secondPartial_ae 0 0 f] with Ξ hΞ
    rw [hΞ, inner_spacetimeBasisVec_zero]
  have h1_ae : (⇑F1 : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => -(((WithLp.ofLp Ξ).2 0 * (WithLp.ofLp Ξ).2 0 : ℝ) : ℂ) * fourierH2 f Ξ := by
    dsimp only [F1]
    rw [realLpBochnerFun_apply]
    filter_upwards [bochnerFourier_secondPartial_ae 1 1 f] with Ξ hΞ
    rw [hΞ, inner_spacetimeBasisVec_one]
  have h2_ae : (⇑F2 : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => -(((WithLp.ofLp Ξ).2 1 * (WithLp.ofLp Ξ).2 1 : ℝ) : ℂ) * fourierH2 f Ξ := by
    dsimp only [F2]
    rw [realLpBochnerFun_apply]
    filter_upwards [bochnerFourier_secondPartial_ae 2 2 f] with Ξ hΞ
    rw [hΞ, inner_spacetimeBasisVec_two]
  filter_upwards [Lp.coeFn_sub F0 (((c ^ 2 : ℝ) : ℂ) • (F1 + F2)),
    Lp.coeFn_smul ((c ^ 2 : ℝ) : ℂ) (F1 + F2),
    Lp.coeFn_add F1 F2, h0_ae, h1_ae, h2_ae] with Ξ hsub hsmul hadd h0 h1 h2
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, h0, h1, h2]
  push_cast
  ring

/-- Explicit squared-norm bound `‖waveOperatorL c f‖² ≤ (1 + c⁴) * ‖f‖²` on
`SobolevH2Spacetime`. -/
theorem norm_waveOperatorL_sq_le (c : ℝ) (f : SobolevH2Spacetime) :
    ‖waveOperatorL c f‖ ^ 2 ≤ (1 + c ^ 4) * ‖f‖ ^ 2 := by
  let wc := Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (waveOperatorL c f)
  let W := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ wc
  have hnorm_wc : ‖waveOperatorL c f‖ ^ 2 = ‖W‖ ^ 2 := by
    have hW : ‖W‖ = ‖wc‖ := MeasureTheory.Lp.norm_bochnerPlancherelEquiv wc
    rw [hW, ← Lp.integral_norm_sq_eq_norm_sq (waveOperatorL c f),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) wc, L2.inner_def,
      ← integral_re (L2.integrable_inner wc wc)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (waveOperatorL c f)] with x hx
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (wc x), hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hW_int : ‖W‖ ^ 2 = ∫ Ξ : WaveSpacetime, ‖W Ξ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) W, L2.inner_def,
      ← integral_re (L2.integrable_inner W W)]
    exact integral_congr_ae (.of_forall fun Ξ => inner_self_eq_norm_sq (𝕜 := ℂ) (W Ξ))
  rw [hnorm_wc, hW_int, ← integral_weight_mul_norm_fourierH2_sq_eq f, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp W).norm.integrable_sq)
    ((integrable_weight_mul_norm_fourierH2_sq f).const_mul (1 + c ^ 4)) ?_
  filter_upwards [bochnerFourier_waveOperatorL_ae c f] with Ξ hΞ
  dsimp only [W, wc] at hΞ ⊢
  rw [hΞ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  set a := (WithLp.ofLp Ξ).1 ^ 2
  set b := (WithLp.ofLp Ξ).2 0 ^ 2 + (WithLp.ofLp Ξ).2 1 ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := by positivity
  have hnorm_sq : ‖Ξ‖ ^ 4 = (a + b) ^ 2 := by
    have h4 : ‖Ξ‖ ^ 4 = (‖Ξ‖ ^ 2) ^ 2 := by ring
    rw [h4, norm_waveSpacetime_sq]
    ring
  rw [hnorm_sq]
  have hdiff : (1 + c ^ 4) * (1 + ‖Ξ‖ ^ 2 + (a + b) ^ 2) - (a - c ^ 2 * b) ^ 2 =
      (1 + c ^ 4) * (1 + ‖Ξ‖ ^ 2) + c ^ 4 * a ^ 2 + b ^ 2 +
        2 * (1 + c ^ 2 + c ^ 4) * (a * b) := by ring
  have hnn : 0 ≤ (1 + c ^ 4) * (1 + ‖Ξ‖ ^ 2) + c ^ 4 * a ^ 2 + b ^ 2 +
      2 * (1 + c ^ 2 + c ^ 4) * (a * b) := by positivity
  linarith

/-! ### Spatial Fourier transform and Fourier slice trace theorems -/

/-- Unitary angular-frequency Bochner–Plancherel Fourier transform on the spatial plane
$L^2(\mathbb{R}^2) \to L^2(\mathbb{R}^2; \mathbb{C})$. -/
def fourierPlane :
    Lp ℝ 2 (volume : Measure WavePlane) →L[ℝ] Lp ℂ 2 (volume : Measure WavePlane) :=
  ((MeasureTheory.Lp.bochnerPlancherelEquiv WavePlane ℂ).toLinearIsometry.toContinuousLinearMap
    |>.restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane))

/-- Definitional characterization of `fourierPlane` on `g : Lp ℝ 2 (volume : Measure WavePlane)`. -/
theorem fourierPlane_def (g : Lp ℝ 2 (volume : Measure WavePlane)) :
    fourierPlane g =
      MeasureTheory.Lp.bochnerPlancherelEquiv WavePlane ℂ
        (Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane) g) := by
  unfold fourierPlane
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

/-- `fourierPlane` preserves the $L^2(\mathbb{R}^2)$ norm. -/
theorem norm_fourierPlane (g : Lp ℝ 2 (volume : Measure WavePlane)) :
    ‖fourierPlane g‖ = ‖g‖ := by
  let gc := Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane) g
  have hsq : ‖fourierPlane g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [fourierPlane_def, MeasureTheory.Lp.norm_bochnerPlancherelEquiv,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) gc, L2.inner_def,
      ← integral_re (L2.integrable_inner gc gc), ← Lp.integral_norm_sq_eq_norm_sq g]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL g] with x hx
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (gc x), hx, Complex.ofRealCLM_apply, Complex.norm_real]
  nlinarith [norm_nonneg (fourierPlane g), norm_nonneg g]

private lemma fourierH2_prod_integrable_and_meas (f : SobolevH2Spacetime) :
    Integrable (fun p : ℝ × WavePlane =>
      (1 + ‖WithLp.toLp 2 p‖ ^ 2 + ‖WithLp.toLp 2 p‖ ^ 4) *
        ‖fourierH2 f (WithLp.toLp 2 p)‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) ∧
    AEStronglyMeasurable (fun p : ℝ × WavePlane => fourierH2 f (WithLp.toLp 2 p))
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
  ⟨((WithLp.volume_preserving_toLp ℝ WavePlane).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding).mpr
    (integrable_weight_mul_norm_fourierH2_sq f),
   (Lp.aestronglyMeasurable (fourierH2 f)).comp_quasiMeasurePreserving
    (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving⟩

private lemma slice_integrable_and_norm_sq_le
    {F : ℝ → ℂ} (hmeas : AEStronglyMeasurable F volume)
    {w : ℝ → ℝ} (hw_pos : ∀ τ, 0 < w τ)
    (hw_cont : Continuous w)
    (hF_int : Integrable (fun τ : ℝ => w τ * ‖F τ‖ ^ 2) volume)
    (hw_inv_int : Integrable (fun τ : ℝ => (w τ)⁻¹) volume) :
    Integrable F volume ∧
      (∫ τ : ℝ, ‖F τ‖) ^ 2 ≤
        (∫ τ : ℝ, (w τ)⁻¹) * (∫ τ : ℝ, w τ * ‖F τ‖ ^ 2) ∧
      ‖∫ τ : ℝ, F τ‖ ^ 2 ≤
        (∫ τ : ℝ, (w τ)⁻¹) * (∫ τ : ℝ, w τ * ‖F τ‖ ^ 2) := by
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hw_nn : ∀ τ, 0 ≤ w τ := fun τ => (hw_pos τ).le
  have hw_inv_cont : Continuous (fun τ : ℝ => (w τ)⁻¹) :=
    hw_cont.inv₀ fun τ => (hw_pos τ).ne'
  have h1_mem : MemLp (fun τ : ℝ => Real.sqrt ((w τ)⁻¹)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp hw_inv_cont).aestronglyMeasurable).mpr ?_
    refine hw_inv_int.congr (.of_forall fun τ => ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr (hw_nn τ))]
  have h2_mem : MemLp (fun τ : ℝ => Real.sqrt (w τ) * ‖F τ‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (((Real.continuous_sqrt.comp hw_cont).aestronglyMeasurable).mul hmeas.norm)).mpr ?_
    refine hF_int.congr (.of_forall fun τ => ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (hw_nn τ)]
  have hprod_int : Integrable (fun τ : ℝ => ‖F τ‖) volume := by
    refine (h1_mem.integrable_mul h2_mem).congr (.of_forall fun τ => ?_)
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr (hw_nn τ)),
      inv_mul_cancel₀ (hw_pos τ).ne', Real.sqrt_one, one_mul]
  have hF : Integrable F volume := hprod_int.mono' hmeas (.of_forall fun _ => le_rfl)
  let g1 := h1_mem.toLp (fun τ : ℝ => Real.sqrt ((w τ)⁻¹))
  let g2 := h2_mem.toLp (fun τ : ℝ => Real.sqrt (w τ) * ‖F τ‖)
  have hinner : ⟪g1, g2⟫_ℝ = ∫ τ : ℝ, ‖F τ‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp, h2_mem.coeFn_toLp] with τ hτ1 hτ2
    dsimp only [g1, g2] at hτ1 hτ2 ⊢
    rw [hτ1, hτ2, RCLike.inner_apply, conj_trivial, mul_comm (Real.sqrt (w τ) * ‖F τ‖),
      ← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr (hw_nn τ)),
      inv_mul_cancel₀ (hw_pos τ).ne', Real.sqrt_one, one_mul]
  have hg1_sq : ‖g1‖ ^ 2 = ∫ τ : ℝ, (w τ)⁻¹ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq g1]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp] with τ hτ
    dsimp only [g1] at hτ ⊢
    rw [hτ, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr (hw_nn τ))]
  have hg2_sq : ‖g2‖ ^ 2 = ∫ τ : ℝ, w τ * ‖F τ‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq g2]
    refine integral_congr_ae ?_
    filter_upwards [h2_mem.coeFn_toLp] with τ hτ
    dsimp only [g2] at hτ ⊢
    rw [hτ, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (hw_nn τ)]
  have hnorm_int_nn : 0 ≤ ∫ τ : ℝ, ‖F τ‖ := integral_nonneg fun _ => norm_nonneg _
  have hle_norm : ∫ τ : ℝ, ‖F τ‖ ≤ ‖g1‖ * ‖g2‖ :=
    (le_abs_self _).trans (hinner ▸ abs_real_inner_le_norm g1 g2)
  have hsq_norm : (∫ τ : ℝ, ‖F τ‖) ^ 2 ≤ (∫ τ : ℝ, (w τ)⁻¹) * (∫ τ : ℝ, w τ * ‖F τ‖ ^ 2) := by
    calc (∫ τ : ℝ, ‖F τ‖) ^ 2
        ≤ (‖g1‖ * ‖g2‖) ^ 2 := pow_le_pow_left₀ hnorm_int_nn hle_norm 2
      _ = ‖g1‖ ^ 2 * ‖g2‖ ^ 2 := mul_pow _ _ _
      _ = (∫ τ : ℝ, (w τ)⁻¹) * (∫ τ : ℝ, w τ * ‖F τ‖ ^ 2) := by rw [hg1_sq, hg2_sq]
  have hsq_val : ‖∫ τ : ℝ, F τ‖ ^ 2 ≤ (∫ τ : ℝ, (w τ)⁻¹) * (∫ τ : ℝ, w τ * ‖F τ‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm F) 2).trans hsq_norm
  exact ⟨hF, hsq_norm, hsq_val⟩

private lemma integrable_one_add_sq_slice_bound {f : SobolevH2Spacetime} {κ : WavePlane}
    (hκ_int : Integrable (fun τ : ℝ =>
      (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
        ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2) volume)
    (hκ_meas : AEStronglyMeasurable (fun τ : ℝ => fourierH2 f (WithLp.toLp 2 (τ, κ))) volume) :
    Integrable (fun τ : ℝ => fourierH2 f (WithLp.toLp 2 (τ, κ))) volume ∧
      (∫ τ : ℝ, ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) ^ 2 ≤
        Real.pi * ∫ τ : ℝ,
          (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
            ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
  have hw_cont : Continuous (fun τ : ℝ => 1 + τ ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hpt (τ : ℝ) :
      (1 + τ ^ 2) * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 ≤
        (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
          ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hn : τ ^ 2 ≤ ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 := by
      rw [norm_toLp_waveSpacetime_sq]
      nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
    have hn4 : 0 ≤ ‖WithLp.toLp 2 (τ, κ)‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    linarith
  have hw_dom : Integrable (fun τ : ℝ => (1 + τ ^ 2) * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2)
      volume := by
    refine hκ_int.mono' (hw_cont.aestronglyMeasurable.mul (hκ_meas.norm.pow 2))
      (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact hpt τ
  obtain ⟨hint, hbd_norm, _⟩ := slice_integrable_and_norm_sq_le hκ_meas (fun τ => by positivity)
    hw_cont hw_dom integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq] at hbd_norm
  exact ⟨hint, hbd_norm.trans (mul_le_mul_of_nonneg_left (integral_mono hw_dom hκ_int hpt)
    Real.pi_nonneg)⟩

private lemma integrable_mul_tau_slice_bound {f : SobolevH2Spacetime} {κ : WavePlane}
    (hκ_int : Integrable (fun τ : ℝ =>
      (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
        ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2) volume)
    (hκ_meas : AEStronglyMeasurable (fun τ : ℝ => fourierH2 f (WithLp.toLp 2 (τ, κ))) volume) :
    Integrable (fun τ : ℝ =>
        (Complex.I * (τ : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ, κ))) volume ∧
      (∫ τ : ℝ, |τ| * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) ^ 2 ≤
        (4 * Real.pi) * ∫ τ : ℝ,
          (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
            ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
  let F : ℝ → ℂ := fun τ => (Complex.I * (τ : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ, κ))
  have hF_meas : AEStronglyMeasurable F volume :=
    ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul hκ_meas
  let w : ℝ → ℝ := fun τ => (1 + τ ^ 2 + τ ^ 4) / (1 + τ ^ 2)
  have hw_pos : ∀ τ, 0 < w τ := fun τ => div_pos (by positivity) (by positivity)
  have hw_cont : Continuous w :=
    ((continuous_const.add (continuous_id.pow 2)).add (continuous_id.pow 4)).div
      (continuous_const.add (continuous_id.pow 2)) fun _ => by positivity
  have hpt_inv (τ : ℝ) : (w τ)⁻¹ ≤ 4 * (1 + τ ^ 2)⁻¹ := by
    dsimp only [w]
    have hd1 : 0 < 1 + τ ^ 2 + τ ^ 4 := by positivity
    have hd2 : 0 < 1 + τ ^ 2 := by positivity
    rw [inv_div, div_le_iff₀ hd1,
      show 4 * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2 + τ ^ 4) = 4 * (1 + τ ^ 2 + τ ^ 4) / (1 + τ ^ 2) by
        ring, le_div_iff₀ hd2]
    nlinarith [sq_nonneg (τ ^ 2 - 1)]
  have hw_inv : Integrable (fun τ : ℝ => (w τ)⁻¹) volume := by
    refine (integrable_inv_one_add_sq.const_mul 4).mono'
      (hw_cont.inv₀ fun τ => (hw_pos τ).ne').aestronglyMeasurable (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos τ).le)]
    exact hpt_inv τ
  have hpt_F (τ : ℝ) :
      w τ * ‖F τ‖ ^ 2 ≤
        (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 4) *
          ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
    dsimp only [w, F]
    have hnormF : ‖(Complex.I * (τ : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 =
        τ ^ 2 * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    rw [hnormF, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hdiv : (1 + τ ^ 2 + τ ^ 4) / (1 + τ ^ 2) * τ ^ 2 ≤ 1 + τ ^ 2 + τ ^ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg τ, pow_nonneg (sq_nonneg τ) 2]
    have hn : τ ^ 2 ≤ ‖WithLp.toLp 2 (τ, κ)‖ ^ 2 := by
      rw [norm_toLp_waveSpacetime_sq]
      nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
    have hn4 : τ ^ 4 ≤ ‖WithLp.toLp 2 (τ, κ)‖ ^ 4 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg τ) hn 2
      rwa [← pow_mul, ← pow_mul] at hsq
    linarith
  have hw_dom : Integrable (fun τ : ℝ => w τ * ‖F τ‖ ^ 2) volume := by
    refine hκ_int.mono' (hw_cont.aestronglyMeasurable.mul (hF_meas.norm.pow 2))
      (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_pos τ).le (sq_nonneg _))]
    exact hpt_F τ
  obtain ⟨hint, hbd_norm, _⟩ := slice_integrable_and_norm_sq_le hF_meas hw_pos hw_cont hw_dom hw_inv
  have hnorm_eq : (∫ τ : ℝ, ‖F τ‖) = ∫ τ : ℝ, |τ| * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖ := by
    refine integral_congr_ae (.of_forall fun τ => ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hinv_le : ∫ τ : ℝ, (w τ)⁻¹ ≤ 4 * Real.pi := by
    calc ∫ τ : ℝ, (w τ)⁻¹
        ≤ ∫ τ : ℝ, 4 * (1 + τ ^ 2)⁻¹ :=
          integral_mono hw_inv (integrable_inv_one_add_sq.const_mul 4) hpt_inv
      _ = 4 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  refine ⟨hint, ?_⟩
  rw [← hnorm_eq]
  exact hbd_norm.trans (mul_le_mul hinv_le (integral_mono hw_dom hκ_int hpt_F)
    (integral_nonneg fun τ => mul_nonneg (hw_pos τ).le (sq_nonneg _)) (by positivity))

/-- For every `f : SobolevH2Spacetime`, the time-frequency slice `τ ↦ fourierH2 f (τ, κ)` is
Lebesgue-integrable on $\mathbb{R}$ for almost every spatial frequency `κ : WavePlane`. -/
theorem ae_integrable_fourierH2_slice (f : SobolevH2Spacetime) :
    ∀ᵐ κ ∂(volume : Measure WavePlane),
      Integrable (fun τ : ℝ => fourierH2 f (WithLp.toLp 2 (τ, κ))) volume := by
  obtain ⟨hprod, hmeas_prod⟩ := fourierH2_prod_integrable_and_meas f
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  exact (integrable_one_add_sq_slice_bound hκ_int hκ_meas).1

/-- For every `f : SobolevH2Spacetime`, the integrated slice norm
`κ ↦ ∫ τ, ‖fourierH2 f (τ, κ)‖` belongs to $L^2(\mathbb{R}^2)$. -/
theorem memLp_norm_fourierH2_slice (f : SobolevH2Spacetime) :
    MemLp (fun κ : WavePlane => ∫ τ : ℝ, ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) 2 volume := by
  obtain ⟨hprod, hmeas_prod⟩ := fourierH2_prod_integrable_and_meas f
  have hslice_meas : AEStronglyMeasurable
      (fun κ : WavePlane => ∫ τ : ℝ, ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) volume :=
    hmeas_prod.norm.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hslice_meas]
  refine ((hprod.integral_prod_right).const_mul Real.pi).mono' (hslice_meas.norm.pow 2) ?_
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _)]
  exact (integrable_one_add_sq_slice_bound hκ_int hκ_meas).2

/-- For every `f : SobolevH2Spacetime`, the weighted time-frequency slice
`τ ↦ (i τ) * fourierH2 f (τ, κ)` is Lebesgue-integrable on $\mathbb{R}$ for almost every spatial
frequency `κ : WavePlane`. -/
theorem ae_integrable_mul_fourierH2_slice (f : SobolevH2Spacetime) :
    ∀ᵐ κ ∂(volume : Measure WavePlane),
      Integrable (fun τ : ℝ =>
        (Complex.I * (τ : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ, κ))) volume := by
  obtain ⟨hprod, hmeas_prod⟩ := fourierH2_prod_integrable_and_meas f
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  exact (integrable_mul_tau_slice_bound hκ_int hκ_meas).1

/-- For every `f : SobolevH2Spacetime`, the weighted integrated slice norm
`κ ↦ ∫ τ, |τ| * ‖fourierH2 f (τ, κ)‖` belongs to $L^2(\mathbb{R}^2)$. -/
theorem memLp_norm_mul_fourierH2_slice (f : SobolevH2Spacetime) :
    MemLp (fun κ : WavePlane => ∫ τ : ℝ, |τ| * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) 2 volume := by
  obtain ⟨hprod, hmeas_prod⟩ := fourierH2_prod_integrable_and_meas f
  have hmul_meas : AEStronglyMeasurable
      (fun p : ℝ × WavePlane => |p.1| * ‖fourierH2 f (WithLp.toLp 2 p)‖)
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
    (continuous_abs.comp continuous_fst).aestronglyMeasurable.mul hmeas_prod.norm
  have hslice_meas : AEStronglyMeasurable
      (fun κ : WavePlane => ∫ τ : ℝ, |τ| * ‖fourierH2 f (WithLp.toLp 2 (τ, κ))‖) volume :=
    hmul_meas.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hslice_meas]
  refine ((hprod.integral_prod_right).const_mul (4 * Real.pi)).mono' (hslice_meas.norm.pow 2) ?_
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact (integrable_mul_tau_slice_bound hκ_int hκ_meas).2

@[irreducible]
private def w1pBochnerFun (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    Lp ℂ 2 (volume : Measure WaveSpacetime) :=
  MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (TauCeti.W1p.toComplexLp u)

private lemma w1pBochnerFun_apply (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pBochnerFun u =
      MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (TauCeti.W1p.toComplexLp u) := by
  unfold w1pBochnerFun
  rfl

private lemma w1pBochnerFun_add (u v : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pBochnerFun (u + v) = w1pBochnerFun u + w1pBochnerFun v := by
  rw [w1pBochnerFun_apply, w1pBochnerFun_apply, w1pBochnerFun_apply,
    ← TauCeti.W1p.toComplexLpL_apply, map_add, TauCeti.W1p.toComplexLpL_apply,
    TauCeti.W1p.toComplexLpL_apply, map_add]

private lemma w1pBochnerFun_smul (c : ℝ)
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pBochnerFun (c • u) = (c : ℂ) • w1pBochnerFun u := by
  have htoC : TauCeti.W1p.toComplexLp (c • u) = (c : ℂ) • TauCeti.W1p.toComplexLp u := by
    apply Lp.ext
    have hμ : (volume : Measure WaveSpacetime) ≤
        (volume : Measure WaveSpacetime).restrict
          ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
      (by rw [Opens.coe_top, Measure.restrict_univ] :
        (volume : Measure WaveSpacetime).restrict
          ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) = volume).ge
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae (c • u),
      (TauCeti.W1p.value_smul_ae c u).filter_mono (ae_mono hμ),
      Lp.coeFn_smul (c : ℂ) (TauCeti.W1p.toComplexLp u),
      TauCeti.W1p.coeFn_toComplexLp_ae u] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul]
  rw [w1pBochnerFun_apply, w1pBochnerFun_apply, htoC, map_smul]

private lemma integrable_w1p_weight_fourier_sq
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    Integrable (fun Ξ : WaveSpacetime =>
      (1 + ‖Ξ‖ ^ 2) * ‖w1pBochnerFun u Ξ‖ ^ 2) volume := by
  rw [w1pBochnerFun_apply]
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (TauCeti.W1p.toComplexLp u)
  have h12_c := TauCeti.W1p.integrable_norm_sq_mul_inner_bochnerFourier u u
  have h0_c : Integrable (fun Ξ : WaveSpacetime => ⟪U Ξ, U Ξ⟫_ℂ) volume := L2.integrable_inner U U
  refine (Complex.reCLM.integrable_comp (h0_c.add h12_c)).congr (.of_forall fun Ξ => ?_)
  dsimp only [Function.comp_apply, Pi.add_apply]
  have hadd : ⟪U Ξ, U Ξ⟫_ℂ + (‖Ξ‖ ^ 2 : ℂ) * ⟪U Ξ, U Ξ⟫_ℂ =
      ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪U Ξ, U Ξ⟫_ℂ := by push_cast; ring
  rw [hadd, Complex.reCLM_apply, Complex.re_ofReal_mul]
  exact congrArg ((1 + ‖Ξ‖ ^ 2) * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (U Ξ))

private lemma w1pBochner_prod_integrable_and_meas
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    Integrable (fun p : ℝ × WavePlane =>
      (1 + ‖WithLp.toLp 2 p‖ ^ 2) * ‖w1pBochnerFun u (WithLp.toLp 2 p)‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) ∧
    AEStronglyMeasurable (fun p : ℝ × WavePlane => w1pBochnerFun u (WithLp.toLp 2 p))
      ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
  ⟨((WithLp.volume_preserving_toLp ℝ WavePlane).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding).mpr
    (integrable_w1p_weight_fourier_sq u),
   (Lp.aestronglyMeasurable (w1pBochnerFun u)).comp_quasiMeasurePreserving
    (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving⟩

private lemma w1pBochner_slice_integrable_and_bound
    {u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2} {κ : WavePlane}
    (hκ_int : Integrable (fun τ : ℝ =>
      (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2) * ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2) volume)
    (hκ_meas : AEStronglyMeasurable
      (fun τ : ℝ => w1pBochnerFun u (WithLp.toLp 2 (τ, κ))) volume) :
    Integrable (fun τ : ℝ => w1pBochnerFun u (WithLp.toLp 2 (τ, κ))) volume ∧
      ‖∫ τ : ℝ, w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2 ≤
        Real.pi * ∫ τ : ℝ,
          (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2) *
            ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
  have hw_cont : Continuous (fun τ : ℝ => 1 + τ ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hpt (τ : ℝ) :
      (1 + τ ^ 2) * ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2 ≤
        (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2) * ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [norm_toLp_waveSpacetime_sq]
    nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
  have hw_dom : Integrable (fun τ : ℝ =>
      (1 + τ ^ 2) * ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2) volume := by
    refine hκ_int.mono' (hw_cont.aestronglyMeasurable.mul (hκ_meas.norm.pow 2))
      (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact hpt τ
  obtain ⟨hint, _, hbd⟩ := slice_integrable_and_norm_sq_le hκ_meas (fun τ => by positivity)
    hw_cont hw_dom integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq] at hbd
  exact ⟨hint, hbd.trans (mul_le_mul_of_nonneg_left (integral_mono hw_dom hκ_int hpt)
    Real.pi_nonneg)⟩

private lemma memLp_w1p_fourier_slice (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    MemLp (fun κ : WavePlane =>
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ τ : ℝ, w1pBochnerFun u (WithLp.toLp 2 (τ, κ))) 2 volume := by
  obtain ⟨hprod, hmeas_prod⟩ := w1pBochner_prod_integrable_and_meas u
  have hslice_meas : AEStronglyMeasurable
      (fun κ : WavePlane => ∫ τ : ℝ, w1pBochnerFun u (WithLp.toLp 2 (τ, κ))) volume :=
    hmeas_prod.prod_swap.integral_prod_right'
  refine MemLp.const_mul ?_ (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  rw [memLp_two_iff_integrable_sq_norm hslice_meas]
  refine ((hprod.integral_prod_right).const_mul Real.pi).mono' (hslice_meas.norm.pow 2) ?_
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (w1pBochner_slice_integrable_and_bound hκ_int hκ_meas).2

private lemma ae_integrable_w1p_fourier_slice
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    ∀ᵐ κ ∂(volume : Measure WavePlane),
      Integrable (fun τ : ℝ => w1pBochnerFun u (WithLp.toLp 2 (τ, κ))) volume := by
  obtain ⟨hprod, hmeas_prod⟩ := w1pBochner_prod_integrable_and_meas u
  filter_upwards [hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hκ_int hκ_meas
  exact (w1pBochner_slice_integrable_and_bound hκ_int hκ_meas).1

private lemma norm_w1p_fourier_slice_le
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    ‖(memLp_w1p_fourier_slice u).toLp _‖ ≤ ‖u‖ := by
  set S := (memLp_w1p_fourier_slice u).toLp _
  have hS_sq : ‖S‖ ^ 2 = ∫ κ : WavePlane, ‖S κ‖ ^ 2 := by
    have hre : ‖S‖ ^ 2 = RCLike.re ⟪S, S⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) S).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner S S)]
    exact integral_congr_ae (.of_forall fun κ => inner_self_eq_norm_sq (𝕜 := ℂ) (S κ))
  obtain ⟨hprod, hmeas_prod⟩ := w1pBochner_prod_integrable_and_meas u
  have hle_ae : ∀ᵐ κ ∂(volume : Measure WavePlane),
      ‖S κ‖ ^ 2 ≤ ((2 * Real.pi)⁻¹ * Real.pi) * ∫ τ : ℝ,
        (1 + ‖WithLp.toLp 2 (τ, κ)‖ ^ 2) *
          ‖w1pBochnerFun u (WithLp.toLp 2 (τ, κ))‖ ^ 2 := by
    filter_upwards [(memLp_w1p_fourier_slice u).coeFn_toLp,
      hprod.prod_left_ae, hmeas_prod.prodMk_right] with κ hSκ hκ_int hκ_meas
    dsimp only [S] at hSκ ⊢
    rw [hSκ, norm_mul, Complex.norm_real, mul_pow]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hscale : ‖((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)‖ ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pi_pos.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (w1pBochner_slice_integrable_and_bound hκ_int hκ_meas).2 (by positivity)
  have hint_le := integral_mono_ae ((Lp.memLp S).norm.integrable_sq)
    ((hprod.integral_prod_right).const_mul ((2 * Real.pi)⁻¹ * Real.pi)) hle_ae
  rw [integral_const_mul, ← integral_prod_symm _ hprod] at hint_le
  have hprod_eq :
      (∫ p : ℝ × WavePlane,
        (1 + ‖WithLp.toLp 2 p‖ ^ 2) *
          ‖w1pBochnerFun u (WithLp.toLp 2 p)‖ ^ 2 ∂(volume.prod volume)) =
        ‖u‖ ^ 2 := by
    rw [← Measure.volume_eq_prod, (WithLp.volume_preserving_toLp ℝ WavePlane).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding
      (fun Ξ : WaveSpacetime => (1 + ‖Ξ‖ ^ 2) * ‖w1pBochnerFun u Ξ‖ ^ 2),
      w1pBochnerFun_apply, TauCeti.W1p.integral_one_add_norm_sq_mul_norm_sq_bochnerFourier u]
  rw [hprod_eq, show (2 * Real.pi)⁻¹ * Real.pi = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero],
    ← hS_sq] at hint_le
  have hsq : ‖S‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [sq_nonneg ‖u‖]
  nlinarith [norm_nonneg S, norm_nonneg u]

private lemma ae_slice_of_ae_spacetime {F G : WaveSpacetime → ℂ} (hFG : F =ᵐ[volume] G) :
    ∀ᵐ κ ∂(volume : Measure WavePlane),
      (fun τ : ℝ => F (WithLp.toLp 2 (τ, κ))) =ᵐ[volume]
        fun τ : ℝ => G (WithLp.toLp 2 (τ, κ)) := by
  have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure WavePlane)),
      F (WithLp.toLp 2 p) = G (WithLp.toLp 2 p) :=
    (WithLp.volume_preserving_toLp ℝ WavePlane).quasiMeasurePreserving.ae_eq_comp hFG
  have hswap : ∀ᵐ z ∂(volume : Measure WavePlane).prod (volume : Measure ℝ),
      F (WithLp.toLp 2 (z.2, z.1)) = G (WithLp.toLp 2 (z.2, z.1)) :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

@[irreducible]
private def w1pFourierSliceFun (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    Lp ℂ 2 (volume : Measure WavePlane) :=
  (memLp_w1p_fourier_slice u).toLp _

private lemma coeFn_w1pFourierSliceFun_ae
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    (⇑(w1pFourierSliceFun u) : WavePlane → ℂ) =ᵐ[volume]
      fun κ : WavePlane =>
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ τ : ℝ, w1pBochnerFun u (WithLp.toLp 2 (τ, κ)) := by
  unfold w1pFourierSliceFun
  exact (memLp_w1p_fourier_slice u).coeFn_toLp

private lemma norm_w1pFourierSliceFun_le
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    ‖w1pFourierSliceFun u‖ ≤ ‖u‖ := by
  unfold w1pFourierSliceFun
  exact norm_w1p_fourier_slice_le u

private lemma w1pFourierSliceFun_add (u v : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pFourierSliceFun (u + v) = w1pFourierSliceFun u + w1pFourierSliceFun v := by
  apply Lp.ext
  have hFG : (⇑(w1pBochnerFun (u + v)) : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => w1pBochnerFun u Ξ + w1pBochnerFun v Ξ := by
    rw [w1pBochnerFun_add]
    exact Lp.coeFn_add (w1pBochnerFun u) (w1pBochnerFun v)
  filter_upwards [coeFn_w1pFourierSliceFun_ae (u + v),
    Lp.coeFn_add (w1pFourierSliceFun u) (w1pFourierSliceFun v),
    coeFn_w1pFourierSliceFun_ae u, coeFn_w1pFourierSliceFun_ae v,
    ae_slice_of_ae_spacetime hFG,
    ae_integrable_w1p_fourier_slice u, ae_integrable_w1p_fourier_slice v]
    with κ h1 h2 h3 h4 hκ_eq hu_int hv_int
  dsimp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4, integral_congr_ae hκ_eq, integral_add hu_int hv_int, mul_add]

private lemma w1pFourierSliceFun_smul (c : ℝ)
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pFourierSliceFun (c • u) = c • w1pFourierSliceFun u := by
  apply Lp.ext
  have hFG : (⇑(w1pBochnerFun (c • u)) : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => (c : ℂ) * w1pBochnerFun u Ξ := by
    rw [w1pBochnerFun_smul]
    filter_upwards [Lp.coeFn_smul (c : ℂ) (w1pBochnerFun u)] with Ξ hΞ
    rw [hΞ, Pi.smul_apply, smul_eq_mul]
  filter_upwards [coeFn_w1pFourierSliceFun_ae (c • u),
    Lp.coeFn_smul c (w1pFourierSliceFun u),
    coeFn_w1pFourierSliceFun_ae u,
    ae_slice_of_ae_spacetime hFG]
    with κ h1 h2 h3 hκ_eq
  dsimp only [Pi.smul_apply] at h2
  rw [h1, h2, h3, Complex.real_smul, integral_congr_ae hκ_eq, integral_const_mul]
  ring

private def w1pFourierSliceLinear :
    TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 →ₗ[ℝ]
      Lp ℂ 2 (volume : Measure WavePlane) where
  toFun := w1pFourierSliceFun
  map_add' := w1pFourierSliceFun_add
  map_smul' c u := by
    rw [RingHom.id_apply]
    exact w1pFourierSliceFun_smul c u

private lemma w1pFourierSliceLinear_apply
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    w1pFourierSliceLinear u = w1pFourierSliceFun u := by
  unfold w1pFourierSliceLinear
  rfl

private def w1pFourierSliceCLM :
    TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 →L[ℝ]
      Lp ℂ 2 (volume : Measure WavePlane) :=
  w1pFourierSliceLinear.mkContinuous 1 fun u => by
    rw [one_mul, w1pFourierSliceLinear_apply]
    exact norm_w1pFourierSliceFun_le u

private lemma coeFn_w1pFourierSliceCLM_ae
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    (⇑(w1pFourierSliceCLM u) : WavePlane → ℂ) =ᵐ[volume]
      fun κ : WavePlane =>
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ τ : ℝ, MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
            (TauCeti.W1p.toComplexLp u) (WithLp.toLp 2 (τ, κ)) := by
  have happ : w1pFourierSliceCLM u = w1pFourierSliceFun u := by
    unfold w1pFourierSliceCLM
    rw [LinearMap.mkContinuous_apply, w1pFourierSliceLinear_apply]
  rw [happ]
  filter_upwards [coeFn_w1pFourierSliceFun_ae u] with κ hκ
  rw [hκ, Complex.real_smul, w1pBochnerFun_apply]

private lemma fourierPlane_w1p_hyperplaneTrace_testFunction_eq
    (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    fourierPlane (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
      (TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2 φ)) =
      w1pFourierSliceCLM (TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2 φ) := by
  let w := TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2 φ
  have hφ_cs : HasCompactSupport (fun x : WaveSpacetime => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ_smooth : ContDiff ℝ ∞ (fun x : WaveSpacetime => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  let ψ : 𝓢(WaveSpacetime, ℂ) := hφ_cs.toSchwartzMap hφ_smooth
  let ψ_prod : 𝓢(ℝ × WavePlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).symm ψ
  have hψ_int : Integrable (ψ : WaveSpacetime → ℂ) volume := ψ.integrable
  have hψ_mem : MemLp (ψ : WaveSpacetime → ℂ) 2 volume := ψ.memLp 2 volume
  have htoComplex_w : TauCeti.W1p.toComplexLp w = hψ_mem.toLp ψ := by
    apply Lp.ext
    have hμ : (volume : Measure WaveSpacetime) ≤
        (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
      (by rw [Opens.coe_top, Measure.restrict_univ] :
        (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) =
          volume).ge
    filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae w, hψ_mem.coeFn_toLp,
      (TauCeti.W1p.value_ofTestFunctionₗ (mu := volume) (p := 2) φ ▸
        TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono (ae_mono hμ)]
      with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    rfl
  have hfourier_w_ae :
      (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (TauCeti.W1p.toComplexLp w)) :
        WaveSpacetime → ℂ) =ᵐ[volume]
      MeasureTheory.bochnerFourier (ψ : WaveSpacetime → ℂ) := by
    rw [htoComplex_w]
    exact hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ_mem
  let ψ0 : 𝓢(WavePlane, ℂ) := SchwartzMap.sliceRightCLM ℂ (0 : ℝ) ψ_prod
  have hψ0_int : Integrable (ψ0 : WavePlane → ℂ) volume := ψ0.integrable
  have hψ0_mem : MemLp (ψ0 : WavePlane → ℂ) 2 volume := ψ0.memLp 2 volume
  have htrace_eq :
      Complex.ofRealCLM.compLpL 2 (volume : Measure WavePlane)
        (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0 w) =
        hψ0_mem.toLp ψ0 := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0 w),
      TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 φ,
      hψ0_mem.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Complex.ofRealCLM_apply]
    simp [ψ0, ψ_prod, ψ]
  have hfourierPlane_ae :
      (⇑(fourierPlane (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
        w)) : WavePlane → ℂ) =ᵐ[volume]
        MeasureTheory.bochnerFourier (ψ0 : WavePlane → ℂ) := by
    rw [fourierPlane_def, htrace_eq]
    exact hψ0_int.coeFn_bochnerPlancherelEquiv_toLp hψ0_mem
  have hpointwise (κ : WavePlane) :
      MeasureTheory.bochnerFourier (ψ0 : WavePlane → ℂ) κ =
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ τ : ℝ, MeasureTheory.bochnerFourier (ψ : WaveSpacetime → ℂ)
            (WithLp.toLp 2 (τ, κ)) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    let Fψ : 𝓢(WaveSpacetime, ℂ) := 𝓕 ψ
    let ξ : WavePlane := (2 * Real.pi)⁻¹ • κ
    let F_prod : 𝓢(ℝ × WavePlane, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).symm Fψ
    let F_slice : 𝓢(ℝ, ℂ) :=
      SchwartzMap.sliceRightCLM ℂ ξ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.prodComm ℝ WavePlane ℝ) F_prod)
    have hF_slice_apply (s : ℝ) : F_slice s = 𝓕 (ψ : WaveSpacetime → ℂ) (WithLp.toLp 2 (s, ξ)) := by
      simp [F_slice, F_prod, Fψ, SchwartzMap.fourier_coe]
    have phase_cs : HasCompactSupport (fun p : ℝ × WavePlane =>
        Complex.exp (-(⟪p.2, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 p)) := by
      refine (φ.hasCompactSupport.comp_homeomorph
        (WithLp.homeomorphProd 2 ℝ WavePlane).symm).mono fun p hp => ?_
      rw [Function.mem_support] at hp ⊢
      intro hφ0
      apply hp
      have hψz : ψ (WithLp.toLp 2 p) = 0 := by
        change ((φ (WithLp.toLp 2 p) : ℝ) : ℂ) = 0
        exact Complex.ofReal_eq_zero.mpr hφ0
      simp [hψz]
    have phase_smooth : ContDiff ℝ ∞ (fun p : ℝ × WavePlane =>
        Complex.exp (-(⟪p.2, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 p)) := by
      have hexp : ContDiff ℝ ∞ (fun p : ℝ × WavePlane =>
          Complex.exp (-(⟪p.2, κ⟫_ℝ : ℂ) * Complex.I)) := by
        have hlin1 : ContDiff ℝ ∞ (fun p : ℝ × WavePlane => ⟪κ, p.2⟫_ℝ) :=
          (innerSL ℝ κ).contDiff.comp contDiff_snd
        have hlin2 : ContDiff ℝ ∞ (fun p : ℝ × WavePlane => ⟪p.2, κ⟫_ℝ) := by
          have heq : (fun p : ℝ × WavePlane => ⟪p.2, κ⟫_ℝ) = fun p => ⟪κ, p.2⟫_ℝ :=
            funext fun p => real_inner_comm κ p.2
          rwa [heq]
        exact Complex.contDiff_exp.comp
          (((Complex.ofRealCLM.contDiff.comp hlin2).neg).mul contDiff_const)
      exact hexp.mul (ψ.smooth ⊤ |>.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).symm.contDiff)
    have phase_int : Integrable (fun p : ℝ × WavePlane =>
        Complex.exp (-(⟪p.2, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 p))
        ((volume : Measure ℝ).prod (volume : Measure WavePlane)) :=
      phase_smooth.continuous.integrable_of_hasCompactSupport phase_cs
    let g : ℝ → ℂ := fun t =>
      ∫ x : WavePlane, Complex.exp (-(⟪x, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 (t, x))
    have hg_int : Integrable g volume := phase_int.integral_prod_left
    have hg_cont : Continuous g := by
      obtain ⟨K, hK_comp, hK_supp⟩ := exists_compact_iff_hasCompactSupport.mpr φ.hasCompactSupport
      let K₂ : Set WavePlane := Prod.snd '' ((WithLp.homeomorphProd 2 ℝ WavePlane) '' K)
      have hK₂ : IsCompact K₂ :=
        (hK_comp.image (WithLp.homeomorphProd 2 ℝ WavePlane).continuous).image continuous_snd
      refine MeasureTheory.continuous_of_dominated
        (fun t => ((phase_smooth.continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
        (bound := K₂.indicator fun _ => SchwartzMap.seminorm ℝ 0 0 ψ) ?_ ?_ ?_
      · intro t
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ K₂
        · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_exp]
          have hre : (-(⟪x, κ⟫_ℝ : ℂ) * Complex.I).re = 0 := by simp
          rw [hre, Real.exp_zero, one_mul]
          exact ψ.norm_le_seminorm ℝ (WithLp.toLp 2 (t, x))
        · rw [Set.indicator_of_notMem hx]
          have hφ0 : φ (WithLp.toLp 2 (t, x)) = 0 := by
            refine hK_supp (WithLp.toLp 2 (t, x)) fun hmem => ?_
            exact hx ⟨(t, x), ⟨WithLp.toLp 2 (t, x), hmem, rfl⟩, rfl⟩
          have hψ0_pt : ψ (WithLp.toLp 2 (t, x)) = 0 := by
            change ((φ (WithLp.toLp 2 (t, x)) : ℝ) : ℂ) = 0
            simp [hφ0]
          simp [hψ0_pt]
      · exact (integrableOn_const hK₂.measure_lt_top.ne).integrable_indicator hK₂.measurableSet
      · exact Filter.Eventually.of_forall fun x =>
          phase_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hFg_eq : 𝓕 g = F_slice := by
      ext s
      rw [hF_slice_apply, Real.fourier_eq, Real.fourier_eq]
      have hphase_s : Integrable (fun p : ℝ × WavePlane =>
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(s * p.1)) *
            (Complex.exp (-(⟪p.2, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 p)))
          ((volume : Measure ℝ).prod (volume : Measure WavePlane)) := by
        refine phase_int.norm.mono'
          (((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).mul
            phase_smooth.continuous).aestronglyMeasurable)
          (.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_exp]
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * ((s * p.1 : ℝ) : ℂ)).re = 0 := by
          have : -2 * (Real.pi : ℂ) * Complex.I * ((s * p.1 : ℝ) : ℂ) =
              ((-2 * Real.pi * (s * p.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]
          simp
        rw [hre, Real.exp_zero, one_mul]
      have hlhs : (∫ t : ℝ, 𝐞 (-⟪t, s⟫_ℝ) • g t) =
          ∫ t : ℝ, ∫ x : WavePlane,
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(s * t)) *
              (Complex.exp (-(⟪x, κ⟫_ℝ : ℂ) * Complex.I) * ψ (WithLp.toLp 2 (t, x))) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only [g]
        rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul, Real.fourierChar_apply]
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        congr 1
        rw [RCLike.inner_apply, conj_trivial]
        push_cast
        ring_nf
      rw [hlhs, ← integral_prod _ hphase_s, ← Measure.volume_eq_prod,
        ← (WithLp.volume_preserving_toLp ℝ WavePlane).integral_comp
          (MeasurableEquiv.toLp 2 (ℝ × WavePlane)).measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only [ξ]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, RCLike.inner_apply,
        conj_trivial, real_inner_smul_right]
      have h2pi_c : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_ne
      push_cast
      field_simp [h2pi_c]
      ring
    have hFg_int : Integrable (𝓕 g) volume := hFg_eq ▸ F_slice.integrable
    have hinv0 : 𝓕⁻ (𝓕 g) 0 = g 0 := hg_int.fourierInv_fourier_eq hFg_int hg_cont.continuousAt
    have hinv0_int : 𝓕⁻ (𝓕 g) 0 = ∫ s : ℝ, F_slice s := by
      rw [hFg_eq, Real.fourierInv_eq]
      exact integral_congr_ae (.of_forall fun s => by simp)
    have hsub : ∫ τ : ℝ, F_slice ((2 * Real.pi)⁻¹ * τ) =
        (2 * Real.pi : ℝ) • ∫ s : ℝ, F_slice s := by
      rw [Measure.integral_comp_mul_left F_slice (2 * Real.pi)⁻¹, inv_inv, abs_of_pos h2pi_pos]
    have hbf_ψ (τ : ℝ) :
        MeasureTheory.bochnerFourier (ψ : WaveSpacetime → ℂ) (WithLp.toLp 2 (τ, κ)) =
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) • F_slice ((2 * Real.pi)⁻¹ * τ) := by
      rw [MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_waveSpacetime]
      push_cast
      rw [hF_slice_apply]
      have harg : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 (τ, κ) : WaveSpacetime) =
          WithLp.toLp 2 ((2 * Real.pi)⁻¹ * τ, ξ) := by
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).injective
        simp [ξ, smul_eq_mul]
      rw [harg]
    have hbf_ψ0 :
        MeasureTheory.bochnerFourier (ψ0 : WavePlane → ℂ) κ =
          ((2 * Real.pi) ^ (-1 : ℝ) : ℝ) • g 0 := by
      rw [MeasureTheory.bochnerFourier_def, finrank_wavePlane]
      have hexp2 : (-(2 : ℕ) / 2 : ℝ) = -1 := by norm_num
      push_cast at hexp2 ⊢
      rw [hexp2]
      congr 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [ψ0, ψ_prod, smul_eq_mul]
    have hslice_int :
        ∫ τ : ℝ, MeasureTheory.bochnerFourier (ψ : WaveSpacetime → ℂ) (WithLp.toLp 2 (τ, κ)) =
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) • ∫ τ : ℝ, F_slice ((2 * Real.pi)⁻¹ * τ) := by
      simp_rw [hbf_ψ]
      exact integral_smul _ _
    rw [hslice_int, hsub, ← hinv0_int, hinv0, hbf_ψ0, smul_smul, smul_smul]
    congr 1
    have hexp_eq :
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) =
          (2 * Real.pi) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add h2pi_pos,
        show (-(1 / 2 : ℝ)) + -(3 : ℝ) / 2 = -2 by norm_num]
      nth_rw 2 [← Real.rpow_one (2 * Real.pi)]
      rw [← Real.rpow_add h2pi_pos]
      congr 1
      norm_num
    exact hexp_eq.symm
  apply Lp.ext
  filter_upwards [hfourierPlane_ae, coeFn_w1pFourierSliceCLM_ae w,
    ae_slice_of_ae_spacetime hfourier_w_ae] with κ hκ1 hκ2 hκ3
  rw [hκ1, hκ2, hpointwise κ]
  congr 1
  exact (integral_congr_ae hκ3).symm

private lemma fourierPlane_w1p_hyperplaneTrace_eq
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    fourierPlane (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
      u) = w1pFourierSliceCLM u := by
  let L := fourierPlane.comp
    (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0)
  have hfun_eq : ⇑L = ⇑w1pFourierSliceCLM :=
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure WaveSpacetime)) (p := 2) ENNReal.ofNat_ne_top).equalizer
      L.continuous w1pFourierSliceCLM.continuous
      (funext fourierPlane_w1p_hyperplaneTrace_testFunction_eq)
  exact congrFun hfun_eq u

private lemma fourierPlane_w1p_hyperplaneTrace_ae
    (u : TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2) :
    (⇑(fourierPlane (TauCeti.W1p.hyperplaneTrace (E := WavePlane) (p := 2) ENNReal.ofNat_ne_top 0
      u)) : WavePlane → ℂ) =ᵐ[volume]
      fun κ : WavePlane =>
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ τ : ℝ, MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
            (TauCeti.W1p.toComplexLp u) (WithLp.toLp 2 (τ, κ)) := by
  rw [fourierPlane_w1p_hyperplaneTrace_eq]
  exact coeFn_w1pFourierSliceCLM_ae u

/-- **Fourier Slice Formula for the Initial Position Trace**: for every `f : SobolevH2Spacetime`,
the spatial angular-frequency Fourier transform of `initialPositionTraceL f` equals almost
everywhere `(2π)^{-1/2} ∫ τ, fourierH2 f (τ, κ)`. -/
theorem fourierPlane_initialPositionTraceL_ae (f : SobolevH2Spacetime) :
    (⇑(fourierPlane (initialPositionTraceL f)) : WavePlane → ℂ) =ᵐ[volume]
      fun κ : WavePlane =>
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ τ : ℝ, fourierH2 f (WithLp.toLp 2 (τ, κ)) := by
  rw [initialPositionTraceL_apply]
  filter_upwards [fourierPlane_w1p_hyperplaneTrace_ae f.firstOrder] with κ hκ
  rw [hκ, ← fourierH2_def]

/-- **Fourier Slice Formula for the Initial Velocity Trace**: for every `f : SobolevH2Spacetime`,
the spatial angular-frequency Fourier transform of `initialVelocityTraceL f` equals almost
everywhere `(2π)^{-1/2} ∫ τ, (i τ) * fourierH2 f (τ, κ)`. -/
theorem fourierPlane_initialVelocityTraceL_ae (f : SobolevH2Spacetime) :
    (⇑(fourierPlane (initialVelocityTraceL f)) : WavePlane → ℂ) =ᵐ[volume]
      fun κ : WavePlane =>
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ τ : ℝ, (Complex.I * (τ : ℂ)) * fourierH2 f (WithLp.toLp 2 (τ, κ)) := by
  rw [initialVelocityTraceL_apply]
  let w := SobolevH2Spacetime.dirDerivW1pCLM (spacetimeBasisVec 0) f
  have hw_fourier :
      (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (TauCeti.W1p.toComplexLp w)) :
        WaveSpacetime → ℂ) =ᵐ[volume]
        fun Ξ => (Complex.I * ((WithLp.ofLp Ξ).1 : ℂ)) * fourierH2 f Ξ := by
    filter_upwards [SobolevH2Spacetime.bochnerFourier_dirDerivW1pCLM_ae
      (spacetimeBasisVec 0) f] with Ξ hΞ
    rw [hΞ, inner_spacetimeBasisVec_zero]
  filter_upwards [fourierPlane_w1p_hyperplaneTrace_ae w,
    ae_slice_of_ae_spacetime hw_fourier] with κ hκ1 hκ2
  rw [hκ1]
  congr 1
  exact integral_congr_ae hκ2

/-- Norm bound `‖initialPositionTraceL f‖ ≤ ‖f‖` on `SobolevH2Spacetime`. -/
theorem norm_initialPositionTraceL_le (f : SobolevH2Spacetime) :
    ‖initialPositionTraceL f‖ ≤ ‖f‖ := by
  rw [← norm_fourierPlane, initialPositionTraceL_apply, fourierPlane_w1p_hyperplaneTrace_eq]
  have happ : w1pFourierSliceCLM f.firstOrder = w1pFourierSliceFun f.firstOrder := by
    unfold w1pFourierSliceCLM
    rw [LinearMap.mkContinuous_apply, w1pFourierSliceLinear_apply]
  rw [happ]
  exact (norm_w1pFourierSliceFun_le f.firstOrder).trans (SobolevH2Spacetime.norm_firstOrder_le f)

/-- Norm bound `‖initialVelocityTraceL f‖ ≤ ‖f‖` on `SobolevH2Spacetime`. -/
theorem norm_initialVelocityTraceL_le (f : SobolevH2Spacetime) :
    ‖initialVelocityTraceL f‖ ≤ ‖f‖ := by
  let w := SobolevH2Spacetime.dirDerivW1pCLM (spacetimeBasisVec 0) f
  have h1 : ‖initialVelocityTraceL f‖ ≤ ‖w‖ := by
    rw [← norm_fourierPlane, initialVelocityTraceL_apply, fourierPlane_w1p_hyperplaneTrace_eq]
    have happ : w1pFourierSliceCLM w = w1pFourierSliceFun w := by
      unfold w1pFourierSliceCLM
      rw [LinearMap.mkContinuous_apply, w1pFourierSliceLinear_apply]
    rw [happ]
    exact norm_w1pFourierSliceFun_le w
  have hw_sq : ‖w‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_one_add_norm_sq_mul_norm_sq_bochnerFourier w,
      ← integral_weight_mul_norm_fourierH2_sq_eq f, ← w1pBochnerFun_apply]
    refine integral_mono_ae (integrable_w1p_weight_fourier_sq w)
      (integrable_weight_mul_norm_fourierH2_sq f) ?_
    rw [w1pBochnerFun_apply]
    filter_upwards [SobolevH2Spacetime.bochnerFourier_dirDerivW1pCLM_ae
      (spacetimeBasisVec 0) f] with Ξ hΞ
    dsimp only [w] at hΞ ⊢
    rw [hΞ, inner_spacetimeBasisVec_zero, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hτ : (WithLp.ofLp Ξ).1 ^ 2 ≤ ‖Ξ‖ ^ 2 := by
      rw [norm_waveSpacetime_sq]
      nlinarith [sq_nonneg ((WithLp.ofLp Ξ).2 0), sq_nonneg ((WithLp.ofLp Ξ).2 1)]
    nlinarith [sq_nonneg ‖Ξ‖]
  have hw_le : ‖w‖ ≤ ‖f‖ := by nlinarith [norm_nonneg w, norm_nonneg f]
  exact h1.trans hw_le

end Papers.arxiv_2606_16926
