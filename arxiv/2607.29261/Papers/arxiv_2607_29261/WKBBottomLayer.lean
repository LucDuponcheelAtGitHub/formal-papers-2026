module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, Luigi Roberti, "A note
   on the lower boundary condition for Ekman flows", arXiv:2607.29261 (v2),
   https://arxiv.org/abs/2607.29261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29261.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# WKB Bottom Layer Analysis for Ekman Flows

This module formalizes Section 3 of Puntini and Roberti (`arXiv:2607.29261v2`), analyzing the
bottom Ekman boundary layer $(-H, -D)$ with constant eddy viscosity $\mathfrak{m}$ and
depth-dependent density $\rho(z)$ via the WKB approximation.

## Main declarations

- `wkbMu`, `wkbWaveNumber`, `wkbWaveNumber_sq`, `wkbWaveNumber_deriv_ratio`,
  `norm_wkbWaveNumber_deriv_div_sq`: local inverse Ekman depth
  $\mu(z) = \sqrt{f\rho(z)/(2\mathfrak{m})}$, complex wave-number
  $\kappa(z) = (1 + \mathrm{i})\mu(z)$, dispersion relation
  $\kappa(z)^2 = \mathrm{i} f \rho(z)/\mathfrak{m}$, and WKB validity ratio
  $\|\kappa'(z)/\kappa(z)^2\| = |\rho'(z)/\rho(z)|/(2\|\kappa(z)\|)$.
- `wkbPhaseIntegral`, `wkbTotalPhase`, `wkbBasisPlus`, `wkbBasisMinus`, `wkbBottomSolution`:
  cumulative phase $I(z) = \int_{-H}^z \kappa(s)\,\mathrm{d}s$, total phase $J = I(-D)$, WKB
  modes $U_\pm(z) = \kappa(z)^{-1/2} \exp(\pm I(z))$, and the two-point boundary-value WKB
  solution matching $U(-H) = 0$ and $U(-D) = U_D$.
- `hasDerivAt_wkbBottomSolution`, `norm_tanh_le_one`, `norm_tanh_le_coth_re`,
  `wkb_subleading_term_ratio_bound`, `deriv_wkbBottomSolution_bottom`: derivative of
  $U_{\mathrm{WKB}}(z)$, hyperbolic tangent bounds, subleading term bound, and exact boundary
  derivative $U_{\mathrm{WKB}}'(-H)$.
- `norm_sinh_ge_sinh_re`, `norm_deriv_wkbBottomSolution_bottom_le`,
  `ekmanTransport_inner_windStress_bound`, `wkb_constant_density_bottom_deriv_norm`,
  `wkb_linear_density_phase_integral`: bottom stress estimates, Ekman transport orthogonality
  error bound, constant-density specialization, and linear-stratification example.

## Source correspondence

- `manuscript.tex`, Section 3 (Eq. (19) at `manuscript.tex:278-280`, Eq. (26) at
  `manuscript.tex:313-317`, Eq. (28) at `manuscript.tex:329-333`, and numerical example at
  `manuscript.tex:337-351`).
  See `README.md#formalization-notes` for details on the complex hyperbolic tangent bound in the
  WKB subleading term and the linear-density numerical example.
-/

public section

namespace Papers.arxiv_2607_29261

open Complex MeasureTheory Set intervalIntegral

/-! ### Local wave-number and dispersion relation -/

/-- Local inverse Ekman depth $\mu(z) = \sqrt{\frac{f \rho(z)}{2 \mathfrak{m}}}$. -/
@[expose] noncomputable def wkbMu (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) : ℝ :=
  Real.sqrt (f * ρ z / (2 * m₀))

/-- Unfolding lemma for `wkbMu`. -/
theorem wkbMu_def (f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbMu f ρ m₀ = fun z ↦ Real.sqrt (f * ρ z / (2 * m₀)) :=
  rfl

/-- Evaluation lemma for `wkbMu`. -/
@[simp]
theorem wkbMu_apply (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    wkbMu f ρ m₀ z = Real.sqrt (f * ρ z / (2 * m₀)) :=
  rfl

/-- Nonnegativity of `wkbMu`. -/
theorem wkbMu_nonneg (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    0 ≤ wkbMu f ρ m₀ z :=
  Real.sqrt_nonneg _

/-- Positivity of `wkbMu` when $f > 0$, $\mathfrak{m} > 0$, and $\rho(z) > 0$. -/
theorem wkbMu_pos {f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ : 0 < ρ z) :
    0 < wkbMu f ρ m₀ z :=
  Real.sqrt_pos.mpr (by positivity)

/-- Local complex WKB wave-number $\kappa(z) = (1 + \mathrm{i})\,\mu(z)$. -/
@[expose] noncomputable def wkbWaveNumber (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) : ℂ :=
  ((1 : ℂ) + I) * (wkbMu f ρ m₀ z : ℂ)

/-- Unfolding lemma for `wkbWaveNumber`. -/
theorem wkbWaveNumber_def (f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbWaveNumber f ρ m₀ = fun z ↦ ((1 : ℂ) + I) * (wkbMu f ρ m₀ z : ℂ) :=
  rfl

/-- Evaluation lemma for `wkbWaveNumber`. -/
@[simp]
theorem wkbWaveNumber_apply (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    wkbWaveNumber f ρ m₀ z = ((1 : ℂ) + I) * (wkbMu f ρ m₀ z : ℂ) :=
  rfl

/-- Real part of `wkbWaveNumber`. -/
theorem wkbWaveNumber_re (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    (wkbWaveNumber f ρ m₀ z).re = wkbMu f ρ m₀ z := by
  simp [wkbWaveNumber_apply]

/-- Imaginary part of `wkbWaveNumber`. -/
theorem wkbWaveNumber_im (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    (wkbWaveNumber f ρ m₀ z).im = wkbMu f ρ m₀ z := by
  simp [wkbWaveNumber_apply]

private theorem one_add_I_ne_zero : ((1 : ℂ) + I) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [Complex.add_re] at hre

private theorem norm_one_add_I : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp
  norm_num

/-- Non-vanishing of `wkbWaveNumber` when $f > 0$, $\mathfrak{m} > 0$, and $\rho(z) > 0$. -/
theorem wkbWaveNumber_ne_zero {f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ : 0 < ρ z) :
    wkbWaveNumber f ρ m₀ z ≠ 0 :=
  mul_ne_zero one_add_I_ne_zero (ofReal_ne_zero.mpr (wkbMu_pos hf hm₀ hρ).ne')

/-- Modulus of the local complex wave-number: $\|\kappa(z)\| = \sqrt{2}\,\mu(z)$. -/
theorem norm_wkbWaveNumber (f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    ‖wkbWaveNumber f ρ m₀ z‖ = Real.sqrt 2 * wkbMu f ρ m₀ z := by
  rw [wkbWaveNumber_apply, norm_mul, norm_one_add_I, Complex.norm_real,
    Real.norm_of_nonneg (wkbMu_nonneg f ρ m₀ z)]

/-- Dispersion relation $\kappa(z)^2 = \mathrm{i} f \rho(z) / \mathfrak{m}$
(Section 3, Eq. (19), `manuscript.tex:278-280`). -/
theorem wkbWaveNumber_sq {f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ : 0 ≤ ρ z) :
    (wkbWaveNumber f ρ m₀ z) ^ 2 = I * (f : ℂ) * (ρ z : ℂ) / (m₀ : ℂ) := by
  have hm₀_ne : (m₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm₀.ne'
  have hsq : (wkbMu f ρ m₀ z) ^ 2 = f * ρ z / (2 * m₀) :=
    Real.sq_sqrt (by positivity)
  rw [wkbWaveNumber_apply, mul_pow]
  have h1 : ((1 : ℂ) + I) ^ 2 = 2 * I := by
    calc
      ((1 : ℂ) + I) ^ 2 = 1 + 2 * I + I ^ 2 := by ring
      _ = 1 + 2 * I + (-1) := by rw [I_sq]
      _ = 2 * I := by ring
  have h2 : ((wkbMu f ρ m₀ z : ℂ)) ^ 2 = ((f * ρ z / (2 * m₀) : ℝ) : ℂ) := by
    exact_mod_cast hsq
  rw [h1, h2]
  push_cast
  field_simp [hm₀_ne]

/-- Logarithmic derivative relation $\kappa'(z) = \frac{\rho'(z)}{2 \rho(z)} \kappa(z)$. -/
theorem wkbWaveNumber_deriv_ratio {f m₀ ρ' z : ℝ} {ρ : ℝ → ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_pos : 0 < ρ z) (hρ : HasDerivAt ρ ρ' z) :
    HasDerivAt (wkbWaveNumber f ρ m₀)
      (((ρ' / (2 * ρ z) : ℝ) : ℂ) * wkbWaveNumber f ρ m₀ z) z := by
  have hg : HasDerivAt (fun s ↦ f * ρ s / (2 * m₀)) (f * ρ' / (2 * m₀)) z :=
    (hρ.const_mul f).div_const (2 * m₀)
  have hg_ne : f * ρ z / (2 * m₀) ≠ 0 := by positivity
  have hmu : HasDerivAt (wkbMu f ρ m₀)
      ((f * ρ' / (2 * m₀)) / (2 * Real.sqrt (f * ρ z / (2 * m₀)))) z :=
    hg.sqrt hg_ne
  have hmu_eq : (f * ρ' / (2 * m₀)) / (2 * Real.sqrt (f * ρ z / (2 * m₀))) =
      (ρ' / (2 * ρ z)) * wkbMu f ρ m₀ z := by
    have hsqrt_pos : 0 < Real.sqrt (f * ρ z / (2 * m₀)) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (f * ρ z / (2 * m₀)) ^ 2 = f * ρ z / (2 * m₀) :=
      Real.sq_sqrt (by positivity)
    rw [wkbMu_apply]
    field_simp [hsqrt_pos.ne', hρ_pos.ne', hm₀.ne']
    rw [hsq]
    field_simp [hm₀.ne']
  rw [hmu_eq] at hmu
  have hkap : HasDerivAt (wkbWaveNumber f ρ m₀)
      (((1 : ℂ) + I) * (((ρ' / (2 * ρ z)) * wkbMu f ρ m₀ z : ℝ) : ℂ)) z :=
    (hmu.ofReal_comp).const_mul ((1 : ℂ) + I)
  convert hkap using 1
  simp only [wkbWaveNumber_apply]
  push_cast
  ring

/-- WKB validity parameter identity
$\|\kappa'(z) / \kappa(z)^2\| = |\rho'(z) / \rho(z)| / (2 \|\kappa(z)\|)$. -/
theorem norm_wkbWaveNumber_deriv_div_sq {f m₀ ρ' z : ℝ} {ρ : ℝ → ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_pos : 0 < ρ z) (hρ : HasDerivAt ρ ρ' z) :
    ‖deriv (wkbWaveNumber f ρ m₀) z / (wkbWaveNumber f ρ m₀ z) ^ 2‖ =
      |ρ' / ρ z| / (2 * ‖wkbWaveNumber f ρ m₀ z‖) := by
  have hkap := wkbWaveNumber_deriv_ratio hf hm₀ hρ_pos hρ
  have hne : wkbWaveNumber f ρ m₀ z ≠ 0 := wkbWaveNumber_ne_zero hf hm₀ hρ_pos
  rw [hkap.deriv]
  have hdiv : (((ρ' / (2 * ρ z) : ℝ) : ℂ) * wkbWaveNumber f ρ m₀ z) /
      (wkbWaveNumber f ρ m₀ z) ^ 2 =
      ((ρ' / (2 * ρ z) : ℝ) : ℂ) / wkbWaveNumber f ρ m₀ z := by
    field_simp [hne]
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div]
  ring

/-! ### Phase integrals, WKB basis modes, and boundary-value solution -/

/-- Cumulative complex WKB phase integral $I(z) = \int_{-H}^z \kappa(s)\,\mathrm{d}s$. -/
@[expose] noncomputable def wkbPhaseIntegral (H f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) : ℂ :=
  ∫ s in (-H)..z, wkbWaveNumber f ρ m₀ s

/-- Unfolding lemma for `wkbPhaseIntegral`. -/
theorem wkbPhaseIntegral_def (H f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbPhaseIntegral H f ρ m₀ = fun z ↦ ∫ s in (-H)..z, wkbWaveNumber f ρ m₀ s :=
  rfl

/-- Evaluation lemma for `wkbPhaseIntegral`. -/
@[simp]
theorem wkbPhaseIntegral_apply (H f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) :
    wkbPhaseIntegral H f ρ m₀ z = ∫ s in (-H)..z, wkbWaveNumber f ρ m₀ s :=
  rfl

/-- At the ocean bottom $z = -H$, the cumulative phase integral vanishes: $I(-H) = 0$. -/
theorem wkbPhaseIntegral_bottom (H f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbPhaseIntegral H f ρ m₀ (-H) = 0 := by
  simp [wkbPhaseIntegral_apply]

private theorem continuous_wkbMu {f m₀ : ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (wkbMu f ρ m₀) :=
  ((continuous_const.mul hρ).div_const (2 * m₀)).sqrt

private theorem continuous_wkbWaveNumber {f m₀ : ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (wkbWaveNumber f ρ m₀) :=
  continuous_const.mul (continuous_ofReal.comp (continuous_wkbMu hρ))

/-- Derivative of the cumulative WKB phase integral: $I'(z) = \kappa(z)$. -/
theorem hasDerivAt_wkbPhaseIntegral (H f m₀ : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (z : ℝ) :
    HasDerivAt (wkbPhaseIntegral H f ρ m₀) (wkbWaveNumber f ρ m₀ z) z := by
  have hcont := continuous_wkbWaveNumber (f := f) (m₀ := m₀) hρ
  exact integral_hasDerivAt_right (hcont.intervalIntegrable (-H) z)
    (hcont.stronglyMeasurableAtFilter volume (nhds z)) hcont.continuousAt

/-- Total complex WKB phase across the bottom boundary layer
$J = I(-D) = \int_{-H}^{-D} \kappa(s)\,\mathrm{d}s$. -/
@[expose] noncomputable def wkbTotalPhase (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) : ℂ :=
  wkbPhaseIntegral H f ρ m₀ (-D)

/-- Unfolding lemma for `wkbTotalPhase`. -/
theorem wkbTotalPhase_def (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbTotalPhase H D f ρ m₀ = wkbPhaseIntegral H f ρ m₀ (-D) :=
  rfl

/-- Real part of `wkbTotalPhase` equals the integral of $\mu(s)$ over $[-H, -D]$. -/
theorem wkbTotalPhase_re_eq (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ)
    (hint : IntervalIntegrable (wkbWaveNumber f ρ m₀) volume (-H) (-D)) :
    (wkbTotalPhase H D f ρ m₀).re = ∫ s in (-H)..(-D), wkbMu f ρ m₀ s := by
  rw [wkbTotalPhase_def, wkbPhaseIntegral_apply]
  have h := Complex.reCLM.intervalIntegral_comp_comm hint
  simpa [wkbWaveNumber_re] using h.symm

/-- Positivity of $\mathrm{Re}(J)$ when $D < H$, $f > 0$, $\mathfrak{m} > 0$, and $\rho$ is
continuous and strictly positive on $[-H, -D]$. -/
theorem wkbTotalPhase_re_pos {H D f m₀ : ℝ} {ρ : ℝ → ℝ}
    (hD : D < H) (hf : 0 < f) (hm₀ : 0 < m₀)
    (hρ_cont : ContinuousOn ρ (Icc (-H) (-D)))
    (hρ_pos : ∀ z ∈ Icc (-H) (-D), 0 < ρ z) :
    0 < (wkbTotalPhase H D f ρ m₀).re := by
  have hlt : -H < -D := by linarith
  have hmu_cont : ContinuousOn (wkbMu f ρ m₀) (Icc (-H) (-D)) :=
    ((continuousOn_const.mul hρ_cont).div_const (2 * m₀)).sqrt
  have hkap_cont : ContinuousOn (wkbWaveNumber f ρ m₀) (Icc (-H) (-D)) :=
    continuousOn_const.mul (continuous_ofReal.comp_continuousOn hmu_cont)
  rw [wkbTotalPhase_re_eq H D f ρ m₀ (hkap_cont.intervalIntegrable_of_Icc hlt.le)]
  exact intervalIntegral.integral_pos hlt hmu_cont
    (fun z hz ↦ (wkbMu_pos hf hm₀ (hρ_pos z (Ioc_subset_Icc_self hz))).le)
    ⟨-D, ⟨by linarith, le_rfl⟩, wkbMu_pos hf hm₀ (hρ_pos (-D) ⟨by linarith, le_rfl⟩)⟩

/-- Positive WKB basis mode $U_+(z) = \kappa(z)^{-1/2} \exp(I(z))$. -/
@[expose] noncomputable def wkbBasisPlus (H f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) : ℂ :=
  (wkbWaveNumber f ρ m₀ z) ^ (-(1 : ℂ) / 2) * Complex.exp (wkbPhaseIntegral H f ρ m₀ z)

/-- Unfolding lemma for `wkbBasisPlus`. -/
theorem wkbBasisPlus_def (H f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbBasisPlus H f ρ m₀ = fun z ↦
      (wkbWaveNumber f ρ m₀ z) ^ (-(1 : ℂ) / 2) * Complex.exp (wkbPhaseIntegral H f ρ m₀ z) :=
  rfl

/-- Negative WKB basis mode $U_-(z) = \kappa(z)^{-1/2} \exp(-I(z))$. -/
@[expose] noncomputable def wkbBasisMinus (H f : ℝ) (ρ : ℝ → ℝ) (m₀ z : ℝ) : ℂ :=
  (wkbWaveNumber f ρ m₀ z) ^ (-(1 : ℂ) / 2) * Complex.exp (-wkbPhaseIntegral H f ρ m₀ z)

/-- Unfolding lemma for `wkbBasisMinus`. -/
theorem wkbBasisMinus_def (H f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) :
    wkbBasisMinus H f ρ m₀ = fun z ↦
      (wkbWaveNumber f ρ m₀ z) ^ (-(1 : ℂ) / 2) * Complex.exp (-wkbPhaseIntegral H f ρ m₀ z) :=
  rfl

/-- WKB approximation to the bottom boundary-layer velocity profile on $[-H, -D]$:
$U_{\mathrm{WKB}}(z) = U_D \left(\frac{\kappa(-D)}{\kappa(z)}\right)^{1/2}
\frac{\sinh(I(z))}{\sinh(J)}$. -/
@[expose] noncomputable def wkbBottomSolution
    (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) (UD : ℂ) (z : ℝ) : ℂ :=
  UD * (wkbWaveNumber f ρ m₀ (-D) / wkbWaveNumber f ρ m₀ z) ^ ((1 : ℂ) / 2) *
    (Complex.sinh (wkbPhaseIntegral H f ρ m₀ z) / Complex.sinh (wkbTotalPhase H D f ρ m₀))

/-- Unfolding lemma for `wkbBottomSolution`. -/
theorem wkbBottomSolution_def (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) (UD : ℂ) :
    wkbBottomSolution H D f ρ m₀ UD = fun z ↦
      UD * (wkbWaveNumber f ρ m₀ (-D) / wkbWaveNumber f ρ m₀ z) ^ ((1 : ℂ) / 2) *
        (Complex.sinh (wkbPhaseIntegral H f ρ m₀ z) / Complex.sinh (wkbTotalPhase H D f ρ m₀)) :=
  rfl

/-- Evaluation lemma for `wkbBottomSolution`. -/
@[simp]
theorem wkbBottomSolution_apply (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) (UD : ℂ) (z : ℝ) :
    wkbBottomSolution H D f ρ m₀ UD z =
      UD * (wkbWaveNumber f ρ m₀ (-D) / wkbWaveNumber f ρ m₀ z) ^ ((1 : ℂ) / 2) *
        (Complex.sinh (wkbPhaseIntegral H f ρ m₀ z) / Complex.sinh (wkbTotalPhase H D f ρ m₀)) :=
  rfl

private theorem mul_ofReal_cpow_of_pos {x : ℂ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (x * (r : ℂ)) ^ w = x ^ w * ((r : ℝ) : ℂ) ^ w := by
  have hmul : x * (r : ℂ) = (r : ℂ) * x := mul_comm _ _
  have hne : (r : ℂ) * x ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hx
  rw [hmul, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hx,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
    Complex.log_ofReal_mul hr hx, Complex.ofReal_log hr.le, add_mul, Complex.exp_add]
  ring

private theorem ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((r ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  have h : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_cpow hr]

private theorem ofReal_cpow_neg_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) = ((r ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  have h : (-(1 : ℂ) / 2) = ((-((1 : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_cpow hr]

private theorem wkbWaveNumber_cpow_eq {f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ : 0 < ρ z) (w : ℂ) :
    (wkbWaveNumber f ρ m₀ z) ^ w =
      ((1 : ℂ) + I) ^ w * ((wkbMu f ρ m₀ z : ℝ) : ℂ) ^ w :=
  mul_ofReal_cpow_of_pos one_add_I_ne_zero (wkbMu_pos hf hm₀ hρ) w

private theorem wkbWaveNumber_div_cpow_half {f m₀ : ℝ} {ρ : ℝ → ℝ} {z₁ z₂ : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ₁ : 0 < ρ z₁) (hρ₂ : 0 < ρ z₂) :
    (wkbWaveNumber f ρ m₀ z₁ / wkbWaveNumber f ρ m₀ z₂) ^ ((1 : ℂ) / 2) =
      (wkbWaveNumber f ρ m₀ z₁) ^ ((1 : ℂ) / 2) * (wkbWaveNumber f ρ m₀ z₂) ^ (-(1 : ℂ) / 2) := by
  have hμ₁ : 0 < wkbMu f ρ m₀ z₁ := wkbMu_pos hf hm₀ hρ₁
  have hμ₂ : 0 < wkbMu f ρ m₀ z₂ := wkbMu_pos hf hm₀ hρ₂
  have hdiv : wkbWaveNumber f ρ m₀ z₁ / wkbWaveNumber f ρ m₀ z₂ =
      ((wkbMu f ρ m₀ z₁ / wkbMu f ρ m₀ z₂ : ℝ) : ℂ) := by
    simp only [wkbWaveNumber_apply]
    push_cast
    field_simp [one_add_I_ne_zero]
  rw [hdiv, wkbWaveNumber_cpow_eq hf hm₀ hρ₁, wkbWaveNumber_cpow_eq hf hm₀ hρ₂]
  have h1I : ((1 : ℂ) + I) ^ ((1 : ℂ) / 2) * ((1 : ℂ) + I) ^ (-(1 : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ one_add_I_ne_zero]
    have h0 : (1 : ℂ) / 2 + -(1 : ℂ) / 2 = 0 := by norm_num
    rw [h0, Complex.cpow_zero]
  have hreal : ((wkbMu f ρ m₀ z₁ / wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      ((wkbMu f ρ m₀ z₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
        ((wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) := by
    rw [ofReal_cpow_half (div_nonneg hμ₁.le hμ₂.le),
      ofReal_cpow_half hμ₁.le, ofReal_cpow_neg_half hμ₂.le, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow hμ₁.le hμ₂.le, Real.rpow_neg hμ₂.le, div_eq_mul_inv]
  rw [hreal]
  calc
    ((wkbMu f ρ m₀ z₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * ((wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)
        = (((1 : ℂ) + I) ^ ((1 : ℂ) / 2) * ((1 : ℂ) + I) ^ (-(1 : ℂ) / 2)) *
            (((wkbMu f ρ m₀ z₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
              ((wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)) := by rw [h1I, one_mul]
    _ = ((1 : ℂ) + I) ^ ((1 : ℂ) / 2) * ((wkbMu f ρ m₀ z₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
          (((1 : ℂ) + I) ^ (-(1 : ℂ) / 2) *
            ((wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)) := by ring

private theorem complex_sinh_eq (w : ℂ) :
    Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 :=
  rfl

private theorem complex_sinh_re (w : ℂ) :
    (Complex.sinh w).re = Real.sinh w.re * Real.cos w.im := by
  rw [complex_sinh_eq]
  simp [Complex.exp_re, Real.sinh_eq]
  ring

private theorem complex_sinh_im (w : ℂ) :
    (Complex.sinh w).im = Real.cosh w.re * Real.sin w.im := by
  rw [complex_sinh_eq]
  simp [Complex.exp_im, Real.cosh_eq]
  ring

private theorem real_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private theorem real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private theorem real_sinh_lt_sinh {x y : ℝ} (hxy : x < y) : Real.sinh x < Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Representation of `wkbBottomSolution` as a linear combination of the WKB modes $U_+$ and $U_-$:
$U_{\mathrm{WKB}}(z) = a (U_+(z) - U_-(z))$ with $a = \frac{U_D \kappa(-D)^{1/2}}{2 \sinh(J)}$. -/
theorem wkbBottomSolution_eq_basis_comb {H D f m₀ : ℝ} {ρ : ℝ → ℝ} {UD : ℂ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_D : 0 < ρ (-D)) (hρ_z : 0 < ρ z) :
    wkbBottomSolution H D f ρ m₀ UD z =
      (UD * (wkbWaveNumber f ρ m₀ (-D)) ^ ((1 : ℂ) / 2) /
        (2 * Complex.sinh (wkbTotalPhase H D f ρ m₀))) *
        (wkbBasisPlus H f ρ m₀ z - wkbBasisMinus H f ρ m₀ z) := by
  rw [wkbBottomSolution_apply, wkbWaveNumber_div_cpow_half hf hm₀ hρ_D hρ_z,
    wkbBasisPlus_def, wkbBasisMinus_def, complex_sinh_eq]
  ring

/-- No-slip bottom boundary condition: $U_{\mathrm{WKB}}(-H) = 0$. -/
theorem wkbBottomSolution_bottom (H D f : ℝ) (ρ : ℝ → ℝ) (m₀ : ℝ) (UD : ℂ) :
    wkbBottomSolution H D f ρ m₀ UD (-H) = 0 := by
  simp [wkbBottomSolution_apply]

/-- Lower bound $\sinh(\mathrm{Re}(w)) \le \|\sinh(w)\|$ for $\mathrm{Re}(w) \ge 0$. -/
theorem norm_sinh_ge_sinh_re (w : ℂ) (hw : 0 ≤ w.re) :
    Real.sinh w.re ≤ ‖Complex.sinh w‖ := by
  have h1 : 0 ≤ Real.sinh w.re := real_sinh_nonneg hw
  have h2 : Real.sinh w.re ^ 2 ≤ ‖Complex.sinh w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, complex_sinh_re, complex_sinh_im]
    have hhyp : Real.cosh w.re ^ 2 - Real.sinh w.re ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq w.re
    have htrig : Real.sin w.im ^ 2 + Real.cos w.im ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq w.im
    nlinarith [sq_nonneg (Real.cosh w.re * Real.sin w.im),
      sq_nonneg (Real.sinh w.re * Real.sin w.im)]
  nlinarith [norm_nonneg (Complex.sinh w)]

/-- Non-vanishing of $\sinh(J)$ whenever $D < H$, $f > 0$, $\mathfrak{m} > 0$, and $\rho$ is
continuous and strictly positive on $[-H, -D]$. -/
theorem sinh_wkbTotalPhase_ne_zero {H D f m₀ : ℝ} {ρ : ℝ → ℝ}
    (hD : D < H) (hf : 0 < f) (hm₀ : 0 < m₀)
    (hρ_cont : ContinuousOn ρ (Icc (-H) (-D)))
    (hρ_pos : ∀ z ∈ Icc (-H) (-D), 0 < ρ z) :
    Complex.sinh (wkbTotalPhase H D f ρ m₀) ≠ 0 := by
  have hre := wkbTotalPhase_re_pos hD hf hm₀ hρ_cont hρ_pos
  have hsinh_pos : 0 < Real.sinh (wkbTotalPhase H D f ρ m₀).re := real_sinh_pos hre
  have hle := norm_sinh_ge_sinh_re (wkbTotalPhase H D f ρ m₀) hre.le
  intro h0
  rw [h0, norm_zero] at hle
  linarith

/-- Matching condition at the Ekman layer base $z = -D$: $U_{\mathrm{WKB}}(-D) = U_D$ whenever
$\kappa(-D) \neq 0$ and $\sinh(J) \neq 0$. -/
theorem wkbBottomSolution_ekmanDepth {H D f m₀ : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hkap : wkbWaveNumber f ρ m₀ (-D) ≠ 0)
    (hsinh : Complex.sinh (wkbTotalPhase H D f ρ m₀) ≠ 0) :
    wkbBottomSolution H D f ρ m₀ UD (-D) = UD := by
  rw [wkbBottomSolution_apply, ← wkbTotalPhase_def, div_self hkap,
    Complex.one_cpow, div_self hsinh]
  ring

/-- Matching condition $U_{\mathrm{WKB}}(-D) = U_D$ under positivity and continuity of $\rho$ on
$[-H, -D]$. -/
theorem wkbBottomSolution_ekmanDepth_of_pos {H D f m₀ : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hD : D < H) (hf : 0 < f) (hm₀ : 0 < m₀)
    (hρ_cont : ContinuousOn ρ (Icc (-H) (-D)))
    (hρ_pos : ∀ z ∈ Icc (-H) (-D), 0 < ρ z) :
    wkbBottomSolution H D f ρ m₀ UD (-D) = UD :=
  wkbBottomSolution_ekmanDepth
    (wkbWaveNumber_ne_zero hf hm₀ (hρ_pos (-D) ⟨by linarith, le_rfl⟩))
    (sinh_wkbTotalPhase_ne_zero hD hf hm₀ hρ_cont hρ_pos)

/-- Amplitude ratio identity $\left(\frac{\kappa(-D)}{\kappa(z)}\right)^{1/2} =
\left(\frac{\rho(-D)}{\rho(z)}\right)^{1/4}$. -/
theorem wkbBottomSolution_eq_rpow_rho {D f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_z : 0 < ρ z) (hρ_D : 0 < ρ (-D)) :
    (wkbWaveNumber f ρ m₀ (-D) / wkbWaveNumber f ρ m₀ z) ^ ((1 : ℂ) / 2) =
      (((ρ (-D) / ρ z) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
  have hdiv : wkbWaveNumber f ρ m₀ (-D) / wkbWaveNumber f ρ m₀ z =
      ((wkbMu f ρ m₀ (-D) / wkbMu f ρ m₀ z : ℝ) : ℂ) := by
    simp only [wkbWaveNumber_apply]
    push_cast
    field_simp [one_add_I_ne_zero]
  have hmu_div : wkbMu f ρ m₀ (-D) / wkbMu f ρ m₀ z = (ρ (-D) / ρ z) ^ ((1 : ℝ) / 2) := by
    rw [wkbMu_apply, wkbMu_apply, ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow]
    congr 1
    field_simp [hf.ne', hm₀.ne', hρ_z.ne']
  rw [hdiv, hmu_div, ofReal_cpow_half (Real.rpow_nonneg (by positivity) _)]
  congr 1
  rw [← Real.rpow_mul (by positivity)]
  norm_num

/-- Density form of `wkbBottomSolution`:
$U_{\mathrm{WKB}}(z) = U_D \left(\frac{\rho(-D)}{\rho(z)}\right)^{1/4}
\frac{\sinh(I(z))}{\sinh(J)}$. -/
theorem wkbBottomSolution_eq_density {H D f m₀ : ℝ} {ρ : ℝ → ℝ} {UD : ℂ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_z : 0 < ρ z) (hρ_D : 0 < ρ (-D)) :
    wkbBottomSolution H D f ρ m₀ UD z =
      UD * (((ρ (-D) / ρ z) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        (Complex.sinh (wkbPhaseIntegral H f ρ m₀ z) / Complex.sinh (wkbTotalPhase H D f ρ m₀)) := by
  rw [wkbBottomSolution_apply, wkbBottomSolution_eq_rpow_rho hf hm₀ hρ_z hρ_D]

/-! ### Derivative formula, hyperbolic tangent bound, and bottom stress evaluation -/

private theorem wkbWaveNumber_mem_slitPlane {f m₀ : ℝ} {ρ : ℝ → ℝ} {z : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ : 0 < ρ z) :
    wkbWaveNumber f ρ m₀ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [wkbWaveNumber_re]
  exact wkbMu_pos hf hm₀ hρ

private theorem cpow_neg_half_mul_self {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(1 : ℂ) / 2) * w = w ^ ((1 : ℂ) / 2) := by
  conv_lhs => rhs; rw [← Complex.cpow_one w]
  rw [← Complex.cpow_add _ _ hw]
  congr 1
  norm_num

/-- Exact derivative of the WKB bottom-layer profile (Section 3, Eq. (26),
`manuscript.tex:313-317`):
$U_{\mathrm{WKB}}'(z) = \frac{U_D \kappa(-D)^{1/2}}{\sinh(J)}
\left(\kappa(z)^{1/2}\cosh(I(z)) - \frac{1}{2}\kappa(z)^{-3/2}\kappa'(z)\sinh(I(z))\right)$. -/
theorem hasDerivAt_wkbBottomSolution {H D f m₀ ρ' z : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_cont : Continuous ρ)
    (hρ_pos_D : 0 < ρ (-D)) (hρ_pos_z : 0 < ρ z) (hρ_deriv : HasDerivAt ρ ρ' z) :
    HasDerivAt (wkbBottomSolution H D f ρ m₀ UD)
      ((UD * (wkbWaveNumber f ρ m₀ (-D)) ^ ((1 : ℂ) / 2) /
          Complex.sinh (wkbTotalPhase H D f ρ m₀)) *
        ((wkbWaveNumber f ρ m₀ z) ^ ((1 : ℂ) / 2) * Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) -
          (1 / 2 : ℂ) * (wkbWaveNumber f ρ m₀ z) ^ (-(3 : ℂ) / 2) *
            (((ρ' / (2 * ρ z) : ℝ) : ℂ) * wkbWaveNumber f ρ m₀ z) *
            Complex.sinh (wkbPhaseIntegral H f ρ m₀ z))) z := by
  let κ : ℝ → ℂ := wkbWaveNumber f ρ m₀
  let κ' : ℂ := ((ρ' / (2 * ρ z) : ℝ) : ℂ) * κ z
  let c : ℂ := UD * (κ (-D)) ^ ((1 : ℂ) / 2) / Complex.sinh (wkbTotalPhase H D f ρ m₀)
  have hκ_deriv : HasDerivAt (wkbWaveNumber f ρ m₀) κ' z :=
    wkbWaveNumber_deriv_ratio hf hm₀ hρ_pos_z hρ_deriv
  have hκ_slit : wkbWaveNumber f ρ m₀ z ∈ Complex.slitPlane :=
    wkbWaveNumber_mem_slitPlane hf hm₀ hρ_pos_z
  have hκ_ne : κ z ≠ 0 := wkbWaveNumber_ne_zero hf hm₀ hρ_pos_z
  have hcpow_id : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 : ℂ) / 2))
      ((-(1 : ℂ) / 2) * (κ z) ^ (-(1 : ℂ) / 2 - 1) * 1) (κ z) :=
    (hasDerivAt_id (κ z)).cpow_const hκ_slit
  have hcpow : HasDerivAt (fun s ↦ (κ s) ^ (-(1 : ℂ) / 2))
      ((-(1 : ℂ) / 2) * (κ z) ^ (-(1 : ℂ) / 2 - 1) * κ') z := by
    simpa [Function.comp_def] using hcpow_id.comp z hκ_deriv
  have hI : HasDerivAt (wkbPhaseIntegral H f ρ m₀) (κ z) z :=
    hasDerivAt_wkbPhaseIntegral H f m₀ hρ_cont z
  have hsinh_at : HasDerivAt Complex.sinh (Complex.cosh (wkbPhaseIntegral H f ρ m₀ z))
      (wkbPhaseIntegral H f ρ m₀ z) := by
    set w := wkbPhaseIntegral H f ρ m₀ z
    have h1 := ((Complex.hasDerivAt_exp w).sub
      ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
    convert h1 using 1
    · ext x
      rfl
    · have hcosh_eq : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 := rfl
      rw [hcosh_eq]
      ring
  have hsinh : HasDerivAt (fun s ↦ Complex.sinh (wkbPhaseIntegral H f ρ m₀ s))
      (Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) * κ z) z :=
    hsinh_at.comp z hI
  have hprod : HasDerivAt
      (fun s ↦ c * ((κ s) ^ (-(1 : ℂ) / 2) * Complex.sinh (wkbPhaseIntegral H f ρ m₀ s)))
      (c * (((-(1 : ℂ) / 2) * (κ z) ^ (-(1 : ℂ) / 2 - 1) * κ') *
        Complex.sinh (wkbPhaseIntegral H f ρ m₀ z) +
        (κ z) ^ (-(1 : ℂ) / 2) * (Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) * κ z))) z :=
    (hcpow.mul hsinh).const_mul c
  have hev : ∀ᶠ s in nhds z,
      wkbBottomSolution H D f ρ m₀ UD s =
        c * ((κ s) ^ (-(1 : ℂ) / 2) * Complex.sinh (wkbPhaseIntegral H f ρ m₀ s)) := by
    filter_upwards [(isOpen_lt continuous_const hρ_cont).mem_nhds hρ_pos_z] with s hs
    rw [wkbBottomSolution_apply, wkbWaveNumber_div_cpow_half hf hm₀ hρ_pos_D hs]
    dsimp only [c, κ]
    ring
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : -(1 : ℂ) / 2 - 1 = -(3 : ℂ) / 2 := by norm_num
  have hmul : (κ z) ^ (-(1 : ℂ) / 2) * (Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) * κ z) =
      (κ z) ^ ((1 : ℂ) / 2) * Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) := by
    calc
      (κ z) ^ (-(1 : ℂ) / 2) * (Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) * κ z)
          = ((κ z) ^ (-(1 : ℂ) / 2) * κ z) * Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) := by
              ring
      _ = (κ z) ^ ((1 : ℂ) / 2) * Complex.cosh (wkbPhaseIntegral H f ρ m₀ z) := by
              rw [cpow_neg_half_mul_self hκ_ne]
  rw [hexp, hmul]
  dsimp only [c, κ, κ']
  ring

private theorem complex_cosh_eq (w : ℂ) :
    Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 :=
  rfl

private theorem complex_cosh_re (w : ℂ) :
    (Complex.cosh w).re = Real.cosh w.re * Real.cos w.im := by
  rw [complex_cosh_eq]
  simp [Complex.exp_re, Real.cosh_eq]
  ring

private theorem complex_cosh_im (w : ℂ) :
    (Complex.cosh w).im = Real.sinh w.re * Real.sin w.im := by
  rw [complex_cosh_eq]
  simp [Complex.exp_im, Real.sinh_eq]
  ring

private theorem norm_sinh_sq_eq (w : ℂ) :
    ‖Complex.sinh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, complex_sinh_re, complex_sinh_im]
  have hhyp : Real.cosh w.re ^ 2 - Real.sinh w.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w.re
  have htrig : Real.sin w.im ^ 2 + Real.cos w.im ^ 2 = 1 := Real.sin_sq_add_cos_sq w.im
  linear_combination (Real.sin w.im ^ 2) * hhyp + (Real.sinh w.re ^ 2) * htrig

private theorem norm_cosh_sq_eq (w : ℂ) :
    ‖Complex.cosh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, complex_cosh_re, complex_cosh_im]
  have hhyp : Real.cosh w.re ^ 2 - Real.sinh w.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w.re
  have htrig : Real.sin w.im ^ 2 + Real.cos w.im ^ 2 = 1 := Real.sin_sq_add_cos_sq w.im
  linear_combination (Real.cos w.im ^ 2) * hhyp + (Real.sinh w.re ^ 2) * htrig

/-- Sharp bound $\|\tanh(w)\| \le 1$ whenever $\sin^2(\mathrm{Im} w) \le
\cos^2(\mathrm{Im} w)$. -/
theorem norm_tanh_le_one {w : ℂ} (hw : Real.sin w.im ^ 2 ≤ Real.cos w.im ^ 2) :
    ‖Complex.tanh w‖ ≤ 1 := by
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  have hsq : ‖Complex.sinh w‖ ^ 2 ≤ ‖Complex.cosh w‖ ^ 2 := by
    rw [norm_sinh_sq_eq, norm_cosh_sq_eq]
    linarith
  nlinarith [norm_nonneg (Complex.sinh w), norm_nonneg (Complex.cosh w)]

/-- Unconditional hyperbolic cotangent bound $\|\tanh(w)\| \le \cosh(\mathrm{Re} w) /
\sinh(\mathrm{Re} w)$ for $\mathrm{Re}(w) > 0$. -/
theorem norm_tanh_le_coth_re {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.tanh w‖ ≤ Real.cosh w.re / Real.sinh w.re := by
  have hsinh_pos : 0 < Real.sinh w.re := real_sinh_pos hw
  have hcosh_pos : 0 < Real.cosh w.re := Real.cosh_pos w.re
  have hhyp : Real.cosh w.re ^ 2 - Real.sinh w.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w.re
  have htrig : Real.sin w.im ^ 2 + Real.cos w.im ^ 2 = 1 := Real.sin_sq_add_cos_sq w.im
  have hnum : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
    have hsq : ‖Complex.sinh w‖ ^ 2 ≤ Real.cosh w.re ^ 2 := by
      rw [norm_sinh_sq_eq]
      nlinarith [sq_nonneg (Real.cos w.im)]
    nlinarith [norm_nonneg (Complex.sinh w)]
  have hden : Real.sinh w.re ≤ ‖Complex.cosh w‖ := by
    have hsq : Real.sinh w.re ^ 2 ≤ ‖Complex.cosh w‖ ^ 2 := by
      rw [norm_cosh_sq_eq]
      nlinarith [sq_nonneg (Real.cos w.im)]
    nlinarith [norm_nonneg (Complex.cosh w)]
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
  exact div_le_div₀ hcosh_pos.le hnum hsinh_pos hden

/-- Counterexample to the unrestricted complex inequality $|\tanh(I(z))| \le 1$ in Section 3
(`manuscript.tex`, lines 319–323): at $w = (1 + \mathrm{i})\frac{\pi}{2}$ (which arises from
$I(z) = \int_{-H}^z (1 + \mathrm{i})\mu(s)\,\mathrm{d}s$ when $\int_{-H}^z \mu(s)\,\mathrm{d}s =
\pi/2$), one has $\mathrm{Re}(w) = \pi/2 > 0$ yet $\|\tanh(w)\| > 1$. -/
theorem norm_tanh_gt_one_at_half_pi :
    1 < ‖Complex.tanh (((1 : ℂ) + Complex.I) * ((Real.pi / 2 : ℝ) : ℂ))‖ := by
  set w : ℂ := ((1 : ℂ) + Complex.I) * ((Real.pi / 2 : ℝ) : ℂ)
  have hw_re : w.re = Real.pi / 2 := by simp [w]
  have hw_im : w.im = Real.pi / 2 := by simp [w]
  have hre_pos : 0 < w.re := by rw [hw_re]; positivity
  have hsinh_pos : 0 < Real.sinh w.re := real_sinh_pos hre_pos
  have hcosh_ne : Complex.cosh w ≠ 0 := by
    intro h0
    have hsq : ‖Complex.cosh w‖ ^ 2 = 0 := by simp [h0]
    rw [norm_cosh_sq_eq, hw_im, Real.cos_pi_div_two] at hsq
    nlinarith [sq_pos_of_pos hsinh_pos]
  have hsq_lt : ‖Complex.cosh w‖ ^ 2 < ‖Complex.sinh w‖ ^ 2 := by
    rw [norm_cosh_sq_eq, norm_sinh_sq_eq, hw_im, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith
  have hlt : ‖Complex.cosh w‖ < ‖Complex.sinh w‖ := by
    nlinarith [norm_nonneg (Complex.cosh w), norm_nonneg (Complex.sinh w)]
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
  exact (one_lt_div (norm_pos_iff.mpr hcosh_ne)).mpr hlt

private theorem wkb_subleading_ratio_eq {κ κ' w : ℂ} (hκ : κ ≠ 0) :
    ((1 / 2 : ℂ) * κ ^ (-(3 : ℂ) / 2) * κ' * Complex.sinh w) /
        (κ ^ ((1 : ℂ) / 2) * Complex.cosh w) =
      (κ' / (2 * κ ^ 2)) * Complex.tanh w := by
  have hcpow : κ ^ (-(3 : ℂ) / 2) / κ ^ ((1 : ℂ) / 2) = (κ ^ 2)⁻¹ := by
    rw [← Complex.cpow_sub _ _ hκ]
    have hexp : -(3 : ℂ) / 2 - (1 : ℂ) / 2 = -(2 : ℂ) := by norm_num
    rw [hexp, Complex.cpow_neg, Complex.cpow_two]
  rw [Complex.tanh_eq_sinh_div_cosh]
  calc
    ((1 / 2 : ℂ) * κ ^ (-(3 : ℂ) / 2) * κ' * Complex.sinh w) /
        (κ ^ ((1 : ℂ) / 2) * Complex.cosh w)
        = (1 / 2 : ℂ) * (κ ^ (-(3 : ℂ) / 2) / κ ^ ((1 : ℂ) / 2)) * κ' *
            (Complex.sinh w / Complex.cosh w) := by ring
    _ = (1 / 2 : ℂ) * (κ ^ 2)⁻¹ * κ' * (Complex.sinh w / Complex.cosh w) := by rw [hcpow]
    _ = (κ' / (2 * κ ^ 2)) * (Complex.sinh w / Complex.cosh w) := by ring

/-- Relative bound on the subleading WKB prefactor derivative term when
$\sin^2(\mathrm{Im} w) \le \cos^2(\mathrm{Im} w)$:
$\left\|\frac{\frac{1}{2}\kappa^{-3/2}\kappa'\sinh(w)}{\kappa^{1/2}\cosh(w)}\right\| \le
\left\|\frac{\kappa'}{2\kappa^2}\right\|$. -/
theorem wkb_subleading_term_ratio_bound {κ κ' w : ℂ} (hκ : κ ≠ 0)
    (hw : Real.sin w.im ^ 2 ≤ Real.cos w.im ^ 2) :
    ‖((1 / 2 : ℂ) * κ ^ (-(3 : ℂ) / 2) * κ' * Complex.sinh w) /
        (κ ^ ((1 : ℂ) / 2) * Complex.cosh w)‖ ≤
      ‖κ' / (2 * κ ^ 2)‖ := by
  rw [wkb_subleading_ratio_eq hκ, norm_mul]
  calc
    ‖κ' / (2 * κ ^ 2)‖ * ‖Complex.tanh w‖ ≤ ‖κ' / (2 * κ ^ 2)‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_tanh_le_one hw) (norm_nonneg _)
    _ = ‖κ' / (2 * κ ^ 2)‖ := mul_one _

/-- Unconditional relative bound on the subleading WKB prefactor derivative term for
$\mathrm{Re}(w) > 0$. -/
theorem wkb_subleading_term_ratio_bound_of_re_pos {κ κ' w : ℂ} (hκ : κ ≠ 0) (hw : 0 < w.re) :
    ‖((1 / 2 : ℂ) * κ ^ (-(3 : ℂ) / 2) * κ' * Complex.sinh w) /
        (κ ^ ((1 : ℂ) / 2) * Complex.cosh w)‖ ≤
      ‖κ' / (2 * κ ^ 2)‖ * (Real.cosh w.re / Real.sinh w.re) := by
  rw [wkb_subleading_ratio_eq hκ, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_tanh_le_coth_re hw) (norm_nonneg _)

/-- Direct counterexample to the unrestricted subleading-term ratio inequality in Section 3
(`manuscript.tex`, lines 319–323): whenever $\kappa \neq 0$, $\kappa' \neq 0$, and
$w = (1 + \mathrm{i})\frac{\pi}{2}$, the subleading ratio strictly exceeds
$\|\kappa' / (2\kappa^2)\|$. -/
theorem wkb_subleading_term_ratio_counterexample {κ κ' : ℂ} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) :
    ‖κ' / (2 * κ ^ 2)‖ <
      ‖((1 / 2 : ℂ) * κ ^ (-(3 : ℂ) / 2) * κ' *
          Complex.sinh (((1 : ℂ) + Complex.I) * ((Real.pi / 2 : ℝ) : ℂ))) /
        (κ ^ ((1 : ℂ) / 2) *
          Complex.cosh (((1 : ℂ) + Complex.I) * ((Real.pi / 2 : ℝ) : ℂ)))‖ := by
  rw [wkb_subleading_ratio_eq hκ, norm_mul]
  have hpos : 0 < ‖κ' / (2 * κ ^ 2)‖ := by
    rw [norm_pos_iff]
    exact div_ne_zero hκ' (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ))
  calc
    ‖κ' / (2 * κ ^ 2)‖ = ‖κ' / (2 * κ ^ 2)‖ * 1 := (mul_one _).symm
    _ < ‖κ' / (2 * κ ^ 2)‖ *
          ‖Complex.tanh (((1 : ℂ) + Complex.I) * ((Real.pi / 2 : ℝ) : ℂ))‖ :=
        mul_lt_mul_of_pos_left norm_tanh_gt_one_at_half_pi hpos

private theorem one_add_I_eq_polar :
    ((1 : ℂ) + I) = (Real.sqrt 2 : ℝ) * Complex.exp ((Real.pi / 4 : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  calc
    ((1 : ℂ) + I) = (1 : ℂ) + (1 : ℂ) * I := by ring
    _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) +
          (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) * I := by rw [hsq]; ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) *
          (((Real.sqrt 2 : ℝ) : ℂ) / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 2 * I) := by ring

private theorem one_add_I_sq_cpow_half :
    (((1 : ℂ) + I) ^ 2) ^ ((1 : ℂ) / 2) =
      ((1 : ℂ) + I) ^ ((1 : ℂ) / 2) * ((1 : ℂ) + I) ^ ((1 : ℂ) / 2) := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr h2_pos
  have hexp_ne : ∀ θ : ℝ, Complex.exp ((θ : ℝ) * I) ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hsq_polar : ((1 : ℂ) + I) ^ 2 = (2 : ℝ) * Complex.exp ((Real.pi / 2 : ℝ) * I) := by
    rw [one_add_I_eq_polar, mul_pow, ← Complex.exp_nat_mul]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℝ) := by
      exact_mod_cast Real.sq_sqrt h2_pos.le
    rw [h2]
    congr 2
    push_cast
    ring
  have hlog_pi2 : Complex.log (Complex.exp ((Real.pi / 2 : ℝ) * I)) = (Real.pi / 2 : ℝ) * I := by
    apply Complex.log_exp
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hlog_pi4 : Complex.log (Complex.exp ((Real.pi / 4 : ℝ) * I)) = (Real.pi / 4 : ℝ) * I := by
    apply Complex.log_exp
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have h1 : (((1 : ℂ) + I) ^ 2) ^ ((1 : ℂ) / 2) =
      ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi / 4 : ℝ) * I) := by
    rw [hsq_polar, mul_comm ((2 : ℝ) : ℂ), mul_ofReal_cpow_of_pos (hexp_ne _) h2_pos,
      Complex.cpow_def_of_ne_zero (hexp_ne _), hlog_pi2]
    have harg : ((Real.pi / 2 : ℝ) * I) * ((1 : ℂ) / 2) = (Real.pi / 4 : ℝ) * I := by
      push_cast; ring
    rw [harg, mul_comm]
  have h2 : ((1 : ℂ) + I) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi / 8 : ℝ) * I) := by
    rw [one_add_I_eq_polar, mul_comm ((Real.sqrt 2 : ℝ) : ℂ),
      mul_ofReal_cpow_of_pos (hexp_ne _) hsqrt_pos,
      Complex.cpow_def_of_ne_zero (hexp_ne _), hlog_pi4]
    have harg : ((Real.pi / 4 : ℝ) * I) * ((1 : ℂ) / 2) = (Real.pi / 8 : ℝ) * I := by
      push_cast; ring
    rw [harg, mul_comm]
  rw [h1, h2]
  have hsqrt_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
      ((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [ofReal_cpow_half hsqrt_pos.le, ofReal_cpow_half h2_pos.le, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.mul_rpow hsqrt_pos.le hsqrt_pos.le, Real.mul_self_sqrt h2_pos.le]
  have hexp_sq : Complex.exp ((Real.pi / 8 : ℝ) * I) * Complex.exp ((Real.pi / 8 : ℝ) * I) =
      Complex.exp ((Real.pi / 4 : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi / 4 : ℝ) * I)
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
            (Complex.exp ((Real.pi / 8 : ℝ) * I) * Complex.exp ((Real.pi / 8 : ℝ) * I)) := by
              rw [hsqrt_sq, hexp_sq]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi / 8 : ℝ) * I) *
          (((Real.sqrt 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp ((Real.pi / 8 : ℝ) * I)) := by
            ring

private theorem wkbWaveNumber_mul_cpow_half {f m₀ : ℝ} {ρ : ℝ → ℝ} {z₁ z₂ : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ₁ : 0 < ρ z₁) (hρ₂ : 0 < ρ z₂) :
    (wkbWaveNumber f ρ m₀ z₁ * wkbWaveNumber f ρ m₀ z₂) ^ ((1 : ℂ) / 2) =
      (wkbWaveNumber f ρ m₀ z₁) ^ ((1 : ℂ) / 2) * (wkbWaveNumber f ρ m₀ z₂) ^ ((1 : ℂ) / 2) := by
  have hμ₁ : 0 < wkbMu f ρ m₀ z₁ := wkbMu_pos hf hm₀ hρ₁
  have hμ₂ : 0 < wkbMu f ρ m₀ z₂ := wkbMu_pos hf hm₀ hρ₂
  have hsq_ne : ((1 : ℂ) + I) ^ 2 ≠ 0 := pow_ne_zero 2 one_add_I_ne_zero
  have hprod : wkbWaveNumber f ρ m₀ z₁ * wkbWaveNumber f ρ m₀ z₂ =
      ((1 : ℂ) + I) ^ 2 * ((wkbMu f ρ m₀ z₁ * wkbMu f ρ m₀ z₂ : ℝ) : ℂ) := by
    simp only [wkbWaveNumber_apply]
    push_cast
    ring
  rw [hprod, mul_ofReal_cpow_of_pos hsq_ne (mul_pos hμ₁ hμ₂), one_add_I_sq_cpow_half,
    wkbWaveNumber_cpow_eq hf hm₀ hρ₁, wkbWaveNumber_cpow_eq hf hm₀ hρ₂]
  have hreal : ((wkbMu f ρ m₀ z₁ * wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      ((wkbMu f ρ m₀ z₁ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
        ((wkbMu f ρ m₀ z₂ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [ofReal_cpow_half (mul_nonneg hμ₁.le hμ₂.le),
      ofReal_cpow_half hμ₁.le, ofReal_cpow_half hμ₂.le, ← Complex.ofReal_mul]
    congr 1
    rw [Real.mul_rpow hμ₁.le hμ₂.le]
  rw [hreal]
  ring

/-- Exact bottom boundary derivative $U_{\mathrm{WKB}}'(-H)$ (Section 3, Eq. (28),
`manuscript.tex:329-333`): because $\sinh(I(-H)) = \sinh(0) = 0$, the subleading $\kappa'(-H)$
term vanishes identically. -/
theorem deriv_wkbBottomSolution_bottom {H D f m₀ ρ' : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_cont : Continuous ρ)
    (hρ_pos_H : 0 < ρ (-H)) (hρ_pos_D : 0 < ρ (-D))
    (hρ_deriv : HasDerivAt ρ ρ' (-H)) :
    deriv (wkbBottomSolution H D f ρ m₀ UD) (-H) =
      UD * (wkbWaveNumber f ρ m₀ (-H) * wkbWaveNumber f ρ m₀ (-D)) ^ ((1 : ℂ) / 2) /
        Complex.sinh (wkbTotalPhase H D f ρ m₀) := by
  have hd := hasDerivAt_wkbBottomSolution (H := H) (D := D) (UD := UD)
    hf hm₀ hρ_cont hρ_pos_D hρ_pos_H hρ_deriv
  rw [hd.deriv, wkbPhaseIntegral_bottom, Complex.sinh_zero, Complex.cosh_zero,
    wkbWaveNumber_mul_cpow_half hf hm₀ hρ_pos_H hρ_pos_D]
  ring

/-- Density form of the exact bottom boundary derivative (Section 3, Eq. (28),
`manuscript.tex:329-333`):
$U_{\mathrm{WKB}}'(-H) = U_D \left(\frac{\mathrm{i} f}{\mathfrak{m}}\right)^{1/2}
\frac{(\rho(-H)\rho(-D))^{1/4}}{\sinh(J)}$. -/
theorem deriv_wkbBottomSolution_bottom_eq_density {H D f m₀ ρ' : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_cont : Continuous ρ)
    (hρ_pos_H : 0 < ρ (-H)) (hρ_pos_D : 0 < ρ (-D))
    (hρ_deriv : HasDerivAt ρ ρ' (-H)) :
    deriv (wkbBottomSolution H D f ρ m₀ UD) (-H) =
      UD * (I * (f : ℂ) / (m₀ : ℂ)) ^ ((1 : ℂ) / 2) *
        (((ρ (-H) * ρ (-D)) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) /
        Complex.sinh (wkbTotalPhase H D f ρ m₀) := by
  rw [deriv_wkbBottomSolution_bottom hf hm₀ hρ_cont hρ_pos_H hρ_pos_D hρ_deriv]
  have hm₀_ne : (m₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm₀.ne'
  have hifm_ne : I * (f : ℂ) / (m₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hf.ne')) hm₀_ne
  have h1 : ((1 : ℂ) + I) ^ 2 = 2 * I := by
    calc
      ((1 : ℂ) + I) ^ 2 = 1 + 2 * I + I ^ 2 := by ring
      _ = 1 + 2 * I + (-1) := by rw [I_sq]
      _ = 2 * I := by ring
  have hmu_prod : wkbMu f ρ m₀ (-H) * wkbMu f ρ m₀ (-D) =
      (f / (2 * m₀)) * Real.sqrt (ρ (-H) * ρ (-D)) := by
    rw [wkbMu_apply, wkbMu_apply, ← Real.sqrt_mul (by positivity)]
    have hrad : (f * ρ (-H) / (2 * m₀)) * (f * ρ (-D) / (2 * m₀)) =
        (f / (2 * m₀)) ^ 2 * (ρ (-H) * ρ (-D)) := by ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hprod : wkbWaveNumber f ρ m₀ (-H) * wkbWaveNumber f ρ m₀ (-D) =
      (I * (f : ℂ) / (m₀ : ℂ)) * ((Real.sqrt (ρ (-H) * ρ (-D)) : ℝ) : ℂ) := by
    rw [wkbWaveNumber_apply, wkbWaveNumber_apply]
    calc
      (((1 : ℂ) + I) * (wkbMu f ρ m₀ (-H) : ℂ)) * (((1 : ℂ) + I) * (wkbMu f ρ m₀ (-D) : ℂ))
          = ((1 : ℂ) + I) ^ 2 * ((wkbMu f ρ m₀ (-H) * wkbMu f ρ m₀ (-D) : ℝ) : ℂ) := by
              push_cast; ring
      _ = (2 * I) * (((f / (2 * m₀)) * Real.sqrt (ρ (-H) * ρ (-D)) : ℝ) : ℂ) := by
              rw [h1, hmu_prod]
      _ = (I * (f : ℂ) / (m₀ : ℂ)) * ((Real.sqrt (ρ (-H) * ρ (-D)) : ℝ) : ℂ) := by
              push_cast; field_simp [hm₀_ne]
  have hsqrt_pos : 0 < Real.sqrt (ρ (-H) * ρ (-D)) := Real.sqrt_pos.mpr (by positivity)
  rw [hprod, mul_ofReal_cpow_of_pos hifm_ne hsqrt_pos]
  have hrpow : ((Real.sqrt (ρ (-H) * ρ (-D)) : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      (((ρ (-H) * ρ (-D)) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [ofReal_cpow_half hsqrt_pos.le, Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrpow]
  ring

/-! ### Bottom stress bound, Ekman transport orthogonality error, and specializations -/

/-- Upper bound on the bottom shear norm $\|U_{\mathrm{WKB}}'(-H)\|$ in terms of
$\mathrm{Re}(J)$. -/
theorem norm_deriv_wkbBottomSolution_bottom_le {H D f m₀ ρ' : ℝ} {ρ : ℝ → ℝ} {UD : ℂ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ_cont : Continuous ρ)
    (hρ_pos_H : 0 < ρ (-H)) (hρ_pos_D : 0 < ρ (-D))
    (hρ_deriv : HasDerivAt ρ ρ' (-H))
    (hJ_re : 0 < (wkbTotalPhase H D f ρ m₀).re) :
    ‖deriv (wkbBottomSolution H D f ρ m₀ UD) (-H)‖ ≤
      ‖UD‖ * Real.sqrt (f / m₀) * ((ρ (-H) * ρ (-D)) ^ ((1 : ℝ) / 4)) /
        Real.sinh (wkbTotalPhase H D f ρ m₀).re := by
  rw [deriv_wkbBottomSolution_bottom_eq_density hf hm₀ hρ_cont hρ_pos_H hρ_pos_D hρ_deriv,
    norm_div, norm_mul, norm_mul]
  have hifm_ne : I * (f : ℂ) / (m₀ : ℂ) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hf.ne'))
      (ofReal_ne_zero.mpr hm₀.ne')
  have hnorm_ifm : ‖(I * (f : ℂ) / (m₀ : ℂ)) ^ ((1 : ℂ) / 2)‖ = Real.sqrt (f / m₀) := by
    rw [Complex.norm_cpow_of_ne_zero hifm_ne, norm_div, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hf.le,
      Complex.norm_real, Real.norm_of_nonneg hm₀.le, Real.sqrt_eq_rpow]
    have him : (((1 : ℂ) / 2)).im = 0 := by norm_num
    have hre : (((1 : ℂ) / 2)).re = (1 : ℝ) / 2 := by norm_num
    rw [him, mul_zero, Real.exp_zero, div_one, hre]
  have hnorm_rho : ‖(((ρ (-H) * ρ (-D)) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)‖ =
      (ρ (-H) * ρ (-D)) ^ ((1 : ℝ) / 4) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [hnorm_ifm, hnorm_rho]
  have hsinh_pos : 0 < Real.sinh (wkbTotalPhase H D f ρ m₀).re := real_sinh_pos hJ_re
  exact div_le_div_of_nonneg_left (by positivity) hsinh_pos
    (norm_sinh_ge_sinh_re _ hJ_re.le)

/-- Upper bound on the deviation of the Ekman transport $\mathrm{M_E}$ from perpendicularity to
the wind stress $\boldsymbol{\tau} = (\tau_x, \tau_y)$ in terms of the bottom velocity gradient
$U'(-H) = u'(-H) + \mathrm{i} v'(-H)$. -/
theorem ekmanTransport_inner_windStress_bound {H f τx τy : ℝ} (hf : f ≠ 0) (hH : 0 < H)
    {m ρ u v : ℝ → ℝ}
    (hm : 0 ≤ m (-H))
    (hsol : IsRealEkmanSolution H f m ρ u v)
    (hsurf_x : m 0 * deriv u 0 = τx) (hsurf_y : m 0 * deriv v 0 = τy)
    (hcont_mu' : ContinuousOn (fun z ↦ m z * deriv u z) (Icc (-H) 0))
    (hcont_mv' : ContinuousOn (fun z ↦ m z * deriv v z) (Icc (-H) 0))
    (hint_u : IntervalIntegrable (fun z ↦ ρ z * u z) volume (-H) 0)
    (hint_v : IntervalIntegrable (fun z ↦ ρ z * v z) volume (-H) 0) :
    |(ekmanTransportReal H ρ u v).1 * τx + (ekmanTransportReal H ρ u v).2 * τy| ≤
      (m (-H) / |f|) * ‖complexVelocity (deriv u) (deriv v) (-H)‖ *
        ‖complexWindStress τx τy‖ := by
  rw [ekmanTransport_inner_windStress hf hH hsol hsurf_x hsurf_y hcont_mu' hcont_mv' hint_u hint_v,
    abs_mul, abs_neg, abs_div, abs_of_nonneg hm]
  have him : deriv v (-H) * τx - deriv u (-H) * τy =
      (complexVelocity (deriv u) (deriv v) (-H) *
        starRingEnd ℂ (complexWindStress τx τy)).im := by
    simp [complexVelocity_apply, complexWindStress_apply]
    ring
  have hcross : |deriv v (-H) * τx - deriv u (-H) * τy| ≤
      ‖complexVelocity (deriv u) (deriv v) (-H)‖ * ‖complexWindStress τx τy‖ := by
    rw [him]
    calc
      |(complexVelocity (deriv u) (deriv v) (-H) *
          starRingEnd ℂ (complexWindStress τx τy)).im|
          ≤ ‖complexVelocity (deriv u) (deriv v) (-H) *
              starRingEnd ℂ (complexWindStress τx τy)‖ := Complex.abs_im_le_norm _
      _ = ‖complexVelocity (deriv u) (deriv v) (-H)‖ *
            ‖starRingEnd ℂ (complexWindStress τx τy)‖ := norm_mul _ _
      _ = ‖complexVelocity (deriv u) (deriv v) (-H)‖ * ‖complexWindStress τx τy‖ := by
            simp only [starRingEnd_apply, norm_star]
  calc
    (m (-H) / |f|) * |deriv v (-H) * τx - deriv u (-H) * τy|
        ≤ (m (-H) / |f|) *
            (‖complexVelocity (deriv u) (deriv v) (-H)‖ * ‖complexWindStress τx τy‖) :=
          mul_le_mul_of_nonneg_left hcross (div_nonneg hm (abs_nonneg f))
    _ = (m (-H) / |f|) * ‖complexVelocity (deriv u) (deriv v) (-H)‖ *
          ‖complexWindStress τx τy‖ := by ring

/-- Total WKB phase for constant density $\rho(z) \equiv \rho_0 > 0$:
$J = \frac{(1 + \mathrm{i})(H - D)}{\delta}$ where
$\delta = \sqrt{\frac{2\mathfrak{m}}{f\rho_0}}$. -/
theorem wkb_constant_density_totalPhase {H D f m₀ ρ₀ : ℝ}
    (hf : 0 < f) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) :
    let δ := Real.sqrt (2 * m₀ / (f * ρ₀))
    wkbTotalPhase H D f (fun _ ↦ ρ₀) m₀ = ((1 : ℂ) + I) * (((H - D) / δ : ℝ) : ℂ) := by
  intro δ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hmu : ∀ z, wkbMu f (fun _ ↦ ρ₀) m₀ z = δ⁻¹ := by
    intro z
    rw [wkbMu_apply]
    have hinv : f * ρ₀ / (2 * m₀) = (2 * m₀ / (f * ρ₀))⁻¹ := by
      field_simp [hf.ne', hm₀.ne', hρ₀.ne']
    rw [hinv, Real.sqrt_inv]
  rw [wkbTotalPhase_def, wkbPhaseIntegral_apply]
  have hconst : (fun s ↦ wkbWaveNumber f (fun _ ↦ ρ₀) m₀ s) =
      fun _ ↦ ((1 : ℂ) + I) * ((δ⁻¹ : ℝ) : ℂ) := by
    ext s
    rw [wkbWaveNumber_apply, hmu]
  rw [hconst, intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  field_simp [hδ_pos.ne']
  ring

/-- Bottom velocity gradient bound for constant density $\rho(z) \equiv \rho_0 > 0$:
$\|U_{\mathrm{WKB}}'(-H)\| \le 2\sqrt{2}\,\frac{\|U_D\|}{\delta}\,
\frac{e^{(D - H)/\delta}}{1 - e^{2(D - H)/\delta}}$. -/
theorem wkb_constant_density_bottom_deriv_norm {H D f m₀ ρ₀ : ℝ} {UD : ℂ}
    (hD : D < H) (hf : 0 < f) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) :
    let δ := Real.sqrt (2 * m₀ / (f * ρ₀))
    ‖deriv (wkbBottomSolution H D f (fun _ ↦ ρ₀) m₀ UD) (-H)‖ ≤
      2 * Real.sqrt 2 * (‖UD‖ / δ) * Real.exp ((D - H) / δ) /
        (1 - Real.exp (2 * (D - H) / δ)) := by
  intro δ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hJ := wkb_constant_density_totalPhase (H := H) (D := D) hf hm₀ hρ₀
  dsimp only at hJ
  have hJ_re : (wkbTotalPhase H D f (fun _ ↦ ρ₀) m₀).re = (H - D) / δ := by
    rw [hJ]
    simp
    rfl
  have hJ_re_pos : 0 < (wkbTotalPhase H D f (fun _ ↦ ρ₀) m₀).re := by
    rw [hJ_re]
    exact div_pos (by linarith) hδ_pos
  have hbound := norm_deriv_wkbBottomSolution_bottom_le (H := H) (D := D) (UD := UD)
    hf hm₀ continuous_const hρ₀ hρ₀ (hasDerivAt_const (-H) ρ₀) hJ_re_pos
  rw [hJ_re] at hbound
  set x := (H - D) / δ
  have hx_pos : 0 < x := div_pos (by linarith) hδ_pos
  have hsinh : Real.sinh x =
      (1 - Real.exp (2 * (D - H) / δ)) / (2 * Real.exp ((D - H) / δ)) := by
    have h1 : (D - H) / δ = -x := by dsimp only [x]; ring
    have h2 : 2 * (D - H) / δ = -2 * x := by dsimp only [x]; ring
    rw [h1, h2, Real.sinh_eq]
    have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
    have hmul1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hmul2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) hexp_ne)]
    linear_combination 2 * hmul1 + 2 * hmul2
  have hpref : Real.sqrt (f / m₀) * ((ρ₀ * ρ₀) ^ ((1 : ℝ) / 4)) = Real.sqrt 2 / δ := by
    have h4 : (ρ₀ * ρ₀) ^ ((1 : ℝ) / 4) = Real.sqrt ρ₀ := by
      have hsq : ρ₀ * ρ₀ = ρ₀ ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq]
      rw [hsq, ← Real.rpow_mul hρ₀.le, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [h4, ← Real.sqrt_mul (by positivity)]
    have hδ_inv : δ⁻¹ = Real.sqrt (f * ρ₀ / (2 * m₀)) := by
      dsimp only [δ]
      rw [← Real.sqrt_inv]
      congr 1
      field_simp [hf.ne', hm₀.ne', hρ₀.ne']
    have h2 : Real.sqrt (f / m₀ * ρ₀) = Real.sqrt 2 * Real.sqrt (f * ρ₀ / (2 * m₀)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      field_simp [hm₀.ne']
    rw [h2, ← hδ_inv, div_eq_mul_inv]
  refine hbound.trans (le_of_eq ?_)
  rw [mul_assoc ‖UD‖, hpref, hsinh]
  have h1m : 1 - Real.exp (2 * (D - H) / δ) ≠ 0 := by
    have hneg : 2 * (D - H) / δ < 0 := by
      have : D - H < 0 := by linarith
      exact div_neg_of_neg_of_pos (by linarith) hδ_pos
    linarith [Real.exp_lt_one_iff.mpr hneg]
  field_simp [hδ_pos.ne', h1m, (Real.exp_pos ((D - H) / δ)).ne']

/-- Exact change-of-variables phase integral for a linear density profile
$\rho(z) = \rho(-D) + \frac{\rho(-H) - \rho(-D)}{H - D}(-D - z)$ on $[-H, -D]$:
$\int_{-H}^{-D} \sqrt{\rho(z)}\,\mathrm{d}z =
\frac{2(H - D)}{3(\rho(-H) - \rho(-D))}\left(\rho(-H)^{3/2} - \rho(-D)^{3/2}\right)$. -/
theorem wkb_linear_density_phase_integral {H D ρD ρH : ℝ}
    (hD : D < H) (hρD : 0 < ρD) (hρ_lt : ρD < ρH) :
    ∫ z in (-H)..(-D), Real.sqrt (ρD + ((ρH - ρD) / (H - D)) * (-D - z)) =
      (2 * (H - D) / (3 * (ρH - ρD))) * (ρH ^ ((3 : ℝ) / 2) - ρD ^ ((3 : ℝ) / 2)) := by
  let ρ : ℝ → ℝ := fun z ↦ ρD + ((ρH - ρD) / (H - D)) * (-D - z)
  let c : ℝ := 2 * (H - D) / (3 * (ρH - ρD))
  let F : ℝ → ℝ := fun z ↦ -c * (ρ z) ^ ((3 : ℝ) / 2)
  have hHD_ne : H - D ≠ 0 := by linarith
  have hρ_ne : ρH - ρD ≠ 0 := by linarith
  have hle : -H ≤ -D := by linarith
  have hρ_pos_on : ∀ z ∈ Icc (-H) (-D), 0 < ρ z := by
    intro z hz
    have h1 : 0 ≤ -D - z := by linarith [hz.2]
    have h2 : 0 ≤ ((ρH - ρD) / (H - D)) * (-D - z) := by positivity
    dsimp only [ρ]
    linarith
  have hρ_deriv : ∀ z, HasDerivAt ρ (-((ρH - ρD) / (H - D))) z := by
    intro z
    have h1 : HasDerivAt (fun s ↦ -D - s) (-1) z := (hasDerivAt_id z).const_sub (-D)
    have h2 := h1.const_mul ((ρH - ρD) / (H - D))
    have h3 := h2.const_add ρD
    convert h3 using 1
    ring
  have hF_deriv : ∀ z ∈ Icc (-H) (-D), HasDerivAt F (Real.sqrt (ρ z)) z := by
    intro z hz
    have hpos := hρ_pos_on z hz
    have hp : HasDerivAt (fun s ↦ (ρ s) ^ ((3 : ℝ) / 2))
        (-((ρH - ρD) / (H - D)) * ((3 : ℝ) / 2) * (ρ z) ^ ((3 : ℝ) / 2 - 1)) z :=
      (hρ_deriv z).rpow_const (Or.inl hpos.ne')
    have hF := hp.const_mul (-c)
    convert hF using 1
    have hexp : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    dsimp only [c]
    field_simp [hHD_ne, hρ_ne]
  have hint : IntervalIntegrable (fun z ↦ Real.sqrt (ρ z)) volume (-H) (-D) := by
    refine Continuous.intervalIntegrable ?_ (-H) (-D)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (fun z hz ↦ (hF_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hF_deriv z (Ioo_subset_Icc_self hz)) hint]
  have hρ_at_D : ρ (-D) = ρD := by dsimp only [ρ]; ring
  have hρ_at_H : ρ (-H) = ρH := by
    dsimp only [ρ]
    field_simp [hHD_ne]
    ring
  dsimp only [F, c]
  rw [hρ_at_D, hρ_at_H]
  ring

/-- Linear stratification density profile from the oceanographic numerical example in Section 3:
$H = 1000\,\mathrm{m}$, $D = 100\,\mathrm{m}$, $\rho(-D) = 1020\,\mathrm{kg\,m^{-3}}$,
$\rho(-H) = 1050\,\mathrm{kg\,m^{-3}}$. -/
@[expose] noncomputable def wkbLinearExampleDensity (z : ℝ) : ℝ :=
  1020 + ((1050 - 1020) / (1000 - 100)) * (-100 - z)

/-- Evaluation lemma for `wkbLinearExampleDensity`. -/
@[simp]
theorem wkbLinearExampleDensity_apply (z : ℝ) :
    wkbLinearExampleDensity z = 1020 + ((1050 - 1020) / (1000 - 100)) * (-100 - z) :=
  rfl

private theorem ten_pow_2720_lt_exp_6460 : (10 : ℝ) ^ (2720 : ℕ) < Real.exp 6460 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have h5 : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [h5] at hsum
  have h64 : ((65 / 24 : ℝ)) ^ 64 ≤ Real.exp 64 := by
    calc
      ((65 / 24 : ℝ)) ^ 64 ≤ (Real.exp 1) ^ 64 := pow_le_pow_left₀ (by norm_num) hsum 64
      _ = Real.exp (64 * 1) := (Real.exp_nat_mul 1 64).symm
      _ = Real.exp 64 := by norm_num
  have h60 : ((65 / 24 : ℝ)) ^ 60 ≤ Real.exp 60 := by
    calc
      ((65 / 24 : ℝ)) ^ 60 ≤ (Real.exp 1) ^ 60 := pow_le_pow_left₀ (by norm_num) hsum 60
      _ = Real.exp (60 * 1) := (Real.exp_nat_mul 1 60).symm
      _ = Real.exp 60 := by norm_num
  have h27 : (10 : ℝ) ^ 27 < ((65 / 24 : ℝ)) ^ 64 := by norm_num
  have h25 : (10 : ℝ) ^ 25 < ((65 / 24 : ℝ)) ^ 60 := by norm_num
  have h6400 : (10 : ℝ) ^ (2700 : ℕ) < Real.exp 6400 := by
    calc
      (10 : ℝ) ^ (2700 : ℕ) = ((10 : ℝ) ^ 27) ^ 100 := by rw [← pow_mul]
      _ < (((65 / 24 : ℝ)) ^ 64) ^ 100 := pow_lt_pow_left₀ h27 (by positivity) (by norm_num)
      _ ≤ (Real.exp 64) ^ 100 := pow_le_pow_left₀ (by positivity) h64 100
      _ = Real.exp (100 * 64) := (Real.exp_nat_mul 64 100).symm
      _ = Real.exp 6400 := by norm_num
  have h6460 : Real.exp 6460 = Real.exp 6400 * Real.exp 60 := by
    rw [← Real.exp_add]
    norm_num
  calc
    (10 : ℝ) ^ (2720 : ℕ) < (10 : ℝ) ^ (2725 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by norm_num)
    _ = (10 : ℝ) ^ (2700 : ℕ) * (10 : ℝ) ^ (25 : ℕ) := by rw [← pow_add]
    _ < Real.exp 6400 * Real.exp 60 :=
      mul_lt_mul'' h6400 (h25.trans_le h60) (by positivity) (by positivity)
    _ = Real.exp 6460 := h6460.symm

private theorem linear_example_totalPhase_re_gt_6460 :
    6460 < (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re := by
  have hcont : Continuous wkbLinearExampleDensity := by
    unfold wkbLinearExampleDensity
    fun_prop
  have hkap_cont := continuous_wkbWaveNumber (f := 1e-4) (m₀ := 1e-3) hcont
  rw [wkbTotalPhase_re_eq 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)
    (hkap_cont.intervalIntegrable _ _)]
  have hmu_eq : ∀ z, wkbMu (1e-4) wkbLinearExampleDensity (1e-3) z =
      Real.sqrt (1 / 20) * Real.sqrt (wkbLinearExampleDensity z) := by
    intro z
    rw [wkbMu_apply, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  simp_rw [hmu_eq, wkbLinearExampleDensity_apply]
  rw [intervalIntegral.integral_const_mul,
    wkb_linear_density_phase_integral (by norm_num) (by norm_num) (by norm_num)]
  have hsqrt_pre : (2236 / 10000 : ℝ) < Real.sqrt (1 / 20) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1050 : (1050 : ℝ) ^ ((3 : ℝ) / 2) = 1050 * Real.sqrt 1050 := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h1020 : (1020 : ℝ) ^ ((3 : ℝ) / 2) = 1020 * Real.sqrt 1020 := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_1050 : (32403 / 1000 : ℝ) < Real.sqrt 1050 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_1020 : Real.sqrt 1020 < (31938 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [h1050, h1020]
  have hdiff : (144639 / 100 : ℝ) < 1050 * Real.sqrt 1050 - 1020 * Real.sqrt 1020 := by
    linarith
  have hcoeff : 2 * ((1000 : ℝ) - 100) / (3 * (1050 - 1020)) = 20 := by norm_num
  rw [hcoeff]
  nlinarith [Real.sqrt_nonneg (1 / 20)]

/-- Numerical phase lower bound for the linear-stratification example:
$\mathrm{Re}(J) > 6400$ for $H = 1000$, $D = 100$, $\mathfrak{m} = 10^{-3}$,
$f = 10^{-4}$, $\rho(-D) = 1020$, $\rho(-H) = 1050$. -/
theorem wkb_linear_density_example_totalPhase_re_gt :
    6400 < (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re := by
  linarith [linear_example_totalPhase_re_gt_6460]

/-- Numerical bottom velocity gradient bound for the linear-stratification example:
$\|U_{\mathrm{WKB}}'(-1000)\| \le \|U_D\| \cdot 10^{-2700}$. -/
theorem wkb_linear_density_example_bottom_deriv_norm_le (UD : ℂ) :
    ‖deriv (wkbBottomSolution 1000 100 (1e-4) wkbLinearExampleDensity (1e-3) UD) (-1000)‖ ≤
      ‖UD‖ * (10 : ℝ) ^ (-2700 : ℝ) := by
  have hcont : Continuous wkbLinearExampleDensity := by
    unfold wkbLinearExampleDensity
    fun_prop
  have hat_H : wkbLinearExampleDensity (-1000) = 1050 := by
    simp [wkbLinearExampleDensity_apply]
    norm_num
  have hat_D : wkbLinearExampleDensity (-100) = 1020 := by
    simp [wkbLinearExampleDensity_apply]
  have hderiv : HasDerivAt wkbLinearExampleDensity
      (-((1050 - 1020) / (1000 - 100))) (-1000) := by
    unfold wkbLinearExampleDensity
    have h1 : HasDerivAt (fun s : ℝ ↦ -100 - s) (-1) (-1000) :=
      (hasDerivAt_id (-1000)).const_sub (-100)
    have h2 := (h1.const_mul ((1050 - 1020) / (1000 - 100))).const_add 1020
    convert h2 using 1
    ring
  have hJ_gt := linear_example_totalPhase_re_gt_6460
  have hbound := norm_deriv_wkbBottomSolution_bottom_le
    (H := 1000) (D := 100) (f := 1e-4) (m₀ := 1e-3) (UD := UD)
    (by norm_num) (by norm_num) hcont (by linarith) (by linarith) hderiv (by linarith)
  rw [hat_H, hat_D] at hbound
  have hsqrt_le : Real.sqrt ((1e-4 : ℝ) / 1e-3) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hrho_le : ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) ≤ 1050 * 1020 := by
    calc
      ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) ≤ ((1050 : ℝ) * 1020) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1050 * 1020 := Real.rpow_one _
  have hsinh_gt : (10 : ℝ) ^ (2710 : ℕ) <
      Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re := by
    have hmono : Real.sinh 6460 <
        Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re :=
      real_sinh_lt_sinh hJ_gt
    have hexp_neg : Real.exp (-6460) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hexp_pos : (10 : ℝ) ^ (2720 : ℕ) < Real.exp 6460 := ten_pow_2720_lt_exp_6460
    have hsinh6460 : (10 : ℝ) ^ (2710 : ℕ) < Real.sinh 6460 := by
      rw [Real.sinh_eq]
      have h10 : 2 * (10 : ℝ) ^ (2710 : ℕ) + 1 ≤ (10 : ℝ) ^ (2720 : ℕ) := by
        have hp1 : (1 : ℝ) ≤ (10 : ℝ) ^ (2710 : ℕ) := one_le_pow₀ (by norm_num)
        have hnonneg : (0 : ℝ) ≤ (10 : ℝ) ^ (2710 : ℕ) := pow_nonneg (by norm_num) 2710
        have h3le : (3 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
        have hpow : (10 : ℝ) ^ (2710 : ℕ) * (10 : ℝ) ^ (10 : ℕ) = (10 : ℝ) ^ (2720 : ℕ) := by
          rw [← pow_add]
        generalize (10 : ℝ) ^ (2710 : ℕ) = A at hp1 hnonneg hpow ⊢
        generalize (10 : ℝ) ^ (2720 : ℕ) = B at hpow ⊢
        calc
          2 * A + 1 ≤ 2 * A + A := add_le_add_right hp1 _
          _ = A * 3 := by ring
          _ ≤ A * (10 : ℝ) ^ (10 : ℕ) := mul_le_mul_of_nonneg_left h3le hnonneg
          _ = B := hpow
      generalize (10 : ℝ) ^ (2710 : ℕ) = A at h10 ⊢
      generalize (10 : ℝ) ^ (2720 : ℕ) = B at hexp_pos h10
      linarith
    exact lt_trans hsinh6460 hmono
  have hnum_le :
      ‖UD‖ * Real.sqrt ((1e-4 : ℝ) / 1e-3) * (((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4)) ≤
        ‖UD‖ * (10 : ℝ) ^ (10 : ℕ) := by
    have hprod : Real.sqrt ((1e-4 : ℝ) / 1e-3) * (((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4)) ≤
        (10 : ℝ) ^ (10 : ℕ) := by
      calc
        Real.sqrt ((1e-4 : ℝ) / 1e-3) * (((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4))
            ≤ 1 * (1050 * 1020) := mul_le_mul hsqrt_le hrho_le (by positivity) zero_le_one
        _ ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [mul_assoc ‖UD‖]
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg UD)
  have hquot : ‖UD‖ * (10 : ℝ) ^ (10 : ℕ) /
      Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re ≤
      ‖UD‖ * (10 : ℝ) ^ (-2700 : ℝ) := by
    have hsinh_pos :
        0 < Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re :=
      lt_trans (by positivity) hsinh_gt
    rw [div_le_iff₀ hsinh_pos]
    have hrpow : (10 : ℝ) ^ (-2700 : ℝ) = ((10 : ℝ) ^ (2700 : ℕ))⁻¹ := by
      rw [show (-2700 : ℝ) = -((2700 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hrpow]
    have hle1 : (10 : ℝ) ^ (10 : ℕ) ≤
        ((10 : ℝ) ^ (2700 : ℕ))⁻¹ *
          Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h2710 : (10 : ℝ) ^ (10 : ℕ) * (10 : ℝ) ^ (2700 : ℕ) = (10 : ℝ) ^ (2710 : ℕ) := by
        rw [← pow_add]
      rw [h2710]
      exact hsinh_gt.le
    calc
      ‖UD‖ * (10 : ℝ) ^ (10 : ℕ)
          ≤ ‖UD‖ * (((10 : ℝ) ^ (2700 : ℕ))⁻¹ *
              Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re) :=
            mul_le_mul_of_nonneg_left hle1 (norm_nonneg UD)
      _ = ‖UD‖ * ((10 : ℝ) ^ (2700 : ℕ))⁻¹ *
            Real.sinh (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re :=
          (mul_assoc _ _ _).symm
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  exact hbound.trans
    ((div_le_div_of_nonneg_right hnum_le (lt_trans (pow_pos h10_pos 2710) hsinh_gt).le).trans
      hquot)

/-- Rigorous upper bound on $\mathrm{Re}(J)$ for the Section 3 linear-density example
(`manuscript.tex`, lines 342–347): $\mathrm{Re}(J) < 6500$, showing that the preprint's
value $6700$ is inflated by rounding $\sqrt{1/20} \approx 0.2236$ up to $0.23$. -/
theorem wkb_linear_density_example_totalPhase_re_lt :
    (wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)).re < 6500 := by
  have hcont : Continuous wkbLinearExampleDensity := by
    unfold wkbLinearExampleDensity
    fun_prop
  have hkap_cont := continuous_wkbWaveNumber (f := 1e-4) (m₀ := 1e-3) hcont
  rw [wkbTotalPhase_re_eq 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)
    (hkap_cont.intervalIntegrable _ _)]
  have hmu_eq : ∀ z, wkbMu (1e-4) wkbLinearExampleDensity (1e-3) z =
      Real.sqrt (1 / 20) * Real.sqrt (wkbLinearExampleDensity z) := by
    intro z
    rw [wkbMu_apply, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  simp_rw [hmu_eq, wkbLinearExampleDensity_apply]
  rw [intervalIntegral.integral_const_mul,
    wkb_linear_density_phase_integral (by norm_num) (by norm_num) (by norm_num)]
  have hsqrt_pre : Real.sqrt (1 / 20) < (224 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1050 : (1050 : ℝ) ^ ((3 : ℝ) / 2) = 1050 * Real.sqrt 1050 := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h1020 : (1020 : ℝ) ^ ((3 : ℝ) / 2) = 1020 * Real.sqrt 1020 := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_1050 : Real.sqrt 1050 < (32404 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_1020 : (31937 / 1000 : ℝ) < Real.sqrt 1020 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [h1050, h1020]
  have hdiff : 1050 * Real.sqrt 1050 - 1020 * Real.sqrt 1020 < (1449 : ℝ) := by
    linarith
  have hsqrt_le : Real.sqrt 1020 ≤ Real.sqrt 1050 := Real.sqrt_le_sqrt (by norm_num)
  have hdiff_nonneg : 0 ≤ 1050 * Real.sqrt 1050 - 1020 * Real.sqrt 1020 := by
    nlinarith [Real.sqrt_nonneg 1020]
  have hcoeff : 2 * ((1000 : ℝ) - 100) / (3 * (1050 - 1020)) = 20 := by norm_num
  rw [hcoeff]
  calc
    Real.sqrt (1 / 20) * (20 * (1050 * Real.sqrt 1050 - 1020 * Real.sqrt 1020))
        < (224 / 1000 : ℝ) * (20 * 1449) := by
          nlinarith [Real.sqrt_nonneg (1 / 20)]
    _ < 6500 := by norm_num

/-- Rigorous lower bound on $\|U_{\mathrm{WKB}}'(-1000)\|$ for the Section 3 linear-density
example (`manuscript.tex`, lines 348–350): whenever $U_D \neq 0$, the exact WKB boundary
derivative norm strictly exceeds the preprint's rounding-inflated bound
$35 \|U_D\| \cdot 10^{-2910}$. -/
theorem wkb_linear_density_example_bottom_deriv_norm_gt {UD : ℂ} (hUD : UD ≠ 0) :
    35 * ‖UD‖ * (10 : ℝ) ^ (-2910 : ℝ) <
      ‖deriv (wkbBottomSolution 1000 100 (1e-4) wkbLinearExampleDensity (1e-3) UD) (-1000)‖ := by
  have hcont : Continuous wkbLinearExampleDensity := by
    unfold wkbLinearExampleDensity
    fun_prop
  have hat_H : wkbLinearExampleDensity (-1000) = 1050 := by
    simp [wkbLinearExampleDensity_apply]
    norm_num
  have hat_D : wkbLinearExampleDensity (-100) = 1020 := by
    simp [wkbLinearExampleDensity_apply]
  have hderiv : HasDerivAt wkbLinearExampleDensity
      (-((1050 - 1020) / (1000 - 100))) (-1000) := by
    unfold wkbLinearExampleDensity
    have h1 : HasDerivAt (fun s : ℝ ↦ -100 - s) (-1) (-1000) :=
      (hasDerivAt_id (-1000)).const_sub (-100)
    have h2 := (h1.const_mul ((1050 - 1020) / (1000 - 100))).const_add 1020
    convert h2 using 1
    ring
  rw [deriv_wkbBottomSolution_bottom_eq_density (H := 1000) (D := 100) (f := 1e-4) (m₀ := 1e-3)
    (UD := UD) (by norm_num) (by norm_num) hcont (by linarith) (by linarith) hderiv,
    hat_H, hat_D]
  rw [norm_div, norm_mul, norm_mul]
  have hifm_ne : I * ((1e-4 : ℝ) : ℂ) / ((1e-3 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hnorm_ifm : ‖(I * ((1e-4 : ℝ) : ℂ) / ((1e-3 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)‖ =
      Real.sqrt ((1e-4 : ℝ) / 1e-3) := by
    rw [Complex.norm_cpow_of_ne_zero hifm_ne, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.sqrt_eq_rpow]
    have him : (((1 : ℂ) / 2)).im = 0 := by norm_num
    have hre : (((1 : ℂ) / 2)).re = (1 : ℝ) / 2 := by norm_num
    rw [him, mul_zero, Real.exp_zero, div_one, hre]
  have hnorm_rho : ‖((((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)‖ =
      ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [hnorm_ifm, hnorm_rho]
  have hsqrt_gt : (3 / 10 : ℝ) < Real.sqrt ((1e-4 : ℝ) / 1e-3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrho_gt : (32 : ℝ) < ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) := by
    have hpow : (32 : ℝ) ^ (4 : ℝ) < ((1050 : ℝ) * 1020) := by norm_num
    have h1 : ((32 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) < ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
  have hUD_pos : 0 < ‖UD‖ := norm_pos_iff.mpr hUD
  have hnum_gt : 9 * ‖UD‖ <
      ‖UD‖ * Real.sqrt ((1e-4 : ℝ) / 1e-3) * ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) := by
    have hprod : (9 : ℝ) < Real.sqrt ((1e-4 : ℝ) / 1e-3) * ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) := by
      nlinarith
    rw [mul_assoc ‖UD‖, mul_comm 9 ‖UD‖]
    exact mul_lt_mul_of_pos_left hprod hUD_pos
  set J := wkbTotalPhase 1000 100 (1e-4) wkbLinearExampleDensity (1e-3)
  have hJ_re_pos : 0 < J.re :=
    lt_trans (by norm_num) linear_example_totalPhase_re_gt_6460
  have hJ_re_lt : J.re < 6500 := wkb_linear_density_example_totalPhase_re_lt
  have hsinh_ne : Complex.sinh J ≠ 0 := by
    have hcont_on : ContinuousOn wkbLinearExampleDensity (Icc (-1000) (-100)) :=
      hcont.continuousOn
    have hpos_on : ∀ z ∈ Icc (-1000) (-100), 0 < wkbLinearExampleDensity z := by
      intro z hz
      simp only [wkbLinearExampleDensity_apply]
      have : 0 ≤ -100 - z := by linarith [hz.2]
      linarith
    exact sinh_wkbTotalPhase_ne_zero (by norm_num) (by norm_num) (by norm_num) hcont_on hpos_on
  have hsinh_pos : 0 < ‖Complex.sinh J‖ := norm_pos_iff.mpr hsinh_ne
  have hsinh_le_exp : ‖Complex.sinh J‖ ≤ Real.exp J.re := by
    have hhyp := Real.cosh_sq_sub_sinh_sq J.re
    have hsin := Real.sin_sq_le_one J.im
    have hsq : ‖Complex.sinh J‖ ^ 2 ≤ Real.cosh J.re ^ 2 := by
      rw [norm_sinh_sq_eq]
      linarith
    have hcosh_le : Real.cosh J.re ≤ Real.exp J.re := by
      rw [Real.cosh_eq]
      have hexp_neg : Real.exp (-J.re) ≤ Real.exp J.re :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hle_cosh : ‖Complex.sinh J‖ ≤ Real.cosh J.re := by
      nlinarith [norm_nonneg (Complex.sinh J), Real.cosh_pos J.re]
    exact hle_cosh.trans hcosh_le
  have hexp_lt : Real.exp 6500 < (10 : ℝ) ^ (2860 : ℕ) := by
    have h1 : Real.exp 1 < (27183 / 10000 : ℝ) :=
      lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h50 : Real.exp 50 < (10 : ℝ) ^ (22 : ℕ) := by
      calc
        Real.exp 50 = Real.exp ((50 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 50 := Real.exp_nat_mul 1 50
        _ < (27183 / 10000 : ℝ) ^ 50 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < (10 : ℝ) ^ (22 : ℕ) := by norm_num
    calc
      Real.exp 6500 = Real.exp ((130 : ℕ) * 50) := by norm_num
      _ = (Real.exp 50) ^ 130 := Real.exp_nat_mul 50 130
      _ < ((10 : ℝ) ^ (22 : ℕ)) ^ 130 := pow_lt_pow_left₀ h50 (Real.exp_pos 50).le (by norm_num)
      _ = (10 : ℝ) ^ (2860 : ℕ) := by rw [← pow_mul]
  have hsinh_lt : ‖Complex.sinh J‖ < (10 : ℝ) ^ (2860 : ℕ) :=
    hsinh_le_exp.trans_lt ((Real.exp_lt_exp.mpr hJ_re_lt).trans hexp_lt)
  have hrpow : (10 : ℝ) ^ (-2910 : ℝ) = ((10 : ℝ) ^ (2910 : ℕ))⁻¹ := by
    rw [show (-2910 : ℝ) = -((2910 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  rw [hrpow, lt_div_iff₀ hsinh_pos]
  have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
  have h10_2860 : (10 : ℝ) ^ (2860 : ℕ) * ((10 : ℝ) ^ (2910 : ℕ))⁻¹ = ((10 : ℝ) ^ (50 : ℕ))⁻¹ := by
    rw [show (2910 : ℕ) = 2860 + 50 by rfl, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2860 h10_ne), one_mul]
  have hcoeff_lt : 35 * ((10 : ℝ) ^ (2910 : ℕ))⁻¹ * (10 : ℝ) ^ (2860 : ℕ) < 9 := by
    rw [mul_assoc (35 : ℝ), mul_comm ((10 : ℝ) ^ (2910 : ℕ))⁻¹, h10_2860]
    norm_num
  calc
    35 * ‖UD‖ * ((10 : ℝ) ^ (2910 : ℕ))⁻¹ * ‖Complex.sinh J‖
        ≤ 35 * ‖UD‖ * ((10 : ℝ) ^ (2910 : ℕ))⁻¹ * (10 : ℝ) ^ (2860 : ℕ) := by
          gcongr
    _ = ‖UD‖ * (35 * ((10 : ℝ) ^ (2910 : ℕ))⁻¹ * (10 : ℝ) ^ (2860 : ℕ)) := by
          rw [mul_comm (35 : ℝ) ‖UD‖, mul_assoc ‖UD‖, mul_assoc ‖UD‖]
    _ < ‖UD‖ * 9 := mul_lt_mul_of_pos_left hcoeff_lt hUD_pos
    _ = 9 * ‖UD‖ := by ring
    _ < ‖UD‖ * Real.sqrt ((1e-4 : ℝ) / 1e-3) * ((1050 : ℝ) * 1020) ^ ((1 : ℝ) / 4) := hnum_gt

end Papers.arxiv_2607_29261
