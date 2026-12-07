module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Dipole
   Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface
   Scattering", arXiv:2606.29387 (v1), https://arxiv.org/abs/2606.29387v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_29387.Medium
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Slab Optical-Thickness Laws for Diffuse Albedo and Dipole Error

Formalizes Lemma 1 and Proposition 1 of
Alpay and Basaran (`arXiv:2606.29387v1`, Section 3).

## Main declarations

- `flux_identity`: exact radial surface flux integral of a screened image source at signed
  depth $z \ne 0$ (Eq. (5)).
- `ScatteringMedium.dipoleAlbedo` and `ScatteringMedium.integral_dipoleReflectance_eq_dipoleAlbedo`:
  semi-infinite dipole diffuse albedo $R_\infty = \tfrac{\alpha'}{2}(a + b)$ and its derivation
  from $\int_0^\infty R_d(r)\,2\pi r\,dr$.
- `ScatteringMedium.slabAlbedo` and
  `ScatteringMedium.integral_multipoleReflectance_eq_slabAlbedo`: closed-form finite-slab
  diffuse albedo $R(T)$ (Eq. (6)) and its derivation from the multipole image series.
- `ScatteringMedium.slabAlbedoDeficit_eq`, `ScatteringMedium.slabAlbedoDeficit_isBigO`, and
  `ScatteringMedium.slabRelativeError_isBigO`: universal $C e^{-2\tau} + \mathcal{O}(e^{-4\tau})$
  optical-thickness error law (Eq. (7)).
- `ScatteringMedium.crossoverOpticalThickness`: threshold optical thickness
  $\tau_\varepsilon = \tfrac{1}{2}\ln(C / \varepsilon)$.

## Source correspondence

- `main.tex`, Section 3 (lines 396–481),
  Lemma 1 (Eq. (5)), and Proposition 1 (Eq. (6), Eq. (7)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Asymptotics Filter MeasureTheory Set Topology

private def fluxAntideriv (κ z r : ℝ) : ℝ :=
  -2 * Real.pi * z * (Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) / Real.sqrt (r ^ 2 + z ^ 2))

private lemma hasDerivAt_fluxAntideriv {κ z r : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fluxAntideriv κ z) (ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r)) r := by
  have hd_sq_pos : 0 < r ^ 2 + z ^ 2 := by positivity
  set d := Real.sqrt (r ^ 2 + z ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd_sq_pos
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + z ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (z ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + z ^ 2)) (r / d) r := by
    have hsqrt := h1.sqrt hd_sq_pos.ne'
    convert hsqrt using 1
    dsimp only [d]
    field_simp
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-κ * Real.sqrt (x ^ 2 + z ^ 2)))
      (Real.exp (-κ * d) * (-κ * (r / d))) r :=
    (h2.const_mul (-κ)).exp
  have h4 : HasDerivAt (fun x : ℝ ↦
      Real.exp (-κ * Real.sqrt (x ^ 2 + z ^ 2)) / Real.sqrt (x ^ 2 + z ^ 2))
      (((Real.exp (-κ * d) * (-κ * (r / d))) * d - Real.exp (-κ * d) * (r / d)) / d ^ 2) r :=
    h3.div h2 hd_ne
  have h5 := h4.const_mul (-2 * Real.pi * z)
  have h5' : HasDerivAt (fluxAntideriv κ z)
      (-2 * Real.pi * z * ((Real.exp (-κ * d) * (-κ * (r / d)) * d -
        Real.exp (-κ * d) * (r / d)) / d ^ 2)) r := by
    convert h5 using 1
    ext y
    simp only [fluxAntideriv]
  rw [ScatteringMedium.dipoleTerm_def]
  convert h5' using 1
  dsimp only [d]
  field_simp
  ring

private lemma tendsto_fluxAntideriv_atTop {κ z : ℝ} (hκ : 0 < κ) (_hz : z ≠ 0) :
    Tendsto (fluxAntideriv κ z) atTop (𝓝 0) := by
  have hd_tendsto : Tendsto (fun r : ℝ ↦ Real.sqrt (r ^ 2 + z ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    calc
      r ≤ |r| := le_abs_self r
      _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h_quot : Tendsto (fun u : ℝ ↦ Real.exp (-κ * u) / u) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun u : ℝ ↦ Real.exp (-κ * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id)
    refine squeeze_zero' (f := fun u : ℝ ↦ Real.exp (-κ * u) / u)
      (g := fun u : ℝ ↦ Real.exp (-κ * u)) ?_ ?_ h_exp
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact div_le_self (Real.exp_pos _).le hu
  have h_comp : Tendsto (fun r : ℝ ↦
      Real.exp (-κ * Real.sqrt (r ^ 2 + z ^ 2)) / Real.sqrt (r ^ 2 + z ^ 2)) atTop (𝓝 0) :=
    h_quot.comp hd_tendsto
  have h_mul := h_comp.const_mul (-2 * Real.pi * z)
  rw [mul_zero] at h_mul
  exact h_mul

private lemma neg_fluxAntideriv_zero {κ z : ℝ} (hz : z ≠ 0) :
    -fluxAntideriv κ z 0 = 2 * Real.pi * Real.sign z * Real.exp (-κ * |z|) := by
  rw [fluxAntideriv]
  have hd0 : Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2) = |z| := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rw [hd0]
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    field_simp
  · exact (hz rfl).elim
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    field_simp

private lemma dipoleTerm_mul_two_pi_nonpos {κ z r : ℝ} (hκ : 0 < κ) (hz : z < 0) (hr : 0 < r) :
    ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r) ≤ 0 := by
  have hterm : ScatteringMedium.dipoleTerm κ z r < 0 := by
    rw [ScatteringMedium.dipoleTerm_def]
    have hd : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz (by positivity)) (Real.exp_pos _))
      (pow_pos hd 3)
  exact mul_nonpos_of_nonpos_of_nonneg hterm.le (by positivity)

/-- **Lemma 1** (Eq. (5)): for any screening coefficient
$\kappa > 0$ and signed image-source depth $z \ne 0$,
$$\int_0^\infty z (\kappa d + 1)\frac{e^{-\kappa d}}{d^3}\,2\pi r\,dr
= 2\pi\,\mathrm{sgn}(z)\,e^{-\kappa |z|}, \qquad d = \sqrt{r^2 + z^2}.$$ -/
theorem flux_identity {κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    ∫ r in Ioi (0 : ℝ), ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r) =
      2 * Real.pi * Real.sign z * Real.exp (-κ * |z|) := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [integral_Ioi_of_hasDerivAt_of_nonpos' (fun r _ ↦ hasDerivAt_fluxAntideriv hz)
      (fun r hr ↦ dipoleTerm_mul_two_pi_nonpos hκ hneg (mem_Ioi.mp hr))
      (tendsto_fluxAntideriv_atTop hκ hz), zero_sub, neg_fluxAntideriv_zero hz]
  · exact (hz rfl).elim
  · have h_nonneg : ∀ r ∈ Ioi (0 : ℝ),
        0 ≤ ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r) := by
      intro r hr
      rw [mem_Ioi] at hr
      exact mul_nonneg (ScatteringMedium.dipoleTerm_pos hκ hpos r).le (by positivity)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hasDerivAt_fluxAntideriv hz)
      h_nonneg (tendsto_fluxAntideriv_atTop hκ hz), zero_sub, neg_fluxAntideriv_zero hz]

/-- Integrability of the radial flux density $z(\kappa d + 1) e^{-\kappa d} d^{-3} (2\pi r)$
on $(0, \infty)$ for every $\kappa > 0$ and $z \ne 0$. -/
theorem integrableOn_dipoleTerm_mul_two_pi {κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r))
      (Ioi (0 : ℝ)) := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · exact integrableOn_Ioi_deriv_of_nonpos' (fun r _ ↦ hasDerivAt_fluxAntideriv hz)
      (fun r hr ↦ dipoleTerm_mul_two_pi_nonpos hκ hneg (mem_Ioi.mp hr))
      (tendsto_fluxAntideriv_atTop hκ hz)
  · exact (hz rfl).elim
  · have h_nonneg : ∀ r ∈ Ioi (0 : ℝ),
        0 ≤ ScatteringMedium.dipoleTerm κ z r * (2 * Real.pi * r) := by
      intro r hr
      rw [mem_Ioi] at hr
      exact mul_nonneg (ScatteringMedium.dipoleTerm_pos hκ hpos r).le (by positivity)
    exact integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_fluxAntideriv hz)
      h_nonneg (tendsto_fluxAntideriv_atTop hκ hz)

namespace ScatteringMedium

variable (m : ScatteringMedium)

/-- Exponential attenuation factor $a = e^{-\kappa z_r}$ of the primary point source. -/
@[expose] def realImageFactor : ℝ := Real.exp (-m.transportCoeff * m.realSourceDepth)

theorem realImageFactor_def :
    m.realImageFactor = Real.exp (-m.transportCoeff * m.realSourceDepth) := rfl

@[simp]
theorem realImageFactor_pos : 0 < m.realImageFactor := Real.exp_pos _

theorem realImageFactor_lt_one : m.realImageFactor < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos, m.realSourceDepth_pos])

/-- Exponential attenuation factor $b = e^{-\kappa (z_r + 2 z_b)}$ of the mirror virtual
source. -/
@[expose] def virtualImageFactor : ℝ := Real.exp (-m.transportCoeff * m.virtualSourceDepth)

theorem virtualImageFactor_def :
    m.virtualImageFactor = Real.exp (-m.transportCoeff * m.virtualSourceDepth) := rfl

@[simp]
theorem virtualImageFactor_pos : 0 < m.virtualImageFactor := Real.exp_pos _

theorem virtualImageFactor_lt_realImageFactor : m.virtualImageFactor < m.realImageFactor := by
  rw [virtualImageFactor_def, realImageFactor_def, virtualSourceDepth_def]
  exact Real.exp_lt_exp.mpr (by nlinarith [m.transportCoeff_pos, m.extrapolationDist_pos])

theorem virtualImageFactor_lt_one : m.virtualImageFactor < 1 :=
  lt_trans m.virtualImageFactor_lt_realImageFactor m.realImageFactor_lt_one

/-- Image-train geometric ratio $q = e^{-2\kappa (T + 2 z_b)}$ for a slab of thickness $T$. -/
@[expose] def slabImageRatio (T : ℝ) : ℝ :=
  Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist))

theorem slabImageRatio_def (T : ℝ) :
    m.slabImageRatio T = Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) := rfl

@[simp]
theorem slabImageRatio_pos (T : ℝ) : 0 < m.slabImageRatio T := Real.exp_pos _

theorem slabImageRatio_lt_one {T : ℝ} (hT : 0 < T) : m.slabImageRatio T < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos, m.extrapolationDist_pos])

/-- Semi-infinite dipole diffuse albedo $R_\infty = \frac{\alpha'}{2}(a + b)$
(Eq. (6)). -/
@[expose] def dipoleAlbedo : ℝ :=
  (m.alphaPrime / 2) * (m.realImageFactor + m.virtualImageFactor)

theorem dipoleAlbedo_def :
    m.dipoleAlbedo = (m.alphaPrime / 2) * (m.realImageFactor + m.virtualImageFactor) := rfl

@[simp]
theorem dipoleAlbedo_pos : 0 < m.dipoleAlbedo :=
  mul_pos (div_pos m.alphaPrime_pos (by norm_num))
    (add_pos m.realImageFactor_pos m.virtualImageFactor_pos)

/-- Closed-form geometry-aware diffuse albedo
$$R(T) = \frac{\alpha'}{2}\,\frac{(a - q/a) + (b - q/b)}{1 - q}$$
of a slab of thickness $T$ (Eq. (6)). -/
@[expose] def slabAlbedo (T : ℝ) : ℝ :=
  let a := m.realImageFactor
  let b := m.virtualImageFactor
  let q := m.slabImageRatio T
  (m.alphaPrime / 2) * (((a - q / a) + (b - q / b)) / (1 - q))

theorem slabAlbedo_def (T : ℝ) :
    m.slabAlbedo T =
      (m.alphaPrime / 2) *
        (((m.realImageFactor - m.slabImageRatio T / m.realImageFactor) +
          (m.virtualImageFactor - m.slabImageRatio T / m.virtualImageFactor)) /
          (1 - m.slabImageRatio T)) := rfl

/-- Integrating the semi-infinite dipole profile $R_d(r)$ over the surface yields $R_\infty$. -/
theorem integral_dipoleReflectance_eq_dipoleAlbedo :
    ∫ r in Ioi (0 : ℝ), m.dipoleReflectance r * (2 * Real.pi * r) = m.dipoleAlbedo := by
  have h_eq : (fun r : ℝ ↦ m.dipoleReflectance r * (2 * Real.pi * r)) =
      fun r : ℝ ↦ (m.alphaPrime / (4 * Real.pi)) *
        (dipoleTerm m.transportCoeff m.realSourceDepth r * (2 * Real.pi * r) +
          dipoleTerm m.transportCoeff m.virtualSourceDepth r * (2 * Real.pi * r)) := by
    ext r
    rw [dipoleReflectance_def]
    ring
  rw [h_eq, integral_const_mul, integral_add
    (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos m.realSourceDepth_pos.ne')
    (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos m.virtualSourceDepth_pos.ne'),
    flux_identity m.transportCoeff_pos m.realSourceDepth_pos.ne',
    flux_identity m.transportCoeff_pos m.virtualSourceDepth_pos.ne',
    Real.sign_of_pos m.realSourceDepth_pos, Real.sign_of_pos m.virtualSourceDepth_pos,
    abs_of_pos m.realSourceDepth_pos, abs_of_pos m.virtualSourceDepth_pos,
    dipoleAlbedo_def, realImageFactor_def, virtualImageFactor_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

private lemma realSourceDepth_lt_four_mul_extrapolationDist :
    m.realSourceDepth < 4 * m.extrapolationDist := by
  rw [realSourceDepth_def, extrapolationDist_def, diffusionCoeff_def]
  have hst : 0 < m.sigmaTPrime := m.sigmaTPrime_pos
  have hA : 1 ≤ m.boundaryFactor := m.one_le_boundaryFactor
  have h3st : 0 < 3 * m.sigmaTPrime := by positivity
  have h1 : 1 / m.sigmaTPrime < 4 * (2 * m.boundaryFactor * (1 / (3 * m.sigmaTPrime))) := by
    have : 4 * (2 * m.boundaryFactor * (1 / (3 * m.sigmaTPrime))) =
        (8 * m.boundaryFactor) / (3 * m.sigmaTPrime) := by ring
    rw [this, div_lt_div_iff₀ hst h3st]
    nlinarith
  exact h1

private lemma multipoleRealDepth_pos_of_nonneg {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < m.multipoleRealDepth T n := by
  rw [multipoleRealDepth_def, Int.cast_natCast]
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (by linarith [m.extrapolationDist_pos])
  linarith [m.realSourceDepth_pos, m.extrapolationDist_pos]

private lemma multipoleRealDepth_neg_of_negSucc {T : ℝ} (hT : 0 < T) (n : ℕ) :
    m.multipoleRealDepth T (Int.negSucc n) < 0 := by
  rw [multipoleRealDepth_def, Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  have hzr := m.realSourceDepth_lt_four_mul_extrapolationDist
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (by linarith [m.extrapolationDist_pos])
  nlinarith [m.extrapolationDist_pos]

private lemma multipoleVirtualDepth_pos_of_succ {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < m.multipoleVirtualDepth T ((n : ℤ) + 1) := by
  rw [multipoleVirtualDepth_def]
  push_cast
  have h_zr_lt_2zb : m.realSourceDepth < 2 * m.extrapolationDist := by
    rw [realSourceDepth_def, extrapolationDist_def, diffusionCoeff_def]
    have hA : 1 ≤ m.boundaryFactor := m.one_le_boundaryFactor
    have hst : 0 < m.sigmaTPrime := m.sigmaTPrime_pos
    have h1 : 1 / m.sigmaTPrime < 4 * (1 / (3 * m.sigmaTPrime)) := by
      have : 1 / m.sigmaTPrime = 3 * (1 / (3 * m.sigmaTPrime)) := by field_simp
      linarith [show 0 < 1 / (3 * m.sigmaTPrime) by positivity]
    nlinarith [show 0 < 1 / (3 * m.sigmaTPrime) by positivity]
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (by linarith [m.extrapolationDist_pos])
  have h_lhs : 2 * ((n : ℝ) + 1) * (T + 2 * m.extrapolationDist) -
      m.realSourceDepth - 2 * m.extrapolationDist =
      2 * (n : ℝ) * (T + 2 * m.extrapolationDist) + 2 * T +
        (2 * m.extrapolationDist - m.realSourceDepth) := by ring
  linarith [m.extrapolationDist_pos, h_zr_lt_2zb, h_lhs]

private lemma multipoleVirtualDepth_neg_of_nonpos {T : ℝ} (hT : 0 < T) (n : ℕ) :
    m.multipoleVirtualDepth T (-(n : ℤ)) < 0 := by
  rw [multipoleVirtualDepth_def, Int.cast_neg, Int.cast_natCast]
  have h_nonneg : 0 ≤ 2 * (n : ℝ) * (T + 2 * m.extrapolationDist) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (by linarith [m.extrapolationDist_pos])
  linarith [m.realSourceDepth_pos, m.extrapolationDist_pos]

private lemma lintegral_norm_dipoleTerm_mul_two_pi {κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0) :
    ∫⁻ r in Ioi (0 : ℝ), ‖dipoleTerm κ z r * (2 * Real.pi * r)‖ₑ =
      ENNReal.ofReal (2 * Real.pi * Real.exp (-κ * |z|)) := by
  have h_abs_eq : (fun r : ℝ ↦ ‖dipoleTerm κ z r * (2 * Real.pi * r)‖ₑ) =
      fun r : ℝ ↦ ENNReal.ofReal |dipoleTerm κ z r * (2 * Real.pi * r)| := by
    ext r
    rw [Real.eNorm_eq_ofReal_abs]
  rw [h_abs_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_dipoleTerm_mul_two_pi hκ hz).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  congr 1
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have h_ae :
        (fun r : ℝ ↦ |dipoleTerm κ z r * (2 * Real.pi * r)|) =ᶠ[ae (volume.restrict (Ioi 0))]
          fun r : ℝ ↦ -(dipoleTerm κ z r * (2 * Real.pi * r)) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      exact abs_of_nonpos (dipoleTerm_mul_two_pi_nonpos hκ hneg (mem_Ioi.mp hr))
    rw [integral_congr_ae h_ae, integral_neg, flux_identity hκ hz, Real.sign_of_neg hneg]
    ring
  · exact (hz rfl).elim
  · have h_ae :
        (fun r : ℝ ↦ |dipoleTerm κ z r * (2 * Real.pi * r)|) =ᶠ[ae (volume.restrict (Ioi 0))]
          fun r : ℝ ↦ dipoleTerm κ z r * (2 * Real.pi * r) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      rw [mem_Ioi] at hr
      exact abs_of_nonneg (mul_nonneg (dipoleTerm_pos hκ hpos r).le (by positivity))
    rw [integral_congr_ae h_ae, flux_identity hκ hz, Real.sign_of_pos hpos]
    ring

private def intNatSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma summable_exp_neg_multipoleRealDepth {T : ℝ} (hT : 0 < T) :
    Summable (fun i : ℤ ↦ Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|)) := by
  rw [← Equiv.summable_iff intNatSumEquiv]
  refine Summable.sum (f := fun s : ℕ ⊕ ℕ ↦
    Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv s)|)) ?_ ?_
  · have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inl n))|) =
          m.realImageFactor * (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : intNatSumEquiv (Sum.inl n) = (n : ℤ) := rfl
      rw [h_eval, abs_of_pos (m.multipoleRealDepth_pos_of_nonneg hT n), multipoleRealDepth_def,
        Int.cast_natCast, realImageFactor_def, slabImageRatio_def,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT)).summable.mul_left _).congr fun n ↦ (h_eq n).symm
  · have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inr n))|) =
          (m.slabImageRatio T / m.realImageFactor) * (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : intNatSumEquiv (Sum.inr n) = Int.negSucc n := rfl
      rw [h_eval, abs_of_neg (m.multipoleRealDepth_neg_of_negSucc hT n), multipoleRealDepth_def,
        Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        realImageFactor_def, slabImageRatio_def,
        div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT)).summable.mul_left _).congr fun n ↦ (h_eq n).symm

private lemma summable_exp_neg_multipoleVirtualDepth {T : ℝ} (hT : 0 < T) :
    Summable (fun i : ℤ ↦ Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) := by
  rw [← Equiv.summable_iff intNatSumEquiv]
  refine Summable.sum (f := fun s : ℕ ⊕ ℕ ↦
    Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv s)|)) ?_ ?_
  · rw [← summable_nat_add_iff 1]
    have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff *
          |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl (n + 1)))|) =
          (m.slabImageRatio T / m.virtualImageFactor) * (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : intNatSumEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by simp [intNatSumEquiv]
      rw [h_eval, abs_of_pos (m.multipoleVirtualDepth_pos_of_succ hT n), multipoleVirtualDepth_def,
        virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
        div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      push_cast
      congr 1
      ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT)).summable.mul_left _).congr fun n ↦ (h_eq n).symm
  · have h_eq : ∀ n : ℕ,
        Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inr n))|) =
          (m.virtualImageFactor * m.slabImageRatio T) * (m.slabImageRatio T) ^ n := by
      intro n
      have h_eval : intNatSumEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
        simp [intNatSumEquiv, Int.negSucc_eq]
      rw [h_eval, abs_of_neg (m.multipoleVirtualDepth_neg_of_nonpos hT (n + 1)),
        multipoleVirtualDepth_def]
      push_cast
      rw [virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
      (m.slabImageRatio_lt_one hT)).summable.mul_left _).congr fun n ↦ (h_eq n).symm

/-- **Proposition 1, Eq. (6)**: integrating the
finite-slab multipole reflectance profile $R_d(r; T)$ over the surface yields the closed-form
geometry-aware diffuse albedo $R(T)$ for every slab thickness $T > 0$. -/
theorem integral_multipoleReflectance_eq_slabAlbedo {T : ℝ} (hT : 0 < T) :
    ∫ r in Ioi (0 : ℝ), m.multipoleReflectance T r * (2 * Real.pi * r) = m.slabAlbedo T := by
  have h_rewr : (fun r : ℝ ↦ m.multipoleReflectance T r * (2 * Real.pi * r)) =
      fun r : ℝ ↦ (m.alphaPrime / (4 * Real.pi)) *
        ∑' i : ℤ, (m.multipoleSummand T r i * (2 * Real.pi * r)) := by
    ext r
    rw [multipoleReflectance_def, mul_assoc, ← tsum_mul_right]
  rw [h_rewr, integral_const_mul]
  have hz_r_ne : ∀ i : ℤ, m.multipoleRealDepth T i ≠ 0 := by
    intro i
    rcases i with n | n
    · exact (m.multipoleRealDepth_pos_of_nonneg hT n).ne'
    · exact (m.multipoleRealDepth_neg_of_negSucc hT n).ne
  have hz_v_ne : ∀ i : ℤ, m.multipoleVirtualDepth T i ≠ 0 := by
    intro i
    rcases i with (_ | n) | n
    · exact (m.multipoleVirtualDepth_neg_of_nonpos hT 0).ne
    · exact (m.multipoleVirtualDepth_pos_of_succ hT n).ne'
    · have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [this]
      exact (m.multipoleVirtualDepth_neg_of_nonpos hT (n + 1)).ne
  have h_meas : ∀ i : ℤ,
      AEStronglyMeasurable (fun r : ℝ ↦ m.multipoleSummand T r i * (2 * Real.pi * r))
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro i
    have h_int := (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_r_ne i)).sub
      (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_v_ne i))
    have h_eq_fn : (fun r : ℝ ↦ m.multipoleSummand T r i * (2 * Real.pi * r)) =
        fun r : ℝ ↦
          dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r * (2 * Real.pi * r) -
            dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T i) r * (2 * Real.pi * r) := by
      ext r; rw [multipoleSummand_def]; ring
    rw [h_eq_fn]
    exact h_int.aestronglyMeasurable
  have h_dom_real : Summable (fun i : ℤ ↦
      2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) +
        2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) :=
    ((m.summable_exp_neg_multipoleRealDepth hT).mul_left _).add
      ((m.summable_exp_neg_multipoleVirtualDepth hT).mul_left _)
  have h_lint : ∑' i : ℤ,
      ∫⁻ r in Ioi (0 : ℝ), ‖m.multipoleSummand T r i * (2 * Real.pi * r)‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i : ℤ,
        (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) +
          2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)))) ?_
    calc
      ∑' i : ℤ, ∫⁻ r in Ioi (0 : ℝ), ‖m.multipoleSummand T r i * (2 * Real.pi * r)‖ₑ
        ≤ ∑' i : ℤ,
            ((∫⁻ r in Ioi (0 : ℝ),
                ‖dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r * (2 * Real.pi * r)‖ₑ) +
              ∫⁻ r in Ioi (0 : ℝ),
                ‖dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T i) r *
                  (2 * Real.pi * r)‖ₑ) := by
          refine tsum_le_tsum fun i ↦ ?_
          have h_meas1 : AEMeasurable (fun r : ℝ ↦
              ‖dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r * (2 * Real.pi * r)‖ₑ)
              (volume.restrict (Ioi 0)) := by
            simp only [dipoleTerm_def]
            fun_prop
          refine le_trans (lintegral_mono fun r ↦ ?_)
            (lintegral_add_left' h_meas1 _).le
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [multipoleSummand_def, sub_mul]
          exact abs_sub _ _
      _ = ∑' i : ℤ, ENNReal.ofReal
            (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) +
              2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) := by
          congr 1; ext i
          have h1 := lintegral_norm_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_r_ne i)
          have h2 := lintegral_norm_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_v_ne i)
          have hp1 :
              0 ≤ 2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have hp2 :
              0 ≤ 2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          rw [h1, h2, ← ENNReal.ofReal_add hp1 hp2]
      _ = ENNReal.ofReal (∑' i : ℤ,
            (2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) +
              2 * Real.pi * Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_dom_real).symm
  rw [integral_tsum h_meas h_lint]
  have h_term_int : ∀ i : ℤ,
      (∫ r in Ioi (0 : ℝ), m.multipoleSummand T r i * (2 * Real.pi * r)) =
        (2 * Real.pi) *
          (Real.sign (m.multipoleRealDepth T i) *
              Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|) -
            Real.sign (m.multipoleVirtualDepth T i) *
              Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) := by
    intro i
    have hsub : (fun r : ℝ ↦ m.multipoleSummand T r i * (2 * Real.pi * r)) =
        fun r : ℝ ↦ dipoleTerm m.transportCoeff (m.multipoleRealDepth T i) r * (2 * Real.pi * r) -
          dipoleTerm m.transportCoeff (m.multipoleVirtualDepth T i) r * (2 * Real.pi * r) := by
      ext r; rw [multipoleSummand_def]; ring
    rw [hsub, integral_sub
      (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_r_ne i))
      (integrableOn_dipoleTerm_mul_two_pi m.transportCoeff_pos (hz_v_ne i)),
      flux_identity m.transportCoeff_pos (hz_r_ne i),
      flux_identity m.transportCoeff_pos (hz_v_ne i)]
    ring
  simp_rw [h_term_int, tsum_mul_left]
  -- Evaluate the two geometric series over ℤ
  have h_sum_real : Summable (fun i : ℤ ↦
      Real.sign (m.multipoleRealDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|)) := by
    refine Summable.of_norm_bounded (m.summable_exp_neg_multipoleRealDepth hT) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsign : |Real.sign (m.multipoleRealDepth T i)| ≤ 1 := by
      rcases lt_trichotomy (m.multipoleRealDepth T i) 0 with hn | hz | hp
      · simp [Real.sign_of_neg hn]
      · simp [hz]
      · simp [Real.sign_of_pos hp]
    nlinarith [Real.exp_pos (-m.transportCoeff * |m.multipoleRealDepth T i|)]
  have h_sum_virt : Summable (fun i : ℤ ↦
      Real.sign (m.multipoleVirtualDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) := by
    refine Summable.of_norm_bounded (m.summable_exp_neg_multipoleVirtualDepth hT) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsign : |Real.sign (m.multipoleVirtualDepth T i)| ≤ 1 := by
      rcases lt_trichotomy (m.multipoleVirtualDepth T i) 0 with hn | hz | hp
      · simp [Real.sign_of_neg hn]
      · simp [hz]
      · simp [Real.sign_of_pos hp]
    nlinarith [Real.exp_pos (-m.transportCoeff * |m.multipoleVirtualDepth T i|)]
  rw [h_sum_real.tsum_sub h_sum_virt]
  have h_real_val : (∑' i : ℤ,
      Real.sign (m.multipoleRealDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleRealDepth T i|)) =
      (m.realImageFactor - m.slabImageRatio T / m.realImageFactor) / (1 - m.slabImageRatio T) := by
    rw [← Equiv.tsum_eq intNatSumEquiv]
    have h_sum_pair : Summable (fun s : ℕ ⊕ ℕ ↦
        Real.sign (m.multipoleRealDepth T (intNatSumEquiv s)) *
          Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv s)|)) :=
      (Equiv.summable_iff intNatSumEquiv).mpr h_sum_real
    rw [Summable.tsum_sum (h_sum_pair.comp_injective Sum.inl_injective)
      (h_sum_pair.comp_injective Sum.inr_injective)]
    have h_pos_branch : (∑' n : ℕ,
        Real.sign (m.multipoleRealDepth T (intNatSumEquiv (Sum.inl n))) *
          Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inl n))|)) =
        m.realImageFactor / (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleRealDepth T (intNatSumEquiv (Sum.inl n))) *
            Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inl n))|)) =
          fun n : ℕ ↦ m.realImageFactor * (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : intNatSumEquiv (Sum.inl n) = (n : ℤ) := rfl
        rw [h_eval, Real.sign_of_pos (m.multipoleRealDepth_pos_of_nonneg hT n), one_mul,
          abs_of_pos (m.multipoleRealDepth_pos_of_nonneg hT n), multipoleRealDepth_def,
          Int.cast_natCast, realImageFactor_def, slabImageRatio_def,
          ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT)).mul_left _).tsum_eq
    have h_neg_branch : (∑' n : ℕ,
        Real.sign (m.multipoleRealDepth T (intNatSumEquiv (Sum.inr n))) *
          Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inr n))|)) =
        -(m.slabImageRatio T / m.realImageFactor) / (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleRealDepth T (intNatSumEquiv (Sum.inr n))) *
            Real.exp (-m.transportCoeff * |m.multipoleRealDepth T (intNatSumEquiv (Sum.inr n))|)) =
          fun n : ℕ ↦ -(m.slabImageRatio T / m.realImageFactor) * (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : intNatSumEquiv (Sum.inr n) = Int.negSucc n := rfl
        rw [h_eval, Real.sign_of_neg (m.multipoleRealDepth_neg_of_negSucc hT n),
          abs_of_neg (m.multipoleRealDepth_neg_of_negSucc hT n), multipoleRealDepth_def,
          Int.negSucc_eq]
        push_cast
        rw [realImageFactor_def, slabImageRatio_def, div_eq_mul_inv, ← Real.exp_neg,
          ← Real.exp_nat_mul, ← Real.exp_add,
          show -1 * Real.exp (-m.transportCoeff *
              -(2 * -((n : ℝ) + 1) * (T + 2 * m.extrapolationDist) + m.realSourceDepth)) =
            -(Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist) +
                -(-m.transportCoeff * m.realSourceDepth)) *
              Real.exp ((n : ℝ) * (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)))) by
            rw [← Real.exp_add]; ring]
        ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT)).mul_left _).tsum_eq
    rw [h_pos_branch, h_neg_branch]
    ring
  have h_virt_val : (∑' i : ℤ,
      Real.sign (m.multipoleVirtualDepth T i) *
        Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T i|)) =
      -(m.virtualImageFactor - m.slabImageRatio T / m.virtualImageFactor) /
        (1 - m.slabImageRatio T) := by
    rw [← Equiv.tsum_eq intNatSumEquiv]
    have h_sum_pair : Summable (fun s : ℕ ⊕ ℕ ↦
        Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv s)) *
          Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv s)|)) :=
      (Equiv.summable_iff intNatSumEquiv).mpr h_sum_virt
    have h_inl_sum : Summable (fun n : ℕ ↦
        Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl n))) *
          Real.exp
            (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl n))|)) :=
      h_sum_pair.comp_injective Sum.inl_injective
    rw [Summable.tsum_sum h_inl_sum (h_sum_pair.comp_injective Sum.inr_injective),
      h_inl_sum.tsum_eq_zero_add]
    have h_zero_term :
        Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl 0))) *
          Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl 0))|) =
        -m.virtualImageFactor := by
      have h_eval0 : intNatSumEquiv (Sum.inl 0) = -(0 : ℕ) := rfl
      rw [h_eval0, Real.sign_of_neg (m.multipoleVirtualDepth_neg_of_nonpos hT 0),
        abs_of_neg (m.multipoleVirtualDepth_neg_of_nonpos hT 0), multipoleVirtualDepth_def,
        virtualImageFactor_def, virtualSourceDepth_def]
      simp only [Nat.cast_zero, neg_zero, Int.cast_zero, mul_zero, zero_mul, zero_sub]
      ring
    have h_pos_branch : (∑' n : ℕ,
        Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl (n + 1)))) *
          Real.exp (-m.transportCoeff *
            |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl (n + 1)))|)) =
        (m.slabImageRatio T / m.virtualImageFactor) / (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl (n + 1)))) *
            Real.exp (-m.transportCoeff *
              |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inl (n + 1)))|)) =
          fun n : ℕ ↦ (m.slabImageRatio T / m.virtualImageFactor) * (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : intNatSumEquiv (Sum.inl (n + 1)) = (n : ℤ) + 1 := by
          simp [intNatSumEquiv]
        rw [h_eval,
          Real.sign_of_pos (m.multipoleVirtualDepth_pos_of_succ hT n), one_mul,
          abs_of_pos (m.multipoleVirtualDepth_pos_of_succ hT n), multipoleVirtualDepth_def,
          virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
          div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        push_cast
        ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT)).mul_left _).tsum_eq
    have h_neg_branch : (∑' n : ℕ,
        Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inr n))) *
          Real.exp (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inr n))|)) =
        -m.virtualImageFactor * m.slabImageRatio T / (1 - m.slabImageRatio T) := by
      have h_eq : (fun n : ℕ ↦
          Real.sign (m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inr n))) *
            Real.exp
              (-m.transportCoeff * |m.multipoleVirtualDepth T (intNatSumEquiv (Sum.inr n))|)) =
          fun n : ℕ ↦ (-m.virtualImageFactor * m.slabImageRatio T) * (m.slabImageRatio T) ^ n := by
        ext n
        have h_eval : intNatSumEquiv (Sum.inr n) = -((n + 1 : ℕ) : ℤ) := by
          simp [intNatSumEquiv, Int.negSucc_eq]
        rw [h_eval, Real.sign_of_neg (m.multipoleVirtualDepth_neg_of_nonpos hT (n + 1)),
          abs_of_neg (m.multipoleVirtualDepth_neg_of_nonpos hT (n + 1)), multipoleVirtualDepth_def]
        push_cast
        rw [virtualImageFactor_def, virtualSourceDepth_def, slabImageRatio_def,
          show (-Real.exp (-m.transportCoeff * (m.realSourceDepth + 2 * m.extrapolationDist)) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist))) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n =
            -(Real.exp (-m.transportCoeff * (m.realSourceDepth + 2 * m.extrapolationDist)) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) *
              Real.exp (-2 * m.transportCoeff * (T + 2 * m.extrapolationDist)) ^ n) by ring,
          neg_one_mul]
        congr 1
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [h_eq, div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one (m.slabImageRatio_pos T).le
        (m.slabImageRatio_lt_one hT)).mul_left _).tsum_eq
    rw [h_zero_term, h_pos_branch, h_neg_branch]
    have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT).ne'
    field_simp
    ring
  rw [h_real_val, h_virt_val, slabAlbedo_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hq_ne : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT).ne'
  field_simp
  ring

/-- Positivity of the slab diffuse albedo $R(T) > 0$ whenever $T + z_b > z_r$ (in particular
for every diffusive slab thickness $T > z_r$). -/
theorem slabAlbedo_pos {T : ℝ} (hT : 0 < T)
    (h_thick : m.realSourceDepth < T + m.extrapolationDist) :
    0 < m.slabAlbedo T := by
  rw [slabAlbedo_def]
  have h1q : 0 < 1 - m.slabImageRatio T := sub_pos.mpr (m.slabImageRatio_lt_one hT)
  have hq_lt_ab : m.slabImageRatio T < m.realImageFactor * m.virtualImageFactor := by
    rw [slabImageRatio_def, realImageFactor_def, virtualImageFactor_def, virtualSourceDepth_def,
      ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by nlinarith [m.transportCoeff_pos])
  have hnum : 0 < (m.realImageFactor - m.slabImageRatio T / m.realImageFactor) +
      (m.virtualImageFactor - m.slabImageRatio T / m.virtualImageFactor) := by
    have ha : 0 < m.realImageFactor := m.realImageFactor_pos
    have hb : 0 < m.virtualImageFactor := m.virtualImageFactor_pos
    have h_id : (m.realImageFactor - m.slabImageRatio T / m.realImageFactor) +
        (m.virtualImageFactor - m.slabImageRatio T / m.virtualImageFactor) =
        (m.realImageFactor + m.virtualImageFactor) *
          (1 - m.slabImageRatio T / (m.realImageFactor * m.virtualImageFactor)) := by
      field_simp
      ring
    rw [h_id]
    exact mul_pos (add_pos ha hb) (sub_pos.mpr ((div_lt_one (mul_pos ha hb)).mpr hq_lt_ab))
  exact mul_pos (div_pos m.alphaPrime_pos (by norm_num)) (div_pos hnum h1q)

/-- For every finite slab thickness $T > 0$, the slab diffuse albedo $R(T)$ is strictly less
than the semi-infinite dipole albedo $R_\infty$. -/
theorem slabAlbedo_lt_dipoleAlbedo {T : ℝ} (hT : 0 < T) :
    m.slabAlbedo T < m.dipoleAlbedo := by
  rw [slabAlbedo_def, dipoleAlbedo_def]
  refine mul_lt_mul_of_pos_left ?_ (div_pos m.alphaPrime_pos (by norm_num))
  have h1q : 0 < 1 - m.slabImageRatio T := sub_pos.mpr (m.slabImageRatio_lt_one hT)
  rw [div_lt_iff₀ h1q]
  have ha : 0 < m.realImageFactor := m.realImageFactor_pos
  have hb : 0 < m.virtualImageFactor := m.virtualImageFactor_pos
  have ha1 : m.realImageFactor < 1 := m.realImageFactor_lt_one
  have hb1 : m.virtualImageFactor < 1 := m.virtualImageFactor_lt_one
  have h_diff : (m.realImageFactor + m.virtualImageFactor) * (1 - m.slabImageRatio T) -
      ((m.realImageFactor - m.slabImageRatio T / m.realImageFactor) +
        (m.virtualImageFactor - m.slabImageRatio T / m.virtualImageFactor)) =
      m.slabImageRatio T * ((1 / m.realImageFactor - m.realImageFactor) +
        (1 / m.virtualImageFactor - m.virtualImageFactor)) := by
    field_simp
    ring
  have h_pos1 : 0 < 1 / m.realImageFactor - m.realImageFactor := by
    rw [sub_pos, lt_div_iff₀ ha]
    nlinarith
  have h_pos2 : 0 < 1 / m.virtualImageFactor - m.virtualImageFactor := by
    rw [sub_pos, lt_div_iff₀ hb]
    nlinarith
  linarith [mul_pos (m.slabImageRatio_pos T) (add_pos h_pos1 h_pos2)]

/-- Material-dependent prefactor
$$C = \frac{(1/a + 1/b) - (a + b)}{a + b}\,e^{-4\kappa z_b}$$
governing the leading dipole albedo error (Eq. (7)). -/
@[expose] def slabAlbedoPrefactor : ℝ :=
  (((1 / m.realImageFactor + 1 / m.virtualImageFactor) -
    (m.realImageFactor + m.virtualImageFactor)) /
    (m.realImageFactor + m.virtualImageFactor)) *
    Real.exp (-4 * m.transportCoeff * m.extrapolationDist)

theorem slabAlbedoPrefactor_def :
    m.slabAlbedoPrefactor =
      (((1 / m.realImageFactor + 1 / m.virtualImageFactor) -
        (m.realImageFactor + m.virtualImageFactor)) /
        (m.realImageFactor + m.virtualImageFactor)) *
        Real.exp (-4 * m.transportCoeff * m.extrapolationDist) := rfl

@[simp]
theorem slabAlbedoPrefactor_pos : 0 < m.slabAlbedoPrefactor := by
  rw [slabAlbedoPrefactor_def]
  have ha : 0 < m.realImageFactor := m.realImageFactor_pos
  have hb : 0 < m.virtualImageFactor := m.virtualImageFactor_pos
  have ha1 : m.realImageFactor < 1 := m.realImageFactor_lt_one
  have hb1 : m.virtualImageFactor < 1 := m.virtualImageFactor_lt_one
  have h_pos1 : 0 < 1 / m.realImageFactor - m.realImageFactor := by
    rw [sub_pos, lt_div_iff₀ ha]; nlinarith
  have h_pos2 : 0 < 1 / m.virtualImageFactor - m.virtualImageFactor := by
    rw [sub_pos, lt_div_iff₀ hb]; nlinarith
  have h_num : 0 < (1 / m.realImageFactor + 1 / m.virtualImageFactor) -
      (m.realImageFactor + m.virtualImageFactor) := by linarith
  exact mul_pos (div_pos h_num (add_pos ha hb)) (Real.exp_pos _)

/-- Relative diffuse-albedo deficit $1 - R(T) / R_\infty$ (Eq. (7)). -/
@[expose] def slabAlbedoDeficit (T : ℝ) : ℝ :=
  1 - m.slabAlbedo T / m.dipoleAlbedo

theorem slabAlbedoDeficit_def (T : ℝ) :
    m.slabAlbedoDeficit T = 1 - m.slabAlbedo T / m.dipoleAlbedo := rfl

/-- Exact rational expression for the diffuse-albedo deficit $1 - R(T) / R_\infty$
(proof of Proposition 1, line 458). -/
theorem slabAlbedoDeficit_eq {T : ℝ} (hT : 0 < T) :
    m.slabAlbedoDeficit T =
      (m.slabImageRatio T / (1 - m.slabImageRatio T)) *
        (((1 / m.realImageFactor + 1 / m.virtualImageFactor) -
          (m.realImageFactor + m.virtualImageFactor)) /
          (m.realImageFactor + m.virtualImageFactor)) := by
  rw [slabAlbedoDeficit_def, slabAlbedo_def, dipoleAlbedo_def]
  have hap : m.alphaPrime ≠ 0 := m.alphaPrime_pos.ne'
  have hab : m.realImageFactor + m.virtualImageFactor ≠ 0 :=
    (add_pos m.realImageFactor_pos m.virtualImageFactor_pos).ne'
  have ha : m.realImageFactor ≠ 0 := m.realImageFactor_pos.ne'
  have hb : m.virtualImageFactor ≠ 0 := m.virtualImageFactor_pos.ne'
  have h1q : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT).ne'
  field_simp
  ring

/-- **Proposition 1, Eq. (7)**: the finite-slab
albedo deficit $1 - R(T)/R_\infty$ decays exponentially with universal rate $2$ in optical
thickness $\tau = \kappa T = T/\ell_d$,
$$1 - \frac{R(T)}{R_\infty} = C\,e^{-2\tau} + \mathcal{O}(e^{-4\tau}) \qquad (T \to \infty).$$ -/
theorem slabAlbedoDeficit_isBigO :
    (fun T : ℝ ↦ m.slabAlbedoDeficit T - m.slabAlbedoPrefactor *
      Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
      (fun T : ℝ ↦ Real.exp (-4 * (m.transportCoeff * T))) := by
  let p := Real.exp (-4 * m.transportCoeff * m.extrapolationDist)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt_one : p < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos, m.extrapolationDist_pos])
  have hq_fac : ∀ T : ℝ, m.slabImageRatio T = p * Real.exp (-2 * (m.transportCoeff * T)) := by
    intro T
    rw [slabImageRatio_def]
    dsimp only [p]
    rw [← Real.exp_add]
    congr 1
    ring
  have h_rem : ∀ T : ℝ, 0 < T →
      m.slabAlbedoDeficit T - m.slabAlbedoPrefactor * Real.exp (-2 * (m.transportCoeff * T)) =
        (m.slabAlbedoPrefactor * p / (1 - m.slabImageRatio T)) *
          Real.exp (-4 * (m.transportCoeff * T)) := by
    intro T hT
    have h1q : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr (m.slabImageRatio_lt_one hT).ne'
    rw [m.slabAlbedoDeficit_eq hT, slabAlbedoPrefactor_def, hq_fac T]
    have h4 : Real.exp (-4 * (m.transportCoeff * T)) =
        Real.exp (-2 * (m.transportCoeff * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h4]
    set K := ((1 / m.realImageFactor + 1 / m.virtualImageFactor) -
      (m.realImageFactor + m.virtualImageFactor)) /
      (m.realImageFactor + m.virtualImageFactor)
    set e := Real.exp (-2 * (m.transportCoeff * T))
    change (p * e / (1 - p * e)) * K - (K * p) * e = ((K * p) * p / (1 - p * e)) * e ^ 2
    have h1pe : 1 - p * e ≠ 0 := by
      have h_eq : p * e = m.slabImageRatio T := (hq_fac T).symm
      rw [h_eq]
      exact h1q
    field_simp
    ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨m.slabAlbedoPrefactor * p / (1 - p), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hq_lt : m.slabImageRatio T < p := by
    rw [hq_fac T]
    have hexp_lt : Real.exp (-2 * (m.transportCoeff * T)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos])
    nlinarith [Real.exp_pos (-2 * (m.transportCoeff * T))]
  have h_den : 1 - p ≤ 1 - m.slabImageRatio T := by linarith
  have h_den_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have h_coeff_le :
      m.slabAlbedoPrefactor * p / (1 - m.slabImageRatio T) ≤
        m.slabAlbedoPrefactor * p / (1 - p) :=
    div_le_div_of_nonneg_left (mul_nonneg m.slabAlbedoPrefactor_pos.le hp_pos.le) h_den_pos h_den
  have h_rem_nonneg :
      0 ≤ (m.slabAlbedoPrefactor * p / (1 - m.slabImageRatio T)) *
        Real.exp (-4 * (m.transportCoeff * T)) :=
    mul_nonneg (div_nonneg (mul_nonneg m.slabAlbedoPrefactor_pos.le hp_pos.le) (by linarith))
      (Real.exp_pos _).le
  rw [h_rem T hT, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h_rem_nonneg,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right h_coeff_le (Real.exp_pos _).le

/-- Truth-normalized relative dipole albedo error $R_\infty / R(T) - 1$ (Section 3, line 466). -/
@[expose] def slabRelativeError (T : ℝ) : ℝ :=
  m.dipoleAlbedo / m.slabAlbedo T - 1

theorem slabRelativeError_def (T : ℝ) :
    m.slabRelativeError T = m.dipoleAlbedo / m.slabAlbedo T - 1 := rfl

/-- Exact algebraic identity linking the truth-normalized relative error $R_\infty / R(T) - 1$
and the albedo deficit $\Delta(T) = 1 - R(T)/R_\infty$:
$$\frac{R_\infty}{R(T)} - 1 - \Delta(T) = \frac{\Delta(T)^2}{1 - \Delta(T)}.$$ -/
theorem slabRelativeError_sub_slabAlbedoDeficit {T : ℝ} (hT : 0 < T)
    (h_thick : m.realSourceDepth < T + m.extrapolationDist) :
    m.slabRelativeError T - m.slabAlbedoDeficit T =
      (m.slabAlbedoDeficit T) ^ 2 / (1 - m.slabAlbedoDeficit T) := by
  have hR_pos : 0 < m.slabAlbedo T := m.slabAlbedo_pos hT h_thick
  have hR_ne : m.slabAlbedo T ≠ 0 := hR_pos.ne'
  have hRinf_ne : m.dipoleAlbedo ≠ 0 := m.dipoleAlbedo_pos.ne'
  rw [slabRelativeError_def, slabAlbedoDeficit_def]
  have h_sub : 1 - (1 - m.slabAlbedo T / m.dipoleAlbedo) =
      m.slabAlbedo T / m.dipoleAlbedo := by ring
  rw [h_sub]
  field_simp

/-- **Section 3 (line 466)**: normalizing the dipole albedo error by the true finite-slab albedo
$R(T)$ yields $R_\infty / R(T) - 1 = C\,e^{-2\tau} + \mathcal{O}(e^{-4\tau})$ as $T \to \infty$,
sharing the exact same leading term and exponential rate as Eq. (7). -/
theorem slabRelativeError_isBigO :
    (fun T : ℝ ↦ m.slabRelativeError T - m.slabAlbedoPrefactor *
      Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
      (fun T : ℝ ↦ Real.exp (-4 * (m.transportCoeff * T))) := by
  let p := Real.exp (-4 * m.transportCoeff * m.extrapolationDist)
  let K := ((1 / m.realImageFactor + 1 / m.virtualImageFactor) -
    (m.realImageFactor + m.virtualImageFactor)) /
    (m.realImageFactor + m.virtualImageFactor)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt_one : p < 1 := Real.exp_lt_one_iff.mpr
    (by nlinarith [m.transportCoeff_pos, m.extrapolationDist_pos])
  have hK_pos : 0 < K := by
    have hC : m.slabAlbedoPrefactor = K * p := rfl
    have hCp : 0 < K * p := hC ▸ m.slabAlbedoPrefactor_pos
    exact pos_of_mul_pos_left hCp hp_pos.le
  have hq_fac : ∀ T : ℝ, m.slabImageRatio T = p * Real.exp (-2 * (m.transportCoeff * T)) := by
    intro T
    rw [slabImageRatio_def]
    dsimp only [p]
    rw [← Real.exp_add]
    congr 1
    ring
  have h_diff_bigO :
      (fun T : ℝ ↦ m.slabRelativeError T - m.slabAlbedoDeficit T) =O[atTop]
        (fun T : ℝ ↦ Real.exp (-4 * (m.transportCoeff * T))) := by
    rw [Asymptotics.isBigO_iff]
    let M := K * p / (1 - p)
    refine ⟨2 * M ^ 2, ?_⟩
    let T₀ := max 1 (max (m.realSourceDepth + 1)
      (Real.log (2 * (1 + K) * p) / (2 * m.transportCoeff)))
    filter_upwards [eventually_gt_atTop T₀] with T hT0
    have hT1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) hT0
    have hT : 0 < T := lt_trans zero_lt_one hT1
    have hT_thick : m.realSourceDepth < T + m.extrapolationDist := by
      have h1 : m.realSourceDepth + 1 < T :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT0
      linarith [m.extrapolationDist_pos]
    have hq_pos : 0 < m.slabImageRatio T := m.slabImageRatio_pos T
    have hq_lt_p : m.slabImageRatio T < p := by
      rw [hq_fac T]
      have hexp_lt : Real.exp (-2 * (m.transportCoeff * T)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [m.transportCoeff_pos])
      nlinarith [Real.exp_pos (-2 * (m.transportCoeff * T))]
    have hq_lt_one : m.slabImageRatio T < 1 := lt_trans hq_lt_p hp_lt_one
    have h_small : (1 + K) * m.slabImageRatio T ≤ 1 / 2 := by
      have hT_log : Real.log (2 * (1 + K) * p) / (2 * m.transportCoeff) < T :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hT0
      have h2k : 0 < 2 * m.transportCoeff := mul_pos zero_lt_two m.transportCoeff_pos
      have hlog_lt : Real.log (2 * (1 + K) * p) < 2 * m.transportCoeff * T := by
        rw [div_lt_iff₀ h2k] at hT_log
        linarith
      have h_arg_pos : 0 < 2 * (1 + K) * p :=
        mul_pos (mul_pos zero_lt_two (by linarith)) hp_pos
      have hexp_le : Real.exp (-2 * (m.transportCoeff * T)) ≤ (2 * (1 + K) * p)⁻¹ := by
        have h_le : Real.exp (-(2 * (m.transportCoeff * T))) ≤
            Real.exp (-Real.log (2 * (1 + K) * p)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h_eq : Real.exp (-Real.log (2 * (1 + K) * p)) = (2 * (1 + K) * p)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log h_arg_pos]
        have h_arg_eq : -2 * (m.transportCoeff * T) = -(2 * (m.transportCoeff * T)) := by ring
        rw [h_arg_eq]
        linarith
      rw [hq_fac T]
      have h_mul : (1 + K) * (p * Real.exp (-2 * (m.transportCoeff * T))) ≤
          (1 + K) * (p * (2 * (1 + K) * p)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hp_pos.le) (by linarith)
      have h_eq_half : (1 + K) * (p * (2 * (1 + K) * p)⁻¹) = 1 / 2 := by
        have h1K : 1 + K ≠ 0 := by linarith
        have hp_ne : p ≠ 0 := hp_pos.ne'
        field_simp
      linarith
    have h_def_eq : m.slabAlbedoDeficit T = (m.slabImageRatio T / (1 - m.slabImageRatio T)) * K :=
      m.slabAlbedoDeficit_eq hT
    have h_one_sub_def : 1 - m.slabAlbedoDeficit T =
        (1 - (1 + K) * m.slabImageRatio T) / (1 - m.slabImageRatio T) := by
      rw [h_def_eq]
      have h1q : 1 - m.slabImageRatio T ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
      field_simp
      ring
    have h_half_le : (1 : ℝ) / 2 ≤ 1 - m.slabAlbedoDeficit T := by
      rw [h_one_sub_def]
      have h1q_pos : 0 < 1 - m.slabImageRatio T := sub_pos.mpr hq_lt_one
      rw [div_le_div_iff₀ (by norm_num) h1q_pos]
      nlinarith
    have h_def_nonneg : 0 ≤ m.slabAlbedoDeficit T := by
      rw [h_def_eq]
      exact mul_nonneg (div_nonneg hq_pos.le (sub_pos.mpr hq_lt_one).le) hK_pos.le
    have h_def_le : m.slabAlbedoDeficit T ≤ M * Real.exp (-2 * (m.transportCoeff * T)) := by
      rw [h_def_eq]
      have h_den : 1 - p ≤ 1 - m.slabImageRatio T := by linarith
      have h_den_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
      calc
        (m.slabImageRatio T / (1 - m.slabImageRatio T)) * K
          = (K * m.slabImageRatio T) / (1 - m.slabImageRatio T) := by ring
        _ ≤ (K * m.slabImageRatio T) / (1 - p) :=
          div_le_div_of_nonneg_left (mul_nonneg hK_pos.le hq_pos.le) h_den_pos h_den
        _ = M * Real.exp (-2 * (m.transportCoeff * T)) := by
          rw [hq_fac T]
          dsimp only [M]
          ring
    have h_M_nonneg : 0 ≤ M := by
      dsimp only [M]
      exact div_nonneg (mul_nonneg hK_pos.le hp_pos.le) (sub_pos.mpr hp_lt_one).le
    have h_sq_le :
        (m.slabAlbedoDeficit T) ^ 2 ≤ M ^ 2 * Real.exp (-4 * (m.transportCoeff * T)) := by
      have h4 : Real.exp (-4 * (m.transportCoeff * T)) =
          Real.exp (-2 * (m.transportCoeff * T)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h4, ← mul_pow]
      exact pow_le_pow_left₀ h_def_nonneg h_def_le 2
    have h_quot_nonneg : 0 ≤ (m.slabAlbedoDeficit T) ^ 2 / (1 - m.slabAlbedoDeficit T) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have h_quot_le : (m.slabAlbedoDeficit T) ^ 2 / (1 - m.slabAlbedoDeficit T) ≤
        2 * M ^ 2 * Real.exp (-4 * (m.transportCoeff * T)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [m.slabRelativeError_sub_slabAlbedoDeficit hT hT_thick, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h_quot_nonneg, abs_of_pos (Real.exp_pos _)]
    exact h_quot_le
  have h_sum := h_diff_bigO.add m.slabAlbedoDeficit_isBigO
  refine h_sum.congr' ?_ EventuallyEq.rfl
  filter_upwards with T
  ring

/-- Crossover optical thickness $\tau_\varepsilon = \tfrac{1}{2}\ln(C / \varepsilon)$ at which
the leading error term $C e^{-2\tau}$ reaches target tolerance $\varepsilon > 0$ (line 474). -/
@[expose] def crossoverOpticalThickness (ε : ℝ) : ℝ :=
  (1 / 2) * Real.log (m.slabAlbedoPrefactor / ε)

theorem crossoverOpticalThickness_def (ε : ℝ) :
    m.crossoverOpticalThickness ε = (1 / 2) * Real.log (m.slabAlbedoPrefactor / ε) := rfl

theorem slabAlbedoPrefactor_mul_exp_crossover {ε : ℝ} (hε : 0 < ε) :
    m.slabAlbedoPrefactor * Real.exp (-2 * m.crossoverOpticalThickness ε) = ε := by
  rw [crossoverOpticalThickness_def]
  have h_arg : -2 * ((1 / 2) * Real.log (m.slabAlbedoPrefactor / ε)) =
      -Real.log (m.slabAlbedoPrefactor / ε) := by ring
  rw [h_arg, Real.exp_neg, Real.exp_log (div_pos m.slabAlbedoPrefactor_pos hε)]
  have hC : m.slabAlbedoPrefactor ≠ 0 := m.slabAlbedoPrefactor_pos.ne'
  field_simp

end ScatteringMedium

end Papers.arxiv_2606_29387

end

end
