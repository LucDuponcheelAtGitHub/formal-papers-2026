/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatially Inhomogeneous Phonon Boltzmann and Kinetic FPU Theory

Develops phase-space carriers, acoustic dispersion kinematics, the four-phonon resonant manifold,
collision operator, Rayleigh–Jeans equilibria, one-dimensional dispersive free-streaming decay, and
weighted space-time norms for the spatially inhomogeneous kinetic Fermi–Pasta–Ulam–Tsingou (FPUT)
phonon Boltzmann equation on $\mathbb{R} \times (\mathbb{R} / 2\pi\mathbb{Z})$.

## Main declarations

* `PhononBoltzmann.brillouinMeasure`, `PhononBoltzmann.toIcoTwoPi`,
  `PhononBoltzmann.fputDispersion`, `PhononBoltzmann.fputGroupVelocity`.
* `PhononBoltzmann.fputDenominatorPlus`, `PhononBoltzmann.fputDenominatorMinus`,
  `PhononBoltzmann.fputResonantReal`, `PhononBoltzmann.fputResonantMap`,
  `PhononBoltzmann.fputFourthFreq`, `PhononBoltzmann.fputResonantMap_energy_conservation`,
  `PhononBoltzmann.fputDispersion_mul_resonant_eq`, `PhononBoltzmann.fputDispersion_triple_le`.
* `PhononBoltzmann.fputCollisionIntegrand`, `PhononBoltzmann.fputCollisionOp`,
  `PhononBoltzmann.rayleighJeans`, `PhononBoltzmann.fputCollisionOp_rayleighJeans_eq_zero`,
  `PhononBoltzmann.freePhononTransport`, `PhononBoltzmann.eLpNorm_freePhononTransport_l2_l1_le`,
  `PhononBoltzmann.eLpNorm_integral_freePhononTransport_le`.
* `PhononBoltzmann.IsInhomogeneousFputSolutionOn`, `PhononBoltzmann.inhomogeneousInitialENorm`,
  `PhononBoltzmann.inhomogeneousSolutionENorm`,
  `PhononBoltzmann.inhomogeneousSolutionENorm_freePhononTransport_le`,
  `PhononBoltzmann.XiangInhomogeneousLifespanHypothesis`.

## Source correspondence

* Literature: R. Peierls (1929), *Annalen der Physik* 3, 1055–1101; H. Spohn (2006), *Journal of
  Statistical Physics* 124, 1041–1104; J. Lukkarinen and H. Spohn (2008), *Communications on Pure
  and Applied Mathematics* 61(12), 1753–1786; J. Lukkarinen (2016), Springer Lecture Notes in
  Physics 921, 159–214; H. Xiang (2025), *Long-time existence and behavior of solutions to the
  inhomogeneous kinetic FPU equation*, unrefereed preprint `arXiv:2512.21187`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PhononBoltzmann

local instance instFactTwoPiPosPhononBoltzmann : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Canonical Brillouin Torus Measure and Fundamental-Domain Representative -/

section BrillouinTorus

/-- Canonical Haar measure of total mass $2\pi$ on `AddCircle (2 * Real.pi)`. -/
def brillouinMeasure : MeasureTheory.Measure (AddCircle (2 * Real.pi)) :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; MeasureTheory.volume

theorem brillouinMeasure_def : brillouinMeasure =
    (let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; MeasureTheory.volume) := by rfl

/-- `PhononBoltzmann.brillouinMeasure` is a finite measure on `AddCircle (2 * Real.pi)`. -/
instance instIsFiniteMeasureBrillouinMeasure : MeasureTheory.IsFiniteMeasure brillouinMeasure := by
  dsimp only [brillouinMeasure]; infer_instance

/-- `PhononBoltzmann.brillouinMeasure` is $\sigma$-finite. -/
instance instSigmaFiniteBrillouinMeasure : MeasureTheory.SigmaFinite brillouinMeasure :=
  inferInstance

/-- `PhononBoltzmann.brillouinMeasure` is finite on compact subsets. -/
instance instIsFiniteMeasureOnCompactsBrillouinMeasure :
    MeasureTheory.IsFiniteMeasureOnCompacts brillouinMeasure := inferInstance

@[simp, grind =] theorem brillouinMeasure_univ :
    brillouinMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := AddCircle.measure_univ (2 * Real.pi)

/-- Integration against `brillouinMeasure` equals interval integration over $[a, a+2\pi]$. -/
theorem integral_brillouinMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (2 * Real.pi) → E) (a : ℝ) :
    ∫ ξ, f ξ ∂brillouinMeasure = ∫ x in a..(a + 2 * Real.pi), f (x : AddCircle (2 * Real.pi)) :=
  (AddCircle.intervalIntegral_preimage (2 * Real.pi) a f).symm

/-- Lower integration against `brillouinMeasure` equals lower integration on $(a, a+2\pi]$. -/
theorem lintegral_brillouinMeasure_eq_setLIntegral_Ioc
    (f : AddCircle (2 * Real.pi) → ℝ≥0∞) (a : ℝ) :
    ∫⁻ ξ, f ξ ∂brillouinMeasure =
      ∫⁻ x in Ioc a (a + 2 * Real.pi), f (x : AddCircle (2 * Real.pi)) :=
  (AddCircle.lintegral_preimage (2 * Real.pi) a f).symm

/-- Lower integration against `brillouinMeasure` equals lower integration on $(a, a+2\pi)$. -/
theorem lintegral_brillouinMeasure_eq_setLIntegral_Ioo
    (f : AddCircle (2 * Real.pi) → ℝ≥0∞) (a : ℝ) :
    ∫⁻ ξ, f ξ ∂brillouinMeasure =
      ∫⁻ x in Ioo a (a + 2 * Real.pi), f (x : AddCircle (2 * Real.pi)) := by
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioc f a,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Canonical representative in $[0, 2\pi)$ of a wavenumber on `AddCircle (2 * Real.pi)`. -/
def toIcoTwoPi (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  (let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; (AddCircle.equivIco (2 * Real.pi) 0 ξ : ℝ))
theorem toIcoTwoPi_def (ξ : AddCircle (2 * Real.pi)) : toIcoTwoPi ξ =
    (let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩;
      (AddCircle.equivIco (2 * Real.pi) 0 ξ : ℝ)) := by rfl
@[simp, grind =] theorem coe_toIcoTwoPi (ξ : AddCircle (2 * Real.pi)) :
    (toIcoTwoPi ξ : AddCircle (2 * Real.pi)) = ξ := by
  dsimp only [toIcoTwoPi]; exact AddCircle.coe_equivIco

/-- Every representative `toIcoTwoPi ξ` lies in $[0, 2\pi)$. -/
theorem toIcoTwoPi_mem_Ico (ξ : AddCircle (2 * Real.pi)) : toIcoTwoPi ξ ∈ Ico 0 (2 * Real.pi) := by
  dsimp only [toIcoTwoPi]; simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 ξ).2
theorem toIcoTwoPi_nonneg (ξ : AddCircle (2 * Real.pi)) : 0 ≤ toIcoTwoPi ξ :=
  (toIcoTwoPi_mem_Ico ξ).1
theorem toIcoTwoPi_lt_two_pi (ξ : AddCircle (2 * Real.pi)) : toIcoTwoPi ξ < 2 * Real.pi :=
  (toIcoTwoPi_mem_Ico ξ).2

/-- On $[0, 2\pi)$, `toIcoTwoPi` is a left inverse to the quotient projection. -/
theorem toIcoTwoPi_coe_of_mem {x : ℝ} (hx : x ∈ Ico 0 (2 * Real.pi)) :
    toIcoTwoPi (x : AddCircle (2 * Real.pi)) = x := by
  dsimp only [toIcoTwoPi]; exact AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hx)
@[simp, grind =] theorem toIcoTwoPi_zero : toIcoTwoPi 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero]; exact toIcoTwoPi_coe_of_mem ⟨le_rfl, Real.two_pi_pos⟩
theorem toIcoTwoPi_eq_zero_iff (ξ : AddCircle (2 * Real.pi)) : toIcoTwoPi ξ = 0 ↔ ξ = 0 :=
  ⟨fun h ↦ by rw [← coe_toIcoTwoPi ξ, h, QuotientAddGroup.mk_zero], fun h ↦ by simp [h]⟩
theorem toIcoTwoPi_pos_iff (ξ : AddCircle (2 * Real.pi)) : 0 < toIcoTwoPi ξ ↔ ξ ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (toIcoTwoPi_nonneg ξ), ne_comm, Ne, toIcoTwoPi_eq_zero_iff]

/-- Reflection identity `toIcoTwoPi (-ξ) = 2π - toIcoTwoPi ξ` away from the origin. -/
theorem toIcoTwoPi_neg_of_ne_zero {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    toIcoTwoPi (-ξ) = 2 * Real.pi - toIcoTwoPi ξ := by
  have hpos := (toIcoTwoPi_pos_iff ξ).2 hξ; have hlt := toIcoTwoPi_lt_two_pi ξ
  have hcoe : ((2 * Real.pi - toIcoTwoPi ξ : ℝ) : AddCircle (2 * Real.pi)) = -ξ := by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, coe_toIcoTwoPi]
  rw [← hcoe, toIcoTwoPi_coe_of_mem ⟨by linarith, by linarith⟩]

/-- `toIcoTwoPi` is continuous at every nonzero wavenumber. -/
theorem continuousAt_toIcoTwoPi {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    ContinuousAt toIcoTwoPi ξ :=
  continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (2 * Real.pi) 0 (by simpa using hξ))

/-- `toIcoTwoPi` is Borel measurable on `AddCircle (2 * Real.pi)`. -/
theorem measurable_toIcoTwoPi : Measurable toIcoTwoPi :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

end BrillouinTorus

/-! ### 2. FPUT Acoustic Dispersion Relation and Group Velocity -/

section DispersionAndVelocity

private lemma periodic_abs_sin_half :
    Function.Periodic (fun x : ℝ ↦ |Real.sin (x / 2)|) (2 * Real.pi) := fun x ↦ by
  dsimp only; rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]

/-- Normalized acoustic phonon dispersion relation $\omega(\xi) = |\sin(\xi / 2)|$. -/
def fputDispersion : AddCircle (2 * Real.pi) → ℝ :=
  Function.Periodic.lift (f := fun x : ℝ ↦ |Real.sin (x / 2)|) (c := 2 * Real.pi)
    periodic_abs_sin_half

theorem fputDispersion_def :
    fputDispersion = Function.Periodic.lift (f := fun x : ℝ ↦ |Real.sin (x / 2)|) (c := 2 * Real.pi)
      (fun x ↦ by
        dsimp only
        rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]) := by
  rfl

@[simp, grind =] theorem fputDispersion_coe (x : ℝ) :
    fputDispersion (x : AddCircle (2 * Real.pi)) = |Real.sin (x / 2)| := by rfl

/-- On $[0, 2\pi)$, $\omega(\xi) = \sin(\mathrm{toIcoTwoPi}(\xi) / 2)$. -/
theorem fputDispersion_eq_sin_half (ξ : AddCircle (2 * Real.pi)) :
    fputDispersion ξ = Real.sin (toIcoTwoPi ξ / 2) := by
  conv_lhs => rw [← coe_toIcoTwoPi ξ, fputDispersion_coe]
  exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [toIcoTwoPi_nonneg ξ]) (by linarith [toIcoTwoPi_lt_two_pi ξ]))
@[simp, grind =] theorem fputDispersion_zero : fputDispersion 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero, fputDispersion_coe]; simp
@[grind =] theorem fputDispersion_pi :
    fputDispersion (Real.pi : AddCircle (2 * Real.pi)) = 1 := by
  rw [fputDispersion_coe, Real.sin_pi_div_two, abs_one]
@[simp, grind =] theorem fputDispersion_neg (ξ : AddCircle (2 * Real.pi)) :
    fputDispersion (-ξ) = fputDispersion ξ := by
  rw [← coe_toIcoTwoPi ξ, ← QuotientAddGroup.mk_neg, fputDispersion_coe, fputDispersion_coe,
    neg_div, Real.sin_neg, abs_neg]
theorem fputDispersion_nonneg (ξ : AddCircle (2 * Real.pi)) : 0 ≤ fputDispersion ξ := by
  rw [← coe_toIcoTwoPi ξ, fputDispersion_coe]; exact abs_nonneg _
theorem fputDispersion_le_one (ξ : AddCircle (2 * Real.pi)) : fputDispersion ξ ≤ 1 := by
  rw [← coe_toIcoTwoPi ξ, fputDispersion_coe]; exact Real.abs_sin_le_one _

/-- `fputDispersion` vanishes solely at the acoustic origin $\xi = 0$. -/
theorem fputDispersion_eq_zero_iff (ξ : AddCircle (2 * Real.pi)) :
    fputDispersion ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hsin : 0 < Real.sin (toIcoTwoPi ξ / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(toIcoTwoPi_pos_iff ξ).2 hne]) (by linarith [toIcoTwoPi_lt_two_pi ξ])
  linarith [fputDispersion_eq_sin_half ξ]
theorem fputDispersion_pos_iff (ξ : AddCircle (2 * Real.pi)) : 0 < fputDispersion ξ ↔ ξ ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (fputDispersion_nonneg ξ), ne_comm, Ne,
    fputDispersion_eq_zero_iff]

/-- `fputDispersion` is continuous everywhere on `AddCircle (2 * Real.pi)`. -/
theorem continuous_fputDispersion : Continuous fputDispersion :=
  continuous_coinduced_dom.mpr (continuous_abs.comp (Real.continuous_sin.comp (by fun_prop)))
theorem measurable_fputDispersion : Measurable fputDispersion :=
  continuous_fputDispersion.measurable

/-- Acoustic phonon group velocity $v_g(\xi) = \frac{1}{2}\cos(\xi / 2)$ for $\xi \neq 0$,
with $v_g(0) = 0$. -/
def fputGroupVelocity (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  if ξ = 0 then 0 else (1 / 2 : ℝ) * Real.cos (toIcoTwoPi ξ / 2)
theorem fputGroupVelocity_def (ξ : AddCircle (2 * Real.pi)) :
    fputGroupVelocity ξ = if ξ = 0 then 0 else (1 / 2 : ℝ) * Real.cos (toIcoTwoPi ξ / 2) := by rfl
theorem fputGroupVelocity_of_ne_zero {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    fputGroupVelocity ξ = (1 / 2 : ℝ) * Real.cos (toIcoTwoPi ξ / 2) := by
  simp [fputGroupVelocity, hξ]
@[simp, grind =] theorem fputGroupVelocity_zero : fputGroupVelocity 0 = 0 := by
  simp [fputGroupVelocity]

/-- Global oddness $v_g(-\xi) = -v_g(\xi)$ of the acoustic group velocity. -/
@[simp, grind =] theorem fputGroupVelocity_neg (ξ : AddCircle (2 * Real.pi)) :
    fputGroupVelocity (-ξ) = -fputGroupVelocity ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [fputGroupVelocity_of_ne_zero (neg_ne_zero.mpr hξ), fputGroupVelocity_of_ne_zero hξ,
      toIcoTwoPi_neg_of_ne_zero hξ,
      show (2 * Real.pi - toIcoTwoPi ξ) / 2 = Real.pi - toIcoTwoPi ξ / 2 by ring, Real.cos_pi_sub]
    ring

/-- Strict subsonic speed bound $|v_g(\xi)| < \frac{1}{2}$ everywhere on the torus. -/
theorem abs_fputGroupVelocity_lt_half (ξ : AddCircle (2 * Real.pi)) :
    |fputGroupVelocity ξ| < 1 / 2 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [fputGroupVelocity_of_ne_zero hξ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hsin : 0 < Real.sin (toIcoTwoPi ξ / 2) :=
      fputDispersion_eq_sin_half ξ ▸ (fputDispersion_pos_iff ξ).2 hξ
    have hcos_abs : |Real.cos (toIcoTwoPi ξ / 2)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith [Real.sin_sq_add_cos_sq (toIcoTwoPi ξ / 2), sq_pos_of_pos hsin]
    linarith

/-- Uniform speed bound $|v_g(\xi)| \le \frac{1}{2}$. -/
theorem abs_fputGroupVelocity_le_half (ξ : AddCircle (2 * Real.pi)) :
    |fputGroupVelocity ξ| ≤ 1 / 2 := (abs_fputGroupVelocity_lt_half ξ).le

/-- `fputGroupVelocity` is continuous away from the acoustic cusp $\xi = 0$. -/
theorem continuousAt_fputGroupVelocity {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    ContinuousAt fputGroupVelocity ξ :=
  (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
    ((continuousAt_toIcoTwoPi hξ).div_const 2))).congr
    ((eventually_ne_nhds hξ).mono fun _ hη ↦ (fputGroupVelocity_of_ne_zero hη).symm)

/-- `fputGroupVelocity` is Borel measurable on `AddCircle (2 * Real.pi)`. -/
theorem measurable_fputGroupVelocity : Measurable fputGroupVelocity := by
  have heq : fputGroupVelocity =
      (fun y : ℝ ↦ if y = 0 then 0 else (1 / 2 : ℝ) * Real.cos (y / 2)) ∘ toIcoTwoPi := by
    ext ξ; simp [fputGroupVelocity, toIcoTwoPi_eq_zero_iff]
  rw [heq]
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)).comp
    measurable_toIcoTwoPi

end DispersionAndVelocity

/-! ### 3. Resonant Denominators and Four-Phonon Effective Resonant Manifold -/

section ResonantManifold

/-- Lukkarinen–Spohn positive four-phonon resonant denominator $F^+(\xi_0, \xi_2)$. -/
def fputDenominatorPlus (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  (Real.cos (toIcoTwoPi ξ₀ / 2) + Real.cos (toIcoTwoPi ξ₂ / 2)) ^ 2 +
    4 * Real.sin (toIcoTwoPi ξ₀ / 2) * Real.sin (toIcoTwoPi ξ₂ / 2)
theorem fputDenominatorPlus_def (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : fputDenominatorPlus ξ₀ ξ₂ =
    (Real.cos (toIcoTwoPi ξ₀ / 2) + Real.cos (toIcoTwoPi ξ₂ / 2)) ^ 2 +
      4 * Real.sin (toIcoTwoPi ξ₀ / 2) * Real.sin (toIcoTwoPi ξ₂ / 2) := by rfl
theorem fputDenominatorPlus_comm (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDenominatorPlus ξ₀ ξ₂ = fputDenominatorPlus ξ₂ ξ₀ := by
  simp only [fputDenominatorPlus]; ring

/-- Lukkarinen–Spohn negative four-phonon resonant denominator $F^-(\xi_0, \xi_1)$. -/
def fputDenominatorMinus (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : ℝ :=
  (Real.cos (toIcoTwoPi ξ₀ / 2) + Real.cos (toIcoTwoPi ξ₁ / 2)) ^ 2 -
    4 * Real.sin (toIcoTwoPi ξ₀ / 2) * Real.sin (toIcoTwoPi ξ₁ / 2)
theorem fputDenominatorMinus_def (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : fputDenominatorMinus ξ₀ ξ₁ =
    (Real.cos (toIcoTwoPi ξ₀ / 2) + Real.cos (toIcoTwoPi ξ₁ / 2)) ^ 2 -
      4 * Real.sin (toIcoTwoPi ξ₀ / 2) * Real.sin (toIcoTwoPi ξ₁ / 2) := by rfl
theorem fputDenominatorMinus_comm (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputDenominatorMinus ξ₀ ξ₁ = fputDenominatorMinus ξ₁ ξ₀ := by
  simp only [fputDenominatorMinus]; ring

/-- Exact trigonometric difference-and-sum factorization of `fputDenominatorPlus`. -/
theorem fputDenominatorPlus_eq_four_mul_cos_sq_sub (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDenominatorPlus ξ₀ ξ₂ =
      4 * Real.cos ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ^ 2 -
        4 * Real.sin ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ^ 2 *
          Real.cos ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4) ^ 2 := by
  set A := (toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4; set B := (toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4
  rw [fputDenominatorPlus_def, show toIcoTwoPi ξ₀ / 2 = B - A by grind,
    show toIcoTwoPi ξ₂ / 2 = B + A by grind, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  linear_combination 4 * Real.cos A ^ 2 * Real.sin_sq_add_cos_sq B

/-- Lower bound $4 \omega(\xi_0) \omega(\xi_2) \le F^+(\xi_0, \xi_2)$. -/
theorem four_mul_disp_le_fputDenominatorPlus (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    4 * (fputDispersion ξ₀ * fputDispersion ξ₂) ≤ fputDenominatorPlus ξ₀ ξ₂ := by
  rw [fputDenominatorPlus_def, fputDispersion_eq_sin_half, fputDispersion_eq_sin_half]
  nlinarith [sq_nonneg (Real.cos (toIcoTwoPi ξ₀ / 2) + Real.cos (toIcoTwoPi ξ₂ / 2))]

/-- Square-root lower bound $2 \sqrt{\omega(\xi_0)\omega(\xi_2)} \le \sqrt{F^+(\xi_0, \xi_2)}$. -/
theorem two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    2 * Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) ≤
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (four_mul_disp_le_fputDenominatorPlus ξ₀ ξ₂)

private lemma cos_quarter_diff_pos (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    0 < Real.cos ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [toIcoTwoPi_lt_two_pi ξ₀, toIcoTwoPi_nonneg ξ₂],
    by linarith [toIcoTwoPi_nonneg ξ₀, toIcoTwoPi_lt_two_pi ξ₂]⟩

private lemma one_add_cos_half_pos {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    0 < 1 + Real.cos (toIcoTwoPi ξ / 2) := by
  have hsin : 0 < Real.sin (toIcoTwoPi ξ / 2) :=
    fputDispersion_eq_sin_half ξ ▸ (fputDispersion_pos_iff ξ).2 hξ
  by_contra hle
  nlinarith [Real.sin_sq_add_cos_sq (toIcoTwoPi ξ / 2), sq_pos_of_pos hsin,
    Real.neg_one_le_cos (toIcoTwoPi ξ / 2)]

/-- Strict positivity $F^+(\xi_0, \xi_2) > 0$ across the entire Brillouin torus. -/
theorem fputDenominatorPlus_pos (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    0 < fputDenominatorPlus ξ₀ ξ₂ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; rw [fputDenominatorPlus_def, toIcoTwoPi_zero]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_zero, zero_mul, add_zero]
    rcases eq_or_ne ξ₂ 0 with rfl | h₂
    · norm_num
    · exact sq_pos_of_pos (one_add_cos_half_pos h₂)
  · by_cases h₂ : ξ₂ = 0
    · rw [fputDenominatorPlus_comm, h₂, fputDenominatorPlus_def, toIcoTwoPi_zero]
      simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_zero, zero_mul, add_zero]
      exact sq_pos_of_pos (one_add_cos_half_pos h₀)
    · exact lt_of_lt_of_le (mul_pos (by positivity)
        (mul_pos ((fputDispersion_pos_iff ξ₀).2 h₀) ((fputDispersion_pos_iff ξ₂).2 h₂)))
        (four_mul_disp_le_fputDenominatorPlus ξ₀ ξ₂)

/-- Strict arcsine-domain bound $|\tan(|x_2 - x_0| / 4) \cos((x_0 + x_2) / 4)| < 1$. -/
theorem abs_tan_mul_cos_lt_one (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    |Real.tan (|toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| / 4) *
        Real.cos ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4)| < 1 := by
  set A := (toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4; set B := (toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4
  have hF : 0 < 4 * Real.cos A ^ 2 - 4 * Real.sin A ^ 2 * Real.cos B ^ 2 :=
    fputDenominatorPlus_eq_four_mul_cos_sq_sub ξ₀ ξ₂ ▸ fputDenominatorPlus_pos ξ₀ ξ₂
  rw [show |toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀| / 4 = |A| by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4)],
    ← sq_lt_one_iff_abs_lt_one, mul_pow, Real.tan_eq_sin_div_cos, Real.cos_abs, div_pow]
  have hsin_abs : Real.sin |A| ^ 2 = Real.sin A ^ 2 := by
    rcases le_or_gt 0 A with hA | hA <;> simp [abs_of_nonneg, abs_of_neg, hA]
  rw [hsin_abs, div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos (cos_quarter_diff_pos ξ₀ ξ₂))]
  linarith

/-- Real-lift formula for the four-phonon resonant map. -/
def fputResonantReal (x₀ x₂ : ℝ) : ℝ :=
  (x₂ - x₀) / 2 + 2 * Real.arcsin (Real.tan (|x₂ - x₀| / 4) * Real.cos ((x₀ + x₂) / 4))
theorem fputResonantReal_def (x₀ x₂ : ℝ) : fputResonantReal x₀ x₂ =
    (x₂ - x₀) / 2 + 2 * Real.arcsin (Real.tan (|x₂ - x₀| / 4) * Real.cos ((x₀ + x₂) / 4)) := by rfl

/-- Effective four-phonon resonant wavenumber $\xi_1 = h(\xi_0, \xi_2)$ on
`AddCircle (2 * Real.pi)`. -/
def fputResonantMap (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  (fputResonantReal (toIcoTwoPi ξ₀) (toIcoTwoPi ξ₂) : AddCircle (2 * Real.pi))
theorem fputResonantMap_def (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : fputResonantMap ξ₀ ξ₂ =
    (fputResonantReal (toIcoTwoPi ξ₀) (toIcoTwoPi ξ₂) : AddCircle (2 * Real.pi)) := by rfl

/-- Fourth resonant wavenumber $\xi_3 = \xi_0 + h(\xi_0, \xi_2) - \xi_2$. -/
def fputFourthFreq (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂
theorem fputFourthFreq_def (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputFourthFreq ξ₀ ξ₂ = ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ := by rfl

/-- Four-phonon momentum conservation $\xi_0 + \xi_1 = \xi_2 + \xi_3$ in `AddCircle (2 * Real.pi)`.
-/
theorem fputResonantMap_momentum_conservation (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    ξ₀ + fputResonantMap ξ₀ ξ₂ = ξ₂ + fputFourthFreq ξ₀ ξ₂ := by simp [fputFourthFreq]

private lemma resonant_sin_pair (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (fputResonantMap ξ₀ ξ₂) - fputDispersion (fputFourthFreq ξ₀ ξ₂) =
        2 * Real.sin ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) *
          Real.cos ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4) ∧
      fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂) =
        Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ^ 2 *
          (fputDispersion ξ₀ * fputDispersion ξ₂) := by
  set x₀ := toIcoTwoPi ξ₀ with hx₀_def; set x₂ := toIcoTwoPi ξ₂ with hx₂_def
  set A := (x₂ - x₀) / 4 with hA_def; set B := (x₀ + x₂) / 4 with hB_def
  set u := Real.tan (|x₂ - x₀| / 4) * Real.cos B; set θ := Real.arcsin u
  set R := Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) / (2 * Real.cos A)
  have hx₀_nn := toIcoTwoPi_nonneg ξ₀; have hx₀_lt := toIcoTwoPi_lt_two_pi ξ₀
  have hx₂_nn := toIcoTwoPi_nonneg ξ₂; have hx₂_lt := toIcoTwoPi_lt_two_pi ξ₂
  have hc0 : Real.cos A ≠ 0 := (cos_quarter_diff_pos ξ₀ ξ₂).ne'
  have hu_le : -1 ≤ u ∧ u ≤ 1 := abs_le.mp (abs_tan_mul_cos_lt_one ξ₀ ξ₂).le
  have hsinθ : Real.sin θ = u := Real.sin_arcsin hu_le.1 hu_le.2
  have hu_eq : u = |Real.sin A| * Real.cos B / Real.cos A := by
    dsimp only [u]
    rw [show |x₂ - x₀| / 4 = |A| by rw [hA_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4)],
      Real.tan_eq_sin_div_cos, Real.cos_abs, div_mul_eq_mul_div]; congr 2
    rcases le_or_gt 0 A with hA | hA
    · rw [abs_of_nonneg hA,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hA (by linarith [Real.pi_pos]))]
    · have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hA) (by linarith [Real.pi_pos])
      rw [Real.sin_neg, neg_pos] at hs; rw [abs_of_neg hA, Real.sin_neg, abs_of_neg hs]
  have hR_sq : R ^ 2 = Real.cos B ^ 2 + fputDispersion ξ₀ * fputDispersion ξ₂ / Real.cos A ^ 2 := by
    dsimp only [R]; rw [div_pow, Real.sq_sqrt (fputDenominatorPlus_pos ξ₀ ξ₂).le]
    have hsum : Real.cos (x₀ / 2) + Real.cos (x₂ / 2) = 2 * Real.cos B * Real.cos A := by
      rw [show x₀ / 2 = B - A by grind, show x₂ / 2 = B + A by grind, Real.cos_sub, Real.cos_add]
      ring
    rw [fputDenominatorPlus_def, ← hx₀_def, ← hx₂_def, hsum, fputDispersion_eq_sin_half,
      fputDispersion_eq_sin_half, ← hx₀_def, ← hx₂_def]; field_simp [hc0]; ring
  have hR_ge : |Real.cos B| ≤ R := by
    have hR_pos : 0 ≤ R :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (cos_quarter_diff_pos ξ₀ ξ₂).le)
    have hdisp_nn : 0 ≤ fputDispersion ξ₀ * fputDispersion ξ₂ / Real.cos A ^ 2 :=
      div_nonneg (mul_nonneg (fputDispersion_nonneg ξ₀) (fputDispersion_nonneg ξ₂)) (sq_nonneg _)
    have hsq_le : |Real.cos B| ^ 2 ≤ R ^ 2 := by rw [sq_abs, hR_sq]; linarith
    nlinarith [abs_nonneg (Real.cos B)]
  have hcosθ : Real.cos θ = R := by
    rw [Real.cos_arcsin]; dsimp only [R]
    have h1u : 1 - u ^ 2 = fputDenominatorPlus ξ₀ ξ₂ / (2 * Real.cos A) ^ 2 := by
      rw [hu_eq, div_pow, mul_pow, sq_abs, fputDenominatorPlus_eq_four_mul_cos_sq_sub,
        ← hx₀_def, ← hx₂_def, ← hA_def, ← hB_def]; field_simp [hc0]; ring
    rw [h1u, Real.sqrt_div (fputDenominatorPlus_pos ξ₀ ξ₂).le,
      Real.sqrt_sq (mul_nonneg zero_le_two (cos_quarter_diff_pos ξ₀ ξ₂).le)]
  have hd1 : fputDispersion (fputResonantMap ξ₀ ξ₂) = |Real.sin (A + θ)| := by
    rw [fputResonantMap_def, fputDispersion_coe, fputResonantReal_def]
    congr 2; dsimp only [A, θ, u, B, x₀, x₂]; ring
  have hd3 : fputDispersion (fputFourthFreq ξ₀ ξ₂) = |Real.sin (θ - A)| := by
    have h3 : fputFourthFreq ξ₀ ξ₂ =
        ((x₀ + fputResonantReal x₀ x₂ - x₂ : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [fputFourthFreq_def, fputResonantMap_def, QuotientAddGroup.mk_sub,
        QuotientAddGroup.mk_add, hx₀_def, hx₂_def, coe_toIcoTwoPi, coe_toIcoTwoPi]
    rw [h3, fputDispersion_coe]; congr 2; dsimp only [fputResonantReal, A, θ, u, B]; ring
  rw [hd1, hd3]
  have hadd_ge : 0 ≤ R + Real.cos B := by linarith [neg_abs_le (Real.cos B)]
  have hsub_ge : 0 ≤ R - Real.cos B := by linarith [le_abs_self (Real.cos B)]
  have hprod_id : Real.sin A ^ 2 * (R ^ 2 - Real.cos B ^ 2) =
      Real.tan A ^ 2 * (fputDispersion ξ₀ * fputDispersion ξ₂) := by
    rw [hR_sq, add_sub_cancel_left, Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc0]
  rcases le_or_gt 0 (Real.sin A) with hsinA | hsinA
  · have hu' : u = Real.sin A * Real.cos B / Real.cos A := by rw [hu_eq, abs_of_nonneg hsinA]
    have hs1 : Real.sin (A + θ) = Real.sin A * (R + Real.cos B) := by
      rw [Real.sin_add, hcosθ, hsinθ, hu']; field_simp [hc0]
    have hs3 : Real.sin (θ - A) = -Real.sin A * (R - Real.cos B) := by
      rw [Real.sin_sub, hcosθ, hsinθ, hu']; field_simp [hc0]; ring
    rw [hs1, hs3, abs_of_nonneg (mul_nonneg hsinA hadd_ge),
      abs_of_nonpos (by nlinarith : -Real.sin A * (R - Real.cos B) ≤ 0), ← hprod_id]
    constructor <;> ring
  · have hu' : u = -Real.sin A * Real.cos B / Real.cos A := by rw [hu_eq, abs_of_neg hsinA]
    have hs1 : Real.sin (A + θ) = Real.sin A * (R - Real.cos B) := by
      rw [Real.sin_add, hcosθ, hsinθ, hu']; field_simp [hc0]; ring
    have hs3 : Real.sin (θ - A) = -Real.sin A * (R + Real.cos B) := by
      rw [Real.sin_sub, hcosθ, hsinθ, hu']; field_simp [hc0]; ring
    rw [hs1, hs3, abs_of_nonpos (by nlinarith : Real.sin A * (R - Real.cos B) ≤ 0),
      abs_of_nonneg (by nlinarith : 0 ≤ -Real.sin A * (R + Real.cos B)), ← hprod_id]
    constructor <;> ring

/-- Exact four-phonon energy conservation $\omega(\xi_0) + \omega(\xi_1) = \omega(\xi_2) +
\omega(\xi_3)$. -/
theorem fputResonantMap_energy_conservation (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion ξ₀ + fputDispersion (fputResonantMap ξ₀ ξ₂) =
      fputDispersion ξ₂ + fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
  have hdiff := (resonant_sin_pair ξ₀ ξ₂).1
  set A := (toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4; set B := (toIcoTwoPi ξ₀ + toIcoTwoPi ξ₂) / 4
  have hdisp_diff : fputDispersion ξ₂ - fputDispersion ξ₀ = 2 * Real.sin A * Real.cos B := by
    rw [fputDispersion_eq_sin_half, fputDispersion_eq_sin_half,
      show toIcoTwoPi ξ₀ / 2 = B - A by grind, show toIcoTwoPi ξ₂ / 2 = B + A by grind,
      Real.sin_add, Real.sin_sub]; ring
  linarith

/-- Exact resonant dispersion product identity
$\omega(\xi_1) \omega(\xi_3) = \tan^2((x_2 - x_0) / 4) \omega(\xi_0) \omega(\xi_2)$. -/
theorem fputDispersion_mul_resonant_eq (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂) =
      Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ^ 2 *
        (fputDispersion ξ₀ * fputDispersion ξ₂) :=
  (resonant_sin_pair ξ₀ ξ₂).2

/-- Triple-product resonant dispersion bound
$\omega(h(\xi_0, \xi_2)) \omega(\xi_2) \omega(\xi_3) \le 4 \omega(\xi_0)$. -/
theorem fputDispersion_triple_le (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
        fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 4 * fputDispersion ξ₀ := by
  rw [show fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
        fputDispersion (fputFourthFreq ξ₀ ξ₂) =
      (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂)) *
        fputDispersion ξ₂ by ring, fputDispersion_mul_resonant_eq]
  set x₀ := toIcoTwoPi ξ₀ with hx₀_def; set x₂ := toIcoTwoPi ξ₂ with hx₂_def
  set α := (x₂ - x₀) / 4 with hα_def; set β := x₂ / 4 with hβ_def; set γ := x₀ / 4 with hγ_def
  have hx₀_nn := toIcoTwoPi_nonneg ξ₀; have hx₀_lt := toIcoTwoPi_lt_two_pi ξ₀
  have hx₂_nn := toIcoTwoPi_nonneg ξ₂; have hx₂_lt := toIcoTwoPi_lt_two_pi ξ₂
  have hcosα : 0 < Real.cos α := cos_quarter_diff_pos ξ₀ ξ₂
  have hsin_x₂ : fputDispersion ξ₂ = 2 * Real.sin β * Real.cos β := by
    rw [fputDispersion_eq_sin_half, ← hx₂_def, show x₂ / 2 = 2 * β by grind, Real.sin_two_mul]
  have hβ_nn : 0 ≤ β := by linarith
  have hβ_lt : β < Real.pi / 2 := by linarith
  have hγ_nn : 0 ≤ γ := by linarith
  have hγ_lt : γ < Real.pi / 2 := by linarith
  have hα_lt : α < Real.pi / 2 := by linarith
  have hα_gt : -(Real.pi / 2) < α := by linarith
  have hsinβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ_nn (by linarith)
  have hcosβ : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_lt.le⟩
  have hkey : (Real.tan α * fputDispersion ξ₂) ^ 2 ≤ 4 := by
    rcases le_or_gt 0 α with hα | hα
    · have hsinγ : 0 ≤ Real.sin (β - α) := by
        rw [show β - α = γ by grind]; exact Real.sin_nonneg_of_nonneg_of_le_pi hγ_nn (by linarith)
      rw [Real.sin_sub] at hsinγ
      have htan_nn : 0 ≤ Real.tan α * fputDispersion ξ₂ := by
        rw [Real.tan_eq_sin_div_cos]
        exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith))
          hcosα.le) (fputDispersion_nonneg ξ₂)
      have hle2 : Real.tan α * fputDispersion ξ₂ ≤ 2 := by
        rw [Real.tan_eq_sin_div_cos, hsin_x₂, div_mul_eq_mul_div, div_le_iff₀ hcosα]
        nlinarith [Real.sin_sq_add_cos_sq β, sq_nonneg (Real.cos β)]
      nlinarith
    · set δ := -α with hδ_def
      have hcosγ : 0 ≤ Real.cos (β + δ) := by
        rw [show β + δ = γ by grind]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hγ_lt.le⟩
      rw [Real.cos_add] at hcosγ
      have hδ_pos : 0 ≤ δ := by linarith
      have hcosδ : 0 < Real.cos δ := by simpa [hδ_def] using hcosα
      have htan_eq : -Real.tan α = Real.sin δ / Real.cos δ := by
        rw [hδ_def, Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg, neg_div]
      have htan_nn : 0 ≤ -(Real.tan α * fputDispersion ξ₂) := by
        rw [neg_mul_eq_neg_mul, htan_eq]
        exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos (by linarith))
          hcosδ.le) (fputDispersion_nonneg ξ₂)
      have hle2 : -(Real.tan α * fputDispersion ξ₂) ≤ 2 := by
        rw [neg_mul_eq_neg_mul, htan_eq, hsin_x₂, div_mul_eq_mul_div, div_le_iff₀ hcosδ]
        nlinarith [Real.sin_sq_add_cos_sq β, sq_nonneg (Real.sin β)]
      nlinarith
  calc
    Real.tan α ^ 2 * (fputDispersion ξ₀ * fputDispersion ξ₂) * fputDispersion ξ₂
        = (Real.tan α * fputDispersion ξ₂) ^ 2 * fputDispersion ξ₀ := by ring
    _ ≤ 4 * fputDispersion ξ₀ := mul_le_mul_of_nonneg_right hkey (fputDispersion_nonneg ξ₀)

end ResonantManifold

/-! ### 4. Collision Operator, Rayleigh–Jeans Equilibria, Dispersive Transport, and Lifespan -/

section KineticFput

/-- Four-phonon collision integrand at $(\xi_0, \xi_2)$. -/
def fputCollisionIntegrand (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
  (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
      Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
    (f ξ₁ * f ξ₂ * f ξ₃ + f ξ₀ * f ξ₂ * f ξ₃ - f ξ₀ * f ξ₁ * f ξ₂ - f ξ₀ * f ξ₁ * f ξ₃)
theorem fputCollisionIntegrand_def (f : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : fputCollisionIntegrand f ξ₀ ξ₂ =
      let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃ /
          Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (f ξ₁ * f ξ₂ * f ξ₃ + f ξ₀ * f ξ₂ * f ξ₃ - f ξ₀ * f ξ₁ * f ξ₂ - f ξ₀ * f ξ₁ * f ξ₃) := by
  rfl
@[simp, grind =] theorem fputCollisionIntegrand_zero (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputCollisionIntegrand 0 ξ₀ ξ₂ = 0 := by simp [fputCollisionIntegrand]

/-- Effective four-phonon kinetic FPUT collision operator $\mathcal{C}(f)(\xi_0)$. -/
def fputCollisionOp (f : AddCircle (2 * Real.pi) → ℝ) (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ ξ₂, fputCollisionIntegrand f ξ₀ ξ₂ ∂brillouinMeasure
theorem fputCollisionOp_def (f : AddCircle (2 * Real.pi) → ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    fputCollisionOp f ξ₀ = ∫ ξ₂, fputCollisionIntegrand f ξ₀ ξ₂ ∂brillouinMeasure := by rfl
@[simp, grind =] theorem fputCollisionOp_zero : fputCollisionOp 0 = 0 := by
  ext ξ₀; simp [fputCollisionOp]

/-- Rayleigh–Jeans thermal phonon distribution $f_{\beta, \gamma}(\xi) = (\beta \omega(\xi) +
\gamma)^{-1}$. -/
def rayleighJeans (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ)
    (ξ : AddCircle (2 * Real.pi)) : ℝ := (β * ω ξ + γ)⁻¹
theorem rayleighJeans_def (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ)
    (ξ : AddCircle (2 * Real.pi)) : rayleighJeans ω β γ ξ = (β * ω ξ + γ)⁻¹ := by rfl

/-- Pointwise detailed balance of positive Rayleigh–Jeans profiles. -/
theorem fputCollisionIntegrand_rayleighJeans_eq_zero {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputCollisionIntegrand (rayleighJeans fputDispersion β γ) ξ₀ ξ₂ = 0 := by
  rw [fputCollisionIntegrand_def]; dsimp only [rayleighJeans]
  set ξ₁ := fputResonantMap ξ₀ ξ₂; set ξ₃ := fputFourthFreq ξ₀ ξ₂
  have h0 := (hpos ξ₀).ne'; have h1 := (hpos ξ₁).ne'
  have h2 := (hpos ξ₂).ne'; have h3 := (hpos ξ₃).ne'
  suffices (β * fputDispersion ξ₁ + γ)⁻¹ * (β * fputDispersion ξ₂ + γ)⁻¹ *
        (β * fputDispersion ξ₃ + γ)⁻¹ +
      (β * fputDispersion ξ₀ + γ)⁻¹ * (β * fputDispersion ξ₂ + γ)⁻¹ *
        (β * fputDispersion ξ₃ + γ)⁻¹ -
      (β * fputDispersion ξ₀ + γ)⁻¹ * (β * fputDispersion ξ₁ + γ)⁻¹ *
        (β * fputDispersion ξ₂ + γ)⁻¹ -
      (β * fputDispersion ξ₀ + γ)⁻¹ * (β * fputDispersion ξ₁ + γ)⁻¹ *
        (β * fputDispersion ξ₃ + γ)⁻¹ = 0 by rw [this, mul_zero]
  field_simp [h0, h1, h2, h3]; linear_combination β * fputResonantMap_energy_conservation ξ₀ ξ₂

/-- Every positive Rayleigh–Jeans profile is a stationary equilibrium of `fputCollisionOp`. -/
theorem fputCollisionOp_rayleighJeans_eq_zero {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fputCollisionOp (rayleighJeans fputDispersion β γ) = 0 := by
  ext ξ₀; simp [fputCollisionOp, fputCollisionIntegrand_rayleighJeans_eq_zero hpos]

/-- Free spatially inhomogeneous phonon streaming $(S(t)F)(x, \xi) = F(x - t v_g(\xi), \xi)$. -/
def freePhononTransport (t : ℝ) (F : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (x : ℝ) (ξ : AddCircle (2 * Real.pi)) : ℝ := F (x - t * fputGroupVelocity ξ) ξ
theorem freePhononTransport_def (t : ℝ) (F : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (x : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    freePhononTransport t F x ξ = F (x - t * fputGroupVelocity ξ) ξ := by rfl
@[simp, grind =] theorem freePhononTransport_zero_left (F : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    freePhononTransport 0 F = F := by ext x ξ; simp [freePhononTransport]
@[simp, grind =] theorem freePhononTransport_zero_right (t : ℝ) : freePhononTransport t 0 = 0 := by
  rfl
theorem freePhononTransport_add_time (s t : ℝ) (F : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (x : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    freePhononTransport s (freePhononTransport t F) x ξ = freePhononTransport (s + t) F x ξ := by
  simp only [freePhononTransport]; congr 1; ring

/-- The phase-space shear $(x, \xi) \mapsto (x - t v_g(\xi), \xi)$ preserves
`MeasureTheory.volume.prod brillouinMeasure`. -/
theorem measurePreserving_transportShear (t : ℝ) :
    MeasurePreserving (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (p.1 - t * fputGroupVelocity p.2, p.2))
      (MeasureTheory.volume.prod brillouinMeasure)
      (MeasureTheory.volume.prod brillouinMeasure) := by
  set S : ℝ × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    fun p ↦ (p.1 - t * fputGroupVelocity p.2, p.2)
  have hmeas : Measurable S := (measurable_fst.sub (measurable_const.mul
    (measurable_fputGroupVelocity.comp measurable_snd))).prodMk measurable_snd
  refine ⟨hmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hmeas hE, Measure.prod_apply_symm (hmeas hE), Measure.prod_apply_symm hE]
  refine lintegral_congr fun ξ ↦ ?_
  have hpre : (Prod.mk · ξ) ⁻¹' (S ⁻¹' E) =
      (fun x : ℝ ↦ x + (-t * fputGroupVelocity ξ)) ⁻¹' ((Prod.mk · ξ) ⁻¹' E) := by
    ext x; simp [S, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right]

/-- `freePhononTransport` preserves joint almost-everywhere strong measurability on phase space. -/
theorem aestronglyMeasurable_freePhononTransport (t : ℝ) {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    AEStronglyMeasurable (Function.uncurry (freePhononTransport t F))
      (MeasureTheory.volume.prod brillouinMeasure) :=
  hF.comp_measurePreserving (measurePreserving_transportShear t)

/-- `freePhononTransport` is an $L^p_{x, \xi}$ isometry for all $p \in [0, \infty]$. -/
theorem eLpNorm_freePhononTransport_eq (t : ℝ) (p : ℝ≥0∞) {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    eLpNorm (Function.uncurry (freePhononTransport t F)) p (volume.prod brillouinMeasure) =
      eLpNorm (Function.uncurry F) p (volume.prod brillouinMeasure) :=
  eLpNorm_comp_measurePreserving hF (measurePreserving_transportShear t)

/-- `freePhononTransport` preserves frequency-weighted $L^p_{x, \xi}$ norms. -/
theorem eLpNorm_disp_mul_freePhononTransport_eq (t r : ℝ) (p : ℝ≥0∞)
    {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    eLpNorm (fun q : ℝ × AddCircle (2 * Real.pi) ↦
        fputDispersion q.2 ^ r * freePhononTransport t F q.1 q.2) p (volume.prod brillouinMeasure) =
      eLpNorm (fun q : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion q.2 ^ r * F q.1 q.2) p
        (volume.prod brillouinMeasure) :=
  eLpNorm_comp_measurePreserving
    (((measurable_fputDispersion.comp measurable_snd).pow_const r).aestronglyMeasurable.mul hF)
    (measurePreserving_transportShear t)

private lemma rpow_two_eq_mul_self (z : ℝ≥0∞) : z ^ (2 : ℝ) = z * z := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]

private lemma lintegral_shift_groupVelocity_sq_le {t : ℝ} (ht : 0 < t) (y : ℝ)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ξ, ψ (y + t * fputGroupVelocity ξ) ^ (2 : ℝ) *
        ENNReal.ofReal (fputDispersion ξ) ∂brillouinMeasure ≤
      ENNReal.ofReal (4 / t) * ∫⁻ x, ψ x ^ (2 : ℝ) ∂volume := by
  set s := Ioo (0 : ℝ) (2 * Real.pi); set φ : ℝ → ℝ := fun θ ↦ y + (t / 2) * Real.cos (θ / 2)
  set φ' : ℝ → ℝ := fun θ ↦ -(t / 4) * Real.sin (θ / 2)
  have hφ_meas : Measurable φ := by dsimp only [φ]; fun_prop
  have hderiv : ∀ θ ∈ s, HasDerivWithinAt φ (φ' θ) s θ := fun θ _ ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2 : ℝ) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    convert ((hasDerivAt_const θ y).add (hd1.cos.const_mul (t / 2))).hasDerivWithinAt using 1
    dsimp only [φ']; ring
  have hinj : InjOn φ s := fun θ₁ hθ₁ θ₂ hθ₂ hφ ↦ by
    have hcos := mul_left_cancel₀ (by positivity : t / 2 ≠ 0) (add_left_cancel hφ)
    linarith [Real.strictAntiOn_cos.injOn ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
      ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ hcos]
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun x ↦ ψ x ^ (2 : ℝ))
  have hrewrite : ∫⁻ ξ, ψ (y + t * fputGroupVelocity ξ) ^ (2 : ℝ) *
        ENNReal.ofReal (fputDispersion ξ) ∂brillouinMeasure =
      ∫⁻ θ in s, ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2)) ∂volume := by
    rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hmem : θ ∈ Ico 0 (2 * Real.pi) := ⟨hθ.1.le, hθ.2⟩
    have hne : (θ : AddCircle (2 * Real.pi)) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem hmem]; exact hθ.1
    rw [fputGroupVelocity_of_ne_zero hne, fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem hmem,
      show y + t * (1 / 2 * Real.cos (θ / 2)) = φ θ by dsimp only [φ]; ring]
  have hm_rhs : Measurable (fun θ : ℝ ↦ ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2))) :=
    ((hψ.comp hφ_meas).pow_const (2 : ℝ)).mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_sin.measurable.comp (measurable_id.div_const 2)))
  have hjac_rhs : ∫⁻ θ in s, ENNReal.ofReal |φ' θ| * ψ (φ θ) ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (t / 4) *
        ∫⁻ θ in s, ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2)) := by
    rw [← lintegral_const_mul _ hm_rhs]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have habs : |φ' θ| = (t / 4) * Real.sin (θ / 2) := by
      dsimp only [φ']; rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / 4),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
          (by linarith [hθ.2]))]
    rw [habs, ENNReal.ofReal_mul (by positivity : 0 ≤ t / 4)]; ring
  rw [hrewrite]
  have hle_total : ENNReal.ofReal (t / 4) *
      ∫⁻ θ in s, ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2)) ≤ ∫⁻ x, ψ x ^ (2 : ℝ) := by
    rw [← hjac_rhs, ← hjac]; exact setLIntegral_le_lintegral _ _
  calc
    ∫⁻ θ in s, ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2))
        = ENNReal.ofReal (4 / t) * (ENNReal.ofReal (t / 4) *
            ∫⁻ θ in s, ψ (φ θ) ^ (2 : ℝ) * ENNReal.ofReal (Real.sin (θ / 2))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / t),
            show (4 / t) * (t / 4) = 1 by field_simp [ht.ne'], ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (4 / t) * ∫⁻ x, ψ x ^ (2 : ℝ) := by gcongr

private lemma dispersive_trunc_step {t : ℝ} (ht : 0 < t)
    {G : ℝ × AddCircle (2 * Real.pi) → ℝ≥0∞} (hG : Measurable G)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    (hψ_le : ∀ x, ψ x ≤ ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
      G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure)
    (hIn_top : ∫⁻ x, ψ x ^ (2 : ℝ) ∂volume < ⊤) :
    ∫⁻ x, ψ x ^ (2 : ℝ) ∂volume ≤
      (ENNReal.ofReal (2 / Real.sqrt t) *
        ∫⁻ y, (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) ∂volume) ^ (2 : ℝ) := by
  set In := ∫⁻ x, ψ x ^ (2 : ℝ) ∂volume
  set M := ∫⁻ y, (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) ∂volume
  have hK_meas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) *
        G (p.1 - t * fputGroupVelocity p.2, p.2)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      (hG.comp ((measurable_fst.sub (measurable_const.mul
        (measurable_fputGroupVelocity.comp measurable_snd))).prodMk measurable_snd))
  have hM_meas : Measurable (fun y ↦ (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ)) :=
    ((hG.pow_const (2 : ℝ)).lintegral_prod_right').pow_const (1 / 2 : ℝ)
  rcases eq_or_ne In 0 with hIn0 | hIn0
  · rw [hIn0]; positivity
  · have h1 : In ≤ ∫⁻ x, ψ x * (∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
        G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure) ∂volume :=
      lintegral_mono fun x ↦ by rw [rpow_two_eq_mul_self]; gcongr; exact hψ_le x
    have h2 : ∫⁻ x, ψ x * (∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
          G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure) ∂volume =
        ∫⁻ ξ, ∫⁻ x, ψ x * (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
          G (x - t * fputGroupVelocity ξ, ξ)) ∂volume ∂brillouinMeasure := by
      have hin : ∀ x, ψ x * (∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
            G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure) =
          ∫⁻ ξ, ψ x * (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
            G (x - t * fputGroupVelocity ξ, ξ)) ∂brillouinMeasure := fun x ↦
        (lintegral_const_mul (ψ x) (hK_meas.comp (measurable_const.prodMk measurable_id))).symm
      simp_rw [hin]
      exact lintegral_lintegral_swap ((hψ.comp measurable_fst).mul hK_meas).aemeasurable
    have h3 : ∫⁻ ξ, ∫⁻ x, ψ x * (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
          G (x - t * fputGroupVelocity ξ, ξ)) ∂volume ∂brillouinMeasure =
        ∫⁻ y, ∫⁻ ξ, (ψ (y + t * fputGroupVelocity ξ) *
          ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) *
          G (y, ξ) ∂brillouinMeasure ∂volume := by
      have hshift : ∀ ξ, ∫⁻ x, ψ x * (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
            G (x - t * fputGroupVelocity ξ, ξ)) ∂volume =
          ∫⁻ y, (ψ (y + t * fputGroupVelocity ξ) *
            ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) * G (y, ξ) ∂volume := fun ξ ↦ by
        rw [← lintegral_add_right_eq_self (fun x ↦ ψ x *
          (ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
            G (x - t * fputGroupVelocity ξ, ξ))) (t * fputGroupVelocity ξ)]
        exact lintegral_congr fun y ↦ by rw [add_sub_cancel_right, mul_assoc]
      simp_rw [hshift]
      exact lintegral_lintegral_swap (((hψ.comp (measurable_snd.add
        (measurable_const.mul (measurable_fputGroupVelocity.comp measurable_fst)))).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_fputDispersion.comp measurable_fst).pow_const (1 / 2 : ℝ)))).mul
        (hG.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    have h4 : ∀ y : ℝ, ∫⁻ ξ, (ψ (y + t * fputGroupVelocity ξ) *
          ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) * G (y, ξ) ∂brillouinMeasure ≤
        (ENNReal.ofReal (2 / Real.sqrt t) * In ^ (1 / 2 : ℝ)) *
          (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) := fun y ↦ by
      have hconj : Real.HolderConjugate 2 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hf_m : Measurable (fun ξ ↦ ψ (y + t * fputGroupVelocity ξ) *
          ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) :=
        (hψ.comp (measurable_const.add (measurable_const.mul measurable_fputGroupVelocity))).mul
          (ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const (1 / 2 : ℝ)))
      have hg_m : Measurable (fun ξ ↦ G (y, ξ)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      have hcs : ∫⁻ ξ, (ψ (y + t * fputGroupVelocity ξ) *
            ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) * G (y, ξ) ∂brillouinMeasure ≤
          (∫⁻ ξ, (ψ (y + t * fputGroupVelocity ξ) *
            ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) ^ (2 : ℝ) ∂brillouinMeasure) ^
            (1 / 2 : ℝ) * (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) := by
        simpa only [Pi.mul_apply, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq
          brillouinMeasure hconj hf_m.aemeasurable hg_m.aemeasurable
      have hsq_term : ∀ ξ, (ψ (y + t * fputGroupVelocity ξ) *
            ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) ^ (2 : ℝ) =
          ψ (y + t * fputGroupVelocity ξ) ^ (2 : ℝ) * ENNReal.ofReal (fputDispersion ξ) :=
        fun ξ ↦ by
          rw [rpow_two_eq_mul_self, rpow_two_eq_mul_self, mul_mul_mul_comm,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (fputDispersion_nonneg ξ) _),
            ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (fputDispersion_nonneg ξ)]
      have hfirst : (∫⁻ ξ, (ψ (y + t * fputGroupVelocity ξ) *
            ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ))) ^ (2 : ℝ) ∂brillouinMeasure) ^
              (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 / Real.sqrt t) * In ^ (1 / 2 : ℝ) := by
        simp_rw [hsq_term]
        refine (ENNReal.rpow_le_rpow (lintegral_shift_groupVelocity_sq_le ht y hψ)
          (by positivity)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 4 / t) (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact hcs.trans (by gcongr)
    have hIn_le : In ≤ In ^ (1 / 2 : ℝ) * (ENNReal.ofReal (2 / Real.sqrt t) * M) :=
      (h1.trans_eq (h2.trans h3)).trans
        (((lintegral_mono h4).trans_eq (lintegral_const_mul _ hM_meas)).trans_eq (by ring))
    have hIn_split : In ^ (1 / 2 : ℝ) * In ^ (1 / 2 : ℝ) = In := by
      rw [← rpow_two_eq_mul_self, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hIn_ne0 : In ^ (1 / 2 : ℝ) ≠ 0 := fun h0 ↦ hIn0 (by rw [← hIn_split, h0, zero_mul])
    have hhalf_top : In ^ (1 / 2 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_top.ne).ne
    have hhalf_le : In ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 / Real.sqrt t) * M :=
      (ENNReal.mul_le_mul_iff_right hIn_ne0 hhalf_top).mp (hIn_split.trans_le hIn_le)
    rw [← hIn_split, rpow_two_eq_mul_self]; exact mul_le_mul' hhalf_le hhalf_le

private lemma dispersive_lintegral_measurable {t : ℝ} (ht : 0 < t)
    {G : ℝ × AddCircle (2 * Real.pi) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, (∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
          G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 / Real.sqrt t) *
        ∫⁻ y, (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) ∂volume := by
  set H : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
    G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure
  have hH_meas : Measurable H :=
    ((ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      (hG.comp ((measurable_fst.sub (measurable_const.mul
        (measurable_fputGroupVelocity.comp measurable_snd))).prodMk measurable_snd)))
      |>.lintegral_prod_right'
  set Hn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ (Icc (-(n : ℝ)) n).indicator (fun y ↦ min (H y) n) x
  have hHn_meas : ∀ n, Measurable (Hn n) := fun n ↦
    (hH_meas.min measurable_const).indicator measurableSet_Icc
  have hHn_mono : Monotone Hn := fun m n hmn x ↦ by
    have hsub : Icc (-(m : ℝ)) m ⊆ Icc (-(n : ℝ)) n := fun z hz ↦
      ⟨by linarith [hz.1, (Nat.cast_le (α := ℝ)).mpr hmn],
        by linarith [hz.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
    by_cases hx : x ∈ Icc (-(m : ℝ)) m
    · simp only [Hn, indicator_of_mem hx, indicator_of_mem (hsub hx)]
      exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    · simp [Hn, hx]
  have hHn_le : ∀ n x, Hn n x ≤ H x := fun n x ↦ by
    by_cases hx : x ∈ Icc (-(n : ℝ)) n <;> simp [Hn, hx]
  have hHn_sup : ∀ x, (⨆ n, Hn n x ^ (2 : ℝ)) = H x ^ (2 : ℝ) := fun x ↦ by
    have hsup_H : (⨆ n, Hn n x) = H x := by
      apply le_antisymm (iSup_le fun n ↦ hHn_le n x)
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge |x|
      have hx_mem : ∀ n ≥ n₀, x ∈ Icc (-(n : ℝ)) n := fun n hn ↦
        abs_le.mp (hn₀.trans (Nat.cast_le.mpr hn))
      rcases eq_or_ne (H x) ⊤ with htop | hH_top
      · rw [htop, ← ENNReal.iSup_natCast]
        refine iSup_le fun k ↦ le_iSup_of_le (max n₀ k) ?_
        simp only [Hn, indicator_of_mem (hx_mem _ (le_max_left _ _)), htop, min_top_left]
        exact Nat.cast_le.mpr (le_max_right n₀ k)
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hH_top
        refine le_iSup_of_le (max n₀ m) ?_
        simp only [Hn, indicator_of_mem (hx_mem _ (le_max_left _ _))]
        exact le_min le_rfl (hm.le.trans (Nat.cast_le.mpr (le_max_right n₀ m)))
    refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow (hHn_le n x) (by positivity)) ?_
    rw [rpow_two_eq_mul_self, ← hsup_H, ENNReal.iSup_mul]
    refine iSup_le fun i ↦ ENNReal.mul_iSup _ _ ▸ iSup_le fun j ↦ le_iSup_of_le (max i j) ?_
    rw [rpow_two_eq_mul_self]
    exact mul_le_mul' (hHn_mono (le_max_left i j) x) (hHn_mono (le_max_right i j) x)
  have hstep : ∀ n, ∫⁻ x, Hn n x ^ (2 : ℝ) ∂volume ≤
      (ENNReal.ofReal (2 / Real.sqrt t) *
        ∫⁻ y, (∫⁻ ξ, G (y, ξ) ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) ∂volume) ^ (2 : ℝ) :=
    fun n ↦ dispersive_trunc_step ht hG (hHn_meas n) (hHn_le n) (by
      have hdom : ∀ x, Hn n x ^ (2 : ℝ) ≤
          (Icc (-(n : ℝ)) n).indicator (fun _ ↦ ((n : ℝ≥0∞) ^ (2 : ℝ))) x := fun x ↦ by
        by_cases hx : x ∈ Icc (-(n : ℝ)) n
        · simp only [Hn, indicator_of_mem hx]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) (by positivity)
        · simp [Hn, hx]
      refine lt_of_le_of_lt (lintegral_mono hdom) ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top n))
        ENNReal.ofReal_lt_top)
  have hl : ∫⁻ x, H x ^ (2 : ℝ) ∂volume = ⨆ n, ∫⁻ x, Hn n x ^ (2 : ℝ) ∂volume := by
    simp_rw [← hHn_sup]
    exact lintegral_iSup (fun n ↦ (hHn_meas n).pow_const (2 : ℝ))
      (fun m n hmn x ↦ ENNReal.rpow_le_rpow (hHn_mono hmn x) (by positivity))
  exact (ENNReal.rpow_le_rpow (hl ▸ iSup_le hstep) (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one])

private lemma eLpNorm_l2_slice_l1_eq {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure)) :
    eLpNorm (fun y ↦ eLpNorm (F y) 2 brillouinMeasure) 1 volume =
      ∫⁻ y, eLpNorm (F y) 2 brillouinMeasure ∂volume ∧
    ∫⁻ y, eLpNorm (F y) 2 brillouinMeasure ∂volume =
      ∫⁻ y, (∫⁻ ξ, ‖hF.mk (Function.uncurry F) (y, ξ)‖ₑ ^ (2 : ℝ)
        ∂brillouinMeasure) ^ (1 / 2 : ℝ) ∂volume := by
  set F₀ := hF.mk (Function.uncurry F)
  have hF₀_meas : Measurable F₀ := hF.stronglyMeasurable_mk.measurable
  have hR₀_meas : Measurable (fun y ↦
      (∫⁻ ξ, ‖F₀ (y, ξ)‖ₑ ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ)) :=
    ((hF₀_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right').pow_const (1 / 2 : ℝ)
  have hae_eq : (fun y ↦ eLpNorm (F y) 2 brillouinMeasure) =ᵐ[volume]
      fun y ↦ (∫⁻ ξ, ‖F₀ (y, ξ)‖ₑ ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hF.ae_eq_mk] with y hy
    have hy' : F y =ᵐ[brillouinMeasure] fun ξ ↦ F₀ (y, ξ) := hy
    have hm_y : Measurable (fun ξ ↦ F₀ (y, ξ)) :=
      hF₀_meas.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_congr_ae hy',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm_y.aestronglyMeasurable]
    simp
  refine ⟨?_, lintegral_congr_ae hae_eq⟩
  rw [eLpNorm_one_eq_lintegral_eNorm
    (hR₀_meas.stronglyMeasurable.aestronglyMeasurable.congr hae_eq.symm)]
  simp only [eNorm_eq_self]

/-- **One-dimensional acoustic dispersive decay ($L^2_x L^1_\xi$ form)**: for $t > 0$, free phonon
streaming decays as $2 / \sqrt{t}$ from $L^1_x L^2_\xi$ to $\omega^{1/2}$-weighted $L^2_x L^1_\xi$.
-/
theorem eLpNorm_freePhononTransport_l2_l1_le {t : ℝ} (ht : 0 < t)
    {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    eLpNorm (fun x : ℝ ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F x ξ)
          1 brillouinMeasure) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (2 / Real.sqrt t) *
        eLpNorm (fun y : ℝ ↦ eLpNorm (F y) 2 brillouinMeasure) 1 MeasureTheory.volume := by
  set F₀ : ℝ × AddCircle (2 * Real.pi) → ℝ := hF.mk (Function.uncurry F)
  have hF₀_meas : Measurable F₀ := hF.stronglyMeasurable_mk.measurable
  have hae_x : ∀ᵐ x ∂volume,
      freePhononTransport t F x =ᵐ[brillouinMeasure] freePhononTransport t (Function.curry F₀) x :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_transportShear t).quasiMeasurePreserving.ae_eq_comp hF.ae_eq_mk)
  set G : ℝ × AddCircle (2 * Real.pi) → ℝ≥0∞ := fun p ↦ ‖F₀ p‖ₑ
  have hG : Measurable G := hF₀_meas.eNorm
  set H₀ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ ξ, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
    G (x - t * fputGroupVelocity ξ, ξ) ∂brillouinMeasure
  have hH₀_meas : Measurable H₀ :=
    ((ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      (hG.comp ((measurable_fst.sub (measurable_const.mul
        (measurable_fputGroupVelocity.comp measurable_snd))).prodMk measurable_snd)))
      |>.lintegral_prod_right'
  have hlhs_ae : (fun x ↦
      eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F x ξ)
        1 brillouinMeasure) =ᵐ[volume] H₀ := by
    filter_upwards [hae_x] with x hx
    have hx' :
        (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F x ξ) =ᵐ[brillouinMeasure]
          fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * F₀ (x - t * fputGroupVelocity ξ, ξ) :=
      hx.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (1 / 2 : ℝ) * ·) hξ
    have hm_s : Measurable (fun ξ ↦
        fputDispersion ξ ^ (1 / 2 : ℝ) * F₀ (x - t * fputGroupVelocity ξ, ξ)) :=
      (measurable_fputDispersion.pow_const (1 / 2 : ℝ)).mul
        (hF₀_meas.comp ((measurable_const.sub (measurable_const.mul
          measurable_fputGroupVelocity)).prodMk measurable_id))
    rw [eLpNorm_congr_ae hx', eLpNorm_one_eq_lintegral_eNorm hm_s.aestronglyMeasurable]
    exact lintegral_congr fun ξ ↦ by
      rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (fputDispersion_nonneg ξ) _)]
  have ⟨hrhs1, hrhs2⟩ := eLpNorm_l2_slice_l1_eq hF
  rw [eLpNorm_congr_ae hlhs_ae, hrhs1, hrhs2,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hH₀_meas.stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  simpa only [H₀, G, F₀, one_div] using dispersive_lintegral_measurable ht hG

/-- **One-dimensional acoustic dispersive decay (Bochner-integral form)**: for $t > 0$,
$\|\int_{\mathbb{T}} \omega(\xi)^{1/2} |(S(t)F)(x, \xi)|\,d\xi\|_{L^2_x} \le
\frac{2}{\sqrt{t}} \int_{\mathbb{R}} \|F(y, \cdot)\|_{L^2_\xi}\,dy$. -/
theorem eLpNorm_integral_freePhononTransport_le {t : ℝ} (ht : 0 < t)
    {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    eLpNorm (fun x : ℝ ↦
        ∫ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |freePhononTransport t F x ξ| ∂brillouinMeasure)
        2 MeasureTheory.volume ≤
      ENNReal.ofReal (2 / Real.sqrt t) *
        ∫⁻ y, eLpNorm (F y) 2 brillouinMeasure ∂MeasureTheory.volume := by
  have hw_aesm : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ))
      (volume.prod brillouinMeasure) :=
    ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
  have hint_aesm : AEStronglyMeasurable (fun x : ℝ ↦
        ∫ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |freePhononTransport t F x ξ| ∂brillouinMeasure)
      volume :=
    (hw_aesm.mul (aestronglyMeasurable_freePhononTransport t hF).norm).integral_prod_right'
  refine (eLpNorm_mono_eNorm hint_aesm fun x ↦ ?_).trans
    ((eLpNorm_l2_slice_l1_eq hF).1 ▸ eLpNorm_freePhononTransport_l2_l1_le ht hF)
  rw [eNorm_eq_self]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_congr fun ξ ↦ by simp [eNorm_mul]).trans_le lintegral_eNorm_le_eLpNorm_one)

/-- Mild Duhamel solution predicate on $[0, T] \times \mathbb{R} \times \mathbb{T}$ for the
spatially inhomogeneous kinetic FPUT Cauchy problem with initial datum $F$. -/
def IsInhomogeneousFputSolutionOn (F : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (T : ℝ) : Prop :=
  AEStronglyMeasurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ f q.1 q.2.1 q.2.2)
    ((volume.restrict (Icc 0 T)).prod (volume.prod brillouinMeasure)) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (Function.uncurry (f t)) (volume.prod brillouinMeasure)) ∧
    f 0 = F ∧
    ∀ t ∈ Icc 0 T, ∀ x ξ,
      f t x ξ = freePhononTransport t F x ξ +
        ∫ s in (0 : ℝ)..t, fputCollisionOp (f s (x - (t - s) * fputGroupVelocity ξ)) ξ

theorem isInhomogeneousFputSolutionOn_def (F : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (T : ℝ) :
    IsInhomogeneousFputSolutionOn F f T ↔
      AEStronglyMeasurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ f q.1 q.2.1 q.2.2)
        ((volume.restrict (Icc 0 T)).prod (volume.prod brillouinMeasure)) ∧
        (∀ t ∈ Icc 0 T,
          AEStronglyMeasurable (Function.uncurry (f t)) (volume.prod brillouinMeasure)) ∧
        f 0 = F ∧ ∀ t ∈ Icc 0 T, ∀ x ξ, f t x ξ = freePhononTransport t F x ξ +
          ∫ s in (0 : ℝ)..t, fputCollisionOp (f s (x - (t - s) * fputGroupVelocity ξ)) ξ := Iff.rfl

/-- Restriction of a mild kinetic FPUT solution to $[0, T_1] \subseteq [0, T_2]$. -/
theorem IsInhomogeneousFputSolutionOn.mono {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    {f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hf : IsInhomogeneousFputSolutionOn F f T₂) : IsInhomogeneousFputSolutionOn F f T₁ := by
  rcases hf with ⟨hm_joint, hm_slice, hinit, hduh⟩
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  exact ⟨hm_joint.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl),
    fun t ht ↦ hm_slice t (hsub ht), hinit, fun t ht ↦ hduh t (hsub ht)⟩

/-- Unconditional vacuum base case: $f \equiv 0$ solves the Cauchy problem on $[0, T]$. -/
theorem isInhomogeneousFputSolutionOn_zero (T : ℝ) : IsInhomogeneousFputSolutionOn 0 0 T := by
  refine ⟨aestronglyMeasurable_const, fun _ _ ↦ aestronglyMeasurable_const, rfl, fun t _ x ξ ↦ ?_⟩
  change (0 : ℝ) = freePhononTransport t 0 x ξ + ∫ s in (0 : ℝ)..t, fputCollisionOp 0 ξ; simp

/-- Every positive spatially homogeneous Rayleigh–Jeans distribution is a global mild solution. -/
theorem isInhomogeneousFputSolutionOn_rayleighJeans {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (T : ℝ) :
    IsInhomogeneousFputSolutionOn (fun _ ξ ↦ rayleighJeans fputDispersion β γ ξ)
      (fun _ _ ξ ↦ rayleighJeans fputDispersion β γ ξ) T := by
  have hcont_rj : Continuous (rayleighJeans fputDispersion β γ) :=
    ((continuous_const.mul continuous_fputDispersion).add continuous_const).inv₀ fun ξ ↦
      (hpos ξ).ne'
  refine ⟨(hcont_rj.measurable.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable,
    fun _ _ ↦ (hcont_rj.measurable.comp measurable_snd).aestronglyMeasurable, rfl, fun t _ x ξ ↦ ?_⟩
  simp [freePhononTransport, fputCollisionOp_rayleighJeans_eq_zero hpos]

/-- Four-component weighted initial-data extended norm for the inhomogeneous kinetic FPUT equation.
-/
def inhomogeneousInitialENorm (F : ℝ → AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2)
      ⊤ (volume.prod brillouinMeasure) +
    eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure) +
    eLpNorm (fun x : ℝ ↦
      eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure) 2 volume +
    eLpNorm (fun x : ℝ ↦ eLpNorm (F x) 2 brillouinMeasure) 1 volume
theorem inhomogeneousInitialENorm_def (F : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    inhomogeneousInitialENorm F =
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2)
          ⊤ (volume.prod brillouinMeasure) +
        eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure) +
        eLpNorm (fun x : ℝ ↦
          eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure) 2 volume +
        eLpNorm (fun x : ℝ ↦ eLpNorm (F x) 2 brillouinMeasure) 1 volume := by rfl
@[simp, grind =] theorem inhomogeneousInitialENorm_zero : inhomogeneousInitialENorm 0 = 0 := by
  rw [inhomogeneousInitialENorm_def]
  have hu : Function.uncurry (0 : ℝ → AddCircle (2 * Real.pi) → ℝ) = 0 := rfl; simp [hu]

/-- Three-component space-time dispersive solution extended norm at time $t$. -/
def inhomogeneousSolutionENorm (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2)
      ⊤ (volume.prod brillouinMeasure) +
    eLpNorm (Function.uncurry (f t)) 1 (volume.prod brillouinMeasure) +
    ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
      eLpNorm (fun x : ℝ ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f t x ξ) 1 brillouinMeasure) 2 volume
theorem inhomogeneousSolutionENorm_def (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) :
    inhomogeneousSolutionENorm f t =
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
          fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2) ⊤ (volume.prod brillouinMeasure) +
        eLpNorm (Function.uncurry (f t)) 1 (volume.prod brillouinMeasure) +
        ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * eLpNorm (fun x : ℝ ↦
          eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * f t x ξ) 1 brillouinMeasure) 2 volume :=
  by rfl
@[simp, grind =] theorem inhomogeneousSolutionENorm_zero (t : ℝ) :
    inhomogeneousSolutionENorm 0 t = 0 := by
  rw [inhomogeneousSolutionENorm_def]
  change eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * 0) ⊤
      (volume.prod brillouinMeasure) +
    eLpNorm (0 : ℝ × AddCircle (2 * Real.pi) → ℝ) 1 (volume.prod brillouinMeasure) +
    ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * eLpNorm
      (fun _ : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * (0 : ℝ)) 1 brillouinMeasure)
      2 volume = 0; simp

private lemma short_time_l2_l1_le {G : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hG_aesm : AEStronglyMeasurable (Function.uncurry G) (volume.prod brillouinMeasure)) :
    eLpNorm (fun x ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * G x ξ) 1 brillouinMeasure)
        2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
        (eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
            fputDispersion p.2 ^ (1 / 2 : ℝ) * G p.1 p.2) ⊤ (volume.prod brillouinMeasure) +
          eLpNorm (Function.uncurry G) 1 (volume.prod brillouinMeasure)) := by
  set J₁ := eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
    fputDispersion p.2 ^ (1 / 2 : ℝ) * G p.1 p.2) ⊤ (volume.prod brillouinMeasure)
  set J₂ := eLpNorm (Function.uncurry G) 1 (volume.prod brillouinMeasure)
  set G₀ := hG_aesm.mk (Function.uncurry G)
  have hG₀_meas : Measurable G₀ := hG_aesm.stronglyMeasurable_mk.measurable
  have hae_G : Function.uncurry G =ᵐ[volume.prod brillouinMeasure] G₀ := hG_aesm.ae_eq_mk
  set H₀ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ ξ, ‖fputDispersion ξ ^ (1 / 2 : ℝ) * G₀ (x, ξ)‖ₑ ∂brillouinMeasure
  have hH₀_meas : Measurable H₀ :=
    (((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ)).mul hG₀_meas).eNorm
      |>.lintegral_prod_right'
  have hlhs_ae : (fun x ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * G x ξ)
      1 brillouinMeasure) =ᵐ[volume] H₀ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_G] with x hx
    have hx' : (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * G x ξ) =ᵐ[brillouinMeasure]
        fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * G₀ (x, ξ) :=
      hx.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (1 / 2 : ℝ) * ·) hξ
    have hm_s : Measurable (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * G₀ (x, ξ)) :=
      (measurable_fputDispersion.pow_const (1 / 2 : ℝ)).mul
        (hG₀_meas.comp (measurable_const.prodMk measurable_id))
    rw [eLpNorm_congr_ae hx', eLpNorm_one_eq_lintegral_eNorm hm_s.aestronglyMeasurable]
  have hp' : (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * G p.1 p.2)
      =ᵐ[volume.prod brillouinMeasure] fun p ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * G₀ p :=
    hae_G.mono fun p hp ↦ congrArg (fputDispersion p.2 ^ (1 / 2 : ℝ) * ·) hp
  have hae_sup : ∀ᵐ p ∂(volume.prod brillouinMeasure),
      ‖fputDispersion p.2 ^ (1 / 2 : ℝ) * G₀ p‖ₑ ≤ J₁ := by
    rw [show J₁ = eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        fputDispersion p.2 ^ (1 / 2 : ℝ) * G₀ p) ⊤ (volume.prod brillouinMeasure) from
      eLpNorm_congr_ae hp']
    exact (ae_le_eLpNormEssSup (f := fun p : ℝ × AddCircle (2 * Real.pi) ↦
      fputDispersion p.2 ^ (1 / 2 : ℝ) * G₀ p) (μ := volume.prod brillouinMeasure)).mono
      fun _ hp ↦ hp.trans eLpNormEssSup_le_eLpNorm_top
  have hH₀_top_ae : ∀ᵐ x ∂volume, H₀ x ≤ ENNReal.ofReal (2 * Real.pi) * J₁ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_sup] with x hx
    exact (lintegral_mono_ae hx).trans_eq (by rw [lintegral_const, brillouinMeasure_univ, mul_comm])
  have hH₀_l1 : ∫⁻ x, H₀ x ∂volume ≤ J₂ := by
    have hprod_m : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖fputDispersion p.2 ^ (1 / 2 : ℝ) * G₀ p‖ₑ) :=
      (((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ)).mul hG₀_meas).eNorm
    rw [(lintegral_prod _ hprod_m.aemeasurable).symm,
      show J₂ = eLpNorm G₀ 1 (volume.prod brillouinMeasure) from eLpNorm_congr_ae hae_G,
      eLpNorm_one_eq_lintegral_eNorm hG₀_meas.aestronglyMeasurable]
    refine lintegral_mono fun p ↦ ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (fputDispersion_nonneg p.2) _)]
    have hw1 : ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (fputDispersion_nonneg p.2)
        (fputDispersion_le_one p.2) (by positivity))
    exact (mul_le_mul_of_nonneg_right hw1 (by positivity)).trans_eq (one_mul _)
  have hH₀_l2_sq : ∫⁻ x, H₀ x ^ (2 : ℝ) ∂volume ≤
      (ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * (J₁ + J₂)) ^ (2 : ℝ) := by
    calc
      ∫⁻ x, H₀ x ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ x, (ENNReal.ofReal (2 * Real.pi) * J₁) * H₀ x ∂volume :=
            lintegral_mono_ae (hH₀_top_ae.mono fun x hx ↦ by rw [rpow_two_eq_mul_self]; gcongr)
      _ = ENNReal.ofReal (2 * Real.pi) * (J₁ * ∫⁻ x, H₀ x ∂volume) := by
            rw [lintegral_const_mul _ hH₀_meas, mul_assoc]
      _ ≤ ENNReal.ofReal (2 * Real.pi) * ((J₁ + J₂) * (J₁ + J₂)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul' le_self_add (hH₀_l1.trans le_add_self))
              (by positivity)
      _ = (ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * (J₁ + J₂)) ^ (2 : ℝ) := by
            rw [rpow_two_eq_mul_self, mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
              Real.mul_self_sqrt Real.two_pi_pos.le]
  rw [eLpNorm_congr_ae hlhs_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hH₀_meas.stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  exact (ENNReal.rpow_le_rpow hH₀_l2_sq (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one])

/-- Global space-time propagator bound for free phonon transport for all $t \ge 0$. -/
theorem inhomogeneousSolutionENorm_freePhononTransport_le {t : ℝ} (ht : 0 ≤ t)
    {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure)) :
    inhomogeneousSolutionENorm (fun s ↦ freePhononTransport s F) t ≤
      ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * inhomogeneousInitialENorm F := by
  rw [inhomogeneousSolutionENorm_def, inhomogeneousInitialENorm_def]
  set I₁ := eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) *
    F p.1 p.2) ⊤ (volume.prod brillouinMeasure)
  set I₂ := eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure)
  set I₃ := eLpNorm (fun x ↦
    eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure) 2 volume
  set I₄ := eLpNorm (fun x ↦ eLpNorm (F x) 2 brillouinMeasure) 1 volume
  have hT1 := eLpNorm_disp_mul_freePhononTransport_eq t (1 / 2 : ℝ) ⊤ hF
  have hT2 := eLpNorm_freePhononTransport_eq t 1 hF
  have hT3 : ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * eLpNorm (fun x ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F x ξ)
          1 brillouinMeasure) 2 volume ≤
      ENNReal.ofReal (2 * Real.sqrt Real.pi) * (I₁ + I₂ + I₄) := by
    rcases le_or_gt 1 t with ht1 | ht1
    · have ht_pos : 0 < t := by linarith
      have hcoef : ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 / Real.sqrt t) ≤
          ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow]
        apply ENNReal.ofReal_le_ofReal
        have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have h1t : Real.sqrt (1 + t) ≤ Real.sqrt 2 * Real.sqrt t := by
          rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
        have hprod : Real.sqrt (1 + t) * (2 / Real.sqrt t) ≤ 2 * Real.sqrt 2 :=
          (mul_le_mul_of_nonneg_right h1t (by positivity)).trans_eq (by field_simp [hst.ne'])
        linarith [Real.sqrt_le_sqrt Real.two_le_pi]
      have hdisp := eLpNorm_freePhononTransport_l2_l1_le ht_pos hF
      exact (mul_le_mul_of_nonneg_left hdisp (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul' hcoef le_add_self))
    · have hshort := short_time_l2_l1_le (aestronglyMeasurable_freePhononTransport t hF)
      rw [hT1, hT2] at hshort
      have hcoef : ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (Real.sqrt (2 * Real.pi)) ≤ ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (by linarith : 1 + t ≤ 2)) (by positivity)).trans_eq
          (by rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]))
      exact (mul_le_mul_of_nonneg_left hshort (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul' hcoef le_self_add))
  rw [hT1, hT2]
  calc
    I₁ + I₂ + ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * eLpNorm (fun x ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F x ξ)
          1 brillouinMeasure) 2 volume
        ≤ ENNReal.ofReal 1 * (I₁ + I₂ + I₄) +
            ENNReal.ofReal (2 * Real.sqrt Real.pi) * (I₁ + I₂ + I₄) := by
          rw [ENNReal.ofReal_one, one_mul]; exact add_le_add le_self_add hT3
    _ = ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * (I₁ + I₂ + I₄) := by
          rw [← add_mul, ENNReal.ofReal_add zero_le_one (by positivity)]
    _ ≤ ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * (I₁ + I₂ + I₃ + I₄) :=
          mul_le_mul_of_nonneg_left (add_le_add le_self_add le_rfl) (by positivity)

private lemma lintegral_disp_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫⁻ x, ∫⁻ ξ, ‖(Icc (-1 : ℝ) 1).indicator (fun _ ↦ c * fputDispersion ξ) x‖ₑ
      ∂brillouinMeasure ∂volume := by
  set s := Icc (-1 : ℝ) 1
  set J := Ioo (Real.pi / 2) (3 * Real.pi / 2)
  have hvol_s : volume s = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
  have hsin_lb : ∀ θ ∈ J, (1 / 2 : ℝ) ≤ |Real.sin (θ / 2)| := fun θ hθ ↦ by
    have hhalf : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)]
    refine le_trans ?_ (le_abs_self _)
    rcases le_or_gt (θ / 2) (Real.pi / 2) with hmid | hmid
    · exact hhalf.trans (Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], hmid⟩ (by linarith [hθ.1]))
    · rw [← Real.sin_pi_sub]
      exact hhalf.trans (Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.2], by linarith⟩ (by linarith [hθ.2]))
  have hpos_prod : 0 < (ENNReal.ofReal (c / 2) * ENNReal.ofReal Real.pi) * ENNReal.ofReal 2 :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine lt_of_lt_of_le hpos_prod ?_
  rw [← hvol_s, ← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsub : J ⊆ Ioo 0 (2 * Real.pi) :=
    Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hJ_vol : volume J = ENNReal.ofReal Real.pi := by rw [Real.volume_Ioo]; ring_nf
  rw [← hJ_vol, ← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_).trans (lintegral_mono_set hsub)
  rw [indicator_of_mem hx, fputDispersion_coe,
    Real.eNorm_eq_ofReal (mul_nonneg hc.le (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [hsin_lb θ hθ])

/-- Non-vacuity of the weighted initial-data ball for every $\varepsilon > 0$. -/
theorem exists_pos_inhomogeneousInitialENorm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → AddCircle (2 * Real.pi) → ℝ,
      AEStronglyMeasurable (Function.uncurry F) (MeasureTheory.volume.prod brillouinMeasure) ∧
        (∀ x ξ, 0 ≤ F x ξ) ∧ 0 < inhomogeneousInitialENorm F ∧
        inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε := by
  set K : ℝ := 1 + 4 * Real.pi + Real.sqrt 2 + 2 * Real.sqrt (2 * Real.pi)
  have hK_pos : 0 < K := by positivity
  set c : ℝ := ε / K; have hc_pos : 0 < c := div_pos hε hK_pos
  set s : Set ℝ := Icc (-1 : ℝ) 1; have hs : MeasurableSet s := measurableSet_Icc
  have hvol_s : volume s = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
  set F : ℝ → AddCircle (2 * Real.pi) → ℝ := fun x ξ ↦ s.indicator (fun _ ↦ c * fputDispersion ξ) x
  have hF_meas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F =
        (s ×ˢ univ).indicator (fun p : ℝ × AddCircle (2 * Real.pi) ↦ c * fputDispersion p.2) :=
      funext fun ⟨x, ξ⟩ ↦ by by_cases hx : x ∈ s <;> simp [F, hx]
    rw [heq]; exact (measurable_const.mul (measurable_fputDispersion.comp measurable_snd)).indicator
      (hs.prod MeasurableSet.univ)
  have hF_nn : ∀ x ξ, 0 ≤ F x ξ := fun x ξ ↦
    indicator_nonneg (fun _ _ ↦ mul_nonneg hc_pos.le (fputDispersion_nonneg ξ)) x
  have hF_le : ∀ x ξ, F x ξ ≤ c := fun x ξ ↦ by
    by_cases hx : x ∈ s
    · simp only [F, indicator_of_mem hx]
      exact mul_le_of_le_one_right hc_pos.le (fputDispersion_le_one ξ)
    · simp [F, hx, hc_pos.le]
  refine ⟨F, hF_meas.aestronglyMeasurable, hF_nn, ?_, ?_⟩
  · rw [inhomogeneousInitialENorm_def]
    suffices hpos2 : 0 < eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure) from
      lt_of_lt_of_le hpos2 ((le_add_self.trans le_self_add).trans le_self_add)
    rw [eLpNorm_one_eq_lintegral_eNorm hF_meas.aestronglyMeasurable,
      lintegral_prod _ hF_meas.eNorm.aemeasurable]
    exact lintegral_disp_pos hc_pos
  · rw [inhomogeneousInitialENorm_def]
    have h1 : eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2) ⊤ (volume.prod brillouinMeasure) ≤
        ENNReal.ofReal c := by
      have hm1 : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
          fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2) :=
        ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ)).mul hF_meas
      refine (eLpNorm_le_of_ae_bound (C := c) hm1.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (fputDispersion_nonneg p.2) _) (hF_nn p.1 p.2))]
      exact (mul_le_mul_of_nonneg_left (hF_le p.1 p.2)
        (Real.rpow_nonneg (fputDispersion_nonneg p.2) _)).trans
        (mul_le_of_le_one_left hc_pos.le (Real.rpow_le_one (fputDispersion_nonneg p.2)
          (fputDispersion_le_one p.2) (by positivity)))
    have h2 : eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure) ≤
        ENNReal.ofReal (4 * Real.pi * c) := by
      have hdom : ∀ p : ℝ × AddCircle (2 * Real.pi),
          ‖Function.uncurry F p‖ₑ ≤ ‖(s ×ˢ univ).indicator (fun _ ↦ c) p‖ₑ := fun ⟨x, ξ⟩ ↦ by
        by_cases hx : x ∈ s
        · rw [indicator_of_mem (mem_prod.mpr ⟨hx, mem_univ ξ⟩)]
          change ‖F x ξ‖ₑ ≤ ‖c‖ₑ
          rw [Real.eNorm_eq_ofReal (hF_nn x ξ), Real.eNorm_eq_ofReal hc_pos.le]
          exact ENNReal.ofReal_le_ofReal (hF_le x ξ)
        · simp [Function.uncurry, F, hx]
      refine (eLpNorm_mono_eNorm hF_meas.aestronglyMeasurable hdom).trans
        ((eLpNorm_indicator_const_le c 1 (hs.prod MeasurableSet.univ).nullMeasurableSet).trans_eq
          ?_)
      rw [Real.eNorm_eq_ofReal hc_pos.le, Measure.prod_prod, hvol_s, brillouinMeasure_univ]
      simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one,
        ← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
      ring_nf
    have h3 : eLpNorm (fun x ↦
          eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure) 2 volume ≤
        ENNReal.ofReal (Real.sqrt 2 * c) := by
      set α₃ := eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * (c * fputDispersion ξ))
        ⊤ brillouinMeasure
      have hslice_eq : (fun x ↦
          eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure) =
          s.indicator (fun _ ↦ α₃) := by ext x; by_cases hx : x ∈ s <;> simp [F, hx, α₃]
      have hα₃_le : α₃ ≤ ENNReal.ofReal c := by
        have hm_s : Measurable (fun ξ ↦
            fputDispersion ξ ^ (-(1 / 2 : ℝ)) * (c * fputDispersion ξ)) :=
          (measurable_fputDispersion.pow_const (-(1 / 2 : ℝ))).mul
            (measurable_const.mul measurable_fputDispersion)
        refine (eLpNorm_le_of_ae_bound (C := c) hm_s.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)).trans_eq (by simp)
        by_cases hξ : ξ = 0
        · simp [hξ, hc_pos.le]
        · have hw_pos : 0 < fputDispersion ξ := (fputDispersion_pos_iff ξ).2 hξ
          have hsimp : fputDispersion ξ ^ (-(1 / 2 : ℝ)) * (c * fputDispersion ξ) =
              c * fputDispersion ξ ^ (1 / 2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add_one hw_pos.ne',
              show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
          rw [hsimp, Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hw_pos.le _))]
          exact mul_le_of_le_one_right hc_pos.le
            (Real.rpow_le_one hw_pos.le (fputDispersion_le_one ξ) (by positivity : (0 : ℝ) ≤ 1 / 2))
      have hm_ind₃ : AEStronglyMeasurable (s.indicator fun _ : ℝ ↦ α₃) volume :=
        (measurable_const.indicator hs).stronglyMeasurable.aestronglyMeasurable
      rw [hslice_eq]
      refine (eLpNorm_mono_eNorm hm_ind₃ fun x ↦ ?_).trans
        ((eLpNorm_indicator_const_le (ENNReal.ofReal c) 2 hs.nullMeasurableSet).trans_eq ?_)
      · by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, eNorm_eq_self, eNorm_eq_self]; exact hα₃_le
        · simp [hx]
      · rw [eNorm_eq_self, hvol_s, ENNReal.toReal_ofNat,
          ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity), ← Real.sqrt_eq_rpow, mul_comm,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    have h4 : eLpNorm (fun x ↦ eLpNorm (F x) 2 brillouinMeasure) 1 volume ≤
        ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * c) := by
      set α₄ := eLpNorm (fun ξ ↦ c * fputDispersion ξ) 2 brillouinMeasure
      have hslice_eq : (fun x ↦ eLpNorm (F x) 2 brillouinMeasure) = s.indicator (fun _ ↦ α₄) := by
        ext x; by_cases hx : x ∈ s <;> simp [F, hx, α₄]
      have hα₄_le : α₄ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi) * c) := by
        have hm_c : Measurable (fun ξ ↦ c * fputDispersion ξ) :=
          measurable_const.mul measurable_fputDispersion
        refine (eLpNorm_le_of_ae_bound (C := c) hm_c.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)).trans_eq ?_
        · rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (fputDispersion_nonneg ξ))]
          exact mul_le_of_le_one_right hc_pos.le (fputDispersion_le_one ξ)
        · rw [brillouinMeasure_univ, ENNReal.toReal_ofNat, ← one_div,
            ENNReal.ofReal_rpow_of_nonneg Real.two_pi_pos.le (by positivity),
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      have hm_ind₄ : AEStronglyMeasurable (s.indicator fun _ : ℝ ↦ α₄) volume :=
        (measurable_const.indicator hs).stronglyMeasurable.aestronglyMeasurable
      rw [hslice_eq]
      refine (eLpNorm_mono_eNorm hm_ind₄ fun x ↦ ?_).trans
        ((eLpNorm_indicator_const_le (ENNReal.ofReal (Real.sqrt (2 * Real.pi) * c)) 1
          hs.nullMeasurableSet).trans_eq ?_)
      · by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, eNorm_eq_self, eNorm_eq_self]; exact hα₄_le
        · simp [hx]
      · rw [eNorm_eq_self, hvol_s, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
          ← ENNReal.ofReal_mul (by positivity)]; ring_nf
    calc
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2)
            ⊤ (volume.prod brillouinMeasure) +
          eLpNorm (Function.uncurry F) 1 (volume.prod brillouinMeasure) +
          eLpNorm (fun x ↦
            eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ brillouinMeasure)
            2 volume + eLpNorm (fun x ↦ eLpNorm (F x) 2 brillouinMeasure) 1 volume
          ≤ ENNReal.ofReal c + ENNReal.ofReal (4 * Real.pi * c) +
              ENNReal.ofReal (Real.sqrt 2 * c) +
              ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * c) := by gcongr
      _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hc_pos.le (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; have hKc : K * c = ε := mul_div_cancel₀ ε hK_pos.ne'
            dsimp only [K] at hKc; linarith

/-- **Xiang small-data inhomogeneous kinetic FPUT lifespan hypothesis** (H. Xiang, *Long-time
existence and behavior of solutions to the inhomogeneous kinetic FPU equation*,
`arXiv:2512.21187`, 2025, unrefereed preprint): for sufficiently small initial data $F$ with
$\mathcal{N}_0(F) \le \varepsilon < \varepsilon_0$, the spatially inhomogeneous kinetic FPUT
equation admits a unique mild solution $f$ on $[0, c_0 \varepsilon^{-4}]$ satisfying
$\mathcal{N}(f, t) \le C_0 \varepsilon$.

Named predicate representing the dispersive $\varepsilon^{-4}$-lifespan result of the
unrefereed `arXiv:2512.21187` preprint. -/
def XiangInhomogeneousLifespanHypothesis : Prop :=
  ∃ ε₀ c₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (ε : ℝ),
      AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure) →
      0 < ε → ε < ε₀ → inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε →
      ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
        IsInhomogeneousFputSolutionOn F f (c₀ * ε ^ (-4 : ℝ)) ∧
        (∀ g, IsInhomogeneousFputSolutionOn F g (c₀ * ε ^ (-4 : ℝ)) →
          (∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)), inhomogeneousSolutionENorm g t < ⊤) →
          ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)),
            Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t)) ∧
        ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)), inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε)
theorem xiangInhomogeneousLifespanHypothesis_def :
    XiangInhomogeneousLifespanHypothesis =
      (∃ ε₀ c₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
        ∀ (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (ε : ℝ),
          AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure) →
          0 < ε → ε < ε₀ → inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε →
          ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
            IsInhomogeneousFputSolutionOn F f (c₀ * ε ^ (-4 : ℝ)) ∧
            (∀ g, IsInhomogeneousFputSolutionOn F g (c₀ * ε ^ (-4 : ℝ)) →
              (∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)), inhomogeneousSolutionENorm g t < ⊤) →
              ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)),
                Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t)) ∧
            ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)),
              inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε)) := by rfl
@[simp, grind =] theorem xiangInhomogeneousLifespanHypothesis_iff :
    XiangInhomogeneousLifespanHypothesis ↔
      ∃ ε₀ c₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
        ∀ (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (ε : ℝ),
          AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure) →
          0 < ε → ε < ε₀ → inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε →
          ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
            IsInhomogeneousFputSolutionOn F f (c₀ * ε ^ (-4 : ℝ)) ∧
            (∀ g, IsInhomogeneousFputSolutionOn F g (c₀ * ε ^ (-4 : ℝ)) →
              (∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)), inhomogeneousSolutionENorm g t < ⊤) →
              ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)),
                Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t)) ∧
            ∀ t ∈ Icc 0 (c₀ * ε ^ (-4 : ℝ)),
              inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε) := Iff.rfl

/-- Conditional consequence of `XiangInhomogeneousLifespanHypothesis`: for every target lifespan
$T_0 > 0$, there exist $T \ge T_0$, a nontrivial datum $F$, and a mild solution $f$ on $[0, T]$. -/
theorem XiangInhomogeneousLifespanHypothesis.exists_nontrivial_solution
    (hXiang : XiangInhomogeneousLifespanHypothesis) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ (T : ℝ) (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ),
      T₀ ≤ T ∧ 0 < inhomogeneousInitialENorm F ∧ IsInhomogeneousFputSolutionOn F f T ∧
        ∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t < ⊤ := by
  rcases hXiang with ⟨ε₀, c₀, _, hε₀, hc₀, _, hsolve⟩
  set ε₁ : ℝ := (T₀ / c₀) ^ (-(1 / 4 : ℝ))
  have hε₁_pos : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hT₀ hc₀) _
  set ε : ℝ := min (ε₀ / 2) ε₁; have hε_pos : 0 < ε := lt_min (half_pos hε₀) hε₁_pos
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  obtain ⟨F, hF_meas, _, hF_pos, hF_le⟩ := exists_pos_inhomogeneousInitialENorm_le hε_pos
  obtain ⟨f, hf_sol, _, hf_bound⟩ := hsolve F ε hF_meas hε_pos hε_lt hF_le
  refine ⟨c₀ * ε ^ (-4 : ℝ), F, f, ?_, hF_pos, hf_sol, fun t ht ↦
    (hf_bound t ht).trans_lt ENNReal.ofReal_lt_top⟩
  have hpow_ge : ε₁ ^ (-4 : ℝ) ≤ ε ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hε_pos (min_le_right _ _) (by norm_num)
  have hε₁_pow : ε₁ ^ (-4 : ℝ) = T₀ / c₀ := by
    dsimp only [ε₁]; rw [← Real.rpow_mul (div_pos hT₀ hc₀).le,
      show -(1 / 4 : ℝ) * (-4 : ℝ) = 1 by norm_num, Real.rpow_one]
  calc
    T₀ = c₀ * ε₁ ^ (-4 : ℝ) := by rw [hε₁_pow, mul_div_cancel₀ T₀ hc₀.ne']
    _ ≤ c₀ * ε ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hpow_ge hc₀.le

end KineticFput
end PhononBoltzmann
