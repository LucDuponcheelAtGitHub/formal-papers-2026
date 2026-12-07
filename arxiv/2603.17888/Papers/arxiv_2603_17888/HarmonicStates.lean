module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_17888.InteractionPicture

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic States, Stereographic Inversion, and Triple Resonance

Formalization of Section 5 and related stereographic, population-inversion, and
resonance results
from A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch
equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **2D complex inner/cross products, stereographic inversion, and `PhasePoint` lifts**:
   `vecDot` and `vecCross`, `popInversionStereo` with global
   `2`-Lipschitz bound, inverse North Pole stereographic map `invNorthStereo` with sphere-chart
   Lipschitz estimates on `{y ∈ S² | y 2 ≤ 1 - δ}`, `liftNorthPhasePoint`, and universal
   zero-equivalence `avgSphereField_invNorthStereo_eq_zero_iff`.
2. **Stationary (harmonic) states of the resonant averaged system
   (`\label{perNa1}`--`\label{r2}`)**:
   - Zero-inversion family for `P.c * P.r ≤ ‖Ae‖`
     with exact `harmonicZero_iff` characterization and polar-angle agreement;
   - Nonzero-inversion family for
     `‖Ae‖ < P.c * P.r`, proving `harmonicNonzeroMPlus = harmonicNonzeroMMinus = -Ae`,
     `‖Q_+‖ < 1 < ‖Q_-‖`, `‖Q_+‖ * ‖Q_-‖ = 1`, and `harmonicNonzero_iff`;
   - Nonexistence of harmonic equilibria at the North Pole / fully inverted state `I = 1`
     (Section 5.3) and full classification over `ℂ × ℂ`, `SpherePhasePoint`, and the non-resonant
     case.
3. **Single-frequency pumping, triple resonance, and source discrepancies**:
   `singleFreqEval`, `singleFreqPumping`, `tendsto_cesaro_singleFreqEval`,
   `tripleResonance_necessary`, and compiling counterexamples for the `\label{qpp}` missing
   `Ω_k ≠ -Ω` mode exclusion and the `\label{Vder2}`/`|j| ≤ pω` sign guard for `p < 0`.

## Main declarations

- **Products & stereographic inverse**: `vecDot`, `vecCross`, `popInversionStereo`,
  `neg_one_le_popInversionStereo`, `popInversionStereo_lt_one`, `abs_popInversionStereo_le_one`,
  `abs_popInversionStereo_lt_one`, `abs_popInversionStereo_sub_le`, `invNorthStereo`,
  `invNorthStereo_mem_sphere`, `invNorthStereoSphere`, `northStereoOfSphere_invNorthStereo`,
  `invNorthStereo_northStereoOfSphere`, `invNorthStereo_xyRot`,
  `lipschitzOn_northStereoOfSphere_of_le`, `lipschitz_invNorthStereo`,
  `liftNorthPhasePoint`, `avgSphereField_invNorthStereo_eq_zero_iff`.
- **Harmonic states**: `harmonicZeroTheta`, `harmonicZeroQPlus`, `harmonicZeroQMinus`,
  `harmonicZeroMPlus`, `harmonicZeroMMinus`, `harmonicZero_iff`, `harmonicZero_rot`,
  `harmonicNonzeroQPlus`, `harmonicNonzeroQMinus`, `harmonicNonzeroMPlus`, `harmonicNonzeroMMinus`,
  `harmonicNonzeroMPlus_eq_neg`, `harmonicNonzeroMMinus_eq_neg`, `harmonicNonzeroQPlus_ne_minus`,
  `harmonicNonzero_iff`, `harmonicNonzero_rot`, `avgSouthField_zero_ne_zero`,
  `avgSphereField_northPole_ne_zero`, `avgResField_eq_zero_iff`, `avgSphereField_eq_zero_iff`,
  `avgNonResF_eq_zero_iff`.
- **Single-frequency & errata**: `singleFreqEval`, `singleFreqPumping`,
  `tendsto_cesaro_singleFreqEval`, `tripleResonance_necessary`,
  `qpp_neg_freq_erratum_counterexample`, `current_neg_p_erratum_counterexample`.

## Source correspondence

- `\label{prod}`, `\label{ISi}`: `vecDot`, `vecCross`, `popInversionStereo`,
  `popInversionStereo_eq_populationInversion`.
- `\label{perNa1}`--`\label{S1}`, `\label{runif}`: `harmonicZeroTheta`, `harmonicZeroQPlus`,
  `harmonicZeroQMinus`, `harmonicZeroMPlus`, `harmonicZeroMMinus`, `harmonicZero_iff`,
  `harmonicZero_rot`.
- `\label{lS-2}`, `\label{runif}`: `harmonicNonzeroQPlus`,
  `harmonicNonzeroQMinus`, `harmonicNonzeroMPlus`, `harmonicNonzeroMMinus`,
  `harmonicNonzeroMPlus_eq_neg`, `harmonicNonzeroMMinus_eq_neg`, `harmonicNonzeroQPlus_ne_minus`,
  `harmonicNonzero_iff`, `harmonicNonzero_rot`.
- Section 5.3, `\label{r2}`: `avgSouthField_zero_ne_zero`, `avgSphereField_northPole_ne_zero`,
  `avgResField_eq_zero_iff`, `avgSphereField_eq_zero_iff`, `avgNonResF_eq_zero_iff`.
- `\label{trip}`: `singleFreqEval`, `singleFreqPumping`, `tendsto_cesaro_singleFreqEval`,
  `tripleResonance_necessary`.

## Formalization Notes

- In `\label{qpp}` of `arXiv:2603.17888v5` (line 528), frequencies only exclude `Ω_k ≠ Ω`;
  a mode `Ω_k = -Ω` contributes `conj A^e_k` to `2 ⟨A^e(t) e^{i Ω t}⟩` in `\label{Apav}`,
  witnessed by `qpp_neg_freq_erratum_counterexample`.
- In Appendix A (`\label{swp}`, line 2021), `|j(t)| ≤ ϰ = p * ω` requires `0 ≤ p`, whereas
  line 522 permits `p ∈ ℝ`; `current_neg_p_erratum_counterexample` witnesses `p = -1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

open HopfMap TauCeti.ComplexProjectiveSpace

/-! ### 1. Planar Complex Products and Population Inversion -/

section PlanarProducts

/-- Planar real inner product `z₁ · z₂ = Re (conj z₁ * z₂)`. -/
def vecDot (z₁ z₂ : ℂ) : ℝ := (starRingEnd ℂ z₁ * z₂).re

/-- Planar 2D vector cross product `z₁ ∧ z₂ = Im (conj z₁ * z₂)`. -/
def vecCross (z₁ z₂ : ℂ) : ℝ := (starRingEnd ℂ z₁ * z₂).im

lemma vecDot_def (z₁ z₂ : ℂ) : vecDot z₁ z₂ = (starRingEnd ℂ z₁ * z₂).re := rfl
lemma vecCross_def (z₁ z₂ : ℂ) : vecCross z₁ z₂ = (starRingEnd ℂ z₁ * z₂).im := rfl

@[simp, grind =] lemma vecDot_apply (z₁ z₂ : ℂ) :
    vecDot z₁ z₂ = z₁.re * z₂.re + z₁.im * z₂.im := by
  simp only [vecDot_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

@[simp, grind =] lemma vecCross_apply (z₁ z₂ : ℂ) :
    vecCross z₁ z₂ = z₁.re * z₂.im - z₁.im * z₂.re := by
  simp only [vecCross_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

lemma vecDot_symm (z₁ z₂ : ℂ) : vecDot z₁ z₂ = vecDot z₂ z₁ := by simp [mul_comm]
lemma vecDot_self (z : ℂ) : vecDot z z = ‖z‖ ^ 2 := by
  rw [vecDot_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
lemma vecCross_self (z : ℂ) : vecCross z z = 0 := by simp; ring
lemma vecCross_skew (z₁ z₂ : ℂ) : vecCross z₁ z₂ = -vecCross z₂ z₁ := by simp; ring
lemma vecDot_zero_left (z : ℂ) : vecDot 0 z = 0 := by simp
lemma vecDot_zero_right (z : ℂ) : vecDot z 0 = 0 := by simp
lemma vecCross_zero_left (z : ℂ) : vecCross 0 z = 0 := by simp
lemma vecCross_zero_right (z : ℂ) : vecCross z 0 = 0 := by simp

lemma vecDot_ofReal_mul_left (r : ℝ) (z₁ z₂ : ℂ) :
    vecDot ((r : ℂ) * z₁) z₂ = r * vecDot z₁ z₂ := by simp; ring
lemma vecDot_ofReal_mul_right (r : ℝ) (z₁ z₂ : ℂ) :
    vecDot z₁ ((r : ℂ) * z₂) = r * vecDot z₁ z₂ := by simp; ring
lemma vecCross_ofReal_mul_left (r : ℝ) (z₁ z₂ : ℂ) :
    vecCross ((r : ℂ) * z₁) z₂ = r * vecCross z₁ z₂ := by simp; ring
lemma vecCross_ofReal_mul_right (r : ℝ) (z₁ z₂ : ℂ) :
    vecCross z₁ ((r : ℂ) * z₂) = r * vecCross z₁ z₂ := by simp; ring

lemma vecDot_add_left (z₁ z₂ w : ℂ) :
    vecDot (z₁ + z₂) w = vecDot z₁ w + vecDot z₂ w := by simp; ring
lemma vecDot_add_right (z w₁ w₂ : ℂ) :
    vecDot z (w₁ + w₂) = vecDot z w₁ + vecDot z w₂ := by simp; ring
lemma vecCross_add_right (z w₁ w₂ : ℂ) :
    vecCross z (w₁ + w₂) = vecCross z w₁ + vecCross z w₂ := by simp; ring
lemma vecDot_sub_right (z w₁ w₂ : ℂ) :
    vecDot z (w₁ - w₂) = vecDot z w₁ - vecDot z w₂ := by simp; ring
lemma vecCross_sub_right (z w₁ w₂ : ℂ) :
    vecCross z (w₁ - w₂) = vecCross z w₁ - vecCross z w₂ := by simp; ring

theorem vecDot_sq_add_vecCross_sq (z₁ z₂ : ℂ) :
    vecDot z₁ z₂ ^ 2 + vecCross z₁ z₂ ^ 2 = ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq z₁, ← Complex.normSq_eq_norm_sq z₂,
    Complex.normSq_apply, Complex.normSq_apply, vecDot_apply, vecCross_apply]
  ring

theorem eq_ofReal_div_normSq_mul_of_vecCross_eq_zero {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0)
    (hcross : vecCross z₁ z₂ = 0) :
    z₂ = ((vecDot z₁ z₂ / ‖z₁‖ ^ 2 : ℝ) : ℂ) * z₁ := by
  have hn : ‖z₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz₁)
  have hsq : z₁.re ^ 2 + z₁.im ^ 2 = ‖z₁‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [vecCross_apply] at hcross
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      vecDot_apply]
    field_simp [hn]
    linear_combination -z₂.re * hsq - z₁.im * hcross
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      vecDot_apply]
    field_simp [hn]
    linear_combination -z₂.im * hsq + z₁.re * hcross

/-- Expression for `avgResG` using `vecDot`. -/
theorem avgResG_eq_vecDot (P : MBEParams) (Ae M Q : ℂ) :
    avgResG P Ae M Q =
      ((P.b₁ / 2 : ℝ) : ℂ) * ((M + Ae) * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) -
        2 * Q * (vecDot (M + Ae) Q : ℂ)) := by
  rw [avgResG_def, vecDot_apply]

/-- Stereographic population inversion formula `I = (|Q|² - 1) / (|Q|² + 1)`. -/
noncomputable def popInversionStereo (Q : ℂ) : ℝ := (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)

lemma popInversionStereo_def (Q : ℂ) :
    popInversionStereo Q = (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1) := rfl

theorem neg_one_le_popInversionStereo (Q : ℂ) : -1 ≤ popInversionStereo Q := by
  rw [popInversionStereo_def, le_div_iff₀ (by positivity)]; linarith [sq_nonneg ‖Q‖]

theorem popInversionStereo_lt_one (Q : ℂ) : popInversionStereo Q < 1 := by
  rw [popInversionStereo_def, div_lt_one (by positivity)]; linarith [sq_nonneg ‖Q‖]

theorem abs_popInversionStereo_le_one (Q : ℂ) : |popInversionStereo Q| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_popInversionStereo Q, (popInversionStereo_lt_one Q).le⟩

theorem abs_popInversionStereo_lt_one {Q : ℂ} (hQ : Q ≠ 0) : |popInversionStereo Q| < 1 := by
  rw [popInversionStereo_def, abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [sq_pos_of_pos (norm_pos_iff.2 hQ)]
  · rw [div_lt_one (by positivity)]; linarith [sq_nonneg ‖Q‖]

theorem popInversionStereo_eq_populationInversion {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 0 ≠ 0) :
    popInversionStereo (northStereo C) = populationInversion (C.1 0) (C.1 1) := by
  rw [popInversionStereo_def, (normSq_C_and_hopfZ_of_northStereo hC).2.2.2]

/-- Global `2`-Lipschitz bound for `popInversionStereo` (`Q ↦ (|Q|² - 1) / (|Q|² + 1)`). -/
theorem abs_popInversionStereo_sub_le (Q W : ℂ) :
    |popInversionStereo Q - popInversionStereo W| ≤ 2 * ‖Q - W‖ := by
  have hQ : 0 < ‖Q‖ ^ 2 + 1 := by positivity
  have hW : 0 < ‖W‖ ^ 2 + 1 := by positivity
  have hdiff : popInversionStereo Q - popInversionStereo W =
      2 * (‖Q‖ - ‖W‖) * ((‖Q‖ + ‖W‖) / ((‖Q‖ ^ 2 + 1) * (‖W‖ ^ 2 + 1))) := by
    rw [popInversionStereo_def, popInversionStereo_def]
    field_simp [hQ.ne', hW.ne']; ring
  have hnorm : |‖Q‖ - ‖W‖| ≤ ‖Q - W‖ := abs_norm_sub_norm_le Q W
  have hfrac : (‖Q‖ + ‖W‖) / ((‖Q‖ ^ 2 + 1) * (‖W‖ ^ 2 + 1)) ≤ 1 := by
    rw [div_le_one (mul_pos hQ hW)]
    nlinarith [sq_nonneg (‖Q‖ - 1 / 2), sq_nonneg (‖W‖ - 1 / 2), sq_nonneg ‖Q‖, sq_nonneg ‖W‖]
  have hfrac_nn : 0 ≤ (‖Q‖ + ‖W‖) / ((‖Q‖ ^ 2 + 1) * (‖W‖ ^ 2 + 1)) := by positivity
  rw [hdiff, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hfrac_nn]
  calc 2 * |‖Q‖ - ‖W‖| * ((‖Q‖ + ‖W‖) / ((‖Q‖ ^ 2 + 1) * (‖W‖ ^ 2 + 1)))
      ≤ (2 * ‖Q - W‖) * 1 := mul_le_mul (by linarith) hfrac hfrac_nn (by positivity)
    _ = 2 * ‖Q - W‖ := mul_one _

end PlanarProducts

/-! ### 2. Inverse Stereographic Map, `PhasePoint` Lift, and Sphere Equilibrium Bridge -/

section StereographicInverse

private lemma sphere_sq_sum_eq {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  have hsq : ‖y‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hy, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq

/-- Inverse North Pole stereographic projection `ℂ → ℝ³` landing in `S² \ {northPole3}`. -/
noncomputable def invNorthStereo (Q : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * Q.re / (‖Q‖ ^ 2 + 1), 2 * Q.im / (‖Q‖ ^ 2 + 1),
    (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)]

lemma invNorthStereo_def (Q : ℂ) : invNorthStereo Q =
    WithLp.toLp 2 ![2 * Q.re / (‖Q‖ ^ 2 + 1), 2 * Q.im / (‖Q‖ ^ 2 + 1),
      (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)] := rfl

@[simp, grind =] lemma invNorthStereo_apply_zero (Q : ℂ) :
    invNorthStereo Q 0 = 2 * Q.re / (‖Q‖ ^ 2 + 1) := rfl
@[simp, grind =] lemma invNorthStereo_apply_one (Q : ℂ) :
    invNorthStereo Q 1 = 2 * Q.im / (‖Q‖ ^ 2 + 1) := rfl
@[simp, grind =] lemma invNorthStereo_apply_two (Q : ℂ) :
    invNorthStereo Q 2 = (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1) := rfl

lemma invNorthStereo_two_eq_popInversionStereo (Q : ℂ) :
    invNorthStereo Q 2 = popInversionStereo Q := rfl

theorem invNorthStereo_mem_sphere (Q : ℂ) :
    invNorthStereo Q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hden : ‖Q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hQ : Q.re ^ 2 + Q.im ^ 2 = ‖Q‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hsq : ‖invNorthStereo Q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, invNorthStereo_apply_zero,
      invNorthStereo_apply_one, invNorthStereo_apply_two]
    field_simp [hden]
    linear_combination 4 * hQ
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (invNorthStereo Q)]

/-- Sphere-valued inverse North Pole stereographic projection `ℂ → S²`. -/
noncomputable def invNorthStereoSphere (Q : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨invNorthStereo Q, invNorthStereo_mem_sphere Q⟩

@[simp, grind =] lemma coe_invNorthStereoSphere (Q : ℂ) :
    (invNorthStereoSphere Q : EuclideanSpace ℝ (Fin 3)) = invNorthStereo Q := rfl

theorem invNorthStereo_two_lt_one (Q : ℂ) : invNorthStereo Q 2 < 1 := by
  rw [invNorthStereo_apply_two, div_lt_one (by positivity)]; linarith

theorem invNorthStereo_two_ne_one (Q : ℂ) : invNorthStereo Q 2 ≠ 1 :=
  (invNorthStereo_two_lt_one Q).ne

@[simp, grind =] theorem northStereoOfSphere_invNorthStereo (Q : ℂ) :
    northStereoOfSphere (invNorthStereo Q) = Q := by
  have hden : ‖Q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hQ : Q = (Q.re : ℂ) + Complex.I * (Q.im : ℂ) := by
    rw [mul_comm Complex.I]; exact (Complex.re_add_im Q).symm
  rw [northStereoOfSphere_def, invNorthStereo_apply_zero, invNorthStereo_apply_one,
    invNorthStereo_apply_two]
  push_cast
  have hc : ((‖Q‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hden
  calc
    (2 * (Q.re : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1) +
        Complex.I * (2 * (Q.im : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1))) /
      ((1 : ℂ) - ((‖Q‖ : ℂ) ^ 2 - 1) / ((‖Q‖ : ℂ) ^ 2 + 1))
      = (Q.re : ℂ) + Complex.I * (Q.im : ℂ) := by field_simp [hc]; ring
    _ = Q := by rw [← hQ]

theorem invNorthStereo_northStereoOfSphere {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    invNorthStereo (northStereoOfSphere y) = y := by
  set Q := northStereoOfSphere y
  have hQ_sq : ‖Q‖ ^ 2 = (1 + y 2) / (1 - y 2) := normSq_northStereoOfSphere hy hy2
  have hc : (y 0 : ℂ) + Complex.I * (y 1 : ℂ) = 2 * Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) :=
    complex_horiz_eq_northStereo_div hy hy2
  have h0 : y 0 = 2 * Q.re / (‖Q‖ ^ 2 + 1) := by
    have hre := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.div_ofReal_re] at hre
    norm_num at hre; linarith
  have h1 : y 1 = 2 * Q.im / (‖Q‖ ^ 2 + 1) := by
    have him := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.div_ofReal_im] at him
    norm_num at him; linarith
  have h2 : y 2 = (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1) := two_eq_normSq_northStereo_sub_one_div hy hy2
  ext i; fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

theorem invNorthStereo_xyRot (ω t : ℝ) (Q : ℂ) :
    invNorthStereo (rotComplex ω t Q) = xyRot ω t (invNorthStereo Q) := by
  have hexp : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      (Real.cos (ω * t) : ℂ) + Complex.I * (Real.sin (ω * t) : ℂ) := by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hre : (rotComplex ω t Q).re = Real.cos (ω * t) * Q.re - Real.sin (ω * t) * Q.im := by
    rw [rotComplex_def, hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (rotComplex ω t Q).im = Real.sin (ω * t) * Q.re + Real.cos (ω * t) * Q.im := by
    rw [rotComplex_def, hexp]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  ext i; fin_cases i <;> dsimp <;> rw [norm_rotComplex]
  · rw [hre]; ring
  · rw [him]; ring

/-- Global `14`-Lipschitz bound for `invNorthStereo : ℂ → EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitz_invNorthStereo : LipschitzWith 14 invNorthStereo := by
  refine LipschitzWith.of_dist_le_mul fun Q W ↦ ?_
  have hdiv := norm_div_normSq_add_one_sub_le Q W
  have h2 : |invNorthStereo Q 2 - invNorthStereo W 2| ≤ 2 * dist Q W := by
    simpa only [invNorthStereo_apply_two, ← popInversionStereo_def, dist_eq_norm] using
      abs_popInversionStereo_sub_le Q W
  have h01_re : |Q.re / (‖Q‖ ^ 2 + 1) - W.re / (‖W‖ ^ 2 + 1)| ≤ 3 * dist Q W := by
    have hre := (Complex.abs_re_le_norm _).trans hdiv
    simpa only [Complex.sub_re, Complex.div_ofReal_re, dist_eq_norm] using hre
  have h01_im : |Q.im / (‖Q‖ ^ 2 + 1) - W.im / (‖W‖ ^ 2 + 1)| ≤ 3 * dist Q W := by
    have him := (Complex.abs_im_le_norm _).trans hdiv
    simpa only [Complex.sub_im, Complex.div_ofReal_im, dist_eq_norm] using him
  have h0 : |invNorthStereo Q 0 - invNorthStereo W 0| ≤ 6 * dist Q W := by
    rw [invNorthStereo_apply_zero, invNorthStereo_apply_zero,
      show 2 * Q.re / (‖Q‖ ^ 2 + 1) - 2 * W.re / (‖W‖ ^ 2 + 1) =
        2 * (Q.re / (‖Q‖ ^ 2 + 1) - W.re / (‖W‖ ^ 2 + 1)) by ring,
      abs_mul, abs_of_pos two_pos]
    linarith
  have h1 : |invNorthStereo Q 1 - invNorthStereo W 1| ≤ 6 * dist Q W := by
    rw [invNorthStereo_apply_one, invNorthStereo_apply_one,
      show 2 * Q.im / (‖Q‖ ^ 2 + 1) - 2 * W.im / (‖W‖ ^ 2 + 1) =
        2 * (Q.im / (‖Q‖ ^ 2 + 1) - W.im / (‖W‖ ^ 2 + 1)) by ring,
      abs_mul, abs_of_pos two_pos]
    linarith
  have hsq : ‖invNorthStereo Q - invNorthStereo W‖ ^ 2 ≤ (14 * dist Q W) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    have d0 : (invNorthStereo Q 0 - invNorthStereo W 0) ^ 2 ≤ (6 * dist Q W) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg (by norm_num) dist_nonneg)])
    have d1 : (invNorthStereo Q 1 - invNorthStereo W 1) ^ 2 ≤ (6 * dist Q W) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg (by norm_num) dist_nonneg)])
    have d2 : (invNorthStereo Q 2 - invNorthStereo W 2) ^ 2 ≤ (2 * dist Q W) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg two_pos.le dist_nonneg)])
    linarith [d0, d1, d2, sq_nonneg (dist Q W)]
  rw [dist_eq_norm]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Lipschitz bound for `northStereoOfSphere` on spherical caps `{y ∈ S² | y 2 ≤ 1 - δ}`. -/
theorem lipschitzOn_northStereoOfSphere_of_le {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith ⟨2 / δ + 1 / δ ^ 2, by positivity⟩ northStereoOfSphere
      {y : EuclideanSpace ℝ (Fin 3) |
        y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ y 2 ≤ 1 - δ} := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hy_den : ‖((1 : ℂ) - (y 2 : ℂ))‖ ≥ δ := by
    rw [show (1 : ℂ) - (y 2 : ℂ) = ((1 - y 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hy.2])]
    linarith [hy.2]
  have hz_den : ‖((1 : ℂ) - (z 2 : ℂ))‖ ≥ δ := by
    rw [show (1 : ℂ) - (z 2 : ℂ) = ((1 - z 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hz.2])]
    linarith [hz.2]
  have hy0 : ((1 : ℂ) - (y 2 : ℂ)) ≠ 0 := norm_ne_zero_iff.1 (hδ.trans_le hy_den).ne'
  have hz0 : ((1 : ℂ) - (z 2 : ℂ)) ≠ 0 := norm_ne_zero_iff.1 (hδ.trans_le hz_den).ne'
  let wy : ℂ := (y 0 : ℂ) + Complex.I * (y 1 : ℂ)
  let wz : ℂ := (z 0 : ℂ) + Complex.I * (z 1 : ℂ)
  have hwyz : ‖wy - wz‖ ≤ 2 * dist y z := by
    have hd0 : |y 0 - z 0| ≤ dist y z := by
      rw [dist_eq_norm]; exact PiLp.norm_apply_le (y - z) 0
    have hd1 : |y 1 - z 1| ≤ dist y z := by
      rw [dist_eq_norm]; exact PiLp.norm_apply_le (y - z) 1
    rw [show wy - wz = ((y 0 - z 0 : ℝ) : ℂ) + Complex.I * ((y 1 - z 1 : ℝ) : ℂ) by
      dsimp [wy, wz]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  have hwz_norm : ‖wz‖ ≤ 1 := by
    have hwz_re : wz.re = z 0 := by simp [wz]
    have hwz_im : wz.im = z 1 := by simp [wz]
    have hsq : ‖wz‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwz_re, hwz_im, ← sq, ← sq]
      nlinarith [sphere_sq_sum_eq hz.1, sq_nonneg (z 2)]
    nlinarith [norm_nonneg wz]
  have hyz2 : |y 2 - z 2| ≤ dist y z := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (y - z) 2
  have hdiff : northStereoOfSphere y - northStereoOfSphere z =
      (wy - wz) / ((1 : ℂ) - (y 2 : ℂ)) +
        wz * ((y 2 : ℂ) - (z 2 : ℂ)) / (((1 : ℂ) - (y 2 : ℂ)) * ((1 : ℂ) - (z 2 : ℂ))) := by
    rw [northStereoOfSphere_def, northStereoOfSphere_def]
    change wy / ((1 : ℂ) - (y 2 : ℂ)) - wz / ((1 : ℂ) - (z 2 : ℂ)) = _
    field_simp [hy0, hz0]; ring
  have ht1 : ‖(wy - wz) / ((1 : ℂ) - (y 2 : ℂ))‖ ≤ (2 / δ) * dist y z := by
    rw [norm_div, div_eq_mul_inv]
    exact (mul_le_mul hwyz (inv_anti₀ hδ hy_den) (by positivity) (by positivity)).trans_eq
      (by ring)
  have ht2 : ‖wz * ((y 2 : ℂ) - (z 2 : ℂ)) / (((1 : ℂ) - (y 2 : ℂ)) * ((1 : ℂ) - (z 2 : ℂ)))‖ ≤
      (1 / δ ^ 2) * dist y z := by
    rw [norm_div, norm_mul, norm_mul,
      show (y 2 : ℂ) - (z 2 : ℂ) = ((y 2 - z 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖wz‖ * |y 2 - z 2| ≤ dist y z := by
      simpa only [one_mul] using mul_le_mul hwz_norm hyz2 (abs_nonneg _) zero_le_one
    have hden_le : δ ^ 2 ≤ ‖(1 : ℂ) - (y 2 : ℂ)‖ * ‖(1 : ℂ) - (z 2 : ℂ)‖ := by
      simpa only [sq] using mul_le_mul hy_den hz_den hδ.le (by positivity)
    rw [div_eq_mul_inv]
    exact (mul_le_mul hnum (inv_anti₀ (sq_pos_of_pos hδ) hden_le) (by positivity)
      dist_nonneg).trans_eq (by ring)
  rw [dist_eq_norm, hdiff]
  change ‖(wy - wz) / ((1 : ℂ) - (y 2 : ℂ)) +
    wz * ((y 2 : ℂ) - (z 2 : ℂ)) / (((1 : ℂ) - (y 2 : ℂ)) * ((1 : ℂ) - (z 2 : ℂ)))‖ ≤
    (2 / δ + 1 / δ ^ 2) * dist y z
  exact (norm_add_le _ _).trans (by linarith)

/-- Canonical `PhasePoint = ℝ² × S³` lift of `(M, Q) ∈ ℂ × ℂ` avoiding `[e₁]`. -/
noncomputable def liftNorthPhasePoint (P : MBEParams) (M Q : ℂ) : PhasePoint :=
  let r : ℝ := (Real.sqrt (‖Q‖ ^ 2 + 1))⁻¹
  PhasePoint.ofCoords M.re (P.Ω * M.im) (r : ℂ) ((r : ℂ) * Q) (by
    have hpos : 0 < ‖Q‖ ^ 2 + 1 := by positivity
    have hr_sq : ‖(r : ℂ)‖ ^ 2 = (‖Q‖ ^ 2 + 1)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hpos.le]
    rw [norm_mul, mul_pow, hr_sq]
    field_simp [hpos.ne']; ring)

lemma liftNorthPhasePoint_A (P : MBEParams) (M Q : ℂ) :
    (liftNorthPhasePoint P M Q).A = M.re := by simp [liftNorthPhasePoint]
lemma liftNorthPhasePoint_B (P : MBEParams) (M Q : ℂ) :
    (liftNorthPhasePoint P M Q).B = P.Ω * M.im := by simp [liftNorthPhasePoint]
lemma liftNorthPhasePoint_C₁ (P : MBEParams) (M Q : ℂ) :
    (liftNorthPhasePoint P M Q).C₁ = (((Real.sqrt (‖Q‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) := by
  simp [liftNorthPhasePoint]
lemma liftNorthPhasePoint_C₂ (P : MBEParams) (M Q : ℂ) :
    (liftNorthPhasePoint P M Q).C₂ = (((Real.sqrt (‖Q‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) * Q := by
  simp [liftNorthPhasePoint]

theorem liftNorthPhasePoint_C₁_ne_zero (P : MBEParams) (M Q : ℂ) :
    (liftNorthPhasePoint P M Q).C₁ ≠ 0 := by
  rw [liftNorthPhasePoint_C₁]
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')

theorem northStereo_liftNorthPhasePoint (P : MBEParams) (M Q : ℂ) :
    northStereo (liftNorthPhasePoint P M Q).2.2 = Q := by
  rw [northStereo_eq_div]
  change (liftNorthPhasePoint P M Q).C₂ / (liftNorthPhasePoint P M Q).C₁ = Q
  rw [liftNorthPhasePoint_C₂, liftNorthPhasePoint_C₁]
  have hne : (((Real.sqrt (‖Q‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  rw [mul_div_cancel_left₀ _ hne]

theorem reducedToSphere_piReduce_liftNorthPhasePoint (P : MBEParams) (M Q : ℂ) :
    reducedToSphere P (piReduce (liftNorthPhasePoint P M Q)) = (M, invNorthStereoSphere Q) := by
  rw [reducedToSphere_piReduce, liftNorthPhasePoint_A, liftNorthPhasePoint_B]
  have hM : maxwellComplex P M.re (P.Ω * M.im) = M := by
    rw [maxwellComplex_def, mul_div_cancel_left₀ _ P.hΩ.ne', mul_comm Complex.I]
    exact Complex.re_add_im M
  refine Prod.ext hM (Subtype.ext ?_)
  have h1 : (liftNorthPhasePoint P M Q).2.2.1 0 = (liftNorthPhasePoint P M Q).C₁ := rfl
  have h2 : (liftNorthPhasePoint P M Q).2.2.1 1 = (liftNorthPhasePoint P M Q).C₂ := rfl
  have hc₁ : (liftNorthPhasePoint P M Q).C₁ ≠ 0 := liftNorthPhasePoint_C₁_ne_zero P M Q
  have hN := northStereo_eq_northStereoOfSphere (C := (liftNorthPhasePoint P M Q).2.2) hc₁
  rw [northStereo_liftNorthPhasePoint] at hN
  have hy2 : (hopfSphereMap (liftNorthPhasePoint P M Q).2.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
    change hopfVec (liftNorthPhasePoint P M Q).2.2.1 2 ≠ 1
    rw [HopfMap.hopfVec_apply_two, h1, h2]
    have hsq := (liftNorthPhasePoint P M Q).normSq_C_eq_one
    have hpos : 0 < ‖(liftNorthPhasePoint P M Q).C₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hc₁)
    linarith
  have hinv :=
    invNorthStereo_northStereoOfSphere (hopfSphereMap (liftNorthPhasePoint P M Q).2.2).2 hy2
  conv_rhs => rw [coe_invNorthStereoSphere, hN]
  exact hinv.symm

/-- Exact equivalence between stationary points of `avgSphereField` off the North Pole and
stationary points of `avgResField` on `ℂ × ℂ` (unconditional in `P, Ae, M, Q`). -/
theorem avgSphereField_invNorthStereo_eq_zero_iff (P : MBEParams) (Ae M Q : ℂ) :
    avgSphereField P Ae (M, invNorthStereo Q) = 0 ↔ avgResField P Ae (M, Q) = 0 := by
  have hD : ‖Q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hDc : ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  have hfst : (avgSphereField P Ae (M, invNorthStereo Q)).1 = (avgResField P Ae (M, Q)).1 := by
    rw [avgSphereField_def, avgResField_fst, avgResF_def, invNorthStereo_apply_zero,
      invNorthStereo_apply_one]
    have hQ : (Q.re : ℂ) + Complex.I * (Q.im : ℂ) = Q := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im Q
    push_cast
    have hc : ((‖Q‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hD
    have hnum : (2 * (Q.re : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1) +
        Complex.I * (2 * (Q.im : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1))) =
        2 * Q / ((‖Q‖ : ℂ) ^ 2 + 1) := by
      rw [show (2 * (Q.re : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1) +
            Complex.I * (2 * (Q.im : ℂ) / ((‖Q‖ : ℂ) ^ 2 + 1))) =
          2 * ((Q.re : ℂ) + Complex.I * (Q.im : ℂ)) / ((‖Q‖ : ℂ) ^ 2 + 1) by ring, hQ]
    rw [hnum]
    field_simp [hc]; ring
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero,
    hfst, avgResField_snd]
  refine and_congr_right fun _ ↦ ?_
  let W := M + Ae
  have hsnd_iff : (avgSphereField P Ae (M, invNorthStereo Q)).2 = 0 ↔
      W * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) = 0 ∧ vecDot W Q = 0 := by
    have hvec (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) = 0 ↔
        a = 0 ∧ b = 0 ∧ c = 0 := by
      refine ⟨fun h ↦ ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h,
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h,
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h⟩,
        fun ⟨ha, hb, hc⟩ ↦ PiLp.ext fun i ↦ ?_⟩
      fin_cases i <;> simp [ha, hb, hc]
    rw [avgSphereField_def]; dsimp only
    rw [hvec, invNorthStereo_apply_zero, invNorthStereo_apply_one, invNorthStereo_apply_two]
    constructor
    · rintro ⟨h0, h1, h2⟩
      rw [mul_assoc] at h0 h1
      have hre : (M.re + Ae.re) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) = 0 :=
        (mul_eq_zero.1 h0).resolve_left P.b₁_pos.ne'
      have him : (M.im + Ae.im) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) = 0 :=
        (mul_eq_zero.1 h1).resolve_left P.b₁_pos.ne'
      have hre' : (M.re + Ae.re) * (‖Q‖ ^ 2 - 1) = 0 := by
        rw [mul_div_assoc', div_eq_zero_iff] at hre; exact hre.resolve_right hD
      have him' : (M.im + Ae.im) * (‖Q‖ ^ 2 - 1) = 0 := by
        rw [mul_div_assoc', div_eq_zero_iff] at him; exact him.resolve_right hD
      have hd : (M.re + Ae.re) * (2 * Q.re / (‖Q‖ ^ 2 + 1)) +
          (M.im + Ae.im) * (2 * Q.im / (‖Q‖ ^ 2 + 1)) = 0 :=
        (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 P.b₁_pos.ne')
      have hd' : ((M.re + Ae.re) * Q.re + (M.im + Ae.im) * Q.im) * (2 / (‖Q‖ ^ 2 + 1)) = 0 := by
        linear_combination hd
      refine ⟨Complex.ext ?_ ?_, ?_⟩
      · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.zero_re, W, Complex.add_re] using hre'
      · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          Complex.zero_im, W, Complex.add_im] using him'
      · simpa [vecDot_apply, W, Complex.add_re, Complex.add_im] using
          (mul_eq_zero.1 hd').resolve_right (by positivity)
    · rintro ⟨hW, hdot⟩
      have hWre := congrArg Complex.re hW
      have hWim := congrArg Complex.im hW
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zero_add, Complex.zero_re, Complex.zero_im] at hWre hWim
      have hWre' : (M.re + Ae.re) * (‖Q‖ ^ 2 - 1) = 0 := hWre
      have hWim' : (M.im + Ae.im) * (‖Q‖ ^ 2 - 1) = 0 := hWim
      refine ⟨?_, ?_, ?_⟩
      · rw [show P.b₁ * (M.re + Ae.re) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) =
          P.b₁ * ((M.re + Ae.re) * (‖Q‖ ^ 2 - 1)) / (‖Q‖ ^ 2 + 1) by ring,
          hWre', mul_zero, zero_div]
      · rw [show P.b₁ * (M.im + Ae.im) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) =
          P.b₁ * ((M.im + Ae.im) * (‖Q‖ ^ 2 - 1)) / (‖Q‖ ^ 2 + 1) by ring,
          hWim', mul_zero, zero_div]
      · simp only [vecDot_apply, W, Complex.add_re, Complex.add_im] at hdot
        rw [show (M.re + Ae.re) * (2 * Q.re / (‖Q‖ ^ 2 + 1)) +
          (M.im + Ae.im) * (2 * Q.im / (‖Q‖ ^ 2 + 1)) =
          ((M.re + Ae.re) * Q.re + (M.im + Ae.im) * Q.im) * (2 / (‖Q‖ ^ 2 + 1)) by ring, hdot]
        ring
  rw [hsnd_iff, avgResG_eq_vecDot]
  have hb2 : ((P.b₁ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos P.b₁_pos).ne'
  constructor
  · rintro ⟨hW, hdot⟩; rw [hW, hdot]; simp
  · intro hg
    have h0 : W * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * Q * (vecDot W Q : ℂ) = 0 :=
      (mul_eq_zero.1 hg).resolve_left hb2
    have hdot0 : vecDot (W * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * Q * (vecDot W Q : ℂ)) Q = 0 := by
      rw [h0, vecDot_zero_left]
    have hQsq : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hsimp : vecDot (W * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * Q * (vecDot W Q : ℂ)) Q =
        -(‖Q‖ ^ 2 + 1) * vecDot W Q := by
      rw [hQsq]
      simp only [vecDot_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hsimp, mul_eq_zero, neg_eq_zero] at hdot0
    have hdot_eq : vecDot W Q = 0 := hdot0.resolve_left hD
    rw [hdot_eq, Complex.ofReal_zero, mul_zero, sub_zero] at h0
    exact ⟨h0, hdot_eq⟩

end StereographicInverse

/-! ### 3. Harmonic States: Zero and Nonzero Population Inversion -/

section HarmonicStates

private lemma conj_mul_div_norm {z : ℂ} (hz : z ≠ 0) :
    starRingEnd ℂ z * (z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [mul_div_assoc', Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hn]

private lemma cexp_I_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_neg_I_eq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Helper reducing `avgResF P M Q = 0` to `M = (2cr / (|Q|² + 1)) Q` when `P.Ω = P.ω`,
`P.p ≠ 0`. -/
theorem avgResF_eq_zero_iff_of_res {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0) (M Q : ℂ) :
    avgResF P M Q = 0 ↔ M = (((2 * P.c * P.r) / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ) * Q := by
  have hγ : P.γ₁ ≠ 0 := by rw [MBEParams.γ₁_def]; exact div_ne_zero P.hγ.ne' hp
  have hγc : (P.γ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
  have hc : ((P.γ₁ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hγ two_ne_zero)
  have hr : (P.vka₁ / 2) / (P.γ₁ / 2) = 2 * P.c * P.r := by
    rw [MBEParams.vka₁_def, MBEParams.γ₁_def, MBEParams.r_def, ← hres]
    field_simp [P.hΩ.ne', P.hγ.ne', hp]
  have hQ : ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [avgResF_def, neg_mul, neg_add_eq_zero]
  constructor
  · intro h
    calc M = ((P.γ₁ / 2 : ℝ) : ℂ)⁻¹ * (((P.γ₁ / 2 : ℝ) : ℂ) * M) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = ((P.γ₁ / 2 : ℝ) : ℂ)⁻¹ * (((P.vka₁ / 2 : ℝ) : ℂ) * (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ))) := by
          rw [← h]
      _ = (((2 * P.c * P.r) / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ) * Q := by
          rw [← hr]; push_cast; field_simp [hc, hQ, hγc]
  · intro hM
    rw [hM, ← hr]; push_cast; field_simp [hc, hQ, hγc]

/-- Secular equation `\label{sec}` derived from `avgResField P Ae (M, Q) = 0` (`P.Ω = P.ω`,
`P.p ≠ 0`). -/
theorem secular_eq_of_avgResField_eq_zero {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0)
    {Ae M Q : ℂ} (hzero : avgResField P Ae (M, Q) = 0) :
    M = (((2 * P.c * P.r) / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ) * Q ∧
      Ae * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - (((2 * P.c * P.r : ℝ)) : ℂ) * Q -
        2 * Q * (vecDot Ae Q : ℂ) = 0 ∧
      vecCross Ae Q * (‖Q‖ ^ 2 - 1) = 0 := by
  have hf : avgResF P M Q = 0 := congrArg Prod.fst hzero
  have hg : avgResG P Ae M Q = 0 := congrArg Prod.snd hzero
  have hM := (avgResF_eq_zero_iff_of_res hres hp M Q).1 hf
  have hD : ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hb2 : ((P.b₁ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos P.b₁_pos).ne'
  rw [avgResG_eq_vecDot] at hg
  have hg0 : (M + Ae) * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * Q * (vecDot (M + Ae) Q : ℂ) = 0 :=
    (mul_eq_zero.1 hg).resolve_left hb2
  have hsec : Ae * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - (((2 * P.c * P.r : ℝ)) : ℂ) * Q -
      2 * Q * (vecDot Ae Q : ℂ) = 0 := by
    rw [← hg0, hM, vecDot_add_left, vecDot_ofReal_mul_left, vecDot_self]
    push_cast at hD ⊢; field_simp [hD]; ring
  have hcross : vecCross Q (Ae * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) - (((2 * P.c * P.r : ℝ)) : ℂ) * Q -
      2 * Q * (vecDot Ae Q : ℂ)) = 0 := by rw [hsec, vecCross_zero_right]
  have hre_mul : (Ae * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ)).re = Ae.re * (‖Q‖ ^ 2 - 1) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him_mul : (Ae * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ)).im = Ae.im * (‖Q‖ ^ 2 - 1) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [vecCross_sub_right, vecCross_sub_right, vecCross_ofReal_mul_right, vecCross_self,
    mul_zero, sub_zero, show 2 * Q * (vecDot Ae Q : ℂ) = ((2 * vecDot Ae Q : ℝ) : ℂ) * Q by
      push_cast; ring,
    vecCross_ofReal_mul_right, vecCross_self, mul_zero, sub_zero, vecCross_apply,
    hre_mul, him_mul] at hcross
  refine ⟨hM, hsec, ?_⟩
  rw [vecCross_apply]
  linear_combination -hcross

/-- Equilibrium angle `θ = arccos (-c * r / ‖Ae‖)` for zero-inversion harmonic states. -/
noncomputable def harmonicZeroTheta (P : MBEParams) (Ae : ℂ) : ℝ :=
  Real.arccos (-(P.c * P.r) / ‖Ae‖)

/-- First zero-inversion harmonic Bloch coordinate `Q_+`. -/
noncomputable def harmonicZeroQPlus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (Ae / (‖Ae‖ : ℂ)) * Complex.exp (Complex.I * (harmonicZeroTheta P Ae : ℂ))

/-- Second zero-inversion harmonic Bloch coordinate `Q_-`. -/
noncomputable def harmonicZeroQMinus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (Ae / (‖Ae‖ : ℂ)) * Complex.exp (-Complex.I * (harmonicZeroTheta P Ae : ℂ))

/-- First zero-inversion harmonic Maxwell amplitude `M_+ = c * r * Q_+`. -/
noncomputable def harmonicZeroMPlus (P : MBEParams) (Ae : ℂ) : ℂ :=
  ((P.c * P.r : ℝ) : ℂ) * harmonicZeroQPlus P Ae

/-- Second zero-inversion harmonic Maxwell amplitude `M_- = c * r * Q_-`. -/
noncomputable def harmonicZeroMMinus (P : MBEParams) (Ae : ℂ) : ℂ :=
  ((P.c * P.r : ℝ) : ℂ) * harmonicZeroQMinus P Ae

lemma harmonicZeroTheta_def (P : MBEParams) (Ae : ℂ) :
    harmonicZeroTheta P Ae = Real.arccos (-(P.c * P.r) / ‖Ae‖) := rfl
lemma harmonicZeroQPlus_def (P : MBEParams) (Ae : ℂ) : harmonicZeroQPlus P Ae =
    (Ae / (‖Ae‖ : ℂ)) * Complex.exp (Complex.I * (harmonicZeroTheta P Ae : ℂ)) := rfl
lemma harmonicZeroQMinus_def (P : MBEParams) (Ae : ℂ) : harmonicZeroQMinus P Ae =
    (Ae / (‖Ae‖ : ℂ)) * Complex.exp (-Complex.I * (harmonicZeroTheta P Ae : ℂ)) := rfl
lemma harmonicZeroMPlus_def (P : MBEParams) (Ae : ℂ) :
    harmonicZeroMPlus P Ae = ((P.c * P.r : ℝ) : ℂ) * harmonicZeroQPlus P Ae := rfl
lemma harmonicZeroMMinus_def (P : MBEParams) (Ae : ℂ) :
    harmonicZeroMMinus P Ae = ((P.c * P.r : ℝ) : ℂ) * harmonicZeroQMinus P Ae := rfl

lemma harmonicZeroQ_polar_eq {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0) {φ : ℝ}
    (hpol : Ae = Complex.exp (Complex.I * (φ : ℂ)) * (‖Ae‖ : ℂ)) :
    harmonicZeroQPlus P Ae = Complex.exp (Complex.I * ((φ + harmonicZeroTheta P Ae : ℝ) : ℂ)) ∧
      harmonicZeroQMinus P Ae =
        Complex.exp (Complex.I * ((φ - harmonicZeroTheta P Ae : ℝ) : ℂ)) := by
  have hAe_n : (‖Ae‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hAe)
  have hdiv : Ae / (‖Ae‖ : ℂ) = Complex.exp (Complex.I * (φ : ℂ)) := by
    conv_lhs => arg 1; rw [hpol]
    rw [mul_div_cancel_right₀ _ hAe_n]
  rw [harmonicZeroQPlus_def, harmonicZeroQMinus_def, hdiv, ← Complex.exp_add, ← Complex.exp_add]
  refine ⟨congrArg Complex.exp (by push_cast; ring), congrArg Complex.exp (by push_cast; ring)⟩

/-- Remark `\label{runif}`: `U(1)` rotation equivariance of zero-inversion harmonic states. -/
theorem harmonicZero_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    harmonicZeroTheta P (u * Ae) = harmonicZeroTheta P Ae ∧
      harmonicZeroQPlus P (u * Ae) = u * harmonicZeroQPlus P Ae ∧
      harmonicZeroQMinus P (u * Ae) = u * harmonicZeroQMinus P Ae ∧
      harmonicZeroMPlus P (u * Ae) = u * harmonicZeroMPlus P Ae ∧
      harmonicZeroMMinus P (u * Ae) = u * harmonicZeroMMinus P Ae := by
  intro u
  have hnu : ‖u‖ = 1 := by
    dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖u * Ae‖ = ‖Ae‖ := by rw [norm_mul, hnu, one_mul]
  have hθ : harmonicZeroTheta P (u * Ae) = harmonicZeroTheta P Ae := by
    rw [harmonicZeroTheta_def, harmonicZeroTheta_def, hnorm]
  refine ⟨hθ, ?_, ?_, ?_, ?_⟩
  · rw [harmonicZeroQPlus_def, harmonicZeroQPlus_def, hnorm, hθ]; ring
  · rw [harmonicZeroQMinus_def, harmonicZeroQMinus_def, hnorm, hθ]; ring
  · rw [harmonicZeroMPlus_def, harmonicZeroMPlus_def, harmonicZeroQPlus_def,
      harmonicZeroQPlus_def, hnorm, hθ]; ring
  · rw [harmonicZeroMMinus_def, harmonicZeroMMinus_def, harmonicZeroQMinus_def,
      harmonicZeroQMinus_def, hnorm, hθ]; ring

@[simp, grind =] lemma norm_harmonicZeroQPlus (P : MBEParams) {Ae : ℂ} (hAe : Ae ≠ 0) :
    ‖harmonicZeroQPlus P Ae‖ = 1 := by
  rw [harmonicZeroQPlus_def, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hAe), one_mul,
    show Complex.I * (harmonicZeroTheta P Ae : ℂ) =
      (harmonicZeroTheta P Ae : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp, grind =] lemma norm_harmonicZeroQMinus (P : MBEParams) {Ae : ℂ} (hAe : Ae ≠ 0) :
    ‖harmonicZeroQMinus P Ae‖ = 1 := by
  rw [harmonicZeroQMinus_def, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hAe), one_mul,
    show -Complex.I * (harmonicZeroTheta P Ae : ℂ) =
      ((-(harmonicZeroTheta P Ae) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma vecCross_harmonicZeroQPlus {P : MBEParams} (hp : 0 ≤ P.p) {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : P.c * P.r ≤ ‖Ae‖) :
    vecCross Ae (harmonicZeroQPlus P Ae) = Real.sqrt (‖Ae‖ ^ 2 - (P.c * P.r) ^ 2) := by
  have hr_nn : 0 ≤ P.r := by rw [MBEParams.r_def]; exact div_nonneg hp P.hγ.le
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  rw [vecCross_def, harmonicZeroQPlus_def, ← mul_assoc, conj_mul_div_norm hAe, cexp_I_eq,
    Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero, sub_zero,
    zero_add]
  rw [harmonicZeroTheta_def, Real.sin_arccos,
    show 1 - (-(P.c * P.r) / ‖Ae‖) ^ 2 = (‖Ae‖ ^ 2 - (P.c * P.r) ^ 2) / ‖Ae‖ ^ 2 by
      field_simp [hAe_pos.ne'],
    Real.sqrt_div (by nlinarith [mul_nonneg P.hc.le hr_nn] : 0 ≤ ‖Ae‖ ^ 2 - (P.c * P.r) ^ 2),
    Real.sqrt_sq hAe_pos.le, mul_div_cancel₀ _ hAe_pos.ne']

lemma vecCross_harmonicZeroQMinus {P : MBEParams} (hp : 0 ≤ P.p) {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : P.c * P.r ≤ ‖Ae‖) :
    vecCross Ae (harmonicZeroQMinus P Ae) = -Real.sqrt (‖Ae‖ ^ 2 - (P.c * P.r) ^ 2) := by
  have hr_nn : 0 ≤ P.r := by rw [MBEParams.r_def]; exact div_nonneg hp P.hγ.le
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  rw [vecCross_def, harmonicZeroQMinus_def, ← mul_assoc, conj_mul_div_norm hAe, cexp_neg_I_eq,
    Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero, sub_zero,
    zero_add, zero_sub]
  rw [harmonicZeroTheta_def, Real.sin_arccos,
    show 1 - (-(P.c * P.r) / ‖Ae‖) ^ 2 = (‖Ae‖ ^ 2 - (P.c * P.r) ^ 2) / ‖Ae‖ ^ 2 by
      field_simp [hAe_pos.ne'],
    Real.sqrt_div (by nlinarith [mul_nonneg P.hc.le hr_nn] : 0 ≤ ‖Ae‖ ^ 2 - (P.c * P.r) ^ 2),
    Real.sqrt_sq hAe_pos.le, mul_neg, mul_div_cancel₀ _ hAe_pos.ne']

/-- **Lemma `\ref{lS-1}`**: Zero-inversion (`‖Q‖ = 1`) harmonic state characterization
for `P.Ω = P.ω`, `0 < P.p`, `Ae ≠ 0`. -/
theorem harmonicZero_iff {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0)
    {M Q : ℂ} (hQ : ‖Q‖ = 1) :
    avgResField P Ae (M, Q) = 0 ↔
      P.c * P.r ≤ ‖Ae‖ ∧
        ((M = harmonicZeroMPlus P Ae ∧ Q = harmonicZeroQPlus P Ae) ∨
         (M = harmonicZeroMMinus P Ae ∧ Q = harmonicZeroQMinus P Ae)) := by
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  have hcr_pos : 0 < P.c * P.r := mul_pos P.hc (by rw [MBEParams.r_def]; exact div_pos hp P.hγ)
  have hQ_sq : ‖Q‖ ^ 2 = 1 := by rw [hQ, one_pow]
  have hnorm_unit : ‖Ae / (‖Ae‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hAe_pos.ne']
  have hsec_equiv : avgResField P Ae (M, Q) = 0 ↔
      M = ((P.c * P.r : ℝ) : ℂ) * Q ∧ vecDot Ae Q = -(P.c * P.r) := by
    constructor
    · intro hzero
      obtain ⟨hM, hsec, _⟩ := secular_eq_of_avgResField_eq_zero hres hp.ne' hzero
      rw [hQ_sq, show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc 2 P.c P.r,
        mul_div_cancel_left₀ _ two_ne_zero] at hM
      rw [hQ_sq, sub_self, Complex.ofReal_zero, mul_zero, zero_sub] at hsec
      have hsec' : -((2 * (P.c * P.r + vecDot Ae Q) : ℝ) : ℂ) * Q = 0 := by
        convert hsec using 1; push_cast; ring
      have hc0 := (mul_eq_zero.1 hsec').resolve_right
        (norm_ne_zero_iff.1 (by rw [hQ]; exact one_ne_zero))
      rw [neg_eq_zero, Complex.ofReal_eq_zero] at hc0
      exact ⟨hM, by linarith⟩
    · rintro ⟨hM, hdot⟩
      refine Prod.ext ((avgResF_eq_zero_iff_of_res hres hp.ne' M Q).2 ?_) ?_
      · rw [hQ_sq, show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc 2 P.c P.r,
          mul_div_cancel_left₀ _ two_ne_zero]
        exact hM
      · rw [avgResField_snd, Prod.snd_zero, avgResG_eq_vecDot, hQ_sq, sub_self,
          Complex.ofReal_zero, mul_zero, zero_sub, hM, vecDot_add_left, vecDot_ofReal_mul_left,
          vecDot_self, hQ_sq, mul_one, hdot]
        simp
  rw [hsec_equiv]
  constructor
  · rintro ⟨hM, hdot⟩
    have hle : P.c * P.r ≤ ‖Ae‖ := by
      have hsq : (vecDot Ae Q) ^ 2 ≤ ‖Ae‖ ^ 2 * ‖Q‖ ^ 2 := by
        linarith [vecDot_sq_add_vecCross_sq Ae Q, sq_nonneg (vecCross Ae Q)]
      rw [hQ_sq, mul_one, hdot, neg_sq] at hsq
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hx1 : -1 ≤ -(P.c * P.r) / ‖Ae‖ := by rw [le_div_iff₀ hAe_pos]; linarith
    have hx2 : -(P.c * P.r) / ‖Ae‖ ≤ 1 := by rw [div_le_iff₀ hAe_pos]; linarith
    let u := starRingEnd ℂ (Ae / (‖Ae‖ : ℂ)) * Q
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hnorm_unit, hQ, mul_one]
    have hu_re : u.re = Real.cos (harmonicZeroTheta P Ae) := by
      rw [harmonicZeroTheta_def, Real.cos_arccos hx1 hx2]
      dsimp [u]; rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_re]
      change vecDot Ae Q / ‖Ae‖ = _; rw [hdot]
    have hu_im_sq : u.im ^ 2 = Real.sin (harmonicZeroTheta P Ae) ^ 2 := by
      have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
        have hns : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
        rwa [Complex.normSq_apply, ← sq, ← sq] at hns
      have h2 := Real.sin_sq_add_cos_sq (harmonicZeroTheta P Ae)
      rw [hu_re] at h1; linarith
    have hu_factor : (Ae / (‖Ae‖ : ℂ)) * u = Q := by
      have h1 : (Ae / (‖Ae‖ : ℂ)) * starRingEnd ℂ (Ae / (‖Ae‖ : ℂ)) = 1 := by
        rw [mul_comm, Complex.conj_mul', hnorm_unit]; simp
      calc (Ae / (‖Ae‖ : ℂ)) * u = ((Ae / (‖Ae‖ : ℂ)) * starRingEnd ℂ (Ae / (‖Ae‖ : ℂ))) * Q := by
            dsimp [u]; ring
        _ = Q := by rw [h1, one_mul]
    refine ⟨hle, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hu_im_sq with him | him
    · left
      have hu_eq : u = Complex.exp (Complex.I * (harmonicZeroTheta P Ae : ℂ)) := by
        rw [cexp_I_eq]; refine Complex.ext ?_ ?_
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, hu_re]
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, zero_mul, one_mul, zero_add, him]
      have hQ_eq : Q = harmonicZeroQPlus P Ae := by
        rw [harmonicZeroQPlus_def, ← hu_eq, hu_factor]
      exact ⟨by rw [hM, hQ_eq, harmonicZeroMPlus_def], hQ_eq⟩
    · right
      have hu_eq : u = Complex.exp (-Complex.I * (harmonicZeroTheta P Ae : ℂ)) := by
        rw [cexp_neg_I_eq]; refine Complex.ext ?_ ?_
        · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, hu_re]
        · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, him]
      have hQ_eq : Q = harmonicZeroQMinus P Ae := by
        rw [harmonicZeroQMinus_def, ← hu_eq, hu_factor]
      exact ⟨by rw [hM, hQ_eq, harmonicZeroMMinus_def], hQ_eq⟩
  · rintro ⟨hle, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨(harmonicZeroMPlus_def P Ae).symm ▸ rfl, ?_⟩
      have hx1 : -1 ≤ -(P.c * P.r) / ‖Ae‖ := by rw [le_div_iff₀ hAe_pos]; linarith
      have hx2 : -(P.c * P.r) / ‖Ae‖ ≤ 1 := by rw [div_le_iff₀ hAe_pos]; linarith
      have hdot : vecDot Ae (harmonicZeroQPlus P Ae) =
          ‖Ae‖ * Real.cos (harmonicZeroTheta P Ae) := by
        rw [vecDot_def, harmonicZeroQPlus_def, ← mul_assoc, conj_mul_div_norm hAe, cexp_I_eq,
          Complex.mul_re]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero]
      rw [hdot, harmonicZeroTheta_def, Real.cos_arccos hx1 hx2]; field_simp [hAe_pos.ne']
    · refine ⟨(harmonicZeroMMinus_def P Ae).symm ▸ rfl, ?_⟩
      have hx1 : -1 ≤ -(P.c * P.r) / ‖Ae‖ := by rw [le_div_iff₀ hAe_pos]; linarith
      have hx2 : -(P.c * P.r) / ‖Ae‖ ≤ 1 := by rw [div_le_iff₀ hAe_pos]; linarith
      have hdot : vecDot Ae (harmonicZeroQMinus P Ae) =
          ‖Ae‖ * Real.cos (harmonicZeroTheta P Ae) := by
        rw [vecDot_def, harmonicZeroQMinus_def, ← mul_assoc, conj_mul_div_norm hAe, cexp_neg_I_eq,
          Complex.mul_re]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
      rw [hdot, harmonicZeroTheta_def, Real.cos_arccos hx1 hx2]; field_simp [hAe_pos.ne']

/-- Multiplicity/uniqueness properties of zero-inversion harmonic states. -/
theorem harmonicZero_eq_iff {P : MBEParams} (hp : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : P.c * P.r ≤ ‖Ae‖) :
    (P.c * P.r = ‖Ae‖ →
      harmonicZeroQPlus P Ae = -Ae / (‖Ae‖ : ℂ) ∧
      harmonicZeroQMinus P Ae = -Ae / (‖Ae‖ : ℂ) ∧
      harmonicZeroMPlus P Ae = -Ae ∧ harmonicZeroMMinus P Ae = -Ae) ∧
    (P.c * P.r < ‖Ae‖ → harmonicZeroQPlus P Ae ≠ harmonicZeroQMinus P Ae) := by
  have hr_pos : 0 < P.r := by rw [MBEParams.r_def]; exact div_pos hp P.hγ
  have hcr_pos : 0 < P.c * P.r := mul_pos P.hc hr_pos
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  have hAe_c : (‖Ae‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hAe_pos.ne'
  constructor
  · intro heq
    have hθ : harmonicZeroTheta P Ae = Real.pi := by
      rw [harmonicZeroTheta_def, heq, neg_div_self hAe_pos.ne', Real.arccos_neg_one]
    have hQ : harmonicZeroQPlus P Ae = -Ae / (‖Ae‖ : ℂ) := by
      rw [harmonicZeroQPlus_def, hθ, mul_comm Complex.I, Complex.exp_pi_mul_I]; ring
    have hQm : harmonicZeroQMinus P Ae = -Ae / (‖Ae‖ : ℂ) := by
      rw [harmonicZeroQMinus_def, hθ, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I)
        by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    refine ⟨hQ, hQm, ?_, ?_⟩
    · rw [harmonicZeroMPlus_def, hQ, heq]; field_simp [hAe_c]
    · rw [harmonicZeroMMinus_def, hQm, heq]; field_simp [hAe_c]
  · intro hlt hsame
    have h1 := vecCross_harmonicZeroQPlus hp.le hAe hle
    have h2 := vecCross_harmonicZeroQMinus hp.le hAe hle
    rw [hsame, h2] at h1
    have hsq0 : Real.sqrt (‖Ae‖ ^ 2 - (P.c * P.r) ^ 2) = 0 := by linarith
    have hpos : 0 < ‖Ae‖ ^ 2 - (P.c * P.r) ^ 2 := by nlinarith
    exact (Real.sqrt_pos.2 hpos).ne' hsq0

/-- First nonzero-inversion harmonic Bloch coordinate `Q_+`. -/
noncomputable def harmonicNonzeroQPlus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (((-(P.c * P.r) + Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 : ℝ) : ℂ) * Ae

/-- Second nonzero-inversion harmonic Bloch coordinate `Q_-`. -/
noncomputable def harmonicNonzeroQMinus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (((-(P.c * P.r) - Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 : ℝ) : ℂ) * Ae

/-- First nonzero-inversion harmonic Maxwell amplitude `M_+`. -/
noncomputable def harmonicNonzeroMPlus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (((2 * P.c * P.r) / (‖harmonicNonzeroQPlus P Ae‖ ^ 2 + 1) : ℝ) : ℂ) *
    harmonicNonzeroQPlus P Ae

/-- Second nonzero-inversion harmonic Maxwell amplitude `M_-`. -/
noncomputable def harmonicNonzeroMMinus (P : MBEParams) (Ae : ℂ) : ℂ :=
  (((2 * P.c * P.r) / (‖harmonicNonzeroQMinus P Ae‖ ^ 2 + 1) : ℝ) : ℂ) *
    harmonicNonzeroQMinus P Ae

lemma harmonicNonzeroQPlus_def (P : MBEParams) (Ae : ℂ) : harmonicNonzeroQPlus P Ae =
  (((-(P.c * P.r) + Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 : ℝ) : ℂ) * Ae := rfl
lemma harmonicNonzeroQMinus_def (P : MBEParams) (Ae : ℂ) : harmonicNonzeroQMinus P Ae =
  (((-(P.c * P.r) - Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 : ℝ) : ℂ) * Ae := rfl
lemma harmonicNonzeroMPlus_def (P : MBEParams) (Ae : ℂ) : harmonicNonzeroMPlus P Ae =
    (((2 * P.c * P.r) / (‖harmonicNonzeroQPlus P Ae‖ ^ 2 + 1) : ℝ) : ℂ) *
      harmonicNonzeroQPlus P Ae := rfl
lemma harmonicNonzeroMMinus_def (P : MBEParams) (Ae : ℂ) : harmonicNonzeroMMinus P Ae =
    (((2 * P.c * P.r) / (‖harmonicNonzeroQMinus P Ae‖ ^ 2 + 1) : ℝ) : ℂ) *
      harmonicNonzeroQMinus P Ae := rfl

/-- Remark `\label{runif}`: `U(1)` rotation equivariance of nonzero-inversion harmonic states. -/
theorem harmonicNonzero_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    harmonicNonzeroQPlus P (u * Ae) = u * harmonicNonzeroQPlus P Ae ∧
      harmonicNonzeroQMinus P (u * Ae) = u * harmonicNonzeroQMinus P Ae ∧
      harmonicNonzeroMPlus P (u * Ae) = u * harmonicNonzeroMPlus P Ae ∧
      harmonicNonzeroMMinus P (u * Ae) = u * harmonicNonzeroMMinus P Ae := by
  intro u
  have hnu : ‖u‖ = 1 := by
    dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖u * Ae‖ = ‖Ae‖ := by rw [norm_mul, hnu, one_mul]
  have hQp : harmonicNonzeroQPlus P (u * Ae) = u * harmonicNonzeroQPlus P Ae := by
    rw [harmonicNonzeroQPlus_def, harmonicNonzeroQPlus_def, hnorm]; ring
  have hQm : harmonicNonzeroQMinus P (u * Ae) = u * harmonicNonzeroQMinus P Ae := by
    rw [harmonicNonzeroQMinus_def, harmonicNonzeroQMinus_def, hnorm]; ring
  refine ⟨hQp, hQm, ?_, ?_⟩
  · rw [harmonicNonzeroMPlus_def, harmonicNonzeroMPlus_def, hQp, norm_mul, hnu, one_mul]; ring
  · rw [harmonicNonzeroMMinus_def, harmonicNonzeroMMinus_def, hQm, norm_mul, hnu, one_mul]; ring

private lemma harmonicNonzero_quad_roots {cr a sgn : ℝ} (ha : 0 < a) (hcr : a ≤ cr)
    (hsgn : sgn ^ 2 = 1) :
    let t := (-cr + sgn * Real.sqrt (cr ^ 2 - a ^ 2)) / a ^ 2
    t ^ 2 * a ^ 2 + 2 * cr * t + 1 = 0 ∧
      t ≠ 0 ∧ (2 * cr / (t ^ 2 * a ^ 2 + 1)) * t = -1 := by
  have hsqrt : Real.sqrt (cr ^ 2 - a ^ 2) ^ 2 = cr ^ 2 - a ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
  intro t
  have hquad : t ^ 2 * a ^ 2 + 2 * cr * t + 1 = 0 := by
    dsimp [t]; field_simp [ha.ne']
    calc (-cr + sgn * Real.sqrt (cr ^ 2 - a ^ 2)) *
          (-cr + sgn * Real.sqrt (cr ^ 2 - a ^ 2) + cr * 2) + a ^ 2
        = (sgn ^ 2 - 1) * Real.sqrt (cr ^ 2 - a ^ 2) ^ 2 +
            (Real.sqrt (cr ^ 2 - a ^ 2) ^ 2 - (cr ^ 2 - a ^ 2)) := by ring
      _ = a ^ 2 * 0 := by rw [hsgn, hsqrt]; ring
  have ht0 : t ≠ 0 := by intro ht; rw [ht] at hquad; norm_num at hquad
  have hM : (2 * cr / (t ^ 2 * a ^ 2 + 1)) * t = -1 := by
    have hden : t ^ 2 * a ^ 2 + 1 = -2 * cr * t := by linarith
    have hcr0 : cr ≠ 0 := (ha.trans_le hcr).ne'
    rw [hden]; field_simp [hcr0, ht0]
  exact ⟨hquad, ht0, hM⟩

private lemma harmonicNonzeroM_eq_neg {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : ‖Ae‖ ≤ P.c * P.r) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    let t := (-(P.c * P.r) + sgn * Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2
    (((2 * P.c * P.r) / (‖(t : ℂ) * Ae‖ ^ 2 + 1) : ℝ) : ℂ) * ((t : ℂ) * Ae) = -Ae := by
  intro t
  obtain ⟨_, _, hM⟩ := harmonicNonzero_quad_roots (norm_pos_iff.2 hAe) hle hsgn
  have hnorm : ‖(t : ℂ) * Ae‖ ^ 2 = t ^ 2 * ‖Ae‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hM' : ((2 * P.c * P.r) / (‖(t : ℂ) * Ae‖ ^ 2 + 1)) * t = -1 := by
    rw [hnorm, mul_assoc 2 P.c P.r]; exact hM
  rw [← mul_assoc, ← Complex.ofReal_mul, hM', Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

/-- Exact identity `harmonicNonzeroMPlus P Ae = -Ae` when `‖Ae‖ ≤ P.c * P.r`, `Ae ≠ 0`. -/
theorem harmonicNonzeroMPlus_eq_neg {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : ‖Ae‖ ≤ P.c * P.r) : harmonicNonzeroMPlus P Ae = -Ae := by
  have h := harmonicNonzeroM_eq_neg hAe hle (sgn := 1) (by norm_num)
  rw [harmonicNonzeroMPlus_def, harmonicNonzeroQPlus_def]
  simpa only [one_mul] using h

/-- Exact identity `harmonicNonzeroMMinus P Ae = -Ae` when `‖Ae‖ ≤ P.c * P.r`, `Ae ≠ 0`. -/
theorem harmonicNonzeroMMinus_eq_neg {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0)
    (hle : ‖Ae‖ ≤ P.c * P.r) : harmonicNonzeroMMinus P Ae = -Ae := by
  have h := harmonicNonzeroM_eq_neg hAe hle (sgn := -1) (by norm_num)
  rw [harmonicNonzeroMMinus_def, harmonicNonzeroQMinus_def]
  rwa [show (-(P.c * P.r) + (-1 : ℝ) * Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 =
      (-(P.c * P.r) - Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)) / ‖Ae‖ ^ 2 by ring] at h

/-- Norm relations: `‖Q_+‖ < 1 < ‖Q_-‖` and `‖Q_+‖ * ‖Q_-‖ = 1`
when `‖Ae‖ < P.c * P.r` and `Ae ≠ 0`. -/
theorem norm_harmonicNonzeroQ_bounds {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0)
    (hlt : ‖Ae‖ < P.c * P.r) :
    ‖harmonicNonzeroQPlus P Ae‖ < 1 ∧ 1 < ‖harmonicNonzeroQMinus P Ae‖ ∧
      ‖harmonicNonzeroQPlus P Ae‖ * ‖harmonicNonzeroQMinus P Ae‖ = 1 ∧
      popInversionStereo (harmonicNonzeroQPlus P Ae) < 0 ∧
      0 < popInversionStereo (harmonicNonzeroQMinus P Ae) := by
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  set cr := P.c * P.r
  set a := ‖Ae‖
  set s := Real.sqrt (cr ^ 2 - a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs_sq : s ^ 2 = cr ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcr_gt_s : s < cr := by nlinarith
  have hnP : ‖harmonicNonzeroQPlus P Ae‖ = (cr - s) / a := by
    rw [harmonicNonzeroQPlus_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg a), abs_of_neg (by linarith : -(cr) + s < 0)]
    field_simp [hAe_pos.ne']; ring
  have hnM : ‖harmonicNonzeroQMinus P Ae‖ = (cr + s) / a := by
    rw [harmonicNonzeroQMinus_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg a), abs_of_neg (by linarith : -(cr) - s < 0)]
    field_simp [hAe_pos.ne']; ring
  have hprod : ‖harmonicNonzeroQPlus P Ae‖ * ‖harmonicNonzeroQMinus P Ae‖ = 1 := by
    rw [hnP, hnM]; field_simp [hAe_pos.ne']; nlinarith [hs_sq]
  have hlt1 : ‖harmonicNonzeroQPlus P Ae‖ < 1 := by
    have hgt1 : 1 < ‖harmonicNonzeroQMinus P Ae‖ := by
      rw [hnM, one_lt_div hAe_pos]; linarith
    nlinarith [norm_nonneg (harmonicNonzeroQPlus P Ae)]
  have hgt1 : 1 < ‖harmonicNonzeroQMinus P Ae‖ := by
    rw [hnM, one_lt_div hAe_pos]; linarith
  have hI_neg : popInversionStereo (harmonicNonzeroQPlus P Ae) < 0 := by
    rw [popInversionStereo_def, div_neg_iff]; right
    exact ⟨by nlinarith [norm_nonneg (harmonicNonzeroQPlus P Ae)], by positivity⟩
  have hI_pos : 0 < popInversionStereo (harmonicNonzeroQMinus P Ae) := by
    rw [popInversionStereo_def, div_pos_iff_of_pos_right (by positivity)]
    nlinarith [norm_nonneg (harmonicNonzeroQMinus P Ae)]
  exact ⟨hlt1, hgt1, hprod, hI_neg, hI_pos⟩

/-- Distinctness `Q_+ ≠ Q_-` when `‖Ae‖ < P.c * P.r` and `Ae ≠ 0` (`\label{r2}`(ii)). -/
theorem harmonicNonzeroQPlus_ne_minus {P : MBEParams} {Ae : ℂ} (hAe : Ae ≠ 0)
    (hlt : ‖Ae‖ < P.c * P.r) : harmonicNonzeroQPlus P Ae ≠ harmonicNonzeroQMinus P Ae := by
  intro heq; have ⟨h1, h2, _⟩ := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  linarith [congrArg norm heq]

/-- **Lemma `\ref{lS-2}`**: Nonzero-inversion (`‖Q‖ ≠ 1`) harmonic state characterization
for `P.Ω = P.ω`, `0 < P.p`, `Ae ≠ 0`. -/
theorem harmonicNonzero_iff {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p) {Ae : ℂ}
    (hAe : Ae ≠ 0) {M Q : ℂ} (hQ : ‖Q‖ ≠ 1) :
    avgResField P Ae (M, Q) = 0 ↔
      ‖Ae‖ < P.c * P.r ∧
        ((M = harmonicNonzeroMPlus P Ae ∧ Q = harmonicNonzeroQPlus P Ae) ∨
         (M = harmonicNonzeroMMinus P Ae ∧ Q = harmonicNonzeroQMinus P Ae)) := by
  have hAe_pos : 0 < ‖Ae‖ := norm_pos_iff.2 hAe
  have hcr_pos : 0 < P.c * P.r := mul_pos P.hc (by rw [MBEParams.r_def]; exact div_pos hp P.hγ)
  have hQ_ne : ‖Q‖ ^ 2 - 1 ≠ 0 := fun h0 ↦ hQ (by nlinarith [norm_nonneg Q])
  constructor
  · intro hzero
    obtain ⟨hM, _, hcross⟩ := secular_eq_of_avgResField_eq_zero hres hp.ne' hzero
    have hM_neg : M = -Ae := by
      have hsub := ((avgSphereField_invNorthStereo_eq_zero_iff P Ae M Q).2 hzero)
      rw [Prod.ext_iff, avgSphereField_def] at hsub
      have h0 : P.b₁ * (M.re + Ae.re) * invNorthStereo Q 2 = 0 :=
        by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsub.2
      have h1 : P.b₁ * (M.im + Ae.im) * invNorthStereo Q 2 = 0 :=
        by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsub.2
      have hinv2 : invNorthStereo Q 2 ≠ 0 := by
        rw [invNorthStereo_apply_two]; exact div_ne_zero hQ_ne (by positivity)
      have hre : M.re + Ae.re = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hinv2)).resolve_left P.b₁_pos.ne'
      have him : M.im + Ae.im = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hinv2)).resolve_left P.b₁_pos.ne'
      exact Complex.ext (by simp only [Complex.neg_re]; linarith)
        (by simp only [Complex.neg_im]; linarith)
    have hcross0 : vecCross Ae Q = 0 := (mul_eq_zero.1 hcross).resolve_right hQ_ne
    obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, Q = (t : ℂ) * Ae :=
      ⟨vecDot Ae Q / ‖Ae‖ ^ 2, eq_ofReal_div_normSq_mul_of_vecCross_eq_zero hAe hcross0⟩
    have hQ_sq : ‖Q‖ ^ 2 = t ^ 2 * ‖Ae‖ ^ 2 := by
      rw [ht_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have ht_quad : t ^ 2 * ‖Ae‖ ^ 2 + 2 * (P.c * P.r) * t + 1 = 0 := by
      have hcoeff : ((-1 : ℝ) : ℂ) * Ae =
          (((2 * P.c * P.r) / (‖Q‖ ^ 2 + 1) * t : ℝ) : ℂ) * Ae := by
        rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← hM_neg, hM, ht_eq,
          ← mul_assoc, ← Complex.ofReal_mul]
      have hr_eq : -1 = (2 * P.c * P.r) / (‖Q‖ ^ 2 + 1) * t :=
        Complex.ofReal_inj.1 (mul_right_cancel₀ hAe hcoeff)
      have hden : ‖Q‖ ^ 2 + 1 ≠ 0 := by positivity
      rw [hQ_sq] at hr_eq; field_simp [hden] at hr_eq; linarith
    have hdisc : 0 ≤ (P.c * P.r) ^ 2 - ‖Ae‖ ^ 2 := by
      nlinarith [sq_nonneg (t * ‖Ae‖ ^ 2 + P.c * P.r), ht_quad]
    have hle : ‖Ae‖ ≤ P.c * P.r := by
      by_contra hnot; push Not at hnot
      have : (P.c * P.r) ^ 2 < ‖Ae‖ ^ 2 := by nlinarith
      linarith
    have hne_cr : P.c * P.r ≠ ‖Ae‖ := by
      intro heq
      have ht1 : t * ‖Ae‖ = -1 := by
        linarith [sq_eq_zero_iff.1 (by nlinarith [heq, ht_quad] : (t * ‖Ae‖ + 1) ^ 2 = 0)]
      have : ‖Q‖ ^ 2 = 1 := by rw [hQ_sq]; linear_combination (t * ‖Ae‖ - 1) * ht1
      exact hQ (by nlinarith [norm_nonneg Q])
    have hlt : ‖Ae‖ < P.c * P.r := lt_of_le_of_ne hle hne_cr.symm
    refine ⟨hlt, ?_⟩
    set s := Real.sqrt ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2)
    have hs_sq : s ^ 2 = (P.c * P.r) ^ 2 - ‖Ae‖ ^ 2 := Real.sq_sqrt hdisc
    have hfac : (t * ‖Ae‖ ^ 2 + P.c * P.r - s) * (t * ‖Ae‖ ^ 2 + P.c * P.r + s) = 0 := by
      calc _ = ‖Ae‖ ^ 2 * (t ^ 2 * ‖Ae‖ ^ 2 + 2 * (P.c * P.r) * t + 1) +
            ((P.c * P.r) ^ 2 - ‖Ae‖ ^ 2 - s ^ 2) := by ring
        _ = 0 := by rw [ht_quad, hs_sq]; ring
    rcases mul_eq_zero.1 hfac with hp_eq | hm_eq
    · left
      have ht_val : t = (-(P.c * P.r) + s) / ‖Ae‖ ^ 2 := by field_simp [hAe_pos.ne']; linarith
      exact ⟨by rw [hM_neg, harmonicNonzeroMPlus_eq_neg hAe hlt.le],
        by rw [ht_eq, ht_val, harmonicNonzeroQPlus_def]⟩
    · right
      have ht_val : t = (-(P.c * P.r) - s) / ‖Ae‖ ^ 2 := by field_simp [hAe_pos.ne']; linarith
      exact ⟨by rw [hM_neg, harmonicNonzeroMMinus_eq_neg hAe hlt.le],
        by rw [ht_eq, ht_val, harmonicNonzeroQMinus_def]⟩
  · rintro ⟨hlt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hM := harmonicNonzeroMPlus_eq_neg hAe hlt.le
      refine Prod.ext ((avgResF_eq_zero_iff_of_res hres hp.ne' _ _).2
        (harmonicNonzeroMPlus_def P Ae)) ?_
      rw [avgResField_snd, Prod.snd_zero, avgResG_def, hM, neg_add_cancel]; simp
    · have hM := harmonicNonzeroMMinus_eq_neg hAe hlt.le
      refine Prod.ext ((avgResF_eq_zero_iff_of_res hres hp.ne' _ _).2
        (harmonicNonzeroMMinus_def P Ae)) ?_
      rw [avgResField_snd, Prod.snd_zero, avgResG_def, hM, neg_add_cancel]; simp

/-- Nonexistence of stationary states at the South Pole of the South-chart (`σ = 0`, `I = 1`,
Section 5.3) for any `P.p ≠ 0` and `Ae ≠ 0`. -/
theorem avgSouthField_zero_ne_zero {P : MBEParams} (hp : P.p ≠ 0) {Ae : ℂ} (hAe : Ae ≠ 0) (M : ℂ) :
    avgSouthField P Ae (M, 0) ≠ 0 := by
  intro h0
  have hγ : P.γ₁ ≠ 0 := by rw [MBEParams.γ₁_def]; exact div_ne_zero P.hγ.ne' hp
  have h1 : -((P.γ₁ / 2 : ℝ) : ℂ) * M = 0 := by
    simpa [avgSouthField_fst, avgResF_def] using congrArg Prod.fst h0
  have hM : M = 0 := (mul_eq_zero.1 h1).resolve_left
    (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (div_ne_zero hγ two_ne_zero)))
  have h2 : ((P.b₁ / 2 : ℝ) : ℂ) * Ae = 0 := by
    simpa [avgSouthField_snd, avgResG_def, hM] using congrArg Prod.snd h0
  exact hAe ((mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (half_pos P.b₁_pos).ne'))

/-- Nonexistence of stationary states for `avgSphereField` at `northPole3` (`I = 1`, Section 5.3)
for any `P.p ≠ 0` and `Ae ≠ 0`. -/
theorem avgSphereField_northPole_ne_zero {P : MBEParams} (hp : P.p ≠ 0) {Ae : ℂ} (hAe : Ae ≠ 0)
    (M : ℂ) : avgSphereField P Ae (M, northPole3) ≠ 0 := by
  intro h0
  have hγ : P.γ₁ ≠ 0 := by rw [MBEParams.γ₁_def]; exact div_ne_zero P.hγ.ne' hp
  have h1 : -((P.γ₁ / 2 : ℝ) : ℂ) * M = 0 := by
    simpa [avgSphereField_def] using congrArg Prod.fst h0
  have hM : M = 0 := (mul_eq_zero.1 h1).resolve_left
    (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (div_ne_zero hγ two_ne_zero)))
  have h0re : Ae.re = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (congrArg Prod.snd h0)
    simp only [avgSphereField_def, hM, Complex.zero_re, zero_add] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right one_ne_zero)).resolve_left P.b₁_pos.ne'
  have h0im : Ae.im = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (congrArg Prod.snd h0)
    simp only [avgSphereField_def, hM, Complex.zero_im, zero_add] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right one_ne_zero)).resolve_left P.b₁_pos.ne'
  exact hAe (Complex.ext h0re h0im)

/-- Non-resonance equilibrium uniqueness (`\label{r2}`(i)):
`avgNonResF P M = 0 ↔ M = 0` whenever `P.p ≠ 0`. -/
theorem avgNonResF_eq_zero_iff {P : MBEParams} (hp : P.p ≠ 0) (M : ℂ) :
    avgNonResF P M = 0 ↔ M = 0 := by
  have hγ : P.γ₁ ≠ 0 := by rw [MBEParams.γ₁_def]; exact div_ne_zero P.hγ.ne' hp
  have hc : -((P.γ₁ / 2 : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (div_ne_zero hγ two_ne_zero))
  rw [avgNonResF_def, mul_eq_zero, or_iff_right hc]

/-- Zero-pumping equilibrium uniqueness: for `P.Ω = P.ω`, `0 < P.p`, `Ae = 0`, the unique
harmonic state is `(0, 0)`. -/
theorem avgResField_zero_pumping_eq_zero_iff {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p)
    (M Q : ℂ) : avgResField P 0 (M, Q) = 0 ↔ M = 0 ∧ Q = 0 := by
  have hcr_pos : 0 < P.c * P.r := mul_pos P.hc (by rw [MBEParams.r_def]; exact div_pos hp P.hγ)
  constructor
  · intro h0
    obtain ⟨hM, hsec, _⟩ := secular_eq_of_avgResField_eq_zero hres hp.ne' h0
    rw [zero_mul, zero_sub, vecDot_zero_left, Complex.ofReal_zero, mul_zero, sub_zero,
      neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hsec
    have hQ : Q = 0 := hsec.resolve_left (by linarith : 2 * P.c * P.r ≠ 0)
    rw [hQ, mul_zero] at hM; exact ⟨hM, hQ⟩
  · rintro ⟨rfl, rfl⟩; simp [avgResField_def, avgResF_def, avgResG_def]

/-- **Corollary `\ref{r2}`(ii)** (`avgResField`): full equilibrium classification on `ℂ × ℂ`
when `P.Ω = P.ω`, `0 < P.p`, `Ae ≠ 0`. -/
theorem avgResField_eq_zero_iff {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p) {Ae : ℂ}
    (hAe : Ae ≠ 0) (M Q : ℂ) :
    avgResField P Ae (M, Q) = 0 ↔
      (P.c * P.r ≤ ‖Ae‖ ∧
        ((M = harmonicZeroMPlus P Ae ∧ Q = harmonicZeroQPlus P Ae) ∨
         (M = harmonicZeroMMinus P Ae ∧ Q = harmonicZeroQMinus P Ae))) ∨
      (‖Ae‖ < P.c * P.r ∧
        ((M = harmonicNonzeroMPlus P Ae ∧ Q = harmonicNonzeroQPlus P Ae) ∨
         (M = harmonicNonzeroMMinus P Ae ∧ Q = harmonicNonzeroQMinus P Ae))) := by
  by_cases hQ : ‖Q‖ = 1
  · rw [harmonicZero_iff hres hp hAe hQ]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨hlt, hnz⟩)
      · exact h
      · exfalso
        have ⟨h1, h2, _⟩ := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
        rcases hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith
  · rw [harmonicNonzero_iff hres hp hAe hQ]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨_, hz⟩ | h)
      · exfalso
        rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hQ (norm_harmonicZeroQPlus P hAe)
        · exact hQ (norm_harmonicZeroQMinus P hAe)
      · exact h

/-- Global sphere equilibrium reduction on `ℂ × S²` avoiding the North Pole. -/
theorem avgSphereField_eq_zero_iff {P : MBEParams} (hp : P.p ≠ 0) {Ae : ℂ}
    (hAe : Ae ≠ 0) {M : ℂ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    avgSphereField P Ae (M, y) = 0 ↔
      y 2 ≠ 1 ∧ avgResField P Ae (M, northStereoOfSphere y) = 0 := by
  by_cases hy2 : y 2 = 1
  · have hyN : y = (northPole3 : EuclideanSpace ℝ (Fin 3)) := by
      have hsum := sphere_sq_sum_eq hy
      have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
      have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
      ext i; fin_cases i <;> simp [hy0, hy1, hy2]
    refine ⟨fun h0 ↦ absurd ?_ (avgSphereField_northPole_ne_zero hp hAe M),
      fun h ↦ absurd hy2 h.1⟩
    rwa [← hyN]
  · refine ⟨fun h0 ↦ ⟨hy2, ?_⟩, fun ⟨_, h1⟩ ↦ ?_⟩
    · rwa [← avgSphereField_invNorthStereo_eq_zero_iff, invNorthStereo_northStereoOfSphere hy hy2]
    · rwa [← invNorthStereo_northStereoOfSphere hy hy2, avgSphereField_invNorthStereo_eq_zero_iff]

/-- Full classification of stationary states of `avgSphereField` on `ℂ × S²` (`\label{r2}`(ii)). -/
theorem avgSphereField_eq_zero_res_iff {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p) {Ae : ℂ}
    (hAe : Ae ≠ 0) {M : ℂ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    avgSphereField P Ae (M, y) = 0 ↔
      (P.c * P.r ≤ ‖Ae‖ ∧
        ((M = harmonicZeroMPlus P Ae ∧ y = invNorthStereo (harmonicZeroQPlus P Ae)) ∨
         (M = harmonicZeroMMinus P Ae ∧ y = invNorthStereo (harmonicZeroQMinus P Ae)))) ∨
      (‖Ae‖ < P.c * P.r ∧
        ((M = harmonicNonzeroMPlus P Ae ∧ y = invNorthStereo (harmonicNonzeroQPlus P Ae)) ∨
         (M = harmonicNonzeroMMinus P Ae ∧ y = invNorthStereo (harmonicNonzeroQMinus P Ae)))) := by
  rw [avgSphereField_eq_zero_iff hp.ne' hAe hy, avgResField_eq_zero_iff hres hp hAe]
  constructor
  · rintro ⟨hy2, h⟩
    have hy_inv := invNorthStereo_northStereoOfSphere hy hy2
    rcases h with ⟨hle, ⟨rfl, hQ⟩ | ⟨rfl, hQ⟩⟩ | ⟨hlt, ⟨rfl, hQ⟩ | ⟨rfl, hQ⟩⟩
    · exact Or.inl ⟨hle, Or.inl ⟨rfl, by rw [← hy_inv, hQ]⟩⟩
    · exact Or.inl ⟨hle, Or.inr ⟨rfl, by rw [← hy_inv, hQ]⟩⟩
    · exact Or.inr ⟨hlt, Or.inl ⟨rfl, by rw [← hy_inv, hQ]⟩⟩
    · exact Or.inr ⟨hlt, Or.inr ⟨rfl, by rw [← hy_inv, hQ]⟩⟩
  · rintro (⟨hle, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hlt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      refine ⟨invNorthStereo_two_ne_one _, ?_⟩ <;> rw [northStereoOfSphere_invNorthStereo]
    · exact Or.inl ⟨hle, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨hle, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hlt, Or.inr ⟨rfl, rfl⟩⟩

end HarmonicStates

/-! ### 4. Single-Frequency Pumping, Triple Resonance, and Errata Witnesses -/

section TripleResonanceAndErrata

/-- Monochromatic pumping field `Re (Ap * exp (-i * ωp * t))`. -/
noncomputable def singleFreqEval (ωp : ℝ) (Ap : ℂ) (t : ℝ) : ℝ :=
  (Ap * Complex.exp (-Complex.I * (ωp : ℂ) * (t : ℂ))).re

lemma singleFreqEval_def (ωp : ℝ) (Ap : ℂ) (t : ℝ) :
    singleFreqEval ωp Ap t = (Ap * Complex.exp (-Complex.I * (ωp : ℂ) * (t : ℂ))).re := rfl

/-- Realize `singleFreqEval ωp Ap` as a `QuasiperiodicPumping Ω` whenever `ωp ≠ -Ω`. -/
noncomputable def singleFreqPumping (Ω ωp : ℝ) (Ap : ℂ) (hne : ωp ≠ -Ω) :
    QuasiperiodicPumping Ω := by
  classical
  exact if h : ωp = Ω then
    { numFreqs := 0, resAmp := Ap, amps := Fin.elim0, freqs := Fin.elim0,
      hfreqs := fun k ↦ Fin.elim0 k }
  else
    { numFreqs := 1, resAmp := 0, amps := ![Ap], freqs := ![ωp],
      hfreqs := fun k ↦ by fin_cases k; exact ⟨h, hne⟩ }

lemma singleFreqPumping_eval (Ω ωp : ℝ) (Ap : ℂ) (hne : ωp ≠ -Ω) (t : ℝ) :
    (singleFreqPumping Ω ωp Ap hne).eval t = singleFreqEval ωp Ap t := by
  classical
  dsimp [singleFreqPumping]; split_ifs with h
  · simp [QuasiperiodicPumping.eval_def, singleFreqEval_def, h]
  · simp [QuasiperiodicPumping.eval_def, singleFreqEval_def]

lemma singleFreqPumping_resAmp_of_eq {Ω ωp : ℝ} (Ap : ℂ) (hne : ωp ≠ -Ω) (h : ωp = Ω) :
    (singleFreqPumping Ω ωp Ap hne).resAmp = Ap := by classical simp [singleFreqPumping, h]

lemma singleFreqPumping_resAmp_of_ne {Ω ωp : ℝ} (Ap : ℂ) (hne : ωp ≠ -Ω) (h : ωp ≠ Ω) :
    (singleFreqPumping Ω ωp Ap hne).resAmp = 0 := by classical simp [singleFreqPumping, h]

/-- Resonant Cesàro average for single-frequency pumping with `0 < Ω` and
`0 < ωp`. -/
theorem tendsto_cesaro_singleFreqEval {Ω ωp : ℝ} (hΩ : 0 < Ω) (hωp : 0 < ωp) (Ap : ℂ) :
    let Ae : ℂ := if ωp = Ω then Ap else 0
    Tendsto (fun T : ℝ ↦ (2 / T) • ∫ s in (0 : ℝ)..T,
      (singleFreqEval ωp Ap s : ℂ) * Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ)))
      atTop (𝓝 Ae) := by
  have hne : ωp ≠ -Ω := by linarith
  have h := pumping_cesaro_tendsto hΩ (singleFreqPumping Ω ωp Ap hne)
  rw [show (fun s : ℝ ↦ ((singleFreqPumping Ω ωp Ap hne).eval s : ℂ) *
      Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦ (singleFreqEval ωp Ap s : ℂ) *
        Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ)) from
    funext fun s ↦ by rw [singleFreqPumping_eval]] at h
  by_cases heq : ωp = Ω
  · rw [singleFreqPumping_resAmp_of_eq Ap hne heq] at h; simpa [heq] using h
  · rw [singleFreqPumping_resAmp_of_ne Ap hne heq] at h; simpa [heq] using h

/-- **Triple resonance (`\label{trip}`, L742--749)**: for single-frequency pumping
`Re (Ap * exp (-i * ωp * t))` with `0 < P.p` and `0 < ωp`, any stationary state `(M, Q)` of the
averaged interaction dynamics with `M ≠ 0` forces `Ap ≠ 0` and triple resonance
`P.Ω = P.ω ∧ P.ω = ωp`. -/
theorem tripleResonance_necessary {P : MBEParams} (hp : 0 < P.p) {ωp : ℝ} (hωp : 0 < ωp)
    (Ap : ℂ) {Ae M Q : ℂ}
    (hces : Tendsto (fun T : ℝ ↦ (2 / T) • ∫ s in (0 : ℝ)..T,
      (singleFreqEval ωp Ap s : ℂ) * Complex.exp (Complex.I * (P.Ω : ℂ) * (s : ℂ)))
      atTop (𝓝 Ae))
    (hstat : if P.Ω = P.ω then avgResField P Ae (M, Q) = 0 else avgNonResF P M = 0)
    (hM : M ≠ 0) :
    Ap ≠ 0 ∧ P.Ω = P.ω ∧ P.ω = ωp := by
  have hAe_eq : Ae = if ωp = P.Ω then Ap else 0 :=
    tendsto_nhds_unique hces (tendsto_cesaro_singleFreqEval P.hΩ hωp Ap)
  by_cases hres : P.Ω = P.ω
  · simp only [hres, ↓reduceIte] at hstat
    have hAe0 : Ae ≠ 0 := by
      intro h0; rw [h0] at hstat
      exact hM ((avgResField_zero_pumping_eq_zero_iff hres hp M Q).1 hstat).1
    have hωpΩ : ωp = P.Ω := by
      by_contra hne; simp only [hne, ↓reduceIte] at hAe_eq; exact hAe0 hAe_eq
    have hAp0 : Ap ≠ 0 := fun hAp ↦ hAe0 (by rw [hAe_eq, hAp]; simp)
    exact ⟨hAp0, hres, hres.symm.trans hωpΩ.symm⟩
  · simp only [hres, ↓reduceIte] at hstat
    exact absurd ((avgNonResF_eq_zero_iff hp.ne' M).1 hstat) hM

/-- Counterexample witnessing the missing `Ω_k ≠ -Ω` condition in `\label{qpp}` (L528) and
L2220 of `arXiv:2603.17888v5`: for `Ω = 1` and single mode `Ω₁ = -1 ≠ Ω` with amplitude `1`,
`rawQuasiperiodicEval 1 0 ![1] ![-1] s = cos s` yields Cesàro average `1 ≠ 0` in `\label{Apav}`. -/
theorem qpp_neg_freq_erratum_counterexample :
    ∃ (Ω : ℝ) (amps : Fin 1 → ℂ) (freqs : Fin 1 → ℝ),
      0 < Ω ∧ (∀ k, freqs k ≠ Ω) ∧
      Tendsto (fun T : ℝ ↦ (2 / T) • ∫ s in (0 : ℝ)..T,
        (rawQuasiperiodicEval Ω 0 amps freqs s : ℂ) *
          Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))) atTop (𝓝 1) ∧
      (1 : ℂ) ≠ 0 := by
  refine ⟨1, ![1], ![-1], one_pos, fun k ↦ by fin_cases k; norm_num, ?_, one_ne_zero⟩
  have hid : ∀ s : ℝ, (2 : ℂ) * (rawQuasiperiodicEval 1 0 ![1] ![-1] s : ℂ) *
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ)) =
      1 + Complex.exp (2 * Complex.I * (s : ℂ)) := fun s ↦ by
    have hre : (rawQuasiperiodicEval 1 0 ![1] ![-1] s : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (s : ℂ)) +
          Complex.exp (-Complex.I * (s : ℂ))) := by
      rw [rawQuasiperiodicEval_def, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero]
      rw [zero_mul, zero_add, one_mul,
        show -Complex.I * ((-1 : ℝ) : ℂ) * (s : ℂ) = Complex.I * (s : ℂ) by push_cast; ring,
        cexp_I_eq s, cexp_neg_I_eq s]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero]
      push_cast; ring
    rw [hre, Complex.ofReal_one, mul_one,
      show (2 : ℂ) * ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (s : ℂ)) +
          Complex.exp (-Complex.I * (s : ℂ)))) * Complex.exp (Complex.I * (s : ℂ)) =
        Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) +
          Complex.exp (-Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) by ring,
      ← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * (s : ℂ) + Complex.I * (s : ℂ) = 0 by ring, Complex.exp_zero,
      show Complex.I * (s : ℂ) + Complex.I * (s : ℂ) = 2 * Complex.I * (s : ℂ) by ring]
    ring
  let F : ℝ → ℂ := fun s ↦ (s : ℂ) + (-Complex.I / 2) * Complex.exp (2 * Complex.I * (s : ℂ))
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (1 + Complex.exp (2 * Complex.I * (s : ℂ))) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
    have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * Complex.I * (τ : ℂ)) (2 * Complex.I) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul (2 * Complex.I))
    refine (h1.add ((h2.cexp).const_mul (-Complex.I / 2))).congr_deriv ?_
    calc 1 + (-Complex.I / 2) * (Complex.exp (2 * Complex.I * (s : ℂ)) * (2 * Complex.I))
        = 1 + (-(Complex.I * Complex.I)) * Complex.exp (2 * Complex.I * (s : ℂ)) := by ring
      _ = 1 + Complex.exp (2 * Complex.I * (s : ℂ)) := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hcont : Continuous fun s : ℝ ↦ 1 + Complex.exp (2 * Complex.I * (s : ℂ)) := by fun_prop
  have hint_eq (T : ℝ) : (2 / T) • ∫ s in (0 : ℝ)..T,
      (rawQuasiperiodicEval 1 0 ![1] ![-1] s : ℂ) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ)) =
      (1 / T) • (F T - F 0) := by
    have heq : (fun s : ℝ ↦ (rawQuasiperiodicEval 1 0 ![1] ![-1] s : ℂ) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ (1 / 2 : ℂ) * (1 + Complex.exp (2 * Complex.I * (s : ℂ))) := by
      funext s; rw [← hid s]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (hcont.intervalIntegrable 0 T)]
    simp only [Complex.real_smul]; push_cast; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨2 / ε, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (div_pos two_pos hε) hT
  rw [hint_eq T, dist_eq_norm]
  have hsub : (1 / T) • (F T - F 0) - 1 =
      (1 / T) • ((-Complex.I / 2) * (Complex.exp (2 * Complex.I * (T : ℂ)) - 1)) := by
    dsimp [F]; simp only [mul_zero, Complex.exp_zero, zero_add, mul_one]
    push_cast; field_simp [hT_pos.ne']; ring
  have hexp_n : ‖Complex.exp (2 * Complex.I * (T : ℂ))‖ = 1 := by
    rw [show 2 * Complex.I * (T : ℂ) = ((2 * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hT_pos.le), norm_mul]
  have hI2 : ‖-Complex.I / 2‖ = 1 / 2 := by rw [norm_div, norm_neg, Complex.norm_I]; norm_num
  have hsub_n : ‖Complex.exp (2 * Complex.I * (T : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hexp_n, norm_one]; norm_num)
  calc (1 / T) * (‖-Complex.I / 2‖ * ‖Complex.exp (2 * Complex.I * (T : ℂ)) - 1‖)
      ≤ (1 / T) * ((1 / 2) * 2) := by rw [hI2]; gcongr
    _ = 1 / T := by ring
    _ < ε := by
        rw [div_lt_iff₀ hT_pos]
        calc (1 : ℝ) < 2 := one_lt_two
          _ = ε * (2 / ε) := by field_simp [hε.ne']
          _ ≤ ε * T := mul_le_mul_of_nonneg_left hT hε.le

/-- Counterexample witnessing that `|j(t)| ≤ ϰ = p * ω` in Appendix A (line 2021 of
`arXiv:2603.17888v5`) fails when `p < 0` (the sharp bound is `|j(t)| ≤ |p| * ω = |ϰ|`). -/
theorem current_neg_p_erratum_counterexample :
    ∃ (P : MBEParams) (C₁ C₂ : ℂ),
      P.p < 0 ∧ ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1 ∧
      |current P C₁ C₂| = |P.vka| ∧ ¬ |current P C₁ C₂| ≤ P.vka := by
  let P : MBEParams :=
    { Ω := 1, ω₁ := 0, ω₂ := 1, γ := 1, c := 1, hbar := 1, p := -1,
      hΩ := one_pos, hω := zero_lt_one, hγ := one_pos, hc := one_pos, hhbar := one_pos }
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hinv_sq : r ^ 2 = 1 / 2 := by
    dsimp [r]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm : ‖(r : ℂ)‖ ^ 2 + ‖Complex.I * (r : ℂ)‖ ^ 2 = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hinv_sq]
    norm_num
  have hv : P.vka = -1 := by simp [MBEParams.vka_def, MBEParams.ω_def, P]
  refine ⟨P, (r : ℂ), Complex.I * (r : ℂ), by norm_num [P], hnorm, ?_, ?_⟩
  · have him : (starRingEnd ℂ (r : ℂ) * (Complex.I * (r : ℂ))).im = 1 / 2 := by
      simp only [Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        one_mul]
      rw [zero_add, ← sq, hinv_sq]
    have hval : current P (r : ℂ) (Complex.I * (r : ℂ)) = -1 := by
      rw [current_def, hv, him]; norm_num
    rw [hval, hv]
  · intro hle
    have : (0 : ℝ) ≤ -1 := le_trans (abs_nonneg (current P (r : ℂ) (Complex.I * (r : ℂ))))
      (hle.trans hv.le)
    norm_num at this

end TripleResonanceAndErrata

end Papers.arxiv_2603_17888
