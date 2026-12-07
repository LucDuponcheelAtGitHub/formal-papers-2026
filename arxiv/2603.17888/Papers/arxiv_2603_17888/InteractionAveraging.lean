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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KBM Averaging Decompositions, Cesàro Limits, and $O(p)$ Order Bounds

Formalization of Sections 3 (`\ref{fga}`), 4.3, and 6.1 (`\ref{KBM}`, `\ref{KBM2}`) of
A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations:
pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **Trigonometric decompositions & Cesàro limits (`\ref{fga}`, `\ref{avrnr2}`)**:
   explicit decomposition of `northIntField - avgResField`, `southIntField - avgSouthField`,
   `sphereIntField - avgSphereField`, and non-resonant `northIntF - avgNonResF` as finite
   trigonometric sums with nonzero frequencies over `IntTrigIdx`, yielding Cesàro convergence.
2. **KBM vector fields and $O(p)$ order bounds (`\ref{KBM}`, `\ref{KBM2}`)**:
   `ODE.IsKBMVectorFieldOn` on arbitrary bounded regions, uniform `ODE.HasKBMOrderBound`
   with order $O(p)$ across `MBEParams.withRatio p r` at fixed `r > 0`, and the concrete resonant
   witness `unitResonant_twoTone_averaging_witness`.

## Main declarations

- **Trigonometric decompositions & Cesàro limits**: `intNorthTrigA`, `intNorthTrigB`,
  `northIntField_sub_avgResField_eq_trigSum`, `southIntField_sub_avgSouthField_eq_trigSum`,
  `intSphereTrigA`, `intSphereTrigB`, `sphereIntField_sub_avgSphereField_eq_trigSum`,
  `northIntF_sub_avgNonResF_eq_trigSum`, `tendsto_cesaro_northIntField`,
  `tendsto_cesaro_southIntField`, `tendsto_cesaro_sphereIntField`,
  `tendsto_cesaro_northIntF_nonRes`.
- **KBM, $O(p)$ order bounds, & witness**: `isKBMVectorFieldOn_northIntField`,
  `isKBMVectorFieldOn_southIntField`, `isKBMVectorFieldOn_sphereIntField`,
  `isKBMVectorFieldOn_sphereIntField_on_sphere`, `exists_hasKBMOrderBound_northIntField_withRatio`,
  `exists_hasKBMOrderBound_southIntField_withRatio`,
  `exists_hasKBMOrderBound_sphereIntField_withRatio`,
  `exists_hasKBMOrderBound_sphereIntField_on_sphere_withRatio`,
  `unitResonant_twoTone_averaging_witness`.

## Source correspondence

- `\label{fga}`, `\label{avrnr2}`: `tendsto_cesaro_northIntField`,
  `tendsto_cesaro_southIntField`, `tendsto_cesaro_sphereIntField`,
  `tendsto_cesaro_northIntF_nonRes`.
- `\label{KBM}`, `\label{KBM2}`: `isKBMVectorFieldOn_northIntField`,
  `isKBMVectorFieldOn_southIntField`, `isKBMVectorFieldOn_sphereIntField`,
  `exists_hasKBMOrderBound_northIntField_withRatio`,
  `exists_hasKBMOrderBound_southIntField_withRatio`,
  `exists_hasKBMOrderBound_sphereIntField_withRatio`.

## Formalization Notes

None (uses the corrected `\ref{ItS1s}` South Pole sign from `HopfReduction`).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

section TrigonometricAveraging

private lemma tendsto_cesaro_of_isKBMVectorFieldOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {v : ℝ → F → F} {vbar : F → F} {y : F}
    (hkbm : ODE.IsKBMVectorFieldOn v vbar {y}) (hcont : Continuous (fun s ↦ v s y)) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, v s y) atTop (𝓝 (vbar y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀, hbd⟩ := hkbm (ε / 2) (half_pos hε)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := hT₀.trans_le hT
  have hsub : ((1 / T) • ∫ s in (0 : ℝ)..T, v s y) - vbar y =
      (1 / T) • ∫ s in (0 : ℝ)..T, (v s y - vbar y) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, one_div,
      inv_mul_cancel₀ hT_pos.ne', one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hT_pos.le)]
  exact (hbd T hT y (mem_singleton y)).trans_lt (half_lt_self hε)

private lemma cexp_I_mul_eq_cos_add_I_sin (r t : ℝ) :
    Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) =
      (Real.cos (r * t) : ℂ) + Complex.I * (Real.sin (r * t) : ℂ) := by
  rw [show Complex.I * (r : ℂ) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_neg_I_mul_eq (r t : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ)) =
      (Real.cos (r * t) : ℂ) - Complex.I * (Real.sin (r * t) : ℂ) := by
  rw [show -Complex.I * (r : ℂ) * (t : ℂ) = (((-(r * t) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_I_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_neg_I_eq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have h := cexp_neg_I_mul_eq θ 1; rw [mul_one, Complex.ofReal_one, mul_one] at h; exact h

private lemma re_cexp_neg_eq (θ : ℝ) (W : ℂ) :
    (((Complex.exp (-Complex.I * (θ : ℂ)) * W).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * W +
        Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ W) := by
  rw [cexp_neg_I_eq θ, cexp_I_eq θ]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im] <;> ring

/-! #### Explicit Trigonometric Coefficient Builders & Decompositions -/

private lemma neg_I_exp_mul_im_exp_neg (θ : ℝ) (z : ℂ) :
    -Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
        (((Complex.exp (-Complex.I * (θ : ℂ)) * z).im : ℝ) : ℂ) =
      -(1 / 2 : ℂ) * z + (Real.cos (2 * θ) • ((1 / 2 : ℂ) * starRingEnd ℂ z) +
        Real.sin (2 * θ) • ((Complex.I / 2) * starRingEnd ℂ z)) := by
  rw [cexp_neg_I_eq θ, cexp_I_eq θ, Real.cos_two_mul, Real.sin_two_mul]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.real_smul, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  · linear_combination -z.re * Real.sin_sq_add_cos_sq θ
  · ring

private lemma cexp_mul_cexp_add_eq (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma neg_exp_mul_re_exp_neg_nonres (ψ θ : ℝ) (A Q : ℂ) :
    -(((Complex.exp (-Complex.I * (ψ : ℂ)) * A).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (-2 * Complex.I * (θ : ℂ)) * Q ^ 2 + 1) =
      (Real.cos (ψ + θ) • (-(1 / 2 : ℂ) * (starRingEnd ℂ A + A * Q ^ 2)) +
        Real.sin (ψ + θ) • (-(Complex.I / 2) * (starRingEnd ℂ A - A * Q ^ 2))) +
      (Real.cos (ψ - θ) • (-(1 / 2 : ℂ) * (A + starRingEnd ℂ A * Q ^ 2)) +
        Real.sin (ψ - θ) • ((Complex.I / 2) * (A - starRingEnd ℂ A * Q ^ 2))) := by
  have he1 : Complex.exp (-Complex.I * (ψ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((-(ψ - θ) : ℝ) : ℂ)) := by
    rw [show -Complex.I * (ψ : ℂ) = Complex.I * ((-ψ : ℝ) : ℂ) by push_cast; ring,
      cexp_mul_cexp_add_eq]; congr 2; push_cast; ring
  have he2 := cexp_mul_cexp_add_eq ψ θ
  have he3 : Complex.exp (Complex.I * ((-(ψ - θ) : ℝ) : ℂ)) *
      Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((-(ψ + θ) : ℝ) : ℂ)) := by
    rw [show -2 * Complex.I * (θ : ℂ) = Complex.I * ((-2 * θ : ℝ) : ℂ) by push_cast; ring,
      cexp_mul_cexp_add_eq]; congr 2; push_cast; ring
  have he4 : Complex.exp (Complex.I * ((ψ + θ : ℝ) : ℂ)) *
      Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((ψ - θ : ℝ) : ℂ)) := by
    rw [show -2 * Complex.I * (θ : ℂ) = Complex.I * ((-2 * θ : ℝ) : ℂ) by push_cast; ring,
      cexp_mul_cexp_add_eq]; congr 2; push_cast; ring
  rw [re_cexp_neg_eq ψ A]
  calc -((1 / 2 : ℂ) * (Complex.exp (-Complex.I * (ψ : ℂ)) * A +
          Complex.exp (Complex.I * (ψ : ℂ)) * starRingEnd ℂ A)) *
        Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (-2 * Complex.I * (θ : ℂ)) * Q ^ 2 + 1)
      = -(1 / 2 : ℂ) * (Complex.exp (Complex.I * ((-(ψ - θ) : ℝ) : ℂ)) * A +
          Complex.exp (Complex.I * ((ψ + θ : ℝ) : ℂ)) * starRingEnd ℂ A) *
          (Complex.exp (-2 * Complex.I * (θ : ℂ)) * Q ^ 2 + 1) := by
        rw [← he1, ← he2]; ring
    _ = -(1 / 2 : ℂ) * (Complex.exp (Complex.I * ((-(ψ + θ) : ℝ) : ℂ)) * A * Q ^ 2 +
          Complex.exp (Complex.I * ((ψ - θ : ℝ) : ℂ)) * starRingEnd ℂ A * Q ^ 2 +
          Complex.exp (Complex.I * ((-(ψ - θ) : ℝ) : ℂ)) * A +
          Complex.exp (Complex.I * ((ψ + θ : ℝ) : ℂ)) * starRingEnd ℂ A) := by
        rw [← he3, ← he4]; ring
    _ = _ := by
        rw [show Complex.I * ((-(ψ + θ) : ℝ) : ℂ) = -Complex.I * ((ψ + θ : ℝ) : ℂ) by
            push_cast; ring, show Complex.I * ((-(ψ - θ) : ℝ) : ℂ) = -Complex.I * ((ψ - θ : ℝ) : ℂ)
            by push_cast; ring, cexp_I_eq (ψ + θ), cexp_neg_I_eq (ψ + θ),
          cexp_I_eq (ψ - θ), cexp_neg_I_eq (ψ - θ)]
        simp only [Complex.real_smul]; ring

private lemma neg_exp_mul_re_exp_neg_res (θ : ℝ) (W Q : ℂ) :
    -(((Complex.exp (-Complex.I * (θ : ℂ)) * W).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (-2 * Complex.I * (θ : ℂ)) * Q ^ 2 + 1) =
      -(1 / 2 : ℂ) * (W + starRingEnd ℂ W * Q ^ 2) +
        (Real.cos (2 * θ) • (-(1 / 2 : ℂ) * (starRingEnd ℂ W + W * Q ^ 2)) +
          Real.sin (2 * θ) • (-(Complex.I / 2) * (starRingEnd ℂ W - W * Q ^ 2))) := by
  have h := neg_exp_mul_re_exp_neg_nonres θ θ W Q
  rw [show θ + θ = 2 * θ by ring, sub_self, Real.cos_zero, Real.sin_zero, zero_smul, add_zero,
    one_smul] at h
  rw [h]; simp only [Complex.real_smul]; ring

/-- Cosine coefficient `a_i` for `northIntField - avgResField`. -/
noncomputable def intNorthTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × ℂ → ℂ × ℂ
  | Sum.inl () => fun Y ↦
      (((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 2 : ℝ) : ℂ) * (starRingEnd ℂ Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
       -((P.b₁ / 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (Y.1 + pumping.resAmp) + (Y.1 + pumping.resAmp) * Y.2 ^ 2))
  | Sum.inr (Sum.inl k) => fun Y ↦
      (0, -((P.b₁ / 2 : ℝ) : ℂ) * (starRingEnd ℂ (pumping.amps k) + pumping.amps k * Y.2 ^ 2))
  | Sum.inr (Sum.inr k) => fun Y ↦
      (0, -((P.b₁ / 2 : ℝ) : ℂ) * (pumping.amps k + starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2))
@[simp, grind =] lemma intNorthTrigA_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (Y : ℂ × ℂ) : intNorthTrigA P pumping (Sum.inl ()) Y =
      (((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 2 : ℝ) : ℂ) * (starRingEnd ℂ Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
       -((P.b₁ / 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (Y.1 + pumping.resAmp) + (Y.1 + pumping.resAmp) * Y.2 ^ 2)) := rfl
@[simp, grind =] lemma intNorthTrigA_inr_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × ℂ) : intNorthTrigA P pumping (Sum.inr (Sum.inl k)) Y =
      (0, -((P.b₁ / 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (pumping.amps k) + pumping.amps k * Y.2 ^ 2)) := rfl
@[simp, grind =] lemma intNorthTrigA_inr_inr (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × ℂ) : intNorthTrigA P pumping (Sum.inr (Sum.inr k)) Y =
      (0, -((P.b₁ / 2 : ℝ) : ℂ) *
        (pumping.amps k + starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2)) := rfl

/-- Sine coefficient `b_i` for `northIntField - avgResField`. -/
noncomputable def intNorthTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × ℂ → ℂ × ℂ
  | Sum.inl () => fun Y ↦
      (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
       -(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
          (starRingEnd ℂ (Y.1 + pumping.resAmp) - (Y.1 + pumping.resAmp) * Y.2 ^ 2))
  | Sum.inr (Sum.inl k) => fun Y ↦
      (0, -(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
        (starRingEnd ℂ (pumping.amps k) - pumping.amps k * Y.2 ^ 2))
  | Sum.inr (Sum.inr k) => fun Y ↦
      (0, (Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
        (pumping.amps k - starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2))
@[simp, grind =] lemma intNorthTrigB_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (Y : ℂ × ℂ) : intNorthTrigB P pumping (Sum.inl ()) Y =
      (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
       -(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
          (starRingEnd ℂ (Y.1 + pumping.resAmp) - (Y.1 + pumping.resAmp) * Y.2 ^ 2)) := rfl
@[simp, grind =] lemma intNorthTrigB_inr_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × ℂ) : intNorthTrigB P pumping (Sum.inr (Sum.inl k)) Y =
      (0, -(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
        (starRingEnd ℂ (pumping.amps k) - pumping.amps k * Y.2 ^ 2)) := rfl
@[simp, grind =] lemma intNorthTrigB_inr_inr (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × ℂ) : intNorthTrigB P pumping (Sum.inr (Sum.inr k)) Y =
      (0, (Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
        (pumping.amps k - starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2)) := rfl

/-- Exact trigonometric sum decomposition of `northIntField - avgResField` (`P.Ω = P.ω`). -/
theorem northIntField_sub_avgResField_eq_trigSum {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (t : ℝ) (Y : ℂ × ℂ) :
    northIntField P pumping.eval t Y = avgResField P pumping.resAmp Y +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • intNorthTrigA P pumping i Y +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • intNorthTrigB P pumping i Y) := by
  have h1 : northIntF P t Y.1 Y.2 = avgResF P Y.1 Y.2 +
      (Real.cos (2 * P.Ω * t) • (intNorthTrigA P pumping (Sum.inl ()) Y).1 +
        Real.sin (2 * P.Ω * t) • (intNorthTrigB P pumping (Sum.inl ()) Y).1) := by
    rw [northIntF_def, avgResF_def, ← hres]
    have hu : (((rotComplex P.Ω (-t) Y.2).im / (‖Y.2‖ ^ 2 + 1) : ℝ) : ℂ) =
        (((rotComplex P.Ω (-t) (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))).im : ℝ) : ℂ) := by
      simp only [rotComplex_def, mul_div_assoc', Complex.div_ofReal_im]
    rw [hu]; simp only [rotComplex_def]
    rw [show Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ) = -Complex.I * ((P.Ω * t : ℝ) : ℂ) by
        push_cast; ring,
      show Complex.I * (P.Ω : ℂ) * (t : ℂ) = Complex.I * ((P.Ω * t : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
          ((P.γ₁ : ℂ) * ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.1).im : ℂ) -
            (P.vka₁ : ℂ) * ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
              (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))).im : ℂ)) =
        (P.γ₁ : ℂ) * (-Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
            ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.1).im : ℂ)) -
          (P.vka₁ : ℂ) * (-Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
            ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
              (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))).im : ℂ)) by ring,
      neg_I_exp_mul_im_exp_neg (P.Ω * t) Y.1,
      neg_I_exp_mul_im_exp_neg (P.Ω * t) (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))]
    have hconj : starRingEnd ℂ (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)) =
        starRingEnd ℂ Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ) := by simp [map_div₀]
    rw [hconj]; simp only [intNorthTrigA, intNorthTrigB, Complex.real_smul]; push_cast; ring
  have h2 : northIntG P pumping.eval t Y.1 Y.2 = avgResG P pumping.resAmp Y.1 Y.2 +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • (intNorthTrigA P pumping i Y).2 +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • (intNorthTrigB P pumping i Y).2) := by
    rw [northIntG_def, avgResG_eq_neg_conj_sq, ← hres]
    have hφ : (((rotComplex P.Ω (-t) Y.1).re + pumping.eval t : ℝ) : ℂ) =
        (((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * (Y.1 + pumping.resAmp)).re : ℝ) : ℂ) +
        ∑ k, (((Complex.exp (-Complex.I * ((pumping.freqs k * t : ℝ) : ℂ)) * pumping.amps k).re :
          ℝ) : ℂ) := by
      rw [rotComplex_def, QuasiperiodicPumping.eval_def, Complex.add_re, Complex.re_sum]
      simp only [show Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ) = -Complex.I * ((P.Ω * t : ℝ) : ℂ)
        by push_cast; ring, show -Complex.I * (P.Ω : ℂ) * (t : ℂ) =
        -Complex.I * ((P.Ω * t : ℝ) : ℂ) by push_cast; ring,
        show ∀ r : ℝ, -Complex.I * (r : ℂ) * (t : ℂ) =
        -Complex.I * ((r * t : ℝ) : ℂ) by intro r; push_cast; ring]
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum, ← add_assoc,
        show (pumping.resAmp * Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ))).re =
          (Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * pumping.resAmp).re by rw [mul_comm],
        ← Complex.ofReal_add, ← Complex.add_re, ← mul_add]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm (pumping.amps k) _]
    rw [hφ, show -(P.b₁ : ℂ) * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
        ((((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * (Y.1 + pumping.resAmp)).re : ℝ) : ℂ) +
          ∑ k, (((Complex.exp (-Complex.I * ((pumping.freqs k * t : ℝ) : ℂ)) * pumping.amps k).re :
            ℝ) : ℂ)) * (Complex.exp (-2 * Complex.I * (P.Ω : ℂ) * (t : ℂ)) * Y.2 ^ 2 + 1) =
        (P.b₁ : ℂ) * (-(((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
            (Y.1 + pumping.resAmp)).re : ℝ) : ℂ) * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
          (Complex.exp (-2 * Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.2 ^ 2 + 1)) +
        ∑ k, (P.b₁ : ℂ) * (-(((Complex.exp (-Complex.I * ((pumping.freqs k * t : ℝ) : ℂ)) *
            pumping.amps k).re : ℝ) : ℂ) * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
          (Complex.exp (-2 * Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.2 ^ 2 + 1)) by
      rw [mul_assoc _ (_ + _) _, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]; congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring]
    rw [neg_exp_mul_re_exp_neg_res (P.Ω * t) (Y.1 + pumping.resAmp) Y.2]
    simp only [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
      intTrigFreq_inl, intTrigFreq_inr_inl, intTrigFreq_inr_inr,
      intNorthTrigA, intNorthTrigB, Finset.sum_add_distrib]
    have hsum : ∑ k : Fin pumping.numFreqs, (P.b₁ : ℂ) * (-(((Complex.exp (-Complex.I *
        ((pumping.freqs k * t : ℝ) : ℂ)) * pumping.amps k).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
        (Complex.exp (-2 * Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.2 ^ 2 + 1)) =
        ∑ k, Real.cos ((pumping.freqs k + P.Ω) * t) •
          (-((P.b₁ / 2 : ℝ) : ℂ) * (starRingEnd ℂ (pumping.amps k) + pumping.amps k * Y.2 ^ 2)) +
        ∑ k, Real.sin ((pumping.freqs k + P.Ω) * t) • (-(Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
            (starRingEnd ℂ (pumping.amps k) - pumping.amps k * Y.2 ^ 2)) +
        (∑ k, Real.cos ((pumping.freqs k - P.Ω) * t) • (-((P.b₁ / 2 : ℝ) : ℂ) *
            (pumping.amps k + starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2)) +
        ∑ k, Real.sin ((pumping.freqs k - P.Ω) * t) • ((Complex.I * ((P.b₁ / 2 : ℝ) : ℂ)) *
            (pumping.amps k - starRingEnd ℂ (pumping.amps k) * Y.2 ^ 2))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_exp_mul_re_exp_neg_nonres (pumping.freqs k * t) (P.Ω * t) (pumping.amps k) Y.2]
      simp only [Complex.real_smul, show pumping.freqs k * t + P.Ω * t = (pumping.freqs k + P.Ω) * t
        by ring, show pumping.freqs k * t - P.Ω * t = (pumping.freqs k - P.Ω) * t by ring]
      push_cast; ring
    rw [hsum]; simp only [Complex.real_smul]; push_cast; ring
  refine Prod.ext ?_
    (by simpa [northIntField_def, avgResField_def, Prod.snd_add, Prod.snd_sum] using h2)
  rw [northIntField_def, avgResField_def, h1]
  simp only [Prod.fst_add, Prod.fst_sum, Fintype.sum_sum_type, Fintype.univ_punit,
    Finset.sum_singleton, Prod.smul_fst, intTrigFreq_inl, intTrigFreq_inr_inl,
    intTrigFreq_inr_inr, intNorthTrigA, intNorthTrigB, smul_zero,
    add_zero, Finset.sum_const_zero]

/-- Exact trigonometric sum decomposition of `southIntField - avgSouthField` (`P.Ω = P.ω`). -/
theorem southIntField_sub_avgSouthField_eq_trigSum {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (t : ℝ) (Y : ℂ × ℂ) :
    southIntField P pumping.eval t Y = avgSouthField P pumping.resAmp Y +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) •
            ((intNorthTrigA P pumping i Y).1, -(intNorthTrigA P pumping i Y).2) +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) •
            ((intNorthTrigB P pumping i Y).1, -(intNorthTrigB P pumping i Y).2)) := by
  have h := northIntField_sub_avgResField_eq_trigSum hres pumping t Y
  refine Prod.ext (by
    simpa [southIntField_def, avgSouthField_def, northIntField_def, avgResField_def,
    Prod.fst_add, Prod.fst_sum] using congrArg Prod.fst h) ?_
  have h2 := congrArg (fun z : ℂ × ℂ ↦ -z.2) h
  simpa only [southIntField_def, avgSouthField_def, northIntField_def, avgResField_def,
    Prod.snd_add, Prod.snd_sum,
    Prod.smul_snd, neg_add, ← Finset.sum_neg_distrib, smul_neg] using h2

/-- Cosine coefficient `a_i` for `sphereIntField - avgSphereField`. -/
noncomputable def intSphereTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ × EuclideanSpace ℝ (Fin 3)
  | Sum.inl () => fun Y ↦
      (((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 4 : ℝ) : ℂ) * ((Y.2 0 : ℂ) - Complex.I * (Y.2 1 : ℂ)),
       WithLp.toLp 2 ![P.b₁ * (Y.1.re + pumping.resAmp.re) * Y.2 2,
         -P.b₁ * (Y.1.im + pumping.resAmp.im) * Y.2 2,
         -P.b₁ * ((Y.1.re + pumping.resAmp.re) * Y.2 0 - (Y.1.im + pumping.resAmp.im) * Y.2 1)])
  | Sum.inr (Sum.inl k) => fun Y ↦
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).re * Y.2 2, -P.b₁ * (pumping.amps k).im * Y.2 2,
        -P.b₁ * ((pumping.amps k).re * Y.2 0 - (pumping.amps k).im * Y.2 1)])
  | Sum.inr (Sum.inr k) => fun Y ↦
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).re * Y.2 2, P.b₁ * (pumping.amps k).im * Y.2 2,
        -P.b₁ * ((pumping.amps k).re * Y.2 0 + (pumping.amps k).im * Y.2 1)])
@[simp, grind =] lemma intSphereTrigA_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (Y : ℂ × EuclideanSpace ℝ (Fin 3)) : intSphereTrigA P pumping (Sum.inl ()) Y =
      (((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 4 : ℝ) : ℂ) * ((Y.2 0 : ℂ) - Complex.I * (Y.2 1 : ℂ)),
       WithLp.toLp 2 ![P.b₁ * (Y.1.re + pumping.resAmp.re) * Y.2 2,
         -P.b₁ * (Y.1.im + pumping.resAmp.im) * Y.2 2,
         -P.b₁ * ((Y.1.re + pumping.resAmp.re) * Y.2 0 -
           (Y.1.im + pumping.resAmp.im) * Y.2 1)]) := rfl
@[simp, grind =] lemma intSphereTrigA_inr_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    intSphereTrigA P pumping (Sum.inr (Sum.inl k)) Y =
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).re * Y.2 2, -P.b₁ * (pumping.amps k).im * Y.2 2,
        -P.b₁ * ((pumping.amps k).re * Y.2 0 - (pumping.amps k).im * Y.2 1)]) := rfl
@[simp, grind =] lemma intSphereTrigA_inr_inr (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    intSphereTrigA P pumping (Sum.inr (Sum.inr k)) Y =
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).re * Y.2 2, P.b₁ * (pumping.amps k).im * Y.2 2,
        -P.b₁ * ((pumping.amps k).re * Y.2 0 + (pumping.amps k).im * Y.2 1)]) := rfl

/-- Sine coefficient `b_i` for `sphereIntField - avgSphereField`. -/
noncomputable def intSphereTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω) :
    IntTrigIdx pumping.numFreqs → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ × EuclideanSpace ℝ (Fin 3)
  | Sum.inl () => fun Y ↦
      (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 4 : ℝ) : ℂ) * Complex.I * ((Y.2 0 : ℂ) - Complex.I * (Y.2 1 : ℂ)),
       WithLp.toLp 2 ![P.b₁ * (Y.1.im + pumping.resAmp.im) * Y.2 2,
         P.b₁ * (Y.1.re + pumping.resAmp.re) * Y.2 2,
         -P.b₁ * ((Y.1.im + pumping.resAmp.im) * Y.2 0 + (Y.1.re + pumping.resAmp.re) * Y.2 1)])
  | Sum.inr (Sum.inl k) => fun Y ↦
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).im * Y.2 2, P.b₁ * (pumping.amps k).re * Y.2 2,
        -P.b₁ * ((pumping.amps k).im * Y.2 0 + (pumping.amps k).re * Y.2 1)])
  | Sum.inr (Sum.inr k) => fun Y ↦
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).im * Y.2 2, -P.b₁ * (pumping.amps k).re * Y.2 2,
        -P.b₁ * ((pumping.amps k).im * Y.2 0 - (pumping.amps k).re * Y.2 1)])
@[simp, grind =] lemma intSphereTrigB_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (Y : ℂ × EuclideanSpace ℝ (Fin 3)) : intSphereTrigB P pumping (Sum.inl ()) Y =
      (((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ Y.1 -
          ((P.vka₁ / 4 : ℝ) : ℂ) * Complex.I * ((Y.2 0 : ℂ) - Complex.I * (Y.2 1 : ℂ)),
       WithLp.toLp 2 ![P.b₁ * (Y.1.im + pumping.resAmp.im) * Y.2 2,
         P.b₁ * (Y.1.re + pumping.resAmp.re) * Y.2 2,
         -P.b₁ * ((Y.1.im + pumping.resAmp.im) * Y.2 0 +
           (Y.1.re + pumping.resAmp.re) * Y.2 1)]) := rfl
@[simp, grind =] lemma intSphereTrigB_inr_inl (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    intSphereTrigB P pumping (Sum.inr (Sum.inl k)) Y =
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).im * Y.2 2, P.b₁ * (pumping.amps k).re * Y.2 2,
        -P.b₁ * ((pumping.amps k).im * Y.2 0 + (pumping.amps k).re * Y.2 1)]) := rfl
@[simp, grind =] lemma intSphereTrigB_inr_inr (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (k : Fin pumping.numFreqs) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    intSphereTrigB P pumping (Sum.inr (Sum.inr k)) Y =
      (0, WithLp.toLp 2 ![P.b₁ * (pumping.amps k).im * Y.2 2, -P.b₁ * (pumping.amps k).re * Y.2 2,
        -P.b₁ * ((pumping.amps k).im * Y.2 0 - (pumping.amps k).re * Y.2 1)]) := rfl

@[simp, grind =] lemma withRatio_intSphereTrigA (P : MBEParams)
    (pumping : QuasiperiodicPumping P.Ω) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r') :
    intSphereTrigA (P.withRatio p' r' hp' hr') pumping =
      intSphereTrigA (P.withRatio 1 r' one_pos hr') pumping := by
  funext i Y; rcases i with u | (k | k) <;> [cases u; skip; skip] <;> simp [intSphereTrigA]

@[simp, grind =] lemma withRatio_intSphereTrigB (P : MBEParams)
    (pumping : QuasiperiodicPumping P.Ω) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r') :
    intSphereTrigB (P.withRatio p' r' hp' hr') pumping =
      intSphereTrigB (P.withRatio 1 r' one_pos hr') pumping := by
  funext i Y; rcases i with u | (k | k) <;> [cases u; skip; skip] <;> simp [intSphereTrigB]

private lemma sphere_re_mul_cos_sin {Ω : ℝ} (pumping : QuasiperiodicPumping Ω) (t : ℝ) (z : ℂ) :
    2 * ((rotComplex Ω (-t) z).re + pumping.eval t) * Real.cos (Ω * t) =
      ((z.re + pumping.resAmp.re) * (1 + Real.cos (2 * Ω * t)) +
        (z.im + pumping.resAmp.im) * Real.sin (2 * Ω * t)) +
      ∑ k, (((pumping.amps k).re * Real.cos ((pumping.freqs k + Ω) * t) +
        (pumping.amps k).im * Real.sin ((pumping.freqs k + Ω) * t)) +
        ((pumping.amps k).re * Real.cos ((pumping.freqs k - Ω) * t) +
        (pumping.amps k).im * Real.sin ((pumping.freqs k - Ω) * t))) ∧
    2 * ((rotComplex Ω (-t) z).re + pumping.eval t) * Real.sin (Ω * t) =
      ((z.im + pumping.resAmp.im) * (1 - Real.cos (2 * Ω * t)) +
        (z.re + pumping.resAmp.re) * Real.sin (2 * Ω * t)) +
      ∑ k, ((-(pumping.amps k).im * Real.cos ((pumping.freqs k + Ω) * t) +
        (pumping.amps k).re * Real.sin ((pumping.freqs k + Ω) * t)) +
        ((pumping.amps k).im * Real.cos ((pumping.freqs k - Ω) * t) -
        (pumping.amps k).re * Real.sin ((pumping.freqs k - Ω) * t))) := by
  have hc (r : ℝ) (w : ℂ) : (Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ)) * w).re =
      w.re * Real.cos (r * t) + w.im * Real.sin (r * t) := by
    rw [cexp_neg_I_mul_eq r t]; simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hφ : (rotComplex Ω (-t) z).re + pumping.eval t =
      ((z + pumping.resAmp).re * Real.cos (Ω * t) + (z + pumping.resAmp).im * Real.sin (Ω * t)) +
      ∑ k, ((pumping.amps k).re * Real.cos (pumping.freqs k * t) +
        (pumping.amps k).im * Real.sin (pumping.freqs k * t)) := by
    rw [rotComplex_def, show Complex.I * (Ω : ℂ) * ((-t : ℝ) : ℂ) = -Complex.I * (Ω : ℂ) * (t : ℂ)
        by push_cast; ring, hc, QuasiperiodicPumping.eval_def, Complex.add_re, Complex.re_sum]
    simp_rw [mul_comm (pumping.amps _) _, mul_comm pumping.resAmp _, hc]
    simp only [Complex.add_re, Complex.add_im]; ring
  have hres_c : 2 * ((z + pumping.resAmp).re * Real.cos (Ω * t) +
      (z + pumping.resAmp).im * Real.sin (Ω * t)) * Real.cos (Ω * t) =
      (z.re + pumping.resAmp.re) * (1 + Real.cos (2 * Ω * t)) +
      (z.im + pumping.resAmp.im) * Real.sin (2 * Ω * t) := by
    rw [show 2 * Ω * t = Ω * t + Ω * t by ring, Real.cos_add, Real.sin_add]
    simp only [Complex.add_re, Complex.add_im]
    linear_combination (z.re + pumping.resAmp.re) * Real.sin_sq_add_cos_sq (Ω * t)
  have hres_s : 2 * ((z + pumping.resAmp).re * Real.cos (Ω * t) +
      (z + pumping.resAmp).im * Real.sin (Ω * t)) * Real.sin (Ω * t) =
      (z.im + pumping.resAmp.im) * (1 - Real.cos (2 * Ω * t)) +
      (z.re + pumping.resAmp.re) * Real.sin (2 * Ω * t) := by
    rw [show 2 * Ω * t = Ω * t + Ω * t by ring, Real.cos_add, Real.sin_add]
    simp only [Complex.add_re, Complex.add_im]
    linear_combination (z.im + pumping.resAmp.im) * Real.sin_sq_add_cos_sq (Ω * t)
  refine ⟨?_, ?_⟩
  · rw [hφ, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hres_c]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
  · rw [hφ, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hres_s]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring

/-- Exact trigonometric sum decomposition of `sphereIntField - avgSphereField` (`P.Ω = P.ω`). -/
theorem sphereIntField_sub_avgSphereField_eq_trigSum {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (t : ℝ) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    sphereIntField P pumping.eval t Y.1 Y.2 = avgSphereField P pumping.resAmp Y +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • intSphereTrigA P pumping i Y +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • intSphereTrigB P pumping i Y) := by
  have h1 : (sphereIntField P pumping.eval t Y.1 Y.2).1 = (avgSphereField P pumping.resAmp Y).1 +
      (Real.cos (2 * P.Ω * t) • (intSphereTrigA P pumping (Sum.inl ()) Y).1 +
        Real.sin (2 * P.Ω * t) • (intSphereTrigB P pumping (Sum.inl ()) Y).1) := by
    rw [sphereIntField_def, avgSphereField_def, ← hres]; dsimp only
    let Wz : ℂ := (Y.2 0 : ℂ) + Complex.I * (Y.2 1 : ℂ)
    have hWz : ((Real.cos (P.Ω * t) * Y.2 1 - Real.sin (P.Ω * t) * Y.2 0 : ℝ) : ℂ) =
        (((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Wz).im : ℝ) : ℂ) := by
      rw [cexp_neg_I_eq (P.Ω * t)]; simp only [Wz, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_sub, Complex.ofReal_mul]; push_cast; ring
    rw [hWz]; simp only [rotComplex_def]
    rw [show Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ) = -Complex.I * ((P.Ω * t : ℝ) : ℂ) by
        push_cast; ring,
      show Complex.I * (P.Ω : ℂ) * (t : ℂ) = Complex.I * ((P.Ω * t : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
          ((P.γ₁ : ℂ) * ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.1).im : ℂ) -
            ((P.vka₁ / 2 : ℝ) : ℂ) * ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
              Wz).im : ℂ)) =
        (P.γ₁ : ℂ) * (-Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
            ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Y.1).im : ℂ)) -
          ((P.vka₁ / 2 : ℝ) : ℂ) * (-Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
            ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * Wz).im : ℂ)) by ring,
      neg_I_exp_mul_im_exp_neg (P.Ω * t) Y.1, neg_I_exp_mul_im_exp_neg (P.Ω * t) Wz]
    have hcWz : starRingEnd ℂ Wz = (Y.2 0 : ℂ) - Complex.I * (Y.2 1 : ℂ) := by
      simp [Wz, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hcWz]; simp only [intSphereTrigA, intSphereTrigB, Complex.real_smul, Wz]; push_cast; ring
  have h2 : (sphereIntField P pumping.eval t Y.1 Y.2).2 = (avgSphereField P pumping.resAmp Y).2 +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • (intSphereTrigA P pumping i Y).2 +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • (intSphereTrigB P pumping i Y).2) := by
    obtain ⟨hc_mul, hs_mul⟩ := sphere_re_mul_cos_sin pumping t Y.1
    have v0 {a b c : ℝ} : ![a, b, c] ⟨0, by decide⟩ = a := rfl
    have v1 {a b c : ℝ} : ![a, b, c] ⟨1, by decide⟩ = b := rfl
    have v2 {a b c : ℝ} : ![a, b, c] ⟨2, by decide⟩ = c := rfl
    ext j
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, intTrigFreq_inl,
      intTrigFreq_inr_inl, intTrigFreq_inr_inr,
      Finset.sum_add_distrib]
    fin_cases j
    · dsimp only [sphereIntField_def, avgSphereField_def, intSphereTrigA, intSphereTrigB]
      rw [← hres]; change 2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
        Real.cos (P.Ω * t) * Y.2 2 = _
      rw [show 2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
          Real.cos (P.Ω * t) * Y.2 2 = P.b₁ * Y.2 2 *
          (2 * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) * Real.cos (P.Ω * t)) by ring,
        hc_mul, mul_add, Finset.mul_sum]; simp only [v0]
      calc _ = P.b₁ * Y.2 2 * ((Y.1.re + pumping.resAmp.re) * (1 + Real.cos (2 * P.Ω * t)) +
              (Y.1.im + pumping.resAmp.im) * Real.sin (2 * P.Ω * t)) +
            ∑ x, (Real.cos ((pumping.freqs x + P.Ω) * t) * (P.b₁ * (pumping.amps x).re * Y.2 2) +
              Real.cos ((pumping.freqs x - P.Ω) * t) * (P.b₁ * (pumping.amps x).re * Y.2 2) +
              Real.sin ((pumping.freqs x + P.Ω) * t) * (P.b₁ * (pumping.amps x).im * Y.2 2) +
              Real.sin ((pumping.freqs x - P.Ω) * t) * (P.b₁ * (pumping.amps x).im * Y.2 2)) := by
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib]; ring
    · dsimp only [sphereIntField_def, avgSphereField_def, intSphereTrigA, intSphereTrigB]
      rw [← hres]; change 2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
        Real.sin (P.Ω * t) * Y.2 2 = _
      rw [show 2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
          Real.sin (P.Ω * t) * Y.2 2 = P.b₁ * Y.2 2 *
          (2 * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) * Real.sin (P.Ω * t)) by ring,
        hs_mul, mul_add, Finset.mul_sum]; simp only [v1]
      calc _ = P.b₁ * Y.2 2 * ((Y.1.im + pumping.resAmp.im) * (1 - Real.cos (2 * P.Ω * t)) +
              (Y.1.re + pumping.resAmp.re) * Real.sin (2 * P.Ω * t)) +
            ∑ x, (Real.cos ((pumping.freqs x + P.Ω) * t) *
                (-P.b₁ * (pumping.amps x).im * Y.2 2) +
              Real.cos ((pumping.freqs x - P.Ω) * t) * (P.b₁ * (pumping.amps x).im * Y.2 2) +
              Real.sin ((pumping.freqs x + P.Ω) * t) * (P.b₁ * (pumping.amps x).re * Y.2 2) +
              Real.sin ((pumping.freqs x - P.Ω) * t) *
                (-P.b₁ * (pumping.amps x).re * Y.2 2)) := by
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib]; ring
    · dsimp only [sphereIntField_def, avgSphereField_def, intSphereTrigA, intSphereTrigB]
      rw [← hres]; change -2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
        (Real.cos (P.Ω * t) * Y.2 0 + Real.sin (P.Ω * t) * Y.2 1) = _
      rw [show -2 * P.b₁ * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
          (Real.cos (P.Ω * t) * Y.2 0 + Real.sin (P.Ω * t) * Y.2 1) =
          -P.b₁ * Y.2 0 * (2 * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
            Real.cos (P.Ω * t)) -
          P.b₁ * Y.2 1 * (2 * ((rotComplex P.Ω (-t) Y.1).re + pumping.eval t) *
            Real.sin (P.Ω * t))
        by ring, hc_mul, hs_mul, show ∀ a₀ a₁ : ℝ, ∀ f₀ f₁ : Fin pumping.numFreqs → ℝ,
          -P.b₁ * Y.2 0 * (a₀ + ∑ k, f₀ k) - P.b₁ * Y.2 1 * (a₁ + ∑ k, f₁ k) =
          (-P.b₁ * Y.2 0 * a₀ - P.b₁ * Y.2 1 * a₁) +
            ∑ k, (-P.b₁ * Y.2 0 * f₀ k - P.b₁ * Y.2 1 * f₁ k) from fun a₀ a₁ f₀ f₁ ↦ by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]; ring]
      simp only [v2]
      calc _ = (-P.b₁ * Y.2 0 * ((Y.1.re + pumping.resAmp.re) * (1 + Real.cos (2 * P.Ω * t)) +
              (Y.1.im + pumping.resAmp.im) * Real.sin (2 * P.Ω * t)) -
            P.b₁ * Y.2 1 * ((Y.1.im + pumping.resAmp.im) * (1 - Real.cos (2 * P.Ω * t)) +
              (Y.1.re + pumping.resAmp.re) * Real.sin (2 * P.Ω * t))) +
            ∑ x, (Real.cos ((pumping.freqs x + P.Ω) * t) *
                (-P.b₁ * ((pumping.amps x).re * Y.2 0 - (pumping.amps x).im * Y.2 1)) +
              Real.cos ((pumping.freqs x - P.Ω) * t) *
                (-P.b₁ * ((pumping.amps x).re * Y.2 0 + (pumping.amps x).im * Y.2 1)) +
              Real.sin ((pumping.freqs x + P.Ω) * t) *
                (-P.b₁ * ((pumping.amps x).im * Y.2 0 + (pumping.amps x).re * Y.2 1)) +
              Real.sin ((pumping.freqs x - P.Ω) * t) *
                (-P.b₁ * ((pumping.amps x).im * Y.2 0 - (pumping.amps x).re * Y.2 1))) := by
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib]; ring
  refine Prod.ext ?_ (by simpa [Prod.snd_add, Prod.snd_sum] using h2)
  rw [h1]; simp only [Prod.fst_add, Prod.fst_sum, Fintype.sum_sum_type, Fintype.univ_punit,
    Finset.sum_singleton, Prod.smul_fst, intTrigFreq_inl, intTrigFreq_inr_inl,
    intTrigFreq_inr_inr, intSphereTrigA, intSphereTrigB, smul_zero,
    add_zero, Finset.sum_const_zero]

/-- Non-resonant trigonometric decomposition of `northIntF P t M Q - avgNonResF P M`. -/
theorem northIntF_sub_avgNonResF_eq_trigSum {P : MBEParams} (hne : P.Ω ≠ P.ω) (t : ℝ) (M Q : ℂ) :
    let ν : Fin 3 → ℝ := ![2 * P.Ω, P.Ω + P.ω, P.Ω - P.ω]
    let a : Fin 3 → ℂ × ℂ → ℂ := ![fun Y ↦ ((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Y.1,
      fun Y ↦ -((P.vka₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
      fun Y ↦ ((P.vka₁ / 2 : ℝ) : ℂ) * (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))]
    let b : Fin 3 → ℂ × ℂ → ℂ := ![fun Y ↦ ((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ Y.1,
      fun Y ↦ -((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I *
        starRingEnd ℂ (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ)),
      fun Y ↦ ((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I * (Y.2 / ((‖Y.2‖ ^ 2 + 1 : ℝ) : ℂ))]
    (∀ i, ν i ≠ 0) ∧
    northIntF P t M Q = avgNonResF P M +
      ∑ i : Fin 3, (Real.cos (ν i * t) • a i (M, Q) + Real.sin (ν i * t) • b i (M, Q)) := by
  intro ν a b; let u := Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)
  refine ⟨fun i ↦ by
    fin_cases i
    · simpa [ν] using P.hΩ.ne'
    · simpa [ν] using (add_pos P.hΩ P.ω_pos).ne'
    · simpa [ν] using sub_ne_zero.2 hne, ?_⟩
  rw [northIntF_def, avgNonResF_def, Fin.sum_univ_three]
  have hu1 : -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
      ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ)) =
      -((P.γ₁ / 2 : ℝ) : ℂ) * M + (Real.cos (2 * P.Ω * t) • a 0 (M, Q) +
        Real.sin (2 * P.Ω * t) • b 0 (M, Q)) := by
    rw [rotComplex_def, show Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ) =
        -Complex.I * ((P.Ω * t : ℝ) : ℂ) by push_cast; ring,
      show Complex.I * (P.Ω : ℂ) * (t : ℂ) = Complex.I * ((P.Ω * t : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
        ((P.γ₁ : ℂ) * ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * M).im : ℂ)) =
        (P.γ₁ : ℂ) * (-Complex.I * Complex.exp (Complex.I * ((P.Ω * t : ℝ) : ℂ)) *
          ((Complex.exp (-Complex.I * ((P.Ω * t : ℝ) : ℂ)) * M).im : ℂ)) by ring,
      neg_I_exp_mul_im_exp_neg (P.Ω * t) M]
    simp only [a, b, Matrix.cons_val_zero, Complex.real_smul]; push_cast; ring
  have hu2 : -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
      (-((P.vka₁ : ℂ) * (((rotComplex P.ω (-t) Q).im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ))) =
      (Real.cos ((P.Ω + P.ω) * t) • a 1 (M, Q) + Real.sin ((P.Ω + P.ω) * t) • b 1 (M, Q)) +
      (Real.cos ((P.Ω - P.ω) * t) • a 2 (M, Q) + Real.sin ((P.Ω - P.ω) * t) • b 2 (M, Q)) := by
    have him : (((rotComplex P.ω (-t) Q).im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ) =
        (((rotComplex P.ω (-t) u).im : ℝ) : ℂ) := by
      dsimp [u]; rw [rotComplex_def, rotComplex_def, mul_div_assoc', Complex.div_ofReal_im]
    rw [him, rotComplex_def, show Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ) =
        -Complex.I * ((P.ω * t : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * ((P.ω * t : ℝ) : ℂ) = -Complex.I * (P.ω : ℂ) * (t : ℂ) by push_cast; ring,
      cexp_neg_I_mul_eq P.ω t, cexp_I_mul_eq_cos_add_I_sin P.Ω t]
    dsimp [u, a, b]
    simp_rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] <;> ring
  rw [mul_sub]
  calc _ = -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
          ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ)) +
        -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
          (-((P.vka₁ : ℂ) * (((rotComplex P.ω (-t) Q).im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hu1, hu2]; simp [ν]; ring

/-! #### Cesàro Limit, `\ref{KBM}`, and $O(p)$ Order Function (`\ref{KBM2}`) Theorems -/

/-- Spatial continuity of `continuous_intNorthTrigA` coefficient. -/
lemma continuous_intNorthTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intNorthTrigA P pumping i) := by
  have hdiv : Continuous (fun Q : ℂ ↦ starRingEnd ℂ Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)) :=
    Complex.continuous_conj.div (Complex.continuous_ofReal.comp (by fun_prop))
      fun Q ↦ Complex.ofReal_ne_zero.2 (by positivity)
  rcases i with ⟨⟩ | (k | k) <;> simp only [intNorthTrigA] <;> first
    | exact ((continuous_const.mul (Complex.continuous_conj.comp continuous_fst)).sub
        (continuous_const.mul (hdiv.comp continuous_snd))).prodMk
        (continuous_const.mul ((Complex.continuous_conj.comp
          (continuous_fst.add continuous_const)).add
          ((continuous_fst.add continuous_const).mul (continuous_snd.pow 2))))
    | exact continuous_const.prodMk (continuous_const.mul
        (continuous_const.add (continuous_const.mul (continuous_snd.pow 2))))

/-- Spatial continuity of `continuous_intNorthTrigB` coefficient. -/
lemma continuous_intNorthTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intNorthTrigB P pumping i) := by
  have hdiv : Continuous (fun Q : ℂ ↦ starRingEnd ℂ Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)) :=
    Complex.continuous_conj.div (Complex.continuous_ofReal.comp (by fun_prop))
      fun Q ↦ Complex.ofReal_ne_zero.2 (by positivity)
  rcases i with ⟨⟩ | (k | k) <;> simp only [intNorthTrigB] <;> first
    | exact ((continuous_const.mul (Complex.continuous_conj.comp continuous_fst)).sub
        (continuous_const.mul (hdiv.comp continuous_snd))).prodMk
        (continuous_const.mul ((Complex.continuous_conj.comp
          (continuous_fst.add continuous_const)).sub
          ((continuous_fst.add continuous_const).mul (continuous_snd.pow 2))))
    | exact continuous_const.prodMk (continuous_const.mul
        (continuous_const.sub (continuous_const.mul (continuous_snd.pow 2))))

/-- Spatial continuity of `continuous_intSphereTrigA` coefficient. -/
lemma continuous_intSphereTrigA (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intSphereTrigA P pumping i) := by
  have hyi (j : Fin 3) : Continuous (fun Y : ℂ × EuclideanSpace ℝ (Fin 3) ↦ Y.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  rcases i with ⟨⟩ | (k | k) <;> simp only [intSphereTrigA]
  · refine ((continuous_const.mul (Complex.continuous_conj.comp continuous_fst)).sub
      (continuous_const.mul ((Complex.continuous_ofReal.comp (hyi 0)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (hyi 1)))))).prodMk ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop
  · refine continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun j ↦ ?_))
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop
  · refine continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun j ↦ ?_))
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop

/-- Spatial continuity of `continuous_intSphereTrigB` coefficient. -/
lemma continuous_intSphereTrigB (P : MBEParams) (pumping : QuasiperiodicPumping P.Ω)
    (i : IntTrigIdx pumping.numFreqs) : Continuous (intSphereTrigB P pumping i) := by
  have hyi (j : Fin 3) : Continuous (fun Y : ℂ × EuclideanSpace ℝ (Fin 3) ↦ Y.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd
  rcases i with ⟨⟩ | (k | k) <;> simp only [intSphereTrigB]
  · refine ((continuous_const.mul (Complex.continuous_conj.comp continuous_fst)).sub
      (continuous_const.mul ((Complex.continuous_ofReal.comp (hyi 0)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (hyi 1)))))).prodMk ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop
  · refine continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun j ↦ ?_))
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop
  · refine continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun j ↦ ?_))
    fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> fun_prop

private lemma northIntField_fun_eq {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) :
    northIntField P pumping.eval = fun t Y ↦ avgResField P pumping.resAmp Y +
      ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • intNorthTrigA P pumping i Y +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • intNorthTrigB P pumping i Y) :=
  funext fun t ↦ funext fun Y ↦ northIntField_sub_avgResField_eq_trigSum hres pumping t Y

private lemma sphereIntField_fun_eq {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) :
    (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦ sphereIntField P pumping.eval t Y.1 Y.2) =
      fun t Y ↦ avgSphereField P pumping.resAmp Y + ∑ i : IntTrigIdx pumping.numFreqs,
        (Real.cos (intTrigFreq P.Ω pumping.freqs i * t) • intSphereTrigA P pumping i Y +
          Real.sin (intTrigFreq P.Ω pumping.freqs i * t) • intSphereTrigB P pumping i Y) :=
  funext fun t ↦ funext fun Y ↦ sphereIntField_sub_avgSphereField_eq_trigSum hres pumping t Y

private lemma isKBMVectorFieldOn_trig_on_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F] {ι : Type*} [Fintype ι] (vbar : F → F)
    (a b : ι → F → F) {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i)) (R : ℝ) :
    ODE.IsKBMVectorFieldOn (fun t y ↦ vbar y + ∑ i, (Real.cos (ν i * t) • a i y +
      Real.sin (ν i * t) • b i y)) vbar (closedBall 0 R) :=
  ODE.isKBMVectorFieldOn_trigSum vbar a b hν
    (fun i ↦ (isCompact_closedBall 0 R).exists_bound_of_continuousOn (ha i).continuousOn)
    (fun i ↦ (isCompact_closedBall 0 R).exists_bound_of_continuousOn (hb i).continuousOn)

/-- Formula `\ref{KBM}`: `northIntField` is a KBM vector field on any bounded set `D ⊆ ℂ × ℂ`. -/
theorem isKBMVectorFieldOn_northIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) {D : Set (ℂ × ℂ)} (hD : Bornology.IsBounded D) :
    ODE.IsKBMVectorFieldOn (northIntField P pumping.eval) (avgResField P pumping.resAmp) D := by
  obtain ⟨R₀, hR₀⟩ := hD.subset_closedBall 0; rw [northIntField_fun_eq hres pumping]
  exact (isKBMVectorFieldOn_trig_on_closedBall _ _ _ (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intNorthTrigA P pumping) (continuous_intNorthTrigB P pumping) (max R₀ 0)).mono
    fun Y hY ↦ closedBall_subset_closedBall (le_max_left _ _) (hR₀ hY)

private lemma norm_integral_prod_neg_snd {f : ℝ → ℂ × ℂ} {T : ℝ} (hcont : Continuous f) :
    ‖∫ s in (0 : ℝ)..T, ((f s).1, -(f s).2)‖ = ‖∫ s in (0 : ℝ)..T, f s‖ := by
  have hint : IntervalIntegrable f volume 0 T := hcont.intervalIntegrable 0 T
  let g : ℝ → ℂ × ℂ := fun s ↦ ((f s).1, -(f s).2)
  have hint2 : IntervalIntegrable g volume 0 T :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).continuous.comp hcont).prodMk
      (((ContinuousLinearMap.snd ℝ ℂ ℂ).continuous.comp hcont).neg) |>.intervalIntegrable 0 T
  have h1 : (∫ s in (0 : ℝ)..T, g s).1 = (∫ s in (0 : ℝ)..T, f s).1 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint2).symm.trans
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint)
  have h2 : (∫ s in (0 : ℝ)..T, g s).2 = -(∫ s in (0 : ℝ)..T, f s).2 := by
    have a := ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint2).symm
    have b := ((ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint).symm
    change ContinuousLinearMap.snd ℝ ℂ ℂ (∫ s in (0 : ℝ)..T, g s) =
      -(ContinuousLinearMap.snd ℝ ℂ ℂ (∫ s in (0 : ℝ)..T, f s))
    rw [a, b, ← intervalIntegral.integral_neg]; rfl
  rw [Prod.norm_def, Prod.norm_def, h1, h2, norm_neg]

/-- Formula `\ref{KBM}` for `southIntField` on any bounded set `D ⊆ ℂ × ℂ` (Section 4.3). -/
theorem isKBMVectorFieldOn_southIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) {D : Set (ℂ × ℂ)} (hD : Bornology.IsBounded D) :
    ODE.IsKBMVectorFieldOn (southIntField P pumping.eval) (avgSouthField P pumping.resAmp) D := by
  have hk := isKBMVectorFieldOn_northIntField hres pumping hD
  refine fun η hη ↦ let ⟨T₀, hT₀, hbd⟩ := hk η hη; ⟨T₀, hT₀, fun T hT Y hY ↦ ?_⟩
  have hcont : Continuous (fun s ↦ northIntField P pumping.eval s Y -
      avgResField P pumping.resAmp Y) := by rw [northIntField_fun_eq hres pumping]; fun_prop
  rw [show (fun s ↦ southIntField P pumping.eval s Y - avgSouthField P pumping.resAmp Y) = fun s ↦
      ((northIntField P pumping.eval s Y - avgResField P pumping.resAmp Y).1,
       -(northIntField P pumping.eval s Y - avgResField P pumping.resAmp Y).2) by
      funext s; ext <;> simp [southIntField_def, avgSouthField_def,
        northIntField_def, avgResField_def]; ring,
    norm_integral_prod_neg_snd (T := T) hcont]
  exact hbd T hT Y hY

/-- Formula `\ref{KBM}` for `sphereIntField` on `closedBall 0 R ×ˢ closedBall 0 2`. -/
theorem isKBMVectorFieldOn_sphereIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (R : ℝ) :
    ODE.IsKBMVectorFieldOn (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        sphereIntField P pumping.eval t Y.1 Y.2) (avgSphereField P pumping.resAmp)
      (closedBall 0 R ×ˢ closedBall 0 2) := by
  rw [sphereIntField_fun_eq hres pumping]
  exact (isKBMVectorFieldOn_trig_on_closedBall _ _ _ (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intSphereTrigA P pumping) (continuous_intSphereTrigB P pumping)
    (max (max R 2) 0)).mono fun Y ⟨h1, h2⟩ ↦ mem_closedBall_zero_iff.2 (max_le
      ((mem_closedBall_zero_iff.1 h1).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((mem_closedBall_zero_iff.1 h2).trans ((le_max_right _ _).trans (le_max_left _ _))))

/-- Formula `\ref{KBM}` for `sphereIntField` on `closedBall 0 R ×ˢ sphere 0 1`. -/
theorem isKBMVectorFieldOn_sphereIntField_on_sphere {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (R : ℝ) :
    ODE.IsKBMVectorFieldOn (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        sphereIntField P pumping.eval t Y.1 Y.2) (avgSphereField P pumping.resAmp)
      (closedBall 0 R ×ˢ sphere 0 1) :=
  (isKBMVectorFieldOn_sphereIntField hres pumping R).mono (Set.prod_mono_right
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))

/-- Cesàro limit `\ref{fga}`, `\ref{avrnr}`, `\ref{avr}` for `northIntField` (`P.Ω = P.ω`). -/
theorem tendsto_cesaro_northIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (Y : ℂ × ℂ) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, northIntField P pumping.eval s Y)
      atTop (𝓝 (avgResField P pumping.resAmp Y)) :=
  tendsto_cesaro_of_isKBMVectorFieldOn
    (isKBMVectorFieldOn_northIntField hres pumping Bornology.isBounded_singleton)
    (by rw [northIntField_fun_eq hres pumping]; fun_prop)

/-- Cesàro limit for `southIntField` when `P.Ω = P.ω` (Section 4.3). -/
theorem tendsto_cesaro_southIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (Y : ℂ × ℂ) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, southIntField P pumping.eval s Y)
      atTop (𝓝 (avgSouthField P pumping.resAmp Y)) :=
  tendsto_cesaro_of_isKBMVectorFieldOn
    (isKBMVectorFieldOn_southIntField hres pumping Bornology.isBounded_singleton)
    (by have hc : Continuous fun s ↦ northIntField P pumping.eval s Y := by
          rw [northIntField_fun_eq hres pumping]; fun_prop
        rw [show (fun s ↦ southIntField P pumping.eval s Y) = fun s ↦
            ((northIntField P pumping.eval s Y).1, -(northIntField P pumping.eval s Y).2) from
          funext fun s ↦ Prod.ext rfl rfl]
        exact (continuous_fst.comp hc).prodMk (continuous_snd.comp hc).neg)

/-- Cesàro limit for `sphereIntField` when `P.Ω = P.ω`. -/
theorem tendsto_cesaro_sphereIntField {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, sphereIntField P pumping.eval s Y.1 Y.2)
      atTop (𝓝 (avgSphereField P pumping.resAmp Y)) :=
  tendsto_cesaro_of_isKBMVectorFieldOn
    (v := fun s (Z : ℂ × EuclideanSpace ℝ (Fin 3)) ↦ sphereIntField P pumping.eval s Z.1 Z.2)
    (by rw [sphereIntField_fun_eq hres pumping]
        exact (isKBMVectorFieldOn_trig_on_closedBall _ _ _
          (intTrigFreq_ne_zero P.hΩ pumping.hfreqs) (continuous_intSphereTrigA P pumping)
          (continuous_intSphereTrigB P pumping) ‖Y‖).mono fun Z hZ ↦ by
            rw [mem_singleton_iff.1 hZ]; exact mem_closedBall_zero_iff.2 le_rfl)
    (by rw [show (fun s ↦ sphereIntField P pumping.eval s Y.1 Y.2) = fun s ↦
      avgSphereField P pumping.resAmp Y + ∑ i, (Real.cos (intTrigFreq P.Ω pumping.freqs i * s) •
        intSphereTrigA P pumping i Y + Real.sin (intTrigFreq P.Ω pumping.freqs i * s) •
        intSphereTrigB P pumping i Y) by
      funext s; exact sphereIntField_sub_avgSphereField_eq_trigSum hres pumping s Y]; fun_prop)

/-- Non-resonant Cesàro limit `\ref{avrnr2}` for `northIntF` when `P.Ω ≠ P.ω`. -/
theorem tendsto_cesaro_northIntF_nonRes {P : MBEParams} (hne : P.Ω ≠ P.ω) (M Q : ℂ) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, northIntF P s M Q)
      atTop (𝓝 (avgNonResF P M)) := by
  have hdec := fun t ↦ northIntF_sub_avgNonResF_eq_trigSum hne t M Q
  let ν : Fin 3 → ℝ := ![2 * P.Ω, P.Ω + P.ω, P.Ω - P.ω]
  let a : Fin 3 → ℂ → ℂ := ![fun _ ↦ ((P.γ₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ M,
    fun _ ↦ -((P.vka₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)),
    fun _ ↦ ((P.vka₁ / 2 : ℝ) : ℂ) * (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ))]
  let b : Fin 3 → ℂ → ℂ := ![fun _ ↦ ((P.γ₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ M,
    fun _ ↦ -((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)),
    fun _ ↦ ((P.vka₁ / 2 : ℝ) : ℂ) * Complex.I * (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ))]
  have hkbm := ODE.isKBMVectorFieldOn_trigSum (fun _ : ℂ ↦ avgNonResF P M) a b (hdec 0).1
    (K := {(0 : ℂ)}) (fun i ↦ ⟨‖a i 0‖, fun _ h ↦ by rw [mem_singleton_iff.1 h]⟩)
    (fun i ↦ ⟨‖b i 0‖, fun _ h ↦ by rw [mem_singleton_iff.1 h]⟩)
  have heq : (fun s (_ : ℂ) ↦ northIntF P s M Q) = fun s y ↦ avgNonResF P M +
      ∑ i : Fin 3, (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y) :=
    funext fun s ↦ funext fun y ↦ (hdec s).2
  refine tendsto_cesaro_of_isKBMVectorFieldOn (v := fun s _ ↦ northIntF P s M Q)
    (vbar := fun _ ↦ avgNonResF P M) (y := 0) (by dsimp [ν, a, b] at heq; rw [heq]; exact hkbm)
    (by rw [show (fun s ↦ northIntF P s M Q) = fun s ↦ avgNonResF P M +
      ∑ i : Fin 3, (Real.cos (ν i * s) • a i 0 + Real.sin (ν i * s) • b i 0) by
      funext s; exact congrFun (congrFun heq s) 0]; fun_prop)

private lemma exists_hasKBMOrderBound_trig_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F] {ι : Type*} [Fintype ι] (vbar : F → F)
    (a b : ι → F → F) {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0) (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i)) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ODE.HasKBMOrderBound (fun t y ↦ vbar y + ∑ i,
      (Real.cos (ν i * t) • a i y + Real.sin (ν i * t) • b i y)) vbar
      (closedBall 0 R) p (C * p) :=
  ODE.exists_hasKBMOrderBound_trigSum vbar a b hν
    (fun i ↦ (isCompact_closedBall 0 R).exists_bound_of_continuousOn (ha i).continuousOn)
    (fun i ↦ (isCompact_closedBall 0 R).exists_bound_of_continuousOn (hb i).continuousOn)

/-- Formula `\ref{KBM2}`: $O(p)$ KBM order function for `northIntField` uniform over `p > 0` at
fixed `r > 0`. -/
theorem exists_hasKBMOrderBound_northIntField_withRatio {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (r : ℝ) (hr : 0 < r) {D : Set (ℂ × ℂ)}
    (hD : Bornology.IsBounded D) :
    ∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ∀ (hp : 0 < p),
      ODE.HasKBMOrderBound (northIntField (P.withRatio p r hp hr) pumping.eval)
        (avgResField (P.withRatio p r hp hr) pumping.resAmp) D p (C * p) := by
  obtain ⟨R₀, hR₀⟩ := hD.subset_closedBall 0
  obtain ⟨C, hC, hord⟩ := exists_hasKBMOrderBound_trig_closedBall
    (avgResField (P.withRatio 1 r one_pos hr) pumping.resAmp)
    (intNorthTrigA (P.withRatio 1 r one_pos hr) pumping)
    (intNorthTrigB (P.withRatio 1 r one_pos hr) pumping) (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intNorthTrigA (P.withRatio 1 r one_pos hr) pumping)
    (continuous_intNorthTrigB (P.withRatio 1 r one_pos hr) pumping) (max R₀ 0)
  refine ⟨C, hC, fun p hp0 hp ↦ ?_⟩
  have hfn : northIntField (P.withRatio p r hp hr) pumping.eval =
      fun t Y ↦ avgResField (P.withRatio 1 r one_pos hr) pumping.resAmp Y + ∑ i,
        (Real.cos (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * t) •
            intNorthTrigA (P.withRatio 1 r one_pos hr) pumping i Y +
          Real.sin (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * t) •
            intNorthTrigB (P.withRatio 1 r one_pos hr) pumping i Y) := by
    funext t Y
    have hsub := northIntField_sub_avgResField_eq_trigSum (P := P.withRatio 1 r one_pos hr) hres
      pumping t Y
    rw [withRatio_northIntField]; exact hsub
  have havg : avgResField (P.withRatio p r hp hr) pumping.resAmp =
      avgResField (P.withRatio 1 r one_pos hr) pumping.resAmp :=
    funext fun Y ↦ withRatio_avgResField P hp hr pumping.resAmp Y
  rw [hfn, havg]; exact (hord p hp0).mono_set fun Y hY ↦
    closedBall_subset_closedBall (le_max_left _ _) (hR₀ hY)

/-- Formula `\ref{KBM2}` for `southIntField` uniform over `p > 0` at fixed `r > 0` (Section 4.3). -/
theorem exists_hasKBMOrderBound_southIntField_withRatio {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (r : ℝ) (hr : 0 < r) {D : Set (ℂ × ℂ)}
    (hD : Bornology.IsBounded D) :
    ∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ∀ (hp : 0 < p),
      ODE.HasKBMOrderBound (southIntField (P.withRatio p r hp hr) pumping.eval)
        (avgSouthField (P.withRatio p r hp hr) pumping.resAmp) D p (C * p) := by
  obtain ⟨C, hC, hord⟩ := exists_hasKBMOrderBound_northIntField_withRatio hres pumping r hr hD
  refine ⟨C, hC, fun p hp0 hp T hT Y hY ↦ ?_⟩
  have hcont : Continuous (fun s ↦ northIntField (P.withRatio p r hp hr) pumping.eval s Y -
      avgResField (P.withRatio p r hp hr) pumping.resAmp Y) := by
    have heq : (fun s ↦ northIntField (P.withRatio p r hp hr) pumping.eval s Y -
        avgResField (P.withRatio p r hp hr) pumping.resAmp Y) = fun s ↦
        ∑ i, (Real.cos (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * s) •
            intNorthTrigA (P.withRatio 1 r one_pos hr) pumping i Y +
          Real.sin (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * s) •
            intNorthTrigB (P.withRatio 1 r one_pos hr) pumping i Y) := by
      funext s; have hsub := northIntField_sub_avgResField_eq_trigSum
        (P := P.withRatio 1 r one_pos hr) hres pumping s Y
      rw [withRatio_northIntField, withRatio_avgResField]; erw [hsub]; rw [add_sub_cancel_left]
    rw [heq]; fun_prop
  rw [show (fun s ↦ southIntField (P.withRatio p r hp hr) pumping.eval s Y -
      avgSouthField (P.withRatio p r hp hr) pumping.resAmp Y) = fun s ↦
      ((northIntField (P.withRatio p r hp hr) pumping.eval s Y -
        avgResField (P.withRatio p r hp hr) pumping.resAmp Y).1,
       -(northIntField (P.withRatio p r hp hr) pumping.eval s Y -
        avgResField (P.withRatio p r hp hr) pumping.resAmp Y).2) by
      funext s; ext <;> simp [southIntField_def, avgSouthField_def,
        northIntField_def, avgResField_def]; ring,
    norm_integral_prod_neg_snd (T := T) hcont]
  exact hord p hp0 hp T hT Y hY

/-- Formula `\ref{KBM2}`: $O(p)$ KBM order function for `sphereIntField` on
`closedBall 0 R ×ˢ closedBall 0 2` uniform over `p > 0` at fixed `r > 0`. -/
theorem exists_hasKBMOrderBound_sphereIntField_withRatio {P : MBEParams} (hres : P.Ω = P.ω)
    (pumping : QuasiperiodicPumping P.Ω) (r : ℝ) (hr : 0 < r) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ∀ (hp : 0 < p),
      ODE.HasKBMOrderBound (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
          sphereIntField (P.withRatio p r hp hr) pumping.eval t Y.1 Y.2)
        (avgSphereField (P.withRatio p r hp hr) pumping.resAmp)
        (closedBall 0 R ×ˢ closedBall 0 2) p (C * p) := by
  obtain ⟨C, hC, hord⟩ := exists_hasKBMOrderBound_trig_closedBall
    (avgSphereField (P.withRatio 1 r one_pos hr) pumping.resAmp)
    (intSphereTrigA (P.withRatio 1 r one_pos hr) pumping)
    (intSphereTrigB (P.withRatio 1 r one_pos hr) pumping) (intTrigFreq_ne_zero P.hΩ pumping.hfreqs)
    (continuous_intSphereTrigA (P.withRatio 1 r one_pos hr) pumping)
    (continuous_intSphereTrigB (P.withRatio 1 r one_pos hr) pumping) (max (max R 2) 0)
  refine ⟨C, hC, fun p hp0 hp ↦ ?_⟩
  have hfn : (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
      sphereIntField (P.withRatio p r hp hr) pumping.eval t Y.1 Y.2) =
      fun t Y ↦ avgSphereField (P.withRatio 1 r one_pos hr) pumping.resAmp Y + ∑ i,
        (Real.cos (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * t) •
            intSphereTrigA (P.withRatio 1 r one_pos hr) pumping i Y +
          Real.sin (intTrigFreq (P.withRatio 1 r one_pos hr).Ω pumping.freqs i * t) •
            intSphereTrigB (P.withRatio 1 r one_pos hr) pumping i Y) := by
    funext t Y
    have hsub := sphereIntField_sub_avgSphereField_eq_trigSum
      (P := P.withRatio 1 r one_pos hr) hres pumping t Y
    rw [withRatio_sphereIntField]; exact hsub
  have havg : avgSphereField (P.withRatio p r hp hr) pumping.resAmp =
      avgSphereField (P.withRatio 1 r one_pos hr) pumping.resAmp :=
    funext fun Y ↦ withRatio_avgSphereField P hp hr pumping.resAmp Y
  rw [hfn, havg]; exact (hord p hp0).mono_set fun Y hY ↦ mem_closedBall_zero_iff.2 (max_le
    ((mem_closedBall_zero_iff.1 hY.1).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((mem_closedBall_zero_iff.1 hY.2).trans ((le_max_right _ _).trans (le_max_left _ _))))

/-- Formula `\ref{KBM2}` for `sphereIntField` on `closedBall 0 R ×ˢ sphere 0 1`. -/
theorem exists_hasKBMOrderBound_sphereIntField_on_sphere_withRatio {P : MBEParams}
    (hres : P.Ω = P.ω) (pumping : QuasiperiodicPumping P.Ω) (r : ℝ) (hr : 0 < r) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ∀ (hp : 0 < p),
      ODE.HasKBMOrderBound (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
          sphereIntField (P.withRatio p r hp hr) pumping.eval t Y.1 Y.2)
        (avgSphereField (P.withRatio p r hp hr) pumping.resAmp)
        (closedBall 0 R ×ˢ sphere 0 1) p (C * p) := by
  obtain ⟨C, hC, hord⟩ := exists_hasKBMOrderBound_sphereIntField_withRatio hres pumping r hr R
  exact ⟨C, hC, fun p hp0 hp ↦ (hord p hp0 hp).mono_set (Set.prod_mono_right
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))⟩


end TrigonometricAveraging

/-! ### 5. Concrete Resonant Two-Tone Averaging Witness -/

section Witnesses

/-- Concrete resonant averaging witness instantiating `unitResonantParams` and `twoTonePumping 1`:
verifies `\ref{Apav}`, `\ref{KBM}`, `\ref{KBM2}` uniform in `p > 0` at `r = 1`, and
`\ref{runif}`. -/
theorem unitResonant_twoTone_averaging_witness (R : ℝ) :
    let P := unitResonantParams
    let pumping := twoTonePumping P.Ω P.hΩ
    (P.Ω = P.ω) ∧
    (Tendsto (fun T : ℝ ↦ (2 / T) • ∫ s in (0 : ℝ)..T,
      (pumping.eval s : ℂ) * Complex.exp (Complex.I * (P.Ω : ℂ) * (s : ℂ)))
      atTop (𝓝 pumping.resAmp)) ∧
    ODE.IsKBMVectorFieldOn (northIntField P pumping.eval) (avgResField P pumping.resAmp)
      (closedBall (0 : ℂ × ℂ) R) ∧
    (∃ C ≥ (0 : ℝ), ∀ p > (0 : ℝ), ∀ (hp : 0 < p),
      ODE.HasKBMOrderBound (fun t (Y : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
          sphereIntField (P.withRatio p 1 hp one_pos) pumping.eval t Y.1 Y.2)
        (avgSphereField (P.withRatio p 1 hp one_pos) pumping.resAmp)
        (closedBall 0 R ×ˢ sphere 0 1) p (C * p)) ∧
    (∀ φ : ℝ, ∀ Y : ℂ × ℂ,
      avgResField P (Complex.exp (Complex.I * (φ : ℂ)) * pumping.resAmp)
        (Complex.exp (Complex.I * (φ : ℂ)) * Y.1, Complex.exp (Complex.I * (φ : ℂ)) * Y.2) =
      (Complex.exp (Complex.I * (φ : ℂ)) * (avgResField P pumping.resAmp Y).1,
       Complex.exp (Complex.I * (φ : ℂ)) * (avgResField P pumping.resAmp Y).2)) := by
  intro P pumping
  have hres : P.Ω = P.ω := by change (1 : ℝ) = 1 - 0; norm_num
  exact ⟨hres, pumping_cesaro_tendsto P.hΩ pumping,
    isKBMVectorFieldOn_northIntField hres pumping Metric.isBounded_closedBall,
    exists_hasKBMOrderBound_sphereIntField_on_sphere_withRatio hres pumping 1 one_pos R,
    fun φ Y ↦ avgResField_rot P pumping.resAmp φ Y⟩

end Witnesses

end Papers.arxiv_2603_17888
