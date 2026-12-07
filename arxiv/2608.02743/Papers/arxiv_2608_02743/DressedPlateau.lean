module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_02743.DressedOscillations
public import Papers.arxiv_2608_02743.GaussianWick

import PaperLib.Analysis.Fourier.ExponentialKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Dressed Two-Point Correlation, Spectral Plateau without Averaging, and Gravitational Overlap

Formalization of Section 2.4 and Section 4.4.2 of
`arXiv:2608.02743v2` (`erratic_draft_revised.tex`):
- Two-point dressed resolvent four-sector decomposition
  (`\label{proD}`, `\label{ij1}`--`\label{ij3}`).
- Cis-cis ramp sector: exact Gaussian Wick expectation and `ε₁, ε₂ → 0⁺` limit
  recovering the bare resolvent correlation `F{R_{1+} R_{2-}}`.
- Trans-trans opposite-orientation plateau sector: double zero-pole cancellation to
  `F{R̂^-_{++}(E₁) R̂^+_{--}(E₂)}`, exact
  cancellation of non-universal functions `c(E)` and `ĝ(E)` as `E₁ - E₂ = ε → 0⁺`, and
  same-orientation `O(ε²)` vanishing remark.
- Singular correlation `C_sing`, Heisenberg time `t_H = 2π ρ̄(E)`, contact-term identity and
  Remark 2 cutoff `η = 1 / t_H`.
- Time-domain Fourier transform: exact `1 / η`
  cancellation yielding the ramp-to-plateau spectral form factor `(t - max(t, t_H)) / (2π)`.
- Section 4.4.2 gravitational plateau: overlap of two trans-bound wormhole
  condensates `⟨R̂^-_{++}(E₁) | R̂^-_{++}(E₂)⟩` producing the phase `exp(-2π i (N̄₁ - N̄₂))` and
  Heisenberg time `t_H = 2π ρ̄(E)`.

All proofs use only standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Complex Filter MeasureTheory
open scoped Topology

/-! ### Section 2.4: Two-Point Dressed Resolvent Decomposition -/

section TwoPointDecomposition

/-- Two-dipole product `𝓩^{s₁ s₂}_{s₃ s₄} = 𝓩^{s₁}_{s₃}(E₁, E₃) 𝓩^{s₂}_{s₄}(E₂, E₄)`. -/
noncomputable def twoDipole (s₁ s₂ s₃ s₄ : Bool) (C₁ C₂ C₃ C₄ : ℂ)
    (Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ) (Y₁ Y₂ Y₃ Y₄ : ℂ) : ℂ :=
  dipoleComponent s₁ s₃ C₁ C₃ Nbar₁ Nbar₃ Y₁ Y₃ *
    dipoleComponent s₂ s₄ C₂ C₄ Nbar₂ Nbar₄ Y₂ Y₄

theorem twoDipole_def : twoDipole = fun s₁ s₂ s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄
    Y₁ Y₂ Y₃ Y₄ ↦
    dipoleComponent s₁ s₃ C₁ C₃ Nbar₁ Nbar₃ Y₁ Y₃ *
      dipoleComponent s₂ s₄ C₂ C₄ Nbar₂ Nbar₄ Y₂ Y₄ := by rfl

@[simp] theorem twoDipole_apply (s₁ s₂ s₃ s₄ : Bool) (C₁ C₂ C₃ C₄ : ℂ)
    (Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ) (Y₁ Y₂ Y₃ Y₄ : ℂ) :
    twoDipole s₁ s₂ s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ =
      dipoleComponent s₁ s₃ C₁ C₃ Nbar₁ Nbar₃ Y₁ Y₃ *
        dipoleComponent s₂ s₄ C₂ C₄ Nbar₂ Nbar₄ Y₂ Y₄ := by rfl

/-- Four-sector algebraic decomposition of two dipole backgrounds (`\label{ij1}`--`\label{ij3}`):
`Z_2(E₁, E₃^{s₃}) Z_2(E₂, E₄^{s₄})` splits into `𝓩^{++}, 𝓩^{--}, 𝓩^{+-}, 𝓩^{-+}`. -/
theorem dipoleBackground_mul_eq_four_sectors (s₃ s₄ : Bool) (C₁ C₂ C₃ C₄ : ℂ)
    (Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ) (Y₁ Y₂ Y₃ Y₄ : ℂ) :
    dipoleBackground s₃ C₁ C₃ Nbar₁ Nbar₃ Y₁ Y₃ *
        dipoleBackground s₄ C₂ C₄ Nbar₂ Nbar₄ Y₂ Y₄ =
      twoDipole true true s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ +
        twoDipole false false s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ +
        twoDipole true false s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ +
        twoDipole false true s₃ s₄ C₁ C₂ C₃ C₄ Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ := by
  rw [dipoleBackground_eq_add s₃, dipoleBackground_eq_add s₄]
  simp only [twoDipole_apply]; ring

/-- Two-point dressed DOS algebraic formula `-1/(2π²) Re(corPP - corPM)`. -/
noncomputable def dressedDOSCorrTwoPt (corPP corPM : ℂ) : ℝ :=
  -(2 * Real.pi ^ 2)⁻¹ * (corPP - corPM).re

theorem dressedDOSCorrTwoPt_def : dressedDOSCorrTwoPt = fun corPP corPM ↦
    -(2 * Real.pi ^ 2)⁻¹ * (corPP - corPM).re := by rfl

@[simp] theorem dressedDOSCorrTwoPt_apply (corPP corPM : ℂ) :
    dressedDOSCorrTwoPt corPP corPM = -(2 * Real.pi ^ 2)⁻¹ * (corPP - corPM).re := by rfl

/-- Pointwise identity relating the product of two DOS values to `R̃_+ R̃_+ - R̃_+ R̃_-`. -/
theorem dressedDOS_mul_eq_dressedDOSCorrTwoPt (z₁ z₂ : ℂ) :
    (-(Real.pi⁻¹ * z₁.im)) * (-(Real.pi⁻¹ * z₂.im)) =
      dressedDOSCorrTwoPt (z₁ * z₂) (z₁ * star z₂) := by
  rw [dressedDOSCorrTwoPt_apply, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [Real.pi_ne_zero]; ring

/-- Filtered two-point dressed DOS correlation identity:
`F{ρ̃(E₁) ρ̃(E₂)} = -(1 / (2π²)) Re F{R̃_+(E₁) R̃_+(E₂) - R̃_+(E₁) R̃_-(E₂)}`. -/
theorem gaussianExpectation_dressedDOS_mul {k : ℕ} {R₁ R₂ : (Fin k → ℝ) → ℂ}
    (hPP : Integrable (fun ω ↦ R₁ ω * R₂ ω) (stdGaussianMeas k))
    (hPM : Integrable (fun ω ↦ R₁ ω * star (R₂ ω)) (stdGaussianMeas k)) :
    ∫ ω, (-(Real.pi⁻¹ * (R₁ ω).im)) * (-(Real.pi⁻¹ * (R₂ ω).im)) ∂stdGaussianMeas k =
      dressedDOSCorrTwoPt
        (gaussianExpectation k (fun ω ↦ R₁ ω * R₂ ω))
        (gaussianExpectation k (fun ω ↦ R₁ ω * star (R₂ ω))) := by
  have hint : Integrable (fun ω ↦ R₁ ω * R₂ ω - R₁ ω * star (R₂ ω)) (stdGaussianMeas k) :=
    hPP.sub hPM
  have hre : (gaussianExpectation k (fun ω ↦ R₁ ω * R₂ ω) -
      gaussianExpectation k (fun ω ↦ R₁ ω * star (R₂ ω))).re =
      ∫ ω, (R₁ ω * R₂ ω - R₁ ω * star (R₂ ω)).re ∂stdGaussianMeas k := by
    rw [← gaussianExpectation_sub hPP hPM, gaussianExpectation_def,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    rfl
  rw [dressedDOSCorrTwoPt_apply, hre, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω ↦ dressedDOS_mul_eq_dressedDOSCorrTwoPt (R₁ ω) (R₂ ω))

/-- Explicit cis-cis two-dipole formula `𝓩^{+-}_{+-}` for `C = r exp(i φ)` (`r > 0`). -/
theorem twoDipole_cisCis_eq {r : ℝ} (hr : 0 < r) (phi Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ)
    (Y₁ Y₂ Y₃ Y₄ : ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    twoDipole true false true false C C C C Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ =
      cexp (I * (Real.pi : ℂ) * ((Nbar₃ - Nbar₁ - (Nbar₄ - Nbar₂) : ℝ) : ℂ) +
        ((Y₁ - Y₃) + (star Y₂ - star Y₄))) := by
  intro C
  rw [twoDipole_apply, (dipoleComponent_conj C C Nbar₂ Nbar₄ Y₂ Y₄).1,
    dipoleComponent_cis_eq hr phi Nbar₁ Nbar₃ Y₁ Y₃,
    dipoleComponent_cis_eq hr phi Nbar₂ Nbar₄ Y₂ Y₄]
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
  simp only [map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def]
  push_cast; ring

/-- Explicit opposite-orientation trans-trans two-dipole formula `𝓩^{-+}_{+-}`: the non-universal
phase `φ` cancels identically. -/
theorem twoDipole_transTrans_opp_eq {r : ℝ} (hr : 0 < r) (phi Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ)
    (Y₁ Y₂ Y₃ Y₄ : ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    twoDipole false true true false C C C C Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ =
      cexp (I * (Real.pi : ℂ) * ((Nbar₃ + Nbar₁ - (Nbar₄ + Nbar₂) : ℝ) : ℂ) +
        ((star Y₁ - Y₃) + (Y₂ - star Y₄))) := by
  intro C
  rw [twoDipole_apply, (dipoleComponent_conj C C Nbar₂ Nbar₄ Y₂ Y₄).2,
    dipoleComponent_trans_eq hr phi Nbar₁ Nbar₃ Y₁ Y₃,
    dipoleComponent_trans_eq hr phi Nbar₂ Nbar₄ Y₂ Y₄]
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.star_def, star_star]
  push_cast; ring

/-- Explicit same-orientation trans-trans two-dipole formula `𝓩^{--}_{++}`. -/
theorem twoDipole_transTrans_same_eq {r : ℝ} (hr : 0 < r) (phi Nbar₁ Nbar₂ Nbar₃ Nbar₄ : ℝ)
    (Y₁ Y₂ Y₃ Y₄ : ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    twoDipole false false true true C C C C Nbar₁ Nbar₂ Nbar₃ Nbar₄ Y₁ Y₂ Y₃ Y₄ =
      cexp (I * (Real.pi : ℂ) * ((Nbar₃ + Nbar₁ + Nbar₄ + Nbar₂ : ℝ) : ℂ) -
        4 * I * (phi : ℂ) + ((star Y₁ - Y₃) + (star Y₂ - Y₄))) := by
  intro C
  rw [twoDipole_apply,
    dipoleComponent_trans_eq hr phi Nbar₁ Nbar₃ Y₁ Y₃,
    dipoleComponent_trans_eq hr phi Nbar₂ Nbar₄ Y₂ Y₄]
  simp only [← Complex.exp_add, ← Complex.star_def]; congr 1; push_cast; ring

end TwoPointDecomposition

/-! ### Section 2.4: Cis-Cis Ramp Sector -/

section CisCisRamp

private lemma sum_add_sq_div_two {k : ℕ} (u v : Fin k → ℂ) :
    (∑ i, (u i + v i) ^ 2) / 2 =
      (∑ i, u i ^ 2) / 2 + (∑ i, v i ^ 2) / 2 + ∑ i, u i * v i := by
  have h : ∑ i, (u i + v i) ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * ∑ i, u i * v i := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  rw [h]; ring

private lemma sum_sub_sq_div_two' {k : ℕ} (u v : Fin k → ℂ) :
    (∑ i, (u i - v i) ^ 2) / 2 =
      (∑ i, u i * u i) / 2 + (∑ i, v i * v i) / 2 - ∑ i, v i * u i := by
  have h1 : ∑ i, (u i - v i) ^ 2 = ∑ i, u i * u i + ∑ i, v i * v i - 2 * ∑ i, v i * u i := by
    simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hcomm : ∑ i, u i * v i = ∑ i, v i * u i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp_rw [sq]; rw [hcomm]; ring
  rw [h1]; ring

private lemma cisCis_quad_eq {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ E₃ E₄ : ℝ) :
    (∑ i, ((c E₁ - c E₃) + (star (c E₂) - star (c E₄))) i ^ 2) / 2 =
      (gPlusPlus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusPlus c E₁ E₃) +
        (gMinusMinus c E₂ E₂ / 2 + gMinusMinus c E₄ E₄ / 2 - gMinusMinus c E₂ E₄) +
        (gPlusMinus c E₁ E₂ - gPlusMinus c E₁ E₄ - gPlusMinus c E₃ E₂ + gPlusMinus c E₃ E₄) := by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.star_apply]
  rw [sum_add_sq_div_two (fun i ↦ c E₁ i - c E₃ i) (fun i ↦ star (c E₂ i) - star (c E₄ i)),
    sum_sub_sq_div_two' (c E₁) (c E₃),
    sum_sub_sq_div_two' (fun i ↦ star (c E₂ i)) (fun i ↦ star (c E₄ i))]
  have hcross : ∑ i, (c E₁ i - c E₃ i) * (star (c E₂ i) - star (c E₄ i)) =
      gPlusMinus c E₁ E₂ - gPlusMinus c E₁ E₄ - gPlusMinus c E₃ E₂ + gPlusMinus c E₃ E₄ := by
    simp only [gPlusMinus_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hcross, ← gPlusPlus_apply, ← gPlusPlus_apply, ← gPlusPlus_apply,
    (twoPoint_symmetries c E₃ E₁).1, ← gMinusMinus_apply, ← gMinusMinus_apply,
    ← gMinusMinus_apply, (twoPoint_symmetries c E₄ E₂).2.1, (twoPoint_symmetries c E₄ E₂).1,
    ← (twoPoint_symmetries c E₂ E₄).2.1]

/-- Exact Gaussian Wick expectation of the cis-cis ramp sector `F{R_{3+} R_{4-} 𝓩^{+-}_{+-}}`. -/
theorem gaussianExpectation_twoPoint_cisCis {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ E₃ E₄ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    let a : Fin k → ℂ := (c E₁ - c E₃) + (star (c E₂) - star (c E₄))
    gaussianExpectation k (fun ω ↦
        (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
          (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
          twoDipole true false true false C C C C (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
            (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      ((∑ i, cDeriv E₃ i * star (cDeriv E₄ i)) +
          (RbarPlus E₃ + ∑ i, cDeriv E₃ i * a i) *
            (star (RbarPlus E₄) + ∑ i, star (cDeriv E₄ i) * a i)) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₃ - Nbar E₁ - (Nbar E₄ - Nbar E₂) : ℝ) : ℂ) +
          (gPlusPlus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusPlus c E₁ E₃) +
          (gMinusMinus c E₂ E₂ / 2 + gMinusMinus c E₄ E₄ / 2 - gMinusMinus c E₂ E₄) +
          (gPlusMinus c E₁ E₂ - gPlusMinus c E₁ E₄ - gPlusMinus c E₃ E₂ +
            gPlusMinus c E₃ E₄)) := by
  intro C a
  have hfun : (fun ω ↦ (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
        (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
        twoDipole true false true false C C C C (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
          (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      fun ω ↦ (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
        (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₃ - Nbar E₁ - (Nbar E₄ - Nbar E₂) : ℝ) : ℂ) +
          gaussianLin a ω) := by
    ext ω; rw [twoDipole_cisCis_eq hr phi]
    simp only [a, gaussianLin_add, gaussianLin_sub, star_gaussianLin]
  rw [hfun, gaussianExpectation_lin_mul_lin_mul_cexp, cisCis_quad_eq]
  simp only [Pi.star_apply]
  congr 2; ring

/-- Cis-cis ramp sector limit: as `(ε₁, ε₂) → (0⁺, 0⁺)`,
`F{R_{3+} R_{4-} 𝓩^{+-}_{+-}}` converges to the bare two-point correlation `F{R_{1+} R_{2-}}`. -/
theorem tendsto_gaussianExpectation_twoPoint_cisCis {k : ℕ} {r : ℝ} (hr : 0 < r) (phi E₁ E₂ : ℝ)
    (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ)
    (hN₁ : Tendsto (fun ε : ℝ ↦ Nbar (E₁ + ε)) (𝓝[>] 0) (𝓝 (Nbar E₁)))
    (hN₂ : Tendsto (fun ε : ℝ ↦ Nbar (E₂ + ε)) (𝓝[>] 0) (𝓝 (Nbar E₂)))
    (hR₁ : Tendsto (fun ε : ℝ ↦ RbarPlus (E₁ + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E₁)))
    (hR₂ : Tendsto (fun ε : ℝ ↦ RbarPlus (E₂ + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E₂)))
    (hg11 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E₁ + ε) (E₁ + ε)) (𝓝[>] 0) (𝓝 (gPlusPlus c E₁ E₁)))
    (hg13 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E₁ (E₁ + ε)) (𝓝[>] 0) (𝓝 (gPlusPlus c E₁ E₁)))
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E₂ + ε) (E₂ + ε)) (𝓝[>] 0) (𝓝 (gPlusPlus c E₂ E₂)))
    (hg24 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E₂ (E₂ + ε)) (𝓝[>] 0) (𝓝 (gPlusPlus c E₂ E₂)))
    (hg14 : Tendsto (fun ε : ℝ ↦ gPlusMinus c E₁ (E₂ + ε)) (𝓝[>] 0) (𝓝 (gPlusMinus c E₁ E₂)))
    (hg32 : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E₁ + ε) E₂) (𝓝[>] 0) (𝓝 (gPlusMinus c E₁ E₂)))
    (hg34 : Tendsto (fun p : ℝ × ℝ ↦ gPlusMinus c (E₁ + p.1) (E₂ + p.2))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (gPlusMinus c E₁ E₂)))
    (hdd : Tendsto (fun p : ℝ × ℝ ↦ ∑ i, cDeriv (E₁ + p.1) i * star (cDeriv (E₂ + p.2) i))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (∑ i, cDeriv E₁ i * star (cDeriv E₂ i))))
    (hd1 : Tendsto (fun p : ℝ × ℝ ↦
        ∑ i, cDeriv (E₁ + p.1) i * ((c E₁ - c (E₁ + p.1)) +
          (star (c E₂) - star (c (E₂ + p.2)))) i)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0))
    (hd2 : Tendsto (fun p : ℝ × ℝ ↦
        ∑ i, star (cDeriv (E₂ + p.2) i) * ((c E₁ - c (E₁ + p.1)) +
          (star (c E₂) - star (c (E₂ + p.2)))) i)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun p : ℝ × ℝ ↦ gaussianExpectation k (fun ω ↦
        (RbarPlus (E₁ + p.1) + gaussianLin (cDeriv (E₁ + p.1)) ω) *
          (star (RbarPlus (E₂ + p.2)) + gaussianLin (star (cDeriv (E₂ + p.2))) ω) *
          twoDipole true false true false C C C C
            (Nbar E₁) (Nbar E₂) (Nbar (E₁ + p.1)) (Nbar (E₂ + p.2))
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
            (gaussianLin (c (E₁ + p.1)) ω) (gaussianLin (c (E₂ + p.2)) ω)))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (gaussianExpectation k (fun ω ↦
        (RbarPlus E₁ + gaussianLin (cDeriv E₁) ω) *
          (star (RbarPlus E₂) + gaussianLin (star (cDeriv E₂)) ω)))) := by
  intro C
  let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) F (𝓝[>] 0) := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) F (𝓝[>] 0) := tendsto_snd
  have hphase : Tendsto (fun p : ℝ × ℝ ↦ I * (Real.pi : ℂ) *
      ((Nbar (E₁ + p.1) - Nbar E₁ - (Nbar (E₂ + p.2) - Nbar E₂) : ℝ) : ℂ)) F (𝓝 0) := by
    have h1 := ((hN₁.comp hfst).sub_const (Nbar E₁)).sub ((hN₂.comp hsnd).sub_const (Nbar E₂))
    rw [sub_self, sub_self, sub_self] at h1
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).const_mul (I * (Real.pi : ℂ))
    rw [Complex.ofReal_zero, mul_zero] at h2; exact h2
  have hq1 : Tendsto (fun p : ℝ × ℝ ↦ gPlusPlus c E₁ E₁ / 2 +
      gPlusPlus c (E₁ + p.1) (E₁ + p.1) / 2 - gPlusPlus c E₁ (E₁ + p.1)) F (𝓝 0) := by
    have h := (((hg11.comp hfst).div_const 2).const_add
      (gPlusPlus c E₁ E₁ / 2)).sub (hg13.comp hfst)
    rw [add_halves, sub_self] at h; exact h
  have hq2 : Tendsto (fun p : ℝ × ℝ ↦ gMinusMinus c E₂ E₂ / 2 +
      gMinusMinus c (E₂ + p.2) (E₂ + p.2) / 2 - gMinusMinus c E₂ (E₂ + p.2)) F (𝓝 0) := by
    have h22' : Tendsto (fun p : ℝ × ℝ ↦ gMinusMinus c (E₂ + p.2) (E₂ + p.2)) F
        (𝓝 (gMinusMinus c E₂ E₂)) := by
      have h := (continuous_star.tendsto _).comp (hg22.comp hsnd)
      rw [← (twoPoint_symmetries c E₂ E₂).2.1] at h
      exact h.congr fun p ↦ ((twoPoint_symmetries c (E₂ + p.2) (E₂ + p.2)).2.1).symm
    have h24' : Tendsto (fun p : ℝ × ℝ ↦ gMinusMinus c E₂ (E₂ + p.2)) F
        (𝓝 (gMinusMinus c E₂ E₂)) := by
      have h := (continuous_star.tendsto _).comp (hg24.comp hsnd)
      rw [← (twoPoint_symmetries c E₂ E₂).2.1] at h
      exact h.congr fun p ↦ ((twoPoint_symmetries c E₂ (E₂ + p.2)).2.1).symm
    have h := ((h22'.div_const 2).const_add (gMinusMinus c E₂ E₂ / 2)).sub h24'
    rw [add_halves, sub_self] at h; exact h
  have hq3 : Tendsto (fun p : ℝ × ℝ ↦ gPlusMinus c E₁ E₂ - gPlusMinus c E₁ (E₂ + p.2) -
      gPlusMinus c (E₁ + p.1) E₂ + gPlusMinus c (E₁ + p.1) (E₂ + p.2)) F (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := gPlusMinus c E₁ E₂)).sub (hg14.comp hsnd)).sub
      (hg32.comp hfst)).add hg34
    rw [sub_self, zero_sub, neg_add_cancel] at h; exact h
  have hexp : Tendsto (fun p : ℝ × ℝ ↦ cexp (I * (Real.pi : ℂ) *
      ((Nbar (E₁ + p.1) - Nbar E₁ - (Nbar (E₂ + p.2) - Nbar E₂) : ℝ) : ℂ) +
      (gPlusPlus c E₁ E₁ / 2 + gPlusPlus c (E₁ + p.1) (E₁ + p.1) / 2 -
        gPlusPlus c E₁ (E₁ + p.1)) +
      (gMinusMinus c E₂ E₂ / 2 + gMinusMinus c (E₂ + p.2) (E₂ + p.2) / 2 -
        gMinusMinus c E₂ (E₂ + p.2)) +
      (gPlusMinus c E₁ E₂ - gPlusMinus c E₁ (E₂ + p.2) -
        gPlusMinus c (E₁ + p.1) E₂ + gPlusMinus c (E₁ + p.1) (E₂ + p.2)))) F (𝓝 1) := by
    have harg := ((hphase.add hq1).add hq2).add hq3
    simp only [add_zero] at harg
    have h := (Complex.continuous_exp.tendsto 0).comp harg
    rw [Complex.exp_zero] at h; exact h
  have hpref : Tendsto (fun p : ℝ × ℝ ↦
      (∑ i, cDeriv (E₁ + p.1) i * star (cDeriv (E₂ + p.2) i)) +
        (RbarPlus (E₁ + p.1) + ∑ i, cDeriv (E₁ + p.1) i *
          ((c E₁ - c (E₁ + p.1)) + (star (c E₂) - star (c (E₂ + p.2)))) i) *
        (star (RbarPlus (E₂ + p.2)) + ∑ i, star (cDeriv (E₂ + p.2) i) *
          ((c E₁ - c (E₁ + p.1)) + (star (c E₂) - star (c (E₂ + p.2)))) i)) F
      (𝓝 ((∑ i, cDeriv E₁ i * star (cDeriv E₂ i)) + RbarPlus E₁ * star (RbarPlus E₂))) := by
    have h1 := (hR₁.comp hfst).add hd1
    have h2 := ((continuous_star.tendsto _).comp (hR₂.comp hsnd)).add hd2
    rw [add_zero] at h1 h2; exact hdd.add (h1.mul h2)
  have hlim : gaussianExpectation k (fun ω ↦
      (RbarPlus E₁ + gaussianLin (cDeriv E₁) ω) *
        (star (RbarPlus E₂) + gaussianLin (star (cDeriv E₂)) ω)) =
      (∑ i, cDeriv E₁ i * star (cDeriv E₂ i)) + RbarPlus E₁ * star (RbarPlus E₂) := by
    simpa [Pi.star_apply] using gaussianExpectation_lin_mul_lin_mul_cexp
      (RbarPlus E₁) (star (RbarPlus E₂)) 0 (cDeriv E₁) (star (cDeriv E₂)) 0
  rw [hlim]
  have htot := hpref.mul hexp; rw [mul_one] at htot
  exact htot.congr fun p ↦ (gaussianExpectation_twoPoint_cisCis hr phi Nbar RbarPlus c cDeriv
    E₁ E₂ (E₁ + p.1) (E₂ + p.2)).symm

end CisCisRamp

/-! ### Section 2.4: Trans-Trans Plateau -/

section TransTransPlateau

private lemma transTransOpp_quad_eq {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ E₃ E₄ : ℝ) :
    (∑ i, ((star (c E₁) - c E₃) + (c E₂ - star (c E₄))) i ^ 2) / 2 =
      (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusMinus c E₃ E₁) +
        (gPlusPlus c E₂ E₂ / 2 + gMinusMinus c E₄ E₄ / 2 - gPlusMinus c E₂ E₄) +
        (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₄ - gPlusPlus c E₃ E₂ + gPlusMinus c E₃ E₄) := by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.star_apply]
  rw [sum_add_sq_div_two (fun i ↦ star (c E₁ i) - c E₃ i) (fun i ↦ c E₂ i - star (c E₄ i)),
    sum_sub_sq_div_two' (fun i ↦ star (c E₁ i)) (c E₃),
    sum_sub_sq_div_two' (c E₂) (fun i ↦ star (c E₄ i))]
  have hcross : ∑ i, (star (c E₁ i) - c E₃ i) * (c E₂ i - star (c E₄ i)) =
      gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₄ - gPlusPlus c E₃ E₂ + gPlusMinus c E₃ E₄ := by
    simp only [gPlusMinus_apply, gMinusMinus_apply, gPlusPlus_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    have h1 : ∑ i, star (c E₁ i) * c E₂ i = ∑ i, c E₂ i * star (c E₁ i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]; ring
  have hpm24 : ∑ i, star (c E₄ i) * c E₂ i = gPlusMinus c E₂ E₄ := by
    rw [gPlusMinus_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcross, hpm24, ← gMinusMinus_apply, ← gPlusPlus_apply, ← gPlusMinus_apply,
    ← gPlusPlus_apply, ← gMinusMinus_apply]

private lemma cexp_neg_gPlusMinus_factor {k : ℕ} (c : ℝ → Fin k → ℂ) (x y : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    cexp (-gPlusMinus c x y) =
        (-I * (ε : ℂ)) * cexp (-(gPlusMinus c x y + Complex.log (-I * (ε : ℂ)))) ∧
      cexp (-gPlusMinus c y x) =
        (I * (ε : ℂ)) * cexp (-star (gPlusMinus c x y + Complex.log (-I * (ε : ℂ)))) := by
  have hne : -I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hε.ne')
  have h1 : cexp (-gPlusMinus c x y) =
      (-I * (ε : ℂ)) * cexp (-(gPlusMinus c x y + Complex.log (-I * (ε : ℂ)))) := by
    nth_rw 1 [← Complex.exp_log hne]; rw [← Complex.exp_add]; congr 1; ring
  refine ⟨h1, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) h1
  simp only [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    neg_neg] at hconj
  rwa [← Complex.star_def, (twoPoint_symmetries c x y).2.2] at hconj

private lemma cexp_gPlusMinus_factor {k : ℕ} (c : ℝ → Fin k → ℂ) (x y : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    cexp (gPlusMinus c x y) =
        (-I * (ε : ℂ))⁻¹ * cexp (gPlusMinus c x y + Complex.log (-I * (ε : ℂ))) ∧
      cexp (gPlusMinus c y x) =
        (I * (ε : ℂ))⁻¹ * cexp (star (gPlusMinus c x y + Complex.log (-I * (ε : ℂ)))) := by
  have hne : -I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hε.ne')
  have h1 : cexp (gPlusMinus c x y) =
      (-I * (ε : ℂ))⁻¹ * cexp (gPlusMinus c x y + Complex.log (-I * (ε : ℂ))) := by
    rw [Complex.exp_add, Complex.exp_log hne, ← mul_assoc, mul_comm _ (cexp _), mul_assoc,
      inv_mul_cancel₀ hne, mul_one]
  refine ⟨h1, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) h1
  simp only [← Complex.exp_conj, map_mul, map_inv₀, map_neg, Complex.conj_I, Complex.conj_ofReal,
    neg_neg] at hconj
  rwa [← Complex.star_def, (twoPoint_symmetries c x y).2.2] at hconj

private lemma neg_I_mul_I_mul_sq (ε : ℝ) : (-I * (ε : ℂ)) * (I * (ε : ℂ)) = (ε : ℂ) ^ 2 := by
  calc (-I * (ε : ℂ)) * (I * (ε : ℂ)) = -(I ^ 2) * (ε : ℂ) ^ 2 := by ring
    _ = (ε : ℂ) ^ 2 := by rw [I_sq]; ring

/-- Exact Gaussian Wick expectation of the opposite-orientation trans-trans sector
`F{R_{3+} R_{4-} 𝓩^{-+}_{+-}}`. -/
theorem gaussianExpectation_twoPoint_transTrans {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ E₃ E₄ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    let a : Fin k → ℂ := (star (c E₁) - c E₃) + (c E₂ - star (c E₄))
    gaussianExpectation k (fun ω ↦
        (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
          (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
          twoDipole false true true false C C C C (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
            (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      ((∑ i, cDeriv E₃ i * star (cDeriv E₄ i)) +
          (RbarPlus E₃ + ∑ i, cDeriv E₃ i * a i) *
            (star (RbarPlus E₄) + ∑ i, star (cDeriv E₄ i) * a i)) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₃ + Nbar E₁ - (Nbar E₄ + Nbar E₂) : ℝ) : ℂ) +
          (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusMinus c E₃ E₁) +
          (gPlusPlus c E₂ E₂ / 2 + gMinusMinus c E₄ E₄ / 2 - gPlusMinus c E₂ E₄) +
          (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₄ - gPlusPlus c E₃ E₂ +
            gPlusMinus c E₃ E₄)) := by
  intro C a
  have hfun : (fun ω ↦ (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
        (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
        twoDipole false true true false C C C C (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
          (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      fun ω ↦ (RbarPlus E₃ + gaussianLin (cDeriv E₃) ω) *
        (star (RbarPlus E₄) + gaussianLin (star (cDeriv E₄)) ω) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₃ + Nbar E₁ - (Nbar E₄ + Nbar E₂) : ℝ) : ℂ) +
          gaussianLin a ω) := by
    ext ω; rw [twoDipole_transTrans_opp_eq hr phi]
    simp only [a, gaussianLin_add, gaussianLin_sub, star_gaussianLin]
  rw [hfun, gaussianExpectation_lin_mul_lin_mul_cexp, transTransOpp_quad_eq]
  simp only [Pi.star_apply]
  congr 2; ring

/-- Exact correlation between opposite-orientation trans-bound resolvents:
`F{R̂^-_{++}(E₁) R̂^+_{--}(E₂)} = exp(ĝ₁ + ĝ₂ - c₁ - c₂) exp(2π i (N̄₁ - N̄₂))` times
`exp(g^{+-}_{21} - g^{--}_{12} - g^{++}_{12} + g^{+-}_{12})`. -/
theorem gaussianExpectation_transBoundCorr {k : ℕ} (gHat₁ gHat₂ c₁ c₂ Nbar₁ Nbar₂ phi : ℝ)
    (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦
        transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω *
          transBoundResolventMinusMinus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * ((Nbar₁ - Nbar₂ : ℝ) : ℂ)) *
        cexp (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₂ -
          gPlusPlus c E₁ E₂ + gPlusMinus c E₁ E₂) := by
  have hfun : (fun ω ↦ transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω *
        transBoundResolventMinusMinus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      fun ω ↦ cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) *
        (normalOrderedExp (I * ((2 * Real.pi * Nbar₁ - 2 * phi : ℝ) : ℂ)) (star (c E₁) - c E₁) ω *
          normalOrderedExp (-I * ((2 * Real.pi * Nbar₂ - 2 * phi : ℝ) : ℂ))
            (c E₂ - star (c E₂)) ω) := by
    ext ω; simp only [transBoundResolventPlusPlus_apply, transBoundResolventMinusMinus_apply]
    have hcoeff : I * cexp ((gHat₁ - c₁ : ℝ) : ℂ) * (-I * cexp ((gHat₂ - c₂ : ℝ) : ℂ)) =
        cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) := by
      calc I * cexp ((gHat₁ - c₁ : ℝ) : ℂ) * (-I * cexp ((gHat₂ - c₂ : ℝ) : ℂ))
          = -(I ^ 2) * (cexp ((gHat₁ - c₁ : ℝ) : ℂ) * cexp ((gHat₂ - c₂ : ℝ) : ℂ)) := by ring
        _ = cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) := by
            rw [I_sq, ← Complex.exp_add]; simp; congr 1; ring
    linear_combination (normalOrderedExp (I * ((2 * Real.pi * Nbar₁ - 2 * phi : ℝ) : ℂ))
      (star (c E₁) - c E₁) ω * normalOrderedExp (-I * ((2 * Real.pi * Nbar₂ - 2 * phi : ℝ) : ℂ))
      (c E₂ - star (c E₂)) ω) * hcoeff
  have hcross : ∑ i, (star (c E₁) - c E₁) i * (c E₂ - star (c E₂)) i =
      gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₂ - gPlusPlus c E₁ E₂ + gPlusMinus c E₁ E₂ := by
    simp only [Pi.sub_apply, Pi.star_apply, gPlusMinus_apply, gMinusMinus_apply, gPlusPlus_apply,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i, star (c E₁ i) * c E₂ i = ∑ i, c E₂ i * star (c E₁ i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]; ring
  rw [hfun, gaussianExpectation_const_mul, gaussianExpectation_normalOrderedExp_mul, hcross]
  simp only [← Complex.exp_add]; congr 1; push_cast; ring

private lemma star_div_two_add_div_two (z : ℂ) : star z / 2 + z / 2 = (z.re : ℂ) := by
  apply Complex.ext <;> simp [add_halves, neg_div]

/-- Double zero-pole cancellation in the trans-trans plateau sector: as `(ε₁, ε₂) → (0⁺, 0⁺)`,
the `1/ε₁` and `1/ε₂` poles cancel the `ε₁` and `ε₂`
zeros, yielding `F{R̂^-_{++}(E₁) R̂^+_{--}(E₂)}`. -/
theorem tendsto_gaussianExpectation_twoPoint_transTrans {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E₁ E₂ c₁ c₂ : ℝ) (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ)
    (g₁ g₂ dReg₁ dReg₂ dCross : ℂ)
    (hN₁ : Tendsto (fun ε : ℝ ↦ Nbar (E₁ + ε)) (𝓝[>] 0) (𝓝 (Nbar E₁)))
    (hN₂ : Tendsto (fun ε : ℝ ↦ Nbar (E₂ + ε)) (𝓝[>] 0) (𝓝 (Nbar E₂)))
    (hR₁ : Tendsto (fun ε : ℝ ↦ RbarPlus (E₁ + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E₁)))
    (hR₂ : Tendsto (fun ε : ℝ ↦ RbarPlus (E₂ + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E₂)))
    (hg11 : gPlusPlus c E₁ E₁ = g₁)
    (hg33 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E₁ + ε) (E₁ + ε)) (𝓝[>] 0) (𝓝 g₁))
    (hg22 : gPlusPlus c E₂ E₂ = g₂)
    (hg44 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E₂ + ε) (E₂ + ε)) (𝓝[>] 0) (𝓝 g₂))
    (hgpm1 : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E₁ + ε) E₁ + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (c₁ : ℂ)))
    (hgpm2 : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E₂ + ε) E₂ + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (c₂ : ℂ)))
    (hg14 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E₁ (E₂ + ε)) (𝓝[>] 0) (𝓝 (gPlusPlus c E₁ E₂)))
    (hg32 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E₁ + ε) E₂) (𝓝[>] 0) (𝓝 (gPlusPlus c E₁ E₂)))
    (hg34 : Tendsto (fun p : ℝ × ℝ ↦ gPlusMinus c (E₁ + p.1) (E₂ + p.2))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (gPlusMinus c E₁ E₂)))
    (hdd : Tendsto (fun p : ℝ × ℝ ↦ ∑ i, cDeriv (E₁ + p.1) i * star (cDeriv (E₂ + p.2) i))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 dCross))
    (hd1 : Tendsto (fun p : ℝ × ℝ ↦
        (∑ i, cDeriv (E₁ + p.1) i *
          ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i) + (p.1 : ℂ)⁻¹)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 dReg₁))
    (hd2 : Tendsto (fun p : ℝ × ℝ ↦
        (∑ i, star (cDeriv (E₂ + p.2) i) *
          ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i) + (p.2 : ℂ)⁻¹)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 dReg₂)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun p : ℝ × ℝ ↦ gaussianExpectation k (fun ω ↦
        (RbarPlus (E₁ + p.1) + gaussianLin (cDeriv (E₁ + p.1)) ω) *
          (star (RbarPlus (E₂ + p.2)) + gaussianLin (star (cDeriv (E₂ + p.2))) ω) *
          twoDipole false true true false C C C C
            (Nbar E₁) (Nbar E₂) (Nbar (E₁ + p.1)) (Nbar (E₂ + p.2))
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
            (gaussianLin (c (E₁ + p.1)) ω) (gaussianLin (c (E₂ + p.2)) ω)))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (gaussianExpectation k (fun ω ↦
        transBoundResolventPlusPlus g₁.re c₁ (Nbar E₁) phi (c E₁) ω *
          transBoundResolventMinusMinus g₂.re c₂ (Nbar E₂) phi (c E₂) ω))) := by
  intro C
  let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) F (𝓝[>] 0) := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) F (𝓝[>] 0) := tendsto_snd
  have hε1 : Tendsto (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) F (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).comp hfst
  have hε2 : Tendsto (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) F (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).comp hsnd
  have hf1 : Tendsto (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (RbarPlus (E₁ + p.1) +
      ∑ i, cDeriv (E₁ + p.1) i *
        ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i)) F (𝓝 (-1)) := by
    have hreg := (hε1.mul ((hR₁.comp hfst).add hd1)).sub_const (1 : ℂ)
    rw [zero_mul, zero_sub] at hreg
    refine hreg.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    simp only [Function.comp_apply]
    field_simp [Complex.ofReal_ne_zero.mpr (show 0 < p.1 from hp.1).ne']; ring
  have hf2 : Tendsto (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * (star (RbarPlus (E₂ + p.2)) +
      ∑ i, star (cDeriv (E₂ + p.2) i) *
        ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i)) F (𝓝 (-1)) := by
    have hR2' : Tendsto (fun p : ℝ × ℝ ↦ star (RbarPlus (E₂ + p.2))) F (𝓝 (star (RbarPlus E₂))) :=
      (continuous_star.tendsto _).comp (hR₂.comp hsnd)
    have hreg := (hε2.mul (hR2'.add hd2)).sub_const (1 : ℂ)
    rw [zero_mul, zero_sub] at hreg
    refine hreg.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    field_simp [Complex.ofReal_ne_zero.mpr (show 0 < p.2 from hp.2).ne']; ring
  have hpref : Tendsto (fun p : ℝ × ℝ ↦
      (p.1 : ℂ) * (p.2 : ℂ) *
        ((∑ i, cDeriv (E₁ + p.1) i * star (cDeriv (E₂ + p.2) i)) +
          (RbarPlus (E₁ + p.1) + ∑ i, cDeriv (E₁ + p.1) i *
            ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i) *
          (star (RbarPlus (E₂ + p.2)) + ∑ i, star (cDeriv (E₂ + p.2) i) *
            ((star (c E₁) - c (E₁ + p.1)) + (c E₂ - star (c (E₂ + p.2)))) i))) F (𝓝 1) := by
    have hconn := (hε1.mul hε2).mul hdd; rw [zero_mul, zero_mul] at hconn
    have hsum := hconn.add (hf1.mul hf2); rw [zero_add, neg_one_mul, neg_neg] at hsum
    exact hsum.congr fun p ↦ by ring
  have hphase : Tendsto (fun p : ℝ × ℝ ↦
      cexp (I * (Real.pi : ℂ) * ((Nbar (E₁ + p.1) + Nbar E₁ -
        (Nbar (E₂ + p.2) + Nbar E₂) : ℝ) : ℂ))) F
      (𝓝 (cexp (2 * (Real.pi : ℂ) * I * ((Nbar E₁ - Nbar E₂ : ℝ) : ℂ)))) := by
    have hN := ((hN₁.comp hfst).add_const (Nbar E₁)).sub ((hN₂.comp hsnd).add_const (Nbar E₂))
    have harg := ((Complex.continuous_ofReal.tendsto _).comp hN).const_mul (I * (Real.pi : ℂ))
    rw [show I * (Real.pi : ℂ) * ((Nbar E₁ + Nbar E₁ - (Nbar E₂ + Nbar E₂) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * I * ((Nbar E₁ - Nbar E₂ : ℝ) : ℂ) by push_cast; ring] at harg
    exact (Complex.continuous_exp.tendsto _).comp harg
  have hreg1 : Tendsto (fun p : ℝ × ℝ ↦
      cexp (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c (E₁ + p.1) (E₁ + p.1) / 2 -
        (gPlusMinus c (E₁ + p.1) E₁ + Complex.log (-I * (p.1 : ℂ))))) F
      (𝓝 (cexp ((g₁.re - c₁ : ℝ) : ℂ))) := by
    have hm11 : gMinusMinus c E₁ E₁ = star g₁ := by rw [(twoPoint_symmetries c E₁ E₁).2.1, hg11]
    have h := (((hg33.comp hfst).div_const 2).const_add (star g₁ / 2)).sub (hgpm1.comp hfst)
    rw [star_div_two_add_div_two, ← Complex.ofReal_sub, ← hm11] at h
    exact (Complex.continuous_exp.tendsto _).comp h
  have hreg2 : Tendsto (fun p : ℝ × ℝ ↦
      cexp (gPlusPlus c E₂ E₂ / 2 + gMinusMinus c (E₂ + p.2) (E₂ + p.2) / 2 -
        star (gPlusMinus c (E₂ + p.2) E₂ + Complex.log (-I * (p.2 : ℂ))))) F
      (𝓝 (cexp ((g₂.re - c₂ : ℝ) : ℂ))) := by
    have h44' : Tendsto (fun p : ℝ × ℝ ↦ gMinusMinus c (E₂ + p.2) (E₂ + p.2)) F (𝓝 (star g₂)) :=
      ((continuous_star.tendsto _).comp (hg44.comp hsnd)).congr fun p ↦
        ((twoPoint_symmetries c (E₂ + p.2) (E₂ + p.2)).2.1).symm
    have hpm2' : Tendsto (fun p : ℝ × ℝ ↦
        star (gPlusMinus c (E₂ + p.2) E₂ + Complex.log (-I * (p.2 : ℂ)))) F (𝓝 (c₂ : ℂ)) := by
      have h := (continuous_star.tendsto (c₂ : ℂ)).comp (hgpm2.comp hsnd)
      rw [Complex.star_def, Complex.conj_ofReal] at h; exact h
    have h := ((h44'.div_const 2).const_add (g₂ / 2)).sub hpm2'
    rw [add_comm (g₂ / 2), star_div_two_add_div_two, ← Complex.ofReal_sub] at h
    rw [hg22]; exact (Complex.continuous_exp.tendsto _).comp h
  have hcross : Tendsto (fun p : ℝ × ℝ ↦
      cexp (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ (E₂ + p.2) -
        gPlusPlus c (E₁ + p.1) E₂ + gPlusMinus c (E₁ + p.1) (E₂ + p.2))) F
      (𝓝 (cexp (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₂ -
        gPlusPlus c E₁ E₂ + gPlusMinus c E₁ E₂))) := by
    have hm14 : Tendsto (fun p : ℝ × ℝ ↦ gMinusMinus c E₁ (E₂ + p.2)) F
        (𝓝 (gMinusMinus c E₁ E₂)) := by
      have h := (continuous_star.tendsto _).comp (hg14.comp hsnd)
      rw [← (twoPoint_symmetries c E₁ E₂).2.1] at h
      exact h.congr fun p ↦ ((twoPoint_symmetries c E₁ (E₂ + p.2)).2.1).symm
    exact (Complex.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds.sub hm14).sub (hg32.comp hfst)).add hg34)
  have htot := hpref.mul (((hreg1.mul hreg2).mul hphase).mul hcross)
  rw [one_mul, ← Complex.exp_add,
    show ((g₁.re - c₁ : ℝ) : ℂ) + ((g₂.re - c₂ : ℝ) : ℂ) =
      ((g₁.re + g₂.re - c₁ - c₂ : ℝ) : ℂ) by push_cast; ring,
    ← gaussianExpectation_transBoundCorr g₁.re g₂.re c₁ c₂ (Nbar E₁) (Nbar E₂) phi c E₁ E₂] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  have hlog1 := (cexp_neg_gPlusMinus_factor c (E₁ + p.1) E₁ hp.1).1
  have hlog2 := (cexp_neg_gPlusMinus_factor c (E₂ + p.2) E₂ hp.2).2
  rw [gaussianExpectation_twoPoint_transTrans hr phi Nbar RbarPlus c cDeriv
    E₁ E₂ (E₁ + p.1) (E₂ + p.2)]
  set L1 := gPlusMinus c (E₁ + p.1) E₁ + Complex.log (-I * (p.1 : ℂ))
  set L2 := star (gPlusMinus c (E₂ + p.2) E₂ + Complex.log (-I * (p.2 : ℂ)))
  set A1 := gMinusMinus c E₁ E₁ / 2 + gPlusPlus c (E₁ + p.1) (E₁ + p.1) / 2
  set A2 := gPlusPlus c E₂ E₂ / 2 + gMinusMinus c (E₂ + p.2) (E₂ + p.2) / 2
  set P := I * (Real.pi : ℂ) *
    ((Nbar (E₁ + p.1) + Nbar E₁ - (Nbar (E₂ + p.2) + Nbar E₂) : ℝ) : ℂ)
  set X := gPlusMinus c E₂ E₁ - gMinusMinus c E₁ (E₂ + p.2) -
    gPlusPlus c (E₁ + p.1) E₂ + gPlusMinus c (E₁ + p.1) (E₂ + p.2)
  have hexp_eq : cexp (P + (A1 - gPlusMinus c (E₁ + p.1) E₁) +
      (A2 - gPlusMinus c E₂ (E₂ + p.2)) + X) =
      ((p.1 : ℂ) * (p.2 : ℂ)) * (cexp (A1 - L1) * cexp (A2 - L2) * cexp P * cexp X) := by
    have hsep : cexp (P + (A1 - gPlusMinus c (E₁ + p.1) E₁) +
        (A2 - gPlusMinus c E₂ (E₂ + p.2)) + X) =
        cexp (-gPlusMinus c (E₁ + p.1) E₁) * cexp (-gPlusMinus c E₂ (E₂ + p.2)) *
          cexp A1 * cexp A2 * cexp P * cexp X := by
      simp only [← Complex.exp_add]; congr 1; ring
    have hrecomb : cexp (-L1) * cexp (-L2) * cexp A1 * cexp A2 =
        cexp (A1 - L1) * cexp (A2 - L2) := by
      simp only [← Complex.exp_add]; congr 1; ring
    rw [hsep, hlog1, hlog2]
    calc (-I * (p.1 : ℂ) * cexp (-L1)) * (I * (p.2 : ℂ) * cexp (-L2)) *
            cexp A1 * cexp A2 * cexp P * cexp X
        = (-(I ^ 2)) * ((p.1 : ℂ) * (p.2 : ℂ)) *
            (cexp (-L1) * cexp (-L2) * cexp A1 * cexp A2) * cexp P * cexp X := by ring
      _ = _ := by rw [I_sq, hrecomb]; ring
  rw [hexp_eq]; ring

/-- Cancellation of non-universal functions `c(E)` and `ĝ(E)` as `E₁ - E₂ = ε → 0⁺`: with `E₁ =
E + ε/2` and `E₂ = E - ε/2`,
`(-i ε)(i ε) * exp(-2π i (N̄(E₁) - N̄(E₂))) * F{R̂^-_{++}(E₁) R̂^+_{--}(E₂)} → 1`. -/
theorem tendsto_transBoundCorr_mul_sq {k : ℕ} (E cE phi : ℝ) (gHat c₀ Nbar : ℝ → ℝ)
    (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hgHat1 : Tendsto (fun ε : ℝ ↦ gHat (E + ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hgHat2 : Tendsto (fun ε : ℝ ↦ gHat (E - ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hc1 : Tendsto (fun ε : ℝ ↦ c₀ (E + ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hc2 : Tendsto (fun ε : ℝ ↦ c₀ (E - ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hgpp : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε / 2) (E - ε / 2)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦
        gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ))) :
    Tendsto (fun ε : ℝ ↦
        ((-I * (ε : ℂ)) * (I * (ε : ℂ))) *
          cexp (-(2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ))) *
          gaussianExpectation k (fun ω ↦
            transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
              (Nbar (E + ε / 2)) phi (c (E + ε / 2)) ω *
            transBoundResolventMinusMinus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
              (Nbar (E - ε / 2)) phi (c (E - ε / 2)) ω))
      (𝓝[>] 0) (𝓝 1) := by
  have hgmm : Tendsto (fun ε : ℝ ↦ gMinusMinus c (E + ε / 2) (E - ε / 2))
      (𝓝[>] 0) (𝓝 (star gE)) :=
    ((continuous_star.tendsto gE).comp hgpp).congr fun ε ↦
      ((twoPoint_symmetries c (E + ε / 2) (E - ε / 2)).2.1).symm
  have hgpm_star : Tendsto (fun ε : ℝ ↦
      star (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))))
      (𝓝[>] 0) (𝓝 (cE : ℂ)) := by
    have h := (continuous_star.tendsto (cE : ℂ)).comp hgpm
    rw [Complex.star_def, Complex.conj_ofReal] at h; exact h
  have hreal : Tendsto (fun ε : ℝ ↦
      ((gHat (E + ε / 2) + gHat (E - ε / 2) - c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((2 * gE.re - 2 * cE : ℝ) : ℂ)) := by
    have h := ((hgHat1.add hgHat2).sub hc1).sub hc2
    rw [show gE.re + gE.re - cE - cE = 2 * gE.re - 2 * cE by ring] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h
  have hcancel : Tendsto (fun ε : ℝ ↦
      ((gHat (E + ε / 2) + gHat (E - ε / 2) - c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ) +
        (star (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))) -
          gMinusMinus c (E + ε / 2) (E - ε / 2) - gPlusPlus c (E + ε / 2) (E - ε / 2) +
          (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)))))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hreal.add (((hgpm_star.sub hgmm).sub hgpp).add hgpm)
    have hzero : ((2 * gE.re - 2 * cE : ℝ) : ℂ) + ((cE : ℂ) - star gE - gE + (cE : ℂ)) = 0 := by
      have hre2 : star gE + gE = 2 * (gE.re : ℂ) := by apply Complex.ext <;> simp [two_mul]
      push_cast; linear_combination -hre2
    rwa [hzero] at h
  have hexp := (Complex.continuous_exp.tendsto 0).comp hcancel
  rw [Complex.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  obtain ⟨h1, h2⟩ := cexp_gPlusMinus_factor c (E + ε / 2) (E - ε / 2) hε
  rw [gaussianExpectation_transBoundCorr]
  set R : ℂ := ((gHat (E + ε / 2) + gHat (E - ε / 2) -
    c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ)
  set L : ℂ := gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))
  set B : ℂ := -gMinusMinus c (E + ε / 2) (E - ε / 2) - gPlusPlus c (E + ε / 2) (E - ε / 2)
  set P : ℂ := 2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ)
  have hsep : cexp (gPlusMinus c (E - ε / 2) (E + ε / 2) -
      gMinusMinus c (E + ε / 2) (E - ε / 2) - gPlusPlus c (E + ε / 2) (E - ε / 2) +
      gPlusMinus c (E + ε / 2) (E - ε / 2)) =
      cexp (gPlusMinus c (E - ε / 2) (E + ε / 2)) *
        cexp (gPlusMinus c (E + ε / 2) (E - ε / 2)) * cexp B := by
    simp only [← Complex.exp_add]; congr 1; simp only [B]; ring
  have hrecomb : cexp R * cexp (star L) * cexp L * cexp B =
      cexp (R + (star L - gMinusMinus c (E + ε / 2) (E - ε / 2) -
        gPlusPlus c (E + ε / 2) (E - ε / 2) + L)) := by
    simp only [← Complex.exp_add]; congr 1; simp only [B]; ring
  have hph : cexp (-P) * cexp P = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hfac : ((-I * (ε : ℂ)) * (I * (ε : ℂ))) * ((I * (ε : ℂ))⁻¹ * (-I * (ε : ℂ))⁻¹) = 1 := by
    field_simp [I_ne_zero, hεc]
  rw [hsep, h1, h2]
  simp only [Function.comp_apply]
  rw [← hrecomb]
  calc cexp R * cexp (star L) * cexp L * cexp B
      = (((-I * (ε : ℂ)) * (I * (ε : ℂ))) * ((I * (ε : ℂ))⁻¹ * (-I * (ε : ℂ))⁻¹)) *
          (cexp (-P) * cexp P) * (cexp R * cexp (star L) * cexp L * cexp B) := by
        rw [hfac, hph, one_mul, one_mul]
    _ = _ := by ring

/-- Exact Gaussian expectation of the same-orientation trans-dipole product `𝓩^{--}_{++}`
(Sec. 2.4 remark): the cross-contraction is `g^{++}_{34} + g^{--}_{12} - g^{+-}_{32} - g^{+-}_{41}`.
-/
theorem gaussianExpectation_twoDipole_transTrans_same {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (E₁ E₂ E₃ E₄ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    gaussianExpectation k (fun ω ↦
        twoDipole false false true true C C C C (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
          (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      cexp (I * (Real.pi : ℂ) * ((Nbar E₃ + Nbar E₁ + Nbar E₄ + Nbar E₂ : ℝ) : ℂ) -
          4 * I * (phi : ℂ)) *
        cexp ((gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusMinus c E₃ E₁) +
          (gMinusMinus c E₂ E₂ / 2 + gPlusPlus c E₄ E₄ / 2 - gPlusMinus c E₄ E₂) +
          (gPlusPlus c E₃ E₄ + gMinusMinus c E₁ E₂ - gPlusMinus c E₃ E₂ - gPlusMinus c E₄ E₁)) := by
  intro C
  let a : Fin k → ℂ := (star (c E₁) - c E₃) + (star (c E₂) - c E₄)
  have hfun : (fun ω ↦ twoDipole false false true true C C C C
        (Nbar E₁) (Nbar E₂) (Nbar E₃) (Nbar E₄)
        (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)
        (gaussianLin (c E₃) ω) (gaussianLin (c E₄) ω)) =
      fun ω ↦ cexp ((I * (Real.pi : ℂ) * ((Nbar E₃ + Nbar E₁ + Nbar E₄ + Nbar E₂ : ℝ) : ℂ) -
        4 * I * (phi : ℂ)) + gaussianLin a ω) := by
    ext ω; rw [twoDipole_transTrans_same_eq hr phi]
    simp only [a, gaussianLin_add, gaussianLin_sub, star_gaussianLin]
  have hquad : (∑ i, a i ^ 2) / 2 =
      (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₃ E₃ / 2 - gPlusMinus c E₃ E₁) +
        (gMinusMinus c E₂ E₂ / 2 + gPlusPlus c E₄ E₄ / 2 - gPlusMinus c E₄ E₂) +
        (gPlusPlus c E₃ E₄ + gMinusMinus c E₁ E₂ - gPlusMinus c E₃ E₂ - gPlusMinus c E₄ E₁) := by
    simp only [a, Pi.add_apply, Pi.sub_apply, Pi.star_apply]
    rw [sum_add_sq_div_two (fun i ↦ star (c E₁ i) - c E₃ i) (fun i ↦ star (c E₂ i) - c E₄ i),
      sum_sub_sq_div_two' (fun i ↦ star (c E₁ i)) (c E₃),
      sum_sub_sq_div_two' (fun i ↦ star (c E₂ i)) (c E₄)]
    have hcross : ∑ i, (star (c E₁ i) - c E₃ i) * (star (c E₂ i) - c E₄ i) =
        gPlusPlus c E₃ E₄ + gMinusMinus c E₁ E₂ - gPlusMinus c E₃ E₂ - gPlusMinus c E₄ E₁ := by
      simp only [gPlusPlus_apply, gMinusMinus_apply, gPlusMinus_apply, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
      have h1 : ∑ i, star (c E₁ i) * c E₄ i = ∑ i, c E₄ i * star (c E₁ i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h1]; ring
    rw [hcross, ← gMinusMinus_apply, ← gPlusPlus_apply, ← gPlusMinus_apply,
      ← gMinusMinus_apply, ← gPlusPlus_apply, ← gPlusMinus_apply]
  rw [hfun, gaussianExpectation_cexp_lin, hquad, Complex.exp_add]

/-- Same-orientation trans-bound resolvent correlation (Sec. 2.4 remark):
`F{R̂^-_{++}(E₁) R̂^-_{++}(E₂)}` carries cross-contraction
`exp(g^{++}_{12} + g^{--}_{12} - g^{+-}_{12} - g^{+-}_{21})`. -/
theorem gaussianExpectation_transBoundCorr_sameOrient {k : ℕ}
    (gHat₁ gHat₂ c₁ c₂ Nbar₁ Nbar₂ phi : ℝ) (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦
        transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω *
          transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      -(cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * ((Nbar₁ + Nbar₂ : ℝ) : ℂ) - 4 * I * (phi : ℂ)) *
        cexp (gPlusPlus c E₁ E₂ + gMinusMinus c E₁ E₂ -
          gPlusMinus c E₁ E₂ - gPlusMinus c E₂ E₁)) := by
  have hfun : (fun ω ↦ transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω *
        transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      fun ω ↦ -(cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ)) *
        (normalOrderedExp (I * ((2 * Real.pi * Nbar₁ - 2 * phi : ℝ) : ℂ)) (star (c E₁) - c E₁) ω *
          normalOrderedExp (I * ((2 * Real.pi * Nbar₂ - 2 * phi : ℝ) : ℂ))
            (star (c E₂) - c E₂) ω) := by
    ext ω; simp only [transBoundResolventPlusPlus_apply]
    have hcoeff : I * cexp ((gHat₁ - c₁ : ℝ) : ℂ) * (I * cexp ((gHat₂ - c₂ : ℝ) : ℂ)) =
        -(cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ)) := by
      calc I * cexp ((gHat₁ - c₁ : ℝ) : ℂ) * (I * cexp ((gHat₂ - c₂ : ℝ) : ℂ))
          = I ^ 2 * (cexp ((gHat₁ - c₁ : ℝ) : ℂ) * cexp ((gHat₂ - c₂ : ℝ) : ℂ)) := by ring
        _ = -(cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ)) := by
            rw [I_sq, ← Complex.exp_add]; simp; congr 1; ring
    linear_combination (normalOrderedExp (I * ((2 * Real.pi * Nbar₁ - 2 * phi : ℝ) : ℂ))
      (star (c E₁) - c E₁) ω * normalOrderedExp (I * ((2 * Real.pi * Nbar₂ - 2 * phi : ℝ) : ℂ))
      (star (c E₂) - c E₂) ω) * hcoeff
  have hcross : ∑ i, (star (c E₁) - c E₁) i * (star (c E₂) - c E₂) i =
      gPlusPlus c E₁ E₂ + gMinusMinus c E₁ E₂ - gPlusMinus c E₁ E₂ - gPlusMinus c E₂ E₁ := by
    simp only [Pi.sub_apply, Pi.star_apply, gPlusPlus_apply, gMinusMinus_apply, gPlusMinus_apply,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i, star (c E₁ i) * c E₂ i = ∑ i, c E₂ i * star (c E₁ i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]; ring
  rw [hfun, gaussianExpectation_const_mul, gaussianExpectation_normalOrderedExp_mul, hcross,
    neg_mul]
  congr 1; simp only [← Complex.exp_add]; congr 1; push_cast; ring

/-- Same-orientation trans-bound correlators vanish at second order `O(ε²)` rather than producing a
`1/ε²` pole as `ε = E₁ - E₂ → 0⁺` (Sec. 2.4 remark). -/
theorem tendsto_transBoundCorr_sameOrient_div_sq {k : ℕ} (E cE phi : ℝ) (gHat c₀ Nbar : ℝ → ℝ)
    (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hN1 : Tendsto (fun ε : ℝ ↦ Nbar (E + ε / 2)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hN2 : Tendsto (fun ε : ℝ ↦ Nbar (E - ε / 2)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hgHat1 : Tendsto (fun ε : ℝ ↦ gHat (E + ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hgHat2 : Tendsto (fun ε : ℝ ↦ gHat (E - ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hc1 : Tendsto (fun ε : ℝ ↦ c₀ (E + ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hc2 : Tendsto (fun ε : ℝ ↦ c₀ (E - ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hgpp : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε / 2) (E - ε / 2)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦
        gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ))) :
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) ^ 2)⁻¹ * gaussianExpectation k (fun ω ↦
        transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
          (Nbar (E + ε / 2)) phi (c (E + ε / 2)) ω *
        transBoundResolventPlusPlus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
          (Nbar (E - ε / 2)) phi (c (E - ε / 2)) ω))
      (𝓝[>] 0)
      (𝓝 (-(cexp ((4 * gE.re - 4 * cE : ℝ) : ℂ) *
        cexp (4 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 4 * I * (phi : ℂ))))) := by
  have hgmm : Tendsto (fun ε : ℝ ↦ gMinusMinus c (E + ε / 2) (E - ε / 2))
      (𝓝[>] 0) (𝓝 (star gE)) :=
    ((continuous_star.tendsto gE).comp hgpp).congr fun ε ↦
      ((twoPoint_symmetries c (E + ε / 2) (E - ε / 2)).2.1).symm
  have hgpm_star : Tendsto (fun ε : ℝ ↦
      star (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))))
      (𝓝[>] 0) (𝓝 (cE : ℂ)) := by
    have h := (continuous_star.tendsto (cE : ℂ)).comp hgpm
    rw [Complex.star_def, Complex.conj_ofReal] at h; exact h
  have hph : Tendsto (fun ε : ℝ ↦
      cexp (2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) + Nbar (E - ε / 2) : ℝ) : ℂ) -
        4 * I * (phi : ℂ))) (𝓝[>] 0)
      (𝓝 (cexp (4 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 4 * I * (phi : ℂ)))) := by
    have harg := (((Complex.continuous_ofReal.tendsto _).comp (hN1.add hN2)).const_mul
      (2 * (Real.pi : ℂ) * I)).sub_const (4 * I * (phi : ℂ))
    rw [show 2 * (Real.pi : ℂ) * I * ((Nbar E + Nbar E : ℝ) : ℂ) - 4 * I * (phi : ℂ) =
      4 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 4 * I * (phi : ℂ) by push_cast; ring] at harg
    exact (Complex.continuous_exp.tendsto _).comp harg
  have hamp : Tendsto (fun ε : ℝ ↦
      cexp (((gHat (E + ε / 2) + gHat (E - ε / 2) - c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ) +
        (gPlusPlus c (E + ε / 2) (E - ε / 2) + gMinusMinus c (E + ε / 2) (E - ε / 2) -
          (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))) -
          star (gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))))))
      (𝓝[>] 0) (𝓝 (cexp ((4 * gE.re - 4 * cE : ℝ) : ℂ))) := by
    have hreal : Tendsto (fun ε : ℝ ↦
        ((gHat (E + ε / 2) + gHat (E - ε / 2) - c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((2 * gE.re - 2 * cE : ℝ) : ℂ)) := by
      have h := ((hgHat1.add hgHat2).sub hc1).sub hc2
      rw [show gE.re + gE.re - cE - cE = 2 * gE.re - 2 * cE by ring] at h
      exact (Complex.continuous_ofReal.tendsto _).comp h
    have harg := hreal.add (((hgpp.add hgmm).sub hgpm).sub hgpm_star)
    have heq : ((2 * gE.re - 2 * cE : ℝ) : ℂ) + (gE + star gE - (cE : ℂ) - (cE : ℂ)) =
        ((4 * gE.re - 4 * cE : ℝ) : ℂ) := by
      have hre2 : gE + star gE = 2 * (gE.re : ℂ) := by apply Complex.ext <;> simp [two_mul]
      push_cast; linear_combination hre2
    rw [heq] at harg; exact (Complex.continuous_exp.tendsto _).comp harg
  refine (hamp.mul hph).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  obtain ⟨h1, h2⟩ := cexp_neg_gPlusMinus_factor c (E + ε / 2) (E - ε / 2) hε
  rw [gaussianExpectation_transBoundCorr_sameOrient, mul_neg]
  congr 1
  set R : ℂ := ((gHat (E + ε / 2) + gHat (E - ε / 2) -
    c₀ (E + ε / 2) - c₀ (E - ε / 2) : ℝ) : ℂ)
  set S : ℂ := gPlusPlus c (E + ε / 2) (E - ε / 2) + gMinusMinus c (E + ε / 2) (E - ε / 2)
  set L : ℂ := gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ))
  set P : ℂ := 2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) + Nbar (E - ε / 2) : ℝ) : ℂ) -
    4 * I * (phi : ℂ)
  have hsep : cexp (S - gPlusMinus c (E + ε / 2) (E - ε / 2) -
      gPlusMinus c (E - ε / 2) (E + ε / 2)) =
      cexp S * cexp (-gPlusMinus c (E + ε / 2) (E - ε / 2)) *
        cexp (-gPlusMinus c (E - ε / 2) (E + ε / 2)) := by
    simp only [← Complex.exp_add, sub_eq_add_neg]
  have hrecomb : cexp R * cexp S * cexp (-L) * cexp (-star L) = cexp (R + (S - L - star L)) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have hsq : ((ε : ℂ) ^ 2)⁻¹ * ((-I * (ε : ℂ)) * (I * (ε : ℂ))) = 1 := by
    rw [neg_I_mul_I_mul_sq, inv_mul_cancel₀ (pow_ne_zero 2 hεc)]
  rw [hsep, h1, h2, ← hrecomb]
  calc cexp R * cexp S * cexp (-L) * cexp (-star L) * cexp P
      = (((ε : ℂ) ^ 2)⁻¹ * ((-I * (ε : ℂ)) * (I * (ε : ℂ)))) *
          (cexp R * cexp S * cexp (-L) * cexp (-star L) * cexp P) := by rw [hsq, one_mul]
    _ = _ := by ring

end TransTransPlateau

/-! ### Section 2.4: Singular Correlation `C_sing`, Heisenberg Time, and Contact Term -/

section SingularCorrelation

/-- Heisenberg time `t_H = 2π ρ̄(E)` (Sec. 2.4). -/
noncomputable def heisenbergTime (ρbar : ℝ) : ℝ := 2 * Real.pi * ρbar

theorem heisenbergTime_def : heisenbergTime = fun ρbar ↦ 2 * Real.pi * ρbar := by rfl

@[simp] theorem heisenbergTime_apply (ρbar : ℝ) : heisenbergTime ρbar = 2 * Real.pi * ρbar := by
  rfl

/-- Regulated singular two-point spectral correlation `C_sing(E₁, E₂)`. -/
noncomputable def cSingReg (tH ε η : ℝ) : ℝ :=
  -(2 * Real.pi ^ 2)⁻¹ *
    (((ε : ℂ) + I * (η : ℂ))⁻¹ ^ 2 -
      cexp (I * (tH : ℂ) * (ε : ℂ)) / (((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ)))).re

theorem cSingReg_def : cSingReg = fun (tH ε η : ℝ) ↦ -(2 * Real.pi ^ 2)⁻¹ *
    (((ε : ℂ) + I * (η : ℂ))⁻¹ ^ 2 -
      cexp (I * (tH : ℂ) * (ε : ℂ)) / (((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ)))).re :=
  by rfl

@[simp] theorem cSingReg_apply (tH ε η : ℝ) : cSingReg tH ε η = -(2 * Real.pi ^ 2)⁻¹ *
    (((ε : ℂ) + I * (η : ℂ))⁻¹ ^ 2 -
      cexp (I * (tH : ℂ) * (ε : ℂ)) / (((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ)))).re :=
  by rfl

/-- Off-diagonal (`ε ≠ 0`) `η → 0⁺` limit of `cSingReg` equals `-(1 - cos(t_H ε)) / (2π² ε²)`. -/
theorem tendsto_cSingReg (tH : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Tendsto (cSingReg tH ε) (𝓝[>] 0)
      (𝓝 (-(1 - Real.cos (tH * ε)) / (2 * Real.pi ^ 2 * ε ^ 2))) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hη : Tendsto (fun η : ℝ ↦ I * (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul I
    rw [Complex.ofReal_zero, mul_zero] at h; exact h
  have hadd : Tendsto (fun η : ℝ ↦ (ε : ℂ) + I * (η : ℂ)) (𝓝[>] 0) (𝓝 (ε : ℂ)) := by
    simpa [add_zero] using hη.const_add (ε : ℂ)
  have hsub : Tendsto (fun η : ℝ ↦ (ε : ℂ) - I * (η : ℂ)) (𝓝[>] 0) (𝓝 (ε : ℂ)) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (ε : ℂ))).sub hη
  have hterm1 : Tendsto (fun η : ℝ ↦ ((ε : ℂ) + I * (η : ℂ))⁻¹ ^ 2)
      (𝓝[>] 0) (𝓝 ((ε : ℂ)⁻¹ ^ 2)) := (hadd.inv₀ hεc).pow 2
  have hterm2 : Tendsto (fun η : ℝ ↦ cexp (I * (tH : ℂ) * (ε : ℂ)) /
      (((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ))))
      (𝓝[>] 0) (𝓝 (cexp (I * (tH : ℂ) * (ε : ℂ)) / ((ε : ℂ) * (ε : ℂ)))) :=
    tendsto_const_nhds.div (hadd.mul hsub) (mul_ne_zero hεc hεc)
  have hlim := ((Complex.continuous_re.tendsto _).comp (hterm1.sub hterm2)).const_mul
    (-(2 * Real.pi ^ 2)⁻¹)
  have hval : -(2 * Real.pi ^ 2)⁻¹ *
      ((ε : ℂ)⁻¹ ^ 2 - cexp (I * (tH : ℂ) * (ε : ℂ)) / ((ε : ℂ) * (ε : ℂ))).re =
      -(1 - Real.cos (tH * ε)) / (2 * Real.pi ^ 2 * ε ^ 2) := by
    have h1 : ((ε : ℂ)⁻¹ ^ 2).re = (ε ^ 2)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re, inv_pow]
    have h2 : (cexp (I * (tH : ℂ) * (ε : ℂ)) / ((ε : ℂ) * (ε : ℂ))).re =
        Real.cos (tH * ε) / ε ^ 2 := by
      rw [show I * (tH : ℂ) * (ε : ℂ) = ((tH * ε : ℝ) : ℂ) * I by push_cast; ring,
        show (ε : ℂ) * (ε : ℂ) = ((ε ^ 2 : ℝ) : ℂ) by push_cast; ring,
        div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, div_eq_mul_inv]
    rw [Complex.sub_re, h1, h2]; field_simp [Real.pi_ne_zero, hε]
  rw [hval] at hlim
  exact hlim.congr fun η ↦ (cSingReg_apply tH ε η).symm

/-- Contact-term denominator identity `1 / ((ε + iη)(ε - iη)) = 1 / (ε² + η²)`. -/
theorem one_div_add_mul_sub_eq_inv_sq_add_sq (ε η : ℝ) :
    (1 : ℂ) / (((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ))) =
      ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)⁻¹ := by
  have h : ((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ)) = ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) := by
    calc ((ε : ℂ) + I * (η : ℂ)) * ((ε : ℂ) - I * (η : ℂ))
        = (ε : ℂ) ^ 2 - I ^ 2 * (η : ℂ) ^ 2 := by ring
      _ = ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
  rw [h, one_div]

/-- Contact-term Lorentzian integral `∫ ε, 1 / (ε² + η²) = π / η` for `η > 0`. -/
theorem integral_inv_sq_add_sq {η : ℝ} (hη : 0 < η) :
    ∫ ε : ℝ, (ε ^ 2 + η ^ 2)⁻¹ = Real.pi / η := by
  have hF := Fourier.exp_neg_mul_abs_eq_integral hη 0
  have hcast : (∫ ε : ℝ, cexp (I * ((ε * 0 : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) =
      ((∫ ε : ℝ, (ε ^ 2 + η ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hfun : (fun ε : ℝ ↦ cexp (I * ((ε * 0 : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) =
        fun ε : ℝ ↦ (((ε ^ 2 + η ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext ε; simp [div_eq_mul_inv]
    rw [hfun, integral_complex_ofReal]
  rw [hcast] at hF
  have hre := congrArg Complex.re hF
  simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, Complex.one_re,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  field_simp [Real.pi_ne_zero, hη.ne'] at hre ⊢; linarith

/-- Remark 2 contact-term cutoff: setting `η = 1 / t_H = 1 / (2π ρ̄)` gives `1 / (2π η) = ρ̄`. -/
theorem contactTerm_cutoff_eq_rhoBar {ρbar : ℝ} (hρ : 0 < ρbar) :
    (2 * Real.pi * (heisenbergTime ρbar)⁻¹)⁻¹ = ρbar := by
  rw [heisenbergTime_apply]; field_simp [Real.pi_ne_zero, hρ.ne']

/-- Four-phase decomposition of `1 - cos(t_H ε)` into ramp and `±t_H`-shifted plateau terms. -/
theorem one_sub_cos_eq_four_phases (tH ε : ℝ) :
    ((1 - Real.cos (tH * ε) : ℝ) : ℂ) =
      (1 / 2 : ℂ) + 1 / 2 - (1 / 2) * cexp (I * (tH : ℂ) * (ε : ℂ)) -
        (1 / 2) * cexp (-I * (tH : ℂ) * (ε : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
  rw [show (tH : ℂ) * (ε : ℂ) * I = I * (tH : ℂ) * (ε : ℂ) by ring,
    show -((tH : ℂ) * (ε : ℂ)) * I = -I * (tH : ℂ) * (ε : ℂ) by ring]
  ring

end SingularCorrelation

/-! ### Section 2.4: Time-Domain Fourier Transform and Ramp-to-Plateau SFF -/

section FourierTransformSFF

/-- Regulated time-domain Fourier transform of the ramp term:
`-(2π²)⁻¹ ∫ ε, exp(i ε t) / (ε² + η²)`. -/
noncomputable def rampFTReg (t η : ℝ) : ℂ :=
  -((2 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ))

theorem rampFTReg_def : rampFTReg = fun (t η : ℝ) ↦ -((2 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by rfl

@[simp] theorem rampFTReg_apply (t η : ℝ) : rampFTReg t η = -((2 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by rfl

/-- Regulated time-domain Fourier transform of the plateau term:
`(2π²)⁻¹ ∫ ε, exp(i ε t) cos(t_H ε) / (ε² + η²)`. -/
noncomputable def plateauFTReg (tH t η : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) * (Real.cos (tH * ε) : ℂ) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)

theorem plateauFTReg_def : plateauFTReg = fun (tH t η : ℝ) ↦ (2 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) * (Real.cos (tH * ε) : ℂ) /
      ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) := by rfl

@[simp] theorem plateauFTReg_apply (tH t η : ℝ) : plateauFTReg tH t η =
    (2 * (Real.pi : ℂ) ^ 2)⁻¹ *
      ∫ ε : ℝ, cexp (I * ((ε * t : ℝ) : ℂ)) * (Real.cos (tH * ε) : ℂ) /
        ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) := by rfl

private lemma lorentzian_fourier_integral {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∫ ε : ℝ, cexp (I * ((ε * s : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) =
      (((Real.pi / η) * Real.exp (-(η * |s|)) : ℝ) : ℂ) := by
  have hF := Fourier.exp_neg_mul_abs_eq_integral hη s
  have hinv : ((Real.pi / η : ℝ) : ℂ) * ((η / Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; norm_cast; field_simp [Real.pi_ne_zero, hη.ne']
  calc ∫ ε : ℝ, cexp (I * ((ε * s : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)
      = ((Real.pi / η : ℝ) : ℂ) * (((η / Real.pi : ℝ) : ℂ) *
          ∫ ε : ℝ, cexp (I * ((ε * s : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = ((Real.pi / η : ℝ) : ℂ) * (Real.exp (-(η * |s|)) : ℂ) := by rw [← hF]
    _ = (((Real.pi / η) * Real.exp (-(η * |s|)) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]

/-- Exact closed-form evaluation of the regulated ramp Fourier transform:
`-(2π²)⁻¹ ∫ ε, exp(i ε t) / (ε² + η²) = -exp(-η |t|) / (2π η)`. -/
theorem rampFTReg_eq (t : ℝ) {η : ℝ} (hη : 0 < η) :
    rampFTReg t η = ((-(Real.exp (-(η * |t|)) / (2 * Real.pi * η)) : ℝ) : ℂ) := by
  rw [rampFTReg_apply, lorentzian_fourier_integral hη t]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hη.ne']

private lemma integrable_cexp_div_lorentzian {η : ℝ} (hη : 0 < η) (s : ℝ) :
    Integrable (fun ε : ℝ ↦ cexp (I * ((ε * s : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by
  refine Fourier.integrable_div_sq_add_sq_of_bounded hη (M := 1) _
    (Continuous.aestronglyMeasurable (by fun_prop)) fun ε ↦ ?_
  rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]

/-- Exact closed-form evaluation of the regulated plateau Fourier transform:
`(2π²)⁻¹ ∫ ε, exp(i ε t) cos(t_H ε) / (ε² + η²) = (exp(-η |t + t_H|) + exp(-η |t - t_H|)) / (4π η)`.
-/
theorem plateauFTReg_eq (tH t : ℝ) {η : ℝ} (hη : 0 < η) :
    plateauFTReg tH t η =
      (((Real.exp (-(η * |t + tH|)) + Real.exp (-(η * |t - tH|))) /
        (4 * Real.pi * η) : ℝ) : ℂ) := by
  have hsplit : (fun ε : ℝ ↦ cexp (I * ((ε * t : ℝ) : ℂ)) * (Real.cos (tH * ε) : ℂ) /
        ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) =
      fun ε : ℝ ↦ (2 : ℂ)⁻¹ * (cexp (I * ((ε * (t + tH) : ℝ) : ℂ)) /
        ((ε ^ 2 + η ^ 2 : ℝ) : ℂ) +
        cexp (I * ((ε * (t - tH) : ℝ) : ℂ)) / ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by
    ext ε
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : cexp (I * ((ε * t : ℝ) : ℂ)) * cexp (((tH * ε : ℝ) : ℂ) * I) =
        cexp (I * ((ε * (t + tH) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : cexp (I * ((ε * t : ℝ) : ℂ)) * cexp (-((tH * ε : ℝ) : ℂ) * I) =
        cexp (I * ((ε * (t - tH) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc cexp (I * ((ε * t : ℝ) : ℂ)) *
            ((cexp (((tH * ε : ℝ) : ℂ) * I) + cexp (-((tH * ε : ℝ) : ℂ) * I)) / 2) /
            ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)
        = (2 : ℂ)⁻¹ *
            ((cexp (I * ((ε * t : ℝ) : ℂ)) * cexp (((tH * ε : ℝ) : ℂ) * I) +
              cexp (I * ((ε * t : ℝ) : ℂ)) * cexp (-((tH * ε : ℝ) : ℂ) * I)) /
              ((ε ^ 2 + η ^ 2 : ℝ) : ℂ)) := by ring
      _ = _ := by rw [h1, h2, add_div]
  rw [plateauFTReg_apply, hsplit, integral_const_mul,
    integral_add (integrable_cexp_div_lorentzian hη _) (integrable_cexp_div_lorentzian hη _),
    lorentzian_fourier_integral hη (t + tH), lorentzian_fourier_integral hη (t - tH)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hη.ne']; ring

private lemma exp_neg_sub_linear_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (by fun_prop : Differentiable ℝ f).differentiableOn fun u _ ↦ ?_
    have hd : HasDerivAt f (-1 + u + Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v + v ^ 2 / 2) (-1 + u) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      exact (h1.sub h2).congr_deriv (by ring)
    rw [hd.deriv]; linarith [Real.add_one_le_exp (-u)]
  have h0 : f 0 ≤ f x := hf_mono (le_refl 0) hx hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0; dsimp only [f] at h0; linarith

/-- Small-`η` asymptotic expansion of the regulated ramp Fourier transform:
for `t ≥ 0`, `rampFTReg t η = -1/(2π η) + t/(2π) + O(η)` as `η → 0⁺`. -/
theorem rampFTReg_isBigO {t : ℝ} (ht : 0 ≤ t) :
    (fun η : ℝ ↦ rampFTReg t η - ((-(2 * Real.pi * η)⁻¹ + t / (2 * Real.pi) : ℝ) : ℂ))
      =O[𝓝[>] 0] (id : ℝ → ℝ) := by
  refine IsBigO.of_bound (t ^ 2 / (4 * Real.pi)) ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [rampFTReg_eq t hη, abs_of_nonneg ht, ← Complex.ofReal_sub, Complex.norm_real]
  obtain ⟨hlo, hhi⟩ := exp_neg_sub_linear_bounds (mul_nonneg hη.le ht)
  have hden : 0 < 2 * Real.pi * η := by positivity
  have hrew : -(Real.exp (-(η * t)) / (2 * Real.pi * η)) -
      (-(2 * Real.pi * η)⁻¹ + t / (2 * Real.pi)) =
      -((Real.exp (-(η * t)) - (1 - η * t)) / (2 * Real.pi * η)) := by
    field_simp [Real.pi_ne_zero, hη.ne']; ring
  rw [hrew, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hlo hden.le), id_eq,
    Real.norm_eq_abs, abs_of_pos hη]
  calc (Real.exp (-(η * t)) - (1 - η * t)) / (2 * Real.pi * η)
      ≤ ((η * t) ^ 2 / 2) / (2 * Real.pi * η) := div_le_div_of_nonneg_right hhi hden.le
    _ = t ^ 2 / (4 * Real.pi) * η := by field_simp [Real.pi_ne_zero, hη.ne']; ring

/-- Elementary identity `(t + t_H + |t - t_H|) / (4π) = max(t, t_H) / (2π)`. -/
theorem add_add_abs_sub_div_four_pi_eq_max (t tH : ℝ) :
    (t + tH + |t - tH|) / (4 * Real.pi) = max t tH / (2 * Real.pi) := by
  rcases le_total t tH with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp [Real.pi_ne_zero]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp [Real.pi_ne_zero]; ring

/-- Small-`η` asymptotic expansion of the regulated plateau Fourier transform: for `t ≥ 0, t_H ≥ 0`,
`plateauFTReg t_H t η = 1/(2π η) - max(t, t_H)/(2π) + O(η)`. -/
theorem plateauFTReg_isBigO {tH t : ℝ} (htH : 0 ≤ tH) (ht : 0 ≤ t) :
    (fun η : ℝ ↦ plateauFTReg tH t η -
        (((2 * Real.pi * η)⁻¹ - max t tH / (2 * Real.pi) : ℝ) : ℂ))
      =O[𝓝[>] 0] (id : ℝ → ℝ) := by
  let a₁ : ℝ := t + tH
  let a₂ : ℝ := |t - tH|
  have ha₁ : 0 ≤ a₁ := add_nonneg ht htH
  have ha₂ : 0 ≤ a₂ := abs_nonneg _
  refine IsBigO.of_bound ((a₁ ^ 2 + a₂ ^ 2) / (8 * Real.pi)) ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [plateauFTReg_eq tH t hη, abs_of_nonneg ha₁, ← add_add_abs_sub_div_four_pi_eq_max,
    ← Complex.ofReal_sub, Complex.norm_real]
  obtain ⟨hlo1, hhi1⟩ := exp_neg_sub_linear_bounds (mul_nonneg hη.le ha₁)
  obtain ⟨hlo2, hhi2⟩ := exp_neg_sub_linear_bounds (mul_nonneg hη.le ha₂)
  have hden : 0 < 4 * Real.pi * η := by positivity
  have hrew : (Real.exp (-(η * a₁)) + Real.exp (-(η * a₂))) / (4 * Real.pi * η) -
      ((2 * Real.pi * η)⁻¹ - (a₁ + a₂) / (4 * Real.pi)) =
      ((Real.exp (-(η * a₁)) - (1 - η * a₁)) + (Real.exp (-(η * a₂)) - (1 - η * a₂))) /
        (4 * Real.pi * η) := by
    field_simp [Real.pi_ne_zero, hη.ne']; ring
  change ‖(Real.exp (-(η * a₁)) + Real.exp (-(η * a₂))) / (4 * Real.pi * η) -
      ((2 * Real.pi * η)⁻¹ - (a₁ + a₂) / (4 * Real.pi))‖ ≤ _
  rw [hrew, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg hlo1 hlo2) hden.le),
    id_eq, Real.norm_eq_abs, abs_of_pos hη]
  calc ((Real.exp (-(η * a₁)) - (1 - η * a₁)) + (Real.exp (-(η * a₂)) - (1 - η * a₂))) /
          (4 * Real.pi * η)
      ≤ ((η * a₁) ^ 2 / 2 + (η * a₂) ^ 2 / 2) / (4 * Real.pi * η) :=
        div_le_div_of_nonneg_right (add_le_add hhi1 hhi2) hden.le
    _ = (a₁ ^ 2 + a₂ ^ 2) / (8 * Real.pi) * η := by field_simp [Real.pi_ne_zero, hη.ne']; ring

/-- Exact `1 / η` divergence cancellation and `O(η)` remainder for `rampFTReg + plateauFTReg`
(`\label{ramp_FT}`--`\label{plateau_FT}`). -/
theorem rampFTReg_add_plateauFTReg_isBigO {tH t : ℝ} (htH : 0 ≤ tH) (ht : 0 ≤ t) :
    (fun η : ℝ ↦ rampFTReg t η + plateauFTReg tH t η -
        (((t - max t tH) / (2 * Real.pi) : ℝ) : ℂ))
      =O[𝓝[>] 0] (id : ℝ → ℝ) := by
  have hsum := (rampFTReg_isBigO ht).add (plateauFTReg_isBigO htH ht)
  refine hsum.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with η _; push_cast; ring

/-- Exact `η → 0⁺` limit of the summed ramp and plateau Fourier transforms:
`lim_{η → 0⁺} (rampFTReg t η + plateauFTReg t_H t η) = (t - max(t, t_H)) / (2π)`. -/
theorem tendsto_rampFTReg_add_plateauFTReg {tH t : ℝ} (htH : 0 ≤ tH) (ht : 0 ≤ t) :
    Tendsto (fun η : ℝ ↦ rampFTReg t η + plateauFTReg tH t η) (𝓝[>] 0)
      (𝓝 (((t - max t tH) / (2 * Real.pi) : ℝ) : ℂ)) := by
  have h0 : Tendsto (fun η : ℝ ↦ rampFTReg t η + plateauFTReg tH t η -
      (((t - max t tH) / (2 * Real.pi) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (rampFTReg_add_plateauFTReg_isBigO htH ht).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using h0.add_const (((t - max t tH) / (2 * Real.pi) : ℝ) : ℂ)

/-- Piecewise ramp-to-plateau structure of the limiting spectral form factor:
linear ramp for `0 ≤ t ≤ t_H` and exact flat plateau `0` (or `ρ̄ = t_H / (2π)` after adding the
contact term) for `t ≥ t_H`. -/
theorem sff_ramp_and_plateau (tH t : ℝ) :
    (t ≤ tH → (t - max t tH) / (2 * Real.pi) = (t - tH) / (2 * Real.pi) ∧
      tH / (2 * Real.pi) + (t - max t tH) / (2 * Real.pi) = t / (2 * Real.pi)) ∧
    (tH ≤ t → (t - max t tH) / (2 * Real.pi) = 0 ∧
      tH / (2 * Real.pi) + (t - max t tH) / (2 * Real.pi) = tH / (2 * Real.pi)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [max_eq_right h]; exact ⟨rfl, by ring⟩
  · rw [max_eq_left h, sub_self, zero_div, add_zero]; exact ⟨rfl, rfl⟩

/-- Symmetric difference quotient of the smooth counting function yields the Heisenberg time
`2π (N̄(E + ε/2) - N̄(E - ε/2)) / ε → t_H = 2π ρ̄(E)`. -/
theorem tendsto_phase_div_eq_heisenbergTime {Nbar : ℝ → ℝ} {E ρbar : ℝ}
    (hN : HasDerivAt Nbar ρbar E) :
    Tendsto (fun ε : ℝ ↦ 2 * Real.pi * (Nbar (E + ε / 2) - Nbar (E - ε / 2)) / ε)
      (𝓝[>] 0) (𝓝 (heisenbergTime ρbar)) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0 : ℝ))).div_const 2
    rw [zero_div] at h; exact h.mono_left nhdsWithin_le_nhds
  have hpos : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hid
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact Set.mem_compl_singleton_iff.mpr (by linarith))
  have hneg : Tendsto (fun ε : ℝ ↦ -(ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hid.neg)
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact Set.mem_compl_singleton_iff.mpr (by linarith))
  have havg := (((hN.tendsto_slope_zero.comp hpos).add
    (hN.tendsto_slope_zero.comp hneg)).div_const 2).const_mul (2 * Real.pi)
  rw [show 2 * Real.pi * ((ρbar + ρbar) / 2) = heisenbergTime ρbar by
    rw [heisenbergTime_apply]; ring] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg]
  field_simp [hε.ne']; ring

end FourierTransformSFF

/-! ### Section 4.4.2: Gravitational Plateau from Trans-Bound Wormhole Condensates -/

section GravitationalPlateau

/-- Exact gravitational inner-product overlap of two trans-bound wormhole condensates
`⟨R̂^-_{++}(E₁) | R̂^-_{++}(E₂)⟩ = F{star(R̂^-_{++}(E₁)) * R̂^-_{++}(E₂)}`:
produces the phase `exp(-2π i (N̄₁ - N̄₂))`, cancels `φ`, and carries the same cross-contraction
`g^{+-}_{21} - g^{--}_{12} - g^{++}_{12} + g^{+-}_{12}`. -/
theorem gravTransBoundOverlap_eq {k : ℕ} (gHat₁ gHat₂ c₁ c₂ Nbar₁ Nbar₂ phi : ℝ)
    (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦
        star (transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω) *
          transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      cexp ((gHat₁ + gHat₂ - c₁ - c₂ : ℝ) : ℂ) *
        cexp (-(2 * (Real.pi : ℂ) * I * ((Nbar₁ - Nbar₂ : ℝ) : ℂ))) *
        cexp (gPlusMinus c E₂ E₁ - gMinusMinus c E₁ E₂ -
          gPlusPlus c E₁ E₂ + gPlusMinus c E₁ E₂) := by
  have hfun : (fun ω ↦ star (transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω) *
        transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      fun ω ↦ transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω *
        transBoundResolventMinusMinus gHat₁ c₁ Nbar₁ phi (c E₁) ω := by
    ext ω; rw [← transBoundResolventMinusMinus_eq_star, mul_comm]
  rw [hfun, gaussianExpectation_transBoundCorr]
  have hpp : gPlusPlus c E₂ E₁ = gPlusPlus c E₁ E₂ := (twoPoint_symmetries c E₂ E₁).1
  have hmm : gMinusMinus c E₂ E₁ = gMinusMinus c E₁ E₂ := by
    rw [(twoPoint_symmetries c E₂ E₁).2.1, hpp, ← (twoPoint_symmetries c E₁ E₂).2.1]
  rw [hpp, hmm]
  congr 1
  · congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
  · congr 1; ring

/-- Conjugate duality between the gravitational wormhole-condensate overlap and the boundary
trans-bound plateau correlator:
`⟨R̂^-_{++}(E₁) | R̂^-_{++}(E₂)⟩ = star F{R̂^-_{++}(E₁) R̂^+_{--}(E₂)}`. -/
theorem gravTransBoundOverlap_eq_star {k : ℕ} (gHat₁ gHat₂ c₁ c₂ Nbar₁ Nbar₂ phi : ℝ)
    (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦
        star (transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω) *
          transBoundResolventPlusPlus gHat₂ c₂ Nbar₂ phi (c E₂) ω) =
      star (gaussianExpectation k (fun ω ↦
        transBoundResolventPlusPlus gHat₁ c₁ Nbar₁ phi (c E₁) ω *
          transBoundResolventMinusMinus gHat₂ c₂ Nbar₂ phi (c E₂) ω)) := by
  rw [← gaussianExpectation_star]
  congr 1; ext ω
  rw [transBoundResolventMinusMinus_eq_star, star_mul, star_star, mul_comm]

/-- Small-`ε` singular limit of the gravitational wormhole-condensate overlap:
as `E₁ - E₂ = ε → 0⁺`, non-universal `ĝ` and `c` cancel, leaving `exp(-2π i (N̄₁ - N̄₂)) / ε²`
with phase slope `-t_H = -2π ρ̄(E)`. -/
theorem tendsto_gravTransBoundOverlap_mul_sq {k : ℕ} (E cE phi : ℝ) (gHat c₀ Nbar : ℝ → ℝ)
    (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hgHat1 : Tendsto (fun ε : ℝ ↦ gHat (E + ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hgHat2 : Tendsto (fun ε : ℝ ↦ gHat (E - ε / 2)) (𝓝[>] 0) (𝓝 gE.re))
    (hc1 : Tendsto (fun ε : ℝ ↦ c₀ (E + ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hc2 : Tendsto (fun ε : ℝ ↦ c₀ (E - ε / 2)) (𝓝[>] 0) (𝓝 cE))
    (hgpp : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε / 2) (E - ε / 2)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦
        gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ))) :
    Tendsto (fun ε : ℝ ↦
        (ε : ℂ) ^ 2 *
          cexp (2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ)) *
          gaussianExpectation k (fun ω ↦
            star (transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
              (Nbar (E + ε / 2)) phi (c (E + ε / 2)) ω) *
            transBoundResolventPlusPlus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
              (Nbar (E - ε / 2)) phi (c (E - ε / 2)) ω))
      (𝓝[>] 0) (𝓝 1) := by
  have hstar := (continuous_star.tendsto (1 : ℂ)).comp
    (tendsto_transBoundCorr_mul_sq E cE phi gHat c₀ Nbar c gE hgHat1 hgHat2 hc1 hc2 hgpp hgpm)
  rw [star_one] at hstar
  refine hstar.congr fun ε ↦ ?_
  have h1 : star ((-I * (ε : ℂ)) * (I * (ε : ℂ))) = (ε : ℂ) ^ 2 := by
    rw [neg_I_mul_I_mul_sq, star_pow, Complex.star_def, Complex.conj_ofReal]
  have h2 : star (cexp (-(2 * (Real.pi : ℂ) * I *
      ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ)))) =
      cexp (2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  rw [Function.comp_apply, star_mul, star_mul, ← gravTransBoundOverlap_eq_star, h1, h2]; ring

/-- Decomposition of the gravitational dressed-resolvent overlap `⟨R̃_+(E₁) | R̃_+(E₂)⟩` under
`|R̃_+⟩ = |R_+⟩ + |R̂^-_{++}⟩` into the bare
single-wormhole overlap (ramp), trans-bound wormhole-condensate overlap (plateau), and cross
terms. -/
theorem gravDressedResolventOverlap_decomp {k : ℕ}
    {R₁ R₂ T₁ T₂ : (Fin k → ℝ) → ℂ}
    (hRR : Integrable (fun ω ↦ star (R₁ ω) * R₂ ω) (stdGaussianMeas k))
    (hRT : Integrable (fun ω ↦ star (R₁ ω) * T₂ ω) (stdGaussianMeas k))
    (hTR : Integrable (fun ω ↦ star (T₁ ω) * R₂ ω) (stdGaussianMeas k))
    (hTT : Integrable (fun ω ↦ star (T₁ ω) * T₂ ω) (stdGaussianMeas k)) :
    gaussianExpectation k (fun ω ↦ star (R₁ ω + T₁ ω) * (R₂ ω + T₂ ω)) =
      gaussianExpectation k (fun ω ↦ star (R₁ ω) * R₂ ω) +
        gaussianExpectation k (fun ω ↦ star (T₁ ω) * T₂ ω) +
        gaussianExpectation k (fun ω ↦ star (R₁ ω) * T₂ ω) +
        gaussianExpectation k (fun ω ↦ star (T₁ ω) * R₂ ω) := by
  have hsplit : (fun ω ↦ star (R₁ ω + T₁ ω) * (R₂ ω + T₂ ω)) =
      fun ω ↦ ((star (R₁ ω) * R₂ ω + star (T₁ ω) * T₂ ω) + star (R₁ ω) * T₂ ω) +
        star (T₁ ω) * R₂ ω := by
    ext ω; rw [star_add]; ring
  rw [hsplit,
    gaussianExpectation_add (f := fun ω ↦ (star (R₁ ω) * R₂ ω + star (T₁ ω) * T₂ ω) +
      star (R₁ ω) * T₂ ω) (g := fun ω ↦ star (T₁ ω) * R₂ ω) ((hRR.add hTT).add hRT) hTR,
    gaussianExpectation_add (f := fun ω ↦ star (R₁ ω) * R₂ ω + star (T₁ ω) * T₂ ω)
      (g := fun ω ↦ star (R₁ ω) * T₂ ω) (hRR.add hTT) hRT,
    gaussianExpectation_add hRR hTT]

end GravitationalPlateau

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete Gaussian witness on `stdGaussianMeas 3` verifying the trans-bound two-point
correlation, cancellation of non-universal `ĝ` and `c₀` as `ε → 0⁺`, same-orientation `O(ε²)`
vanishing, and the gravitational wormhole-condensate overlap with `t_H = 2π`. -/
theorem witness_twoPoint_transBound_plateau :
    let E : ℝ := 0
    let Nbar : ℝ → ℝ := fun x ↦ x
    let gHat : ℝ → ℝ := fun _ ↦ 1
    let c₀ : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℂ := fun x ↦
      if 0 < x then -(2 : ℂ)⁻¹ * Complex.log (-I * (2 * (x : ℂ))) else 1
    let c : ℝ → Fin 3 → ℂ := fun x ↦ ![b x, I * b x, 1]
    Tendsto (fun ε : ℝ ↦
        ((-I * (ε : ℂ)) * (I * (ε : ℂ))) *
          cexp (-(2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ))) *
          gaussianExpectation 3 (fun ω ↦
            transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
              (Nbar (E + ε / 2)) 0 (c (E + ε / 2)) ω *
            transBoundResolventMinusMinus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
              (Nbar (E - ε / 2)) 0 (c (E - ε / 2)) ω))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) ^ 2)⁻¹ * gaussianExpectation 3 (fun ω ↦
        transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
          (Nbar (E + ε / 2)) 0 (c (E + ε / 2)) ω *
        transBoundResolventPlusPlus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
          (Nbar (E - ε / 2)) 0 (c (E - ε / 2)) ω))
      (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun ε : ℝ ↦
        (ε : ℂ) ^ 2 *
          cexp (2 * (Real.pi : ℂ) * I * ((Nbar (E + ε / 2) - Nbar (E - ε / 2) : ℝ) : ℂ)) *
          gaussianExpectation 3 (fun ω ↦
            star (transBoundResolventPlusPlus (gHat (E + ε / 2)) (c₀ (E + ε / 2))
              (Nbar (E + ε / 2)) 0 (c (E + ε / 2)) ω) *
            transBoundResolventPlusPlus (gHat (E - ε / 2)) (c₀ (E - ε / 2))
              (Nbar (E - ε / 2)) 0 (c (E - ε / 2)) ω))
      (𝓝[>] 0) (𝓝 1) := by
  intro E Nbar gHat c₀ b c
  have hpp : ∀ x y : ℝ, gPlusPlus c x y = 1 := fun x y ↦ by
    simp only [gPlusPlus_apply, Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc b x * b y + I * b x * (I * b y) + 1 * 1 = (1 + I ^ 2) * (b x * b y) + 1 := by ring
      _ = 1 := by rw [I_sq]; ring
  have hpm : ∀ ε : ℝ, 0 < ε →
      gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)) = 1 := by
    intro ε hε
    have hp : (0 : ℝ) < ε / 2 := by linarith
    have hn : ¬ (0 : ℝ) < -(ε / 2) := by linarith
    simp only [gPlusMinus_apply, Fin.sum_univ_three, c, b, E, zero_add, zero_sub, hp, hn,
      ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.star_def, conj_I, map_one, mul_one]
    have h2 : (2 : ℂ) * ((ε / 2 : ℝ) : ℂ) = (ε : ℂ) := by push_cast; ring
    rw [h2]
    calc -(2 : ℂ)⁻¹ * Complex.log (-I * (ε : ℂ)) +
          I * (-(2 : ℂ)⁻¹ * Complex.log (-I * (ε : ℂ))) * -I + 1 + Complex.log (-I * (ε : ℂ))
        = (1 - I ^ 2) * (-(2 : ℂ)⁻¹ * Complex.log (-I * (ε : ℂ))) +
            Complex.log (-I * (ε : ℂ)) + 1 := by ring
      _ = 1 := by rw [I_sq]; ring
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0 : ℝ))).div_const 2
    rw [zero_div] at h; exact h.mono_left nhdsWithin_le_nhds
  have hN1 : Tendsto (fun ε : ℝ ↦ Nbar (E + ε / 2)) (𝓝[>] 0) (𝓝 (Nbar E)) := by
    simpa [Nbar, E] using hdiv
  have hN2 : Tendsto (fun ε : ℝ ↦ Nbar (E - ε / 2)) (𝓝[>] 0) (𝓝 (Nbar E)) := by
    simpa [Nbar, E] using hdiv.neg
  have hgpp_lim : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε / 2) (E - ε / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr fun ε ↦ (hpp _ _).symm
  have hgpm_lim : Tendsto (fun ε : ℝ ↦
      gPlusMinus c (E + ε / 2) (E - ε / 2) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 ((1 : ℝ) : ℂ)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hpm ε hε).symm)
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_transBoundCorr_mul_sq E 1 0 gHat c₀ Nbar c 1
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      hgpp_lim hgpm_lim
  · have hsame := tendsto_transBoundCorr_sameOrient_div_sq E 1 0 gHat c₀ Nbar c 1
      hN1 hN2 tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      hgpp_lim hgpm_lim
    simpa [Nbar, E] using hsame
  · exact tendsto_gravTransBoundOverlap_mul_sq E 1 0 gHat c₀ Nbar c 1
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      hgpp_lim hgpm_lim

/-- Concrete non-vacuity witness for the SFF ramp-to-plateau transition at `ρ̄ = 1`
(`t_H = 2π`): verifies the linear ramp at `t = π`, exact saturation at `t = t_H = 2π`,
flat plateau at `t = 4π`, and Remark 2 cutoff `η = 1 / t_H`. -/
theorem witness_sff_ramp_to_plateau :
    heisenbergTime 1 = 2 * Real.pi ∧ (2 * Real.pi * (heisenbergTime 1)⁻¹)⁻¹ = 1 ∧
    Tendsto (fun η : ℝ ↦ rampFTReg Real.pi η + plateauFTReg (heisenbergTime 1) Real.pi η)
      (𝓝[>] 0) (𝓝 (((-(2 : ℝ)⁻¹ : ℝ) : ℂ))) ∧
    Tendsto (fun η : ℝ ↦ rampFTReg (heisenbergTime 1) η +
        plateauFTReg (heisenbergTime 1) (heisenbergTime 1) η) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun η : ℝ ↦ rampFTReg (4 * Real.pi) η +
        plateauFTReg (heisenbergTime 1) (4 * Real.pi) η) (𝓝[>] 0) (𝓝 0) := by
  have htH : heisenbergTime 1 = 2 * Real.pi := by simp [heisenbergTime_apply]
  have htH0 : 0 ≤ heisenbergTime 1 := by linarith [htH, Real.pi_pos]
  refine ⟨htH, contactTerm_cutoff_eq_rhoBar zero_lt_one, ?_, ?_, ?_⟩
  · have h := tendsto_rampFTReg_add_plateauFTReg (tH := heisenbergTime 1) (t := Real.pi)
      htH0 Real.pi_pos.le
    have hval : (Real.pi - max Real.pi (heisenbergTime 1)) / (2 * Real.pi) = -(2 : ℝ)⁻¹ := by
      rw [htH, max_eq_right (by linarith [Real.pi_pos])]; field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at h
  · simpa [max_self, sub_self, zero_div] using tendsto_rampFTReg_add_plateauFTReg
      (tH := heisenbergTime 1) (t := heisenbergTime 1) htH0 htH0
  · have h := tendsto_rampFTReg_add_plateauFTReg (tH := heisenbergTime 1) (t := 4 * Real.pi)
      htH0 (by linarith [Real.pi_pos])
    have hval : (4 * Real.pi - max (4 * Real.pi) (heisenbergTime 1)) / (2 * Real.pi) = 0 := by
      rw [htH, max_eq_left (by linarith [Real.pi_pos]), sub_self, zero_div]
    rwa [hval, Complex.ofReal_zero] at h

end Witnesses

end Papers.arxiv_2608_02743
