module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EllipticThirdKind
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real-Axis Single-Fold $\beta$-Cycle Action Integral

This module evaluates the real-axis part $\int_{\tau_-}^{\pi} \sqrt{1 - (B + A \cos \tau)^2}\,d\tau$
of the $\beta$-cycle action integral in the $A > 0, B > 0$ single-fold regime (`SFP`) of
`main.tex` (`arXiv:2608.00579v3`), matching the real part of
the Dehn-twisted 2FP $\beta$-cycle continuation from Appendix D (`lines 937–954`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjBetaRealSFP_eq_legendre`: exact Legendre evaluation of
  `∫ τ in rsjFoldMinus A B..π, √(1 - (B + A cos τ)²)` in terms of `κ = √(1 / rsjKBetaSq A B)`
  and `n₁ = (A - B + 1) / 2`.

## Source correspondence

* `main.tex` (Appendix D `\label{app:ell-integrals}`, lines
  937–955 and 1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

private lemma sfp_beta_re_ftc_integrand_identity (A B φ : ℝ)
    (hAp : 0 < A) (h1nx : 1 - ((A - B + 1) / 2) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - (((A + 1) ^ 2 - B ^ 2) / (4 * A)) * Real.sin φ ^ 2) :
    let n1 := (A - B + 1) / 2
    let kap2 := ((A + 1) ^ 2 - B ^ 2) / (4 * A)
    let sqr := √(1 - kap2 * Real.sin φ ^ 2)
    (1 - (A - B) ^ 2) / √A * Real.cos φ ^ 2 / ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) =
      (2 * √A * (1 - kap2 * Real.sin φ ^ 2) / sqr -
        (A - B - 1) / √A / sqr +
        B * (A - B - 1) / √A / ((1 - n1 * Real.sin φ ^ 2) * sqr)) -
      √A * (A - B + 1) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
        (1 - n1 * Real.sin φ ^ 2) -
        kap2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - n1 * Real.sin φ ^ 2) +
        2 * n1 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kap2 * Real.sin φ ^ 2)) /
        ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro n1 kap2 sqr
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  have hAp_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
  have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
  rw [hcos2]
  have h1nx_val : 1 - n1 * Real.sin φ ^ 2 ≠ 0 := h1nx
  have hden2 : 2 - (A - B + 1) * Real.sin φ ^ 2 ≠ 0 := by
    intro h0; apply h1nx_val; change 1 - ((A - B + 1) / 2) * Real.sin φ ^ 2 = 0; linarith
  have hD_ne : √A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hAp_ne (pow_ne_zero 2 h1nx_val)) hsqr_ne
  have h1 : (1 - (A - B) ^ 2) / √A * (1 - Real.sin φ ^ 2) / ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) =
      ((1 - (A - B) ^ 2) * (1 - Real.sin φ ^ 2)) / (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_eq_mul_div, div_div, mul_assoc]
  have ha : 2 * √A * (1 - kap2 * Real.sin φ ^ 2) / sqr =
      (2 * A * (1 - kap2 * Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) ^ 2) /
        (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hD_ne]
    calc 2 * √A * (1 - kap2 * Real.sin φ ^ 2) * (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr)
        = 2 * (√A ^ 2) * (1 - kap2 * Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr := by
          ring
      _ = 2 * A * (1 - kap2 * Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr := by
          rw [hsqA]
  have hb : (A - B - 1) / √A / sqr =
      ((A - B - 1) * (1 - n1 * Real.sin φ ^ 2) ^ 2) /
        (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hAp_ne hsqr_ne) hD_ne]; ring
  have hc : B * (A - B - 1) / √A / ((1 - n1 * Real.sin φ ^ 2) * sqr) =
      (B * (A - B - 1) * (1 - n1 * Real.sin φ ^ 2)) /
        (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hAp_ne (mul_ne_zero h1nx_val hsqr_ne)) hD_ne]; ring
  have hd : √A * (A - B + 1) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
        (1 - n1 * Real.sin φ ^ 2) -
        kap2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) +
        2 * n1 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2)) /
        ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (A * (A - B + 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
        (1 - n1 * Real.sin φ ^ 2) -
        kap2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) +
        2 * n1 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2))) /
        (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne) hD_ne]
    calc √A * (A - B + 1) * _ * (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr)
        = (√A ^ 2) * (A - B + 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
            (1 - n1 * Real.sin φ ^ 2) -
            kap2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) +
            2 * n1 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2)) *
            ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by ring
      _ = A * (A - B + 1) * _ * ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by rw [hsqA]
  have h2 : (2 * √A * (1 - kap2 * Real.sin φ ^ 2) / sqr - (A - B - 1) / √A / sqr +
        B * (A - B - 1) / √A / ((1 - n1 * Real.sin φ ^ 2) * sqr)) -
      √A * (A - B + 1) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
        (1 - n1 * Real.sin φ ^ 2) -
        kap2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) +
        2 * n1 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2)) /
        ((1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (2 * A * (1 - kap2 * Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) ^ 2 -
        (A - B - 1) * (1 - n1 * Real.sin φ ^ 2) ^ 2 +
        B * (A - B - 1) * (1 - n1 * Real.sin φ ^ 2) -
        A * (A - B + 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
          (1 - n1 * Real.sin φ ^ 2) -
          kap2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n1 * Real.sin φ ^ 2) +
          2 * n1 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2))) /
        (√A * (1 - n1 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  change (1 - (A - B) ^ 2) * (1 - Real.sin φ ^ 2) =
    2 * A * (1 - ((A + 1) ^ 2 - B ^ 2) / (4 * A) * Real.sin φ ^ 2) *
      (1 - (A - B + 1) / 2 * Real.sin φ ^ 2) ^ 2 -
    (A - B - 1) * (1 - (A - B + 1) / 2 * Real.sin φ ^ 2) ^ 2 +
    B * (A - B - 1) * (1 - (A - B + 1) / 2 * Real.sin φ ^ 2) -
    A * (A - B + 1) * ((1 - 2 * Real.sin φ ^ 2) *
      (1 - ((A + 1) ^ 2 - B ^ 2) / (4 * A) * Real.sin φ ^ 2) *
      (1 - (A - B + 1) / 2 * Real.sin φ ^ 2) -
      ((A + 1) ^ 2 - B ^ 2) / (4 * A) * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) *
      (1 - (A - B + 1) / 2 * Real.sin φ ^ 2) +
      2 * ((A - B + 1) / 2) * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) *
      (1 - ((A + 1) ^ 2 - B ^ 2) / (4 * A) * Real.sin φ ^ 2))
  field_simp [hAp.ne']
  ring

/-- Real part `∫_{τ₋}^π √(1 - (B + A cos τ)²) dτ` of the $\beta$-cycle action integral in the
`A > 0, B > 0` SFP regime (`IsSingleFoldRegime A B`), matching the real part of the
Dehn-twisted 2FP formula:
`∫_{τ₋}^π √(1 - (B + A cos τ)²) dτ =`
`  2 √A E(κ) - (A - B - 1)/√A K(κ) + B(A - B - 1)/√A Π((A - B + 1)/2, κ)`
with `κ = 1 / k_β = √(((A + 1)² - B²) / (4 A))`. -/
theorem rsjBetaRealSFP_eq_legendre {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let kap := √((1 : ℝ) / rsjKBetaSq A B)
    let n1 := (A - B + 1) / 2
    ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
      2 * √A * TauCeti.Real.legendreEc kap -
        (A - B - 1) / √A * TauCeti.Real.legendreK kap +
        B * (A - B - 1) / √A * TauCeti.Real.legendrePic kap n1 := by
  intro kap n1
  obtain ⟨_, hA1B, _, hd0, h1BA⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hp := rsjSFP_params_bounds hAp hS
  have hsum : 0 < A + B + 1 := by linarith
  have hPsq_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have heq : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
    rw [heq]; exact mul_pos hd0 hsum
  have hkap2_eq : (1 : ℝ) / rsjKBetaSq A B = ((A + 1) ^ 2 - B ^ 2) / (4 * A) := by
    rw [rsjKBetaSq_apply]; field_simp [hPsq_pos.ne', hAp.ne']
  set kap2 : ℝ := ((A + 1) ^ 2 - B ^ 2) / (4 * A)
  have hkap2_pos : 0 < kap2 := div_pos hPsq_pos (by positivity)
  have hkap2_lt : kap2 < 1 := by
    rw [← hkap2_eq, one_div]
    exact inv_lt_one_of_one_lt₀ hp.2.2
  have hn1_lt : n1 < 1 := by dsimp [n1]; linarith
  have hks_pos : ∀ φ : ℝ, 0 < 1 - kap2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkap2_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - n1 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hn1_lt
  have h1AB_pos : 0 < 1 - (A - B) ^ 2 := by nlinarith
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hm_lt := abs_lt.mp hm_abs
  have h0m : 0 < rsjFoldMinus A B := by rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
  have hmπ : rsjFoldMinus A B < π := by rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
  set c : ℝ := √((1 - (A - B) ^ 2) / (4 * A))
  have hc2 : c ^ 2 = (1 - (A - B) ^ 2) / (4 * A) :=
    Real.sq_sqrt (div_nonneg h1AB_pos.le (by positivity))
  have hsub_eq : ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
      ∫ φ in (0 : ℝ)..π / 2,
        (1 - (A - B) ^ 2) / √A * Real.cos φ ^ 2 /
          ((1 - n1 * Real.sin φ ^ 2) ^ 2 * √(1 - kap2 * Real.sin φ ^ 2)) := by
    let g : ℝ → ℝ := fun φ ↦ c * Real.sin φ / √(1 - n1 * Real.sin φ ^ 2)
    let ψ : ℝ → ℝ := fun φ ↦ 2 * Real.arccos (g φ)
    let F : ℝ → ℝ := fun τ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    have hg_sq : ∀ φ : ℝ, g φ ^ 2 = ((1 - (A - B) ^ 2) / (4 * A)) * Real.sin φ ^ 2 /
        (1 - n1 * Real.sin φ ^ 2) := fun φ ↦ by
      dsimp only [g]
      rw [div_pow, mul_pow, hc2, Real.sq_sqrt (hns_pos φ).le]
    have h1_g2 : ∀ φ : ℝ, 1 - g φ ^ 2 =
        (1 - kap2 * Real.sin φ ^ 2) / (1 - n1 * Real.sin φ ^ 2) := fun φ ↦ by
      rw [hg_sq, one_sub_div (hns_pos φ).ne']
      dsimp only [n1, kap2]
      field_simp [hAp.ne']
      ring
    have h1_g2_pos : ∀ φ : ℝ, 0 < 1 - g φ ^ 2 := fun φ ↦ by
      rw [h1_g2]; exact div_pos (hks_pos φ) (hns_pos φ)
    have hg_abs_lt : ∀ φ : ℝ, |g φ| < 1 := fun φ ↦ by
      have h : |g φ| ^ 2 < 1 := by rw [sq_abs]; exact sub_pos.mp (h1_g2_pos φ)
      exact abs_lt.mpr (abs_lt.mp (by nlinarith [abs_nonneg (g φ)]))
    have hsqrt_1g2 : ∀ φ : ℝ,
        √(1 - g φ ^ 2) = √(1 - kap2 * Real.sin φ ^ 2) / √(1 - n1 * Real.sin φ ^ 2) :=
      fun φ ↦ by rw [h1_g2, Real.sqrt_div (hks_pos φ).le]
    have hg_deriv : ∀ φ : ℝ, HasDerivAt g
        (c * Real.cos φ / ((1 - n1 * Real.sin φ ^ 2) * √(1 - n1 * Real.sin φ ^ 2))) φ := fun φ ↦ by
      have hnum : HasDerivAt (fun x ↦ c * Real.sin x) (c * Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).const_mul c
      have hd0_x : HasDerivAt (fun x ↦ 1 - n1 * Real.sin x ^ 2)
          (-(2 * n1 * Real.sin φ * Real.cos φ)) φ := by
        simpa using ((((Real.hasDerivAt_sin φ).pow 2).const_mul n1).const_sub 1).congr_deriv
          (by ring)
      have hden := hd0_x.sqrt (hns_pos φ).ne'
      refine (hnum.div hden (Real.sqrt_pos.mpr (hns_pos φ)).ne').congr_deriv ?_
      have hsq : √(1 - n1 * Real.sin φ ^ 2) ^ 2 = 1 - n1 * Real.sin φ ^ 2 :=
        Real.sq_sqrt (hns_pos φ).le
      field_simp [(Real.sqrt_pos.mpr (hns_pos φ)).ne', (hns_pos φ).ne']
      rw [hsq]
      ring
    let ψ' : ℝ → ℝ := fun φ ↦
      -(2 * c * Real.cos φ / ((1 - n1 * Real.sin φ ^ 2) * √(1 - kap2 * Real.sin φ ^ 2)))
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      obtain ⟨hm1, h1⟩ := abs_lt.mp (hg_abs_lt φ)
      have ha := (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp φ (hg_deriv φ)
      refine (ha.const_mul 2).congr_deriv ?_
      rw [hsqrt_1g2]
      dsimp only [ψ']
      have hsq' : √(1 - n1 * Real.sin φ ^ 2) ^ 2 = 1 - n1 * Real.sin φ ^ 2 :=
        Real.sq_sqrt (hns_pos φ).le
      have h1_ne : 1 - n1 * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
      have h2_ne : √(1 - n1 * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hns_pos φ)).ne'
      have h3_ne : √(1 - kap2 * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      calc 2 * (-(1 / (√(1 - kap2 * Real.sin φ ^ 2) / √(1 - n1 * Real.sin φ ^ 2))) *
            (c * Real.cos φ / ((1 - n1 * Real.sin φ ^ 2) * √(1 - n1 * Real.sin φ ^ 2))))
          = -(2 * c * Real.cos φ * √(1 - n1 * Real.sin φ ^ 2) ^ 2 /
              ((1 - n1 * Real.sin φ ^ 2) * √(1 - n1 * Real.sin φ ^ 2) ^ 2 *
                √(1 - kap2 * Real.sin φ ^ 2))) := by
              field_simp [h1_ne, h2_ne, h3_ne]
        _ = -(2 * c * Real.cos φ / ((1 - n1 * Real.sin φ ^ 2) * √(1 - kap2 * Real.sin φ ^ 2))) := by
              rw [hsq']; field_simp [h1_ne, h3_ne]
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      refine (Continuous.neg ?_).continuousOn
      refine (continuous_const.mul Real.continuous_cos).div ?_ fun φ ↦
        mul_ne_zero (hns_pos φ).ne' (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      exact ((by fun_prop : Continuous fun φ : ℝ ↦ 1 - n1 * Real.sin φ ^ 2)).mul
        (Continuous.sqrt (by fun_prop))
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = π := by
      dsimp only [ψ, g]; simp [Real.arccos_zero]; ring
    have hψpi : ψ (π / 2) = rsjFoldMinus A B := by
      have h1n1 : 1 - n1 = (1 + B - A) / 2 := by dsimp only [n1]; ring
      have hgpi : g (π / 2) = √((A - B + 1) / (2 * A)) := by
        dsimp only [g]
        rw [Real.sin_pi_div_two, mul_one, one_pow, mul_one, h1n1]
        dsimp only [c]
        rw [← Real.sqrt_div (div_nonneg h1AB_pos.le (by positivity)),
          show ((1 - (A - B) ^ 2) / (4 * A)) / ((1 + B - A) / 2) =
            (A - B + 1) / (2 * A) by field_simp [hAp.ne', h1BA.ne']; ring]
      have hcos_m2 : Real.cos (rsjFoldMinus A B / 2) = √((A - B + 1) / (2 * A)) := by
        have hcos_pos : 0 ≤ Real.cos (rsjFoldMinus A B / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        have hcosm : Real.cos (rsjFoldMinus A B) = (1 - B) / A := by
          rw [rsjFoldMinus_def]; exact Real.cos_arccos hm_lt.1.le hm_lt.2.le
        have hsq : Real.cos (rsjFoldMinus A B / 2) ^ 2 = (A - B + 1) / (2 * A) := by
          have hc2_tr := Real.cos_sq (rsjFoldMinus A B / 2)
          rw [show 2 * (rsjFoldMinus A B / 2) = rsjFoldMinus A B by ring, hcosm] at hc2_tr
          rw [hc2_tr]; field_simp [hAp.ne']; ring
        rw [← Real.sqrt_sq hcos_pos, hsq]
      dsimp only [ψ]
      rw [hgpi, ← hcos_m2, Real.arccos_cos (by linarith) (by linarith)]
      ring
    rw [hψ0, hψpi, intervalIntegral.integral_symm (rsjFoldMinus A B) π] at hch
    have hneg_eq : ∫ τ in rsjFoldMinus A B..π, F τ =
        -∫ φ in (0 : ℝ)..π / 2, ψ' φ • F (ψ φ) := by
      have hh : ∫ φ in (0 : ℝ)..π / 2, ψ' φ • F (ψ φ) =
          -∫ τ in rsjFoldMinus A B..π, F τ := hch
      linarith
    change ∫ τ in rsjFoldMinus A B..π, F τ = _
    rw [hneg_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hcos_τ : Real.cos (ψ φ) = 2 * g φ ^ 2 - 1 := by
      dsimp only [ψ]
      rw [Real.cos_two_mul]
      have h1 := abs_lt.mp (hg_abs_lt φ)
      rw [Real.cos_arccos h1.1.le h1.2.le]
    have hrad_val : 1 - (B + A * Real.cos (ψ φ)) ^ 2 =
        (1 - (A - B) ^ 2) * Real.cos φ ^ 2 / (1 - n1 * Real.sin φ ^ 2) ^ 2 := by
      rw [hcos_τ, hg_sq, Real.cos_sq' φ]
      have hns_ne : 1 - n1 * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
      have hinner : B + A * (2 * ((1 - (A - B) ^ 2) / (4 * A) * Real.sin φ ^ 2 /
          (1 - n1 * Real.sin φ ^ 2)) - 1) =
          ((B - A) * (1 - n1 * Real.sin φ ^ 2) + (1 - (A - B) ^ 2) / 2 * Real.sin φ ^ 2) /
            (1 - n1 * Real.sin φ ^ 2) := by
        rw [eq_div_iff hns_ne]
        calc (B + A * (2 * ((1 - (A - B) ^ 2) / (4 * A) * Real.sin φ ^ 2 /
              (1 - n1 * Real.sin φ ^ 2)) - 1)) * (1 - n1 * Real.sin φ ^ 2)
            = (B - A) * (1 - n1 * Real.sin φ ^ 2) +
                (2 * A * ((1 - (A - B) ^ 2) / (4 * A) * Real.sin φ ^ 2)) *
                  ((1 - n1 * Real.sin φ ^ 2) / (1 - n1 * Real.sin φ ^ 2)) := by ring
          _ = (B - A) * (1 - n1 * Real.sin φ ^ 2) +
                (2 * A * ((1 - (A - B) ^ 2) / (4 * A) * Real.sin φ ^ 2)) * 1 := by
                rw [div_self hns_ne]
          _ = (B - A) * (1 - n1 * Real.sin φ ^ 2) + (1 - (A - B) ^ 2) / 2 * Real.sin φ ^ 2 := by
                field_simp [hAp.ne']; ring
      rw [hinner, div_pow, one_sub_div (pow_ne_zero 2 hns_ne)]
      congr 1
      dsimp only [n1]
      ring
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hF_eval : F (ψ φ) =
        √(1 - (A - B) ^ 2) * Real.cos φ / (1 - n1 * Real.sin φ ^ 2) := by
      dsimp only [F]
      have hnum_sq : (1 - (A - B) ^ 2) * Real.cos φ ^ 2 =
          (√(1 - (A - B) ^ 2) * Real.cos φ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1AB_pos.le]
      rw [hrad_val, hnum_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hns_pos φ).le,
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos_nn)]
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    rw [neg_mul, neg_neg]
    have h2c_eq : 2 * c * √(1 - (A - B) ^ 2) = (1 - (A - B) ^ 2) / √A := by
      have h1 : c = √(1 - (A - B) ^ 2) / (2 * √A) := by
        dsimp only [c]
        rw [Real.sqrt_div h1AB_pos.le, Real.sqrt_mul (by norm_num),
          show √(4 : ℝ) = 2 by norm_num]
      rw [h1]
      have hsqA : √(1 - (A - B) ^ 2) ^ 2 = 1 - (A - B) ^ 2 := Real.sq_sqrt h1AB_pos.le
      field_simp [(Real.sqrt_pos.mpr hAp).ne']
      rw [hsqA]
    have hks_ne : √(1 - kap2 * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    have hns_ne : 1 - n1 * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
    calc (2 * c * Real.cos φ / ((1 - n1 * Real.sin φ ^ 2) * √(1 - kap2 * Real.sin φ ^ 2))) *
          (√(1 - (A - B) ^ 2) * Real.cos φ / (1 - n1 * Real.sin φ ^ 2))
        = (2 * c * √(1 - (A - B) ^ 2)) * Real.cos φ ^ 2 /
            ((1 - n1 * Real.sin φ ^ 2) ^ 2 * √(1 - kap2 * Real.sin φ ^ 2)) := by
            field_simp [hks_ne, hns_ne]
      _ = (1 - (A - B) ^ 2) / √A * Real.cos φ ^ 2 /
            ((1 - n1 * Real.sin φ ^ 2) ^ 2 * √(1 - kap2 * Real.sin φ ^ 2)) := by rw [h2c_eq]
  set gE : ℝ → ℝ := fun φ ↦ (1 - kap2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - kap2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - n1 * Real.sin φ ^ 2)⁻¹ * (1 - kap2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hn1_lt hkap2_lt
  let H' : ℝ → ℝ := fun φ ↦
    √A * (A - B + 1) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kap2 * Real.sin φ ^ 2) *
      (1 - n1 * Real.sin φ ^ 2) -
      kap2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - n1 * Real.sin φ ^ 2) +
      2 * n1 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kap2 * Real.sin φ ^ 2)) /
      ((1 - n1 * Real.sin φ ^ 2) ^ 2 * √(1 - kap2 * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - n1 * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero (√A * (A - B + 1)) n1 kap2 hns_pos hks_pos
  have hid : (fun φ ↦ (1 - (A - B) ^ 2) / √A * Real.cos φ ^ 2 /
      ((1 - n1 * Real.sin φ ^ 2) ^ 2 * √(1 - kap2 * Real.sin φ ^ 2))) =
      fun φ ↦ (2 * √A * gE φ - (A - B - 1) / √A * gK φ +
        B * (A - B - 1) / √A * gPi φ) - H' φ := by
    ext φ
    have hident := sfp_beta_re_ftc_integrand_identity A B φ hAp (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - kap2 * Real.sin φ ^ 2) =
        (1 - kap2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - kap2 * Real.sin φ ^ 2))⁻¹ =
        (1 - kap2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) :=
      Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - kap2 * Real.sin φ ^ 2) ^ 2 = 1 - kap2 * Real.sin φ ^ 2 :=
      Real.sq_sqrt (hks_pos φ).le
    have h1_eq : 2 * √A * (1 - kap2 * Real.sin φ ^ 2) / √(1 - kap2 * Real.sin φ ^ 2) =
        2 * √A * √(1 - kap2 * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : (A - B - 1) / √A / √(1 - kap2 * Real.sin φ ^ 2) =
        (A - B - 1) / √A * (√(1 - kap2 * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : B * (A - B - 1) / √A /
        ((1 - n1 * Real.sin φ ^ 2) * √(1 - kap2 * Real.sin φ ^ 2)) =
        B * (A - B - 1) / √A * ((1 - n1 * Real.sin φ ^ 2)⁻¹ *
          (√(1 - kap2 * Real.sin φ ^ 2))⁻¹) := by
      have h1 := (hns_pos φ).ne'
      have h2 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      have h3 : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
      field_simp [h1, h2, h3]
    rw [h1_eq, hK_eq, hPi_eq]
  rw [hsub_eq, hid]
  have hi1 : IntervalIntegrable (fun φ ↦ 2 * √A * gE φ) volume 0 (π / 2) :=
    (hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi2 : IntervalIntegrable (fun φ ↦ (A - B - 1) / √A * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ B * (A - B - 1) / √A * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [intervalIntegral.integral_sub ((hi1.sub hi2).add hi3) hH_int, hH0, sub_zero,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hkap_eq : kap = √kap2 := by dsimp [kap]; rw [hkap2_eq]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kap := by
    rw [hkap_eq, ← TauCeti.Real.ellipticEParam_eq_legendreEc hkap2_pos.le,
      TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kap := by
    rw [hkap_eq, ← TauCeti.Real.ellipticKParam_eq_legendreK hkap2_pos.le,
      TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic kap n1 := by
    rw [hkap_eq, ← Real.ellipticPiParam_eq_legendrePic hkap2_pos.le, Real.ellipticPiParam_def]
  rw [hE, hK, hPi]

end Papers.arxiv_2608_00579

end
