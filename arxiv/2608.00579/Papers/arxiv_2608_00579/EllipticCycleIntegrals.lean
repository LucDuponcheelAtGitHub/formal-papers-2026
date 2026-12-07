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
public import Papers.arxiv_2608_00579.EllipticWeierstrass
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Closed-Form $\alpha$-Cycle and 2FP $\beta$-Cycle Action Integrals

This module evaluates the $\alpha$-cycle action integral `rsjHalfAlphaIntegral` across both
positive-`A` 2FP and `A > 0, B > 0` SFP regimes (including T-duality to Legendre integrals) and
evaluates the 2FP $\beta$-cycle action integral `rsjBetaIntegral` in Appendix D of
`main.tex` (`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjHalfAlphaIntegral_eq_ellipticParam`: unified evaluation of
  `rsjHalfAlphaIntegral A B` via `elliptic{E,K,Pi}Param`.
* `Papers.arxiv_2608_00579.rsjHalfAlphaIntegral_2FP_eq_legendre`: Legendre closed form in
  the positive-`A` 2FP regime (`1 + |B| < A`).
* `Papers.arxiv_2608_00579.rsjHalfAlphaIntegral_SFP_eq_tDual`: T-dual SFP closed form in
  the `A > 0, B > 0` SFP regime (`IsSingleFoldRegime A B`).
* `Papers.arxiv_2608_00579.rsjBetaIntegral_2FP_eq_legendre`: 2FP $\beta$-cycle complete
  elliptic evaluation (`1 + |B| < A`).

## Source correspondence

* `main.tex` (Appendix D `\label{app:ell-integrals}`, lines 958–1016).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Unified $\alpha$-cycle integral (`main.tex:962–989`) -/

private lemma unified_alpha_trig_identity (A B x : ℝ)
    (hd0 : A - B + 1 ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0) :
    let u0sq := rsjNAlpha A B
    let ka2 := rsjKAlphaSq A B
    (B * (1 + u0sq * x) + A * (1 - u0sq * x)) ^ 2 - (1 + u0sq * x) ^ 2 =
      u0sq * ((A + 1) ^ 2 - B ^ 2) * (1 - x) * (1 - ka2 * x) := by
  intro u0sq ka2
  dsimp only [u0sq, ka2]
  rw [rsjNAlpha_apply, rsjKAlphaSq_apply]
  field_simp [hd0, hden]
  ring

private lemma alpha_ftc_integrand_identity (A B φ : ℝ)
    (hd0 : A - B + 1 ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0)
    (h1nx : 1 + rsjNAlpha A B * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - rsjKAlphaSq A B * Real.sin φ ^ 2) :
    let n := rsjNAlpha A B
    let ka2 := rsjKAlphaSq A B
    let sqr := √(1 - ka2 * Real.sin φ ^ 2)
    2 * n * Real.cos φ ^ 2 * sqr / (1 + n * Real.sin φ ^ 2) ^ 2 =
      ((1 - ka2 * Real.sin φ ^ 2) / sqr -
        2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) / sqr +
        4 * A * B / ((A + 1) ^ 2 - B ^ 2) / ((1 + n * Real.sin φ ^ 2) * sqr)) +
      n * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + n * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + n * Real.sin φ ^ 2) -
        2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + n * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro u0 ka2 sqr
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hsqr2 : sqr ^ 2 = 1 - ka2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have h1nx_val : 1 + u0 * Real.sin φ ^ 2 ≠ 0 := h1nx
  have hD_ne : ((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden (pow_ne_zero 2 h1nx_val)) hsqr_ne
  have h1 : 2 * u0 * (1 - Real.sin φ ^ 2) * sqr / (1 + u0 * Real.sin φ ^ 2) ^ 2 =
      (2 * u0 * (1 - Real.sin φ ^ 2) * sqr ^ 2 * ((A + 1) ^ 2 - B ^ 2)) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1nx_val) hD_ne]; ring
  have ha : (1 - ka2 * Real.sin φ ^ 2) / sqr =
      (((A + 1) ^ 2 - B ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hD_ne]; ring
  have hb : 2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) / sqr =
      (2 * (B + 1) * (A - B + 1) * (1 + u0 * Real.sin φ ^ 2) ^ 2) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hden hsqr_ne) hD_ne]; ring
  have hc : 4 * A * B / ((A + 1) ^ 2 - B ^ 2) / ((1 + u0 * Real.sin φ ^ 2) * sqr) =
      (4 * A * B * (1 + u0 * Real.sin φ ^ 2)) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hden (mul_ne_zero h1nx_val hsqr_ne)) hD_ne]; ring
  have hd : u0 * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + u0 * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) -
        2 * u0 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (((A + 1) ^ 2 - B ^ 2) * u0 * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + u0 * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) -
        2 * u0 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2))) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne) hD_ne]
    ring
  have h2 : ((1 - ka2 * Real.sin φ ^ 2) / sqr -
        2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) / sqr +
        4 * A * B / ((A + 1) ^ 2 - B ^ 2) / ((1 + u0 * Real.sin φ ^ 2) * sqr)) +
      u0 * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) -
        2 * u0 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((((A + 1) ^ 2 - B ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 -
        2 * (B + 1) * (A - B + 1) * (1 + u0 * Real.sin φ ^ 2) ^ 2 +
        4 * A * B * (1 + u0 * Real.sin φ ^ 2) +
        ((A + 1) ^ 2 - B ^ 2) * u0 * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
          (1 + u0 * Real.sin φ ^ 2) -
          ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + u0 * Real.sin φ ^ 2) -
          2 * u0 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)))) /
        (((A + 1) ^ 2 - B ^ 2) * (1 + u0 * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2, hsqr2]
  congr 1
  dsimp only [u0, ka2]
  rw [rsjNAlpha_apply, rsjKAlphaSq_apply]
  field_simp [hd0, hden]
  ring

private lemma rsjHalfAlphaIntegral_eq_ellipticParam_core {A B : ℝ}
    (hAp : 0 < A) (hn0 : 0 < A + B - 1) (hd0 : 0 < A - B + 1) (hsum : 0 < A + B + 1) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    rsjHalfAlphaIntegral A B =
      P * TauCeti.Real.ellipticEParam (rsjKAlphaSq A B) -
        2 * (B + 1) * (A - B + 1) / P * TauCeti.Real.ellipticKParam (rsjKAlphaSq A B) +
        4 * A * B / P * Real.ellipticPiParam (-rsjNAlpha A B) (rsjKAlphaSq A B) := by
  intro P
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hPsq_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have heq : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
    rw [heq]; exact mul_pos hd0 hsum
  have hPpos : 0 < P := Real.sqrt_pos.mpr hPsq_pos
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hPsq_pos.le
  have hn_pos : 0 < rsjNAlpha A B := by rw [rsjNAlpha_apply]; exact div_pos hn0 hd0
  set u0 : ℝ := √(rsjNAlpha A B)
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr hn_pos
  have hu0_sq : u0 ^ 2 = rsjNAlpha A B := Real.sq_sqrt hn_pos.le
  have hka_lt : rsjKAlphaSq A B < 1 := by
    rw [rsjKAlphaSq_apply, div_lt_one hPsq_pos]
    linarith
  have htanm : Real.tan (rsjFoldMinus A B / 2) = u0 := rsjFoldMinus_tan_half_eq hAp hm_abs
  have hsub_eq : rsjHalfAlphaIntegral A B =
      ∫ φ in (0 : ℝ)..π / 2,
        P * (2 * rsjNAlpha A B * Real.cos φ ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
          (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2) := by
    let ψ : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (u0 * Real.sin φ)
    let ψ' : ℝ → ℝ := fun φ ↦ 2 * u0 * Real.cos φ / (1 + rsjNAlpha A B * Real.sin φ ^ 2)
    let F : ℝ → ℝ := fun τ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ u0 * Real.sin x) (u0 * Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).const_mul u0
      refine ((hd.arctan).const_mul 2).congr_deriv ?_
      dsimp only [ψ']
      rw [mul_pow, hu0_sq]
      ring
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      have hnum_c : Continuous fun φ : ℝ ↦ 2 * u0 * Real.cos φ :=
        continuous_const.mul Real.continuous_cos
      have hden_c : Continuous fun φ : ℝ ↦ 1 + rsjNAlpha A B * Real.sin φ ^ 2 := by fun_prop
      exact (hnum_c.div hden_c fun φ ↦ (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hn_pos.le (sq_nonneg (Real.sin φ)))).ne').continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψpi : ψ (π / 2) = rsjFoldMinus A B := by
      dsimp only [ψ]
      rw [Real.sin_pi_div_two, mul_one, ← htanm]
      have hm_lt := abs_lt.mp hm_abs
      have h0m : 0 < rsjFoldMinus A B := by rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
      have hmπ : rsjFoldMinus A B < π := by
        rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring
    rw [hψ0, hψpi] at hch
    rw [rsjHalfAlphaIntegral_def, ← hch]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have h1nx : 0 < 1 + rsjNAlpha A B * Real.sin φ ^ 2 := by positivity
    have hcos_half : Real.cos (ψ φ / 2) ≠ 0 := by
      have hring : ψ φ / 2 = Real.arctan (u0 * Real.sin φ) := by dsimp only [ψ]; ring
      rw [hring, Real.cos_arctan]
      positivity
    have htan_eq : Real.tan (ψ φ / 2) = u0 * Real.sin φ := by
      have hring : ψ φ / 2 = Real.arctan (u0 * Real.sin φ) := by dsimp only [ψ]; ring
      rw [hring, Real.tan_arctan]
    have hcos_w : Real.cos (ψ φ) =
        (1 - rsjNAlpha A B * Real.sin φ ^ 2) / (1 + rsjNAlpha A B * Real.sin φ ^ 2) := by
      rw [cos_eq_weierstrass hcos_half, htan_eq, mul_pow, hu0_sq]
    have hrad_eq : (B + A * Real.cos (ψ φ)) ^ 2 - 1 =
        (rsjNAlpha A B * ((A + 1) ^ 2 - B ^ 2) * (1 - Real.sin φ ^ 2) *
          (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) /
          (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 := by
      rw [hcos_w]
      have hrew : B + A * ((1 - rsjNAlpha A B * Real.sin φ ^ 2) /
          (1 + rsjNAlpha A B * Real.sin φ ^ 2)) =
          (B * (1 + rsjNAlpha A B * Real.sin φ ^ 2) + A * (1 - rsjNAlpha A B * Real.sin φ ^ 2)) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2) := by
        field_simp [h1nx.ne']
      rw [hrew, div_pow, div_sub_one (pow_ne_zero 2 h1nx.ne'),
        unified_alpha_trig_identity A B (Real.sin φ ^ 2) hd0.ne' hPsq_pos.ne']
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hcos2 : 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 := (Real.cos_sq' φ).symm
    have hks : 0 ≤ 1 - rsjKAlphaSq A B * Real.sin φ ^ 2 :=
      (TauCeti.one_sub_mul_sin_sq_pos hka_lt φ).le
    rw [smul_eq_mul]
    have hF_eval : F (ψ φ) =
        u0 * P * Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
          (1 + rsjNAlpha A B * Real.sin φ ^ 2) := by
      dsimp only [F]
      have hprod_nn : 0 ≤ rsjNAlpha A B * ((A + 1) ^ 2 - B ^ 2) * Real.cos φ ^ 2 :=
        mul_nonneg (mul_nonneg hn_pos.le hPsq_pos.le) (sq_nonneg _)
      rw [hrad_eq, hcos2, Real.sqrt_div (mul_nonneg hprod_nn hks), Real.sqrt_sq h1nx.le,
        Real.sqrt_mul hprod_nn, Real.sqrt_mul (mul_nonneg hn_pos.le hPsq_pos.le),
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq hcos_nn]
    change ψ' φ * F (ψ φ) = _
    rw [hF_eval]
    dsimp only [ψ']
    have hu02 : u0 * u0 = rsjNAlpha A B := by rw [← sq, hu0_sq]
    calc (2 * u0 * Real.cos φ / (1 + rsjNAlpha A B * Real.sin φ ^ 2)) *
          (u0 * P * Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2))
        = (2 * (u0 * u0) * Real.cos φ ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) * P) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 := by
            field_simp [h1nx.ne']
      _ = P * (2 * rsjNAlpha A B * Real.cos φ ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2) := by rw [hu02]; ring
  have h1nx_pos : ∀ φ : ℝ, 0 < 1 + rsjNAlpha A B * Real.sin φ ^ 2 := fun _ ↦ by positivity
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKAlphaSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hka_lt
  set gE : ℝ → ℝ := fun φ ↦ (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - (-rsjNAlpha A B) * Real.sin φ ^ 2)⁻¹ *
      (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi :=
    Real.continuous_ellipticPiParam_integrand ((neg_lt_zero.mpr hn_pos).trans zero_lt_one) hka_lt
  let H' : ℝ → ℝ := fun φ ↦
    rsjNAlpha A B * (((1 - 2 * Real.sin φ ^ 2) * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) *
      (1 + rsjNAlpha A B * Real.sin φ ^ 2) -
      rsjKAlphaSq A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + rsjNAlpha A B * Real.sin φ ^ 2) -
      2 * rsjNAlpha A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 *
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) /
      ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (h1nx_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigQuotIntegral_eq_zero (rsjNAlpha A B) (rsjNAlpha A B) (rsjKAlphaSq A B) h1nx_pos hks_pos
  have hid : (fun φ ↦ P * (2 * rsjNAlpha A B * Real.cos φ ^ 2 *
      √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) / (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2)) =
      fun φ ↦ P * ((gE φ - 2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) * gK φ +
        4 * A * B / ((A + 1) ^ 2 - B ^ 2) * gPi φ) + H' φ) := by
    ext φ
    congr 1
    have hident := alpha_ftc_integrand_identity A B φ hd0.ne' hPsq_pos.ne'
      (h1nx_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹ =
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) :=
      Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKAlphaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have hneg_eq : 1 - (-rsjNAlpha A B) * Real.sin φ ^ 2 = 1 + rsjNAlpha A B * Real.sin φ ^ 2 := by
      ring
    rw [hneg_eq]
    have h1_eq : (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
        √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; rw [← hsq2]
      field_simp [hne]
    have hK_eq : 2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) /
        √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) *
          (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 4 * A * B / ((A + 1) ^ 2 - B ^ 2) /
        ((1 + rsjNAlpha A B * Real.sin φ ^ 2) * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) =
        4 * A * B / ((A + 1) ^ 2 - B ^ 2) *
          ((1 + rsjNAlpha A B * Real.sin φ ^ 2)⁻¹ *
            (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹) := by
      have h1 := (h1nx_pos φ).ne'
      have h2 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      field_simp [hPsq_pos.ne', h1, h2]
    rw [h1_eq, hK_eq, hPi_eq]
  rw [hsub_eq, hid, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable gE volume 0 (π / 2) := hgE_cont.intervalIntegrable 0 (π / 2)
  have hi2 : IntervalIntegrable (fun φ ↦ 2 * (B + 1) * (A - B + 1) / ((A + 1) ^ 2 - B ^ 2) * gK φ)
      volume 0 (π / 2) := (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 4 * A * B / ((A + 1) ^ 2 - B ^ 2) * gPi φ)
      volume 0 (π / 2) := (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hH_int, hH0, add_zero,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.ellipticEParam (rsjKAlphaSq A B) := by
    rw [TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.ellipticKParam (rsjKAlphaSq A B) := by
    rw [TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ =
      Real.ellipticPiParam (-rsjNAlpha A B) (rsjKAlphaSq A B) := by
    rw [Real.ellipticPiParam_def]
  rw [hE, hK, hPi, ← hP2]
  field_simp [hPpos.ne']

/-- Unified closed form of `I = rsjHalfAlphaIntegral A B` valid in both positive-`A` 2FP
(`1 + |B| < A`) and `A > 0, B > 0` SFP (`0 < A`, `0 < B`, `IsSingleFoldRegime A B`)
(`main.tex:978–979`): expressed in terms of `elliptic{E,K,Pi}Param` at parameter `k_α²`. -/
theorem rsjHalfAlphaIntegral_eq_ellipticParam {A B : ℝ}
    (hreg : 1 + |B| < A ∨ (0 < A ∧ 0 < B ∧ IsSingleFoldRegime A B)) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    rsjHalfAlphaIntegral A B =
      P * TauCeti.Real.ellipticEParam (rsjKAlphaSq A B) -
        2 * (B + 1) * (A - B + 1) / P * TauCeti.Real.ellipticKParam (rsjKAlphaSq A B) +
        4 * A * B / P * Real.ellipticPiParam (-rsjNAlpha A B) (rsjKAlphaSq A B) := by
  rcases hreg with hA | ⟨hAp, hBp, hS⟩
  · have hB1 : -|B| ≤ B := neg_abs_le B
    have hB2 : B ≤ |B| := le_abs_self B
    exact rsjHalfAlphaIntegral_eq_ellipticParam_core (by linarith [abs_nonneg B])
      (by linarith) (by linarith) (by linarith)
  · obtain ⟨_, _, hn0, hd0, _⟩ := sfp_posA_posB_ineqs hAp hBp hS
    exact rsjHalfAlphaIntegral_eq_ellipticParam_core hAp hn0 hd0 (by linarith)

/-- Exact Legendre closed form in the positive-`A` 2FP regime (`1 + |B| < A`, `main.tex:978–979`).
-/
theorem rsjHalfAlphaIntegral_2FP_eq_legendre {A B : ℝ} (hA : 1 + |B| < A) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let k := √(rsjKAlphaSq A B)
    rsjHalfAlphaIntegral A B =
      P * TauCeti.Real.legendreEc k -
        2 * (B + 1) * (A - B + 1) / P * TauCeti.Real.legendreK k +
        4 * A * B / P * TauCeti.Real.legendrePic k (-rsjNAlpha A B) := by
  intro P k
  have hka := (rsj2FP_params_mem_Ioo hA).1.1.le
  rw [rsjHalfAlphaIntegral_eq_ellipticParam (Or.inl hA),
    TauCeti.Real.ellipticEParam_eq_legendreEc hka,
    TauCeti.Real.ellipticKParam_eq_legendreK hka,
    Real.ellipticPiParam_eq_legendrePic hka]

/-- Exact T-dual SFP closed form in the `A > 0, B > 0` SFP regime (`main.tex:952, 978–979` via
`Real.ellipticPiParam_tDuality`):
`I = 2 √A E(k') - (A + B + 1) / √A K(k') + B (A + B + 1) / √A Π(-(A + B - 1) / 2, k'²)`. -/
theorem rsjHalfAlphaIntegral_SFP_eq_tDual {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let kt := √(rsjKTildeSq A B)
    rsjHalfAlphaIntegral A B =
      2 * √A * TauCeti.Real.legendreEc kt -
        (A + B + 1) / √A * TauCeti.Real.legendreK kt +
        B * (A + B + 1) / √A * Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) := by
  intro kt
  obtain ⟨_, _, hn0, hd0, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hp := rsjSFP_params_bounds hAp hS
  have hka_lt : rsjKAlphaSq A B < 0 := hp.1
  have hkt_pos : 0 < rsjKTildeSq A B := hp.2.1.1
  have hsum : 0 < A + B + 1 := by linarith
  have hPsq_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have heq : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
    rw [heq]; exact mul_pos hd0 hsum
  have hn_pos : 0 < rsjNAlpha A B := by rw [rsjNAlpha_apply]; exact div_pos hn0 hd0
  have hn_neg_lt : -rsjNAlpha A B < 1 := by linarith
  have hns : -rsjNAlpha A B ≠ rsjKAlphaSq A B := by
    intro heq
    have hneg_ne : -rsjNAlpha A B - rsjKAlphaSq A B ≠ 0 := by
      rw [rsjNAlpha_apply, rsjKAlphaSq_apply]
      have hdiff : -((A + B - 1) / (A - B + 1)) - ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2) =
          -2 * A * (A + B - 1) / ((A + 1) ^ 2 - B ^ 2) := by
        rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
        field_simp [hd0.ne', hsum.ne']; ring
      rw [hdiff, div_ne_zero_iff]
      refine ⟨?_, hPsq_pos.ne'⟩
      have hne1 : -2 * A ≠ 0 := by linarith
      exact mul_ne_zero hne1 hn0.ne'
    exact hneg_ne (sub_eq_zero.mpr heq)
  have htd_K := ellipticKParam_tDuality (hka_lt.trans zero_lt_one)
  have htd_E := ellipticEParam_tDuality (hka_lt.trans zero_lt_one)
  have htd_Pi := Real.ellipticPiParam_tDuality hn_neg_lt (hka_lt.trans zero_lt_one) hns
  have hdual_sq : -rsjKAlphaSq A B / (1 - rsjKAlphaSq A B) = rsjKTildeSq A B :=
    rsjKAlphaSq_tDuality_eq hAp.ne' hPsq_pos.ne'
  rw [hdual_sq] at htd_K htd_E htd_Pi
  have hchar : (-rsjNAlpha A B - rsjKAlphaSq A B) / (1 - rsjKAlphaSq A B) =
      -(A + B - 1) / 2 := by
    rw [rsjNAlpha_apply, rsjKAlphaSq_apply]
    have h1ka : 1 - ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2) =
        4 * A / ((A + 1) ^ 2 - B ^ 2) := by
      field_simp [hPsq_pos.ne']; ring
    have hnum_eq : -((A + B - 1) / (A - B + 1)) - ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2) =
        -2 * A * (A + B - 1) / ((A + 1) ^ 2 - B ^ 2) := by
      rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
      field_simp [hd0.ne', hsum.ne']; ring
    rw [hnum_eq, h1ka]
    field_simp [hPsq_pos.ne', hAp.ne']
    ring
  rw [hchar] at htd_Pi
  have h1ka : 1 - rsjKAlphaSq A B = 4 * A / ((A + 1) ^ 2 - B ^ 2) := by
    have := rsjKAlphaSq_add_rsjKBetaSq hPsq_pos.ne'
    rw [rsjKBetaSq_apply] at this
    linarith
  have hP_mul : √((A + 1) ^ 2 - B ^ 2) * √(1 - rsjKAlphaSq A B) = 2 * √A := by
    rw [h1ka, ← Real.sqrt_mul hPsq_pos.le,
      mul_div_cancel₀ _ hPsq_pos.ne', Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by norm_num]
  rw [rsjHalfAlphaIntegral_eq_ellipticParam (Or.inr ⟨hAp, hB, hS⟩), htd_E, htd_K, htd_Pi,
    TauCeti.Real.ellipticEParam_eq_legendreEc hkt_pos.le,
    TauCeti.Real.ellipticKParam_eq_legendreK hkt_pos.le]
  have hP_pos : 0 < √((A + 1) ^ 2 - B ^ 2) := Real.sqrt_pos.mpr hPsq_pos
  have hsqrt1ka : 0 < √(1 - rsjKAlphaSq A B) := Real.sqrt_pos.mpr (by linarith)
  have hsqrtA : 0 < √A := Real.sqrt_pos.mpr hAp
  have hden_ne : rsjKAlphaSq A B - -rsjNAlpha A B ≠ 0 := fun h0 ↦ hns (by linarith)
  have hE_eq : √((A + 1) ^ 2 - B ^ 2) *
      (√(1 - rsjKAlphaSq A B) * TauCeti.Real.legendreEc kt) =
      2 * √A * TauCeti.Real.legendreEc kt := by
    rw [← mul_assoc, hP_mul]
  have hK_coeff : -2 * (B + 1) * (A - B + 1) / √((A + 1) ^ 2 - B ^ 2) *
      (1 / √(1 - rsjKAlphaSq A B)) +
      4 * A * B / √((A + 1) ^ 2 - B ^ 2) *
        (rsjKAlphaSq A B / ((rsjKAlphaSq A B - -rsjNAlpha A B) * √(1 - rsjKAlphaSq A B))) =
      -((A + B + 1) / √A) := by
    have hrat : (-2 * (B + 1) * (A - B + 1) * (rsjKAlphaSq A B + rsjNAlpha A B) +
        4 * A * B * rsjKAlphaSq A B) =
        -2 * (A + B + 1) * (rsjKAlphaSq A B + rsjNAlpha A B) := by
      rw [rsjKAlphaSq_apply, rsjNAlpha_apply]
      field_simp [hPsq_pos.ne', hd0.ne']
      ring
    have hnz : rsjKAlphaSq A B + rsjNAlpha A B ≠ 0 := fun h0 ↦ hns (by linarith)
    calc -2 * (B + 1) * (A - B + 1) / √((A + 1) ^ 2 - B ^ 2) *
          (1 / √(1 - rsjKAlphaSq A B)) +
          4 * A * B / √((A + 1) ^ 2 - B ^ 2) *
            (rsjKAlphaSq A B / ((rsjKAlphaSq A B - -rsjNAlpha A B) * √(1 - rsjKAlphaSq A B)))
        = (-2 * (B + 1) * (A - B + 1) * (rsjKAlphaSq A B + rsjNAlpha A B) +
            4 * A * B * rsjKAlphaSq A B) /
            ((√((A + 1) ^ 2 - B ^ 2) * √(1 - rsjKAlphaSq A B)) *
              (rsjKAlphaSq A B + rsjNAlpha A B)) := by
          field_simp [hP_pos.ne', hsqrt1ka.ne', hden_ne, hnz]
          ring
      _ = (-2 * (A + B + 1) * (rsjKAlphaSq A B + rsjNAlpha A B)) /
            ((2 * √A) * (rsjKAlphaSq A B + rsjNAlpha A B)) := by
          rw [hrat, hP_mul]
      _ = -((A + B + 1) / √A) := by
          field_simp [hsqrtA.ne', hnz]
  have hPi_coeff : 4 * A * B / √((A + 1) ^ 2 - B ^ 2) *
      (-rsjNAlpha A B / ((-rsjNAlpha A B - rsjKAlphaSq A B) * √(1 - rsjKAlphaSq A B))) =
      B * (A + B + 1) / √A := by
    have hrat : 4 * A * B * (-rsjNAlpha A B) =
        2 * B * (A + B + 1) * (-rsjNAlpha A B - rsjKAlphaSq A B) := by
      rw [rsjKAlphaSq_apply, rsjNAlpha_apply]
      field_simp [hPsq_pos.ne', hd0.ne']
      ring
    have hnz : -rsjNAlpha A B - rsjKAlphaSq A B ≠ 0 := sub_ne_zero.mpr hns
    calc 4 * A * B / √((A + 1) ^ 2 - B ^ 2) *
          (-rsjNAlpha A B / ((-rsjNAlpha A B - rsjKAlphaSq A B) * √(1 - rsjKAlphaSq A B)))
        = (4 * A * B * (-rsjNAlpha A B)) /
            ((√((A + 1) ^ 2 - B ^ 2) * √(1 - rsjKAlphaSq A B)) *
              (-rsjNAlpha A B - rsjKAlphaSq A B)) := by
          field_simp [hP_pos.ne', hsqrt1ka.ne', hnz]
      _ = (2 * B * (A + B + 1) * (-rsjNAlpha A B - rsjKAlphaSq A B)) /
            ((2 * √A) * (-rsjNAlpha A B - rsjKAlphaSq A B)) := by
          rw [hrat, hP_mul]
      _ = B * (A + B + 1) / √A := by
          field_simp [hsqrtA.ne', hnz]
  have hK_split : -2 * (B + 1) * (A - B + 1) / √((A + 1) ^ 2 - B ^ 2) *
      (TauCeti.Real.legendreK kt / √(1 - rsjKAlphaSq A B)) +
      4 * A * B / √((A + 1) ^ 2 - B ^ 2) *
        (rsjKAlphaSq A B / ((rsjKAlphaSq A B - -rsjNAlpha A B) * √(1 - rsjKAlphaSq A B)) *
          TauCeti.Real.legendreK kt +
         -rsjNAlpha A B / ((-rsjNAlpha A B - rsjKAlphaSq A B) * √(1 - rsjKAlphaSq A B)) *
          Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B)) =
      -((A + B + 1) / √A) * TauCeti.Real.legendreK kt +
        B * (A + B + 1) / √A * Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) := by
    linear_combination TauCeti.Real.legendreK kt * hK_coeff +
      Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) * hPi_coeff
  linear_combination hE_eq + hK_split

/-! ### 2. Positive-`A` 2FP $\beta$-cycle complete elliptic closed form (`main.tex:994–1015`) -/

private lemma beta_2fp_ftc_integrand_identity (A B φ : ℝ)
    (hd0 : A - B + 1 ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0)
    (h1nx : 1 - rsjNBeta A B * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - rsjKBetaSq A B * Real.sin φ ^ 2) :
    let n := rsjNBeta A B
    let kb2 := rsjKBetaSq A B
    let sqr := √(1 - kb2 * Real.sin φ ^ 2)
    8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) *
        Real.sin φ ^ 2 * Real.cos φ ^ 2 / ((1 - n * Real.sin φ ^ 2) ^ 2 * sqr) =
      ((1 - kb2 * Real.sin φ ^ 2) / sqr -
        ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) / sqr -
        2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) / ((1 - n * Real.sin φ ^ 2) * sqr)) -
      n * (((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) -
        kb2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - n * Real.sin φ ^ 2) +
        2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kb2 * Real.sin φ ^ 2)) /
        ((1 - n * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro n kb2 sqr
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have h1nx_val : 1 - n * Real.sin φ ^ 2 ≠ 0 := h1nx
  have hD_ne : (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hden) (pow_ne_zero 2 h1nx_val)) hsqr_ne
  have h1 : 8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) *
      Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) / ((1 - n * Real.sin φ ^ 2) ^ 2 * sqr) =
      (8 * (A - B - 1) * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2)) /
        ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, mul_assoc,
      ← mul_assoc _ ((1 - n * Real.sin φ ^ 2) ^ 2)]
  have h2 : ((1 - kb2 * Real.sin φ ^ 2) / sqr -
        ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) / sqr -
        2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) / ((1 - n * Real.sin φ ^ 2) * sqr)) -
      n * (((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) -
        kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) +
        2 * n * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)) /
        ((1 - n * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((A - B + 1) * (((A + 1) ^ 2 - B ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
          (1 - n * Real.sin φ ^ 2) ^ 2 -
        ((A - B) ^ 2 - 1) * (1 - n * Real.sin φ ^ 2) ^ 2 -
        2 * B * (A - B - 1) * (1 - n * Real.sin φ ^ 2) -
        ((A + 1) ^ 2 - B ^ 2) * n * ((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
          (1 - n * Real.sin φ ^ 2) -
          kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) +
          2 * n * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)))) /
        ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
    have ha : (1 - kb2 * Real.sin φ ^ 2) / sqr =
        ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
          (1 - n * Real.sin φ ^ 2) ^ 2) /
          ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_eq_div_iff hsqr_ne hD_ne]; ring
    have hb : ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) / sqr =
        ((A - B + 1) * ((A - B) ^ 2 - 1) * (1 - n * Real.sin φ ^ 2) ^ 2) /
          ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hden hsqr_ne) hD_ne]; ring
    have hc : 2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) / ((1 - n * Real.sin φ ^ 2) * sqr) =
        ((A - B + 1) * 2 * B * (A - B - 1) * (1 - n * Real.sin φ ^ 2)) /
          ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hden (mul_ne_zero h1nx_val hsqr_ne)) hD_ne]; ring
    have hd : n * (((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
          (1 - n * Real.sin φ ^ 2) -
          kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) +
          2 * n * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)) /
          ((1 - n * Real.sin φ ^ 2) ^ 2 * sqr)) =
        ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * n * ((1 - 2 * Real.sin φ ^ 2) *
          (1 - kb2 * Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) -
          kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) +
          2 * n * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2))) /
          ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - n * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne) hD_ne]
      ring
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  have hn_eq : n = 2 / (A - B + 1) := rsjNBeta_apply A B
  have hkb2_eq : kb2 = 4 * A / ((A + 1) ^ 2 - B ^ 2) := rsjKBetaSq_apply A B
  rw [hn_eq, hkb2_eq]
  field_simp [hd0, hden]
  ring

/-- **2FP $\beta$-cycle complete elliptic closed form** (`main.tex:994–1014`):
for `1 + |B| < A`, with `k_β = √(rsjKBetaSq A B)` and `n_β = rsjNBeta A B`,
`I_β = √((A + 1)² - B²) * E(k_β) - (A - B - 1) √(A - B + 1) / √(A + B + 1) * K(k_β) -`
`  2 B (A - B - 1) / √((A + 1)² - B²) * Π(n_β, k_β)`. -/
theorem rsjBetaIntegral_2FP_eq_legendre {A B : ℝ} (hA : 1 + |B| < A) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let kb := √(rsjKBetaSq A B)
    rsjBetaIntegral A B =
      P * TauCeti.Real.legendreEc kb -
        (A - B - 1) * √(A - B + 1) / √(A + B + 1) * TauCeti.Real.legendreK kb -
        2 * B * (A - B - 1) / P * TauCeti.Real.legendrePic kb (rsjNBeta A B) := by
  intro P kb
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hd0 : 0 < A - B + 1 := by linarith
  have hd1 : 0 < A - B - 1 := by linarith
  have hsum : 0 < A + B + 1 := by linarith
  have hAB : 0 < (A - B) ^ 2 - 1 := by nlinarith
  have hPsq_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have heq : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
    rw [heq]; exact mul_pos hd0 hsum
  have hPpos : 0 < P := Real.sqrt_pos.mpr hPsq_pos
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hPsq_pos.le
  have hP_fact : P = √(A - B + 1) * √(A + B + 1) := by
    dsimp [P]
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring, Real.sqrt_mul hd0.le]
  have h2p := twoFold_branchPoints_pos hA
  have hp := rsj2FP_params_mem_Ioo hA
  have hkb_lt : rsjKBetaSq A B < 1 := hp.2.1.2
  have hnb_lt : rsjNBeta A B < 1 := hp.2.2.2.2
  set u0 : ℝ := √(rsjUZeroSq A B)
  set ui : ℝ := √(rsjUInfSq A B)
  have hui_pos : 0 < ui := Real.sqrt_pos.mpr (h2p.1.trans h2p.2.1)
  have hui_sq : ui ^ 2 = rsjUInfSq A B := Real.sq_sqrt (h2p.1.trans h2p.2.1).le
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h0m : 0 < rsjFoldMinus A B := by
    rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr (abs_lt.mp hm_abs).2
  have hmπ : rsjFoldMinus A B < π := by
    rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr (abs_lt.mp hm_abs).1
  have hp_abs : |(-1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h0p : 0 < rsjFoldPlus A B := by
    rw [rsjFoldPlus_def]; exact Real.arccos_pos.mpr (abs_lt.mp hp_abs).2
  have hpπ : rsjFoldPlus A B < π := by
    rw [rsjFoldPlus_def]; exact Real.arccos_lt_pi.mpr (abs_lt.mp hp_abs).1
  have htanm : Real.tan (rsjFoldMinus A B / 2) = u0 := by
    have h := rsjFoldMinus_tan_half_eq hAp hm_abs
    simpa only [u0, rsjNAlpha_apply, rsjUZeroSq_apply] using h
  have htanp : Real.tan (rsjFoldPlus A B / 2) = ui := rsjFoldPlus_tan_half_eq hA
  have hdiff_pos : 0 < rsjUInfSq A B - rsjUZeroSq A B := sub_pos.mpr h2p.2.1
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKBetaSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkb_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - rsjNBeta A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hnb_lt
  have hsub_eq : rsjBetaIntegral A B =
      ∫ φ in (0 : ℝ)..π / 2,
        P * (8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) *
          Real.sin φ ^ 2 * Real.cos φ ^ 2 /
          ((1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2))) := by
    let uφ : ℝ → ℝ := fun φ ↦ ui * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)
    let ψ : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (uφ φ)
    let ψ' : ℝ → ℝ := fun φ ↦
      -(2 * ui * rsjKBetaSq A B * Real.sin φ * Real.cos φ /
        ((1 + ui ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2)) *
          √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)))
    let F : ℝ → ℝ := fun τ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    have huφ_deriv : ∀ φ, HasDerivAt uφ
        (-(ui * rsjKBetaSq A B * Real.sin φ * Real.cos φ /
          √(1 - rsjKBetaSq A B * Real.sin φ ^ 2))) φ := fun φ ↦ by
      have hd : HasDerivAt (fun x ↦ 1 - rsjKBetaSq A B * Real.sin x ^ 2)
          (-(2 * rsjKBetaSq A B * Real.sin φ * Real.cos φ)) φ := by
        have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
          ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
        exact ((hsin2.const_mul (rsjKBetaSq A B)).const_sub 1).congr_deriv (by ring)
      refine ((hd.sqrt (hks_pos φ).ne').const_mul ui).congr_deriv ?_
      ring
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      refine (((huφ_deriv φ).arctan).const_mul 2).congr_deriv ?_
      dsimp only [ψ', uφ]
      rw [mul_pow, Real.sq_sqrt (hks_pos φ).le]
      have h1_pos : 0 < 1 + ui ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (hks_pos φ).le)
      have hks_ne : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      field_simp [hks_ne, h1_pos.ne']
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      have hnum_c : Continuous fun φ : ℝ ↦ 2 * ui * rsjKBetaSq A B * Real.sin φ * Real.cos φ := by
        fun_prop
      have hden_c : Continuous fun φ : ℝ ↦
          (1 + ui ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2)) *
            √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) :=
        ((by fun_prop : Continuous fun φ : ℝ ↦
          1 + ui ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2))).mul
          (Continuous.sqrt (by fun_prop))
      refine (hnum_c.div hden_c fun φ ↦ mul_ne_zero
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (hks_pos φ).le)).ne'
        (Real.sqrt_pos.mpr (hks_pos φ)).ne').neg.continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = rsjFoldPlus A B := by
      dsimp only [ψ, uφ]
      simp only [Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one, mul_one]
      rw [← htanp, Real.arctan_tan (by linarith) (by linarith)]
      ring
    have hψpi : ψ (π / 2) = rsjFoldMinus A B := by
      have h1kb : 1 - rsjKBetaSq A B = rsjKAlphaSq A B := by
        linarith [rsjKAlphaSq_add_rsjKBetaSq hPsq_pos.ne']
      have hka_eq : rsjUInfSq A B * rsjKAlphaSq A B = rsjUZeroSq A B := by
        rw [rsjKAlphaSq_eq_uZeroSq_div_uInfSq hd0.ne' hd1.ne' hPsq_pos.ne',
          mul_div_cancel₀ _ (h2p.1.trans h2p.2.1).ne']
      have hu_eq : uφ (π / 2) = u0 := by
        dsimp only [uφ]
        rw [Real.sin_pi_div_two, one_pow, mul_one, h1kb,
          ← Real.sqrt_mul (h2p.1.trans h2p.2.1).le, hka_eq]
      dsimp only [ψ]
      rw [hu_eq, ← htanm, Real.arctan_tan (by linarith) (by linarith)]
      ring
    rw [hψ0, hψpi, intervalIntegral.integral_symm (rsjFoldMinus A B) (rsjFoldPlus A B)] at hch
    have hneg_eq : ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, F τ =
        -∫ φ in (0 : ℝ)..π / 2, ψ' φ • F (ψ φ) := by
      have hh : ∫ φ in (0 : ℝ)..π / 2, ψ' φ • F (ψ φ) =
          -∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, F τ := hch
      linarith
    rw [rsjBetaIntegral_def]
    change ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, F τ = _
    rw [hneg_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hks := hks_pos φ
    have hns := hns_pos φ
    have huφ_sq : uφ φ ^ 2 = rsjUInfSq A B - (rsjUInfSq A B - rsjUZeroSq A B) * Real.sin φ ^ 2 := by
      dsimp only [uφ]
      rw [mul_pow, hui_sq, Real.sq_sqrt hks.le, rsjKBetaSq_apply, rsjUInfSq_apply, rsjUZeroSq_apply]
      field_simp [hPsq_pos.ne', hd0.ne', hd1.ne']
      ring
    have h1u2_eq : 1 + uφ φ ^ 2 = (1 + rsjUInfSq A B) * (1 - rsjNBeta A B * Real.sin φ ^ 2) := by
      rw [huφ_sq, rsjNBeta_apply, rsjUInfSq_apply, rsjUZeroSq_apply]
      field_simp [hd0.ne', hd1.ne']
      ring
    have hcos_half : Real.cos (ψ φ / 2) ≠ 0 := by
      have hring : ψ φ / 2 = Real.arctan (uφ φ) := by dsimp only [ψ]; ring
      rw [hring, Real.cos_arctan]; positivity
    have htan_eq : Real.tan (ψ φ / 2) = uφ φ := by
      have hring : ψ φ / 2 = Real.arctan (uφ φ) := by dsimp only [ψ]; ring
      rw [hring, Real.tan_arctan]
    have h1u2_pos : 0 < 1 + uφ φ ^ 2 := by positivity
    have hrad_eq : 1 - (B + A * Real.cos (ψ φ)) ^ 2 =
        ((A - B) ^ 2 - 1) * (uφ φ ^ 2 - rsjUZeroSq A B) * (rsjUInfSq A B - uφ φ ^ 2) /
          (1 + uφ φ ^ 2) ^ 2 := by
      have hnp := rsjNegPotential_weierstrass_eq hcos_half hd0.ne' hd1.ne'
      dsimp only at hnp
      rw [htan_eq] at hnp
      have h4 : 1 - (B + A * Real.cos (ψ φ)) ^ 2 =
          -(4 * (-rsjFMinus A B (ψ φ) * rsjFPlus A B (ψ φ))) := by
        rw [rsjFMinus_apply, rsjFPlus_apply]; ring
      rw [h4, hnp]
      ring
    have hu_sub0 : uφ φ ^ 2 - rsjUZeroSq A B =
        (rsjUInfSq A B - rsjUZeroSq A B) * Real.cos φ ^ 2 := by
      rw [huφ_sq, Real.cos_sq' φ]; ring
    have hu_subi : rsjUInfSq A B - uφ φ ^ 2 =
        (rsjUInfSq A B - rsjUZeroSq A B) * Real.sin φ ^ 2 := by
      rw [huφ_sq]; ring
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hF_eval : F (ψ φ) =
        √((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B) * Real.sin φ * Real.cos φ /
          (1 + uφ φ ^ 2) := by
      dsimp only [F]
      have hsq_num : ((A - B) ^ 2 - 1) *
          ((rsjUInfSq A B - rsjUZeroSq A B) * Real.cos φ ^ 2) *
          ((rsjUInfSq A B - rsjUZeroSq A B) * Real.sin φ ^ 2) =
          (√((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B) *
            (Real.sin φ * Real.cos φ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hAB.le]
        ring
      rw [hrad_eq, hu_sub0, hu_subi, hsq_num, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1u2_pos.le,
        Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          hdiff_pos.le) (mul_nonneg hsin_nn hcos_nn))]
      ring
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    have h1u2_sq_eq : 1 + ui ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) = 1 + uφ φ ^ 2 := by
      dsimp only [uφ]; rw [mul_pow, Real.sq_sqrt hks.le]
    rw [h1u2_sq_eq, h1u2_eq, neg_mul, neg_neg]
    have hfac : 2 * ui * rsjKBetaSq A B *
        (√((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B)) /
        (1 + rsjUInfSq A B) ^ 2 =
        P * (8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2))) := by
      have hC_ui : √((A - B) ^ 2 - 1) / ui =
          (A - B - 1) * √(A - B + 1) / √(A + B + 1) := by
        dsimp only [ui]
        rw [rsjUInfSq_apply, Real.sqrt_div (by positivity),
          show (A - B) ^ 2 - 1 = (A - B - 1) * (A - B + 1) by ring,
          Real.sqrt_mul hd1.le]
        have h1 : √(A - B - 1) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
        have h2 : √(A + B + 1) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
        field_simp [h1, h2]
        rw [Real.sq_sqrt hd1.le]
      have hP_s : √(A - B + 1) / √(A + B + 1) = P / (A + B + 1) := by
        rw [hP_fact]; field_simp [(Real.sqrt_pos.mpr hsum).ne']; rw [Real.sq_sqrt hsum.le]
      have hrest : rsjKBetaSq A B * (rsjUInfSq A B - rsjUZeroSq A B) * rsjUInfSq A B /
          (1 + rsjUInfSq A B) ^ 2 * ((A - B - 1) / (A + B + 1)) =
          4 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) := by
        rw [rsjKBetaSq_apply, rsjUInfSq_apply, rsjUZeroSq_apply]
        have h1ui : 1 + (A + B + 1) / (A - B - 1) = 2 * A / (A - B - 1) := by
          field_simp [hd1.ne']; ring
        rw [h1ui]
        field_simp [hd0.ne', hd1.ne', hsum.ne', hPsq_pos.ne', hAp.ne']
        ring
      have h1u_ne : 1 + rsjUInfSq A B ≠ 0 := (add_pos zero_lt_one (h2p.1.trans h2p.2.1)).ne'
      calc 2 * ui * rsjKBetaSq A B *
            (√((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B)) /
            (1 + rsjUInfSq A B) ^ 2
          = 2 * (√((A - B) ^ 2 - 1) / ui) *
              (rsjKBetaSq A B * (rsjUInfSq A B - rsjUZeroSq A B) * (ui ^ 2) /
                (1 + rsjUInfSq A B) ^ 2) := by
              field_simp [hui_pos.ne', h1u_ne]
        _ = 2 * ((A - B - 1) * (√(A - B + 1) / √(A + B + 1))) *
              (rsjKBetaSq A B * (rsjUInfSq A B - rsjUZeroSq A B) * rsjUInfSq A B /
                (1 + rsjUInfSq A B) ^ 2) := by
              rw [hC_ui, hui_sq]; ring
        _ = P * (2 * (rsjKBetaSq A B * (rsjUInfSq A B - rsjUZeroSq A B) * rsjUInfSq A B /
              (1 + rsjUInfSq A B) ^ 2 * ((A - B - 1) / (A + B + 1)))) := by
              rw [hP_s]; ring
        _ = P * (8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2))) := by
              rw [hrest]; ring
    have hden2 : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
    have h1u_pos : 0 < 1 + rsjUInfSq A B := by linarith [h2p.1, h2p.2.1]
    calc (2 * ui * rsjKBetaSq A B * Real.sin φ * Real.cos φ /
            ((1 + rsjUInfSq A B) * (1 - rsjNBeta A B * Real.sin φ ^ 2) *
              √(1 - rsjKBetaSq A B * Real.sin φ ^ 2))) *
          (√((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B) * Real.sin φ * Real.cos φ /
            ((1 + rsjUInfSq A B) * (1 - rsjNBeta A B * Real.sin φ ^ 2)))
        = (2 * ui * rsjKBetaSq A B *
            (√((A - B) ^ 2 - 1) * (rsjUInfSq A B - rsjUZeroSq A B)) /
            (1 + rsjUInfSq A B) ^ 2) *
          (Real.sin φ ^ 2 * Real.cos φ ^ 2 /
            ((1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2 *
              √(1 - rsjKBetaSq A B * Real.sin φ ^ 2))) := by
            field_simp [h1u_pos.ne', (hns_pos φ).ne', hden2]
      _ = P * (8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) *
            Real.sin φ ^ 2 * Real.cos φ ^ 2 /
            ((1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2 *
              √(1 - rsjKBetaSq A B * Real.sin φ ^ 2))) := by
            rw [hfac]; ring
  set gE : ℝ → ℝ := fun φ ↦ (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - rsjNBeta A B * Real.sin φ ^ 2)⁻¹ * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hnb_lt hkb_lt
  let H' : ℝ → ℝ := fun φ ↦
    rsjNBeta A B * (((1 - 2 * Real.sin φ ^ 2) * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) *
      (1 - rsjNBeta A B * Real.sin φ ^ 2) -
      rsjKBetaSq A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - rsjNBeta A B * Real.sin φ ^ 2) +
      2 * rsjNBeta A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 *
        (1 - rsjKBetaSq A B * Real.sin φ ^ 2)) /
      ((1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero (rsjNBeta A B) (rsjNBeta A B) (rsjKBetaSq A B) hns_pos hks_pos
  have hid : (fun φ ↦ P * (8 * (A - B - 1) / ((A - B + 1) * ((A + 1) ^ 2 - B ^ 2)) *
      Real.sin φ ^ 2 * Real.cos φ ^ 2 /
      ((1 - rsjNBeta A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)))) =
      fun φ ↦ P * ((gE φ - ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) * gK φ -
        2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) * gPi φ) - H' φ) := by
    ext φ
    congr 1
    have hident := beta_2fp_ftc_integrand_identity A B φ hd0.ne' hPsq_pos.ne'
      (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹ =
        (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) :=
      Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKBetaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have h1_eq : (1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
        √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; rw [← hsq2]
      field_simp [hne]
    have hK_eq : ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) /
        √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) *
          (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹ := by ring
    have hpi_eq : 2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) /
        ((1 - rsjNBeta A B * Real.sin φ ^ 2) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)) =
        2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) *
          ((1 - rsjNBeta A B * Real.sin φ ^ 2)⁻¹ * (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹) := by
      have h1 := (hns_pos φ).ne'
      have h2 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      field_simp [hPsq_pos.ne', h1, h2]
    rw [h1_eq, hK_eq, hpi_eq]
  rw [hsub_eq, hid, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable gE volume 0 (π / 2) := hgE_cont.intervalIntegrable 0 (π / 2)
  have hi2 : IntervalIntegrable (fun φ ↦ ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) * gK φ)
      volume 0 (π / 2) := (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) * gPi φ)
      volume 0 (π / 2) := (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [intervalIntegral.integral_sub ((hi1.sub hi2).sub hi3) hH_int, hH0, sub_zero,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kb := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc (hp.2.1.1.le), TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kb := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK (hp.2.1.1.le), TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic kb (rsjNBeta A B) := by
    rw [← Real.ellipticPiParam_eq_legendrePic (hp.2.1.1.le), Real.ellipticPiParam_def]
  rw [hE, hK, hPi]
  have hK_coeff : P * (((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2)) =
      (A - B - 1) * √(A - B + 1) / √(A + B + 1) := by
    rw [hP_fact, show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring,
      show (A - B) ^ 2 - 1 = (A - B - 1) * (A - B + 1) by ring]
    have h1 : √(A - B + 1) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
    have h2 : √(A + B + 1) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
    have hsq2 : √(A + B + 1) ^ 2 = A + B + 1 := Real.sq_sqrt hsum.le
    field_simp [h1, h2, hd0.ne', hsum.ne']
    rw [hsq2]
  have hPi_coeff : P * (2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2)) =
      2 * B * (A - B - 1) / P := by
    rw [← hP2]
    field_simp [hPpos.ne']
  have hE_eq : P * (TauCeti.Real.legendreEc kb -
      ((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2) * TauCeti.Real.legendreK kb -
      2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2) * TauCeti.Real.legendrePic kb (rsjNBeta A B)) =
      P * TauCeti.Real.legendreEc kb -
        (P * (((A - B) ^ 2 - 1) / ((A + 1) ^ 2 - B ^ 2))) * TauCeti.Real.legendreK kb -
        (P * (2 * B * (A - B - 1) / ((A + 1) ^ 2 - B ^ 2))) *
          TauCeti.Real.legendrePic kb (rsjNBeta A B) := by ring
  rw [hE_eq, hK_coeff, hPi_coeff]

end Papers.arxiv_2608_00579

end
