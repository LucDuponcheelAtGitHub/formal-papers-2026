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
public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities
public import Papers.arxiv_2608_00579.EllipticNfpDiamond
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
# Central-Diamond (`NFP-c`) Complex-Branch Integrals, Addition Law & Symmetries

This module evaluates the purely imaginary complex-branch $\alpha$- and $\beta$-cycle integrals
in the central-diamond no-fold regime (`IsNoFoldDiamond A B`, `|A| + |B| < 1`), proves the
third-kind Legendre addition identity and residue conservation `I_β_im - I_α_im = π B`, and
establishes the negative-`A` symmetry from Section 2.4 and Appendix D of
`main.tex` (`arXiv:2608.00579v3`, lines 374–376, 1017):

1. `rsjNfpDiamondAlphaImag_eq_legendre` and `rsjNfpDiamondBetaImag_eq_legendre`: exact Legendre
   evaluations at `k_α = √(rsjKAlphaSq A B) ∈ (0, 1)`.
2. `rsjNfpDiamond_ellipticPi_addition`, `rsjNfpDiamond_imag_diff_eq_pi_mul_B`: Legendre third-kind
   addition identity `Π(n₁, k_α²) + Π(n₂, k_α²) - K(k_α²) = π P / (4 A)` and exact residue
   conservation `I_β_im - I_α_im = π B`.
3. `rsjNfpDiamond_neg_A_symmetry`: negative-`A` diamond reductions.

## Source correspondence

* `main.tex` (§2.4 lines 372–376; Appendix D line 1017).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Imaginary-branch $\alpha$- and $\beta$-cycle Legendre formulas in `NFP-c` -/

private lemma nfp_diamond_alpha_im_ftc_identity (A B φ : ℝ)
    (hd0 : A - B + 1 ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0)
    (h1nx : 1 + rsjNAlpha A B * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - rsjKAlphaSq A B * Real.sin φ ^ 2) :
    let P := √((A + 1) ^ 2 - B ^ 2);
    let na := rsjNAlpha A B;
    let ka2 := rsjKAlphaSq A B;
    let sqr := √(1 - ka2 * Real.sin φ ^ 2);
    -(2 * na * P * Real.cos φ ^ 2 * (1 - ka2 * Real.sin φ ^ 2) /
        ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (-P * (1 - ka2 * Real.sin φ ^ 2) / sqr +
        2 * (B + 1) * (A - B + 1) / P / sqr -
        4 * A * B / P / ((1 + na * Real.sin φ ^ 2) * sqr)) -
      (na * P) * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + na * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + na * Real.sin φ ^ 2) -
        2 * na * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro P na ka2 sqr
  rcases le_or_gt ((A + 1) ^ 2 - B ^ 2) 0 with hle | hP2_pos
  · have hP0 : √((A + 1) ^ 2 - B ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    change _ = _
    dsimp only [P]
    rw [hP0]
    simp
  have hP_ne : P ≠ 0 := (Real.sqrt_pos.mpr hP2_pos).ne'
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hP2_pos.le
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have h1nx_val : 1 + na * Real.sin φ ^ 2 ≠ 0 := h1nx
  have hD_ne : P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP_ne (pow_ne_zero 2 h1nx_val)) hsqr_ne
  have h1 : -(2 * na * P * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) /
      ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr)) =
      -(2 * na * ((A + 1) ^ 2 - B ^ 2) * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [← neg_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne) hD_ne]
    calc -(2 * na * P * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) *
          (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr)
        = -(2 * na * P ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) *
            ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by ring
      _ = _ := by rw [hP2]
  have ha : -P * (1 - ka2 * Real.sin φ ^ 2) / sqr =
      (-((A + 1) ^ 2 - B ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) ^ 2) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hD_ne]
    calc -P * (1 - ka2 * Real.sin φ ^ 2) * (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr)
        = -(P ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr := by ring
      _ = _ := by rw [hP2]
  have hb : 2 * (B + 1) * (A - B + 1) / P / sqr =
      (2 * (B + 1) * (A - B + 1) * (1 + na * Real.sin φ ^ 2) ^ 2) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hP_ne hsqr_ne) hD_ne]; ring
  have hc : 4 * A * B / P / ((1 + na * Real.sin φ ^ 2) * sqr) =
      (4 * A * B * (1 + na * Real.sin φ ^ 2)) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hP_ne (mul_ne_zero h1nx_val hsqr_ne)) hD_ne]; ring
  have hd : (na * P) * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + na * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) -
        2 * na * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (na * ((A + 1) ^ 2 - B ^ 2) * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + na * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) -
        2 * na * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2))) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne) hD_ne]
    calc na * P * _ * (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr)
        = na * P ^ 2 * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
            (1 + na * Real.sin φ ^ 2) -
            ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) -
            2 * na * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) *
            ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by ring
      _ = _ := by rw [hP2]
  have h2 : (-P * (1 - ka2 * Real.sin φ ^ 2) / sqr +
        2 * (B + 1) * (A - B + 1) / P / sqr -
        4 * A * B / P / ((1 + na * Real.sin φ ^ 2) * sqr)) -
      (na * P) * (((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 + na * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) -
        2 * na * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 + na * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (-((A + 1) ^ 2 - B ^ 2) * (1 - ka2 * Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) ^ 2 +
        2 * (B + 1) * (A - B + 1) * (1 + na * Real.sin φ ^ 2) ^ 2 -
        4 * A * B * (1 + na * Real.sin φ ^ 2) -
        na * ((A + 1) ^ 2 - B ^ 2) * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
          (1 + na * Real.sin φ ^ 2) -
          ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 + na * Real.sin φ ^ 2) -
          2 * na * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2))) /
        (P * (1 + na * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  dsimp only [na, ka2]
  rw [rsjNAlpha_apply, rsjKAlphaSq_apply]
  field_simp [hd0, hden]
  ring

/-- Imaginary $\alpha$-branch integral in the positive-`A` central-diamond `NFP-c` regime
(`0 < A`, `|A| + |B| < 1`):
`∫₀^{arcosh((1 - B) / A)} √(1 - (B + A cosh y)²) dy =`
`  -P E(k_α) + 2 (B + 1)(A - B + 1) / P K(k_α) - 4 A B / P Π(-n_α, k_α)`,
with `P = √((A + 1)² - B²)` and `k_α = √(rsjKAlphaSq A B) ∈ (0, 1)`. -/
theorem rsjNfpDiamondAlphaImag_eq_legendre {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let ka := √(rsjKAlphaSq A B)
    ∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / A), Real.sqrt (1 - (B + A * Real.cosh y) ^ 2) =
      -(P * TauCeti.Real.legendreEc ka) +
        2 * (B + 1) * (A - B + 1) / P * TauCeti.Real.legendreK ka -
        4 * A * B / P * TauCeti.Real.legendrePic ka (-rsjNAlpha A B) := by
  intro P ka
  obtain ⟨_, _, h1AB, _, hd0, hsum⟩ := nfpDiamond_posA_ineqs hAp hD
  have hp := nfpDiamond_params_mem_Ioo hAp hD
  have hka_pos : 0 < rsjKAlphaSq A B := hp.1.1
  have hka_lt : rsjKAlphaSq A B < 1 := hp.1.2
  have hnna_pos : 0 < -rsjNAlpha A B := hp.2.2.1.1
  have hnna_lt : -rsjNAlpha A B < 1 := hp.2.2.1.2
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKAlphaSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hka_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 + rsjNAlpha A B * Real.sin φ ^ 2 := fun φ ↦ by
    have := TauCeti.one_sub_mul_sin_sq_pos hnna_lt φ
    linarith
  have hP2_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    exact mul_pos hd0 hsum
  have hP_pos : 0 < P := Real.sqrt_pos.mpr hP2_pos
  set y1 : ℝ := Real.arcosh ((1 - B) / A)
  set w0 : ℝ := √(-rsjNAlpha A B)
  have hw0_pos : 0 < w0 := Real.sqrt_pos.mpr hnna_pos
  have hw0_sq : w0 ^ 2 = -rsjNAlpha A B := Real.sq_sqrt hnna_pos.le
  have hw0_lt : w0 < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hnna_lt)
  have hsub_eq : ∫ y in (0 : ℝ)..y1, Real.sqrt (1 - (B + A * Real.cosh y) ^ 2) =
      ∫ φ in (0 : ℝ)..π / 2,
        -(2 * rsjNAlpha A B * P * Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
          ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 *
            √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))) := by
    let w : ℝ → ℝ := fun φ ↦ w0 * Real.sin φ
    let ψ : ℝ → ℝ := fun φ ↦ Real.log ((1 + w φ) / (1 - w φ))
    let F : ℝ → ℝ := fun y ↦ Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)
    have hw_abs : ∀ φ : ℝ, |w φ| < 1 := fun φ ↦ by
      dsimp only [w]
      rw [abs_mul, abs_of_pos hw0_pos]
      exact (mul_le_of_le_one_right hw0_pos.le (Real.abs_sin_le_one φ)).trans_lt hw0_lt
    have h1mw2_eq : ∀ φ : ℝ, 1 - w φ ^ 2 = 1 + rsjNAlpha A B * Real.sin φ ^ 2 := fun φ ↦ by
      dsimp only [w]; rw [mul_pow, hw0_sq]; ring
    have h1pw : ∀ φ : ℝ, 0 < 1 + w φ := fun φ ↦ by linarith [(abs_lt.mp (hw_abs φ)).1]
    have h1mw : ∀ φ : ℝ, 0 < 1 - w φ := fun φ ↦ by linarith [(abs_lt.mp (hw_abs φ)).2]
    let ψ' : ℝ → ℝ := fun φ ↦ 2 * w0 * Real.cos φ / (1 + rsjNAlpha A B * Real.sin φ ^ 2)
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      have hw_d : HasDerivAt w (w0 * Real.cos φ) φ := (Real.hasDerivAt_sin φ).const_mul w0
      have hnum : HasDerivAt (fun x ↦ 1 + w x) (w0 * Real.cos φ) φ := by
        simpa using hw_d.const_add 1
      have hden : HasDerivAt (fun x ↦ 1 - w x) (-w0 * Real.cos φ) φ := by
        simpa using (hw_d.const_sub 1).congr_deriv (by ring)
      have hq : HasDerivAt (fun x ↦ (1 + w x) / (1 - w x))
          ((w0 * Real.cos φ * (1 - w φ) - (1 + w φ) * (-w0 * Real.cos φ)) /
            (1 - w φ) ^ 2) φ := hnum.div hden (h1mw φ).ne'
      have hq_pos : (1 + w φ) / (1 - w φ) ≠ 0 := (div_pos (h1pw φ) (h1mw φ)).ne'
      refine (hq.log hq_pos).congr_deriv ?_
      dsimp only [ψ']
      have h1_eq : 1 - w φ ^ 2 = 1 + rsjNAlpha A B * Real.sin φ ^ 2 := h1mw2_eq φ
      rw [← h1_eq, show 1 - w φ ^ 2 = (1 - w φ) * (1 + w φ) by ring]
      field_simp [(h1pw φ).ne', (h1mw φ).ne']
      ring
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] :=
      ((continuous_const.mul Real.continuous_cos).div (by fun_prop)
        fun φ ↦ (hns_pos φ).ne').continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = 0 := by simp [ψ, w]
    have hψpi : ψ (π / 2) = y1 := by
      have hcosh : Real.cosh (ψ (π / 2)) = (1 - B) / A := by
        dsimp only [ψ, w]
        rw [Real.sin_pi_div_two, mul_one, Real.cosh_eq]
        have hpos_r : 0 < (1 + w0) / (1 - w0) :=
          div_pos (by linarith [hw0_pos]) (by linarith [hw0_lt])
        rw [Real.exp_log hpos_r, Real.exp_neg, Real.exp_log hpos_r, inv_div]
        have h1w0 : 1 + w0 ≠ 0 := by linarith [hw0_pos]
        have h1mw0 : 1 - w0 ≠ 0 := by linarith [hw0_lt]
        have h1mw02 : 1 - w0 ^ 2 ≠ 0 := by linarith [hw0_lt, hw0_pos]
        have hsum_w : (1 + w0) / (1 - w0) + (1 - w0) / (1 + w0) =
            2 * (1 + w0 ^ 2) / (1 - w0 ^ 2) := by
          field_simp [h1w0, h1mw0, h1mw02]; ring
        have hnum_w : 1 + w0 ^ 2 = 2 * (1 - B) / (A - B + 1) := by
          rw [hw0_sq, rsjNAlpha_apply]; field_simp [hd0.ne']; ring
        have hden_w : 1 - w0 ^ 2 = 2 * A / (A - B + 1) := by
          rw [hw0_sq, rsjNAlpha_apply]; field_simp [hd0.ne']; ring
        rw [hsum_w, hnum_w, hden_w]
        field_simp [hd0.ne', hAp.ne']
      have hnn : 0 ≤ ψ (π / 2) := by
        dsimp only [ψ, w]
        rw [Real.sin_pi_div_two, mul_one]
        exact Real.log_nonneg ((one_le_div (by linarith [hw0_lt])).mpr (by linarith [hw0_pos]))
      calc ψ (π / 2) = Real.arcosh (Real.cosh (ψ (π / 2))) := (Real.arcosh_cosh hnn).symm
        _ = y1 := by rw [hcosh]
    rw [hψ0, hψpi] at hch
    change ∫ y in (0 : ℝ)..y1, F y = _
    rw [← hch]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hcosh_ψ : Real.cosh (ψ φ) = (1 + w φ ^ 2) / (1 - w φ ^ 2) := by
      dsimp only [ψ]
      rw [Real.cosh_eq, Real.exp_log (div_pos (h1pw φ) (h1mw φ)),
        Real.exp_neg, Real.exp_log (div_pos (h1pw φ) (h1mw φ)), inv_div]
      field_simp [(h1pw φ).ne', (h1mw φ).ne', (h1mw2_eq φ ▸ hns_pos φ).ne']
      ring
    have hrad : 1 - (B + A * Real.cosh (ψ φ)) ^ 2 =
        (-rsjNAlpha A B * ((A + 1) ^ 2 - B ^ 2) * Real.cos φ ^ 2 *
          (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) / (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 := by
      have h1_ne : 1 + rsjNAlpha A B * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
      have hfrac : B + A * Real.cosh (ψ φ) =
          (B * (1 + rsjNAlpha A B * Real.sin φ ^ 2) + A * (1 - rsjNAlpha A B * Real.sin φ ^ 2)) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2) := by
        rw [hcosh_ψ, ← h1mw2_eq φ,
          show 1 + w φ ^ 2 = 1 - rsjNAlpha A B * Real.sin φ ^ 2 by linarith [h1mw2_eq φ],
          h1mw2_eq φ]
        field_simp [h1_ne]
      rw [hfrac, div_pow, one_sub_div (pow_ne_zero 2 h1_ne)]
      congr 1
      rw [Real.cos_sq' φ, rsjNAlpha_apply, rsjKAlphaSq_apply]
      field_simp [hd0.ne', hP2_pos.ne']
      ring
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
    have hF_eval : F (ψ φ) =
        w0 * P * Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
          (1 + rsjNAlpha A B * Real.sin φ ^ 2) := by
      dsimp only [F]
      have hsq_num : -rsjNAlpha A B * ((A + 1) ^ 2 - B ^ 2) * Real.cos φ ^ 2 *
          (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
          (w0 * P * Real.cos φ) ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := by
        rw [mul_pow, mul_pow, hw0_sq, Real.sq_sqrt hP2_pos.le]
      rw [hrad, hsq_num, Real.sqrt_div (mul_nonneg (sq_nonneg _) (hks_pos φ).le),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (hns_pos φ).le]
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    have hw0_m : w0 ^ 2 = -rsjNAlpha A B := hw0_sq
    have hks_sq : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKAlphaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have hks_ne : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    have h1nx_ne : 1 + rsjNAlpha A B * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
    calc 2 * w0 * Real.cos φ / (1 + rsjNAlpha A B * Real.sin φ ^ 2) *
          (w0 * P * Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
            (1 + rsjNAlpha A B * Real.sin φ ^ 2))
        = 2 * (w0 ^ 2) * P * Real.cos φ ^ 2 * (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2) /
            ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 *
              √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) := by
            field_simp [h1nx_ne, hks_ne]
      _ = -(2 * rsjNAlpha A B * P * Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
            ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 *
              √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))) := by
            rw [hw0_m, hks_sq]; ring
  set gE : ℝ → ℝ := fun φ ↦ (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - (-rsjNAlpha A B) * Real.sin φ ^ 2)⁻¹ *
      (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hnna_lt hka_lt
  let H' : ℝ → ℝ := fun φ ↦
    (rsjNAlpha A B * P) * (((1 - 2 * Real.sin φ ^ 2) *
      (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) * (1 + rsjNAlpha A B * Real.sin φ ^ 2) -
      rsjKAlphaSq A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + rsjNAlpha A B * Real.sin φ ^ 2) -
      2 * rsjNAlpha A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 *
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) /
      ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigQuotIntegral_eq_zero (rsjNAlpha A B * P) (rsjNAlpha A B) (rsjKAlphaSq A B)
      hns_pos hks_pos
  have hid : (fun φ ↦ -(2 * rsjNAlpha A B * P * Real.cos φ ^ 2 *
      (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
      ((1 + rsjNAlpha A B * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)))) =
      fun φ ↦ (-(P * gE φ) + 2 * (B + 1) * (A - B + 1) / P * gK φ -
        4 * A * B / P * gPi φ) - H' φ := by
    ext φ
    have hident := nfp_diamond_alpha_im_ftc_identity A B φ hd0.ne' hP2_pos.ne'
      (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹ =
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) := Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKAlphaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have hneg_eq : 1 - (-rsjNAlpha A B) * Real.sin φ ^ 2 =
        1 + rsjNAlpha A B * Real.sin φ ^ 2 := by ring
    rw [hneg_eq]
    have h1_eq : -P * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
        √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        -(P * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : 2 * (B + 1) * (A - B + 1) / P / √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) =
        2 * (B + 1) * (A - B + 1) / P * (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 4 * A * B / P /
        ((1 + rsjNAlpha A B * Real.sin φ ^ 2) * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) =
        4 * A * B / P * ((1 + rsjNAlpha A B * Real.sin φ ^ 2)⁻¹ *
          (√(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))⁻¹) := by
      field_simp [hP_pos.ne', (hns_pos φ).ne', (Real.sqrt_pos.mpr (hks_pos φ)).ne']
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ -(P * gE φ)) volume 0 (π / 2) :=
    ((hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _).neg
  have hi2 : IntervalIntegrable (fun φ ↦ 2 * (B + 1) * (A - B + 1) / P * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 4 * A * B / P * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [hsub_eq, hid, intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hH_int, hH0, sub_zero,
    intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc ka := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hka_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK ka := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hka_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic ka (-rsjNAlpha A B) := by
    rw [← Real.ellipticPiParam_eq_legendrePic hka_pos.le, Real.ellipticPiParam_def]
  rw [hE, hK, hPi]

/-- Imaginary $\beta$-branch integral in the positive-`A` central-diamond `NFP-c` regime
(`0 < A`, `|A| + |B| < 1`): obtained from `rsjNfpDiamondAlphaImag_eq_legendre` via `B ↦ -B`:
`∫₀^{arcosh((1 + B) / A)} √(1 - (B - A cosh y)²) dy =`
`  -P E(k_α) + 2 (1 - B)(A + B + 1) / P K(k_α) + 4 A B / P Π(-n_α(A, -B), k_α)`,
where `-n_α(A, -B) = (1 - A + B) / (A + B + 1) ∈ (0, 1)`. -/
theorem rsjNfpDiamondBetaImag_eq_legendre {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let ka := √(rsjKAlphaSq A B)
    let n2 := (1 - A + B) / (A + B + 1)
    ∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / A), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
      -(P * TauCeti.Real.legendreEc ka) +
        2 * (1 - B) * (A + B + 1) / P * TauCeti.Real.legendreK ka +
        4 * A * B / P * TauCeti.Real.legendrePic ka n2 := by
  intro P ka n2
  have hDn : IsNoFoldDiamond A (-B) := by
    rw [isNoFoldDiamond_iff] at hD ⊢; simpa [abs_neg] using hD
  have hα := rsjNfpDiamondAlphaImag_eq_legendre hAp hDn
  have h1 : (1 - -B) / A = (1 + B) / A := by ring
  have h2 : (fun y : ℝ ↦ Real.sqrt (1 - (-B + A * Real.cosh y) ^ 2)) =
      fun y : ℝ ↦ Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) := by
    ext y; rw [show (-B + A * Real.cosh y) ^ 2 = (B - A * Real.cosh y) ^ 2 by ring]
  have hP : √((A + 1) ^ 2 - (-B) ^ 2) = P := by dsimp [P]; rw [neg_sq]
  have hka : √(rsjKAlphaSq A (-B)) = ka := by
    dsimp [ka]; rw [rsjKAlphaSq_apply, rsjKAlphaSq_apply, neg_sq]
  have hna : -rsjNAlpha A (-B) = n2 := by
    dsimp only [n2]; rw [rsjNAlpha_apply]; ring
  rw [h1, h2, hP, hka, hna] at hα
  rw [hα]
  ring

/-! ### 2. Third-kind addition identity & residue conservation in `NFP-c` -/

/-- **Legendre third-kind addition law in `NFP-c`**: for `0 < A`, `|A| + |B| < 1`, setting
`n₁ = (1 - A - B)/(A - B + 1) ∈ (0, 1)`, `n₂ = (1 - A + B)/(A + B + 1) ∈ (0, 1)` (satisfying
`n₁ n₂ = k_α²`), `Π(n₁, k_α²) + Π(n₂, k_α²) - K(k_α²) = π P / (4 A)`. -/
theorem rsjNfpDiamond_ellipticPi_addition {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let ka := √(rsjKAlphaSq A B)
    let n1 := (1 - A - B) / (A - B + 1)
    let n2 := (1 - A + B) / (A + B + 1)
    TauCeti.Real.legendrePic ka n1 + TauCeti.Real.legendrePic ka n2 -
      TauCeti.Real.legendreK ka = π * P / (4 * A) := by
  intro P ka n1 n2
  obtain ⟨_, _, h1AB, h1AmB, hd0, hsum⟩ := nfpDiamond_posA_ineqs hAp hD
  have hp := nfpDiamond_params_mem_Ioo hAp hD
  have hka_pos : 0 < rsjKAlphaSq A B := hp.1.1
  have hka_lt : rsjKAlphaSq A B < 1 := hp.1.2
  have hn1_pos : 0 < n1 := div_pos h1AB hd0
  have hn1_lt : n1 < 1 := (div_lt_one hd0).mpr (by linarith)
  have hn2_pos : 0 < n2 := div_pos h1AmB hsum
  have hn2_lt : n2 < 1 := (div_lt_one hsum).mpr (by linarith)
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKAlphaSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hka_lt
  have hn1_pos' : ∀ φ : ℝ, 0 < 1 - n1 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hn1_lt
  have hn2_pos' : ∀ φ : ℝ, 0 < 1 - n2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hn2_lt
  have hP2_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    exact mul_pos hd0 hsum
  have hP_pos : 0 < P := Real.sqrt_pos.mpr hP2_pos
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hP2_pos.le
  set ac : ℝ := 2 * A / P
  have hac_pos : 0 < ac := div_pos (by positivity) hP_pos
  have hac_sq : ac ^ 2 = (1 - n1) * (1 - n2) := by
    dsimp only [ac, n1, n2]
    rw [div_pow, hP2, show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    field_simp [hd0.ne', hsum.ne']
    ring
  have hnn : n1 * n2 = rsjKAlphaSq A B := by
    dsimp only [n1, n2]
    rw [rsjKAlphaSq_apply, show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    field_simp [hd0.ne', hsum.ne']
    ring
  have hden_alg : ∀ φ : ℝ,
      Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) + ac ^ 2 * Real.sin φ ^ 2 =
        (1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2) := fun φ ↦ by
    rw [Real.cos_sq' φ, hac_sq, ← hnn]
    ring
  let g : ℝ → ℝ := fun φ ↦
    ac * (1 - rsjKAlphaSq A B * Real.sin φ ^ 4) /
      ((1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2) *
        √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))
  let F₁ : ℝ → ℝ := fun φ ↦
    Real.arctan (ac * Real.tan φ / √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))
  let F₂ : ℝ → ℝ := fun φ ↦
    π / 2 - Real.arctan ((Real.cos φ / Real.sin φ) * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) / ac)
  have hF₁_deriv : ∀ φ ∈ [[(0 : ℝ), π / 4]], HasDerivAt F₁ (g φ) φ := by
    intro φ hφ
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hφ
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
    have hks := hks_pos φ
    have hsq_pos : 0 < √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := Real.sqrt_pos.mpr hks
    have hN_d : HasDerivAt (fun x ↦ ac * Real.sin x) (ac * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul ac
    have hks_d : HasDerivAt (fun x ↦ 1 - rsjKAlphaSq A B * Real.sin x ^ 2)
        (-(2 * rsjKAlphaSq A B * Real.sin φ * Real.cos φ)) φ := by
      have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      exact ((hsin2.const_mul (rsjKAlphaSq A B)).const_sub 1).congr_deriv (by ring)
    have hD_d : HasDerivAt (fun x ↦ Real.cos x * √(1 - rsjKAlphaSq A B * Real.sin x ^ 2))
        ((-Real.sin φ) * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) +
          Real.cos φ * (-(2 * rsjKAlphaSq A B * Real.sin φ * Real.cos φ) /
            (2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)))) φ :=
      (Real.hasDerivAt_cos φ).mul (hks_d.sqrt hks.ne')
    have hq_d : HasDerivAt (fun x ↦ ac * Real.sin x /
        (Real.cos x * √(1 - rsjKAlphaSq A B * Real.sin x ^ 2))) _ φ :=
      hN_d.div hD_d (mul_ne_zero hcos_pos.ne' hsq_pos.ne')
    have hF₁_eq : F₁ = fun x ↦ Real.arctan (ac * Real.sin x /
        (Real.cos x * √(1 - rsjKAlphaSq A B * Real.sin x ^ 2))) := by
      ext x; dsimp only [F₁]; rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_div]
    rw [hF₁_eq]
    refine hq_d.arctan.congr_deriv ?_
    have hden_eq : 1 + (ac * Real.sin φ /
        (Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))) ^ 2 =
        ((1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2)) /
          (Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hks.le]
      have hne : Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hcos_pos.ne') hks.ne'
      rw [eq_div_iff hne]
      calc (1 + ac ^ 2 * Real.sin φ ^ 2 /
              (Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2))) *
            (Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2))
          = Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) +
              ac ^ 2 * Real.sin φ ^ 2 /
                (Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) *
                (Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) := by ring
        _ = Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) +
              ac ^ 2 * Real.sin φ ^ 2 := by rw [div_mul_cancel₀ _ hne]
        _ = (1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2) := hden_alg φ
    rw [hden_eq]
    have hsq2 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKAlphaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
    have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    dsimp only [g]
    have hD1 : (Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) ^ 2 =
        Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := by
      rw [mul_pow, hsq2]
    have hlhs_num : (ac * Real.cos φ * (Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) -
        ac * Real.sin φ *
          (-Real.sin φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) +
            Real.cos φ * (-(2 * rsjKAlphaSq A B * Real.sin φ * Real.cos φ) /
              (2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2))))) =
        ac * (1 - rsjKAlphaSq A B * Real.sin φ ^ 4) /
          √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := by
      field_simp [hsq_pos.ne']
      rw [hsq2, hcos2]
      ring
    have hden_pos : 0 < (1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2) :=
      mul_pos (hn1_pos' φ) (hn2_pos' φ)
    rw [hD1, hlhs_num]
    set C := Real.cos φ ^ 2 * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2)
    set N := (1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2)
    have hC_ne : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcos_pos.ne') hks.ne'
    calc (1 / (N / C)) * ((ac * (1 - rsjKAlphaSq A B * Real.sin φ ^ 4) /
            √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) / C)
        = (C / N) * ((ac * (1 - rsjKAlphaSq A B * Real.sin φ ^ 4) /
            √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) / C) := by rw [one_div_div]
      _ = (ac * (1 - rsjKAlphaSq A B * Real.sin φ ^ 4) /
            √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)) / N := by
            rw [div_mul_div_comm, mul_comm C _, mul_div_mul_right _ _ hC_ne]
      _ = g φ := by
          dsimp only [g, N]
          rw [div_div, mul_comm √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)]
  have hF₂_deriv : ∀ φ ∈ [[π / 4, π / 2]], HasDerivAt F₂ (g φ) φ := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)] at hφ
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
        (by linarith [Real.pi_pos, hφ.2])
    have hks := hks_pos φ
    have hsq_pos : 0 < √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) := Real.sqrt_pos.mpr hks
    have hks_d : HasDerivAt (fun x ↦ 1 - rsjKAlphaSq A B * Real.sin x ^ 2)
        (-(2 * rsjKAlphaSq A B * Real.sin φ * Real.cos φ)) φ := by
      have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      exact ((hsin2.const_mul (rsjKAlphaSq A B)).const_sub 1).congr_deriv (by ring)
    have hN_d : HasDerivAt (fun x ↦ Real.cos x * √(1 - rsjKAlphaSq A B * Real.sin x ^ 2))
        ((-Real.sin φ) * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) +
          Real.cos φ * (-(2 * rsjKAlphaSq A B * Real.sin φ * Real.cos φ) /
            (2 * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2)))) φ :=
      (Real.hasDerivAt_cos φ).mul (hks_d.sqrt hks.ne')
    have hD_d : HasDerivAt (fun x ↦ ac * Real.sin x) (ac * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul ac
    have hq_d : HasDerivAt (fun x ↦ Real.cos x * √(1 - rsjKAlphaSq A B * Real.sin x ^ 2) /
        (ac * Real.sin x)) _ φ :=
      hN_d.div hD_d (mul_ne_zero hac_pos.ne' hsin_pos.ne')
    have hF₂_eq : F₂ = fun x ↦ π / 2 - Real.arctan (Real.cos x *
        √(1 - rsjKAlphaSq A B * Real.sin x ^ 2) / (ac * Real.sin x)) := by
      ext x; dsimp only [F₂]; rw [div_mul_eq_mul_div, div_div, mul_comm (Real.sin x) ac]
    rw [hF₂_eq]
    refine (hq_d.arctan.const_sub (π / 2)).congr_deriv ?_
    have hden_eq : 1 + (Real.cos φ * √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) /
        (ac * Real.sin φ)) ^ 2 =
        ((1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2)) /
          (ac ^ 2 * Real.sin φ ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hks.le, add_comm, ← hden_alg φ]
      have hne : ac ^ 2 * Real.sin φ ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hac_pos.ne') (pow_ne_zero 2 hsin_pos.ne')
      field_simp [hne]
    rw [hden_eq]
    have hsq2 : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKAlphaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
    have hsq2' : √(1 - Real.sin φ ^ 2 * rsjKAlphaSq A B) ^ 2 =
        1 - Real.sin φ ^ 2 * rsjKAlphaSq A B := by
      rw [mul_comm (Real.sin φ ^ 2)]; exact hsq2
    have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    dsimp only [g]
    field_simp [hsin_pos.ne', hac_pos.ne', hsq_pos.ne', (hn1_pos' φ).ne', (hn2_pos' φ).ne']
    rw [hsq2', hcos2]
    ring
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
      (mul_ne_zero (hn1_pos' φ).ne' (hn2_pos' φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    · fun_prop
    · exact ((by fun_prop : Continuous fun φ ↦
        (1 - n1 * Real.sin φ ^ 2) * (1 - n2 * Real.sin φ ^ 2))).mul (Continuous.sqrt (by fun_prop))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv
    (hg_cont.intervalIntegrable 0 (π / 4))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv
    (hg_cont.intervalIntegrable (π / 4) (π / 2))
  have hF₁0 : F₁ 0 = 0 := by simp [F₁]
  have hF₁m : F₁ (π / 4) = Real.arctan (ac / √(1 - rsjKAlphaSq A B * Real.sin (π / 4) ^ 2)) := by
    simp [F₁, Real.tan_pi_div_four]
  have hF₂m : F₂ (π / 4) = Real.arctan (ac / √(1 - rsjKAlphaSq A B * Real.sin (π / 4) ^ 2)) := by
    have harg_pos : 0 < ac / √(1 - rsjKAlphaSq A B * Real.sin (π / 4) ^ 2) :=
      div_pos hac_pos (Real.sqrt_pos.mpr (hks_pos (π / 4)))
    have hinv : (Real.cos (π / 4) / Real.sin (π / 4)) *
        √(1 - rsjKAlphaSq A B * Real.sin (π / 4) ^ 2) / ac =
        (ac / √(1 - rsjKAlphaSq A B * Real.sin (π / 4) ^ 2))⁻¹ := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), one_mul]
      field_simp [hac_pos.ne', (Real.sqrt_pos.mpr (hks_pos (π / 4))).ne']
    dsimp only [F₂]
    rw [hinv, Real.arctan_inv_of_pos harg_pos]
    ring
  have hF₂pi : F₂ (π / 2) = π / 2 := by simp [F₂]
  have hg_int : ∫ φ in (0 : ℝ)..π / 2, g φ = π / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (π / 4)) (hg_cont.intervalIntegrable (π / 4) (π / 2)),
      h1, h2, hF₁0, hF₁m, hF₂m, hF₂pi]
    ring
  have hg_decomp : ∀ φ : ℝ, g φ =
      ac * ((1 - n1 * Real.sin φ ^ 2)⁻¹ * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) +
        (1 - n2 * Real.sin φ ^ 2)⁻¹ * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) -
        (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)) := fun φ ↦ by
    have h1_s := (hn1_pos' φ).ne'
    have h2_s := (hn2_pos' φ).ne'
    have hks := hks_pos φ
    have hsq_ne : √(1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
    rw [← Real.inv_sqrt_eq_rpow]
    dsimp only [g]
    rw [← hnn]
    field_simp [h1_s, h2_s, hsq_ne]
    ring
  set g1 : ℝ → ℝ := fun φ ↦
    (1 - n1 * Real.sin φ ^ 2)⁻¹ * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set g2 : ℝ → ℝ := fun φ ↦
    (1 - n2 * Real.sin φ ^ 2)⁻¹ * (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKAlphaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hi1 : IntervalIntegrable g1 volume 0 (π / 2) :=
    Real.intervalIntegrable_ellipticPiParam_integrand hn1_lt hka_lt 0 (π / 2)
  have hi2 : IntervalIntegrable g2 volume 0 (π / 2) :=
    Real.intervalIntegrable_ellipticPiParam_integrand hn2_lt hka_lt 0 (π / 2)
  have hiK : IntervalIntegrable gK volume 0 (π / 2) :=
    (Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne').intervalIntegrable
      0 (π / 2)
  have hg_eq : (∫ φ in (0 : ℝ)..π / 2, g φ) =
      ac * (TauCeti.Real.legendrePic ka n1 + TauCeti.Real.legendrePic ka n2 -
        TauCeti.Real.legendreK ka) := by
    calc ∫ φ in (0 : ℝ)..π / 2, g φ
        = ∫ φ in (0 : ℝ)..π / 2, ac * (g1 φ + g2 φ - gK φ) :=
          intervalIntegral.integral_congr fun φ _ ↦ hg_decomp φ
      _ = ac * ∫ φ in (0 : ℝ)..π / 2, (g1 φ + g2 φ - gK φ) :=
          intervalIntegral.integral_const_mul _ _
      _ = ac * ((∫ φ in (0 : ℝ)..π / 2, g1 φ) + (∫ φ in (0 : ℝ)..π / 2, g2 φ) -
            ∫ φ in (0 : ℝ)..π / 2, gK φ) := by
          rw [intervalIntegral.integral_sub (hi1.add hi2) hiK,
            intervalIntegral.integral_add hi1 hi2]
      _ = ac * (TauCeti.Real.legendrePic ka n1 + TauCeti.Real.legendrePic ka n2 -
            TauCeti.Real.legendreK ka) := by
          have hp1 : ∫ φ in (0 : ℝ)..π / 2, g1 φ = TauCeti.Real.legendrePic ka n1 := by
            rw [← Real.ellipticPiParam_eq_legendrePic hka_pos.le, Real.ellipticPiParam_def]
          have hp2 : ∫ φ in (0 : ℝ)..π / 2, g2 φ = TauCeti.Real.legendrePic ka n2 := by
            rw [← Real.ellipticPiParam_eq_legendrePic hka_pos.le, Real.ellipticPiParam_def]
          have hpk : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK ka := by
            rw [← TauCeti.Real.ellipticKParam_eq_legendreK hka_pos.le,
              TauCeti.Real.ellipticKParam_def]
          rw [hp1, hp2, hpk]
  rw [hg_int] at hg_eq
  calc TauCeti.Real.legendrePic ka n1 + TauCeti.Real.legendrePic ka n2 -
        TauCeti.Real.legendreK ka
      = (π / 2) / ac := eq_div_of_mul_eq hac_pos.ne' (by rw [mul_comm, ← hg_eq])
    _ = π * P / (4 * A) := by dsimp only [ac]; field_simp [hP_pos.ne', hAp.ne']; ring

/-- **Residue conservation in `NFP-c`** (no `B ≠ 0` hypothesis): for `0 < A` and `|A| + |B| < 1`,
`∫₀^{arcosh((1 + B)/A)} √(1 - (B - A cosh y)²) dy -`
`  ∫₀^{arcosh((1 - B)/A)} √(1 - (B + A cosh y)²) dy = π B`. -/
theorem rsjNfpDiamond_imag_diff_eq_pi_mul_B {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    (∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / A), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)) -
      (∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / A), Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) =
      π * B := by
  obtain ⟨_, _, _, _, hd0, hsum⟩ := nfpDiamond_posA_ineqs hAp hD
  have hP2_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    exact mul_pos hd0 hsum
  have hP_pos : 0 < √((A + 1) ^ 2 - B ^ 2) := Real.sqrt_pos.mpr hP2_pos
  have hα := rsjNfpDiamondAlphaImag_eq_legendre hAp hD
  have hβ := rsjNfpDiamondBetaImag_eq_legendre hAp hD
  have hadd := rsjNfpDiamond_ellipticPi_addition hAp hD
  dsimp only at hα hβ hadd
  set P := √((A + 1) ^ 2 - B ^ 2)
  set ka := √(rsjKAlphaSq A B)
  have hK_coeff : (2 * (1 - B) * (A + B + 1) - 2 * (B + 1) * (A - B + 1)) / P =
      -(4 * A * B) / P := by
    field_simp [hP_pos.ne']
    ring
  have hna_eq : -rsjNAlpha A B = (1 - A - B) / (A - B + 1) := by rw [rsjNAlpha_apply]; ring
  rw [hna_eq] at hα
  rw [hβ, hα]
  calc -(P * TauCeti.Real.legendreEc ka) +
          2 * (1 - B) * (A + B + 1) / P * TauCeti.Real.legendreK ka +
          4 * A * B / P * TauCeti.Real.legendrePic ka ((1 - A + B) / (A + B + 1)) -
        (-(P * TauCeti.Real.legendreEc ka) +
          2 * (B + 1) * (A - B + 1) / P * TauCeti.Real.legendreK ka -
          4 * A * B / P * TauCeti.Real.legendrePic ka ((1 - A - B) / (A - B + 1)))
      = 4 * A * B / P *
          (TauCeti.Real.legendrePic ka ((1 - A - B) / (A - B + 1)) +
            TauCeti.Real.legendrePic ka ((1 - A + B) / (A + B + 1))) +
          ((2 * (1 - B) * (A + B + 1) - 2 * (B + 1) * (A - B + 1)) / P) *
            TauCeti.Real.legendreK ka := by ring
    _ = 4 * A * B / P *
          (TauCeti.Real.legendrePic ka ((1 - A - B) / (A - B + 1)) +
            TauCeti.Real.legendrePic ka ((1 - A + B) / (A + B + 1)) -
            TauCeti.Real.legendreK ka) := by rw [hK_coeff]; ring
    _ = 4 * A * B / P * (π * P / (4 * A)) := by rw [hadd]
    _ = π * B := by field_simp [hP_pos.ne', hAp.ne']

/-- **Negative-`A` central-diamond (`NFP-c`) symmetry** (`main.tex:374`):
for `A < 0` and `|A| + |B| < 1`:
1. `∫₀^π √(1 - (B + A cos τ)²) dτ = ∫₀^π √(1 - (B + (-A) cos τ)²) dτ` (via `τ ↦ π - τ`),
2. `∫₀^{arcosh((1 + B)/|A|)} √(1 - (B + A cosh y)²) dy` equals the `(-A, B)` $\beta$-branch,
3. `∫₀^{arcosh((1 - B)/|A|)} √(1 - (B - A cosh y)²) dy` equals the `(-A, B)` $\alpha$-branch,
4. and their difference obeys `I_β_im(A, B) - I_α_im(A, B) = -π B`. -/
theorem rsjNfpDiamond_neg_A_symmetry {A B : ℝ} (hAn : A < 0) (hD : IsNoFoldDiamond A B) :
    (∫ τ in (0 : ℝ)..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
        ∫ τ in (0 : ℝ)..π, Real.sqrt (1 - (B + (-A) * Real.cos τ) ^ 2)) ∧
      (∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / |A|), Real.sqrt (1 - (B + A * Real.cosh y) ^ 2) =
        ∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
          Real.sqrt (1 - (B - (-A) * Real.cosh y) ^ 2)) ∧
      (∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / |A|), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
        ∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
          Real.sqrt (1 - (B + (-A) * Real.cosh y) ^ 2)) ∧
      ((∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / |A|), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)) -
        (∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / |A|), Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) =
          -(π * B)) := by
  have hDn : IsNoFoldDiamond (-A) B := by
    rw [isNoFoldDiamond_iff] at hD ⊢; simpa [abs_neg] using hD
  have hdiff := rsjNfpDiamond_imag_diff_eq_pi_mul_B (neg_pos.mpr hAn) hDn
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) π (a := (0 : ℝ)) (b := π)
  simp only [sub_zero, sub_self] at hcomp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring]
  · rw [abs_of_neg hAn]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf
  · rw [abs_of_neg hAn]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf
  · rw [abs_of_neg hAn]
    have h1 : ∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
        Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
        ∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
          Real.sqrt (1 - (B + (-A) * Real.cosh y) ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by ring_nf
    have h2 : ∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
        Real.sqrt (1 - (B + A * Real.cosh y) ^ 2) =
        ∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
          Real.sqrt (1 - (B - (-A) * Real.cosh y) ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by ring_nf
    rw [h1, h2]
    linarith

end Papers.arxiv_2608_00579

end
