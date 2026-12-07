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
public import Papers.arxiv_2608_00579.EllipticWeierstrass
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Central-Diamond (`NFP-c`) Parameter Bounds & Real-Axis Action Integral

This module develops parameter bounds and the real-axis complete elliptic integral evaluation in the
central-diamond no-fold regime (`IsNoFoldDiamond A B`, `|A| + |B| < 1`) from Section 2.4 and
Appendix D of `main.tex` (`arXiv:2608.00579v3`, lines 374–376,
1017):

1. `nfpDiamond_posA_ineqs` and `nfpDiamond_params_mem_Ioo`: strict inequalities and `Ioo 0 1`
   membership for `rsjKAlphaSq A B`, `rsjKBetaSq A B`, `-rsjNAlpha A B`, and `2 A / (A - B + 1)`.
2. `rsjNfpDiamondBetaReal_eq_legendre`: exact Legendre evaluation of the real-axis integral
   `∫ τ in 0..π, √(1 - (B + A cos τ)²) dτ` at `k_β = √(rsjKBetaSq A B) ∈ (0, 1)` and
   `m_n = 2 A / (A - B + 1) ∈ (0, 1)`.

## Source correspondence

* `main.tex` (§2.4 lines 372–376; Appendix D line 1017).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Parameter bounds & real-axis integral in `NFP-c` -/

/-- Linear parameter inequalities in the positive-`A` central-diamond (`NFP-c`) regime. -/
theorem nfpDiamond_posA_ineqs {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    A + B < 1 ∧ A - B < 1 ∧ 0 < 1 - A - B ∧ 0 < 1 - A + B ∧
      0 < A - B + 1 ∧ 0 < A + B + 1 := by
  rw [isNoFoldDiamond_iff, abs_of_pos hAp] at hD
  have h1 := neg_abs_le B
  have h2 := le_abs_self B
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Open-interval `(0, 1)` membership for the `NFP-c` elliptic moduli and third-kind
characteristics (`0 < A`, `|A| + |B| < 1`). -/
theorem nfpDiamond_params_mem_Ioo {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    rsjKAlphaSq A B ∈ Ioo 0 1 ∧ rsjKBetaSq A B ∈ Ioo 0 1 ∧
      -rsjNAlpha A B ∈ Ioo 0 1 ∧ 2 * A / (A - B + 1) ∈ Ioo 0 1 := by
  obtain ⟨_, _, h1AB, _, hd0, hsum⟩ := nfpDiamond_posA_ineqs hAp hD
  have hP2_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    exact mul_pos hd0 hsum
  have hKnum : 0 < (A - 1) ^ 2 - B ^ 2 := by nlinarith
  have hS := rsjKAlphaSq_add_rsjKBetaSq hP2_pos.ne'
  have hka : 0 < rsjKAlphaSq A B := by rw [rsjKAlphaSq_apply]; exact div_pos hKnum hP2_pos
  have hkb : 0 < rsjKBetaSq A B := by
    rw [rsjKBetaSq_apply]; exact div_pos (by positivity) hP2_pos
  have hna_pos : 0 < -rsjNAlpha A B := by
    rw [rsjNAlpha_apply]; exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hd0)
  have hna_lt : -rsjNAlpha A B < 1 := by
    rw [rsjNAlpha_apply, neg_div', div_lt_one hd0]; linarith
  have hmn_pos : 0 < 2 * A / (A - B + 1) := div_pos (by positivity) hd0
  have hmn_lt : 2 * A / (A - B + 1) < 1 := (div_lt_one hd0).mpr (by linarith)
  exact ⟨⟨hka, by linarith⟩, ⟨hkb, by linarith⟩, ⟨hna_pos, hna_lt⟩, ⟨hmn_pos, hmn_lt⟩⟩

private lemma nfp_diamond_beta_real_ftc_identity (A B φ : ℝ)
    (hd0 : A - B + 1 ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0)
    (h1nx : 1 - (2 * A / (A - B + 1)) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - rsjKBetaSq A B * Real.sin φ ^ 2) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let mn := 2 * A / (A - B + 1)
    let kb2 := rsjKBetaSq A B
    let sqr := √(1 - kb2 * Real.sin φ ^ 2)
    2 * (1 - A - B) * P / (A - B + 1) * sqr / (1 - mn * Real.sin φ ^ 2) ^ 2 =
      (P * (1 - kb2 * Real.sin φ ^ 2) / sqr -
        (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) / sqr -
        2 * B * (A + B - 1) / P / ((1 - mn * Real.sin φ ^ 2) * sqr)) -
      (2 * A * P / (A - B + 1)) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
        (1 - mn * Real.sin φ ^ 2) -
        kb2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mn * Real.sin φ ^ 2) +
        2 * mn * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kb2 * Real.sin φ ^ 2)) /
        ((1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro P mn kb2 sqr
  rcases le_or_gt ((A + 1) ^ 2 - B ^ 2) 0 with hle | hP2_pos
  · have hP0 : √((A + 1) ^ 2 - B ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    change _ = _
    dsimp only [P]
    rw [hP0]
    simp
  have hP_ne : P ≠ 0 := (Real.sqrt_pos.mpr hP2_pos).ne'
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hP2_pos.le
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hsqr2 : sqr ^ 2 = 1 - kb2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have hD_ne : P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 *
      sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP_ne hd0) hden)
      (pow_ne_zero 2 h1nx)) hsqr_ne
  have h1 : 2 * (1 - A - B) * P / (A - B + 1) * sqr / (1 - mn * Real.sin φ ^ 2) ^ 2 =
      (2 * (1 - A - B) * ((A + 1) ^ 2 - B ^ 2) ^ 2 * (1 - kb2 * Real.sin φ ^ 2)) /
        (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1nx) hD_ne]
    calc 2 * (1 - A - B) * P / (A - B + 1) * sqr *
          (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)
        = (2 * (1 - A - B) * P ^ 2 * ((A + 1) ^ 2 - B ^ 2) * sqr ^ 2 *
            (1 - mn * Real.sin φ ^ 2) ^ 2) * ((A - B + 1) / (A - B + 1)) := by ring
      _ = 2 * (1 - A - B) * ((A + 1) ^ 2 - B ^ 2) ^ 2 * (1 - kb2 * Real.sin φ ^ 2) *
            (1 - mn * Real.sin φ ^ 2) ^ 2 * 1 := by
          rw [div_self hd0, hP2, hsqr2]; ring
      _ = _ := by ring
  have h2 : (P * (1 - kb2 * Real.sin φ ^ 2) / sqr -
        (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) / sqr -
        2 * B * (A + B - 1) / P / ((1 - mn * Real.sin φ ^ 2) * sqr)) -
      (2 * A * P / (A - B + 1)) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
        (1 - mn * Real.sin φ ^ 2) -
        kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) +
        2 * mn * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)) /
        ((1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (((A + 1) ^ 2 - B ^ 2) *
        (1 - kb2 * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 -
        (A + B - 1) * (A - B + 1) * (1 - mn * Real.sin φ ^ 2) ^ 2 -
        2 * B * (A + B - 1) * (1 - mn * Real.sin φ ^ 2) -
        2 * A * ((A + 1) ^ 2 - B ^ 2) / (A - B + 1) *
          ((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) -
            kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) +
            2 * mn * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2))) /
        (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
    have ha : P * (1 - kb2 * Real.sin φ ^ 2) / sqr =
        (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (((A + 1) ^ 2 - B ^ 2) *
          (1 - kb2 * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2) /
          (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_eq_div_iff hsqr_ne hD_ne]
      calc P * (1 - kb2 * Real.sin φ ^ 2) *
            (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)
          = P ^ 2 * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
              (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr := by ring
        _ = _ := by rw [hP2]; ring
    have hb : (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) / sqr =
        (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) *
          ((A + B - 1) * (A - B + 1) * (1 - mn * Real.sin φ ^ 2) ^ 2) /
          (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hden hsqr_ne) hD_ne]
      calc (A + B - 1) * (A - B + 1) * P *
            (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)
          = (A + B - 1) * (A - B + 1) ^ 2 * P ^ 2 * ((A + 1) ^ 2 - B ^ 2) *
              (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr := by ring
        _ = _ := by rw [hP2]; ring
    have hc : 2 * B * (A + B - 1) / P / ((1 - mn * Real.sin φ ^ 2) * sqr) =
        (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) *
          (2 * B * (A + B - 1) * (1 - mn * Real.sin φ ^ 2)) /
          (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hP_ne (mul_ne_zero h1nx hsqr_ne)) hD_ne]; ring
    have hd : (2 * A * P / (A - B + 1)) * (((1 - 2 * Real.sin φ ^ 2) *
          (1 - kb2 * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) -
          kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) +
          2 * mn * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)) /
          ((1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)) =
        (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (2 * A * ((A + 1) ^ 2 - B ^ 2) / (A - B + 1) *
          ((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) -
            kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) +
            2 * mn * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2))) /
          (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) * (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by
      rw [div_mul_div_comm, div_eq_div_iff
        (mul_ne_zero hd0 (mul_ne_zero (pow_ne_zero 2 h1nx) hsqr_ne)) hD_ne]
      calc 2 * A * P * _ * (P * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) *
            (1 - mn * Real.sin φ ^ 2) ^ 2 * sqr)
          = 2 * A * P ^ 2 * (A - B + 1) * ((A + 1) ^ 2 - B ^ 2) *
              ((1 - 2 * Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2) *
                (1 - mn * Real.sin φ ^ 2) -
                kb2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) +
                2 * mn * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kb2 * Real.sin φ ^ 2)) *
              ((1 - mn * Real.sin φ ^ 2) ^ 2 * sqr) := by ring
        _ = _ := by
            rw [hP2]
            dsimp only [mn]
            field_simp [hd0]
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  dsimp only [mn, kb2]
  rw [rsjKBetaSq_apply]
  field_simp [hd0, hden]
  ring

/-- Real-axis action integral in the positive-`A` central-diamond `NFP-c` regime
(`0 < A`, `|A| + |B| < 1`):
`∫ τ in 0..π, √(1 - (B + A cos τ)²) dτ =`
`  P E(k_β) - (A + B - 1) √(A - B + 1) / √(A + B + 1) K(k_β) -`
`    2 B (A + B - 1) / P Π(2 A / (A - B + 1), k_β)`,
with `P = √((A + 1)² - B²)` and `k_β = √(rsjKBetaSq A B) ∈ (0, 1)`. -/
theorem rsjNfpDiamondBetaReal_eq_legendre {A B : ℝ} (hAp : 0 < A) (hD : IsNoFoldDiamond A B) :
    let P := √((A + 1) ^ 2 - B ^ 2)
    let kb := √(rsjKBetaSq A B)
    let mn := 2 * A / (A - B + 1)
    ∫ τ in (0 : ℝ)..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
      P * TauCeti.Real.legendreEc kb -
        (A + B - 1) * √(A - B + 1) / √(A + B + 1) * TauCeti.Real.legendreK kb -
        2 * B * (A + B - 1) / P * TauCeti.Real.legendrePic kb mn := by
  intro P kb mn
  obtain ⟨_, _, h1AB, _, hd0, hsum⟩ := nfpDiamond_posA_ineqs hAp hD
  have hp := nfpDiamond_params_mem_Ioo hAp hD
  have hkb_pos : 0 < rsjKBetaSq A B := hp.2.1.1
  have hkb_lt : rsjKBetaSq A B < 1 := hp.2.1.2
  have hmn_lt : mn < 1 := hp.2.2.2.2
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKBetaSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkb_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - mn * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hmn_lt
  have hP2_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    exact mul_pos hd0 hsum
  have hP_pos : 0 < P := Real.sqrt_pos.mpr hP2_pos
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hP2_pos.le
  have hP_fact : P = √(A - B + 1) * √(A + B + 1) := by
    dsimp [P]
    rw [show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring, Real.sqrt_mul hd0.le]
  set c2 : ℝ := (1 - A - B) / (A - B + 1)
  have hc2_pos : 0 < c2 := div_pos h1AB hd0
  set c : ℝ := √c2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
  have hc_sq : c ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
  have hsub_eq : ∫ τ in (0 : ℝ)..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
      ∫ φ in (0 : ℝ)..π / 2,
        2 * (1 - A - B) * P / (A - B + 1) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
          (1 - mn * Real.sin φ ^ 2) ^ 2 := by
    let F : ℝ → ℝ := fun τ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    let J : ℝ → ℝ := fun φ ↦
      2 * (1 - A - B) * P / (A - B + 1) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
        (1 - mn * Real.sin φ ^ 2) ^ 2
    let ψ₁ : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (c * Real.tan φ)
    let ψ₂ : ℝ → ℝ := fun φ ↦ π - 2 * Real.arctan (c⁻¹ * (Real.cos φ / Real.sin φ))
    let ψ' : ℝ → ℝ := fun φ ↦ 2 * c / (1 - mn * Real.sin φ ^ 2)
    have hc_P : c * √((1 - A - B) * (A + B + 1)) = (1 - A - B) * P / (A - B + 1) := by
      have hp1 : 0 ≤ (1 - A - B) * (A + B + 1) := mul_nonneg h1AB.le hsum.le
      have hcP_pos : 0 ≤ (1 - A - B) * P / (A - B + 1) := by positivity
      apply sq_eq_sq₀ (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)) hcP_pos |>.mp
      rw [mul_pow, hc_sq, Real.sq_sqrt hp1, div_pow, mul_pow, hP2]
      dsimp only [c2]
      field_simp [hd0.ne']
      ring
    have hmatch : ∀ φ ∈ [[(0 : ℝ), π / 2]],
        ∀ (u : ℝ), (1 + u ^ 2) * Real.cos φ ^ 2 = 1 - mn * Real.sin φ ^ 2 →
          (1 - u ^ 2) * Real.cos φ ^ 2 = Real.cos φ ^ 2 - c2 * Real.sin φ ^ 2 →
          Real.cos φ ≠ 0 →
          ψ' φ * F (2 * Real.arctan u) = J φ := by
      intro φ _ u h1u h1mu hcos_ne
      have hcos_half : Real.cos (2 * Real.arctan u / 2) ≠ 0 := by
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan]; positivity
      have htan_eq : Real.tan (2 * Real.arctan u / 2) = u := by
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
      have hcos_eq : Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
        rw [cos_eq_weierstrass hcos_half, htan_eq]
      have h1u_eq : 1 + u ^ 2 = (1 - mn * Real.sin φ ^ 2) / Real.cos φ ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hcos_ne) h1u
      have h1mu_eq : 1 - u ^ 2 = (Real.cos φ ^ 2 - c2 * Real.sin φ ^ 2) / Real.cos φ ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hcos_ne) h1mu
      have hrad : 1 - (B + A * Real.cos (2 * Real.arctan u)) ^ 2 =
          ((1 - A - B) * (A + B + 1) *
            (1 - rsjKBetaSq A B * Real.sin φ ^ 2)) / (1 - mn * Real.sin φ ^ 2) ^ 2 := by
        have hns_ne : 1 - mn * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_ne
        have hB_eq : B + A * Real.cos (2 * Real.arctan u) =
            (B * (1 - mn * Real.sin φ ^ 2) + A * (1 - Real.sin φ ^ 2 - c2 * Real.sin φ ^ 2)) /
              (1 - mn * Real.sin φ ^ 2) := by
          rw [hcos_eq, h1mu_eq, h1u_eq, Real.cos_sq' φ, div_div_div_cancel_right₀ hc2_ne,
            eq_div_iff hns_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hns_ne]
        rw [hB_eq, div_pow, one_sub_div (pow_ne_zero 2 hns_ne)]
        congr 1
        dsimp only [c2, mn]
        rw [rsjKBetaSq_apply]
        field_simp [hd0.ne', hP2_pos.ne']
        ring
      have hF_eval : F (2 * Real.arctan u) =
          √((1 - A - B) * (A + B + 1)) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
            (1 - mn * Real.sin φ ^ 2) := by
        dsimp [F]
        rw [hrad, Real.sqrt_div (mul_nonneg (mul_nonneg h1AB.le hsum.le) (hks_pos φ).le),
          Real.sqrt_mul (mul_nonneg h1AB.le hsum.le), Real.sqrt_sq (hns_pos φ).le]
      rw [hF_eval]
      dsimp [ψ', J]
      calc 2 * c / (1 - mn * Real.sin φ ^ 2) *
            (√((1 - A - B) * (A + B + 1)) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
              (1 - mn * Real.sin φ ^ 2))
          = 2 * (c * √((1 - A - B) * (A + B + 1))) *
              √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) / (1 - mn * Real.sin φ ^ 2) ^ 2 := by
              field_simp [(hns_pos φ).ne']
        _ = 2 * ((1 - A - B) * P / (A - B + 1)) *
              √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) / (1 - mn * Real.sin φ ^ 2) ^ 2 := by
              rw [hc_P]
        _ = _ := by ring
    have hψ₁_deriv : ∀ φ ∈ [[(0 : ℝ), π / 4]], HasDerivAt ψ₁ (ψ' φ) φ := by
      intro φ hφ
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hφ
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
      have hd_tan : HasDerivAt (fun x ↦ c * Real.tan x) (c / Real.cos φ ^ 2) φ :=
        ((Real.hasDerivAt_tan hcos_pos.ne').const_mul c).congr_deriv (by rw [mul_one_div])
      refine ((hd_tan.arctan).const_mul 2).congr_deriv ?_
      have hden : 1 + (c * Real.tan φ) ^ 2 = (1 - mn * Real.sin φ ^ 2) / Real.cos φ ^ 2 := by
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, hc_sq]
        dsimp only [c2, mn]
        rw [Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        field_simp [hc2_ne, hd0.ne']
        ring
      dsimp only [ψ']
      rw [hden]
      field_simp [hcos_pos.ne', (hns_pos φ).ne']
    have hψ₂_deriv : ∀ φ ∈ [[π / 4, π / 2]], HasDerivAt ψ₂ (ψ' φ) φ := by
      intro φ hφ
      rw [uIcc_of_le (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)] at hφ
      have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
          (by linarith [Real.pi_pos, hφ.2])
      have hd_cot : HasDerivAt (fun x ↦ c⁻¹ * (Real.cos x / Real.sin x))
          (-(c⁻¹ / Real.sin φ ^ 2)) φ := by
        have hq := (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin_pos.ne'
        have hq' : HasDerivAt (fun x ↦ Real.cos x / Real.sin x) (-(1 / Real.sin φ ^ 2)) φ := by
          refine hq.congr_deriv ?_
          have h1 := Real.sin_sq_add_cos_sq φ
          field_simp [hsin_pos.ne']
          linarith
        exact (hq'.const_mul c⁻¹).congr_deriv (by ring)
      refine (((hd_cot.arctan).const_mul 2).const_sub π).congr_deriv ?_
      have hden : 1 + (c⁻¹ * (Real.cos φ / Real.sin φ)) ^ 2 =
          (1 - mn * Real.sin φ ^ 2) / (c2 * Real.sin φ ^ 2) := by
        rw [mul_pow, inv_pow, div_pow, hc_sq, Real.cos_sq' φ]
        dsimp only [c2, mn]
        field_simp [hsin_pos.ne', h1AB.ne', hd0.ne']
        ring
      dsimp only [ψ']
      rw [hden]
      have hc2_eq : c ^ 2 = c2 := hc_sq
      field_simp [hsin_pos.ne', hc_pos.ne', (hns_pos φ).ne', hc2_pos.ne']
      rw [← hc2_eq]
    have hψ'_cont : Continuous ψ' :=
      continuous_const.div (by fun_prop) fun φ ↦ (hns_pos φ).ne'
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    have hJ_cont : Continuous J := by
      dsimp only [J]
      refine (continuous_const.mul (Continuous.sqrt (by fun_prop))).div
        (by fun_prop) fun φ ↦ pow_ne_zero 2 (hns_pos φ).ne'
    have hsub1 := intervalIntegral.integral_deriv_smul_comp' hψ₁_deriv hψ'_cont.continuousOn
      hF_cont.continuousOn
    have hsub2 := intervalIntegral.integral_deriv_smul_comp' hψ₂_deriv hψ'_cont.continuousOn
      hF_cont.continuousOn
    have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁]
    have hψ₁m : ψ₁ (π / 4) = 2 * Real.arctan c := by simp [ψ₁, Real.tan_pi_div_four]
    have hψ₂m : ψ₂ (π / 4) = 2 * Real.arctan c := by
      dsimp only [ψ₂]
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), mul_one,
        Real.arctan_inv_of_pos hc_pos]
      ring
    have hψ₂pi : ψ₂ (π / 2) = π := by simp [ψ₂]
    rw [hψ₁0, hψ₁m] at hsub1
    rw [hψ₂m, hψ₂pi] at hsub2
    have heq1 : ∫ φ in (0 : ℝ)..π / 4, ψ' φ • F (ψ₁ φ) = ∫ φ in (0 : ℝ)..π / 4, J φ := by
      refine intervalIntegral.integral_congr_uIoo fun φ hφ ↦ ?_
      rw [uIoo_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hφ
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
      have h1u : (1 + (c * Real.tan φ) ^ 2) * Real.cos φ ^ 2 = 1 - mn * Real.sin φ ^ 2 := by
        rw [mul_pow, hc_sq, Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        dsimp only [c2, mn]
        field_simp [hc2_ne, hd0.ne']
        ring
      have h1mu : (1 - (c * Real.tan φ) ^ 2) * Real.cos φ ^ 2 =
          Real.cos φ ^ 2 - c2 * Real.sin φ ^ 2 := by
        rw [mul_pow, hc_sq, Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos_pos.ne']
      exact hmatch φ (uIcc_of_le Real.pi_div_two_pos.le |>.symm ▸
          ⟨hφ.1.le, by linarith [Real.pi_pos, hφ.2]⟩)
        (c * Real.tan φ) h1u h1mu hcos_pos.ne'
    have heq2 : ∫ φ in π / 4..π / 2, ψ' φ • F (ψ₂ φ) = ∫ φ in π / 4..π / 2, J φ := by
      refine intervalIntegral.integral_congr_uIoo fun φ hφ ↦ ?_
      rw [uIoo_of_le (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)] at hφ
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
      have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
          (by linarith [Real.pi_pos, hφ.2])
      let u2 : ℝ := c * (Real.sin φ / Real.cos φ)
      have hu2_pos : 0 < u2 := mul_pos hc_pos (div_pos hsin_pos hcos_pos)
      have hψ₂_eq : ψ₂ φ = 2 * Real.arctan u2 := by
        have hinv : c⁻¹ * (Real.cos φ / Real.sin φ) = u2⁻¹ := by
          dsimp only [u2]; field_simp [hc_pos.ne', hcos_pos.ne', hsin_pos.ne']
        dsimp only [ψ₂]
        rw [hinv, Real.arctan_inv_of_pos hu2_pos]
        ring
      have h1u : (1 + u2 ^ 2) * Real.cos φ ^ 2 = 1 - mn * Real.sin φ ^ 2 := by
        dsimp only [u2]
        rw [mul_pow, div_pow, hc_sq, Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        dsimp only [c2, mn]
        field_simp [hc2_ne, hd0.ne']
        ring
      have h1mu : (1 - u2 ^ 2) * Real.cos φ ^ 2 = Real.cos φ ^ 2 - c2 * Real.sin φ ^ 2 := by
        dsimp only [u2]
        rw [mul_pow, div_pow, hc_sq]
        field_simp [hcos_pos.ne']
      change ψ' φ * F (ψ₂ φ) = J φ
      rw [hψ₂_eq]
      exact hmatch φ (uIcc_of_le Real.pi_div_two_pos.le |>.symm ▸
          ⟨by linarith [Real.pi_pos, hφ.1], hφ.2.le⟩)
        u2 h1u h1mu hcos_pos.ne'
    have hsplit_F := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (μ := volume) 0 (2 * Real.arctan c))
      (hF_cont.intervalIntegrable (μ := volume) (2 * Real.arctan c) π)
    have hsplit_J := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hJ_cont.intervalIntegrable (μ := volume) 0 (π / 4))
      (hJ_cont.intervalIntegrable (μ := volume) (π / 4) (π / 2))
    change ∫ τ in (0 : ℝ)..π, F τ = ∫ φ in (0 : ℝ)..π / 2, J φ
    rw [← hsplit_F, ← hsub1, ← hsub2]
    dsimp only [Function.comp_def]
    rw [heq1, heq2, hsplit_J]
  set gE : ℝ → ℝ := fun φ ↦ (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - mn * Real.sin φ ^ 2)⁻¹ * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hmn_lt hkb_lt
  let H' : ℝ → ℝ := fun φ ↦
    (2 * A * P / (A - B + 1)) * (((1 - 2 * Real.sin φ ^ 2) *
      (1 - rsjKBetaSq A B * Real.sin φ ^ 2) * (1 - mn * Real.sin φ ^ 2) -
      rsjKBetaSq A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mn * Real.sin φ ^ 2) +
      2 * mn * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - rsjKBetaSq A B * Real.sin φ ^ 2)) /
      ((1 - mn * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - mn * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero (2 * A * P / (A - B + 1)) mn (rsjKBetaSq A B) hns_pos hks_pos
  have hid : (fun φ ↦ 2 * (1 - A - B) * P / (A - B + 1) *
      √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) / (1 - mn * Real.sin φ ^ 2) ^ 2) =
      fun φ ↦ (P * gE φ - (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) * gK φ -
        2 * B * (A + B - 1) / P * gPi φ) - H' φ := by
    ext φ
    have hident := nfp_diamond_beta_real_ftc_identity A B φ hd0.ne' hP2_pos.ne'
      (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹ =
        (1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) := Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKBetaSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have h1_eq : P * (1 - rsjKBetaSq A B * Real.sin φ ^ 2) /
        √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        P * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) /
        √(1 - rsjKBetaSq A B * Real.sin φ ^ 2) =
        (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) *
          (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 2 * B * (A + B - 1) / P /
        ((1 - mn * Real.sin φ ^ 2) * √(1 - rsjKBetaSq A B * Real.sin φ ^ 2)) =
        2 * B * (A + B - 1) / P *
          ((1 - mn * Real.sin φ ^ 2)⁻¹ * (√(1 - rsjKBetaSq A B * Real.sin φ ^ 2))⁻¹) := by
      have h1 := (hns_pos φ).ne'
      have h2 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      field_simp [hP_pos.ne', h1, h2]
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ P * gE φ) volume 0 (π / 2) :=
    (hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi2 : IntervalIntegrable
      (fun φ ↦ (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 2 * B * (A + B - 1) / P * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [hsub_eq, hid, intervalIntegral.integral_sub ((hi1.sub hi2).sub hi3) hH_int, hH0, sub_zero,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kb := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hkb_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kb := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hkb_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic kb mn := by
    rw [← Real.ellipticPiParam_eq_legendrePic hkb_pos.le, Real.ellipticPiParam_def]
  have hK_coeff : (A + B - 1) * (A - B + 1) * P / ((A + 1) ^ 2 - B ^ 2) =
      (A + B - 1) * √(A - B + 1) / √(A + B + 1) := by
    rw [hP_fact, show (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) by ring]
    have h1 : √(A - B + 1) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
    have h2 : √(A + B + 1) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
    have hs1 : √(A + B + 1) ^ 2 = A + B + 1 := Real.sq_sqrt hsum.le
    field_simp [h1, h2, hd0.ne', hsum.ne']
    rw [hs1]
  rw [hE, hK, hPi, hK_coeff]

end Papers.arxiv_2608_00579

end
