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
public import Papers.arxiv_2608_00579.EllipticWeierstrass
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Elliptic Moduli, S/T-Dualities, Dehn Twists, and Cycle Action Definitions

This module defines the elliptic moduli, third-kind characteristics, and $\alpha$/$\beta$-cycle
action integrals for the RSJ model, and establishes S-duality, T-duality, and Dehn-twist
transformations from Appendix D of `main.tex`
(`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjKAlphaSq`, `Papers.arxiv_2608_00579.rsjKBetaSq`,
  `Papers.arxiv_2608_00579.rsjNAlpha`, `Papers.arxiv_2608_00579.rsjNBeta`,
  `Papers.arxiv_2608_00579.rsjKTildeSq`: elliptic moduli and third-kind characteristics.
* `Papers.arxiv_2608_00579.rsjKAlphaSq_add_rsjKBetaSq`,
  `Papers.arxiv_2608_00579.rsjKAlphaSq_eq_uZeroSq_div_uInfSq`,
  `Papers.arxiv_2608_00579.rsjKAlphaSq_tDuality_eq`: S-duality (`k_α² + k_β² = 1`) and
  T-duality parameter matching (`-k_α² / (1 - k_α²) = (k')²`).
* `Papers.arxiv_2608_00579.rsj2FP_params_mem_Ioo`,
  `Papers.arxiv_2608_00579.rsjSFP_params_bounds`: regime parameter range bounds.
* `Papers.arxiv_2608_00579.ellipticKParam_tDuality`,
  `Papers.arxiv_2608_00579.ellipticEParam_tDuality`,
  `Papers.arxiv_2608_00579.rsjDehnTwist_ellipticK`,
  `Papers.arxiv_2608_00579.rsjDehnTwist_ellipticE`,
  `Papers.arxiv_2608_00579.rsjDehnTwist_ellipticPi`: T-duality and Dehn-twist continuation
  identities specialized onto `TauCeti.Real.ellipticKParam`, `ellipticEParam`, `legendreK`,
  `legendreEc`, `legendrePic`, and `Real.ellipticPiParam`.
* `Papers.arxiv_2608_00579.rsjHalfAlphaIntegral`,
  `Papers.arxiv_2608_00579.rsjAlphaIntegral`, `Papers.arxiv_2608_00579.rsjBetaIntegral`,
  `Papers.arxiv_2608_00579.rsjSfpBetaImagPart`: $\alpha$-cycle, $\beta$-cycle, and
  complex-turning-point imaginary $\beta$-branch action integrals.
* `Papers.arxiv_2608_00579.sfp_posA_posB_ineqs`,
  `Papers.arxiv_2608_00579.rsjFoldMinus_tan_half_eq`,
  `Papers.arxiv_2608_00579.rsjFoldPlus_tan_half_eq`,
  `Papers.arxiv_2608_00579.rsjTrigQuotIntegral_eq_zero`,
  `Papers.arxiv_2608_00579.rsjTrigSubQuotIntegral_eq_zero`: shared turning-point and
  complete trigonometric total-derivative reduction lemmas.

## Source correspondence

* `main.tex` (Appendix D `\label{app:ell-integrals}`, lines 918–996 and 1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Elliptic moduli, S-duality, and T-duality parameters (`main.tex:921–954, 983, 1013`) -/

/-- Squared elliptic modulus `k_α² = ((A - 1)² - B²) / ((A + 1)² - B²)` (`eq:k-alpha`). -/
def rsjKAlphaSq (A B : ℝ) : ℝ := ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2)

/-- Unfolding definition of `rsjKAlphaSq`. -/
theorem rsjKAlphaSq_def :
    rsjKAlphaSq = fun A B ↦ ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2) := by
  unfold rsjKAlphaSq; rfl

/-- Pointwise evaluation of `rsjKAlphaSq`. -/
@[simp] theorem rsjKAlphaSq_apply (A B : ℝ) :
    rsjKAlphaSq A B = ((A - 1) ^ 2 - B ^ 2) / ((A + 1) ^ 2 - B ^ 2) := by
  unfold rsjKAlphaSq; rfl

/-- Squared elliptic modulus `k_β² = 4 A / ((A + 1)² - B²)` (`eq:k-beta`). -/
def rsjKBetaSq (A B : ℝ) : ℝ := 4 * A / ((A + 1) ^ 2 - B ^ 2)

/-- Unfolding definition of `rsjKBetaSq`. -/
theorem rsjKBetaSq_def :
    rsjKBetaSq = fun A B ↦ 4 * A / ((A + 1) ^ 2 - B ^ 2) := by
  unfold rsjKBetaSq; rfl

/-- Pointwise evaluation of `rsjKBetaSq`. -/
@[simp] theorem rsjKBetaSq_apply (A B : ℝ) :
    rsjKBetaSq A B = 4 * A / ((A + 1) ^ 2 - B ^ 2) := by
  unfold rsjKBetaSq; rfl

/-- Third-kind parameter `n_α = (A + B - 1) / (A - B + 1) = u₀²` (`eq:k-alpha`). -/
def rsjNAlpha (A B : ℝ) : ℝ := (A + B - 1) / (A - B + 1)

/-- Unfolding definition of `rsjNAlpha`. -/
theorem rsjNAlpha_def :
    rsjNAlpha = fun A B ↦ (A + B - 1) / (A - B + 1) := by
  unfold rsjNAlpha; rfl

/-- Pointwise evaluation of `rsjNAlpha`. -/
@[simp] theorem rsjNAlpha_apply (A B : ℝ) :
    rsjNAlpha A B = (A + B - 1) / (A - B + 1) := by
  unfold rsjNAlpha; rfl

/-- Third-kind characteristic `n_β = 2 / (A - B + 1)` (`eq:k-beta`). -/
def rsjNBeta (A B : ℝ) : ℝ := 2 / (A - B + 1)

/-- Unfolding definition of `rsjNBeta`. -/
theorem rsjNBeta_def :
    rsjNBeta = fun A B ↦ 2 / (A - B + 1) := by
  unfold rsjNBeta; rfl

/-- Pointwise evaluation of `rsjNBeta`. -/
@[simp] theorem rsjNBeta_apply (A B : ℝ) :
    rsjNBeta A B = 2 / (A - B + 1) := by
  unfold rsjNBeta; rfl

/-- T-dual SFP squared modulus `(k')² = (B² - (A - 1)²) / (4 A)` (`main.tex:952`). -/
def rsjKTildeSq (A B : ℝ) : ℝ := (B ^ 2 - (A - 1) ^ 2) / (4 * A)

/-- Unfolding definition of `rsjKTildeSq`. -/
theorem rsjKTildeSq_def :
    rsjKTildeSq = fun A B ↦ (B ^ 2 - (A - 1) ^ 2) / (4 * A) := by
  unfold rsjKTildeSq; rfl

/-- Pointwise evaluation of `rsjKTildeSq`. -/
@[simp] theorem rsjKTildeSq_apply (A B : ℝ) :
    rsjKTildeSq A B = (B ^ 2 - (A - 1) ^ 2) / (4 * A) := by
  unfold rsjKTildeSq; rfl

/-- **S-duality** (`main.tex:922, 1015`): `k_α² + k_β² = 1` away from `(A + 1)² = B²`. -/
theorem rsjKAlphaSq_add_rsjKBetaSq {A B : ℝ} (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0) :
    rsjKAlphaSq A B + rsjKBetaSq A B = 1 := by
  rw [rsjKAlphaSq_apply, rsjKBetaSq_apply]
  field_simp [hden]
  ring

/-- Identification `k_α² = u₀² / u_∞²` (`main.tex:948`). -/
theorem rsjKAlphaSq_eq_uZeroSq_div_uInfSq {A B : ℝ}
    (hd0 : A - B + 1 ≠ 0) (hd1 : A - B - 1 ≠ 0)
    (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0) :
    rsjKAlphaSq A B = rsjUZeroSq A B / rsjUInfSq A B := by
  rw [rsjKAlphaSq_apply, rsjUZeroSq_apply, rsjUInfSq_apply]
  have hfact : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
  have hn1 : A + B + 1 ≠ 0 := right_ne_zero_of_mul (hfact ▸ hden)
  rw [div_div_eq_mul_div, div_eq_div_iff hden hn1]
  have h1 : (A - B + 1) * (A - B - 1) ≠ 0 := mul_ne_zero hd0 hd1
  calc ((A - 1) ^ 2 - B ^ 2) * (A + B + 1)
      = (A + B - 1) * (A - B - 1) * ((A - B + 1) * (A + B + 1)) / (A - B + 1) := by
        field_simp [hd0]; ring
    _ = (A + B - 1) / (A - B + 1) * (A - B - 1) * ((A + 1) ^ 2 - B ^ 2) := by
        rw [← hfact]; ring

/-- **T-duality modulus match** (`main.tex:923, 935, 952`): `-k_α² / (1 - k_α²) = (k')²`. -/
theorem rsjKAlphaSq_tDuality_eq {A B : ℝ} (hA : A ≠ 0) (hden : (A + 1) ^ 2 - B ^ 2 ≠ 0) :
    -rsjKAlphaSq A B / (1 - rsjKAlphaSq A B) = rsjKTildeSq A B := by
  rw [rsjKAlphaSq_apply, rsjKTildeSq_apply]
  have hnum : (A + 1) ^ 2 - B ^ 2 - ((A - 1) ^ 2 - B ^ 2) = 4 * A := by ring
  rw [one_sub_div hden, hnum]
  field_simp [hden, hA]
  ring

/-- Parameter ranges in the positive-`A` 2FP regime (`1 + |B| < A`):
`k_α² ∈ (0, 1)`, `k_β² ∈ (0, 1)`, `-n_α < 0 < 1`, and `n_β ∈ (0, 1)`. -/
theorem rsj2FP_params_mem_Ioo {A B : ℝ} (hA : 1 + |B| < A) :
    rsjKAlphaSq A B ∈ Ioo 0 1 ∧ rsjKBetaSq A B ∈ Ioo 0 1 ∧
      -rsjNAlpha A B < 0 ∧ rsjNBeta A B ∈ Ioo 0 1 := by
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hn1 : 0 < (A - 1) ^ 2 - B ^ 2 := by
    have : |B| < A - 1 := by linarith
    nlinarith [sq_abs B, abs_nonneg B]
  have hd : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have : |B| < A + 1 := by linarith
    nlinarith [sq_abs B, abs_nonneg B]
  have hS : rsjKAlphaSq A B + rsjKBetaSq A B = 1 := rsjKAlphaSq_add_rsjKBetaSq hd.ne'
  have hka_pos : 0 < rsjKAlphaSq A B := by rw [rsjKAlphaSq_apply]; exact div_pos hn1 hd
  have hkb_pos : 0 < rsjKBetaSq A B := by rw [rsjKBetaSq_apply]; exact div_pos (by positivity) hd
  refine ⟨⟨hka_pos, by linarith⟩, ⟨hkb_pos, by linarith⟩, ?_, ?_⟩
  · rw [rsjNAlpha_apply]
    have hp1 : 0 < A + B - 1 := by linarith
    have hp2 : 0 < A - B + 1 := by linarith
    exact neg_lt_zero.mpr (div_pos hp1 hp2)
  · rw [rsjNBeta_apply]
    have hp2 : 2 < A - B + 1 := by linarith
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr hp2⟩

/-- Parameter ranges in the positive-`A` SFP regime (`0 < A`, `|1 - |B|| < A < 1 + |B|`):
`k_α² < 0`, `(k')² ∈ (0, 1)`, and `1 < k_β²`. -/
theorem rsjSFP_params_bounds {A B : ℝ} (hA0 : 0 < A) (hS : IsSingleFoldRegime A B) :
    rsjKAlphaSq A B < 0 ∧ rsjKTildeSq A B ∈ Ioo 0 1 ∧ 1 < rsjKBetaSq A B := by
  rw [isSingleFoldRegime_iff] at hS
  have h1 : A - 1 < |B| ∧ |B| < A + 1 := by
    rcases hS with ⟨hBp, hm, hp⟩ | ⟨hBn, hp, hm⟩
    · rw [abs_of_pos hBp]; rw [abs_of_pos hA0] at hm hp
      have hlo := (abs_lt.mp hm).1
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hBn]; rw [abs_of_pos hA0] at hp hm
      have hlo := (abs_lt.mp hp).1
      exact ⟨by linarith, by linarith⟩
  have h2 : 1 - A < |B| := by
    rcases hS with ⟨hBp, hm, _⟩ | ⟨hBn, hp, _⟩
    · rw [abs_of_pos hBp]; rw [abs_of_pos hA0] at hm
      have hhi := (abs_lt.mp hm).2
      linarith
    · rw [abs_of_neg hBn]; rw [abs_of_pos hA0] at hp
      have hhi := (abs_lt.mp hp).2
      linarith
  have hnum : 0 < B ^ 2 - (A - 1) ^ 2 := by
    have hlt : |A - 1| < |B| := abs_lt.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (A - 1), sq_abs B, abs_nonneg (A - 1), abs_nonneg B]
  have hden : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have hlt : |B| < A + 1 := h1.2
    nlinarith [sq_abs B, abs_nonneg B]
  have hka : rsjKAlphaSq A B < 0 := by
    rw [rsjKAlphaSq_apply, div_neg_iff]
    right; exact ⟨by linarith, hden⟩
  have hkt0 : 0 < rsjKTildeSq A B := by
    rw [rsjKTildeSq_apply]
    exact div_pos hnum (by positivity)
  have hkt1 : rsjKTildeSq A B < 1 := by
    rw [rsjKTildeSq_apply, div_lt_one (by positivity)]
    linarith [hden]
  have hkb1 : 1 < rsjKBetaSq A B := by
    rw [rsjKBetaSq_apply, one_lt_div hden]
    linarith [hnum]
  exact ⟨hka, ⟨hkt0, hkt1⟩, hkb1⟩

/-! ### 2. T-duality and Dehn twist identities (`main.tex:928–945`) -/

/-- **T-duality for `ellipticKParam`** (`main.tex:930`): for all `s < 1`,
`ellipticKParam s = ellipticKParam (-s / (1 - s)) / √(1 - s)`. -/
theorem ellipticKParam_tDuality {s : ℝ} (hs : s < 1) :
    TauCeti.Real.ellipticKParam s =
      TauCeti.Real.ellipticKParam (-s / (1 - s)) / √(1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hrt_pos : 0 < √(1 - s) := Real.sqrt_pos.mpr h1s
  rcases le_or_gt s 0 with hs0 | hs0
  · have hns : 0 ≤ -s / (1 - s) := div_nonneg (neg_nonneg.mpr hs0) h1s.le
    rw [TauCeti.Real.ellipticKParam_of_nonpos hs0, TauCeti.Real.ellipticKParam_eq_legendreK hns,
      Real.sqrt_div (neg_nonneg.mpr hs0)]
  · set t : ℝ := -s / (1 - s)
    have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_lt_zero.mpr hs0).le h1s.le
    have h1t : 1 - t = (1 - s)⁻¹ := by dsimp [t]; field_simp [h1s.ne']; ring
    have hK_eq : TauCeti.Real.ellipticKParam t =
        TauCeti.Real.legendreK (√(-t) * √(1 - s)) * √(1 - s) := by
      rw [TauCeti.Real.ellipticKParam_of_nonpos ht0, h1t, Real.sqrt_inv, div_inv_eq_mul,
        div_eq_mul_inv, inv_inv]
    rw [hK_eq, mul_div_cancel_right₀ _ hrt_pos.ne']
    have hsqt : (√(-t) * √(1 - s)) ^ 2 = s := by
      rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr ht0), Real.sq_sqrt h1s.le]
      dsimp [t]; field_simp [h1s.ne']
    have hnn : 0 ≤ √(-t) * √(1 - s) := by positivity
    rw [← Real.sqrt_sq hnn, hsqt, TauCeti.Real.ellipticKParam_eq_legendreK hs0.le]

/-- **T-duality for `ellipticEParam`** (`main.tex:930`): for all `s < 1`,
`ellipticEParam s = √(1 - s) * ellipticEParam (-s / (1 - s))`. -/
theorem ellipticEParam_tDuality {s : ℝ} (hs : s < 1) :
    TauCeti.Real.ellipticEParam s =
      √(1 - s) * TauCeti.Real.ellipticEParam (-s / (1 - s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hrt_pos : 0 < √(1 - s) := Real.sqrt_pos.mpr h1s
  rcases le_or_gt s 0 with hs0 | hs0
  · have hns : 0 ≤ -s / (1 - s) := div_nonneg (neg_nonneg.mpr hs0) h1s.le
    rw [TauCeti.Real.ellipticEParam_of_nonpos hs0, TauCeti.Real.ellipticEParam_eq_legendreEc hns,
      Real.sqrt_div (neg_nonneg.mpr hs0)]
  · set t : ℝ := -s / (1 - s)
    have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_lt_zero.mpr hs0).le h1s.le
    have h1t : 1 - t = (1 - s)⁻¹ := by dsimp [t]; field_simp [h1s.ne']; ring
    have hE_eq : TauCeti.Real.ellipticEParam t =
        (√(1 - s))⁻¹ * TauCeti.Real.legendreEc (√(-t) * √(1 - s)) := by
      rw [TauCeti.Real.ellipticEParam_of_nonpos ht0, h1t, Real.sqrt_inv, div_eq_mul_inv, inv_inv]
    rw [hE_eq, ← mul_assoc, mul_inv_cancel₀ hrt_pos.ne', one_mul]
    have hsqt : (√(-t) * √(1 - s)) ^ 2 = s := by
      rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr ht0), Real.sq_sqrt h1s.le]
      dsimp [t]; field_simp [h1s.ne']
    have hnn : 0 ≤ √(-t) * √(1 - s) := by positivity
    rw [← Real.sqrt_sq hnn, hsqt, TauCeti.Real.ellipticEParam_eq_legendreEc hs0.le]

/-- **Dehn twist for `K(k)`** (`main.tex:942`), specialized from
`Real.integral_cpow_neg_half_reciprocal` (`k > 1`, `κ = 1/k`). -/
theorem rsjDehnTwist_ellipticK {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2, ((1 - k ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
      ((TauCeti.Real.legendreK k⁻¹ / k : ℝ) : ℂ) -
        Complex.I * ((TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k : ℝ) : ℂ) :=
  Real.integral_cpow_neg_half_reciprocal hk

/-- **Dehn twist for `E(k)`** (`main.tex:938–940`), specialized from
`Real.integral_cpow_half_reciprocal` (`k > 1`, `κ = 1/k`). -/
theorem rsjDehnTwist_ellipticE {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2, ((1 - k ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((k * TauCeti.Real.legendreEc k⁻¹ -
          (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹ : ℝ) : ℂ) +
        Complex.I *
          ((k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
            TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2) : ℝ) : ℂ) :=
  Real.integral_cpow_half_reciprocal hk

/-- **Dehn twist for `Π(n, k)`** (`main.tex:943–944`), specialized from
`Real.integral_ellipticPi_cpow_reciprocal` (`n < 1 < k`, `κ = 1/k`, with `(k')² = 1/(1 - κ²)`).
Note `k^2 / (k^2 - 1) = (1 - κ²)^(-1)` so `-n (k^2 - 1) / ((1 - n) k^2) = -n / ((1 - n) (k')²)`.
-/
theorem rsjDehnTwist_ellipticPi {n k : ℝ} (hn : n < 1) (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2,
        ((1 - n * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
          ((1 - k ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
      ((TauCeti.Real.legendrePic k⁻¹ (n / k ^ 2) / k : ℝ) : ℂ) -
        Complex.I *
          ((TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2)
            (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) / (k * (1 - n)) : ℝ) : ℂ) :=
  Real.integral_ellipticPi_cpow_reciprocal hn hk

/-! ### 3. Cycle action integrals and shared reduction helpers (`main.tex:962–1050`) -/

/-- Half of the $\alpha$-cycle action integral (`main.tex:966`):
`I = ∫₀^{τ₋} √((B + A cos τ)² - 1) dτ`. -/
def rsjHalfAlphaIntegral (A B : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)

/-- Unfolding definition of `rsjHalfAlphaIntegral`. -/
theorem rsjHalfAlphaIntegral_def (A B : ℝ) :
    rsjHalfAlphaIntegral A B =
      ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
  unfold rsjHalfAlphaIntegral; rfl

/-- Full $\alpha$-cycle action integral `I_α = 2 I` (`main.tex:962, 964`). -/
def rsjAlphaIntegral (A B : ℝ) : ℝ := 2 * rsjHalfAlphaIntegral A B

/-- Unfolding definition of `rsjAlphaIntegral`. -/
theorem rsjAlphaIntegral_def (A B : ℝ) :
    rsjAlphaIntegral A B = 2 * rsjHalfAlphaIntegral A B := by
  unfold rsjAlphaIntegral; rfl

/-- Symmetric form `I_α = ∫_{-τ₋}^{τ₋} √((B + A cos τ)² - 1) dτ` (`main.tex:962`). -/
theorem rsjAlphaIntegral_eq_symmetric (A B : ℝ) :
    rsjAlphaIntegral A B =
      ∫ τ in (-rsjFoldMinus A B)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
  have hcont : Continuous fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by fun_prop
  have heven : ∀ τ : ℝ, Real.sqrt ((B + A * Real.cos (-τ)) ^ 2 - 1) =
      Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := fun τ ↦ by rw [Real.cos_neg]
  have hsub : ∫ τ in (-rsjFoldMinus A B)..0, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
      ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1))
      (a := -rsjFoldMinus A B) (b := 0)
    rw [neg_neg, neg_zero] at hcomp
    calc ∫ τ in (-rsjFoldMinus A B)..0, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)
        = ∫ τ in (-rsjFoldMinus A B)..0, Real.sqrt ((B + A * Real.cos (-τ)) ^ 2 - 1) :=
          integral_congr fun τ _ ↦ (heven τ).symm
      _ = ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := hcomp
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable (-rsjFoldMinus A B) 0)
    (hcont.intervalIntegrable 0 (rsjFoldMinus A B)), hsub, rsjAlphaIntegral_def,
    rsjHalfAlphaIntegral_def]
  ring

/-- The $\beta$-cycle action integral in the 2FP regime (`main.tex:994`):
`I_β = ∫_{τ₋}^{τ₊} √(1 - (B + A cos τ)²) dτ`. -/
def rsjBetaIntegral (A B : ℝ) : ℝ :=
  ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)

/-- Unfolding definition of `rsjBetaIntegral`. -/
theorem rsjBetaIntegral_def (A B : ℝ) :
    rsjBetaIntegral A B =
      ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) := by
  unfold rsjBetaIntegral; rfl

/-- Imaginary-axis $\beta$-cycle contribution in the `B > 0` SFP regime along `[π, π - i y₊]`
with `y₊ = arcosh((1 + B) / A)` (`main.tex:1050`):
`Im I_β = -∫₀^{arcosh((1 + B) / A)} √(1 - (B - A cosh y)²) dy`. -/
def rsjSfpBetaImagPart (A B : ℝ) : ℝ :=
  -∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / A), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)

/-- Unfolding definition of `rsjSfpBetaImagPart`. -/
theorem rsjSfpBetaImagPart_def (A B : ℝ) :
    rsjSfpBetaImagPart A B =
      -∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / A), Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) := by
  unfold rsjSfpBetaImagPart; rfl

/-- Parameter inequalities for the `A > 0, B > 0` single-fold regime. -/
theorem sfp_posA_posB_ineqs {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hS : IsSingleFoldRegime A B) :
    |1 - B| < A ∧ A < 1 + B ∧ 0 < A + B - 1 ∧ 0 < A - B + 1 ∧ 0 < 1 + B - A := by
  rw [isSingleFoldRegime_iff] at hS
  have habs : |1 - B| < A ∧ A < 1 + B := by
    rcases hS with ⟨_, h1, h2⟩ | ⟨_, _, _⟩
    · rw [abs_of_pos hA] at h1 h2; exact ⟨h1, h2⟩
    · exact False.elim (by linarith)
  have h1 : -(A : ℝ) < 1 - B ∧ 1 - B < A := abs_lt.mp habs.1
  exact ⟨habs.1, habs.2, by linarith, by linarith, by linarith⟩

/-- Half-angle tangent at the first turning point `τ₋`: `tan(τ₋ / 2) = √n_α`. -/
theorem rsjFoldMinus_tan_half_eq {A B : ℝ} (hAp : 0 < A) (hm_abs : |(1 - B) / A| < 1) :
    Real.tan (rsjFoldMinus A B / 2) = √(rsjNAlpha A B) := by
  have hm_lt := abs_lt.mp hm_abs
  have h0m : 0 < rsjFoldMinus A B := by rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
  have hmπ : rsjFoldMinus A B < π := by rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
  have htan_pos : 0 < Real.tan (rsjFoldMinus A B / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcosm : Real.cos (rsjFoldMinus A B) = (1 - B) / A := by
    rw [rsjFoldMinus_def]
    exact Real.cos_arccos hm_lt.1.le hm_lt.2.le
  have hcos_half_ne : Real.cos (rsjFoldMinus A B / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_eq := cos_eq_weierstrass hcos_half_ne
  rw [hcosm] at hcos_eq
  have hden : 0 < 1 + Real.tan (rsjFoldMinus A B / 2) ^ 2 := by positivity
  have hsq : Real.tan (rsjFoldMinus A B / 2) ^ 2 = rsjNAlpha A B := by
    rw [rsjNAlpha_apply]
    have h1 : 1 - (1 - B) / A = 2 * Real.tan (rsjFoldMinus A B / 2) ^ 2 /
        (1 + Real.tan (rsjFoldMinus A B / 2) ^ 2) := by
      rw [hcos_eq]; field_simp [hden.ne']; ring
    have h2 : 1 + (1 - B) / A = 2 / (1 + Real.tan (rsjFoldMinus A B / 2) ^ 2) := by
      rw [hcos_eq]; field_simp [hden.ne']; ring
    have hd_eq : A - B + 1 = A * (1 + (1 - B) / A) := by field_simp [hAp.ne']; ring
    have hn_eq : A + B - 1 = A * (1 - (1 - B) / A) := by field_simp [hAp.ne']; ring
    rw [hn_eq, hd_eq, h1, h2]
    field_simp [hAp.ne', hden.ne']
  rw [← Real.sqrt_sq htan_pos.le, hsq]

/-- Half-angle tangent at the second turning point `τ₊`: `tan(τ₊ / 2) = √(u_∞²)`. -/
theorem rsjFoldPlus_tan_half_eq {A B : ℝ} (hA : 1 + |B| < A) :
    Real.tan (rsjFoldPlus A B / 2) = √(rsjUInfSq A B) := by
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hp_abs : |(-1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    have : |-1 - B| ≤ 1 + |B| := by
      rw [show (-1 - B : ℝ) = -(1 + B) by ring, abs_neg]
      simpa using abs_add_le (1 : ℝ) B
    exact this.trans_lt hA
  have hp_lt := abs_lt.mp hp_abs
  have h0p : 0 < rsjFoldPlus A B := by rw [rsjFoldPlus_def]; exact Real.arccos_pos.mpr hp_lt.2
  have hpπ : rsjFoldPlus A B < π := by rw [rsjFoldPlus_def]; exact Real.arccos_lt_pi.mpr hp_lt.1
  have htan_pos : 0 < Real.tan (rsjFoldPlus A B / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcosp : Real.cos (rsjFoldPlus A B) = (-1 - B) / A := by
    rw [rsjFoldPlus_def]
    exact Real.cos_arccos hp_lt.1.le hp_lt.2.le
  have hcos_half_ne : Real.cos (rsjFoldPlus A B / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_eq := cos_eq_weierstrass hcos_half_ne
  rw [hcosp] at hcos_eq
  have hden : 0 < 1 + Real.tan (rsjFoldPlus A B / 2) ^ 2 := by positivity
  have hsq : Real.tan (rsjFoldPlus A B / 2) ^ 2 = rsjUInfSq A B := by
    rw [rsjUInfSq_apply]
    have h1 : 1 - (-1 - B) / A = 2 * Real.tan (rsjFoldPlus A B / 2) ^ 2 /
        (1 + Real.tan (rsjFoldPlus A B / 2) ^ 2) := by
      rw [hcos_eq]; field_simp [hden.ne']; ring
    have h2 : 1 + (-1 - B) / A = 2 / (1 + Real.tan (rsjFoldPlus A B / 2) ^ 2) := by
      rw [hcos_eq]; field_simp [hden.ne']; ring
    have hd_eq : A - B - 1 = A * (1 + (-1 - B) / A) := by field_simp [hAp.ne']; ring
    have hn_eq : A + B + 1 = A * (1 - (-1 - B) / A) := by field_simp [hAp.ne']; ring
    rw [hn_eq, hd_eq, h1, h2]
    field_simp [hAp.ne', hden.ne']
  rw [← Real.sqrt_sq htan_pos.le, hsq]

/-- Total derivative vanishing lemma on `[0, π / 2]` for
`d/dφ (c sin φ cos φ √(1 - k sin² φ) / (1 + n sin² φ))`. -/
theorem rsjTrigQuotIntegral_eq_zero (c n k : ℝ)
    (h1nx_pos : ∀ φ : ℝ, 0 < 1 + n * Real.sin φ ^ 2)
    (hks_pos : ∀ φ : ℝ, 0 < 1 - k * Real.sin φ ^ 2) :
    ∫ φ in (0 : ℝ)..π / 2,
      c * (((1 - 2 * Real.sin φ ^ 2) * (1 - k * Real.sin φ ^ 2) * (1 + n * Real.sin φ ^ 2) -
        k * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + n * Real.sin φ ^ 2) -
        2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - k * Real.sin φ ^ 2)) /
        ((1 + n * Real.sin φ ^ 2) ^ 2 * √(1 - k * Real.sin φ ^ 2))) = 0 := by
  let H : ℝ → ℝ := fun φ ↦
    c * Real.sin φ * Real.cos φ * √(1 - k * Real.sin φ ^ 2) / (1 + n * Real.sin φ ^ 2)
  let H' : ℝ → ℝ := fun φ ↦
    c * (((1 - 2 * Real.sin φ ^ 2) * (1 - k * Real.sin φ ^ 2) * (1 + n * Real.sin φ ^ 2) -
      k * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + n * Real.sin φ ^ 2) -
      2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - k * Real.sin φ ^ 2)) /
      ((1 + n * Real.sin φ ^ 2) ^ 2 * √(1 - k * Real.sin φ ^ 2)))
  have hH_deriv : ∀ φ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt H (H' φ) φ := by
    intro φ _
    have hsin := Real.hasDerivAt_sin φ
    have hcos := Real.hasDerivAt_cos φ
    have hsc : HasDerivAt (fun x ↦ c * Real.sin x * Real.cos x)
        (c * (Real.cos φ ^ 2 - Real.sin φ ^ 2)) φ := by
      have h1 : HasDerivAt (fun x ↦ c * Real.sin x * Real.cos x)
          ((c * Real.cos φ) * Real.cos φ + (c * Real.sin φ) * (-Real.sin φ)) φ :=
        (hsin.const_mul c).mul hcos
      exact h1.congr_deriv (by ring)
    have hks_d : HasDerivAt (fun x ↦ 1 - k * Real.sin x ^ 2)
        (-(2 * k * Real.sin φ * Real.cos φ)) φ := by
      simpa using (((hsin.pow 2).const_mul k).const_sub 1).congr_deriv (by ring)
    have hsq_d := hks_d.sqrt (hks_pos φ).ne'
    have hden_d : HasDerivAt (fun x ↦ 1 + n * Real.sin x ^ 2)
        (2 * n * Real.sin φ * Real.cos φ) φ := by
      simpa using (((hsin.pow 2).const_mul n).const_add 1).congr_deriv (by ring)
    have hnum_d : HasDerivAt (fun x ↦ c * Real.sin x * Real.cos x * √(1 - k * Real.sin x ^ 2))
        (c * (Real.cos φ ^ 2 - Real.sin φ ^ 2) * √(1 - k * Real.sin φ ^ 2) +
          c * Real.sin φ * Real.cos φ *
            (-(2 * k * Real.sin φ * Real.cos φ) / (2 * √(1 - k * Real.sin φ ^ 2)))) φ :=
      hsc.mul hsq_d
    refine (hnum_d.div hden_d (h1nx_pos φ).ne').congr_deriv ?_
    have hsq2 : √(1 - k * Real.sin φ ^ 2) ^ 2 = 1 - k * Real.sin φ ^ 2 :=
      Real.sq_sqrt (hks_pos φ).le
    have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    dsimp only [H']
    field_simp [(h1nx_pos φ).ne', (Real.sqrt_pos.mpr (hks_pos φ)).ne']
    have hsq2' : √(1 - Real.sin φ ^ 2 * k) ^ 2 = 1 - Real.sin φ ^ 2 * k := by
      rw [mul_comm (Real.sin φ ^ 2) k]; exact hsq2
    rw [hsq2', hcos2]
    ring
  have hcont : Continuous H' := by
    refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
      (pow_ne_zero 2 (h1nx_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
    · fun_prop
    · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 + n * Real.sin φ ^ 2) ^ 2)).mul
        (Continuous.sqrt (by fun_prop))
  rw [integral_eq_sub_of_hasDerivAt hH_deriv (hcont.intervalIntegrable 0 (π / 2))]
  simp [H]

/-- Total derivative vanishing lemma on `[0, π / 2]` for
`d/dφ (c sin φ cos φ √(1 - k sin² φ) / (1 - n sin² φ))`. -/
theorem rsjTrigSubQuotIntegral_eq_zero (c n k : ℝ)
    (h1nx_pos : ∀ φ : ℝ, 0 < 1 - n * Real.sin φ ^ 2)
    (hks_pos : ∀ φ : ℝ, 0 < 1 - k * Real.sin φ ^ 2) :
    ∫ φ in (0 : ℝ)..π / 2,
      c * (((1 - 2 * Real.sin φ ^ 2) * (1 - k * Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) -
        k * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - n * Real.sin φ ^ 2) +
        2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - k * Real.sin φ ^ 2)) /
        ((1 - n * Real.sin φ ^ 2) ^ 2 * √(1 - k * Real.sin φ ^ 2))) = 0 := by
  have heq : (fun φ : ℝ ↦
      c * (((1 - 2 * Real.sin φ ^ 2) * (1 - k * Real.sin φ ^ 2) * (1 - n * Real.sin φ ^ 2) -
        k * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - n * Real.sin φ ^ 2) +
        2 * n * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - k * Real.sin φ ^ 2)) /
        ((1 - n * Real.sin φ ^ 2) ^ 2 * √(1 - k * Real.sin φ ^ 2)))) =
      fun φ : ℝ ↦ c * (((1 - 2 * Real.sin φ ^ 2) * (1 - k * Real.sin φ ^ 2) *
        (1 + (-n) * Real.sin φ ^ 2) -
        k * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 + (-n) * Real.sin φ ^ 2) -
        2 * (-n) * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - k * Real.sin φ ^ 2)) /
        ((1 + (-n) * Real.sin φ ^ 2) ^ 2 * √(1 - k * Real.sin φ ^ 2))) := by
    ext φ; ring_nf
  rw [heq]
  exact rsjTrigQuotIntegral_eq_zero c (-n) k (fun φ ↦ by simpa using h1nx_pos φ) hks_pos

end Papers.arxiv_2608_00579

end
