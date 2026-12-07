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
# Tail-Region (`NFP-t`) Parameter Bounds & Real-Axis $\alpha$-Integral

This module develops the parameter inequalities and real-axis complete elliptic integral evaluation
in the tail no-fold regime (`IsNoFoldTails A B`, `|A| < |B| - 1`) from Section 2.4 and Appendix D
of `main.tex` (`arXiv:2608.00579v3`, lines 368–376, 938–954, 1017):

1. `nfpTails_posA_posB_ineqs` and `nfpTails_params_bounds`: strict sign and `(0, 1)` bounds
   for `D² = B² - (A - 1)²`, `κ_t² = 4 A / D²`, `κ_a² = (B² - (A + 1)²) / D²`,
   `m_t = 2 A / (A - B - 1) < 0`, `m_im = (A - B + 1) / (A - B - 1) ∈ (0, 1)`, and
   `n_tb = 2 / (B - A + 1) ∈ (0, 1)`.
2. `rsjNfpTailsAlphaReal_eq_legendre`: exact Legendre evaluation of the real-axis $\alpha$-integral
   `∫ τ in 0..π, √((B + A cos τ)² - 1) dτ` at `κ_t = √(4 A / D²)` and `m_t = 2 A / (A - B - 1)`.

## Source correspondence

* `main.tex` (§2.4 lines 368–376; Appendix D lines 938–954, 1017).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Parameter bounds & real-axis $\alpha$-integral in `NFP-t` -/

/-- Linear and quadratic parameter inequalities in the positive-`A, B` tail no-fold regime
(`0 < A`, `A < B - 1`). -/
theorem nfpTails_posA_posB_ineqs {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    1 < B ∧ 0 < B - A - 1 ∧ 0 < B - A + 1 ∧ 0 < A + B - 1 ∧ 0 < A + B + 1 ∧
      0 < B ^ 2 - (A - 1) ^ 2 ∧ 0 < B ^ 2 - (A + 1) ^ 2 := by
  have h1B : 1 < B := by linarith
  have hBmA1 : 0 < B - A - 1 := by linarith
  have hBmAp1 : 0 < B - A + 1 := by linarith
  have hApBm1 : 0 < A + B - 1 := by linarith
  have hApBp1 : 0 < A + B + 1 := by linarith
  have hD2 : 0 < B ^ 2 - (A - 1) ^ 2 := by
    rw [show B ^ 2 - (A - 1) ^ 2 = (B - A + 1) * (A + B - 1) by ring]
    exact mul_pos hBmAp1 hApBm1
  have hDa2 : 0 < B ^ 2 - (A + 1) ^ 2 := by
    rw [show B ^ 2 - (A + 1) ^ 2 = (B - A - 1) * (A + B + 1) by ring]
    exact mul_pos hBmA1 hApBp1
  exact ⟨h1B, hBmA1, hBmAp1, hApBm1, hApBp1, hD2, hDa2⟩

/-- Elliptic moduli and third-kind parameter bounds in the positive-`A, B` tail regime
(`0 < A`, `A < B - 1`). -/
theorem nfpTails_params_bounds {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    (4 * A / (B ^ 2 - (A - 1) ^ 2)) ∈ Ioo 0 1 ∧
      ((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)) ∈ Ioo 0 1 ∧
      2 * A / (A - B - 1) < 0 ∧
      ((A - B + 1) / (A - B - 1)) ∈ Ioo 0 1 ∧
      (2 / (B - A + 1)) ∈ Ioo 0 1 := by
  obtain ⟨_, hBmA1, hBmAp1, _, _, hD2, hDa2⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hsum : 4 * A / (B ^ 2 - (A - 1) ^ 2) +
      (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2) = 1 := by
    field_simp [hD2.ne']; ring
  have hkt0 : 0 < 4 * A / (B ^ 2 - (A - 1) ^ 2) := div_pos (by positivity) hD2
  have hka0 : 0 < (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2) := div_pos hDa2 hD2
  have hmt : 2 * A / (A - B - 1) < 0 := div_neg_of_pos_of_neg (by positivity) (by linarith)
  have hmim0 : 0 < (A - B + 1) / (A - B - 1) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hmim1 : (A - B + 1) / (A - B - 1) < 1 := by
    rw [show (A - B + 1) / (A - B - 1) = (B - A - 1) / (B - A + 1) by
      field_simp [hBmAp1.ne', (by linarith : A - B - 1 ≠ 0)]; ring, div_lt_one hBmAp1]
    linarith
  have hntb0 : 0 < 2 / (B - A + 1) := div_pos two_pos hBmAp1
  have hntb1 : 2 / (B - A + 1) < 1 := (div_lt_one hBmAp1).mpr (by linarith)
  exact ⟨⟨hkt0, by linarith⟩, ⟨hka0, by linarith⟩, hmt, ⟨hmim0, hmim1⟩, ⟨hntb0, hntb1⟩⟩

private lemma nfp_tails_alpha_real_ftc_identity (A B φ : ℝ)
    (hden : B ^ 2 - (A - 1) ^ 2 ≠ 0) (hd1 : A - B - 1 ≠ 0) (hden2 : B - A + 1 ≠ 0)
    (h1nx : 1 - (2 * A / (A - B - 1)) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - (4 * A / (B ^ 2 - (A - 1) ^ 2)) * Real.sin φ ^ 2) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let mt := 2 * A / (A - B - 1)
    let kt2 := 4 * A / (B ^ 2 - (A - 1) ^ 2)
    let sqr := √(1 - kt2 * Real.sin φ ^ 2)
    2 * (A + B + 1) / (B - A + 1) * D * sqr / (1 - mt * Real.sin φ ^ 2) ^ 2 =
      (D * (1 - kt2 * Real.sin φ ^ 2) / sqr +
        (A - B - 1) * (A + B + 1) / D / sqr +
        2 * B * (A + B + 1) / D / ((1 - mt * Real.sin φ ^ 2) * sqr)) +
      (-2 * A * D / (A - B - 1)) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - mt * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mt * Real.sin φ ^ 2) +
        2 * mt * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro D mt kt2 sqr
  rcases le_or_gt (B ^ 2 - (A - 1) ^ 2) 0 with hle | hD2_pos
  · have hD0 : √(B ^ 2 - (A - 1) ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    change _ = _
    dsimp only [D]
    rw [hD0]
    simp
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
  have hD2 : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2_pos.le
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hsqr2 : sqr ^ 2 = 1 - kt2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have hCD_ne : D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hden2) hd1)
      (pow_ne_zero 2 h1nx)) hsqr_ne
  have h1 : 2 * (A + B + 1) / (B - A + 1) * D * sqr / (1 - mt * Real.sin φ ^ 2) ^ 2 =
      ((B - A + 1) * (A - B - 1) *
        (2 * (A + B + 1) / (B - A + 1) * (B ^ 2 - (A - 1) ^ 2) * (1 - kt2 * Real.sin φ ^ 2))) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1nx) hCD_ne]
    calc 2 * (A + B + 1) / (B - A + 1) * D * sqr *
          (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)
        = (B - A + 1) * (A - B - 1) *
            (2 * (A + B + 1) / (B - A + 1) * D ^ 2 * sqr ^ 2) *
            (1 - mt * Real.sin φ ^ 2) ^ 2 := by ring
      _ = (B - A + 1) * (A - B - 1) *
            (2 * (A + B + 1) / (B - A + 1) * (B ^ 2 - (A - 1) ^ 2) *
              (1 - kt2 * Real.sin φ ^ 2)) * (1 - mt * Real.sin φ ^ 2) ^ 2 := by
          rw [hD2, hsqr2]
  have ha : D * (1 - kt2 * Real.sin φ ^ 2) / sqr =
      ((B - A + 1) * (A - B - 1) *
        ((B ^ 2 - (A - 1) ^ 2) * (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hCD_ne]
    calc D * (1 - kt2 * Real.sin φ ^ 2) *
          (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)
        = D ^ 2 * (B - A + 1) * (A - B - 1) * (1 - kt2 * Real.sin φ ^ 2) *
            (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr := by ring
      _ = _ := by rw [hD2]; ring
  have hb : (A - B - 1) * (A + B + 1) / D / sqr =
      ((B - A + 1) * (A - B - 1) *
        ((A - B - 1) * (A + B + 1) * (1 - mt * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne hsqr_ne) hCD_ne]; ring
  have hc : 2 * B * (A + B + 1) / D / ((1 - mt * Real.sin φ ^ 2) * sqr) =
      ((B - A + 1) * (A - B - 1) * (2 * B * (A + B + 1) * (1 - mt * Real.sin φ ^ 2))) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne (mul_ne_zero h1nx hsqr_ne)) hCD_ne]; ring
  have hd : (-2 * A * D / (A - B - 1)) * (((1 - 2 * Real.sin φ ^ 2) *
        (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
        2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * (A - B - 1) * ((-2 * A * (B ^ 2 - (A - 1) ^ 2) / (A - B - 1)) *
        ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) -
          kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
          2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero hd1 (mul_ne_zero (pow_ne_zero 2 h1nx) hsqr_ne)) hCD_ne]
    calc -2 * A * D * _ *
          (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)
        = (B - A + 1) * (A - B - 1) * (-2 * A * D ^ 2 * ((1 - 2 * Real.sin φ ^ 2) *
            (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) -
            kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
            2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2))) *
            ((1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by ring
      _ = (B - A + 1) * (A - B - 1) * ((-2 * A * (B ^ 2 - (A - 1) ^ 2) / (A - B - 1)) *
            ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) -
              kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
              2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2))) *
            ((A - B - 1) * ((1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)) := by
          rw [hD2]
          dsimp only [mt]
          field_simp [hd1]
  have h2 : (D * (1 - kt2 * Real.sin φ ^ 2) / sqr +
        (A - B - 1) * (A + B + 1) / D / sqr +
        2 * B * (A + B + 1) / D / ((1 - mt * Real.sin φ ^ 2) * sqr)) +
      (-2 * A * D / (A - B - 1)) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - mt * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
        2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - mt * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * (A - B - 1) *
        ((B ^ 2 - (A - 1) ^ 2) * (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) ^ 2 +
          (A - B - 1) * (A + B + 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 +
          2 * B * (A + B + 1) * (1 - mt * Real.sin φ ^ 2) +
          (-2 * A * (B ^ 2 - (A - 1) ^ 2) / (A - B - 1)) *
            ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) -
              kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mt * Real.sin φ ^ 2) +
              2 * mt * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (A - B - 1) * (1 - mt * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  dsimp only [mt, kt2]
  field_simp [hden, hd1, hden2]
  ring

/-- Real-axis $\alpha$-integral in the positive-`A, B` tail no-fold (`NFP-t`) regime
(`0 < A`, `A < B - 1`):
`∫ τ in 0..π, √((B + A cos τ)² - 1) dτ =`
`  D E(κ_t) + (A - B - 1)(A + B + 1)/D K(κ_t) + 2 B (A + B + 1)/D Π(2 A / (A - B - 1), κ_t)`,
where `D = √(B² - (A - 1)²)` and `κ_t = √(4 A / D²) ∈ (0, 1)`. -/
theorem rsjNfpTailsAlphaReal_eq_legendre {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let kt := √(4 * A / (B ^ 2 - (A - 1) ^ 2))
    let mt := 2 * A / (A - B - 1)
    ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
      D * TauCeti.Real.legendreEc kt +
        (A - B - 1) * (A + B + 1) / D * TauCeti.Real.legendreK kt +
        2 * B * (A + B + 1) / D * Real.ellipticPiParam mt (4 * A / (B ^ 2 - (A - 1) ^ 2)) := by
  intro D kt mt
  obtain ⟨_, hBmA1, hBmAp1, hApBm1, hApBp1, hD2, _⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hp := nfpTails_params_bounds hAp hAB
  set kt2 : ℝ := 4 * A / (B ^ 2 - (A - 1) ^ 2)
  have hkt2_pos : 0 < kt2 := hp.1.1
  have hkt2_lt : kt2 < 1 := hp.1.2
  have hmt_lt : mt < 1 := hp.2.2.1.trans one_pos
  have hks_pos : ∀ φ : ℝ, 0 < 1 - kt2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkt2_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - mt * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hmt_lt
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2
  have hD2_sq : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2.le
  set c2 : ℝ := (A + B + 1) / (B - A + 1)
  have hc2_pos : 0 < c2 := div_pos hApBp1 hBmAp1
  set c : ℝ := √c2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
  have hc_sq : c ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
  have hc_prod : c * √((A + B - 1) * (A + B + 1)) = (A + B + 1) * D / (B - A + 1) := by
    have hnn1 : 0 ≤ (A + B - 1) * (A + B + 1) := mul_nonneg hApBm1.le hApBp1.le
    have hnn2 : 0 ≤ (A + B + 1) * D / (B - A + 1) := by positivity
    apply sq_eq_sq₀ (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)) hnn2 |>.mp
    rw [mul_pow, hc_sq, Real.sq_sqrt hnn1, div_pow, mul_pow, hD2_sq]
    dsimp only [c2]
    field_simp [hBmAp1.ne']
    ring
  have hd1_ne : A - B - 1 ≠ 0 := by linarith
  have hsub_eq : ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
      ∫ φ in (0 : ℝ)..π / 2,
        2 * (A + B + 1) / (B - A + 1) * D * √(1 - kt2 * Real.sin φ ^ 2) /
          (1 - mt * Real.sin φ ^ 2) ^ 2 := by
    let F : ℝ → ℝ := fun τ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)
    let J : ℝ → ℝ := fun φ ↦
      2 * (A + B + 1) / (B - A + 1) * D * √(1 - kt2 * Real.sin φ ^ 2) /
        (1 - mt * Real.sin φ ^ 2) ^ 2
    let ψ₁ : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (c * Real.tan φ)
    let ψ₂ : ℝ → ℝ := fun φ ↦ π - 2 * Real.arctan (c⁻¹ * (Real.cos φ / Real.sin φ))
    let ψ' : ℝ → ℝ := fun φ ↦ 2 * c / (1 - mt * Real.sin φ ^ 2)
    have hmatch : ∀ φ ∈ [[(0 : ℝ), π / 2]],
        ∀ (u : ℝ), (1 + u ^ 2) * Real.cos φ ^ 2 = 1 - mt * Real.sin φ ^ 2 →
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
      have h1u_eq : 1 + u ^ 2 = (1 - mt * Real.sin φ ^ 2) / Real.cos φ ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hcos_ne) h1u
      have h1mu_eq : 1 - u ^ 2 = (Real.cos φ ^ 2 - c2 * Real.sin φ ^ 2) / Real.cos φ ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hcos_ne) h1mu
      have hrad : (B + A * Real.cos (2 * Real.arctan u)) ^ 2 - 1 =
          ((A + B - 1) * (A + B + 1) * (1 - kt2 * Real.sin φ ^ 2)) /
            (1 - mt * Real.sin φ ^ 2) ^ 2 := by
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_ne
        have hns_ne : 1 - mt * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
        have hB_eq : B + A * Real.cos (2 * Real.arctan u) =
            (B * (1 - mt * Real.sin φ ^ 2) + A * (1 - Real.sin φ ^ 2 - c2 * Real.sin φ ^ 2)) /
              (1 - mt * Real.sin φ ^ 2) := by
          rw [hcos_eq, h1mu_eq, h1u_eq, Real.cos_sq' φ, div_div_div_cancel_right₀ hc2_ne,
            eq_div_iff hns_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hns_ne]
        rw [hB_eq, div_pow, div_sub_one (pow_ne_zero 2 hns_ne)]
        congr 1
        dsimp only [c2, mt, kt2]
        field_simp [hd1_ne, hBmAp1.ne', hD2.ne']
        ring
      have hF_eval : F (2 * Real.arctan u) =
          √((A + B - 1) * (A + B + 1)) * √(1 - kt2 * Real.sin φ ^ 2) /
            (1 - mt * Real.sin φ ^ 2) := by
        dsimp [F]
        rw [hrad, Real.sqrt_div (mul_nonneg (mul_nonneg hApBm1.le hApBp1.le) (hks_pos φ).le),
          Real.sqrt_mul (mul_nonneg hApBm1.le hApBp1.le), Real.sqrt_sq (hns_pos φ).le]
      rw [hF_eval]
      dsimp [ψ', J]
      calc 2 * c / (1 - mt * Real.sin φ ^ 2) *
            (√((A + B - 1) * (A + B + 1)) * √(1 - kt2 * Real.sin φ ^ 2) /
              (1 - mt * Real.sin φ ^ 2))
          = 2 * (c * √((A + B - 1) * (A + B + 1))) * √(1 - kt2 * Real.sin φ ^ 2) /
              (1 - mt * Real.sin φ ^ 2) ^ 2 := by
              field_simp [(hns_pos φ).ne']
        _ = 2 * ((A + B + 1) * D / (B - A + 1)) * √(1 - kt2 * Real.sin φ ^ 2) /
              (1 - mt * Real.sin φ ^ 2) ^ 2 := by rw [hc_prod]
        _ = _ := by ring
    have hψ₁_deriv : ∀ φ ∈ [[(0 : ℝ), π / 4]], HasDerivAt ψ₁ (ψ' φ) φ := by
      intro φ hφ
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hφ
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
      have hd_tan : HasDerivAt (fun x ↦ c * Real.tan x) (c / Real.cos φ ^ 2) φ :=
        ((Real.hasDerivAt_tan hcos_pos.ne').const_mul c).congr_deriv (by rw [mul_one_div])
      refine ((hd_tan.arctan).const_mul 2).congr_deriv ?_
      have hden : 1 + (c * Real.tan φ) ^ 2 = (1 - mt * Real.sin φ ^ 2) / Real.cos φ ^ 2 := by
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, hc_sq]
        dsimp only [c2, mt]
        rw [Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        field_simp [hc2_ne, hBmAp1.ne', hd1_ne]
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
          (1 - mt * Real.sin φ ^ 2) / (c2 * Real.sin φ ^ 2) := by
        rw [mul_pow, inv_pow, div_pow, hc_sq, Real.cos_sq' φ]
        dsimp only [c2, mt]
        field_simp [hsin_pos.ne', hApBp1.ne', hBmAp1.ne', hd1_ne]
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
      have h1u : (1 + (c * Real.tan φ) ^ 2) * Real.cos φ ^ 2 = 1 - mt * Real.sin φ ^ 2 := by
        rw [mul_pow, hc_sq, Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        dsimp only [c2, mt]
        field_simp [hc2_ne, hBmAp1.ne', hd1_ne]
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
      have h1u : (1 + u2 ^ 2) * Real.cos φ ^ 2 = 1 - mt * Real.sin φ ^ 2 := by
        dsimp only [u2]
        rw [mul_pow, div_pow, hc_sq, Real.cos_sq' φ]
        have hc2_ne : 1 - Real.sin φ ^ 2 ≠ 0 := by
          rw [← Real.cos_sq' φ]; exact pow_ne_zero 2 hcos_pos.ne'
        dsimp only [c2, mt]
        field_simp [hc2_ne, hBmAp1.ne', hd1_ne]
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
  set gE : ℝ → ℝ := fun φ ↦ (1 - kt2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - mt * Real.sin φ ^ 2)⁻¹ * (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hmt_lt hkt2_lt
  let H' : ℝ → ℝ := fun φ ↦
    (-2 * A * D / (A - B - 1)) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
      (1 - mt * Real.sin φ ^ 2) -
      kt2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mt * Real.sin φ ^ 2) +
      2 * mt * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
      ((1 - mt * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - mt * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero (-2 * A * D / (A - B - 1)) mt kt2 hns_pos hks_pos
  have hid : (fun φ ↦ 2 * (A + B + 1) / (B - A + 1) * D * √(1 - kt2 * Real.sin φ ^ 2) /
      (1 - mt * Real.sin φ ^ 2) ^ 2) =
      fun φ ↦ (D * gE φ + (A - B - 1) * (A + B + 1) / D * gK φ +
        2 * B * (A + B + 1) / D * gPi φ) + H' φ := by
    ext φ
    have hident := nfp_tails_alpha_real_ftc_identity A B φ hD2.ne' hd1_ne hBmAp1.ne'
      (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - kt2 * Real.sin φ ^ 2) =
        (1 - kt2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - kt2 * Real.sin φ ^ 2))⁻¹ =
        (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) := Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - kt2 * Real.sin φ ^ 2) ^ 2 = 1 - kt2 * Real.sin φ ^ 2 :=
      Real.sq_sqrt (hks_pos φ).le
    have h1_eq : D * (1 - kt2 * Real.sin φ ^ 2) / √(1 - kt2 * Real.sin φ ^ 2) =
        D * √(1 - kt2 * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : (A - B - 1) * (A + B + 1) / D / √(1 - kt2 * Real.sin φ ^ 2) =
        (A - B - 1) * (A + B + 1) / D * (√(1 - kt2 * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 2 * B * (A + B + 1) / D /
        ((1 - mt * Real.sin φ ^ 2) * √(1 - kt2 * Real.sin φ ^ 2)) =
        2 * B * (A + B + 1) / D *
          ((1 - mt * Real.sin φ ^ 2)⁻¹ * (√(1 - kt2 * Real.sin φ ^ 2))⁻¹) := by
      field_simp [hD_pos.ne', (hns_pos φ).ne', (Real.sqrt_pos.mpr (hks_pos φ)).ne']
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ D * gE φ) volume 0 (π / 2) :=
    (hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi2 : IntervalIntegrable (fun φ ↦ (A - B - 1) * (A + B + 1) / D * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 2 * B * (A + B + 1) / D * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [hsub_eq, hid, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hH_int, hH0, add_zero,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kt := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hkt2_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kt := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hkt2_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = Real.ellipticPiParam mt kt2 := by
    rw [Real.ellipticPiParam_def]
  rw [hE, hK, hPi]

end Papers.arxiv_2608_00579

end
