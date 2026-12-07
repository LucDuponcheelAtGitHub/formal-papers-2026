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
public import Papers.arxiv_2608_00579.EllipticNfpTails
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tail-Region (`NFP-t`) Imaginary $\alpha$- and $\beta$-Segment Elliptic Integrals

This module evaluates the two imaginary-axis branch-cut integrals in the tail no-fold regime
(`IsNoFoldTails A B`, `|A| < |B| - 1`) from Section 2.4 and Appendix D of
`main.tex` (`arXiv:2608.00579v3`, lines 368–376, 938–954, 1017):

1. `rsjNfpTailsAlphaImag_eq_legendre`: exact Legendre evaluation of the imaginary $\alpha$-segment
   `∫ y in 0..arcosh((B - 1)/A), √((B - A cosh y)² - 1) dy` at `κ_a = √((B² - (A + 1)²)/D²)`
   and `m_im = (A - B + 1) / (A - B - 1) ∈ (0, 1)`.
2. `rsjNfpTailsBetaImag_eq_legendre`: exact Legendre evaluation of the imaginary $\beta$-segment
   `∫ y in arcosh((B - 1)/A)..arcosh((B + 1)/A), √(1 - (B - A cosh y)²) dy` at `κ_t = √(4 A / D²)`
   and `n_tb = 2 / (B - A + 1) ∈ (0, 1)`.

## Source correspondence

* `main.tex` (§2.4 lines 368–376; Appendix D lines 938–954, 1017).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

private lemma cosh_two_mul_arsinh (u : ℝ) : Real.cosh (2 * Real.arsinh u) = 1 + 2 * u ^ 2 := by
  rw [two_mul, Real.cosh_add, Real.cosh_arsinh, Real.sinh_arsinh, ← sq, ← sq,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
  ring

private lemma hasDerivAt_two_mul_arsinh {g g' : ℝ → ℝ} {φ : ℝ}
    (hg : HasDerivAt g (g' φ) φ) :
    HasDerivAt (fun x ↦ 2 * Real.arsinh (g x)) (2 * g' φ / √(1 + g φ ^ 2)) φ := by
  have ha := (Real.hasDerivAt_arsinh (g φ)).comp φ hg
  refine (ha.const_mul 2).congr_deriv ?_
  ring

private lemma nfp_tails_alpha_im_ftc_identity (A B φ : ℝ)
    (hd1 : A - B - 1 ≠ 0) (hden2 : B - A + 1 ≠ 0) (hden : B ^ 2 - (A - 1) ^ 2 ≠ 0)
    (h1nx : 1 - ((A - B + 1) / (A - B - 1)) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - ((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)) * Real.sin φ ^ 2) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let mim := (A - B + 1) / (A - B - 1)
    let ka2 := (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)
    let sqr := √(1 - ka2 * Real.sin φ ^ 2)
    8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 / ((1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) =
      (-D * (1 - ka2 * Real.sin φ ^ 2) / sqr +
        2 * (A - B - 1) / D / sqr +
        4 * B / D / ((1 - mim * Real.sin φ ^ 2) * sqr)) -
      ((A - B + 1) * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) *
        (1 - ka2 * Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mim * Real.sin φ ^ 2) +
        2 * mim * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 - mim * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro D mim ka2 sqr
  rcases le_or_gt (B ^ 2 - (A - 1) ^ 2) 0 with hle | hD2_pos
  · have hD0 : √(B ^ 2 - (A - 1) ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    change _ = _
    dsimp only [D]
    rw [hD0]
    simp
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
  have hD2 : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2_pos.le
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have hCD_ne : D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hden2) (pow_ne_zero 2 h1nx)) hsqr_ne
  have h1 : 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 /
      ((1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) =
      (8 * (B - A - 1) * Real.sin φ ^ 2) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    field_simp [hden2, hD_ne, h1nx, hsqr_ne]
  have ha : -D * (1 - ka2 * Real.sin φ ^ 2) / sqr =
      ((B - A + 1) * (-(B ^ 2 - (A - 1) ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
        (1 - mim * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hCD_ne]
    calc -D * (1 - ka2 * Real.sin φ ^ 2) *
          (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr)
        = (B - A + 1) * (-(D ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
            (1 - mim * Real.sin φ ^ 2) ^ 2) * sqr := by ring
      _ = _ := by rw [hD2]
  have hb : 2 * (A - B - 1) / D / sqr =
      ((B - A + 1) * (2 * (A - B - 1) * (1 - mim * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne hsqr_ne) hCD_ne]; ring
  have hc : 4 * B / D / ((1 - mim * Real.sin φ ^ 2) * sqr) =
      ((B - A + 1) * (4 * B * (1 - mim * Real.sin φ ^ 2))) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne (mul_ne_zero h1nx hsqr_ne)) hCD_ne]; ring
  have hd : ((A - B + 1) * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) *
        (1 - ka2 * Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) +
        2 * mim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 - mim * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * ((A - B + 1) * (A + B - 1) * ((1 - 2 * Real.sin φ ^ 2) *
        (1 - ka2 * Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) +
        2 * mim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero hD_ne (mul_ne_zero (pow_ne_zero 2 h1nx) hsqr_ne)) hCD_ne]
    ring
  have h2 : (-D * (1 - ka2 * Real.sin φ ^ 2) / sqr +
        2 * (A - B - 1) / D / sqr +
        4 * B / D / ((1 - mim * Real.sin φ ^ 2) * sqr)) -
      ((A - B + 1) * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) *
        (1 - ka2 * Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) -
        ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) +
        2 * mim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)) /
        ((1 - mim * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * (-(B ^ 2 - (A - 1) ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
          (1 - mim * Real.sin φ ^ 2) ^ 2 +
        2 * (A - B - 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 +
        4 * B * (1 - mim * Real.sin φ ^ 2) -
        (A - B + 1) * (A + B - 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2) *
          (1 - mim * Real.sin φ ^ 2) -
          ka2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) +
          2 * mim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ka2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (1 - mim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  set s := Real.sin φ ^ 2
  have hmim : 1 - mim * s = ((A - B - 1) - (A - B + 1) * s) / (A - B - 1) := by
    dsimp only [mim]; field_simp [hd1]
  have hka2 : 1 - ka2 * s = ((B ^ 2 - (A - 1) ^ 2) - (B ^ 2 - (A + 1) ^ 2) * s) /
      (B ^ 2 - (A - 1) ^ 2) := by
    dsimp only [ka2]; field_simp [hden]
  rw [hmim, hka2]
  dsimp only [mim, ka2]
  field_simp [hd1, hden2, hden]
  ring

private lemma alpha_im_h1g2_alg (A B s den : ℝ) (hAp : A ≠ 0) (hBmAp1 : B - A + 1 ≠ 0)
    (hD2 : B ^ 2 - (A - 1) ^ 2 ≠ 0) (hden : den ≠ 0)
    (hden_eq : (A - B - 1) * den = (A - B - 1) - (A - B + 1) * s) :
    let ka2 := (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)
    1 + (B - A - 1) / (2 * A) * (1 - s) / den =
      (B ^ 2 - (A - 1) ^ 2) * (1 - ka2 * s) / (2 * A * (B - A + 1) * den) := by
  intro ka2
  dsimp only [ka2]
  have hL : 2 * A * (B - A + 1) * den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hAp) hBmAp1) hden
  rw [eq_div_iff hL]
  have h1 : (1 + (B - A - 1) / (2 * A) * (1 - s) / den) * (2 * A * (B - A + 1) * den) =
      2 * A * (B - A + 1) * den + (B - A + 1) * (B - A - 1) * (1 - s) := by
    field_simp [hAp, hden]
  have h2 : (B ^ 2 - (A - 1) ^ 2) * (1 - (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2) * s) =
      (B ^ 2 - (A - 1) ^ 2) - (B ^ 2 - (A + 1) ^ 2) * s := by
    field_simp [hD2]
  rw [h1, h2]
  linear_combination -2 * A * hden_eq

private lemma alpha_im_hrad_alg (A B s den : ℝ) (hAp : A ≠ 0) (hBmAp1 : B - A + 1 ≠ 0)
    (hden : den ≠ 0) (hden_eq : (A - B - 1) * den = (A - B - 1) - (A - B + 1) * s) :
    (B - A * (1 + 2 * ((B - A - 1) / (2 * A) * (1 - s) / den))) ^ 2 - 1 =
      4 * (B - A - 1) * (B - A + 1) * s / ((B - A + 1) ^ 2 * den ^ 2) := by
  have hu : (B - A + 1) * den = (B - A + 1) - (B - A - 1) * s := by
    linear_combination -hden_eq
  have hinner : (B - A * (1 + 2 * ((B - A - 1) / (2 * A) * (1 - s) / den))) *
      ((B - A + 1) * den) = (B - A + 1) + (B - A - 1) * s := by
    calc (B - A * (1 + 2 * ((B - A - 1) / (2 * A) * (1 - s) / den))) * ((B - A + 1) * den)
        = (B - A) * ((B - A + 1) * den) - (B - A + 1) * (B - A - 1) * (1 - s) := by
            field_simp [hAp, hden]
            ring
      _ = (B - A) * ((B - A + 1) - (B - A - 1) * s) - (B - A + 1) * (B - A - 1) * (1 - s) := by
            rw [hu]
      _ = (B - A + 1) + (B - A - 1) * s := by ring
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hBmAp1) (pow_ne_zero 2 hden))]
  calc ((B - A * (1 + 2 * ((B - A - 1) / (2 * A) * (1 - s) / den))) ^ 2 - 1) *
        ((B - A + 1) ^ 2 * den ^ 2)
      = ((B - A * (1 + 2 * ((B - A - 1) / (2 * A) * (1 - s) / den))) *
          ((B - A + 1) * den)) ^ 2 - ((B - A + 1) * den) ^ 2 := by ring
    _ = ((B - A + 1) + (B - A - 1) * s) ^ 2 - ((B - A + 1) - (B - A - 1) * s) ^ 2 := by
          rw [hinner, hu]
    _ = 4 * (B - A - 1) * (B - A + 1) * s := by ring

/-- Imaginary $\alpha$-segment in the positive-`A, B` tail no-fold (`NFP-t`) regime
(`0 < A`, `A < B - 1`):
`∫ y in 0..arcosh((B - 1)/A), √((B - A cosh y)² - 1) dy =`
`  -D E(κ_a) + 2(A - B - 1)/D K(κ_a) + 4 B/D Π((A - B + 1)/(A - B - 1), κ_a)`,
where `D = √(B² - (A - 1)²)` and `κ_a = √((B² - (A + 1)²) / D²) ∈ (0, 1)`. -/
theorem rsjNfpTailsAlphaImag_eq_legendre {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let ka := √((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2))
    let mim := (A - B + 1) / (A - B - 1)
    ∫ y in (0 : ℝ)..Real.arcosh ((B - 1) / A), Real.sqrt ((B - A * Real.cosh y) ^ 2 - 1) =
      -(D * TauCeti.Real.legendreEc ka) +
        2 * (A - B - 1) / D * TauCeti.Real.legendreK ka +
        4 * B / D * TauCeti.Real.legendrePic ka mim := by
  intro D ka mim
  obtain ⟨_, hBmA1, hBmAp1, hApBm1, hApBp1, hD2, _⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hp := nfpTails_params_bounds hAp hAB
  set ka2 : ℝ := (B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)
  have hka2_pos : 0 < ka2 := hp.2.1.1
  have hka2_lt : ka2 < 1 := hp.2.1.2
  have hmim_lt : mim < 1 := hp.2.2.2.1.2
  have hks_pos : ∀ φ : ℝ, 0 < 1 - ka2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hka2_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - mim * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hmim_lt
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2
  have hD2_sq : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2.le
  have hd1_ne : A - B - 1 ≠ 0 := by linarith
  set ym : ℝ := Real.arcosh ((B - 1) / A)
  set cy : ℝ := √((B - A - 1) / (2 * A))
  have hcy_pos : 0 < cy := Real.sqrt_pos.mpr (div_pos hBmA1 (by positivity))
  have hcy_sq : cy ^ 2 = (B - A - 1) / (2 * A) := Real.sq_sqrt (div_nonneg hBmA1.le (by positivity))
  have hsub_eq : ∫ y in (0 : ℝ)..ym, Real.sqrt ((B - A * Real.cosh y) ^ 2 - 1) =
      ∫ φ in (0 : ℝ)..π / 2,
        8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 /
          ((1 - mim * Real.sin φ ^ 2) ^ 2 * √(1 - ka2 * Real.sin φ ^ 2)) := by
    let g : ℝ → ℝ := fun φ ↦ cy * Real.cos φ / √(1 - mim * Real.sin φ ^ 2)
    let ψ : ℝ → ℝ := fun φ ↦ 2 * Real.arsinh (g φ)
    let F : ℝ → ℝ := fun y ↦ Real.sqrt ((B - A * Real.cosh y) ^ 2 - 1)
    have h1g2 : ∀ φ : ℝ,
        1 + g φ ^ 2 = D ^ 2 * (1 - ka2 * Real.sin φ ^ 2) /
          (2 * A * (B - A + 1) * (1 - mim * Real.sin φ ^ 2)) := fun φ ↦ by
      dsimp only [g]
      rw [div_pow, mul_pow, hcy_sq, Real.sq_sqrt (hns_pos φ).le, Real.cos_sq' φ, hD2_sq]
      have hden_eq : (A - B - 1) * (1 - mim * Real.sin φ ^ 2) =
          (A - B - 1) - (A - B + 1) * Real.sin φ ^ 2 := by
        dsimp only [mim]; field_simp [hd1_ne]
      exact alpha_im_h1g2_alg A B (Real.sin φ ^ 2) (1 - mim * Real.sin φ ^ 2)
        hAp.ne' hBmAp1.ne' hD2.ne' (hns_pos φ).ne' hden_eq
    have hg_deriv : ∀ φ : ℝ, HasDerivAt g
        (-(cy * (1 - mim) * Real.sin φ /
          ((1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2)))) φ := fun φ ↦ by
      have hnum : HasDerivAt (fun x ↦ cy * Real.cos x) (-(cy * Real.sin φ)) φ :=
        ((Real.hasDerivAt_cos φ).const_mul cy).congr_deriv (by ring)
      have hns_d : HasDerivAt (fun x ↦ 1 - mim * Real.sin x ^ 2)
          (-(2 * mim * Real.sin φ * Real.cos φ)) φ := by
        have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
          ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
        exact ((hsin2.const_mul mim).const_sub 1).congr_deriv (by ring)
      have hden := hns_d.sqrt (hns_pos φ).ne'
      refine (hnum.div hden (Real.sqrt_pos.mpr (hns_pos φ)).ne').congr_deriv ?_
      have hrt_pos : 0 < √(1 - mim * Real.sin φ ^ 2) := Real.sqrt_pos.mpr (hns_pos φ)
      have hrt_sq : √(1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2) =
          1 - mim * Real.sin φ ^ 2 := Real.mul_self_sqrt (hns_pos φ).le
      have hden1_ne : √(1 - mim * Real.sin φ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hrt_pos.ne'
      have hden2_ne : (1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2) ≠ 0 :=
        mul_ne_zero (hns_pos φ).ne' hrt_pos.ne'
      rw [← neg_div, div_eq_div_iff hden1_ne hden2_ne]
      have h_mul : (-(cy * Real.sin φ) * √(1 - mim * Real.sin φ ^ 2) -
              cy * Real.cos φ * (-(2 * mim * Real.sin φ * Real.cos φ) /
                (2 * √(1 - mim * Real.sin φ ^ 2)))) *
            √(1 - mim * Real.sin φ ^ 2) =
          -(cy * Real.sin φ) * (1 - mim * Real.sin φ ^ 2) +
            cy * Real.cos φ ^ 2 * (mim * Real.sin φ) := by
        calc (-(cy * Real.sin φ) * √(1 - mim * Real.sin φ ^ 2) -
                cy * Real.cos φ * (-(2 * mim * Real.sin φ * Real.cos φ) /
                  (2 * √(1 - mim * Real.sin φ ^ 2)))) *
              √(1 - mim * Real.sin φ ^ 2)
            = -(cy * Real.sin φ) *
                  (√(1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2)) +
                cy * Real.cos φ ^ 2 * (mim * Real.sin φ) *
                  (√(1 - mim * Real.sin φ ^ 2) / √(1 - mim * Real.sin φ ^ 2)) := by ring
          _ = -(cy * Real.sin φ) * (1 - mim * Real.sin φ ^ 2) +
                cy * Real.cos φ ^ 2 * (mim * Real.sin φ) := by
              rw [hrt_sq, div_self hrt_pos.ne', mul_one]
      calc (-(cy * Real.sin φ) * √(1 - mim * Real.sin φ ^ 2) -
              cy * Real.cos φ * (-(2 * mim * Real.sin φ * Real.cos φ) /
                (2 * √(1 - mim * Real.sin φ ^ 2)))) *
            ((1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2))
          = ((-(cy * Real.sin φ) * √(1 - mim * Real.sin φ ^ 2) -
              cy * Real.cos φ * (-(2 * mim * Real.sin φ * Real.cos φ) /
                (2 * √(1 - mim * Real.sin φ ^ 2)))) *
              √(1 - mim * Real.sin φ ^ 2)) * (1 - mim * Real.sin φ ^ 2) := by ring
        _ = (-(cy * Real.sin φ) * (1 - mim * Real.sin φ ^ 2) +
              cy * (1 - Real.sin φ ^ 2) * (mim * Real.sin φ)) *
              (1 - mim * Real.sin φ ^ 2) := by rw [h_mul, Real.cos_sq' φ]
        _ = -(cy * (1 - mim) * Real.sin φ) * √(1 - mim * Real.sin φ ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (hns_pos φ).le]; ring
    let ψ' : ℝ → ℝ := fun φ ↦
      -(2 * cy * (1 - mim) * Real.sin φ /
        ((1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2) * √(1 + g φ ^ 2)))
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      refine (hasDerivAt_two_mul_arsinh (g' := fun x ↦
        -(cy * (1 - mim) * Real.sin x /
          ((1 - mim * Real.sin x ^ 2) * √(1 - mim * Real.sin x ^ 2))))
        (hg_deriv φ)).congr_deriv ?_
      dsimp only [ψ']
      field_simp [(hns_pos φ).ne', (Real.sqrt_pos.mpr (hns_pos φ)).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 + g φ ^ 2)).ne']
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      have hcont_g : Continuous g :=
        (continuous_const.mul Real.continuous_cos).div (Continuous.sqrt (by fun_prop))
          fun φ ↦ (Real.sqrt_pos.mpr (hns_pos φ)).ne'
      have hcont_den : Continuous fun φ ↦
          (1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2) * √(1 + g φ ^ 2) :=
        (((by fun_prop : Continuous fun φ ↦ 1 - mim * Real.sin φ ^ 2).mul
          (Continuous.sqrt (by fun_prop)))).mul (Continuous.sqrt (by fun_prop))
      refine ((continuous_const.mul Real.continuous_sin).div hcont_den fun φ ↦
        mul_ne_zero (mul_ne_zero (hns_pos φ).ne'
          (Real.sqrt_pos.mpr (hns_pos φ)).ne')
          (Real.sqrt_pos.mpr (by positivity)).ne').neg.continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = ym := by
      have hcosh : Real.cosh (ψ 0) = (B - 1) / A := by
        dsimp only [ψ, g]
        rw [cosh_two_mul_arsinh, Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
          sub_zero, Real.sqrt_one, div_one, mul_one, hcy_sq]
        field_simp [hAp.ne']; ring
      have hnn : 0 ≤ ψ 0 := by
        dsimp only [ψ, g]
        rw [Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one,
          div_one, mul_one]
        exact mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr hcy_pos.le)
      calc ψ 0 = Real.arcosh (Real.cosh (ψ 0)) := (Real.arcosh_cosh hnn).symm
        _ = ym := by rw [hcosh]
    have hψpi : ψ (π / 2) = 0 := by
      dsimp only [ψ, g]
      rw [Real.cos_pi_div_two, mul_zero, zero_div, Real.arsinh_zero, mul_zero]
    rw [hψ0, hψpi, intervalIntegral.integral_symm 0 ym] at hch
    have hneg_eq : ∫ y in (0 : ℝ)..ym, F y = -∫ φ in (0 : ℝ)..π / 2, ψ' φ • (F ∘ ψ) φ := by
      rw [hch, neg_neg]
    change ∫ y in (0 : ℝ)..ym, F y = _
    rw [hneg_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hrad : (B - A * Real.cosh (ψ φ)) ^ 2 - 1 =
        4 * (B - A - 1) * (B - A + 1) * Real.sin φ ^ 2 /
          ((B - A + 1) ^ 2 * (1 - mim * Real.sin φ ^ 2) ^ 2) := by
      dsimp only [ψ, g]
      rw [cosh_two_mul_arsinh, div_pow, mul_pow, hcy_sq, Real.sq_sqrt (hns_pos φ).le,
        Real.cos_sq' φ]
      have hden_eq : (A - B - 1) * (1 - mim * Real.sin φ ^ 2) =
          (A - B - 1) - (A - B + 1) * Real.sin φ ^ 2 := by
        dsimp only [mim]; field_simp [hd1_ne]
      exact alpha_im_hrad_alg A B (Real.sin φ ^ 2) (1 - mim * Real.sin φ ^ 2)
        hAp.ne' hBmAp1.ne' (hns_pos φ).ne' hden_eq
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hF_eval : F (ψ φ) =
        2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ /
          ((B - A + 1) * (1 - mim * Real.sin φ ^ 2)) := by
      dsimp only [F]
      have hsq_num : 4 * (B - A - 1) * (B - A + 1) * Real.sin φ ^ 2 =
          (2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hBmA1.le hBmAp1.le)]; ring
      have hden_pos : 0 < (B - A + 1) * (1 - mim * Real.sin φ ^ 2) :=
        mul_pos hBmAp1 (hns_pos φ)
      rw [hrad, hsq_num, show ((B - A + 1) ^ 2 * (1 - mim * Real.sin φ ^ 2) ^ 2) =
          ((B - A + 1) * (1 - mim * Real.sin φ ^ 2)) ^ 2 by ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq hden_pos.le]
    have h1g2_sqrt : √(1 + g φ ^ 2) =
        D * √(1 - ka2 * Real.sin φ ^ 2) /
          (√(2 * A * (B - A + 1)) * √(1 - mim * Real.sin φ ^ 2)) := by
      rw [h1g2 φ, Real.sqrt_div (mul_nonneg (sq_nonneg D) (hks_pos φ).le),
        Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD_pos.le,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * A * (B - A + 1))]
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    rw [neg_mul, neg_neg, h1g2_sqrt]
    have h1mm : 1 - mim = 2 / (B - A + 1) := by
      dsimp only [mim]; field_simp [hd1_ne, hBmAp1.ne']; ring
    have hcoeff : 2 * cy * (2 / (B - A + 1)) * √(2 * A * (B - A + 1)) *
        (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1) =
        8 * (B - A - 1) / (B - A + 1) := by
      have h1 : cy * √(2 * A * (B - A + 1)) = √(B - A - 1) * √(B - A + 1) := by
        dsimp only [cy]
        rw [Real.sqrt_div hBmA1.le (2 * A),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * A) (B - A + 1)]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * A)).ne']
      have h2 : √((B - A - 1) * (B - A + 1)) = √(B - A - 1) * √(B - A + 1) :=
        Real.sqrt_mul hBmA1.le (B - A + 1)
      calc 2 * cy * (2 / (B - A + 1)) * √(2 * A * (B - A + 1)) *
            (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1)
          = 8 * (cy * √(2 * A * (B - A + 1))) * √((B - A - 1) * (B - A + 1)) /
              (B - A + 1) ^ 2 := by field_simp [hBmAp1.ne']; ring
        _ = 8 * (√(B - A - 1) * √(B - A + 1)) * (√(B - A - 1) * √(B - A + 1)) /
              (B - A + 1) ^ 2 := by rw [h1, h2]
        _ = 8 * (√(B - A - 1) ^ 2) * (√(B - A + 1) ^ 2) / (B - A + 1) ^ 2 := by ring
        _ = 8 * (B - A - 1) * (B - A + 1) / (B - A + 1) ^ 2 := by
            rw [Real.sq_sqrt hBmA1.le, Real.sq_sqrt hBmAp1.le]
        _ = 8 * (B - A - 1) / (B - A + 1) := by field_simp [hBmAp1.ne']
    have hns_ne : 1 - mim * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
    have hns_rt_ne : √(1 - mim * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hns_pos φ)).ne'
    have hks_ne : √(1 - ka2 * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    have h2A_ne : √(2 * A * (B - A + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by positivity) hBmAp1)).ne'
    have hden_simp : (1 - mim * Real.sin φ ^ 2) * √(1 - mim * Real.sin φ ^ 2) *
          (D * √(1 - ka2 * Real.sin φ ^ 2) /
            (√(2 * A * (B - A + 1)) * √(1 - mim * Real.sin φ ^ 2))) =
        (1 - mim * Real.sin φ ^ 2) * D * √(1 - ka2 * Real.sin φ ^ 2) /
          √(2 * A * (B - A + 1)) := by
      field_simp [hns_rt_ne, h2A_ne]
    rw [h1mm, hden_simp]
    calc 2 * cy * (2 / (B - A + 1)) * Real.sin φ /
          ((1 - mim * Real.sin φ ^ 2) * D * √(1 - ka2 * Real.sin φ ^ 2) /
            √(2 * A * (B - A + 1))) *
          (2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ /
            ((B - A + 1) * (1 - mim * Real.sin φ ^ 2)))
        = (2 * cy * (2 / (B - A + 1)) * √(2 * A * (B - A + 1)) *
            (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1)) *
            Real.sin φ ^ 2 / (D * (1 - mim * Real.sin φ ^ 2) ^ 2 *
              √(1 - ka2 * Real.sin φ ^ 2)) := by
            field_simp [hns_ne, hD_pos.ne', hks_ne, h2A_ne, hBmAp1.ne']
      _ = 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 /
            ((1 - mim * Real.sin φ ^ 2) ^ 2 * √(1 - ka2 * Real.sin φ ^ 2)) := by
            rw [hcoeff]
            field_simp [hBmAp1.ne', hD_pos.ne', hns_ne, hks_ne]
  set gE : ℝ → ℝ := fun φ ↦ (1 - ka2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - ka2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - mim * Real.sin φ ^ 2)⁻¹ * (1 - ka2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hmim_lt hka2_lt
  let H' : ℝ → ℝ := fun φ ↦
    ((A - B + 1) * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) *
      (1 - ka2 * Real.sin φ ^ 2) * (1 - mim * Real.sin φ ^ 2) -
      ka2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - mim * Real.sin φ ^ 2) +
      2 * mim * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ka2 * Real.sin φ ^ 2)) /
      ((1 - mim * Real.sin φ ^ 2) ^ 2 * √(1 - ka2 * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - mim * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero ((A - B + 1) * (A + B - 1) / D) mim ka2 hns_pos hks_pos
  have hid : (fun φ ↦ 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 /
      ((1 - mim * Real.sin φ ^ 2) ^ 2 * √(1 - ka2 * Real.sin φ ^ 2))) =
      fun φ ↦ (-(D * gE φ) + 2 * (A - B - 1) / D * gK φ + 4 * B / D * gPi φ) - H' φ := by
    ext φ
    have hident := nfp_tails_alpha_im_ftc_identity A B φ hd1_ne hBmAp1.ne' hD2.ne'
      (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - ka2 * Real.sin φ ^ 2) =
        (1 - ka2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - ka2 * Real.sin φ ^ 2))⁻¹ =
        (1 - ka2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) := Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - ka2 * Real.sin φ ^ 2) ^ 2 = 1 - ka2 * Real.sin φ ^ 2 :=
      Real.sq_sqrt (hks_pos φ).le
    have h1_eq : -D * (1 - ka2 * Real.sin φ ^ 2) / √(1 - ka2 * Real.sin φ ^ 2) =
        -(D * √(1 - ka2 * Real.sin φ ^ 2)) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : 2 * (A - B - 1) / D / √(1 - ka2 * Real.sin φ ^ 2) =
        2 * (A - B - 1) / D * (√(1 - ka2 * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 4 * B / D / ((1 - mim * Real.sin φ ^ 2) * √(1 - ka2 * Real.sin φ ^ 2)) =
        4 * B / D * ((1 - mim * Real.sin φ ^ 2)⁻¹ * (√(1 - ka2 * Real.sin φ ^ 2))⁻¹) := by
      field_simp [hD_pos.ne', (hns_pos φ).ne', (Real.sqrt_pos.mpr (hks_pos φ)).ne']
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ -(D * gE φ)) volume 0 (π / 2) :=
    ((hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _).neg
  have hi2 : IntervalIntegrable (fun φ ↦ 2 * (A - B - 1) / D * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ 4 * B / D * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [hsub_eq, hid, intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hH_int, hH0, sub_zero,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc ka := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hka2_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK ka := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hka2_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic ka mim := by
    rw [← Real.ellipticPiParam_eq_legendrePic hka2_pos.le, Real.ellipticPiParam_def]
  rw [hE, hK, hPi]

private lemma nfp_tails_beta_im_ftc_identity (A B φ : ℝ)
    (hden2 : B - A + 1 ≠ 0) (hden : B ^ 2 - (A - 1) ^ 2 ≠ 0)
    (h1nx : 1 - (2 / (B - A + 1)) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - (4 * A / (B ^ 2 - (A - 1) ^ 2)) * Real.sin φ ^ 2) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let ntb := 2 / (B - A + 1)
    let kt2 := 4 * A / (B ^ 2 - (A - 1) ^ 2)
    let sqr := √(1 - kt2 * Real.sin φ ^ 2)
    8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 * Real.cos φ ^ 2 /
        ((1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) =
      (-D * (1 - kt2 * Real.sin φ ^ 2) / sqr -
        (A - B - 1) * (A - B + 1) / D / sqr -
        2 * B * (A - B + 1) / D / ((1 - ntb * Real.sin φ ^ 2) * sqr)) +
      (2 * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - ntb * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ntb * Real.sin φ ^ 2) +
        2 * ntb * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro D ntb kt2 sqr
  rcases le_or_gt (B ^ 2 - (A - 1) ^ 2) 0 with hle | hD2_pos
  · have hD0 : √(B ^ 2 - (A - 1) ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    change _ = _
    dsimp only [D]
    rw [hD0]
    simp
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
  have hD2 : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2_pos.le
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcos2]
  have hCD_ne : D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hden2) (pow_ne_zero 2 h1nx)) hsqr_ne
  have h1 : 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) /
      ((1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) =
      (8 * (B - A - 1) * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2)) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    field_simp [hden2, hD_ne, h1nx, hsqr_ne]
  have ha : -D * (1 - kt2 * Real.sin φ ^ 2) / sqr =
      ((B - A + 1) * (-(B ^ 2 - (A - 1) ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - ntb * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hCD_ne]
    calc -D * (1 - kt2 * Real.sin φ ^ 2) *
          (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr)
        = (B - A + 1) * (-(D ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
            (1 - ntb * Real.sin φ ^ 2) ^ 2) * sqr := by ring
      _ = _ := by rw [hD2]
  have hb : (A - B - 1) * (A - B + 1) / D / sqr =
      ((B - A + 1) * ((A - B - 1) * (A - B + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2)) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne hsqr_ne) hCD_ne]; ring
  have hc : 2 * B * (A - B + 1) / D / ((1 - ntb * Real.sin φ ^ 2) * sqr) =
      ((B - A + 1) * (2 * B * (A - B + 1) * (1 - ntb * Real.sin φ ^ 2))) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hD_ne (mul_ne_zero h1nx hsqr_ne)) hCD_ne]; ring
  have hd : (2 * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - ntb * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) +
        2 * ntb * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * (2 * (A + B - 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - ntb * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) +
        2 * ntb * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero hD_ne (mul_ne_zero (pow_ne_zero 2 h1nx) hsqr_ne)) hCD_ne]
    ring
  have h2 : (-D * (1 - kt2 * Real.sin φ ^ 2) / sqr -
        (A - B - 1) * (A - B + 1) / D / sqr -
        2 * B * (A - B + 1) / D / ((1 - ntb * Real.sin φ ^ 2) * sqr)) +
      (2 * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - ntb * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) +
        2 * ntb * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr)) =
      ((B - A + 1) * (-(B ^ 2 - (A - 1) ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
          (1 - ntb * Real.sin φ ^ 2) ^ 2 -
        (A - B - 1) * (A - B + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 -
        2 * B * (A - B + 1) * (1 - ntb * Real.sin φ ^ 2) +
        2 * (A + B - 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
          (1 - ntb * Real.sin φ ^ 2) -
          kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) +
          2 * ntb * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)))) /
        (D * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  dsimp only [ntb, kt2]
  field_simp [hden2, hden]
  ring

/-- Imaginary $\beta$-segment in the positive-`A, B` tail no-fold (`NFP-t`) regime
(`0 < A`, `A < B - 1`):
`∫ y in arcosh((B - 1)/A)..arcosh((B + 1)/A), √(1 - (B - A cosh y)²) dy =`
`  -D E(κ_t) - (A - B - 1)(A - B + 1)/D K(κ_t) - 2 B (A - B + 1)/D Π(2 / (B - A + 1), κ_t)`,
where `D = √(B² - (A - 1)²)` and `κ_t = √(4 A / D²) ∈ (0, 1)`. -/
theorem rsjNfpTailsBetaImag_eq_legendre {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let kt := √(4 * A / (B ^ 2 - (A - 1) ^ 2))
    let ntb := 2 / (B - A + 1)
    ∫ y in Real.arcosh ((B - 1) / A)..Real.arcosh ((B + 1) / A),
        Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
      -(D * TauCeti.Real.legendreEc kt) -
        (A - B - 1) * (A - B + 1) / D * TauCeti.Real.legendreK kt -
        2 * B * (A - B + 1) / D * TauCeti.Real.legendrePic kt ntb := by
  intro D kt ntb
  obtain ⟨_, hBmA1, hBmAp1, _, _, hD2, _⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hp := nfpTails_params_bounds hAp hAB
  set kt2 : ℝ := 4 * A / (B ^ 2 - (A - 1) ^ 2)
  have hkt2_pos : 0 < kt2 := hp.1.1
  have hkt2_lt : kt2 < 1 := hp.1.2
  have hntb_lt : ntb < 1 := hp.2.2.2.2.2
  have hks_pos : ∀ φ : ℝ, 0 < 1 - kt2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkt2_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - ntb * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hntb_lt
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2
  have hD2_sq : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2.le
  set ym : ℝ := Real.arcosh ((B - 1) / A)
  set yp : ℝ := Real.arcosh ((B + 1) / A)
  set cy : ℝ := √((B - A - 1) / (2 * A))
  have hcy_pos : 0 < cy := Real.sqrt_pos.mpr (div_pos hBmA1 (by positivity))
  have hcy_sq : cy ^ 2 = (B - A - 1) / (2 * A) := Real.sq_sqrt (div_nonneg hBmA1.le (by positivity))
  have hsub_eq : ∫ y in ym..yp, Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
      ∫ φ in (0 : ℝ)..π / 2,
        8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 * Real.cos φ ^ 2 /
          ((1 - ntb * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2)) := by
    let g : ℝ → ℝ := fun φ ↦ cy / √(1 - ntb * Real.sin φ ^ 2)
    let ψ : ℝ → ℝ := fun φ ↦ 2 * Real.arsinh (g φ)
    let F : ℝ → ℝ := fun y ↦ Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)
    have h1g2 : ∀ φ : ℝ,
        1 + g φ ^ 2 = D ^ 2 * (1 - kt2 * Real.sin φ ^ 2) /
          (2 * A * (B - A + 1) * (1 - ntb * Real.sin φ ^ 2)) := fun φ ↦ by
      dsimp only [g]
      rw [div_pow, hcy_sq, Real.sq_sqrt (hns_pos φ).le, hD2_sq]
      have h1ntb : 1 - ntb * Real.sin φ ^ 2 =
          ((B - A + 1) - 2 * Real.sin φ ^ 2) / (B - A + 1) := by
        dsimp only [ntb]; field_simp [hBmAp1.ne']
      have hnum_ne : (B - A + 1) - 2 * Real.sin φ ^ 2 ≠ 0 := by
        intro heq
        apply (hns_pos φ).ne'
        rw [h1ntb, heq, zero_div]
      rw [h1ntb]
      dsimp only [kt2]
      field_simp [hnum_ne, hAp.ne', hBmAp1.ne', hD2.ne']
      ring
    have hg_deriv : ∀ φ : ℝ, HasDerivAt g
        (cy * ntb * Real.sin φ * Real.cos φ /
          ((1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2))) φ := fun φ ↦ by
      have hns_d : HasDerivAt (fun x ↦ 1 - ntb * Real.sin x ^ 2)
          (-(2 * ntb * Real.sin φ * Real.cos φ)) φ := by
        have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
          ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
        exact ((hsin2.const_mul ntb).const_sub 1).congr_deriv (by ring)
      have hden := hns_d.sqrt (hns_pos φ).ne'
      refine ((hden.inv (Real.sqrt_pos.mpr (hns_pos φ)).ne').const_mul cy).congr_deriv ?_
      have hrt_pos : 0 < √(1 - ntb * Real.sin φ ^ 2) := Real.sqrt_pos.mpr (hns_pos φ)
      have hden1_ne : √(1 - ntb * Real.sin φ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hrt_pos.ne'
      have hden2_ne : (1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2) ≠ 0 :=
        mul_ne_zero (hns_pos φ).ne' hrt_pos.ne'
      rw [mul_div_assoc', div_eq_div_iff hden1_ne hden2_ne]
      calc cy * (-(-(2 * ntb * Real.sin φ * Real.cos φ) / (2 * √(1 - ntb * Real.sin φ ^ 2)))) *
            ((1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2))
          = cy * (ntb * Real.sin φ * Real.cos φ) * (1 - ntb * Real.sin φ ^ 2) := by
            field_simp [hrt_pos.ne']
        _ = cy * ntb * Real.sin φ * Real.cos φ * √(1 - ntb * Real.sin φ ^ 2) ^ 2 := by
            have hrt2 : √(1 - ntb * Real.sin φ ^ 2) ^ 2 = 1 - ntb * Real.sin φ ^ 2 :=
              Real.sq_sqrt (hns_pos φ).le
            rw [hrt2]
            ring
    let ψ' : ℝ → ℝ := fun φ ↦
      2 * cy * ntb * Real.sin φ * Real.cos φ /
        ((1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2) * √(1 + g φ ^ 2))
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      refine (hasDerivAt_two_mul_arsinh (g' := fun x ↦
        cy * ntb * Real.sin x * Real.cos x /
          ((1 - ntb * Real.sin x ^ 2) * √(1 - ntb * Real.sin x ^ 2)))
        (hg_deriv φ)).congr_deriv ?_
      dsimp only [ψ']
      field_simp [(hns_pos φ).ne', (Real.sqrt_pos.mpr (hns_pos φ)).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 + g φ ^ 2)).ne']
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      have hcont_g : Continuous g :=
        continuous_const.div (Continuous.sqrt (by fun_prop))
          fun φ ↦ (Real.sqrt_pos.mpr (hns_pos φ)).ne'
      have hcont_den : Continuous fun φ ↦
          (1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2) * √(1 + g φ ^ 2) :=
        (((by fun_prop : Continuous fun φ ↦ 1 - ntb * Real.sin φ ^ 2).mul
          (Continuous.sqrt (by fun_prop)))).mul (Continuous.sqrt (by fun_prop))
      refine (((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).div hcont_den
        fun φ ↦ mul_ne_zero (mul_ne_zero (hns_pos φ).ne'
          (Real.sqrt_pos.mpr (hns_pos φ)).ne') (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = ym := by
      have hcosh : Real.cosh (ψ 0) = (B - 1) / A := by
        dsimp only [ψ, g]
        rw [cosh_two_mul_arsinh, Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
          Real.sqrt_one, div_one, hcy_sq]
        field_simp [hAp.ne']; ring
      have hnn : 0 ≤ ψ 0 := by
        dsimp only [ψ, g]
        rw [Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one, div_one]
        exact mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr hcy_pos.le)
      calc ψ 0 = Real.arcosh (Real.cosh (ψ 0)) := (Real.arcosh_cosh hnn).symm
        _ = ym := by rw [hcosh]
    have hψpi : ψ (π / 2) = yp := by
      have hcosh : Real.cosh (ψ (π / 2)) = (B + 1) / A := by
        dsimp only [ψ, g]
        have hns_pi : 0 < 1 - ntb := by simpa using hns_pos (π / 2)
        have h1ntb : 1 - ntb = (B - A - 1) / (B - A + 1) := by
          dsimp only [ntb]; field_simp [hBmAp1.ne']; ring
        rw [cosh_two_mul_arsinh, Real.sin_pi_div_two, one_pow, mul_one, div_pow, hcy_sq,
          Real.sq_sqrt hns_pi.le, h1ntb]
        field_simp [hBmAp1.ne', hBmA1.ne', hAp.ne']
        ring
      have hnn : 0 ≤ ψ (π / 2) := by
        dsimp only [ψ, g]
        exact mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr
          (div_nonneg hcy_pos.le (Real.sqrt_nonneg _)))
      calc ψ (π / 2) = Real.arcosh (Real.cosh (ψ (π / 2))) := (Real.arcosh_cosh hnn).symm
        _ = yp := by rw [hcosh]
    rw [hψ0, hψpi] at hch
    change ∫ y in ym..yp, F y = _
    rw [← hch]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hrad : 1 - (B - A * Real.cosh (ψ φ)) ^ 2 =
        4 * (B - A - 1) * (B - A + 1) * Real.sin φ ^ 2 * Real.cos φ ^ 2 /
          ((B - A + 1) ^ 2 * (1 - ntb * Real.sin φ ^ 2) ^ 2) := by
      have h1_ne : 1 - ntb * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
      have hcos_eq : Real.cosh (ψ φ) =
          (1 - ntb * Real.sin φ ^ 2 + 2 * cy ^ 2) / (1 - ntb * Real.sin φ ^ 2) := by
        dsimp only [ψ, g]
        rw [cosh_two_mul_arsinh, div_pow, Real.sq_sqrt (hns_pos φ).le]
        field_simp [h1_ne]
      have hnum : B - A * Real.cosh (ψ φ) =
          (B * (1 - ntb * Real.sin φ ^ 2) - A * (1 - ntb * Real.sin φ ^ 2 + 2 * cy ^ 2)) /
            (1 - ntb * Real.sin φ ^ 2) := by
        rw [hcos_eq]; field_simp [h1_ne]
      rw [hnum, div_pow, one_sub_div (pow_ne_zero 2 h1_ne), hcy_sq]
      dsimp only [ntb]
      rw [Real.cos_sq' φ]
      field_simp [hBmAp1.ne', hAp.ne']
      ring
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
    have hF_eval : F (ψ φ) =
        2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ * Real.cos φ /
          ((B - A + 1) * (1 - ntb * Real.sin φ ^ 2)) := by
      dsimp only [F]
      have hsq_num : 4 * (B - A - 1) * (B - A + 1) * Real.sin φ ^ 2 * Real.cos φ ^ 2 =
          (2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ * Real.cos φ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hBmA1.le hBmAp1.le)]; ring
      have hden_pos : 0 < (B - A + 1) * (1 - ntb * Real.sin φ ^ 2) :=
        mul_pos hBmAp1 (hns_pos φ)
      rw [hrad, hsq_num, show ((B - A + 1) ^ 2 * (1 - ntb * Real.sin φ ^ 2) ^ 2) =
          ((B - A + 1) * (1 - ntb * Real.sin φ ^ 2)) ^ 2 by ring,
        Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          hsin_nn) hcos_nn),
        Real.sqrt_sq hden_pos.le]
    have h1g2_sqrt : √(1 + g φ ^ 2) =
        D * √(1 - kt2 * Real.sin φ ^ 2) /
          (√(2 * A * (B - A + 1)) * √(1 - ntb * Real.sin φ ^ 2)) := by
      rw [h1g2 φ, Real.sqrt_div (mul_nonneg (sq_nonneg D) (hks_pos φ).le),
        Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD_pos.le,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * A * (B - A + 1))]
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    rw [h1g2_sqrt]
    have hcoeff : 2 * cy * ntb * √(2 * A * (B - A + 1)) *
        (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1) =
        8 * (B - A - 1) / (B - A + 1) := by
      have h1 : cy * √(2 * A * (B - A + 1)) = √(B - A - 1) * √(B - A + 1) := by
        dsimp only [cy]
        rw [Real.sqrt_div hBmA1.le (2 * A),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * A) (B - A + 1)]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * A)).ne']
      have h2 : √((B - A - 1) * (B - A + 1)) = √(B - A - 1) * √(B - A + 1) :=
        Real.sqrt_mul hBmA1.le (B - A + 1)
      dsimp only [ntb]
      calc 2 * cy * (2 / (B - A + 1)) * √(2 * A * (B - A + 1)) *
            (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1)
          = 8 * (cy * √(2 * A * (B - A + 1))) * √((B - A - 1) * (B - A + 1)) /
              (B - A + 1) ^ 2 := by field_simp [hBmAp1.ne']; ring
        _ = 8 * (√(B - A - 1) * √(B - A + 1)) * (√(B - A - 1) * √(B - A + 1)) /
              (B - A + 1) ^ 2 := by rw [h1, h2]
        _ = 8 * (√(B - A - 1) ^ 2) * (√(B - A + 1) ^ 2) / (B - A + 1) ^ 2 := by ring
        _ = 8 * (B - A - 1) * (B - A + 1) / (B - A + 1) ^ 2 := by
            rw [Real.sq_sqrt hBmA1.le, Real.sq_sqrt hBmAp1.le]
        _ = 8 * (B - A - 1) / (B - A + 1) := by field_simp [hBmAp1.ne']
    have hns_ne : 1 - ntb * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
    have hns_rt_ne : √(1 - ntb * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hns_pos φ)).ne'
    have hks_ne : √(1 - kt2 * Real.sin φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    have h2A_ne : √(2 * A * (B - A + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by positivity) hBmAp1)).ne'
    have hden_simp : (1 - ntb * Real.sin φ ^ 2) * √(1 - ntb * Real.sin φ ^ 2) *
          (D * √(1 - kt2 * Real.sin φ ^ 2) /
            (√(2 * A * (B - A + 1)) * √(1 - ntb * Real.sin φ ^ 2))) =
        (1 - ntb * Real.sin φ ^ 2) * D * √(1 - kt2 * Real.sin φ ^ 2) /
          √(2 * A * (B - A + 1)) := by
      field_simp [hns_rt_ne, h2A_ne]
    rw [hden_simp]
    calc 2 * cy * ntb * Real.sin φ * Real.cos φ /
          ((1 - ntb * Real.sin φ ^ 2) * D * √(1 - kt2 * Real.sin φ ^ 2) /
            √(2 * A * (B - A + 1))) *
          (2 * √((B - A - 1) * (B - A + 1)) * Real.sin φ * Real.cos φ /
            ((B - A + 1) * (1 - ntb * Real.sin φ ^ 2)))
        = (2 * cy * ntb * √(2 * A * (B - A + 1)) *
            (2 * √((B - A - 1) * (B - A + 1))) / (B - A + 1)) *
            Real.sin φ ^ 2 * Real.cos φ ^ 2 /
              (D * (1 - ntb * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2)) := by
            field_simp [hns_ne, hD_pos.ne', hks_ne, h2A_ne, hBmAp1.ne']
      _ = 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 * Real.cos φ ^ 2 /
            ((1 - ntb * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2)) := by
            rw [hcoeff]
            field_simp [hBmAp1.ne', hD_pos.ne', hns_ne, hks_ne]
  set gE : ℝ → ℝ := fun φ ↦ (1 - kt2 * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - ntb * Real.sin φ ^ 2)⁻¹ * (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hntb_lt hkt2_lt
  let H' : ℝ → ℝ := fun φ ↦
    (2 * (A + B - 1) / D) * (((1 - 2 * Real.sin φ ^ 2) *
      (1 - kt2 * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) -
      kt2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - ntb * Real.sin φ ^ 2) +
      2 * ntb * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
      ((1 - ntb * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - ntb * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero (2 * (A + B - 1) / D) ntb kt2 hns_pos hks_pos
  have hid : (fun φ ↦ 8 * (B - A - 1) / ((B - A + 1) * D) * Real.sin φ ^ 2 * Real.cos φ ^ 2 /
      ((1 - ntb * Real.sin φ ^ 2) ^ 2 * √(1 - kt2 * Real.sin φ ^ 2))) =
      fun φ ↦ (-(D * gE φ) - (A - B - 1) * (A - B + 1) / D * gK φ -
        2 * B * (A - B + 1) / D * gPi φ) + H' φ := by
    ext φ
    have hident := nfp_tails_beta_im_ftc_identity A B φ hBmAp1.ne' hD2.ne'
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
    have h1_eq : -D * (1 - kt2 * Real.sin φ ^ 2) / √(1 - kt2 * Real.sin φ ^ 2) =
        -(D * √(1 - kt2 * Real.sin φ ^ 2)) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : (A - B - 1) * (A - B + 1) / D / √(1 - kt2 * Real.sin φ ^ 2) =
        (A - B - 1) * (A - B + 1) / D * (√(1 - kt2 * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : 2 * B * (A - B + 1) / D /
        ((1 - ntb * Real.sin φ ^ 2) * √(1 - kt2 * Real.sin φ ^ 2)) =
        2 * B * (A - B + 1) / D *
          ((1 - ntb * Real.sin φ ^ 2)⁻¹ * (√(1 - kt2 * Real.sin φ ^ 2))⁻¹) := by
      field_simp [hD_pos.ne', (hns_pos φ).ne', (Real.sqrt_pos.mpr (hks_pos φ)).ne']
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ -(D * gE φ)) volume 0 (π / 2) :=
    ((hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _).neg
  have hi2 : IntervalIntegrable
      (fun φ ↦ (A - B - 1) * (A - B + 1) / D * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable
      (fun φ ↦ 2 * B * (A - B + 1) / D * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hneg_E : ∫ φ in (0 : ℝ)..π / 2, -(D * gE φ) = -(D * ∫ φ in (0 : ℝ)..π / 2, gE φ) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hsub_eq, hid, intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hH_int, hH0, add_zero,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    hneg_E, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kt := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hkt2_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kt := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hkt2_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = TauCeti.Real.legendrePic kt ntb := by
    rw [← Real.ellipticPiParam_eq_legendrePic hkt2_pos.le, Real.ellipticPiParam_def]
  rw [hE, hK, hPi]

end Papers.arxiv_2608_00579

end
