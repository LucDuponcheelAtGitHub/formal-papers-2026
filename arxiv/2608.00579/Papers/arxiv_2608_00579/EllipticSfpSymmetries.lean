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
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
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
import Papers.arxiv_2608_00579.EllipticCycleIntegrals
import Papers.arxiv_2608_00579.EllipticSfpIntegrals
import Papers.arxiv_2608_00579.EllipticWeierstrass
import Papers.arxiv_2608_00579.ErrataAndWitnesses
import Papers.arxiv_2608_00579.SfpModifiedPhase
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# SFP Imaginary $\beta$-Integral, Dehn-Twist Continuation & `B < 0`/`A < 0` Cycle Symmetries

This module develops the single-fold and symmetry cycle evaluations from Section 2.4 and Appendices
D–E of `main.tex` (`arXiv:2608.00579v3`):

1. **SFP imaginary $\beta$-integral & Dehn-twist specialization** (`main.tex:937–954, 1050`):
   - `rsjSfpBetaImagPart_eq_legendre`: exact Legendre closed form for `rsjSfpBetaImagPart`
     in the `A > 0, B > 0` SFP regime;
   - `rsjSfp_ellipticPi_complement`: complementary third-kind identity relating
     `Π(-(A + B - 1)/2, (k')²)` and `Π(-(1 + B - A)/(2A), (k')²)`;
   - `rsjSFP_dehnTwist_specialization`: RSJ Dehn-twist specialization on `k_β = √(rsjKBetaSq A B)`
     matching `rsjBetaRealSFP_eq_legendre` (real part) and `rsjHalfAlphaIntegral_SFP_eq_tDual`
     (imaginary part).
2. **SFP `B < 0` & `A < 0` cycle symmetries** (`main.tex:341, 357`):
   - `rsjFoldPlus_neg_B`, `rsjFoldMinus_neg_B`, `rsjSFP_neg_B_cycle_reductions`,
     `rsjSFP_neg_B_modified_phase_identity`: exact `B ↦ -B` (`τ ↦ π - τ`, `τ₋ ↔ τ₊`)
     reductions;
   - `rsjTwoFold_neg_A_cycle_reductions`, `rsjSFP_neg_A_cycle_reductions`: exact `A ↦ -A`
     (`τ ↦ π - τ`) `2FP` and `SFP` cycle reductions.

## Source correspondence

* `main.tex` (§2.4 lines 341, 357; Appendix D lines 937–1017;
  Appendix E line 1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Exact Legendre form of `rsjSfpBetaImagPart` & RSJ Dehn-twist specialization -/

private lemma sfp_beta_im_ftc_integrand_identity (A B φ : ℝ)
    (hAp : 0 < A) (h1nx : 1 - (-(1 + B - A) / (2 * A)) * Real.sin φ ^ 2 ≠ 0)
    (hks : 0 < 1 - rsjKTildeSq A B * Real.sin φ ^ 2) :
    let nim := -(1 + B - A) / (2 * A)
    let kt2 := rsjKTildeSq A B
    let sqr := √(1 - kt2 * Real.sin φ ^ 2)
    (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 * √(1 - kt2 * Real.sin φ ^ 2) /
        (1 - nim * Real.sin φ ^ 2) ^ 2 =
      (-2 * √A * (1 - kt2 * Real.sin φ ^ 2) / sqr -
        (B - 1) * (A + B + 1) / √A / sqr +
        B * (A + B + 1) / √A / ((1 - nim * Real.sin φ ^ 2) * sqr)) +
      ((A - B - 1) / √A) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - nim * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - nim * Real.sin φ ^ 2) +
        2 * nim * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - nim * Real.sin φ ^ 2) ^ 2 * sqr)) := by
  intro nim kt2 sqr
  have hsqr_ne : sqr ≠ 0 := (Real.sqrt_pos.mpr hks).ne'
  have hsqr2 : sqr ^ 2 = 1 - kt2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  have hAp_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
  have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
  rw [hcos2]
  have h1nx_val : 1 - nim * Real.sin φ ^ 2 ≠ 0 := h1nx
  have hD_ne : (A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hAp.ne' hAp_ne) (pow_ne_zero 2 h1nx_val)) hsqr_ne
  have h1 : (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 * sqr /
      (1 - nim * Real.sin φ ^ 2) ^ 2 =
      ((1 + B - A) * (A + B + 1) * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1nx_val) hD_ne]
    calc (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 * sqr *
          ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr)
        = ((A * √A) / (A * √A)) * (1 + B - A) * (A + B + 1) * Real.sin φ ^ 2 *
            (sqr ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2 := by ring
      _ = 1 * (1 + B - A) * (A + B + 1) * Real.sin φ ^ 2 *
            (1 - kt2 * Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2 := by
            rw [div_self (mul_ne_zero hAp.ne' hAp_ne), hsqr2]
      _ = (1 + B - A) * (A + B + 1) * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2) *
            (1 - nim * Real.sin φ ^ 2) ^ 2 := by ring
  have ha : -2 * √A * (1 - kt2 * Real.sin φ ^ 2) / sqr =
      (-2 * A ^ 2 * (1 - kt2 * Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_eq_div_iff hsqr_ne hD_ne]
    calc -2 * √A * (1 - kt2 * Real.sin φ ^ 2) * ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr)
        = -2 * A * (√A ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
            (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr := by ring
      _ = -2 * A ^ 2 * (1 - kt2 * Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr := by
          rw [hsqA]; ring
  have hb : (B - 1) * (A + B + 1) / √A / sqr =
      (A * (B - 1) * (A + B + 1) * (1 - nim * Real.sin φ ^ 2) ^ 2) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hAp_ne hsqr_ne) hD_ne]; ring
  have hc : B * (A + B + 1) / √A / ((1 - nim * Real.sin φ ^ 2) * sqr) =
      (A * B * (A + B + 1) * (1 - nim * Real.sin φ ^ 2)) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hAp_ne (mul_ne_zero h1nx_val hsqr_ne)) hD_ne]; ring
  have hd : ((A - B - 1) / √A) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - nim * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) +
        2 * nim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - nim * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (A * (A - B - 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - nim * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) +
        2 * nim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2))) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero hAp_ne (mul_ne_zero (pow_ne_zero 2 h1nx_val) hsqr_ne)) hD_ne]; ring
  have h2 : (-2 * √A * (1 - kt2 * Real.sin φ ^ 2) / sqr -
        (B - 1) * (A + B + 1) / √A / sqr +
        B * (A + B + 1) / √A / ((1 - nim * Real.sin φ ^ 2) * sqr)) +
      ((A - B - 1) / √A) * (((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
        (1 - nim * Real.sin φ ^ 2) -
        kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) +
        2 * nim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2)) /
        ((1 - nim * Real.sin φ ^ 2) ^ 2 * sqr)) =
      (-2 * A ^ 2 * (1 - kt2 * Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2 -
        A * (B - 1) * (A + B + 1) * (1 - nim * Real.sin φ ^ 2) ^ 2 +
        A * B * (A + B + 1) * (1 - nim * Real.sin φ ^ 2) +
        A * (A - B - 1) * ((1 - 2 * Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2) *
          (1 - nim * Real.sin φ ^ 2) -
          kt2 * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - nim * Real.sin φ ^ 2) +
          2 * nim * Real.sin φ ^ 2 * (1 - Real.sin φ ^ 2) * (1 - kt2 * Real.sin φ ^ 2))) /
        ((A * √A) * (1 - nim * Real.sin φ ^ 2) ^ 2 * sqr) := by
    rw [ha, hb, hc, hd]; ring
  rw [h1, h2]
  congr 1
  dsimp only [nim, kt2]
  rw [rsjKTildeSq_apply]
  field_simp [hAp.ne']
  ring

/-- Closed form of the positive-`A, B` single-fold imaginary $\beta$-cycle action integral
`rsjSfpBetaImagPart` in terms of complete Legendre integrals at `k' = √(rsjKTildeSq A B)`
and `n_im = -(1 + B - A) / (2 A) < 0 < 1` (`main.tex:937–955, 1050`):
`rsjSfpBetaImagPart A B = 2 √A E(k') + (B - 1)(A + B + 1)/√A K(k') - B(A + B + 1)/√A Π(n_im, k')`.
-/
theorem rsjSfpBetaImagPart_eq_legendre {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let kt := √(rsjKTildeSq A B)
    let nim := -(1 + B - A) / (2 * A)
    rsjSfpBetaImagPart A B =
      2 * √A * TauCeti.Real.legendreEc kt +
        (B - 1) * (A + B + 1) / √A * TauCeti.Real.legendreK kt -
        B * (A + B + 1) / √A * Real.ellipticPiParam nim (rsjKTildeSq A B) := by
  intro kt nim
  obtain ⟨_, hA1B, _, _, h1BA⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hp := rsjSFP_params_bounds hAp hS
  have hkt2_pos : 0 < rsjKTildeSq A B := hp.2.1.1
  have hkt2_lt : rsjKTildeSq A B < 1 := hp.2.1.2
  have hnim_neg : nim < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr h1BA) (by positivity)
  have hnim_lt : nim < 1 := hnim_neg.trans one_pos
  have hks_pos : ∀ φ : ℝ, 0 < 1 - rsjKTildeSq A B * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkt2_lt
  have hns_pos : ∀ φ : ℝ, 0 < 1 - nim * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hnim_lt
  have hsum_pos : 0 < A + B + 1 := by linarith
  set yp : ℝ := Real.arcosh ((1 + B) / A)
  have h1BA_gt : 1 < (1 + B) / A := (one_lt_div hAp).mpr hA1B
  have hcosh_yp : Real.cosh yp = (1 + B) / A := Real.cosh_arcosh h1BA_gt.le
  set w02 : ℝ := (1 + B - A) / (A + B + 1)
  have hw02_pos : 0 < w02 := div_pos h1BA hsum_pos
  have hw02_lt : w02 < 1 := (div_lt_one hsum_pos).mpr (by linarith)
  set w0 : ℝ := √w02
  have hw0_pos : 0 < w0 := Real.sqrt_pos.mpr hw02_pos
  have hw0_sq : w0 ^ 2 = w02 := Real.sq_sqrt hw02_pos.le
  have hw0_lt : w0 < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hw02_lt)
  have hsub_eq : ∫ y in (0 : ℝ)..yp, Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) =
      ∫ φ in (0 : ℝ)..π / 2,
        (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 *
          √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - nim * Real.sin φ ^ 2) ^ 2 := by
    let w : ℝ → ℝ := fun φ ↦ w0 * Real.cos φ
    let ψ : ℝ → ℝ := fun φ ↦ Real.log ((1 + w φ) / (1 - w φ))
    let F : ℝ → ℝ := fun y ↦ Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)
    have hw_abs : ∀ φ : ℝ, |w φ| < 1 := fun φ ↦ by
      dsimp only [w]
      rw [abs_mul, abs_of_pos hw0_pos]
      exact (mul_le_of_le_one_right hw0_pos.le (Real.abs_cos_le_one φ)).trans_lt hw0_lt
    have h1mw2_eq : ∀ φ : ℝ,
        1 - w φ ^ 2 = 2 * A / (A + B + 1) * (1 - nim * Real.sin φ ^ 2) := fun φ ↦ by
      dsimp only [w, nim]
      rw [mul_pow, hw0_sq, Real.cos_sq' φ]
      dsimp only [w02]
      field_simp [hsum_pos.ne', hAp.ne']
      ring
    have h1mw2_pos : ∀ φ : ℝ, 0 < 1 - w φ ^ 2 := fun φ ↦ by
      rw [h1mw2_eq]
      exact mul_pos (div_pos (by positivity) hsum_pos) (hns_pos φ)
    have h1pw : ∀ φ : ℝ, 0 < 1 + w φ := fun φ ↦ by linarith [(abs_lt.mp (hw_abs φ)).1]
    have h1mw : ∀ φ : ℝ, 0 < 1 - w φ := fun φ ↦ by linarith [(abs_lt.mp (hw_abs φ)).2]
    let ψ' : ℝ → ℝ := fun φ ↦ -(2 * w0 * Real.sin φ) / (1 - w φ ^ 2)
    have hψ_deriv : ∀ φ ∈ [[(0 : ℝ), π / 2]], HasDerivAt ψ (ψ' φ) φ := fun φ _ ↦ by
      have hw_d : HasDerivAt w (-w0 * Real.sin φ) φ := by
        simpa using ((Real.hasDerivAt_cos φ).const_mul w0).congr_deriv (by ring)
      have hnum : HasDerivAt (fun x ↦ 1 + w x) (-w0 * Real.sin φ) φ := by
        simpa using hw_d.const_add 1
      have hden : HasDerivAt (fun x ↦ 1 - w x) (w0 * Real.sin φ) φ := by
        simpa using (hw_d.const_sub 1).congr_deriv (by ring)
      have hq : HasDerivAt (fun x ↦ (1 + w x) / (1 - w x))
          ((-w0 * Real.sin φ * (1 - w φ) - (1 + w φ) * (w0 * Real.sin φ)) /
            (1 - w φ) ^ 2) φ :=
        hnum.div hden (h1mw φ).ne'
      have hq_pos : (1 + w φ) / (1 - w φ) ≠ 0 := (div_pos (h1pw φ) (h1mw φ)).ne'
      refine (hq.log hq_pos).congr_deriv ?_
      dsimp only [ψ']
      have h1pw_ne : 1 + w φ ≠ 0 := (h1pw φ).ne'
      have h1mw_ne : 1 - w φ ≠ 0 := (h1mw φ).ne'
      have h1mw2_ne : 1 - w φ ^ 2 ≠ 0 := (h1mw2_pos φ).ne'
      rw [show 1 - w φ ^ 2 = (1 - w φ) * (1 + w φ) by ring] at h1mw2_ne ⊢
      field_simp [h1pw_ne, h1mw_ne]
      ring
    have hψ'_cont : ContinuousOn ψ' [[(0 : ℝ), π / 2]] := by
      refine (Continuous.div (Continuous.neg (continuous_const.mul Real.continuous_sin))
        (by fun_prop) fun φ ↦ (h1mw2_pos φ).ne').continuousOn
    have hF_cont : ContinuousOn F (ψ '' [[(0 : ℝ), π / 2]]) := by fun_prop
    have hch := intervalIntegral.integral_deriv_smul_comp' hψ_deriv hψ'_cont hF_cont
    have hψ0 : ψ 0 = yp := by
      have hw0_1 : Real.cosh (ψ 0) = (1 + B) / A := by
        dsimp only [ψ, w]
        rw [Real.cos_zero, mul_one, Real.cosh_eq]
        have hpos_r : 0 < (1 + w0) / (1 - w0) :=
          div_pos (by linarith [hw0_pos]) (by linarith [hw0_lt])
        rw [Real.exp_log hpos_r, Real.exp_neg, Real.exp_log hpos_r, inv_div]
        have h1w0 : 1 + w0 ≠ 0 := by linarith [hw0_pos]
        have h1mw0 : 1 - w0 ≠ 0 := by linarith [hw0_lt]
        have h1mw02 : 1 - w0 ^ 2 ≠ 0 := by linarith [hw0_lt, hw0_pos]
        have hsum_w : (1 + w0) / (1 - w0) + (1 - w0) / (1 + w0) =
            2 * (1 + w0 ^ 2) / (1 - w0 ^ 2) := by
          field_simp [h1w0, h1mw0, h1mw02]; ring
        rw [hsum_w, hw0_sq]
        dsimp only [w02]
        have hcalc : (2 * (1 + (1 + B - A) / (A + B + 1)) /
            (1 - (1 + B - A) / (A + B + 1))) / 2 = (1 + B) / A := by
          have h1 : 1 - (1 + B - A) / (A + B + 1) = 2 * A / (A + B + 1) := by
            field_simp [hsum_pos.ne']; ring
          have h2 : 1 + (1 + B - A) / (A + B + 1) = 2 * (1 + B) / (A + B + 1) := by
            field_simp [hsum_pos.ne']; ring
          rw [h1, h2]
          field_simp [hsum_pos.ne', hAp.ne']
        exact hcalc
      have h0_nn : 0 ≤ ψ 0 := by
        dsimp only [ψ, w]
        rw [Real.cos_zero, mul_one]
        exact Real.log_nonneg ((one_le_div (by linarith [hw0_lt])).mpr (by linarith [hw0_pos]))
      calc ψ 0 = Real.arcosh (Real.cosh (ψ 0)) := (Real.arcosh_cosh h0_nn).symm
        _ = yp := by rw [hw0_1]
    have hψpi : ψ (π / 2) = 0 := by
      dsimp only [ψ, w]
      simp [Real.cos_pi_div_two]
    rw [hψ0, hψpi, intervalIntegral.integral_symm 0 yp] at hch
    dsimp only [Function.comp_apply] at hch
    have hneg_eq : ∫ y in (0 : ℝ)..yp, F y = -∫ φ in (0 : ℝ)..π / 2, ψ' φ • F (ψ φ) := by
      linarith
    change ∫ y in (0 : ℝ)..yp, F y = _
    rw [hneg_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hφ
    have hcosh_ψ : Real.cosh (ψ φ) = (1 + w φ ^ 2) / (1 - w φ ^ 2) := by
      dsimp only [ψ]
      rw [Real.cosh_eq, Real.exp_log (div_pos (h1pw φ) (h1mw φ)),
        Real.exp_neg, Real.exp_log (div_pos (h1pw φ) (h1mw φ)), inv_div]
      have h1_ne : 1 + w φ ≠ 0 := (h1pw φ).ne'
      have h2_ne : 1 - w φ ≠ 0 := (h1mw φ).ne'
      have h3_ne : 1 - w φ ^ 2 ≠ 0 := (h1mw2_pos φ).ne'
      field_simp [h1_ne, h2_ne, h3_ne]
      ring
    have hrad : 1 - (B - A * Real.cosh (ψ φ)) ^ 2 =
        4 * A * (1 + B - A) / (A + B + 1) * Real.sin φ ^ 2 *
          (1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - w φ ^ 2) ^ 2 := by
      rw [hcosh_ψ]
      have hmw : 1 - w φ ^ 2 = 2 * A / (A + B + 1) * (1 - nim * Real.sin φ ^ 2) := h1mw2_eq φ
      have hpw : 1 + w φ ^ 2 = 2 - 2 * A / (A + B + 1) * (1 - nim * Real.sin φ ^ 2) := by
        linarith
      have h1_ne : (1 - w φ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (h1mw2_pos φ).ne'
      have hne : 1 - w φ ^ 2 ≠ 0 := (h1mw2_pos φ).ne'
      have hmul : 1 - (B - A * ((1 + w φ ^ 2) / (1 - w φ ^ 2))) ^ 2 =
          ((1 - w φ ^ 2) ^ 2 - (B * (1 - w φ ^ 2) - A * (1 + w φ ^ 2)) ^ 2) /
            (1 - w φ ^ 2) ^ 2 := by
        field_simp [hne]
      rw [hmul, div_eq_div_iff h1_ne h1_ne]
      congr 1
      rw [hmw, hpw]
      dsimp only [nim]
      rw [rsjKTildeSq_apply]
      field_simp [hAp.ne', hsum_pos.ne']
      ring
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hc_prod : 4 * A * (1 + B - A) / (A + B + 1) =
        (2 * √(A * (1 + B - A) / (A + B + 1))) ^ 2 := by
      have hnn : 0 ≤ A * (1 + B - A) / (A + B + 1) := by positivity
      rw [mul_pow, Real.sq_sqrt hnn]; ring
    have hF_eval : F (ψ φ) =
        2 * √(A * (1 + B - A) / (A + B + 1)) * Real.sin φ *
          √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - w φ ^ 2) := by
      dsimp only [F]
      rw [hrad, hc_prod, show (2 * √(A * (1 + B - A) / (A + B + 1))) ^ 2 * Real.sin φ ^ 2 *
          (1 - rsjKTildeSq A B * Real.sin φ ^ 2) =
          (2 * √(A * (1 + B - A) / (A + B + 1)) * Real.sin φ) ^ 2 *
            (1 - rsjKTildeSq A B * Real.sin φ ^ 2) by ring,
        Real.sqrt_div (mul_nonneg (sq_nonneg _) (hks_pos φ).le),
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hsin_nn),
        Real.sqrt_sq (h1mw2_pos φ).le]
    rw [smul_eq_mul, hF_eval]
    dsimp only [ψ']
    rw [neg_div, neg_mul, neg_neg]
    have h1mw_sq : (1 - w φ ^ 2) ^ 2 =
        (4 * A ^ 2 / (A + B + 1) ^ 2) * (1 - nim * Real.sin φ ^ 2) ^ 2 := by
      rw [h1mw2_eq φ, mul_pow]
      have hsum_ne : A + B + 1 ≠ 0 := hsum_pos.ne'
      field_simp [hsum_ne, hAp.ne']; ring
    have hcoeff : 2 * w0 * (2 * √(A * (1 + B - A) / (A + B + 1))) /
        (4 * A ^ 2 / (A + B + 1) ^ 2) =
        (1 + B - A) * (A + B + 1) / (A * √A) := by
      have hsq1 : w0 * √(A * (1 + B - A) / (A + B + 1)) =
          (1 + B - A) * √A / (A + B + 1) := by
        dsimp only [w0, w02]
        rw [Real.sqrt_div h1BA.le, Real.sqrt_div (by positivity), Real.sqrt_mul hAp.le]
        have h1 : √(A + B + 1) ^ 2 = A + B + 1 := Real.sq_sqrt hsum_pos.le
        have h2 : √(1 + B - A) ^ 2 = 1 + B - A := Real.sq_sqrt h1BA.le
        field_simp [(Real.sqrt_pos.mpr hsum_pos).ne']
        rw [h1, h2]
      calc 2 * w0 * (2 * √(A * (1 + B - A) / (A + B + 1))) / (4 * A ^ 2 / (A + B + 1) ^ 2)
          = 4 * (w0 * √(A * (1 + B - A) / (A + B + 1))) / (4 * A ^ 2 / (A + B + 1) ^ 2) := by
            ring
        _ = 4 * ((1 + B - A) * √A / (A + B + 1)) / (4 * A ^ 2 / (A + B + 1) ^ 2) := by
            rw [hsq1]
        _ = (1 + B - A) * (A + B + 1) * √A / A ^ 2 := by
            field_simp [hsum_pos.ne', hAp.ne']
        _ = (1 + B - A) * (A + B + 1) / (A * √A) := by
            have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
            field_simp [hAp.ne', (Real.sqrt_pos.mpr hAp).ne']
            rw [hsqA]
    have h1mw_ne : 1 - w φ ^ 2 ≠ 0 := (h1mw2_pos φ).ne'
    have hns_ne : 1 - nim * Real.sin φ ^ 2 ≠ 0 := (hns_pos φ).ne'
    calc 2 * w0 * Real.sin φ / (1 - w φ ^ 2) *
          (2 * √(A * (1 + B - A) / (A + B + 1)) * Real.sin φ *
            √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - w φ ^ 2))
        = 2 * w0 * (2 * √(A * (1 + B - A) / (A + B + 1))) * Real.sin φ ^ 2 *
            √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - w φ ^ 2) ^ 2 := by
            field_simp [h1mw_ne]
      _ = (2 * w0 * (2 * √(A * (1 + B - A) / (A + B + 1))) / (4 * A ^ 2 / (A + B + 1) ^ 2)) *
            Real.sin φ ^ 2 * √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) /
            (1 - nim * Real.sin φ ^ 2) ^ 2 := by
            rw [h1mw_sq]
            field_simp [hsum_pos.ne', hAp.ne', hns_ne]
      _ = (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 *
            √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - nim * Real.sin φ ^ 2) ^ 2 := by
            rw [hcoeff]
  set gE : ℝ → ℝ := fun φ ↦ (1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gPi : ℝ → ℝ := fun φ ↦
    (1 - nim * Real.sin φ ^ 2)⁻¹ * (1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hgE_cont : Continuous gE := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hgK_cont : Continuous gK :=
    Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne'
  have hgPi_cont : Continuous gPi := Real.continuous_ellipticPiParam_integrand hnim_lt hkt2_lt
  let H' : ℝ → ℝ := fun φ ↦
    ((A - B - 1) / √A) * (((1 - 2 * Real.sin φ ^ 2) * (1 - rsjKTildeSq A B * Real.sin φ ^ 2) *
      (1 - nim * Real.sin φ ^ 2) -
      rsjKTildeSq A B * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (1 - nim * Real.sin φ ^ 2) +
      2 * nim * Real.sin φ ^ 2 * Real.cos φ ^ 2 *
        (1 - rsjKTildeSq A B * Real.sin φ ^ 2)) /
      ((1 - nim * Real.sin φ ^ 2) ^ 2 * √(1 - rsjKTildeSq A B * Real.sin φ ^ 2)))
  have hH_int : IntervalIntegrable H' volume 0 (π / 2) := by
    have hcont : Continuous H' := by
      refine continuous_const.mul (Continuous.div ?_ ?_ fun φ ↦ mul_ne_zero
        (pow_ne_zero 2 (hns_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne')
      · fun_prop
      · exact ((by fun_prop : Continuous fun φ : ℝ ↦ (1 - nim * Real.sin φ ^ 2) ^ 2)).mul
          (Continuous.sqrt (by fun_prop))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hH0 : ∫ φ in (0 : ℝ)..π / 2, H' φ = 0 :=
    rsjTrigSubQuotIntegral_eq_zero ((A - B - 1) / √A) nim (rsjKTildeSq A B) hns_pos hks_pos
  have hid : (fun φ ↦ (1 + B - A) * (A + B + 1) / (A * √A) * Real.sin φ ^ 2 *
      √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) / (1 - nim * Real.sin φ ^ 2) ^ 2) =
      fun φ ↦ (-2 * √A * gE φ - (B - 1) * (A + B + 1) / √A * gK φ +
        B * (A + B + 1) / √A * gPi φ) + H' φ := by
    ext φ
    have hident := sfp_beta_im_ftc_integrand_identity A B φ hAp (hns_pos φ).ne' (hks_pos φ)
    rw [hident]
    dsimp only [gE, gK, gPi, H']
    have hr1 : √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) =
        (1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (√(1 - rsjKTildeSq A B * Real.sin φ ^ 2))⁻¹ =
        (1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ) := Real.inv_sqrt_eq_rpow _
    rw [← hr1, ← hr2]
    have hsq2 : √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) ^ 2 =
        1 - rsjKTildeSq A B * Real.sin φ ^ 2 := Real.sq_sqrt (hks_pos φ).le
    have h1_eq : -2 * √A * (1 - rsjKTildeSq A B * Real.sin φ ^ 2) /
        √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) =
        -2 * √A * √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) := by
      have hne := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      conv_lhs => arg 1; arg 2; rw [← hsq2]
      field_simp [hne]
    have hK_eq : (B - 1) * (A + B + 1) / √A / √(1 - rsjKTildeSq A B * Real.sin φ ^ 2) =
        (B - 1) * (A + B + 1) / √A * (√(1 - rsjKTildeSq A B * Real.sin φ ^ 2))⁻¹ := by ring
    have hPi_eq : B * (A + B + 1) / √A /
        ((1 - nim * Real.sin φ ^ 2) * √(1 - rsjKTildeSq A B * Real.sin φ ^ 2)) =
        B * (A + B + 1) / √A *
          ((1 - nim * Real.sin φ ^ 2)⁻¹ * (√(1 - rsjKTildeSq A B * Real.sin φ ^ 2))⁻¹) := by
      have h1 := (hns_pos φ).ne'
      have h2 := (Real.sqrt_pos.mpr (hks_pos φ)).ne'
      have h3 : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
      field_simp [h1, h2, h3]
    rw [h1_eq, hK_eq, hPi_eq]
  have hi1 : IntervalIntegrable (fun φ ↦ -2 * √A * gE φ) volume 0 (π / 2) :=
    (hgE_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi2 : IntervalIntegrable (fun φ ↦ (B - 1) * (A + B + 1) / √A * gK φ) volume 0 (π / 2) :=
    (hgK_cont.intervalIntegrable 0 (π / 2)).const_mul _
  have hi3 : IntervalIntegrable (fun φ ↦ B * (A + B + 1) / √A * gPi φ) volume 0 (π / 2) :=
    (hgPi_cont.intervalIntegrable 0 (π / 2)).const_mul _
  rw [rsjSfpBetaImagPart_def, hsub_eq, hid]
  rw [intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hH_int, hH0, add_zero,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hE : ∫ φ in (0 : ℝ)..π / 2, gE φ = TauCeti.Real.legendreEc kt := by
    rw [← TauCeti.Real.ellipticEParam_eq_legendreEc hkt2_pos.le, TauCeti.Real.ellipticEParam_def]
  have hK : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kt := by
    rw [← TauCeti.Real.ellipticKParam_eq_legendreK hkt2_pos.le, TauCeti.Real.ellipticKParam_def]
  have hPi : ∫ φ in (0 : ℝ)..π / 2, gPi φ = Real.ellipticPiParam nim (rsjKTildeSq A B) := by
    rw [Real.ellipticPiParam_def]
  rw [hE, hK, hPi]
  ring

/-- Complementary third-kind identity in the `A > 0, B > 0` SFP regime:
`Π(-(A + B - 1)/2, (k')²) + Π(-(1 + B - A)/(2A), (k')²) = K(k') + π √A / (A + B + 1)`. -/
theorem rsjSfp_ellipticPi_complement {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let kt := √(rsjKTildeSq A B)
    Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) +
        Real.ellipticPiParam (-(1 + B - A) / (2 * A)) (rsjKTildeSq A B) =
      TauCeti.Real.legendreK kt + π * √A / (A + B + 1) := by
  intro kt
  obtain ⟨_, _, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hid := rsjSFP_modified_phase_identity hAp hB hS
  have halpha := rsjHalfAlphaIntegral_SFP_eq_tDual hAp hB hS
  have him := rsjSfpBetaImagPart_eq_legendre hAp hB hS
  dsimp only at halpha him
  have hsum_pos : 0 < A + B + 1 := by linarith
  have hα_full : rsjAlphaIntegral A B = 2 * rsjHalfAlphaIntegral A B := rsjAlphaIntegral_def A B
  rw [hα_full, halpha, him] at hid
  have hcoeff_ne : 2 * B * (A + B + 1) / √A ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hB.ne') hsum_pos.ne')
      (Real.sqrt_pos.mpr hAp).ne'
  apply mul_left_cancel₀ hcoeff_ne
  have hstep : 2 * B * (A + B + 1) / √A *
      (Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) +
        Real.ellipticPiParam (-(1 + B - A) / (2 * A)) (rsjKTildeSq A B)) =
      2 * (B * (A + B + 1) / √A * TauCeti.Real.legendreK kt) + 2 * π * B := by
    rw [mul_add]
    linear_combination -hid
  rw [hstep]
  have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
  field_simp [hsqA, hsum_pos.ne', (Real.sqrt_pos.mpr hAp).ne']

/-- **RSJ Dehn-twist specialization in the `A > 0, B > 0` SFP regime** (`main.tex:937–955`):
specializing `rsjDehnTwist_elliptic{E,K,Pi}` to `k_β = √(rsjKBetaSq A B) > 1` with complement
characteristic `n_c = 2 A / (A + B + 1) < 1` recovers both `∫_{τ_-}^π √(1 - (B + A cos τ)²) dτ`
(real part) and `rsjHalfAlphaIntegral A B` (imaginary part):
`P * E_c - ((A - B - 1)*(A + B + 1)/P) * K_c + (2 B (A - B - 1)/P) * Π_c = Re I_β + i (I_α / 2)`. -/
theorem rsjSFP_dehnTwist_specialization {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let kb2 := rsjKBetaSq A B
    let P := √((A + 1) ^ 2 - B ^ 2)
    let nc := 2 * A / (A + B + 1)
    let Ec := ∫ θ in (0 : ℝ)..π / 2, ((1 - kb2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
    let Kc := ∫ θ in (0 : ℝ)..π / 2, ((1 - kb2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)
    let Pic := ∫ θ in (0 : ℝ)..π / 2,
      ((1 - nc * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
        ((1 - kb2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)
    (P : ℂ) * Ec - (((A - B - 1) * (A + B + 1) / P : ℝ) : ℂ) * Kc +
        ((2 * B * (A - B - 1) / P : ℝ) : ℂ) * Pic =
      ((∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) : ℝ) : ℂ) +
        Complex.I * ((rsjHalfAlphaIntegral A B : ℝ) : ℂ) := by
  intro kb2 P nc Ec Kc Pic
  obtain ⟨_, _, _, hd0, h1BA⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hp := rsjSFP_params_bounds hAp hS
  have hkb2_gt : 1 < kb2 := hp.2.2
  have hsum_pos : 0 < A + B + 1 := by linarith
  have hPsq_pos : 0 < (A + 1) ^ 2 - B ^ 2 := by
    have heq : (A + 1) ^ 2 - B ^ 2 = (A - B + 1) * (A + B + 1) := by ring
    rw [heq]; exact mul_pos hd0 hsum_pos
  have hP_pos : 0 < P := Real.sqrt_pos.mpr hPsq_pos
  have hP2 : P ^ 2 = (A + 1) ^ 2 - B ^ 2 := Real.sq_sqrt hPsq_pos.le
  set kb : ℝ := √kb2
  have hkb_pos : 0 < kb := Real.sqrt_pos.mpr (zero_lt_one.trans hkb2_gt)
  have hkb_sq : kb ^ 2 = kb2 := Real.sq_sqrt (zero_lt_one.trans hkb2_gt).le
  have hkb_gt : 1 < kb := (Real.lt_sqrt_of_sq_lt (by simpa using hkb2_gt))
  have hnc_lt : nc < 1 := by dsimp [nc]; rw [div_lt_one hsum_pos]; linarith
  have hEc_eq : Ec = ((kb * TauCeti.Real.legendreEc kb⁻¹ -
      (kb ^ 2 - 1) / kb * TauCeti.Real.legendreK kb⁻¹ : ℝ) : ℂ) +
      Complex.I * ((kb * (TauCeti.Real.legendreEc √(1 - kb⁻¹ ^ 2) -
        TauCeti.Real.legendreK √(1 - kb⁻¹ ^ 2) / kb ^ 2) : ℝ) : ℂ) := by
    dsimp [Ec]; rw [← hkb_sq]; exact rsjDehnTwist_ellipticE hkb_gt
  have hKc_eq : Kc = ((TauCeti.Real.legendreK kb⁻¹ / kb : ℝ) : ℂ) -
      Complex.I * ((TauCeti.Real.legendreK √(1 - kb⁻¹ ^ 2) / kb : ℝ) : ℂ) := by
    dsimp [Kc]; rw [← hkb_sq]; exact rsjDehnTwist_ellipticK hkb_gt
  have hPic_eq : Pic = ((TauCeti.Real.legendrePic kb⁻¹ (nc / kb ^ 2) / kb : ℝ) : ℂ) -
      Complex.I * ((TauCeti.Real.legendrePic √(1 - kb⁻¹ ^ 2)
        (-nc * (kb ^ 2 - 1) / ((1 - nc) * kb ^ 2)) / (kb * (1 - nc)) : ℝ) : ℂ) := by
    dsimp [Pic]; rw [← hkb_sq]; exact rsjDehnTwist_ellipticPi hnc_lt hkb_gt
  have hkb_formula : kb = 2 * √A / P := by
    dsimp only [kb, kb2, P]
    rw [rsjKBetaSq_apply, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by norm_num]
  have hkap_eq : kb⁻¹ = √((1 : ℝ) / kb2) := by
    dsimp only [kb]
    rw [one_div, Real.sqrt_inv]
  have hkt_eq : √(1 - kb⁻¹ ^ 2) = √(rsjKTildeSq A B) := by
    rw [inv_pow, hkb_sq]
    congr 1
    dsimp only [kb2]
    rw [rsjKBetaSq_apply, rsjKTildeSq_apply]
    field_simp [hPsq_pos.ne', hAp.ne']
    ring
  have hn1_eq : nc / kb ^ 2 = (A - B + 1) / 2 := by
    rw [hkb_sq]
    dsimp only [nc, kb2]
    rw [rsjKBetaSq_apply]
    field_simp [hsum_pos.ne', hPsq_pos.ne', hAp.ne']
    ring
  have h1BA' : 1 - A + B ≠ 0 := by linarith
  have hnt_eq : -nc * (kb ^ 2 - 1) / ((1 - nc) * kb ^ 2) = -(A + B - 1) / 2 := by
    rw [hkb_sq]
    dsimp only [nc, kb2]
    rw [rsjKBetaSq_apply]
    have h1nc : 1 - 2 * A / (A + B + 1) = (1 + B - A) / (A + B + 1) := by
      field_simp [hsum_pos.ne']; ring
    rw [h1nc]
    field_simp [hsum_pos.ne', hPsq_pos.ne', hAp.ne', h1BA.ne']
    ring
  have h1mnc_eq : 1 - nc = (1 + B - A) / (A + B + 1) := by
    dsimp only [nc]; field_simp [hsum_pos.ne']; ring
  have hre_beta := rsjBetaRealSFP_eq_legendre hAp hB hS
  have him_alpha := rsjHalfAlphaIntegral_SFP_eq_tDual hAp hB hS
  have hPi_param : TauCeti.Real.legendrePic √(rsjKTildeSq A B) (-(A + B - 1) / 2) =
      Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) := by
    rw [Real.ellipticPiParam_eq_legendrePic hp.2.1.1.le]
  have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
  have hP_kb : P * kb = 2 * √A := by
    rw [hkb_formula]; field_simp [hP_pos.ne']
  have hRe_part :
      P * (kb * TauCeti.Real.legendreEc kb⁻¹ -
          (kb ^ 2 - 1) / kb * TauCeti.Real.legendreK kb⁻¹) -
        ((A - B - 1) * (A + B + 1) / P) * (TauCeti.Real.legendreK kb⁻¹ / kb) +
        (2 * B * (A - B - 1) / P) * (TauCeti.Real.legendrePic kb⁻¹ (nc / kb ^ 2) / kb) =
      ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) := by
    rw [hre_beta, hkap_eq, hn1_eq]
    have hE_c : P * kb = 2 * √A := hP_kb
    have hK_c : -(P * ((kb ^ 2 - 1) / kb)) - ((A - B - 1) * (A + B + 1) / P) / kb =
        -((A - B - 1) / √A) := by
      rw [hkb_sq, hkb_formula]
      dsimp only [kb2]
      rw [rsjKBetaSq_apply]
      field_simp [hP_pos.ne', hAp.ne', (Real.sqrt_pos.mpr hAp).ne', hPsq_pos.ne']
      rw [hP2]
      ring
    have hPi_c : (2 * B * (A - B - 1) / P) / kb = B * (A - B - 1) / √A := by
      rw [hkb_formula]
      field_simp [hP_pos.ne', (Real.sqrt_pos.mpr hAp).ne']
    linear_combination TauCeti.Real.legendreEc √(1 / kb2) * hE_c +
      TauCeti.Real.legendreK √(1 / kb2) * hK_c +
      TauCeti.Real.legendrePic √(1 / kb2) ((A - B + 1) / 2) * hPi_c
  have hIm_part :
      P * (kb * (TauCeti.Real.legendreEc √(1 - kb⁻¹ ^ 2) -
          TauCeti.Real.legendreK √(1 - kb⁻¹ ^ 2) / kb ^ 2)) +
        ((A - B - 1) * (A + B + 1) / P) *
          (TauCeti.Real.legendreK √(1 - kb⁻¹ ^ 2) / kb) -
        (2 * B * (A - B - 1) / P) *
          (TauCeti.Real.legendrePic √(1 - kb⁻¹ ^ 2)
            (-nc * (kb ^ 2 - 1) / ((1 - nc) * kb ^ 2)) / (kb * (1 - nc))) =
      rsjHalfAlphaIntegral A B := by
    rw [him_alpha, hkt_eq, hnt_eq, hPi_param]
    have hE_c : P * kb = 2 * √A := hP_kb
    have hK_c : -(P * kb / kb ^ 2) + ((A - B - 1) * (A + B + 1) / P) / kb =
        -((A + B + 1) / √A) := by
      rw [hkb_sq, hkb_formula]
      dsimp only [kb2]
      rw [rsjKBetaSq_apply]
      field_simp [hP_pos.ne', hAp.ne', (Real.sqrt_pos.mpr hAp).ne', hPsq_pos.ne']
      rw [hsqA]; ring
    have hPi_c : -((2 * B * (A - B - 1) / P) / (kb * (1 - nc))) = B * (A + B + 1) / √A := by
      rw [h1mnc_eq, hkb_formula]
      field_simp [hP_pos.ne', (Real.sqrt_pos.mpr hAp).ne', hsum_pos.ne', h1BA.ne']
      ring
    linear_combination TauCeti.Real.legendreEc √(rsjKTildeSq A B) * hE_c +
      TauCeti.Real.legendreK √(rsjKTildeSq A B) * hK_c +
      Real.ellipticPiParam (-(A + B - 1) / 2) (rsjKTildeSq A B) * hPi_c
  rw [hEc_eq, hKc_eq, hPic_eq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact hRe_part
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
      zero_add, zero_sub]
    linear_combination hIm_part

/-! ### 2. `B < 0` SFP and `A < 0` cycle symmetries (`main.tex:341, 357`) -/

/-- Under `B ↦ -B`, `rsjFoldPlus A (-B) = π - rsjFoldMinus A B` (`main.tex:341, 357`). -/
theorem rsjFoldPlus_neg_B (A B : ℝ) : rsjFoldPlus A (-B) = π - rsjFoldMinus A B := by
  rw [rsjFoldPlus_apply, rsjFoldMinus_apply]
  have heq : (-1 - -B) / A = -((1 - B) / A) := by ring
  rw [heq, Real.arccos_neg]

/-- Under `B ↦ -B`, `rsjFoldMinus A (-B) = π - rsjFoldPlus A B` (`main.tex:341, 357`). -/
theorem rsjFoldMinus_neg_B (A B : ℝ) : rsjFoldMinus A (-B) = π - rsjFoldPlus A B := by
  rw [rsjFoldMinus_apply, rsjFoldPlus_apply]
  have heq : (1 - -B) / A = -((-1 - B) / A) := by ring
  rw [heq, Real.arccos_neg]

private lemma cos_pi_sub_sq_eq (B A τ : ℝ) :
    (B + A * Real.cos (π - τ)) ^ 2 = (-B + A * Real.cos τ) ^ 2 := by
  rw [Real.cos_pi_sub]; ring

/-- **`B < 0` SFP symmetry reductions** (`main.tex:341, 357`):
for any `A, B : ℝ`, the reflection `τ ↦ π - τ` swaps `τ_+ ↔ π - τ_-(-B)` and maps:
1. the $\pi$-centered $\alpha$-well integral `∫_{τ_+}^{\pi} √((B + A cos τ)² - 1) dτ` to
   `rsjHalfAlphaIntegral A (-B)`,
2. the real $\beta$-segment `∫₀^{τ_+} √(1 - (B + A cos τ)²) dτ` to the `(A, -B)` real SFP
   $\beta$-integral `∫_{τ_-(-B)}^{\pi} √(1 - (-B + A cos τ)²) dτ`,
3. the imaginary $\beta$-segment `-∫₀^{arcosh((1 - B)/A)} √(1 - (B + A cosh y)²) dy` to
   `rsjSfpBetaImagPart A (-B)`. -/
theorem rsjSFP_neg_B_cycle_reductions (A B : ℝ) :
    (∫ τ in rsjFoldPlus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) =
        rsjHalfAlphaIntegral A (-B) ∧
      (∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) =
        (∫ τ in rsjFoldMinus A (-B)..π, Real.sqrt (1 - (-B + A * Real.cos τ) ^ 2)) ∧
      (-∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / A), Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) =
        rsjSfpBetaImagPart A (-B) := by
  have htp : rsjFoldPlus A B = π - rsjFoldMinus A (-B) := by
    have h := rsjFoldPlus_neg_B A (-B)
    rw [neg_neg] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π
      (a := (0 : ℝ)) (b := rsjFoldMinus A (-B))
    simp only [sub_zero] at hcomp
    rw [← htp] at hcomp
    rw [rsjHalfAlphaIntegral_def,
      show ∫ τ in (0 : ℝ)..rsjFoldMinus A (-B), Real.sqrt ((-B + A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..rsjFoldMinus A (-B), Real.sqrt ((B + A * Real.cos (π - τ)) ^ 2 - 1) from
        intervalIntegral.integral_congr fun τ _ ↦ by rw [cos_pi_sub_sq_eq], hcomp]
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) π
      (a := rsjFoldMinus A (-B)) (b := π)
    simp only [sub_self] at hcomp
    rw [← htp] at hcomp
    rw [show ∫ τ in rsjFoldMinus A (-B)..π, Real.sqrt (1 - (-B + A * Real.cos τ) ^ 2) =
        ∫ τ in rsjFoldMinus A (-B)..π, Real.sqrt (1 - (B + A * Real.cos (π - τ)) ^ 2) from
        intervalIntegral.integral_congr fun τ _ ↦ by rw [cos_pi_sub_sq_eq], hcomp]
  · rw [rsjSfpBetaImagPart_def]
    have h1B : (1 - B) / A = (1 + -B) / A := by ring
    rw [h1B]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (B + A * Real.cosh y) ^ 2 = (-B - A * Real.cosh y) ^ 2 by ring]

/-- **`B < 0` SFP modified phase identity** (`main.tex:341, 1050`):
for `0 < A`, `B < 0`, `IsSingleFoldRegime A B`, writing
`I_α^- = 2 ∫_{τ_+}^{\pi} √((B + A cos τ)² - 1)` and
`Im I_β^- = -∫₀^{arcosh((1 - B)/A)} √(1 - (B + A cosh y)²) dy`, `2 π (-B) = I_α^- - 2 Im I_β^-`. -/
theorem rsjSFP_neg_B_modified_phase_identity {A B : ℝ} (hAp : 0 < A) (hBn : B < 0)
    (hS : IsSingleFoldRegime A B) :
    let IαNeg := 2 * ∫ τ in rsjFoldPlus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)
    let ImIβNeg := -∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / A),
      Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)
    2 * π * (-B) = IαNeg - 2 * ImIβNeg := by
  intro IαNeg ImIβNeg
  have hS' : IsSingleFoldRegime A (-B) := (isSingleFoldRegime_neg_B A B).mpr hS
  have hid := rsjSFP_modified_phase_identity hAp (neg_pos.mpr hBn) hS'
  obtain ⟨hα, _, him⟩ := rsjSFP_neg_B_cycle_reductions A B
  rw [rsjAlphaIntegral_def] at hid
  dsimp only [IαNeg, ImIβNeg]
  rw [hα, him]
  exact hid

/-- **`A < 0` 2FP cycle symmetries** (`main.tex:357`): for all `A, B : ℝ`, the reflection
`τ ↦ π - τ` identifies:
- the $\pi$-centered $\alpha$-well
  `∫_{τ_-}^{π} √((B + A cos τ)² - 1) = rsjHalfAlphaIntegral (-A) B`,
- the $0$-centered $\alpha$-well
  `∫₀^{τ_+} √((B + A cos τ)² - 1) = ∫_{τ_+(-A, B)}^{π} √((B + (-A) cos τ)² - 1)`,
- the $\beta$-cycle action `∫_{τ_+}^{τ_-} √(1 - (B + A cos τ)²) dτ = rsjBetaIntegral (-A) B`. -/
theorem rsjTwoFold_neg_A_cycle_reductions (A B : ℝ) :
    (∫ τ in rsjFoldMinus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) =
        rsjHalfAlphaIntegral (-A) B ∧
      (∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) =
        (∫ τ in rsjFoldPlus (-A) B..π, Real.sqrt ((B + (-A) * Real.cos τ) ^ 2 - 1)) ∧
      (∫ τ in rsjFoldPlus A B..rsjFoldMinus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) =
        rsjBetaIntegral (-A) B := by
  have hm : rsjFoldMinus A B = π - rsjFoldMinus (-A) B := by
    have h := rsjFoldMinus_neg_A (-A) B
    rw [neg_neg] at h
    exact h
  have hp : rsjFoldPlus A B = π - rsjFoldPlus (-A) B := by
    have h := rsjFoldPlus_neg_A (-A) B
    rw [neg_neg] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π
      (a := (0 : ℝ)) (b := rsjFoldMinus (-A) B)
    simp only [sub_zero] at hcomp
    rw [← hm] at hcomp
    rw [rsjHalfAlphaIntegral_def,
      show ∫ τ in (0 : ℝ)..rsjFoldMinus (-A) B, Real.sqrt ((B + -A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..rsjFoldMinus (-A) B, Real.sqrt ((B + A * Real.cos (π - τ)) ^ 2 - 1) from
        intervalIntegral.integral_congr fun τ _ ↦ by
          rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring], hcomp]
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π
      (a := rsjFoldPlus (-A) B) (b := π)
    simp only [sub_self] at hcomp
    rw [← hp] at hcomp
    rw [show ∫ τ in rsjFoldPlus (-A) B..π, Real.sqrt ((B + -A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in rsjFoldPlus (-A) B..π, Real.sqrt ((B + A * Real.cos (π - τ)) ^ 2 - 1) from
        intervalIntegral.integral_congr fun τ _ ↦ by
          rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring], hcomp]
  · have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) π
      (a := rsjFoldMinus (-A) B) (b := rsjFoldPlus (-A) B)
    rw [← hm, ← hp] at hcomp
    rw [rsjBetaIntegral_def,
      show ∫ τ in rsjFoldMinus (-A) B..rsjFoldPlus (-A) B,
          Real.sqrt (1 - (B + -A * Real.cos τ) ^ 2) =
        ∫ τ in rsjFoldMinus (-A) B..rsjFoldPlus (-A) B,
          Real.sqrt (1 - (B + A * Real.cos (π - τ)) ^ 2) from
        intervalIntegral.integral_congr fun τ _ ↦ by
          rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring], hcomp]

/-- **`A < 0` SFP cycle reductions and modified phase invariance** (`main.tex:357, 1050`):
under `A < 0` in the single-fold regime (`IsSingleFoldRegime A B`), `τ ↦ π - τ` preserves
`IsSingleFoldRegime (-A) B`, swaps the `π`-centered and `0`-centered real wells, and reduces:
1. When `0 < B`: the `π`-centered real well `∫_{τ_-}^{π} √((B + A cos τ)² - 1)` to
   `rsjHalfAlphaIntegral (-A) B`, the real `β`-segment `∫₀^{τ_-} √(1 - (B + A cos τ)²)` to
   `∫_{τ_-(-A, B)}^{π} √(1 - (B + (-A) cos τ)²)`, the imaginary `β`-segment along `[0, i y₊]`
   to `rsjSfpBetaImagPart (-A) B`, and satisfies `2π B = I_α - 2 Im I_β`;
2. When `B < 0`: the `0`-centered real well `∫₀^{τ_+} √((B + A cos τ)² - 1)` to
   `rsjHalfAlphaIntegral (-A) (-B)`, the real `β`-segment `∫_{τ_+}^{π} √(1 - (B + A cos τ)²)`
   to `∫_{τ_-(-A, -B)}^{π} √(1 - (-B + (-A) cos τ)²)`, and the imaginary `β`-segment along
   `[π - i y₊, π]` to `rsjSfpBetaImagPart (-A) (-B)`, satisfying `2π (-B) = I_α - 2 Im I_β`. -/
theorem rsjSFP_neg_A_cycle_reductions :
    (∀ {A B : ℝ}, A < 0 → 0 < B → IsSingleFoldRegime A B →
      IsSingleFoldRegime (-A) B ∧
      (∫ τ in rsjFoldMinus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) =
        rsjHalfAlphaIntegral (-A) B ∧
      (∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) =
        (∫ τ in rsjFoldMinus (-A) B..π, Real.sqrt (1 - (B + (-A) * Real.cos τ) ^ 2)) ∧
      (-∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
        Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) = rsjSfpBetaImagPart (-A) B ∧
      2 * π * B =
        2 * (∫ τ in rsjFoldMinus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) -
          2 * (-∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
            Real.sqrt (1 - (B + A * Real.cosh y) ^ 2))) ∧
    (∀ {A B : ℝ}, A < 0 → B < 0 → IsSingleFoldRegime A B →
      IsSingleFoldRegime (-A) (-B) ∧
      (∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) =
        rsjHalfAlphaIntegral (-A) (-B) ∧
      (∫ τ in rsjFoldPlus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) =
        (∫ τ in rsjFoldMinus (-A) (-B)..π, Real.sqrt (1 - (-B + (-A) * Real.cos τ) ^ 2)) ∧
      (-∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
        Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)) = rsjSfpBetaImagPart (-A) (-B) ∧
      2 * π * (-B) =
        2 * (∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) -
          2 * (-∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
            Real.sqrt (1 - (B - A * Real.cosh y) ^ 2))) := by
  have hsfp_neg_A : ∀ {A B : ℝ}, IsSingleFoldRegime A B → IsSingleFoldRegime (-A) B := by
    intro A B hS
    simpa [isSingleFoldRegime_iff, abs_neg] using hS
  refine ⟨?_, ?_⟩
  · intro A B hAn hBp hS
    have hS' : IsSingleFoldRegime (-A) B := hsfp_neg_A hS
    have hm : rsjFoldMinus A B = π - rsjFoldMinus (-A) B := by
      have h := rsjFoldMinus_neg_A (-A) B
      rw [neg_neg] at h
      exact h
    have hα : ∫ τ in rsjFoldMinus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        rsjHalfAlphaIntegral (-A) B := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π
        (a := (0 : ℝ)) (b := rsjFoldMinus (-A) B)
      simp only [sub_zero] at hcomp
      rw [← hm] at hcomp
      rw [rsjHalfAlphaIntegral_def,
        show ∫ τ in (0 : ℝ)..rsjFoldMinus (-A) B, Real.sqrt ((B + -A * Real.cos τ) ^ 2 - 1) =
          ∫ τ in (0 : ℝ)..rsjFoldMinus (-A) B, Real.sqrt ((B + A * Real.cos (π - τ)) ^ 2 - 1) from
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring],
        hcomp]
    have hβ_re : ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
        ∫ τ in rsjFoldMinus (-A) B..π, Real.sqrt (1 - (B + (-A) * Real.cos τ) ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun τ : ℝ ↦ Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)) π
        (a := rsjFoldMinus (-A) B) (b := π)
      simp only [sub_self] at hcomp
      rw [← hm] at hcomp
      rw [show ∫ τ in rsjFoldMinus (-A) B..π, Real.sqrt (1 - (B + -A * Real.cos τ) ^ 2) =
          ∫ τ in rsjFoldMinus (-A) B..π, Real.sqrt (1 - (B + A * Real.cos (π - τ)) ^ 2) from
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [Real.cos_pi_sub, show B + (-A) * Real.cos τ = B + A * -Real.cos τ by ring],
        hcomp]
    have hβ_im : (-∫ y in (0 : ℝ)..Real.arcosh ((1 + B) / (-A)),
          Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) = rsjSfpBetaImagPart (-A) B := by
      rw [rsjSfpBetaImagPart_def]
      congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [show B - -A * Real.cosh y = B + A * Real.cosh y by ring]
    have hid := rsjSFP_modified_phase_identity (neg_pos.mpr hAn) hBp hS'
    rw [rsjAlphaIntegral_def] at hid
    refine ⟨hS', hα, hβ_re, hβ_im, ?_⟩
    rw [hα, hβ_im]
    exact hid
  · intro A B hAn hBn hS
    have hS' : IsSingleFoldRegime (-A) (-B) := (isSingleFoldRegime_neg_B (-A) B).mpr (hsfp_neg_A hS)
    have hp : rsjFoldPlus A B = rsjFoldMinus (-A) (-B) := by
      rw [rsjFoldPlus_apply, rsjFoldMinus_apply]
      congr 1
      ring
    have hα : ∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        rsjHalfAlphaIntegral (-A) (-B) := by
      rw [rsjHalfAlphaIntegral_def, ← hp]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [show (-B + -A * Real.cos τ) ^ 2 = (B + A * Real.cos τ) ^ 2 by ring]
    have hβ_re : ∫ τ in rsjFoldPlus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) =
        ∫ τ in rsjFoldMinus (-A) (-B)..π, Real.sqrt (1 - (-B + (-A) * Real.cos τ) ^ 2) := by
      rw [← hp]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [show (-B + -A * Real.cos τ) ^ 2 = (B + A * Real.cos τ) ^ 2 by ring]
    have hβ_im : (-∫ y in (0 : ℝ)..Real.arcosh ((1 - B) / (-A)),
          Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)) = rsjSfpBetaImagPart (-A) (-B) := by
      rw [rsjSfpBetaImagPart_def, show (1 - B) / (-A) = (1 + -B) / (-A) by ring]
      congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [show (-B - -A * Real.cosh y) ^ 2 = (B - A * Real.cosh y) ^ 2 by ring]
    have hid := rsjSFP_modified_phase_identity (neg_pos.mpr hAn) (neg_pos.mpr hBn) hS'
    rw [rsjAlphaIntegral_def] at hid
    refine ⟨hS', hα, hβ_re, hβ_im, ?_⟩
    rw [hα, hβ_im]
    exact hid

end Papers.arxiv_2608_00579

end
