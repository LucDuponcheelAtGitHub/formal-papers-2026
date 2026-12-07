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
public import Papers.arxiv_2608_00579.EllipticNfpTails
public import Papers.arxiv_2608_00579.EllipticNfpTailsImag
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tail-Region (`NFP-t`) Addition Identity, Dehn-Twist Continuation & Symmetries

This module establishes the third-kind addition law, residue conservation, SFP-to-`NFP-t`
Dehn-twist analytic continuation, and negative-`B`/`A` symmetries in the tail no-fold regime
(`IsNoFoldTails A B`, `|A| < |B| - 1`) from Section 2.4 and Appendix D of
`main.tex` (`arXiv:2608.00579v3`, lines 368–376, 938–954, 1017):

1. `rsjNfpTails_ellipticPi_addition`: third-kind addition law in `NFP-t`.
2. `rsjNfpTails_modified_phase_identity`: exact residue conservation
   `I_t_alpha_real + I_t_beta_seg = π B`.
3. `rsjNfpTails_dehnTwist_continuation`: specialization of `rsjDehnTwist_elliptic{E,K,Pi}` at
   `k' = √(rsjKTildeSq A B) > 1` (`1 / (k')² = κ_t²`, `1 - 1/(k')² = κ_a²`) and
   `n_t = -(A + B - 1) / 2 < 1`, recovering `I_t_alpha_real - i I_t_alpha_im_seg`.
4. `rsjNfpTails_neg_B_and_neg_A_symmetries`: exact `B < -1 - |A|` and `A < 0` reductions.

## Source correspondence

* `main.tex` (§2.4 lines 368–376; Appendix D lines 938–954, 1017).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Filter MeasureTheory intervalIntegral Set

private lemma nfp_tails_pi_decomp_alg (A B s : ℝ) (hd1 : A - B - 1 ≠ 0) (hBmAp1 : B - A + 1 ≠ 0)
    (hD2 : B ^ 2 - (A - 1) ^ 2 ≠ 0)
    (h1mt_ne : 1 - (2 * A / (A - B - 1)) * s ≠ 0)
    (h1ntb_ne : 1 - (2 / (B - A + 1)) * s ≠ 0) :
    let kt2 := 4 * A / (B ^ 2 - (A - 1) ^ 2)
    let mt := 2 * A / (A - B - 1)
    let ntb := 2 / (B - A + 1)
    (A + B - 1) * (1 - 2 * kt2 * s + kt2 * s ^ 2) / ((1 - mt * s) * (1 - ntb * s)) =
      (A + B + 1) * (1 - mt * s)⁻¹ - (A - B + 1) * (1 - ntb * s)⁻¹ + (A - B - 1) := by
  intro kt2 mt ntb
  rw [div_eq_iff (mul_ne_zero h1mt_ne h1ntb_ne)]
  have h1 : (A + B + 1) * (1 - mt * s)⁻¹ * ((1 - mt * s) * (1 - ntb * s)) =
      (A + B + 1) * (1 - ntb * s) := by
    rw [mul_assoc, ← mul_assoc (1 - mt * s)⁻¹, inv_mul_cancel₀ h1mt_ne, one_mul]
  have h2 : (A - B + 1) * (1 - ntb * s)⁻¹ * ((1 - mt * s) * (1 - ntb * s)) =
      (A - B + 1) * (1 - mt * s) := by
    rw [mul_assoc, mul_comm (1 - mt * s), ← mul_assoc (1 - ntb * s)⁻¹,
      inv_mul_cancel₀ h1ntb_ne, one_mul]
  have hrhs : ((A + B + 1) * (1 - mt * s)⁻¹ - (A - B + 1) * (1 - ntb * s)⁻¹ + (A - B - 1)) *
        ((1 - mt * s) * (1 - ntb * s)) =
      (A + B + 1) * (1 - ntb * s) - (A - B + 1) * (1 - mt * s) +
        (A - B - 1) * ((1 - mt * s) * (1 - ntb * s)) := by
    rw [add_mul, sub_mul, h1, h2]
  rw [hrhs]
  dsimp only [kt2, mt, ntb]
  field_simp [hd1, hBmAp1, hD2]
  ring

/-- **Third-kind addition identity in `NFP-t`**: for `0 < A` and `A < B - 1`,
`(A + B + 1) Π(2 A / (A - B - 1), κ_t²) - (A - B + 1) Π(2 / (B - A + 1), κ_t²) +`
`  (A - B - 1) K(κ_t) = π D / 2`. -/
theorem rsjNfpTails_ellipticPi_addition {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    let D := √(B ^ 2 - (A - 1) ^ 2)
    let kt2 := 4 * A / (B ^ 2 - (A - 1) ^ 2)
    let kt := √kt2
    let mt := 2 * A / (A - B - 1)
    let ntb := 2 / (B - A + 1)
    (A + B + 1) * Real.ellipticPiParam mt kt2 -
        (A - B + 1) * TauCeti.Real.legendrePic kt ntb +
        (A - B - 1) * TauCeti.Real.legendreK kt = π * D / 2 := by
  intro D kt2 kt mt ntb
  obtain ⟨_, _, hBmAp1, hApBm1, hApBp1, hD2, _⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hp := nfpTails_params_bounds hAp hAB
  have hkt2_pos : 0 < kt2 := hp.1.1
  have hkt2_lt : kt2 < 1 := hp.1.2
  have hmt_lt : mt < 1 := hp.2.2.1.trans one_pos
  have hntb_lt : ntb < 1 := hp.2.2.2.2.2
  have hks_pos : ∀ φ : ℝ, 0 < 1 - kt2 * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hkt2_lt
  have hmt_pos : ∀ φ : ℝ, 0 < 1 - mt * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hmt_lt
  have hntb_pos : ∀ φ : ℝ, 0 < 1 - ntb * Real.sin φ ^ 2 :=
    TauCeti.one_sub_mul_sin_sq_pos hntb_lt
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2
  have hD2_sq : D ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2.le
  have hd1_ne : A - B - 1 ≠ 0 := by linarith
  set ac : ℝ := (A + B - 1) / D
  have hac_pos : 0 < ac := div_pos hApBm1 hD_pos
  have hac_sq : ac ^ 2 = (A + B - 1) / (B - A + 1) := by
    dsimp only [ac]
    rw [div_pow, hD2_sq, show B ^ 2 - (A - 1) ^ 2 = (A + B - 1) * (B - A + 1) by ring]
    field_simp [hBmAp1.ne', hApBm1.ne']
  have hden_alg : ∀ φ : ℝ,
      Real.cos φ ^ 2 + ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2) =
        (1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) := fun φ ↦ by
    rw [Real.cos_sq' φ, hac_sq]
    dsimp only [mt, ntb, kt2]
    field_simp [hd1_ne, hBmAp1.ne', hD2.ne']
    ring
  let g : ℝ → ℝ := fun φ ↦
    ac * (1 - 2 * kt2 * Real.sin φ ^ 2 + kt2 * Real.sin φ ^ 4) /
      ((1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) * √(1 - kt2 * Real.sin φ ^ 2))
  let F₁ : ℝ → ℝ := fun φ ↦
    Real.arctan (ac * Real.tan φ * √(1 - kt2 * Real.sin φ ^ 2))
  let F₂ : ℝ → ℝ := fun φ ↦
    π / 2 - Real.arctan ((Real.cos φ / Real.sin φ) / (ac * √(1 - kt2 * Real.sin φ ^ 2)))
  have hF₁_deriv : ∀ φ ∈ [[(0 : ℝ), π / 4]], HasDerivAt F₁ (g φ) φ := by
    intro φ hφ
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hφ
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
    have hks := hks_pos φ
    have hsq_pos : 0 < √(1 - kt2 * Real.sin φ ^ 2) := Real.sqrt_pos.mpr hks
    have hks_d : HasDerivAt (fun x ↦ 1 - kt2 * Real.sin x ^ 2)
        (-(2 * kt2 * Real.sin φ * Real.cos φ)) φ := by
      have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      exact ((hsin2.const_mul kt2).const_sub 1).congr_deriv (by ring)
    have hN_d : HasDerivAt (fun x ↦ ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2))
        ((ac * Real.cos φ) * √(1 - kt2 * Real.sin φ ^ 2) +
          (ac * Real.sin φ) * (-(2 * kt2 * Real.sin φ * Real.cos φ) /
            (2 * √(1 - kt2 * Real.sin φ ^ 2)))) φ :=
      ((Real.hasDerivAt_sin φ).const_mul ac).mul (hks_d.sqrt hks.ne')
    have hq_d : HasDerivAt (fun x ↦ ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2) / Real.cos x)
        _ φ :=
      hN_d.div (Real.hasDerivAt_cos φ) hcos_pos.ne'
    have hF₁_eq : F₁ = fun x ↦ Real.arctan
        (ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2) / Real.cos x) := by
      ext x; dsimp only [F₁]; rw [Real.tan_eq_sin_div_cos]; ring_nf
    rw [hF₁_eq]
    refine hq_d.arctan.congr_deriv ?_
    have hden_eq : 1 + (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2) / Real.cos φ) ^ 2 =
        ((1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2)) / Real.cos φ ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hks.le, ← hden_alg φ]
      field_simp [hcos_pos.ne']
    rw [hden_eq]
    have hsq2 : √(1 - kt2 * Real.sin φ ^ 2) ^ 2 = 1 - kt2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
    have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    dsimp only [g]
    field_simp [hcos_pos.ne', hsq_pos.ne', (hmt_pos φ).ne', (hntb_pos φ).ne', hks.ne']
    have hsq2' : √(1 - Real.sin φ ^ 2 * kt2) ^ 2 = 1 - Real.sin φ ^ 2 * kt2 := by
      rw [mul_comm (Real.sin φ ^ 2) kt2]; exact hsq2
    rw [hsq2', hcos2]
    ring
  have hF₂_deriv : ∀ φ ∈ [[π / 4, π / 2]], HasDerivAt F₂ (g φ) φ := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)] at hφ
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
        (by linarith [Real.pi_pos, hφ.2])
    have hks := hks_pos φ
    have hsq_pos : 0 < √(1 - kt2 * Real.sin φ ^ 2) := Real.sqrt_pos.mpr hks
    have hks_d : HasDerivAt (fun x ↦ 1 - kt2 * Real.sin x ^ 2)
        (-(2 * kt2 * Real.sin φ * Real.cos φ)) φ := by
      have hsin2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by ring)
      exact ((hsin2.const_mul kt2).const_sub 1).congr_deriv (by ring)
    have hD_d : HasDerivAt (fun x ↦ ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2))
        ((ac * Real.cos φ) * √(1 - kt2 * Real.sin φ ^ 2) +
          (ac * Real.sin φ) * (-(2 * kt2 * Real.sin φ * Real.cos φ) /
            (2 * √(1 - kt2 * Real.sin φ ^ 2)))) φ :=
      ((Real.hasDerivAt_sin φ).const_mul ac).mul (hks_d.sqrt hks.ne')
    have hq_d : HasDerivAt (fun x ↦ Real.cos x / (ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2)))
        _ φ :=
      (Real.hasDerivAt_cos φ).div hD_d (mul_ne_zero (mul_ne_zero hac_pos.ne' hsin_pos.ne')
        hsq_pos.ne')
    have hF₂_eq : F₂ = fun x ↦ π / 2 - Real.arctan (Real.cos x /
        (ac * Real.sin x * √(1 - kt2 * Real.sin x ^ 2))) := by
      ext x; dsimp only [F₂]; rw [div_div]; ring_nf
    rw [hF₂_eq]
    refine (hq_d.arctan.const_sub (π / 2)).congr_deriv ?_
    have hden_eq : 1 + (Real.cos φ / (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2))) ^ 2 =
        ((1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2)) /
          (ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hks.le]
      have hne : ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hac_pos.ne') (pow_ne_zero 2 hsin_pos.ne')) hks.ne'
      rw [eq_div_iff hne]
      calc (1 + Real.cos φ ^ 2 / (ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2))) *
            (ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2))
          = Real.cos φ ^ 2 + ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2) := by
              rw [add_mul, one_mul, div_mul_cancel₀ _ hne]; ring
        _ = (1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2) := hden_alg φ
    rw [hden_eq]
    have hsq2 : √(1 - kt2 * Real.sin φ ^ 2) ^ 2 = 1 - kt2 * Real.sin φ ^ 2 := Real.sq_sqrt hks.le
    have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    have hD1 : (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2)) ^ 2 =
        ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2) := by
      rw [mul_pow, mul_pow, hsq2]
    have hnum_simp : -(-Real.sin φ * (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2)) -
        Real.cos φ * (ac * Real.cos φ * √(1 - kt2 * Real.sin φ ^ 2) +
          ac * Real.sin φ * (-(2 * kt2 * Real.sin φ * Real.cos φ) /
            (2 * √(1 - kt2 * Real.sin φ ^ 2))))) =
        ac * (1 - 2 * kt2 * Real.sin φ ^ 2 + kt2 * Real.sin φ ^ 4) /
          √(1 - kt2 * Real.sin φ ^ 2) := by
      have hsq2' : √(1 - Real.sin φ ^ 2 * kt2) ^ 2 = 1 - Real.sin φ ^ 2 * kt2 := by
        rw [mul_comm (Real.sin φ ^ 2) kt2]; exact hsq2
      field_simp [hsq_pos.ne']
      rw [hsq2', hcos2]
      ring
    rw [hD1]
    set C := ac ^ 2 * Real.sin φ ^ 2 * (1 - kt2 * Real.sin φ ^ 2)
    set N := (1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2)
    have hC_ne : C ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hac_pos.ne') (pow_ne_zero 2 hsin_pos.ne')) hks.ne'
    calc -(1 / (N / C) * ((-Real.sin φ * (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2)) -
            Real.cos φ * (ac * Real.cos φ * √(1 - kt2 * Real.sin φ ^ 2) +
              ac * Real.sin φ * (-(2 * kt2 * Real.sin φ * Real.cos φ) /
                (2 * √(1 - kt2 * Real.sin φ ^ 2))))) / C))
        = (1 / (N / C)) * (-(-Real.sin φ * (ac * Real.sin φ * √(1 - kt2 * Real.sin φ ^ 2)) -
            Real.cos φ * (ac * Real.cos φ * √(1 - kt2 * Real.sin φ ^ 2) +
              ac * Real.sin φ * (-(2 * kt2 * Real.sin φ * Real.cos φ) /
                (2 * √(1 - kt2 * Real.sin φ ^ 2))))) / C) := by ring
      _ = (C / N) * ((ac * (1 - 2 * kt2 * Real.sin φ ^ 2 + kt2 * Real.sin φ ^ 4) /
            √(1 - kt2 * Real.sin φ ^ 2)) / C) := by rw [one_div_div, hnum_simp]
      _ = (ac * (1 - 2 * kt2 * Real.sin φ ^ 2 + kt2 * Real.sin φ ^ 4) /
            √(1 - kt2 * Real.sin φ ^ 2)) / N := by
            rw [div_mul_div_comm, mul_comm C _, mul_div_mul_right _ _ hC_ne]
      _ = g φ := by
          dsimp only [g, N]
          rw [div_div, mul_comm √(1 - kt2 * Real.sin φ ^ 2)]
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine (continuous_const.mul (by fun_prop)).div ?_ fun φ ↦ mul_ne_zero
      (mul_ne_zero (hmt_pos φ).ne' (hntb_pos φ).ne') (Real.sqrt_pos.mpr (hks_pos φ)).ne'
    exact ((by fun_prop : Continuous fun φ ↦
      (1 - mt * Real.sin φ ^ 2) * (1 - ntb * Real.sin φ ^ 2))).mul (Continuous.sqrt (by fun_prop))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv
    (hg_cont.intervalIntegrable 0 (π / 4))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv
    (hg_cont.intervalIntegrable (π / 4) (π / 2))
  have hF₁0 : F₁ 0 = 0 := by simp [F₁]
  have hF₁m : F₁ (π / 4) = Real.arctan (ac * √(1 - kt2 * Real.sin (π / 4) ^ 2)) := by
    simp [F₁, Real.tan_pi_div_four]
  have hF₂m : F₂ (π / 4) = Real.arctan (ac * √(1 - kt2 * Real.sin (π / 4) ^ 2)) := by
    have harg_pos : 0 < ac * √(1 - kt2 * Real.sin (π / 4) ^ 2) :=
      mul_pos hac_pos (Real.sqrt_pos.mpr (hks_pos (π / 4)))
    have hinv : (Real.cos (π / 4) / Real.sin (π / 4)) /
        (ac * √(1 - kt2 * Real.sin (π / 4) ^ 2)) =
        (ac * √(1 - kt2 * Real.sin (π / 4) ^ 2))⁻¹ := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), one_div]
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
      D⁻¹ * ((A + B + 1) * ((1 - mt * Real.sin φ ^ 2)⁻¹ *
          (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)) -
        (A - B + 1) * ((1 - ntb * Real.sin φ ^ 2)⁻¹ *
          (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)) +
        (A - B - 1) * (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)) := fun φ ↦ by
    have h1_s := (hmt_pos φ).ne'
    have h2_s := (hntb_pos φ).ne'
    rw [← Real.inv_sqrt_eq_rpow]
    set s := Real.sin φ ^ 2
    have hsin4 : Real.sin φ ^ 4 = s ^ 2 := by dsimp only [s]; ring
    have hpoly := nfp_tails_pi_decomp_alg A B s hd1_ne hBmAp1.ne' hD2.ne' h1_s h2_s
    dsimp only [g, ac]
    rw [hsin4]
    calc ((A + B - 1) / D * (1 - 2 * kt2 * s + kt2 * s ^ 2)) /
          ((1 - mt * s) * (1 - ntb * s) * √(1 - kt2 * s))
        = D⁻¹ * ((A + B - 1) * (1 - 2 * kt2 * s + kt2 * s ^ 2) /
            ((1 - mt * s) * (1 - ntb * s))) * (√(1 - kt2 * s))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv ((A + B - 1) * _),
              div_eq_mul_inv (A + B - 1)]
            ring
      _ = D⁻¹ * ((A + B + 1) * (1 - mt * s)⁻¹ - (A - B + 1) * (1 - ntb * s)⁻¹ +
            (A - B - 1)) * (√(1 - kt2 * s))⁻¹ := by rw [hpoly]
      _ = D⁻¹ * ((A + B + 1) * ((1 - mt * s)⁻¹ * (√(1 - kt2 * s))⁻¹) -
            (A - B + 1) * ((1 - ntb * s)⁻¹ * (√(1 - kt2 * s))⁻¹) +
            (A - B - 1) * (√(1 - kt2 * s))⁻¹) := by ring
  set g1 : ℝ → ℝ := fun φ ↦
    (1 - mt * Real.sin φ ^ 2)⁻¹ * (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set g2 : ℝ → ℝ := fun φ ↦
    (1 - ntb * Real.sin φ ^ 2)⁻¹ * (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  set gK : ℝ → ℝ := fun φ ↦ (1 - kt2 * Real.sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hi1 : IntervalIntegrable (fun φ ↦ (A + B + 1) * g1 φ) volume 0 (π / 2) :=
    (Real.intervalIntegrable_ellipticPiParam_integrand hmt_lt hkt2_lt 0 (π / 2)).const_mul _
  have hi2 : IntervalIntegrable (fun φ ↦ (A - B + 1) * g2 φ) volume 0 (π / 2) :=
    (Real.intervalIntegrable_ellipticPiParam_integrand hntb_lt hkt2_lt 0 (π / 2)).const_mul _
  have hiK : IntervalIntegrable (fun φ ↦ (A - B - 1) * gK φ) volume 0 (π / 2) :=
    ((Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hks_pos φ).ne').intervalIntegrable
      0 (π / 2)).const_mul _
  have hg_eq : (∫ φ in (0 : ℝ)..π / 2, g φ) =
      D⁻¹ * ((A + B + 1) * Real.ellipticPiParam mt kt2 -
        (A - B + 1) * TauCeti.Real.legendrePic kt ntb +
        (A - B - 1) * TauCeti.Real.legendreK kt) := by
    calc ∫ φ in (0 : ℝ)..π / 2, g φ
        = ∫ φ in (0 : ℝ)..π / 2, D⁻¹ * ((A + B + 1) * g1 φ - (A - B + 1) * g2 φ +
            (A - B - 1) * gK φ) :=
          intervalIntegral.integral_congr fun φ _ ↦ hg_decomp φ
      _ = D⁻¹ * ∫ φ in (0 : ℝ)..π / 2,
            ((A + B + 1) * g1 φ - (A - B + 1) * g2 φ + (A - B - 1) * gK φ) :=
          intervalIntegral.integral_const_mul _ _
      _ = D⁻¹ * ((∫ φ in (0 : ℝ)..π / 2, (A + B + 1) * g1 φ) -
            (∫ φ in (0 : ℝ)..π / 2, (A - B + 1) * g2 φ) +
            ∫ φ in (0 : ℝ)..π / 2, (A - B - 1) * gK φ) := by
          rw [intervalIntegral.integral_add (hi1.sub hi2) hiK,
            intervalIntegral.integral_sub hi1 hi2]
      _ = D⁻¹ * ((A + B + 1) * Real.ellipticPiParam mt kt2 -
            (A - B + 1) * TauCeti.Real.legendrePic kt ntb +
            (A - B - 1) * TauCeti.Real.legendreK kt) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
          have hp1 : ∫ φ in (0 : ℝ)..π / 2, g1 φ = Real.ellipticPiParam mt kt2 := by
            rw [Real.ellipticPiParam_def]
          have hp2 : ∫ φ in (0 : ℝ)..π / 2, g2 φ = TauCeti.Real.legendrePic kt ntb := by
            rw [← Real.ellipticPiParam_eq_legendrePic hkt2_pos.le, Real.ellipticPiParam_def]
          have hpk : ∫ φ in (0 : ℝ)..π / 2, gK φ = TauCeti.Real.legendreK kt := by
            rw [← TauCeti.Real.ellipticKParam_eq_legendreK hkt2_pos.le,
              TauCeti.Real.ellipticKParam_def]
          rw [hp1, hp2, hpk]
  rw [hg_int] at hg_eq
  calc (A + B + 1) * Real.ellipticPiParam mt kt2 -
        (A - B + 1) * TauCeti.Real.legendrePic kt ntb +
        (A - B - 1) * TauCeti.Real.legendreK kt
      = D * (π / 2) := by
          have hmul := congrArg (D * ·) hg_eq
          rw [← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul] at hmul
          exact hmul.symm
    _ = π * D / 2 := by ring

/-- **Modified phase identity in `NFP-t`**: for `0 < A` and `A < B - 1`,
`∫₀^π √((B + A cos τ)² - 1) dτ +`
`∫_{arcosh((B - 1)/A)}^{arcosh((B + 1)/A)} √(1 - (B - A cosh y)²) dy = π B`. -/
theorem rsjNfpTails_modified_phase_identity {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) +
      (∫ y in Real.arcosh ((B - 1) / A)..Real.arcosh ((B + 1) / A),
        Real.sqrt (1 - (B - A * Real.cosh y) ^ 2)) = π * B := by
  obtain ⟨_, _, _, _, _, hD2, _⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hD_pos : 0 < √(B ^ 2 - (A - 1) ^ 2) := Real.sqrt_pos.mpr hD2
  have hα := rsjNfpTailsAlphaReal_eq_legendre hAp hAB
  have hβ := rsjNfpTailsBetaImag_eq_legendre hAp hAB
  have hadd := rsjNfpTails_ellipticPi_addition hAp hAB
  dsimp only at hα hβ hadd
  set D := √(B ^ 2 - (A - 1) ^ 2)
  set kt2 := 4 * A / (B ^ 2 - (A - 1) ^ 2)
  set kt := √kt2
  set mt := 2 * A / (A - B - 1)
  set ntb := 2 / (B - A + 1)
  have hK_coeff : (A - B - 1) * (A + B + 1) / D - (A - B - 1) * (A - B + 1) / D =
      2 * B * (A - B - 1) / D := by
    field_simp [hD_pos.ne']
    ring
  rw [hα, hβ]
  calc (D * TauCeti.Real.legendreEc kt +
          (A - B - 1) * (A + B + 1) / D * TauCeti.Real.legendreK kt +
          2 * B * (A + B + 1) / D * Real.ellipticPiParam mt kt2) +
        (-(D * TauCeti.Real.legendreEc kt) -
          (A - B - 1) * (A - B + 1) / D * TauCeti.Real.legendreK kt -
          2 * B * (A - B + 1) / D * TauCeti.Real.legendrePic kt ntb)
      = 2 * B / D * ((A + B + 1) * Real.ellipticPiParam mt kt2 -
          (A - B + 1) * TauCeti.Real.legendrePic kt ntb) +
          ((A - B - 1) * (A + B + 1) / D - (A - B - 1) * (A - B + 1) / D) *
            TauCeti.Real.legendreK kt := by ring
    _ = 2 * B / D * ((A + B + 1) * Real.ellipticPiParam mt kt2 -
          (A - B + 1) * TauCeti.Real.legendrePic kt ntb +
          (A - B - 1) * TauCeti.Real.legendreK kt) := by rw [hK_coeff]; ring
    _ = 2 * B / D * (π * D / 2) := by rw [hadd]
    _ = π * B := by field_simp [hD_pos.ne']

/-- **Dehn-twist analytic continuation from SFP to `NFP-t`** (`main.tex:376, 938–945, 954, 1017`):
for `0 < A` and `A < B - 1`, `rsjKTildeSq A B > 1`, with reciprocal modulus
`1 / rsjKTildeSq A B = 4 A / D²` and complement `1 - 1 / rsjKTildeSq A B = (B² - (A + 1)²) / D²`.
Specializing `rsjDehnTwist_elliptic{E,K,Pi}` to `k = √(rsjKTildeSq A B)` and
`n_t = -(A + B - 1)/2 < 1` recovers:
`2 √A E_c - (A + B + 1)/√A K_c + B(A + B + 1)/√A Π_c(n_t, k') = I_{t,\alpha}^r - i I_{t,\alpha}^i`.
-/
theorem rsjNfpTails_dehnTwist_continuation {A B : ℝ} (hAp : 0 < A) (hAB : A < B - 1) :
    let kt2 := rsjKTildeSq A B
    let nt := -(A + B - 1) / 2
    let Ec := ∫ θ in (0 : ℝ)..π / 2, ((1 - kt2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
    let Kc := ∫ θ in (0 : ℝ)..π / 2, ((1 - kt2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)
    let Pic := ∫ θ in (0 : ℝ)..π / 2,
      ((1 - nt * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
        ((1 - kt2 * Real.sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)
    ((2 * √A : ℝ) : ℂ) * Ec - (((A + B + 1) / √A : ℝ) : ℂ) * Kc +
        ((B * (A + B + 1) / √A : ℝ) : ℂ) * Pic =
      ((∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) : ℝ) : ℂ) -
        Complex.I * ((∫ y in (0 : ℝ)..Real.arcosh ((B - 1) / A),
          Real.sqrt ((B - A * Real.cosh y) ^ 2 - 1) : ℝ) : ℂ) := by
  intro kt2 nt Ec Kc Pic
  obtain ⟨_, hBmA1, _, hApBm1, hApBp1, hD2, hDa2⟩ := nfpTails_posA_posB_ineqs hAp hAB
  have hD_pos : 0 < √(B ^ 2 - (A - 1) ^ 2) := Real.sqrt_pos.mpr hD2
  have hD2_sq : √(B ^ 2 - (A - 1) ^ 2) ^ 2 = B ^ 2 - (A - 1) ^ 2 := Real.sq_sqrt hD2.le
  have hkt2_gt : 1 < kt2 := by
    dsimp only [kt2]
    rw [rsjKTildeSq_apply, one_lt_div (by positivity : 0 < 4 * A)]
    linarith [hDa2]
  set k : ℝ := √kt2
  have hk_sq : k ^ 2 = kt2 := Real.sq_sqrt (zero_lt_one.trans hkt2_gt).le
  have hk_gt : 1 < k := Real.lt_sqrt_of_sq_lt (by simpa using hkt2_gt)
  have hnt_lt : nt < 1 := by dsimp [nt]; linarith
  have hEc_eq : Ec = ((k * TauCeti.Real.legendreEc k⁻¹ -
      (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹ : ℝ) : ℂ) +
      Complex.I * ((k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
        TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2) : ℝ) : ℂ) := by
    dsimp [Ec]; rw [← hk_sq]; exact rsjDehnTwist_ellipticE hk_gt
  have hKc_eq : Kc = ((TauCeti.Real.legendreK k⁻¹ / k : ℝ) : ℂ) -
      Complex.I * ((TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k : ℝ) : ℂ) := by
    dsimp [Kc]; rw [← hk_sq]; exact rsjDehnTwist_ellipticK hk_gt
  have hPic_eq : Pic = ((TauCeti.Real.legendrePic k⁻¹ (nt / k ^ 2) / k : ℝ) : ℂ) -
      Complex.I * ((TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2)
        (-nt * (k ^ 2 - 1) / ((1 - nt) * k ^ 2)) / (k * (1 - nt)) : ℝ) : ℂ) := by
    dsimp [Pic]; rw [← hk_sq]; exact rsjDehnTwist_ellipticPi hnt_lt hk_gt
  have hk_formula : k = √(B ^ 2 - (A - 1) ^ 2) / (2 * √A) := by
    dsimp only [k, kt2]
    rw [rsjKTildeSq_apply, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by norm_num]
  have hk_inv_eq : k⁻¹ = √(4 * A / (B ^ 2 - (A - 1) ^ 2)) := by
    dsimp only [k, kt2]
    rw [← Real.sqrt_inv, rsjKTildeSq_apply, inv_div]
  have hka_eq : √(1 - k⁻¹ ^ 2) = √((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)) := by
    rw [inv_pow, hk_sq]
    congr 1
    dsimp only [kt2]
    rw [rsjKTildeSq_apply]
    field_simp [hD2.ne', hAp.ne']
    ring
  have hnt_div_eq : nt / k ^ 2 = 2 * A / (A - B - 1) := by
    rw [hk_sq]
    dsimp only [nt, kt2]
    rw [rsjKTildeSq_apply]
    have hD2_fac : B ^ 2 - (A - 1) ^ 2 = (A + B - 1) * (B - A + 1) := by ring
    rw [hD2_fac]
    field_simp [hApBm1.ne', (by linarith : B - A + 1 ≠ 0), (by linarith : A - B - 1 ≠ 0)]
    ring
  have hmim_eq : -nt * (k ^ 2 - 1) / ((1 - nt) * k ^ 2) = (A - B + 1) / (A - B - 1) := by
    rw [hk_sq]
    dsimp only [nt, kt2]
    rw [rsjKTildeSq_apply]
    have h1nt : 1 - (-(A + B - 1) / 2) = (A + B + 1) / 2 := by ring
    rw [h1nt]
    field_simp [hAp.ne', hD2.ne', hApBp1.ne', (by linarith : A - B - 1 ≠ 0)]
    ring
  have hre_t := rsjNfpTailsAlphaReal_eq_legendre hAp hAB
  have him_t := rsjNfpTailsAlphaImag_eq_legendre hAp hAB
  have hkt_low_pos : 0 < 4 * A / (B ^ 2 - (A - 1) ^ 2) := div_pos (by positivity) hD2
  have hPi_param : TauCeti.Real.legendrePic √(4 * A / (B ^ 2 - (A - 1) ^ 2))
      (2 * A / (A - B - 1)) =
      Real.ellipticPiParam (2 * A / (A - B - 1)) (4 * A / (B ^ 2 - (A - 1) ^ 2)) := by
    rw [Real.ellipticPiParam_eq_legendrePic hkt_low_pos.le]
  have hsqA : √A ^ 2 = A := Real.sq_sqrt hAp.le
  have hsqrtA_ne : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
  have hk_mul_A : 2 * √A * k = √(B ^ 2 - (A - 1) ^ 2) := by
    rw [hk_formula]; field_simp [hsqrtA_ne]
  have hRe_part :
      2 * √A * (k * TauCeti.Real.legendreEc k⁻¹ -
          (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹) -
        ((A + B + 1) / √A) * (TauCeti.Real.legendreK k⁻¹ / k) +
        (B * (A + B + 1) / √A) * (TauCeti.Real.legendrePic k⁻¹ (nt / k ^ 2) / k) =
      ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
    rw [hre_t, hk_inv_eq, hnt_div_eq, hPi_param]
    have hE_c : 2 * √A * k = √(B ^ 2 - (A - 1) ^ 2) := hk_mul_A
    have hK_c : -(2 * √A * ((k ^ 2 - 1) / k)) - ((A + B + 1) / √A) / k =
        (A - B - 1) * (A + B + 1) / √(B ^ 2 - (A - 1) ^ 2) := by
      rw [hk_sq, hk_formula]
      dsimp only [kt2]
      rw [rsjKTildeSq_apply]
      field_simp [hsqrtA_ne, hD_pos.ne', hAp.ne', hD2.ne']
      rw [hsqA]
      ring
    have hPi_c : (B * (A + B + 1) / √A) / k =
        2 * B * (A + B + 1) / √(B ^ 2 - (A - 1) ^ 2) := by
      rw [hk_formula]
      field_simp [hsqrtA_ne, hD_pos.ne']
    linear_combination
      TauCeti.Real.legendreEc √(4 * A / (B ^ 2 - (A - 1) ^ 2)) * hE_c +
      TauCeti.Real.legendreK √(4 * A / (B ^ 2 - (A - 1) ^ 2)) * hK_c +
      Real.ellipticPiParam (2 * A / (A - B - 1)) (4 * A / (B ^ 2 - (A - 1) ^ 2)) * hPi_c
  have hIm_part :
      2 * √A * (k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
          TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2)) +
        ((A + B + 1) / √A) * (TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k) -
        (B * (A + B + 1) / √A) *
          (TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2)
            (-nt * (k ^ 2 - 1) / ((1 - nt) * k ^ 2)) / (k * (1 - nt))) =
      -(∫ y in (0 : ℝ)..Real.arcosh ((B - 1) / A),
        Real.sqrt ((B - A * Real.cosh y) ^ 2 - 1)) := by
    rw [him_t, hka_eq, hmim_eq]
    have hE_c : 2 * √A * k = √(B ^ 2 - (A - 1) ^ 2) := hk_mul_A
    have hK_c : -(2 * √A * k / k ^ 2) + ((A + B + 1) / √A) / k =
        -(2 * (A - B - 1) / √(B ^ 2 - (A - 1) ^ 2)) := by
      rw [hk_sq, hk_formula]
      dsimp only [kt2]
      rw [rsjKTildeSq_apply]
      field_simp [hsqrtA_ne, hD_pos.ne', hAp.ne', hD2.ne']
      rw [hD2_sq]
      ring
    have hPi_c : -((B * (A + B + 1) / √A) / (k * (1 - nt))) =
        -(4 * B / √(B ^ 2 - (A - 1) ^ 2)) := by
      rw [hk_formula]
      dsimp only [nt]
      have h1nt : 1 - -(A + B - 1) / 2 = (A + B + 1) / 2 := by ring
      rw [h1nt]
      field_simp [hsqrtA_ne, hD_pos.ne', hApBp1.ne']
      ring
    set E_val := TauCeti.Real.legendreEc √((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2))
    set K_val := TauCeti.Real.legendreK √((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2))
    set Pi_val := TauCeti.Real.legendrePic
      √((B ^ 2 - (A + 1) ^ 2) / (B ^ 2 - (A - 1) ^ 2)) ((A - B + 1) / (A - B - 1))
    linear_combination E_val * hE_c + K_val * hK_c + Pi_val * hPi_c
  rw [hEc_eq, hKc_eq, hPic_eq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact hRe_part
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
      zero_add, zero_sub]
    linear_combination hIm_part

/-- **`NFP-t` sign symmetries for `B < -1 - |A|` and `A < 0`**:
1. For `0 < A` and `B < -1 - A`, the reflection `τ ↦ π - τ` equates
   `∫₀^π √((B + A cos τ)² - 1) = ∫₀^π √((-B + A cos τ)² - 1)`, while `B ↦ -B` equates the
   `B + A cosh y` tail integrals to the `(A, -B)` integrals evaluated above, giving
   `I_{t,α}^{real}(A, B) + I_{t,β}^{seg}(A, B) = π (-B)`.
2. For `A < 0` in `IsNoFoldTails A B`, `IsNoFoldTails (-A) B` holds, `τ ↦ π - τ` maps `(A, B)`
   to `(-A, B)` across `I_{t,α}^{real}`, `I_{t,α}^{im}`, and `I_{t,β}^{seg}`, and preserves the
   modified phase law `I_{t,α}^{real} + I_{t,β}^{seg} = π |B|`. -/
theorem rsjNfpTails_neg_B_and_neg_A_symmetries :
    (∀ {A B : ℝ}, 0 < A → B < -1 - A →
      (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..π, Real.sqrt ((-B + A * Real.cos τ) ^ 2 - 1)) ∧
      (∫ y in (0 : ℝ)..Real.arcosh ((-B - 1) / A), Real.sqrt ((B + A * Real.cosh y) ^ 2 - 1) =
        ∫ y in (0 : ℝ)..Real.arcosh ((-B - 1) / A), Real.sqrt ((-B - A * Real.cosh y) ^ 2 - 1)) ∧
      (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) +
        (∫ y in Real.arcosh ((-B - 1) / A)..Real.arcosh ((-B + 1) / A),
          Real.sqrt (1 - (B + A * Real.cosh y) ^ 2)) = π * (-B)) ∧
    (∀ {A B : ℝ}, A < 0 → IsNoFoldTails A B →
      IsNoFoldTails (-A) B ∧
      (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + (-A) * Real.cos τ) ^ 2 - 1)) ∧
      (∫ y in (0 : ℝ)..Real.arcosh ((|B| - 1) / |A|),
          Real.sqrt ((|B| + A * Real.cosh y) ^ 2 - 1) =
        ∫ y in (0 : ℝ)..Real.arcosh ((|B| - 1) / (-A)),
          Real.sqrt ((|B| - (-A) * Real.cosh y) ^ 2 - 1)) ∧
      (∫ y in Real.arcosh ((|B| - 1) / |A|)..Real.arcosh ((|B| + 1) / |A|),
          Real.sqrt (1 - (|B| + A * Real.cosh y) ^ 2) =
        ∫ y in Real.arcosh ((|B| - 1) / (-A))..Real.arcosh ((|B| + 1) / (-A)),
          Real.sqrt (1 - (|B| - (-A) * Real.cosh y) ^ 2)) ∧
      (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) +
        (∫ y in Real.arcosh ((|B| - 1) / |A|)..Real.arcosh ((|B| + 1) / |A|),
          Real.sqrt (1 - (|B| + A * Real.cosh y) ^ 2)) = π * |B|) := by
  refine ⟨?_, ?_⟩
  · intro A B hAp hBn
    have hid := rsjNfpTails_modified_phase_identity hAp (by linarith : A < -B - 1)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π (a := (0 : ℝ)) (b := π)
    simp only [sub_zero, sub_self] at hcomp
    have hre : ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..π, Real.sqrt ((-B + A * Real.cos τ) ^ 2 - 1) := by
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [Real.cos_pi_sub, show (B + A * -Real.cos τ) ^ 2 = (-B + A * Real.cos τ) ^ 2 by ring]
    have him1 : ∫ y in (0 : ℝ)..Real.arcosh ((-B - 1) / A),
          Real.sqrt ((B + A * Real.cosh y) ^ 2 - 1) =
        ∫ y in (0 : ℝ)..Real.arcosh ((-B - 1) / A),
          Real.sqrt ((-B - A * Real.cosh y) ^ 2 - 1) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show (B + A * Real.cosh y) ^ 2 = (-B - A * Real.cosh y) ^ 2 by ring]
    have him2 : ∫ y in Real.arcosh ((-B - 1) / A)..Real.arcosh ((-B + 1) / A),
          Real.sqrt (1 - (B + A * Real.cosh y) ^ 2) =
        ∫ y in Real.arcosh ((-B - 1) / A)..Real.arcosh ((-B + 1) / A),
          Real.sqrt (1 - (-B - A * Real.cosh y) ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show (B + A * Real.cosh y) ^ 2 = (-B - A * Real.cosh y) ^ 2 by ring]
    exact ⟨hre, him1, by rw [hre, him2]; exact hid⟩
  · intro A B hAn hT
    have hT' : IsNoFoldTails (-A) B := by
      rw [isNoFoldTails_iff, abs_neg, ← isNoFoldTails_iff]
      exact hT
    have hAp : 0 < -A := neg_pos.mpr hAn
    rw [isNoFoldTails_iff, abs_of_neg hAn] at hT
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) π (a := (0 : ℝ)) (b := π)
    simp only [sub_zero, sub_self] at hcomp
    have hre : ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
        ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + (-A) * Real.cos τ) ^ 2 - 1) := by
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [Real.cos_pi_sub, show (B + A * -Real.cos τ) ^ 2 = (B + (-A) * Real.cos τ) ^ 2 by ring]
    have him1 : ∫ y in (0 : ℝ)..Real.arcosh ((|B| - 1) / |A|),
          Real.sqrt ((|B| + A * Real.cosh y) ^ 2 - 1) =
        ∫ y in (0 : ℝ)..Real.arcosh ((|B| - 1) / (-A)),
          Real.sqrt ((|B| - (-A) * Real.cosh y) ^ 2 - 1) := by
      rw [abs_of_neg hAn]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring_nf
    have hseg : ∫ y in Real.arcosh ((|B| - 1) / |A|)..Real.arcosh ((|B| + 1) / |A|),
          Real.sqrt (1 - (|B| + A * Real.cosh y) ^ 2) =
        ∫ y in Real.arcosh ((|B| - 1) / (-A))..Real.arcosh ((|B| + 1) / (-A)),
          Real.sqrt (1 - (|B| - (-A) * Real.cosh y) ^ 2) := by
      rw [abs_of_neg hAn]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring_nf
    have hphase : (∫ τ in (0 : ℝ)..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) +
        (∫ y in Real.arcosh ((|B| - 1) / |A|)..Real.arcosh ((|B| + 1) / |A|),
          Real.sqrt (1 - (|B| + A * Real.cosh y) ^ 2)) = π * |B| := by
      rw [hre, hseg]
      rcases le_or_gt 0 B with hB0 | hBn
      · have hB_eq : |B| = B := abs_of_nonneg hB0
        rw [hB_eq]
        exact rsjNfpTails_modified_phase_identity hAp (by linarith)
      · have hB_eq : |B| = -B := abs_of_neg hBn
        have hcomp2 := intervalIntegral.integral_comp_sub_left
          (fun τ : ℝ ↦ Real.sqrt ((B + (-A) * Real.cos τ) ^ 2 - 1)) π (a := (0 : ℝ)) (b := π)
        simp only [sub_zero, sub_self] at hcomp2
        have hre_neg : ∫ τ in (0 : ℝ)..π, Real.sqrt ((B + (-A) * Real.cos τ) ^ 2 - 1) =
            ∫ τ in (0 : ℝ)..π, Real.sqrt ((-B + (-A) * Real.cos τ) ^ 2 - 1) := by
          rw [← hcomp2]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [Real.cos_pi_sub,
            show (B + (-A) * -Real.cos τ) ^ 2 = (-B + (-A) * Real.cos τ) ^ 2 by ring]
        rw [hB_eq, hre_neg]
        exact rsjNfpTails_modified_phase_identity hAp (by linarith)
    exact ⟨hT', hre, him1, hseg, hphase⟩

end Papers.arxiv_2608_00579

end
