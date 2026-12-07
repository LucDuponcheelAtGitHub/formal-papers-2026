module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_09970.HierarchicalSplitting
public import Papers.arxiv_2605_09970.LevelHypergraph
public import Papers.arxiv_2605_09970.SingleRoundFiber

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Level-Wise Expectation and Variance Analysis (Lemmas 3 and 4)

This module formalizes Appendix C (`\label{section:analysis_of_level_hypergraph}`) of Pham and Ta
(arXiv:2605.09970v2), establishing the conditional expectation bound (Lemma 3,
`\label{lem:expectation}`) and conditional variance bound (Lemma 4, `\label{lem:variance}`) for the
number of unidentified non-defective candidate triples at level `ℓ`:

1. **Lemma 3 (`lem:expectation`) & single-triple survival bounds**:
   `typical_fp_cond_bound` (`≤ 149 / C₁`), `prob_notElimRoundSet_le`,
   `prob_notElimLevelSet_le_inv_336` (`ℙ[ℰ_{uvw}] ≤ 1 / 336` for `C₁ ≥ 155`, `C₂ = C₁^3`), and
   `lemma_expectation_unidentified_le` (`𝔼_ℓ[∑ E_{uvw}] ≤ E_max / 2`).
2. **Lemma 4 (`lem:variance`)**:
   uniform pairwise covariance bound `Cov_ℓ(E_T, E_{T'}) ≤ R / B^3 ≤ 2 / mBar^(1/3)` across all
   distinct non-defective triples `T ≠ T'` (`covariance_unidentified_off_diag_le`) and total
   variance bound `Var_ℓ(∑ E_{uvw}) ≤ 56449 * E_max^2 / mBar^(1/3)`
   (`lemma_variance_unidentified_le`).

## Main declarations

- `Papers.«arxiv-2605.09970».prob_notElimLevelSet_le_inv_336`,
  `Papers.«arxiv-2605.09970».lemma_expectation_unidentified_le`,
  `Papers.«arxiv-2605.09970».lemma_expectation_unidentified_of_isTypical_le`: Lemma 3
  (`\label{lem:expectation}`).
- `Papers.«arxiv-2605.09970».covariance_unidentified_off_diag_le`,
  `Papers.«arxiv-2605.09970».lemma_variance_unidentified_le`,
  `Papers.«arxiv-2605.09970».lemma_variance_unidentified_of_isTypical_le`: Lemma 4
  (`\label{lem:variance}`).

## Source correspondence

- `main_v1.tex`:
  - Section 3.3, Lemma 3 (`\label{lem:expectation}`): `lemma_expectation_unidentified_le`.
  - Section 3.3, Lemma 4 (`\label{lem:variance}`): `lemma_variance_unidentified_le`.
- `appendix.tex`:
  - Section C.1 (`\label{section:analysis_of_level_hypergraph}`): four-event false-positive bound
    and `1 / 336` single-triple survival bound.
  - Section C.2: pairwise covariance and total variance bound.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2605_09970

/-! ### 1. Parameter bounds and Lemma 3 (`lem:expectation`) -/

section Lemma3Expectation

lemma two_le_rpow_one_third {mBar : ℝ} (hm : 8 ≤ mBar) :
    2 ≤ mBar ^ ((1 : ℝ) / 3) := by
  have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact h8.trans_le (Real.rpow_le_rpow (by norm_num) hm (by norm_num))

lemma four_le_rpow_two_thirds {mBar : ℝ} (hm : 8 ≤ mBar) :
    4 ≤ mBar ^ ((2 : ℝ) / 3) := by
  have h8 : (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact h8.trans_le (Real.rpow_le_rpow (by norm_num) hm (by norm_num))

lemma one_le_minLevel_of_eight_le {mBar : ℝ} (hm : 8 ≤ mBar) :
    1 ≤ minLevel mBar := by
  rw [minLevel_def, Nat.one_le_iff_ne_zero]
  intro h0
  have hceil : Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) ≤ 0 := by
    have := Nat.le_ceil (Real.logb 3 (mBar ^ ((1 : ℝ) / 3)))
    rw [h0] at this
    exact_mod_cast this
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (mBar ^ ((1 : ℝ) / 3)) ≤ 0 := by
    have hdiv := (div_le_iff₀ hlog3).mp (by simpa [Real.logb] using hceil)
    linarith
  have hlog_pos : 0 < Real.log (mBar ^ ((1 : ℝ) / 3)) :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (two_le_rpow_one_third hm))
  linarith

lemma mBar_rpow_one_third_le_eMax (θ : ℝ) {mBar : ℝ} (hm : 8 ≤ mBar) :
    mBar ^ ((1 : ℝ) / 3) ≤ eMax θ mBar := by
  have hm1 : 1 ≤ mBar := by linarith
  have hrpow_le_m : mBar ^ ((1 : ℝ) / 3) ≤ mBar := by
    calc mBar ^ ((1 : ℝ) / 3)
        ≤ mBar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      _ = mBar := Real.rpow_one mBar
  rw [eMax_def]
  split_ifs with hθ
  · linarith
  · have hlog : 1 ≤ Real.log mBar := by
      have hexp : Real.exp 1 ≤ mBar := Real.exp_one_lt_three.le.trans (by linarith)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hlogsq : 1 ≤ (Real.log mBar) ^ 2 := by nlinarith
    nlinarith

lemma typical_fp_cond_bound {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 1 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsUpperTypical θ mBar ε H) :
    (nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
      (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
      (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
      3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
      3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
      3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ≤
      149 / (C₁ : ℝ) := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have hr2_pos : 0 < mBar ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by exact_mod_cast hC₁
  have hC₁_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
  have hB_ge : (C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3) ≤ (numBuckets C₁ mBar : ℝ) :=
    le_numBuckets hC₁ hm_pos
  have hB_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) :=
    lt_of_lt_of_le (mul_pos hC₁_pos hr1_pos) hB_ge
  have hg_ge : mBar ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ ℓ :=
    (rpow_one_third_le_three_pow_minLevel hm_pos).trans
      (pow_le_pow_right₀ (by norm_num) hmin)
  have hg_pos : (0 : ℝ) < (3 : ℝ) ^ ℓ := by positivity
  have hr_mul : mBar ^ ((1 : ℝ) / 3) * mBar ^ ((2 : ℝ) / 3) = mBar := by
    rw [← Real.rpow_add hm_pos]
    norm_num
  have hr_sq : (mBar ^ ((1 : ℝ) / 3)) ^ 2 = mBar ^ ((2 : ℝ) / 3) := by
    rw [sq, ← Real.rpow_add hm_pos]
    norm_num
  have hr_cube : (mBar ^ ((1 : ℝ) / 3)) ^ 3 = mBar := by
    rw [pow_succ, sq, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
    norm_num
  obtain ⟨hE_card, hnu1, hnu2, hd11, hd12, hd21⟩ := htyp.2 ℓ hmin hℓL
  have h1 : (nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ≤ 3 / (C₁ : ℝ) := by
    rw [nu1Max_def] at hnu1
    split_ifs at hnu1 with hθ
    · have hg2_ge : mBar ^ ((2 : ℝ) / 3) ≤ ((3 : ℝ) ^ ℓ) ^ 2 := by
        rw [← hr_sq]
        exact pow_le_pow_left₀ hr1_pos.le hg_ge 2
      have hnu1_le : (nu1 H ℓ : ℝ) ≤ 3 * mBar ^ ((1 : ℝ) / 3) := by
        refine hnu1.trans ?_
        rw [div_le_iff₀ (sq_pos_of_pos hg_pos)]
        conv_lhs => rw [← hr_mul]
        nlinarith
      calc (nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)
          ≤ (3 * mBar ^ ((1 : ℝ) / 3)) / ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) :=
            div_le_div₀ (by positivity) hnu1_le (mul_pos hC₁_pos hr1_pos) hB_ge
        _ = 3 / (C₁ : ℝ) := by field_simp [hC₁_pos.ne', hr1_pos.ne']
    · calc (nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)
          ≤ (3 * mBar ^ ((1 : ℝ) / 3)) / ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) :=
            div_le_div₀ (by positivity) hnu1 (mul_pos hC₁_pos hr1_pos) hB_ge
        _ = 3 / (C₁ : ℝ) := by field_simp [hC₁_pos.ne', hr1_pos.ne']
  have h2 : (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 ≤ 9 / (C₁ : ℝ) := by
    rw [nu2Max_def] at hnu2
    have hB2_ge : (C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3) ≤ (numBuckets C₁ mBar : ℝ) ^ 2 := by
      calc (C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3)
          = ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) ^ 2 := by rw [mul_pow, hr_sq]
        _ ≤ (numBuckets C₁ mBar : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hB_ge 2
    have hnu2_le : (nu2 H ℓ : ℝ) ≤ 9 * mBar ^ ((2 : ℝ) / 3) := by
      split_ifs at hnu2 with hθ
      · refine hnu2.trans ?_
        rw [div_le_iff₀ hg_pos]
        calc 9 * mBar
            = 9 * mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) := by
              rw [mul_assoc, mul_comm (mBar ^ ((2 : ℝ) / 3)), hr_mul]
          _ ≤ 9 * mBar ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ℓ :=
              mul_le_mul_of_nonneg_left hg_ge (by positivity)
      · exact hnu2
    calc (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2
        ≤ (9 * mBar ^ ((2 : ℝ) / 3)) / ((C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3)) :=
          div_le_div₀ (by positivity) hnu2_le (by positivity) hB2_ge
      _ = 9 / (C₁ : ℝ) ^ 2 := by field_simp [hC₁_pos.ne', hr2_pos.ne']
      _ ≤ 9 / (C₁ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hC₁_pos
          (by nlinarith)
  have h3 : (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 ≤ 2 / (C₁ : ℝ) := by
    have hE_le : (#H.edges : ℝ) ≤ 2 * mBar := htyp.1.trans (by nlinarith)
    have hB3_ge : (C₁ : ℝ) ^ 3 * mBar ≤ (numBuckets C₁ mBar : ℝ) ^ 3 := by
      calc (C₁ : ℝ) ^ 3 * mBar
          = ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) ^ 3 := by rw [mul_pow, hr_cube]
        _ ≤ (numBuckets C₁ mBar : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hB_ge 3
    calc (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3
        ≤ (2 * mBar) / ((C₁ : ℝ) ^ 3 * mBar) :=
          div_le_div₀ (by positivity) hE_le (by positivity) hB3_ge
      _ = 2 / (C₁ : ℝ) ^ 3 := by field_simp [hC₁_pos.ne', hm_pos.ne']
      _ ≤ 2 / (C₁ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hC₁_pos
          (by nlinarith [sq_nonneg (C₁ : ℝ)])
  have h4 : 3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ≤ 54 / (C₁ : ℝ) := by
    rw [d11Max_def] at hd11
    calc 3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)
        ≤ (54 * mBar ^ ((1 : ℝ) / 3)) / ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) :=
          div_le_div₀ (by positivity) (by linarith) (mul_pos hC₁_pos hr1_pos) hB_ge
      _ = 54 / (C₁ : ℝ) := by field_simp [hC₁_pos.ne', hr1_pos.ne']
  have h5 : 3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 ≤ 27 / (C₁ : ℝ) := by
    rw [d12Max_def] at hd12
    have hB2_ge : (C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3) ≤ (numBuckets C₁ mBar : ℝ) ^ 2 := by
      calc (C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3)
          = ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) ^ 2 := by rw [mul_pow, hr_sq]
        _ ≤ (numBuckets C₁ mBar : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hB_ge 2
    calc 3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2
        ≤ (27 * mBar ^ ((2 : ℝ) / 3)) / ((C₁ : ℝ) ^ 2 * mBar ^ ((2 : ℝ) / 3)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hB2_ge
      _ = 27 / (C₁ : ℝ) ^ 2 := by field_simp [hC₁_pos.ne', hr2_pos.ne']
      _ ≤ 27 / (C₁ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hC₁_pos
          (by nlinarith)
  have h6 : 3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ≤ 54 / (C₁ : ℝ) := by
    rw [d21Max_def] at hd21
    calc 3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)
        ≤ (54 * mBar ^ ((1 : ℝ) / 3)) / ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) :=
          div_le_div₀ (by positivity) (by linarith) (mul_pos hC₁_pos hr1_pos) hB_ge
      _ = 54 / (C₁ : ℝ) := by field_simp [hC₁_pos.ne', hr1_pos.ne']
  have hsum : 3 / (C₁ : ℝ) + 9 / (C₁ : ℝ) + 2 / (C₁ : ℝ) +
      54 / (C₁ : ℝ) + 27 / (C₁ : ℝ) + 54 / (C₁ : ℝ) = 149 / (C₁ : ℝ) := by ring
  linarith

lemma prob_notElimRoundSet_le {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsUpperTypical θ mBar ε H)
    {T : Finset (Fin (3 ^ ℓ))} (hT3 : #T = 3) (hnd : ¬ isDefectiveTripleSet L ℓ H T) :
    (roundUnifMeasure ℓ (numBuckets C₁ mBar)).real
        (notElimRoundSet L ℓ (numBuckets C₁ mBar) H T :
          Set (RoundDesign ℓ (numBuckets C₁ mBar))) ≤
      1 - (1 / (numBuckets C₁ mBar : ℝ) ^ 2) * (1 - 149 / (C₁ : ℝ)) := by
  have h3pow : 3 ≤ 3 ^ ℓ :=
    (by decide : 3 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide)
      ((one_le_minLevel_of_eight_le hm).trans hmin))
  have hB1 : 1 ≤ numBuckets C₁ mBar := numBuckets_pos C₁ mBar
  have hB_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) := by exact_mod_cast hB1
  have hB2_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) ^ 2 := sq_pos_of_pos hB_pos
  have heq := prob_notElimRoundSet_eq_one_sub_add_fp hℓL hB1 H hT3 h3pow
  have hfp := prob_fpRoundSet_le hB1 H hT3 hnd hℓL
  have hcond := typical_fp_cond_bound (C₁ := C₁) (by omega) hm hε hmin hℓL htyp
  have hfp2 : (roundUnifMeasure ℓ (numBuckets C₁ mBar)).real
      (fpRoundSet L ℓ (numBuckets C₁ mBar) H T :
        Set (RoundDesign ℓ (numBuckets C₁ mBar))) ≤
      (1 / (numBuckets C₁ mBar : ℝ) ^ 2) * (149 / (C₁ : ℝ)) := by
    have hmul : ((nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
        (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
        (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
        3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
        3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
        3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)) /
        (numBuckets C₁ mBar : ℝ) ^ 2 ≤
        (149 / (C₁ : ℝ)) / (numBuckets C₁ mBar : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcond hB2_pos.le
    have hrew : ((nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
        (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
        (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
        3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
        3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
        3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)) /
        (numBuckets C₁ mBar : ℝ) ^ 2 =
        (nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
        (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 4 +
        (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 5 +
        3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
        3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 4 +
        3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 := by
      field_simp [hB_pos.ne']
    rw [← hrew] at hfp
    calc (roundUnifMeasure ℓ (numBuckets C₁ mBar)).real
          (fpRoundSet L ℓ (numBuckets C₁ mBar) H T :
            Set (RoundDesign ℓ (numBuckets C₁ mBar)))
        ≤ ((nu1 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
            (nu2 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
            (#H.edges : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 +
            3 * (deg11 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) +
            3 * (deg12 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 +
            3 * (deg21 H ℓ : ℝ) / (numBuckets C₁ mBar : ℝ)) /
            (numBuckets C₁ mBar : ℝ) ^ 2 := hfp
      _ ≤ (149 / (C₁ : ℝ)) / (numBuckets C₁ mBar : ℝ) ^ 2 := hmul
      _ = (1 / (numBuckets C₁ mBar : ℝ) ^ 2) * (149 / (C₁ : ℝ)) := by ring
  linarith

private lemma exp_exponent_ge_const {C₁ : ℕ} (hC₁ : 155 ≤ C₁) {mBar : ℝ} (hm : 8 ≤ mBar) :
    (119 : ℝ) / 20 ≤
      ((numRounds (C₁ ^ 3) mBar : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2) *
        (1 - 149 / (C₁ : ℝ)) := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_ge : 2 ≤ mBar ^ ((1 : ℝ) / 3) := two_le_rpow_one_third hm
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := by linarith
  have hr2_pos : 0 < mBar ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have hr_sq : (mBar ^ ((1 : ℝ) / 3)) ^ 2 = mBar ^ ((2 : ℝ) / 3) := by
    rw [sq, ← Real.rpow_add hm_pos]
    norm_num
  have hC₁_ge : (155 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by linarith
  have hB_lt : (numBuckets C₁ mBar : ℝ) < ((C₁ : ℝ) + 1 / 2) * mBar ^ ((1 : ℝ) / 3) := by
    have hlt := numBuckets_lt_add_one (by omega : 1 ≤ C₁) hm_pos
    linarith
  have hB_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) := by exact_mod_cast numBuckets_pos C₁ mBar
  have hB2_lt : (numBuckets C₁ mBar : ℝ) ^ 2 ≤ ((C₁ : ℝ) + 1 / 2) ^ 2 * mBar ^ ((2 : ℝ) / 3) := by
    calc (numBuckets C₁ mBar : ℝ) ^ 2
        ≤ (((C₁ : ℝ) + 1 / 2) * mBar ^ ((1 : ℝ) / 3)) ^ 2 :=
          pow_le_pow_left₀ hB_pos.le hB_lt.le 2
      _ = ((C₁ : ℝ) + 1 / 2) ^ 2 * mBar ^ ((2 : ℝ) / 3) := by rw [mul_pow, hr_sq]
  have hR_ge : (C₁ : ℝ) ^ 3 * mBar ^ ((2 : ℝ) / 3) ≤ (numRounds (C₁ ^ 3) mBar : ℝ) := by
    have := le_numRounds (C₂ := C₁ ^ 3) (Nat.one_le_pow 3 C₁ (by omega)) hm_pos
    simpa [Nat.cast_pow] using this
  have hRB2 : (C₁ : ℝ) ^ 3 / ((C₁ : ℝ) + 1 / 2) ^ 2 ≤
      (numRounds (C₁ ^ 3) mBar : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 := by
    calc (C₁ : ℝ) ^ 3 / ((C₁ : ℝ) + 1 / 2) ^ 2
        = ((C₁ : ℝ) ^ 3 * mBar ^ ((2 : ℝ) / 3)) /
            (((C₁ : ℝ) + 1 / 2) ^ 2 * mBar ^ ((2 : ℝ) / 3)) := by
          field_simp [hr2_pos.ne']
      _ ≤ (numRounds (C₁ ^ 3) mBar : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hR_ge (sq_pos_of_pos hB_pos) hB2_lt
  have h149_nn : 0 ≤ 1 - 149 / (C₁ : ℝ) := by
    rw [sub_nonneg, div_le_one hC₁_pos]
    linarith
  have hrat : (119 : ℝ) / 20 ≤ ((C₁ : ℝ) ^ 3 / ((C₁ : ℝ) + 1 / 2) ^ 2) * (1 - 149 / (C₁ : ℝ)) := by
    have hrew : ((C₁ : ℝ) ^ 3 / ((C₁ : ℝ) + 1 / 2) ^ 2) * (1 - 149 / (C₁ : ℝ)) =
        (C₁ : ℝ) ^ 2 * ((C₁ : ℝ) - 149) / ((C₁ : ℝ) + 1 / 2) ^ 2 := by
      field_simp [hC₁_pos.ne']
    rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hd : 0 ≤ (C₁ : ℝ) - 155 := by linarith
    nlinarith [sq_nonneg ((C₁ : ℝ) - 155)]
  exact hrat.trans (mul_le_mul_of_nonneg_right hRB2 h149_nn)

private lemma inv_exp_119_20_le : Real.exp (-((119 : ℝ) / 20)) ≤ 1 / 336 := by
  have hexp_gt : (336 : ℝ) < Real.exp ((119 : ℝ) / 20) := by
    have hsum : (336 : ℝ) < ∑ i ∈ Finset.range 10, ((119 : ℝ) / 20) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 119 / 20) 10)
  rw [Real.exp_neg, inv_eq_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_gt.le

/-- Single-triple survival probability bound at level `ℓ`: for `155 ≤ C₁`, `C₂ = C₁ ^ 3`,
`8 ≤ mBar`, `ε ≤ 1`, and a non-defective triple `T` (`#T = 3`),
`ℙ[T survives level ℓ] ≤ 1 / 336`. -/
theorem prob_notElimLevelSet_le_inv_336 {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsUpperTypical θ mBar ε H)
    {T : Finset (Fin (3 ^ ℓ))} (hT3 : #T = 3) (hnd : ¬ isDefectiveTripleSet L ℓ H T) :
    (levelUnifMeasure ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)).real
        (notElimLevelSet L ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) H T :
          Set (LevelDesign ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar))) ≤
      1 / 336 := by
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  have hp1_le := prob_notElimRoundSet_le hC₁ hm hε hmin hℓL htyp hT3 hnd
  have hp1_nn : 0 ≤ (roundUnifMeasure ℓ B).real
      (notElimRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) :=
    measureReal_nonneg
  let y : ℝ := (1 / (B : ℝ) ^ 2) * (1 - 149 / (C₁ : ℝ))
  have hexp_step : (roundUnifMeasure ℓ B).real
      (notElimRoundSet L ℓ B H T : Set (RoundDesign ℓ B)) ≤ Real.exp (-y) := by
    refine hp1_le.trans ?_
    have := Real.add_one_le_exp (-y)
    linarith
  rw [prob_notElimLevelSet]
  calc ((roundUnifMeasure ℓ B).real (notElimRoundSet L ℓ B H T : Set (RoundDesign ℓ B))) ^ R
      ≤ (Real.exp (-y)) ^ R := pow_le_pow_left₀ hp1_nn hexp_step R
    _ = Real.exp (-(R : ℝ) * y) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-((119 : ℝ) / 20)) := by
        refine Real.exp_le_exp.mpr ?_
        have hex := exp_exponent_ge_const hC₁ hm
        have hrew : (R : ℝ) * y = ((R : ℝ) / (B : ℝ) ^ 2) * (1 - 149 / (C₁ : ℝ)) := by
          dsimp only [y]
          ring
        linarith
    _ ≤ 1 / 336 := inv_exp_119_20_le

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        integrable_finset_sum_real μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Lemma 3 (`lem:expectation`)**: for any upper-typical hypergraph `H`, `C₁ ≥ 155`, `C₂ = C₁^3`,
and candidate set `PD` at level `ℓ ∈ [minLevel mBar, L]` with `#PD ≤ 168 * eMax θ mBar`, the
expected number of unidentified non-defective triples satisfies
`𝔼_ℓ[∑ E_{uvw}] ≤ eMax θ mBar / 2`. -/
theorem lemma_expectation_unidentified_le {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsUpperTypical θ mBar ε H)
    {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD_card : ∀ T ∈ PD, #T = 3)
    (hPD_size : (#PD : ℝ) ≤ 168 * eMax θ mBar) :
    (∫ D, (∑ T ∈ (@Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
        (Classical.decPred _) PD),
        unidentifiedTripleIndicator L ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) H T D)
      ∂(levelUnifMeasure ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar))) ≤
      eMax θ mBar / 2 := by
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let μ := levelUnifMeasure ℓ R B
  let PD_nd := @Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
    (Classical.decPred _) PD
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  have : Nonempty (LevelDesign ℓ R B) := nonemptyLevelDesign ℓ R hB_pos
  have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have hint : ∀ T ∈ PD_nd, Integrable (unidentifiedTripleIndicator L ℓ R B H T) μ :=
    fun T _ ↦ integrable_indFinset μ _
  change (∫ D, (∑ T ∈ PD_nd, unidentifiedTripleIndicator L ℓ R B H T D) ∂μ) ≤ eMax θ mBar / 2
  rw [integral_finset_sum_real μ PD_nd hint]
  have hsub_le : (#PD_nd : ℝ) ≤ (#PD : ℝ) := by
    exact_mod_cast @Finset.card_filter_le _ PD _ (Classical.decPred _)
  calc ∑ T ∈ PD_nd, ∫ D, unidentifiedTripleIndicator L ℓ R B H T D ∂μ
      = ∑ T ∈ PD_nd, μ.real (notElimLevelSet L ℓ R B H T : Set (LevelDesign ℓ R B)) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        exact integral_indFinset μ _
    _ ≤ ∑ _T ∈ PD_nd, (1 / 336 : ℝ) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        obtain ⟨hTPD, hTnd⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hT
        exact prob_notElimLevelSet_le_inv_336 hC₁ hm hε hmin hℓL htyp (hPD_card T hTPD) hTnd
    _ = (#PD_nd : ℝ) * (1 / 336 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (168 * eMax θ mBar) * (1 / 336 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (hsub_le.trans hPD_size) (by norm_num)
    _ = eMax θ mBar / 2 := by ring

/-- Corollary of Lemma 3 (`lem:expectation`) directly under `IsTypical θ mBar ε H`. -/
theorem lemma_expectation_unidentified_of_isTypical_le {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsTypical θ mBar ε H)
    {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD_card : ∀ T ∈ PD, #T = 3)
    (hPD_size : (#PD : ℝ) ≤ 168 * eMax θ mBar) :
    (∫ D, (∑ T ∈ (@Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
        (Classical.decPred _) PD),
        unidentifiedTripleIndicator L ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) H T D)
      ∂(levelUnifMeasure ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar))) ≤
      eMax θ mBar / 2 :=
  lemma_expectation_unidentified_le hC₁ hm hε hmin hℓL htyp.isUpperTypical hPD_card hPD_size

end Lemma3Expectation

/-! ### 2. Pairwise covariance and Lemma 4 (`lem:variance`) -/

section Lemma4Variance

private lemma pow_sub_pow_le_mul_max {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ R : ℕ, x ^ R - y ^ R ≤ (R : ℝ) * max 0 (x - y)
  | 0 => by simp
  | R + 1 => by
      have ih := pow_sub_pow_le_mul_max hx0 hx1 hy0 hy1 R
      have hyR0 : 0 ≤ y ^ R := pow_nonneg hy0 R
      have hyR1 : y ^ R ≤ 1 := pow_le_one₀ hy0 hy1
      have hmax0 : 0 ≤ max 0 (x - y) := le_max_left 0 (x - y)
      have hxy_le : x - y ≤ max 0 (x - y) := le_max_right 0 (x - y)
      have h1 : x * (x ^ R - y ^ R) ≤ 1 * ((R : ℝ) * max 0 (x - y)) := by
        by_cases hxy : y ≤ x
        · have hdiff0 : 0 ≤ x ^ R - y ^ R := sub_nonneg.mpr (pow_le_pow_left₀ hy0 hxy R)
          exact mul_le_mul hx1 ih hdiff0 (by norm_num)
        · push Not at hxy
          have hdiff0 : x ^ R - y ^ R ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hx0 hxy.le R)
          calc x * (x ^ R - y ^ R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hdiff0
            _ ≤ 1 * ((R : ℝ) * max 0 (x - y)) := by positivity
      have h2 : y ^ R * (x - y) ≤ 1 * max 0 (x - y) := by
        by_cases hxy : 0 ≤ x - y
        · exact mul_le_mul hyR1 hxy_le hxy (by norm_num)
        · push Not at hxy
          calc y ^ R * (x - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hyR0 hxy.le
            _ ≤ 1 * max 0 (x - y) := by positivity
      calc x ^ (R + 1) - y ^ (R + 1)
          = x * (x ^ R - y ^ R) + y ^ R * (x - y) := by ring
        _ ≤ 1 * ((R : ℝ) * max 0 (x - y)) + 1 * max 0 (x - y) := add_le_add h1 h2
        _ = ((R + 1 : ℕ) : ℝ) * max 0 (x - y) := by
            push_cast
            ring

lemma covariance_unidentified_off_diag_le {L ℓ R B : ℕ} (hℓL : ℓ ≤ L) (hB : 1 ≤ B)
    (H : UniformHypergraph 3 (Fin (3 ^ L)))
    {T₁ T₂ : Finset (Fin (3 ^ ℓ))} (hT₁ : #T₁ = 3) (hT₂ : #T₂ = 3) (hne : T₁ ≠ T₂) :
    cov[unidentifiedTripleIndicator L ℓ R B H T₁,
      unidentifiedTripleIndicator L ℓ R B H T₂; levelUnifMeasure ℓ R B] ≤
      (R : ℝ) / (B : ℝ) ^ 3 := by
  classical
  have : Nonempty (LevelDesign ℓ R B) := nonemptyLevelDesign ℓ R hB
  have : IsProbabilityMeasure (levelUnifMeasure ℓ R B) :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  rw [unidentifiedTripleIndicator_def, unidentifiedTripleIndicator_def, covariance_indFinset,
    prob_notElimLevelSet_inter, prob_notElimLevelSet, prob_notElimLevelSet, ← mul_pow]
  let μ₁ := roundUnifMeasure ℓ B
  let E₁ : Finset (RoundDesign ℓ B) := notElimRoundSet L ℓ B H T₁
  let E₂ : Finset (RoundDesign ℓ B) := notElimRoundSet L ℓ B H T₂
  have hcard_all : Fintype.card (RoundDesign ℓ B) = B ^ (3 ^ ℓ) := by simp
  have hBpow_pos : (0 : ℝ) < ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by
    have : 0 < B ^ (3 ^ ℓ) := pow_pos (by omega) _
    exact_mod_cast this
  have hprob_le_one : ∀ S : Finset (RoundDesign ℓ B), μ₁.real (S : Set (RoundDesign ℓ B)) ≤ 1 := by
    intro S
    dsimp only [μ₁]
    rw [roundUnifMeasure_def, uniformOn_univ_real_finset, hcard_all]
    exact (div_le_one hBpow_pos).mpr (by exact_mod_cast (Finset.card_le_univ S).trans_eq hcard_all)
  let p₁₂ : ℝ := μ₁.real ((E₁ ∩ E₂ : Finset (RoundDesign ℓ B)) : Set (RoundDesign ℓ B))
  let p₁ : ℝ := μ₁.real (E₁ : Set (RoundDesign ℓ B))
  let p₂ : ℝ := μ₁.real (E₂ : Set (RoundDesign ℓ B))
  have hp₁₂_0 : 0 ≤ p₁₂ := measureReal_nonneg
  have hp₁₂_1 : p₁₂ ≤ 1 := hprob_le_one (E₁ ∩ E₂)
  have hp₁_0 : 0 ≤ p₁ := measureReal_nonneg
  have hp₁_1 : p₁ ≤ 1 := hprob_le_one E₁
  have hp₂_0 : 0 ≤ p₂ := measureReal_nonneg
  have hp₂_1 : p₂ ≤ 1 := hprob_le_one E₂
  have hprod0 : 0 ≤ p₁ * p₂ := mul_nonneg hp₁_0 hp₂_0
  have hprod1 : p₁ * p₂ ≤ 1 := (mul_le_mul hp₁_1 hp₂_1 hp₂_0 zero_le_one).trans_eq (one_mul 1)
  let A₁ : Finset (RoundDesign ℓ B) := elimRoundSet L ℓ B H T₁
  let A₂ : Finset (RoundDesign ℓ B) := elimRoundSet L ℓ B H T₂
  have h_compl : ∀ (T : Finset (Fin (3 ^ ℓ))),
      #(notElimRoundSet L ℓ B H T) + #(elimRoundSet L ℓ B H T) = B ^ (3 ^ ℓ) :=
    card_notElimRoundSet_add_card_elimRoundSet L ℓ B H
  have h_compl_inter : #(E₁ ∩ E₂) + #(A₁ ∪ A₂) = B ^ (3 ^ ℓ) := by
    have hdisj : Disjoint (E₁ ∩ E₂) (A₁ ∪ A₂) := by
      rw [Finset.disjoint_left]
      intro h hh1 hh2
      obtain ⟨hE1, hE2⟩ := Finset.mem_inter.mp hh1
      rcases Finset.mem_union.mp hh2 with hA1 | hA2
      · exact (mem_notElimRoundSet_iff.mp hE1) (mem_elimRoundSet_iff.mp hA1)
      · exact (mem_notElimRoundSet_iff.mp hE2) (mem_elimRoundSet_iff.mp hA2)
    have hunion : (E₁ ∩ E₂) ∪ (A₁ ∪ A₂) = Finset.univ := by
      ext h
      simp only [E₁, E₂, A₁, A₂, Finset.mem_union, Finset.mem_inter,
        mem_notElimRoundSet_iff, mem_elimRoundSet_iff, Finset.mem_univ, iff_true]
      by_cases h1 : isEliminatedInRound L ℓ B H h T₁
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : isEliminatedInRound L ℓ B H h T₂
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h2⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard_all]
  have h_ui : #(A₁ ∪ A₂) + #(A₁ ∩ A₂) = #A₁ + #A₂ := Finset.card_union_add_card_inter A₁ A₂
  have hA1_sub : A₁ ⊆ sameBucketSet (3 ^ ℓ) B T₁ := by
    intro h hh
    obtain ⟨t, hsub, _⟩ := (Finset.mem_filter.mp hh).2
    rw [tripleBlocks_subset_roundTestSet_iff hℓL] at hsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, hsub⟩⟩
  have hA2_sub : A₂ ⊆ sameBucketSet (3 ^ ℓ) B T₂ := by
    intro h hh
    obtain ⟨t, hsub, _⟩ := (Finset.mem_filter.mp hh).2
    rw [tripleBlocks_subset_roundTestSet_iff hℓL] at hsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, hsub⟩⟩
  have hA12_le : (#(A₁ ∩ A₂) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ) ≤ 1 / (B : ℝ) ^ 3 := by
    have hcard12 :
        (#(A₁ ∩ A₂) : ℝ) ≤ (#(sameBucketSet (3 ^ ℓ) B T₁ ∩ sameBucketSet (3 ^ ℓ) B T₂) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter hA1_sub hA2_sub)
    exact (div_le_div_of_nonneg_right hcard12 hBpow_pos.le).trans
      (prob_sameBucketSet_inter_le hB hT₁ hT₂ hne)
  let q₁ : ℝ := (#A₁ : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)
  let q₂ : ℝ := (#A₂ : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)
  let q₁₂ : ℝ := (#(A₁ ∩ A₂) : ℝ) / ((B ^ (3 ^ ℓ) : ℕ) : ℝ)
  have hp₁_eq : p₁ = 1 - q₁ := by
    dsimp only [p₁, q₁, E₁, A₁, μ₁]
    rw [roundUnifMeasure_def, uniformOn_univ_real_finset, hcard_all]
    have h1 : (#(notElimRoundSet L ℓ B H T₁) : ℝ) + (#(elimRoundSet L ℓ B H T₁) : ℝ) =
        ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by exact_mod_cast h_compl T₁
    have h2 : (#(notElimRoundSet L ℓ B H T₁) : ℝ) =
        ((B ^ (3 ^ ℓ) : ℕ) : ℝ) - (#(elimRoundSet L ℓ B H T₁) : ℝ) := by linarith
    rw [h2, sub_div, div_self hBpow_pos.ne']
  have hp₂_eq : p₂ = 1 - q₂ := by
    dsimp only [p₂, q₂, E₂, A₂, μ₁]
    rw [roundUnifMeasure_def, uniformOn_univ_real_finset, hcard_all]
    have h1 : (#(notElimRoundSet L ℓ B H T₂) : ℝ) + (#(elimRoundSet L ℓ B H T₂) : ℝ) =
        ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by exact_mod_cast h_compl T₂
    have h2 : (#(notElimRoundSet L ℓ B H T₂) : ℝ) =
        ((B ^ (3 ^ ℓ) : ℕ) : ℝ) - (#(elimRoundSet L ℓ B H T₂) : ℝ) := by linarith
    rw [h2, sub_div, div_self hBpow_pos.ne']
  have hp₁₂_eq : p₁₂ = 1 - q₁ - q₂ + q₁₂ := by
    dsimp only [p₁₂, q₁, q₂, q₁₂, μ₁]
    rw [roundUnifMeasure_def, uniformOn_univ_real_finset, hcard_all]
    have h1 : (#(E₁ ∩ E₂) : ℝ) + (#(A₁ ∪ A₂) : ℝ) = ((B ^ (3 ^ ℓ) : ℕ) : ℝ) := by
      exact_mod_cast h_compl_inter
    have h2 : (#(A₁ ∪ A₂) : ℝ) + (#(A₁ ∩ A₂) : ℝ) = (#A₁ : ℝ) + (#A₂ : ℝ) := by
      exact_mod_cast h_ui
    have h3 : (#(E₁ ∩ E₂) : ℝ) =
        ((B ^ (3 ^ ℓ) : ℕ) : ℝ) - (#A₁ : ℝ) - (#A₂ : ℝ) + (#(A₁ ∩ A₂) : ℝ) := by linarith
    rw [h3, add_div, sub_div, sub_div, div_self hBpow_pos.ne']
  have hdiff_le : p₁₂ - p₁ * p₂ ≤ 1 / (B : ℝ) ^ 3 := by
    have hq1_nn : 0 ≤ q₁ := by positivity
    have hq2_nn : 0 ≤ q₂ := by positivity
    have hident : p₁₂ - p₁ * p₂ = q₁₂ - q₁ * q₂ := by
      rw [hp₁₂_eq, hp₁_eq, hp₂_eq]
      ring
    rw [hident]
    nlinarith [mul_nonneg hq1_nn hq2_nn]
  have hmax_le : max 0 (p₁₂ - p₁ * p₂) ≤ 1 / (B : ℝ) ^ 3 :=
    max_le (by positivity) hdiff_le
  calc p₁₂ ^ R - (p₁ * p₂) ^ R
      ≤ (R : ℝ) * max 0 (p₁₂ - p₁ * p₂) := pow_sub_pow_le_mul_max hp₁₂_0 hp₁₂_1 hprod0 hprod1 R
    _ ≤ (R : ℝ) * (1 / (B : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg R)
    _ = (R : ℝ) / (B : ℝ) ^ 3 := by ring

private lemma numRounds_div_numBuckets_cube_le {C₁ : ℕ} (hC₁ : 155 ≤ C₁) {mBar : ℝ}
    (hm : 8 ≤ mBar) :
    (numRounds (C₁ ^ 3) mBar : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3 ≤
      2 / mBar ^ ((1 : ℝ) / 3) := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have hr2_ge : 4 ≤ mBar ^ ((2 : ℝ) / 3) := four_le_rpow_two_thirds hm
  have hr_mul : mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) = mBar := by
    rw [← Real.rpow_add hm_pos]
    norm_num
  have hr_cube : (mBar ^ ((1 : ℝ) / 3)) ^ 3 = mBar := by
    rw [pow_succ, sq, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
    norm_num
  have hC₁_ge : (155 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := by linarith
  have hR_lt : (numRounds (C₁ ^ 3) mBar : ℝ) ≤ ((C₁ : ℝ) ^ 3 + 1 / 4) * mBar ^ ((2 : ℝ) / 3) := by
    have hlt := numRounds_lt_add_one (C₂ := C₁ ^ 3) (Nat.one_le_pow 3 C₁ (by omega)) hm_pos
    push_cast at hlt
    linarith
  have hB_ge : (C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3) ≤ (numBuckets C₁ mBar : ℝ) :=
    le_numBuckets (by omega : 1 ≤ C₁) hm_pos
  have hB3_ge : (C₁ : ℝ) ^ 3 * mBar ≤ (numBuckets C₁ mBar : ℝ) ^ 3 := by
    calc (C₁ : ℝ) ^ 3 * mBar
        = ((C₁ : ℝ) * mBar ^ ((1 : ℝ) / 3)) ^ 3 := by rw [mul_pow, hr_cube]
      _ ≤ (numBuckets C₁ mBar : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hB_ge 3
  have hB_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) := by
    exact_mod_cast numBuckets_pos C₁ mBar
  have hB3_pos : (0 : ℝ) < (numBuckets C₁ mBar : ℝ) ^ 3 := pow_pos hB_pos 3
  calc (numRounds (C₁ ^ 3) mBar : ℝ) / (numBuckets C₁ mBar : ℝ) ^ 3
      ≤ (((C₁ : ℝ) ^ 3 + 1 / 4) * mBar ^ ((2 : ℝ) / 3)) / ((C₁ : ℝ) ^ 3 * mBar) :=
        div_le_div₀ (by positivity) hR_lt (by positivity) hB3_ge
    _ ≤ 2 / mBar ^ ((1 : ℝ) / 3) := by
        rw [div_le_div_iff₀ (by positivity) hr1_pos]
        have hrew : ((C₁ : ℝ) ^ 3 + 1 / 4) * mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) =
            ((C₁ : ℝ) ^ 3 + 1 / 4) * mBar := by
          rw [mul_assoc, hr_mul]
        have hC_ineq : ((C₁ : ℝ) ^ 3 + 1 / 4) * mBar ≤ 2 * ((C₁ : ℝ) ^ 3 * mBar) := by
          have : (C₁ : ℝ) ^ 3 + 1 / 4 ≤ 2 * (C₁ : ℝ) ^ 3 := by nlinarith [sq_nonneg (C₁ : ℝ)]
          calc ((C₁ : ℝ) ^ 3 + 1 / 4) * mBar
              ≤ (2 * (C₁ : ℝ) ^ 3) * mBar := mul_le_mul_of_nonneg_right this hm_pos.le
            _ = 2 * ((C₁ : ℝ) ^ 3 * mBar) := by ring
        linarith

/-- **Lemma 4 (`lem:variance`)**: for any upper-typical hypergraph `H`, `C₁ ≥ 155`, `C₂ = C₁^3`,
and candidate set `PD` at level `ℓ ∈ [minLevel mBar, L]` with `#PD ≤ 168 * eMax θ mBar`, the
variance of the number of unidentified non-defective triples satisfies
`Var_ℓ(∑ E_{uvw}) ≤ 56449 * (eMax θ mBar)^2 / mBar^(1/3)`. -/
theorem lemma_variance_unidentified_le {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsUpperTypical θ mBar ε H)
    {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD_card : ∀ T ∈ PD, #T = 3)
    (hPD_size : (#PD : ℝ) ≤ 168 * eMax θ mBar) :
    ProbabilityTheory.variance
        (fun D ↦ ∑ T ∈ (@Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
          (Classical.decPred _) PD),
          unidentifiedTripleIndicator L ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) H T D)
        (levelUnifMeasure ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)) ≤
      56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) := by
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let μ := levelUnifMeasure ℓ R B
  let PD_nd := @Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
    (Classical.decPred _) PD
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  have : Nonempty (LevelDesign ℓ R B) := nonemptyLevelDesign ℓ R hB_pos
  have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have hmem : ∀ T ∈ PD_nd, MemLp (unidentifiedTripleIndicator L ℓ R B H T) 2 μ :=
    fun T _ ↦ memLp_indFinset μ _
  have hsum_fn : (fun D ↦ ∑ T ∈ PD_nd, unidentifiedTripleIndicator L ℓ R B H T D) =
      ∑ T ∈ PD_nd, unidentifiedTripleIndicator L ℓ R B H T := by
    funext D
    simp
  change ProbabilityTheory.variance
      (fun D ↦ ∑ T ∈ PD_nd, unidentifiedTripleIndicator L ℓ R B H T D) μ ≤
    56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3)
  rw [hsum_fn, ProbabilityTheory.variance_sum' hmem]
  have hsub_le : (#PD_nd : ℝ) ≤ 168 * eMax θ mBar :=
    (by exact_mod_cast @Finset.card_filter_le _ PD _ (Classical.decPred _) :
      (#PD_nd : ℝ) ≤ (#PD : ℝ)).trans hPD_size
  have hRB3 := numRounds_div_numBuckets_cube_le hC₁ hm
  have hcov_pair : ∀ T₁ ∈ PD_nd, ∀ T₂ ∈ PD_nd,
      cov[unidentifiedTripleIndicator L ℓ R B H T₁,
        unidentifiedTripleIndicator L ℓ R B H T₂; μ] ≤
        (if T₁ = T₂ then (1 / 336 : ℝ) else 2 / mBar ^ ((1 : ℝ) / 3)) := by
    intro T₁ hT₁ T₂ hT₂
    split_ifs with heq
    · subst heq
      obtain ⟨hT₁_PD, hT₁_nd⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hT₁
      refine (variance_indFinset_le μ _).trans ?_
      exact prob_notElimLevelSet_le_inv_336 hC₁ hm hε hmin hℓL htyp (hPD_card T₁ hT₁_PD) hT₁_nd
    · obtain ⟨hT₁_PD, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hT₁
      obtain ⟨hT₂_PD, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hT₂
      exact (covariance_unidentified_off_diag_le hℓL hB_pos H
        (hPD_card T₁ hT₁_PD) (hPD_card T₂ hT₂_PD) heq).trans hRB3
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have heMax_ge : mBar ^ ((1 : ℝ) / 3) ≤ eMax θ mBar := mBar_rpow_one_third_le_eMax θ hm
  have heMax_nn : 0 ≤ eMax θ mBar := hr1_pos.le.trans heMax_ge
  have heMax_self : eMax θ mBar ≤ (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) := by
    rw [le_div_iff₀ hr1_pos, sq]
    exact mul_le_mul_of_nonneg_left heMax_ge heMax_nn
  calc ∑ T₁ ∈ PD_nd, ∑ T₂ ∈ PD_nd,
        cov[unidentifiedTripleIndicator L ℓ R B H T₁,
          unidentifiedTripleIndicator L ℓ R B H T₂; μ]
      ≤ ∑ T₁ ∈ PD_nd, ∑ T₂ ∈ PD_nd,
          (if T₁ = T₂ then (1 / 336 : ℝ) else 2 / mBar ^ ((1 : ℝ) / 3)) := by
        refine Finset.sum_le_sum fun T₁ hT₁ ↦ Finset.sum_le_sum fun T₂ hT₂ ↦ ?_
        exact hcov_pair T₁ hT₁ T₂ hT₂
    _ ≤ ∑ T₁ ∈ PD_nd, ((1 / 336 : ℝ) + (#PD_nd : ℝ) * (2 / mBar ^ ((1 : ℝ) / 3))) := by
        refine Finset.sum_le_sum fun T₁ hT₁ ↦ ?_
        have hdiag : (∑ T₂ ∈ PD_nd, if T₁ = T₂ then (1 / 336 : ℝ) else 0) = 1 / 336 := by
          simp [hT₁]
        have hoff : (∑ T₂ ∈ PD_nd, if T₁ = T₂ then 0 else (2 / mBar ^ ((1 : ℝ) / 3))) ≤
            (#PD_nd : ℝ) * (2 / mBar ^ ((1 : ℝ) / 3)) := by
          calc ∑ T₂ ∈ PD_nd, (if T₁ = T₂ then 0 else (2 / mBar ^ ((1 : ℝ) / 3)))
              ≤ ∑ _T₂ ∈ PD_nd, (2 / mBar ^ ((1 : ℝ) / 3)) := by
                refine Finset.sum_le_sum fun T₂ _ ↦ ?_
                split_ifs
                · positivity
                · exact le_rfl
            _ = (#PD_nd : ℝ) * (2 / mBar ^ ((1 : ℝ) / 3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hsplit : (∑ T₂ ∈ PD_nd, if T₁ = T₂ then (1 / 336 : ℝ) else 2 / mBar ^ ((1 : ℝ) / 3)) =
            (∑ T₂ ∈ PD_nd, if T₁ = T₂ then (1 / 336 : ℝ) else 0) +
            (∑ T₂ ∈ PD_nd, if T₁ = T₂ then 0 else (2 / mBar ^ ((1 : ℝ) / 3))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
          split_ifs <;> ring
        linarith
    _ = (#PD_nd : ℝ) * (1 / 336 : ℝ) + (#PD_nd : ℝ) ^ 2 * (2 / mBar ^ ((1 : ℝ) / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (168 * eMax θ mBar) * (1 / 336 : ℝ) +
          (168 * eMax θ mBar) ^ 2 * (2 / mBar ^ ((1 : ℝ) / 3)) := by
        have h1 : (#PD_nd : ℝ) * (1 / 336 : ℝ) ≤ (168 * eMax θ mBar) * (1 / 336 : ℝ) :=
          mul_le_mul_of_nonneg_right hsub_le (by norm_num)
        have h2 : (#PD_nd : ℝ) ^ 2 * (2 / mBar ^ ((1 : ℝ) / 3)) ≤
            (168 * eMax θ mBar) ^ 2 * (2 / mBar ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le 2) (by positivity)
        linarith
    _ = eMax θ mBar / 2 + 56448 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) := by ring
    _ ≤ (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) +
          56448 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) := by linarith
    _ = 56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) := by ring

/-- Corollary of Lemma 4 (`lem:variance`) directly under `IsTypical θ mBar ε H`. -/
theorem lemma_variance_unidentified_of_isTypical_le {L ℓ C₁ : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ ℓ) (hℓL : ℓ ≤ L)
    (htyp : IsTypical θ mBar ε H)
    {PD : Finset (Finset (Fin (3 ^ ℓ)))}
    (hPD_card : ∀ T ∈ PD, #T = 3)
    (hPD_size : (#PD : ℝ) ≤ 168 * eMax θ mBar) :
    ProbabilityTheory.variance
        (fun D ↦ ∑ T ∈ (@Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
          (Classical.decPred _) PD),
          unidentifiedTripleIndicator L ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) H T D)
        (levelUnifMeasure ℓ (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)) ≤
      56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) :=
  lemma_variance_unidentified_le hC₁ hm hε hmin hℓL htyp.isUpperTypical hPD_card hPD_size

end Lemma4Variance

end Papers.arxiv_2605_09970
