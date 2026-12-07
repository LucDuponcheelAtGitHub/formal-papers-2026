module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09569.LowerBoundCore
public import Papers.arxiv_2605_09569.LowerBoundMGF
public import Papers.arxiv_2605_09569.LowerBoundRates
public import Papers.arxiv_2605_09569.LowerBoundTruncRates
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General-Sparsity Lower Bound, Max-Test Simplification, and Upper-Bound Rate Bridge

Completes the lower bound on the minimax detection risk (`arXiv:2605.09569v2` Appendix A.1,
Theorem 1 Part 1) together with the remaining Appendix A.3.1 rate simplifications
(`lem_simplification_rate_max_test` and `lem_simplified_rate_for_UB`).

## Main declarations

- Max-test regime: `lem_simplification_rate_max_test_rates`,
  `lem_simplification_rate_max_test_of_ge`, `lem_simplification_rate_max_test`.
- Upper-bound rate comparison (`lem_simplified_rate_for_UB`): `ubRate_le_mul_mainRate`,
  `lem_simplified_rate_for_UB`.
- Full minimax risk lower bound: `minimaxRisk_lower_bound`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Appendix A.1
(`sec_pf_lb_general`) and Appendix A.3.1 (`lem_simplification_rate_max_test`,
`lem_simplified_rate_for_UB`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory

/-! ### Max-Test Regime Rate Simplification (`lem_simplification_rate_max_test`) -/
section MaxTestSimplification

private lemma lem_max_test_s2_le_four {bar_c : ℝ} (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) {s₁ s₂ d₁ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₁s₁ : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hs₂_lt : (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) :
    (s₂ : ℝ) ≤ 4 * s₁ * Real.log ((d₁ : ℝ) / s₁) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hd₁_sq : (2 * Real.exp 1) ^ 2 ≤ (d₁ : ℝ) / s₁ := (le_div_iff₀ hs₁p).mpr hd₁s₁
  have hd₁p : (0 : ℝ) < d₁ := by
    have : (0 : ℝ) < (2 * Real.exp 1) ^ 2 * s₁ := by positivity
    linarith only [this, hd₁s₁]
  obtain ⟨hz_ge, h4log, _⟩ := sparse_ratio_facts hbar0 hbar1 hs₁ hs₂ hsparse
  set z : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
  set L : ℝ := Real.log z
  have hz_gt_e : Real.exp 1 < z := by
    have h1 : Real.exp 1 < 2 * Real.exp 1 := by linarith only [Real.exp_pos 1]
    have h2 : 2 * Real.exp 1 ≤ (2 * Real.exp 1) ^ (4 : ℕ) :=
      le_self_pow₀ (by linarith only [he1]) (by norm_num)
    exact (h1.trans_le h2).trans_le hz_ge
  have hL_pos : 0 < L := by
    have hlog2e : 1 < Real.log (2 * Real.exp 1) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith only [he1])
    linarith only [h4log, hlog2e]
  have h2d1_e : Real.exp 1 < 2 * ((d₁ : ℝ) / s₁) := by
    have h1 : Real.exp 1 < (2 * Real.exp 1) ^ 2 := by nlinarith only [he1]
    linarith only [h1, hd₁_sq, Real.exp_pos 1]
  have hratio : z / L ≤ (2 * ((d₁ : ℝ) / s₁)) / 2 := by
    have h1 : z / L < (d₁ : ℝ) / s₁ := by
      calc z / L = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (s₂ / L) := by dsimp [z]; ring
        _ < (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * s₁ := by gcongr; exact (div_lt_iff₀ hL_pos).mpr hs₂_lt
        _ = (d₁ : ℝ) / s₁ := by field_simp [hs₁p.ne']
    linarith only [h1]
  have hlogs := lem_logs_i hz_gt_e h2d1_e hratio
  have hlog2 : Real.log (2 * ((d₁ : ℝ) / s₁)) ≤ 2 * Real.log ((d₁ : ℝ) / s₁) := by
    have h2 : (2 : ℝ) ≤ (d₁ : ℝ) / s₁ := by
      have : (2 : ℝ) < (2 * Real.exp 1) ^ 2 := by nlinarith only [he1]
      exact this.le.trans hd₁_sq
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith only [Real.log_le_log zero_lt_two h2]
  have h1 : z ≤ (2 * ((d₁ : ℝ) / s₁)) * (2 * Real.log ((d₁ : ℝ) / s₁)) :=
    hlogs.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity))
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 / d₁)
  have hl : z * ((s₁ : ℝ) ^ 2 / d₁) = s₂ := by dsimp [z]; field_simp [hs₁p.ne', hd₁p.ne']
  have hr : (2 * ((d₁ : ℝ) / s₁)) * (2 * Real.log ((d₁ : ℝ) / s₁)) * ((s₁ : ℝ) ^ 2 / d₁) =
      4 * s₁ * Real.log ((d₁ : ℝ) / s₁) := by field_simp [hs₁p.ne', hd₁p.ne']; ring
  linarith only [hmul, hl, hr]

private lemma lem_simplification_rate_max_test_f {bar_c : ℝ} (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ A₀ ≥ Real.exp (Real.exp 4), (4 : ℝ) ≤ A₀ ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ →
        A₀ * s₁ ≤ d₁ → A₀ * s₂ ≤ d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        (s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂) ≤ s₁ →
        (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) ≤
          (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
  let A₀ : ℝ := max (Real.exp (Real.exp 4)) (max ((8 / bar_c) ^ 2) (bar_c⁻¹ * 16))
  refine ⟨A₀, le_max_left _ _, ?_, ?_⟩
  · have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (4 : ℝ) ≤ Real.exp 4 := by
      have h4e : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h2e]
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
      nlinarith only [h4e]
    have hexp : Real.exp 4 ≤ Real.exp (Real.exp 4) := by
      have h := Real.add_one_le_exp (Real.exp 4); linarith only [h]
    exact h4.trans (hexp.trans (le_max_left _ _))
  · intro s₁ s₂ d₁ d₂ hs₁ hs₂ hd₁_A hd₂_A hsparse hs₁_ge
    have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
    have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
    let a₁ : ℝ := (d₁ : ℝ) / s₁
    let a₂ : ℝ := (d₂ : ℝ) / s₂
    let x : ℝ := (s₂ : ℝ) / s₁
    have ha₁_A : A₀ ≤ a₁ := (le_div_iff₀ hs₁p).mpr hd₁_A
    have ha₂_A : A₀ ≤ a₂ := (le_div_iff₀ hs₂p).mpr hd₂_A
    have hA_exp : Real.exp (Real.exp 4) ≤ A₀ := le_max_left _ _
    have hlog_a1 : Real.exp 4 ≤ Real.log a₁ := by
      have h1 : Real.exp (Real.exp 4) ≤ a₁ := hA_exp.trans ha₁_A
      simpa using Real.log_le_log (Real.exp_pos _) h1
    have hlog_a2 : Real.exp 4 ≤ Real.log a₂ := by
      have h1 : Real.exp (Real.exp 4) ≤ a₂ := hA_exp.trans ha₂_A
      simpa using Real.log_le_log (Real.exp_pos _) h1
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h4_le_exp4 : (4 : ℝ) ≤ Real.exp 4 := by
      have h4e : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h2e]
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
      nlinarith only [h4e]
    have hexp_exp4 : Real.exp 4 ≤ Real.exp (Real.exp 4) := by
      linarith only [Real.add_one_le_exp (Real.exp 4)]
    have ha₁_gt1 : 1 < a₁ := by linarith only [h4_le_exp4, hexp_exp4, hA_exp, ha₁_A]
    have ha₂_gt1 : 1 < a₂ := by linarith only [h4_le_exp4, hexp_exp4, hA_exp, ha₂_A]
    have hlog1 : 4 ≤ Real.log a₁ := h4_le_exp4.trans hlog_a1
    have hlog2 : 4 ≤ Real.log a₂ := h4_le_exp4.trans hlog_a2
    let l : ℝ := (bar_c * a₁)⁻¹
    let u : ℝ := (Real.log a₂)⁻¹
    have hl0 : 0 < l := by positivity
    have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hlog2])
    have hlx : l ≤ x := by
      dsimp [l, x, a₁]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = (s₁ : ℝ) ^ 2 / (s₁ : ℝ) ^ 2 := (div_self (pow_ne_zero 2 hs₁p.ne')).symm
        _ ≤ (bar_c * d₁ * s₂) / (s₁ : ℝ) ^ 2 := by gcongr
        _ = ((s₂ : ℝ) / s₁) * (bar_c * ((d₁ : ℝ) / s₁)) := by ring
    have hxu : x ≤ u := by
      dsimp [x, u, a₂]
      rw [div_le_iff₀ hs₁p]
      calc (s₂ : ℝ) = (s₂ * Real.log ((d₂ : ℝ) / s₂)) * (Real.log ((d₂ : ℝ) / s₂))⁻¹ :=
            (mul_inv_cancel_right₀ (by linarith only [hlog2]) _).symm
        _ ≤ s₁ * (Real.log ((d₂ : ℝ) / s₂))⁻¹ := by gcongr
        _ = (Real.log ((d₂ : ℝ) / s₂))⁻¹ * s₁ := mul_comm _ _
    have hfl : 0 ≤ Real.log (a₁ * l * Real.log a₂) - l * Real.log (a₂ * Real.log a₁ / l) := by
      have ha₁l : a₁ * l * Real.log a₂ = bar_c⁻¹ * Real.log a₂ := by
        dsimp [l]; field_simp [hbar0.ne', (zero_lt_one.trans ha₁_gt1).ne']
      have ha₂l : a₂ * Real.log a₁ / l = (bar_c * a₁) * a₂ * Real.log a₁ := by
        dsimp [l]; field_simp [hbar0.ne', (zero_lt_one.trans ha₁_gt1).ne']
      have hbar_inv : 1 ≤ bar_c⁻¹ := by
        have h1 : bar_c ≤ 1 := hbar1.trans (by
          have h2 : (1 : ℝ) ≤ (2 * Real.exp 1) ^ (4 : ℕ) :=
            one_le_pow₀ (by linarith only [h2e])
          rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ h2)
        exact one_le_inv₀ hbar0 |>.mpr h1
      have hlog_lhs : 4 ≤ Real.log (a₁ * l * Real.log a₂) := by
        rw [ha₁l]
        have h1 : Real.exp 4 ≤ bar_c⁻¹ * Real.log a₂ := by
          calc Real.exp 4 = 1 * Real.exp 4 := (one_mul _).symm
            _ ≤ bar_c⁻¹ * Real.log a₂ :=
              mul_le_mul hbar_inv hlog_a2 (Real.exp_pos 4).le (by positivity)
        simpa using Real.log_le_log (Real.exp_pos 4) h1
      have hba1_pos : 0 < bar_c * a₁ := by positivity
      have ha1_sq : (8 / bar_c) ^ 2 ≤ a₁ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans ha₁_A
      have hsqrt_a1 : 8 / bar_c ≤ √a₁ := by
        rw [Real.le_sqrt' (by positivity)]; exact ha1_sq
      have hlog_a1_le : Real.log a₁ ≤ 2 * √a₁ := by
        have h := log_rpow_le_div (zero_lt_one.trans ha₁_gt1) (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at h; linarith only [h]
      have hlog_a1_div : Real.log (Real.log a₁) / (bar_c * a₁) ≤ 1 / 4 := by
        have h1 : Real.log (Real.log a₁) ≤ Real.log a₁ := by
          have := Real.log_le_sub_one_of_pos (by linarith only [hlog1] : 0 < Real.log a₁)
          linarith only [this]
        have h2 : Real.log (Real.log a₁) ≤ 2 * √a₁ := h1.trans hlog_a1_le
        have h3 : 2 * √a₁ / (bar_c * a₁) ≤ 1 / 4 := by
          have ha1_sqrt : a₁ = √a₁ * √a₁ := (Real.mul_self_sqrt (by positivity)).symm
          have hsqp : 0 < √a₁ := Real.sqrt_pos.mpr (by positivity)
          rw [div_le_iff₀ hba1_pos]
          calc 2 * √a₁ = (1 / 4) * (bar_c * (8 / bar_c) * √a₁) := by
                field_simp [hbar0.ne']; ring
            _ ≤ (1 / 4) * (bar_c * √a₁ * √a₁) := by gcongr
            _ = (1 / 4) * (bar_c * (√a₁ * √a₁)) := by ring
            _ = (1 / 4) * (bar_c * a₁) := by rw [← ha1_sqrt]
        exact (div_le_div_of_nonneg_right h2 hba1_pos.le).trans h3
      have hlog_ba1_div : Real.log (bar_c * a₁) / (bar_c * a₁) ≤ 1 / 2 := by
        have h1 := log_le_half_self hba1_pos
        exact (div_le_div_of_nonneg_right h1 hba1_pos.le).trans_eq (by
          field_simp [hba1_pos.ne'])
      have hlog_a2_div : Real.log a₂ / (bar_c * a₁) ≤ 1 := by
        have hlu : Real.log a₂ ≤ bar_c * a₁ := by
          have h := hlx.trans hxu
          dsimp [l, u] at h
          exact (inv_le_inv₀ hba1_pos (by linarith only [hlog2])).mp h
        exact (div_le_one hba1_pos).mpr hlu
      have hsplit : l * Real.log (a₂ * Real.log a₁ / l) =
          Real.log (bar_c * a₁) / (bar_c * a₁) + Real.log a₂ / (bar_c * a₁) +
            Real.log (Real.log a₁) / (bar_c * a₁) := by
        rw [ha₂l, Real.log_mul (by positivity) (by linarith only [hlog1] : Real.log a₁ ≠ 0),
          Real.log_mul hba1_pos.ne' (zero_lt_one.trans ha₂_gt1).ne']
        dsimp [l]; ring
      linarith only [hlog_lhs, hsplit, hlog_ba1_div, hlog_a2_div, hlog_a1_div]
    have hfu : 0 ≤ Real.log (a₁ * u * Real.log a₂) - u * Real.log (a₂ * Real.log a₁ / u) := by
      have ha₁u : a₁ * u * Real.log a₂ = a₁ := by
        dsimp [u]; field_simp [(by linarith only [hlog2] : Real.log a₂ ≠ 0)]
      have ha₂u : a₂ * Real.log a₁ / u = a₂ * Real.log a₂ * Real.log a₁ := by
        dsimp [u]; field_simp [(by linarith only [hlog2] : Real.log a₂ ≠ 0)]
      have h1 : Real.log (Real.log a₂) / Real.log a₂ ≤ 1 / 2 := by
        have h := log_le_half_self (by linarith only [hlog2] : 0 < Real.log a₂)
        exact (div_le_div_of_nonneg_right h (by linarith only [hlog2])).trans_eq (by
          field_simp [(by linarith only [hlog2] : Real.log a₂ ≠ 0)])
      have h2 : Real.log (Real.log a₁) / Real.log a₂ ≤ Real.log a₁ / 8 := by
        have ha : Real.log (Real.log a₁) ≤ Real.log a₁ / 2 :=
          log_le_half_self (by linarith only [hlog1])
        calc Real.log (Real.log a₁) / Real.log a₂
            ≤ (Real.log a₁ / 2) / Real.log a₂ := by gcongr
          _ ≤ (Real.log a₁ / 2) / 4 := by gcongr
          _ = Real.log a₁ / 8 := by ring
      have hsplit : u * Real.log (a₂ * Real.log a₁ / u) =
          1 + Real.log (Real.log a₂) / Real.log a₂ + Real.log (Real.log a₁) / Real.log a₂ := by
        rw [ha₂u, Real.log_mul (by positivity) (by linarith only [hlog1] : Real.log a₁ ≠ 0),
          Real.log_mul (zero_lt_one.trans ha₂_gt1).ne' (by linarith only [hlog2] : Real.log a₂ ≠ 0)]
        dsimp [u]; field_simp [(by linarith only [hlog2] : Real.log a₂ ≠ 0)]
      rw [ha₁u, hsplit]; linarith only [hlog1, h1, h2]
    have hmain := log_prod_sub_mul_log_div_nonneg ha₁_gt1 ha₂_gt1 hl0 hu1 hlx hxu hfl hfu
    have heq1 : a₁ * x * Real.log a₂ = (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by
      dsimp [a₁, a₂, x]; ring
    have heq2 : a₂ * Real.log a₁ / x = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      dsimp [a₁, a₂, x]; field_simp [hs₁p.ne', hs₂p.ne']
    rw [heq1, heq2] at hmain
    have hdiv := mul_le_mul_of_nonneg_left (sub_nonneg.mp hmain) (inv_nonneg.mpr hs₂p.le)
    calc (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))
        = (s₂ : ℝ)⁻¹ * (x * Real.log ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) / s₁))) := by dsimp [x]; field_simp [hs₁p.ne', hs₂p.ne']
      _ ≤ (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := hdiv

/-- Rate simplification in the max-test regime $s_2 < s_1 \log(d_1 s_2 / s_1^2)$
(`lem_simplification_rate_max_test` Part 2). -/
theorem lem_simplification_rate_max_test_rates {bar_c : ℝ} (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ c' > (0 : ℝ), c' ≤ 1 / 1024 ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ →
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) →
        if (s₁ : ℝ) ≤ s₂ * Real.log ((d₂ : ℝ) / s₂) then
          (1 / 4 : ℝ) *
            ((psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) + (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)) ≤
            psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ ∧
          min ((1 / 4 : ℝ) *
              ((psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) + (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)))
            (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤ mainRate s₁ s₂ d₁ d₂
        else
          (1 / 2 : ℝ) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) ≤
            psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ ∧
          min ((1 / 2 : ℝ) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂))
            (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤ mainRate s₁ s₂ d₁ d₂ := by
  refine ⟨1 / 1024, by norm_num, le_rfl,
    fun {s₁ s₂ d₁ d₂} hs₁ hs₂ hs₁c hs₂c hsparse _ hs₂_lt ↦ ?_⟩
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_1024 : (1024 : ℝ) ≤ (d₁ : ℝ) / s₁ := by rw [le_div_iff₀ hs₁p]; linarith only [hs₁c]
  have hd₂_1024 : (1024 : ℝ) ≤ (d₂ : ℝ) / s₂ := by rw [le_div_iff₀ hs₂p]; linarith only [hs₂c]
  have hd₁s₁ : s₁ ≤ d₁ := by exact_mod_cast (by linarith only [hs₁c] : (s₁ : ℝ) ≤ d₁)
  have hd₂s₂ : s₂ ≤ d₂ := by exact_mod_cast (by linarith only [hs₂c] : (s₂ : ℝ) ≤ d₂)
  have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have hd₁_sq : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁ := by
    have : (2 * Real.exp 1) ^ 2 ≤ (1024 : ℝ) := by nlinarith only [he4, Real.exp_pos 1]
    exact (le_div_iff₀ hs₁p).mp (this.trans hd₁_1024)
  have hd₁_e : Real.exp 1 * s₁ ≤ d₁ := by nlinarith only [hd₁_sq, Real.one_lt_exp_iff.mpr one_pos]
  have hd₂_e : Real.exp 1 * s₂ ≤ d₂ := by nlinarith only [hs₂c, he4]
  have hd₁p : (0 : ℝ) < d₁ := by nlinarith only [hd₁_e, Real.exp_pos 1, hs₁p]
  have hd₂p : (0 : ℝ) < d₂ := by nlinarith only [hd₂_e, Real.exp_pos 1, hs₂p]
  have hs₂_le4 := lem_max_test_s2_le_four hbar0 hbar1 hs₁ hs₂ hd₁_sq hsparse hs₂_lt
  have hlog_d1_ge4 : 4 ≤ Real.log ((d₁ : ℝ) / s₁) := by
    have hexp4 : Real.exp 4 < 1024 := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
      have h1 : Real.exp 1 * Real.exp 1 < 16 := by nlinarith only [he4, Real.exp_pos 1]
      nlinarith only [h1, Real.exp_pos 1]
    simpa using Real.log_le_log (Real.exp_pos 4) (hexp4.le.trans hd₁_1024)
  have hlog_d2_ge4 : 4 ≤ Real.log ((d₂ : ℝ) / s₂) := by
    have hexp4 : Real.exp 4 < 1024 := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
      have h1 : Real.exp 1 * Real.exp 1 < 16 := by nlinarith only [he4, Real.exp_pos 1]
      nlinarith only [h1, Real.exp_pos 1]
    simpa using Real.log_le_log (Real.exp_pos 4) (hexp4.le.trans hd₂_1024)
  have hprod_lb :
      (d₂ : ℝ) / (4 * s₂) ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
    have h1 : (1 : ℝ) / 4 ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂ := by
      rw [le_div_iff₀ hs₂p]; linarith only [hs₂_le4]
    calc (d₂ : ℝ) / (4 * s₂) = ((d₂ : ℝ) / s₂) * (1 / 4) := by ring
      _ ≤ ((d₂ : ℝ) / s₂) * (s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
      _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
  have hrpow : ((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4) ≤ (d₂ : ℝ) / (4 * s₂) := by
    have hd2p : 0 < (d₂ : ℝ) / s₂ := by positivity
    have h256 : (4 : ℝ) ≤ ((d₂ : ℝ) / s₂) ^ ((1 : ℝ) / 4) := by
      have h4 : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      conv_lhs => rw [h4]
      gcongr; linarith only [hd₂_1024]
    have hadd : ((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4) * ((d₂ : ℝ) / s₂) ^ ((1 : ℝ) / 4) =
        (d₂ : ℝ) / s₂ := by rw [← Real.rpow_add hd2p]; norm_num
    have hm := mul_le_mul_of_nonneg_left h256 (Real.rpow_nonneg hd2p.le ((3 : ℝ) / 4))
    rw [show (d₂ : ℝ) / (4 * s₂) = ((d₂ : ℝ) / s₂) / 4 by ring]
    linarith only [hm, hadd]
  have hpsi12_lb : (3 / 4 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤ psi s₁ s₂ d₁ d₂ := by
    have h1 : Real.log (((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4)) ≤
        Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) :=
      Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) (by linarith only [hrpow, hprod_lb])
    rw [Real.log_rpow (by positivity)] at h1
    calc (3 / 4 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
        = (s₁ : ℝ)⁻¹ * ((3 / 4 : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by ring
      _ ≤ (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
          gcongr
      _ = psiAsymp s₁ s₂ d₁ d₂ := (psiAsymp_def _ _ _ _).symm
      _ ≤ psi s₁ s₂ d₁ d₂ := psiAsymp_le_psi hs₁ hd₁s₁
  have hbeta12_ub : beta s₁ s₂ d₁ d₂ ≤ (5 / 4 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
    have hch := log_choose_le_mul_log_exp_mul_div hd₂s₂
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hch
    have hch' : Real.log (d₂.choose s₂ : ℝ) ≤
        (5 / 4 : ℝ) * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by
      calc Real.log (d₂.choose s₂ : ℝ) ≤ (s₂ : ℝ) * (1 + Real.log ((d₂ : ℝ) / s₂)) := hch
        _ ≤ (s₂ : ℝ) * (5 / 4 * Real.log ((d₂ : ℝ) / s₂)) := by gcongr; linarith only [hlog_d2_ge4]
        _ = (5 / 4 : ℝ) * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by ring
    rw [beta_def]; split_ifs
    · have h1 := mul_le_mul_of_nonneg_left hch' (by positivity : 0 ≤ ((s₁ : ℝ) * s₂)⁻¹)
      refine h1.trans_eq ?_
      rw [mul_inv]; field_simp [hs₂p.ne', hs₁p.ne']
    · positivity [Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hd₂s₂))]
  have hbeta12_le : beta s₁ s₂ d₁ d₂ ≤ 2 * psi s₁ s₂ d₁ d₂ := by
    linarith only [hpsi12_lb, hbeta12_ub, psi_nonneg s₁ s₂ d₁ d₂]
  have of_sum : ∀ {x : ℝ}, x ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ →
      min x (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤ mainRate s₁ s₂ d₁ d₂ := by
    intro x hx; rw [mainRate_def]; exact min_le_min hx le_rfl
  split_ifs with hcase
  · have h1 : (d₁ : ℝ) / s₁ ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by
      have hle : (1 : ℝ) ≤ (s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂) / s₁ := (one_le_div hs₁p).mpr hcase
      calc (d₁ : ℝ) / s₁ = ((d₁ : ℝ) / s₁) * 1 := (mul_one _).symm
        _ ≤ ((d₁ : ℝ) / s₁) * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂) / s₁) := by gcongr
        _ = (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by ring
    have hpsi21_lb : (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) ≤ psi s₂ s₁ d₂ d₁ := by
      have hlog : Real.log ((d₁ : ℝ) / s₁) ≤
          Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) :=
        Real.log_le_log (by positivity) (by linarith only [h1])
      calc (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁)
          ≤ (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) :=
            by gcongr
        _ = psiAsymp s₂ s₁ d₂ d₁ := (psiAsymp_def _ _ _ _).symm
        _ ≤ psi s₂ s₁ d₂ d₁ := psiAsymp_le_psi hs₂ hd₂s₂
    have hbeta21_le : beta s₂ s₁ d₂ d₁ ≤ 2 * psi s₂ s₁ d₂ d₁ :=
      (beta_le_two_mul_inv_log hs₁ hd₁_e).trans (mul_le_mul_of_nonneg_left hpsi21_lb zero_le_two)
    have hsum : (1 / 4 : ℝ) *
        ((psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) + (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)) ≤
        psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
      linarith only [hbeta12_le, hbeta21_le, psi_nonneg s₁ s₂ d₁ d₂, psi_nonneg s₂ s₁ d₂ d₁]
    exact ⟨hsum, of_sum hsum⟩
  · have hsum : (1 / 2 : ℝ) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) ≤
        psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
      linarith only [hbeta12_le, psi_nonneg s₂ s₁ d₂ d₁]
    exact ⟨hsum, of_sum hsum⟩

/-- Parameterized max-test tail MGF lower bound in terms of `mainRate`, holding for every
$C_* \ge C_0$ (`lem_simplification_rate_max_test` Part 1). -/
theorem lem_simplification_rate_max_test_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ), 2 * Real.exp 1 < C₀ ∧ c' ≤ 1 / 1024 ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
          (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                  C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α := by
  obtain ⟨C₀, hC₀1, c_raw, hc_raw0, hC₀2e, hgen⟩ :=
    lem_max_test_lower_bound_of_ge hα hbar0 hbar1
  obtain ⟨A₀, _, hA₀4, hf⟩ := lem_simplification_rate_max_test_f hbar0 hbar1
  let c_oneminus : ℝ := 1 - Real.exp (-c_raw)
  have hco_pos : 0 < c_oneminus := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_raw0))
  have hco_le1 : c_oneminus ≤ 1 := by linarith [Real.exp_pos (-c_raw)]
  let c' : ℝ :=
    min (1 / 1024)
      (min (c_oneminus / 2) (min (1 / A₀) (min (1 / (2 * Real.exp 1) ^ 2) (c_oneminus ^ 2))))
  have hc'0 : 0 < c' := by positivity
  let c_μ : ℝ := min (c_raw / 24) (min (c_raw / 36) (1 / 6))
  have hcμ0 : 0 < c_μ := by positivity
  refine ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, hC₀2e, min_le_left _ _, ?_⟩
  intro C_star hC s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse h26 hs₂_lt μ hμ
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have hc'1024 : c' ≤ 1 / 1024 := min_le_left _ _
  have hc'c2 : c' ≤ c_oneminus / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc'A0 : c' ≤ 1 / A₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc'2e : c' ≤ 1 / (2 * Real.exp 1) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc'co : c' ≤ c_oneminus ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₂_part2 : 2 * (1 - Real.exp (-c_raw))⁻¹ ≤ (d₂ : ℝ) / s₂ := by
    have h1 : (s₂ : ℝ) ≤ (c_oneminus / 2) * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'c2 (by positivity))
    rw [le_div_iff₀ hs₂p]
    calc 2 * (1 - Real.exp (-c_raw))⁻¹ * s₂ = 2 * c_oneminus⁻¹ * s₂ := rfl
      _ ≤ 2 * c_oneminus⁻¹ * ((c_oneminus / 2) * d₂) := by gcongr
      _ = d₂ := by field_simp [hco_pos.ne']
  have hd₁_A0 : A₀ * s₁ ≤ d₁ := by
    have h1 : (s₁ : ℝ) ≤ (1 / A₀) * d₁ :=
      hs₁c.trans (mul_le_mul_of_nonneg_right hc'A0 (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A₀)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
  have hd₂_A0 : A₀ * s₂ ≤ d₂ := by
    have h1 : (s₂ : ℝ) ≤ (1 / A₀) * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'A0 (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A₀)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
  have hd₁_sq : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁ := by
    have h1 : (s₁ : ℝ) ≤ (1 / (2 * Real.exp 1) ^ 2) * d₁ :=
      hs₁c.trans (mul_le_mul_of_nonneg_right hc'2e (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * Real.exp 1) ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
  have hd₁_e : Real.exp 1 * s₁ ≤ d₁ := by nlinarith only [hd₁_sq, he1]
  have hd₂_e : Real.exp 1 * s₂ ≤ d₂ := by
    have h1 : (s₂ : ℝ) ≤ (1 / 1024) * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'1024 (by positivity))
    nlinarith only [h1, he4]
  have hd₁p : (0 : ℝ) < d₁ := by nlinarith only [hd₁_e, Real.exp_pos 1, hs₁p]
  have hd₂p : (0 : ℝ) < d₂ := by nlinarith only [hd₂_e, Real.exp_pos 1, hs₂p]
  have hd₁_16 : (16 : ℝ) ≤ (d₁ : ℝ) / s₁ := by
    rw [le_div_iff₀ hs₁p]; nlinarith only [hs₁c, hc'1024]
  have hd₂_16 : (16 : ℝ) ≤ (d₂ : ℝ) / s₂ := by
    rw [le_div_iff₀ hs₂p]; nlinarith only [hs₂c, hc'1024]
  have hs₂_le4 := lem_max_test_s2_le_four hbar0 hbar1 hs₁ hs₂ hd₁_sq hsparse hs₂_lt
  have hmain_le : mainRate s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
    rw [mainRate_def]; exact min_le_left _ _
  have hpsi12_3 : psi s₁ s₂ d₁ d₂ ≤ 3 * psiAsymp s₁ s₂ d₁ d₂ :=
    psi_le_three_mul_psiAsymp (s₂ := s₂) (d₂ := d₂) hs₁ hd₁_e
  have hpsi21_3 : psi s₂ s₁ d₂ d₁ ≤ 3 * psiAsymp s₂ s₁ d₂ d₁ :=
    psi_le_three_mul_psiAsymp (s₂ := s₁) (d₂ := d₁) hs₂ hd₂_e
  have hlog_d1_pos : 0 < Real.log ((d₁ : ℝ) / s₁) :=
    Real.log_pos (by linarith only [hd₁_16])
  have hlog_d2_ge1 : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hs₂p).mpr hd₂_e)
  rcases lt_or_ge (s₁ : ℝ) (s₂ * Real.log ((d₂ : ℝ) / s₂)) with hs1_lt | hs1_ge
  · have harg1 : 2 ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 : (1 : ℝ) / 4 ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂ := by
        rw [le_div_iff₀ hs₂p]; linarith only [hs₂_le4]
      calc (2 : ℝ) ≤ (d₂ : ℝ) / (4 * s₂) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith only [hd₂_16, (le_div_iff₀ hs₂p).mp hd₂_16]
        _ = ((d₂ : ℝ) / s₂) * (1 / 4) := by ring
        _ ≤ ((d₂ : ℝ) / s₂) * (s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
        _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hlog_sub : Real.log (2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁)) ≤
        2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁) := by
      have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < 2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁))
      linarith only [h]
    have hpsi12_bd : psi s₁ s₂ d₁ d₂ ≤
        3 * (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) +
          6 * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 : 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) ≤
          ((d₂ : ℝ) / s₂) * (2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁)) := by
        calc 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)
            ≤ 2 * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
              linarith only [harg1]
          _ = ((d₂ : ℝ) / s₂) * (2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁)) := by ring
      have hlog : Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) ≤
          Real.log ((d₂ : ℝ) / s₂) + 2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁) := by
        have hm := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) (by positivity)] at hm
        linarith only [hm, hlog_sub]
      calc psi s₁ s₂ d₁ d₂ ≤ 3 * psiAsymp s₁ s₂ d₁ d₂ := hpsi12_3
        _ = 3 * (s₁ : ℝ)⁻¹ *
              Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
            rw [psiAsymp_def]; ring
        _ ≤ 3 * (s₁ : ℝ)⁻¹ *
              (Real.log ((d₂ : ℝ) / s₂) + 2 * ((s₁ : ℝ) / s₂) * Real.log ((d₁ : ℝ) / s₁)) := by
            gcongr
        _ = 3 * (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) +
              6 * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) := by
            field_simp [hs₁p.ne', hs₂p.ne']; ring
    have hpsi21_bd : psi s₂ s₁ d₂ d₁ ≤ 12 * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 : 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤
          ((d₁ : ℝ) / s₁) ^ 4 := by
        have hlog_d2 : Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / (Real.exp 1 * s₁) := by
          rw [le_div_iff₀ (by positivity)]
          have h26' := (le_div_iff₀ hs₁p).mp h26
          linarith only [h26', show Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) * s₁ =
            Real.log ((d₂ : ℝ) / s₂) * (Real.exp 1 * s₁) by ring]
        have hlog_d1_le : Real.log ((d₁ : ℝ) / s₁) ≤ (d₁ : ℝ) / s₁ := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < (d₁ : ℝ) / s₁)
          linarith only [this]
        have hterm : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤
            (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 := by
          calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
              = ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * s₂ * Real.log ((d₂ : ℝ) / s₂) := by ring
            _ ≤ ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * (4 * s₁ * Real.log ((d₁ : ℝ) / s₁)) *
                  ((d₁ : ℝ) / (Real.exp 1 * s₁)) := by gcongr
            _ = (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
                field_simp [hs₁p.ne', Real.exp_ne_zero]
            _ ≤ (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 2 * ((d₁ : ℝ) / s₁) := by gcongr
            _ = (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 := by ring
        have h8e : 8 / Real.exp 1 ≤ (d₁ : ℝ) / s₁ := by
          have : 8 / Real.exp 1 ≤ 8 := div_le_self (by norm_num) he1.le
          linarith only [this, hd₁_16]
        have h1_le : 1 ≤ (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 := by
          have h4e : 1 ≤ 4 / Real.exp 1 := (one_le_div (Real.exp_pos 1)).mpr he4.le
          have hcub : 1 ≤ ((d₁ : ℝ) / s₁) ^ 3 := one_le_pow₀ (by linarith only [hd₁_16])
          exact one_le_mul_of_one_le_of_one_le h4e hcub
        calc 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
            ≤ (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 +
                (4 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 := add_le_add h1_le hterm
          _ = (8 / Real.exp 1) * ((d₁ : ℝ) / s₁) ^ 3 := by ring
          _ ≤ ((d₁ : ℝ) / s₁) * ((d₁ : ℝ) / s₁) ^ 3 := by gcongr
          _ = ((d₁ : ℝ) / s₁) ^ 4 := by ring
      have hlog : Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) ≤
          4 * Real.log ((d₁ : ℝ) / s₁) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h1
      calc psi s₂ s₁ d₂ d₁ ≤ 3 * psiAsymp s₂ s₁ d₂ d₁ := hpsi21_3
        _ = 3 * (s₂ : ℝ)⁻¹ *
              Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
            rw [psiAsymp_def]; ring
        _ ≤ 3 * (s₂ : ℝ)⁻¹ * (4 * Real.log ((d₁ : ℝ) / s₁)) := by gcongr
        _ = 12 * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hhalf_d1 : Real.log ((d₁ : ℝ) / s₁) / 2 ≤ Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) := by
      have h := log_div_ge_half_log (by linarith only [he1]) ((le_div_iff₀ hs₁p).mpr hd₁_sq)
      rwa [div_div, mul_comm (s₁ : ℝ)] at h
    have hhalf_d2 : Real.log ((d₂ : ℝ) / s₂) / 2 ≤ Real.log (c_oneminus * ((d₂ : ℝ) / s₂)) := by
      have hc_inv : c_oneminus⁻¹ ^ 2 ≤ (d₂ : ℝ) / s₂ := by
        have h1 : (s₂ : ℝ) ≤ c_oneminus ^ 2 * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc'co (by positivity))
        rw [inv_pow, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hco_pos) hs₂p]
        linarith only [h1]
      exact log_mul_ge_half_log hco_pos hco_le1 hc_inv
    have hcμ_1 : c_μ * 18 ≤ c_raw / 2 := by
      have : c_μ ≤ c_raw / 36 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [this]
    have hcμ_2 : c_μ * 3 ≤ 1 / 2 := by
      have : c_μ ≤ 1 / 6 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [this]
    have hmu2 : μ ^ 2 ≤ c_raw / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
        (s₁ : ℝ)⁻¹ * Real.log ((1 - Real.exp (-c_raw)) * ((d₂ : ℝ) / s₂)) := by
      calc μ ^ 2 ≤ c_μ * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) :=
            hμ.trans (mul_le_mul_of_nonneg_left hmain_le hcμ0.le)
        _ ≤ c_μ * (3 * (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) +
              18 * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hpsi12_bd, hpsi21_bd]) hcμ0.le
        _ = (c_μ * 18) * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
              (c_μ * 3) * (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) := by ring
        _ ≤ (c_raw / 2) * (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
              (1 / 2) * (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) := by gcongr
        _ = c_raw / s₂ * (Real.log ((d₁ : ℝ) / s₁) / 2) +
              (s₁ : ℝ)⁻¹ * (Real.log ((d₂ : ℝ) / s₂) / 2) := by ring
        _ ≤ c_raw / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
              (s₁ : ℝ)⁻¹ * Real.log (c_oneminus * ((d₂ : ℝ) / s₂)) := by gcongr
    exact (hgen hC hs₁ hs₁d hs₂ hs₂d hsparse hs₂_lt).2 hd₂_part2 hs1_lt hmu2
  · obtain ⟨hz_ge, _, _⟩ := sparse_ratio_facts hbar0 hbar1 hs₁ hs₂ hsparse
    set M : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
    have hM_2e4 : (2 * Real.exp 1) ^ (4 : ℕ) ≤ M :=
      calc (2 * Real.exp 1) ^ (4 : ℕ) = (2 * Real.exp 1) ^ (4 : ℕ) * 1 := (mul_one _).symm
        _ ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by gcongr
    have hM_2 : 2 ≤ M := by
      have h2e : 2 ≤ 2 * Real.exp 1 := by linarith only [he1]
      exact (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2e 4)).trans hM_2e4
    have hM_2e2 : (2 * Real.exp 1) ^ 2 ≤ M := by
      have h2e : 1 ≤ 2 * Real.exp 1 := by linarith only [he1]
      exact (pow_le_pow_right₀ h2e (by norm_num : 2 ≤ 4)).trans hM_2e4
    have harg12 : 2 ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 : (1 : ℝ) / 4 ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂ := by
        rw [le_div_iff₀ hs₂p]; linarith only [hs₂_le4]
      calc (2 : ℝ) ≤ (d₂ : ℝ) / (4 * s₂) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith only [hd₂_16, (le_div_iff₀ hs₂p).mp hd₂_16]
        _ = ((d₂ : ℝ) / s₂) * (1 / 4) := by ring
        _ ≤ ((d₂ : ℝ) / s₂) * (s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
        _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hf_le := hf hs₁ hs₂ hd₁_A0 hd₂_A0 hsparse hs1_ge
    have hpsi21_bd : psi s₂ s₁ d₂ d₁ ≤ 6 * (s₂ : ℝ)⁻¹ * Real.log M := by
      calc psi s₂ s₁ d₂ d₁ ≤ 3 * psiAsymp s₂ s₁ d₂ d₁ := hpsi21_3
        _ = 3 * (s₂ : ℝ)⁻¹ * Real.log (1 + M) := by rw [psiAsymp_def]; ring
        _ ≤ 3 * (s₂ : ℝ)⁻¹ * (2 * Real.log M) := by gcongr; exact log_one_add_le_two_mul_log hM_2
        _ = 6 * (s₂ : ℝ)⁻¹ * Real.log M := by ring
    have hpsi12_bd : psi s₁ s₂ d₁ d₂ ≤ 6 * (s₂ : ℝ)⁻¹ * Real.log M := by
      calc psi s₁ s₂ d₁ d₂ ≤ 3 * psiAsymp s₁ s₂ d₁ d₂ := hpsi12_3
        _ = 3 * (s₁ : ℝ)⁻¹ *
              Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
            rw [psiAsymp_def]; ring
        _ ≤ 3 * (s₁ : ℝ)⁻¹ *
              (2 * Real.log ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))) := by
            gcongr; exact log_one_add_le_two_mul_log harg12
        _ = 6 * ((s₁ : ℝ)⁻¹ *
              Real.log ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))) := by ring
        _ ≤ 6 * ((s₂ : ℝ)⁻¹ * Real.log M) := by gcongr
        _ = 6 * (s₂ : ℝ)⁻¹ * Real.log M := by ring
    have hhalf_M : Real.log M / 2 ≤ Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
        Real.log ((d₂ : ℝ) / s₂)) := by
      have h := log_div_ge_half_log (by linarith only [he1]) hM_2e2
      refine h.trans_eq ?_; congr 1; dsimp [M]; ring
    have hcμ_24 : c_μ * 24 ≤ c_raw := by
      linarith only [min_le_left (c_raw / 24) (min (c_raw / 36) (1 / 6))]
    have hmu1 : μ ^ 2 ≤ c_raw / s₂ *
        Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂)) := by
      calc μ ^ 2 ≤ c_μ * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) :=
            hμ.trans (mul_le_mul_of_nonneg_left hmain_le hcμ0.le)
        _ ≤ c_μ * (12 * (s₂ : ℝ)⁻¹ * Real.log M) :=
            mul_le_mul_of_nonneg_left (by linarith only [hpsi12_bd, hpsi21_bd]) hcμ0.le
        _ = (c_μ * 24) / s₂ * (Real.log M / 2) := by ring
        _ ≤ c_raw / s₂ * Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
              Real.log ((d₂ : ℝ) / s₂)) := by
            gcongr; exact div_nonneg (Real.log_nonneg (by linarith only [hM_2])) two_pos.le
    exact (hgen hC hs₁ hs₁d hs₂ hs₂d hsparse hs₂_lt).1 hmu1

/-- Max-test tail MGF lower bound in terms of `mainRate` (`lem_simplification_rate_max_test`
Part 1). -/
theorem lem_simplification_rate_max_test {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, _, _, hgen⟩ :=
    lem_simplification_rate_max_test_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, fun hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse h26 hs₂_lt ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse h26 hs₂_lt⟩

end MaxTestSimplification

/-! ### Global Upper-Bound vs Main-Rate Comparison (`lem_simplified_rate_for_UB`) -/
section RateForUB

/-- Every `(s₁, s₂, d₁, d₂)` with $1 \le s_1 \le d_1$ and $1 \le s_2 \le d_2$ satisfies
$\tilde R(s_1, s_2, d_1, d_2) \le C \cdot R(s_1, s_2, d_1, d_2)$ (`lem_simplified_rate_for_UB`). -/
theorem lem_simplified_rate_for_UB :
    ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      ubRate s₁ s₂ d₁ d₂ ≤ C * mainRate s₁ s₂ d₁ d₂ := by
  let bar_c : ℝ := (2 * Real.exp 1) ^ (-4 : ℝ)
  have hbar0 : 0 < bar_c := by positivity
  have hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ) := le_rfl
  obtain ⟨C_dense, hCd1, c'_d, hc'd0, hc'd_half, h_dense⟩ :=
    lem_simplify_dense_allrates_rates hbar0
  obtain ⟨c'_s1, hc's10, _, h_s1d1⟩ := lem_simplify_s1d1big_truncchi2_rates hbar0 hbar1
  obtain ⟨c'_s2, hc's20, _, h_s2d2⟩ := lem_simplify_s2d2big_truncchi2_rates
  obtain ⟨c'_mx, hc'mx0, _, h_max⟩ := lem_simplification_rate_max_test_rates hbar0 hbar1
  let c : ℝ := min c'_d (min c'_s1 (min c'_s2 (min c'_mx (1 / 2))))
  have hc0 : 0 < c := by positivity
  have hc_d : c ≤ c'_d := min_le_left _ _
  have hc_s1 : c ≤ c'_s1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_s2 : c ≤ c'_s2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_mx : c ≤ c'_mx := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hc_half : c ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let C : ℝ := max c⁻¹ (max C_dense 4)
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ 4 := by norm_num
    exact this.trans ((le_max_right C_dense 4).trans (le_max_right c⁻¹ _))
  refine ⟨C, zero_lt_one.trans_le hC1, ?_⟩
  have wlog_one_side : ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      (s₁ : ℝ) ≤ c * d₁ → (s₂ : ℝ) ≤ c * d₂ →
      Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
      ubRate s₁ s₂ d₁ d₂ ≤ C * mainRate s₁ s₂ d₁ d₂ := by
    intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c h26
    have hs₁_d : (s₁ : ℝ) ≤ c'_d * d₁ :=
      hs₁c.trans (mul_le_mul_of_nonneg_right hc_d (by positivity))
    have hs₂_d : (s₂ : ℝ) ≤ c'_d * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc_d (by positivity))
    have ub_le_min21 : ubRate s₁ s₂ d₁ d₂ ≤
        min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := by
      rw [ubRate_def]
      exact min_le_min (min_le_right _ _) le_rfl
    have ub_le_min12 : ubRate s₁ s₂ d₁ d₂ ≤
        min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := by
      rw [ubRate_def]
      exact min_le_min (min_le_left _ _) le_rfl
    by_cases hdense_row : bar_c * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2
    · have h2 := (h_dense hs₁ hs₂ hs₁_d hs₂_d hdense_row h26).2
      have hCd_C : C_dense ≤ C := (le_max_left C_dense 4).trans (le_max_right c⁻¹ _)
      have hmin : ubRate s₁ s₂ d₁ d₂ ≤
          min (min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (phi s₁ s₂ d₁ d₂)) (phi s₂ s₁ d₂ d₁) :=
        ub_le_min21.trans_eq (min_assoc _ _ _).symm
      have hmin' : ubRate s₁ s₂ d₁ d₂ ≤
          min (C_dense * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂)) (phi s₂ s₁ d₂ d₁) :=
        hmin.trans (min_le_min h2 le_rfl)
      have hphi21 : phi s₂ s₁ d₂ d₁ ≤ C * phi s₂ s₁ d₂ d₁ :=
        le_mul_of_one_le_left (phi_nonneg _ _ _ _) hC1
      have hCd_min : C_dense * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
          C * min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
        have hm1 : min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
            min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) :=
          min_le_min (le_add_of_nonneg_left (psi_nonneg _ _ _ _)) le_rfl
        have hm2 : 0 ≤ min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) :=
          le_min (add_nonneg (psi_nonneg _ _ _ _) (psi_nonneg _ _ _ _)) (phi_nonneg _ _ _ _)
        calc C_dense * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂)
            ≤ C_dense * min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) :=
              mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ ≤ C * min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) :=
              mul_le_mul_of_nonneg_right hCd_C hm2
      calc ubRate s₁ s₂ d₁ d₂
          ≤ min (C * min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂))
              (C * phi s₂ s₁ d₂ d₁) := hmin'.trans (min_le_min hCd_min hphi21)
        _ = C * min (min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂))
              (phi s₂ s₁ d₂ d₁) :=
            (mul_min_of_nonneg (min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂))
              (phi s₂ s₁ d₂ d₁) (by positivity)).symm
        _ = C * mainRate s₁ s₂ d₁ d₂ := by rw [mainRate_def, min_assoc]
    · push Not at hdense_row
      have h2_C : (2 : ℝ) ≤ C := (by norm_num : (2 : ℝ) ≤ 4).trans
        ((le_max_right C_dense 4).trans (le_max_right c⁻¹ _))
      have h4_C : (4 : ℝ) ≤ C := (le_max_right C_dense 4).trans (le_max_right c⁻¹ _)
      by_cases hs2d2 : (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁
      · have hs₁_1 : (s₁ : ℝ) ≤ c'_s1 * d₁ :=
          hs₁c.trans (mul_le_mul_of_nonneg_right hc_s1 (by positivity))
        have hs₂_1 : (s₂ : ℝ) ≤ c'_s1 * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc_s1 (by positivity))
        have hr := h_s1d1 hs₁ hs₂ hs₁_1 hs₂_1 hdense_row.le hs2d2
        have hmain_nn := mainRate_nonneg s₁ s₂ d₁ d₂
        split_ifs at hr
        · exact ub_le_min12.trans (hr.trans (mul_le_mul_of_nonneg_right h2_C hmain_nn))
        · exact ub_le_min21.trans (hr.trans (mul_le_mul_of_nonneg_right h2_C hmain_nn))
      · by_cases hs2_lt : (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
        · have hs₁_m : (s₁ : ℝ) ≤ c'_mx * d₁ :=
            hs₁c.trans (mul_le_mul_of_nonneg_right hc_mx (by positivity))
          have hs₂_m : (s₂ : ℝ) ≤ c'_mx * d₂ :=
            hs₂c.trans (mul_le_mul_of_nonneg_right hc_mx (by positivity))
          have hr := h_max hs₁ hs₂ hs₁_m hs₂_m hdense_row.le h26 hs2_lt
          have hmain_nn := mainRate_nonneg s₁ s₂ d₁ d₂
          split_ifs at hr
          · have h1 : ubRate s₁ s₂ d₁ d₂ ≤ 4 * mainRate s₁ s₂ d₁ d₂ := by
              have hm : (1 / 4 : ℝ) * ubRate s₁ s₂ d₁ d₂ ≤ mainRate s₁ s₂ d₁ d₂ := by
                have hle : (1 / 4 : ℝ) * ubRate s₁ s₂ d₁ d₂ ≤ min ((1 / 4 : ℝ) *
                    ((psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) + (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)))
                    (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := by
                  refine le_min ?_ ?_
                  · have hsub := ub_le_min21.trans (min_le_left _ _)
                    have hb0 := beta_nonneg s₂ s₁ d₂ d₁
                    have hp0 := psi_nonneg s₁ s₂ d₁ d₂
                    linarith only [hsub, hb0, hp0]
                  · calc (1 / 4 : ℝ) * ubRate s₁ s₂ d₁ d₂
                        ≤ ubRate s₁ s₂ d₁ d₂ :=
                          mul_le_of_le_one_left (ubRate_nonneg _ _ _ _) (by norm_num)
                      _ ≤ min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) := by
                          rw [ubRate_def]; exact min_le_right _ _
                exact hle.trans hr.2
              linarith only [hm]
            exact h1.trans (mul_le_mul_of_nonneg_right h4_C hmain_nn)
          · have h1 : ubRate s₁ s₂ d₁ d₂ ≤ 2 * mainRate s₁ s₂ d₁ d₂ := by
              have hm : (1 / 2 : ℝ) * ubRate s₁ s₂ d₁ d₂ ≤ mainRate s₁ s₂ d₁ d₂ := by
                have hle : (1 / 2 : ℝ) * ubRate s₁ s₂ d₁ d₂ ≤
                    min ((1 / 2 : ℝ) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂))
                      (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) := by
                  refine le_min ?_ ?_
                  · exact mul_le_mul_of_nonneg_left (ub_le_min21.trans (min_le_left _ _))
                      (by norm_num)
                  · calc (1 / 2 : ℝ) * ubRate s₁ s₂ d₁ d₂
                        ≤ ubRate s₁ s₂ d₁ d₂ :=
                          mul_le_of_le_one_left (ubRate_nonneg _ _ _ _) (by norm_num)
                      _ ≤ min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) := by
                          rw [ubRate_def]; exact min_le_right _ _
                exact hle.trans hr.2
              linarith only [hm]
            exact h1.trans (mul_le_mul_of_nonneg_right h2_C hmain_nn)
        · have hs₁_2 : (s₁ : ℝ) ≤ c'_s2 * d₁ :=
            hs₁c.trans (mul_le_mul_of_nonneg_right hc_s2 (by positivity))
          have hs₂_2 : (s₂ : ℝ) ≤ c'_s2 * d₂ :=
            hs₂c.trans (mul_le_mul_of_nonneg_right hc_s2 (by positivity))
          have hr := h_s2d2 hs₁ hs₂ hs₁_2 hs₂_2
          have hmain_nn := mainRate_nonneg s₁ s₂ d₁ d₂
          split_ifs at hr
          · exact ub_le_min21.trans (hr.trans (mul_le_mul_of_nonneg_right h2_C hmain_nn))
          · exact ub_le_min12.trans (hr.trans (mul_le_mul_of_nonneg_right h2_C hmain_nn))
  have very_dense_one_side : ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      c * d₁ ≤ s₁ → ubRate s₁ s₂ d₁ d₂ ≤ C * mainRate s₁ s₂ d₁ d₂ := by
    intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hcd
    have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
    have hphi_psi : phi s₁ s₂ d₁ d₂ ≤ c⁻¹ * psi s₁ s₂ d₁ d₂ := by
      have hdiv : (d₁ : ℝ) / s₁ ≤ c⁻¹ := (div_le_iff₀ hs₁p).mpr (by
        have h1 := mul_le_mul_of_nonneg_left hcd (inv_nonneg.mpr hc0.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] at h1)
      have hps := div_log_one_add_le_psi (s₂ := s₂) (d₂ := d₂) hs₁d
      have hlog_nn : 0 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
        Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 by positivity])
      calc phi s₁ s₂ d₁ d₂
          = ((d₁ : ℝ) / s₁) * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
            rw [phi_def]; ring
        _ ≤ c⁻¹ * psi s₁ s₂ d₁ d₂ :=
            mul_le_mul hdiv hps (mul_nonneg (inv_nonneg.mpr hs₁p.le) hlog_nn)
              (inv_nonneg.mpr hc0.le)
    have hub_phi : ubRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ := by
      rw [ubRate_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hub_phi2 : ubRate s₁ s₂ d₁ d₂ ≤ min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) := by
      rw [ubRate_def]; exact min_le_right _ _
    have hc_C : c⁻¹ ≤ C := le_max_left _ _
    rw [mainRate_def]
    rcases min_cases (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁)
        (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      calc ubRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ := hub_phi
        _ ≤ c⁻¹ * psi s₁ s₂ d₁ d₂ := hphi_psi
        _ ≤ C * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) :=
            mul_le_mul hc_C (le_add_of_nonneg_right (psi_nonneg _ _ _ _)) (psi_nonneg _ _ _ _)
              (zero_le_one.trans hC1)
    · rw [hm]
      exact hub_phi2.trans (le_mul_of_one_le_left
        (le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _)) hC1)
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d
  by_cases h1 : c * d₁ ≤ s₁
  · exact very_dense_one_side hs₁ hs₁d hs₂ hs₂d h1
  · by_cases h2 : c * d₂ ≤ s₂
    · rw [← ubRate_swap, ← mainRate_swap]
      exact very_dense_one_side hs₂ hs₂d hs₁ hs₁d h2
    · push Not at h1 h2
      have hx : 1 < (d₁ : ℝ) / s₁ := by
        have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
        rw [one_lt_div hs₁p]
        have : c * d₁ ≤ (1 / 2 : ℝ) * d₁ := mul_le_mul_of_nonneg_right hc_half (by positivity)
        linarith only [h1, this, hs₁p]
      have hy : 1 < (d₂ : ℝ) / s₂ := by
        have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
        rw [one_lt_div hs₂p]
        have : c * d₂ ≤ (1 / 2 : ℝ) * d₂ := mul_le_mul_of_nonneg_right hc_half (by positivity)
        linarith only [h2, this, hs₂p]
      rcases lem_two_six ((d₁ : ℝ) / s₁) ((d₂ : ℝ) / s₂) hx hy with h26 | h26
      · exact wlog_one_side hs₁ hs₁d hs₂ hs₂d h1.le h2.le h26
      · rw [← ubRate_swap, ← mainRate_swap]
        exact wlog_one_side hs₂ hs₂d hs₁ hs₁d h2.le h1.le h26

end RateForUB

/-! ### Full Minimax Risk Lower Bound (`sec_pf_lb_general` & Theorem 1 Part 1) -/
section GeneralLowerBound

private lemma binomProdSum_le_add_of_subset_union {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂)
    (μ : ℝ) {A B C : Finset ℕ} (hsub : A ⊆ B ∪ C) :
    binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ A ≤
      binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ B + binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ C := by
  have hnn (k : ℕ) : 0 ≤ (binomial s₁ (probRatio hs₁)).real {k} *
      (1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ := by
    have h1 : 0 ≤ (binomial s₁ (probRatio hs₁)).real {k} := measureReal_nonneg
    have h2 : 0 ≤ 1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) := by
      have hp0 := (probRatio hs₂).2.1
      have hp1 := (probRatio hs₂).2.2
      nlinarith only [hp0, hp1, Real.exp_pos ((k : ℝ) * μ ^ 2)]
    exact mul_nonneg h1 (pow_nonneg h2 s₂)
  rw [binomProdSum_def, binomProdSum_def, binomProdSum_def]
  have hunion := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun k ↦
    (binomial s₁ (probRatio hs₁)).real {k} *
      (1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂)
  have hinter : 0 ≤ ∑ k ∈ B ∩ C, (binomial s₁ (probRatio hs₁)).real {k} *
      (1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ :=
    Finset.sum_nonneg fun _ _ ↦ hnn _
  calc ∑ k ∈ A, _ ≤ ∑ k ∈ B ∪ C, _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _
    _ ≤ ∑ k ∈ B, _ + ∑ k ∈ C, _ := by linarith only [hunion, hinter]

/-- Full lower bound on the minimax testing risk (`thm_main` Part 1): for any $\eta < 1$,
there exists $c > 0$ depending only on $\eta$ such that $\mu^2 \le c \cdot R(s_1, s_2, d_1, d_2)$
implies $\eta \le \mathcal{R}^*(s_1, s_2, d_1, d_2, \mu)$. -/
theorem minimaxRisk_lower_bound {η : ℝ} (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      ∀ {μ : ℝ}, μ ^ 2 ≤ c * mainRate s₁ s₂ d₁ d₂ → η ≤ minimaxRisk s₁ s₂ d₁ d₂ μ := by
  let ε : ℝ := 4 * (1 - η) ^ 2
  have hε0 : 0 < ε := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hη1))
  let bar_c : ℝ := (2 * Real.exp 1) ^ (-4 : ℝ)
  have hbar0 : 0 < bar_c := by positivity
  have hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ) := le_rfl
  obtain ⟨C_d, hCd1, cμ_d, hcμd0, c'_d, hc'd0, h_dense⟩ :=
    lem_simplify_dense_allrates (α := ε / 2) (by positivity)
  obtain ⟨C_max0, hCmax1, cμ_max, hcμmax0, c'_max, hc'max0, _, _, h_max⟩ :=
    lem_simplification_rate_max_test_of_ge (α := ε / 3) (by positivity) hbar0 hbar1
  obtain ⟨C_s10, hCs11, cμ_s1, hcμs10, c'_s1, hc's10, _, _, h_s1d1⟩ :=
    lem_simplify_s1d1big_truncchi2_of_ge (α := ε / 3) (by positivity) hbar0 hbar1
  obtain ⟨C_ml0, _, _, _, h_ml_gen⟩ :=
    lem_simplify_s2d2big_maxlin_of_ge (α := ε / 6) (by positivity)
  obtain ⟨C_s20, hCs21, cμ_s2, hcμs20, c'_s2, hc's20, _, _, h_s2d2⟩ :=
    lem_simplify_s2d2big_truncchi2_of_ge (α := ε / 6) (by positivity) hbar0 hbar1
  let C_star : ℝ := max C_max0 (max C_s10 (max C_ml0 C_s20))
  have hC_max : C_max0 ≤ C_star := le_max_left _ _
  have hC_s1 : C_s10 ≤ C_star := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ml : C_ml0 ≤ C_star :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC_s2 : C_s20 ≤ C_star := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hCstar_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one (hCmax1.trans hC_max)
  obtain ⟨cμ_ml, hcμml0, h_ml⟩ := h_ml_gen hC_ml
  obtain ⟨cμ_p1, hcμp10, h_p1⟩ := lem_lb_principal_term (by linarith only [hCd1] : 0 < C_d)
    (by positivity : 0 < ε / 2)
  obtain ⟨cμ_p2, hcμp20, h_p2⟩ := lem_lb_principal_term hCstar_pos (by positivity : 0 < ε / 3)
  let c_sp : ℝ := min (1 / (2 * Real.exp 1))
    (min c'_d (min c'_max (min c'_s1 c'_s2)))
  have hcsp0 : 0 < c_sp := by positivity
  obtain ⟨cμ_vd, hcμvd0, h_vd⟩ := lem_lb_very_dense_mainRate hcsp0 hε0
  let c : ℝ := min cμ_vd (min cμ_d (min cμ_max (min cμ_s1
    (min cμ_ml (min cμ_s2 (min cμ_p1 cμ_p2))))))
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, ?_⟩
  have hgeneral_one_side : ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      (s₁ : ℝ) ≤ c_sp * d₁ → (s₂ : ℝ) ≤ c_sp * d₂ →
      Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
      ∀ {μ : ℝ}, μ ^ 2 ≤ c * mainRate s₁ s₂ d₁ d₂ → η ≤ minimaxRisk s₁ s₂ d₁ d₂ μ := by
    intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c h26 μ hμ
    have hc_2e : c_sp ≤ 1 / (2 * Real.exp 1) := min_le_left _ _
    have hc_d : c_sp ≤ c'_d := (min_le_right _ _).trans (min_le_left _ _)
    have hc_mx : c_sp ≤ c'_max :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc_s1 : c_sp ≤ c'_s1 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hc_s2 : c_sp ≤ c'_s2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hs₁_2e_real : 2 * Real.exp 1 * s₁ ≤ d₁ := by
      have h1 : (s₁ : ℝ) ≤ (1 / (2 * Real.exp 1)) * d₁ :=
        hs₁c.trans (mul_le_mul_of_nonneg_right hc_2e (by positivity))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.exp 1)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
    have hs₁_2nat : 2 * s₁ ≤ d₁ := by
      have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      exact_mod_cast (by nlinarith only [hs₁_2e_real, he1] : (2 * s₁ : ℝ) ≤ d₁)
    have hmain_nn := mainRate_nonneg s₁ s₂ d₁ d₂
    have hmu_le : ∀ {x : ℝ}, c ≤ x → μ ^ 2 ≤ x * mainRate s₁ s₂ d₁ d₂ := fun hx ↦
      hμ.trans (mul_le_mul_of_nonneg_right hx hmain_nn)
    have hphi : mainRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ := by
      rw [mainRate_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hχ_ne := chiSqDiv_priorMixture_ne_top hs₁d hs₂d μ
    refine eta_le_minimaxRisk_of_chiSqDiv_le hs₁d hs₂d hη1 hχ_ne ?_
    have hbinom_le : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ (Finset.range (s₁ + 1)) < 1 + ε := by
      by_cases hdense : bar_c * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2
      · let A₁ := (Finset.range (s₁ + 1)).filter fun k : ℕ ↦ (k : ℝ) ≤ C_d * (s₁ : ℝ) ^ 2 / d₁
        let A₂ := (Finset.Icc 1 s₁).filter fun k : ℕ ↦ C_d * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)
        have hsub : Finset.range (s₁ + 1) ⊆ A₁ ∪ A₂ := by
          intro k hk
          rw [Finset.mem_union]
          by_cases hle : (k : ℝ) ≤ C_d * (s₁ : ℝ) ^ 2 / d₁
          · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hle⟩)
          · push Not at hle
            have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
              subst h0; simp only [Nat.cast_zero] at hle
              exact absurd (by positivity : (0 : ℝ) ≤ C_d * (s₁ : ℝ) ^ 2 / d₁) hle.not_ge
            have hks1 : k ≤ s₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hks1⟩, hle.le⟩)
        have hc_p1 : c ≤ cμ_p1 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))))
        have hc_d' : c ≤ cμ_d := (min_le_right _ _).trans (min_le_left _ _)
        have h1 : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A₁ < 1 + ε / 2 :=
          h_p1 hs₁ hs₁d hs₂ hs₂d ((hmu_le hc_p1).trans
            (mul_le_mul_of_nonneg_left (hphi.trans_eq (phi_def _ _ _ _)) hcμp10.le))
        have hs₁_d : (s₁ : ℝ) ≤ c'_d * d₁ :=
          hs₁c.trans (mul_le_mul_of_nonneg_right hc_d (by positivity))
        have hs₂_d : (s₂ : ℝ) ≤ c'_d * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc_d (by positivity))
        have h2 : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A₂ < ε / 2 :=
          h_dense hs₁ hs₁_2nat hs₂ hs₂d hs₁_d hs₂_d hdense h26 (hmu_le hc_d')
        linarith only [binomProdSum_le_add_of_subset_union hs₁d hs₂d μ hsub, h1, h2]
      · push Not at hdense
        let A_I := (Finset.range (s₁ + 1)).filter fun k : ℕ ↦ (k : ℝ) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁
        let A_s1 := (Finset.Icc 1 s₁).filter fun k : ℕ ↦
          C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
            (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
        let A_ml := (Finset.Icc 1 s₁).filter fun k : ℕ ↦
          C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
            (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
              Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))
        let A_s2 := (Finset.Icc 1 s₁).filter fun k : ℕ ↦
          C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
            C_star * ((s₂ : ℝ) ^ 2 / d₂) /
              Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) ≤ (k : ℝ) ∧
            (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
        let A_III := (Finset.Icc 1 s₁).filter fun k : ℕ ↦
          (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
            C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)
        have hc_p2 : c ≤ cμ_p2 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))))
        have hc_s1' : c ≤ cμ_s1 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
        have hc_ml' : c ≤ cμ_ml := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hc_s2' : c ≤ cμ_s2 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))
        have hc_mx' : c ≤ cμ_max := (min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))
        have hI : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_I < 1 + ε / 3 :=
          h_p2 hs₁ hs₁d hs₂ hs₂d ((hmu_le hc_p2).trans
            (mul_le_mul_of_nonneg_left (hphi.trans_eq (phi_def _ _ _ _)) hcμp20.le))
        have hs₁_1 : (s₁ : ℝ) ≤ c'_s1 * d₁ :=
          hs₁c.trans (mul_le_mul_of_nonneg_right hc_s1 (by positivity))
        have hs₂_1 : (s₂ : ℝ) ≤ c'_s1 * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc_s1 (by positivity))
        have hs₁_2 : (s₁ : ℝ) ≤ c'_s2 * d₁ :=
          hs₁c.trans (mul_le_mul_of_nonneg_right hc_s2 (by positivity))
        have hs₂_2 : (s₂ : ℝ) ≤ c'_s2 * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc_s2 (by positivity))
        have hs₁_m : (s₁ : ℝ) ≤ c'_max * d₁ :=
          hs₁c.trans (mul_le_mul_of_nonneg_right hc_mx (by positivity))
        have hs₂_m : (s₂ : ℝ) ≤ c'_max * d₂ :=
          hs₂c.trans (mul_le_mul_of_nonneg_right hc_mx (by positivity))
        have h_mid : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_s1 < ε / 3 ∨
            (binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_ml < ε / 6 ∧
              binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_s2 < ε / 6) := by
          by_cases hs2d2 : (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁
          · exact Or.inl (h_s1d1 hC_s1 hs₁ hs₁_2nat hs₂ hs₂d hs₁_1 hs₂_1 hdense.le hs2d2
              (hmu_le hc_s1'))
          · push Not at hs2d2
            refine Or.inr ⟨h_ml hs₁ hs₁_2nat hs₂ hs₂d hs2d2.le (hmu_le hc_ml'),
              h_s2d2 hC_s2 hs₁ hs₁_2e_real hs₂ hs₂d hs₁_2 hs₂_2 hdense.le hs2d2.le (hmu_le hc_s2')⟩
        have h_mid_bd : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_s1 < ε / 3 := by
          rcases h_mid with hs1_bd | ⟨hml_bd, hs2_bd⟩
          · exact hs1_bd
          · have hsub : A_s1 ⊆ A_ml ∪ A_s2 := by
              intro k hk
              have hmem := Finset.mem_filter.mp hk
              rw [Finset.mem_union]
              by_cases hcut : (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                  Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))
              · exact Or.inl (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, hcut⟩)
              · push Not at hcut
                exact Or.inr (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, hcut.le, hmem.2.2⟩)
            exact (binomProdSum_le_add_of_subset_union hs₁d hs₂d μ hsub).trans_lt
              (by linarith only [hml_bd, hs2_bd])
        by_cases hs2_lt : (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
        · have hIII : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A_III < ε / 3 :=
            h_max hC_max hs₁ hs₁_2nat hs₂ hs₂d hs₁_m hs₂_m hdense.le h26 hs2_lt
              (hmu_le hc_mx')
          have hsub : Finset.range (s₁ + 1) ⊆ A_I ∪ (A_s1 ∪ A_III) := by
            intro k hk
            rw [Finset.mem_union, Finset.mem_union]
            by_cases hle : (k : ℝ) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁
            · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hle⟩)
            · push Not at hle
              have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
                subst h0; simp only [Nat.cast_zero] at hle
                exact absurd (by positivity : (0 : ℝ) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁) hle.not_ge
              have hks1 : k ≤ s₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hkIcc : k ∈ Finset.Icc 1 s₁ := Finset.mem_Icc.mpr ⟨hk0, hks1⟩
              by_cases hk_top : (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hkIcc, hle.le, hk_top⟩))
              · push Not at hk_top
                exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hkIcc, hk_top.le, hle.le⟩))
          have hu1 := binomProdSum_le_add_of_subset_union hs₁d hs₂d μ hsub
          have hu2 := binomProdSum_le_add_of_subset_union hs₁d hs₂d μ (Finset.Subset.rfl :
            A_s1 ∪ A_III ⊆ A_s1 ∪ A_III)
          linarith only [hu1, hu2, hI, h_mid_bd, hIII]
        · push Not at hs2_lt
          have hlog_pos : 0 < Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) := by
            obtain ⟨_, h4log, _⟩ := sparse_ratio_facts hbar0 hbar1 hs₁ hs₂ hdense.le
            have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
            have hlog2e : 1 < Real.log (2 * Real.exp 1) := by
              simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith only [he1])
            linarith only [h4log, hlog2e]
          have hsub : Finset.range (s₁ + 1) ⊆ A_I ∪ A_s1 := by
            intro k hk
            rw [Finset.mem_union]
            by_cases hle : (k : ℝ) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁
            · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hle⟩)
            · push Not at hle
              have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
                subst h0; simp only [Nat.cast_zero] at hle
                exact absurd (by positivity : (0 : ℝ) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁) hle.not_ge
              have hks1 : k ≤ s₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hk_top : (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) :=
                (Nat.cast_le.mpr hks1).trans ((le_div_iff₀ hlog_pos).mpr hs2_lt)
              exact Or.inr (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hk0, hks1⟩, hle.le, hk_top⟩)
          have hu := binomProdSum_le_add_of_subset_union hs₁d hs₂d μ hsub
          linarith only [hu, hI, h_mid_bd, hε0]
    linarith only [chiSqDiv_priorMixture_add_one_le_binomProdSum hs₁d hs₂d μ, hbinom_le]
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d μ hμ
  by_cases h1 : c_sp * d₁ ≤ s₁
  · have hχ_ne := chiSqDiv_priorMixture_ne_top hs₁d hs₂d μ
    have hμ_vd : μ ^ 2 ≤ cμ_vd * mainRate s₁ s₂ d₁ d₂ :=
      hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (mainRate_nonneg _ _ _ _))
    exact eta_le_minimaxRisk_of_chiSqDiv_le hs₁d hs₂d hη1 hχ_ne
      (h_vd hs₁ hs₁d hs₂ hs₂d h1 hμ_vd).le
  · by_cases h2 : c_sp * d₂ ≤ s₂
    · rw [← minimaxRisk_swap]
      have hχ_ne := chiSqDiv_priorMixture_ne_top hs₂d hs₁d μ
      have hμ_vd : μ ^ 2 ≤ cμ_vd * mainRate s₂ s₁ d₂ d₁ := by
        rw [mainRate_swap]
        exact hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (mainRate_nonneg _ _ _ _))
      exact eta_le_minimaxRisk_of_chiSqDiv_le hs₂d hs₁d hη1 hχ_ne
        (h_vd hs₂ hs₂d hs₁ hs₁d h2 hμ_vd).le
    · push Not at h1 h2
      have hcsp_half : c_sp ≤ 1 / 2 := (min_le_left _ _).trans (by
        have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [he1])
      have hx : 1 < (d₁ : ℝ) / s₁ := by
        have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
        rw [one_lt_div hs₁p]
        have : c_sp * d₁ ≤ (1 / 2 : ℝ) * d₁ := mul_le_mul_of_nonneg_right hcsp_half (by positivity)
        linarith only [h1, this, hs₁p]
      have hy : 1 < (d₂ : ℝ) / s₂ := by
        have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
        rw [one_lt_div hs₂p]
        have : c_sp * d₂ ≤ (1 / 2 : ℝ) * d₂ := mul_le_mul_of_nonneg_right hcsp_half (by positivity)
        linarith only [h2, this, hs₂p]
      rcases lem_two_six ((d₁ : ℝ) / s₁) ((d₂ : ℝ) / s₂) hx hy with h26 | h26
      · exact hgeneral_one_side hs₁ hs₁d hs₂ hs₂d h1.le h2.le h26 hμ
      · rw [← minimaxRisk_swap]
        refine hgeneral_one_side hs₂ hs₂d hs₁ hs₁d h2.le h1.le h26 ?_
        rwa [mainRate_swap]

end GeneralLowerBound

end Papers.arxiv_2605_09569
