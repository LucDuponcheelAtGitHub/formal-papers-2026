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

public import Papers.arxiv_2605_09569.LowerBoundRates
public import Papers.arxiv_2605_09569.MainTheorem
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Butucea–Ingster Comparison and Dense-Regime Phase Transition

Formalizes Section 4.1, Appendix A.4, and the Corollary 2 proof in Appendix D.1 of
`arXiv:2605.09569v2` under standard Lean axioms.

## Main declarations

- `biRate`, `biRate_def`, `biRate_nonneg`, `biRate_swap`, `biRate_pos`: the classical
  Butucea–Ingster squared minimax detection rate `\eqref{eq_bi_rate}` (eq 538).
- `cor_match_bi_mainRate`, `cor_match_bi`, `cor_match_bi_eq481`, `cor_match_bi_asymptotic`:
  Corollary 1 showing `minimaxSep^2 ≍ biRate` (and the unscaled eq 481
  expression) under non-asymptotic double-logarithmic dominance and balanced sparsity, together
  with asymptotic recovery under Butucea–Ingster Assumptions (a) and (b).
- `cor_pt_mainRate`, `cor_pt`, `cor_pt_linear_branch`, `cor_pt_log_branch`: Corollary 2
  establishing the dense-regime phase transition
  `minimaxSep^2 ≍ s₂⁻¹ log(1 + (d₁ s₂ / s₁^2) log d₂)` around `s₁^2 ≍ d₁ s₂ log d₂`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 4.1
(`eq_bi_rate`, `cor_match_bi`, `cor_pt`), Appendix A.4 (Proof of Corollary 1), and Appendix D.1
(Proof of Corollary 2).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open Filter
open scoped Topology

/-! ### Elementary Logarithmic and Power Helpers -/
section Helpers

private lemma sandwich_mul {a b c C R c₀ C₀ : ℝ} (hc₀ : 0 ≤ c₀) (hC₀ : 0 ≤ C₀)
    (h1 : c₀ * b ≤ a) (h2 : a ≤ C₀ * b) (hlo : c * R ≤ b) (hhi : b ≤ C * R) :
    (c₀ * c) * R ≤ a ∧ a ≤ (C₀ * C) * R :=
  ⟨(mul_le_mul_of_nonneg_left hlo hc₀).trans' (by rw [mul_assoc]) |>.trans h1,
    h2.trans ((mul_le_mul_of_nonneg_left hhi hC₀).trans_eq (by ring))⟩

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

private lemma exp_mul_le_of_le_inv_exp {s d : ℕ} {c : ℝ} (hc : c ≤ (Real.exp 1)⁻¹)
    (h : (s : ℝ) ≤ c * d) (hd : (0 : ℝ) ≤ d) : Real.exp 1 * s ≤ d :=
  (le_inv_mul_iff₀ (Real.exp_pos 1)).mp (h.trans (mul_le_mul_of_nonneg_right hc hd))

private lemma log_div_ge_rpow_ratio {a b : ℕ} {α : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hα : 0 < α) (hpow : (a : ℝ) ^ (2 + α) ≤ b) :
    (1 + α) / (2 + α) * Real.log b ≤ Real.log ((b : ℝ) / a) ∧
      α / (2 + α) * Real.log b ≤ Real.log ((b : ℝ) / (a : ℝ) ^ 2) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h2α : 0 < 2 + α := by linarith
  have hlog_pow : (2 + α) * Real.log a ≤ Real.log b := by
    simpa [Real.log_rpow ha0] using Real.log_le_log (Real.rpow_pos_of_pos ha0 _) hpow
  have hca : (1 + α) / (2 + α) * Real.log b = Real.log b - (2 + α)⁻¹ * Real.log b := by
    field_simp [h2α.ne']; ring
  have hcb : α / (2 + α) * Real.log b = Real.log b - 2 * (2 + α)⁻¹ * Real.log b := by
    field_simp [h2α.ne']; ring
  rw [Real.log_div hb0.ne' ha0.ne', Real.log_div hb0.ne' (sq_pos_of_pos ha0).ne',
    Real.log_pow, Nat.cast_ofNat, hca, hcb]
  have h1 : Real.log a ≤ (2 + α)⁻¹ * Real.log b := by
    rw [← div_eq_inv_mul, le_div_iff₀ h2α]; linarith
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Section 4.1: Butucea–Ingster Rate and Corollary 1 (`cor_match_bi`) -/
section ButuceaIngsterComparison

/-- Classical Butucea–Ingster squared minimax detection rate (`\eqref{eq_bi_rate}` / eq 538):
`μ_BI^2 = min (d₁ d₂ / (s₁^2 s₂^2)) (2 * (s₂⁻¹ log(d₁/s₁) + s₁⁻¹ log(d₂/s₂)))`. -/
noncomputable def biRate (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  min ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
    (2 * ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) + (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)))

lemma biRate_def (s₁ s₂ d₁ d₂ : ℕ) : biRate s₁ s₂ d₁ d₂ =
    min ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
      (2 * ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
        (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))) := (rfl)

lemma biRate_nonneg {s₁ s₂ d₁ d₂ : ℕ} (hs₁d : s₁ ≤ d₁) (hs₂d : s₂ ≤ d₂) :
    0 ≤ biRate s₁ s₂ d₁ d₂ := by
  rw [biRate_def]
  refine le_min (by positivity) (mul_nonneg zero_le_two (add_nonneg ?_ ?_))
  · rcases Nat.eq_zero_or_pos s₁ with rfl | h; · simp
    exact mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr h)).mpr (Nat.cast_le.mpr hs₁d)))
  · rcases Nat.eq_zero_or_pos s₂ with rfl | h; · simp
    exact mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr h)).mpr (Nat.cast_le.mpr hs₂d)))

lemma biRate_swap (s₁ s₂ d₁ d₂ : ℕ) : biRate s₂ s₁ d₂ d₁ = biRate s₁ s₂ d₁ d₂ := by
  rw [biRate_def, biRate_def, mul_comm (d₂ : ℝ) d₁, mul_comm ((s₂ : ℝ) ^ 2) ((s₁ : ℝ) ^ 2),
    add_comm ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))]

lemma biRate_pos {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁d : s₁ < d₁)
    (hs₂ : 1 ≤ s₂) (hs₂d : s₂ < d₂) : 0 < biRate s₁ s₂ d₁ d₂ := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr ((zero_lt_one.trans_le hs₁).trans hs₁d)
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr ((zero_lt_one.trans_le hs₂).trans hs₂d)
  have h1 : 0 < Real.log ((d₁ : ℝ) / s₁) :=
    Real.log_pos ((one_lt_div hs₁p).mpr (Nat.cast_lt.mpr hs₁d))
  have h2 : 0 < Real.log ((d₂ : ℝ) / s₂) :=
    Real.log_pos ((one_lt_div hs₂p).mpr (Nat.cast_lt.mpr hs₂d))
  rw [biRate_def]; exact lt_min (by positivity) (by positivity)

private lemma bal_div_le {s₁ s₂ : ℕ} {C L₁ L₂ : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (h : (s₁ : ℝ) * L₁ ≤ C * ((s₂ : ℝ) * L₂)) :
    (s₂ : ℝ)⁻¹ * L₁ ≤ C * ((s₁ : ℝ)⁻¹ * L₂) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((s₁ : ℝ) * s₂)⁻¹)
  rwa [show ((s₁ : ℝ) * s₂)⁻¹ * ((s₁ : ℝ) * L₁) = (s₂ : ℝ)⁻¹ * L₁ by
      rw [mul_inv]; field_simp [hs₁p.ne', hs₂p.ne'],
    show ((s₁ : ℝ) * s₂)⁻¹ * (C * ((s₂ : ℝ) * L₂)) = C * ((s₁ : ℝ)⁻¹ * L₂) by
      rw [mul_inv]; field_simp [hs₁p.ne', hs₂p.ne']] at hm

private lemma min_le_biRate_le_two_min {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) :
    min D T ≤ min D (2 * T) ∧ min D (2 * T) ≤ 2 * min D T := by
  refine ⟨min_le_min le_rfl (by linarith), ?_⟩
  rcases le_total D T with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
  · rw [min_eq_right h]; exact min_le_right D (2 * T)

private lemma bi_psi_le {C_bal : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hC0 : 0 ≤ C_bal) (he₁ : Real.exp 1 ≤ (d₁ : ℝ) / s₁) (he₂ : Real.exp 1 ≤ (d₂ : ℝ) / s₂)
    (hbal : (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤
      C_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂))) :
    psi s₁ s₂ d₁ d₂ ≤
      3 * (Real.log (1 + C_bal) + 2) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂s₂_pos : 0 < (d₂ : ℝ) / s₂ := lt_of_lt_of_le (Real.exp_pos 1) he₂
  have hd₂1 : (1 : ℝ) ≤ (d₂ : ℝ) / s₂ := (Real.one_le_exp zero_le_one).trans he₂
  have hL₁_nn : 0 ≤ Real.log ((d₁ : ℝ) / s₁) :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans he₁)
  have hpsi3 := psi_le_three_mul_psiAsymp (s₂ := s₂) (d₂ := d₂) hs₁ ((le_div_iff₀ hs₁p).mp he₁)
  have hL₂_le : Real.log ((d₂ : ℝ) / s₂) ≤ (d₂ : ℝ) / s₂ := by
    linarith [Real.log_le_sub_one_of_pos hd₂s₂_pos]
  have hbal_div : (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) / s₂ ≤
      C_bal * Real.log ((d₂ : ℝ) / s₂) := (div_le_iff₀ hs₂p).mpr (by linarith)
  have harg : 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) ≤
      (1 + C_bal) * ((d₂ : ℝ) / s₂) ^ 2 := by
    have h1 : 1 ≤ ((d₂ : ℝ) / s₂) ^ 2 := one_le_pow₀ hd₂1
    have h2 : (d₂ : ℝ) / s₂ * (C_bal * Real.log ((d₂ : ℝ) / s₂)) ≤
        C_bal * ((d₂ : ℝ) / s₂) ^ 2 := by
      calc (d₂ : ℝ) / s₂ * (C_bal * Real.log ((d₂ : ℝ) / s₂))
          = C_bal * ((d₂ : ℝ) / s₂ * Real.log ((d₂ : ℝ) / s₂)) := by ring
        _ ≤ C_bal * ((d₂ : ℝ) / s₂ * ((d₂ : ℝ) / s₂)) := by gcongr
        _ = C_bal * ((d₂ : ℝ) / s₂) ^ 2 := by ring
    calc 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)
        = 1 + (d₂ : ℝ) / s₂ * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) / s₂) := by ring
      _ ≤ 1 + (d₂ : ℝ) / s₂ * (C_bal * Real.log ((d₂ : ℝ) / s₂)) := by gcongr
      _ ≤ ((d₂ : ℝ) / s₂) ^ 2 + C_bal * ((d₂ : ℝ) / s₂) ^ 2 := add_le_add h1 h2
      _ = (1 + C_bal) * ((d₂ : ℝ) / s₂) ^ 2 := by ring
  have hL₂ : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by simpa using Real.log_le_log (Real.exp_pos 1) he₂
  have hlog : Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) ≤
      (Real.log (1 + C_bal) + 2) * Real.log ((d₂ : ℝ) / s₂) := by
    have h1 := (Real.log_le_log (by linarith [mul_nonneg (by positivity :
        0 ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) hL₁_nn]) harg).trans_eq
      (by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Nat.cast_ofNat])
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + C_bal)]
  rw [psiAsymp_def] at hpsi3
  calc psi s₁ s₂ d₁ d₂ ≤ 3 * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 *
          Real.log ((d₁ : ℝ) / s₁))) := hpsi3
    _ ≤ 3 * ((s₁ : ℝ)⁻¹ * ((Real.log (1 + C_bal) + 2) * Real.log ((d₂ : ℝ) / s₂))) := by gcongr
    _ = 3 * (Real.log (1 + C_bal) + 2) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by ring

private lemma bi_phi_ge {C_bal : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (he₁ : Real.exp 1 ≤ (d₁ : ℝ) / s₁) (he₂ : Real.exp 1 ≤ (d₂ : ℝ) / s₂)
    (hC_pos : 0 < C_bal)
    (hlog_ratio : Real.log (Real.log ((d₂ : ℝ) / s₂)) / Real.log ((d₁ : ℝ) / s₁) ≤ 1)
    (hbal : (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤
      C_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂))) :
    Real.log 2 / (1 + C_bal) * min ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
        ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) + (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤
      phi s₁ s₂ d₁ d₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL₁ : 1 ≤ Real.log ((d₁ : ℝ) / s₁) := by simpa using Real.log_le_log (Real.exp_pos 1) he₁
  have hL₂ : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by simpa using Real.log_le_log (Real.exp_pos 1) he₂
  by_cases hr : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ 1
  · have hconc := mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one (by positivity) hr
    rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] at hconc
    have hD_le : Real.log 2 * ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)) ≤ phi s₁ s₂ d₁ d₂ := by
      rw [phi_def]
      calc Real.log 2 * ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
          = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log 2) := by ring
        _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
    exact (mul_le_mul (div_le_self hlog2.le (by linarith)) (min_le_left _ _)
      (by positivity) hlog2.le).trans hD_le
  · push Not at hr
    have hlog_ge : Real.log 2 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
      Real.log_le_log two_pos (by linarith)
    have hL₂_le_d₁s₁ : Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ := by
      have h1 : Real.log (Real.log ((d₂ : ℝ) / s₂)) ≤ Real.log ((d₁ : ℝ) / s₁) :=
        (div_le_iff₀ (zero_lt_one.trans_le hL₁)).mp hlog_ratio |>.trans_eq (one_mul _)
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (zero_lt_one.trans_le hL₂),
        Real.exp_log (lt_of_lt_of_le (Real.exp_pos 1) he₁)] at h2
    have hT_le : (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
        (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) ≤
        (1 + C_bal) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
      linarith [bal_div_le hs₁ hs₂ hbal]
    have hs1_le_phi :
        Real.log 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤ phi s₁ s₂ d₁ d₂ := by
      rw [phi_def]
      calc Real.log 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
          ≤ Real.log 2 * ((s₁ : ℝ)⁻¹ * ((d₁ : ℝ) / s₁)) := by gcongr
        _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log 2 := by ring
        _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
    calc Real.log 2 / (1 + C_bal) * min ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
            ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) + (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
        ≤ Real.log 2 / (1 + C_bal) * ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
            (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by gcongr; exact min_le_right _ _
      _ ≤ Real.log 2 / (1 + C_bal) *
            ((1 + C_bal) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))) := by gcongr
      _ = Real.log 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
          field_simp [(by linarith : (1 + C_bal) ≠ 0)]
      _ ≤ phi s₁ s₂ d₁ d₂ := hs1_le_phi

/-- Direct algebraic comparison `mainRate ≍ biRate` (Appendix A.4, `\eqref{eq_cor1_given}` to
`\eqref{eq_cor1_desired}`) under the hypotheses of Corollary 1. -/
theorem cor_match_bi_mainRate {c_bal C_bal : ℝ} (hc_bal : 0 < c_bal) (hbal_le : c_bal ≤ C_bal) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.exp 1 ≤ min ((d₁ : ℝ) / s₁) ((d₂ : ℝ) / s₂) →
      max (Real.log (Real.log ((d₁ : ℝ) / s₁)) / Real.log ((d₂ : ℝ) / s₂))
          (Real.log (Real.log ((d₂ : ℝ) / s₂)) / Real.log ((d₁ : ℝ) / s₁)) ≤ 1 →
      c_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) ≤ (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) →
      (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤ C_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) →
      c * biRate s₁ s₂ d₁ d₂ ≤ mainRate s₁ s₂ d₁ d₂ ∧
        mainRate s₁ s₂ d₁ d₂ ≤ C * biRate s₁ s₂ d₁ d₂ := by
  have hC_bal : 0 < C_bal := hc_bal.trans_le hbal_le
  let m_bal : ℝ := min 1 c_bal
  let C_psi : ℝ := max 1 (3 * max (Real.log (1 + C_bal) + 2) (Real.log (1 + c_bal⁻¹) + 2))
  let c_rate : ℝ := min (Real.log 2 / (1 + C_bal))
    (min (Real.log 2 / (1 + c_bal⁻¹)) (m_bal / (1 + C_bal)))
  have hCpsi_ge1 : 1 ≤ C_psi := le_max_left _ _
  have hm_bal0 : 0 < m_bal := lt_min one_pos hc_bal
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_rate0 : 0 < c_rate := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c_rate / 2, by positivity, C_psi, by positivity, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hexp hlog_max hbal_lo hbal_hi
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he₁ : Real.exp 1 ≤ (d₁ : ℝ) / s₁ := hexp.trans (min_le_left _ _)
  have he₂ : Real.exp 1 ≤ (d₂ : ℝ) / s₂ := hexp.trans (min_le_right _ _)
  have hL₂ : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by simpa using Real.log_le_log (Real.exp_pos 1) he₂
  have hbal_swap : (s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂) ≤
      c_bal⁻¹ * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁)) := by
    have h1 := mul_le_mul_of_nonneg_left hbal_lo (inv_nonneg.mpr hc_bal.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_bal.ne', one_mul] at h1
  let D : ℝ := (d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)
  let T : ℝ := (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) + (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)
  have hD_nn : 0 ≤ D := by positivity
  have hT_nn : 0 ≤ T := add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg
    ((Real.one_le_exp zero_le_one).trans he₁))) (mul_nonneg (by positivity) (by linarith))
  obtain ⟨hmin_le, hbi_le_two⟩ := min_le_biRate_le_two_min hD_nn hT_nn
  have hpsi12_le : psi s₁ s₂ d₁ d₂ ≤ C_psi * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) :=
    (bi_psi_le hs₁ hs₂ hC_bal.le he₁ he₂ hbal_hi).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_right _ _))
      (by positivity))
  have hpsi21_le : psi s₂ s₁ d₂ d₁ ≤ C_psi * ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁)) :=
    (bi_psi_le hs₂ hs₁ (inv_nonneg.mpr hc_bal.le) he₂ he₁ hbal_swap).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by norm_num)).trans (le_max_right _ _)) (mul_nonneg (by positivity)
          (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans he₁))))
  have hphi_le_D : min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) ≤ C_psi * D := by
    have h1 : phi s₁ s₂ d₁ d₂ ≤ D := by
      rw [phi_def]
      calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
          ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
            gcongr; exact log_one_add_le_self (by positivity)
        _ = D := by dsimp [D]; ring
    exact (min_le_left _ _).trans (h1.trans (le_mul_of_one_le_left hD_nn hCpsi_ge1))
  have hmain_ub : mainRate s₁ s₂ d₁ d₂ ≤ C_psi * biRate s₁ s₂ d₁ d₂ := by
    have hm1 : mainRate s₁ s₂ d₁ d₂ ≤ min (C_psi * T) (C_psi * D) := by
      rw [mainRate_def]; exact min_le_min (by dsimp [T]; linarith) hphi_le_D
    rw [← mul_min_of_nonneg T D (zero_le_one.trans hCpsi_ge1), min_comm] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_left hmin_le (zero_le_one.trans hCpsi_ge1))
  have hphi12_lb : c_rate * min D T ≤ phi s₁ s₂ d₁ d₂ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hD_nn hT_nn)).trans
      (bi_phi_ge hs₁ hs₂ he₁ he₂ hC_bal (hlog_max.trans' (le_max_right _ _)) hbal_hi)
  have hphi21_lb : c_rate * min D T ≤ phi s₂ s₁ d₂ d₁ := by
    have h1 := bi_phi_ge hs₂ hs₁ he₂ he₁ (inv_pos.mpr hc_bal)
      (hlog_max.trans' (le_max_left _ _)) hbal_swap
    rw [mul_comm (d₂ : ℝ) d₁, mul_comm ((s₂ : ℝ) ^ 2),
      add_comm ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))] at h1
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (le_min hD_nn hT_nn)).trans h1
  have hpsi_lb : c_rate * min D T ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
    have hd₂s₂_pos : 0 < (d₂ : ℝ) / s₂ := lt_of_lt_of_le (Real.exp_pos 1) he₂
    have hbal_div : c_bal * Real.log ((d₂ : ℝ) / s₂) ≤
        (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) / s₂ :=
      (le_div_iff₀ hs₂p).mpr (by linarith)
    have hX₁ : m_bal * ((d₂ : ℝ) / s₂) ≤
        (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      calc m_bal * ((d₂ : ℝ) / s₂) ≤ c_bal * ((d₂ : ℝ) / s₂) := by gcongr; exact min_le_right _ _
        _ = ((d₂ : ℝ) / s₂) * (c_bal * 1) := by ring
        _ ≤ ((d₂ : ℝ) / s₂) * (c_bal * Real.log ((d₂ : ℝ) / s₂)) := by gcongr
        _ ≤ ((d₂ : ℝ) / s₂) * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
        _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hlog_lb : m_bal * Real.log ((d₂ : ℝ) / s₂) ≤
        Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
      have hm1 := mul_log_one_add_le_log_one_add_mul hd₂s₂_pos.le hm_bal0.le (min_le_left _ _)
      have hlog_mono := Real.log_le_log hd₂s₂_pos (by linarith : (d₂ : ℝ) / s₂ ≤ 1 + (d₂ : ℝ) / s₂)
      exact (mul_le_mul_of_nonneg_left hlog_mono hm_bal0.le).trans
        (hm1.trans (Real.log_le_log (by positivity) (by linarith)))
    have hpsi12_lb : m_bal * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤ psi s₁ s₂ d₁ d₂ := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hs₁p.le)
      rw [← psiAsymp_def, mul_left_comm] at h1
      exact h1.trans (psiAsymp_le_psi hs₁ hs₁d)
    have hT_le : T ≤ (1 + C_bal) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
      dsimp [T]; linarith [bal_div_le hs₁ hs₂ hbal_hi]
    have hc : c_rate ≤ m_bal / (1 + C_bal) := (min_le_right _ _).trans (min_le_right _ _)
    calc c_rate * min D T ≤ (m_bal / (1 + C_bal)) * T :=
          mul_le_mul hc (min_le_right _ _) (le_min hD_nn hT_nn) (by positivity)
      _ ≤ (m_bal / (1 + C_bal)) * ((1 + C_bal) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))) := by
          gcongr
      _ = m_bal * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
          field_simp [(by linarith : (1 + C_bal) ≠ 0)]
      _ ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ :=
          hpsi12_lb.trans (le_add_of_nonneg_right (psi_nonneg _ _ _ _))
  have hmain_lb : (c_rate / 2) * biRate s₁ s₂ d₁ d₂ ≤ mainRate s₁ s₂ d₁ d₂ := by
    have h1 : c_rate * min D T ≤ mainRate s₁ s₂ d₁ d₂ := by
      rw [mainRate_def]; exact le_min hpsi_lb (le_min hphi12_lb hphi21_lb)
    calc (c_rate / 2) * biRate s₁ s₂ d₁ d₂ ≤ (c_rate / 2) * (2 * min D T) :=
          mul_le_mul_of_nonneg_left hbi_le_two (by positivity)
      _ = c_rate * min D T := by ring
      _ ≤ mainRate s₁ s₂ d₁ d₂ := h1
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Butucea–Ingster Comparison Corollary** (`cor_match_bi`, Corollary 1).
Under $e \le (d_1/s_1) \land (d_2/s_2)$, $\frac{\log\log(d_1/s_1)}{\log(d_2/s_2)} \lor
\frac{\log\log(d_2/s_2)}{\log(d_1/s_1)} \le 1$, and $c_{\mathrm{bal}} s_2 \log(d_2/s_2) \le
s_1 \log(d_1/s_1) \le C_{\mathrm{bal}} s_2 \log(d_2/s_2)$, the minimax separation squared
satisfies $(\mu^*)^2 \asymp \mu_{\mathrm{BI}}^2$ (`biRate`). -/
theorem cor_match_bi {η c_bal C_bal : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc_bal : 0 < c_bal) (hbal_le : c_bal ≤ C_bal) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.exp 1 ≤ min ((d₁ : ℝ) / s₁) ((d₂ : ℝ) / s₂) →
      max (Real.log (Real.log ((d₁ : ℝ) / s₁)) / Real.log ((d₂ : ℝ) / s₂))
          (Real.log (Real.log ((d₂ : ℝ) / s₂)) / Real.log ((d₁ : ℝ) / s₁)) ≤ 1 →
      c_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) ≤ (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) →
      (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤ C_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) →
      c * biRate s₁ s₂ d₁ d₂ ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C * biRate s₁ s₂ d₁ d₂ := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  obtain ⟨c_r, hc_r, C_r, hC_r, hr⟩ := cor_match_bi_mainRate hc_bal hbal_le
  refine ⟨c₀ * c_r, mul_pos hc₀ hc_r, C₀ * C_r, mul_pos hC₀ hC_r, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hexp hlog_max hbal_lo hbal_hi
  obtain ⟨hlo, hhi⟩ := hr hs₁ hs₁d hs₂ hs₂d hexp hlog_max hbal_lo hbal_hi
  exact sandwich_mul hc₀.le hC₀.le (hbounds hs₁ hs₁d hs₂ hs₂d).1 (hbounds hs₁ hs₁d hs₂ hs₂d).2
    hlo hhi

/-- Equivalence of `minimaxSep^2` with the unscaled Butucea–Ingster expression (eq 481, without
the factor of `2` in `\eqref{eq_bi_rate}`). -/
theorem cor_match_bi_eq481 {η c_bal C_bal : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc_bal : 0 < c_bal) (hbal_le : c_bal ≤ C_bal) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.exp 1 ≤ min ((d₁ : ℝ) / s₁) ((d₂ : ℝ) / s₂) →
      max (Real.log (Real.log ((d₁ : ℝ) / s₁)) / Real.log ((d₂ : ℝ) / s₂))
          (Real.log (Real.log ((d₂ : ℝ) / s₂)) / Real.log ((d₁ : ℝ) / s₁)) ≤ 1 →
      c_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) ≤ (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) →
      (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤ C_bal * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) →
      let R := min ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
        ((s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) + (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
      c * R ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C * R := by
  obtain ⟨c, hc0, C, hC0, hbi⟩ := cor_match_bi hη0 hη1 hc_bal hbal_le
  refine ⟨c, hc0, 2 * C, by positivity, fun {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d hexp hlm hbl hbh ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hbi hs₁ hs₁d hs₂ hs₂d hexp hlm hbl hbh
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hT_nn : 0 ≤ (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) +
      (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) := add_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hs₁p).mpr (Nat.cast_le.mpr hs₁d))))
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))))
  obtain ⟨h1, h2⟩ := min_le_biRate_le_two_min
    (D := (d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)) (by positivity) hT_nn
  rw [← biRate_def] at h1 h2
  exact ⟨(mul_le_mul_of_nonneg_left h1 hc0.le).trans hl,
    hu.trans ((mul_le_mul_of_nonneg_left h2 hC0.le).trans_eq (by ring))⟩

/-- Asymptotic Butucea–Ingster recovery (Section 4.1, Assumptions (a) and (b)): along any sequence
with $s_1, s_2, d_1, d_2 \to \infty$, $s_1 = o(d_1)$, $s_2 = o(d_2)$, double-logarithmic ratio
tending to $0$, and $s_1 \log(d_1/s_1) \asymp s_2 \log(d_2/s_2)$, the equivalence
$(\mu^*)^2 \asymp \mu_{\mathrm{BI}}^2$ holds eventually. -/
theorem cor_match_bi_asymptotic {η c_bal C_bal : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc_bal : 0 < c_bal) (hbal_le : c_bal ≤ C_bal) {s₁ s₂ d₁ d₂ : ℕ → ℕ}
    (hs₁_top : Tendsto s₁ atTop atTop) (hs₂_top : Tendsto s₂ atTop atTop)
    (hd₁_top : Tendsto d₁ atTop atTop) (hd₂_top : Tendsto d₂ atTop atTop)
    (hs₁_o : Tendsto (fun n ↦ (s₁ n : ℝ) / d₁ n) atTop (𝓝 0))
    (hs₂_o : Tendsto (fun n ↦ (s₂ n : ℝ) / d₂ n) atTop (𝓝 0))
    (ha : Tendsto (fun n ↦ max
        (Real.log (Real.log ((d₁ n : ℝ) / s₁ n)) / Real.log ((d₂ n : ℝ) / s₂ n))
        (Real.log (Real.log ((d₂ n : ℝ) / s₂ n)) / Real.log ((d₁ n : ℝ) / s₁ n)))
      atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop,
      c_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) ≤
          (s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) ∧
        (s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) ≤
          C_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      c * biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n) ≤
          minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) ^ 2 ∧
        minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) ^ 2 ≤
          C * biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n) := by
  obtain ⟨c, hc0, C, hC0, hbi⟩ := cor_match_bi hη0 hη1 hc_bal hbal_le
  refine ⟨c, hc0, C, hC0, ?_⟩
  have hexp_inv : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  filter_upwards [hs₁_top.eventually_ge_atTop 1, hs₂_top.eventually_ge_atTop 1,
    hd₁_top.eventually_ge_atTop 1, hd₂_top.eventually_ge_atTop 1,
    hs₁_o.eventually (gt_mem_nhds hexp_inv), hs₂_o.eventually (gt_mem_nhds hexp_inv),
    ha.eventually (gt_mem_nhds zero_lt_one), hb]
    with n hs₁ hs₂ hd₁ hd₂ ho₁ ho₂ ha_n ⟨hb_lo, hb_hi⟩
  have hs₁p : (0 : ℝ) < s₁ n := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ n := Nat.cast_pos.mpr hs₂
  have he₁ : Real.exp 1 * s₁ n ≤ d₁ n :=
    exp_mul_le_of_le_inv_exp le_rfl ((div_lt_iff₀ (Nat.cast_pos.mpr hd₁)).mp ho₁).le
      (Nat.cast_nonneg _)
  have he₂ : Real.exp 1 * s₂ n ≤ d₂ n :=
    exp_mul_le_of_le_inv_exp le_rfl ((div_lt_iff₀ (Nat.cast_pos.mpr hd₂)).mp ho₂).le
      (Nat.cast_nonneg _)
  have hs₁d : s₁ n ≤ d₁ n := by
    exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₁ n : ℝ) ≤ d₁ n)
  have hs₂d : s₂ n ≤ d₂ n := by
    exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₂ n : ℝ) ≤ d₂ n)
  exact hbi hs₁ hs₁d hs₂ hs₂d
    (le_min ((le_div_iff₀ hs₁p).mpr he₁) ((le_div_iff₀ hs₂p).mpr he₂))
    ha_n.le hb_lo hb_hi

end ButuceaIngsterComparison

/-! ### Section 4.1 & Appendix D.1: Dense Phase Transition Corollary (`cor_pt`) -/
section DensePhaseTransition

/-- Rate-level dense-regime phase transition (Appendix D.1, Proof of Corollary 2):
`mainRate s₁ s₂ d₁ d₂ ≍ s₂⁻¹ log(1 + (d₁ s₂ / s₁^2) log d₂)`. -/
theorem cor_pt_mainRate {c_bar α : ℝ} (hc_bar : 0 < c_bar) (hα : 0 < α) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ},
        1 ≤ s₁ → (s₁ : ℝ) ≤ c₁ * d₁ → 1 ≤ s₂ → (s₂ : ℝ) ≤ c₂ * d₂ →
        c_bar * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        (s₂ : ℝ) ^ (2 + α) ≤ d₂ →
        c * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) ≤
          mainRate s₁ s₂ d₁ d₂ ∧
        mainRate s₁ s₂ d₁ d₂ ≤
          C * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) := by
  let bar_c : ℝ := min c_bar ((2 * Real.exp 1) ^ (-4 : ℝ))
  have hbar_pos : 0 < bar_c := lt_min hc_bar (by positivity)
  obtain ⟨C_rate, hCrate1, c', hc'0, _, hdense⟩ := lem_simplify_dense_allrates_rates hbar_pos
  let c₁ : ℝ := min c' (Real.exp 1)⁻¹
  let M : ℝ := max 1 bar_c⁻¹
  let c_phi : ℝ := Real.log (1 + M) / M
  have hM1 : 1 ≤ M := le_max_left _ _
  have hcphi0 : 0 < c_phi := div_pos (Real.log_pos (by linarith)) (zero_lt_one.trans_le hM1)
  let c_pt : ℝ := min ((1 + α) / (2 + α)) (c_phi * (α / (2 + α)))
  refine ⟨c₁, lt_min hc'0 (by positivity), c₁, lt_min hc'0 (by positivity),
    c_pt, lt_min (by positivity) (mul_pos hcphi0 (by positivity)),
    3 * C_rate, by positivity, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁c hs₂ hs₂c hbar_ineq he12 hpow
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hs₁_c' : (s₁ : ℝ) ≤ c' * d₁ :=
    hs₁c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hs₂_c' : (s₂ : ℝ) ≤ c' * d₂ :=
    hs₂c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have he_d₁ := exp_mul_le_of_le_inv_exp (min_le_right c' (Real.exp 1)⁻¹) hs₁c (Nat.cast_nonneg d₁)
  have he_d₂ := exp_mul_le_of_le_inv_exp (min_le_right c' (Real.exp 1)⁻¹) hs₂c (Nat.cast_nonneg d₂)
  have hs₂d : s₂ ≤ d₂ := by exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₂ : ℝ) ≤ d₂)
  have hd₂ : 1 ≤ d₂ := hs₂.trans hs₂d
  have hbar_dense : bar_c * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c_bar _)
      (Nat.cast_nonneg d₁)) (Nat.cast_nonneg s₂)).trans hbar_ineq
  have hrate := (hdense hs₁ hs₂ hs₁_c' hs₂_c' hbar_dense he12).1
  let R : ℝ := (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)
  have hlogd₂_nn : 0 ≤ Real.log d₂ := Real.log_nonneg (by exact_mod_cast hd₂)
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [mul_nonneg (by positivity :
      0 ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) hlogd₂_nn]))
  obtain ⟨hlog_ratio1, hlog_ratio2⟩ := log_div_ge_rpow_ratio hs₂ hd₂ hα hpow
  have hlog_d₂s₂_le : Real.log ((d₂ : ℝ) / s₂) ≤ Real.log d₂ :=
    Real.log_le_log (by positivity) (div_le_self (by positivity) (by exact_mod_cast hs₂))
  have hlog_d₂s₂_nn : 0 ≤ Real.log ((d₂ : ℝ) / s₂) :=
    Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))
  have hpos_arg : 0 < 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) :=
    by linarith [mul_nonneg (by positivity : 0 ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) hlog_d₂s₂_nn]
  have hpsi21_ub : psi s₂ s₁ d₂ d₁ ≤ 3 * R := by
    have h3 := psi_le_three_mul_psiAsymp (s₂ := s₁) (d₂ := d₁) hs₂ he_d₂
    have hasymp : psiAsymp s₂ s₁ d₂ d₁ ≤ R := by
      rw [psiAsymp_def]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_arg (by gcongr))
        (by positivity)
    linarith
  have hpsi21_lb : (1 + α) / (2 + α) * R ≤ psi s₂ s₁ d₂ d₁ := by
    have hconc := mul_log_one_add_le_log_one_add_mul
      (x := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) (c := (1 + α) / (2 + α))
      (mul_nonneg (by positivity) hlogd₂_nn) (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith))
    have hlog_lb : (1 + α) / (2 + α) *
          Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤
        Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
      refine hconc.trans (Real.log_le_log (by linarith [mul_nonneg (div_nonneg (by linarith :
        0 ≤ (1 + α)) (by linarith : 0 ≤ 2 + α)) (mul_nonneg (by positivity :
        0 ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) hlogd₂_nn)]) ?_)
      have hm := mul_le_mul_of_nonneg_left hlog_ratio1
        (by positivity : 0 ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hs₂p.le)
    calc (1 + α) / (2 + α) * R = (s₂ : ℝ)⁻¹ * ((1 + α) / (2 + α) *
            Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) := by dsimp [R]; ring
      _ ≤ psiAsymp s₂ s₁ d₂ d₁ := by rwa [psiAsymp_def]
      _ ≤ psi s₂ s₁ d₂ d₁ := psiAsymp_le_psi hs₂ hs₂d
  have hR_le_phi12 : (α / (2 + α)) * R ≤ phi s₁ s₂ d₁ d₂ := by
    have hR1 : R ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂ := by
      calc R ≤ (s₂ : ℝ)⁻¹ * ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) :=
            mul_le_mul_of_nonneg_left (log_one_add_le_self (mul_nonneg (by positivity) hlogd₂_nn))
              (by positivity)
        _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂ := by field_simp [hs₂p.ne']
    have hphi12_lb : α / (2 + α) * Real.log d₂ ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
      hlog_ratio2.trans (Real.log_le_log (by positivity) (by linarith))
    rw [phi_def]
    calc α / (2 + α) * R ≤ α / (2 + α) * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂) := by gcongr
      _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (α / (2 + α) * Real.log d₂) := by ring
      _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
  have hphi21_ge : c_phi * phi s₁ s₂ d₁ d₂ ≤ phi s₂ s₁ d₂ d₁ := by
    have hd1_le : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ M := by
      have h1 : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ (bar_c * s₂)⁻¹ := by
        rw [div_le_iff₀ (sq_pos_of_pos hs₁p)]
        have hm := mul_le_mul_of_nonneg_left hbar_dense (inv_nonneg.mpr (mul_pos hbar_pos hs₂p).le)
        calc (d₁ : ℝ) = (bar_c * s₂)⁻¹ * (bar_c * d₁ * s₂) := by
              field_simp [hbar_pos.ne', hs₂p.ne']
          _ ≤ (bar_c * s₂)⁻¹ * (s₁ : ℝ) ^ 2 := hm
      have h2 : (bar_c * s₂)⁻¹ ≤ bar_c⁻¹ := by
        rw [mul_inv]; exact mul_le_of_le_one_right (inv_nonneg.mpr hbar_pos.le)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hs₂))
      exact h1.trans (h2.trans (le_max_right _ _))
    have hconc := mul_log_one_add_le_log_one_add_mul (x := M) (by positivity)
      (by positivity : 0 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 / M)
      ((div_le_one (zero_lt_one.trans_le hM1)).mpr hd1_le)
    rw [div_mul_cancel₀ _ (zero_lt_one.trans_le hM1).ne'] at hconc
    have hlog_ge :
        c_phi * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) :=
      calc c_phi * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2)
          = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 / M * Real.log (1 + M) := by dsimp [c_phi]; ring
        _ ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := hconc
    rw [phi_def, phi_def]
    calc c_phi * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
        ≤ c_phi * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
          gcongr; exact log_one_add_le_self (by positivity)
      _ = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * (c_phi * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2)) := by ring
      _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by gcongr
  have hmain_lb : c_pt * R ≤ mainRate s₁ s₂ d₁ d₂ := by
    have h1 : c_pt * R ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hR_nn).trans
        (hpsi21_lb.trans (le_add_of_nonneg_left (psi_nonneg _ _ _ _)))
    have hc_m : c_phi ≤ 1 := (div_le_one (zero_lt_one.trans_le hM1)).mpr
      (log_one_add_le_self (zero_le_one.trans hM1))
    have h2 : c_pt * R ≤ phi s₁ s₂ d₁ d₂ :=
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (mul_le_of_le_one_left (by positivity) hc_m)) hR_nn).trans hR_le_phi12
    have h3 : c_pt * R ≤ phi s₂ s₁ d₂ d₁ := by
      calc c_pt * R ≤ (c_phi * (α / (2 + α))) * R :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hR_nn
        _ = c_phi * (α / (2 + α) * R) := by ring
        _ ≤ phi s₂ s₁ d₂ d₁ := (mul_le_mul_of_nonneg_left hR_le_phi12 hcphi0.le).trans hphi21_ge
    rw [mainRate_def]; exact le_min h1 (le_min h2 h3)
  have hmain_ub : mainRate s₁ s₂ d₁ d₂ ≤ 3 * C_rate * R := by
    have h1 : mainRate s₁ s₂ d₁ d₂ ≤
        min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
      rw [mainRate_def]; exact min_le_min le_rfl (min_le_left _ _)
    calc mainRate s₁ s₂ d₁ d₂
        ≤ C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := h1.trans hrate
      _ ≤ C_rate * psi s₂ s₁ d₂ d₁ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hCrate1)
      _ ≤ C_rate * (3 * R) := mul_le_mul_of_nonneg_left hpsi21_ub (zero_le_one.trans hCrate1)
      _ = 3 * C_rate * R := by ring
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Dense-Regime Phase Transition Corollary** (`cor_pt`, Corollary 2).
When $s_1^2 \ge \bar{c} d_1 s_2$, $s_j \le c_j d_j$, $d_1/s_1 \ge e \log(d_2/s_2)$, and
$d_2 \ge s_2^{2+\alpha}$, the minimax separation squared satisfies
$(\mu^*)^2 \asymp s_2^{-1} \log(1 + \frac{d_1 s_2}{s_1^2} \log d_2)$ (`\eqref{eq_pt}`). -/
theorem cor_pt {η c_bar α : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc_bar : 0 < c_bar) (hα : 0 < α) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ},
        1 ≤ s₁ → (s₁ : ℝ) ≤ c₁ * d₁ → 1 ≤ s₂ → (s₂ : ℝ) ≤ c₂ * d₂ →
        c_bar * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        (s₂ : ℝ) ^ (2 + α) ≤ d₂ →
        c * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) ≤
          minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤
          C * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  obtain ⟨c₁₀, hc₁0, c₂₀, hc₂0, c_r, hc_r, C_r, hC_r, hpt⟩ := cor_pt_mainRate hc_bar hα
  let c₁ : ℝ := min c₁₀ (Real.exp 1)⁻¹
  let c₂ : ℝ := min c₂₀ (Real.exp 1)⁻¹
  refine ⟨c₁, lt_min hc₁0 (by positivity), c₂, lt_min hc₂0 (by positivity),
    c₀ * c_r, mul_pos hc₀ hc_r, C₀ * C_r, mul_pos hC₀ hC_r, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁c hs₂ hs₂c hbar_ineq he12 hpow
  have hs₁c' : (s₁ : ℝ) ≤ c₁₀ * d₁ :=
    hs₁c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hs₂c' : (s₂ : ℝ) ≤ c₂₀ * d₂ :=
    hs₂c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have he_d₁ := exp_mul_le_of_le_inv_exp (min_le_right c₁₀ _) hs₁c (Nat.cast_nonneg _)
  have he_d₂ := exp_mul_le_of_le_inv_exp (min_le_right c₂₀ _) hs₂c (Nat.cast_nonneg _)
  have hs₁d : s₁ ≤ d₁ := by exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₁ : ℝ) ≤ d₁)
  have hs₂d : s₂ ≤ d₂ := by exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₂ : ℝ) ≤ d₂)
  obtain ⟨hlo, hhi⟩ := hpt hs₁ hs₁c' hs₂ hs₂c' hbar_ineq he12 hpow
  exact sandwich_mul hc₀.le hC₀.le (hbounds hs₁ hs₁d hs₂ hs₂d).1 (hbounds hs₁ hs₁d hs₂ hs₂d).2
    hlo hhi

/-- Linearized branch of `\eqref{eq_pt}` above the threshold $s_1^2 \ge d_1 s_2 \log d_2$
(Section 4.1, paragraph following Corollary 2):
$\log 2 \cdot \frac{d_1}{s_1^2} \log d_2 \le s_2^{-1} \log(1 + \frac{d_1 s_2}{s_1^2} \log d_2)
\le \frac{d_1}{s_1^2} \log d_2$. -/
theorem cor_pt_linear_branch {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₂ : 1 ≤ d₂)
    (hhi : (d₁ : ℝ) * s₂ * Real.log d₂ ≤ (s₁ : ℝ) ^ 2) :
    Real.log 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤
        (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ∧
      (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤
        (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂ := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hlogd₂_nn : 0 ≤ Real.log d₂ := Real.log_nonneg (by exact_mod_cast hd₂)
  let x : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) hlogd₂_nn
  have hx1 : x ≤ 1 := by
    dsimp [x]; rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hs₁p)]; exact hhi
  have hconc : x * Real.log 2 ≤ Real.log (1 + x) := by
    simpa [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] using
      mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one hx0 hx1
  have hdiv_x : (s₂ : ℝ)⁻¹ * x = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂ := by
    dsimp [x]; field_simp [hs₂p.ne', hs₁p.ne']
  refine ⟨?_, ?_⟩
  · calc Real.log 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂)
        = (s₂ : ℝ)⁻¹ * (x * Real.log 2) := by rw [← hdiv_x]; ring
      _ ≤ (s₂ : ℝ)⁻¹ * Real.log (1 + x) := mul_le_mul_of_nonneg_left hconc (by positivity)
  · calc (s₂ : ℝ)⁻¹ * Real.log (1 + x) ≤ (s₂ : ℝ)⁻¹ * x :=
          mul_le_mul_of_nonneg_left (log_one_add_le_self hx0) (by positivity)
      _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂ := hdiv_x

/-- Logarithmic branch of `\eqref{eq_pt}` below the threshold $s_1^2 \le d_1 s_2 \log d_2$
(Section 4.1, phase transition at $s_1^2 \asymp d_1 s_2 \log d_2$). -/
theorem cor_pt_log_branch {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hlo : (s₁ : ℝ) ^ 2 ≤ (d₁ : ℝ) * s₂ * Real.log d₂) :
    (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤
        (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ∧
      (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤
        (s₂ : ℝ)⁻¹ *
          (Real.log 2 + Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂)) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  let x : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log d₂
  have hx1 : 1 ≤ x := by
    dsimp [x]; rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hs₁p)]; exact hlo
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos (by linarith)) (by positivity), ?_⟩
  have h2x : 1 + x ≤ 2 * x := by linarith
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_log (by linarith) h2x).trans_eq (Real.log_mul two_pos.ne' hx_pos.ne'))
    (by positivity)

end DensePhaseTransition

end Papers.arxiv_2605_09569
