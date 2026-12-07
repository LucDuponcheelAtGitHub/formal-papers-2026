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

public import Papers.arxiv_2605_09569.Comparison
public import Papers.arxiv_2605_09569.MainTheorem
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Imbalanced Submatrix Regimes and Suboptimality of the Classical Rate

Formalizes Section 4.2 and the Corollary 3 proof in Appendix D.1 of `arXiv:2605.09569v2` under
standard Lean axioms.

## Main declarations

- `cor_simplify_newregime_mainRate`, `cor_simplify_newregime`: Corollary 3 proving `minimaxSep^2
  ≍ log(d₁) / √s₁` when `s₁ = s₂^2`,
  `d₁ = d₂^2`, `2 ≤ d₁`, and `s₁^(2 + α) ≤ d₁`.
- `cor_simplify_newregime_imbalanced`: asymptotic violation
  `s₂ log(d₂/s₂) / (s₁ log(d₁/s₁)) → 0` of Butucea–Ingster balancedness under `s₁ = s₂^2` and
  `d₁ = d₂^2`.
- `cor_suboptimal_regime`: Corollary 4 proving
  `minimaxSep^2 ≍ (d₁ / s₁^2) log d₂` when `d₁ s₂ log d₂ < s₁^2`.
- `cor_suboptimal_violates_bi_balance`: proof of `\eqref{eq_suboptimal_implication}` showing that
  `d₁ s₂ log d₂ < s₁^2` is incompatible with `s₁ log(d₁/s₁) ≍ s₂ log(d₂/s₂)` when `s₁ = o(d₁)`
  and `s₂ = o(d₂)`.
- `prop_suboptimal`: Proposition 3 establishing
  `minimaxSep / √biRate → 0` in the suboptimal imbalanced regime.
- `prop_suboptimal_witness`, `prop_suboptimal_instantiated`: explicit polynomial parameter
  sequence jointly satisfying all hypotheses of `prop_suboptimal` and realizing
  `minimaxSep / √biRate → 0`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 4.2
(`cor_simplify_newregime`, `cor_suboptimal_regime`, `eq_suboptimal_implication`,
`prop_suboptimal`) and Appendix D.1 (Proof of Corollary 3).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open Filter
open scoped Topology

/-! ### Logarithmic and Combinatorial Helpers for Imbalanced Regimes -/
section Helpers

private lemma sandwich_mul {a b c C R c₀ C₀ : ℝ} (hc₀ : 0 ≤ c₀) (hC₀ : 0 ≤ C₀)
    (h1 : c₀ * b ≤ a) (h2 : a ≤ C₀ * b) (hlo : c * R ≤ b) (hhi : b ≤ C * R) :
    (c₀ * c) * R ≤ a ∧ a ≤ (C₀ * C) * R :=
  ⟨(mul_le_mul_of_nonneg_left hlo hc₀).trans' (by rw [mul_assoc]) |>.trans h1,
    h2.trans ((mul_le_mul_of_nonneg_left hhi hC₀).trans_eq (by ring))⟩

private lemma exp_mul_le_of_le_inv_exp {s d : ℕ} {c : ℝ} (hc : c ≤ (Real.exp 1)⁻¹)
    (h : (s : ℝ) ≤ c * d) (hd : (0 : ℝ) ≤ d) : Real.exp 1 * s ≤ d :=
  (le_inv_mul_iff₀ (Real.exp_pos 1)).mp (h.trans (mul_le_mul_of_nonneg_right hc hd))

private lemma one_le_log_exp_mul {d : ℕ} (hd : 1 ≤ d) : 1 ≤ Real.log (Real.exp 1 * d) := by
  simpa using Real.log_le_log (Real.exp_pos 1)
    (le_mul_of_one_le_right (Real.exp_pos 1).le (by exact_mod_cast hd))

private lemma log_div_ge_rpow_ratio_sq {a b : ℕ} {α : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hα : 0 < α) (hpow : (a : ℝ) ^ (2 + α) ≤ b) :
    α / (2 + α) * Real.log b ≤ Real.log ((b : ℝ) / (a : ℝ) ^ 2) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h2α : 0 < 2 + α := by linarith
  have hlog_pow : (2 + α) * Real.log a ≤ Real.log b := by
    simpa [Real.log_rpow ha0] using Real.log_le_log (Real.rpow_pos_of_pos ha0 _) hpow
  have hcb : α / (2 + α) * Real.log b = Real.log b - 2 * (2 + α)⁻¹ * Real.log b := by
    field_simp [h2α.ne']; ring
  rw [Real.log_div hb0.ne' (sq_pos_of_pos ha0).ne', Real.log_pow, Nat.cast_ofNat, hcb]
  have h1 : Real.log a ≤ (2 + α)⁻¹ * Real.log b := by
    rw [← div_eq_inv_mul, le_div_iff₀ h2α]; linarith
  linarith

private lemma log_exp_mul_choose_le_two_mul_log_exp_div {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    Real.log (Real.exp 1 * (d.choose s : ℝ)) ≤ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (hs.trans hsd)
  have hds : (1 : ℝ) ≤ (d : ℝ) / s := (one_le_div hs0).mpr (Nat.cast_le.mpr hsd)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d / s) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hd0 hs0).ne', Real.log_exp]
    linarith [Real.log_nonneg hds]
  have h1 := log_exp_mul_choose_le hs hsd
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hd0 hs0).ne', Real.log_exp] at *
  nlinarith [mul_le_mul hlog_ge1 hs1 zero_le_one (by positivity)]

private lemma log_exp_mul_choose_le_four_log {s d d₁ : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    (hd : d ≤ d₁) (hd₁4 : 4 ≤ d₁) :
    Real.log (Real.exp 1 * (d.choose s : ℝ)) ≤ 4 * (s : ℝ) * Real.log d₁ := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (hs.trans hsd)
  have hd₁p : (0 : ℝ) < d₁ := by positivity
  have h1 := log_exp_mul_choose_le_two_mul_log_exp_div hs hsd
  have hdiv : Real.exp 1 * d / s ≤ Real.exp 1 * d₁ :=
    (div_le_self (by positivity) hs1).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Real.exp_pos 1).le)
  have he_d1 : Real.log (Real.exp 1 * d₁) ≤ 2 * Real.log d₁ := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hd1_4r : (4 : ℝ) ≤ d₁ := by exact_mod_cast hd₁4
    have hlog1 : 1 ≤ Real.log d₁ := by
      simpa using Real.log_le_log (Real.exp_pos 1) (he4.trans hd1_4r)
    rw [Real.log_mul (Real.exp_pos 1).ne' hd₁p.ne', Real.log_exp]; linarith
  have h2 : Real.log (Real.exp 1 * d / s) ≤ 2 * Real.log d₁ :=
    (Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hd0) hs0) hdiv).trans he_d1
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (s : ℝ))]

private lemma le_of_rpow_two_add {a b : ℕ} {α : ℝ} (ha : 1 ≤ a) (hα : 0 < α)
    (h : (a : ℝ) ^ (2 + α) ≤ b) : (a : ℝ) ^ 2 ≤ b ∧ a ≤ b := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ^ 2 ≤ b :=
    ((Real.rpow_two _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith))).trans h
  exact ⟨h2, by exact_mod_cast (le_self_pow₀ ha1 (by norm_num)).trans h2⟩

private lemma log_rpow_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h := log_rpow_le_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h; linarith

end Helpers

/-! ### Section 4.2 & Appendix D.1: Imbalanced Submatrix Rate (`cor_simplify_newregime`) -/
section QuadraticImbalance

/-- Rate-level simplification in the imbalanced quadratic regime $s_1 = s_2^2$, $d_1 = d_2^2$,
$d_1 \ge s_1^{2+\alpha}$ (Appendix D.1, Proof of Corollary 3):
`mainRate s₁ s₂ d₁ d₂ ≍ log(d₁) / √s₁`. -/
theorem cor_simplify_newregime_mainRate {α : ℝ} (hα : 0 < α) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₂ → s₁ = s₂ ^ 2 → d₁ = d₂ ^ 2 → 2 ≤ d₁ → (s₁ : ℝ) ^ (2 + α) ≤ d₁ →
      c * (Real.log d₁ / √(s₁ : ℝ)) ≤ mainRate s₁ s₂ d₁ d₂ ∧
        mainRate s₁ s₂ d₁ d₂ ≤ C * (Real.log d₁ / √(s₁ : ℝ)) := by
  let r_α : ℝ := α / (2 + α)
  have hrα0 : 0 < r_α := by positivity
  refine ⟨r_α / 2, by positivity, 8, by positivity, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₂ hs₁_eq hd₁_eq hd₁_2 hpow
  have hs₁ : 1 ≤ s₁ := hs₁_eq ▸ one_le_pow₀ hs₂
  have hd₂_2 : 2 ≤ d₂ := by
    by_contra hlt; push Not at hlt
    have : d₂ ≤ 1 := by omega
    rw [hd₁_eq, sq] at hd₁_2; nlinarith
  have hd₁_4 : 4 ≤ d₁ := by rw [hd₁_eq]; nlinarith
  have hd₁p : (0 : ℝ) < d₁ := by positivity
  have hd₂p : (0 : ℝ) < d₂ := by positivity
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hs₁1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast hs₁
  have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hs1_cast : (s₁ : ℝ) = (s₂ : ℝ) ^ 2 := by exact_mod_cast hs₁_eq
  have hd1_cast : (d₁ : ℝ) = (d₂ : ℝ) ^ 2 := by exact_mod_cast hd₁_eq
  have hsqrt_s1 : √(s₁ : ℝ) = s₂ := by rw [hs1_cast, Real.sqrt_sq hs₂p.le]
  have hlog_d1_eq : Real.log d₁ = 2 * Real.log d₂ := by rw [hd1_cast, Real.log_pow, Nat.cast_ofNat]
  have hlog_d1_ge1 : 1 ≤ Real.log d₁ := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hd1_4r : (4 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_4
    simpa using Real.log_le_log (Real.exp_pos 1) (he4.trans hd1_4r)
  have hpow₂ : (s₂ : ℝ) ^ (2 + α) ≤ d₂ := by
    have hsq : ((s₂ : ℝ) ^ (2 + α)) ^ 2 ≤ (d₂ : ℝ) ^ 2 := by
      calc ((s₂ : ℝ) ^ (2 + α)) ^ 2 = ((s₂ : ℝ) ^ 2) ^ (2 + α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), mul_comm]
        _ = (s₁ : ℝ) ^ (2 + α) := by rw [hs1_cast]
        _ ≤ d₁ := hpow
        _ = (d₂ : ℝ) ^ 2 := hd1_cast
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hd₂p.le] at hrt
  obtain ⟨hs₁_sq_le, hs₁d⟩ := le_of_rpow_two_add hs₁ hα hpow
  obtain ⟨hs₂_sq_le, hs₂d⟩ := le_of_rpow_two_add hs₂ hα hpow₂
  have hlog_ratio_1 := log_div_ge_rpow_ratio_sq hs₁ (hs₁.trans hs₁d) hα hpow
  have hlog_ratio_2 := log_div_ge_rpow_ratio_sq hs₂ (hs₂.trans hs₂d) hα hpow₂
  have hd1_4r : (4 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_4
  have hpsi12_ub : psi s₁ s₂ d₁ d₂ ≤ 3 * (Real.log d₁ / √(s₁ : ℝ)) := by
    have hch := log_exp_mul_choose_le_four_log hs₁ hs₁d le_rfl hd₁_4
    have hch_nn : 0 ≤ Real.log (Real.exp 1 * d₁.choose s₁) :=
      zero_le_one.trans (one_le_log_exp_mul (Nat.choose_pos hs₁d))
    have hlog_sq : Real.log d₁ ≤ 2 * d₂ := by
      rw [hlog_d1_eq]; linarith [Real.log_le_sub_one_of_pos hd₂p]
    have harg : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) ≤
        (d₁ : ℝ) ^ 3 := by
      have h1 : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) ≤ 8 * d₁ := by
        calc (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)
            = (d₂ : ℝ) / s₁ * Real.log (Real.exp 1 * d₁.choose s₁) := by rw [hs1_cast]
          _ ≤ (d₂ : ℝ) / s₁ * (4 * s₁ * Real.log d₁) := by gcongr
          _ = 4 * d₂ * Real.log d₁ := by field_simp [hs₁p.ne']
          _ ≤ 4 * d₂ * (2 * d₂) := by gcongr
          _ = 8 * (d₂ : ℝ) ^ 2 := by ring
          _ = 8 * d₁ := by rw [← hd1_cast]
      have h16 : (16 : ℝ) ≤ (d₁ : ℝ) ^ 2 := by nlinarith
      calc 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)
          ≤ 1 + 8 * d₁ := by linarith
        _ ≤ d₁ + 8 * d₁ := by linarith
        _ = 9 * d₁ := by ring
        _ ≤ (d₁ : ℝ) ^ 2 * d₁ := by gcongr; linarith
        _ = (d₁ : ℝ) ^ 3 := by ring
    have hlog : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)) ≤
        3 * Real.log d₁ :=
      (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) harg).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
    have hs1_ge_sqrt : √(s₁ : ℝ) ≤ s₁ := by
      rw [hsqrt_s1, hs1_cast]; exact le_self_pow₀ hs₂1 (by norm_num)
    rw [psi_def]
    calc (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
            Real.log (Real.exp 1 * d₁.choose s₁))
        ≤ (s₁ : ℝ)⁻¹ * (3 * Real.log d₁) := by gcongr
      _ = 3 * (Real.log d₁ / s₁) := by ring
      _ ≤ 3 * (Real.log d₁ / √(s₁ : ℝ)) := by gcongr
  have hpsi21_ub : psi s₂ s₁ d₂ d₁ ≤ 5 * (Real.log d₁ / √(s₁ : ℝ)) := by
    have hd₂d₁ : d₂ ≤ d₁ := by rw [hd₁_eq]; exact Nat.le_self_pow (by norm_num) _
    have hch := log_exp_mul_choose_le_four_log hs₂ hs₂d hd₂d₁ hd₁_4
    have hch_nn : 0 ≤ Real.log (Real.exp 1 * d₂.choose s₂) :=
      zero_le_one.trans (one_le_log_exp_mul (Nat.choose_pos hs₂d))
    have hs₂_le_d₁ : (s₂ : ℝ) ≤ d₁ := (Nat.cast_le.mpr hs₂d).trans (by exact_mod_cast hd₂d₁)
    have hlog_le : Real.log d₁ ≤ d₁ := by linarith [Real.log_le_sub_one_of_pos hd₁p]
    have hdiv_le : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ d₁ := div_le_self hd₁p.le (one_le_pow₀ hs₁1)
    have h1 : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
        4 * (d₁ : ℝ) ^ 3 := by
      calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)
          ≤ d₁ * (4 * s₂ * Real.log d₁) := by gcongr
        _ ≤ d₁ * (4 * d₁ * d₁) := by gcongr
        _ = 4 * (d₁ : ℝ) ^ 3 := by ring
    have harg : 1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
        (d₁ : ℝ) ^ 5 := by
      have hd1_3 : (1 : ℝ) ≤ (d₁ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have hd1_2 : (5 : ℝ) ≤ (d₁ : ℝ) ^ 2 := by nlinarith
      calc 1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)
          ≤ 1 + 4 * (d₁ : ℝ) ^ 3 := by linarith
        _ ≤ (d₁ : ℝ) ^ 3 + 4 * (d₁ : ℝ) ^ 3 := by linarith
        _ = 5 * (d₁ : ℝ) ^ 3 := by ring
        _ ≤ (d₁ : ℝ) ^ 2 * (d₁ : ℝ) ^ 3 := by gcongr
        _ = (d₁ : ℝ) ^ 5 := by ring
    have hlog : Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)) ≤
        5 * Real.log d₁ :=
      (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) harg).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
    rw [psi_def, hsqrt_s1]
    calc (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
            Real.log (Real.exp 1 * d₂.choose s₂))
        ≤ (s₂ : ℝ)⁻¹ * (5 * Real.log d₁) := by gcongr
      _ = 5 * (Real.log d₁ / s₂) := by ring
  have hmain_ub : mainRate s₁ s₂ d₁ d₂ ≤ 8 * (Real.log d₁ / √(s₁ : ℝ)) := by
    rw [mainRate_def]; exact (min_le_left _ _).trans (by linarith)
  have hlog_div_le : Real.log d₁ / √(s₁ : ℝ) ≤ Real.log d₁ :=
    div_le_self (by linarith) (Real.one_le_sqrt.mpr hs₁1)
  have hlog_div_nn : 0 ≤ Real.log d₁ / √(s₁ : ℝ) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hpsi21_lb : r_α * (Real.log d₁ / √(s₁ : ℝ)) ≤ psi s₂ s₁ d₂ d₁ := by
    have h1 := div_log_one_add_le_psi (s₂ := s₁) (d₂ := d₁) hs₂d
    have h2 : r_α * Real.log d₁ ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) :=
      hlog_ratio_1.trans (Real.log_le_log (by positivity) (by linarith))
    rw [hsqrt_s1]
    calc r_α * (Real.log d₁ / s₂) = (s₂ : ℝ)⁻¹ * (r_α * Real.log d₁) := by ring
      _ ≤ (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by gcongr
      _ ≤ psi s₂ s₁ d₂ d₁ := h1
  have hphi12_lb : (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤ phi s₁ s₂ d₁ d₂ := by
    have hd1s1 : 1 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hs₁_sq_le
    have hlog : (r_α / 2) * Real.log d₁ ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
      have : r_α * Real.log d₂ = (r_α / 2) * Real.log d₁ := by rw [hlog_d1_eq]; ring
      exact this ▸ (hlog_ratio_2.trans (Real.log_le_log (by positivity) (by linarith)))
    have hlog_nn : 0 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [phi_def]
    calc (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤ (r_α / 2) * Real.log d₁ := by gcongr
      _ ≤ 1 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by linarith
      _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
  have hphi21_lb : (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤ phi s₂ s₁ d₂ d₁ := by
    have hd2s2 : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hs₂_sq_le
    have hlog : r_α * Real.log d₁ ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) :=
      hlog_ratio_1.trans (Real.log_le_log (by positivity) (by linarith))
    have hhalf : (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤ r_α * Real.log d₁ :=
      (mul_le_mul_of_nonneg_right (by linarith : r_α / 2 ≤ r_α) hlog_div_nn).trans (by gcongr)
    have hlog_nn : 0 ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [phi_def]
    calc (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ))
        ≤ 1 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by linarith
      _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by gcongr
  have hmain_lb : (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤ mainRate s₁ s₂ d₁ d₂ := by
    have hpsi_both : (r_α / 2) * (Real.log d₁ / √(s₁ : ℝ)) ≤
        psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ :=
      (mul_le_mul_of_nonneg_right (by linarith) hlog_div_nn).trans
        (hpsi21_lb.trans (le_add_of_nonneg_left (psi_nonneg _ _ _ _)))
    rw [mainRate_def]; exact le_min hpsi_both (le_min hphi12_lb hphi21_lb)
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Imbalanced Submatrix Rate Corollary** (`cor_simplify_newregime`, Corollary 3).
Under $s_1 = s_2^2$, $d_1 = d_2^2$ with non-degenerate dimension $2 \le d_1$, and
$d_1 \ge s_1^{2+\alpha}$, the minimax separation squared satisfies
$(\mu^*)^2 \asymp \log(d_1)/\sqrt{s_1}$ (`\eqref{eq_newregime_rate}`). -/
theorem cor_simplify_newregime {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : 0 < α) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₂ → s₁ = s₂ ^ 2 → d₁ = d₂ ^ 2 → 2 ≤ d₁ → (s₁ : ℝ) ^ (2 + α) ≤ d₁ →
      c * (Real.log d₁ / √(s₁ : ℝ)) ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C * (Real.log d₁ / √(s₁ : ℝ)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  obtain ⟨c_r, hc_r, C_r, hC_r, hr⟩ := cor_simplify_newregime_mainRate hα
  refine ⟨c₀ * c_r, mul_pos hc₀ hc_r, C₀ * C_r, mul_pos hC₀ hC_r, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₂ hs₁_eq hd₁_eq hd₁_2 hpow
  have hs₁ : 1 ≤ s₁ := hs₁_eq ▸ one_le_pow₀ hs₂
  have hd₂p : (0 : ℝ) < d₂ := by
    have : 1 ≤ d₂ := by
      by_contra h0; push Not at h0
      have : d₂ = 0 := by omega
      rw [hd₁_eq, this] at hd₁_2; norm_num at hd₁_2
    exact Nat.cast_pos.mpr this
  have hs1_cast : (s₁ : ℝ) = (s₂ : ℝ) ^ 2 := by exact_mod_cast hs₁_eq
  have hd1_cast : (d₁ : ℝ) = (d₂ : ℝ) ^ 2 := by exact_mod_cast hd₁_eq
  have hpow₂ : (s₂ : ℝ) ^ (2 + α) ≤ d₂ := by
    have hsq : ((s₂ : ℝ) ^ (2 + α)) ^ 2 ≤ (d₂ : ℝ) ^ 2 := by
      calc ((s₂ : ℝ) ^ (2 + α)) ^ 2 = ((s₂ : ℝ) ^ 2) ^ (2 + α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), mul_comm]
        _ = (s₁ : ℝ) ^ (2 + α) := by rw [hs1_cast]
        _ ≤ d₁ := hpow
        _ = (d₂ : ℝ) ^ 2 := hd1_cast
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hd₂p.le] at hrt
  have hs₁d : s₁ ≤ d₁ := (le_of_rpow_two_add hs₁ hα hpow).2
  have hs₂d : s₂ ≤ d₂ := (le_of_rpow_two_add hs₂ hα hpow₂).2
  obtain ⟨hlo, hhi⟩ := hr hs₂ hs₁_eq hd₁_eq hd₁_2 hpow
  exact sandwich_mul hc₀.le hC₀.le (hbounds hs₁ hs₁d hs₂ hs₂d).1 (hbounds hs₁ hs₁d hs₂ hs₂d).2
    hlo hhi

/-- Asymptotic balancedness violation in Corollary 3 (Section 4.2, paragraph after
`cor_simplify_newregime`): when $s_1(n) = s_2(n)^2$, $d_1(n) = d_2(n)^2$, $s_2(n) \to \infty$,
and $s_2(n) < d_2(n)$ eventually, we have
$\frac{s_2(n) \log(d_2(n)/s_2(n))}{s_1(n) \log(d_1(n)/s_1(n))} \to 0$. -/
theorem cor_simplify_newregime_imbalanced {s₁ s₂ d₁ d₂ : ℕ → ℕ}
    (hs₂_top : Tendsto s₂ atTop atTop)
    (hs₁_eq : ∀ᶠ n in atTop, s₁ n = s₂ n ^ 2)
    (hd₁_eq : ∀ᶠ n in atTop, d₁ n = d₂ n ^ 2)
    (hlt : ∀ᶠ n in atTop, s₂ n < d₂ n) :
    Tendsto (fun n ↦ ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) /
      ((s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (2 * (s₂ n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hs₂_top).const_mul_atTop zero_lt_two)
  refine hinv.congr' ?_
  filter_upwards [hs₂_top.eventually_ge_atTop 1, hs₁_eq, hd₁_eq, hlt] with n hs₂ hs₁n hd₁n hlt_n
  have hs₂p : (0 : ℝ) < s₂ n := Nat.cast_pos.mpr hs₂
  have hlog_pos : 0 < Real.log ((d₂ n : ℝ) / s₂ n) :=
    Real.log_pos ((one_lt_div hs₂p).mpr (Nat.cast_lt.mpr hlt_n))
  have hs1c : (s₁ n : ℝ) = (s₂ n : ℝ) ^ 2 := by exact_mod_cast hs₁n
  have hd1c : (d₁ n : ℝ) = (d₂ n : ℝ) ^ 2 := by exact_mod_cast hd₁n
  have hquot : (d₁ n : ℝ) / s₁ n = ((d₂ n : ℝ) / s₂ n) ^ 2 := by
    rw [hs1c, hd1c, div_pow]
  rw [hquot, hs1c, Real.log_pow, Nat.cast_ofNat]
  field_simp [hs₂p.ne', hlog_pos.ne']

end QuadraticImbalance

/-! ### Section 4.2: Suboptimal Regime and Proposition 3 -/
section SuboptimalRegime

/-- **Suboptimal Regime Rate Corollary** (`cor_suboptimal_regime`, Corollary 4).
Under the hypotheses of `cor_pt` strengthened to $s_1^2 > d_1 s_2 \log(d_2)$, the minimax
separation squared satisfies $(\mu^*)^2 \asymp \frac{d_1}{s_1^2} \log(d_2)$
(`\eqref{eq_suboptimal_regime}`). -/
theorem cor_suboptimal_regime {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : 0 < α) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ},
        1 ≤ s₁ → (s₁ : ℝ) ≤ c₁ * d₁ → 1 ≤ s₂ → (s₂ : ℝ) ≤ c₂ * d₂ →
        (d₁ : ℝ) * s₂ * Real.log d₂ < (s₁ : ℝ) ^ 2 →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        (s₂ : ℝ) ^ (2 + α) ≤ d₂ →
        c * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂) ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
          minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log d₂) := by
  obtain ⟨c₁, hc₁0, c₂₀, hc₂0, c, hc0, C, hC0, hpt⟩ :=
    cor_pt hη0 hη1 (by norm_num : (0 : ℝ) < 1) hα
  let c₂ : ℝ := min c₂₀ (Real.exp 1)⁻¹
  refine ⟨c₁, hc₁0, c₂, lt_min hc₂0 (by positivity), c * Real.log 2,
    mul_pos hc0 (Real.log_pos one_lt_two), C, hC0, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁c hs₂ hs₂c hstrict he12 hpow
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hs₂_c₂₀ : (s₂ : ℝ) ≤ c₂₀ * d₂ :=
    hs₂c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have he_d₂ := exp_mul_le_of_le_inv_exp (min_le_right c₂₀ (Real.exp 1)⁻¹) hs₂c (Nat.cast_nonneg d₂)
  have hd₂ : 1 ≤ d₂ := by
    exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ d₂)
  have hd₂_e : Real.exp 1 ≤ d₂ :=
    ((le_div_iff₀ hs₂p).mpr he_d₂).trans (div_le_self (by positivity) (by exact_mod_cast hs₂))
  have hlog_d₂_ge1 : 1 ≤ Real.log d₂ := by simpa using Real.log_le_log (Real.exp_pos 1) hd₂_e
  have hdense : 1 * (d₁ : ℝ) * s₂ ≤ (s₁ : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_d₂_ge1 (by positivity : 0 ≤ (d₁ : ℝ) * s₂)]
  obtain ⟨hlb, hub⟩ := hpt hs₁ hs₁c hs₂ hs₂_c₂₀ hdense he12 hpow
  obtain ⟨hlin_lo, hlin_hi⟩ := cor_pt_linear_branch hs₁ hs₂ hd₂ hstrict.le
  exact ⟨(mul_le_mul_of_nonneg_left hlin_lo hc0.le).trans' (by ring_nf; rfl) |>.trans hlb,
    hub.trans (mul_le_mul_of_nonneg_left hlin_hi hC0.le)⟩

/-- Incompatibility of $s_1^2 > d_1 s_2 \log d_2$ with Butucea–Ingster Assumption (b)
(Section 4.2, `\eqref{eq_suboptimal_implication}`, L519–528): no asymptotic sequence with
$s_1, s_2, d_1, d_2 \to \infty$ and $s_1 = o(d_1)$, $s_2 = o(d_2)$ can satisfy both
$d_1 s_2 \log d_2 < s_1^2$ and $s_1 \log(d_1/s_1) \asymp s_2 \log(d_2/s_2)$. -/
theorem cor_suboptimal_violates_bi_balance {c_bal C_bal : ℝ}
    (hc_bal : 0 < c_bal) (hC_bal : 0 < C_bal) {s₁ s₂ d₁ d₂ : ℕ → ℕ}
    (hs₁_top : Tendsto s₁ atTop atTop) (hs₂_top : Tendsto s₂ atTop atTop)
    (hd₁_top : Tendsto d₁ atTop atTop) (hd₂_top : Tendsto d₂ atTop atTop)
    (hs₁_o : Tendsto (fun n ↦ (s₁ n : ℝ) / d₁ n) atTop (𝓝 0))
    (hs₂_o : Tendsto (fun n ↦ (s₂ n : ℝ) / d₂ n) atTop (𝓝 0))
    (hstrict : ∀ᶠ n in atTop, (d₁ n : ℝ) * s₂ n * Real.log (d₂ n) < (s₁ n : ℝ) ^ 2)
    (hbal : ∀ᶠ n in atTop,
      c_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) ≤
          (s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) ∧
        (s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) ≤
          C_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))) : False := by
  let K : ℝ := C_bal ^ 2 / c_bal
  have hK : 0 < K := by positivity
  have hexp_inv : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hs₁_top.eventually_ge_atTop 1, hs₂_top.eventually_ge_atTop 1,
      hd₁_top.eventually_ge_atTop 1, hd₂_top.eventually_ge_atTop 1,
      hs₁_o.eventually (gt_mem_nhds (lt_min hexp_inv (inv_pos.mpr hK))),
      hs₂_o.eventually (gt_mem_nhds hexp_inv), hstrict, hbal]
      with n hs₁ hs₂ hd₁ hd₂ ho₁ ho₂ hstr ⟨hb_lo, hb_hi⟩
    have hs₁p : (0 : ℝ) < s₁ n := Nat.cast_pos.mpr hs₁
    have hs₂p : (0 : ℝ) < s₂ n := Nat.cast_pos.mpr hs₂
    have hd₁p : (0 : ℝ) < d₁ n := Nat.cast_pos.mpr hd₁
    have hd₂p : (0 : ℝ) < d₂ n := Nat.cast_pos.mpr hd₂
    have he₁ : Real.exp 1 ≤ (d₁ n : ℝ) / s₁ n := (le_div_iff₀ hs₁p).mpr
      (exp_mul_le_of_le_inv_exp le_rfl
        ((div_lt_iff₀ hd₁p).mp (ho₁.trans_le (min_le_left _ _))).le hd₁p.le)
    have he₂ : Real.exp 1 ≤ (d₂ n : ℝ) / s₂ n := (le_div_iff₀ hs₂p).mpr
      (exp_mul_le_of_le_inv_exp le_rfl ((div_lt_iff₀ hd₂p).mp ho₂).le hd₂p.le)
    have hL₁ : 1 ≤ Real.log ((d₁ n : ℝ) / s₁ n) := by
      simpa using Real.log_le_log (Real.exp_pos 1) he₁
    have hL₂ : 1 ≤ Real.log ((d₂ n : ℝ) / s₂ n) := by
      simpa using Real.log_le_log (Real.exp_pos 1) he₂
    have hL₂_le : Real.log ((d₂ n : ℝ) / s₂ n) ≤ Real.log (d₂ n) :=
      Real.log_le_log (by positivity) (div_le_self hd₂p.le (by exact_mod_cast hs₂))
    have hstr' : (d₁ n : ℝ) * s₂ n * Real.log ((d₂ n : ℝ) / s₂ n) < (s₁ n : ℝ) ^ 2 :=
      lt_of_le_of_lt (by gcongr) hstr
    have hsq_hi : ((s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n)) ^ 2 ≤
        (C_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb_hi 2
    have hchain : (d₁ n : ℝ) * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) *
        Real.log ((d₁ n : ℝ) / s₁ n) ^ 2 <
        C_bal ^ 2 * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) ^ 2 := by
      calc (d₁ n : ℝ) * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) *
              Real.log ((d₁ n : ℝ) / s₁ n) ^ 2
          = ((d₁ n : ℝ) * s₂ n * Real.log ((d₂ n : ℝ) / s₂ n)) *
              Real.log ((d₁ n : ℝ) / s₁ n) ^ 2 := by ring
        _ < (s₁ n : ℝ) ^ 2 * Real.log ((d₁ n : ℝ) / s₁ n) ^ 2 := by gcongr
        _ = ((s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n)) ^ 2 := by ring
        _ ≤ (C_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))) ^ 2 := hsq_hi
        _ = C_bal ^ 2 * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) ^ 2 := by ring
    have hs₂L₂_pos : 0 < (s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n) := by positivity
    have hcancel : (d₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) ^ 2 <
        C_bal ^ 2 * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) := by
      nlinarith
    have hupper : C_bal ^ 2 * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n)) ≤
        K * ((s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n)) := by
      dsimp [K]
      have hm := mul_le_mul_of_nonneg_left hb_lo (by positivity : 0 ≤ C_bal ^ 2 / c_bal)
      calc C_bal ^ 2 * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))
          = (C_bal ^ 2 / c_bal) * (c_bal * ((s₂ n : ℝ) * Real.log ((d₂ n : ℝ) / s₂ n))) := by
            field_simp [hc_bal.ne']
        _ ≤ (C_bal ^ 2 / c_bal) * ((s₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n)) := hm
    have hd1_lt : (d₁ n : ℝ) * Real.log ((d₁ n : ℝ) / s₁ n) < K * s₁ n := by
      have hpos : 0 < Real.log ((d₁ n : ℝ) / s₁ n) := zero_lt_one.trans_le hL₁
      nlinarith
    have ho₁_K : K * (s₁ n : ℝ) < d₁ n := by
      have h1 : (s₁ n : ℝ) / d₁ n < K⁻¹ := ho₁.trans_le (min_le_right _ _)
      have h2 := (div_lt_iff₀ hd₁p).mp h1
      have hm := mul_lt_mul_of_pos_left h2 hK
      rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hm
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact hN N le_rfl

/-- **Suboptimality of the Butucea–Ingster Rate** (`prop_suboptimal`, Proposition 3).
In an asymptotic sequence satisfying the hypotheses of `cor_suboptimal_regime` together with
$s_1 = o(d_1)$, $s_2 = o(d_2)$, and $\log(d_2) = o(s_2^\alpha)$, we have
$\mu^* / \mu_{\mathrm{BI}} \to 0$. -/
theorem prop_suboptimal {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : 0 < α)
    {s₁ s₂ d₁ d₂ : ℕ → ℕ}
    (hs₁_top : Tendsto s₁ atTop atTop) (hs₂_top : Tendsto s₂ atTop atTop)
    (hd₁_top : Tendsto d₁ atTop atTop) (hd₂_top : Tendsto d₂ atTop atTop)
    (hs₁_o : Tendsto (fun n ↦ (s₁ n : ℝ) / d₁ n) atTop (𝓝 0))
    (hs₂_o : Tendsto (fun n ↦ (s₂ n : ℝ) / d₂ n) atTop (𝓝 0))
    (hstrict : ∀ᶠ n in atTop, (d₁ n : ℝ) * s₂ n * Real.log (d₂ n) < (s₁ n : ℝ) ^ 2)
    (he12 : ∀ᶠ n in atTop, Real.exp 1 * Real.log ((d₂ n : ℝ) / s₂ n) ≤ (d₁ n : ℝ) / s₁ n)
    (hpow : ∀ᶠ n in atTop, (s₂ n : ℝ) ^ (2 + α) ≤ d₂ n)
    (hlog_o : Tendsto (fun n ↦ Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α) atTop (𝓝 0)) :
    Tendsto (fun n ↦ minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) /
      √(biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n))) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁0, c₂, hc₂0, _, _, C, hC0, hcor4⟩ := cor_suboptimal_regime hη0 hη1 hα
  have ev_s1 : ∀ᶠ n in atTop, 1 ≤ s₁ n := hs₁_top.eventually_ge_atTop 1
  have ev_s2 : ∀ᶠ n in atTop, 1 ≤ s₂ n := hs₂_top.eventually_ge_atTop 1
  have ev_d1 : ∀ᶠ n in atTop, 1 ≤ d₁ n := hd₁_top.eventually_ge_atTop 1
  have ev_d2 : ∀ᶠ n in atTop, 2 ≤ d₂ n := hd₂_top.eventually_ge_atTop 2
  have hexp_inv : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have ev_sc1 : ∀ᶠ n in atTop, (s₁ n : ℝ) ≤ min c₁ (Real.exp 1)⁻¹ * d₁ n := by
    filter_upwards [hs₁_o.eventually (gt_mem_nhds (lt_min hc₁0 hexp_inv)), ev_d1] with n hn hd1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hd1)).mp hn |>.le
  have ev_sc2 : ∀ᶠ n in atTop, (s₂ n : ℝ) ≤ min c₂ (Real.exp 1)⁻¹ * d₂ n := by
    filter_upwards [hs₂_o.eventually (gt_mem_nhds (lt_min hc₂0 hexp_inv)), ev_d2] with n hn hd2
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hn |>.le
  have hratio_d1s1 : Tendsto (fun n ↦ (d₁ n : ℝ) / s₁ n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    have hev : ∀ᶠ n in atTop, B ≤ (d₁ n : ℝ) / s₁ n := by
      filter_upwards [hs₁_o.eventually (gt_mem_nhds (inv_pos.mpr (by positivity : 0 < max B 1))),
        ev_s1, ev_d1] with n hn hs1 hd1
      have hdiv_pos : 0 < (s₁ n : ℝ) / d₁ n :=
        div_pos (Nat.cast_pos.mpr hs1) (Nat.cast_pos.mpr hd1)
      exact (le_max_left B 1).trans ((by simpa [inv_div] using inv_strictAnti₀ hdiv_pos hn :
        max B 1 < (d₁ n : ℝ) / s₁ n).le)
    exact Filter.eventually_atTop.mp hev
  have hlog_inv_tendsto : Tendsto (fun n ↦ (2 * Real.log ((d₁ n : ℝ) / s₁ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((Real.tendsto_log_atTop.comp hratio_d1s1).const_mul_atTop (by norm_num))
  have hbound_tendsto : Tendsto (fun n ↦ C * (Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α +
      (2 * Real.log ((d₁ n : ℝ) / s₁ n))⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (hlog_o.add hlog_inv_tendsto).const_mul C
  have hsq_tendsto : Tendsto (fun n ↦ minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) ^ 2 /
      biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · filter_upwards [ev_sc1, ev_sc2, ev_d1, ev_d2] with n hsc1 hsc2 _ _
      have he_d1 := exp_mul_le_of_le_inv_exp (min_le_right c₁ _) hsc1 (Nat.cast_nonneg _)
      have he_d2 := exp_mul_le_of_le_inv_exp (min_le_right c₂ _) hsc2 (Nat.cast_nonneg _)
      have hs1d : s₁ n ≤ d₁ n := by
        exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₁ n : ℝ) ≤ d₁ n)
      have hs2d : s₂ n ≤ d₂ n := by
        exact_mod_cast (by nlinarith [Real.exp_one_gt_d9] : (s₂ n : ℝ) ≤ d₂ n)
      exact div_nonneg (sq_nonneg _) (biRate_nonneg hs1d hs2d)
    · filter_upwards [ev_s1, ev_s2, ev_d1, ev_d2, ev_sc1, ev_sc2, hstrict, he12, hpow]
        with n hs1 hs2 hd1 hd2 hsc1 hsc2 hstr he hpw
      have hs1p : (0 : ℝ) < s₁ n := Nat.cast_pos.mpr hs1
      have hs2p : (0 : ℝ) < s₂ n := Nat.cast_pos.mpr hs2
      have hd1p : (0 : ℝ) < d₁ n := Nat.cast_pos.mpr hd1
      have hd2p : (0 : ℝ) < d₂ n := Nat.cast_pos.mpr (by omega)
      have hsc1' : (s₁ n : ℝ) ≤ c₁ * d₁ n :=
        hsc1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd1p.le)
      have hsc2' : (s₂ n : ℝ) ≤ c₂ * d₂ n :=
        hsc2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd2p.le)
      have he_d1 : Real.exp 1 ≤ (d₁ n : ℝ) / s₁ n := (le_div_iff₀ hs1p).mpr
        (exp_mul_le_of_le_inv_exp (min_le_right c₁ _) hsc1 hd1p.le)
      have he_d2 : Real.exp 1 ≤ (d₂ n : ℝ) / s₂ n := (le_div_iff₀ hs2p).mpr
        (exp_mul_le_of_le_inv_exp (min_le_right c₂ _) hsc2 hd2p.le)
      have hL₁ : 1 ≤ Real.log ((d₁ n : ℝ) / s₁ n) := by
        simpa using Real.log_le_log (Real.exp_pos 1) he_d1
      have hL₂ : 1 ≤ Real.log ((d₂ n : ℝ) / s₂ n) := by
        simpa using Real.log_le_log (Real.exp_pos 1) he_d2
      have hmu_sq := (hcor4 hs1 hsc1' hs2 hsc2' hstr he hpw).2
      let B₁ : ℝ := (d₁ n : ℝ) * d₂ n / ((s₁ n : ℝ) ^ 2 * (s₂ n : ℝ) ^ 2)
      let B₂ : ℝ := 2 * ((s₂ n : ℝ)⁻¹ * Real.log ((d₁ n : ℝ) / s₁ n) +
        (s₁ n : ℝ)⁻¹ * Real.log ((d₂ n : ℝ) / s₂ n))
      have hbi_pos : 0 < biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n) := by
        rw [biRate_def]; exact lt_min (by positivity) (by positivity)
      have hlog_nn : 0 ≤ Real.log (d₂ n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d₂ n))
      have hrat₁ : (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / B₁ ≤
          Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α := by
        have hB1_lb : (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * (s₂ n : ℝ) ^ α ≤ B₁ := by
          have hpow' :
              (s₂ n : ℝ) ^ (2 + α) / (s₂ n : ℝ) ^ 2 ≤ (d₂ n : ℝ) / (s₂ n : ℝ) ^ 2 := by gcongr
          have hrpow : (s₂ n : ℝ) ^ α ≤ (d₂ n : ℝ) / (s₂ n : ℝ) ^ 2 := hpow'.trans_eq' (by
            rw [Real.rpow_add hs2p, Real.rpow_two]; field_simp [hs2p.ne'])
          calc (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * (s₂ n : ℝ) ^ α
              ≤ (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * ((d₂ n : ℝ) / (s₂ n : ℝ) ^ 2) := by gcongr
            _ = B₁ := by dsimp [B₁]; ring
        calc (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / B₁
            ≤ (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) /
                ((d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * (s₂ n : ℝ) ^ α) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hB1_lb
          _ = Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α := by
              field_simp [hd1p.ne', hs1p.ne']
      have hrat₂ : (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / B₂ ≤
          (2 * Real.log ((d₁ n : ℝ) / s₁ n))⁻¹ := by
        have hnum_lt :
            (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) ≤ (s₂ n : ℝ)⁻¹ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hs1p)]
          have hm := mul_le_mul_of_nonneg_right hstr.le (inv_nonneg.mpr hs2p.le)
          calc (d₁ n : ℝ) * Real.log (d₂ n : ℝ)
              = ((d₁ n : ℝ) * s₂ n * Real.log (d₂ n : ℝ)) * (s₂ n : ℝ)⁻¹ := by
                field_simp [hs2p.ne']
            _ ≤ (s₁ n : ℝ) ^ 2 * (s₂ n : ℝ)⁻¹ := hm
            _ = (s₂ n : ℝ)⁻¹ * (s₁ n : ℝ) ^ 2 := by ring
        have hden_ge : 2 * ((s₂ n : ℝ)⁻¹ * Real.log ((d₁ n : ℝ) / s₁ n)) ≤ B₂ := by
          dsimp [B₂]
          linarith [show 0 ≤ (s₁ n : ℝ)⁻¹ * Real.log ((d₂ n : ℝ) / s₂ n) by positivity]
        calc (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / B₂
            ≤ (s₂ n : ℝ)⁻¹ / (2 * ((s₂ n : ℝ)⁻¹ * Real.log ((d₁ n : ℝ) / s₁ n))) :=
              div_le_div₀ (by positivity) hnum_lt (by positivity) hden_ge
          _ = (2 * Real.log ((d₁ n : ℝ) / s₁ n))⁻¹ := by field_simp [hs2p.ne']
      have hdiv_le : minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) ^ 2 /
          biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n) ≤
          C * ((d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / min B₁ B₂) := by
        rw [← mul_div_assoc]
        exact (div_le_div_of_nonneg_right hmu_sq hbi_pos.le).trans_eq (by rw [biRate_def])
      have hmin_div : (d₁ n : ℝ) / (s₁ n : ℝ) ^ 2 * Real.log (d₂ n : ℝ) / min B₁ B₂ ≤
          Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α + (2 * Real.log ((d₁ n : ℝ) / s₁ n))⁻¹ := by
        rcases min_cases B₁ B₂ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hrat₁.trans (le_add_of_nonneg_right (by positivity))
        · rw [hm]; exact hrat₂.trans (le_add_of_nonneg_left (by positivity))
      exact hdiv_le.trans (mul_le_mul_of_nonneg_left hmin_div hC0.le)
  have hsqrt_tendsto : Tendsto (fun n ↦ √(minimaxSep η (s₁ n) (s₂ n) (d₁ n) (d₂ n) ^ 2 /
      biRate (s₁ n) (s₂ n) (d₁ n) (d₂ n))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  refine hsqrt_tendsto.congr fun n ↦ ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (minimaxSep_nonneg _ _ _ _ _)]

/-- **Non-Vacuity Witness for Proposition 3** (`prop_suboptimal_witness`).
Exhibits the concrete sequence $s_1(n) = (n+2)^3$, $s_2(n) = n+2$, $d_1(n) = (n+2)^4$,
$d_2(n) = (n+2)^3$ with $\alpha = 1$, proving every hypothesis of `prop_suboptimal` holds. -/
theorem prop_suboptimal_witness :
    let s₁ : ℕ → ℕ := fun n ↦ (n + 2) ^ 3
    let s₂ : ℕ → ℕ := fun n ↦ n + 2
    let d₁ : ℕ → ℕ := fun n ↦ (n + 2) ^ 4
    let d₂ : ℕ → ℕ := fun n ↦ (n + 2) ^ 3
    let α : ℝ := 1
    (0 < α) ∧
      Tendsto s₁ atTop atTop ∧ Tendsto s₂ atTop atTop ∧
      Tendsto d₁ atTop atTop ∧ Tendsto d₂ atTop atTop ∧
      Tendsto (fun n ↦ (s₁ n : ℝ) / d₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (s₂ n : ℝ) / d₂ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (d₁ n : ℝ) * s₂ n * Real.log (d₂ n) < (s₁ n : ℝ) ^ 2) ∧
      (∀ᶠ n in atTop, Real.exp 1 * Real.log ((d₂ n : ℝ) / s₂ n) ≤ (d₁ n : ℝ) / s₁ n) ∧
      (∀ᶠ n in atTop, (s₂ n : ℝ) ^ (2 + α) ≤ d₂ n) ∧
      Tendsto (fun n ↦ Real.log (d₂ n : ℝ) / (s₂ n : ℝ) ^ α) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hbase_nat : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hs1_nat : Tendsto (fun n : ℕ ↦ (n + 2) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hbase_nat
  have hd1_nat : Tendsto (fun n : ℕ ↦ (n + 2) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hbase_nat
  have hinv_base : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbase
  have hinv_sq : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hbase)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (((n + 2 : ℕ) ^ 3 : ℕ) : ℝ) /
      ((n + 2 : ℕ) : ℝ) ^ (1 : ℝ)) atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hbase)
    have hupper : Tendsto (fun n : ℕ ↦ 6 / √(n + 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (hinv_sqrt.const_mul 6).congr fun n ↦ by
        simp [div_eq_mul_inv, Real.sqrt_eq_rpow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hn : (1 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 1 ≤ n + 2)
      push_cast
      exact div_nonneg (Real.log_nonneg (one_le_pow₀ hn)) (by positivity)
    · have hn : (0 : ℝ) < n + 2 := by positivity
      have hlog3 : Real.log ((n + 2 : ℝ) ^ 3) = 3 * Real.log (n + 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]
      have hsqrt := log_rpow_le_two_mul_sqrt hn
      push_cast; rw [Real.rpow_one, hlog3]
      calc 3 * Real.log (n + 2 : ℝ) / (n + 2 : ℝ)
          ≤ 3 * (2 * √(n + 2 : ℝ)) / (n + 2 : ℝ) := by gcongr
        _ = 6 / √(n + 2 : ℝ) := by
            rw [div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne']
            nlinarith [Real.mul_self_sqrt hn.le]
  refine ⟨by norm_num, hs1_nat, hbase_nat, hd1_nat, hs1_nat, ?_, ?_, ?_, ?_, ?_, hlog_div⟩
  · exact hinv_base.congr fun n ↦ by
      have hn0 : (n + 2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0]
  · exact hinv_sq.congr fun n ↦ by
      have hn0 : (n + 2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0]
  · filter_upwards [eventually_ge_atTop 200] with n hn
    have hn0 : (0 : ℝ) < n + 2 := by positivity
    have hlog3 : Real.log ((n + 2 : ℝ) ^ 3) = 3 * Real.log (n + 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have h1 := log_rpow_le_two_mul_sqrt hn0
    have h14 : (14 : ℝ) ≤ √(n + 2 : ℝ) := by rw [Real.le_sqrt' (by norm_num)]; norm_cast; omega
    have hsq : √(n + 2 : ℝ) * √(n + 2 : ℝ) = n + 2 := Real.mul_self_sqrt hn0.le
    have h3log : 3 * Real.log (n + 2 : ℝ) < n + 2 := by nlinarith
    push_cast; rw [hlog3]
    calc (n + 2 : ℝ) ^ 4 * (n + 2 : ℝ) * (3 * Real.log (n + 2 : ℝ))
        = (n + 2 : ℝ) ^ 5 * (3 * Real.log (n + 2 : ℝ)) := by ring
      _ < (n + 2 : ℝ) ^ 5 * (n + 2 : ℝ) := by gcongr
      _ = ((n + 2 : ℝ) ^ 3) ^ 2 := by ring
  · filter_upwards [eventually_ge_atTop 200] with n hn
    have hn0 : (0 : ℝ) < n + 2 := by positivity
    have hn1 : (1 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hlog_nn : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg hn1
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h1 := log_rpow_le_two_mul_sqrt hn0
    have h14 : (14 : ℝ) ≤ √(n + 2 : ℝ) := by rw [Real.le_sqrt' (by norm_num)]; norm_cast; omega
    have hsq : √(n + 2 : ℝ) * √(n + 2 : ℝ) = n + 2 := Real.mul_self_sqrt hn0.le
    have h6 : Real.exp 1 * (2 * Real.log (n + 2 : ℝ)) ≤ 12 * √(n + 2 : ℝ) := by
      calc Real.exp 1 * (2 * Real.log (n + 2 : ℝ))
          ≤ 3 * (2 * Real.log (n + 2 : ℝ)) := by gcongr
        _ ≤ 3 * (2 * (2 * √(n + 2 : ℝ))) := by gcongr
        _ = 12 * √(n + 2 : ℝ) := by ring
    push_cast
    have hdiv2 : (n + 2 : ℝ) ^ 3 / (n + 2) = (n + 2 : ℝ) ^ 2 := by field_simp [hn0.ne']
    have hdiv1 : (n + 2 : ℝ) ^ 4 / (n + 2) ^ 3 = n + 2 := by field_simp [hn0.ne']
    rw [hdiv2, hdiv1, Real.log_pow, Nat.cast_ofNat]; nlinarith
  · exact Eventually.of_forall fun n ↦ by
      push_cast
      rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Unconditional instantiation of `prop_suboptimal` on the concrete sequence of
`prop_suboptimal_witness`: for every $\eta \in (0, 1)$,
$\mu^*(\eta, (n+2)^3, n+2, (n+2)^4, (n+2)^3) / \mu_{\mathrm{BI}} \to 0$. -/
theorem prop_suboptimal_instantiated {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Tendsto (fun n : ℕ ↦
      minimaxSep η ((n + 2) ^ 3) (n + 2) ((n + 2) ^ 4) ((n + 2) ^ 3) /
        √(biRate ((n + 2) ^ 3) (n + 2) ((n + 2) ^ 4) ((n + 2) ^ 3)))
      atTop (𝓝 0) := by
  obtain ⟨hα, hs₁, hs₂, hd₁, hd₂, ho₁, ho₂, hstr, he12, hpow, hlog⟩ := prop_suboptimal_witness
  exact prop_suboptimal hη0 hη1 hα hs₁ hs₂ hd₁ hd₂ ho₁ ho₂ hstr he12 hpow hlog

end SuboptimalRegime

end Papers.arxiv_2605_09569
