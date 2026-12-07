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

public import Papers.arxiv_2605_09569.MainTheorem
public import Papers.arxiv_2605_09569.Model
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Single-Row ($s_1 = 1$) Multiple-Testing Regimes and Vector-Case Reduction ($s_1 \asymp d_1$)

Formalizes Section 4.3, Section 4.4, and Appendix D.2 of `arXiv:2605.09569v2` under standard
Lean axioms.

## Main declarations

- Section 4.3 (`s1_one_row1_sparse_cond`, `s1_one_row1_rate`, `s1_one_row1_eq626`,
  `s1_one_row2_rate`, `s1_one_row3_rate`, `s1_one_deltaC_risk_le`, `s1_d1_one_deltaA_risk_le`,
  `s1_one_row1_test_risk`, `s1_one_row2_test_risk`, `s1_one_row3_test_risk`): all three separation
  regimes of Table 1 at `s₁ = 1`, scan-rate degeneracy at eq 626, and
  optimal risk guarantees for both columns of Table 2 via
  `deltaC`, `deltaA`, `maxTruncChiSqTest₁`, and `maxLinTest₁`.
- Section 4.4 (`vector_case_dense_rows`, `vector_case_dense_cols`, `vector_case_s1_d1_one`,
  `colMean_sufficient_statistic`, `matrixNormalPDFReal_colConst_div`,
  `matrixNormalPDFReal_constSubmatrix_univ_div`): sparse vector minimax rates when
  `s₁ ≍ d₁` or `s₂ ≍ d₂` (specializing to `s₁ = d₁ = 1`), together with the distributional
  independence/Gaussianity and Fisher–Neyman likelihood-ratio factorization of the column-mean
  statistic at `s₁ = d₁`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 4.3
(`subsubsec_s1=1`, `table_s1=1`, `table_comparison_tests_s1=1`, eq 626), Section 4.4
(`subsec_vector_case`), and Appendix D.2 (`Case s₁ = 1`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Logarithmic and Combinatorial Helpers -/
section Helpers

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp

private lemma one_le_log_exp_mul {d : ℕ} (hd : 1 ≤ d) : 1 ≤ Real.log (Real.exp 1 * d) := by
  simpa using Real.log_le_log (Real.exp_pos 1)
    (le_mul_of_one_le_right (Real.exp_pos 1).le (by exact_mod_cast hd))

private lemma log_exp_mul_le_self {x : ℝ} (hx : 0 < x) : Real.log (Real.exp 1 * x) ≤ x := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_one_add_ge_half_log_exp_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.log (Real.exp 1 * x) / 2 ≤ Real.log (1 + x) := by
  have hexp : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog := Real.log_le_log (by positivity)
    (by nlinarith [sq_nonneg (x - 1)] : Real.exp 1 * x ≤ (1 + x) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma log_exp_mul_one_add_le {d₁ : ℕ} (hd₁ : 1 ≤ d₁) :
    Real.log (Real.exp 1 * d₁) / 2 ≤ Real.log (1 + (d₁ : ℝ)) ∧
      Real.log (1 + (d₁ : ℝ)) ≤ Real.log (Real.exp 1 * d₁) := by
  have hd1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact ⟨log_one_add_ge_half_log_exp_mul hd1, Real.log_le_log (by positivity) (by nlinarith)⟩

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

private lemma sq_le_two_mul_of_le_log_exp {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hle : (s : ℝ) ≤ Real.log (Real.exp 1 * d)) : (s : ℝ) ^ 2 ≤ 2 * d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let t : ℝ := (s : ℝ) - 1
  have ht_log : t ≤ Real.log d := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hd0.ne', Real.log_exp] at hle; dsimp [t]; linarith
  have hexp_t : Real.exp t ≤ d := (Real.exp_le_exp.mpr ht_log).trans_eq (Real.exp_log hd0)
  have hsum := Real.sum_le_exp_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs) : 0 ≤ t) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hsq : (s : ℝ) ^ 2 = (1 + t) ^ 2 := by dsimp [t]; ring
  nlinarith

end Helpers

/-! ### Section 4.3: Special Case $s_1 = 1$ (Table 1, Table 2, eq 626, and Appendix D.2) -/
section CaseS1One

private lemma psi12_s1_one (s₂ d₁ d₂ : ℕ) :
    psi 1 s₂ d₁ d₂ = Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by
  rw [psi_def]; simp

private lemma phi21_s1_one_equiv {s₂ d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) / 2 ≤ phi s₂ 1 d₂ d₁ ∧
      phi s₂ 1 d₂ d₁ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
  obtain ⟨hlo, hhi⟩ := log_exp_mul_one_add_le hd₁
  rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]
  exact ⟨by nlinarith [show (0 : ℝ) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 by positivity], by gcongr⟩

/-- Automatic effective-sparsity condition in Row 1 of Table 1 (Section 4.3, L623):
whenever $s_2 \le \log(e d_1)$ and $s_2 \le d_2$, we automatically have
$s_2^2 \le d_2 \log(e d_1)$. -/
theorem s1_one_row1_sparse_cond {s₂ d₁ d₂ : ℕ} (hs₂d : s₂ ≤ d₂)
    (hrow1 : (s₂ : ℝ) ≤ Real.log (Real.exp 1 * d₁)) :
    (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) := by
  calc (s₂ : ℝ) ^ 2 = (s₂ : ℝ) * s₂ := sq (s₂ : ℝ)
    _ ≤ (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) :=
        mul_le_mul (Nat.cast_le.mpr hs₂d) hrow1 (Nat.cast_nonneg s₂) (Nat.cast_nonneg d₂)

private lemma row1_rate_equiv {s₂ d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hrow1 : (s₂ : ℝ) ≤ Real.log (Real.exp 1 * d₁)) :
    (1 / 8 : ℝ) * (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) ≤
        mainRate 1 s₂ d₁ d₂ ∧
      mainRate 1 s₂ d₁ d₂ ≤
        (Real.log 3 + 3) *
          (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) := by
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hd₁1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd₂s₂ : (1 : ℝ) ≤ (d₂ : ℝ) / s₂ := (one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d)
  have hlog_ed₁ : 1 ≤ Real.log (Real.exp 1 * d₁) := one_le_log_exp_mul hd₁
  have hu : 1 ≤ Real.log (Real.exp 1 * d₁) / s₂ := (one_le_div hs₂p).mpr hrow1
  have hlog_ed₂ : 1 ≤ Real.log (Real.exp 1 * d₂ / s₂) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hd₂s₂]
  let R₁ : ℝ := Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂
  have hpsi12_ub : psi 1 s₂ d₁ d₂ ≤ R₁ := by
    rw [psi12_s1_one]
    let u : ℝ := Real.log (Real.exp 1 * d₁) / s₂
    have hprod_ge1 : 1 ≤ (d₂ : ℝ) / s₂ * u := one_le_mul_of_one_le_of_one_le hd₂s₂ hu
    have harg : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) ≤
        (Real.exp 1 * d₂ / s₂) * u := by
      have he2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) = (d₂ : ℝ) / s₂ * u by
        dsimp [u]; ring]
      calc 1 + (d₂ : ℝ) / s₂ * u ≤ 2 * ((d₂ : ℝ) / s₂ * u) := by linarith
        _ ≤ Real.exp 1 * ((d₂ : ℝ) / s₂ * u) := by gcongr
        _ = (Real.exp 1 * d₂ / s₂) * u := by ring
    have hlog_u : Real.log u ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu)]
    calc Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁))
        ≤ Real.log ((Real.exp 1 * d₂ / s₂) * u) := Real.log_le_log (by positivity) harg
      _ = Real.log (Real.exp 1 * d₂ / s₂) + Real.log u :=
          Real.log_mul (by positivity) (zero_lt_one.trans_le hu).ne'
      _ ≤ R₁ := by dsimp [R₁]; linarith
  have hpsi12_lb : Real.log (Real.exp 1 * d₂ / s₂) / 2 ≤ psi 1 s₂ d₁ d₂ := by
    rw [psi12_s1_one, mul_div_assoc]
    have h1 : 1 + (d₂ : ℝ) / s₂ ≤
        1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
      have hmul : (d₂ : ℝ) / s₂ ≤ (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) :=
        le_mul_of_one_le_right (by positivity) hu
      linarith [show (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) =
        (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) by ring]
    exact (log_one_add_ge_half_log_exp_mul hd₂s₂).trans (Real.log_le_log (by positivity) h1)
  have hpsi21_ub : psi s₂ 1 d₂ d₁ ≤ (Real.log 3 + 2) * R₁ := by
    rw [psi_def]
    have hch := log_exp_mul_choose_le_two_mul_log_exp_div hs₂ hs₂d
    have hch_nn : 0 ≤ Real.log (Real.exp 1 * d₂.choose s₂) :=
      zero_le_one.trans (one_le_log_exp_mul (Nat.choose_pos hs₂d))
    have harg : 1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
        3 * (Real.exp 1 * d₁) * s₂ * Real.log (Real.exp 1 * d₂ / s₂) := by
      have he_d1 : 1 ≤ Real.exp 1 * d₁ :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hd₁1
      have hpos1 : 1 ≤ (Real.exp 1 * d₁) * s₂ * Real.log (Real.exp 1 * d₂ / s₂) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he_d1 hs₂1) hlog_ed₂
      have he1 : (d₁ : ℝ) ≤ Real.exp 1 * d₁ :=
        le_mul_of_one_le_left hd₁p.le (Real.one_le_exp zero_le_one)
      simp only [Nat.cast_one, one_pow, div_one]
      calc 1 + (d₁ : ℝ) * Real.log (Real.exp 1 * d₂.choose s₂)
          ≤ 1 + (Real.exp 1 * d₁) * (2 * s₂ * Real.log (Real.exp 1 * d₂ / s₂)) := by gcongr
        _ ≤ 3 * (Real.exp 1 * d₁) * s₂ * Real.log (Real.exp 1 * d₂ / s₂) := by linarith
    have hpos_lhs : 0 < 1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) :=
      add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
    have hlog_bd : Real.log (1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)) ≤
        Real.log 3 + Real.log (Real.exp 1 * d₁) + Real.log s₂ +
          Real.log (Real.log (Real.exp 1 * d₂ / s₂)) := by
      refine (Real.log_le_log hpos_lhs harg).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hs₂p.ne', Real.log_mul (by norm_num) (by positivity)]
    have hlog3 : Real.log 3 / s₂ ≤ Real.log 3 * (Real.log (Real.exp 1 * d₁) / s₂) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hlog_ed₁) hs₂p.le
    have hlog_s2 : Real.log s₂ / s₂ ≤ Real.log (Real.exp 1 * d₁) / s₂ :=
      div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos hs₂p).trans (by linarith)) hs₂p.le
    have hlog_ed2_s2 : Real.log (Real.log (Real.exp 1 * d₂ / s₂)) / s₂ ≤
        Real.log (Real.exp 1 * d₂ / s₂) :=
      (div_le_self (Real.log_nonneg hlog_ed₂) hs₂1).trans
        (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlog_ed₂)])
    have hmul := mul_le_mul_of_nonneg_left hlog_bd (inv_nonneg.mpr hs₂p.le)
    have hr1_eq : (s₂ : ℝ)⁻¹ * (Real.log 3 + Real.log (Real.exp 1 * d₁) + Real.log s₂ +
        Real.log (Real.log (Real.exp 1 * d₂ / s₂))) =
        Real.log 3 / s₂ + Real.log (Real.exp 1 * d₁) / s₂ + Real.log s₂ / s₂ +
          Real.log (Real.log (Real.exp 1 * d₂ / s₂)) / s₂ := by ring
    have hnn_prod : 0 ≤ (Real.log 3 + 1) * Real.log (Real.exp 1 * d₂ / s₂) :=
      mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]) (by positivity)
    have hdist : (Real.log 3 + 2) * R₁ =
        (Real.log 3 + 1) * Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₂ / s₂) +
          Real.log 3 * (Real.log (Real.exp 1 * d₁) / s₂) +
          2 * (Real.log (Real.exp 1 * d₁) / s₂) := by dsimp [R₁]; ring
    linarith
  have hpsi21_lb : (Real.log (Real.exp 1 * d₁) / s₂) / 2 ≤ psi s₂ 1 d₂ d₁ := by
    have hch1 : 1 ≤ Real.log (Real.exp 1 * d₂.choose s₂) :=
      one_le_log_exp_mul (Nat.choose_pos hs₂d)
    rw [psi_def]; simp only [Nat.cast_one, one_pow, div_one]
    have harg : 1 + (d₁ : ℝ) ≤ 1 + (d₁ : ℝ) * Real.log (Real.exp 1 * d₂.choose s₂) := by
      linarith [le_mul_of_one_le_right hd₁p.le hch1]
    have hlog_ge : Real.log (Real.exp 1 * d₁) / 2 ≤
        Real.log (1 + (d₁ : ℝ) * Real.log (Real.exp 1 * d₂.choose s₂)) :=
      (log_exp_mul_one_add_le hd₁).1.trans (Real.log_le_log (by positivity) harg)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hs₂p.le)
    linarith [show (s₂ : ℝ)⁻¹ * (Real.log (Real.exp 1 * d₁) / 2) =
      (Real.log (Real.exp 1 * d₁) / s₂) / 2 by ring]
  have hphi21_lb : (1 / 8 : ℝ) * R₁ ≤ phi s₂ 1 d₂ d₁ := by
    have h1 := (phi21_s1_one_equiv (s₂ := s₂) (d₂ := d₂) hd₁).1
    have h2 : Real.log (Real.exp 1 * d₂ / s₂) ≤ (d₂ : ℝ) / s₂ := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (d₂ : ℝ) / s₂)]
    have h3 : Real.log (Real.exp 1 * d₂ / s₂) ≤
        (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) :=
      h2.trans (by
        calc (d₂ : ℝ) / s₂ ≤ (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) :=
              le_mul_of_one_le_right (by positivity) hu
          _ = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by ring)
    have h4 : Real.log (Real.exp 1 * d₁) / s₂ ≤
        (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) :=
      (le_mul_of_one_le_left (by positivity) hd₂s₂).trans_eq (by ring)
    dsimp [R₁]; linarith
  have hphi12_lb : (1 / 8 : ℝ) * R₁ ≤ phi 1 s₂ d₁ d₂ := by
    have hs2_sq_le : (s₂ : ℝ) ^ 2 ≤ 2 * d₁ := sq_le_two_mul_of_le_log_exp hs₂ hd₁ hrow1
    have hlog2 := half_lt_log_two
    by_cases hds : (d₂ : ℝ) ≤ (s₂ : ℝ) ^ 2
    · have hratio1 : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs₂p)).mpr hds
      have hconc :=
        mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one (by positivity) hratio1
      rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] at hconc
      have hphi_ge : Real.log 2 * ((d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2) ≤ phi 1 s₂ d₁ d₂ := by
        rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]
        calc Real.log 2 * ((d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2)
            = d₁ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log 2) := by ring
          _ ≤ d₁ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
      have hdiv_le : (d₁ : ℝ) / s₂ ≤ (d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2 :=
        (le_mul_of_one_le_right (by positivity) hd₂s₂).trans_eq (by ring)
      have hlog_ed2_le :
          Real.log (Real.exp 1 * d₂ / s₂) ≤ 2 * ((d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2) := by
        have h1 : Real.log (Real.exp 1 * d₂ / s₂) ≤ Real.log (Real.exp 1 * s₂) :=
          Real.log_le_log (by positivity) ((div_le_iff₀ hs₂p).mpr (by nlinarith [Real.exp_pos 1]))
        have h2 : (s₂ : ℝ) ≤ 2 * ((d₁ : ℝ) / s₂) := by
          rw [← mul_div_assoc, le_div_iff₀ hs₂p]; linarith [sq (s₂ : ℝ)]
        exact h1.trans ((log_exp_mul_le_self hs₂p).trans (h2.trans (by linarith)))
      have hlog_ed1_le : Real.log (Real.exp 1 * d₁) / s₂ ≤ (d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2 :=
        (div_le_div_of_nonneg_right (log_exp_mul_le_self hd₁p) hs₂p.le).trans hdiv_le
      have hcomb : (1 / 3 : ℝ) * R₁ ≤ (d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2 := by dsimp [R₁]; linarith
      calc (1 / 8 : ℝ) * R₁ ≤ (1 / 6 : ℝ) * R₁ := by nlinarith [show 0 ≤ R₁ by positivity]
        _ ≤ Real.log 2 * ((1 / 3 : ℝ) * R₁) := by nlinarith [show 0 ≤ R₁ by positivity]
        _ ≤ Real.log 2 * ((d₁ : ℝ) * d₂ / (s₂ : ℝ) ^ 2) := by gcongr
        _ ≤ phi 1 s₂ d₁ d₂ := hphi_ge
    · push Not at hds
      have h1_lt : 1 < (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := (one_lt_div (sq_pos_of_pos hs₂p)).mpr hds
      have hlog_ge2 : Real.log 2 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
        Real.log_le_log two_pos (by linarith)
      have hphi_ge_d1 : Real.log 2 * d₁ ≤ phi 1 s₂ d₁ d₂ := by
        rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]; nlinarith
      have hphi_ge_log : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ phi 1 s₂ d₁ d₂ := by
        rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]
        exact le_mul_of_one_le_left
          (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hd₁1
      have hlog_split : Real.log (Real.exp 1 * d₂ / s₂) ≤
          Real.log (Real.exp 1 * s₂) + Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
        have harg : Real.exp 1 * d₂ / s₂ ≤
            (Real.exp 1 * s₂) * (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
          have heq : (Real.exp 1 * s₂) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) = Real.exp 1 * d₂ / s₂ := by
            field_simp [hs₂p.ne']
          nlinarith [show 0 ≤ Real.exp 1 * s₂ by positivity]
        exact (Real.log_le_log (by positivity) harg).trans_eq
          (Real.log_mul (by positivity) (by positivity))
      have hlog_es2 : Real.log (Real.exp 1 * s₂) ≤ (s₂ : ℝ) ^ 2 :=
        (log_exp_mul_le_self hs₂p).trans (le_self_pow₀ hs₂1 (by norm_num))
      have hterm1 : Real.log (Real.exp 1 * d₂ / s₂) ≤ 5 * phi 1 s₂ d₁ d₂ := by nlinarith
      have hterm2 : Real.log (Real.exp 1 * d₁) / s₂ ≤ 2 * phi 1 s₂ d₁ d₂ := by
        have h1 : Real.log (Real.exp 1 * d₁) / s₂ ≤ d₁ :=
          (div_le_self (by positivity) hs₂1).trans (log_exp_mul_le_self hd₁p)
        nlinarith
      dsimp [R₁]; linarith
  have hmain_ub : mainRate 1 s₂ d₁ d₂ ≤ (Real.log 3 + 3) * R₁ := by
    rw [mainRate_def]; exact (min_le_left _ _).trans (by linarith)
  have hmain_lb : (1 / 8 : ℝ) * R₁ ≤ mainRate 1 s₂ d₁ d₂ := by
    have hpsi_lb : (1 / 8 : ℝ) * R₁ ≤ psi 1 s₂ d₁ d₂ + psi s₂ 1 d₂ d₁ := by
      dsimp [R₁]; linarith [show 0 ≤ R₁ by positivity]
    rw [mainRate_def]; exact le_min hpsi_lb (le_min hphi12_lb hphi21_lb)
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Table 1 Row 1 Rate (`s₁ = 1`, `s₂ ≤ log(e d₁)`)**:
$(\mu^*)^2 \asymp \log(e d_2 / s_2) + \log(e d_1) / s_2$ (covering $\log(e d_1) > s_2$ in
`\label{table_s1=1}` and $s_2 \le \log(e d_1)$ in L623). -/
theorem s1_one_row1_rate {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → (s₂ : ℝ) ≤ Real.log (Real.exp 1 * d₁) →
      c * (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) ≤
          minimaxSep η 1 s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η 1 s₂ d₁ d₂ ^ 2 ≤
          C * (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  refine ⟨c₀ * (1 / 8), by positivity, C₀ * (Real.log 3 + 3), by positivity, ?_⟩
  intro s₂ d₁ d₂ hd₁ hs₂ hs₂d hrow1
  obtain ⟨hlb_r, hub_r⟩ := row1_rate_equiv hd₁ hs₂ hs₂d hrow1
  obtain ⟨hlb, hub⟩ := hbounds le_rfl hd₁ hs₂ hs₂d
  exact ⟨(mul_le_mul_of_nonneg_left hlb_r hc₀.le).trans' (by rw [mul_assoc]) |>.trans hlb,
    hub.trans ((mul_le_mul_of_nonneg_left hub_r hC₀.le).trans_eq (by ring))⟩

/-- Eq 626 scan-rate degeneracy at `s₁ = 1`:
`s₁⁻¹ * log(e d₂ / s₂) + s₂⁻¹ * log(e d₁ / s₁)` coincides identically with the Table 1 Row 1
rate. -/
theorem s1_one_row1_eq626 (s₂ d₁ d₂ : ℕ) :
    ((1 : ℕ) : ℝ)⁻¹ * Real.log (Real.exp 1 * d₂ / s₂) +
      (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁ / (1 : ℕ)) =
      Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂ := by
  simp [div_eq_mul_inv, mul_comm]

private lemma row2_rate_equiv {s₂ d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hs₂ : 1 ≤ s₂)
    (hdense : (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 ≤ 1) :
    (1 / 2 : ℝ) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤ mainRate 1 s₂ d₁ d₂ ∧
      mainRate 1 s₂ d₁ d₂ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hlog_ed₁ : 1 ≤ Real.log (Real.exp 1 * d₁) := one_le_log_exp_mul hd₁
  let R₂ : ℝ := (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)
  have hR₂_le1 : R₂ ≤ 1 := by
    dsimp [R₂]; rwa [div_mul_eq_mul_div]
  have hR₂_nn : 0 ≤ R₂ := by positivity
  have hconc := mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one hR₂_nn hR₂_le1
  rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] at hconc
  have hlog2 := half_lt_log_two
  have hpsi12_lb : (1 / 2 : ℝ) * R₂ ≤ psi 1 s₂ d₁ d₂ := by
    rw [psi12_s1_one]
    have h1 : (1 / 2 : ℝ) * R₂ ≤ R₂ * Real.log 2 := by nlinarith
    exact h1.trans hconc
  have hphi21 := phi21_s1_one_equiv (s₂ := s₂) (d₂ := d₂) hd₁
  have hphi12_lb : (1 / 2 : ℝ) * R₂ ≤ phi 1 s₂ d₁ d₂ := by
    have hr1 : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ 1 :=
      (le_mul_of_one_le_right (by positivity) hlog_ed₁).trans hR₂_le1
    have hconc' :=
      mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one (by positivity) hr1
    rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] at hconc'
    have hlog_ed1_le : Real.log (Real.exp 1 * d₁) ≤ d₁ := log_exp_mul_le_self hd₁p
    rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]
    calc (1 / 2 : ℝ) * R₂ ≤ Real.log 2 * R₂ := mul_le_mul_of_nonneg_right hlog2.le hR₂_nn
      _ ≤ Real.log 2 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * d₁) := by dsimp [R₂]; gcongr
      _ = d₁ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log 2) := by ring
      _ ≤ d₁ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
  have hmain_lb : (1 / 2 : ℝ) * R₂ ≤ mainRate 1 s₂ d₁ d₂ := by
    rw [mainRate_def]
    exact le_min (hpsi12_lb.trans (le_add_of_nonneg_right (psi_nonneg _ _ _ _)))
      (le_min hphi12_lb (by dsimp [R₂]; linarith [hphi21.1]))
  have hmain_ub : mainRate 1 s₂ d₁ d₂ ≤ R₂ := by
    rw [mainRate_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans hphi21.2)
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Table 1 Row 2 Rate (`s₁ = 1`, `log(e d₁) ≤ s₂` and `d₂ log(e d₁) / s₂^2 ≤ 1`)**:
$(\mu^*)^2 \asymp \frac{d_2}{s_2^2} \log(e d_1)$ (note that `d₂ log(e d₁) / s₂^2 ≤ 1` with
`1 ≤ s₂ ≤ d₂` already entails `log(e d₁) ≤ s₂`). -/
theorem s1_one_row2_rate {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.log (Real.exp 1 * d₁) ≤ s₂ →
      (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 ≤ 1 →
      c * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤
          minimaxSep η 1 s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η 1 s₂ d₁ d₂ ^ 2 ≤
          C * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  refine ⟨c₀ * (1 / 2), by positivity, C₀, hC₀, ?_⟩
  intro s₂ d₁ d₂ hd₁ hs₂ hs₂d _ hdense
  obtain ⟨hlb_r, hub_r⟩ := row2_rate_equiv hd₁ hs₂ hdense
  obtain ⟨hlb, hub⟩ := hbounds le_rfl hd₁ hs₂ hs₂d
  exact ⟨(mul_le_mul_of_nonneg_left hlb_r hc₀.le).trans' (by rw [mul_assoc]) |>.trans hlb,
    hub.trans (mul_le_mul_of_nonneg_left hub_r hC₀.le)⟩

private lemma row3_rate_equiv {s₂ d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hrow : Real.log (Real.exp 1 * d₁) ≤ s₂)
    (hsparse : 1 ≤ (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2) :
    (1 / 2 : ℝ) * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤
        mainRate 1 s₂ d₁ d₂ ∧
      mainRate 1 s₂ d₁ d₂ ≤
        ((Real.log 3 + 2) / Real.log 2 + 2) *
          Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hd₁1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd₂s₂ : (1 : ℝ) ≤ (d₂ : ℝ) / s₂ := (one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R₃ : ℝ := Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁))
  have hlog_ed₁ : 1 ≤ Real.log (Real.exp 1 * d₁) := one_le_log_exp_mul hd₁
  have hr_ge1 : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
    rwa [div_mul_eq_mul_div]
  have hR₃_ge : Real.log 2 ≤ R₃ := Real.log_le_log two_pos (by linarith)
  have hs₂R₃_ge : Real.log 2 ≤ s₂ * R₃ :=
    hR₃_ge.trans (le_mul_of_one_le_left (hlog2.le.trans hR₃_ge) hs₂1)
  have hpsi12_eq : psi 1 s₂ d₁ d₂ = R₃ := psi12_s1_one s₂ d₁ d₂
  have hpsi21_ub : psi s₂ 1 d₂ d₁ ≤ ((Real.log 3 + 2) / Real.log 2 + 1) * R₃ := by
    rw [psi_def]
    have hch := log_exp_mul_choose_le hs₂ hs₂d
    have hch_nn : 0 ≤ Real.log (Real.exp 1 * d₂.choose s₂) :=
      zero_le_one.trans (one_le_log_exp_mul (Nat.choose_pos hs₂d))
    have hlog_nn : 0 ≤ Real.log ((d₂ : ℝ) / s₂) := Real.log_nonneg hd₂s₂
    have harg : 1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
        3 * d₁ * s₂ * (1 + Real.log ((d₂ : ℝ) / s₂)) := by
      have hs_ge1 : 1 ≤ (s₂ : ℝ) * (1 + Real.log ((d₂ : ℝ) / s₂)) :=
        one_le_mul_of_one_le_of_one_le hs₂1 (by linarith)
      have hds_ge1 : 1 ≤ (d₁ : ℝ) * s₂ * (1 + Real.log ((d₂ : ℝ) / s₂)) := by
        calc (1 : ℝ) ≤ d₁ * ((s₂ : ℝ) * (1 + Real.log ((d₂ : ℝ) / s₂))) :=
              one_le_mul_of_one_le_of_one_le hd₁1 hs_ge1
          _ = (d₁ : ℝ) * s₂ * (1 + Real.log ((d₂ : ℝ) / s₂)) := by ring
      simp only [Nat.cast_one, one_pow, div_one]
      calc 1 + (d₁ : ℝ) * Real.log (Real.exp 1 * d₂.choose s₂)
          ≤ 1 + d₁ * (1 + s₂ * (1 + Real.log ((d₂ : ℝ) / s₂))) := by gcongr
        _ ≤ 1 + d₁ * (s₂ * (1 + Real.log ((d₂ : ℝ) / s₂)) +
              s₂ * (1 + Real.log ((d₂ : ℝ) / s₂))) := by gcongr
        _ ≤ 3 * d₁ * s₂ * (1 + Real.log ((d₂ : ℝ) / s₂)) := by linarith
    have hpos_lhs : 0 < 1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) :=
      add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
    have hlog_bd : Real.log (1 + (d₁ : ℝ) / (1 : ℕ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)) ≤
        Real.log 3 + Real.log d₁ + Real.log s₂ + Real.log (1 + Real.log ((d₂ : ℝ) / s₂)) := by
      refine (Real.log_le_log hpos_lhs harg).trans_eq ?_
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) hs₂p.ne', Real.log_mul (by norm_num) hd₁p.ne']
    have h1 : Real.log 3 ≤ (Real.log 3 / Real.log 2) * (s₂ * R₃) := by
      calc Real.log 3 = (Real.log 3 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (Real.log 3 / Real.log 2) * (s₂ * R₃) :=
            mul_le_mul_of_nonneg_left hs₂R₃_ge
              (div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le)
    have h2 : Real.log d₁ ≤ (1 / Real.log 2) * (s₂ * R₃) := by
      have hd1_s2 : Real.log d₁ ≤ s₂ := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hd₁p.ne', Real.log_exp] at hrow; linarith
      calc Real.log d₁ ≤ s₂ := hd1_s2
        _ = (1 / Real.log 2) * (s₂ * Real.log 2) := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * (s₂ * R₃) := by gcongr
    have h3 : Real.log s₂ ≤ (1 / Real.log 2) * (s₂ * R₃) := by
      calc Real.log s₂ ≤ s₂ := by linarith [Real.log_le_sub_one_of_pos hs₂p]
        _ = (1 / Real.log 2) * (s₂ * Real.log 2) := by field_simp [hlog2.ne']
        _ ≤ (1 / Real.log 2) * (s₂ * R₃) := by gcongr
    have h4 : Real.log (1 + Real.log ((d₂ : ℝ) / s₂)) ≤ s₂ * R₃ := by
      have hlog_le : 1 + Real.log ((d₂ : ℝ) / s₂) ≤ 1 + (d₂ : ℝ) / s₂ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (d₂ : ℝ) / s₂)]
      have hconc := log_one_add_mul_le_mul_log_one_add
        (x := (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) (C := (s₂ : ℝ))
        (by positivity) hs₂1
      have hsc : (s₂ : ℝ) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) =
          (d₂ : ℝ) / s₂ * Real.log (Real.exp 1 * d₁) := by field_simp [hs₂p.ne']
      rw [hsc] at hconc
      calc Real.log (1 + Real.log ((d₂ : ℝ) / s₂))
          ≤ Real.log (1 + (d₂ : ℝ) / s₂) := Real.log_le_log (by linarith) hlog_le
        _ ≤ Real.log (1 + (d₂ : ℝ) / s₂ * Real.log (Real.exp 1 * d₁)) :=
            Real.log_le_log (by positivity)
              (by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (d₂ : ℝ) / s₂) hlog_ed₁])
        _ ≤ s₂ * R₃ := hconc
    have hdist : ((Real.log 3 + 2) / Real.log 2 + 1) * (s₂ * R₃) =
        (Real.log 3 / Real.log 2) * (s₂ * R₃) + (1 / Real.log 2) * (s₂ * R₃) +
          (1 / Real.log 2) * (s₂ * R₃) + s₂ * R₃ := by ring
    have hsum_bd : Real.log 3 + Real.log d₁ + Real.log s₂ +
        Real.log (1 + Real.log ((d₂ : ℝ) / s₂)) ≤
        ((Real.log 3 + 2) / Real.log 2 + 1) * (s₂ * R₃) := by linarith
    refine (mul_le_mul_of_nonneg_left hlog_bd (inv_nonneg.mpr hs₂p.le)).trans
      ((mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hs₂p.le)).trans_eq ?_)
    field_simp [hs₂p.ne']
  have hphi12_lb : R₃ ≤ phi 1 s₂ d₁ d₂ := by
    have hconc := log_one_add_mul_le_mul_log_one_add (x := (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
      (C := (d₁ : ℝ)) (by positivity) hd₁1
    have hmul : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) ≤
        d₁ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
      (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_right (log_exp_mul_le_self hd₁p) (by positivity))
    have hle : R₃ ≤ Real.log (1 + d₁ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [phi_def]; simp only [Nat.cast_one, one_pow, div_one]; exact hle.trans hconc
  have hphi21_lb : (1 / 2 : ℝ) * R₃ ≤ phi s₂ 1 d₂ d₁ := by
    have h1 := (phi21_s1_one_equiv (s₂ := s₂) (d₂ := d₂) hd₁).1
    have h2 : R₃ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) :=
      log_one_add_le_self (by positivity)
    linarith
  have hmain_lb : (1 / 2 : ℝ) * R₃ ≤ mainRate 1 s₂ d₁ d₂ := by
    rw [mainRate_def]
    refine le_min ?_ (le_min (hphi12_lb.trans' (by linarith [hlog2.le.trans hR₃_ge])) hphi21_lb)
    calc (1 / 2 : ℝ) * R₃ ≤ R₃ := by linarith [hlog2.le.trans hR₃_ge]
      _ = psi 1 s₂ d₁ d₂ := hpsi12_eq.symm
      _ ≤ psi 1 s₂ d₁ d₂ + psi s₂ 1 d₂ d₁ := le_add_of_nonneg_right (psi_nonneg _ _ _ _)
  have hmain_ub : mainRate 1 s₂ d₁ d₂ ≤ ((Real.log 3 + 2) / Real.log 2 + 2) * R₃ := by
    rw [mainRate_def]; exact (min_le_left _ _).trans (by linarith)
  exact ⟨hmain_lb, hmain_ub⟩

/-- **Table 1 Row 3 Rate (`s₁ = 1`, `log(e d₁) ≤ s₂` and `1 < d₂ log(e d₁) / s₂^2`)**:
$(\mu^*)^2 \asymp \log(1 + \frac{d_2}{s_2^2} \log(e d_1))$. -/
theorem s1_one_row3_rate {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.log (Real.exp 1 * d₁) ≤ s₂ →
      1 < (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 →
      c * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤
          minimaxSep η 1 s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η 1 s₂ d₁ d₂ ^ 2 ≤
          C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  refine ⟨c₀ * (1 / 2), by positivity, C₀ * ((Real.log 3 + 2) / Real.log 2 + 2),
    by positivity, ?_⟩
  intro s₂ d₁ d₂ hd₁ hs₂ hs₂d hrow hsparse
  obtain ⟨hlb_r, hub_r⟩ := row3_rate_equiv hd₁ hs₂ hs₂d hrow hsparse.le
  obtain ⟨hlb, hub⟩ := hbounds le_rfl hd₁ hs₂ hs₂d
  exact ⟨(mul_le_mul_of_nonneg_left hlb_r hc₀.le).trans' (by rw [mul_assoc]) |>.trans hlb,
    hub.trans ((mul_le_mul_of_nonneg_left hub_r hC₀.le).trans_eq (by ring))⟩

/-- **Table 2 Joint Multiple-Testing Procedure (`deltaC`) at `s₁ = 1`**:
With effective dimension $d_{\mathrm{eff}} = d_2 \log(e d_1)$, the Bonferroni test
`deltaC 1 s₂ d₁ d₂ 2 h₃ h₄` achieves risk `≤ η` above `C_μ * mainRate 1 s₂ d₁ d₂` across all
regimes `1 ≤ d₁` and `1 ≤ s₂ ≤ d₂`. -/
theorem s1_one_deltaC_risk_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C_μ > (0 : ℝ), ∃ C_h₃ > (0 : ℝ), ∃ C_h₄ > (0 : ℝ),
      ∀ {s₂ d₁ d₂ : ℕ} {μ : ℝ},
        1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        C_μ * mainRate 1 s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk 1 s₂ d₁ d₂ μ
          (deltaC 1 s₂ d₁ d₂ 2
            (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
              Real.log (Real.exp 1 * d₁)))
            (C_h₄ * √(Real.log (Real.exp 1 * d₁)))) ≤ η := by
  obtain ⟨Cμ_mt, hCμ_mt, Ch_mt, hCh_mt, hmt⟩ := lem_max_trunc_test hη0 hη1 zero_lt_one
  obtain ⟨Ch_ml, hCh_ml, Cμ_ml, hCμ_ml, hml⟩ := lem_maxlinear_test hη0 hη1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max 16 ((1 + (Real.log 2)⁻¹) * 2)
  let K : ℝ := max (Cμ_mt * M) (2 * Cμ_ml)
  refine ⟨K, by positivity, Ch_mt, hCh_mt, Ch_ml, hCh_ml, ?_⟩
  intro s₂ d₁ d₂ μ hd₁ hs₂ hs₂d hμ hcond
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  rw [deltaC_def]; simp only [Nat.choose_one_right]
  split_ifs with hr
  · have hr' : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose 1) := by
      simpa using hr
    have hlog_bd : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
        (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁) ≤ M * mainRate 1 s₂ d₁ d₂ := by
      by_cases hrow1 : (s₂ : ℝ) ≤ Real.log (Real.exp 1 * d₁)
      · obtain ⟨hlb_r, _⟩ := row1_rate_equiv hd₁ hs₂ hs₂d hrow1
        have hd₂s₂ : 1 ≤ (d₂ : ℝ) / s₂ := (one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d)
        have hlog_ed₂ : 1 ≤ Real.log (Real.exp 1 * d₂ / s₂) := by
          rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
          linarith [Real.log_nonneg hd₂s₂]
        have hu : 1 ≤ Real.log (Real.exp 1 * d₁) / s₂ := (one_le_div hs₂p).mpr hrow1
        have hu_pos : 0 < Real.log (Real.exp 1 * d₁) / s₂ := zero_lt_one.trans_le hu
        have harg1 : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) ≤
            (Real.exp 1 * d₂ / s₂) * (Real.log (Real.exp 1 * d₁) / s₂) := by
          have he2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hprod : 1 ≤ (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) :=
            one_le_mul_of_one_le_of_one_le hd₂s₂ hu
          nlinarith [show (Real.exp 1 * d₂ / s₂) * (Real.log (Real.exp 1 * d₁) / s₂) =
            Real.exp 1 * ((d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂)) by ring,
            show (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) =
            (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) by ring]
        have hlog := Real.log_le_log (by positivity) harg1
        rw [Real.log_mul (by positivity) hu_pos.ne'] at hlog
        have hu_le := Real.log_le_sub_one_of_pos hu_pos
        calc Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
              (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁)
            ≤ 2 * (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) := by
              rw [inv_mul_eq_div]; linarith
          _ ≤ 16 * mainRate 1 s₂ d₁ d₂ := by linarith
          _ ≤ M * mainRate 1 s₂ d₁ d₂ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (mainRate_nonneg _ _ _ _)
      · push Not at hrow1
        have hsparse : 1 ≤ (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 := by
          rwa [← div_mul_eq_mul_div]
        obtain ⟨hlb_r, _⟩ := row3_rate_equiv hd₁ hs₂ hs₂d hrow1.le hsparse
        have hR₃_ge : Real.log 2 ≤
            Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) :=
          Real.log_le_log two_pos (by linarith)
        have hinv_le : (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁) ≤
            (Real.log 2)⁻¹ *
              Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by
          have h1 : (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁) ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one hs₂p]; exact hrow1.le
          calc (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁) ≤ 1 := h1
            _ = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
            _ ≤ (Real.log 2)⁻¹ *
                Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by gcongr
        calc Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
              (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁)
            ≤ (1 + (Real.log 2)⁻¹) *
                Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) := by linarith
          _ ≤ (1 + (Real.log 2)⁻¹) * (2 * mainRate 1 s₂ d₁ d₂) := by gcongr; linarith
          _ = (1 + (Real.log 2)⁻¹) * 2 * mainRate 1 s₂ d₁ d₂ := by ring
          _ ≤ M * mainRate 1 s₂ d₁ d₂ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (mainRate_nonneg _ _ _ _)
    have hmu' : Cμ_mt * ((((1 : ℕ) : ℝ))⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₁.choose 1)) +
        ((((1 : ℕ) : ℝ)) * s₂)⁻¹ * Real.log (Real.exp 1 * d₁.choose 1)) ≤ μ ^ 2 := by
      simp only [Nat.choose_one_right, Nat.cast_one, inv_one, one_mul]
      calc Cμ_mt * (Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
              (s₂ : ℝ)⁻¹ * Real.log (Real.exp 1 * d₁))
          ≤ Cμ_mt * (M * mainRate 1 s₂ d₁ d₂) := mul_le_mul_of_nonneg_left hlog_bd hCμ_mt.le
        _ = (Cμ_mt * M) * mainRate 1 s₂ d₁ d₂ := by ring
        _ ≤ K * mainRate 1 s₂ d₁ d₂ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mainRate_nonneg _ _ _ _)
        _ ≤ μ ^ 2 := hcond
    rw [← max_inv_log_one_add_one_eq_two]
    simpa only [Nat.choose_one_right] using hmt le_rfl hd₁ hs₂ hs₂d hμ hr' hmu'
  · push Not at hr
    have hdense : (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 ≤ 1 := by
      rw [← div_mul_eq_mul_div]; exact hr.le
    obtain ⟨hlb_r, _⟩ := row2_rate_equiv hd₁ hs₂ hdense
    have hmu' : Cμ_ml * ((d₂ : ℝ) / (((1 : ℕ) : ℝ) * (s₂ : ℝ) ^ 2) *
          Real.log (Real.exp 1 * d₁.choose 1)) ≤ μ ^ 2 := by
      simp only [Nat.choose_one_right, Nat.cast_one, one_mul]
      calc Cμ_ml * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁))
          = (2 * Cμ_ml) * ((1 / 2 : ℝ) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
              Real.log (Real.exp 1 * d₁))) := by ring
        _ ≤ (2 * Cμ_ml) * mainRate 1 s₂ d₁ d₂ := by gcongr
        _ ≤ K * mainRate 1 s₂ d₁ d₂ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mainRate_nonneg _ _ _ _)
        _ ≤ μ ^ 2 := hcond
    simpa only [Nat.choose_one_right] using hml le_rfl hd₁ hs₂ hs₂d hμ hmu'

/-- **Table 2 Individual Row Procedure (`deltaA`) at `s₁ = d₁ = 1`**:
For a single row $H_0^{(i)}$ vs $H_1^{(i)}$ ($s_1 = d_1 = 1$), `deltaA` switching at $s_2^2 \le d_2$
between `truncChiSqTest₁` and `linTest` achieves risk `≤ η` above `C_μ * log(1 + d₂ / s₂^2)`. -/
theorem s1_d1_one_deltaA_risk_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C_μ > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∀ {s₂ d₂ : ℕ} {μ : ℝ},
        1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        C_μ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ μ ^ 2 →
        testRisk 1 s₂ 1 d₂ μ
          (deltaA s₂ 1 d₂ 2
            (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
            C_h₂) ≤ η := by
  obtain ⟨Cμ_tc, hCμ_tc, Ch_tc, hCh_tc, htc⟩ := lem_linear_trunc_test hη0 hη1 zero_lt_one
  obtain ⟨Cμ_lin, hCμ_lin, Ch_lin, hCh_lin, hlin⟩ := lem_linear_test hη0 hη1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := max Cμ_tc (Cμ_lin / Real.log 2)
  refine ⟨K, by positivity, Ch_tc, hCh_tc, Ch_lin, hCh_lin, ?_⟩
  intro s₂ d₂ μ hs₂ hs₂d hμ hcond
  have hlog_nn : 0 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [deltaA_def]
  split_ifs with hr
  · rw [← max_inv_log_one_add_one_eq_two]
    refine htc le_rfl le_rfl hs₂ hs₂d hμ hr ?_
    simp only [Nat.cast_one, one_pow, div_one, one_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn).trans hcond
  · push Not at hr
    have hconc :=
      mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one (by positivity) hr.le
    rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] at hconc
    refine hlin le_rfl le_rfl hs₂ hs₂d hμ ?_
    simp only [Nat.cast_one, one_pow, one_mul]
    calc Cμ_lin * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)
        = (Cμ_lin / Real.log 2) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log 2) := by
          field_simp [hlog2.ne']
      _ ≤ (Cμ_lin / Real.log 2) * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by gcongr
      _ ≤ K * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn
      _ ≤ μ ^ 2 := hcond

/-- **Table 1 Row 1 Optimal Test Risk Bound**:
Under `s₂ ≤ log(e d₁)`, `maxTruncChiSqTest₁` (matching `deltaC`) achieves testing risk `≤ η`
above a constant multiple of `log(e d₂ / s₂) + log(e d₁) / s₂`. -/
theorem s1_one_row1_test_risk {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > (0 : ℝ), ∃ C_h₃ > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → (s₂ : ℝ) ≤ Real.log (Real.exp 1 * d₁) → 0 < μ →
      C * (Real.log (Real.exp 1 * d₂ / s₂) + Real.log (Real.exp 1 * d₁) / s₂) ≤ μ ^ 2 →
      testRisk 1 s₂ d₁ d₂ μ
        (maxTruncChiSqTest₁ 1 (tauMaxTruncChiSq₁ 2 1 s₂ d₁ d₂)
          (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
            Real.log (Real.exp 1 * d₁)))) ≤ η := by
  obtain ⟨Cμ, hCμ, Ch3, hCh3, _, _, hrisk⟩ := s1_one_deltaC_risk_le hη0 hη1
  refine ⟨Cμ * (Real.log 3 + 3), by positivity, Ch3, hCh3, ?_⟩
  intro s₂ d₁ d₂ μ hd₁ hs₂ hs₂d hrow1 hμ hcond
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂s₂ : (1 : ℝ) ≤ (d₂ : ℝ) / s₂ := (one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d)
  have hu : 1 ≤ Real.log (Real.exp 1 * d₁) / s₂ := (one_le_div hs₂p).mpr hrow1
  have hr : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
    have h1 : 1 ≤ (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) :=
      one_le_mul_of_one_le_of_one_le hd₂s₂ hu
    rwa [show (d₂ : ℝ) / s₂ * (Real.log (Real.exp 1 * d₁) / s₂) =
      (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) by ring] at h1
  have hmain_ub := (row1_rate_equiv hd₁ hs₂ hs₂d hrow1).2
  have hcond' : Cμ * mainRate 1 s₂ d₁ d₂ ≤ μ ^ 2 :=
    (mul_le_mul_of_nonneg_left hmain_ub hCμ.le).trans (by linarith :
      Cμ * ((Real.log 3 + 3) * (Real.log (Real.exp 1 * d₂ / s₂) +
        Real.log (Real.exp 1 * d₁) / s₂)) ≤ μ ^ 2)
  have htest := hrisk hd₁ hs₂ hs₂d hμ hcond'
  rwa [deltaC_def, Nat.choose_one_right, ite_eq_left hr] at htest

/-- **Table 1 Row 2 Optimal Test Risk Bound**:
In the dense regime `d₂ log(e d₁) / s₂^2 ≤ 1`, `maxLinTest₁` achieves testing risk `≤ η` above a
constant multiple of `(d₂ / s₂^2) log(e d₁)`. -/
theorem s1_one_row2_test_risk {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.log (Real.exp 1 * d₁) ≤ s₂ →
      (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 ≤ 1 → 0 < μ →
      C * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤ μ ^ 2 →
      testRisk 1 s₂ d₁ d₂ μ (maxLinTest₁ 1 (C_h₄ * √(Real.log (Real.exp 1 * d₁)))) ≤ η := by
  obtain ⟨Ch4, hCh4, Cμ, hCμ, hml⟩ := lem_maxlinear_test hη0 hη1
  refine ⟨Cμ, hCμ, Ch4, hCh4, ?_⟩
  intro s₂ d₁ d₂ μ hd₁ hs₂ hs₂d _ _ hμ hcond
  have hcond' : Cμ * ((d₂ : ℝ) / (((1 : ℕ) : ℝ) * (s₂ : ℝ) ^ 2) *
      Real.log (Real.exp 1 * d₁.choose 1)) ≤ μ ^ 2 := by
    simpa only [Nat.choose_one_right, Nat.cast_one, one_mul] using hcond
  simpa only [Nat.choose_one_right] using hml le_rfl hd₁ hs₂ hs₂d hμ hcond'

/-- **Table 1 Row 3 Optimal Test Risk Bound**:
Under `log(e d₁) ≤ s₂` and `1 < d₂ log(e d₁) / s₂^2`, `maxTruncChiSqTest₁` (matching `deltaC`)
achieves testing risk `≤ η` above a constant multiple of `log(1 + (d₂ / s₂^2) log(e d₁))`. -/
theorem s1_one_row3_test_risk {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > (0 : ℝ), ∃ C_h₃ > (0 : ℝ), ∀ {s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      Real.log (Real.exp 1 * d₁) ≤ s₂ →
      1 < (d₂ : ℝ) * Real.log (Real.exp 1 * d₁) / (s₂ : ℝ) ^ 2 → 0 < μ →
      C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) ≤ μ ^ 2 →
      testRisk 1 s₂ d₁ d₂ μ
        (maxTruncChiSqTest₁ 1 (tauMaxTruncChiSq₁ 2 1 s₂ d₁ d₂)
          (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁)) +
            Real.log (Real.exp 1 * d₁)))) ≤ η := by
  obtain ⟨Cμ, hCμ, Ch3, hCh3, _, _, hrisk⟩ := s1_one_deltaC_risk_le hη0 hη1
  refine ⟨Cμ * ((Real.log 3 + 2) / Real.log 2 + 2), by positivity, Ch3, hCh3, ?_⟩
  intro s₂ d₁ d₂ μ hd₁ hs₂ hs₂d hrow hsparse hμ hcond
  have hr : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁) := by
    rw [div_mul_eq_mul_div]; exact hsparse.le
  have hmain_ub := (row3_rate_equiv hd₁ hs₂ hs₂d hrow hsparse.le).2
  have hcond' : Cμ * mainRate 1 s₂ d₁ d₂ ≤ μ ^ 2 :=
    (mul_le_mul_of_nonneg_left hmain_ub hCμ.le).trans (by linarith :
      Cμ * (((Real.log 3 + 2) / Real.log 2 + 2) *
        Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁))) ≤ μ ^ 2)
  have htest := hrisk hd₁ hs₂ hs₂d hμ hcond'
  rwa [deltaC_def, Nat.choose_one_right, ite_eq_left hr] at htest

end CaseS1One

/-! ### Section 4.4: Connection with the Vector Case ($s_1 \asymp d_1$ or $s_2 \asymp d_2$) -/
section VectorCase

/-- **Vector-Case Dense-Row Rate** (`subsec_vector_case`, L642):
When $c_{\mathrm{row}} d_1 \le s_1 \le d_1$ and $1 \le s_2 \le d_2$, the minimax rate reduces
to the $s_2$-sparse $d_2$-dimensional vector rate scaled by $s_1^{-1}$:
$(\mu^*)^2 \asymp s_1^{-1} \log(1 + d_2 / s_2^2)$. -/
theorem vector_case_dense_rows {η c_row : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hc_row : 0 < c_row) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → c_row * d₁ ≤ s₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      c * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) ≤
          minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤
          C * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbounds⟩ := minimaxSep_sq_bounds hη0 hη1
  let c_vec : ℝ := Real.log (1 + c_row⁻¹) / c_row⁻¹
  have hc_vec0 : 0 < c_vec := div_pos (Real.log_pos (by linarith [inv_pos.mpr hc_row]))
    (inv_pos.mpr hc_row)
  have hc_vec1 : c_vec ≤ 1 := (div_le_one (inv_pos.mpr hc_row)).mpr
    (log_one_add_le_self (inv_pos.mpr hc_row).le)
  refine ⟨c₀ * c_vec, mul_pos hc₀ hc_vec0, C₀ * c_row⁻¹, by positivity, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hcrow hs₂ hs₂d
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₁1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast hs₁
  let R : ℝ := (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hd₁s₁_le : (d₁ : ℝ) / s₁ ≤ c_row⁻¹ := by
    rw [div_le_iff₀ hs₁p]
    calc (d₁ : ℝ) = c_row⁻¹ * (c_row * d₁) := by field_simp [hc_row.ne']
      _ ≤ c_row⁻¹ * s₁ := mul_le_mul_of_nonneg_left hcrow (inv_nonneg.mpr hc_row.le)
  have hs₁_inv_le : (s₁ : ℝ)⁻¹ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (d₁ : ℝ) / s₁ := (one_le_div hs₁p).mpr (Nat.cast_le.mpr hs₁d)
    calc (s₁ : ℝ)⁻¹ = (s₁ : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (s₁ : ℝ)⁻¹ * ((d₁ : ℝ) / s₁) := by gcongr
      _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 := by ring
  have hphi12_ub : phi s₁ s₂ d₁ d₂ ≤ c_row⁻¹ * R := by
    rw [phi_def]
    calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
        = ((d₁ : ℝ) / s₁) * R := by dsimp [R]; ring
      _ ≤ c_row⁻¹ * R := by gcongr
  have hpsi_lb : c_vec * R ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ :=
    (mul_le_of_le_one_left hR_nn hc_vec1).trans
      ((div_log_one_add_le_psi (s₂ := s₂) (d₂ := d₂) hs₁d).trans
        (le_add_of_nonneg_right (psi_nonneg _ _ _ _)))
  have hphi12_lb : c_vec * R ≤ phi s₁ s₂ d₁ d₂ :=
    (mul_le_of_le_one_left hR_nn hc_vec1).trans (by
      rw [phi_def]; exact mul_le_mul_of_nonneg_right hs₁_inv_le
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
  have hphi21_lb : c_vec * R ≤ phi s₂ s₁ d₂ d₁ := by
    have hd1s1_sq_le : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ c_row⁻¹ :=
      calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 = (d₁ : ℝ) / s₁ * (s₁ : ℝ)⁻¹ := by ring
        _ ≤ c_row⁻¹ * 1 := mul_le_mul hd₁s₁_le (inv_le_one_of_one_le₀ hs₁1) (by positivity)
            (inv_pos.mpr hc_row).le
        _ = c_row⁻¹ := mul_one _
    have hconc := mul_log_one_add_le_log_one_add_mul (x := c_row⁻¹)
      (inv_pos.mpr hc_row).le (by positivity : 0 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 / c_row⁻¹)
      ((div_le_one (inv_pos.mpr hc_row)).mpr hd1s1_sq_le)
    rw [div_mul_cancel₀ _ (inv_pos.mpr hc_row).ne'] at hconc
    have hlog_ge : c_vec * (s₁ : ℝ)⁻¹ ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by
      calc c_vec * (s₁ : ℝ)⁻¹ ≤ c_vec * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) := by gcongr
        _ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 / c_row⁻¹ * Real.log (1 + c_row⁻¹) := by dsimp [c_vec]; ring
        _ ≤ Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) := hconc
    have hlog2_le : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 :=
      log_one_add_le_self (by positivity)
    rw [phi_def]
    calc c_vec * R = Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) * (c_vec * (s₁ : ℝ)⁻¹) := by
          dsimp [R]; ring
      _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) :=
          mul_le_mul hlog2_le hlog_ge (mul_nonneg hc_vec0.le (by positivity)) (by positivity)
  have hmain_lb : c_vec * R ≤ mainRate s₁ s₂ d₁ d₂ := by
    rw [mainRate_def]; exact le_min hpsi_lb (le_min hphi12_lb hphi21_lb)
  have hmain_ub : mainRate s₁ s₂ d₁ d₂ ≤ c_row⁻¹ * R :=
    (show mainRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ by
      rw [mainRate_def]; exact (min_le_right _ _).trans (min_le_left _ _)).trans hphi12_ub
  obtain ⟨hlb, hub⟩ := hbounds hs₁ hs₁d hs₂ hs₂d
  exact ⟨(mul_le_mul_of_nonneg_left hmain_lb hc₀.le).trans' (by rw [mul_assoc]) |>.trans hlb,
    hub.trans ((mul_le_mul_of_nonneg_left hmain_ub hC₀.le).trans_eq (by ring))⟩

/-- **Vector-Case Dense-Column Rate** (`subsec_vector_case`, L642):
Transpose-symmetric reduction when $c_{\mathrm{col}} d_2 \le s_2 \le d_2$ and $1 \le s_1 \le d_1$:
$(\mu^*)^2 \asymp s_2^{-1} \log(1 + d_1 / s_1^2)$. -/
theorem vector_case_dense_cols {η c_col : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hc_col : 0 < c_col) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → c_col * d₂ ≤ s₂ →
      c * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) ≤
          minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤
          C * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) := by
  obtain ⟨c, hc0, C, hC0, hrows⟩ := vector_case_dense_rows hη0 hη1 hc_col
  refine ⟨c, hc0, C, hC0, fun {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d hccol ↦ ?_⟩
  rw [← minimaxSep_swap η s₁ s₂ d₁ d₂]
  exact hrows hs₂ hs₂d hccol hs₁ hs₁d

/-- **Vector-Case Rate at $s_1 = d_1 = 1$** (`subsec_vector_case`, eq 640):
$(\mu^*)^2 \asymp \log(1 + d_2 / s_2^2)$ for all $1 \le s_2 \le d_2$. -/
theorem vector_case_s1_d1_one {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {s₂ d₂ : ℕ}, 1 ≤ s₂ → s₂ ≤ d₂ →
      c * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ minimaxSep η 1 s₂ 1 d₂ ^ 2 ∧
        minimaxSep η 1 s₂ 1 d₂ ^ 2 ≤ C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
  obtain ⟨c, hc0, C, hC0, hvec⟩ := vector_case_dense_rows hη0 hη1 zero_lt_one
  refine ⟨c, hc0, C, hC0, fun hs₂ hs₂d ↦ ?_⟩
  simpa using hvec le_rfl le_rfl (by norm_num) hs₂ hs₂d

/-- **Column-Mean Sufficient Statistic at $s_1 = d_1$** (`subsec_vector_case`, L643–646):
When the planted submatrix occupies all $d_1$ rows on columns $S_2$, the normalized column means
$(\bar{Y}_{[d_1], j})_{j \in [d_2]}$ are mutually independent with law
$\mathcal{N}(\sqrt{d_1}\mu, 1)$ for $j \in S_2$ and $\mathcal{N}(0, 1)$ for $j \notin S_2$. -/
theorem colMean_sufficient_statistic {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (S₂ : Finset (Fin d₂)) (μ : ℝ) :
    let X : Matrix (Fin d₁) (Fin d₂) ℝ := constSubmatrix Finset.univ S₂ μ
    iIndepFun (fun j : Fin d₂ ↦ submatrixColMean Finset.univ j) (obsLaw X) ∧
      (∀ j ∈ S₂, HasLaw (submatrixColMean Finset.univ j)
        (gaussianReal (√(d₁ : ℝ) * μ) 1) (obsLaw X)) ∧
      (∀ j ∉ S₂, HasLaw (submatrixColMean Finset.univ j)
        (gaussianReal 0 1) (obsLaw X)) := by
  intro X
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have huniv : (Finset.univ : Finset (Fin d₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd₁)
  have hmem (j : Fin d₂) (hj : j ∈ S₂) :
      submatrixColMean Finset.univ j X = √(d₁ : ℝ) * μ := by
    simp only [X, submatrixColMean_apply, constSubmatrix_apply, Finset.mem_univ, true_and, hj,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (√(d₁ : ℝ))⁻¹ * ((d₁ : ℝ) * μ)
        = (√(d₁ : ℝ))⁻¹ * ((√(d₁ : ℝ) * √(d₁ : ℝ)) * μ) := by rw [Real.mul_self_sqrt hd₁p.le]
      _ = ((√(d₁ : ℝ))⁻¹ * √(d₁ : ℝ)) * (√(d₁ : ℝ) * μ) := by ring
      _ = √(d₁ : ℝ) * μ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hd₁p).ne', one_mul]
  have hnmem (j : Fin d₂) (hj : j ∉ S₂) : submatrixColMean Finset.univ j X = 0 := by
    simp [X, submatrixColMean_apply, hj]
  exact ⟨iIndepFun_submatrixColMean X Finset.univ,
    fun j hj ↦ hmem j hj ▸ hasLaw_submatrixColMean X huniv j,
    fun j hj ↦ hnmem j hj ▸ hasLaw_submatrixColMean X huniv j⟩

private lemma trace_transpose_mul_self {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (Aᵀ * A).trace = ∑ j : Fin d₂, ∑ i : Fin d₁, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (A i j)).symm

/-- **Column-Wise Fisher–Neyman Factorization** (`subsec_vector_case`, L643–646):
For any column-constant mean matrix $X_{i, j} = \theta_j$, the matrix-normal likelihood ratio
$p_X(Y) / p_0(Y)$ factors exclusively through the column-wise entry sums $\sum_{i=1}^{d_1} Y_{ij}$.
-/
theorem matrixNormalPDFReal_colConst_div {d₁ d₂ : ℕ} (θ : Fin d₂ → ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    TauCeti.Probability.matrixNormalPDFReal (Matrix.of fun (_ : Fin d₁) j ↦ θ j) 1 1 Y /
        TauCeti.Probability.matrixNormalPDFReal (0 : Matrix (Fin d₁) (Fin d₂) ℝ) 1 1 Y =
      Real.exp (∑ j : Fin d₂, (θ j * (∑ i : Fin d₁, Y i j) - (d₁ : ℝ) * θ j ^ 2 / 2)) := by
  let X : Matrix (Fin d₁) (Fin d₂) ℝ := Matrix.of fun _ j ↦ θ j
  rw [TauCeti.Probability.matrixNormalPDFReal_of_posDef X Y Matrix.PosDef.one Matrix.PosDef.one,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 Y Matrix.PosDef.one Matrix.PosDef.one]
  have hc_pos : 0 < (2 * Real.pi) ^ (-((Fintype.card (Fin d₁) : ℝ) *
      Fintype.card (Fin d₂)) / 2) * (1 : Matrix (Fin d₁) (Fin d₁) ℝ).det ^
      (-(Fintype.card (Fin d₂) : ℝ) / 2) * (1 : Matrix (Fin d₂) (Fin d₂) ℝ).det ^
      (-(Fintype.card (Fin d₁) : ℝ) / 2) := by simp only [Matrix.det_one]; positivity
  rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub]
  congr 1
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, sub_zero, trace_transpose_mul_self]
  have hsub : -(∑ j : Fin d₂, ∑ i : Fin d₁, (Y - X) i j ^ 2) / 2 -
      -(∑ j : Fin d₂, ∑ i : Fin d₁, Y i j ^ 2) / 2 =
      ∑ j : Fin d₂, ∑ i : Fin d₁, (Y i j ^ 2 - (Y i j - θ j) ^ 2) / 2 := by
    have hdiff : -(∑ j : Fin d₂, ∑ i : Fin d₁, (Y - X) i j ^ 2) / 2 -
        -(∑ j : Fin d₂, ∑ i : Fin d₁, Y i j ^ 2) / 2 =
        ((∑ j : Fin d₂, ∑ i : Fin d₁, Y i j ^ 2) -
          ∑ j : Fin d₂, ∑ i : Fin d₁, (Y - X) i j ^ 2) / 2 := by ring
    rw [hdiff, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [X]
  rw [hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (i : Fin d₁) : (Y i j ^ 2 - (Y i j - θ j) ^ 2) / 2 = θ j * Y i j - θ j ^ 2 / 2 := by
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Fisher–Neyman Likelihood-Ratio Factorization at $s_1 = d_1$** (`subsec_vector_case`):
The matrix-normal density ratio `p_X(Y) / p_0(Y)` for `X = constSubmatrix Finset.univ S₂ μ`
factors strictly through the column-mean vector `j ↦ submatrixColMean Finset.univ j Y`. -/
theorem matrixNormalPDFReal_constSubmatrix_univ_div {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (S₂ : Finset (Fin d₂)) (μ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    TauCeti.Probability.matrixNormalPDFReal (constSubmatrix Finset.univ S₂ μ) 1 1 Y /
        TauCeti.Probability.matrixNormalPDFReal (0 : Matrix (Fin d₁) (Fin d₂) ℝ) 1 1 Y =
      Real.exp (∑ j ∈ S₂, (√(d₁ : ℝ) * μ * submatrixColMean Finset.univ j Y -
        (d₁ : ℝ) * μ ^ 2 / 2)) := by
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hX : constSubmatrix (d₁ := d₁) Finset.univ S₂ μ =
      Matrix.of fun _ j ↦ if j ∈ S₂ then μ else 0 := by
    ext i j; simp [constSubmatrix_apply]
  rw [hX, matrixNormalPDFReal_colConst_div,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S₂)]
  have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S₂),
      ((if j ∈ S₂ then μ else 0) * (∑ i : Fin d₁, Y i j) -
        (d₁ : ℝ) * (if j ∈ S₂ then μ else 0) ^ 2 / 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero, Finset.filter_univ_mem]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [hj, ↓reduceIte, submatrixColMean_apply, Finset.card_univ, Fintype.card_fin]
  have hsqrt : √(d₁ : ℝ) * μ * ((√(d₁ : ℝ))⁻¹ * ∑ i : Fin d₁, Y i j) =
      μ * ∑ i : Fin d₁, Y i j := by
    calc √(d₁ : ℝ) * μ * ((√(d₁ : ℝ))⁻¹ * ∑ i : Fin d₁, Y i j)
        = (√(d₁ : ℝ) * (√(d₁ : ℝ))⁻¹) * (μ * ∑ i : Fin d₁, Y i j) := by ring
      _ = μ * ∑ i : Fin d₁, Y i j := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hd₁p).ne', one_mul]
  rw [hsqrt]

end VectorCase

end Papers.arxiv_2605_09569
