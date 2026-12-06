module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20387.AnalyticLemmas
public import Papers.arxiv_2602_20387.CharacteristicPoly
public import Papers.arxiv_2602_20387.GrowthAndBinet
public import Papers.arxiv_2602_20387.KLucas
public import Papers.arxiv_2602_20387.NormAndHeight

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matveev Linear-Form Bound and Large-$k$ Elimination for Wagstaff Primes in $k$-Lucas Numbers

This module formalizes Section 3.2.1 (Lemma 3.1), Section 3.2.2 (`k > 190`), the
initial upper bounds for $k \le 190$ and $k \le 86$, the logarithmic linear form proximity
estimates, and the sharp large-$k$ elimination ($k \ge 87$) for solutions to
$3 L_n^{(k)} = 2^p + 1$ with $k \ge 2$, $n > k$, and odd prime $p \ge 3$ from Herbert Batte,
"On Wagstaff primes in the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

## Main declarations

- `abs_gammaOne_lt`, `gammaOne_ne_zero`: exponential proximity bound
  $|\Gamma_1| < \frac{11}{3} \alpha(k)^{-n}$ and nonvanishing $\Gamma_1 \ne 0$ for the
  multiplicative linear form
  $\Gamma_1 = 2^p (3 (2 \alpha(k) - 1) f_k(\alpha(k)))^{-1} \alpha(k)^{-(n - 1)} - 1$
  (proved under standard Lean axioms).
- `abs_linearForm_lt_of_five_le`, `abs_linearForm_div_log_two_lt`: logarithmic proximity
  inequalities $|\Lambda_1| < \frac{11}{2} \alpha(k)^{-n}$ and
  $|\Lambda_1 / \log 2| < 8 \alpha(k)^{-n}$ for $n \ge 5$ (proved under standard Lean axioms).
- `lemma3_1_bound`: Lemma 3.1, bounding
  $n < 2 \cdot 10^{15} k^4 (\log k)^3$ via Matveev's lower bound for linear forms in logarithms
  (`PaperLib.Real.matveev_linearForm_log`) and `guzman_luca_bound`.
- `index_lt_ten_pow_twentyNine_of_le_190`, `index_sub_one_le_ten_pow_twentyFive_of_le_86`:
  explicit numerical index ceilings $n < 10^{29}$ (for $k \le 190$) and $n - 1 \le 10^{25}$
  (for $k \le 86$).
- `lemma3_1_bound_lt_two_pow_half`, `no_solution_of_gt_190`, `no_solution_of_ge_87`: comparison
  with $2^{k/2}$ for $k \ge 191$, elimination of $k > 190$ following Section 3.2.2, and sharp
  elimination of all $k \ge 87$ via `no_solution_of_ten_le_k_and_small_n`.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.1, Lemma 3.1, Eqs. (3.2)–(3.3)):
  `abs_gammaOne_lt`, `gammaOne_ne_zero`, `lemma3_1_bound`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.2, Eq. (3.4)):
  `lemma3_1_bound_lt_two_pow_half`, `no_solution_of_gt_190`, `no_solution_of_ge_87`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.3):
  `index_lt_ten_pow_twentyNine_of_le_190`, `index_sub_one_le_ten_pow_twentyFive_of_le_86`,
  `abs_linearForm_lt_of_five_le`, `abs_linearForm_div_log_two_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_20387

open IntermediateField

/-! ### 1. Numerical Logarithm and Power Bounds -/

section NumericalHelpers

private lemma log_three_halves_gt : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 2 < (3 / 2 : ℝ) ^ 5 := by
    calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (272 / 100 : ℝ) ^ 2 := by gcongr
      _ < (3 / 2 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 2) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_six_gt : (7 / 4 : ℝ) < Real.log 6 := by
  have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 7 < (6 : ℝ) ^ 4 := by
    calc Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (272 / 100 : ℝ) ^ 7 := by gcongr
      _ < (6 : ℝ) ^ 4 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 7) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_eleven_thirds_lt_two : Real.log (11 / 3 : ℝ) < 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (11 / 3 : ℝ) < Real.exp 2 := by
    calc (11 / 3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
      _ < Real.exp 1 ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rwa [Real.log_exp] at hlog

private lemma log_two_mul_ten_pow_thirteen_lt : Real.log (2 * 10 ^ 13 : ℝ) < 31 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 * 10 ^ 13 : ℝ) < Real.exp 31 := by
    calc (2 * 10 ^ 13 : ℝ) < (271 / 100 : ℝ) ^ 31 := by norm_num
      _ < Real.exp 1 ^ 31 := by gcongr
      _ = Real.exp 31 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rwa [Real.log_exp] at hlog

private lemma log_eightySeven_lt : Real.log (87 : ℝ) < 9 / 2 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (87 : ℝ) ^ 2 < Real.exp 9 := by
    calc (87 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 9 := by norm_num
      _ < Real.exp 1 ^ 9 := by gcongr
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma three_rpow_four_point_five_lt : (3 : ℝ) ^ (4.5 : ℝ) < 141 := by
  have hpos : 0 ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = (3 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 < 141 ^ 2 := by
    rw [hsq]
    norm_num
  nlinarith

private lemma log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hdiv : y / Real.exp 1 ≤ y / 2 :=
    (div_lt_div_of_pos_left hy zero_lt_two he).le
  linarith

end NumericalHelpers

/-! ### 2. Multiplicative Form $\Gamma_1$, Nonvanishing, and Logarithmic Proximity -/

section GammaOneAndLinearForm

/-- For any solution $3 L_n^{(k)} = 2^p + 1$ with $k \ge 2$ and $n \ge 1$, the multiplicative
linear form $\Gamma_1 = 2^p (3 (2 \alpha - 1) f_k(\alpha))^{-1} \alpha^{-(n - 1)} - 1$ satisfies
$|\Gamma_1| < \frac{11}{3} \alpha^{-n}$. -/
theorem abs_gammaOne_lt {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    |(2 : ℝ) ^ p * (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k))⁻¹ *
      dominantRoot k ^ (-(n - 1 : ℤ)) - 1| < 11 / 3 * dominantRoot k ^ (-(n : ℤ)) := by
  set α : ℝ := dominantRoot k
  set f : ℝ := auxRatFun k α
  have hα_pos : 0 < α := dominantRoot_pos hk
  have hα_gt : (3 / 2 : ℝ) < α := three_halves_lt_dominantRoot hk
  have hf_gt : (1 / 2 : ℝ) < f := half_lt_auxRatFun_dominantRoot hk
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  have hf_pos : 0 < f := by linarith
  have hD_pos : 0 < f * (2 * α - 1) * α ^ (n - 1) := by positivity
  have hbinet := abs_kLucasNat_sub_dominant_lt_three_halves hk hn
  have hsolR : (kLucasNat k n : ℝ) = ((2 : ℝ) ^ p + 1) / 3 := by
    have hcast : 3 * (kLucasNat k n : ℝ) = (2 : ℝ) ^ p + 1 := by exact_mod_cast hsol
    linarith
  have hdiff : |(2 : ℝ) ^ p / 3 - f * (2 * α - 1) * α ^ (n - 1)| < 11 / 6 := by
    have hrew : (2 : ℝ) ^ p / 3 - f * (2 * α - 1) * α ^ (n - 1) =
        ((kLucasNat k n : ℝ) - f * (2 * α - 1) * α ^ (n - 1)) - 1 / 3 := by
      rw [hsolR]; ring
    rw [hrew]
    have htri := abs_sub ((kLucasNat k n : ℝ) - f * (2 * α - 1) * α ^ (n - 1)) (1 / 3)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at htri
    linarith
  have hpow_neg : α ^ (-(n - 1 : ℤ)) = (α ^ (n - 1))⁻¹ := by
    rw [show -((n : ℤ) - 1) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hquot :
      |(2 : ℝ) ^ p * (3 * (2 * α - 1) * f)⁻¹ * α ^ (-(n - 1 : ℤ)) - 1| =
        |(2 : ℝ) ^ p / 3 - f * (2 * α - 1) * α ^ (n - 1)| / (f * (2 * α - 1) * α ^ (n - 1)) := by
    rw [show (2 : ℝ) ^ p * (3 * (2 * α - 1) * f)⁻¹ * α ^ (-(n - 1 : ℤ)) - 1 =
        ((2 : ℝ) ^ p / 3 - f * (2 * α - 1) * α ^ (n - 1)) / (f * (2 * α - 1) * α ^ (n - 1)) by
      rw [hpow_neg]; field_simp, abs_div, abs_of_pos hD_pos]
  have hstep1 :
      |(2 : ℝ) ^ p * (3 * (2 * α - 1) * f)⁻¹ * α ^ (-(n - 1 : ℤ)) - 1| <
        (11 / 6) / (f * (2 * α - 1) * α ^ (n - 1)) := by
    rw [hquot]
    exact div_lt_div_of_pos_right hdiff hD_pos
  have hα_mul : α * α ^ (n - 1) = α ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hden_gt : 3 * α ^ n < 6 * (f * (2 * α - 1) * α ^ (n - 1)) := by
    have h1 : α < 2 * α - 1 := by linarith
    have h2 : α / 2 < f * (2 * α - 1) := by nlinarith
    have hpow_pos : 0 < α ^ (n - 1) := pow_pos hα_pos _
    have h3 : (α / 2) * α ^ (n - 1) < f * (2 * α - 1) * α ^ (n - 1) :=
      mul_lt_mul_of_pos_right h2 hpow_pos
    linarith [hα_mul]
  have hstep2 : (11 / 6) / (f * (2 * α - 1) * α ^ (n - 1)) < 11 / 3 * α ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_div, show 11 / 3 * (α ^ n)⁻¹ = 11 / (3 * α ^ n) by ring]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt
  exact hstep1.trans hstep2

/-- Nonvanishing of the multiplicative linear form: for all $k \ge 2$, $n \ge 1$, and $p \ge 3$,
$\Gamma_1 = 2^p (3 (2 \alpha - 1) f_k(\alpha))^{-1} \alpha^{-(n - 1)} - 1 \ne 0$. -/
theorem gammaOne_ne_zero {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hp3 : 3 ≤ p) :
    (2 : ℝ) ^ p * (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k))⁻¹ *
      dominantRoot k ^ (-(n - 1 : ℤ)) - 1 ≠ 0 := by
  intro hzero
  set α : ℝ := dominantRoot k
  have hα_pos : 0 < α := dominantRoot_pos hk
  have h2α_pos : 0 < 2 * α - 1 := by linarith [three_halves_lt_dominantRoot hk]
  have hf_pos : 0 < auxRatFun k α := auxRatFun_dominantRoot_pos hk
  have hpow_neg : α ^ (-(n - 1 : ℤ)) = (α ^ (n - 1))⁻¹ := by
    rw [show -((n : ℤ) - 1) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hpow_neg, sub_eq_zero] at hzero
  have hreal_eq : (2 * α - 1) * auxRatFun k α * α ^ (n - 1) = (2 : ℝ) ^ p / 3 := by
    have hmul : (2 : ℝ) ^ p = (3 * (2 * α - 1) * auxRatFun k α) * α ^ (n - 1) := by
      have hne1 : 3 * (2 * α - 1) * auxRatFun k α ≠ 0 := by positivity
      have hne2 : α ^ (n - 1) ≠ 0 := pow_ne_zero _ hα_pos.ne'
      field_simp [hne1, hne2] at hzero
      linarith
    linarith
  let K := ℚ⟮(α : ℂ)⟯
  let αK : K := AdjoinSimple.gen ℚ (α : ℂ)
  let fK : K := (αK - 1) / (2 + ((k : ℚ) + 1) * (αK - 2))
  have hαK_coe : (αK : ℂ) = (α : ℂ) := AdjoinSimple.coe_gen ℚ (α : ℂ)
  have hfK_coe : (fK : ℂ) = (auxRatFun k α : ℂ) := by
    dsimp [fK]
    rw [ofReal_auxRatFun, auxRatFunC_def]
    push_cast
    rw [hαK_coe]
    rfl
  have hK_eq : (2 * αK - 1) * fK * αK ^ (n - 1) = algebraMap ℚ K ((2 : ℚ) ^ p / 3) := by
    apply Subtype.ext
    have hlhs : (((2 * αK - 1) * fK * αK ^ (n - 1) : K) : ℂ) =
        (((2 * α - 1) * auxRatFun k α * α ^ (n - 1) : ℝ) : ℂ) := by
      change (2 * (αK : ℂ) - 1) * (fK : ℂ) * (αK : ℂ) ^ (n - 1) = _
      rw [hαK_coe, hfK_coe]
      push_cast
      rfl
    have hrhs : ((algebraMap ℚ K ((2 : ℚ) ^ p / 3) : K) : ℂ) = (((2 : ℝ) ^ p / 3 : ℝ) : ℂ) := by
      change (((2 : ℚ) ^ p / 3 : ℚ) : ℂ) = _
      push_cast
      rfl
    rw [hlhs, hrhs, hreal_eq]
  have hnorm_eq := congr_arg (fun x : K ↦ |Algebra.norm ℚ x|) hK_eq
  have hlhs_le : |Algebra.norm ℚ ((2 * αK - 1) * fK * αK ^ (n - 1))| ≤ 1 := by
    rw [map_mul, map_pow, abs_mul, abs_pow, abs_norm_dominantRoot_eq_one hk, one_pow, mul_one]
    exact (norm_prod_pos_and_le_one hk).2
  have hrhs_gt : (1 : ℚ) < |Algebra.norm ℚ (algebraMap ℚ K ((2 : ℚ) ^ p / 3))| := by
    rw [Algebra.norm_algebraMap, finrank_adjoin_dominantRoot_complex hk]
    have h2p : (8 : ℚ) ≤ (2 : ℚ) ^ p := by
      exact_mod_cast le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hp3)
    have hbase : (8 / 3 : ℚ) ≤ (2 : ℚ) ^ p / 3 := by linarith
    have hpow_ge : (8 / 3 : ℚ) ^ 2 ≤ ((2 : ℚ) ^ p / 3) ^ k :=
      le_trans (pow_le_pow_left₀ (by norm_num) hbase 2)
        (pow_le_pow_right₀ (by linarith) hk)
    rw [abs_of_pos (by positivity : (0 : ℚ) < ((2 : ℚ) ^ p / 3) ^ k)]
    linarith [show (1 : ℚ) < (8 / 3 : ℚ) ^ 2 by norm_num]
  linarith

/-- Logarithmic proximity bound: for any solution $3 L_n^{(k)} = 2^p + 1$ with $k \ge 2$,
$n \ge 5$, and $p \ge 3$,
$|(n - 1) \log \alpha - p \log 2 + \log(3 (2 \alpha - 1) f_k(\alpha))| <
\frac{11}{2} \alpha^{-n}$. -/
theorem abs_linearForm_lt_of_five_le {k n p : ℕ} (hk : 2 ≤ k) (hn5 : 5 ≤ n) (hp3 : 3 ≤ p)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    |((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) - (p : ℝ) * Real.log 2 +
      Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k))| <
      11 / 2 * dominantRoot k ^ (-(n : ℤ)) := by
  set α : ℝ := dominantRoot k
  set g : ℝ := 3 * (2 * α - 1) * auxRatFun k α
  set Γ₁ : ℝ := (2 : ℝ) ^ p * g⁻¹ * α ^ (-(n - 1 : ℤ)) - 1
  have hα_pos : 0 < α := dominantRoot_pos hk
  have hα_gt : (3 / 2 : ℝ) < α := three_halves_lt_dominantRoot hk
  have hg_pos : 0 < g := by
    have h2α : 0 < 2 * α - 1 := by linarith
    have hf : 0 < auxRatFun k α := auxRatFun_dominantRoot_pos hk
    positivity
  have hΓ_lt : |Γ₁| < 11 / 3 * α ^ (-(n : ℤ)) := abs_gammaOne_lt hk (by omega) hsol
  have hΓ_ne : Γ₁ ≠ 0 := gammaOne_ne_zero hk (by omega) hp3
  have hΓ_half : |Γ₁| < 1 / 2 := by
    have hpow_ge : (3 / 2 : ℝ) ^ 5 ≤ α ^ n :=
      le_trans (pow_le_pow_right₀ (by norm_num) hn5) (pow_le_pow_left₀ (by norm_num) hα_gt.le n)
    have hinv_le : α ^ (-(n : ℤ)) ≤ ((3 / 2 : ℝ) ^ 5)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) hpow_ge
    have hbound : 11 / 3 * ((3 / 2 : ℝ) ^ 5)⁻¹ < 1 / 2 := by norm_num
    linarith
  have hlog_lt : |Real.log (1 + Γ₁)| < 3 / 2 * |Γ₁| :=
    abs_log_one_add_lt_three_halves_mul hΓ_ne hΓ_half
  have h1Γ : 1 + Γ₁ = (2 : ℝ) ^ p * g⁻¹ * α ^ (-(n - 1 : ℤ)) := by dsimp [Γ₁]; ring
  have hlog_eq : Real.log (1 + Γ₁) =
      -(((n - 1 : ℕ) : ℝ) * Real.log α - (p : ℝ) * Real.log 2 + Real.log g) := by
    rw [h1Γ, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (inv_ne_zero hg_pos.ne'),
      Real.log_pow, Real.log_inv, Real.log_zpow,
      show -((n : ℤ) - 1) = -((n - 1 : ℕ) : ℤ) by omega]
    push_cast
    ring
  rw [hlog_eq, abs_neg] at hlog_lt
  linarith

/-- Normalized logarithmic proximity bound divided by $\log 2$: for $k \ge 2$, $n \ge 5$, and
$p \ge 3$ with $3 L_n^{(k)} = 2^p + 1$,
$|(n - 1) \frac{\log \alpha}{\log 2} - p + \frac{\log(3 (2 \alpha - 1) f_k(\alpha))}{\log 2}| <
8 \alpha^{-n}$. -/
theorem abs_linearForm_div_log_two_lt {k n p : ℕ} (hk : 2 ≤ k) (hn5 : 5 ≤ n) (hp3 : 3 ≤ p)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    |((n - 1 : ℕ) : ℝ) * (Real.log (dominantRoot k) / Real.log 2) - (p : ℝ) +
      Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k)) / Real.log 2| <
      8 * dominantRoot k ^ (-(n : ℤ)) := by
  have hlin := abs_linearForm_lt_of_five_le hk hn5 hp3 hsol
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv := div_lt_div_of_pos_right hlin hlog2_pos
  have hlhs_eq :
      |((n - 1 : ℕ) : ℝ) * (Real.log (dominantRoot k) / Real.log 2) - (p : ℝ) +
        Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k)) / Real.log 2| =
      |((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) - (p : ℝ) * Real.log 2 +
        Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k))| / Real.log 2 := by
    rw [show ((n - 1 : ℕ) : ℝ) * (Real.log (dominantRoot k) / Real.log 2) - (p : ℝ) +
        Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k)) / Real.log 2 =
        (((n - 1 : ℕ) : ℝ) * Real.log (dominantRoot k) - (p : ℝ) * Real.log 2 +
          Real.log (3 * (2 * dominantRoot k - 1) * auxRatFun k (dominantRoot k))) / Real.log 2 by
      field_simp [hlog2_pos.ne'], abs_div, abs_of_pos hlog2_pos]
  rw [← hlhs_eq] at hdiv
  have hpow_pos : 0 < dominantRoot k ^ (-(n : ℤ)) := zpow_pos (dominantRoot_pos hk) _
  have hcoeff : (11 / 2 : ℝ) / Real.log 2 < 8 := (div_lt_iff₀ hlog2_pos).mpr (by linarith)
  have hrhs_lt : (11 / 2 * dominantRoot k ^ (-(n : ℤ))) / Real.log 2 <
      8 * dominantRoot k ^ (-(n : ℤ)) := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hcoeff hpow_pos
  exact hdiv.trans hrhs_lt

end GammaOneAndLinearForm

/-! ### 3. Lemma 3.1 (Matveev Upper Bound on $n$) and Explicit Ceilings -/

section Lemma31

private lemma absLogHeight₁_ofReal_eq (x : ℝ) :
    NumberField.absLogHeight₁ x = NumberField.absLogHeight₁ (x : ℂ) := by
  simpa using (NumberField.absLogHeight₁_map Complex.ofRealHom x).symm

private lemma matveevLowerBoundRHS_three_lt {k : ℕ} {B : ℝ} (hk : 2 ≤ k) (hB6 : 6 ≤ B) :
    PaperLib.Real.matveevLowerBoundRHS 3 k B
      ![(k : ℝ) * Real.log 2, 9 * (k : ℝ) * Real.log (k : ℝ), 7 / 10] <
      3 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log B := by
  rw [PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat]
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk2R
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlogB_gt : (7 / 4 : ℝ) < Real.log B :=
    log_six_gt.trans_le (Real.log_le_log (by norm_num) hB6)
  have hlogB_pos : 0 < Real.log B := by linarith
  have h3rpow : (3 : ℝ) ^ (4.5 : ℝ) < 141 := three_rpow_four_point_five_lt
  have h1k : 1 + Real.log (k : ℝ) ≤ (245 / 100 : ℝ) * Real.log (k : ℝ) := by linarith
  have h1B : 1 + Real.log B ≤ (158 / 100 : ℝ) * Real.log B := by linarith
  have hvar_pos : 0 < (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log B := by positivity
  calc
    1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ 2 * (1 + Real.log (k : ℝ)) *
        (1 + Real.log B) * ((k : ℝ) * Real.log 2 * (9 * (k : ℝ) * Real.log (k : ℝ)) * (7 / 10))
      ≤ 1.4 * 30 ^ (3 + 3) * 141 * (k : ℝ) ^ 2 * ((245 / 100 : ℝ) * Real.log (k : ℝ)) *
          ((158 / 100 : ℝ) * Real.log B) *
          ((k : ℝ) * (7 / 10) * (9 * (k : ℝ) * Real.log (k : ℝ)) * (7 / 10)) := by
        gcongr
    _ = (1.4 * 30 ^ (3 + 3) * 141 * (245 / 100 : ℝ) * (158 / 100 : ℝ) *
          (7 / 10) * 9 * (7 / 10)) * ((k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log B) := by
        ring
    _ < (3 * 10 ^ 12 : ℝ) * ((k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log B) :=
        mul_lt_mul_of_pos_right (by norm_num) hvar_pos
    _ = 3 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log B := by ring

private lemma guzman_finish_lemma3_1 {k n : ℕ} {α : ℝ} (hk : 2 ≤ k) (hn3 : 3 ≤ n)
    (hα_gt : (3 / 2 : ℝ) < α)
    (hbound : (n : ℝ) * Real.log α - Real.log (11 / 3) <
      3 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log ((n : ℝ) + 3)) :
    (n : ℝ) < 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk2R
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogB_le : Real.log ((n : ℝ) + 3) ≤ 2 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ) + 3)
      (by nlinarith : (n : ℝ) + 3 ≤ (n : ℝ) ^ 2)
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hmain_step : (n : ℝ) * Real.log α - Real.log (11 / 3) <
      6 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogB_le
      (by positivity : 0 ≤ 3 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2)
    linarith
  have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 :=
    (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ pow_le_pow_left₀ zero_le_two hk2R 4
  have hlk2 : (1 / 4 : ℝ) ≤ Real.log (k : ℝ) ^ 2 := by nlinarith
  have hprod4 : (4 : ℝ) ≤ (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 := by nlinarith
  have hvar_ge : (2 : ℝ) ≤ (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log (n : ℝ) := by nlinarith
  have hlogα_gt : (2 / 5 : ℝ) < Real.log α :=
    log_three_halves_gt.trans (Real.log_lt_log (by norm_num) hα_gt)
  set T : ℝ := 2 * 10 ^ 13 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2
  have hdiv_lt : (n : ℝ) / Real.log (n : ℝ) ^ (1 : ℝ) < T := by
    rw [Real.rpow_one, div_lt_iff₀ hlogn_pos]
    have h11 : Real.log (11 / 3 : ℝ) < 2 := log_eleven_thirds_lt_two
    have hn_mul : (n : ℝ) * (2 / 5 : ℝ) < (n : ℝ) * Real.log α :=
      mul_lt_mul_of_pos_left hlogα_gt (by linarith)
    dsimp [T]
    linarith
  have hT_gt : (4 * (1 : ℝ) ^ 2) ^ (1 : ℝ) < T := by
    rw [one_pow, mul_one, Real.rpow_one]
    dsimp [T]
    linarith
  have hguz := guzman_luca_bound le_rfl hT_gt hdiv_lt
  rw [Real.rpow_one, Real.rpow_one] at hguz
  have hlogT_eq : Real.log T =
      Real.log (2 * 10 ^ 13 : ℝ) + 4 * Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ)) := by
    dsimp [T]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogT_lt : Real.log T < 50 * Real.log (k : ℝ) := by
    rw [hlogT_eq]
    have h1 : Real.log (2 * 10 ^ 13 : ℝ) < 31 := log_two_mul_ten_pow_thirteen_lt
    have h2 : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 2 := log_le_half_self hlogk_pos
    linarith
  have hT_pos : 0 < T := by linarith
  have hfin : 2 * T * Real.log T < 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 := by
    have hstep := mul_lt_mul_of_pos_left hlogT_lt (by linarith : 0 < 2 * T)
    have hident : 2 * T * (50 * Real.log (k : ℝ)) =
        2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 := by
      dsimp [T]; ring
    linarith
  exact hguz.trans hfin

/-- Matveev upper bound on the recurrence index: for any solution to $3 L_n^{(k)} = 2^p + 1$
with $2 \le k < n$ and an odd prime $p \ge 3$, we have $n < 2 \cdot 10^{15} k^4 (\log k)^3$. -/
theorem lemma3_1_bound {k n p : ℕ} (hk : 2 ≤ k) (hnk : k < n) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    (n : ℝ) < 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 := by
  set α : ℝ := dominantRoot k
  set f : ℝ := auxRatFun k α
  set g : ℝ := 3 * (2 * α - 1) * f
  have hα_pos : 0 < α := dominantRoot_pos hk
  have hα_gt : (3 / 2 : ℝ) < α := three_halves_lt_dominantRoot hk
  have hα_lt2 : α < 2 := dominantRoot_lt_two hk
  have hf_gt : (1 / 2 : ℝ) < f := half_lt_auxRatFun_dominantRoot hk
  have hf_le : f ≤ 3 / 4 := auxRatFun_dominantRoot_le_three_fourths hk
  have hg_gt3 : (3 : ℝ) < g := by dsimp [g]; nlinarith only [hα_gt, hf_gt]
  have hg_lt8 : g < 8 := by dsimp [g]; nlinarith only [hα_gt, hα_lt2, hf_gt, hf_le]
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk2R
  let E : IntermediateField ℚ ℝ := ℚ⟮α⟯
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  have hD : Module.finrank ℚ E = k := finrank_adjoin_dominantRoot hk
  let αE : E := AdjoinSimple.gen ℚ α
  let fE : E := (αE - 1) / (2 + ((k : E) + 1) * (αE - 2))
  let gE : E := 3 * (2 * αE - 1) * fE
  have hαE_coe : (αE : ℝ) = α := AdjoinSimple.coe_gen ℚ α
  have hfE_coe : (fE : ℝ) = f := by
    have hval : (fE : ℝ) = ((αE : ℝ) - 1) / (2 + ((k : ℝ) + 1) * ((αE : ℝ) - 2)) := by
      change E.val ((αE - 1) / (2 + ((k : E) + 1) * (αE - 2))) = _
      simp only [map_div₀, map_sub, map_add, map_mul, map_natCast, map_one, map_ofNat]
      rfl
    rw [hval, hαE_coe, ← auxRatFun_def]
  have hgE_coe : (gE : ℝ) = g := by
    change 3 * (2 * (αE : ℝ) - 1) * (fE : ℝ) = g
    rw [hαE_coe, hfE_coe]
  let γ : Fin 3 → E := ![2, gE, αE]
  let b : Fin 3 → ℤ := ![(p : ℤ), -1, -((n - 1 : ℕ) : ℤ)]
  let B : ℝ := (n : ℝ) + 3
  let A : Fin 3 → ℝ := ![(k : ℝ) * Real.log 2, 9 * (k : ℝ) * Real.log (k : ℝ), 7 / 10]
  have hγ0_coe : ((γ 0 : E) : ℝ) = 2 := map_ofNat E.val 2
  have hγ1_coe : ((γ 1 : E) : ℝ) = g := hgE_coe
  have hγ2_coe : ((γ 2 : E) : ℝ) = α := hαE_coe
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      (2 : ℝ) ^ p * g⁻¹ * α ^ (-(n - 1 : ℤ)) - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]
    have hexp : -((n - 1 : ℕ) : ℤ) = -((n : ℤ) - 1) := by omega
    simp only [hγ0_coe, hγ1_coe, hγ2_coe, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_natCast, zpow_neg_one, hexp]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · change 0 < ((γ 0 : E) : ℝ); rw [hγ0_coe]; norm_num
    · change 0 < ((γ 1 : E) : ℝ); rw [hγ1_coe]; linarith only [hg_gt3]
    · change 0 < ((γ 2 : E) : ℝ); rw [hγ2_coe]; exact hα_pos
  have hb_ne : ∀ i : Fin 3, b i ≠ 0 := by
    intro i; fin_cases i
    · change (p : ℤ) ≠ 0; omega
    · change (-1 : ℤ) ≠ 0; norm_num
    · change -((n - 1 : ℕ) : ℤ) ≠ 0; omega
  have hΛ_ne : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hΛ_eq]
    exact gammaOne_ne_zero hk (by omega) hp3
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := by
    have hp_lt : p < n + 3 := prime_lt_add_three_of_solution hk (by omega) hp hp3 hsol
    intro i; fin_cases i
    · change |((p : ℤ) : ℝ)| ≤ (n : ℝ) + 3
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p)]
      exact_mod_cast hp_lt.le
    · change |((-1 : ℤ) : ℝ)| ≤ (n : ℝ) + 3
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      norm_num; linarith only [hn0]
    · change |((-((n - 1 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) + 3
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith only [hle]
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    rw [hD]
    intro i; fin_cases i
    · change max ((k : ℝ) * NumberField.absLogHeight₁ ((γ 0 : E) : ℝ))
        (max |Real.log ((γ 0 : E) : ℝ)| 0.16) ≤ (k : ℝ) * Real.log 2
      rw [hγ0_coe]
      have hh2 : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
        rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, NumberField.absLogHeight₁_ratCast,
          show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast]
        norm_num
      rw [hh2, abs_of_nonneg (Real.log_nonneg one_le_two)]
      refine max_le le_rfl (max_le ?_ ?_)
      · nlinarith only [hk2R, hlog2_gt]
      · nlinarith only [hk2R, hlog2_gt]
    · change max ((k : ℝ) * NumberField.absLogHeight₁ ((γ 1 : E) : ℝ))
        (max |Real.log ((γ 1 : E) : ℝ)| 0.16) ≤ 9 * (k : ℝ) * Real.log (k : ℝ)
      rw [hγ1_coe]
      have hhg : NumberField.absLogHeight₁ g < 9 * Real.log (k : ℝ) := by
        rw [absLogHeight₁_ofReal_eq]
        have hgC : (g : ℂ) = (3 : ℂ) * (2 * (α : ℂ) - 1) * auxRatFunC k (α : ℂ) := by
          dsimp [g, f]
          rw [← ofReal_auxRatFun]
          push_cast
          rfl
        rw [hgC]
        exact absLogHeight₁_gammaTwo_lt hk
      have hlogg : |Real.log g| < 3 * Real.log 2 := by
        rw [abs_of_pos (Real.log_pos (by linarith only [hg_gt3]))]
        have hlt : Real.log g < Real.log ((2 : ℝ) ^ 3) :=
          Real.log_lt_log (by linarith only [hg_gt3]) (by linarith only [hg_lt8])
        rw [Real.log_pow] at hlt
        push_cast at hlt
        exact hlt
      refine max_le ?_ (max_le ?_ ?_)
      · nlinarith only [hk2R, hhg]
      · nlinarith only [hk2R, hlog2_gt, hlogk_ge, hlogg]
      · nlinarith only [hk2R, hlog2_gt, hlogk_ge]
    · change max ((k : ℝ) * NumberField.absLogHeight₁ ((γ 2 : E) : ℝ))
        (max |Real.log ((γ 2 : E) : ℝ)| 0.16) ≤ 7 / 10
      rw [hγ2_coe]
      have hhα : (k : ℝ) * NumberField.absLogHeight₁ α = Real.log α := by
        rw [absLogHeight₁_ofReal_eq, absLogHeight₁_dominantRoot_eq hk,
          mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
      have hlogα_pos : 0 < Real.log α := Real.log_pos (by linarith only [hα_gt])
      have hlogα_lt : Real.log α < 7 / 10 :=
        (Real.log_lt_log hα_pos hα_lt2).trans hlog2_lt
      rw [hhα, abs_of_pos hlogα_pos]
      exact max_le hlogα_lt.le (max_le hlogα_lt.le (by norm_num))
  have hmat := PaperLib.Real.matveev_linearForm_log (by decide : 1 ≤ 3) E γ b B A
    hγ_pos hb_ne hΛ_ne hB hA
  rw [hD, hΛ_eq] at hmat
  have hup := abs_gammaOne_lt hk (by omega) hsol
  have hlog_up : Real.log |(2 : ℝ) ^ p * g⁻¹ * α ^ (-(n - 1 : ℤ)) - 1| <
      Real.log (11 / 3) - (n : ℝ) * Real.log α := by
    have habs_pos : 0 < |(2 : ℝ) ^ p * g⁻¹ * α ^ (-(n - 1 : ℤ)) - 1| :=
      abs_pos.mpr (gammaOne_ne_zero hk (by omega) hp3)
    have h1 := Real.log_lt_log habs_pos hup
    rw [Real.log_mul (by norm_num) (zpow_pos hα_pos _).ne', Real.log_zpow] at h1
    push_cast at h1
    linarith only [h1]
  have hB6 : (6 : ℝ) ≤ B := by
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    dsimp [B]; linarith only [hn3R]
  have hrhs_lt := matveevLowerBoundRHS_three_lt hk hB6
  have hcomb : (n : ℝ) * Real.log α - Real.log (11 / 3) <
      3 * 10 ^ 12 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 2 * Real.log ((n : ℝ) + 3) := by
    linarith only [hmat, hlog_up, hrhs_lt]
  exact guzman_finish_lemma3_1 hk (by omega) hα_gt hcomb

/-- Initial numerical upper bound for $k \le 190$: for any solution to $3 L_n^{(k)} = 2^p + 1$
with $2 \le k \le 190$, $k < n$, and an odd prime $p \ge 3$, we have $n < 10^{29}$. -/
theorem index_lt_ten_pow_twentyNine_of_le_190 {k n p : ℕ} (hk : 2 ≤ k) (hk190 : k ≤ 190)
    (hnk : k < n) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    (n : ℝ) < 10 ^ 29 := by
  have hlem := lemma3_1_bound hk hnk hp hp3 hsol
  have hk_le : (k : ℝ) ≤ 190 := by exact_mod_cast hk190
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlogk_lt : Real.log (k : ℝ) < 6 := by
    have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ 8) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  have hk4_le : (k : ℝ) ^ 4 ≤ 190 ^ 4 := pow_le_pow_left₀ (by positivity) hk_le 4
  have hlog3_le : Real.log (k : ℝ) ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ hlogk_nonneg hlogk_lt.le 3
  have hprod : 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 ≤
      2 * 10 ^ 15 * 190 ^ 4 * 6 ^ 3 := by gcongr
  have hnum : (2 * 10 ^ 15 * 190 ^ 4 * 6 ^ 3 : ℝ) < 10 ^ 29 := by norm_num
  linarith

/-- **Sharp ceiling for $k \le 86$.** For any solution to $3 L_n^{(k)} = 2^p + 1$ with
$2 \le k \le 86$, $k < n$, and an odd prime $p \ge 3$, we have $n - 1 \le 10^{25}$. -/
theorem index_sub_one_le_ten_pow_twentyFive_of_le_86 {k n p : ℕ} (hk : 2 ≤ k) (hk86 : k ≤ 86)
    (hnk : k < n) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    n - 1 ≤ 10 ^ 25 := by
  have hlem := lemma3_1_bound hk hnk hp hp3 hsol
  have hk_le : (k : ℝ) ≤ 86 := by exact_mod_cast hk86
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlogk_lt : Real.log (k : ℝ) < 9 / 2 :=
    (Real.log_le_log (by positivity) (by linarith : (k : ℝ) ≤ 87)).trans_lt log_eightySeven_lt
  have hk4_le : (k : ℝ) ^ 4 ≤ 86 ^ 4 := pow_le_pow_left₀ (by positivity) hk_le 4
  have hlog3_le : Real.log (k : ℝ) ^ 3 ≤ (9 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hlogk_nonneg hlogk_lt.le 3
  have hprod : 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 ≤
      2 * 10 ^ 15 * 86 ^ 4 * (9 / 2 : ℝ) ^ 3 := by gcongr
  have hnum : (2 * 10 ^ 15 * 86 ^ 4 * (9 / 2 : ℝ) ^ 3 : ℝ) < 10 ^ 25 := by norm_num
  have hn_lt : (n : ℝ) < (10 ^ 25 : ℕ) := by
    push_cast
    linarith
  have hn_nat : n < 10 ^ 25 := by exact_mod_cast hn_lt
  omega

end Lemma31

/-! ### 4. Section 3.2.2 ($k > 190$) and Sharp Large-$k$ Elimination ($k \ge 87$) -/

section LargeKElimination

private lemma pow_fourteen_succ_le {k : ℕ} (hk : 20 ≤ k) : (k + 1) ^ 14 ≤ 2 * k ^ 14 := by
  have hlin : 20 * (k + 1) ≤ 21 * k := by omega
  have hpow : (20 * (k + 1)) ^ 14 ≤ (21 * k) ^ 14 := Nat.pow_le_pow_left hlin 14
  rw [mul_pow, mul_pow] at hpow
  have hc : 21 ^ 14 ≤ 2 * 20 ^ 14 := by decide
  have h1 : 20 ^ 14 * (k + 1) ^ 14 ≤ 20 ^ 14 * (2 * k ^ 14) :=
    hpow.trans (by
      calc 21 ^ 14 * k ^ 14 ≤ (2 * 20 ^ 14) * k ^ 14 := Nat.mul_le_mul_right _ hc
        _ = 20 ^ 14 * (2 * k ^ 14) := by ring)
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

private lemma nat_bound_191 {k : ℕ} (hk : 191 ≤ k) :
    (2 * 10 ^ 15) ^ 2 * k ^ 14 < 20 ^ 6 * 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep := pow_fourteen_succ_le (k := 191 + m) (by omega)
    rw [show 191 + (m + 1) = (191 + m) + 1 by omega]
    calc (2 * 10 ^ 15) ^ 2 * (191 + m + 1) ^ 14
        ≤ (2 * 10 ^ 15) ^ 2 * (2 * (191 + m) ^ 14) := Nat.mul_le_mul_left _ hstep
      _ = 2 * ((2 * 10 ^ 15) ^ 2 * (191 + m) ^ 14) := by ring
      _ < 2 * (20 ^ 6 * 2 ^ (191 + m)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 20 ^ 6 * 2 ^ (191 + m + 1) := by rw [pow_succ']; ring

/-- Asymptotic comparison for $k \ge 191$: $2 \cdot 10^{15} k^4 (\log k)^3 < 2^{k / 2}$. -/
theorem lemma3_1_bound_lt_two_pow_half {k : ℕ} (hk : 191 ≤ k) :
    2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 < (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hk_ge : (191 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) / 20 := by
    have h191 : Real.log (191 : ℝ) < 8 := by
      have h1 : Real.log (191 : ℝ) ≤ Real.log ((2 : ℝ) ^ 8) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [Real.log_two_lt_d9]
    have hdiv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 191 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hdiv
    linarith
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hlhs_le : 2 * 10 ^ 15 * (k : ℝ) ^ 4 * Real.log (k : ℝ) ^ 3 ≤
      2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 20) ^ 3 := by
    gcongr
  have hnatR : ((2 * 10 ^ 15 : ℝ) ^ 2) * (k : ℝ) ^ 14 < (20 : ℝ) ^ 6 * (2 : ℝ) ^ k := by
    exact_mod_cast nat_bound_191 hk
  have hsq_lt : (2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 20) ^ 3) ^ 2 <
      ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
    have hrhs_sq : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hlhs_sq : (2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 20) ^ 3) ^ 2 =
        ((2 * 10 ^ 15 : ℝ) ^ 2 * (k : ℝ) ^ 14) / (20 : ℝ) ^ 6 := by ring
    rw [hrhs_sq, hlhs_sq]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (20 : ℝ) ^ 6)).mpr (by linarith)
  have hpos_r : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := (Real.rpow_pos_of_pos two_pos _).le
  have hpos_l : 0 ≤ 2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 20) ^ 3 := by positivity
  have hstrict : 2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 20) ^ 3 < (2 : ℝ) ^ ((k : ℝ) / 2) := by
    nlinarith
  exact hlhs_le.trans_lt hstrict

/-- Non-existence of solutions for $k > 190$: there is no solution to $3 L_n^{(k)} = 2^p + 1$
with $k > 190$, $k < n$, and an odd prime $p \ge 3$. -/
theorem no_solution_of_gt_190 {k n p : ℕ} (hk : 190 < k) (hnk : k < n) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) : False := by
  have hk2 : 2 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) :=
    (lemma3_1_bound hk2 hnk hp hp3 hsol).trans (lemma3_1_bound_lt_two_pow_half (by omega))
  set D : ℝ :=
    auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)
  have h1 := abs_kLucasNat_sub_dominant_lt_three_halves hk2 hn1
  have h2 := abs_dominant_sub_three_mul_two_pow_lt hk2 hn1 hn_lt
  have hsolR : (kLucasNat k n : ℝ) = ((2 : ℝ) ^ p + 1) / 3 := by
    have hcast : 3 * (kLucasNat k n : ℝ) = (2 : ℝ) ^ p + 1 := by exact_mod_cast hsol
    linarith
  set r : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have h2n_eq : 3 * (2 : ℝ) ^ ((n : ℤ) - 2) * (36 / r) = 27 * (2 : ℝ) ^ n / r := by
    have hpow : (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ n / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      norm_num
    rw [hpow]; ring
  have htri : |(2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)| < 11 / 6 + 27 * (2 : ℝ) ^ n / r := by
    rw [show (2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2) =
        ((kLucasNat k n : ℝ) - D) + (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)) - 1 / 3 by
      rw [hsolR]; ring]
    have hle1 := abs_sub (((kLucasNat k n : ℝ) - D) + (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2))) (1 / 3)
    have hle2 := abs_add_le ((kLucasNat k n : ℝ) - D) (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hle1
    linarith [h2n_eq]
  have hr_lt_2n : r < (2 : ℝ) ^ n := by
    have hexp : (k : ℝ) / 2 < (n : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
      linarith
    calc r = (2 : ℝ) ^ ((k : ℝ) / 2) := rfl
      _ < (2 : ℝ) ^ (n : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have h11_lt : (11 / 6 : ℝ) < 27 * (2 : ℝ) ^ n / r := by
    rw [lt_div_iff₀ hr_pos]
    linarith
  have h54 : |(2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)| < 54 * (2 : ℝ) ^ n / r := by
    have hadd : 27 * (2 : ℝ) ^ n / r + 27 * (2 : ℝ) ^ n / r = 54 * (2 : ℝ) ^ n / r := by ring
    linarith [htri, h11_lt, hadd]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 2) := by positivity
  have hmul := mul_lt_mul_of_pos_left h54 (div_pos (by norm_num : (0 : ℝ) < 3) hpow_pos)
  have hlhs_eq :
      (3 / (2 : ℝ) ^ ((n : ℤ) - 2)) * |(2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)| =
        |9 - (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2)| := by
    rw [← abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hpow_pos), ← abs_mul, abs_sub_comm]
    congr 1
    have hdiv : (2 : ℝ) ^ p / (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) := by
      rw [← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [← hdiv]; field_simp; ring
  have hrhs_eq :
      (3 / (2 : ℝ) ^ ((n : ℤ) - 2)) * (54 * (2 : ℝ) ^ n / r) = 648 / r := by
    have hpow : (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ n / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      norm_num
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpow]; field_simp [h2n_ne, hr_pos.ne']; ring
  rw [hlhs_eq, hrhs_eq] at hmul
  have hp_lt : p < n + 2 := prime_lt_add_two_of_k_lt hk2 hnk hsol
  have hpow_le8 : (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) ≤ 8 := by
    have hle : (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) ≤ (2 : ℝ) ^ (3 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact hle.trans_eq (by norm_num)
  have hge1 : (1 : ℝ) ≤ |9 - (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2)| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hr_lt : r < 648 := by
    have h1 : (1 : ℝ) < 648 / r := hge1.trans_lt hmul
    rwa [lt_div_iff₀ hr_pos, one_mul] at h1
  have h2k_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ (19 : ℕ) := by
    have hr_sq : r ^ 2 = (2 : ℝ) ^ k := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hsq : r ^ 2 < 648 ^ 2 := by nlinarith
    linarith [show (648 : ℝ) ^ 2 < (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have h2k_ge : (2 : ℝ) ^ (19 : ℕ) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ one_le_two (by omega)
  linarith

private lemma pow_seven_succ_le {k : ℕ} (hk : 10 ≤ k) : (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
  have hlin : 10 * (k + 1) ≤ 11 * k := by omega
  have hpow : (10 * (k + 1)) ^ 7 ≤ (11 * k) ^ 7 := Nat.pow_le_pow_left hlin 7
  rw [mul_pow, mul_pow] at hpow
  have hc : 11 ^ 7 ≤ 2 * 10 ^ 7 := by decide
  have h1 : 10 ^ 7 * (k + 1) ^ 7 ≤ 10 ^ 7 * (2 * k ^ 7) :=
    hpow.trans (by
      calc 11 ^ 7 * k ^ 7 ≤ (2 * 10 ^ 7) * k ^ 7 := Nat.mul_le_mul_right _ hc
        _ = 10 ^ 7 * (2 * k ^ 7) := by ring)
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

private lemma nat_bound_87 {k : ℕ} (hk : 87 ≤ k) :
    2 * 10 ^ 16 * k ^ 7 + 14 * 18 ^ 3 ≤ 18 ^ 3 * 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep := pow_seven_succ_le (k := 87 + m) (by omega)
    rw [show 87 + (m + 1) = (87 + m) + 1 by omega]
    calc 2 * 10 ^ 16 * (87 + m + 1) ^ 7 + 14 * 18 ^ 3
        ≤ 2 * 10 ^ 16 * (2 * (87 + m) ^ 7) + 14 * 18 ^ 3 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep) _
      _ ≤ 2 * (2 * 10 ^ 16 * (87 + m) ^ 7 + 14 * 18 ^ 3) := by omega
      _ ≤ 2 * (18 ^ 3 * 2 ^ (87 + m)) := Nat.mul_le_mul_left 2 ih
      _ = 18 ^ 3 * 2 ^ (87 + m + 1) := by rw [pow_succ']; ring

/-- **Sharp large-$k$ elimination ($k \ge 87$).** There is no solution to
$3 L_n^{(k)} = 2^p + 1$ with $k \ge 87$, $k < n$, and an odd prime $p \ge 3$. -/
theorem no_solution_of_ge_87 {k n p : ℕ} (hk : 87 ≤ k) (hnk : k < n) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) : False := by
  have hk_ge : (87 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) / 18 := by
    have h87 : Real.log (87 : ℝ) < 9 / 2 := log_eightySeven_lt
    have hdiv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 87 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hdiv
    linarith
  have hlem := lemma3_1_bound (by omega) hnk hp hp3 hsol
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hn_lt : (n : ℝ) < 2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 18) ^ 3 :=
    hlem.trans_le (by gcongr)
  have hnatR : 2 * 10 ^ 16 * (k : ℝ) ^ 7 + 14 * (18 : ℝ) ^ 3 ≤ (18 : ℝ) ^ 3 * (2 : ℝ) ^ k := by
    exact_mod_cast nat_bound_87 hk
  have hsmallR : 10 * (n : ℝ) + 14 ≤ (2 : ℝ) ^ k := by
    have hrew : 10 * (2 * 10 ^ 15 * (k : ℝ) ^ 4 * ((k : ℝ) / 18) ^ 3) + 14 =
        (2 * 10 ^ 16 * (k : ℝ) ^ 7 + 14 * (18 : ℝ) ^ 3) / (18 : ℝ) ^ 3 := by ring
    have hdiv_le : (2 * 10 ^ 16 * (k : ℝ) ^ 7 + 14 * (18 : ℝ) ^ 3) / (18 : ℝ) ^ 3 ≤
        (2 : ℝ) ^ k := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 3)]
      linarith
    linarith
  have hsmall : 10 * n + 14 ≤ 2 ^ k := by exact_mod_cast hsmallR
  exact no_solution_of_ten_le_k_and_small_n (by omega) hnk hsol hsmall

end LargeKElimination

end Papers.arxiv_2602_20387
