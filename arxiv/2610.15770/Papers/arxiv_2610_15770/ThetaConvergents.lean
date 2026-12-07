module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khady Faye, Bernadette Faye, "Tribonacci
   numbers that are palindromic concatenations of two distinct repdigits", arXiv:2610.15770,
   https://arxiv.org/abs/2610.15770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2610_15770.Preliminaries
public import Papers.arxiv_2610_15770.RepdigitPalindrome

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_15770.ReductionTools

/-!
# Continued-Fraction Convergents of $\theta = \log_{10} \alpha$ and Dujella–Pethő Reductions

This module formalizes the Baker–Davenport / Dujella–Pethő bound-reduction stage of Khady Faye and
Bernadette Faye, *Tribonacci numbers that are palindromic concatenations of two distinct repdigits*
(`arXiv:2610.15770v1`), under standard Lean axioms:

1. **Irrationality and multi-precision enclosures of $\theta = \log \alpha / \log 10$**:
   irrationality of `tribonacciTheta` proved Galois-theoretically via the complex conjugate
   embedding $\sigma : \mathbb{Q}(\alpha) \hookrightarrow \mathbb{C}$ sending $\alpha \mapsto \beta$
   with $|\beta| < 1$, an $80$-decimal-digit enclosure of `tribonacciAlpha`, a $78$-decimal-digit
   enclosure of $\log \alpha$, and a $75$-decimal-digit enclosure of `tribonacciTheta`.
2. **Legendre-certified continued-fraction convergents of $\theta$**: four explicit reduced
   convergents $(p_{61}, q_{61})$, $(p_{62}, q_{62})$, $(p_{63}, q_{63})$, and $(p_{65}, q_{65})$
   satisfying $q > 6 M$ at $M = 2 \times 10^{32}$ and $|\theta - p / q| < 1 / (2 q^2)$.
3. **Unconditional Step 1 and Step 2 Dujella–Pethő eliminations and intended-domain non-vacuity**:
   a $50$-decimal-digit enclosure of $\log(9 g(\alpha))$, $48$-decimal-digit enclosures of the
   inhomogeneous shifts $\mu_1(d_1)$ and $\mu_2(d_1, d_2, \ell)$, a joint intended-domain witness
   confirming simultaneous satisfiability of all Dujella–Pethő hypotheses on the paper's cubic
   logarithmic constants, unconditional elimination of the first linear form for $\ell \ge 37$
   across all $1 \le d_1 \le 9$, and unconditional elimination of the second linear form for
   $k \ge 39$ across all $2{,}916$ admissible triples $(\ell, d_1, d_2)$ with $1 \le \ell \le 36$.

## Main declarations

- `Papers.arxiv_2610_15770.tribonacciTheta`,
  `Papers.arxiv_2610_15770.irrational_tribonacciTheta`,
  `Papers.arxiv_2610_15770.tribonacciAlpha_scaled80_bounds`,
  `Papers.arxiv_2610_15770.log_tribonacciAlpha_scaled78_bounds`,
  `Papers.arxiv_2610_15770.tribonacciTheta_scaled75_bounds`: irrationality and high-precision
  rational enclosures of $\alpha$, $\log \alpha$, and $\theta = \log \alpha / \log 10$.
- `Papers.arxiv_2610_15770.exists_tribonacciTheta_convergent_61`,
  `Papers.arxiv_2610_15770.exists_tribonacciTheta_convergent_62`,
  `Papers.arxiv_2610_15770.exists_tribonacciTheta_convergent_63`,
  `Papers.arxiv_2610_15770.exists_tribonacciTheta_convergent_65`: certified continued-fraction
  convergents of `tribonacciTheta` with denominators exceeding $6 \times (2 \times 10^{32})$.
- `Papers.arxiv_2610_15770.tribonacciMu1`, `Papers.arxiv_2610_15770.tribonacciMu2`,
  `Papers.arxiv_2610_15770.log_nine_mul_tribonacciGAlpha_scaled50_bounds`: inhomogeneous
  logarithmic shifts $\mu_{d_1}$ and $\mu_{2, d_1, d_2, \ell}$ and the $50$-digit enclosure of
  $\log(9 g(\alpha))$.
- `Papers.arxiv_2610_15770.exists_dujella_petho_tribonacci_witness`: intended-domain joint
  non-vacuity witness for `dujella_petho` at $M = 2 \times 10^{32}$, $\tau = \theta$, and
  $\mu = \mu_1(1)$.
- `Papers.arxiv_2610_15770.not_step1_linear_form_of_ge_37`,
  `Papers.arxiv_2610_15770.not_step1_log_form_of_ge_37`,
  `Papers.arxiv_2610_15770.not_step2_linear_form_of_ge_39`,
  `Papers.arxiv_2610_15770.not_step2_log_form_of_ge_39`: unconditional Dujella–Pethő elimination
  engines establishing $\ell \le 36$ and $\ell + m \le 38$.

## Source correspondence

- `tribonacci_palindrome_concatenation_v4.tex`, Section 3.2
  (lines 620–706): Eqs. (20)–(21), Lemma 3.5, the second linear-form reduction on $\Gamma_2$, and
  Lemma 3.6.

## Formalization notes

None in this section.
-/

public section

namespace Papers.arxiv_2610_15770

/-! ### 1. Irrationality and High-Precision Enclosures of `α`, `log α`, and `θ` -/

/-- Base-$10$ logarithm $\theta = \log \alpha / \log 10$ of the dominant Tribonacci root
$\alpha$. -/
noncomputable def tribonacciTheta : ℝ :=
  Real.log tribonacciAlpha / Real.log 10

/-- Definitional unfolding of `tribonacciTheta`. -/
theorem tribonacciTheta_def :
    tribonacciTheta = Real.log tribonacciAlpha / Real.log 10 := by
  rfl

/-- Strict positivity $0 < \theta$ of `tribonacciTheta`. -/
theorem tribonacciTheta_pos : 0 < tribonacciTheta := by
  rw [tribonacciTheta_def]
  exact div_pos (Real.log_pos one_lt_tribonacciAlpha) (Real.log_pos (by norm_num))

/-- `tribonacciTheta` is irrational: any rational relation $b \log \alpha = a \log 10$
($a, b \ge 1$) would imply $\alpha^b = 10^a$ in $\mathbb{Q}(\alpha)$, and applying the complex
conjugate embedding $\alpha \mapsto \beta$ would give $|\beta|^b = 10^a$, contradicting
$|\beta| < 1$. -/
theorem irrational_tribonacciTheta : Irrational tribonacciTheta := by
  rintro ⟨q, hq⟩
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by
    rw [hq]
    exact tribonacciTheta_pos
  have hq_pos : 0 < q := Rat.cast_pos.mp hq_pos_real
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have ha_pos : 1 ≤ a := by omega
  have hb_pos : 1 ≤ b := q.den_pos
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← ha_cast, Int.cast_natCast]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hlog10_ne : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog_eq : (b : ℝ) * Real.log tribonacciAlpha = (a : ℝ) * Real.log 10 := by
    rw [hq_eq, tribonacciTheta_def, div_eq_div_iff hb_ne hlog10_ne] at hq
    linarith
  have hpow_real : tribonacciAlpha ^ b = (10 : ℝ) ^ a := by
    have hlog_pow : Real.log (tribonacciAlpha ^ b) = Real.log ((10 : ℝ) ^ a) := by
      rw [Real.log_pow, Real.log_pow, hlog_eq]
    have hexp := congrArg Real.exp hlog_pow
    rwa [Real.exp_log (pow_pos tribonacciAlpha_pos b), Real.exp_log (by positivity)] at hexp
  have hpow_field : tribonacciAlphaField ^ b = (10 : tribonacciField) ^ a := by
    apply Subtype.ext
    change (tribonacciAlphaField : ℝ) ^ b = (10 : ℝ) ^ a
    rwa [coe_tribonacciAlphaField]
  have hpow_conj : tribonacciBeta ^ b = (10 : ℂ) ^ a := by
    have hmap := congrArg tribonacciConjHom hpow_field
    simpa only [map_pow, tribonacciConjHom_alpha, map_ofNat] using hmap
  have hnorm : ‖tribonacciBeta‖ ^ b = (10 : ℝ) ^ a := by
    have hn := congrArg norm hpow_conj
    simpa only [norm_pow, Complex.norm_ofNat] using hn
  have hbeta_lt : ‖tribonacciBeta‖ ^ b < 1 := by
    calc ‖tribonacciBeta‖ ^ b
        ≤ ‖tribonacciBeta‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) norm_tribonacciBeta_lt_one.le hb_pos
      _ = ‖tribonacciBeta‖ := pow_one _
      _ < 1 := norm_tribonacciBeta_lt_one
  have hten_ge : (10 : ℝ) ≤ (10 : ℝ) ^ a := by
    calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one 10).symm
      _ ≤ (10 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha_pos
  linarith

/-- $80$-digit integer floor $\lfloor 10^{80} \alpha \rfloor$ of `tribonacciAlpha`. -/
def tribonacciAlphaScaled80 : ℕ :=
  183928675521416113255185256465328660042417874609759224677875863940420322208196642

/-- Definitional unfolding of `tribonacciAlphaScaled80`. -/
theorem tribonacciAlphaScaled80_def :
    tribonacciAlphaScaled80 =
      183928675521416113255185256465328660042417874609759224677875863940420322208196642 := by
  rfl

private lemma scaled_cubic_div_eq {m S : ℝ} (hS : S ≠ 0) :
    (m / S) ^ 3 - (m / S) ^ 2 - (m / S) - 1 =
      (m ^ 3 - m ^ 2 * S - m * S ^ 2 - S ^ 3) / S ^ 3 := by
  field_simp [hS]

private lemma alpha_gt_of_scaled_cubic_neg {m S : ℕ} (hS : 0 < S)
    (hneg : (m : ℤ) ^ 3 - (m : ℤ) ^ 2 * (S : ℤ) - (m : ℤ) * (S : ℤ) ^ 2 - (S : ℤ) ^ 3 < 0) :
    (m : ℝ) / (S : ℝ) < tribonacciAlpha := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  apply tribonacciAlpha_gt_of_eval_neg (by positivity)
  rw [scaled_cubic_div_eq hSR.ne']
  exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) (pow_pos hSR 3)

private lemma alpha_lt_of_scaled_cubic_pos {m S : ℕ} (hS : 0 < S)
    (hpos : 0 < (m : ℤ) ^ 3 - (m : ℤ) ^ 2 * (S : ℤ) - (m : ℤ) * (S : ℤ) ^ 2 - (S : ℤ) ^ 3) :
    tribonacciAlpha < (m : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  apply tribonacciAlpha_lt_of_eval_pos
  rw [scaled_cubic_div_eq hSR.ne']
  exact div_pos (by exact_mod_cast hpos) (pow_pos hSR 3)

/-- Strict $80$-decimal-digit enclosure of `tribonacciAlpha`. -/
theorem tribonacciAlpha_scaled80_bounds :
    (tribonacciAlphaScaled80 : ℝ) / (10 : ℝ) ^ 80 < tribonacciAlpha ∧
      tribonacciAlpha < ((tribonacciAlphaScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 := by
  have hcast : ((10 ^ 80 : ℕ) : ℝ) = (10 : ℝ) ^ 80 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast]
  exact ⟨alpha_gt_of_scaled_cubic_neg (S := 10 ^ 80) (by positivity) (by decide),
    alpha_lt_of_scaled_cubic_pos (S := 10 ^ 80) (by positivity) (by decide)⟩

private def alphaAtanhPLo : ℕ :=
  1079517989558622307554679889591446074201479728830459287469311498392524818066205

private def alphaAtanhPHi : ℕ :=
  1079517989558622307554679889591446074201479728830459287469311498392524818066206

/-- $78$-digit integer floor $\lfloor 10^{78} \log \alpha \rfloor$ of $\log \alpha$. -/
def logTribonacciAlphaScaled78 : ℕ :=
  609377863436006231536803371168398695428539279312854147776289236622515205120319

/-- Definitional unfolding of `logTribonacciAlphaScaled78`. -/
theorem logTribonacciAlphaScaled78_def :
    logTribonacciAlphaScaled78 =
      609377863436006231536803371168398695428539279312854147776289236622515205120319 := by
  rfl

/-- Strict $78$-decimal-digit enclosure of `Real.log tribonacciAlpha`, obtained by decomposing
$\alpha = \frac{9}{5} \cdot \frac{1 + u}{1 - u}$ with $u = (5\alpha - 9)/(5\alpha + 9) < 1/92$ and
evaluating $24$ scaled `atanh` Taylor terms. -/
theorem log_tribonacciAlpha_scaled78_bounds :
    (logTribonacciAlphaScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log tribonacciAlpha ∧
      Real.log tribonacciAlpha < ((logTribonacciAlphaScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 := by
  obtain ⟨hα_lo, hα_hi⟩ := tribonacciAlpha_scaled80_bounds
  have hα_pos := tribonacciAlpha_pos
  set y : ℝ := (5 / 9 : ℝ) * tribonacciAlpha
  have hy_pos : 0 < y := by positivity
  have hlog_eq : Real.log tribonacciAlpha = 2 * Real.log 3 - Real.log 5 + Real.log y := by
    have hα_eq : tribonacciAlpha = (3 : ℝ) ^ 2 / 5 * y := by
      dsimp [y]
      ring
    rw [hα_eq, Real.log_mul (by positivity) hy_pos.ne', Real.log_div (by positivity) (by norm_num),
      Real.log_pow]
    norm_num
  have hy_frac : (y - 1) / (y + 1) = (5 * tribonacciAlpha - 9) / (5 * tribonacciAlpha + 9) := by
    dsimp [y]
    have hden1 : (5 / 9 : ℝ) * tribonacciAlpha + 1 ≠ 0 := by positivity
    have hden2 : 5 * tribonacciAlpha + 9 ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2]
    ring
  have hS_pos : (0 : ℝ) < ((10 ^ 80 : ℕ) : ℝ) := by positivity
  have hS_cast : ((10 ^ 80 : ℕ) : ℝ) = (10 : ℝ) ^ 80 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlo : (alphaAtanhPLo : ℝ) / ((10 ^ 80 : ℕ) : ℝ) ≤ (y - 1) / (y + 1) := by
    rw [hy_frac, div_le_div_iff₀ hS_pos (by positivity)]
    have hdec :
        (9 : ℤ) * ((alphaAtanhPLo : ℤ) + 10 ^ 80) * 10 ^ 80 ≤
          5 * (10 ^ 80 - (alphaAtanhPLo : ℤ)) * (tribonacciAlphaScaled80 : ℤ) := by decide
    have hdecR :
        9 * ((alphaAtanhPLo : ℝ) + (10 : ℝ) ^ 80) * (10 : ℝ) ^ 80 ≤
          5 * ((10 : ℝ) ^ 80 - (alphaAtanhPLo : ℝ)) * (tribonacciAlphaScaled80 : ℝ) := by
      exact_mod_cast hdec
    have hp_lt : (alphaAtanhPLo : ℝ) < (10 : ℝ) ^ 80 := by
      have hp : (alphaAtanhPLo : ℤ) < 10 ^ 80 := by decide
      exact_mod_cast hp
    have hα_mul : (tribonacciAlphaScaled80 : ℝ) < tribonacciAlpha * (10 : ℝ) ^ 80 :=
      (div_lt_iff₀ (by positivity)).mp hα_lo
    rw [hS_cast]
    nlinarith
  have hhi : (y - 1) / (y + 1) ≤ (alphaAtanhPHi : ℝ) / ((10 ^ 80 : ℕ) : ℝ) := by
    rw [hy_frac, div_le_div_iff₀ (by positivity) hS_pos]
    have hdec :
        (5 : ℤ) * (10 ^ 80 - (alphaAtanhPHi : ℤ)) * ((tribonacciAlphaScaled80 : ℤ) + 1) ≤
          9 * ((alphaAtanhPHi : ℤ) + 10 ^ 80) * 10 ^ 80 := by decide
    have hdecR :
        5 * ((10 : ℝ) ^ 80 - (alphaAtanhPHi : ℝ)) * ((tribonacciAlphaScaled80 : ℝ) + 1) ≤
          9 * ((alphaAtanhPHi : ℝ) + (10 : ℝ) ^ 80) * (10 : ℝ) ^ 80 := by
      exact_mod_cast hdec
    have hp_lt : (alphaAtanhPHi : ℝ) < (10 : ℝ) ^ 80 := by
      have hp : (alphaAtanhPHi : ℤ) < 10 ^ 80 := by decide
      exact_mod_cast hp
    have hα_mul : tribonacciAlpha * (10 : ℝ) ^ 80 < (tribonacciAlphaScaled80 : ℝ) + 1 := by
      have h := (lt_div_iff₀ (by positivity)).mp hα_hi
      rwa [Nat.cast_add, Nat.cast_one] at h
    rw [hS_cast]
    nlinarith
  obtain ⟨hat_lo, hat_hi⟩ :=
    atanh_enclosure_of_abs_sub_le (by decide : alphaAtanhPHi < 10 ^ 80) hy_pos hlo hhi 24 (10 ^ 80)
  rw [hS_cast] at hat_lo hat_hi
  obtain ⟨hl3_lo, hl3_hi⟩ := log_three_scaled80_bounds
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_scaled80_bounds
  have hl3_lo' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl3_lo
  have hl3_hi' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl3_hi
  have hl5_lo' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl5_lo
  have hl5_hi' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl5_hi
  rw [Nat.cast_add, Nat.cast_one] at hl3_hi' hl5_hi'
  have hpow80 : (10 : ℝ) ^ 80 = 100 * (10 : ℝ) ^ 78 := by ring
  set lbAt : ℕ := atanhLbScaled alphaAtanhPLo (10 ^ 80) 24 (10 ^ 80)
  set ubAt : ℕ := atanhUbScaled alphaAtanhPHi (10 ^ 80) 24 (10 ^ 80)
  constructor
  · rw [div_lt_iff₀ (by positivity), hlog_eq]
    have hdec :
        logTribonacciAlphaScaled78 * 100 + (logFiveScaled80 + 1) <
          2 * logThreeScaled80 + lbAt := by decide
    have hdecR :
        (logTribonacciAlphaScaled78 : ℝ) * 100 + ((logFiveScaled80 : ℝ) + 1) <
          2 * (logThreeScaled80 : ℝ) + (lbAt : ℝ) := by
      exact_mod_cast hdec
    linarith
  · rw [lt_div_iff₀ (by positivity), hlog_eq, Nat.cast_add, Nat.cast_one]
    have hdec :
        2 * (logThreeScaled80 + 1) + ubAt <
          (logTribonacciAlphaScaled78 + 1) * 100 + logFiveScaled80 := by decide
    have hdecR :
        2 * ((logThreeScaled80 : ℝ) + 1) + (ubAt : ℝ) <
          ((logTribonacciAlphaScaled78 : ℝ) + 1) * 100 + (logFiveScaled80 : ℝ) := by
      exact_mod_cast hdec
    linarith

private lemma affine_le_of_endpoints {t zL zU a B : ℝ}
    (hl : zL < t) (hu : t < zU) (h1 : a * zL ≤ B) (h2 : a * zU ≤ B) : a * t ≤ B := by
  have hconv : (zU - zL) * (a * t - B) = (t - zL) * (a * zU - B) + (zU - t) * (a * zL - B) := by
    ring
  have hprod : (zU - zL) * (a * t - B) ≤ 0 := by
    rw [hconv]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  linarith [nonpos_of_mul_nonpos_right hprod (by linarith : 0 < zU - zL)]

/-- Reusable signed-numerator interval division helper: encloses $x / z$ between $m \cdot 10^{-e_m}$
and $(m + 1) \cdot 10^{-e_m}$ regardless of the sign of $x$ or $m$. -/
private lemma signed_div_pow_ten_bounds {x z : ℝ} {xL xU m : ℤ} {zL zU ex ez em : ℕ}
    (hz_pos : 0 < z)
    (hx_lo : (xL : ℝ) / (10 : ℝ) ^ ex < x) (hx_hi : x < (xU : ℝ) / (10 : ℝ) ^ ex)
    (hz_lo : (zL : ℝ) / (10 : ℝ) ^ ez < z) (hz_hi : z < (zU : ℝ) / (10 : ℝ) ^ ez)
    (hlo1 : m * (zL : ℤ) * 10 ^ ex ≤ xL * 10 ^ em * 10 ^ ez)
    (hlo2 : m * (zU : ℤ) * 10 ^ ex ≤ xL * 10 ^ em * 10 ^ ez)
    (hhi1 : xU * 10 ^ em * 10 ^ ez ≤ (m + 1) * (zL : ℤ) * 10 ^ ex)
    (hhi2 : xU * 10 ^ em * 10 ^ ez ≤ (m + 1) * (zU : ℤ) * 10 ^ ex) :
    (m : ℝ) / (10 : ℝ) ^ em < x / z ∧ x / z < ((m + 1 : ℤ) : ℝ) / (10 : ℝ) ^ em := by
  set Sx : ℝ := (10 : ℝ) ^ ex; set Sz : ℝ := (10 : ℝ) ^ ez; set Sm : ℝ := (10 : ℝ) ^ em
  have hSx : 0 < Sx := by positivity
  have hSz : 0 < Sz := by positivity
  have hSm : 0 < Sm := by positivity
  have hx_lo' : (xL : ℝ) < x * Sx := (div_lt_iff₀ hSx).mp hx_lo
  have hx_hi' : x * Sx < (xU : ℝ) := (lt_div_iff₀ hSx).mp hx_hi
  have hz_lo' : (zL : ℝ) < z * Sz := (div_lt_iff₀ hSz).mp hz_lo
  have hz_hi' : z * Sz < (zU : ℝ) := (lt_div_iff₀ hSz).mp hz_hi
  have hlo1R : ((m : ℝ) * Sx) * (zL : ℝ) ≤ (xL : ℝ) * (Sm * Sz) := by
    linarith [show (m : ℝ) * (zL : ℝ) * Sx ≤ (xL : ℝ) * Sm * Sz by
      dsimp [Sx, Sz, Sm]; exact_mod_cast hlo1]
  have hlo2R : ((m : ℝ) * Sx) * (zU : ℝ) ≤ (xL : ℝ) * (Sm * Sz) := by
    linarith [show (m : ℝ) * (zU : ℝ) * Sx ≤ (xL : ℝ) * Sm * Sz by
      dsimp [Sx, Sz, Sm]; exact_mod_cast hlo2]
  have hhi1R : -(((m + 1 : ℤ) : ℝ) * Sx) * (zL : ℝ) ≤ -((xU : ℝ) * (Sm * Sz)) := by
    linarith [show (xU : ℝ) * Sm * Sz ≤ ((m + 1 : ℤ) : ℝ) * (zL : ℝ) * Sx by
      dsimp [Sx, Sz, Sm]; exact_mod_cast hhi1]
  have hhi2R : -(((m + 1 : ℤ) : ℝ) * Sx) * (zU : ℝ) ≤ -((xU : ℝ) * (Sm * Sz)) := by
    linarith [show (xU : ℝ) * Sm * Sz ≤ ((m + 1 : ℤ) : ℝ) * (zU : ℝ) * Sx by
      dsimp [Sx, Sz, Sm]; exact_mod_cast hhi2]
  have hSzSx : 0 < Sz * Sx := mul_pos hSz hSx
  constructor
  · rw [div_lt_div_iff₀ hSm hz_pos]
    have hle := affine_le_of_endpoints hz_lo' hz_hi' hlo1R hlo2R
    have hlt := mul_lt_mul_of_pos_right hx_lo' (mul_pos hSm hSz)
    exact lt_of_mul_lt_mul_right (by linarith) hSzSx.le
  · rw [div_lt_div_iff₀ hz_pos hSm]
    have hle := affine_le_of_endpoints hz_lo' hz_hi' hhi1R hhi2R
    have hlt := mul_lt_mul_of_pos_right hx_hi' (mul_pos hSm hSz)
    exact lt_of_mul_lt_mul_right (by linarith) hSzSx.le

/-- $75$-digit integer floor $\lfloor 10^{75} \theta \rfloor$ of `tribonacciTheta`. -/
def tribonacciThetaScaled75 : ℕ :=
  264649443484250871916754528130430084224790353464065017812031651427216581839

/-- Definitional unfolding of `tribonacciThetaScaled75`. -/
theorem tribonacciThetaScaled75_def :
    tribonacciThetaScaled75 =
      264649443484250871916754528130430084224790353464065017812031651427216581839 := by
  rfl

/-- Strict $75$-decimal-digit enclosure of `tribonacciTheta`:
$\mathrm{tribonacciThetaScaled75} \cdot 10^{-75} < \theta <
(\mathrm{tribonacciThetaScaled75} + 1) \cdot 10^{-75}$. -/
theorem tribonacciTheta_scaled75_bounds :
    (tribonacciThetaScaled75 : ℝ) / (10 : ℝ) ^ 75 < tribonacciTheta ∧
      tribonacciTheta < ((tribonacciThetaScaled75 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 75 := by
  obtain ⟨hx_lo, hx_hi⟩ := log_tribonacciAlpha_scaled78_bounds
  obtain ⟨hz_lo, hz_hi⟩ := log_ten_scaled80_bounds
  have h := signed_div_pow_ten_bounds
    (xL := logTribonacciAlphaScaled78) (xU := (logTribonacciAlphaScaled78 : ℤ) + 1)
    (m := tribonacciThetaScaled75) (zL := logTenScaled80) (zU := logTenScaled80 + 1)
    (ex := 78) (ez := 80) (em := 75) (Real.log_pos (by norm_num)) hx_lo
    (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
      using hx_hi)
    hz_lo hz_hi (by decide) (by decide) (by decide) (by decide)
  rw [tribonacciTheta_def]
  simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using h

/-! ### 2. Legendre-Certified Continued-Fraction Convergents of `tribonacciTheta` -/

/-- Numerator of the $61$st continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvP61 : ℤ := 478182241833647384805859937191569

/-- Denominator of the $61$st continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvQ61 : ℕ := 1806851492064836782404918380385508

/-- Numerator of the $62$nd continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvP62 : ℤ := 1341009632511071028566373818645201

/-- Denominator of the $62$nd continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvQ62 : ℕ := 5067116767207083507605709005080661

/-- Numerator of the $63$rd continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvP63 : ℤ := 4501211139366860470504981393127172

/-- Denominator of the $63$rd continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvQ63 : ℕ := 17008201793686087305222045395627491

/-- Numerator of the $65$th continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvP65 : ℤ := 19345854189978512910586299391153889

/-- Denominator of the $65$th continued-fraction convergent of `tribonacciTheta`. -/
def tribonacciConvQ65 : ℕ := 73099923941951432728493890587590625

private lemma certify_theta_convergent {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1)
    (hlo : 2 * (q : ℤ) * |(q : ℤ) * (tribonacciThetaScaled75 : ℤ) - p * 10 ^ 75| < 10 ^ 75)
    (hhi :
      2 * (q : ℤ) * |(q : ℤ) * ((tribonacciThetaScaled75 : ℤ) + 1) - p * 10 ^ 75| < 10 ^ 75) :
    ∃ k : ℕ, (tribonacciTheta.convergent k).num = p ∧ (tribonacciTheta.convergent k).den = q := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨hθ_lo, hθ_hi⟩ := tribonacciTheta_scaled75_bounds
  have hθ_lo' : (tribonacciThetaScaled75 : ℝ) < tribonacciTheta * (10 : ℝ) ^ 75 :=
    (div_lt_iff₀ (by positivity)).mp hθ_lo
  have hθ_hi' : tribonacciTheta * (10 : ℝ) ^ 75 < (tribonacciThetaScaled75 : ℝ) + 1 := by
    have h := (lt_div_iff₀ (by positivity)).mp hθ_hi
    rwa [Nat.cast_add, Nat.cast_one] at h
  have hloR :
      2 * (q : ℝ) * |(q : ℝ) * (tribonacciThetaScaled75 : ℝ) - (p : ℝ) * (10 : ℝ) ^ 75| <
        (10 : ℝ) ^ 75 := by exact_mod_cast hlo
  have hhiR :
      2 * (q : ℝ) * |((q : ℝ) * ((tribonacciThetaScaled75 : ℝ) + 1) - (p : ℝ) * (10 : ℝ) ^ 75)| <
        (10 : ℝ) ^ 75 := by exact_mod_cast hhi
  have h1 :
      -(10 : ℝ) ^ 75 <
        2 * (q : ℝ) * ((q : ℝ) * (tribonacciThetaScaled75 : ℝ) - (p : ℝ) * (10 : ℝ) ^ 75) ∧
      2 * (q : ℝ) * ((q : ℝ) * (tribonacciThetaScaled75 : ℝ) - (p : ℝ) * (10 : ℝ) ^ 75) <
        (10 : ℝ) ^ 75 := by
    rw [← abs_lt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
    exact hloR
  have h2 :
      -(10 : ℝ) ^ 75 <
        2 * (q : ℝ) * ((q : ℝ) * ((tribonacciThetaScaled75 : ℝ) + 1) - (p : ℝ) * (10 : ℝ) ^ 75) ∧
      2 * (q : ℝ) * ((q : ℝ) * ((tribonacciThetaScaled75 : ℝ) + 1) - (p : ℝ) * (10 : ℝ) ^ 75) <
        (10 : ℝ) ^ 75 := by
    rw [← abs_lt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
    exact hhiR
  have habs_q : 2 * (q : ℝ) * |tribonacciTheta * (q : ℝ) - (p : ℝ)| < 1 := by
    have hscaled :
        2 * (q : ℝ) * |tribonacciTheta * (q : ℝ) - (p : ℝ)| * (10 : ℝ) ^ 75 <
          (10 : ℝ) ^ 75 := by
      have heq :
          |tribonacciTheta * (q : ℝ) - (p : ℝ)| * (10 : ℝ) ^ 75 =
            |(q : ℝ) * (tribonacciTheta * (10 : ℝ) ^ 75) - (p : ℝ) * (10 : ℝ) ^ 75| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 75), ← abs_mul]
        congr 1
        ring
      rw [mul_assoc, heq, ← abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ)), ← abs_mul, abs_lt]
      constructor <;> nlinarith
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 75 by positivity]
  have happrox : |tribonacciTheta - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2) := by
    have hdiff : tribonacciTheta - (p : ℝ) / (q : ℝ) =
        (tribonacciTheta * (q : ℝ) - (p : ℝ)) / (q : ℝ) := by
      field_simp [hqR.ne']
    rw [hdiff, abs_div, abs_of_pos hqR, div_lt_div_iff₀ hqR (by positivity)]
    nlinarith
  exact exists_convergent_of_rat_approx hq hcop happrox

/-- Certification that `(tribonacciConvP61, tribonacciConvQ61)` is a continued-fraction convergent
of `tribonacciTheta` with denominator exceeding $6 \times (2 \times 10^{32})$. -/
theorem exists_tribonacciTheta_convergent_61 :
    Int.gcd tribonacciConvP61 tribonacciConvQ61 = 1 ∧
      6 * (2 * 10 ^ 32) < tribonacciConvQ61 ∧
      ∃ k : ℕ, (tribonacciTheta.convergent k).num = tribonacciConvP61 ∧
        (tribonacciTheta.convergent k).den = tribonacciConvQ61 :=
  ⟨by decide, by decide, certify_theta_convergent (by decide) (by decide) (by decide) (by decide)⟩

/-- Certification that `(tribonacciConvP62, tribonacciConvQ62)` is a continued-fraction convergent
of `tribonacciTheta` with denominator exceeding $6 \times (2 \times 10^{32})$. -/
theorem exists_tribonacciTheta_convergent_62 :
    Int.gcd tribonacciConvP62 tribonacciConvQ62 = 1 ∧
      6 * (2 * 10 ^ 32) < tribonacciConvQ62 ∧
      ∃ k : ℕ, (tribonacciTheta.convergent k).num = tribonacciConvP62 ∧
        (tribonacciTheta.convergent k).den = tribonacciConvQ62 :=
  ⟨by decide, by decide, certify_theta_convergent (by decide) (by decide) (by decide) (by decide)⟩

/-- Certification that `(tribonacciConvP63, tribonacciConvQ63)` is a continued-fraction convergent
of `tribonacciTheta` with denominator exceeding $6 \times (2 \times 10^{32})$. -/
theorem exists_tribonacciTheta_convergent_63 :
    Int.gcd tribonacciConvP63 tribonacciConvQ63 = 1 ∧
      6 * (2 * 10 ^ 32) < tribonacciConvQ63 ∧
      ∃ k : ℕ, (tribonacciTheta.convergent k).num = tribonacciConvP63 ∧
        (tribonacciTheta.convergent k).den = tribonacciConvQ63 :=
  ⟨by decide, by decide, certify_theta_convergent (by decide) (by decide) (by decide) (by decide)⟩

/-- Certification that `(tribonacciConvP65, tribonacciConvQ65)` is a continued-fraction convergent
of `tribonacciTheta` with denominator exceeding $6 \times (2 \times 10^{32})$. -/
theorem exists_tribonacciTheta_convergent_65 :
    Int.gcd tribonacciConvP65 tribonacciConvQ65 = 1 ∧
      6 * (2 * 10 ^ 32) < tribonacciConvQ65 ∧
      ∃ k : ℕ, (tribonacciTheta.convergent k).num = tribonacciConvP65 ∧
        (tribonacciTheta.convergent k).den = tribonacciConvQ65 :=
  ⟨by decide, by decide, certify_theta_convergent (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 3. Enclosures of `log (9 * g(α))`, `tribonacciMu1`, and `tribonacciMu2` -/

/-- Inhomogeneous logarithmic shift $\mu_1(d_1) = \log(9 g(\alpha) / d_1) / \log 10$ in the first
linear form in logarithms. -/
noncomputable def tribonacciMu1 (d₁ : ℕ) : ℝ :=
  Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) / Real.log 10

/-- Definitional unfolding of `tribonacciMu1`. -/
theorem tribonacciMu1_def (d₁ : ℕ) :
    tribonacciMu1 d₁ = Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) / Real.log 10 := by
  rfl

/-- Inhomogeneous logarithmic shift $\mu_2(d_1, d_2, \ell) = \log(9 g(\alpha) / M(\ell)) / \log 10$
in the second linear form in logarithms. -/
noncomputable def tribonacciMu2 (d₁ d₂ ℓ : ℕ) : ℝ :=
  Real.log (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) / Real.log 10

/-- Definitional unfolding of `tribonacciMu2`. -/
theorem tribonacciMu2_def (d₁ d₂ ℓ : ℕ) :
    tribonacciMu2 d₁ d₂ ℓ =
      Real.log (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) / Real.log 10 := by
  rfl

private def alphaScaled55 : ℕ :=
  18392867552141611325518525646532866004241787460975922467

private def gAlphaAtanhPLo : ℕ :=
  432340251994570237681488416863669691019801573299961

private def gAlphaAtanhPHi : ℕ :=
  432340251994570237681488416863669691019801573299962

/-- $50$-digit integer floor $\lfloor 10^{50} \log(9 g(\alpha)) \rfloor$. -/
def logNineGAlphaScaled50 : ℕ :=
  110725914758341574406419227071456145507352855742592

/-- Definitional unfolding of `logNineGAlphaScaled50`. -/
theorem logNineGAlphaScaled50_def :
    logNineGAlphaScaled50 = 110725914758341574406419227071456145507352855742592 := by
  rfl

/-- Strict $50$-decimal-digit enclosure of `Real.log (9 * tribonacciGAlpha)` via
$9 g(\alpha) = (-36 - 27\alpha + 45\alpha^2)/22 = 3 \cdot \frac{1 + v}{1 - v}$ with $v < 1/231$ and
$12$ scaled `atanh` terms. -/
theorem log_nine_mul_tribonacciGAlpha_scaled50_bounds :
    (logNineGAlphaScaled50 : ℝ) / (10 : ℝ) ^ 50 < Real.log (9 * tribonacciGAlpha) ∧
      Real.log (9 * tribonacciGAlpha) < ((logNineGAlphaScaled50 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 50 := by
  obtain ⟨hα80_lo, hα80_hi⟩ := tribonacciAlpha_scaled80_bounds
  have hα55_lo : (alphaScaled55 : ℝ) / (10 : ℝ) ^ 55 < tribonacciAlpha := by
    refine lt_trans ?_ hα80_lo
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdec : alphaScaled55 * 10 ^ 25 < tribonacciAlphaScaled80 := by decide
    have hdecR : (alphaScaled55 : ℝ) * (10 : ℝ) ^ 25 < (tribonacciAlphaScaled80 : ℝ) := by
      exact_mod_cast hdec
    nlinarith [show (10 : ℝ) ^ 80 = (10 : ℝ) ^ 25 * (10 : ℝ) ^ 55 by ring,
      show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
  have hα55_hi : tribonacciAlpha < ((alphaScaled55 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 55 := by
    refine lt_trans hα80_hi ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdec : tribonacciAlphaScaled80 + 1 < (alphaScaled55 + 1) * 10 ^ 25 := by decide
    have hdecR :
        ((tribonacciAlphaScaled80 + 1 : ℕ) : ℝ) <
          ((alphaScaled55 + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 25 := by
      have h := Nat.cast_lt (α := ℝ).mpr hdec
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    nlinarith [show (10 : ℝ) ^ 80 = (10 : ℝ) ^ 25 * (10 : ℝ) ^ 55 by ring,
      show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
  set y : ℝ := 3 * tribonacciGAlpha
  have hy_pos : 0 < y := mul_pos (by norm_num) tribonacciGAlpha_pos
  have hlog_eq : Real.log (9 * tribonacciGAlpha) = Real.log 3 + Real.log y := by
    have h9 : 9 * tribonacciGAlpha = 3 * y := by dsimp [y]; ring
    rw [h9, Real.log_mul (by norm_num) hy_pos.ne']
  set w : ℝ := 15 * tribonacciAlpha ^ 2 - 9 * tribonacciAlpha
  have hw_lo :
      (15 * (alphaScaled55 : ℝ) ^ 2 - 9 * (alphaScaled55 : ℝ) * (10 : ℝ) ^ 55) /
        ((10 : ℝ) ^ 55) ^ 2 < w := by
    rw [div_lt_iff₀ (by positivity)]
    have hα_mul : (alphaScaled55 : ℝ) < tribonacciAlpha * (10 : ℝ) ^ 55 :=
      (div_lt_iff₀ (by positivity)).mp hα55_lo
    have hsum_gt : 2 * (10 : ℝ) ^ 55 < tribonacciAlpha * (10 : ℝ) ^ 55 + (alphaScaled55 : ℝ) := by
      have hdec : (10 : ℤ) ^ 55 < (alphaScaled55 : ℤ) := by decide
      have hdecR : (10 : ℝ) ^ 55 < (alphaScaled55 : ℝ) := by exact_mod_cast hdec
      nlinarith [one_lt_tribonacciAlpha, show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
    have hdiff :
        w * ((10 : ℝ) ^ 55) ^ 2 -
          (15 * (alphaScaled55 : ℝ) ^ 2 - 9 * (alphaScaled55 : ℝ) * (10 : ℝ) ^ 55) =
        (tribonacciAlpha * (10 : ℝ) ^ 55 - (alphaScaled55 : ℝ)) *
          (15 * (tribonacciAlpha * (10 : ℝ) ^ 55 + (alphaScaled55 : ℝ)) - 9 * (10 : ℝ) ^ 55) := by
      dsimp [w]; ring
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
  have hw_hi :
      w < (15 * ((alphaScaled55 : ℝ) + 1) ^ 2 -
          9 * ((alphaScaled55 : ℝ) + 1) * (10 : ℝ) ^ 55) / ((10 : ℝ) ^ 55) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hα_mul : tribonacciAlpha * (10 : ℝ) ^ 55 < (alphaScaled55 : ℝ) + 1 := by
      have h := (lt_div_iff₀ (by positivity)).mp hα55_hi
      rwa [Nat.cast_add, Nat.cast_one] at h
    have hsum_gt :
        2 * (10 : ℝ) ^ 55 < ((alphaScaled55 : ℝ) + 1) + tribonacciAlpha * (10 : ℝ) ^ 55 := by
      have hdec : (10 : ℤ) ^ 55 < (alphaScaled55 : ℤ) + 1 := by decide
      have hdecR : (10 : ℝ) ^ 55 < (alphaScaled55 : ℝ) + 1 := by exact_mod_cast hdec
      nlinarith [one_lt_tribonacciAlpha, show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
    have hdiff :
        (15 * ((alphaScaled55 : ℝ) + 1) ^ 2 -
          9 * ((alphaScaled55 : ℝ) + 1) * (10 : ℝ) ^ 55) - w * ((10 : ℝ) ^ 55) ^ 2 =
        (((alphaScaled55 : ℝ) + 1) - tribonacciAlpha * (10 : ℝ) ^ 55) *
          (15 * (((alphaScaled55 : ℝ) + 1) + tribonacciAlpha * (10 : ℝ) ^ 55) -
            9 * (10 : ℝ) ^ 55) := by
      dsimp [w]; ring
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 55 by positivity]
  have hw10_pos : 0 < w + 10 := by
    have h1 : 1 < tribonacciAlpha := one_lt_tribonacciAlpha
    dsimp [w]; nlinarith
  have hy_frac : (y - 1) / (y + 1) = (w - 34) / (w + 10) := by
    dsimp [y, w]
    rw [tribonacciGAlpha_eq_basis]
    have hy1_pos : 0 < 3 * ((-4 - 3 * tribonacciAlpha + 5 * tribonacciAlpha ^ 2) / 22) + 1 := by
      rw [← tribonacciGAlpha_eq_basis]
      linarith [tribonacciGAlpha_pos]
    rw [div_eq_div_iff hy1_pos.ne' hw10_pos.ne']
    ring
  have hS53_cast : ((10 ^ 53 : ℕ) : ℝ) = (10 : ℝ) ^ 53 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlo : (gAlphaAtanhPLo : ℝ) / ((10 ^ 53 : ℕ) : ℝ) ≤ (y - 1) / (y + 1) := by
    rw [hy_frac, hS53_cast, div_le_div_iff₀ (by positivity) hw10_pos]
    have hdec :
        (gAlphaAtanhPLo : ℤ) *
            (15 * (alphaScaled55 : ℤ) ^ 2 - 9 * (alphaScaled55 : ℤ) * 10 ^ 55 +
              10 * (10 ^ 55) ^ 2) ≤
          (15 * (alphaScaled55 : ℤ) ^ 2 - 9 * (alphaScaled55 : ℤ) * 10 ^ 55 -
            34 * (10 ^ 55) ^ 2) * 10 ^ 53 := by decide
    have hdecR :
        (gAlphaAtanhPLo : ℝ) *
            (15 * (alphaScaled55 : ℝ) ^ 2 - 9 * (alphaScaled55 : ℝ) * (10 : ℝ) ^ 55 +
              10 * ((10 : ℝ) ^ 55) ^ 2) ≤
          (15 * (alphaScaled55 : ℝ) ^ 2 - 9 * (alphaScaled55 : ℝ) * (10 : ℝ) ^ 55 -
            34 * ((10 : ℝ) ^ 55) ^ 2) * (10 : ℝ) ^ 53 := by
      exact_mod_cast hdec
    have hp_lt : (gAlphaAtanhPLo : ℝ) < (10 : ℝ) ^ 53 := by
      have hp : (gAlphaAtanhPLo : ℤ) < 10 ^ 53 := by decide
      exact_mod_cast hp
    have hw_lo' := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((10 : ℝ) ^ 55) ^ 2)).mp hw_lo
    nlinarith
  have hhi : (y - 1) / (y + 1) ≤ (gAlphaAtanhPHi : ℝ) / ((10 ^ 53 : ℕ) : ℝ) := by
    rw [hy_frac, hS53_cast, div_le_div_iff₀ hw10_pos (by positivity)]
    have hdec :
        (15 * ((alphaScaled55 : ℤ) + 1) ^ 2 - 9 * ((alphaScaled55 : ℤ) + 1) * 10 ^ 55 -
          34 * (10 ^ 55) ^ 2) * 10 ^ 53 ≤
        (gAlphaAtanhPHi : ℤ) *
          (15 * ((alphaScaled55 : ℤ) + 1) ^ 2 - 9 * ((alphaScaled55 : ℤ) + 1) * 10 ^ 55 +
            10 * (10 ^ 55) ^ 2) := by decide
    have hdecR :
        (15 * ((alphaScaled55 : ℝ) + 1) ^ 2 - 9 * ((alphaScaled55 : ℝ) + 1) * (10 : ℝ) ^ 55 -
          34 * ((10 : ℝ) ^ 55) ^ 2) * (10 : ℝ) ^ 53 ≤
        (gAlphaAtanhPHi : ℝ) *
          (15 * ((alphaScaled55 : ℝ) + 1) ^ 2 - 9 * ((alphaScaled55 : ℝ) + 1) * (10 : ℝ) ^ 55 +
            10 * ((10 : ℝ) ^ 55) ^ 2) := by
      exact_mod_cast hdec
    have hp_lt : (gAlphaAtanhPHi : ℝ) < (10 : ℝ) ^ 53 := by
      have hp : (gAlphaAtanhPHi : ℤ) < 10 ^ 53 := by decide
      exact_mod_cast hp
    have hw_hi' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((10 : ℝ) ^ 55) ^ 2)).mp hw_hi
    nlinarith
  obtain ⟨hat_lo, hat_hi⟩ :=
    atanh_enclosure_of_abs_sub_le (by decide : gAlphaAtanhPHi < 10 ^ 53) hy_pos hlo hhi 12 (10 ^ 53)
  rw [hS53_cast] at hat_lo hat_hi
  obtain ⟨hl3_lo, hl3_hi⟩ := log_three_scaled80_bounds
  have hl3_lo' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl3_lo
  have hl3_hi' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl3_hi
  rw [Nat.cast_add, Nat.cast_one] at hl3_hi'
  have hp80_50 : (10 : ℝ) ^ 80 = (10 : ℝ) ^ 30 * (10 : ℝ) ^ 50 := by ring
  have hp80_53 : (10 : ℝ) ^ 80 = (10 : ℝ) ^ 27 * (10 : ℝ) ^ 53 := by ring
  set lbAt : ℕ := atanhLbScaled gAlphaAtanhPLo (10 ^ 53) 12 (10 ^ 53)
  set ubAt : ℕ := atanhUbScaled gAlphaAtanhPHi (10 ^ 53) 12 (10 ^ 53)
  have hat_lo27 : (lbAt : ℝ) * (10 : ℝ) ^ 27 ≤ Real.log y * (10 : ℝ) ^ 80 := by
    have h := mul_le_mul_of_nonneg_right hat_lo (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 27)
    linarith [show ((10 : ℝ) ^ 53 * Real.log y) * (10 : ℝ) ^ 27 = Real.log y * (10 : ℝ) ^ 80 by
      rw [hp80_53]; ring]
  have hat_hi27 : Real.log y * (10 : ℝ) ^ 80 ≤ (ubAt : ℝ) * (10 : ℝ) ^ 27 := by
    have h := mul_le_mul_of_nonneg_right hat_hi (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 27)
    linarith [show ((10 : ℝ) ^ 53 * Real.log y) * (10 : ℝ) ^ 27 = Real.log y * (10 : ℝ) ^ 80 by
      rw [hp80_53]; ring]
  constructor
  · rw [div_lt_iff₀ (by positivity), hlog_eq]
    have hdec : logNineGAlphaScaled50 * 10 ^ 30 < logThreeScaled80 + lbAt * 10 ^ 27 := by decide
    have hdecR :
        (logNineGAlphaScaled50 : ℝ) * (10 : ℝ) ^ 30 <
          (logThreeScaled80 : ℝ) + (lbAt : ℝ) * (10 : ℝ) ^ 27 := by exact_mod_cast hdec
    have hsum :
        (logNineGAlphaScaled50 : ℝ) * (10 : ℝ) ^ 30 <
          ((Real.log 3 + Real.log y) * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 := by
      linarith [show (Real.log 3 + Real.log y) * (10 : ℝ) ^ 80 =
        ((Real.log 3 + Real.log y) * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 by rw [hp80_50]; ring,
        add_mul (Real.log 3) (Real.log y) ((10 : ℝ) ^ 80)]
    exact lt_of_mul_lt_mul_right hsum (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 30)
  · rw [lt_div_iff₀ (by positivity), hlog_eq, Nat.cast_add, Nat.cast_one]
    have hdec :
        (logThreeScaled80 + 1) + ubAt * 10 ^ 27 < (logNineGAlphaScaled50 + 1) * 10 ^ 30 := by
      decide
    have hdecR :
        ((logThreeScaled80 : ℝ) + 1) + (ubAt : ℝ) * (10 : ℝ) ^ 27 <
          ((logNineGAlphaScaled50 : ℝ) + 1) * (10 : ℝ) ^ 30 := by exact_mod_cast hdec
    have hsum :
        ((Real.log 3 + Real.log y) * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 <
          ((logNineGAlphaScaled50 : ℝ) + 1) * (10 : ℝ) ^ 30 := by
      linarith [show (Real.log 3 + Real.log y) * (10 : ℝ) ^ 80 =
        ((Real.log 3 + Real.log y) * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 by rw [hp80_50]; ring,
        add_mul (Real.log 3) (Real.log y) ((10 : ℝ) ^ 80)]
    exact lt_of_mul_lt_mul_right hsum (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 30)

private lemma nat_lt_div_add_one_mul (B : ℕ) {S : ℕ} (hS : 0 < S) :
    B < (B / S + 1) * S := by
  have hmod := Nat.div_add_mod B S
  have hlt := Nat.mod_lt B hS
  have hcomm := Nat.mul_comm S (B / S)
  have hdist : (B / S + 1) * S = (B / S) * S + S := Nat.succ_mul _ _
  omega

private lemma truncate_scaled80_to_50 {x : ℝ} {A B : ℕ}
    (hlo : (A : ℝ) < x * (10 : ℝ) ^ 80) (hhi : x * (10 : ℝ) ^ 80 < (B : ℝ)) :
    (((A / 10 ^ 30 : ℕ) : ℝ) / (10 : ℝ) ^ 50 < x) ∧
      (x < (((B / 10 ^ 30 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 50)) := by
  have hS30_cast : ((10 ^ 30 : ℕ) : ℝ) = (10 : ℝ) ^ 30 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hp80 : (10 : ℝ) ^ 80 = (10 : ℝ) ^ 50 * (10 : ℝ) ^ 30 := by ring
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have hdiv := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self A (10 ^ 30))
    rw [Nat.cast_mul, hS30_cast] at hdiv
    have hlt : ((A / 10 ^ 30 : ℕ) : ℝ) * (10 : ℝ) ^ 30 < (x * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 := by
      linarith [show x * (10 : ℝ) ^ 80 = (x * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 by rw [hp80]; ring]
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  · rw [lt_div_iff₀ (by positivity)]
    have hdiv := Nat.cast_lt (α := ℝ).mpr
      (nat_lt_div_add_one_mul B (by positivity : 0 < 10 ^ 30))
    rw [Nat.cast_mul, hS30_cast] at hdiv
    have hlt :
        (x * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 < ((B / 10 ^ 30 + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 30 := by
      linarith [show x * (10 : ℝ) ^ 80 = (x * (10 : ℝ) ^ 50) * (10 : ℝ) ^ 30 by rw [hp80]; ring]
    exact lt_of_mul_lt_mul_right hlt (by positivity)

private def mu1Scaled48 : ℕ → ℤ
  | 1 => 480876537832375793513738570347249210344572234884
  | 2 => 179846542168394598299999675622756183576382353422
  | 3 => 3755283112713356218710667092133901144443370693
  | 4 => -121183453495586596913739219101736843191807528040
  | 5 => -218093466503643011272522534928257762887237883654
  | 6 => -297274712551267838995028227632359125623746510769
  | 7 => -364221502181881037198477688245386983139000161440
  | 8 => -422213449159567792127478113826229869959997409502
  | 9 => -473365971606949081076317236162981408055685493497
  | _ => 0

private def logDigitScaled50Lo (d₁ : ℕ) : ℕ :=
  match d₁ with
  | 1 => 0
  | 2 => logTwoScaled80 / 10 ^ 30
  | 3 => logThreeScaled80 / 10 ^ 30
  | 4 => (2 * logTwoScaled80) / 10 ^ 30
  | 5 => logFiveScaled80 / 10 ^ 30
  | 6 => (logTwoScaled80 + logThreeScaled80) / 10 ^ 30
  | 7 => logSevenScaled80 / 10 ^ 30
  | 8 => (3 * logTwoScaled80) / 10 ^ 30
  | 9 => (2 * logThreeScaled80) / 10 ^ 30
  | _ => 0

private def logDigitScaled50Hi (d₁ : ℕ) : ℕ :=
  match d₁ with
  | 1 => 0
  | 2 => (logTwoScaled80 + 1) / 10 ^ 30 + 1
  | 3 => (logThreeScaled80 + 1) / 10 ^ 30 + 1
  | 4 => (2 * (logTwoScaled80 + 1)) / 10 ^ 30 + 1
  | 5 => (logFiveScaled80 + 1) / 10 ^ 30 + 1
  | 6 => (logTwoScaled80 + logThreeScaled80 + 2) / 10 ^ 30 + 1
  | 7 => (logSevenScaled80 + 1) / 10 ^ 30 + 1
  | 8 => (3 * (logTwoScaled80 + 1)) / 10 ^ 30 + 1
  | 9 => (2 * (logThreeScaled80 + 1)) / 10 ^ 30 + 1
  | _ => 0

private lemma log_digit_scaled50_bounds {d₁ : ℕ} (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    (logDigitScaled50Lo d₁ : ℝ) / (10 : ℝ) ^ 50 ≤ Real.log (d₁ : ℝ) ∧
      Real.log (d₁ : ℝ) ≤ (logDigitScaled50Hi d₁ : ℝ) / (10 : ℝ) ^ 50 := by
  obtain ⟨h2l, h2u⟩ := log_two_scaled80_bounds
  obtain ⟨h3l, h3u⟩ := log_three_scaled80_bounds
  obtain ⟨h5l, h5u⟩ := log_five_scaled80_bounds
  obtain ⟨h7l, h7u⟩ := log_seven_scaled80_bounds
  have h2l' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h2l
  have h2u' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h2u
  have h3l' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h3l
  have h3u' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h3u
  have h5l' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h5l
  have h5u' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h5u
  have h7l' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h7l
  have h7u' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp h7u
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  interval_cases d₁
  · simp [logDigitScaled50Lo, logDigitScaled50Hi]
  · obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 h2l' h2u'; exact ⟨hl.le, hu.le⟩
  · obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 h3l' h3u'; exact ⟨hl.le, hu.le⟩
  · rw [Nat.cast_ofNat, hlog4]
    obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 (x := 2 * Real.log 2)
      (A := 2 * logTwoScaled80) (B := 2 * (logTwoScaled80 + 1))
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    exact ⟨hl.le, hu.le⟩
  · obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 h5l' h5u'; exact ⟨hl.le, hu.le⟩
  · rw [Nat.cast_ofNat, hlog6]
    obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 (x := Real.log 2 + Real.log 3)
      (A := logTwoScaled80 + logThreeScaled80) (B := logTwoScaled80 + logThreeScaled80 + 2)
      (by rw [Nat.cast_add]; linarith)
      (by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        rw [Nat.cast_add, Nat.cast_one] at h2u' h3u'
        linarith)
    exact ⟨hl.le, hu.le⟩
  · obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 h7l' h7u'; exact ⟨hl.le, hu.le⟩
  · rw [Nat.cast_ofNat, hlog8]
    obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 (x := 3 * Real.log 2)
      (A := 3 * logTwoScaled80) (B := 3 * (logTwoScaled80 + 1))
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    exact ⟨hl.le, hu.le⟩
  · rw [Nat.cast_ofNat, hlog9]
    obtain ⟨hl, hu⟩ := truncate_scaled80_to_50 (x := 2 * Real.log 3)
      (A := 2 * logThreeScaled80) (B := 2 * (logThreeScaled80 + 1))
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    exact ⟨hl.le, hu.le⟩

private lemma tribonacciMu1_scaled48_bounds {d₁ : ℕ} (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    (mu1Scaled48 d₁ : ℝ) / (10 : ℝ) ^ 48 < tribonacciMu1 d₁ ∧
      tribonacciMu1 d₁ < ((mu1Scaled48 d₁ + 1 : ℤ) : ℝ) / (10 : ℝ) ^ 48 := by
  obtain ⟨hg_lo, hg_hi⟩ := log_nine_mul_tribonacciGAlpha_scaled50_bounds
  obtain ⟨hd_lo, hd_hi⟩ := log_digit_scaled50_bounds hd₁_ge hd₁_le
  obtain ⟨hz_lo, hz_hi⟩ := log_ten_scaled80_bounds
  have hd_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁_ge
  have hmu_eq :
      tribonacciMu1 d₁ =
        (Real.log (9 * tribonacciGAlpha) - Real.log (d₁ : ℝ)) / Real.log 10 := by
    rw [tribonacciMu1_def, Real.log_div (mul_pos (by norm_num) tribonacciGAlpha_pos).ne' hd_pos.ne']
  set xL : ℤ := (logNineGAlphaScaled50 : ℤ) - (logDigitScaled50Hi d₁ : ℤ)
  set xU : ℤ := (logNineGAlphaScaled50 : ℤ) + 1 - (logDigitScaled50Lo d₁ : ℤ)
  have hx_lo : (xL : ℝ) / (10 : ℝ) ^ 50 < Real.log (9 * tribonacciGAlpha) - Real.log (d₁ : ℝ) := by
    dsimp [xL]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div]; linarith
  have hx_hi : Real.log (9 * tribonacciGAlpha) - Real.log (d₁ : ℝ) < (xU : ℝ) / (10 : ℝ) ^ 50 := by
    dsimp [xU]
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_natCast, sub_div]
    rw [Nat.cast_add, Nat.cast_one] at hg_hi; linarith
  have hlo1 : mu1Scaled48 d₁ * (logTenScaled80 : ℤ) * 10 ^ 50 ≤ xL * 10 ^ 48 * 10 ^ 80 := by
    dsimp [xL]; interval_cases d₁ <;> decide
  have hlo2 : mu1Scaled48 d₁ * ((logTenScaled80 : ℤ) + 1) * 10 ^ 50 ≤ xL * 10 ^ 48 * 10 ^ 80 := by
    dsimp [xL]; interval_cases d₁ <;> decide
  have hhi1 : xU * 10 ^ 48 * 10 ^ 80 ≤ (mu1Scaled48 d₁ + 1) * (logTenScaled80 : ℤ) * 10 ^ 50 := by
    dsimp [xU]; interval_cases d₁ <;> decide
  have hhi2 :
      xU * 10 ^ 48 * 10 ^ 80 ≤ (mu1Scaled48 d₁ + 1) * ((logTenScaled80 : ℤ) + 1) * 10 ^ 50 := by
    dsimp [xU]; interval_cases d₁ <;> decide
  rw [hmu_eq]
  exact signed_div_pow_ten_bounds
    (xL := xL) (xU := xU) (m := mu1Scaled48 d₁)
    (zL := logTenScaled80) (zU := logTenScaled80 + 1) (ex := 50) (ez := 80) (em := 48)
    (Real.log_pos (by norm_num)) hx_lo hx_hi hz_lo hz_hi
    hlo1 (by simpa only [Nat.cast_add, Nat.cast_one] using hlo2)
    hhi1 (by simpa only [Nat.cast_add, Nat.cast_one] using hhi2)

/-! ### 4. Unified Scaled-Interval Dujella–Pethő Engine, Non-Vacuity, and Step 1 & Step 2 -/

private def convP : Fin 4 → ℤ
  | 0 => tribonacciConvP61
  | 1 => tribonacciConvP62
  | 2 => tribonacciConvP63
  | 3 => tribonacciConvP65

private def convQ : Fin 4 → ℕ
  | 0 => tribonacciConvQ61
  | 1 => tribonacciConvQ62
  | 2 => tribonacciConvQ63
  | 3 => tribonacciConvQ65

private def convErr48 : Fin 4 → ℤ
  | 0 => 35580345206507627441134759242257829682157600000
  | 1 => 10908609887838662440436724315637181559248000000
  | 2 => 2854518583261700444074690858771688052810200000
  | 3 => 509465458631492777278740640591371668125000000

private lemma conv_certified (i : Fin 4) :
    6 * (2 * 10 ^ 32) < convQ i ∧
      ∃ k : ℕ, (tribonacciTheta.convergent k).num = convP i ∧
        (tribonacciTheta.convergent k).den = convQ i := by
  fin_cases i
  · exact ⟨exists_tribonacciTheta_convergent_61.2.1, exists_tribonacciTheta_convergent_61.2.2⟩
  · exact ⟨exists_tribonacciTheta_convergent_62.2.1, exists_tribonacciTheta_convergent_62.2.2⟩
  · exact ⟨exists_tribonacciTheta_convergent_63.2.1, exists_tribonacciTheta_convergent_63.2.2⟩
  · exact ⟨exists_tribonacciTheta_convergent_65.2.1, exists_tribonacciTheta_convergent_65.2.2⟩

private lemma mul_distInt_theta_convQ_le (i : Fin 4) :
    ((2 * 10 ^ 32 : ℕ) : ℝ) * Real.distInt (tribonacciTheta * (convQ i : ℝ)) ≤
      (convErr48 i : ℝ) / (10 : ℝ) ^ 48 := by
  obtain ⟨hθ_lo, hθ_hi⟩ := tribonacciTheta_scaled75_bounds
  have hθ_lo' : (tribonacciThetaScaled75 : ℝ) < tribonacciTheta * (10 : ℝ) ^ 75 :=
    (div_lt_iff₀ (by positivity)).mp hθ_lo
  have hθ_hi' : tribonacciTheta * (10 : ℝ) ^ 75 < (tribonacciThetaScaled75 : ℝ) + 1 := by
    have h := (lt_div_iff₀ (by positivity)).mp hθ_hi
    rwa [Nat.cast_add, Nat.cast_one] at h
  have hdist_le :
      Real.distInt (tribonacciTheta * (convQ i : ℝ)) ≤
        |tribonacciTheta * (convQ i : ℝ) - (convP i : ℝ)| :=
    Real.distInt_le_abs_sub_int _ (convP i)
  have hlo :
      (2 * 10 ^ 32 : ℤ) *
        |(convQ i : ℤ) * (tribonacciThetaScaled75 : ℤ) - convP i * 10 ^ 75| ≤
          convErr48 i * 10 ^ 27 := by
    fin_cases i <;> decide
  have hhi :
      (2 * 10 ^ 32 : ℤ) *
        |(convQ i : ℤ) * ((tribonacciThetaScaled75 : ℤ) + 1) - convP i * 10 ^ 75| ≤
          convErr48 i * 10 ^ 27 := by
    fin_cases i <;> decide
  have hloR :
      (2 * (10 : ℝ) ^ 32) *
        |(convQ i : ℝ) * (tribonacciThetaScaled75 : ℝ) - (convP i : ℝ) * (10 : ℝ) ^ 75| ≤
          (convErr48 i : ℝ) * (10 : ℝ) ^ 27 := by exact_mod_cast hlo
  have hhiR :
      (2 * (10 : ℝ) ^ 32) *
        |(convQ i : ℝ) * ((tribonacciThetaScaled75 : ℝ) + 1) - (convP i : ℝ) * (10 : ℝ) ^ 75| ≤
          (convErr48 i : ℝ) * (10 : ℝ) ^ 27 := by exact_mod_cast hhi
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 32), ← abs_mul] at hloR hhiR
  have hlo_b := abs_le.mp hloR
  have hhi_b := abs_le.mp hhiR
  have hq0 : (0 : ℝ) ≤ (convQ i : ℝ) := Nat.cast_nonneg _
  have hM_cast : ((2 * 10 ^ 32 : ℕ) : ℝ) = 2 * (10 : ℝ) ^ 32 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have habs_bound :
      ((2 * 10 ^ 32 : ℕ) : ℝ) * |tribonacciTheta * (convQ i : ℝ) - (convP i : ℝ)| *
        (10 : ℝ) ^ 75 ≤ (convErr48 i : ℝ) * (10 : ℝ) ^ 27 := by
    have heq :
        ((2 * 10 ^ 32 : ℕ) : ℝ) * |tribonacciTheta * (convQ i : ℝ) - (convP i : ℝ)| *
          (10 : ℝ) ^ 75 =
        |(2 * (10 : ℝ) ^ 32) * ((convQ i : ℝ) * (tribonacciTheta * (10 : ℝ) ^ 75) -
          (convP i : ℝ) * (10 : ℝ) ^ 75)| := by
      rw [hM_cast, ← abs_of_pos (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 32),
        ← abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ 75), ← abs_mul, ← abs_mul]
      congr 1
      ring
    rw [heq]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [le_div_iff₀ (by positivity)]
  have hp75 : (10 : ℝ) ^ 75 = (10 : ℝ) ^ 27 * (10 : ℝ) ^ 48 := by ring
  have hM_nn : (0 : ℝ) ≤ ((2 * 10 ^ 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hdist_le hM_nn
  nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 27 by positivity]

private lemma distInt_ge_of_enclosed {x δ : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + δ ≤ x) (hhi : x ≤ (m : ℝ) + 1 - δ) :
    δ ≤ Real.distInt x := by
  obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq x
  rw [hz]
  rcases le_or_gt z m with hzm | hmz
  · have hzmR : (z : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hzm
    have hdiff : δ ≤ x - (z : ℝ) := by linarith
    exact hdiff.trans (le_abs_self _)
  · have hzm1 : m + 1 ≤ z := by omega
    have hzmR : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzm1
    have hdiff : δ ≤ (z : ℝ) - x := by linarith
    exact hdiff.trans ((le_abs_self _).trans_eq (abs_sub_comm (z : ℝ) x))

private def checkConvScaled48 (i : Fin 4) (shLo shHi : ℤ) (c w₀ : ℕ) : Bool :=
  let S : ℤ := 10 ^ 48
  let q : ℤ := convQ i
  let L : ℤ := shLo * q
  let U : ℤ := shHi * q
  let m : ℤ := Int.ediv L S
  let rLo : ℤ := L - m * S
  let rHi : ℤ := (m + 1) * S - U
  let distLb : ℤ := min rLo rHi
  let eps48 : ℤ := distLb - convErr48 i
  decide (0 < eps48 ∧ (c : ℤ) * q * 10 ^ (54 - w₀) ≤ 2302585 * eps48)

private lemma eps_pos_and_bound_of_checkConvScaled48 {i : Fin 4} {μ μ_sh : ℝ}
    {shLo shHi : ℤ} {c w₀ : ℕ} (hc : 0 < c) (hw₀_le : w₀ ≤ 54)
    (hshift : Real.distInt (μ * (convQ i : ℝ)) = Real.distInt (μ_sh * (convQ i : ℝ)))
    (hmu_lo : (shLo : ℝ) / (10 : ℝ) ^ 48 ≤ μ_sh)
    (hmu_hi : μ_sh ≤ (shHi : ℝ) / (10 : ℝ) ^ 48)
    (hcert : checkConvScaled48 i shLo shHi c w₀ = true) :
    let ε := Real.distInt (μ * (convQ i : ℝ)) -
      ((2 * 10 ^ 32 : ℕ) : ℝ) * Real.distInt (tribonacciTheta * (convQ i : ℝ))
    0 < ε ∧
      Real.log (((c : ℝ) / Real.log 10) * (convQ i : ℝ) / ε) / Real.log 10 ≤ (w₀ : ℝ) := by
  simp only [checkConvScaled48, decide_eq_true_eq] at hcert
  obtain ⟨heps_pos, hbnd⟩ := hcert
  set S : ℤ := 10 ^ 48
  set q : ℤ := (convQ i : ℤ)
  set L : ℤ := shLo * q
  set U : ℤ := shHi * q
  set m : ℤ := Int.ediv L S
  set distLb : ℤ := min (L - m * S) ((m + 1) * S - U)
  set eps48 : ℤ := distLb - convErr48 i
  have hSR : (S : ℝ) = (10 : ℝ) ^ 48 := by
    change (((10 : ℤ) ^ 48 : ℤ) : ℝ) = (10 : ℝ) ^ 48
    rw [Int.cast_pow, Int.cast_ofNat]
  have hqR_nn : (0 : ℝ) ≤ (convQ i : ℝ) := Nat.cast_nonneg _
  have hq_pos : 0 < convQ i := lt_trans (by decide) (conv_certified i).1
  have hqR_pos : (0 : ℝ) < (convQ i : ℝ) := Nat.cast_pos.mpr hq_pos
  have hL_le : (L : ℝ) / (10 : ℝ) ^ 48 ≤ μ_sh * (convQ i : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hmu_lo hqR_nn
    dsimp [L, q]; rw [Int.cast_mul, Int.cast_natCast]
    linarith [div_mul_eq_mul_div (shLo : ℝ) ((10 : ℝ) ^ 48) (convQ i : ℝ)]
  have hU_ge : μ_sh * (convQ i : ℝ) ≤ (U : ℝ) / (10 : ℝ) ^ 48 := by
    have h := mul_le_mul_of_nonneg_right hmu_hi hqR_nn
    dsimp [U, q]; rw [Int.cast_mul, Int.cast_natCast]
    linarith [div_mul_eq_mul_div (shHi : ℝ) ((10 : ℝ) ^ 48) (convQ i : ℝ)]
  have hrLoR : (distLb : ℝ) ≤ (L : ℝ) - (m : ℝ) * (10 : ℝ) ^ 48 :=
    calc (distLb : ℝ) ≤ ((L - m * S : ℤ) : ℝ) := Int.cast_le.mpr (min_le_left _ _)
      _ = (L : ℝ) - (m : ℝ) * (10 : ℝ) ^ 48 := by rw [Int.cast_sub, Int.cast_mul m S, hSR]
  have hrHiR : (distLb : ℝ) ≤ ((m : ℝ) + 1) * (10 : ℝ) ^ 48 - (U : ℝ) :=
    calc (distLb : ℝ) ≤ (((m + 1) * S - U : ℤ) : ℝ) := Int.cast_le.mpr (min_le_right _ _)
      _ = ((m : ℝ) + 1) * (10 : ℝ) ^ 48 - (U : ℝ) := by
            rw [Int.cast_sub, Int.cast_mul (m + 1) S, Int.cast_add, Int.cast_one, hSR]
  have hS48_pos : (0 : ℝ) < (10 : ℝ) ^ 48 := by positivity
  have hdist_lb : (distLb : ℝ) / (10 : ℝ) ^ 48 ≤ Real.distInt (μ * (convQ i : ℝ)) := by
    rw [hshift]
    refine distInt_ge_of_enclosed m ?_ ?_
    · have hL' : (L : ℝ) ≤ μ_sh * (convQ i : ℝ) * (10 : ℝ) ^ 48 :=
        (div_le_iff₀ hS48_pos).mp hL_le
      have h1 : ((m : ℝ) + (distLb : ℝ) / (10 : ℝ) ^ 48) * (10 : ℝ) ^ 48 ≤ (L : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hS48_pos.ne']; linarith
      exact le_of_mul_le_mul_right (h1.trans hL') hS48_pos
    · have hU' : μ_sh * (convQ i : ℝ) * (10 : ℝ) ^ 48 ≤ (U : ℝ) :=
        (le_div_iff₀ hS48_pos).mp hU_ge
      have h2 : (U : ℝ) ≤ ((m : ℝ) + 1 - (distLb : ℝ) / (10 : ℝ) ^ 48) * (10 : ℝ) ^ 48 := by
        rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hS48_pos.ne']; linarith
      exact le_of_mul_le_mul_right (hU'.trans h2) hS48_pos
  have htau_ub := mul_distInt_theta_convQ_le i
  set ε : ℝ := Real.distInt (μ * (convQ i : ℝ)) -
    ((2 * 10 ^ 32 : ℕ) : ℝ) * Real.distInt (tribonacciTheta * (convQ i : ℝ))
  have heps_le : (eps48 : ℝ) / (10 : ℝ) ^ 48 ≤ ε := by
    dsimp [eps48, ε]; rw [Int.cast_sub, sub_div]; linarith
  have heps48_posR : (0 : ℝ) < (eps48 : ℝ) := Int.cast_pos.mpr heps_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos heps48_posR hS48_pos) heps_le
  refine ⟨hε_pos, ?_⟩
  have hlog10_gt : (2302585 : ℝ) / (10 : ℝ) ^ 6 < Real.log 10 := by linarith [log_ten_gt]
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hcR_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [div_le_iff₀ hlog10_pos, ← Real.log_pow 10 w₀,
    Real.log_le_log_iff (div_pos (mul_pos (div_pos hcR_pos hlog10_pos) hqR_pos) hε_pos)
      (by positivity),
    div_le_iff₀ hε_pos, div_mul_eq_mul_div, div_le_iff₀ hlog10_pos]
  have hbndR : (c : ℝ) * (convQ i : ℝ) * (10 : ℝ) ^ (54 - w₀) ≤ 2302585 * (eps48 : ℝ) := by
    dsimp [q] at hbnd; exact_mod_cast hbnd
  have hp54 : (10 : ℝ) ^ (54 - w₀) * (10 : ℝ) ^ w₀ = (10 : ℝ) ^ 6 * (10 : ℝ) ^ 48 := by
    rw [← pow_add, Nat.sub_add_cancel hw₀_le]; ring
  have hstep1 :
      (c : ℝ) * (convQ i : ℝ) * ((10 : ℝ) ^ 6 * (10 : ℝ) ^ 48) ≤
        (10 : ℝ) ^ w₀ * 2302585 * (eps48 : ℝ) :=
    calc (c : ℝ) * (convQ i : ℝ) * ((10 : ℝ) ^ 6 * (10 : ℝ) ^ 48)
        = (c : ℝ) * (convQ i : ℝ) * (10 : ℝ) ^ (54 - w₀) * (10 : ℝ) ^ w₀ := by rw [← hp54]; ring
      _ ≤ (2302585 * (eps48 : ℝ)) * (10 : ℝ) ^ w₀ :=
            mul_le_mul_of_nonneg_right hbndR (by positivity)
      _ = (10 : ℝ) ^ w₀ * 2302585 * (eps48 : ℝ) := by ring
  have hstep2 :
      (10 : ℝ) ^ w₀ * ((2302585 : ℝ) / (10 : ℝ) ^ 6) * ((eps48 : ℝ) / (10 : ℝ) ^ 48) ≤
        (10 : ℝ) ^ w₀ * ε * Real.log 10 := by
    have hprod := mul_le_mul hlog10_gt.le heps_le (by positivity) hlog10_pos.le
    calc (10 : ℝ) ^ w₀ * ((2302585 : ℝ) / (10 : ℝ) ^ 6) * ((eps48 : ℝ) / (10 : ℝ) ^ 48)
        = (10 : ℝ) ^ w₀ * (((2302585 : ℝ) / (10 : ℝ) ^ 6) * ((eps48 : ℝ) / (10 : ℝ) ^ 48)) := by
            ring
      _ ≤ (10 : ℝ) ^ w₀ * (Real.log 10 * ε) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (10 : ℝ) ^ w₀ * ε * Real.log 10 := by ring
  have hstep1' :
      (c : ℝ) * (convQ i : ℝ) ≤
        (10 : ℝ) ^ w₀ * ((2302585 : ℝ) / (10 : ℝ) ^ 6) * ((eps48 : ℝ) / (10 : ℝ) ^ 48) := by
    rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  exact hstep1'.trans hstep2

private lemma eliminate_of_checkConvScaled48 {i : Fin 4} {μ μ_sh : ℝ}
    {shLo shHi : ℤ} {c w₀ u v w : ℕ}
    (hc : 0 < c) (hw₀_le : w₀ ≤ 54)
    (hu_le : u ≤ 2 * 10 ^ 32) (hw_ge_w₀ : w₀ ≤ w)
    (hshift : Real.distInt (μ * (convQ i : ℝ)) = Real.distInt (μ_sh * (convQ i : ℝ)))
    (hmu_lo : (shLo : ℝ) / (10 : ℝ) ^ 48 ≤ μ_sh)
    (hmu_hi : μ_sh ≤ (shHi : ℝ) / (10 : ℝ) ^ 48)
    (hcert : checkConvScaled48 i shLo shHi c w₀ = true) :
    ¬ (0 < |(u : ℝ) * tribonacciTheta - (v : ℝ) + μ| ∧
      |(u : ℝ) * tribonacciTheta - (v : ℝ) + μ| <
        ((c : ℝ) / Real.log 10) * (10 : ℝ) ^ (-(w : ℝ))) := by
  obtain ⟨hq_gt, k_conv, _, hden⟩ := conv_certified i
  obtain ⟨hε_pos, hw₀_bnd⟩ :=
    eps_pos_and_bound_of_checkConvScaled48 hc hw₀_le hshift hmu_lo hmu_hi hcert
  rw [← hden] at hq_gt hε_pos hw₀_bnd
  have hw_bnd :
      Real.log (((c : ℝ) / Real.log 10) * ((tribonacciTheta.convergent k_conv).den : ℝ) /
        (Real.distInt (μ * ((tribonacciTheta.convergent k_conv).den : ℝ)) -
          ((2 * 10 ^ 32 : ℕ) : ℝ) *
            Real.distInt (tribonacciTheta * ((tribonacciTheta.convergent k_conv).den : ℝ)))) /
      Real.log 10 ≤ (w : ℝ) :=
    hw₀_bnd.trans (Nat.cast_le.mpr hw_ge_w₀)
  exact dujella_petho (M := 2 * 10 ^ 32) (by decide) irrational_tribonacciTheta hq_gt
    (div_pos (Nat.cast_pos.mpr hc) (Real.log_pos (by norm_num))) (by norm_num) hε_pos
    hu_le hw_bnd

/-- Intended-domain joint non-vacuity witness for `dujella_petho`: at $M = 2 \times 10^{32}$,
$\tau = \theta = \log \alpha / \log 10$, $\mu = \mu_1(1) = \log(9 g(\alpha)) / \log 10$,
$A = 24 / \log 10$, and $B = 10$, there exists a continued-fraction convergent index $k \in
\mathbb{N}$ of `tribonacciTheta` satisfying every hypothesis of `dujella_petho` simultaneously
(with $\varepsilon > 0.418$). -/
theorem exists_dujella_petho_tribonacci_witness :
    ∃ k : ℕ,
      0 < (2 * 10 ^ 32 : ℕ) ∧
      Irrational tribonacciTheta ∧
      6 * (2 * 10 ^ 32) < (tribonacciTheta.convergent k).den ∧
      0 < (24 : ℝ) / Real.log 10 ∧
      (1 : ℝ) < 10 ∧
      0 < Real.distInt (tribonacciMu1 1 * ((tribonacciTheta.convergent k).den : ℝ)) -
        ((2 * 10 ^ 32 : ℕ) : ℝ) *
          Real.distInt (tribonacciTheta * ((tribonacciTheta.convergent k).den : ℝ)) := by
  obtain ⟨hq_gt, k, _, hden⟩ := conv_certified 0
  obtain ⟨hmu_lo, hmu_hi⟩ := tribonacciMu1_scaled48_bounds (d₁ := 1) (by decide) (by decide)
  have hcert : checkConvScaled48 0 (mu1Scaled48 1) (mu1Scaled48 1 + 1) 24 37 = true := by decide
  obtain ⟨hε_pos, _⟩ := eps_pos_and_bound_of_checkConvScaled48
    (hc := by decide) (hw₀_le := by decide) rfl hmu_lo.le hmu_hi.le hcert
  refine ⟨k, by decide, irrational_tribonacciTheta, hden.symm ▸ hq_gt,
    div_pos (by norm_num) (Real.log_pos (by norm_num)), by norm_num, ?_⟩
  rwa [hden]

private def step1ConvIdx (d₁ : ℕ) : Fin 4 :=
  if d₁ == 2 || d₁ == 9 then 1 else 0

/-- Unconditional Step 1 Dujella–Pethő elimination: for every $n \le 2 \times 10^{32}$,
$N \in \mathbb{N}$, $\ell \ge 37$, and $1 \le d_1 \le 9$, the inhomogeneous linear form inequality
$0 < |n \theta - N + \mu_1(d_1)| < (24 / \log 10) \cdot 10^{-\ell}$ has no solution. -/
theorem not_step1_linear_form_of_ge_37 {n N ℓ d₁ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ : 37 ≤ ℓ)
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    ¬ (0 < |(n : ℝ) * tribonacciTheta - (N : ℝ) + tribonacciMu1 d₁| ∧
      |(n : ℝ) * tribonacciTheta - (N : ℝ) + tribonacciMu1 d₁| <
        (24 / Real.log 10) * (10 : ℝ) ^ (-(ℓ : ℝ))) := by
  obtain ⟨hmu_lo, hmu_hi⟩ := tribonacciMu1_scaled48_bounds hd₁_ge hd₁_le
  have hcert :
      checkConvScaled48 (step1ConvIdx d₁) (mu1Scaled48 d₁) (mu1Scaled48 d₁ + 1) 24 37 = true := by
    interval_cases d₁ <;> decide
  simpa using eliminate_of_checkConvScaled48 (hc := by decide)
    (hw₀_le := by decide) hn_le hℓ rfl hmu_lo.le hmu_hi.le hcert

private lemma not_log_form_of_not_linear_form {C μ c : ℝ} {u v w : ℕ}
    (hμ : μ = Real.log C / Real.log 10)
    (hlin : ¬ (0 < |(u : ℝ) * tribonacciTheta - (v : ℝ) + μ| ∧
      |(u : ℝ) * tribonacciTheta - (v : ℝ) + μ| < (c / Real.log 10) * (10 : ℝ) ^ (-(w : ℝ)))) :
    ¬ (0 < |Real.log C + (u : ℝ) * Real.log tribonacciAlpha - (v : ℝ) * Real.log 10| ∧
      |Real.log C + (u : ℝ) * Real.log tribonacciAlpha - (v : ℝ) * Real.log 10| <
        c * (10 : ℝ) ^ (-(w : ℝ))) := by
  rintro ⟨hpos, hlt⟩
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hdiv_eq :
      (Real.log C + (u : ℝ) * Real.log tribonacciAlpha - (v : ℝ) * Real.log 10) / Real.log 10 =
        (u : ℝ) * tribonacciTheta - (v : ℝ) + μ := by
    rw [tribonacciTheta_def, hμ]; field_simp [hlog10_pos.ne']; ring
  apply hlin
  rw [← hdiv_eq, abs_div, abs_of_pos hlog10_pos]
  refine ⟨div_pos hpos hlog10_pos, (div_lt_iff₀ hlog10_pos).mpr (hlt.trans_eq ?_)⟩
  field_simp [hlog10_pos.ne']

/-- Logarithmic-form companion to `not_step1_linear_form_of_ge_37`: for $n \le 2 \times 10^{32}$,
$N \in \mathbb{N}$, $\ell \ge 37$, and $1 \le d_1 \le 9$, the additive logarithmic form
$z_1 = \log(9 g(\alpha) / d_1) + n \log \alpha - N \log 10$ cannot satisfy
$0 < |z_1| < 24 \cdot 10^{-\ell}$. -/
theorem not_step1_log_form_of_ge_37 {n N ℓ d₁ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ : 37 ≤ ℓ)
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    ¬ (0 < |Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) + (n : ℝ) * Real.log tribonacciAlpha -
          (N : ℝ) * Real.log 10| ∧
      |Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) + (n : ℝ) * Real.log tribonacciAlpha -
          (N : ℝ) * Real.log 10| < 24 * (10 : ℝ) ^ (-(ℓ : ℝ))) :=
  not_log_form_of_not_linear_form (tribonacciMu1_def d₁)
    (not_step1_linear_form_of_ge_37 hn_le hℓ hd₁_ge hd₁_le)

/-! ### 5. Fast-Certification Decomposition and Unconditional Step 2 Elimination -/

private def step2AtanhTerms (ℓ : ℕ) : ℕ :=
  if ℓ == 1 then 35
  else if ℓ == 2 then 14
  else if ℓ ≤ 4 then 8
  else if ℓ ≤ 9 then 5
  else 2

private def logTenScaled50Lo : ℕ := logTenScaled80 / 10 ^ 30

private def logTenScaled50Hi : ℕ := (logTenScaled80 + 1) / 10 ^ 30 + 1

private lemma log_ten_scaled50_bounds :
    (logTenScaled50Lo : ℝ) / (10 : ℝ) ^ 50 < Real.log 10 ∧
      Real.log 10 < (logTenScaled50Hi : ℝ) / (10 : ℝ) ^ 50 := by
  obtain ⟨hl, hu⟩ := log_ten_scaled80_bounds
  exact truncate_scaled80_to_50
    ((div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hl)
    ((lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 80)).mp hu)

private lemma nat_le_ceil_div_mul (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

private lemma tribonacciMu2_decomp {d₁ d₂ ℓ : ℕ} (hd₁_ge : 1 ≤ d₁) (hℓ_ge : 1 ≤ ℓ)
    (hd_ne : d₁ ≠ d₂) :
    let Q : ℕ := 2 * d₁ * 10 ^ ℓ + d₂ - d₁
    let P : ℕ := if d₁ ≤ d₂ then d₂ - d₁ else d₁ - d₂
    P < Q ∧
      tribonacciMu2 d₁ d₂ ℓ =
        (if d₁ < d₂ then
          tribonacciMu1 d₁ - Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) / Real.log 10
        else
          tribonacciMu1 d₁ + Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) / Real.log 10) -
        (ℓ : ℝ) := by
  intro Q P
  have h10ℓ : 10 ≤ 10 ^ ℓ :=
    le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hℓ_ge)
  have hmul_ge : 20 * d₁ ≤ 2 * d₁ * 10 ^ ℓ := by nlinarith
  have hQ_ge : d₁ ≤ 2 * d₁ * 10 ^ ℓ + d₂ := by omega
  have hM_pos : 0 < tribonacciM d₁ d₂ ℓ := tribonacciM_pos hd₁_ge hℓ_ge
  have hM_posR : (0 : ℝ) < (tribonacciM d₁ d₂ ℓ : ℝ) := Int.cast_pos.mpr hM_pos
  have hd₁_posR : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁_ge
  have h9g_pos : 0 < 9 * tribonacciGAlpha := mul_pos (by norm_num) tribonacciGAlpha_pos
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hM_eq := tribonacciM_def d₁ d₂ ℓ
  have hPQ : P < Q := by
    dsimp [P, Q]
    split_ifs with hle
    · omega
    · have hM_int : 0 < (d₁ : ℤ) * (10 ^ ℓ : ℕ) + (d₂ : ℤ) - (d₁ : ℤ) := by
        simpa only [hM_eq, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using hM_pos
      have hm2 : 2 * d₁ + 1 ≤ 2 * (d₁ * 10 ^ ℓ) + 2 * d₂ := by omega
      omega
  refine ⟨hPQ, ?_⟩
  have hQR : (Q : ℝ) = 2 * (d₁ : ℝ) * (10 : ℝ) ^ ℓ + (d₂ : ℝ) - (d₁ : ℝ) := by
    dsimp [Q]; rw [Nat.cast_sub hQ_ge]; push_cast; ring
  have hQP_sub_pos : (0 : ℝ) < ((Q - P : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hPQ)
  have hQP_add_pos : (0 : ℝ) < ((Q + P : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega : 0 < Q + P)
  split_ifs with hlt
  · have hPR : (P : ℝ) = (d₂ : ℝ) - (d₁ : ℝ) := by
      have hP_eq : P = d₂ - d₁ := by dsimp [P]; split_ifs <;> omega
      rw [hP_eq, Nat.cast_sub hlt.le]
    have hadd_eq : ((Q + P : ℕ) : ℝ) = 2 * (tribonacciM d₁ d₂ ℓ : ℝ) := by
      rw [Nat.cast_add, hQR, hPR, hM_eq]; push_cast; ring
    have hsub_eq : ((Q - P : ℕ) : ℝ) = 2 * (d₁ : ℝ) * (10 : ℝ) ^ ℓ := by
      rw [Nat.cast_sub hPQ.le, hQR, hPR]; ring
    have hM_ratio :
        (tribonacciM d₁ d₂ ℓ : ℝ) =
          (d₁ : ℝ) * (10 : ℝ) ^ ℓ * (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) := by
      rw [hadd_eq, hsub_eq]; field_simp [hd₁_posR.ne']
    have hlog_M :
        Real.log (tribonacciM d₁ d₂ ℓ : ℝ) =
          Real.log (d₁ : ℝ) + (ℓ : ℝ) * Real.log 10 +
            Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) := by
      rw [hM_ratio, Real.log_mul (by positivity) (div_pos hQP_add_pos hQP_sub_pos).ne',
        Real.log_mul hd₁_posR.ne' (by positivity), Real.log_pow]
    rw [tribonacciMu2_def, tribonacciMu1_def, Real.log_div h9g_pos.ne' hM_posR.ne',
      Real.log_div h9g_pos.ne' hd₁_posR.ne', hlog_M]
    field_simp [hlog10_pos.ne']; ring
  · have hgt : d₂ < d₁ := lt_of_le_of_ne (not_lt.mp hlt) hd_ne.symm
    have hPR : (P : ℝ) = (d₁ : ℝ) - (d₂ : ℝ) := by
      have hP_eq : P = d₁ - d₂ := by dsimp [P]; split_ifs <;> omega
      rw [hP_eq, Nat.cast_sub hgt.le]
    have hadd_eq : ((Q + P : ℕ) : ℝ) = 2 * (d₁ : ℝ) * (10 : ℝ) ^ ℓ := by
      rw [Nat.cast_add, hQR, hPR]
      ring
    have hsub_eq : ((Q - P : ℕ) : ℝ) = 2 * (tribonacciM d₁ d₂ ℓ : ℝ) := by
      rw [Nat.cast_sub hPQ.le, hQR, hPR, hM_eq]
      push_cast
      ring
    have hM_ratio :
        (tribonacciM d₁ d₂ ℓ : ℝ) =
          (d₁ : ℝ) * (10 : ℝ) ^ ℓ / (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) := by
      rw [hadd_eq, hsub_eq]
      field_simp [hd₁_posR.ne', hM_posR.ne']
    have hlog_M :
        Real.log (tribonacciM d₁ d₂ ℓ : ℝ) =
          Real.log (d₁ : ℝ) + (ℓ : ℝ) * Real.log 10 -
            Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) := by
      rw [hM_ratio, Real.log_div (by positivity) (div_pos hQP_add_pos hQP_sub_pos).ne',
        Real.log_mul hd₁_posR.ne' (by positivity), Real.log_pow]
    rw [tribonacciMu2_def, tribonacciMu1_def, Real.log_div h9g_pos.ne' hM_posR.ne',
      Real.log_div h9g_pos.ne' hd₁_posR.ne', hlog_M]
    field_simp [hlog10_pos.ne']
    ring

private def step2ShiftedBounds (ℓ d₁ d₂ : ℕ) : ℤ × ℤ :=
  let Q : ℕ := 2 * d₁ * 10 ^ ℓ + d₂ - d₁
  let P : ℕ := if d₁ ≤ d₂ then d₂ - d₁ else d₁ - d₂
  let K : ℕ := step2AtanhTerms ℓ
  let lbAt : ℕ := atanhLbScaled P Q K (10 ^ 48)
  let ubAt : ℕ := atanhUbScaled P Q K (10 ^ 48)
  let corrLo : ℤ := ((lbAt * 10 ^ 50) / logTenScaled50Hi : ℕ)
  let corrHi : ℤ := ((ubAt * 10 ^ 50 + logTenScaled50Lo - 1) / logTenScaled50Lo : ℕ)
  let m1Lo : ℤ := mu1Scaled48 d₁
  let m1Hi : ℤ := m1Lo + 1
  if d₁ < d₂ then (m1Lo - corrHi, m1Hi - corrLo) else (m1Lo + corrLo, m1Hi + corrHi)

private def checkStep2Triple (ℓ d₁ d₂ : ℕ) : Bool :=
  let (shLo, shHi) := step2ShiftedBounds ℓ d₁ d₂
  checkConvScaled48 0 shLo shHi 44 39 ||
    checkConvScaled48 1 shLo shHi 44 39 ||
    checkConvScaled48 2 shLo shHi 44 39 ||
    checkConvScaled48 3 shLo shHi 44 39

private def checkStep2ForEll (ℓ : ℕ) : Bool :=
  (List.range' 1 9).all fun d₁ ↦
    (List.range 10).all fun d₂ ↦
      (d₁ == d₂) || checkStep2Triple ℓ d₁ d₂

private lemma checkStep2Triple_eq_true_of_forEll {ℓ d₁ d₂ : ℕ}
    (hcert : checkStep2ForEll ℓ = true)
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9) (hd_ne : d₁ ≠ d₂) :
    checkStep2Triple ℓ d₁ d₂ = true := by
  simp only [checkStep2ForEll, List.all_eq_true] at hcert
  have hd₁_mem : d₁ ∈ List.range' 1 9 := List.mem_range'.mpr ⟨d₁ - 1, by omega, by omega⟩
  have hd₂_mem : d₂ ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hor := hcert d₁ hd₁_mem d₂ hd₂_mem
  have hneq : (d₁ == d₂) = false := beq_eq_false_iff_ne.mpr hd_ne
  simpa [hneq] using hor

private lemma step2ShiftedBounds_sound {ℓ d₁ d₂ : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hℓ_ge : 1 ≤ ℓ) (hd_ne : d₁ ≠ d₂) :
    let Q : ℕ := 2 * d₁ * 10 ^ ℓ + d₂ - d₁
    let P : ℕ := if d₁ ≤ d₂ then d₂ - d₁ else d₁ - d₂
    let μ_sh : ℝ :=
      if d₁ < d₂ then
        tribonacciMu1 d₁ - Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) / Real.log 10
      else
        tribonacciMu1 d₁ + Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ)) / Real.log 10
    ((step2ShiftedBounds ℓ d₁ d₂).1 : ℝ) / (10 : ℝ) ^ 48 ≤ μ_sh ∧
      μ_sh ≤ ((step2ShiftedBounds ℓ d₁ d₂).2 : ℝ) / (10 : ℝ) ^ 48 ∧
      ∀ q : ℕ,
        Real.distInt (tribonacciMu2 d₁ d₂ ℓ * (q : ℝ)) = Real.distInt (μ_sh * (q : ℝ)) := by
  obtain ⟨hPQ, hmu2_eq⟩ := tribonacciMu2_decomp hd₁_ge hℓ_ge hd_ne
  obtain ⟨hm1_lo, hm1_hi⟩ := tribonacciMu1_scaled48_bounds hd₁_ge hd₁_le
  obtain ⟨hl10_lo, hl10_hi⟩ := log_ten_scaled50_bounds
  set Q : ℕ := 2 * d₁ * 10 ^ ℓ + d₂ - d₁
  set P : ℕ := if d₁ ≤ d₂ then d₂ - d₁ else d₁ - d₂
  set K : ℕ := step2AtanhTerms ℓ
  set lbAt : ℕ := atanhLbScaled P Q K (10 ^ 48)
  set ubAt : ℕ := atanhUbScaled P Q K (10 ^ 48)
  set corrLo : ℕ := (lbAt * 10 ^ 50) / logTenScaled50Hi
  set corrHi : ℕ := (ubAt * 10 ^ 50 + logTenScaled50Lo - 1) / logTenScaled50Lo
  set logRatio : ℝ := Real.log (((Q + P : ℕ) : ℝ) / ((Q - P : ℕ) : ℝ))
  have hS48 : ((10 ^ 48 : ℕ) : ℝ) = (10 : ℝ) ^ 48 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hat_lo : (lbAt : ℝ) ≤ (10 : ℝ) ^ 48 * logRatio := by
    have h := atanhLbScaled_le_mul_log hPQ K (10 ^ 48)
    rwa [hS48] at h
  have hat_hi : (10 : ℝ) ^ 48 * logRatio ≤ (ubAt : ℝ) := by
    have h := mul_log_le_atanhUbScaled hPQ K (10 ^ 48)
    rwa [hS48] at h
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl10_lo_pos : 0 < logTenScaled50Lo := by decide
  have hcorr_lo : (corrLo : ℝ) / (10 : ℝ) ^ 48 ≤ logRatio / Real.log 10 := by
    rw [div_le_div_iff₀ (by positivity) hlog10_pos]
    have hdiv : corrLo * logTenScaled50Hi ≤ lbAt * 10 ^ 50 :=
      Nat.div_mul_le_self (lbAt * 10 ^ 50) logTenScaled50Hi
    have hdivR : (corrLo : ℝ) * (logTenScaled50Hi : ℝ) ≤ (lbAt : ℝ) * (10 : ℝ) ^ 50 := by
      have h := Nat.cast_le (α := ℝ).mpr hdiv
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    have hl10_hi' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 50)).mp hl10_hi
    have hmul :
        (corrLo : ℝ) * (Real.log 10 * (10 : ℝ) ^ 50) ≤ (corrLo : ℝ) * (logTenScaled50Hi : ℝ) :=
      mul_le_mul_of_nonneg_left hl10_hi'.le (Nat.cast_nonneg corrLo)
    have hlb_mul : (lbAt : ℝ) * (10 : ℝ) ^ 50 ≤ ((10 : ℝ) ^ 48 * logRatio) * (10 : ℝ) ^ 50 :=
      mul_le_mul_of_nonneg_right hat_lo (by positivity)
    have hcomb :
        ((corrLo : ℝ) * Real.log 10) * (10 : ℝ) ^ 50 ≤
          (logRatio * (10 : ℝ) ^ 48) * (10 : ℝ) ^ 50 := by linarith
    exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (10 : ℝ) ^ 50)
  have hcorr_hi : logRatio / Real.log 10 ≤ (corrHi : ℝ) / (10 : ℝ) ^ 48 := by
    rw [div_le_div_iff₀ hlog10_pos (by positivity)]
    have hceil : ubAt * 10 ^ 50 ≤ corrHi * logTenScaled50Lo :=
      nat_le_ceil_div_mul (ubAt * 10 ^ 50) hl10_lo_pos
    have hceilR : (ubAt : ℝ) * (10 : ℝ) ^ 50 ≤ (corrHi : ℝ) * (logTenScaled50Lo : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    have hl10_lo' := (div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 50)).mp hl10_lo
    have hmul :
        (corrHi : ℝ) * (logTenScaled50Lo : ℝ) ≤ (corrHi : ℝ) * (Real.log 10 * (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left hl10_lo'.le (Nat.cast_nonneg corrHi)
    have hub_mul : ((10 : ℝ) ^ 48 * logRatio) * (10 : ℝ) ^ 50 ≤ (ubAt : ℝ) * (10 : ℝ) ^ 50 :=
      mul_le_mul_of_nonneg_right hat_hi (by positivity)
    have hcomb :
        (logRatio * (10 : ℝ) ^ 48) * (10 : ℝ) ^ 50 ≤
          ((corrHi : ℝ) * Real.log 10) * (10 : ℝ) ^ 50 := by linarith
    exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (10 : ℝ) ^ 50)
  set μ_sh : ℝ :=
    if d₁ < d₂ then tribonacciMu1 d₁ - logRatio / Real.log 10
    else tribonacciMu1 d₁ + logRatio / Real.log 10
  have hshift :
      ∀ q : ℕ, Real.distInt (tribonacciMu2 d₁ d₂ ℓ * (q : ℝ)) = Real.distInt (μ_sh * (q : ℝ)) := by
    intro q
    have hmul : tribonacciMu2 d₁ d₂ ℓ * (q : ℝ) = μ_sh * (q : ℝ) - (((ℓ * q : ℕ) : ℤ) : ℝ) := by
      rw [hmu2_eq]
      rw [Int.cast_natCast, Nat.cast_mul]
      ring
    rw [hmul, Real.distInt_sub_intCast]
  rw [Int.cast_add, Int.cast_one] at hm1_hi
  dsimp only [step2ShiftedBounds]
  change ((if d₁ < d₂ then
      (mu1Scaled48 d₁ - (corrHi : ℤ), mu1Scaled48 d₁ + 1 - (corrLo : ℤ))
    else
      (mu1Scaled48 d₁ + (corrLo : ℤ), mu1Scaled48 d₁ + 1 + (corrHi : ℤ))).1 : ℝ) /
      (10 : ℝ) ^ 48 ≤ μ_sh ∧
    μ_sh ≤ ((if d₁ < d₂ then
      (mu1Scaled48 d₁ - (corrHi : ℤ), mu1Scaled48 d₁ + 1 - (corrLo : ℤ))
    else
      (mu1Scaled48 d₁ + (corrLo : ℤ), mu1Scaled48 d₁ + 1 + (corrHi : ℤ))).2 : ℝ) /
      (10 : ℝ) ^ 48 ∧ _
  refine ⟨?_, ?_, hshift⟩
  · dsimp only [μ_sh]
    split_ifs with hlt
    · rw [Int.cast_sub, Int.cast_natCast, sub_div]; linarith
    · rw [Int.cast_add, Int.cast_natCast, add_div]; linarith
  · dsimp only [μ_sh]
    split_ifs with hlt
    · rw [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast, sub_div]; linarith
    · rw [Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_natCast, add_div]; linarith

private lemma not_step2_of_checkStep2Triple_eq_true {n k ℓ d₁ d₂ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ_ge : 1 ≤ ℓ)
    (hk : 39 ≤ k) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd_ne : d₁ ≠ d₂)
    (hcert : checkStep2Triple ℓ d₁ d₂ = true) :
    ¬ (0 < |(n : ℝ) * tribonacciTheta - (k : ℝ) + tribonacciMu2 d₁ d₂ ℓ| ∧
      |(n : ℝ) * tribonacciTheta - (k : ℝ) + tribonacciMu2 d₁ d₂ ℓ| <
        (44 / Real.log 10) * (10 : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨hsh_lo, hsh_hi, hshift⟩ := step2ShiftedBounds_sound hd₁_ge hd₁_le hℓ_ge hd_ne
  simp only [checkStep2Triple, Bool.or_eq_true] at hcert
  rcases hcert with ((h0 | h1) | h2) | h3
  · simpa using eliminate_of_checkConvScaled48 (hc := by decide)
      (hw₀_le := by decide) hn_le hk (hshift _) hsh_lo hsh_hi h0
  · simpa using eliminate_of_checkConvScaled48 (hc := by decide)
      (hw₀_le := by decide) hn_le hk (hshift _) hsh_lo hsh_hi h1
  · simpa using eliminate_of_checkConvScaled48 (hc := by decide)
      (hw₀_le := by decide) hn_le hk (hshift _) hsh_lo hsh_hi h2
  · simpa using eliminate_of_checkConvScaled48 (hc := by decide)
      (hw₀_le := by decide) hn_le hk (hshift _) hsh_lo hsh_hi h3

/-- Unconditional Step 2 Dujella–Pethő elimination: for every $n \le 2 \times 10^{32}$,
$1 \le \ell \le 36$, $k \ge 39$, $1 \le d_1 \le 9$, $0 \le d_2 \le 9$, and $d_1 \ne d_2$, the
inhomogeneous linear form inequality
$0 < |n \theta - k + \mu_2(d_1, d_2, \ell)| < (44 / \log 10) \cdot 10^{-k}$ has no solution. -/
theorem not_step2_linear_form_of_ge_39 {n k ℓ d₁ d₂ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ_ge : 1 ≤ ℓ) (hℓ_le : ℓ ≤ 36)
    (hk : 39 ≤ k) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hd_ne : d₁ ≠ d₂) :
    ¬ (0 < |(n : ℝ) * tribonacciTheta - (k : ℝ) + tribonacciMu2 d₁ d₂ ℓ| ∧
      |(n : ℝ) * tribonacciTheta - (k : ℝ) + tribonacciMu2 d₁ d₂ ℓ| <
        (44 / Real.log 10) * (10 : ℝ) ^ (-(k : ℝ))) := by
  apply not_step2_of_checkStep2Triple_eq_true hn_le hℓ_ge hk hd₁_ge hd₁_le hd_ne
  apply checkStep2Triple_eq_true_of_forEll _ hd₁_ge hd₁_le hd₂_le hd_ne
  interval_cases ℓ <;> decide

/-- Logarithmic-form companion to `not_step2_linear_form_of_ge_39`: for $n \le 2 \times 10^{32}$,
$1 \le \ell \le 36$, $k \ge 39$, $1 \le d_1 \le 9$, $0 \le d_2 \le 9$, and $d_1 \ne d_2$, the
additive logarithmic form $z_2 = \log(9 g(\alpha) / M(\ell)) + n \log \alpha - k \log 10$ cannot
satisfy $0 < |z_2| < 44 \cdot 10^{-k}$. -/
theorem not_step2_log_form_of_ge_39 {n k ℓ d₁ d₂ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ_ge : 1 ≤ ℓ) (hℓ_le : ℓ ≤ 36)
    (hk : 39 ≤ k) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hd_ne : d₁ ≠ d₂) :
    ¬ (0 < |Real.log (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) +
          (n : ℝ) * Real.log tribonacciAlpha - (k : ℝ) * Real.log 10| ∧
      |Real.log (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) +
          (n : ℝ) * Real.log tribonacciAlpha - (k : ℝ) * Real.log 10| <
        44 * (10 : ℝ) ^ (-(k : ℝ))) :=
  not_log_form_of_not_linear_form (tribonacciMu2_def d₁ d₂ ℓ)
    (not_step2_linear_form_of_ge_39 hn_le hℓ_ge hℓ_le hk hd₁_ge hd₁_le hd₂_le hd_ne)

end Papers.arxiv_2610_15770
