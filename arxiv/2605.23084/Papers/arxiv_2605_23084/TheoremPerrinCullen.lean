module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Eric F. Bravo, Florian Luca,
   "Cullen and Woodall numbers in Padovan and Perrin sequences", arXiv:2605.23084v1,
   https://arxiv.org/abs/2605.23084v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2605_23084.Sequences

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import PaperLib.NumberTheory.DiophantineApproximation.MatveevThreeLogs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_23084.BinetAndShifts
import Papers.arxiv_2605_23084.PerrinTwoAdic
import Papers.arxiv_2605_23084.PlasticField
import Papers.arxiv_2605_23084.PlasticLogBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Padics.PadicValNat

/-!
# Cullen Numbers and Cullen Primes in the Perrin Sequence (`arXiv:2605.23084v1`)

Complete resolution of the Diophantine equation $R_n = C_m$ in integers $m \ge 1$ and $n \ge 0$,
determining all Cullen numbers and Cullen primes in the Perrin sequence for Herbert Batte,
Eric F. Bravo, and Florian Luca, *Cullen and Woodall numbers in Padovan and Perrin sequences*
(`arXiv:2605.23084v1`, 2026-05-21).

- Initial index bounds $n \ge 15$ and $n < 4 m + 1$ for $m \ge 4$.
- Absolute bound $m < 5.4 \times 10^{14}$ via Matveev's Theorem 2.1 for three $\mathbb{Q}$-linearly
  independent logarithms over $\mathbb{Q}(\alpha)$ when $m$ has an odd prime factor, and via
  Laurent--Mignotte--Nesterenko's two-logarithm theorem under standard Lean axioms when $m = 2^k$.
- Reduction via the 2-adic valuation of $R_n - 1$ in both non-exceptional
  ($n \not\equiv 5, 10 \pmod{14}$) and exceptional ($n \equiv 5, 10 \pmod{14}$) residue classes to
  $m \le 51$ and $n \le 139$, followed by finite search elimination.
- Determination that $3 = C_1 = R_0 = R_3$ is the unique Cullen number (and unique Cullen prime)
  in the Perrin sequence.

## Main declarations

- `Papers.arxiv_2605_23084.perrin_eq_cullen_ge_fifteen`,
  `Papers.arxiv_2605_23084.perrin_eq_cullen_lt_four_mul_add_one`: initial index bounds for
  $R_n = C_m$ with $m \ge 4$.
- `Papers.arxiv_2605_23084.perrin_eq_cullen_m_lt`: Matveev absolute bound
  $m < 5.4 \times 10^{14}$ for $R_n = C_m$ with $m \ge 4$ and $n \ge 15$.
- `Papers.arxiv_2605_23084.perrin_eq_cullen_m_le_five_of_not_mod_5_or_10`,
  `Papers.arxiv_2605_23084.perrin_eq_cullen_m_le_fifty_one`,
  `Papers.arxiv_2605_23084.perrin_eq_cullen_n_le_139`,
  `Papers.arxiv_2605_23084.perrin_ne_cullen_on_search_box`: 2-adic reduction to $m \le 51$ and
  $n \le 139$, and elimination on the finite search rectangle.
- `Papers.arxiv_2605_23084.perrin_eq_cullen_iff`,
  `Papers.arxiv_2605_23084.isCullenInt_perrin_iff`,
  `Papers.arxiv_2605_23084.cullen_in_perrin_iff`,
  `Papers.arxiv_2605_23084.cullen_in_perrin_set`: characterization of all Cullen numbers in the
  Perrin sequence.
- `Papers.arxiv_2605_23084.cullen_prime_in_perrin_iff`,
  `Papers.arxiv_2605_23084.cullen_primes_in_perrin_set`: characterization of all Cullen primes
  in the Perrin sequence.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§1.1 Theorem 1.3 and Corollary 1.4, lines 92–98; §4 Equations (4.1)–(4.2), §4.1 Lemma 4.1, and
  §4.2 Equations (4.6)–(4.7), lines 1183–1297).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Initial Index Bounds for $m \ge 4$ -/

/-- Any solution $(n, m)$ in natural numbers to $R_n = C_m$ with $m \ge 4$ satisfies
$n \ge 15$. -/
theorem perrin_eq_cullen_ge_fifteen {n m : ℕ} (hm : 4 ≤ m) (h : perrin n = (cullen m : ℤ)) :
    15 ≤ n := by
  by_contra! hn
  have hc4 : cullen 4 ≤ cullen m := cullen_strictMono.monotone hm
  have hc4_val : cullen 4 = 65 := by decide
  have hn_le : n ≤ 14 := by omega
  have hper_lt : perrin n < 65 := by
    interval_cases n <;> decide
  omega

/-- Any solution $(n, m)$ in natural numbers to $R_n = C_m$ with $m \ge 4$ satisfies
$n < 4 m + 1$. -/
theorem perrin_eq_cullen_lt_four_mul_add_one {n m : ℕ} (hm : 4 ≤ m)
    (h : perrin n = (cullen m : ℤ)) : n < 4 * m + 1 := by
  have hn15 : 15 ≤ n := perrin_eq_cullen_ge_fifteen hm h
  have hgrow : plasticAlpha ^ (n - 1) < (perrin n : ℝ) - 1 :=
    perrin_sub_one_gt_plasticAlpha_pow (by omega)
  have hsub : (perrin n : ℝ) - 1 = (m : ℝ) * (2 : ℝ) ^ m := by
    have hreal : (perrin n : ℝ) = ((cullen m : ℕ) : ℝ) := by exact_mod_cast h
    rw [hreal, cullen_def]
    push_cast
    ring
  rw [hsub] at hgrow
  have hα_pos : 0 ≤ plasticAlpha ^ (n - 1) := pow_nonneg plasticAlpha_pos.le (n - 1)
  have hsq_lt : (plasticAlpha ^ (n - 1)) ^ 2 < ((m : ℝ) * (2 : ℝ) ^ m) ^ 2 :=
    pow_lt_pow_left₀ hgrow hα_pos (by decide)
  have hm_sq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow hm
  have h8m : ((m : ℝ) * (2 : ℝ) ^ m) ^ 2 ≤ (8 : ℝ) ^ m := by
    calc ((m : ℝ) * (2 : ℝ) ^ m) ^ 2
        = (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ 2) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]
      _ = (8 : ℝ) ^ m := by
          rw [← mul_pow]
          norm_num
  have hα8m : (8 : ℝ) ^ m < plasticAlpha ^ (8 * m) := by
    calc (8 : ℝ) ^ m < (plasticAlpha ^ 8) ^ m :=
          pow_lt_pow_left₀ plasticAlpha_eight_gt_eight (by norm_num) (by omega)
      _ = plasticAlpha ^ (8 * m) := (pow_mul plasticAlpha 8 m).symm
  have hpow_lt : plasticAlpha ^ (2 * (n - 1)) < plasticAlpha ^ (8 * m) := by
    calc plasticAlpha ^ (2 * (n - 1))
        = (plasticAlpha ^ (n - 1)) ^ 2 := by rw [mul_comm, pow_mul]
      _ < ((m : ℝ) * (2 : ℝ) ^ m) ^ 2 := hsq_lt
      _ ≤ (8 : ℝ) ^ m := h8m
      _ < plasticAlpha ^ (8 * m) := hα8m
  have hexp_lt : 2 * (n - 1) < 8 * m :=
    (pow_lt_pow_iff_right₀ one_lt_plasticAlpha).mp hpow_lt
  omega

/-! ### Absolute Upper Bound on $m$ via Linear Forms in Three Logarithms -/

private theorem perrin_cullen_prox {n m : ℕ} (hm : 4 ≤ m) (hn : 15 ≤ n)
    (h : perrin n = (cullen m : ℤ)) :
    |(2 : ℝ) ^ (-(m : ℤ)) * (m : ℝ)⁻¹ * plasticAlpha ^ n - 1| < 0.3 / (2 : ℝ) ^ m := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hper_real : (perrin n : ℝ) = (m : ℝ) * (2 : ℝ) ^ m + 1 := by
    have hr : (perrin n : ℝ) = ((cullen m : ℕ) : ℝ) := by exact_mod_cast h
    rw [hr, cullen_def]
    push_cast
    ring
  have hbinet := perrin_nat_eq_plasticAlpha_pow_add_re n
  have hrew : (2 : ℝ) ^ (-(m : ℤ)) * (m : ℝ)⁻¹ * plasticAlpha ^ n - 1 =
      (1 - (padovanBeta ^ n + padovanGamma ^ n).re) / ((m : ℝ) * (2 : ℝ) ^ m) := by
    rw [zpow_neg, zpow_natCast]
    field_simp [hm_pos.ne', h2m_pos.ne']
    linarith
  have hnum_lt : |1 - (padovanBeta ^ n + padovanGamma ^ n).re| < 1.2 := by
    rcases (by omega : n = 15 ∨ n = 16 ∨ 17 ≤ n) with rfl | rfl | hn17
    · have hp15 : (perrin (15 : ℕ) : ℝ) = 68 := by
        exact_mod_cast (by decide : perrin (15 : ℕ) = 68)
      have heq15 : 1 - (padovanBeta ^ 15 + padovanGamma ^ 15).re = plasticAlpha ^ 15 - 67 := by
        linarith [perrin_nat_eq_plasticAlpha_pow_add_re 15]
      have hlo : (67 : ℝ) < plasticAlpha ^ 15 := by
        calc (67 : ℝ) < 1.324717 ^ 15 := by norm_num
          _ < plasticAlpha ^ 15 :=
              pow_lt_pow_left₀ plasticAlpha_bounds.1 (by norm_num) (by decide)
      have hhi : plasticAlpha ^ 15 < 68.2 := by
        calc plasticAlpha ^ 15 < 1.324719 ^ 15 :=
              pow_lt_pow_left₀ plasticAlpha_bounds.2 plasticAlpha_pos.le (by decide)
          _ < 68.2 := by norm_num
      rw [heq15, abs_lt]
      constructor <;> linarith
    · have hp16 : (perrin (16 : ℕ) : ℝ) = 90 := by
        exact_mod_cast (by decide : perrin (16 : ℕ) = 90)
      have heq16 : 1 - (padovanBeta ^ 16 + padovanGamma ^ 16).re = plasticAlpha ^ 16 - 89 := by
        linarith [perrin_nat_eq_plasticAlpha_pow_add_re 16]
      have hlo : (89 : ℝ) < plasticAlpha ^ 16 := by
        calc (89 : ℝ) < 1.324717 ^ 16 := by norm_num
          _ < plasticAlpha ^ 16 :=
              pow_lt_pow_left₀ plasticAlpha_bounds.1 (by norm_num) (by decide)
      have hhi : plasticAlpha ^ 16 < 90.2 := by
        calc plasticAlpha ^ 16 < 1.324719 ^ 16 :=
              pow_lt_pow_left₀ plasticAlpha_bounds.2 plasticAlpha_pos.le (by decide)
          _ < 90.2 := by norm_num
      rw [heq16, abs_lt]
      constructor <;> linarith
    · have hre_le : |(padovanBeta ^ n + padovanGamma ^ n).re| ≤
          ‖padovanBeta‖ ^ n + ‖padovanGamma‖ ^ n := by
        calc |(padovanBeta ^ n + padovanGamma ^ n).re|
            ≤ ‖padovanBeta ^ n + padovanGamma ^ n‖ := Complex.abs_re_le_norm _
          _ ≤ ‖padovanBeta ^ n‖ + ‖padovanGamma ^ n‖ := norm_add_le _ _
          _ = ‖padovanBeta‖ ^ n + ‖padovanGamma‖ ^ n := by rw [norm_pow, norm_pow]
      have hβn : ‖padovanBeta‖ ^ n ≤ (0.87 : ℝ) ^ 17 := by
        calc ‖padovanBeta‖ ^ n ≤ (0.87 : ℝ) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) norm_padovanBeta_lt.le n
          _ ≤ (0.87 : ℝ) ^ 17 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hn17
      have hγn : ‖padovanGamma‖ ^ n ≤ (0.87 : ℝ) ^ 17 := by
        calc ‖padovanGamma‖ ^ n ≤ (0.87 : ℝ) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) norm_padovanGamma_lt.le n
          _ ≤ (0.87 : ℝ) ^ 17 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hn17
      have hsum17 : 1 + 2 * (0.87 : ℝ) ^ 17 < 1.2 := by norm_num
      have hre_bounds := abs_le.mp hre_le
      rw [abs_lt]
      constructor <;> linarith
  rw [hrew, abs_div, abs_of_pos (mul_pos hm_pos h2m_pos)]
  calc |1 - (padovanBeta ^ n + padovanGamma ^ n).re| / ((m : ℝ) * (2 : ℝ) ^ m)
      < 1.2 / ((m : ℝ) * (2 : ℝ) ^ m) :=
        div_lt_div_of_pos_right hnum_lt (mul_pos hm_pos h2m_pos)
    _ ≤ 1.2 / (4 * (2 : ℝ) ^ m) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hm_ge4 h2m_pos.le)
    _ = 0.3 / (2 : ℝ) ^ m := by ring

private theorem perrin_cullen_linearForm_abs_lt {n m : ℕ} (hm : 4 ≤ m) (hn : 15 ≤ n)
    (h : perrin n = (cullen m : ℤ)) :
    |(m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha| <
      (2 : ℝ) ^ (-(m : ℤ)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2z_pos : 0 < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hαn_pos : 0 < plasticAlpha ^ n := pow_pos plasticAlpha_pos n
  have hprox : |(2 : ℝ) ^ (-(m : ℤ)) * (m : ℝ)⁻¹ * plasticAlpha ^ n - 1| <
      0.35 / (2 : ℝ) ^ m :=
    (perrin_cullen_prox hm hn h).trans
      (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hlog := abs_log_lt_two_zpow_neg (by omega : 1 ≤ m) hprox
  have hlog_eq :
      Real.log ((2 : ℝ) ^ (-(m : ℤ)) * (m : ℝ)⁻¹ * plasticAlpha ^ n) =
        -((m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha) := by
    rw [Real.log_mul (mul_pos h2z_pos (inv_pos.mpr hm_pos)).ne' hαn_pos.ne',
      Real.log_mul h2z_pos.ne' (inv_ne_zero hm_pos.ne'),
      Real.log_zpow, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rwa [hlog_eq, abs_neg] at hlog

private theorem perrin_cullen_log_linearForm_lt {n m : ℕ} (hm : 4 ≤ m) (hn : 15 ≤ n)
    (h : perrin n = (cullen m : ℤ)) :
    Real.log |(m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha| <
      -(m : ℝ) * Real.log 2 :=
  log_abs_lt_neg_mul_log_two (perrin_linearForm_ne_zero (by omega))
    (perrin_cullen_linearForm_abs_lt hm hn h)

private theorem exists_odd_prime_dvd_or_eq_two_pow {m : ℕ} (hm : 1 ≤ m) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m) ∨ ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact Or.inr ⟨0, rfl⟩
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      by_cases hp2 : p = 2
      · rw [hp2] at hpm
        rcases hpm with ⟨m', rfl⟩
        have hm'1 : 1 ≤ m' := by omega
        have hm'_lt : m' < 2 * m' := by omega
        rcases ih m' hm'_lt hm'1 with ⟨q, hq, hq2, hqm'⟩ | ⟨k, rfl⟩
        · exact Or.inl ⟨q, hq, hq2, dvd_mul_of_dvd_right hqm' 2⟩
        · exact Or.inr ⟨k + 1, by ring⟩
      · exact Or.inl ⟨p, hp, hp2, hpm⟩

private theorem perrin_cullen_log_linearForm_gt {n m p : ℕ} (hm : 4 ≤ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m) (hn_ub : n < 4 * m + 1) :
    -(81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log 2 * Real.log (m : ℝ) *
        Real.log plasticAlpha *
        Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1))) <
      Real.log |(m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha| := by
  let γ : Fin 3 → plasticField := fun j ↦
    if j = 0 then ⟨2, ofNat_mem plasticField 2⟩
    else if j = 1 then ⟨(m : ℝ), plasticField.natCast_mem m⟩
    else ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  let b : Fin 3 → ℤ := fun j ↦
    if j = 0 then (m : ℤ) else if j = 1 then 1 else -(n : ℤ)
  let A : Fin 3 → ℝ := fun j ↦
    if j = 0 then 3 * Real.log 2
    else if j = 1 then 3 * Real.log (m : ℝ)
    else Real.log plasticAlpha
  have hj_cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m))
  have hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ) := by
    intro j
    rcases hj_cases j with rfl | rfl | rfl
    · change (0 : ℝ) < 2
      norm_num
    · change (0 : ℝ) < (m : ℝ)
      exact hm_pos
    · change (0 : ℝ) < plasticAlpha
      exact plasticAlpha_pos
  have hb₀ : b 0 ≠ 0 := by
    change (m : ℤ) ≠ 0
    omega
  have hb0_cast : (b 0 : ℝ) = (m : ℝ) := by
    change ((m : ℤ) : ℝ) = (m : ℝ)
    exact Int.cast_natCast m
  have hb1_cast : (b 1 : ℝ) = 1 := by
    change ((1 : ℤ) : ℝ) = 1
    exact Int.cast_one
  have hb2_cast : (b 2 : ℝ) = -(n : ℝ) := by
    have h2 : b 2 = -(n : ℤ) := rfl
    rw [h2, Int.cast_neg, Int.cast_natCast]
  have hsum_eq :
      ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) =
        (m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha := by
    rw [Fin.sum_univ_three, hb0_cast, hb1_cast, hb2_cast]
    change (m : ℝ) * Real.log 2 + 1 * Real.log (m : ℝ) + -(n : ℝ) * Real.log plasticAlpha =
      (m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha
    ring
  have hγ_li : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (γ j : ℝ)) := by
    have hfun : (fun j : Fin 3 ↦ Real.log (γ j : ℝ)) =
        ![Real.log 2, Real.log (m : ℝ), Real.log plasticAlpha] := by
      ext j
      fin_cases j <;> rfl
    rw [hfun]
    exact linearIndependent_log_perrin_of_odd_prime (by omega) hp hp2 hpm
  have hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ plasticField : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j := by
    intro j
    rw [finrank_plasticField]
    rcases hj_cases j with rfl | rfl | rfl
    · change max (((3 : ℕ) : ℝ) * NumberField.absLogHeight₁ (2 : ℝ))
          (max |Real.log 2| 0.16) ≤ 3 * Real.log 2
      have hht : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
        have h2 := NumberField.absLogHeight₁_natCast (F := ℝ) 2
        rwa [Nat.cast_ofNat] at h2
      rw [Nat.cast_ofNat, hht, abs_of_pos (by linarith)]
      exact max_le le_rfl (max_le (by linarith) (by linarith))
    · change max (((3 : ℕ) : ℝ) * NumberField.absLogHeight₁ (m : ℝ))
          (max |Real.log (m : ℝ)| 0.16) ≤ 3 * Real.log (m : ℝ)
      rw [Nat.cast_ofNat, NumberField.absLogHeight₁_natCast, abs_of_pos (by linarith)]
      exact max_le le_rfl (max_le (by linarith) (by linarith))
    · change max (((3 : ℕ) : ℝ) * NumberField.absLogHeight₁ plasticAlpha)
          (max |Real.log plasticAlpha| 0.16) ≤ Real.log plasticAlpha
      have hα_gt := log_plasticAlpha_gt
      rw [Nat.cast_ofNat, absLogHeight₁_plasticAlpha, abs_of_pos (by linarith)]
      exact max_le (by linarith) (max_le le_rfl (by linarith))
  have hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ (m : ℝ) := by
    intro j
    rcases hj_cases j with rfl | rfl | rfl
    · rw [hb0_cast, abs_of_pos hm_pos]
      change (m : ℝ) * (3 * Real.log 2) / (3 * Real.log 2) ≤ (m : ℝ)
      rw [mul_div_cancel_right₀ _ (by linarith)]
    · rw [hb1_cast, abs_one, one_mul]
      change 3 * Real.log (m : ℝ) / (3 * Real.log 2) ≤ (m : ℝ)
      rw [mul_div_mul_left _ _ (by norm_num)]
      exact log_natCast_div_log_two_le (by omega)
    · rw [hb2_cast, abs_neg, Nat.abs_cast]
      change (n : ℝ) * Real.log plasticAlpha / (3 * Real.log 2) ≤ (m : ℝ)
      exact mul_log_plasticAlpha_div_three_log_two_le (by omega) (by omega)
  have hmat :=
    PaperLib.Real.matveev_three_logs plasticField γ b A (m : ℝ) hγ_pos hγ_li hb₀ hA hB
  rw [finrank_plasticField, hsum_eq, PaperLib.Complex.matveevThreeLowerBoundRHS_def] at hmat
  have hrhs_eq :
      PaperLib.Complex.matveevThreeKappa 3 1 * (3 : ℕ) ^ 2 * A 0 * A 1 * A 2 *
          Real.log (1.5 * Real.exp 1 * (3 : ℕ) * (m : ℝ) * Real.log (Real.exp 1 * (3 : ℕ))) =
        81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log 2 * Real.log (m : ℝ) *
          Real.log plasticAlpha *
          Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1)) := by
    change PaperLib.Complex.matveevThreeKappa 3 1 * (3 : ℕ) ^ 2 * (3 * Real.log 2) *
          (3 * Real.log (m : ℝ)) * Real.log plasticAlpha *
          Real.log (1.5 * Real.exp 1 * (3 : ℕ) * (m : ℝ) * Real.log (Real.exp 1 * (3 : ℕ))) = _
    push_cast
    have hlog_arg :
        1.5 * Real.exp 1 * (3 : ℝ) * (m : ℝ) * Real.log (Real.exp 1 * (3 : ℝ)) =
          4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1) := by
      rw [show Real.exp 1 * (3 : ℝ) = 3 * Real.exp 1 by ring]
      ring
    rw [hlog_arg]
    ring
  rwa [hrhs_eq] at hmat

private theorem perrin_cullen_matveev_ineq {n m p : ℕ} (hm : 4 ≤ m) (hn : 15 ≤ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m) (h : perrin n = (cullen m : ℤ)) :
    (m : ℝ) <
      81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha * Real.log (m : ℝ) *
        Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1)) := by
  have hn_ub : n < 4 * m + 1 := perrin_eq_cullen_lt_four_mul_add_one hm h
  have hub := perrin_cullen_log_linearForm_lt hm hn h
  have hlb := perrin_cullen_log_linearForm_gt hm hp hp2 hpm hn_ub
  have hmul :
      (m : ℝ) * Real.log 2 <
        (81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha * Real.log (m : ℝ) *
          Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1))) *
          Real.log 2 := by
    linarith
  exact lt_of_mul_lt_mul_right hmul (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

private theorem perrin_cullen_two_pow_lmn_gt {n k : ℕ} (hn : 15 ≤ n) :
    -PaperLib.Real.lmnLowerBoundRHS 3 2 (Real.exp (1 / 3)) ((2 ^ k + k : ℕ) : ℤ) (-(n : ℤ)) <
      Real.log |((2 ^ k : ℕ) : ℝ) * Real.log 2 + Real.log ((2 ^ k : ℕ) : ℝ) -
        (n : ℝ) * Real.log plasticAlpha| := by
  let γ₁ : plasticField := ⟨2, ofNat_mem plasticField 2⟩
  let γ₂ : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have hγ₁ : 0 < (γ₁ : ℝ) := by change (0 : ℝ) < 2; norm_num
  have hγ₂ : 0 < (γ₂ : ℝ) := plasticAlpha_pos
  have hb₁ : ((2 ^ k + k : ℕ) : ℤ) ≠ 0 := by positivity
  have hb₂ : (-(n : ℤ)) ≠ 0 := by omega
  have hlogB₁ :
      PaperLib.Real.lmnLogBound (Module.finrank ℚ plasticField) (γ₁ : ℝ) ≤ Real.log 2 := by
    rw [finrank_plasticField, PaperLib.Real.lmnLogBound_def]
    change max (NumberField.absLogHeight₁ (2 : ℝ))
        (max (|Real.log 2| / ((3 : ℕ) : ℝ)) (1 / ((3 : ℕ) : ℝ))) ≤ Real.log 2
    have hht : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
      simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 2
    have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Nat.cast_ofNat, hht, abs_of_pos (by linarith)]
    exact max_le le_rfl (max_le (by linarith) (by linarith))
  have hlogB₂ :
      PaperLib.Real.lmnLogBound (Module.finrank ℚ plasticField) (γ₂ : ℝ) ≤
        Real.log (Real.exp (1 / 3)) := by
    rw [finrank_plasticField, PaperLib.Real.lmnLogBound_def, Real.log_exp]
    change max (NumberField.absLogHeight₁ plasticAlpha)
        (max (|Real.log plasticAlpha| / ((3 : ℕ) : ℝ)) (1 / ((3 : ℕ) : ℝ))) ≤ 1 / 3
    have hα_pos : 0 < Real.log plasticAlpha := Real.log_pos one_lt_plasticAlpha
    have hα_lt := log_plasticAlpha_lt
    rw [Nat.cast_ofNat, absLogHeight₁_plasticAlpha, abs_of_pos hα_pos]
    exact max_le (by linarith) (max_le (by linarith) le_rfl)
  have hlmn := PaperLib.Real.laurentMignotteNesterenko_two_logs plasticField γ₁ γ₂
    ((2 ^ k + k : ℕ) : ℤ) (-(n : ℤ)) 2 (Real.exp (1 / 3))
    hγ₁ hγ₂ isMulIndepPair_two_plasticAlpha hb₁ hb₂
    (by norm_num) (Real.one_lt_exp_iff.mpr (by norm_num)) hlogB₁ hlogB₂
  rw [finrank_plasticField] at hlmn
  have hform :
      (((2 ^ k + k : ℕ) : ℤ) : ℝ) * Real.log (γ₁ : ℝ) +
          ((-(n : ℤ) : ℤ) : ℝ) * Real.log (γ₂ : ℝ) =
        ((2 ^ k : ℕ) : ℝ) * Real.log 2 + Real.log ((2 ^ k : ℕ) : ℝ) -
          (n : ℝ) * Real.log plasticAlpha := by
    change (((2 ^ k + k : ℕ) : ℤ) : ℝ) * Real.log 2 +
        ((-(n : ℤ) : ℤ) : ℝ) * Real.log plasticAlpha = _
    have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
    rw [hlog2k]
    push_cast
    ring
  rwa [hform] at hlmn

/-- Absolute Matveev upper bound: any solution $(n, m)$ in natural numbers to $R_n = C_m$ with
$m \ge 4$ and $n \ge 15$ satisfies $m < 5.4 \times 10^{14}$. -/
theorem perrin_eq_cullen_m_lt {n m : ℕ} (hm : 4 ≤ m) (hn : 15 ≤ n)
    (h : perrin n = (cullen m : ℤ)) : (m : ℝ) < 5.4 * (10 : ℝ) ^ 14 := by
  rcases exists_odd_prime_dvd_or_eq_two_pow (by omega : 1 ≤ m) with ⟨p, hp, hp2, hpm⟩ | ⟨k, rfl⟩
  · have hineq := perrin_cullen_matveev_ineq hm hn hp hp2 hpm h
    by_contra! hge
    exact lt_irrefl _ (hineq.trans (matveev_bound_perrin_lt_self hge))
  · have hk2 : 2 ≤ k := by
      by_contra! hk_lt
      interval_cases k <;> omega
    have hn_ub : n < 4 * 2 ^ k + 1 := perrin_eq_cullen_lt_four_mul_add_one hm h
    have hub := perrin_cullen_log_linearForm_lt hm hn h
    have hlb := perrin_cullen_two_pow_lmn_gt (k := k) hn
    by_contra! hge
    have hlmn_lt := lmn_bound_perrin_two_pow_lt_self hk2 hn_ub hge
    linarith

/-! ### Lowering the Upper Bound via 2-Adic Valuations and Finite Search -/

private theorem le_padicValNat_perrin_sub_one {n m : ℕ} (hm : 1 ≤ m)
    (h : perrin n = (cullen m : ℤ)) :
    m ≤ padicValNat 2 (perrin n - 1).natAbs := by
  have hsub : perrin n - 1 = ((m * 2 ^ m : ℕ) : ℤ) := by
    rw [h, cullen_def]
    push_cast
    ring
  rw [hsub, Int.natAbs_natCast, Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide)
    (mul_ne_zero (by omega) (pow_ne_zero m (by decide)))).mp (dvd_mul_left (2 ^ m) m)

private theorem padicValNat_perrin_sub_one_le_log {n : ℕ} (hn5 : n % 14 ≠ 5)
    (hn10 : n % 14 ≠ 10) :
    (padicValNat 2 (perrin n - 1).natAbs : ℝ) ≤ Real.log (n + 2 : ℝ) / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_ge_one : 1 ≤ Real.log ((n : ℝ) + 2) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hn2_ge)
  rw [padicValNat_perrin_sub_one hn5 hn10]
  split_ifs
  · rw [Nat.cast_zero]
    linarith
  · rw [Nat.cast_one]
    linarith
  · rw [Nat.cast_ofNat]
    linarith
  · push_cast
    have htau := TauCeti.padicValNat_le_log_div_log_two 2 (n + 2)
    rw [Nat.cast_add, Nat.cast_ofNat] at htau
    linarith

private theorem four_mul_add_three_le_two_pow {m : ℕ} (hm : 6 ≤ m) :
    4 * m + 3 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ']
    omega

/-- In the non-exceptional residue classes $n \not\equiv 5, 10 \pmod{14}$, any solution to
$R_n = C_m$ with $m \ge 4$ satisfies $m \le 5$. -/
theorem perrin_eq_cullen_m_le_five_of_not_mod_5_or_10 {n m : ℕ} (hm : 4 ≤ m)
    (hn5 : n % 14 ≠ 5) (hn10 : n % 14 ≠ 10) (h : perrin n = (cullen m : ℤ)) :
    m ≤ 5 := by
  have hm_val : (m : ℝ) ≤ (padicValNat 2 (perrin n - 1).natAbs : ℝ) := by
    exact_mod_cast le_padicValNat_perrin_sub_one (by omega) h
  have hval_log := padicValNat_perrin_sub_one_le_log hn5 hn10
  have hn_ub : n < 4 * m + 1 := perrin_eq_cullen_lt_four_mul_add_one hm h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2_lt : (n : ℝ) + 2 < 4 * (m : ℝ) + 3 := by exact_mod_cast (by omega : n + 2 < 4 * m + 3)
  have hlog_lt : Real.log ((n : ℝ) + 2) / Real.log 2 <
      Real.log (4 * (m : ℝ) + 3) / Real.log 2 :=
    div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hn2_lt) hlog2_pos
  have hm_lt : (m : ℝ) < Real.log (4 * (m : ℝ) + 3) / Real.log 2 + 1 := by linarith
  by_contra! hm6
  have hpow_nat : 4 * m + 3 ≤ 2 ^ (m - 1) := four_mul_add_three_le_two_pow hm6
  have hpow_real : 4 * (m : ℝ) + 3 ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast hpow_nat
  have hlog_le : Real.log (4 * (m : ℝ) + 3) ≤ ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
    have hl := Real.log_le_log (by positivity) hpow_real
    rwa [Real.log_pow] at hl
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_sub] at hlog_le
  have hdiv_le : Real.log (4 * (m : ℝ) + 3) / Real.log 2 ≤ (m : ℝ) - 1 :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  linarith

/-- Any solution $(n, m)$ in natural numbers to $R_n = C_m$ with $m \ge 4$ satisfies
$m \le 51$. -/
theorem perrin_eq_cullen_m_le_fifty_one {n m : ℕ} (hm : 4 ≤ m)
    (h : perrin n = (cullen m : ℤ)) : m ≤ 51 := by
  by_cases hmod : n % 14 = 5 ∨ n % 14 = 10
  · have hn15 : 15 ≤ n := perrin_eq_cullen_ge_fifteen hm h
    have hn_ub : n < 4 * m + 1 := perrin_eq_cullen_lt_four_mul_add_one hm h
    have hm_lt : (m : ℝ) < 5.4 * (10 : ℝ) ^ 14 := perrin_eq_cullen_m_lt hm hn15 h
    have hn_le : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * m)
    have hn_lt : (n : ℝ) < 2.2 * (10 : ℝ) ^ 15 := by linarith
    exact (le_padicValNat_perrin_sub_one (by omega) h).trans
      (padicValNat_perrin_sub_one_le_of_mod_5_or_10 hmod hn_lt)
  · push Not at hmod
    exact (perrin_eq_cullen_m_le_five_of_not_mod_5_or_10 hm hmod.1 hmod.2 h).trans (by decide)

/-- Any solution $(n, m)$ in natural numbers to $R_n = C_m$ with $m \ge 4$ satisfies
$n \le 139$. -/
theorem perrin_eq_cullen_n_le_139 {n m : ℕ} (hm : 4 ≤ m)
    (h : perrin n = (cullen m : ℤ)) : n ≤ 139 := by
  have hm51 : m ≤ 51 := perrin_eq_cullen_m_le_fifty_one hm h
  have hc_le : (cullen m : ℤ) ≤ (cullen 51 : ℤ) := by
    exact_mod_cast cullen_strictMono.monotone hm51
  have h139_140 : perrin (139 : ℕ) < (cullen 51 : ℤ) ∧ (cullen 51 : ℤ) < perrin (140 : ℕ) := by
    decide
  by_contra! hn140
  have hp_ge : perrin (140 : ℕ) ≤ perrin n := by
    rcases eq_or_lt_of_le (by omega : 140 ≤ n) with rfl | hgt
    · exact le_rfl
    · exact (perrin_strictMono_from_six (by decide : 6 ≤ 140) hgt).le
  linarith [h139_140.2]

private def perrinTripleMod256 : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 0, 2)
  | n + 1 =>
    let (a, b, c) := perrinTripleMod256 n
    (b, c, (a + b) % 256)

private theorem perrinTripleMod256_spec (n : ℕ) :
    ((perrinTripleMod256 n).1 : ZMod 256) = (perrin n : ZMod 256) ∧
      ((perrinTripleMod256 n).2.1 : ZMod 256) = (perrin ((n : ℤ) + 1) : ZMod 256) ∧
      ((perrinTripleMod256 n).2.2 : ZMod 256) = (perrin ((n : ℤ) + 2) : ZMod 256) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases h : perrinTripleMod256 k with ⟨a, b, c⟩
    rw [h] at ih
    dsimp only [perrinTripleMod256]
    rw [h]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      exact ih.2.1
    · rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 by push_cast; ring]
      exact ih.2.2
    · rw [ZMod.natCast_mod, Nat.cast_add, ih.1, ih.2.1,
        show ((k + 1 : ℕ) : ℤ) + 2 = (k : ℤ) + 3 by push_cast; ring,
        perrin_add_three, Int.cast_add, add_comm]

private theorem perrinTripleMod256_ne_one_check :
    (List.range 140).all (fun n ↦ decide (n < 15) || (perrinTripleMod256 n).1 % 256 != 1) =
      true := by
  decide

private theorem perrin_sub_one_zmod256_ne_zero {n : ℕ} (hn15 : 15 ≤ n) (hn139 : n ≤ 139) :
    (perrin n - 1 : ZMod 256) ≠ 0 := by
  intro h0
  have : Fact (1 < 256) := ⟨by decide⟩
  have hmem : n ∈ List.range 140 := List.mem_range.mpr (by omega)
  have hbool := (List.all_eq_true.mp perrinTripleMod256_ne_one_check) n hmem
  have hlt_false : decide (n < 15) = false := decide_eq_false (by omega)
  rw [hlt_false, Bool.false_or] at hbool
  have hne : (perrinTripleMod256 n).1 % 256 ≠ 1 := bne_iff_ne.mp hbool
  have hzmod : ((perrinTripleMod256 n).1 : ZMod 256) = 1 := by
    rw [(perrinTripleMod256_spec n).1]
    exact sub_eq_zero.mp h0
  have hval := congrArg ZMod.val hzmod
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact hne hval

private theorem cullen_sub_one_zmod256_eq_zero :
    ∀ m ∈ Finset.Icc (8 : ℕ) 51, ((cullen m : ℤ) - 1 : ZMod 256) = 0 := by
  decide

private theorem perrin_ne_cullen_small_box :
    ∀ p ∈ Finset.Icc (4 : ℕ) 7 ×ˢ Finset.Icc (15 : ℕ) 24,
      perrin p.2 ≠ (cullen p.1 : ℤ) := by
  decide

/-- Elimination on the finite search rectangle: the equation $R_n = C_m$ has no integer
solutions with $4 \le m \le 51$ and $15 \le n \le 139$. -/
theorem perrin_ne_cullen_on_search_box {m n : ℕ} (hm4 : 4 ≤ m) (hm51 : m ≤ 51)
    (hn15 : 15 ≤ n) (hn139 : n ≤ 139) : perrin n ≠ (cullen m : ℤ) := by
  intro h
  have hnz : (perrin n - 1 : ZMod 256) ≠ 0 := perrin_sub_one_zmod256_ne_zero hn15 hn139
  have hm7 : m ≤ 7 := by
    by_contra! hm8
    have hz : ((cullen m : ℤ) - 1 : ZMod 256) = 0 :=
      cullen_sub_one_zmod256_eq_zero m (Finset.mem_Icc.mpr ⟨hm8, hm51⟩)
    have heq : (perrin n - 1 : ZMod 256) = ((cullen m : ℤ) - 1 : ZMod 256) := by rw [h]
    exact hnz (heq.trans hz)
  have hn24 : n ≤ 24 := by
    by_contra! hn25
    have hc7 : (cullen m : ℤ) ≤ (cullen 7 : ℤ) := by
      exact_mod_cast cullen_strictMono.monotone hm7
    have hp25_val : (cullen 7 : ℤ) < perrin (25 : ℕ) := by decide
    have hp_ge : perrin (25 : ℕ) ≤ perrin n := by
      rcases eq_or_lt_of_le (by omega : 25 ≤ n) with rfl | hgt
      · exact le_rfl
      · exact (perrin_strictMono_from_six (by decide : 6 ≤ 25) hgt).le
    omega
  exact perrin_ne_cullen_small_box (m, n)
    (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm4, hm7⟩, Finset.mem_Icc.mpr ⟨hn15, hn24⟩⟩) h

/-! ### Complete Resolution of $R_n = C_m$, Cullen Numbers, and Cullen Primes in Perrin -/

private theorem perrin_eq_cullen_le_three :
    ∀ p ∈ Finset.Icc (1 : ℕ) 3 ×ˢ Finset.Icc (0 : ℕ) 11,
      perrin p.2 = (cullen p.1 : ℤ) → p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3) := by
  decide

/-- Complete solution of $R_n = C_m$ in integers $n \ge 0$ and $m \ge 1$: equality holds if and
only if $m = 1$ and $n \in \{0, 3\}$. -/
theorem perrin_eq_cullen_iff (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    perrin n = (cullen m : ℤ) ↔ m = 1 ∧ (n = 0 ∨ n = 3) := by
  constructor
  · intro h
    rcases le_or_gt 4 m with hm4 | hm3
    · exfalso
      exact perrin_ne_cullen_on_search_box hm4
        (perrin_eq_cullen_m_le_fifty_one hm4 h)
        (perrin_eq_cullen_ge_fifteen hm4 h)
        (perrin_eq_cullen_n_le_139 hm4 h) h
    · have hm_le3 : m ≤ 3 := by omega
      have hn11 : n ≤ 11 := by
        by_contra! hn12
        have hc3 : (cullen m : ℤ) ≤ (cullen 3 : ℤ) := by
          exact_mod_cast cullen_strictMono.monotone hm_le3
        have hp12_val : (cullen 3 : ℤ) < perrin (12 : ℕ) := by decide
        have hp_ge : perrin (12 : ℕ) ≤ perrin n := by
          rcases eq_or_lt_of_le (by omega : 12 ≤ n) with rfl | hgt
          · exact le_rfl
          · exact (perrin_strictMono_from_six (by decide : 6 ≤ 12) hgt).le
        omega
      exact perrin_eq_cullen_le_three (m, n)
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm_le3⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn11⟩⟩) h
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

/-- A nonnegative-indexed Perrin number $R_n$ is a Cullen number if and only if $R_n = 3$. -/
theorem isCullenInt_perrin_iff (n : ℕ) : IsCullenInt (perrin n) ↔ perrin n = 3 := by
  rw [isCullenInt_iff]
  constructor
  · rintro ⟨m, hm, heq⟩
    rcases (perrin_eq_cullen_iff n hm).mp heq with ⟨rfl, _⟩
    rw [heq]
    decide
  · intro h3
    exact ⟨1, le_rfl, h3⟩

/-- A natural number $k$ is a Cullen number appearing in the Perrin sequence $\{R_n\}_{n \ge 0}$
if and only if $k = 3$. -/
theorem cullen_in_perrin_iff (k : ℕ) :
    ((∃ n : ℕ, perrin n = (k : ℤ)) ∧ IsCullen k) ↔ k = 3 := by
  rw [isCullen_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, m, hm, rfl⟩
    rcases (perrin_eq_cullen_iff n hm).mp hn with ⟨rfl, _⟩
    decide
  · rintro rfl
    exact ⟨⟨0, by decide⟩, 1, le_rfl, by decide⟩

/-- The set of Cullen numbers appearing in the Perrin sequence $\{R_n\}_{n \ge 0}$ is $\{3\}$. -/
theorem cullen_in_perrin_set :
    {k : ℕ | (∃ n : ℕ, perrin n = (k : ℤ)) ∧ IsCullen k} = {3} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, cullen_in_perrin_iff]

/-- A natural number $p$ is a Cullen prime appearing in the Perrin sequence $\{R_n\}_{n \ge 0}$
if and only if $p = 3$. -/
theorem cullen_prime_in_perrin_iff (p : ℕ) :
    ((∃ n : ℕ, perrin n = (p : ℤ)) ∧ IsCullen p ∧ p.Prime) ↔ p = 3 := by
  constructor
  · rintro ⟨hn, hc, -⟩
    exact (cullen_in_perrin_iff p).mp ⟨hn, hc⟩
  · rintro rfl
    exact ⟨⟨0, by decide⟩, isCullen_iff 3 |>.mpr ⟨1, le_rfl, by decide⟩, Nat.prime_three⟩

/-- The set of Cullen primes appearing in the Perrin sequence $\{R_n\}_{n \ge 0}$ is $\{3\}$. -/
theorem cullen_primes_in_perrin_set :
    {p : ℕ | (∃ n : ℕ, perrin n = (p : ℤ)) ∧ IsCullen p ∧ p.Prime} = {3} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, cullen_prime_in_perrin_iff]

end Papers.arxiv_2605_23084
