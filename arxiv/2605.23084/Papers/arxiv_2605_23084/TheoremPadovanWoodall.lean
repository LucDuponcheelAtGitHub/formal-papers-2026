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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2605_23084.Sequences

import PaperLib.NumberTheory.DiophantineApproximation.MatveevThreeLogs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_23084.BinetAndShifts
import Papers.arxiv_2605_23084.PadovanTwoAdic
import Papers.arxiv_2605_23084.PlasticField
import Papers.arxiv_2605_23084.PlasticLogBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Padics.PadicValNat

/-!
# Woodall Numbers and Woodall Primes in the Padovan Sequence (`arXiv:2605.23084v1`)

Complete formalization of the Diophantine equation $P_n = W_m$ ($n \ge 0$, $m \ge 1$) for
Herbert Batte, Eric F. Bravo, and Florian Luca, *Cullen and Woodall numbers in Padovan and
Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21):

- Initial lower and upper index bounds $n \ge 16$ and $n < 4 m + 2$ for solutions with $m \ge 4$.
- Absolute upper bound $m < 5.6 \times 10^{14}$ via Binet proximity, Matveev's lower bound for
  linear forms in three logarithms over $\mathbb{Q}(\alpha)$, and rational threshold elimination.
- Reduction of the upper bound via the 2-adic valuation of $P_n + 1$: $m \le 9$ in the
  non-exceptional residue classes $n \not\equiv 50 \pmod{112}$, and $m \le 56$ in the exceptional
  class $n \equiv 50 \pmod{112}$, yielding $n \le 153$ and complete finite-box elimination on
  $m \in [4, 56]$, $n \in [16, 153]$.
- Determination of all Woodall numbers ($1$ and $7$) and Woodall primes ($7$) in the Padovan
  sequence.

## Main declarations

- `Papers.arxiv_2605_23084.padovan_eq_woodall_ge_sixteen`,
  `Papers.arxiv_2605_23084.padovan_eq_woodall_lt_four_mul_add_two`: initial bounds $16 \le n$
  and $n < 4 m + 2$ for $P_n = W_m$ with $m \ge 4$.
- `Papers.arxiv_2605_23084.padovan_eq_woodall_m_lt`: absolute Matveev upper bound
  $m < 5.6 \times 10^{14}$ for $P_n = W_m$ with $m \ge 4$ and $n \ge 16$.
- `Papers.arxiv_2605_23084.padovan_eq_woodall_le_padicValNat`,
  `Papers.arxiv_2605_23084.padicValNat_padovan_add_one_le_log`,
  `Papers.arxiv_2605_23084.padovan_eq_woodall_m_le_nine_of_ne_50`,
  `Papers.arxiv_2605_23084.padovan_eq_woodall_m_le_56`,
  `Papers.arxiv_2605_23084.padovan_ne_woodall_on_search_box`: 2-adic bound reduction and
  search-box elimination.
- `Papers.arxiv_2605_23084.padovan_eq_woodall_iff`,
  `Papers.arxiv_2605_23084.isWoodallInt_padovan_iff`,
  `Papers.arxiv_2605_23084.woodall_in_padovan_iff`,
  `Papers.arxiv_2605_23084.woodall_in_padovan_set`: complete characterization of Woodall
  numbers in the Padovan sequence.
- `Papers.arxiv_2605_23084.woodall_prime_in_padovan_iff`,
  `Papers.arxiv_2605_23084.woodall_primes_in_padovan_set`: characterization of Woodall primes
  in the Padovan sequence.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§1.1 Theorem 1.1 `\label{thm:1}` and Corollary 1.2, lines 84–90; §3 equation
  `\label{main:eqn1}` and `\label{E6}`, lines 1013–1026; §3.1 Lemma 3.1 `\label{lem:P1}`,
  lines 1031–1120; §3.2 `\label{eq:m-bound-nu}`, and finite search, lines 1122–1181).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Initial Index Bounds for $P_n = W_m$ ($m \ge 4$) -/

/-- Any solution to $P_n = W_m$ with $m \ge 4$ satisfies $n \ge 16$. -/
theorem padovan_eq_woodall_ge_sixteen {n m : ℕ} (hm : 4 ≤ m)
    (h : padovan n = (woodall m : ℤ)) : 16 ≤ n := by
  by_contra! hn
  have hw_mono : woodall 4 ≤ woodall m :=
    woodall_strictMonoOn.monotoneOn (by decide : (1 : ℕ) ≤ 4) (by omega : 1 ≤ m) hm
  have hw4 : woodall 4 = 63 := by decide
  have hpad_lt : padovan n < 63 := by
    interval_cases n <;> decide
  omega

/-- Any solution to $P_n = W_m$ with $m \ge 4$ satisfies $n < 4 m + 2$. -/
theorem padovan_eq_woodall_lt_four_mul_add_two {n m : ℕ} (hm : 4 ≤ m)
    (h : padovan n = (woodall m : ℤ)) : n < 4 * m + 2 := by
  have hm1 : 1 ≤ m := by omega
  have hsq_nat : m ^ 2 ≤ 2 ^ m := sq_le_two_pow hm
  have hsq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast hsq_nat
  have hw1 : (woodall m : ℝ) + 1 = (m : ℝ) * (2 : ℝ) ^ m := by
    exact_mod_cast woodall_add_one hm1
  have hw_sq : ((woodall m : ℝ) + 1) ^ 2 ≤ (8 : ℝ) ^ m := by
    calc ((woodall m : ℝ) + 1) ^ 2
        = (m : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 := by rw [hw1]; ring
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (8 : ℝ) ^ m := by
          rw [← pow_mul, ← pow_add, show m + m * 2 = 3 * m by omega, pow_mul]
          norm_num
  have h8_lt : (8 : ℝ) ^ m < plasticAlpha ^ (8 * m) := by
    calc (8 : ℝ) ^ m < (plasticAlpha ^ 8) ^ m :=
          pow_lt_pow_left₀ plasticAlpha_eight_gt_eight (by norm_num) (by omega)
      _ = plasticAlpha ^ (8 * m) := (pow_mul plasticAlpha 8 m).symm
  have hpad_ge : plasticAlpha ^ ((n : ℤ) - 2) ≤ (padovan n : ℝ) :=
    padovan_ge_plasticAlpha_zpow n
  have hpad_lt : (padovan n : ℝ) < (woodall m : ℝ) + 1 := by
    have heq : (padovan n : ℝ) = (woodall m : ℝ) := by exact_mod_cast h
    linarith
  have hzpow_lt : plasticAlpha ^ ((n : ℤ) - 2) < (woodall m : ℝ) + 1 :=
    hpad_ge.trans_lt hpad_lt
  have hzpow_sq : plasticAlpha ^ (2 * ((n : ℤ) - 2)) < ((woodall m : ℝ) + 1) ^ 2 := by
    have hsq_lt : (plasticAlpha ^ ((n : ℤ) - 2)) ^ 2 < ((woodall m : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hzpow_lt (zpow_nonneg plasticAlpha_pos.le _) (by decide)
    have hmul : (plasticAlpha ^ ((n : ℤ) - 2)) ^ 2 = plasticAlpha ^ (2 * ((n : ℤ) - 2)) := by
      rw [← zpow_natCast (plasticAlpha ^ ((n : ℤ) - 2)) 2, ← zpow_mul, mul_comm]
      rfl
    rwa [hmul] at hsq_lt
  have hall : plasticAlpha ^ (2 * ((n : ℤ) - 2)) < plasticAlpha ^ (8 * (m : ℤ)) := by
    have hcast : plasticAlpha ^ (8 * m) = plasticAlpha ^ (8 * (m : ℤ)) := by
      rw [← zpow_natCast plasticAlpha (8 * m)]
      push_cast
      rfl
    exact (hzpow_sq.trans_le hw_sq).trans (hcast ▸ h8_lt)
  have hexp_lt : 2 * ((n : ℤ) - 2) < 8 * (m : ℤ) :=
    (zpow_lt_zpow_iff_right₀ one_lt_plasticAlpha).mp hall
  omega

/-! ### Absolute Upper Bound via Linear Forms in Three Logarithms -/

private lemma padovan_woodall_proximity {n m : ℕ} (hm : 4 ≤ m) (hn : 16 ≤ n)
    (h : padovan n = (woodall m : ℤ)) :
    |(2 : ℝ) ^ (-(m : ℤ)) * ((m : ℝ) / plasticC)⁻¹ * plasticAlpha ^ n - 1| <
      0.3 / (2 : ℝ) ^ m := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hc_ne : plasticC ≠ 0 := plasticC_pos.ne'
  have hw_real : (padovan n : ℝ) = (m : ℝ) * (2 : ℝ) ^ m - 1 := by
    have hw := woodall_cast_int hm1
    rw [h]
    exact_mod_cast hw
  let rem : ℂ := padovanC padovanBeta * padovanBeta ^ n +
    padovanC padovanGamma * padovanGamma ^ n
  have hbinet : plasticC * plasticAlpha ^ n - (m : ℝ) * (2 : ℝ) ^ m = -1 - rem.re := by
    have hp := padovan_nat_eq_plasticC_mul_pow_add_re n
    dsimp only [rem]
    linarith
  have hβ_pow : ‖padovanBeta‖ ^ n ≤ (0.87 : ℝ) ^ 16 := by
    calc ‖padovanBeta‖ ^ n ≤ (0.87 : ℝ) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) norm_padovanBeta_lt.le n
      _ ≤ (0.87 : ℝ) ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hγ_pow : ‖padovanGamma‖ ^ n ≤ (0.87 : ℝ) ^ 16 := by
    calc ‖padovanGamma‖ ^ n ≤ (0.87 : ℝ) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) norm_padovanGamma_lt.le n
      _ ≤ (0.87 : ℝ) ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have htermβ : ‖padovanC padovanBeta * padovanBeta ^ n‖ < 0.25 * (0.87 : ℝ) ^ 16 := by
    rw [norm_mul, norm_pow]
    calc ‖padovanC padovanBeta‖ * ‖padovanBeta‖ ^ n
        ≤ ‖padovanC padovanBeta‖ * (0.87 : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_left hβ_pow (norm_nonneg _)
      _ < 0.25 * (0.87 : ℝ) ^ 16 :=
          mul_lt_mul_of_pos_right norm_padovanC_padovanBeta_lt (by positivity)
  have htermγ : ‖padovanC padovanGamma * padovanGamma ^ n‖ < 0.25 * (0.87 : ℝ) ^ 16 := by
    rw [norm_mul, norm_pow]
    calc ‖padovanC padovanGamma‖ * ‖padovanGamma‖ ^ n
        ≤ ‖padovanC padovanGamma‖ * (0.87 : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_left hγ_pow (norm_nonneg _)
      _ < 0.25 * (0.87 : ℝ) ^ 16 :=
          mul_lt_mul_of_pos_right norm_padovanC_padovanGamma_lt (by positivity)
  have hrem_abs : |rem.re| < 0.5 * (0.87 : ℝ) ^ 16 := by
    have hre_le : |rem.re| ≤ ‖rem‖ := Complex.abs_re_le_norm rem
    have hnorm_le : ‖rem‖ ≤ ‖padovanC padovanBeta * padovanBeta ^ n‖ +
        ‖padovanC padovanGamma * padovanGamma ^ n‖ := norm_add_le _ _
    linarith
  have hnum_lt : |-1 - rem.re| < 1 + 0.5 * (0.87 : ℝ) ^ 16 := by
    have habs := abs_lt.mp hrem_abs
    rw [abs_lt]
    constructor <;> linarith
  have hrew :
      (2 : ℝ) ^ (-(m : ℤ)) * ((m : ℝ) / plasticC)⁻¹ * plasticAlpha ^ n - 1 =
        (plasticC * plasticAlpha ^ n - (m : ℝ) * (2 : ℝ) ^ m) / ((m : ℝ) * (2 : ℝ) ^ m) := by
    rw [zpow_neg, zpow_natCast, inv_div]
    field_simp [hm_pos.ne', h2m_pos.ne', hc_ne]
  rw [hrew, hbinet, abs_div, abs_of_pos (mul_pos hm_pos h2m_pos)]
  have hm4 : (4 : ℝ) * (2 : ℝ) ^ m ≤ (m : ℝ) * (2 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h2m_pos.le
  calc |-1 - rem.re| / ((m : ℝ) * (2 : ℝ) ^ m)
      < (1 + 0.5 * (0.87 : ℝ) ^ 16) / ((m : ℝ) * (2 : ℝ) ^ m) :=
        div_lt_div_of_pos_right hnum_lt (mul_pos hm_pos h2m_pos)
    _ ≤ (1 + 0.5 * (0.87 : ℝ) ^ 16) / (4 * (2 : ℝ) ^ m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm4
    _ = ((1 + 0.5 * (0.87 : ℝ) ^ 16) / 4) / (2 : ℝ) ^ m := by ring
    _ < 0.3 / (2 : ℝ) ^ m :=
        div_lt_div_of_pos_right (by norm_num) h2m_pos

private lemma padovan_woodall_log_linearForm_lt {n m : ℕ} (hm : 4 ≤ m) (hn : 16 ≤ n)
    (h : padovan n = (woodall m : ℤ)) :
    Real.log |(m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) -
        (n : ℝ) * Real.log plasticAlpha| < -(m : ℝ) * Real.log 2 := by
  let z : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * ((m : ℝ) / plasticC)⁻¹ * plasticAlpha ^ n
  have hz_prox : |z - 1| < 0.35 / (2 : ℝ) ^ m := by
    have h3 := padovan_woodall_proximity hm hn h
    have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
    exact h3.trans (div_lt_div_of_pos_right (by norm_num) h2m_pos)
  have hlog_z : |Real.log z| < (2 : ℝ) ^ (-(m : ℤ)) :=
    abs_log_lt_two_zpow_neg (by omega) hz_prox
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdiv_pos : 0 < (m : ℝ) / plasticC := div_pos hm_pos plasticC_pos
  have hz_log_eq :
      Real.log z = -((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) -
        (n : ℝ) * Real.log plasticAlpha) := by
    dsimp only [z]
    have h1 : (2 : ℝ) ^ (-(m : ℤ)) ≠ 0 := by positivity
    have h2 : ((m : ℝ) / plasticC)⁻¹ ≠ 0 := inv_ne_zero hdiv_pos.ne'
    have h3 : plasticAlpha ^ n ≠ 0 := pow_ne_zero n plasticAlpha_pos.ne'
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_zpow, Real.log_inv,
      Real.log_pow]
    push_cast
    ring
  rw [hz_log_eq, abs_neg] at hlog_z
  exact log_abs_lt_neg_mul_log_two (padovan_linearForm_ne_zero hm) hlog_z

private lemma padovan_woodall_matveev_lower {n m : ℕ} (hm : 4 ≤ m) (hn_ub : n < 4 * m + 2) :
    -27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log 2 *
        (3 * Real.log (m : ℝ) + Real.log 23) * Real.log plasticAlpha *
        Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1)) <
      Real.log |(m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) -
        (n : ℝ) * Real.log plasticAlpha| := by
  have h2_mem : (2 : ℝ) ∈ plasticField := by simp
  have hm_mem : (m : ℝ) ∈ plasticField := by simp
  let γ : Fin 3 → plasticField :=
    ![⟨2, h2_mem⟩,
      ⟨(m : ℝ) / plasticC, div_mem hm_mem plasticC_mem_plasticField⟩,
      ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩]
  let b : Fin 3 → ℤ := ![(m : ℤ), 1, -(n : ℤ)]
  let A : Fin 3 → ℝ :=
    ![3 * Real.log 2, 3 * Real.log (m : ℝ) + Real.log 23, Real.log plasticAlpha]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : 1 ≤ m := by omega
  have hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ) := by
    intro j
    fin_cases j
    · change 0 < (2 : ℝ); norm_num
    · change 0 < (m : ℝ) / plasticC; exact div_pos hm_pos plasticC_pos
    · change 0 < plasticAlpha; exact plasticAlpha_pos
  have hb0 : b 0 ≠ 0 := by
    change (m : ℤ) ≠ 0
    omega
  have hsum :
      ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) =
        (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) -
          (n : ℝ) * Real.log plasticAlpha := by
    rw [Fin.sum_univ_three]
    change ((m : ℤ) : ℝ) * Real.log 2 + ((1 : ℤ) : ℝ) * Real.log ((m : ℝ) / plasticC) +
        ((-(n : ℤ) : ℤ) : ℝ) * Real.log plasticAlpha =
      (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) - (n : ℝ) * Real.log plasticAlpha
    push_cast
    ring
  have hγ_li : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (γ j : ℝ)) := by
    have hfun : (fun j : Fin 3 ↦ Real.log (γ j : ℝ)) =
        ![Real.log 2, Real.log ((m : ℝ) / plasticC), Real.log plasticAlpha] := by
      ext j
      fin_cases j <;> rfl
    rw [hfun]
    exact linearIndependent_log_padovan hm1
  have hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ plasticField : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j := by
    intro j
    rw [finrank_plasticField]
    push_cast
    fin_cases j
    · change max (3 * NumberField.absLogHeight₁ (2 : ℝ))
          (max |Real.log 2| 0.16) ≤ 3 * Real.log 2
      have hht : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
        simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 2
      rw [hht, abs_of_pos (Real.log_pos one_lt_two)]
      exact max_le le_rfl (max_le (by linarith [Real.log_pos one_lt_two])
        (by linarith [Real.log_two_gt_d9]))
    · change max (3 * NumberField.absLogHeight₁ ((m : ℝ) / plasticC))
          (max |Real.log ((m : ℝ) / plasticC)| 0.16) ≤ 3 * Real.log (m : ℝ) + Real.log 23
      have hht := absLogHeight₁_natCast_div_plasticC_le m
      have habs := abs_log_natCast_div_plasticC_le hm1
      have hm4_real : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hlogm_gt : (0.16 : ℝ) ≤ 3 * Real.log (m : ℝ) + Real.log 23 := by
        have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hlog23_nn : 0 ≤ Real.log 23 := Real.log_nonneg (by norm_num)
        linarith [Real.log_two_gt_d9]
      exact max_le (by linarith) (max_le habs hlogm_gt)
    · change max (3 * NumberField.absLogHeight₁ plasticAlpha)
          (max |Real.log plasticAlpha| 0.16) ≤ Real.log plasticAlpha
      rw [absLogHeight₁_plasticAlpha, abs_of_pos (Real.log_pos one_lt_plasticAlpha)]
      exact max_le (by linarith) (max_le le_rfl (by linarith [log_plasticAlpha_gt]))
  have hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ (m : ℝ) := by
    intro j
    have hA0_pos : 0 < 3 * Real.log 2 := by positivity
    fin_cases j
    · change |((m : ℤ) : ℝ)| * (3 * Real.log 2) / (3 * Real.log 2) ≤ (m : ℝ)
      rw [Int.cast_natCast, abs_of_pos hm_pos, mul_div_cancel_right₀ _ hA0_pos.ne']
    · change |((1 : ℤ) : ℝ)| * (3 * Real.log (m : ℝ) + Real.log 23) / (3 * Real.log 2) ≤ (m : ℝ)
      rw [Int.cast_one, abs_one, one_mul]
      exact three_mul_log_add_log_23_div_le hm
    · change |((-(n : ℤ) : ℤ) : ℝ)| * Real.log plasticAlpha / (3 * Real.log 2) ≤ (m : ℝ)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_log_plasticAlpha_div_three_log_two_le hm1 hn_ub
  have hmat :=
    PaperLib.Real.matveev_three_logs plasticField γ b A (m : ℝ) hγ_pos hγ_li hb0 hA hB
  rw [finrank_plasticField, hsum, PaperLib.Complex.matveevThreeLowerBoundRHS_def] at hmat
  have hrhs_eq :
      -PaperLib.Complex.matveevThreeKappa 3 1 * ((3 : ℕ) : ℝ) ^ 2 * A 0 * A 1 * A 2 *
          Real.log (1.5 * Real.exp 1 * ((3 : ℕ) : ℝ) * (m : ℝ) *
            Real.log (Real.exp 1 * ((3 : ℕ) : ℝ))) =
        -27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log 2 *
          (3 * Real.log (m : ℝ) + Real.log 23) * Real.log plasticAlpha *
          Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1)) := by
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    push_cast
    rw [show 1.5 * Real.exp 1 * 3 * (m : ℝ) * Real.log (Real.exp 1 * 3) =
      4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1) by
        rw [show Real.exp 1 * (3 : ℝ) = 3 * Real.exp 1 by ring]; ring]
    ring
  linarith

/-- Any solution to $P_n = W_m$ with $m \ge 4$ and $n \ge 16$ satisfies
$m < 5.6 \times 10^{14}$. -/
theorem padovan_eq_woodall_m_lt {n m : ℕ} (hm : 4 ≤ m) (hn : 16 ≤ n)
    (h : padovan n = (woodall m : ℤ)) : (m : ℝ) < 5.6 * (10 : ℝ) ^ 14 := by
  have hn_ub : n < 4 * m + 2 := padovan_eq_woodall_lt_four_mul_add_two hm h
  have hE5 := padovan_woodall_log_linearForm_lt hm hn h
  have hE3 := padovan_woodall_matveev_lower hm hn_ub
  have hmul :
      (m : ℝ) * Real.log 2 <
        (27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha *
          (3 * Real.log (m : ℝ) + Real.log 23) *
          Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1))) *
          Real.log 2 := by
    linarith
  have hE2 :
      (m : ℝ) <
        27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha *
          (3 * Real.log (m : ℝ) + Real.log 23) *
          Real.log (4.5 * Real.exp 1 * (m : ℝ) * Real.log (3 * Real.exp 1)) :=
    lt_of_mul_lt_mul_right hmul (Real.log_pos one_lt_two).le
  by_contra! hge
  exact lt_irrefl _ (hE2.trans (matveev_bound_padovan_lt_self hge))

/-! ### 2-Adic Valuation Bound Reduction and Search-Box Elimination -/

/-- For any solution to $P_n = W_m$ with $m \ge 1$, the 2-adic valuation satisfies
$m \le \nu_2(P_n + 1)$. -/
theorem padovan_eq_woodall_le_padicValNat {n m : ℕ} (hm : 1 ≤ m)
    (h : padovan n = (woodall m : ℤ)) :
    m ≤ padicValNat 2 (padovan n + 1).natAbs := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq_int : padovan n + 1 = ((m * 2 ^ m : ℕ) : ℤ) := by
    rw [h, ← Nat.cast_one, ← Nat.cast_add, woodall_add_one hm]
  have hnatAbs : (padovan n + 1).natAbs = m * 2 ^ m := by
    rw [heq_int, Int.natAbs_natCast]
  have hmul : padicValNat 2 (m * 2 ^ m) = padicValNat 2 m + padicValNat 2 (2 ^ m) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
    exact Nat.multiplicity_mul (by omega) (by positivity)
  have hpow : padicValNat 2 (2 ^ m) = m := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd dvd_rfl
      (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [hnatAbs, hmul, hpow]
  omega

/-- In all non-exceptional residue classes $n \not\equiv 50 \pmod{112}$,
$\nu_2(P_n + 1) \le \max\{5, \nu_2(n + 9) + 1, \nu_2(n + 6) + 4\} \le
\frac{\log(n + 6)}{\log 2} + 4$. -/
theorem padicValNat_padovan_add_one_le_log {n : ℕ} (hn : n % 112 ≠ 50) :
    (padicValNat 2 (padovan n + 1).natAbs : ℝ) ≤
      Real.log ((n : ℝ) + 6) / Real.log 2 + 4 := by
  have hmax_nat :
      padicValNat 2 (padovan n + 1).natAbs ≤
        max 5 (max (padicValNat 2 (n + 9) + 1) (padicValNat 2 (n + 6) + 4)) := by
    rw [padicValNat_padovan_add_one hn]
    split_ifs <;> omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 : (5 : ℝ) ≤ Real.log ((n : ℝ) + 6) / Real.log 2 + 4 := by
    have h1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 6) / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hn9 : (padicValNat 2 (n + 9) : ℝ) + 1 ≤ Real.log ((n : ℝ) + 6) / Real.log 2 + 4 := by
    have hv := TauCeti.padicValNat_le_log_div_log_two 2 (n + 9)
    rw [Nat.cast_add, Nat.cast_ofNat] at hv
    have hlog_cmp :
        Real.log ((n : ℝ) + 9) ≤ Real.log ((n : ℝ) + 6) + 3 * Real.log 2 := by
      have hmul : (n : ℝ) + 9 ≤ ((n : ℝ) + 6) * 8 := by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle := Real.log_le_log (by positivity) hmul
      have h8 : Real.log (((n : ℝ) + 6) * 8) = Real.log ((n : ℝ) + 6) + 3 * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by norm_num),
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        push_cast
        ring
      linarith
    have hdiv :
        Real.log ((n : ℝ) + 9) / Real.log 2 ≤ Real.log ((n : ℝ) + 6) / Real.log 2 + 3 := by
      rw [div_le_iff₀ hlog2_pos]
      have hrhs : (Real.log ((n : ℝ) + 6) / Real.log 2 + 3) * Real.log 2 =
          Real.log ((n : ℝ) + 6) + 3 * Real.log 2 := by
        field_simp [hlog2_pos.ne']
      linarith
    linarith
  have hn6 : (padicValNat 2 (n + 6) : ℝ) + 4 ≤ Real.log ((n : ℝ) + 6) / Real.log 2 + 4 := by
    have hv := TauCeti.padicValNat_le_log_div_log_two 2 (n + 6)
    rw [Nat.cast_add, Nat.cast_ofNat] at hv
    linarith
  have hcast_le :
      (padicValNat 2 (padovan n + 1).natAbs : ℝ) ≤
        max (5 : ℝ) (max ((padicValNat 2 (n + 9) : ℝ) + 1)
          ((padicValNat 2 (n + 6) : ℝ) + 4)) := by
    exact_mod_cast hmax_nat
  exact hcast_le.trans (max_le h5 (max_le hn9 hn6))

private lemma four_mul_add_eight_le_two_pow_sub_four {m : ℕ} (hm : 10 ≤ m) :
    4 * m + 8 ≤ 2 ^ (m - 4) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 10 := ⟨m - 10, by omega⟩
  clear hm
  rw [show d + 10 - 4 = d + 6 by omega]
  induction d with
  | zero => decide
  | succ k ih =>
    have h64 : 4 ≤ 2 ^ (k + 6) := by
      calc 4 ≤ 2 ^ 6 := by decide
        _ ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 4 * (k + 1 + 10) + 8 = (4 * (k + 10) + 8) + 4 := by ring
      _ ≤ 2 ^ (k + 6) + 2 ^ (k + 6) := Nat.add_le_add ih h64
      _ = 2 ^ (k + 1 + 6) := by ring

/-- Any solution to $P_n = W_m$ with $m \ge 4$ and $n \not\equiv 50 \pmod{112}$ satisfies
$m \le 9$. -/
theorem padovan_eq_woodall_m_le_nine_of_ne_50 {n m : ℕ} (hm : 4 ≤ m) (hmod : n % 112 ≠ 50)
    (h : padovan n = (woodall m : ℤ)) : m ≤ 9 := by
  have hm_nu : (m : ℝ) ≤ (padicValNat 2 (padovan n + 1).natAbs : ℝ) := by
    exact_mod_cast padovan_eq_woodall_le_padicValNat (by omega) h
  have hnu_log := padicValNat_padovan_add_one_le_log hmod
  have hn_ub : n < 4 * m + 2 := padovan_eq_woodall_lt_four_mul_add_two hm h
  have hn6_lt : (n : ℝ) + 6 < 4 * (m : ℝ) + 8 := by
    exact_mod_cast (by omega : n + 6 < 4 * m + 8)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt :
      (m : ℝ) < Real.log (4 * (m : ℝ) + 8) / Real.log 2 + 4 := by
    have hlog_lt : Real.log ((n : ℝ) + 6) < Real.log (4 * (m : ℝ) + 8) :=
      Real.log_lt_log (by positivity) hn6_lt
    have hdiv_lt :
        Real.log ((n : ℝ) + 6) / Real.log 2 < Real.log (4 * (m : ℝ) + 8) / Real.log 2 :=
      div_lt_div_of_pos_right hlog_lt hlog2_pos
    linarith
  by_contra! hm10
  have hpow_nat : 4 * m + 8 ≤ 2 ^ (m - 4) := four_mul_add_eight_le_two_pow_sub_four hm10
  have hpow_real : 4 * (m : ℝ) + 8 ≤ (2 : ℝ) ^ (m - 4) := by exact_mod_cast hpow_nat
  have hlog_le : Real.log (4 * (m : ℝ) + 8) ≤ ((m : ℝ) - 4) * Real.log 2 := by
    have hl := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Nat.cast_sub (by omega : 4 ≤ m)] at hl
    simpa using hl
  have hdiv_le : Real.log (4 * (m : ℝ) + 8) / Real.log 2 ≤ (m : ℝ) - 4 :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  linarith

/-- Any solution to $P_n = W_m$ with $m \ge 4$ satisfies $m \le 56$. -/
theorem padovan_eq_woodall_m_le_56 {n m : ℕ} (hm : 4 ≤ m)
    (h : padovan n = (woodall m : ℤ)) : m ≤ 56 := by
  by_cases hmod : n % 112 = 50
  · have hn16 : 16 ≤ n := padovan_eq_woodall_ge_sixteen hm h
    have hm_lt : (m : ℝ) < 5.6 * (10 : ℝ) ^ 14 := padovan_eq_woodall_m_lt hm hn16 h
    have hn_ub : n < 4 * m + 2 := padovan_eq_woodall_lt_four_mul_add_two hm h
    have hn_real : (n : ℝ) < 4 * (m : ℝ) + 2 := by exact_mod_cast hn_ub
    have hn_lt : (n : ℝ) < 2.3 * (10 : ℝ) ^ 15 := by linarith
    exact (padovan_eq_woodall_le_padicValNat (by omega) h).trans
      (padicValNat_padovan_add_one_le_of_mod_50 hmod hn_lt)
  · exact (padovan_eq_woodall_m_le_nine_of_ne_50 hm hmod h).trans (by decide)

private lemma padovan_eq_woodall_n_le_153 {n m : ℕ} (hm : 4 ≤ m)
    (h : padovan n = (woodall m : ℤ)) : n ≤ 153 := by
  have hm56 : m ≤ 56 := padovan_eq_woodall_m_le_56 hm h
  have hw_le : woodall m ≤ woodall 56 :=
    woodall_strictMonoOn.monotoneOn (by omega : 1 ≤ m) (by decide : (1 : ℕ) ≤ 56) hm56
  have hw56_lt : (woodall 56 : ℤ) < padovan (154 : ℕ) := by decide
  by_contra! hn154
  have hp154_le : padovan (154 : ℕ) ≤ padovan n := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn154) with rfl | hgt
    · exact le_rfl
    · exact (padovan_strictMono_from_four (by decide : 4 ≤ 154) hgt).le
  omega

private lemma two_pow_padicValNat_dvd (k : ℕ) : 2 ^ padicValNat 2 k ∣ k :=
  ⟨k.divMaxPow 2, by
    rw [mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat 2 k).symm⟩

private lemma padicValNat_lt_of_lt_two_pow {k e : ℕ} (hk0 : 0 < k) (hlt : k < 2 ^ e) :
    padicValNat 2 k < e := by
  by_contra! hge
  have hdvd : 2 ^ e ∣ k := (Nat.pow_dvd_pow 2 hge).trans (two_pow_padicValNat_dvd k)
  have hle : 2 ^ e ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private lemma padicValNat_padovan_add_one_le_nine {n : ℕ} (hn16 : 16 ≤ n) (hn153 : n ≤ 153) :
    padicValNat 2 (padovan n + 1).natAbs ≤ 9 := by
  by_cases h50 : n % 112 = 50
  · have hn_eq : n = 50 := by omega
    rw [hn_eq, Nat.cast_ofNat, padicValNat_padovan_fifty_add_one]
  · rw [padicValNat_padovan_add_one h50]
    split_ifs with hc1 hc2 hc3 hc4 hc5
    · omega
    · have hv : padicValNat 2 (n + 9) < 8 :=
        padicValNat_lt_of_lt_two_pow (by omega) (by omega)
      omega
    · omega
    · omega
    · omega
    · have hn106 : n = 106 := by omega
      rw [hn106]
      have hv : padicValNat 2 (106 + 6) < 5 := by
        by_contra! h5
        have hdvd : 2 ^ 5 ∣ 106 + 6 :=
          (Nat.pow_dvd_pow 2 h5).trans (two_pow_padicValNat_dvd (106 + 6))
        revert hdvd
        decide
      omega

private lemma not_dvd_1024_of_padicValNat_le_nine {k : ℕ} (hk0 : k ≠ 0)
    (hle : padicValNat 2 k ≤ 9) : ¬ 1024 ∣ k := by
  rintro ⟨q, hq⟩
  set v := padicValNat 2 k
  have h1024 : (1024 : ℕ) = 2 ^ v * (2 * 2 ^ (9 - v)) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_succ', ← pow_add,
      show v + (9 - v + 1) = 10 by omega]
  have hmul : 2 ^ v * k.divMaxPow 2 = 2 ^ v * (2 * (2 ^ (9 - v) * q)) := by
    calc 2 ^ v * k.divMaxPow 2 = k.divMaxPow 2 * 2 ^ v := mul_comm _ _
      _ = k := Nat.divMaxPow_mul_pow_padicValNat 2 k
      _ = 1024 * q := hq
      _ = 2 ^ v * (2 * (2 ^ (9 - v) * q)) := by rw [h1024]; ring
  have heq : k.divMaxPow 2 = 2 * (2 ^ (9 - v) * q) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  exact Nat.not_dvd_divMaxPow (p := 2) (by decide) hk0 ⟨2 ^ (9 - v) * q, heq⟩

private lemma woodall_add_one_mod_1024_eq_zero :
    ∀ m ∈ Finset.Icc (10 : ℕ) 56, (woodall m + 1) % 1024 = 0 := by
  decide

private lemma padovan_ne_between_consecutive {n k : ℕ} {w : ℤ} (hk : 4 ≤ k)
    (hlo : padovan k < w) (hhi : w < padovan (k + 1 : ℕ)) : padovan n ≠ w := by
  intro heq
  rcases le_or_gt n k with hnk | hnk
  · rcases lt_or_eq_of_le hnk with hlt | rfl
    · rcases le_or_gt 4 n with hn4 | hn4
      · have := padovan_strictMono_from_four hn4 hlt
        omega
      · have hle2 : padovan n ≤ 2 := by interval_cases n <;> decide
        have hge2 : 2 ≤ padovan k := by
          rcases eq_or_lt_of_le hk with rfl | hgt
          · decide
          · have h4 : padovan (4 : ℕ) = 2 := by decide
            have := padovan_strictMono_from_four (by decide : 4 ≤ 4) hgt
            omega
        omega
    · omega
  · have hk1 : k + 1 ≤ n := by omega
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · omega
    · have := padovan_strictMono_from_four (by omega : 4 ≤ k + 1) hgt
      omega

/-- Finite search-box elimination: there are no solutions to $P_n = W_m$ with
$4 \le m \le 56$ and $16 \le n \le 153$. -/
theorem padovan_ne_woodall_on_search_box {m n : ℕ} (hm4 : 4 ≤ m) (hm56 : m ≤ 56)
    (hn16 : 16 ≤ n) (hn153 : n ≤ 153) : padovan n ≠ (woodall m : ℤ) := by
  intro h
  rcases le_or_gt m 9 with hm9 | hm10
  · interval_cases m
    · exact padovan_ne_between_consecutive (k := 15) (by decide) (by decide) (by decide) h
    · exact padovan_ne_between_consecutive (k := 19) (by decide) (by decide) (by decide) h
    · exact padovan_ne_between_consecutive (k := 22) (by decide) (by decide) (by decide) h
    · exact padovan_ne_between_consecutive (k := 25) (by decide) (by decide) (by decide) h
    · exact padovan_ne_between_consecutive (k := 28) (by decide) (by decide) (by decide) h
    · exact padovan_ne_between_consecutive (k := 31) (by decide) (by decide) (by decide) h
  · have hnu9 := padicValNat_padovan_add_one_le_nine hn16 hn153
    have hp_pos := two_le_padovan_add_one n
    have hp_ne : (padovan n + 1).natAbs ≠ 0 := by omega
    have hw_mod := woodall_add_one_mod_1024_eq_zero m (Finset.mem_Icc.mpr ⟨hm10, hm56⟩)
    have hnatAbs : (padovan n + 1).natAbs = woodall m + 1 := by
      have heq : padovan n + 1 = ((woodall m + 1 : ℕ) : ℤ) := by
        rw [h, Nat.cast_add, Nat.cast_one]
      rw [heq, Int.natAbs_natCast]
    have hdvd : 1024 ∣ (padovan n + 1).natAbs := by
      rw [hnatAbs]
      exact Nat.dvd_of_mod_eq_zero hw_mod
    exact not_dvd_1024_of_padicValNat_le_nine hp_ne hnu9 hdvd

private lemma padovan_ne_woodall_of_four_le {m n : ℕ} (hm : 4 ≤ m) :
    padovan n ≠ (woodall m : ℤ) := by
  intro h
  exact padovan_ne_woodall_on_search_box hm (padovan_eq_woodall_m_le_56 hm h)
    (padovan_eq_woodall_ge_sixteen hm h) (padovan_eq_woodall_n_le_153 hm h) h

/-! ### Main Results: Woodall Numbers and Woodall Primes in the Padovan Sequence -/

/-- Complete solution set of the Diophantine equation $P_n = W_m$ for $n \ge 0$ and $m \ge 1$:
either $m = 1$ and $n \in \{0, 1, 2\}$ ($P_n = W_1 = 1$), or $m = 2$ and $n = 8$
($P_8 = W_2 = 7$). -/
theorem padovan_eq_woodall_iff (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    padovan n = (woodall m : ℤ) ↔
      (m = 1 ∧ (n = 0 ∨ n = 1 ∨ n = 2)) ∨ (m = 2 ∧ n = 8) := by
  constructor
  · intro h
    rcases le_or_gt 4 m with hm4 | hm3
    · exact (padovan_ne_woodall_of_four_le hm4 h).elim
    · have hw_le : (woodall m : ℤ) ≤ 23 := by
        interval_cases m <;> decide
      have hn12 : n ≤ 12 := by
        by_contra! hn13
        have hp13 : (28 : ℤ) = padovan (13 : ℕ) := by decide
        have hp_ge : padovan (13 : ℕ) ≤ padovan n := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn13) with rfl | hgt
          · exact le_rfl
          · exact (padovan_strictMono_from_four (by decide : 4 ≤ 13) hgt).le
        omega
      revert h
      interval_cases m <;> interval_cases n <;> decide
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- A nonnegative-indexed Padovan number $P_n$ is a Woodall number if and only if $P_n = 1$ or
$P_n = 7$. -/
theorem isWoodallInt_padovan_iff (n : ℕ) :
    IsWoodallInt (padovan n) ↔ padovan n = 1 ∨ padovan n = 7 := by
  rw [isWoodallInt_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    rcases (padovan_eq_woodall_iff n hm).mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · left; rw [h]; decide
    · right; rw [h]; decide
  · rintro (h | h)
    · exact ⟨1, le_rfl, by rw [h]; decide⟩
    · exact ⟨2, by decide, by rw [h]; decide⟩

/-- A natural number $k$ is both a Padovan number ($k = P_n$ for some $n \in \mathbb{N}$) and a
Woodall number if and only if $k = 1$ or $k = 7$. -/
theorem woodall_in_padovan_iff (k : ℕ) :
    ((∃ n : ℕ, padovan n = (k : ℤ)) ∧ IsWoodall k) ↔ k = 1 ∨ k = 7 := by
  rw [isWoodall_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, m, hm, rfl⟩
    rcases (padovan_eq_woodall_iff n hm).mp hn with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · left; decide
    · right; decide
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by decide⟩, 1, le_rfl, by decide⟩
    · exact ⟨⟨8, by decide⟩, 2, by decide, by decide⟩

/-- The set of all Woodall numbers in the Padovan sequence $\{P_n\}_{n \ge 0}$ is $\{1, 7\}$. -/
theorem woodall_in_padovan_set :
    {k : ℕ | (∃ n : ℕ, padovan n = (k : ℤ)) ∧ IsWoodall k} = {1, 7} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact woodall_in_padovan_iff k

/-- A natural number $p$ is a Woodall prime in the Padovan sequence $\{P_n\}_{n \ge 0}$ if and
only if $p = 7$. -/
theorem woodall_prime_in_padovan_iff (p : ℕ) :
    ((∃ n : ℕ, padovan n = (p : ℤ)) ∧ IsWoodall p ∧ p.Prime) ↔ p = 7 := by
  constructor
  · rintro ⟨hpad, hw, hp⟩
    rcases (woodall_in_padovan_iff p).mp ⟨hpad, hw⟩ with rfl | rfl
    · exact absurd hp (by decide)
    · rfl
  · rintro rfl
    exact ⟨⟨8, by decide⟩, isWoodall_iff _ |>.mpr ⟨2, by decide, by decide⟩, by decide⟩

/-- The set of all Woodall primes in the Padovan sequence $\{P_n\}_{n \ge 0}$ is $\{7\}$. -/
theorem woodall_primes_in_padovan_set :
    {p : ℕ | (∃ n : ℕ, padovan n = (p : ℤ)) ∧ IsWoodall p ∧ p.Prime} = {7} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact woodall_prime_in_padovan_iff p

end Papers.arxiv_2605_23084
