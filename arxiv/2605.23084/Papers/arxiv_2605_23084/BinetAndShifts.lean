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

public import Papers.arxiv_2605_23084.PlasticField
public import Papers.arxiv_2605_23084.Sequences

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binet Formulas, Growth Estimates, Addition Laws, and Index Shifts (`arXiv:2605.23084v1`)

Bilateral Binet formulas, lower growth bounds, addition identities, Perrin doubling recurrences,
and bilateral index-shifting identities for Herbert Batte, Eric F. Bravo, and Florian Luca,
*Cullen and Woodall numbers in Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_23084.perrin_binet`,
  `Papers.arxiv_2605_23084.perrin_eq_plasticAlpha_zpow_add_re`,
  `Papers.arxiv_2605_23084.perrin_nat_eq_plasticAlpha_pow_add_re`.
- `Papers.arxiv_2605_23084.padovan_binet`,
  `Papers.arxiv_2605_23084.padovan_eq_plasticC_mul_zpow_add_re`,
  `Papers.arxiv_2605_23084.padovan_nat_eq_plasticC_mul_pow_add_re`.
- `Papers.arxiv_2605_23084.padovan_ge_plasticAlpha_zpow`,
  `Papers.arxiv_2605_23084.plasticAlpha_eight_gt_eight`,
  `Papers.arxiv_2605_23084.perrin_sub_one_gt_plasticAlpha_pow`.
- `Papers.arxiv_2605_23084.padovan_add_int`, `Papers.arxiv_2605_23084.perrin_add_int`,
  `Papers.arxiv_2605_23084.padovan_add_eq`, `Papers.arxiv_2605_23084.perrin_add_eq`.
- `Papers.arxiv_2605_23084.perrin_doubling_init`,
  `Papers.arxiv_2605_23084.perrin_mul_two_sq`,
  `Papers.arxiv_2605_23084.perrin_doubling_pos`,
  `Papers.arxiv_2605_23084.perrin_doubling_neg`.
- `Papers.arxiv_2605_23084.recurrence_shift_sub_gen`,
  `Papers.arxiv_2605_23084.recurrence_shift_add_gen`,
  `Papers.arxiv_2605_23084.recurrence_shift_sub`,
  `Papers.arxiv_2605_23084.recurrence_shift_add`.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.1, Lemmas 2.1–2.5 and 2.10–2.11): bilateral
  Binet formulas for $R_n$ and $P_n$, exponential growth bounds $P_n \ge \alpha^{n-2}$ and
  $R_n - 1 > \alpha^{n-1}$, Sokhuma addition formulas, doubling recurrences for $R_{\pm 7 \cdot
  2^k}$, and bilateral index-shifting identities for sequences satisfying $U_{n+3} = U_{n+1} +
  U_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Bilateral Complex Recurrence Uniqueness and Binet Formulas -/

private lemma plasticAlpha_complex_ne_zero : (plasticAlpha : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr plasticAlpha_pos.ne'

private lemma plasticAlpha_complex_cube :
    (plasticAlpha : ℂ) ^ 3 = (plasticAlpha : ℂ) + 1 := by
  exact_mod_cast plasticAlpha_cube

private lemma root_zpow_add_three {x : ℂ} (hx0 : x ≠ 0) (hx3 : x ^ 3 = x + 1) (n : ℤ) :
    x ^ (n + 3) = x ^ (n + 1) + x ^ n := by
  have h3 : x ^ (3 : ℤ) = x + 1 := by simpa using hx3
  have h1 : x ^ (n + 1) = x ^ n * x := by
    rw [zpow_add₀ hx0, zpow_one]
  rw [zpow_add₀ hx0, h3, h1]
  ring

private lemma binet_add_three (a b c : ℂ) (n : ℤ) :
    a * (plasticAlpha : ℂ) ^ (n + 3) + b * padovanBeta ^ (n + 3) +
        c * padovanGamma ^ (n + 3) =
      (a * (plasticAlpha : ℂ) ^ (n + 1) + b * padovanBeta ^ (n + 1) +
          c * padovanGamma ^ (n + 1)) +
        (a * (plasticAlpha : ℂ) ^ n + b * padovanBeta ^ n + c * padovanGamma ^ n) := by
  rw [root_zpow_add_three plasticAlpha_complex_ne_zero plasticAlpha_complex_cube,
    root_zpow_add_three padovanBeta_ne_zero padovanBeta_cube,
    root_zpow_add_three padovanGamma_ne_zero padovanGamma_cube]
  ring

private lemma eq_complex_of_recurrence {U : ℤ → ℤ} {F : ℤ → ℂ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n)
    (hF : ∀ n : ℤ, F (n + 3) = F (n + 1) + F n)
    (h0 : (U 0 : ℂ) = F 0) (h1 : (U 1 : ℂ) = F 1) (h2 : (U 2 : ℂ) = F 2) (n : ℤ) :
    (U n : ℂ) = F n := by
  let D : ℤ → ℂ := fun m ↦ (U m : ℂ) - F m
  have hD_step : ∀ m : ℤ, D (m + 3) = D (m + 1) + D m := by
    intro m
    dsimp only [D]
    rw [hU m, Int.cast_add, hF m]
    ring
  have hD0 : D 0 = 0 := sub_eq_zero.mpr h0
  have hD1 : D 1 = 0 := sub_eq_zero.mpr h1
  have hD2 : D 2 = 0 := sub_eq_zero.mpr h2
  have hpos : ∀ k : ℕ, D k = 0 ∧ D ((k : ℤ) + 1) = 0 ∧ D ((k : ℤ) + 2) = 0 := by
    intro k
    induction k with
    | zero => simpa using ⟨hD0, hD1, hD2⟩
    | succ m ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa using ih1
      · rw [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by push_cast; ring]
        exact ih2
      · rw [show ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 by push_cast; ring,
          hD_step, ih1, ih0, add_zero]
  have hneg : ∀ k : ℕ, D (-(k : ℤ)) = 0 ∧ D (-(k : ℤ) + 1) = 0 ∧ D (-(k : ℤ) + 2) = 0 := by
    intro k
    induction k with
    | zero => simpa using ⟨hD0, hD1, hD2⟩
    | succ m ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      have hm := hD_step (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 3 = -(m : ℤ) + 2 by ring,
        show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hm
      have hprev : D (-(m : ℤ) - 1) = 0 := by linear_combination -hm + ih2 - ih0
      refine ⟨?_, ?_, ?_⟩
      · rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by push_cast; ring]
        exact hprev
      · rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring]
        exact ih0
      · rw [show -((m + 1 : ℕ) : ℤ) + 2 = -(m : ℤ) + 1 by push_cast; ring]
        exact ih1
  suffices hDn : D n = 0 from sub_eq_zero.mp hDn
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact (hpos n).1
  · lift (-n) to ℕ using (by omega) with k hk
    have hnk : n = -(k : ℤ) := by omega
    rw [hnk]
    exact (hneg k).1

/-- Bilateral Binet formula $R_n = \alpha^n + \beta^n + \gamma^n$ for the Perrin sequence. -/
theorem perrin_binet (n : ℤ) :
    (perrin n : ℂ) = (plasticAlpha : ℂ) ^ n + padovanBeta ^ n + padovanGamma ^ n := by
  have hrec : ∀ m : ℤ,
      (plasticAlpha : ℂ) ^ (m + 3) + padovanBeta ^ (m + 3) + padovanGamma ^ (m + 3) =
        ((plasticAlpha : ℂ) ^ (m + 1) + padovanBeta ^ (m + 1) + padovanGamma ^ (m + 1)) +
          ((plasticAlpha : ℂ) ^ m + padovanBeta ^ m + padovanGamma ^ m) := by
    intro m
    simpa using binet_add_three 1 1 1 m
  refine eq_complex_of_recurrence
    (F := fun m ↦ (plasticAlpha : ℂ) ^ m + padovanBeta ^ m + padovanGamma ^ m)
    perrin_add_three hrec ?_ ?_ ?_ n
  · norm_num
  · simpa using vieta_sum.symm
  · simp only [perrin_two, Int.cast_ofNat, zpow_two]
    linear_combination
      -((plasticAlpha : ℂ) + padovanBeta + padovanGamma) * vieta_sum + 2 * vieta_sum_prod

/-- Real decomposition $R_n = \alpha^n + \mathrm{Re}(\beta^n + \gamma^n)$ for
$n \in \mathbb{Z}$. -/
theorem perrin_eq_plasticAlpha_zpow_add_re (n : ℤ) :
    (perrin n : ℝ) = plasticAlpha ^ n + (padovanBeta ^ n + padovanGamma ^ n).re := by
  have h := congrArg Complex.re (perrin_binet n)
  have hα : ((plasticAlpha : ℂ) ^ n).re = plasticAlpha ^ n := by
    rw [← Complex.ofReal_zpow, Complex.ofReal_re]
  rw [Complex.intCast_re, add_assoc, Complex.add_re, hα] at h
  exact h

/-- Real decomposition $R_n = \alpha^n + \mathrm{Re}(\beta^n + \gamma^n)$ for
$n \in \mathbb{N}$. -/
theorem perrin_nat_eq_plasticAlpha_pow_add_re (n : ℕ) :
    (perrin n : ℝ) = plasticAlpha ^ n + (padovanBeta ^ n + padovanGamma ^ n).re := by
  simpa using perrin_eq_plasticAlpha_zpow_add_re n

private lemma three_mul_sq_sub_one_eq_mul {x y z : ℂ}
    (hs : x + y + z = 0) (hsp : x * y + y * z + z * x = -1) :
    3 * x ^ 2 - 1 = (x - y) * (x - z) := by
  linear_combination 2 * x * hs - hsp

private lemma lagrange_quad_sum {x y z : ℂ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (c2 c1 c0 : ℂ) :
    (c2 * x ^ 2 + c1 * x + c0) / ((x - y) * (x - z)) +
        (c2 * y ^ 2 + c1 * y + c0) / ((y - x) * (y - z)) +
        (c2 * z ^ 2 + c1 * z + c0) / ((z - x) * (z - y)) = c2 := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hyz' : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hzy' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hzx' : z - x ≠ 0 := sub_ne_zero.mpr hzx
  have hxz' : x - z ≠ 0 := sub_ne_zero.mpr hzx.symm
  field_simp [hxy', hyx', hyz', hzy', hzx', hxz']
  ring

/-- Bilateral Binet formula $P_n = c_\alpha \alpha^n + c_\beta \beta^n + c_\gamma \gamma^n$
for the Padovan sequence. -/
theorem padovan_binet (n : ℤ) :
    (padovan n : ℂ) =
      padovanC plasticAlpha * (plasticAlpha : ℂ) ^ n +
        padovanC padovanBeta * padovanBeta ^ n +
        padovanC padovanGamma * padovanGamma ^ n := by
  have hdα : 3 * (plasticAlpha : ℂ) ^ 2 - 1 =
      ((plasticAlpha : ℂ) - padovanBeta) * ((plasticAlpha : ℂ) - padovanGamma) :=
    three_mul_sq_sub_one_eq_mul vieta_sum vieta_sum_prod
  have hdβ : 3 * padovanBeta ^ 2 - 1 =
      (padovanBeta - (plasticAlpha : ℂ)) * (padovanBeta - padovanGamma) :=
    three_mul_sq_sub_one_eq_mul (by linear_combination vieta_sum)
      (by linear_combination vieta_sum_prod)
  have hdγ : 3 * padovanGamma ^ 2 - 1 =
      (padovanGamma - (plasticAlpha : ℂ)) * (padovanGamma - padovanBeta) :=
    three_mul_sq_sub_one_eq_mul (by linear_combination vieta_sum)
      (by linear_combination vieta_sum_prod)
  have hcα : padovanC plasticAlpha =
      ((plasticAlpha : ℂ) ^ 2 + plasticAlpha) /
        (((plasticAlpha : ℂ) - padovanBeta) * ((plasticAlpha : ℂ) - padovanGamma)) := by
    rw [padovanC_def, hdα]
  have hcβ : padovanC padovanBeta =
      (padovanBeta ^ 2 + padovanBeta) /
        ((padovanBeta - (plasticAlpha : ℂ)) * (padovanBeta - padovanGamma)) := by
    rw [padovanC_def, hdβ]
  have hcγ : padovanC padovanGamma =
      (padovanGamma ^ 2 + padovanGamma) /
        ((padovanGamma - (plasticAlpha : ℂ)) * (padovanGamma - padovanBeta)) := by
    rw [padovanC_def, hdγ]
  refine eq_complex_of_recurrence
    (F := fun m ↦ padovanC plasticAlpha * (plasticAlpha : ℂ) ^ m +
      padovanC padovanBeta * padovanBeta ^ m + padovanC padovanGamma * padovanGamma ^ m)
    padovan_add_three
    (binet_add_three (padovanC plasticAlpha) (padovanC padovanBeta) (padovanC padovanGamma))
    ?_ ?_ ?_ n
  · simp only [padovan_zero, Int.cast_one, zpow_zero, mul_one, hcα, hcβ, hcγ]
    simpa using (lagrange_quad_sum plasticAlpha_ne_padovanBeta padovanBeta_ne_padovanGamma
      plasticAlpha_ne_padovanGamma.symm 1 1 0).symm
  · simp only [padovan_one, Int.cast_one, zpow_one, hcα, hcβ, hcγ, div_mul_eq_mul_div]
    have hpα : ((plasticAlpha : ℂ) ^ 2 + plasticAlpha) * plasticAlpha =
        1 * (plasticAlpha : ℂ) ^ 2 + 1 * plasticAlpha + 1 := by
      linear_combination plasticAlpha_complex_cube
    have hpβ : (padovanBeta ^ 2 + padovanBeta) * padovanBeta =
        1 * padovanBeta ^ 2 + 1 * padovanBeta + 1 := by
      linear_combination padovanBeta_cube
    have hpγ : (padovanGamma ^ 2 + padovanGamma) * padovanGamma =
        1 * padovanGamma ^ 2 + 1 * padovanGamma + 1 := by
      linear_combination padovanGamma_cube
    rw [hpα, hpβ, hpγ]
    exact (lagrange_quad_sum plasticAlpha_ne_padovanBeta padovanBeta_ne_padovanGamma
      plasticAlpha_ne_padovanGamma.symm 1 1 1).symm
  · simp only [padovan_two, Int.cast_one, zpow_two, hcα, hcβ, hcγ, div_mul_eq_mul_div]
    have hpα : ((plasticAlpha : ℂ) ^ 2 + plasticAlpha) *
        ((plasticAlpha : ℂ) * plasticAlpha) =
        1 * (plasticAlpha : ℂ) ^ 2 + 2 * plasticAlpha + 1 := by
      linear_combination ((plasticAlpha : ℂ) + 1) * plasticAlpha_complex_cube
    have hpβ : (padovanBeta ^ 2 + padovanBeta) * (padovanBeta * padovanBeta) =
        1 * padovanBeta ^ 2 + 2 * padovanBeta + 1 := by
      linear_combination (padovanBeta + 1) * padovanBeta_cube
    have hpγ : (padovanGamma ^ 2 + padovanGamma) * (padovanGamma * padovanGamma) =
        1 * padovanGamma ^ 2 + 2 * padovanGamma + 1 := by
      linear_combination (padovanGamma + 1) * padovanGamma_cube
    rw [hpα, hpβ, hpγ]
    exact (lagrange_quad_sum plasticAlpha_ne_padovanBeta padovanBeta_ne_padovanGamma
      plasticAlpha_ne_padovanGamma.symm 1 2 1).symm

/-- Real decomposition
$P_n = c_\alpha \alpha^n + \mathrm{Re}(c_\beta \beta^n + c_\gamma \gamma^n)$ for
$n \in \mathbb{Z}$. -/
theorem padovan_eq_plasticC_mul_zpow_add_re (n : ℤ) :
    (padovan n : ℝ) =
      plasticC * plasticAlpha ^ n +
        (padovanC padovanBeta * padovanBeta ^ n +
          padovanC padovanGamma * padovanGamma ^ n).re := by
  have h := congrArg Complex.re (padovan_binet n)
  have hα : (padovanC plasticAlpha * (plasticAlpha : ℂ) ^ n).re =
      plasticC * plasticAlpha ^ n := by
    rw [← ofReal_plasticC, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.intCast_re, add_assoc, Complex.add_re, hα] at h
  exact h

/-- Real decomposition
$P_n = c_\alpha \alpha^n + \mathrm{Re}(c_\beta \beta^n + c_\gamma \gamma^n)$ for
$n \in \mathbb{N}$. -/
theorem padovan_nat_eq_plasticC_mul_pow_add_re (n : ℕ) :
    (padovan n : ℝ) =
      plasticC * plasticAlpha ^ n +
        (padovanC padovanBeta * padovanBeta ^ n +
          padovanC padovanGamma * padovanGamma ^ n).re := by
  simpa using padovan_eq_plasticC_mul_zpow_add_re n

/-! ### Exponential Lower Growth Bounds -/

/-- Lower growth estimate $P_n \ge \alpha^{n-2}$ for all $n \in \mathbb{N}$. -/
theorem padovan_ge_plasticAlpha_zpow (n : ℕ) :
    plasticAlpha ^ ((n : ℤ) - 2) ≤ (padovan n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · rw [Nat.cast_zero, padovan_zero, Int.cast_one]
      exact zpow_le_one_of_nonpos₀ one_lt_plasticAlpha.le (by omega)
    · rw [Nat.cast_one, padovan_one, Int.cast_one]
      exact zpow_le_one_of_nonpos₀ one_lt_plasticAlpha.le (by omega)
    · norm_num [padovan_two]
    · have hrec : (padovan (k + 3 : ℕ) : ℝ) =
          (padovan (k + 1 : ℕ) : ℝ) + (padovan k : ℝ) := by
        have h := padovan_add_three k
        rw [show (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) by push_cast; ring,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
        exact_mod_cast h
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hα_step : plasticAlpha ^ (((k + 3 : ℕ) : ℤ) - 2) =
          plasticAlpha ^ (((k + 1 : ℕ) : ℤ) - 2) + plasticAlpha ^ ((k : ℤ) - 2) := by
        have hne : plasticAlpha ≠ 0 := plasticAlpha_pos.ne'
        have h3 : plasticAlpha ^ (3 : ℤ) = plasticAlpha + 1 := by
          simpa using plasticAlpha_cube
        rw [show ((k + 3 : ℕ) : ℤ) - 2 = ((k : ℤ) - 2) + 3 by push_cast; ring,
          show ((k + 1 : ℕ) : ℤ) - 2 = ((k : ℤ) - 2) + 1 by push_cast; ring,
          zpow_add₀ hne, zpow_add₀ hne, h3, zpow_one]
        ring
      linarith

/-- Strict eighth-power inequality $8 < \alpha^8$. -/
theorem plasticAlpha_eight_gt_eight : (8 : ℝ) < plasticAlpha ^ 8 := by
  have h1 : (8 : ℝ) < 1.324717 ^ 8 := by norm_num
  have h2 : (1.324717 : ℝ) ^ 8 < plasticAlpha ^ 8 :=
    pow_lt_pow_left₀ plasticAlpha_bounds.1 (by norm_num) (by decide)
  exact h1.trans h2

/-- Strict lower growth estimate $R_n - 1 > \alpha^{n-1}$ for all integers $n \ge 7$. -/
theorem perrin_sub_one_gt_plasticAlpha_pow {n : ℕ} (hn : 7 ≤ n) :
    plasticAlpha ^ (n - 1) < (perrin n : ℝ) - 1 := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    have hα_pos : 0 ≤ plasticAlpha := plasticAlpha_pos.le
    have hα_hi : plasticAlpha < 1.324719 := plasticAlpha_bounds.2
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 7 := ⟨k - 7, by omega⟩
    rcases d with _ | _ | _ | d
    · have hp : perrin (7 : ℕ) = 7 := by decide
      rw [show 0 + 7 = 7 by omega, show 7 - 1 = 6 by omega, hp]
      calc plasticAlpha ^ 6 < 1.324719 ^ 6 := pow_lt_pow_left₀ hα_hi hα_pos (by decide)
        _ < (7 : ℝ) - 1 := by norm_num
    · have hp : perrin (8 : ℕ) = 10 := by decide
      rw [show 1 + 7 = 8 by omega, show 8 - 1 = 7 by omega, hp]
      calc plasticAlpha ^ 7 < 1.324719 ^ 7 := pow_lt_pow_left₀ hα_hi hα_pos (by decide)
        _ < (10 : ℝ) - 1 := by norm_num
    · have hp : perrin (9 : ℕ) = 12 := by decide
      rw [show 2 + 7 = 9 by omega, show 9 - 1 = 8 by omega, hp]
      calc plasticAlpha ^ 8 < 1.324719 ^ 8 := pow_lt_pow_left₀ hα_hi hα_pos (by decide)
        _ < (12 : ℝ) - 1 := by norm_num
    · have ih1 := ih (d + 8) (by omega) (by omega)
      have ih0 := ih (d + 7) (by omega) (by omega)
      have hrec : (perrin (d + 3 + 7 : ℕ) : ℝ) =
          (perrin (d + 8 : ℕ) : ℝ) + (perrin (d + 7 : ℕ) : ℝ) := by
        have h := perrin_add_three (d + 7 : ℕ)
        rw [show ((d + 7 : ℕ) : ℤ) + 3 = ((d + 3 + 7 : ℕ) : ℤ) by push_cast; ring,
          show ((d + 7 : ℕ) : ℤ) + 1 = ((d + 8 : ℕ) : ℤ) by push_cast; ring] at h
        exact_mod_cast h
      have hα_step : plasticAlpha ^ (d + 3 + 7 - 1) =
          plasticAlpha ^ (d + 8 - 1) + plasticAlpha ^ (d + 7 - 1) := by
        rw [show d + 3 + 7 - 1 = (d + 6) + 3 by omega,
          show d + 8 - 1 = (d + 6) + 1 by omega,
          show d + 7 - 1 = d + 6 by omega,
          pow_add plasticAlpha (d + 6) 3, plasticAlpha_cube, pow_succ]
        ring
      linarith

/-! ### Addition Laws for Padovan and Perrin Sequences -/

/-- Bilateral addition formula $P_{r+s} = P_{s-1} P_{r-1} + P_{s-2} P_r + P_{s-3} P_{r-2}$ for all
$r, s \in \mathbb{Z}$. -/
theorem padovan_add_int (r s : ℤ) :
    padovan (r + s) =
      padovan (s - 1) * padovan (r - 1) + padovan (s - 2) * padovan r +
        padovan (s - 3) * padovan (r - 2) := by
  let L : ℤ → ℤ := fun t ↦ padovan (r + t)
  let R : ℤ → ℤ := fun t ↦
    padovan (t - 1) * padovan (r - 1) + padovan (t - 2) * padovan r +
      padovan (t - 3) * padovan (r - 2)
  have hL : ∀ t : ℤ, L (t + 3) = L (t + 1) + L t := by
    intro t
    dsimp only [L]
    rw [show r + (t + 3) = (r + t) + 3 by ring, padovan_add_three,
      show (r + t) + 1 = r + (t + 1) by ring]
  have hR : ∀ t : ℤ, R (t + 3) = R (t + 1) + R t := by
    intro t
    dsimp only [R]
    have h1 := padovan_add_three (t - 1)
    have h2 := padovan_add_three (t - 2)
    have h3 := padovan_add_three (t - 3)
    rw [show t - 1 + 3 = t + 3 - 1 by ring, show t - 1 + 1 = t + 1 - 1 by ring] at h1
    rw [show t - 2 + 3 = t + 3 - 2 by ring, show t - 2 + 1 = t + 1 - 2 by ring] at h2
    rw [show t - 3 + 3 = t + 3 - 3 by ring, show t - 3 + 1 = t + 1 - 3 by ring] at h3
    rw [h1, h2, h3]
    ring
  have hp_m3 : padovan (-3) = 0 := by decide
  have hp_m2 : padovan (-2) = 1 := by decide
  have hp_m1 : padovan (-1) = 0 := by decide
  have h0 : L 0 = R 0 := by
    dsimp only [L, R]
    norm_num [hp_m1, hp_m2, hp_m3]
  have h1 : L 1 = R 1 := by
    dsimp only [L, R]
    norm_num [padovan_zero, hp_m1, hp_m2]
    have h := padovan_add_three (r - 2)
    rw [show r - 2 + 3 = r + 1 by ring, show r - 2 + 1 = r - 1 by ring] at h
    linarith
  have h2 : L 2 = R 2 := by
    dsimp only [L, R]
    norm_num [padovan_one, padovan_zero, hp_m1]
    have h := padovan_add_three (r - 1)
    rw [show r - 1 + 3 = r + 2 by ring, show r - 1 + 1 = r by ring] at h
    linarith
  change L s = R s
  rw [eq_recSeq_of_recurrence hL s, eq_recSeq_of_recurrence hR s, h0, h1, h2]

/-- Bilateral addition formula $R_{r+s} = P_{s-1} R_{r-1} + P_s R_{r-2} + P_{s-2} R_{r-3}$ for all
$r, s \in \mathbb{Z}$. -/
theorem perrin_add_int (r s : ℤ) :
    perrin (r + s) =
      padovan (s - 1) * perrin (r - 1) + padovan s * perrin (r - 2) +
        padovan (s - 2) * perrin (r - 3) := by
  let L : ℤ → ℤ := fun t ↦ perrin (r + t)
  let R : ℤ → ℤ := fun t ↦
    padovan (t - 1) * perrin (r - 1) + padovan t * perrin (r - 2) +
      padovan (t - 2) * perrin (r - 3)
  have hL : ∀ t : ℤ, L (t + 3) = L (t + 1) + L t := by
    intro t
    dsimp only [L]
    rw [show r + (t + 3) = (r + t) + 3 by ring, perrin_add_three,
      show (r + t) + 1 = r + (t + 1) by ring]
  have hR : ∀ t : ℤ, R (t + 3) = R (t + 1) + R t := by
    intro t
    dsimp only [R]
    have h1 := padovan_add_three (t - 1)
    have h2 := padovan_add_three t
    have h3 := padovan_add_three (t - 2)
    rw [show t - 1 + 3 = t + 3 - 1 by ring, show t - 1 + 1 = t + 1 - 1 by ring] at h1
    rw [show t - 2 + 3 = t + 3 - 2 by ring, show t - 2 + 1 = t + 1 - 2 by ring] at h3
    rw [h1, h2, h3]
    ring
  have hp_m2 : padovan (-2) = 1 := by decide
  have hp_m1 : padovan (-1) = 0 := by decide
  have h0 : L 0 = R 0 := by
    dsimp only [L, R]
    norm_num [hp_m1, padovan_zero, hp_m2]
    have h := perrin_add_three (r - 3)
    rw [show r - 3 + 3 = r by ring, show r - 3 + 1 = r - 2 by ring] at h
    linarith
  have h1 : L 1 = R 1 := by
    dsimp only [L, R]
    norm_num [padovan_zero, padovan_one, hp_m1]
    have h := perrin_add_three (r - 2)
    rw [show r - 2 + 3 = r + 1 by ring, show r - 2 + 1 = r - 1 by ring] at h
    linarith
  have h2 : L 2 = R 2 := by
    dsimp only [L, R]
    norm_num [padovan_one, padovan_two, padovan_zero]
    have ha := perrin_add_three (r - 3)
    have hb := perrin_add_three (r - 1)
    rw [show r - 3 + 3 = r by ring, show r - 3 + 1 = r - 2 by ring] at ha
    rw [show r - 1 + 3 = r + 2 by ring, show r - 1 + 1 = r by ring] at hb
    linarith
  change L s = R s
  rw [eq_recSeq_of_recurrence hL s, eq_recSeq_of_recurrence hR s, h0, h1, h2]

/-- Sokhuma addition formula $P_{r+s} = P_{s-1} P_{r-1} + P_{s-2} P_r + P_{s-3} P_{r-2}$ for
positive integers $r, s \ge 1$. -/
theorem padovan_add_eq {r s : ℤ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    padovan (r + s) =
      padovan (s - 1) * padovan (r - 1) + padovan (s - 2) * padovan r +
        padovan (s - 3) * padovan (r - 2) := by
  lift r to ℕ using Int.le_trans zero_le_one hr
  lift s to ℕ using Int.le_trans zero_le_one hs
  exact padovan_add_int r s

/-- Sokhuma addition formula $R_{r+s} = P_{s-1} R_{r-1} + P_s R_{r-2} + P_{s-2} R_{r-3}$ for
positive integers $r, s \ge 1$. -/
theorem perrin_add_eq {r s : ℤ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    perrin (r + s) =
      padovan (s - 1) * perrin (r - 1) + padovan s * perrin (r - 2) +
        padovan (s - 2) * perrin (r - 3) := by
  lift r to ℕ using Int.le_trans zero_le_one hr
  lift s to ℕ using Int.le_trans zero_le_one hs
  exact perrin_add_int r s

/-! ### Doubling Recurrences for Perrin Numbers -/

/-- Initial Perrin values at indices $\pm 7, \pm 14, \pm 28$. -/
theorem perrin_doubling_init :
    perrin 7 = 7 ∧ perrin 14 = 51 ∧ perrin 28 = 2627 ∧
      perrin (-7) = -1 ∧ perrin (-14) = -13 ∧ perrin (-28) = 67 := by
  decide

private lemma root_zpow_prod_eq_one (m : ℤ) :
    (plasticAlpha : ℂ) ^ m * padovanBeta ^ m * padovanGamma ^ m = 1 := by
  rw [← mul_zpow, ← mul_zpow, vieta_prod, one_zpow]

/-- General doubling identity $R_{2m} = R_m^2 - 2 R_{-m}$ for all $m \in \mathbb{Z}$. -/
theorem perrin_mul_two_sq (m : ℤ) : perrin (2 * m) = perrin m ^ 2 - 2 * perrin (-m) := by
  suffices h : (perrin (2 * m) : ℂ) = (perrin m : ℂ) ^ 2 - 2 * (perrin (-m) : ℂ) by
    exact_mod_cast h
  rw [perrin_binet, perrin_binet, perrin_binet]
  set A : ℂ := (plasticAlpha : ℂ) ^ m
  set B : ℂ := padovanBeta ^ m
  set G : ℂ := padovanGamma ^ m
  have hprod : A * B * G = 1 := root_zpow_prod_eq_one m
  have hA2 : (plasticAlpha : ℂ) ^ (2 * m) = A ^ 2 := by
    rw [show 2 * m = m + m by ring, zpow_add₀ plasticAlpha_complex_ne_zero]
    ring
  have hB2 : padovanBeta ^ (2 * m) = B ^ 2 := by
    rw [show 2 * m = m + m by ring, zpow_add₀ padovanBeta_ne_zero]
    ring
  have hG2 : padovanGamma ^ (2 * m) = G ^ 2 := by
    rw [show 2 * m = m + m by ring, zpow_add₀ padovanGamma_ne_zero]
    ring
  have hAi : (plasticAlpha : ℂ) ^ (-m) = B * G := by
    rw [zpow_neg]
    exact (eq_inv_of_mul_eq_one_left (by linear_combination hprod)).symm
  have hBi : padovanBeta ^ (-m) = A * G := by
    rw [zpow_neg]
    exact (eq_inv_of_mul_eq_one_left (by linear_combination hprod)).symm
  have hGi : padovanGamma ^ (-m) = A * B := by
    rw [zpow_neg]
    exact (eq_inv_of_mul_eq_one_left hprod).symm
  rw [hA2, hB2, hG2, hAi, hBi, hGi]
  ring

/-- Positive-index doubling recurrence $R_{7 \cdot 2^{k+1}} = R_{7 \cdot 2^k}^2 - 2 R_{-7 \cdot
2^k}$ for $k \ge 2$. -/
theorem perrin_doubling_pos {k : ℕ} (hk : 2 ≤ k) :
    perrin (7 * (2 : ℤ) ^ (k + 1)) =
      perrin (7 * (2 : ℤ) ^ k) ^ 2 - 2 * perrin (-(7 * (2 : ℤ) ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [show 7 * (2 : ℤ) ^ (2 + m + 1) = 2 * (7 * (2 : ℤ) ^ (2 + m)) by ring] using
    perrin_mul_two_sq (7 * (2 : ℤ) ^ (2 + m))

/-- Negative-index doubling recurrence $R_{-7 \cdot 2^{k+1}} = R_{-7 \cdot 2^k}^2 - 2 R_{7 \cdot
2^k}$ for $k \ge 2$. -/
theorem perrin_doubling_neg {k : ℕ} (hk : 2 ≤ k) :
    perrin (-(7 * (2 : ℤ) ^ (k + 1))) =
      perrin (-(7 * (2 : ℤ) ^ k)) ^ 2 - 2 * perrin (7 * (2 : ℤ) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [show -(7 * (2 : ℤ) ^ (2 + m + 1)) = 2 * -(7 * (2 : ℤ) ^ (2 + m)) by ring] using
    perrin_mul_two_sq (-(7 * (2 : ℤ) ^ (2 + m)))

/-! ### Bilateral Index-Shifting Identities -/

private lemma exists_binet_of_recurrence {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) :
    ∃ a b c : ℂ, ∀ n : ℤ,
      (U n : ℂ) = a * (plasticAlpha : ℂ) ^ n + b * padovanBeta ^ n + c * padovanGamma ^ n := by
  let e0 : ℤ → ℤ := fun n ↦ padovan n - padovan (n - 1)
  let e1 : ℤ → ℤ := fun n ↦ padovan n - padovan (n - 2)
  let e2 : ℤ → ℤ := fun n ↦ padovan (n + 1) - padovan n
  let V : ℤ → ℤ := fun n ↦ U 0 * e0 n + U 1 * e1 n + U 2 * e2 n
  have he0 : ∀ n : ℤ, e0 (n + 3) = e0 (n + 1) + e0 n := by
    intro n
    dsimp only [e0]
    have h1 := padovan_add_three n
    have h2 := padovan_add_three (n - 1)
    rw [show n - 1 + 3 = n + 3 - 1 by ring, show n - 1 + 1 = n + 1 - 1 by ring] at h2
    linarith
  have he1 : ∀ n : ℤ, e1 (n + 3) = e1 (n + 1) + e1 n := by
    intro n
    dsimp only [e1]
    have h1 := padovan_add_three n
    have h2 := padovan_add_three (n - 2)
    rw [show n - 2 + 3 = n + 3 - 2 by ring, show n - 2 + 1 = n + 1 - 2 by ring] at h2
    linarith
  have he2 : ∀ n : ℤ, e2 (n + 3) = e2 (n + 1) + e2 n := by
    intro n
    dsimp only [e2]
    have h1 := padovan_add_three (n + 1)
    have h2 := padovan_add_three n
    rw [show n + 1 + 3 = n + 3 + 1 by ring, show n + 1 + 1 = n + 1 + 1 by ring] at h1
    linarith
  have hV : ∀ n : ℤ, V (n + 3) = V (n + 1) + V n := by
    intro n
    dsimp only [V]
    rw [he0, he1, he2]
    ring
  have hp_m2 : padovan (-2) = 1 := by decide
  have hp_m1 : padovan (-1) = 0 := by decide
  have hp_3 : padovan 3 = 2 := by decide
  have hUV : ∀ n : ℤ, U n = V n := by
    intro n
    rw [eq_recSeq_of_recurrence hU n, eq_recSeq_of_recurrence hV n]
    have h0 : V 0 = U 0 := by
      dsimp only [V, e0, e1, e2]
      norm_num [padovan_zero, padovan_one, hp_m1, hp_m2]
    have h1 : V 1 = U 1 := by
      dsimp only [V, e0, e1, e2]
      norm_num [padovan_zero, padovan_one, padovan_two, hp_m1]
    have h2 : V 2 = U 2 := by
      dsimp only [V, e0, e1, e2]
      norm_num [padovan_zero, padovan_one, padovan_two, hp_3]
    rw [h0, h1, h2]
  let coeff : ℂ → ℂ := fun x ↦
    padovanC x *
      ((U 0 : ℂ) * (1 - x ^ (-1 : ℤ)) + (U 1 : ℂ) * (1 - x ^ (-2 : ℤ)) +
        (U 2 : ℂ) * (x - 1))
  refine ⟨coeff plasticAlpha, coeff padovanBeta, coeff padovanGamma, fun n ↦ ?_⟩
  rw [hUV n]
  dsimp only [V, e0, e1, e2, coeff]
  push_cast
  rw [padovan_binet n, padovan_binet (n - 1), padovan_binet (n - 2), padovan_binet (n + 1)]
  have hα1 : (plasticAlpha : ℂ) ^ (n - 1) =
      (plasticAlpha : ℂ) ^ n * (plasticAlpha : ℂ) ^ (-1 : ℤ) := by
    rw [← zpow_add₀ plasticAlpha_complex_ne_zero]; ring_nf
  have hα2 : (plasticAlpha : ℂ) ^ (n - 2) =
      (plasticAlpha : ℂ) ^ n * (plasticAlpha : ℂ) ^ (-2 : ℤ) := by
    rw [← zpow_add₀ plasticAlpha_complex_ne_zero]; ring_nf
  have hα3 : (plasticAlpha : ℂ) ^ (n + 1) = (plasticAlpha : ℂ) ^ n * plasticAlpha := by
    rw [zpow_add₀ plasticAlpha_complex_ne_zero, zpow_one]
  have hβ1 : padovanBeta ^ (n - 1) = padovanBeta ^ n * padovanBeta ^ (-1 : ℤ) := by
    rw [← zpow_add₀ padovanBeta_ne_zero]; ring_nf
  have hβ2 : padovanBeta ^ (n - 2) = padovanBeta ^ n * padovanBeta ^ (-2 : ℤ) := by
    rw [← zpow_add₀ padovanBeta_ne_zero]; ring_nf
  have hβ3 : padovanBeta ^ (n + 1) = padovanBeta ^ n * padovanBeta := by
    rw [zpow_add₀ padovanBeta_ne_zero, zpow_one]
  have hγ1 : padovanGamma ^ (n - 1) = padovanGamma ^ n * padovanGamma ^ (-1 : ℤ) := by
    rw [← zpow_add₀ padovanGamma_ne_zero]; ring_nf
  have hγ2 : padovanGamma ^ (n - 2) = padovanGamma ^ n * padovanGamma ^ (-2 : ℤ) := by
    rw [← zpow_add₀ padovanGamma_ne_zero]; ring_nf
  have hγ3 : padovanGamma ^ (n + 1) = padovanGamma ^ n * padovanGamma := by
    rw [zpow_add₀ padovanGamma_ne_zero, zpow_one]
  rw [hα1, hα2, hα3, hβ1, hβ2, hβ3, hγ1, hγ2, hγ3]
  ring

/-- General negative bilateral index-shifting identity
$U_{j - 2m} = -U_j R_m + U_{j + m} + U_{j - m} R_{-m}$ for any sequence satisfying
$U_{n+3} = U_{n+1} + U_n$. -/
theorem recurrence_shift_sub_gen {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) (j m : ℤ) :
    U (j - 2 * m) = -U j * perrin m + U (j + m) + U (j - m) * perrin (-m) := by
  suffices h : (U (j - 2 * m) : ℂ) =
      -(U j : ℂ) * (perrin m : ℂ) + (U (j + m) : ℂ) + (U (j - m) : ℂ) * (perrin (-m) : ℂ) by
    exact_mod_cast h
  obtain ⟨a, b, c, hbinet⟩ := exists_binet_of_recurrence hU
  rw [hbinet, hbinet, hbinet, hbinet, perrin_binet, perrin_binet]
  set Aj : ℂ := (plasticAlpha : ℂ) ^ j
  set Bj : ℂ := padovanBeta ^ j
  set Gj : ℂ := padovanGamma ^ j
  set A : ℂ := (plasticAlpha : ℂ) ^ m
  set B : ℂ := padovanBeta ^ m
  set G : ℂ := padovanGamma ^ m
  set Ai : ℂ := (plasticAlpha : ℂ) ^ (-m)
  set Bi : ℂ := padovanBeta ^ (-m)
  set Gi : ℂ := padovanGamma ^ (-m)
  have hprod_i : Ai * Bi * Gi = 1 := root_zpow_prod_eq_one (-m)
  have hAAi : A * Ai = 1 := by
    dsimp only [A, Ai]
    rw [← zpow_add₀ plasticAlpha_complex_ne_zero, add_neg_cancel, zpow_zero]
  have hBBi : B * Bi = 1 := by
    dsimp only [B, Bi]
    rw [← zpow_add₀ padovanBeta_ne_zero, add_neg_cancel, zpow_zero]
  have hGGi : G * Gi = 1 := by
    dsimp only [G, Gi]
    rw [← zpow_add₀ padovanGamma_ne_zero, add_neg_cancel, zpow_zero]
  have hAiBi : Ai * Bi = G := by linear_combination G * hprod_i - Ai * Bi * hGGi
  have hAiGi : Ai * Gi = B := by linear_combination B * hprod_i - Ai * Gi * hBBi
  have hBiGi : Bi * Gi = A := by linear_combination A * hprod_i - Bi * Gi * hAAi
  have hα_add : (plasticAlpha : ℂ) ^ (j + m) = Aj * A :=
    zpow_add₀ plasticAlpha_complex_ne_zero j m
  have hβ_add : padovanBeta ^ (j + m) = Bj * B :=
    zpow_add₀ padovanBeta_ne_zero j m
  have hγ_add : padovanGamma ^ (j + m) = Gj * G :=
    zpow_add₀ padovanGamma_ne_zero j m
  have hα_sub : (plasticAlpha : ℂ) ^ (j - m) = Aj * Ai := by
    rw [sub_eq_add_neg, zpow_add₀ plasticAlpha_complex_ne_zero]
  have hβ_sub : padovanBeta ^ (j - m) = Bj * Bi := by
    rw [sub_eq_add_neg, zpow_add₀ padovanBeta_ne_zero]
  have hγ_sub : padovanGamma ^ (j - m) = Gj * Gi := by
    rw [sub_eq_add_neg, zpow_add₀ padovanGamma_ne_zero]
  have hα_sub2 : (plasticAlpha : ℂ) ^ (j - 2 * m) = Aj * Ai ^ 2 := by
    rw [show j - 2 * m = j + (-m + -m) by ring, zpow_add₀ plasticAlpha_complex_ne_zero,
      zpow_add₀ plasticAlpha_complex_ne_zero]
    ring
  have hβ_sub2 : padovanBeta ^ (j - 2 * m) = Bj * Bi ^ 2 := by
    rw [show j - 2 * m = j + (-m + -m) by ring, zpow_add₀ padovanBeta_ne_zero,
      zpow_add₀ padovanBeta_ne_zero]
    ring
  have hγ_sub2 : padovanGamma ^ (j - 2 * m) = Gj * Gi ^ 2 := by
    rw [show j - 2 * m = j + (-m + -m) by ring, zpow_add₀ padovanGamma_ne_zero,
      zpow_add₀ padovanGamma_ne_zero]
    ring
  rw [hα_add, hβ_add, hγ_add, hα_sub, hβ_sub, hγ_sub, hα_sub2, hβ_sub2, hγ_sub2]
  linear_combination
    -a * Aj * hAiBi - a * Aj * hAiGi -
    b * Bj * hAiBi - b * Bj * hBiGi -
    c * Gj * hAiGi - c * Gj * hBiGi

/-- General positive bilateral index-shifting identity
$U_{j + 2m} = -U_j R_{-m} + U_{j - m} + U_{j + m} R_m$ for any sequence satisfying
$U_{n+3} = U_{n+1} + U_n$. -/
theorem recurrence_shift_add_gen {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) (j m : ℤ) :
    U (j + 2 * m) = -U j * perrin (-m) + U (j - m) + U (j + m) * perrin m := by
  have h := recurrence_shift_sub_gen hU j (-m)
  rw [show j - 2 * -m = j + 2 * m by ring, show j + -m = j - m by ring,
    show j - -m = j + m by ring, neg_neg] at h
  exact h

/-- Negative bilateral index-shifting identity at step $7 \cdot 2^k$ ($k \ge 1$):
$U_{j - 7 \cdot 2^{k+1}} = -U_j R_{7 \cdot 2^k} + U_{j + 7 \cdot 2^k} +
U_{j - 7 \cdot 2^k} R_{-7 \cdot 2^k}$. -/
theorem recurrence_shift_sub {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) (j : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    U (j - 7 * (2 : ℤ) ^ (k + 1)) =
      -U j * perrin (7 * (2 : ℤ) ^ k) + U (j + 7 * (2 : ℤ) ^ k) +
        U (j - 7 * (2 : ℤ) ^ k) * perrin (-(7 * (2 : ℤ) ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [show 7 * (2 : ℤ) ^ (1 + m + 1) = 2 * (7 * (2 : ℤ) ^ (1 + m)) by ring] using
    recurrence_shift_sub_gen hU j (7 * (2 : ℤ) ^ (1 + m))

/-- Positive bilateral index-shifting identity at step $7 \cdot 2^k$ ($k \ge 1$):
$U_{j + 7 \cdot 2^{k+1}} = -U_j R_{-7 \cdot 2^k} + U_{j - 7 \cdot 2^k} +
U_{j + 7 \cdot 2^k} R_{7 \cdot 2^k}$. -/
theorem recurrence_shift_add {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) (j : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    U (j + 7 * (2 : ℤ) ^ (k + 1)) =
      -U j * perrin (-(7 * (2 : ℤ) ^ k)) + U (j - 7 * (2 : ℤ) ^ k) +
        U (j + 7 * (2 : ℤ) ^ k) * perrin (7 * (2 : ℤ) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [show 7 * (2 : ℤ) ^ (1 + m + 1) = 2 * (7 * (2 : ℤ) ^ (1 + m)) by ring] using
    recurrence_shift_add_gen hU j (7 * (2 : ℤ) ^ (1 + m))

end Papers.arxiv_2605_23084
