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

public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2605_23084.PlasticField
public import Papers.arxiv_2605_23084.Sequences

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_23084.BinetAndShifts
import Papers.arxiv_2605_23084.TwoAdicValuations

/-!
# 2-Adic Valuation of Shifted Padovan Numbers $P_n + 1$ (`arXiv:2605.23084v1`)

Complete formalization under standard Lean axioms of the 2-adic valuation of the shifted Padovan
sequence $\{P_n + 1\}_{n \ge 0}$ for Herbert Batte, Eric F. Bravo, and Florian Luca,
*Cullen and Woodall numbers in Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21):

- Non-exceptional closed-form formula for $\nu_2(P_n + 1)$ across all $n \ge 0$ with
  $n \not\equiv 50 \pmod{112}$, including the Binet shift identity and iterative squaring chain
  for $\alpha^{7 \cdot 2^r}$.
- Exact dyadic shift valuation $\nu_2(P_{j + 112 \cdot 2^t k} - P_j) = t + 8$ for
  $j \equiv 50 \pmod{112}$ and odd $k$, evaluation of the optimal witness
  $\nu_2(P_{919832845308882} + 1) = 56$, and the uniform upper bound $\nu_2(P_n + 1) \le 56$
  for $n \equiv 50 \pmod{112}$ with $n < 2.3 \times 10^{15}$.
- Verification modulo $2^{100}$ of the 2-adic zero approximation
  $n_0 \equiv 114799766258646962183614714834 \pmod{7 \cdot 2^{100}}$ satisfying
  $P_{n_0} + 1 \equiv 0 \pmod{2^{100}}$.

## Main declarations

- `Papers.arxiv_2605_23084.two_le_padovan_add_one`: strict positivity guard $2 \le P_n + 1$
  for all $n \in \mathbb{N}$.
- `Papers.arxiv_2605_23084.padovan_add_one_eq_binet_shift`,
  `Papers.arxiv_2605_23084.plasticAlpha_pow_seven`,
  `Papers.arxiv_2605_23084.plasticAlpha_pow_fourteen`,
  `Papers.arxiv_2605_23084.plasticAlpha_pow_twenty_eight`,
  `Papers.arxiv_2605_23084.plasticAlpha_pow_fifty_six`,
  `Papers.arxiv_2605_23084.plasticAlpha_pow_one_hundred_twelve`: algebraic Binet shift and
  characteristic root power identities.
- `Papers.arxiv_2605_23084.padicValNat_padovan_add_one`: exact 2-adic valuation of $P_n + 1$
  for $n \not\equiv 50 \pmod{112}$.
- `Papers.arxiv_2605_23084.padovan_shift_112_val_of_mod_50`,
  `Papers.arxiv_2605_23084.padicValNat_padovan_fifty_add_one`,
  `Papers.arxiv_2605_23084.padicValNat_padovan_add_one_opt`,
  `Papers.arxiv_2605_23084.padicValNat_padovan_add_one_le_of_mod_50_nat`,
  `Papers.arxiv_2605_23084.padicValNat_padovan_add_one_le_of_mod_50`: exceptional residue class
  $n \equiv 50 \pmod{112}$ valuation law, optimal witness, and bound for $n < 2.3 \times 10^{15}$.
- `Papers.arxiv_2605_23084.padovan_twoAdicZero_index_eq`,
  `Papers.arxiv_2605_23084.padovan_twoAdicZero_approx_mod`,
  `Papers.arxiv_2605_23084.hundred_le_padicValNat_padovan_twoAdicZero_approx`: 2-adic zero
  approximation modulo $2^{100}$.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.2, lines 483–782: Proposition 2.12 `\label{prop:Pn}`, equations `\label{eq:key-case7}`, and
  Remark 2.13 `\label{rem:2adic-k}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Positivity Guard and Internal 2-Adic Valuation Helpers -/

/-- For every $n \in \mathbb{N}$, $P_n + 1 \ge 2$, ensuring `(padovan n + 1).natAbs ≠ 0`. -/
theorem two_le_padovan_add_one (n : ℕ) : 2 ≤ padovan n + 1 := by
  linarith [padovan_pos_of_nat n]

private theorem padicValNat_two_of_dvd_not_dvd {n e : ℕ} (hdvd : 2 ^ e ∣ n)
    (hndvd : ¬ 2 ^ (e + 1) ∣ n) : padicValNat 2 n = e := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd hdvd hndvd

private theorem padicValNat_two_natAbs_of_modEq {m k : ℤ} {e : ℕ} (hk : Odd k)
    (h : m ≡ k * (2 : ℤ) ^ e [ZMOD (2 : ℤ) ^ (e + 1)]) :
    padicValNat 2 m.natAbs = e := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨q, hq⟩
  have hm : m = (2 : ℤ) ^ e * (k - 2 * q) := by
    calc m = k * (2 : ℤ) ^ e - (k * (2 : ℤ) ^ e - m) := by ring
      _ = k * (2 : ℤ) ^ e - (2 : ℤ) ^ (e + 1) * q := by rw [hq]
      _ = (2 : ℤ) ^ e * (k - 2 * q) := by ring
  have hdvd_int : ((2 ^ e : ℕ) : ℤ) ∣ m := ⟨k - 2 * q, by simpa using hm⟩
  have hdvd : 2 ^ e ∣ m.natAbs := Int.ofNat_dvd_left.mp hdvd_int
  have hndvd : ¬ 2 ^ (e + 1) ∣ m.natAbs := by
    intro h2
    have h2_int : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ m := Int.ofNat_dvd_left.mpr h2
    rcases h2_int with ⟨r, hr⟩
    have hpe : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by decide)
    have heq : (2 : ℤ) ^ e * (k - 2 * q) = (2 : ℤ) ^ e * (2 * r) := by
      calc (2 : ℤ) ^ e * (k - 2 * q) = m := hm.symm
        _ = ((2 ^ (e + 1) : ℕ) : ℤ) * r := hr
        _ = (2 : ℤ) ^ e * (2 * r) := by push_cast; ring
    have hk_eq : k = 2 * (q + r) := by
      have hc := mul_left_cancel₀ hpe heq
      linarith
    rcases hk with ⟨s, hs⟩
    omega
  exact padicValNat_two_of_dvd_not_dvd hdvd hndvd

private theorem exists_eq_two_pow_mul_odd {m : ℕ} (hm : m ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ Odd k ∧ m = 2 ^ padicValNat 2 m * k := by
  refine ⟨m.divMaxPow 2, ?_, ?_, ?_⟩
  · have hmul := Nat.divMaxPow_mul_pow_padicValNat 2 m
    by_contra h0
    have hk0 : m.divMaxPow 2 = 0 := by omega
    rw [hk0, zero_mul] at hmul
    exact hm hmul.symm
  · have hndvd := Nat.not_dvd_divMaxPow (p := 2) (n := m) (by decide) hm
    rw [Nat.odd_iff]
    omega
  · rw [mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat 2 m).symm

private theorem padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul (p := 2) ha hb

private theorem padicValNat_two_seven_mul (m : ℕ) :
    padicValNat 2 (7 * m) = padicValNat 2 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Nat.padicValNat_def]
  · rw [padicValNat_two_mul (by decide) hm]
    have h7 : padicValNat 2 7 = 0 := padicValNat_two_of_dvd_not_dvd (by decide) (by decide)
    omega

private theorem padicValNat_two_one_hundred_twelve_mul {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (112 * m) = padicValNat 2 m + 4 := by
  rw [padicValNat_two_mul (by decide) hm]
  have h112 : padicValNat 2 112 = 4 := padicValNat_two_of_dvd_not_dvd (by decide) (by decide)
  omega

private theorem two_pow_dvd_padovan_of_padicValNat_eq {m e : ℕ}
    (h : padicValNat 2 (padovan m).natAbs = e) :
    (2 : ℤ) ^ e ∣ padovan m := by
  have hpos : 1 ≤ padovan m := padovan_pos_of_nat m
  have hne : (padovan m).natAbs ≠ 0 := by omega
  rcases exists_eq_two_pow_mul_odd hne with ⟨q, _, _, hmq⟩
  rw [h] at hmq
  refine ⟨q, ?_⟩
  have hcast : ((padovan m).natAbs : ℤ) = padovan m := Int.natAbs_of_nonneg (by omega)
  rw [← hcast, hmq]
  push_cast
  rfl

private theorem padovan_mod_four_add_fourteen_mul (r : ℤ) (q : ℕ) :
    padovan (r + 14 * q) ≡ padovan r [ZMOD 4] := by
  induction q with
  | zero => simp [Int.ModEq.refl]
  | succ q ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact (padovan_mod_four_periodic (r + 14 * q)).trans ih

private theorem padovan_mod_sixteen_add_fifty_six_mul (r : ℤ) (q : ℕ) :
    padovan (r + 56 * q) ≡ padovan r [ZMOD 16] := by
  induction q with
  | zero => simp [Int.ModEq.refl]
  | succ q ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact (padovan_mod_sixteen_periodic (r + 56 * q)).trans ih

/-! ### Binet Shift Identity and Iterative Root Squaring Chain -/

/-- Bilateral Binet shift representation
$P_n + 1 = c_\alpha \alpha^{-6}(\alpha^{n+6} - 1) + c_\beta \beta^{-6}(\beta^{n+6} - 1) +
c_\gamma \gamma^{-6}(\gamma^{n+6} - 1)$. -/
theorem padovan_add_one_eq_binet_shift (n : ℤ) :
    (padovan n : ℂ) + 1 =
      padovanC plasticAlpha * (plasticAlpha : ℂ) ^ (-6 : ℤ) *
          ((plasticAlpha : ℂ) ^ (n + 6) - 1) +
        padovanC padovanBeta * padovanBeta ^ (-6 : ℤ) * (padovanBeta ^ (n + 6) - 1) +
        padovanC padovanGamma * padovanGamma ^ (-6 : ℤ) * (padovanGamma ^ (n + 6) - 1) := by
  have hm6 : padovan (-6) = -1 := by decide
  have h1 : (padovan n : ℂ) + 1 = (padovan n : ℂ) - (padovan (-6) : ℂ) := by
    rw [hm6]; push_cast; ring
  have hα0 : (plasticAlpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr plasticAlpha_pos.ne'
  have hα : (plasticAlpha : ℂ) ^ (-6 : ℤ) * (plasticAlpha : ℂ) ^ (n + 6) =
      (plasticAlpha : ℂ) ^ n := by
    rw [← zpow_add₀ hα0]; congr 1; omega
  have hβ : padovanBeta ^ (-6 : ℤ) * padovanBeta ^ (n + 6) = padovanBeta ^ n := by
    rw [← zpow_add₀ padovanBeta_ne_zero]; congr 1; omega
  have hγ : padovanGamma ^ (-6 : ℤ) * padovanGamma ^ (n + 6) = padovanGamma ^ n := by
    rw [← zpow_add₀ padovanGamma_ne_zero]; congr 1; omega
  rw [h1, padovan_binet n, padovan_binet (-6)]
  linear_combination
    padovanC plasticAlpha * hα.symm +
    padovanC padovanBeta * hβ.symm +
    padovanC padovanGamma * hγ.symm

private theorem quad_root_sq_step {R : Type*} [CommRing R] {x : R} (hx : x ^ 3 = x + 1)
    (d a b c : R) :
    (1 + 2 * d * (a * x ^ 2 + b * x + c)) ^ 2 =
      1 + 4 * d *
        ((a + d * (a ^ 2 + b ^ 2 + 2 * a * c)) * x ^ 2 +
          (b + d * (a ^ 2 + 2 * a * b + 2 * b * c)) * x +
          (c + d * (2 * a * b + c ^ 2))) := by
  linear_combination 4 * d ^ 2 * (a ^ 2 * x + 2 * a * b) * hx

/-- Seventh-power identity $\alpha^7 = 1 + 2(\alpha^2 + \alpha)$ for the plastic number. -/
theorem plasticAlpha_pow_seven :
    plasticAlpha ^ 7 = 1 + 2 * (plasticAlpha ^ 2 + plasticAlpha) := by
  linear_combination
    (plasticAlpha ^ 4 + plasticAlpha ^ 2 + plasticAlpha + 1) * plasticAlpha_cube

/-- Fourteenth-power identity $\alpha^{14} = 1 + 4(3\alpha^2 + 4\alpha + 2)$. -/
theorem plasticAlpha_pow_fourteen :
    plasticAlpha ^ 14 = 1 + 4 * (3 * plasticAlpha ^ 2 + 4 * plasticAlpha + 2) := by
  have h7 : plasticAlpha ^ 7 = 1 + 2 * 1 * (1 * plasticAlpha ^ 2 + 1 * plasticAlpha + 0) := by
    linear_combination plasticAlpha_pow_seven
  calc plasticAlpha ^ 14 = (plasticAlpha ^ 7) ^ 2 := by ring
    _ = _ := by rw [h7, quad_root_sq_step plasticAlpha_cube]; ring

/-- Twenty-eighth-power identity $\alpha^{28} = 1 + 8(77\alpha^2 + 102\alpha + 58)$. -/
theorem plasticAlpha_pow_twenty_eight :
    plasticAlpha ^ 28 = 1 + 8 * (77 * plasticAlpha ^ 2 + 102 * plasticAlpha + 58) := by
  have h14 : plasticAlpha ^ 14 = 1 + 2 * 2 * (3 * plasticAlpha ^ 2 + 4 * plasticAlpha + 2) := by
    linear_combination plasticAlpha_pow_fourteen
  calc plasticAlpha ^ 28 = (plasticAlpha ^ 14) ^ 2 := by ring
    _ = _ := by rw [h14, quad_root_sq_step plasticAlpha_cube]; ring

/-- Fifty-sixth-power identity
$\alpha^{56} = 1 + 16(101137\alpha^2 + 133978\alpha + 76346)$. -/
theorem plasticAlpha_pow_fifty_six :
    plasticAlpha ^ 56 = 1 + 16 * (101137 * plasticAlpha ^ 2 + 133978 * plasticAlpha + 76346) := by
  have h28 : plasticAlpha ^ 28 =
      1 + 2 * 4 * (77 * plasticAlpha ^ 2 + 102 * plasticAlpha + 58) := by
    linear_combination plasticAlpha_pow_twenty_eight
  calc plasticAlpha ^ 56 = (plasticAlpha ^ 28) ^ 2 := by ring
    _ = _ := by rw [h28, quad_root_sq_step plasticAlpha_cube]; ring

/-- One-hundred-twelfth-power identity
$\alpha^{112} = 1 + 32(348972965593\alpha^2 + 462290754114\alpha + 263431897850)$. -/
theorem plasticAlpha_pow_one_hundred_twelve :
    plasticAlpha ^ 112 =
      1 + 32 *
        (348972965593 * plasticAlpha ^ 2 + 462290754114 * plasticAlpha + 263431897850) := by
  have h56 : plasticAlpha ^ 56 =
      1 + 2 * 8 * (101137 * plasticAlpha ^ 2 + 133978 * plasticAlpha + 76346) := by
    linear_combination plasticAlpha_pow_fifty_six
  calc plasticAlpha ^ 112 = (plasticAlpha ^ 56) ^ 2 := by ring
    _ = _ := by rw [h56, quad_root_sq_step plasticAlpha_cube]; ring

/-! ### Inductive Congruences for Non-Exceptional Residue Classes -/

private theorem padovan_seven_mul_mod_four (k : ℕ) :
    padovan (7 * k : ℕ) ≡ 1 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := padovan_add_eq (r := (7 * k + 2 : ℕ)) (s := 5) (by omega) (by decide)
    have hidx : ((7 * k + 2 : ℕ) : ℤ) + 5 = ((7 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have hr1 : ((7 * k + 2 : ℕ) : ℤ) - 1 = ((7 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : ((7 * k + 2 : ℕ) : ℤ) - 2 = ((7 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2] at hadd
    have hp4 : padovan (5 - 1) = 2 := by decide
    have hp3 : padovan (5 - 2) = 2 := by decide
    have hp2 : padovan (5 - 3) = 1 := by decide
    rw [hp4, hp3, hp2] at hadd
    have hrec : padovan (7 * k + 4 : ℕ) = padovan (7 * k + 2 : ℕ) + padovan (7 * k + 1 : ℕ) := by
      simpa [Nat.cast_add, add_assoc] using padovan_add_three (7 * k + 1 : ℕ)
    have hev : Even (padovan (7 * k + 4 : ℕ)) :=
      (even_padovan_iff (7 * k + 4)).mpr (Or.inr (Or.inl (by omega)))
    rcases hev with ⟨m, hm⟩
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    exact ⟨q - m, by linarith⟩

private theorem padovan_seven_mul_add_two_mod_four (k : ℕ) :
    padovan (7 * k + 2 : ℕ) ≡ 1 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := padovan_add_eq (r := (7 * k + 2 : ℕ)) (s := 7) (by omega) (by decide)
    have hidx : ((7 * k + 2 : ℕ) : ℤ) + 7 = ((7 * (k + 1) + 2 : ℕ) : ℤ) := by push_cast; ring
    have hr1 : ((7 * k + 2 : ℕ) : ℤ) - 1 = ((7 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : ((7 * k + 2 : ℕ) : ℤ) - 2 = ((7 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2] at hadd
    have hp6 : padovan (7 - 1) = 4 := by decide
    have hp5 : padovan (7 - 2) = 3 := by decide
    have hp4 : padovan (7 - 3) = 2 := by decide
    rw [hp6, hp5, hp4] at hadd
    have hnev : ¬ Even (padovan (7 * k : ℕ)) := by
      rw [even_padovan_iff]
      omega
    rcases Int.not_even_iff_odd.mp hnev with ⟨m, hm⟩
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    exact ⟨3 * q - padovan (7 * k + 1 : ℕ) - m - 1, by linarith⟩

private theorem padovan_fourteen_mul_add_one_mod_four (k : ℕ) :
    padovan (14 * k + 1 : ℕ) ≡ 1 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := padovan_add_eq (r := (14 * k + 2 : ℕ)) (s := 13) (by omega) (by decide)
    have hidx : ((14 * k + 2 : ℕ) : ℤ) + 13 = ((14 * (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr1 : ((14 * k + 2 : ℕ) : ℤ) - 1 = ((14 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : ((14 * k + 2 : ℕ) : ℤ) - 2 = ((14 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2] at hadd
    have hp12 : padovan (13 - 1) = 21 := by decide
    have hp11 : padovan (13 - 2) = 16 := by decide
    have hp10 : padovan (13 - 3) = 12 := by decide
    rw [hp12, hp11, hp10] at hadd
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    exact ⟨q - 5 * padovan (14 * k + 1 : ℕ) - 4 * padovan (14 * k + 2 : ℕ) -
      3 * padovan (14 * k : ℕ), by linarith⟩

private theorem padovan_twenty_eight_mul_add_eight_mod_sixteen (k : ℕ) :
    padovan (28 * k + 8 : ℕ) ≡ 7 [ZMOD 16] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := padovan_add_eq (r := (28 * k + 10 : ℕ)) (s := 26) (by omega) (by decide)
    have hidx : ((28 * k + 10 : ℕ) : ℤ) + 26 = ((28 * (k + 1) + 8 : ℕ) : ℤ) := by
      push_cast; ring
    have hr1 : ((28 * k + 10 : ℕ) : ℤ) - 1 = ((28 * k + 9 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : ((28 * k + 10 : ℕ) : ℤ) - 2 = ((28 * k + 8 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2] at hadd
    have hp25 : padovan (26 - 1) = 816 := by decide
    have hp24 : padovan (26 - 2) = 616 := by decide
    have hp23 : padovan (26 - 3) = 465 := by decide
    rw [hp25, hp24, hp23] at hadd
    have hval10 : padicValNat 2 (padovan (28 * k + 10 : ℕ)).natAbs = 2 := by
      rw [padicValNat_padovan]
      have hc1 : ¬((28 * k + 10) % 7 = 0 ∨ (28 * k + 10) % 7 = 1 ∨
          (28 * k + 10) % 7 = 2 ∨ (28 * k + 10) % 7 = 5) := by omega
      have hc2 : (28 * k + 10) % 7 = 3 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
      have hv : padicValNat 2 (28 * k + 10 + 4) = 1 :=
        padicValNat_two_of_dvd_not_dvd (e := 1) (by omega) (by omega)
      omega
    rcases two_pow_dvd_padovan_of_padicValNat_eq hval10 with ⟨q10, hq10⟩
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    exact ⟨q - 51 * padovan (28 * k + 9 : ℕ) - 154 * q10 - 29 * padovan (28 * k + 8 : ℕ),
      by linarith⟩

private theorem padovan_fifty_six_mul_add_twenty_two_mod_sixty_four (k : ℕ) :
    padovan (56 * k + 22 : ℕ) ≡ 31 [ZMOD 64] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := padovan_add_eq (r := (56 * k + 24 : ℕ)) (s := 54) (by omega) (by decide)
    have hidx : ((56 * k + 24 : ℕ) : ℤ) + 54 = ((56 * (k + 1) + 22 : ℕ) : ℤ) := by
      push_cast; ring
    have hr1 : ((56 * k + 24 : ℕ) : ℤ) - 1 = ((56 * k + 23 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : ((56 * k + 24 : ℕ) : ℤ) - 2 = ((56 * k + 22 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2] at hadd
    have hp53 : padovan (54 - 1) = 2143648 := by decide
    have hp52 : padovan (54 - 2) = 1618192 := by decide
    have hp51 : padovan (54 - 3) = 1221537 := by decide
    rw [hp53, hp52, hp51] at hadd
    have hnev23 : ¬ Even (padovan (56 * k + 23 : ℕ)) := by
      rw [even_padovan_iff]
      omega
    rcases Int.not_even_iff_odd.mp hnev23 with ⟨m23, hm23⟩
    have hval24 : padicValNat 2 (padovan (56 * k + 24 : ℕ)).natAbs = 3 := by
      rw [padicValNat_padovan]
      have hc1 : ¬((56 * k + 24) % 7 = 0 ∨ (56 * k + 24) % 7 = 1 ∨
          (56 * k + 24) % 7 = 2 ∨ (56 * k + 24) % 7 = 5) := by omega
      have hc2 : (56 * k + 24) % 7 = 3 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
      have hv : padicValNat 2 (56 * k + 24 + 4) = 2 :=
        padicValNat_two_of_dvd_not_dvd (e := 2) (by omega) (by omega)
      omega
    rcases two_pow_dvd_padovan_of_padicValNat_eq hval24 with ⟨q24, hq24⟩
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨q, hq⟩
    exact ⟨33 * q - 66989 * m23 - 202274 * q24 - 19086 * padovan (56 * k + 22 : ℕ) - 33510,
      by linarith⟩

/-! ### Non-Exceptional Exact Formula for $\nu_2(P_n + 1)$ -/

/-- Closed-form 2-adic valuation of $P_n + 1$ for all $n \in \mathbb{N}$ with
$n \not\equiv 50 \pmod{112}$. -/
theorem padicValNat_padovan_add_one {n : ℕ} (hn : n % 112 ≠ 50) :
    padicValNat 2 (padovan n + 1).natAbs =
      if n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 then 0
      else if n % 7 = 5 then padicValNat 2 (n + 9) + 1
      else if n % 14 = 0 ∨ n % 14 = 1 ∨ n % 14 = 2 ∨ n % 14 = 7 ∨ n % 14 = 9 then 1
      else if n % 28 = 8 then 3
      else if n % 56 = 22 then 5
      else padicValNat 2 (n + 6) + 4 := by
  by_cases hc1 : n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim]
    rcases (even_padovan_iff n).mpr hc1 with ⟨m, hm⟩
    have hmod : padovan n + 1 ≡ 1 * (2 : ℤ) ^ 0 [ZMOD (2 : ℤ) ^ 1] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-m, by linarith⟩
    exact padicValNat_two_natAbs_of_modEq odd_one hmod
  · rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim]
    by_cases hc2 : n % 7 = 5
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 9 = 7 * m := ⟨(n + 9) / 7, by omega⟩
      have hm0 : m ≠ 0 := by omega
      rw [hm, padicValNat_two_seven_mul]
      rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
      set t := padicValNat 2 m
      rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0] at hmk ⊢
        rcases hkodd with ⟨s, rfl⟩
        have hn14 : n = 12 + 14 * (n / 14) := by omega
        have hp := padovan_mod_four_add_fourteen_mul 12 (n / 14)
        have hcast : (12 : ℤ) + 14 * (n / 14 : ℕ) = (n : ℤ) := by exact_mod_cast hn14.symm
        rw [hcast] at hp
        have hp12 : padovan 12 = 21 := by decide
        rw [hp12] at hp
        have hmod : padovan n + 1 ≡ 1 * (2 : ℤ) ^ 1 [ZMOD (2 : ℤ) ^ 2] := by
          rw [Int.modEq_iff_dvd] at hp ⊢
          rcases hp with ⟨q, hq⟩
          exact ⟨q - 5, by linarith⟩
        exact padicValNat_two_natAbs_of_modEq odd_one hmod
      · have ht1 : 1 ≤ t := by omega
        have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + (-9) := by
          have h1 : (n : ℤ) + 9 = 7 * (m : ℤ) := by exact_mod_cast hm
          rw [hmk] at h1
          push_cast at h1
          linarith
        have hsh := padovan_shift_mod_pow_two (-9) hk1 ht1
        rw [← hn_eq] at hsh
        have hm9_7 : ¬((-9 : ℤ) % 7 = 1 ∨ (-9 : ℤ) % 7 = 2 ∨ (-9 : ℤ) % 7 = 4) := by decide
        have hpad_m9 : padovan (-9) = -1 := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ (hm9_7 h).elim, hpad_m9] at hsh
        have hmod : padovan n + 1 ≡ (k : ℤ) * (2 : ℤ) ^ (t + 1) [ZMOD (2 : ℤ) ^ (t + 2)] := by
          simpa using hsh.add_right 1
        have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
        exact padicValNat_two_natAbs_of_modEq hkodd_int hmod
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
      by_cases hc3 : n % 14 = 0 ∨ n % 14 = 1 ∨ n % 14 = 2 ∨ n % 14 = 7 ∨ n % 14 = 9
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hc3).elim]
        have hp1 : padovan n ≡ 1 [ZMOD 4] := by
          rcases hc3 with h | h | h | h | h
          · rw [show n = 7 * (n / 7) by omega]
            exact padovan_seven_mul_mod_four (n / 7)
          · rw [show n = 14 * (n / 14) + 1 by omega]
            exact padovan_fourteen_mul_add_one_mod_four (n / 14)
          · rw [show n = 7 * (n / 7) + 2 by omega]
            exact padovan_seven_mul_add_two_mod_four (n / 7)
          · rw [show n = 7 * (n / 7) by omega]
            exact padovan_seven_mul_mod_four (n / 7)
          · rw [show n = 7 * (n / 7) + 2 by omega]
            exact padovan_seven_mul_add_two_mod_four (n / 7)
        have hmod : padovan n + 1 ≡ 1 * (2 : ℤ) ^ 1 [ZMOD (2 : ℤ) ^ 2] := by
          simpa using hp1.add_right 1
        exact padicValNat_two_natAbs_of_modEq odd_one hmod
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc3 h).elim]
        by_cases hc4 : n % 28 = 8
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hc4).elim]
          have hp7 : padovan n ≡ 7 [ZMOD 16] := by
            rw [show n = 28 * (n / 28) + 8 by omega]
            exact padovan_twenty_eight_mul_add_eight_mod_sixteen (n / 28)
          have hmod : padovan n + 1 ≡ 1 * (2 : ℤ) ^ 3 [ZMOD (2 : ℤ) ^ 4] := by
            simpa using hp7.add_right 1
          exact padicValNat_two_natAbs_of_modEq odd_one hmod
        · rw [ite_eq_right_iff.mpr fun h ↦ (hc4 h).elim]
          by_cases hc5 : n % 56 = 22
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hc5).elim]
            have hp31 : padovan n ≡ 31 [ZMOD 64] := by
              rw [show n = 56 * (n / 56) + 22 by omega]
              exact padovan_fifty_six_mul_add_twenty_two_mod_sixty_four (n / 56)
            have hmod : padovan n + 1 ≡ 1 * (2 : ℤ) ^ 5 [ZMOD (2 : ℤ) ^ 6] := by
              simpa using hp31.add_right 1
            exact padicValNat_two_natAbs_of_modEq odd_one hmod
          · rw [ite_eq_right_iff.mpr fun h ↦ (hc5 h).elim]
            have hc6 : n % 112 = 106 := by omega
            obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 6 = 112 * m := ⟨(n + 6) / 112, by omega⟩
            have hm0 : m ≠ 0 := by omega
            rw [hm, padicValNat_two_one_hundred_twelve_mul hm0]
            rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, _, hkodd, hmk⟩
            set t := padicValNat 2 m
            have hrhs : t + 4 + 4 = t + 8 := by omega
            rw [hrhs]
            have hdvd := recSeq_shift_112_dvd (1, 1, 1) (-6) t k
            have hn_eq : (-6 : ℤ) + 112 * (2 : ℤ) ^ t * k = n := by
              have h1 : (n : ℤ) + 6 = 112 * (m : ℤ) := by exact_mod_cast hm
              rw [hmk] at h1
              push_cast at h1
              linarith
            rw [hn_eq] at hdvd
            have hp6 : recSeq (1, 1, 1) (-6) = -1 := by decide
            have hlin6 : 348972965593 * recSeq (1, 1, 1) (-6 + 2) +
                462290754114 * recSeq (1, 1, 1) (-6 + 1) +
                263431897850 * recSeq (1, 1, 1) (-6) = 8 * 24857357033 := by decide
            rw [hlin6, hp6, ← padovan_def] at hdvd
            rcases hdvd with ⟨q, hq⟩
            have hmod : padovan n + 1 ≡
                (24857357033 * (k : ℤ)) * (2 : ℤ) ^ (t + 8) [ZMOD (2 : ℤ) ^ (t + 9)] := by
              rw [Int.modEq_iff_dvd]
              refine ⟨-q, ?_⟩
              calc (24857357033 * (k : ℤ)) * (2 : ℤ) ^ (t + 8) - (padovan n + 1)
                  = -(padovan n - (-1) - (2 : ℤ) ^ (t + 5) * k * (8 * 24857357033)) := by ring
                _ = -((2 : ℤ) ^ (t + 9) * q) := by rw [hq]
                _ = (2 : ℤ) ^ (t + 9) * (-q) := by ring
            have hkodd_int : Odd (24857357033 * (k : ℤ)) :=
              Odd.mul (by decide) (by exact_mod_cast hkodd)
            exact padicValNat_two_natAbs_of_modEq hkodd_int hmod

/-! ### Exceptional Residue Class $n \equiv 50 \pmod{112}$ and Optimal Bound -/

/-- Exact dyadic shift valuation $\nu_2(P_{j + 112 \cdot 2^t k} - P_j) = t + 8$ for every
$j \equiv 50 \pmod{112}$, $t \ge 0$, and odd $k$. -/
theorem padovan_shift_112_val_of_mod_50 {j : ℕ} (hj : j % 112 = 50) (t : ℕ) {k : ℕ}
    (hk : Odd k) :
    padicValNat 2 (padovan (j + 112 * 2 ^ t * k : ℕ) - padovan j).natAbs = t + 8 := by
  have hdvd := recSeq_shift_112_dvd (1, 1, 1) j t k
  have hidx : (j : ℤ) + 112 * (2 : ℤ) ^ t * k = ((j + 112 * 2 ^ t * k : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx, ← padovan_def, ← padovan_def, ← padovan_def, ← padovan_def] at hdvd
  set s : ℕ := 2 * (j / 112)
  have hj0 : (j : ℤ) = 50 + 56 * (s : ℤ) := by dsimp only [s]; omega
  have hj1 : (j : ℤ) + 1 = 51 + 56 * (s : ℤ) := by dsimp only [s]; omega
  have hj2 : (j : ℤ) + 2 = 52 + 56 * (s : ℤ) := by dsimp only [s]; omega
  have hp0 : padovan j ≡ padovan 50 [ZMOD 16] := by
    simpa [← hj0] using padovan_mod_sixteen_add_fifty_six_mul 50 s
  have hp1 : padovan ((j : ℤ) + 1) ≡ padovan 51 [ZMOD 16] := by
    simpa [← hj1] using padovan_mod_sixteen_add_fifty_six_mul 51 s
  have hp2 : padovan ((j : ℤ) + 2) ≡ padovan 52 [ZMOD 16] := by
    simpa [← hj2] using padovan_mod_sixteen_add_fifty_six_mul 52 s
  set Mj : ℤ := 348972965593 * padovan ((j : ℤ) + 2) +
    462290754114 * padovan ((j : ℤ) + 1) + 263431897850 * padovan j
  set M50 : ℤ := 348972965593 * padovan 52 + 462290754114 * padovan 51 +
    263431897850 * padovan 50
  have hMmod : Mj ≡ M50 [ZMOD 16] :=
    ((hp2.mul_left 348972965593).add (hp1.mul_left 462290754114)).add
      (hp0.mul_left 263431897850)
  have hM50 : M50 ≡ 8 [ZMOD 16] := by
    dsimp only [M50]
    decide
  have hMj8 : Mj ≡ 8 [ZMOD 16] := hMmod.trans hM50
  rw [Int.modEq_iff_dvd] at hMj8
  rcases hMj8 with ⟨r, hr⟩
  have hMj_eq : Mj = 8 * (1 - 2 * r) := by linarith
  rcases hdvd with ⟨q, hq⟩
  change (padovan (j + 112 * 2 ^ t * k : ℕ) - padovan j) - (2 : ℤ) ^ (t + 5) * k * Mj =
    (2 : ℤ) ^ (t + 9) * q at hq
  rw [hMj_eq] at hq
  have hmod : padovan (j + 112 * 2 ^ t * k : ℕ) - padovan j ≡
      ((k : ℤ) * (1 - 2 * r)) * (2 : ℤ) ^ (t + 8) [ZMOD (2 : ℤ) ^ (t + 9)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-q, ?_⟩
    calc ((k : ℤ) * (1 - 2 * r)) * (2 : ℤ) ^ (t + 8) -
          (padovan (j + 112 * 2 ^ t * k : ℕ) - padovan j)
        = -((padovan (j + 112 * 2 ^ t * k : ℕ) - padovan j) -
            (2 : ℤ) ^ (t + 5) * k * (8 * (1 - 2 * r))) := by ring
      _ = -((2 : ℤ) ^ (t + 9) * q) := by rw [hq]
      _ = (2 : ℤ) ^ (t + 9) * (-q) := by ring
  have hodd_factor : Odd ((k : ℤ) * (1 - 2 * r)) :=
    Odd.mul (by exact_mod_cast hk) ⟨-r, by ring⟩
  exact padicValNat_two_natAbs_of_modEq hodd_factor hmod

/-- Initial valuation $\nu_2(P_{50} + 1) = \nu_2(922112) = 9$ at the base index $n_0 = 50$. -/
theorem padicValNat_padovan_fifty_add_one :
    padicValNat 2 (padovan 50 + 1).natAbs = 9 := by
  have hp50 : (padovan 50 + 1).natAbs = 922112 := by decide
  rw [hp50]
  exact padicValNat_two_of_dvd_not_dvd (by decide) (by decide)

private theorem natAbs_sub_comm_int (x y : ℤ) : (x - y).natAbs = (y - x).natAbs := by
  rw [← Int.natAbs_neg]
  exact congrArg Int.natAbs (by ring)

private def fastMatPowFuel :
    ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ →
      (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, M, _, _ => (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M)
  | fuel + 1, M, A, n =>
    if n = 0 then (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M)
    else
      let half := fastMatPowFuel fuel M (mat3MulMod M A A) (n / 2)
      if n % 2 = 0 then half else mat3MulMod M A half

private theorem toZModMatrix_fastMatPowFuel {fuel M : ℕ}
    (A : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) {n : ℕ} (hn : n < 2 ^ fuel) :
    toZModMatrix M (fastMatPowFuel fuel M A n) = toZModMatrix M A ^ n := by
  induction fuel generalizing A n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rw [fastMatPowFuel, pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact Nat.cast_zero | exact (ZMod.natCast_mod 1 M).trans Nat.cast_one
  | succ fuel ih =>
    rw [fastMatPowFuel]
    split_ifs with hn0 hn2
    · subst hn0
      rw [pow_zero]
      ext i j
      fin_cases i <;> fin_cases j <;>
        first | exact Nat.cast_zero | exact (ZMod.natCast_mod 1 M).trans Nat.cast_one
    · rw [ih _ (by omega), toZModMatrix_mat3MulMod, ← pow_two, ← pow_mul, mul_comm 2,
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn2)]
    · rw [toZModMatrix_mat3MulMod, ih _ (by omega), toZModMatrix_mat3MulMod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 1
      omega

private def tupleRow0AddOneMod (M : ℕ) (P : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (a00, a01, a02, _, _, _, _, _, _) := P
  (a00 + a01 + a02 + 1) % M

private theorem padovan_add_one_zmod_of_toZModMatrix {M n : ℕ}
    {P : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hP : toZModMatrix M P = toZModMatrix M (0, 1, 0, 0, 0, 1, 1, 1, 0) ^ n) :
    (padovan n + 1 : ZMod M) = ((tupleRow0AddOneMod M P : ℕ) : ZMod M) := by
  rw [padovan_zmod_eq_fastMatPowMod]
  rw [← toZModMatrix_fastMatPowMod] at hP
  rcases hQ : fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n with
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩
  rw [hQ] at hP
  rcases P with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  have h00 : (a00 : ZMod M) = (b00 : ZMod M) := congrArg (fun X ↦ X 0 0) hP
  have h01 : (a01 : ZMod M) = (b01 : ZMod M) := congrArg (fun X ↦ X 0 1) hP
  have h02 : (a02 : ZMod M) = (b02 : ZMod M) := congrArg (fun X ↦ X 0 2) hP
  unfold tupleRow0AddOneMod
  dsimp only
  rw [ZMod.natCast_mod]
  push_cast
  rw [h00, h01, h02]

private theorem padovan_add_one_natAbs_mod_of_zmod {M n r : ℕ} (hr : r < M)
    (hzmod : (padovan n + 1 : ZMod M) = ((r : ℕ) : ZMod M)) :
    (padovan n + 1).natAbs % M = r := by
  have hpos : 0 ≤ padovan n + 1 := by linarith [two_le_padovan_add_one n]
  have hcast : (((padovan n + 1).natAbs : ℕ) : ZMod M) = (padovan n + 1 : ZMod M) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos, Int.cast_add, Int.cast_one]
  rw [← hcast] at hzmod
  have hmodeq : (padovan n + 1).natAbs ≡ r [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hzmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmodeq
  exact hmodeq

private theorem padovan_opt_add_one_mod :
    (padovan (919832845308882 : ℕ) + 1).natAbs % 2 ^ 57 = 2 ^ 56 := by
  refine padovan_add_one_natAbs_mod_of_zmod (by decide) ?_
  have hP : toZModMatrix (2 ^ 57)
      (fastMatPowFuel 50 (2 ^ 57) (0, 1, 0, 0, 0, 1, 1, 1, 0) 919832845308882) =
      toZModMatrix (2 ^ 57) (0, 1, 0, 0, 0, 1, 1, 1, 0) ^ 919832845308882 :=
    toZModMatrix_fastMatPowFuel _ (by decide)
  rw [padovan_add_one_zmod_of_toZModMatrix hP]
  have hrem : tupleRow0AddOneMod (2 ^ 57)
      (fastMatPowFuel 50 (2 ^ 57) (0, 1, 0, 0, 0, 1, 1, 1, 0) 919832845308882) = 2 ^ 56 := by
    decide
  rw [hrem]

/-- Exact 2-adic valuation $\nu_2(P_{919832845308882} + 1) = 56$ at the optimal index below
$2.3 \times 10^{15}$. -/
theorem padicValNat_padovan_add_one_opt :
    padicValNat 2 (padovan 919832845308882 + 1).natAbs = 56 := by
  rw [← Nat.cast_ofNat (n := 919832845308882)]
  set x : ℕ := (padovan (919832845308882 : ℕ) + 1).natAbs
  have hrem : x % 2 ^ 57 = 2 ^ 56 := padovan_opt_add_one_mod
  have hx_eq : x = 2 ^ 56 * (2 * (x / 2 ^ 57) + 1) := by
    have hdiv := Nat.div_add_mod x (2 ^ 57)
    rw [hrem] at hdiv
    linarith
  apply padicValNat_two_of_dvd_not_dvd
  · exact ⟨2 * (x / 2 ^ 57) + 1, hx_eq⟩
  · intro hdvd
    have h0 : x % 2 ^ 57 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hrem] at h0
    norm_num at h0

/-- For every $n \in \mathbb{N}$ with $n \equiv 50 \pmod{112}$ and $n < 2.3 \times 10^{15}$
(i.e. $n < 2300000000000000$), $\nu_2(P_n + 1) \le 56$. -/
theorem padicValNat_padovan_add_one_le_of_mod_50_nat {n : ℕ}
    (hn_mod : n % 112 = 50) (hn_lt : n < 2300000000000000) :
    padicValNat 2 (padovan n + 1).natAbs ≤ 56 := by
  rcases eq_or_ne n 919832845308882 with rfl | hne
  · rw [Nat.cast_ofNat]
    exact padicValNat_padovan_add_one_opt.le
  · set n₀ : ℕ := 919832845308882 with hn₀_def
    set a : ℕ := min n n₀
    set b : ℕ := max n n₀
    have hn0_mod : n₀ % 112 = 50 := by decide
    have hn0_lt : n₀ < 2300000000000000 := by decide
    have ha_mod : a % 112 = 50 := by
      rcases min_cases n n₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [a, h, hn_mod, hn0_mod]
    have hb_mod : b % 112 = 50 := by
      rcases max_cases n n₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [b, h, hn_mod, hn0_mod]
    have hab_lt : a < b := by
      dsimp only [a, b]
      omega
    have hb_lt : b < 2300000000000000 := by
      dsimp only [b]
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b - a = 112 * m := ⟨(b - a) / 112, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have hm_bound : m < 2 ^ 45 := by
      have hcap : 2300000000000000 < 112 * 2 ^ 45 := by decide
      omega
    rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
    set t := padicValNat 2 m
    have ht_le : t ≤ 44 := by
      by_contra ht_gt
      have ht45 : 45 ≤ t := by omega
      have hpow : 2 ^ 45 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht45
      have hle_m : 2 ^ t ≤ m := by
        rw [hmk]
        exact Nat.le_mul_of_pos_right (2 ^ t) hk1
      omega
    have hb_eq : b = a + 112 * 2 ^ t * k := by
      have hba : b = a + (b - a) := by omega
      rw [hba, hm, hmk]
      ring
    have hval_diff : padicValNat 2 (padovan n - padovan n₀).natAbs = t + 8 := by
      have habs_eq : (padovan n - padovan n₀).natAbs = (padovan b - padovan a).natAbs := by
        rcases le_total n n₀ with hle | hle
        · have ha : a = n := min_eq_left hle
          have hb : b = n₀ := max_eq_right hle
          rw [ha, hb]
          exact natAbs_sub_comm_int (padovan n) (padovan n₀)
        · have ha : a = n₀ := min_eq_right hle
          have hb : b = n := max_eq_left hle
          rw [ha, hb]
      rw [habs_eq, hb_eq]
      exact padovan_shift_112_val_of_mod_50 ha_mod t hkodd
    have hndvd_diff : ¬ (2 ^ 53 ∣ (padovan n - padovan n₀).natAbs) := by
      intro hdvd53
      set d : ℕ := (padovan n - padovan n₀).natAbs
      have hd0 : d ≠ 0 := by
        intro hz
        have hv0 : padicValNat 2 d = 0 := by simp [hz, Nat.padicValNat_def]
        omega
      rcases exists_eq_two_pow_mul_odd hd0 with ⟨q, _, hqodd, hdq⟩
      rw [hval_diff] at hdq
      rcases hdvd53 with ⟨r, hr⟩
      have hexp : 53 = (t + 8) + (44 - t) + 1 := by omega
      have heq : 2 ^ (t + 8) * q = 2 ^ (t + 8) * (2 * (2 ^ (44 - t) * r)) := by
        calc 2 ^ (t + 8) * q = d := hdq.symm
          _ = 2 ^ 53 * r := hr
          _ = 2 ^ ((t + 8) + (44 - t) + 1) * r := by rw [hexp]
          _ = 2 ^ (t + 8) * (2 * (2 ^ (44 - t) * r)) := by ring
      have hq_even : q = 2 * (2 ^ (44 - t) * r) :=
        mul_left_cancel₀ (pow_ne_zero (t + 8) (by decide)) heq
      rcases hqodd with ⟨s, rfl⟩
      omega
    have hdvd_opt : ((2 ^ 53 : ℕ) : ℤ) ∣ padovan n₀ + 1 := by
      have hrem : (padovan n₀ + 1).natAbs % 2 ^ 57 = 2 ^ 56 := by
        rw [hn₀_def]
        exact padovan_opt_add_one_mod
      have hdiv := Nat.div_add_mod (padovan n₀ + 1).natAbs (2 ^ 57)
      rw [hrem] at hdiv
      have hdvd_nat : 2 ^ 53 ∣ (padovan n₀ + 1).natAbs :=
        ⟨16 * ((padovan n₀ + 1).natAbs / 2 ^ 57) + 8, by linarith⟩
      exact Int.ofNat_dvd_left.mpr hdvd_nat
    by_contra hgt
    have hv53 : 53 ≤ padicValNat 2 (padovan n + 1).natAbs := by omega
    have hxn0 : (padovan n + 1).natAbs ≠ 0 := by
      have h2 := two_le_padovan_add_one n
      omega
    rcases exists_eq_two_pow_mul_odd hxn0 with ⟨qn, _, _, hxn_eq⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ, padicValNat 2 (padovan n + 1).natAbs = 53 + u :=
      ⟨padicValNat 2 (padovan n + 1).natAbs - 53, by omega⟩
    have hdvd_n_nat : 2 ^ 53 ∣ (padovan n + 1).natAbs := by
      refine ⟨2 ^ u * qn, ?_⟩
      rw [hu, pow_add] at hxn_eq
      linarith
    have hdvd_n : ((2 ^ 53 : ℕ) : ℤ) ∣ padovan n + 1 := Int.ofNat_dvd_left.mpr hdvd_n_nat
    have hdvd_sub : ((2 ^ 53 : ℕ) : ℤ) ∣ padovan n - padovan n₀ := by
      have hsub := dvd_sub hdvd_n hdvd_opt
      simpa using hsub
    exact hndvd_diff (Int.ofNat_dvd_left.mp hdvd_sub)

/-- For every $n \in \mathbb{N}$ with $n \equiv 50 \pmod{112}$ and $n < 2.3 \times 10^{15}$,
$\nu_2(P_n + 1) \le 56$. -/
theorem padicValNat_padovan_add_one_le_of_mod_50 {n : ℕ}
    (hn_mod : n % 112 = 50) (hn_lt : (n : ℝ) < 2.3 * (10 : ℝ) ^ 15) :
    padicValNat 2 (padovan n + 1).natAbs ≤ 56 := by
  have hrhs : (2.3 : ℝ) * (10 : ℝ) ^ 15 = ((2300000000000000 : ℕ) : ℝ) := by norm_num
  rw [hrhs] at hn_lt
  exact padicValNat_padovan_add_one_le_of_mod_50_nat hn_mod (Nat.cast_lt.mp hn_lt)

/-! ### 2-Adic Zero Approximation Modulo $2^{100}$ -/

/-- Index decomposition $50 + 7 \cdot 2^4 \cdot 1024997913023633590925131382 =
114799766258646962183614714834$ for the 2-adic zero approximation of $P_n + 1$. -/
theorem padovan_twoAdicZero_index_eq :
    50 + 7 * 2 ^ 4 * 1024997913023633590925131382 =
      114799766258646962183614714834 := by
  decide

private def padovanMatPowTwo34Mod100 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (484464236389171174022003957456,
   1122415158845269514917514178684,
   959427470266757374891578425845,
   959427470266757374891578425845,
   176241106427699147416879177925,
   1122415158845269514917514178684,
   1122415158845269514917514178684,
   814192028883797488312389399153,
   176241106427699147416879177925)

private theorem padovanMatPowTwo34Mod100_eq :
    fastMatPowFuel 35 (2 ^ 100) (0, 1, 0, 0, 0, 1, 1, 1, 0) (2 ^ 34) =
      padovanMatPowTwo34Mod100 := by
  refine Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide)
    (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide)
      (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))))))

private def padovanMatPowTwo68Mod100 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (441654331369435639732267429464,
   679564483897656300614887469905,
   889889080429636410004786064041,
   889889080429636410004786064041,
   63892811570842648240350288129,
   679564483897656300614887469905,
   679564483897656300614887469905,
   301802964099063309122970328570,
   63892811570842648240350288129)

private theorem padovanMatPowTwo68Mod100_eq :
    fastMatPowFuel 35 (2 ^ 100) padovanMatPowTwo34Mod100 (2 ^ 34) =
      padovanMatPowTwo68Mod100 := by
  refine Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide)
    (Prod.ext (by decide) (Prod.ext (by decide) (Prod.ext (by decide)
      (Prod.ext (by decide) (Prod.ext (by decide) (by decide))))))))

private theorem padovan_twoAdicZero_nat_zmod :
    (padovan (114799766258646962183614714834 : ℕ) + 1 : ZMod (2 ^ 100)) = 0 := by
  set n₀ : ℕ := 114799766258646962183614714834
  set r₀ : ℕ := n₀ % 2 ^ 34
  set r₁ : ℕ := (n₀ / 2 ^ 34) % 2 ^ 34
  set r₂ : ℕ := n₀ / 2 ^ 68
  set P : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    mat3MulMod (2 ^ 100)
      (fastMatPowFuel 34 (2 ^ 100) (0, 1, 0, 0, 0, 1, 1, 1, 0) r₀)
      (mat3MulMod (2 ^ 100)
        (fastMatPowFuel 34 (2 ^ 100) padovanMatPowTwo34Mod100 r₁)
        (fastMatPowFuel 34 (2 ^ 100) padovanMatPowTwo68Mod100 r₂))
  have hB34 : toZModMatrix (2 ^ 100) padovanMatPowTwo34Mod100 =
      toZModMatrix (2 ^ 100) (0, 1, 0, 0, 0, 1, 1, 1, 0) ^ (2 ^ 34) := by
    rw [← padovanMatPowTwo34Mod100_eq, toZModMatrix_fastMatPowFuel _ (by decide)]
  have hB68 : toZModMatrix (2 ^ 100) padovanMatPowTwo68Mod100 =
      toZModMatrix (2 ^ 100) (0, 1, 0, 0, 0, 1, 1, 1, 0) ^ (2 ^ 68) := by
    rw [← padovanMatPowTwo68Mod100_eq, toZModMatrix_fastMatPowFuel _ (by decide),
      hB34, ← pow_mul]
    rfl
  have hP : toZModMatrix (2 ^ 100) P =
      toZModMatrix (2 ^ 100) (0, 1, 0, 0, 0, 1, 1, 1, 0) ^ n₀ := by
    dsimp only [P]
    rw [toZModMatrix_mat3MulMod, toZModMatrix_mat3MulMod,
      toZModMatrix_fastMatPowFuel _ (by decide),
      toZModMatrix_fastMatPowFuel _ (by decide),
      toZModMatrix_fastMatPowFuel _ (by decide),
      hB34, hB68, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    decide
  rw [padovan_add_one_zmod_of_toZModMatrix hP]
  have hrem : tupleRow0AddOneMod (2 ^ 100) P = 0 := by decide
  rw [hrem, Nat.cast_zero]

/-- Computational verification that
$P_{114799766258646962183614714834} + 1 \equiv 0 \pmod{2^{100}}$ in `ZMod (2 ^ 100)`. -/
theorem padovan_twoAdicZero_approx_mod :
    (padovan 114799766258646962183614714834 + 1 : ZMod (2 ^ 100)) = 0 := by
  rw [← Nat.cast_ofNat (n := 114799766258646962183614714834)]
  exact padovan_twoAdicZero_nat_zmod

/-- The 2-adic valuation of $P_{114799766258646962183614714834} + 1$ is at least $100$. -/
theorem hundred_le_padicValNat_padovan_twoAdicZero_approx :
    100 ≤ padicValNat 2 (padovan 114799766258646962183614714834 + 1).natAbs := by
  rw [← Nat.cast_ofNat (n := 114799766258646962183614714834)]
  have hmod : (padovan (114799766258646962183614714834 : ℕ) + 1).natAbs % 2 ^ 100 = 0 := by
    refine padovan_add_one_natAbs_mod_of_zmod (by decide) ?_
    rw [Nat.cast_zero]
    exact padovan_twoAdicZero_nat_zmod
  set x : ℕ := (padovan (114799766258646962183614714834 : ℕ) + 1).natAbs
  have hdvd : 2 ^ 100 ∣ x := Nat.dvd_of_mod_eq_zero hmod
  have hx0 : x ≠ 0 := by
    have h2 := two_le_padovan_add_one 114799766258646962183614714834
    dsimp only [x]
    omega
  rcases exists_eq_two_pow_mul_odd hx0 with ⟨q, _, hqodd, hxq⟩
  set v := padicValNat 2 x
  by_contra hlt
  have hv99 : v ≤ 99 := by omega
  rcases hdvd with ⟨r, hr⟩
  have hexp : 100 = v + (99 - v) + 1 := by omega
  have heq : 2 ^ v * q = 2 ^ v * (2 * (2 ^ (99 - v) * r)) := by
    calc 2 ^ v * q = x := hxq.symm
      _ = 2 ^ 100 * r := hr
      _ = 2 ^ (v + (99 - v) + 1) * r := by rw [hexp]
      _ = 2 ^ v * (2 * (2 ^ (99 - v) * r)) := by ring
  have hq_even : q = 2 * (2 ^ (99 - v) * r) :=
    mul_left_cancel₀ (pow_ne_zero v (by decide)) heq
  rcases hqodd with ⟨s, rfl⟩
  omega

end Papers.arxiv_2605_23084
