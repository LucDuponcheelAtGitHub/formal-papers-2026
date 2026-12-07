module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven J. Miller, Dimitrios Nikolakopoulos,
   Anitha Srinivasan, "Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation",
   arXiv:2605.19083 (v2), https://arxiv.org/abs/2605.19083. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Int.Fib.Lemmas
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2605_19083.Solutions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalized Coordinate Sums and GCD Structure (`arxiv-2605.19083`)

Formalization of Section 3 (`k = 3` and `k = 4`) and Theorem 1.2
from Steven J. Miller, Dimitrios Nikolakopoulos, and Anitha Srinivasan, *"Fibonacci Numbers and
Vieta Jumping for a Rational Diophantine Equation"* (`arXiv:2605.19083v2`,
`FibNumbVietaJumpRatDiophEq_MNS_v10.tex`, lines 170–184 and 591–874), under standard Lean axioms.

## Main declarations

* `normalizedSum`, `normalizedSum_def`, `normalizedSum_apply`, `normalizedSum_comm`,
  `normalizedSum_eq_intQuot`, `normalizedSum_eq_intQuot_of_mem_ratRecipSumSet`: normalized
  coordinate sum `((a : ℚ) + b) / (Int.gcd a b : ℚ) ^ 2` and integer-quotient bridge.
* `intFib_two_mul_sub_one`, `lucas_intCast_eq_intFib_sub_add_add`, `intFib_four_mul_sub_one`,
  `intFib_four_mul_sub_three`, `vietaSeqThree_two_mul_eq`, `vietaSeqThree_two_mul_sub_one_eq`,
  `coprime_lucas_succ`, `gcd_vietaSeqThree_two_mul_sub_one`, `gcd_vietaSeqThree_two_mul`,
  `vietaSeqThree_succ_eq_mul_gcd`, `normalizedSum_vietaSeqThree_two_mul`,
  `normalizedSum_vietaSeqThree_two_mul_sub_one`, `normalizedSum_and_intQuot_vietaSeqThree`:
  Fibonacci–Lucas factorizations, consecutive GCDs, and `k = 3` normalized sums `{1, 5}`.
* `lucasEvenFour`, `lucasOddFour`, `one_le_lucasEvenFour`, `one_le_lucasOddFour`,
  `coe_lucasEvenFour_eq`, `coe_lucasOddFour_eq`, `vietaSeqFour_two_mul_eq`,
  `vietaSeqFour_two_mul_add_one_eq`, `coprime_lucasEvenFour_succ`, `coprime_lucasOddFour_succ`,
  `gcd_vietaSeqFour_two_mul`, `coe_gcd_vietaSeqFour_two_mul`, `gcd_vietaSeqFour_two_mul_sub_one`,
  `coe_gcd_vietaSeqFour_two_mul_sub_one`, `vietaSeqFour_succ_eq_mul_gcd`,
  `normalizedSum_vietaSeqFour_two_mul`, `normalizedSum_vietaSeqFour_two_mul_sub_one`,
  `normalizedSum_and_intQuot_vietaSeqFour`: companion recurrences, real closed forms, consecutive
  GCDs, and `k = 4` normalized sums `{2, 3}`.
* `normalizedSum_theorem`, `intQuot_normalizedSum_theorem`, `normalizedSum_image_three`,
  `normalizedSum_image_four`, `normalizedSum_iUnion_image_eq`, `intQuot_image_three`,
  `intQuot_image_four`, `intQuot_iUnion_image_eq`: complete normalized-sum classification and
  exact value-set attainment `{1, 2, 3, 5}`.

## Source correspondence

* `FibNumbVietaJumpRatDiophEq_MNS_v10.tex` (`arXiv:2605.19083v2`):
  - Normalized sum  and
    (lines 170–184 and 858–873): `normalizedSum`, `normalizedSum_eq_intQuot_of_mem_ratRecipSumSet`,
    `normalizedSum_theorem`, `intQuot_normalizedSum_theorem`, `normalizedSum_image_three`,
    `normalizedSum_image_four`, `normalizedSum_iUnion_image_eq`, `intQuot_image_three`,
    `intQuot_image_four`, `intQuot_iUnion_image_eq`.
  - Subsection 3.1 (, , , ,
    , lines 594–781): `intFib_two_mul_sub_one`,
    `lucas_intCast_eq_intFib_sub_add_add`, `intFib_four_mul_sub_one`, `intFib_four_mul_sub_three`,
    `vietaSeqThree_two_mul_eq`, `vietaSeqThree_two_mul_sub_one_eq`,
    `gcd_vietaSeqThree_two_mul_sub_one`, `gcd_vietaSeqThree_two_mul`,
    `vietaSeqThree_succ_eq_mul_gcd`, `normalizedSum_vietaSeqThree_two_mul`,
    `normalizedSum_vietaSeqThree_two_mul_sub_one`, `normalizedSum_and_intQuot_vietaSeqThree`.
  - Subsection 3.2 (, , , ,
    , lines 783–854): `lucasEvenFour`, `lucasOddFour`, `coe_lucasEvenFour_eq`,
    `coe_lucasOddFour_eq`, `gcd_vietaSeqFour_two_mul`, `coe_gcd_vietaSeqFour_two_mul`,
    `gcd_vietaSeqFour_two_mul_sub_one`, `coe_gcd_vietaSeqFour_two_mul_sub_one`,
    `vietaSeqFour_succ_eq_mul_gcd`, `normalizedSum_vietaSeqFour_two_mul`,
    `normalizedSum_vietaSeqFour_two_mul_sub_one`, `normalizedSum_and_intQuot_vietaSeqFour`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19083

/-! ### Normalized sum API -/

/-- Normalized coordinate sum `(a + b) / gcd(a, b) ^ 2` in `ℚ`. -/
def normalizedSum (a b : ℤ) : ℚ :=
  ((a : ℚ) + (b : ℚ)) / (Int.gcd a b : ℚ) ^ 2

/-- Definitional equality for `normalizedSum`. -/
theorem normalizedSum_def (a b : ℤ) :
    normalizedSum a b = ((a : ℚ) + (b : ℚ)) / (Int.gcd a b : ℚ) ^ 2 :=
  rfl

/-- Evaluation rule for `normalizedSum`. -/
@[simp, grind =]
theorem normalizedSum_apply (a b : ℤ) :
    normalizedSum a b = ((a : ℚ) + (b : ℚ)) / (Int.gcd a b : ℚ) ^ 2 :=
  rfl

/-- Symmetry of `normalizedSum` in its two arguments. -/
theorem normalizedSum_comm (a b : ℤ) : normalizedSum a b = normalizedSum b a := by
  simp only [normalizedSum_apply, add_comm, Int.gcd_comm]

/-- When `(Int.gcd a b) ^ 2` divides `a + b` and `(a, b) ≠ (0, 0)`, `normalizedSum a b` equals
the cast of the integer quotient `(a + b) / (Int.gcd a b : ℤ) ^ 2`. -/
theorem normalizedSum_eq_intQuot {a b : ℤ} (hdvd : ((Int.gcd a b : ℤ) ^ 2) ∣ (a + b))
    (hne : a ≠ 0 ∨ b ≠ 0) :
    normalizedSum a b = (((a + b) / (Int.gcd a b : ℤ) ^ 2 : ℤ) : ℚ) := by
  have hgcd_ne : Int.gcd a b ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    rcases hne with ha | hb <;> [exact ha h0.1; exact hb h0.2]
  have hden_ne : ((Int.gcd a b : ℚ) ^ 2) ≠ 0 := by positivity
  have hmulq : (((a + b) / (Int.gcd a b : ℤ) ^ 2 : ℤ) : ℚ) * (Int.gcd a b : ℚ) ^ 2 =
      (a : ℚ) + (b : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel hdvd
  rw [normalizedSum_apply, div_eq_iff hden_ne]
  exact hmulq.symm

/-- For every solution `(a, b) ∈ ratRecipSumSet k`, `normalizedSum a b` equals the cast of the
integer quotient `(a + b) / (Int.gcd a b : ℤ) ^ 2`. -/
theorem normalizedSum_eq_intQuot_of_mem_ratRecipSumSet {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) :
    normalizedSum a b = (((a + b) / (Int.gcd a b : ℤ) ^ 2 : ℤ) : ℚ) :=
  normalizedSum_eq_intQuot (gcd_sq_dvd_add_of_mem_ratRecipSumSet h)
    (Or.inl (pos_fst_of_mem_ratRecipSumSet h).ne')

private theorem intQuot_eq_of_normalizedSum_eq {a b c : ℤ}
    (hdvd : ((Int.gcd a b : ℤ) ^ 2) ∣ (a + b)) (hne : a ≠ 0 ∨ b ≠ 0)
    (h : normalizedSum a b = (c : ℚ)) :
    (a + b) / (Int.gcd a b : ℤ) ^ 2 = c := by
  apply Int.cast_injective (α := ℚ)
  rw [← normalizedSum_eq_intQuot hdvd hne, h]

private theorem normalizedSum_factor_reduction {a b d0 d1 d2 : ℤ} (hd1 : 0 < d1)
    (ha : a = d0 * d1) (hb : b = d1 * d2) (hg : (Int.gcd a b : ℤ) = d1) :
    normalizedSum a b = ((d0 : ℚ) + (d2 : ℚ)) / (d1 : ℚ) := by
  have hd1q : (d1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd1.ne'
  have hgq : (Int.gcd a b : ℚ) = (d1 : ℚ) := by exact_mod_cast hg
  have hnum : (a : ℚ) + (b : ℚ) = ((d0 : ℚ) + (d2 : ℚ)) * (d1 : ℚ) := by
    rw [ha, hb]; push_cast; ring
  rw [normalizedSum_apply, hgq, hnum, sq, mul_div_mul_right _ _ hd1q]

/-! ### Subsection 3.1: Analysis for `k = 3` -/

/-- Fibonacci odd-index identity `F_{2n - 1} = F_n ^ 2 + F_{n - 1} ^ 2` for all `n : ℤ`. -/
theorem intFib_two_mul_sub_one (n : ℤ) :
    Int.fib (2 * n - 1) = Int.fib n ^ 2 + Int.fib (n - 1) ^ 2 := by
  have h := Int.fib_two_mul_add_one (n - 1)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by ring, sub_add_cancel] at h
  exact h

/-- Expression of the companion Lucas number `Nat.lucas n` as `F_{n - 1} + F_{n + 1}`. -/
theorem lucas_intCast_eq_intFib_sub_add_add (n : ℕ) :
    (Nat.lucas n : ℤ) = Int.fib ((n : ℤ) - 1) + Int.fib ((n : ℤ) + 1) := by
  cases n with
  | zero => norm_num [Nat.lucas_zero]
  | succ m =>
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.lucas_succ_eq_fib_add_fib_add_two m)
    push_cast at h
    rw [← Int.fib_natCast m, ← Int.fib_natCast (m + 2)] at h
    push_cast [add_sub_cancel_right]
    exact h

private theorem cassini_two_mul (k : ℕ) :
    Int.fib (2 * (k : ℤ) + 1) * Int.fib (2 * (k : ℤ) - 1) - Int.fib (2 * (k : ℤ)) ^ 2 = 1 := by
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (2 * (k : ℤ))
  have hpow : (-1 : ℤ) ^ (2 * (k : ℤ)).natAbs = 1 := by
    have : (2 * (k : ℤ)).natAbs = 2 * k := by omega
    rw [this, pow_mul]; norm_num
  rwa [hpow] at hc

/-- Fibonacci–Lucas factorization `F_{4n - 1} = F_{2n - 1} * L_{2n} - 1` for all `n : ℕ`. -/
theorem intFib_four_mul_sub_one (n : ℕ) :
    Int.fib (4 * (n : ℤ) - 1) = Int.fib (2 * (n : ℤ) - 1) * (Nat.lucas (2 * n) : ℤ) - 1 := by
  have hsq : Int.fib (4 * (n : ℤ) - 1) =
      Int.fib (2 * (n : ℤ)) ^ 2 + Int.fib (2 * (n : ℤ) - 1) ^ 2 := by
    rw [show 4 * (n : ℤ) - 1 = 2 * (2 * (n : ℤ)) - 1 by ring]
    exact intFib_two_mul_sub_one (2 * (n : ℤ))
  have hL := lucas_intCast_eq_intFib_sub_add_add (2 * n)
  push_cast at hL
  rw [hsq, hL]
  linear_combination -(cassini_two_mul n)

/-- Fibonacci–Lucas factorization `F_{4n - 3} = F_{2n - 1} * L_{2n - 2} - 1` for `1 ≤ n`. -/
theorem intFib_four_mul_sub_three {n : ℕ} (hn : 1 ≤ n) :
    Int.fib (4 * (n : ℤ) - 3) =
      Int.fib (2 * (n : ℤ) - 1) * (Nat.lucas (2 * n - 2) : ℤ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 2 = 2 * m by omega]
  push_cast
  have hsq : Int.fib (4 * ((m : ℤ) + 1) - 3) =
      Int.fib (2 * (m : ℤ) + 1) ^ 2 + Int.fib (2 * (m : ℤ)) ^ 2 := by
    rw [show 4 * ((m : ℤ) + 1) - 3 = 2 * (2 * (m : ℤ) + 1) - 1 by ring, intFib_two_mul_sub_one]
    ring_nf
  have hL := lucas_intCast_eq_intFib_sub_add_add (2 * m)
  push_cast at hL
  rw [hsq, hL, show 2 * ((m : ℤ) + 1) - 1 = 2 * (m : ℤ) + 1 by ring]
  linear_combination -(cassini_two_mul m)

/-- Factorization of even-indexed terms `vietaSeqThree (2 * n) = F_{2n - 1} * L_{2n}`. -/
theorem vietaSeqThree_two_mul_eq (n : ℕ) :
    vietaSeqThree (2 * n) = Int.fib (2 * (n : ℤ) - 1) * (Nat.lucas (2 * n) : ℤ) := by
  rw [vietaSeqThree_eq_fib]
  push_cast
  rw [show 2 * (2 * (n : ℤ)) - 1 = 4 * (n : ℤ) - 1 by ring, intFib_four_mul_sub_one]
  ring

/-- Factorization of odd-indexed terms `vietaSeqThree (2 * n - 1) = F_{2n - 1} * L_{2n - 2}`
for `1 ≤ n`. -/
theorem vietaSeqThree_two_mul_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    vietaSeqThree (2 * n - 1) =
      Int.fib (2 * (n : ℤ) - 1) * (Nat.lucas (2 * n - 2) : ℤ) := by
  rw [vietaSeqThree_eq_fib, Nat.cast_sub (by omega)]
  push_cast
  rw [show 2 * (2 * (n : ℤ) - 1) - 1 = 4 * (n : ℤ) - 3 by ring, intFib_four_mul_sub_three hn]
  ring

/-- Consecutive Lucas numbers `Nat.lucas m` and `Nat.lucas (m + 1)` are coprime. -/
theorem coprime_lucas_succ (m : ℕ) : Nat.Coprime (Nat.lucas m) (Nat.lucas (m + 1)) := by
  induction m with
  | zero => rw [Nat.lucas_zero, Nat.lucas_one]; decide
  | succ m ih =>
    rw [Nat.Coprime, Nat.lucas_add_two, Nat.gcd_add_self_right, Nat.gcd_comm]
    exact ih

private theorem int_fib_two_mul_sub_one_pos (n : ℕ) : 0 < Int.fib (2 * (n : ℤ) - 1) := by
  rw [show 2 * (n : ℤ) - 1 = 2 * ((n : ℤ) - 1) + 1 by ring]
  exact Int.fib_two_mul_add_one_pos

private theorem int_gcd_add_left_self (a b : ℤ) : Int.gcd a (a + b) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Int.dvd_gcd (Int.gcd_dvd_left a (a + b)) ?_
    have hsub : (Int.gcd a (a + b) : ℤ) ∣ (a + b) - a :=
      Int.dvd_sub (Int.gcd_dvd_right a (a + b)) (Int.gcd_dvd_left a (a + b))
    simpa [add_sub_cancel_left] using hsub
  · refine Int.dvd_gcd (Int.gcd_dvd_left a b) ?_
    exact Int.dvd_add (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)

private theorem int_gcd_fib_two_mul_sub_one_two_mul (n : ℕ) :
    Int.gcd (Int.fib (2 * (n : ℤ) - 1)) (Int.fib (2 * (n : ℤ))) = 1 := by
  rw [Int.gcd_fib]
  have h1 : Int.gcd (2 * (n : ℤ) - 1) (2 * (n : ℤ)) = 1 := by
    apply Nat.dvd_one.mp
    rw [← Int.natCast_dvd_natCast]
    have hsub := Int.dvd_sub (Int.gcd_dvd_right (2 * (n : ℤ) - 1) (2 * (n : ℤ)))
      (Int.gcd_dvd_left (2 * (n : ℤ) - 1) (2 * (n : ℤ)))
    rwa [show 2 * (n : ℤ) - (2 * (n : ℤ) - 1) = 1 by ring] at hsub
  rw [h1]; decide

/-- Odd-indexed consecutive GCD for `k = 3`:
`gcd(a_{2n - 1}, a_{2n}) = F_{2n - 1}` for `1 ≤ n`. -/
theorem gcd_vietaSeqThree_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Int.gcd (vietaSeqThree (2 * n - 1)) (vietaSeqThree (2 * n)) : ℤ) =
      Int.fib (2 * (n : ℤ) - 1) := by
  rw [vietaSeqThree_two_mul_sub_one_eq hn, vietaSeqThree_two_mul_eq n, Int.gcd_mul_left]
  have hcop : Int.gcd (Nat.lucas (2 * n - 2) : ℤ) (Nat.lucas (2 * n) : ℤ) = 1 := by
    rw [show 2 * n = (2 * n - 2) + 2 by omega, Nat.lucas_add_two]
    push_cast
    rw [int_gcd_add_left_self, Int.gcd_natCast_natCast]
    exact coprime_lucas_succ (2 * n - 2)
  rw [hcop, mul_one, Int.natAbs_of_nonneg (int_fib_two_mul_sub_one_pos n).le]

/-- Even-indexed consecutive GCD for `k = 3`:
`gcd(a_{2n}, a_{2n + 1}) = L_{2n}` for all `n : ℕ`. -/
theorem gcd_vietaSeqThree_two_mul (n : ℕ) :
    (Int.gcd (vietaSeqThree (2 * n)) (vietaSeqThree (2 * n + 1)) : ℤ) =
      (Nat.lucas (2 * n) : ℤ) := by
  have hodd := vietaSeqThree_two_mul_sub_one_eq (n := n + 1) (by omega)
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    show 2 * (n + 1) - 2 = 2 * n by omega] at hodd
  rw [vietaSeqThree_two_mul_eq n, hodd, mul_comm _ (Nat.lucas (2 * n) : ℤ),
    mul_comm _ (Nat.lucas (2 * n) : ℤ), Int.gcd_mul_left]
  have hfib : Int.fib (2 * ((n + 1 : ℕ) : ℤ) - 1) =
      Int.fib (2 * (n : ℤ) - 1) + Int.fib (2 * (n : ℤ)) := by
    rw [show 2 * ((n + 1 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 1) + 2 by push_cast; ring, Int.fib_add_two,
      show (2 * (n : ℤ) - 1) + 1 = 2 * (n : ℤ) by ring]
  rw [hfib, int_gcd_add_left_self, int_gcd_fib_two_mul_sub_one_two_mul, mul_one]
  simp

/-- Multiplicative relation `a_{n + 1} = gcd(a_n, a_{n + 1}) * gcd(a_{n + 1}, a_{n + 2})` for
`k = 3`. -/
theorem vietaSeqThree_succ_eq_mul_gcd (n : ℕ) :
    vietaSeqThree (n + 1) =
      (Int.gcd (vietaSeqThree n) (vietaSeqThree (n + 1)) : ℤ) *
        (Int.gcd (vietaSeqThree (n + 1)) (vietaSeqThree (n + 2)) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hleft := gcd_vietaSeqThree_two_mul m
    have hright := gcd_vietaSeqThree_two_mul_sub_one (n := m + 1) (by omega)
    have hval := vietaSeqThree_two_mul_sub_one_eq (n := m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega] at hright
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) - 2 = 2 * m by omega] at hval
    rw [hleft, hright, hval, mul_comm]
  · have hleft := gcd_vietaSeqThree_two_mul_sub_one (n := m + 1) (by omega)
    have hright := gcd_vietaSeqThree_two_mul (m + 1)
    have hval := vietaSeqThree_two_mul_eq (m + 1)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at hleft
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      show 2 * m + 1 + 1 + 1 = 2 * m + 1 + 2 by omega] at hright
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at hval
    rw [hleft, hright, hval]

/-- Normalized sum of even-indexed consecutive terms `(a_{2n}, a_{2n + 1})` equals `1`. -/
theorem normalizedSum_vietaSeqThree_two_mul (n : ℕ) :
    normalizedSum (vietaSeqThree (2 * n)) (vietaSeqThree (2 * n + 1)) = 1 := by
  cases n with
  | zero => norm_num [normalizedSum_apply, vietaSeqThree_zero, vietaSeqThree_one]
  | succ m =>
    have hprev := gcd_vietaSeqThree_two_mul_sub_one (n := m + 1) (by omega)
    have hmid := gcd_vietaSeqThree_two_mul (m + 1)
    have hnext := gcd_vietaSeqThree_two_mul_sub_one (n := m + 2) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hprev
    rw [show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega,
      show 2 * (m + 2) = 2 * (m + 1) + 2 by omega] at hnext
    have ha := vietaSeqThree_succ_eq_mul_gcd (2 * m + 1)
    have hb := vietaSeqThree_succ_eq_mul_gcd (2 * (m + 1))
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, hprev, hmid] at ha
    rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by omega] at hb
    rw [hmid, hnext] at hb
    have hred := normalizedSum_factor_reduction (by exact_mod_cast Nat.lucas_pos (2 * (m + 1)))
      ha hb hmid
    rw [hred]
    have hLq : (Nat.lucas (2 * (m + 1)) : ℚ) =
        (Int.fib (2 * ((m + 1 : ℕ) : ℤ) - 1) : ℚ) +
          (Int.fib (2 * ((m + 2 : ℕ) : ℤ) - 1) : ℚ) := by
      have h := lucas_intCast_eq_intFib_sub_add_add (2 * (m + 1))
      push_cast at h
      rw [show 2 * ((m : ℤ) + 1) + 1 = 2 * ((m : ℤ) + 1 + 1) - 1 by ring] at h
      exact_mod_cast h
    have hL_pos : (0 : ℚ) < (Nat.lucas (2 * (m + 1)) : ℚ) := by
      exact_mod_cast Nat.lucas_pos (2 * (m + 1))
    push_cast at hLq ⊢
    rw [← hLq, div_self hL_pos.ne']

/-- Normalized sum of odd-indexed consecutive terms `(a_{2n - 1}, a_{2n})` equals `5`
for `1 ≤ n`. -/
theorem normalizedSum_vietaSeqThree_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    normalizedSum (vietaSeqThree (2 * n - 1)) (vietaSeqThree (2 * n)) = 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have hprev := gcd_vietaSeqThree_two_mul m
  have hmid := gcd_vietaSeqThree_two_mul_sub_one (n := m + 1) (by omega)
  have hnext := gcd_vietaSeqThree_two_mul (m + 1)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hmid
  have ha := vietaSeqThree_succ_eq_mul_gcd (2 * m)
  have hb := vietaSeqThree_succ_eq_mul_gcd (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hprev, hmid] at ha
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, hmid, hnext] at hb
  have hred := normalizedSum_factor_reduction (int_fib_two_mul_sub_one_pos (m + 1)) ha hb hmid
  rw [hred]
  have hsum : (Nat.lucas (2 * m) : ℤ) + (Nat.lucas (2 * (m + 1)) : ℤ) =
      5 * Int.fib (2 * ((m + 1 : ℕ) : ℤ) - 1) := by
    have hL1 := lucas_intCast_eq_intFib_sub_add_add (2 * m)
    have hL2 := lucas_intCast_eq_intFib_sub_add_add (2 * (m + 1))
    push_cast at hL1 hL2 ⊢
    have hf1 := Int.fib_add_two (2 * (m : ℤ) + 1)
    have hf2 := Int.fib_add_two (2 * (m : ℤ))
    have hf3 := Int.fib_add_two (2 * (m : ℤ) - 1)
    rw [show 2 * (m : ℤ) + 1 + 2 = 2 * ((m : ℤ) + 1) + 1 by ring,
      show 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 by ring] at hf1
    rw [show 2 * (m : ℤ) + 2 = 2 * (m : ℤ) + 2 by rfl] at hf2
    rw [show 2 * (m : ℤ) - 1 + 2 = 2 * (m : ℤ) + 1 by ring,
      show 2 * (m : ℤ) - 1 + 1 = 2 * (m : ℤ) by ring] at hf3
    rw [show 2 * ((m : ℤ) + 1) - 1 = 2 * (m : ℤ) + 1 by ring] at hL2 ⊢
    linear_combination hL1 + hL2 + hf1 + hf2 - hf3
  have hsum_q : (Nat.lucas (2 * m) : ℚ) + (Nat.lucas (2 * (m + 1)) : ℚ) =
      5 * (Int.fib (2 * ((m + 1 : ℕ) : ℤ) - 1) : ℚ) := by
    exact_mod_cast hsum
  have hF_pos : (0 : ℚ) < (Int.fib (2 * ((m + 1 : ℕ) : ℤ) - 1) : ℚ) := by
    exact_mod_cast int_fib_two_mul_sub_one_pos (m + 1)
  push_cast at hsum_q hF_pos ⊢
  rw [hsum_q, mul_div_cancel_right₀ _ hF_pos.ne']

/-- Exact normalized-sum values `1` and `5` for the `k = 3` Vieta sequence, in both rational
`normalizedSum` and integer-quotient form. -/
theorem normalizedSum_and_intQuot_vietaSeqThree {n : ℕ} (hn : 1 ≤ n) :
    normalizedSum (vietaSeqThree (2 * n)) (vietaSeqThree (2 * n + 1)) = 1 ∧
      normalizedSum (vietaSeqThree (2 * n - 1)) (vietaSeqThree (2 * n)) = 5 ∧
      (vietaSeqThree (2 * n) + vietaSeqThree (2 * n + 1)) /
        (Int.gcd (vietaSeqThree (2 * n)) (vietaSeqThree (2 * n + 1)) : ℤ) ^ 2 = 1 ∧
      (vietaSeqThree (2 * n - 1) + vietaSeqThree (2 * n)) /
        (Int.gcd (vietaSeqThree (2 * n - 1)) (vietaSeqThree (2 * n)) : ℤ) ^ 2 = 5 := by
  have h1 := normalizedSum_vietaSeqThree_two_mul n
  have h5 := normalizedSum_vietaSeqThree_two_mul_sub_one hn
  have hpair :=
    gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqThree_pair_mem_ratRecipSumSet (2 * n - 1))
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at hpair
  exact ⟨h1, h5,
    intQuot_eq_of_normalizedSum_eq
      (gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqThree_pair_mem_ratRecipSumSet (2 * n)))
      (Or.inl (vietaSeqThree_pos (2 * n)).ne') h1,
    intQuot_eq_of_normalizedSum_eq hpair (Or.inl (vietaSeqThree_pos (2 * n - 1)).ne') h5⟩

/-! ### Subsection 3.2: Analysis for `k = 4` -/

/-- Even-indexed GCD companion sequence `(e_n)_{n ≥ 0}` for `k = 4`, with `e₀ = 1`, `e₁ = 2`, and
`e_{n + 2} = 4 * e_{n + 1} - e_n`. -/
def lucasEvenFour : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n + 2 => 4 * lucasEvenFour (n + 1) - lucasEvenFour n

/-- Recursive characterization of `lucasEvenFour`. -/
theorem lucasEvenFour_def (n : ℕ) :
    lucasEvenFour n = match n with
      | 0 => 1
      | 1 => 2
      | n + 2 => 4 * lucasEvenFour (n + 1) - lucasEvenFour n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `lucasEvenFour 0 = 1`. -/
@[simp, grind =]
theorem lucasEvenFour_zero : lucasEvenFour 0 = 1 :=
  rfl

/-- Base value `lucasEvenFour 1 = 2`. -/
@[simp, grind =]
theorem lucasEvenFour_one : lucasEvenFour 1 = 2 :=
  rfl

/-- Recurrence `lucasEvenFour (n + 2) = 4 * lucasEvenFour (n + 1) - lucasEvenFour n`. -/
@[simp, grind =]
theorem lucasEvenFour_add_two (n : ℕ) :
    lucasEvenFour (n + 2) = 4 * lucasEvenFour (n + 1) - lucasEvenFour n :=
  rfl

/-- Odd-indexed GCD companion sequence `(o_n)_{n ≥ 0}` for `k = 4`, with `o₀ = 1`, `o₁ = 1`, and
`o_{n + 2} = 4 * o_{n + 1} - o_n`. -/
def lucasOddFour : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 4 * lucasOddFour (n + 1) - lucasOddFour n

/-- Recursive characterization of `lucasOddFour`. -/
theorem lucasOddFour_def (n : ℕ) :
    lucasOddFour n = match n with
      | 0 => 1
      | 1 => 1
      | n + 2 => 4 * lucasOddFour (n + 1) - lucasOddFour n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `lucasOddFour 0 = 1`. -/
@[simp, grind =]
theorem lucasOddFour_zero : lucasOddFour 0 = 1 :=
  rfl

/-- Base value `lucasOddFour 1 = 1`. -/
@[simp, grind =]
theorem lucasOddFour_one : lucasOddFour 1 = 1 :=
  rfl

/-- Recurrence `lucasOddFour (n + 2) = 4 * lucasOddFour (n + 1) - lucasOddFour n`. -/
@[simp, grind =]
theorem lucasOddFour_add_two (n : ℕ) :
    lucasOddFour (n + 2) = 4 * lucasOddFour (n + 1) - lucasOddFour n :=
  rfl

private theorem one_le_and_le_succ_lucasEvenFour (n : ℕ) :
    1 ≤ lucasEvenFour n ∧ lucasEvenFour n ≤ lucasEvenFour (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => norm_num [lucasEvenFour_add_two]
  | more n ih0 ih1 =>
    have h2 := lucasEvenFour_add_two n
    have h3 := lucasEvenFour_add_two (n + 1)
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h3
    change _ ∧ lucasEvenFour (n + 1) ≤ lucasEvenFour (n + 2) at ih1
    change 1 ≤ lucasEvenFour (n + 2) ∧ lucasEvenFour (n + 2) ≤ lucasEvenFour (n + 3)
    omega

/-- Every term of `lucasEvenFour` is at least `1`. -/
theorem one_le_lucasEvenFour (n : ℕ) : 1 ≤ lucasEvenFour n :=
  (one_le_and_le_succ_lucasEvenFour n).1

private theorem one_le_and_le_succ_lucasOddFour (n : ℕ) :
    1 ≤ lucasOddFour n ∧ lucasOddFour n ≤ lucasOddFour (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => norm_num [lucasOddFour_add_two]
  | more n ih0 ih1 =>
    have h2 := lucasOddFour_add_two n
    have h3 := lucasOddFour_add_two (n + 1)
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h3
    change _ ∧ lucasOddFour (n + 1) ≤ lucasOddFour (n + 2) at ih1
    change 1 ≤ lucasOddFour (n + 2) ∧ lucasOddFour (n + 2) ≤ lucasOddFour (n + 3)
    omega

/-- Every term of `lucasOddFour` is at least `1`. -/
theorem one_le_lucasOddFour (n : ℕ) : 1 ≤ lucasOddFour n :=
  (one_le_and_le_succ_lucasOddFour n).1

private theorem sqrt3_alpha_sq : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem sqrt3_beta_sq : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem sqrt3_conj_mul_pow (n : ℕ) :
    (2 + Real.sqrt 3) ^ n * (2 - Real.sqrt 3) ^ n = 1 := by
  rw [← mul_pow]
  have h1 : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  rw [h1, one_pow]

private theorem sqrt3_alpha_coeff :
    (3 - Real.sqrt 3) / 6 * (2 + Real.sqrt 3) = (3 + Real.sqrt 3) / 6 := by
  linear_combination -(1 / 6 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem sqrt3_beta_coeff :
    (3 + Real.sqrt 3) / 6 * (2 - Real.sqrt 3) = (3 - Real.sqrt 3) / 6 := by
  linear_combination -(1 / 6 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Closed-form expression for `lucasEvenFour n` in `ℝ`:
`((2 + √3) ^ n + (2 - √3) ^ n) / 2`. -/
theorem coe_lucasEvenFour_eq (n : ℕ) :
    (lucasEvenFour n : ℝ) = ((2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp only [lucasEvenFour_one, Int.cast_ofNat, pow_one]; ring
  | more n ih0 ih1 =>
    rw [lucasEvenFour_add_two]; push_cast
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, sqrt3_alpha_sq, sqrt3_beta_sq]; ring

/-- Closed-form expression for `lucasOddFour n` in `ℝ`:
`((3 - √3) / 6) * (2 + √3) ^ n + ((3 + √3) / 6) * (2 - √3) ^ n`. -/
theorem coe_lucasOddFour_eq (n : ℕ) :
    (lucasOddFour n : ℝ) =
      ((3 - Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ n +
        ((3 + Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [lucasOddFour_zero, Int.cast_one, pow_zero, mul_one]; ring
  | one =>
    simp only [lucasOddFour_one, Int.cast_one, pow_one]
    linear_combination (1 / 3 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  | more n ih0 ih1 =>
    rw [lucasOddFour_add_two]; push_cast
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, sqrt3_alpha_sq, sqrt3_beta_sq]; ring

/-- Factorization of even-indexed terms `vietaSeqFour (2 * n) = lucasEvenFour n * lucasOddFour n`.
-/
theorem vietaSeqFour_two_mul_eq (n : ℕ) :
    vietaSeqFour (2 * n) = lucasEvenFour n * lucasOddFour n := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [coe_vietaSeqFour_eq_binet, coe_lucasEvenFour_eq, coe_lucasOddFour_eq,
    mul_comm 2 n, pow_mul, pow_mul]
  linear_combination -(1 / 2 : ℝ) * sqrt3_conj_mul_pow n

/-- Factorization of odd-indexed terms
`vietaSeqFour (2 * n + 1) = lucasOddFour (n + 1) * lucasEvenFour n`. -/
theorem vietaSeqFour_two_mul_add_one_eq (n : ℕ) :
    vietaSeqFour (2 * n + 1) = lucasOddFour (n + 1) * lucasEvenFour n := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [coe_vietaSeqFour_eq_binet, coe_lucasOddFour_eq, coe_lucasEvenFour_eq,
    pow_add _ n 1, pow_one, pow_add _ n 1, pow_one, pow_add _ (2 * n) 1, pow_one,
    pow_add _ (2 * n) 1, pow_one, mul_comm 2 n, pow_mul, pow_mul]
  have h1 := sqrt3_conj_mul_pow n
  have ha := sqrt3_alpha_coeff
  have hb := sqrt3_beta_coeff
  rw [← h1, mul_comm ((2 + Real.sqrt 3) ^ n) (2 + Real.sqrt 3), ← mul_assoc ((3 - Real.sqrt 3) / 6),
    ha, mul_comm ((2 - Real.sqrt 3) ^ n) (2 - Real.sqrt 3), ← mul_assoc ((3 + Real.sqrt 3) / 6), hb]
  linear_combination (-(1 / 12 : ℝ) * (((2 + Real.sqrt 3) ^ n) ^ 2 +
    ((2 - Real.sqrt 3) ^ n) ^ 2)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem int_gcd_recur_four {x y z : ℤ} (h : z = 4 * y - x) :
    Int.gcd y z = Int.gcd x y := by
  apply Nat.dvd_antisymm
  · refine Int.dvd_gcd ?_ (Int.gcd_dvd_left y z)
    rw [show x = 4 * y - z by omega]
    exact Int.dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left y z) 4) (Int.gcd_dvd_right y z)
  · refine Int.dvd_gcd (Int.gcd_dvd_right x y) ?_
    rw [h]
    exact Int.dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) 4) (Int.gcd_dvd_left x y)

/-- Consecutive terms of `lucasEvenFour` are coprime. -/
theorem coprime_lucasEvenFour_succ (n : ℕ) :
    Int.gcd (lucasEvenFour n) (lucasEvenFour (n + 1)) = 1 := by
  induction n with
  | zero => rw [lucasEvenFour_zero, lucasEvenFour_one]; decide
  | succ n ih => rw [int_gcd_recur_four (lucasEvenFour_add_two n)]; exact ih

/-- Consecutive terms of `lucasOddFour` are coprime. -/
theorem coprime_lucasOddFour_succ (n : ℕ) :
    Int.gcd (lucasOddFour n) (lucasOddFour (n + 1)) = 1 := by
  induction n with
  | zero => rw [lucasOddFour_zero, lucasOddFour_one]; decide
  | succ n ih => rw [int_gcd_recur_four (lucasOddFour_add_two n)]; exact ih

/-- Even-indexed consecutive GCD for `k = 4`:
`gcd(b_{2n}, b_{2n + 1}) = lucasEvenFour n`. -/
theorem gcd_vietaSeqFour_two_mul (n : ℕ) :
    (Int.gcd (vietaSeqFour (2 * n)) (vietaSeqFour (2 * n + 1)) : ℤ) = lucasEvenFour n := by
  rw [vietaSeqFour_two_mul_eq n, vietaSeqFour_two_mul_add_one_eq n,
    mul_comm (lucasOddFour (n + 1)), Int.gcd_mul_left, coprime_lucasOddFour_succ n, mul_one,
    Int.natAbs_of_nonneg (by have := one_le_lucasEvenFour n; omega)]

/-- Real closed-form expression for `gcd(b_{2n}, b_{2n + 1})`:
`((2 + √3) ^ n + (2 - √3) ^ n) / 2`. -/
theorem coe_gcd_vietaSeqFour_two_mul (n : ℕ) :
    (Int.gcd (vietaSeqFour (2 * n)) (vietaSeqFour (2 * n + 1)) : ℝ) =
      ((2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n) / 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (gcd_vietaSeqFour_two_mul n)
  push_cast at h
  rw [h, coe_lucasEvenFour_eq]

/-- Odd-indexed consecutive GCD for `k = 4`:
`gcd(b_{2n - 1}, b_{2n}) = lucasOddFour n` for `1 ≤ n`. -/
theorem gcd_vietaSeqFour_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Int.gcd (vietaSeqFour (2 * n - 1)) (vietaSeqFour (2 * n)) : ℤ) = lucasOddFour n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  rw [vietaSeqFour_two_mul_add_one_eq m, vietaSeqFour_two_mul_eq (m + 1),
    mul_comm (lucasEvenFour (m + 1)), Int.gcd_mul_left, coprime_lucasEvenFour_succ m, mul_one,
    Int.natAbs_of_nonneg (by have := one_le_lucasOddFour (m + 1); omega)]

/-- Real closed-form expression for `gcd(b_{2n - 1}, b_{2n})` (`1 ≤ n`):
`((3 - √3) / 6) * (2 + √3) ^ n + ((3 + √3) / 6) * (2 - √3) ^ n`. -/
theorem coe_gcd_vietaSeqFour_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Int.gcd (vietaSeqFour (2 * n - 1)) (vietaSeqFour (2 * n)) : ℝ) =
      ((3 - Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ n +
        ((3 + Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ n := by
  have h := congrArg (Int.cast (R := ℝ)) (gcd_vietaSeqFour_two_mul_sub_one hn)
  push_cast at h
  rw [h, coe_lucasOddFour_eq]

/-- Multiplicative relation `b_{n + 1} = gcd(b_n, b_{n + 1}) * gcd(b_{n + 1}, b_{n + 2})` for
`k = 4`. -/
theorem vietaSeqFour_succ_eq_mul_gcd (n : ℕ) :
    vietaSeqFour (n + 1) =
      (Int.gcd (vietaSeqFour n) (vietaSeqFour (n + 1)) : ℤ) *
        (Int.gcd (vietaSeqFour (n + 1)) (vietaSeqFour (n + 2)) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hleft := gcd_vietaSeqFour_two_mul m
    have hright := gcd_vietaSeqFour_two_mul_sub_one (n := m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega] at hright
    rw [hleft, hright, vietaSeqFour_two_mul_add_one_eq m, mul_comm]
  · have hleft := gcd_vietaSeqFour_two_mul_sub_one (n := m + 1) (by omega)
    have hright := gcd_vietaSeqFour_two_mul (m + 1)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at hleft
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      show 2 * m + 1 + 1 + 1 = 2 * m + 1 + 2 by omega] at hright
    rw [hleft, hright, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      vietaSeqFour_two_mul_eq (m + 1), mul_comm]

/-- Normalized sum of even-indexed consecutive terms `(b_{2n}, b_{2n + 1})` equals `2`. -/
theorem normalizedSum_vietaSeqFour_two_mul (n : ℕ) :
    normalizedSum (vietaSeqFour (2 * n)) (vietaSeqFour (2 * n + 1)) = 2 := by
  cases n with
  | zero => norm_num [normalizedSum_apply, vietaSeqFour_zero, vietaSeqFour_one]
  | succ m =>
    have hprev := gcd_vietaSeqFour_two_mul_sub_one (n := m + 1) (by omega)
    have hmid := gcd_vietaSeqFour_two_mul (m + 1)
    have hnext := gcd_vietaSeqFour_two_mul_sub_one (n := m + 2) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hprev
    rw [show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega,
      show 2 * (m + 2) = 2 * (m + 1) + 2 by omega] at hnext
    have ha := vietaSeqFour_succ_eq_mul_gcd (2 * m + 1)
    have hb := vietaSeqFour_succ_eq_mul_gcd (2 * (m + 1))
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, hprev, hmid] at ha
    rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by omega, hmid, hnext] at hb
    have hpos : 0 < lucasEvenFour (m + 1) :=
      lt_of_lt_of_le (by decide) (one_le_lucasEvenFour (m + 1))
    rw [normalizedSum_factor_reduction hpos ha hb hmid]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have hpos_r : (0 : ℝ) < (lucasEvenFour (m + 1) : ℝ) := by exact_mod_cast hpos
    rw [div_eq_iff hpos_r.ne', coe_lucasEvenFour_eq, coe_lucasOddFour_eq, coe_lucasOddFour_eq,
      pow_add _ (m + 1) 1, pow_one, pow_add _ (m + 1) 1, pow_one]
    linear_combination ((2 + Real.sqrt 3) ^ (m + 1)) * sqrt3_alpha_coeff +
      ((2 - Real.sqrt 3) ^ (m + 1)) * sqrt3_beta_coeff

/-- Normalized sum of odd-indexed consecutive terms `(b_{2n - 1}, b_{2n})` equals `3`
for `1 ≤ n`. -/
theorem normalizedSum_vietaSeqFour_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    normalizedSum (vietaSeqFour (2 * n - 1)) (vietaSeqFour (2 * n)) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have hprev := gcd_vietaSeqFour_two_mul m
  have hmid := gcd_vietaSeqFour_two_mul_sub_one (n := m + 1) (by omega)
  have hnext := gcd_vietaSeqFour_two_mul (m + 1)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hmid
  have ha := vietaSeqFour_succ_eq_mul_gcd (2 * m)
  have hb := vietaSeqFour_succ_eq_mul_gcd (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hprev, hmid] at ha
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, hmid, hnext] at hb
  have hpos : 0 < lucasOddFour (m + 1) :=
    lt_of_lt_of_le (by decide) (one_le_lucasOddFour (m + 1))
  rw [normalizedSum_factor_reduction hpos ha hb hmid]
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have hpos_r : (0 : ℝ) < (lucasOddFour (m + 1) : ℝ) := by exact_mod_cast hpos
  rw [div_eq_iff hpos_r.ne', coe_lucasOddFour_eq, coe_lucasEvenFour_eq, coe_lucasEvenFour_eq,
    pow_add _ m 1, pow_one, pow_add _ m 1, pow_one]
  linear_combination (3 * (2 + Real.sqrt 3) ^ m) * sqrt3_alpha_coeff +
    (3 * (2 - Real.sqrt 3) ^ m) * sqrt3_beta_coeff +
    ((2 + Real.sqrt 3) ^ m + (2 - Real.sqrt 3) ^ m) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Exact normalized-sum values `2` and `3` for the `k = 4` Vieta sequence, in both rational
`normalizedSum` and integer-quotient form. -/
theorem normalizedSum_and_intQuot_vietaSeqFour {n : ℕ} (hn : 1 ≤ n) :
    normalizedSum (vietaSeqFour (2 * n)) (vietaSeqFour (2 * n + 1)) = 2 ∧
      normalizedSum (vietaSeqFour (2 * n - 1)) (vietaSeqFour (2 * n)) = 3 ∧
      (vietaSeqFour (2 * n) + vietaSeqFour (2 * n + 1)) /
        (Int.gcd (vietaSeqFour (2 * n)) (vietaSeqFour (2 * n + 1)) : ℤ) ^ 2 = 2 ∧
      (vietaSeqFour (2 * n - 1) + vietaSeqFour (2 * n)) /
        (Int.gcd (vietaSeqFour (2 * n - 1)) (vietaSeqFour (2 * n)) : ℤ) ^ 2 = 3 := by
  have h2 := normalizedSum_vietaSeqFour_two_mul n
  have h3 := normalizedSum_vietaSeqFour_two_mul_sub_one hn
  have hpair :=
    gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqFour_pair_mem_ratRecipSumSet (2 * n - 1))
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at hpair
  exact ⟨h2, h3,
    intQuot_eq_of_normalizedSum_eq
      (gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqFour_pair_mem_ratRecipSumSet (2 * n)))
      (Or.inl (vietaSeqFour_pos (2 * n)).ne') h2,
    intQuot_eq_of_normalizedSum_eq hpair (Or.inl (vietaSeqFour_pos (2 * n - 1)).ne') h3⟩

/-! ### Main normalized-sum theorem and exact image characterizations -/

private theorem mem_ratRecipSumSet_three_vietaSeq_pair {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet 3) :
    ∃ n : ℕ, p = (vietaSeqThree n, vietaSeqThree (n + 1)) ∨
      p = (vietaSeqThree (n + 1), vietaSeqThree n) := by
  have hfib : ∀ n : ℕ,
      (vietaSeqThree n, vietaSeqThree (n + 1)) =
        (Int.fib (2 * (n : ℤ) - 1) + 1, Int.fib (2 * (n : ℤ) + 1) + 1) := by
    intro n
    refine Prod.ext (vietaSeqThree_eq_fib n) ?_
    rw [vietaSeqThree_eq_fib (n + 1)]; push_cast; ring_nf
  rcases mem_ratRecipSumSet_three_iff.mp h with ⟨n, hn⟩ | ⟨n, _, hn⟩
  · exact ⟨n, Or.inl (hn.trans (hfib n).symm)⟩
  · exact ⟨n, Or.inr (hn.trans (congrArg Prod.swap (hfib n)).symm)⟩

private theorem normalizedSum_mem_three {a b : ℤ} (h : (a, b) ∈ ratRecipSumSet 3) :
    normalizedSum a b ∈ ({1, 5} : Set ℚ) := by
  have aux : ∀ n : ℕ,
      normalizedSum (vietaSeqThree n) (vietaSeqThree (n + 1)) ∈ ({1, 5} : Set ℚ) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact Or.inl (normalizedSum_vietaSeqThree_two_mul m)
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
      exact Or.inr (normalizedSum_vietaSeqThree_two_mul_sub_one (n := m + 1) (by omega))
  obtain ⟨n, hpair | hpair⟩ := mem_ratRecipSumSet_three_vietaSeq_pair h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact aux n
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; rw [normalizedSum_comm]; exact aux n

private theorem normalizedSum_mem_four {a b : ℤ} (h : (a, b) ∈ ratRecipSumSet 4) :
    normalizedSum a b ∈ ({2, 3} : Set ℚ) := by
  have aux : ∀ n : ℕ,
      normalizedSum (vietaSeqFour n) (vietaSeqFour (n + 1)) ∈ ({2, 3} : Set ℚ) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact Or.inl (normalizedSum_vietaSeqFour_two_mul m)
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
      exact Or.inr (normalizedSum_vietaSeqFour_two_mul_sub_one (n := m + 1) (by omega))
  rcases mem_ratRecipSumSet_four_iff.mp h with ⟨n, hpair⟩ | ⟨n, _, hpair⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact aux n
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; rw [normalizedSum_comm]; exact aux n

/-- For every solution `(a, b) ∈ ratRecipSumSet k`, the normalized sum `(a + b) / gcd(a, b) ^ 2`
belongs to `{1, 2, 3, 5}`, with `{1, 5}` for `k = 3` and `{2, 3}` for `k = 4`. -/
theorem normalizedSum_theorem {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    normalizedSum a b ∈ ({1, 2, 3, 5} : Set ℚ) ∧
      (k = 3 → normalizedSum a b ∈ ({1, 5} : Set ℚ)) ∧
      (k = 4 → normalizedSum a b ∈ ({2, 3} : Set ℚ)) := by
  rcases eq_three_or_eq_four_of_mem_ratRecipSumSet h with rfl | rfl
  · have h3 := normalizedSum_mem_three h
    refine ⟨?_, fun _ ↦ h3, fun h4 ↦ by omega⟩
    rcases h3 with h1 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h5))
  · have h4 := normalizedSum_mem_four h
    refine ⟨?_, fun h3 ↦ by omega, fun _ ↦ h4⟩
    rcases h4 with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))

/-- Integer-quotient version of `normalizedSum_theorem`: for every `(a, b) ∈ ratRecipSumSet k`,
`(a + b) / (Int.gcd a b : ℤ) ^ 2` lies in `{1, 2, 3, 5}` (with `{1, 5}` for `k = 3` and `{2, 3}`
for `k = 4`). -/
theorem intQuot_normalizedSum_theorem {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    (a + b) / (Int.gcd a b : ℤ) ^ 2 ∈ ({1, 2, 3, 5} : Set ℤ) ∧
      (k = 3 → (a + b) / (Int.gcd a b : ℤ) ^ 2 ∈ ({1, 5} : Set ℤ)) ∧
      (k = 4 → (a + b) / (Int.gcd a b : ℤ) ^ 2 ∈ ({2, 3} : Set ℤ)) := by
  obtain ⟨hall, h3, h4⟩ := normalizedSum_theorem h
  have hq := normalizedSum_eq_intQuot_of_mem_ratRecipSumSet h
  have mem_cast : ∀ {x c : ℤ}, ((x : ℚ) = (c : ℚ)) → x = c := fun hx ↦ Int.cast_injective hx
  refine ⟨?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · rcases hall with hq1 | hq2 | hq3 | hq5
    · exact Or.inl (mem_cast (hq.symm.trans hq1))
    · exact Or.inr (Or.inl (mem_cast (hq.symm.trans hq2)))
    · exact Or.inr (Or.inr (Or.inl (mem_cast (hq.symm.trans hq3))))
    · exact Or.inr (Or.inr (Or.inr (mem_cast (hq.symm.trans hq5))))
  · rcases h3 hk with hq1 | hq5
    · exact Or.inl (mem_cast (hq.symm.trans hq1))
    · exact Or.inr (mem_cast (hq.symm.trans hq5))
  · rcases h4 hk with hq2 | hq3
    · exact Or.inl (mem_cast (hq.symm.trans hq2))
    · exact Or.inr (mem_cast (hq.symm.trans hq3))

/-- Exact image of `ratRecipSumSet 3` under `normalizedSum` is `{1, 5}`. -/
theorem normalizedSum_image_three :
    (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 3 = ({1, 5} : Set ℚ) := by
  ext q
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact normalizedSum_mem_three hp
  · rintro (rfl | rfl)
    · exact ⟨(vietaSeqThree 0, vietaSeqThree 1), vietaSeqThree_pair_mem_ratRecipSumSet 0,
        normalizedSum_vietaSeqThree_two_mul 0⟩
    · exact ⟨(vietaSeqThree 1, vietaSeqThree 2), vietaSeqThree_pair_mem_ratRecipSumSet 1,
        normalizedSum_vietaSeqThree_two_mul_sub_one (n := 1) le_rfl⟩

/-- Exact image of `ratRecipSumSet 4` under `normalizedSum` is `{2, 3}`. -/
theorem normalizedSum_image_four :
    (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 4 = ({2, 3} : Set ℚ) := by
  ext q
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact normalizedSum_mem_four hp
  · rintro (rfl | rfl)
    · exact ⟨(vietaSeqFour 0, vietaSeqFour 1), vietaSeqFour_pair_mem_ratRecipSumSet 0,
        normalizedSum_vietaSeqFour_two_mul 0⟩
    · exact ⟨(vietaSeqFour 1, vietaSeqFour 2), vietaSeqFour_pair_mem_ratRecipSumSet 1,
        normalizedSum_vietaSeqFour_two_mul_sub_one (n := 1) le_rfl⟩

/-- Exact integer-quotient image of `ratRecipSumSet 3` is `{1, 5}`. -/
theorem intQuot_image_three :
    (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 3 =
      ({1, 5} : Set ℤ) := by
  ext q
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact (intQuot_normalizedSum_theorem hp).2.1 rfl
  · rintro (rfl | rfl)
    · exact ⟨(vietaSeqThree 0, vietaSeqThree 1), vietaSeqThree_pair_mem_ratRecipSumSet 0,
        intQuot_eq_of_normalizedSum_eq
          (gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqThree_pair_mem_ratRecipSumSet 0))
          (Or.inl (vietaSeqThree_pos 0).ne') (normalizedSum_vietaSeqThree_two_mul 0)⟩
    · exact ⟨(vietaSeqThree 1, vietaSeqThree 2), vietaSeqThree_pair_mem_ratRecipSumSet 1,
        (normalizedSum_and_intQuot_vietaSeqThree (n := 1) le_rfl).2.2.2⟩

/-- Exact integer-quotient image of `ratRecipSumSet 4` is `{2, 3}`. -/
theorem intQuot_image_four :
    (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 4 =
      ({2, 3} : Set ℤ) := by
  ext q
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact (intQuot_normalizedSum_theorem hp).2.2 rfl
  · rintro (rfl | rfl)
    · exact ⟨(vietaSeqFour 0, vietaSeqFour 1), vietaSeqFour_pair_mem_ratRecipSumSet 0,
        intQuot_eq_of_normalizedSum_eq
          (gcd_sq_dvd_add_of_mem_ratRecipSumSet (vietaSeqFour_pair_mem_ratRecipSumSet 0))
          (Or.inl (vietaSeqFour_pos 0).ne') (normalizedSum_vietaSeqFour_two_mul 0)⟩
    · exact ⟨(vietaSeqFour 1, vietaSeqFour 2), vietaSeqFour_pair_mem_ratRecipSumSet 1,
        (normalizedSum_and_intQuot_vietaSeqFour (n := 1) le_rfl).2.2.2⟩

/-- Across all integer parameters `k`, the set of values attained by `normalizedSum` on
`ratRecipSumSet k` is `{1, 2, 3, 5}`. -/
theorem normalizedSum_iUnion_image_eq :
    (⋃ k : ℤ, (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet k) =
      ({1, 2, 3, 5} : Set ℚ) := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, ⟨a, b⟩, hp, rfl⟩
    exact (normalizedSum_theorem hp).1
  · rintro (rfl | rfl | rfl | rfl)
    · have h : (1 : ℚ) ∈ (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 3 := by
        rw [normalizedSum_image_three]; exact Or.inl rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨3, p, hp, hq⟩
    · have h : (2 : ℚ) ∈ (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 4 := by
        rw [normalizedSum_image_four]; exact Or.inl rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨4, p, hp, hq⟩
    · have h : (3 : ℚ) ∈ (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 4 := by
        rw [normalizedSum_image_four]; exact Or.inr rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨4, p, hp, hq⟩
    · have h : (5 : ℚ) ∈ (fun p : ℤ × ℤ ↦ normalizedSum p.1 p.2) '' ratRecipSumSet 3 := by
        rw [normalizedSum_image_three]; exact Or.inr rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨3, p, hp, hq⟩

/-- Across all integer parameters `k`, the set of integer quotients
`(a + b) / (Int.gcd a b : ℤ) ^ 2` attained on `ratRecipSumSet k` is `{1, 2, 3, 5}`. -/
theorem intQuot_iUnion_image_eq :
    (⋃ k : ℤ, (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet k) =
      ({1, 2, 3, 5} : Set ℤ) := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, ⟨a, b⟩, hp, rfl⟩
    exact (intQuot_normalizedSum_theorem hp).1
  · rintro (rfl | rfl | rfl | rfl)
    · have h : (1 : ℤ) ∈
          (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 3 := by
        rw [intQuot_image_three]; exact Or.inl rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨3, p, hp, hq⟩
    · have h : (2 : ℤ) ∈
          (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 4 := by
        rw [intQuot_image_four]; exact Or.inl rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨4, p, hp, hq⟩
    · have h : (3 : ℤ) ∈
          (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 4 := by
        rw [intQuot_image_four]; exact Or.inr rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨4, p, hp, hq⟩
    · have h : (5 : ℤ) ∈
          (fun p : ℤ × ℤ ↦ (p.1 + p.2) / (Int.gcd p.1 p.2 : ℤ) ^ 2) '' ratRecipSumSet 3 := by
        rw [intQuot_image_three]; exact Or.inr rfl
      rcases h with ⟨p, hp, hq⟩; exact ⟨3, p, hp, hq⟩

end Papers.arxiv_2605_19083
