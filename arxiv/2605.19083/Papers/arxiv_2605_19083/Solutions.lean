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

public import Mathlib.Data.Int.Fib.Lemmas
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2605_19083.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Sequence Parametrizations and Main Classification (`arxiv-2605.19083`)

Explicit Vieta-generated sequences, Binet closed forms, Fibonacci parametrization for `k = 3`,
complete descriptions of `ratRecipSumSet 3` and `ratRecipSumSet 4`, and the full proof of
Theorem 1.1 from Steven J. Miller, Dimitrios Nikolakopoulos, and Anitha Srinivasan,
*"Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation"*
(`arXiv:2605.19083v2`, `FibNumbVietaJumpRatDiophEq_MNS_v10.tex`, Theorem 1.1 and Section 2,
lines 149–168 and 366–585).

## Main declarations

* `vietaSeqThree`: recursive Vieta sequence `a₀ = 2, a₁ = 2, a_{n+2} = 3 a_{n+1} - 1 - a_n`
  for `k = 3`, with Vieta sum/product identities (`vietaSeqThree_add_two`,
  `vietaSeqThree_mul_add_two`), Binet closed form (`coe_vietaSeqThree_eq_binet`), initial table
  values (`vietaSeqThree_table`), and exact Fibonacci identity
  `vietaSeqThree_eq_fib` (`a_n = F_{2n-1} + 1`).
* `mem_ratRecipSumSet_three_iff`, `ratRecipSumSet_three_eq`, `sample_mem_ratRecipSumSet_three`:
  complete characterization of `ratRecipSumSet 3` and concrete sample solutions.
* `vietaSeqFour`: recursive Vieta sequence `b₀ = 1, b₁ = 1, b_{n+2} = 4 b_{n+1} - 1 - b_n`
  for `k = 4`, with Vieta sum/product identities (`vietaSeqFour_add_two`,
  `vietaSeqFour_mul_add_two`), Binet closed form (`coe_vietaSeqFour_eq_binet`), and initial table
  values (`vietaSeqFour_table`).
* `mem_ratRecipSumSet_four_iff`, `ratRecipSumSet_four_eq`, `sample_mem_ratRecipSumSet_four`:
  complete characterization of `ratRecipSumSet 4` and concrete sample solutions.
* `main_classification_theorem`: complete formalization of Theorem 1.1.

## Source correspondence

* `FibNumbVietaJumpRatDiophEq_MNS_v10.tex` (`arXiv:2605.19083v2`):
  - Vieta sequence `{a_n}` for `k = 3` and  (lines 375–384):
    `vietaSeqThree`, `vietaSeqThree_add_two`, `vietaSeqThree_mul_add_two`.
  - Binet closed form for `{a_n}` (lines 385–431) and OEIS A032908 table (lines 424–429):
    `coe_vietaSeqThree_eq_binet`, `vietaSeqThree_table`,
    `exists_vietaSeqThree_of_mem_ratRecipSumSet_three_of_le`.
  - Fibonacci parametrization  and  (lines 433–473):
    `vietaSeqThree_eq_fib`, `exists_fib_of_mem_ratRecipSumSet_three_of_le`,
    `le_iff_exists_fib_of_mem_ratRecipSumSet_three`.
  - Solution set `S_3`  (lines 477–498): `mem_ratRecipSumSet_three_iff`,
    `ratRecipSumSet_three_eq`, `sample_mem_ratRecipSumSet_three`.
  - Vieta sequence `{b_n}` for `k = 4` (lines 507–518), Binet closed form
    (lines 519–557), and OEIS A101879 table (lines 560–566): `vietaSeqFour`,
    `vietaSeqFour_add_two`, `vietaSeqFour_mul_add_two`, `coe_vietaSeqFour_eq_binet`,
    `vietaSeqFour_table`, `exists_vietaSeqFour_of_mem_ratRecipSumSet_four_of_le`.
  - Solution set `S_4`  (lines 571–584): `mem_ratRecipSumSet_four_iff`,
    `ratRecipSumSet_four_eq`, `sample_mem_ratRecipSumSet_four`.
  - Main theorem  (lines 149–168): `main_classification_theorem`.

## Formalization notes

* Section 1, Theorem 1.1 (lines 156–157): the converse clause is formalized in
  repaired form for ascending Vieta-flip sequences ending away from the initial diagonal solution
  (see `Defs.lean` and `README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2605_19083

/-! ### Case `k = 3`: Vieta sequence, Binet formula, and Fibonacci parametrization -/

/-- Recursive Vieta-generated sequence `{a_n}_{n ≥ 0}` for `k = 3`, starting at `(a₀, a₁) = (2, 2)`
and satisfying `a_{n+2} = 3 * a_{n+1} - 1 - a_n`. -/
def vietaSeqThree : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 3 * vietaSeqThree (n + 1) - 1 - vietaSeqThree n

/-- Recursive characterization of `vietaSeqThree`. -/
theorem vietaSeqThree_def (n : ℕ) :
    vietaSeqThree n = match n with
      | 0 => 2
      | 1 => 2
      | n + 2 => 3 * vietaSeqThree (n + 1) - 1 - vietaSeqThree n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `vietaSeqThree 0 = 2`. -/
@[simp, grind =]
theorem vietaSeqThree_zero : vietaSeqThree 0 = 2 :=
  rfl

/-- Base value `vietaSeqThree 1 = 2`. -/
@[simp, grind =]
theorem vietaSeqThree_one : vietaSeqThree 1 = 2 :=
  rfl

/-- Recurrence step `vietaSeqThree (n + 2) = 3 * vietaSeqThree (n + 1) - 1 - vietaSeqThree n`. -/
@[simp, grind =]
theorem vietaSeqThree_add_two (n : ℕ) :
    vietaSeqThree (n + 2) = 3 * vietaSeqThree (n + 1) - 1 - vietaSeqThree n :=
  rfl

/-- Vieta root-sum relation `a_{n+2} + a_n = 3 * a_{n+1} - 1` for `vietaSeqThree`. -/
theorem vietaSeqThree_add_prev (n : ℕ) :
    vietaSeqThree (n + 2) + vietaSeqThree n = 3 * vietaSeqThree (n + 1) - 1 := by
  rw [vietaSeqThree_add_two]
  ring

/-- Vieta root-product relation `a_{n+2} * a_n = a_{n+1}^2 + a_{n+1}` for `vietaSeqThree`. -/
theorem vietaSeqThree_mul_add_two (n : ℕ) :
    vietaSeqThree (n + 2) * vietaSeqThree n =
      vietaSeqThree (n + 1) ^ 2 + vietaSeqThree (n + 1) := by
  induction n with
  | zero => norm_num [vietaSeqThree_add_two]
  | succ n ih =>
    have h1 := vietaSeqThree_add_two n
    have h2 := vietaSeqThree_add_two (n + 1)
    linear_combination ih + vietaSeqThree (n + 1) * h2 - vietaSeqThree (n + 2) * h1

private theorem two_le_and_le_succ_vietaSeqThree (n : ℕ) :
    2 ≤ vietaSeqThree n ∧ vietaSeqThree n ≤ vietaSeqThree (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => norm_num [vietaSeqThree_add_two]
  | more n ih0 ih1 =>
    have h2 : vietaSeqThree (n + 2) = 3 * vietaSeqThree (n + 1) - 1 - vietaSeqThree n :=
      vietaSeqThree_add_two n
    have h3 : vietaSeqThree (n + 3) = 3 * vietaSeqThree (n + 2) - 1 - vietaSeqThree (n + 1) :=
      vietaSeqThree_add_two (n + 1)
    change _ ∧ vietaSeqThree (n + 1) ≤ vietaSeqThree (n + 2) at ih1
    change 2 ≤ vietaSeqThree (n + 2) ∧ vietaSeqThree (n + 2) ≤ vietaSeqThree (n + 3)
    omega

/-- Every term of `vietaSeqThree` is at least `2`. -/
theorem two_le_vietaSeqThree (n : ℕ) : 2 ≤ vietaSeqThree n :=
  (two_le_and_le_succ_vietaSeqThree n).1

/-- Every term of `vietaSeqThree` is strictly positive. -/
theorem vietaSeqThree_pos (n : ℕ) : 0 < vietaSeqThree n :=
  lt_of_lt_of_le (by decide) (two_le_vietaSeqThree n)

/-- `vietaSeqThree` is non-decreasing: `a_n ≤ a_{n+1}` for all `n`. -/
theorem vietaSeqThree_le_succ (n : ℕ) : vietaSeqThree n ≤ vietaSeqThree (n + 1) :=
  (two_le_and_le_succ_vietaSeqThree n).2

/-- `vietaSeqThree` is strictly increasing for `n ≥ 1`. -/
theorem vietaSeqThree_lt_succ {n : ℕ} (hn : 1 ≤ n) : vietaSeqThree n < vietaSeqThree (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := vietaSeqThree_add_two m
  have hle := vietaSeqThree_le_succ m
  have h2 := two_le_vietaSeqThree (m + 1)
  rw [show m + 1 + 1 = m + 2 from rfl]
  omega

/-- Consecutive terms `(a_n, a_{n+1})` of `vietaSeqThree` belong to `ratRecipSumSet 3`. -/
theorem vietaSeqThree_pair_mem_ratRecipSumSet (n : ℕ) :
    (vietaSeqThree n, vietaSeqThree (n + 1)) ∈ ratRecipSumSet 3 := by
  induction n with
  | zero =>
    exact diag_mem_ratRecipSumSet_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  | succ n ih =>
    have hjump : vietaJumpLeft 3 (vietaSeqThree n, vietaSeqThree (n + 1)) =
        (vietaSeqThree (n + 2), vietaSeqThree (n + 1)) := by
      simp [vietaJumpLeft_mk, vietaSeqThree_add_two]
    have hmem : (vietaSeqThree (n + 2), vietaSeqThree (n + 1)) ∈ ratRecipSumSet 3 := by
      rw [← hjump]
      exact vietaJumpLeft_mem_ratRecipSumSet ih
    exact swap_mem_ratRecipSumSet_iff.mp hmem

/-- Binet-style closed-form expression for `vietaSeqThree n` in `ℝ`:
`a_n = ((-1 + √5) / (2 * √5)) * ((3 + √5) / 2)^n + ((1 + √5) / (2 * √5)) * ((3 - √5) / 2)^n + 1`. -/
theorem coe_vietaSeqThree_eq_binet (n : ℕ) :
    (vietaSeqThree n : ℝ) =
      ((-1 + Real.sqrt 5) / (2 * Real.sqrt 5)) * ((3 + Real.sqrt 5) / 2) ^ n +
        ((1 + Real.sqrt 5) / (2 * Real.sqrt 5)) * ((3 - Real.sqrt 5) / 2) ^ n + 1 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := by positivity
  have ha_sq : ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1 := by
    linear_combination (1 / 4 : ℝ) * hsq5
  have hb_sq : ((3 - Real.sqrt 5) / 2) ^ 2 = 3 * ((3 - Real.sqrt 5) / 2) - 1 := by
    linear_combination (1 / 4 : ℝ) * hsq5
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [vietaSeqThree_zero, Int.cast_ofNat, pow_zero, mul_one]
    field_simp
    ring
  | one =>
    simp only [vietaSeqThree_one, Int.cast_ofNat, pow_one]
    field_simp
    ring
  | more n ih0 ih1 =>
    rw [vietaSeqThree_add_two]
    push_cast
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, ha_sq, hb_sq]
    ring

/-- Explicit table of values `a₀, …, a₁₀` of `vietaSeqThree` (OEIS A032908). -/
theorem vietaSeqThree_table :
    vietaSeqThree 0 = 2 ∧ vietaSeqThree 1 = 2 ∧ vietaSeqThree 2 = 3 ∧
      vietaSeqThree 3 = 6 ∧ vietaSeqThree 4 = 14 ∧ vietaSeqThree 5 = 35 ∧
      vietaSeqThree 6 = 90 ∧ vietaSeqThree 7 = 234 ∧ vietaSeqThree 8 = 611 ∧
      vietaSeqThree 9 = 1598 ∧ vietaSeqThree 10 = 4182 := by
  norm_num [vietaSeqThree_add_two]

/-- Fibonacci parametrization of `vietaSeqThree`: for every `n : ℕ`,
`a_n = F_{2n - 1} + 1` where `F` is the integer-indexed Fibonacci sequence `Int.fib`. -/
theorem vietaSeqThree_eq_fib (n : ℕ) :
    vietaSeqThree n = Int.fib (2 * (n : ℤ) - 1) + 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [coe_vietaSeqThree_eq_binet]
  push_cast
  rw [Real.coe_intFib_eq]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := by positivity
  have hphi_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hpsi_ne : Real.goldenConj ≠ 0 := Real.goldenConj_ne_zero
  have hphi_sq : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hpsi_sq : Real.goldenConj ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [Real.goldenConj]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hphi_zpow : Real.goldenRatio ^ (2 * (n : ℤ) - 1) =
      Real.goldenRatio⁻¹ * ((3 + Real.sqrt 5) / 2) ^ n := by
    rw [zpow_sub₀ hphi_ne, zpow_one, zpow_mul, zpow_natCast, div_eq_inv_mul]
    simp only [zpow_ofNat, hphi_sq]
  have hpsi_zpow : Real.goldenConj ^ (2 * (n : ℤ) - 1) =
      Real.goldenConj⁻¹ * ((3 - Real.sqrt 5) / 2) ^ n := by
    rw [zpow_sub₀ hpsi_ne, zpow_one, zpow_mul, zpow_natCast, div_eq_inv_mul]
    simp only [zpow_ofNat, hpsi_sq]
  rw [hphi_zpow, hpsi_zpow, Real.inv_goldenRatio, Real.inv_goldenConj,
    Real.goldenRatio, Real.goldenConj]
  field_simp
  ring

/-! ### Complete description of `ratRecipSumSet 3` -/

private theorem eq_vietaSeqThree_pair_aux :
    ∀ (m : ℕ) (a b : ℤ), (a, b) ∈ ratRecipSumSet 3 → a ≤ b → (a + b).toNat = m →
      ∃ n : ℕ, (a, b) = (vietaSeqThree n, vietaSeqThree (n + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hab_mem hab_le hm
    rcases lt_or_eq_of_le hab_le with hlt | rfl
    · have ha : 0 < a := pos_fst_of_mem_ratRecipSumSet hab_mem
      have hb : 0 < b := pos_snd_of_mem_ratRecipSumSet hab_mem
      set b' := (vietaJumpRight 3 (a, b)).2
      have hjump_mem : (a, b') ∈ ratRecipSumSet 3 := by
        simpa [b'] using vietaJumpRight_mem_ratRecipSumSet hab_mem
      have hswap_mem : (b, a) ∈ ratRecipSumSet 3 := swap_mem_ratRecipSumSet_iff.mpr hab_mem
      have hb'_le : b' ≤ a := by
        simpa [b', vietaJumpRight_snd, vietaJumpLeft_fst] using
          vietaJumpLeft_fst_le_of_gt hswap_mem hlt
      have hb'_pos : 0 < b' := pos_snd_of_mem_ratRecipSumSet hjump_mem
      have hba_mem : (b', a) ∈ ratRecipSumSet 3 := swap_mem_ratRecipSumSet_iff.mpr hjump_mem
      have hlt_nat : (b' + a).toNat < m := by
        rw [← hm]
        omega
      obtain ⟨k, hk⟩ := ih (b' + a).toNat hlt_nat b' a hba_mem hb'_le rfl
      have hb'_eq : b' = vietaSeqThree k := congrArg Prod.fst hk
      have ha_eq : a = vietaSeqThree (k + 1) := congrArg Prod.snd hk
      have hb_eq : b = vietaSeqThree (k + 2) := by
        have hdef : b' = 3 * a - 1 - b := rfl
        rw [vietaSeqThree_add_two, ← ha_eq, ← hb'_eq]
        omega
      exact ⟨k + 1, Prod.ext ha_eq hb_eq⟩
    · rcases diag_mem_ratRecipSumSet_iff.mp hab_mem with ⟨_, rfl⟩ | ⟨h4, _⟩
      · exact ⟨0, rfl⟩
      · omega

/-- Every ordered solution `(a, b) ∈ ratRecipSumSet 3` with `a ≤ b` is of the form
`(vietaSeqThree n, vietaSeqThree (n + 1))` for some `n : ℕ`. -/
theorem exists_vietaSeqThree_of_mem_ratRecipSumSet_three_of_le {a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet 3) (hab : a ≤ b) :
    ∃ n : ℕ, a = vietaSeqThree n ∧ b = vietaSeqThree (n + 1) := by
  obtain ⟨n, hn⟩ := eq_vietaSeqThree_pair_aux (a + b).toNat a b h hab rfl
  exact ⟨n, Prod.mk.inj hn⟩

/-- Every ordered solution `(a, b) ∈ ratRecipSumSet 3` with `a ≤ b` is of the form
`(F_{2n - 1} + 1, F_{2n + 1} + 1)` for some `n : ℕ`. -/
theorem exists_fib_of_mem_ratRecipSumSet_three_of_le {a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet 3) (hab : a ≤ b) :
    ∃ n : ℕ, a = Int.fib (2 * (n : ℤ) - 1) + 1 ∧ b = Int.fib (2 * (n : ℤ) + 1) + 1 := by
  obtain ⟨n, rfl, rfl⟩ := exists_vietaSeqThree_of_mem_ratRecipSumSet_three_of_le h hab
  refine ⟨n, vietaSeqThree_eq_fib n, ?_⟩
  rw [vietaSeqThree_eq_fib (n + 1)]
  push_cast
  ring_nf

/-- For `(a, b) ∈ ratRecipSumSet 3`, `a ≤ b` holds if and only if `(a, b)` is of the form
`(F_{2n - 1} + 1, F_{2n + 1} + 1)` for some `n : ℕ`. -/
theorem le_iff_exists_fib_of_mem_ratRecipSumSet_three {a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet 3) :
    a ≤ b ↔
      ∃ n : ℕ, a = Int.fib (2 * (n : ℤ) - 1) + 1 ∧ b = Int.fib (2 * (n : ℤ) + 1) + 1 := by
  refine ⟨exists_fib_of_mem_ratRecipSumSet_three_of_le h, ?_⟩
  rintro ⟨n, rfl, rfl⟩
  have hle := vietaSeqThree_le_succ n
  rw [vietaSeqThree_eq_fib n, vietaSeqThree_eq_fib (n + 1)] at hle
  push_cast at hle
  rwa [show 2 * ((n : ℤ) + 1) - 1 = 2 * (n : ℤ) + 1 by ring] at hle

/-- Complete classification of `ratRecipSumSet 3` in terms of `Int.fib`:
`S_3 = {(F_{2n-1} + 1, F_{2n+1} + 1) : n ≥ 0} ∪ {(F_{2n+1} + 1, F_{2n-1} + 1) : n ≥ 1}`. -/
theorem mem_ratRecipSumSet_three_iff {p : ℤ × ℤ} :
    p ∈ ratRecipSumSet 3 ↔
      (∃ n : ℕ, p = (Int.fib (2 * (n : ℤ) - 1) + 1, Int.fib (2 * (n : ℤ) + 1) + 1)) ∨
        (∃ n : ℕ, 1 ≤ n ∧ p = (Int.fib (2 * (n : ℤ) + 1) + 1, Int.fib (2 * (n : ℤ) - 1) + 1)) := by
  have hfib_pair : ∀ n : ℕ,
      (vietaSeqThree n, vietaSeqThree (n + 1)) =
        (Int.fib (2 * (n : ℤ) - 1) + 1, Int.fib (2 * (n : ℤ) + 1) + 1) := by
    intro n
    refine Prod.ext (vietaSeqThree_eq_fib n) ?_
    rw [vietaSeqThree_eq_fib (n + 1)]
    push_cast
    ring_nf
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    rcases le_or_gt a b with hab | hba
    · obtain ⟨n, hn⟩ := eq_vietaSeqThree_pair_aux (a + b).toNat a b hp hab rfl
      exact Or.inl ⟨n, hn.trans (hfib_pair n)⟩
    · have hswap : (b, a) ∈ ratRecipSumSet 3 := swap_mem_ratRecipSumSet_iff.mpr hp
      obtain ⟨n, hn⟩ := eq_vietaSeqThree_pair_aux (b + a).toNat b a hswap (le_of_lt hba) rfl
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn
        simp only [vietaSeqThree_zero, zero_add, vietaSeqThree_one] at hba
        omega
      refine Or.inr ⟨n, hn1, ?_⟩
      have hsw := congrArg Prod.swap (hn.trans (hfib_pair n))
      simpa using hsw
  · rintro (⟨n, h⟩ | ⟨n, _, h⟩)
    · rw [h, ← hfib_pair n]
      exact vietaSeqThree_pair_mem_ratRecipSumSet n
    · have hmem := vietaSeqThree_pair_mem_ratRecipSumSet n
      rw [hfib_pair n] at hmem
      rw [h]
      exact swap_mem_ratRecipSumSet_iff.mp hmem

/-- Set-equality form of `mem_ratRecipSumSet_three_iff`. -/
theorem ratRecipSumSet_three_eq :
    ratRecipSumSet 3 =
      {p : ℤ × ℤ | ∃ n : ℕ, p = (Int.fib (2 * (n : ℤ) - 1) + 1, Int.fib (2 * (n : ℤ) + 1) + 1)} ∪
        {p : ℤ × ℤ | ∃ n : ℕ, 1 ≤ n ∧
          p = (Int.fib (2 * (n : ℤ) + 1) + 1, Int.fib (2 * (n : ℤ) - 1) + 1)} := by
  ext p
  exact mem_ratRecipSumSet_three_iff

/-- Sample solutions `(2, 2), (3, 2), (6, 3), (14, 6), (35, 14), (90, 35), (234, 90), (611, 234)`
belong to `ratRecipSumSet 3`. -/
theorem sample_mem_ratRecipSumSet_three :
    (2, 2) ∈ ratRecipSumSet 3 ∧ (3, 2) ∈ ratRecipSumSet 3 ∧
      (6, 3) ∈ ratRecipSumSet 3 ∧ (14, 6) ∈ ratRecipSumSet 3 ∧
      (35, 14) ∈ ratRecipSumSet 3 ∧ (90, 35) ∈ ratRecipSumSet 3 ∧
      (234, 90) ∈ ratRecipSumSet 3 ∧ (611, 234) ∈ ratRecipSumSet 3 := by
  simp only [mem_ratRecipSumSet_iff_quad]
  norm_num

/-! ### Case `k = 4`: Vieta sequence, Binet formula, and solution set -/

/-- Recursive Vieta-generated sequence `{b_n}_{n ≥ 0}` for `k = 4`, starting at `(b₀, b₁) = (1, 1)`
and satisfying `b_{n+2} = 4 * b_{n+1} - 1 - b_n`. -/
def vietaSeqFour : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 4 * vietaSeqFour (n + 1) - 1 - vietaSeqFour n

/-- Recursive characterization of `vietaSeqFour`. -/
theorem vietaSeqFour_def (n : ℕ) :
    vietaSeqFour n = match n with
      | 0 => 1
      | 1 => 1
      | n + 2 => 4 * vietaSeqFour (n + 1) - 1 - vietaSeqFour n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `vietaSeqFour 0 = 1`. -/
@[simp, grind =]
theorem vietaSeqFour_zero : vietaSeqFour 0 = 1 :=
  rfl

/-- Base value `vietaSeqFour 1 = 1`. -/
@[simp, grind =]
theorem vietaSeqFour_one : vietaSeqFour 1 = 1 :=
  rfl

/-- Recurrence step `vietaSeqFour (n + 2) = 4 * vietaSeqFour (n + 1) - 1 - vietaSeqFour n`. -/
@[simp, grind =]
theorem vietaSeqFour_add_two (n : ℕ) :
    vietaSeqFour (n + 2) = 4 * vietaSeqFour (n + 1) - 1 - vietaSeqFour n :=
  rfl

/-- Vieta root-sum relation `b_{n+2} + b_n = 4 * b_{n+1} - 1` for `vietaSeqFour`. -/
theorem vietaSeqFour_add_prev (n : ℕ) :
    vietaSeqFour (n + 2) + vietaSeqFour n = 4 * vietaSeqFour (n + 1) - 1 := by
  rw [vietaSeqFour_add_two]
  ring

/-- Vieta root-product relation `b_{n+2} * b_n = b_{n+1}^2 + b_{n+1}` for `vietaSeqFour`. -/
theorem vietaSeqFour_mul_add_two (n : ℕ) :
    vietaSeqFour (n + 2) * vietaSeqFour n = vietaSeqFour (n + 1) ^ 2 + vietaSeqFour (n + 1) := by
  induction n with
  | zero => norm_num [vietaSeqFour_add_two]
  | succ n ih =>
    have h1 := vietaSeqFour_add_two n
    have h2 := vietaSeqFour_add_two (n + 1)
    linear_combination ih + vietaSeqFour (n + 1) * h2 - vietaSeqFour (n + 2) * h1

private theorem one_le_and_le_succ_vietaSeqFour (n : ℕ) :
    1 ≤ vietaSeqFour n ∧ vietaSeqFour n ≤ vietaSeqFour (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => norm_num [vietaSeqFour_add_two]
  | more n ih0 ih1 =>
    have h2 : vietaSeqFour (n + 2) = 4 * vietaSeqFour (n + 1) - 1 - vietaSeqFour n :=
      vietaSeqFour_add_two n
    have h3 : vietaSeqFour (n + 3) = 4 * vietaSeqFour (n + 2) - 1 - vietaSeqFour (n + 1) :=
      vietaSeqFour_add_two (n + 1)
    change _ ∧ vietaSeqFour (n + 1) ≤ vietaSeqFour (n + 2) at ih1
    change 1 ≤ vietaSeqFour (n + 2) ∧ vietaSeqFour (n + 2) ≤ vietaSeqFour (n + 3)
    omega

/-- Every term of `vietaSeqFour` is at least `1`. -/
theorem one_le_vietaSeqFour (n : ℕ) : 1 ≤ vietaSeqFour n :=
  (one_le_and_le_succ_vietaSeqFour n).1

/-- Every term of `vietaSeqFour` is strictly positive. -/
theorem vietaSeqFour_pos (n : ℕ) : 0 < vietaSeqFour n :=
  lt_of_lt_of_le (by decide) (one_le_vietaSeqFour n)

/-- `vietaSeqFour` is non-decreasing: `b_n ≤ b_{n+1}` for all `n`. -/
theorem vietaSeqFour_le_succ (n : ℕ) : vietaSeqFour n ≤ vietaSeqFour (n + 1) :=
  (one_le_and_le_succ_vietaSeqFour n).2

/-- `vietaSeqFour` is strictly increasing for `n ≥ 1`. -/
theorem vietaSeqFour_lt_succ {n : ℕ} (hn : 1 ≤ n) : vietaSeqFour n < vietaSeqFour (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := vietaSeqFour_add_two m
  have hle := vietaSeqFour_le_succ m
  have h2 := one_le_vietaSeqFour (m + 1)
  rw [show m + 1 + 1 = m + 2 from rfl]
  omega

/-- Consecutive terms `(b_n, b_{n+1})` of `vietaSeqFour` belong to `ratRecipSumSet 4`. -/
theorem vietaSeqFour_pair_mem_ratRecipSumSet (n : ℕ) :
    (vietaSeqFour n, vietaSeqFour (n + 1)) ∈ ratRecipSumSet 4 := by
  induction n with
  | zero =>
    exact diag_mem_ratRecipSumSet_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  | succ n ih =>
    have hjump : vietaJumpLeft 4 (vietaSeqFour n, vietaSeqFour (n + 1)) =
        (vietaSeqFour (n + 2), vietaSeqFour (n + 1)) := by
      simp [vietaJumpLeft_mk, vietaSeqFour_add_two]
    have hmem : (vietaSeqFour (n + 2), vietaSeqFour (n + 1)) ∈ ratRecipSumSet 4 := by
      rw [← hjump]
      exact vietaJumpLeft_mem_ratRecipSumSet ih
    exact swap_mem_ratRecipSumSet_iff.mp hmem

/-- Binet-style closed-form expression for `vietaSeqFour n` in `ℝ`:
`b_n = ((3 - √3) / 12) * (2 + √3)^n + ((3 + √3) / 12) * (2 - √3)^n + 1 / 2`. -/
theorem coe_vietaSeqFour_eq_binet (n : ℕ) :
    (vietaSeqFour n : ℝ) =
      ((3 - Real.sqrt 3) / 12) * (2 + Real.sqrt 3) ^ n +
        ((3 + Real.sqrt 3) / 12) * (2 - Real.sqrt 3) ^ n + 1 / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_sq : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by
    linear_combination (1 : ℝ) * hsq3
  have hb_sq : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by
    linear_combination (1 : ℝ) * hsq3
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [vietaSeqFour_zero, Int.cast_one, pow_zero, mul_one]
    ring
  | one =>
    simp only [vietaSeqFour_one, Int.cast_one, pow_one]
    linear_combination (1 / 6 : ℝ) * hsq3
  | more n ih0 ih1 =>
    rw [vietaSeqFour_add_two]
    push_cast
    rw [ih0, ih1, pow_add _ n 2, pow_add _ n 2, ha_sq, hb_sq]
    ring

/-- Explicit table of values `b₀, …, b₁₀` of `vietaSeqFour` (OEIS A101879). -/
theorem vietaSeqFour_table :
    vietaSeqFour 0 = 1 ∧ vietaSeqFour 1 = 1 ∧ vietaSeqFour 2 = 2 ∧
      vietaSeqFour 3 = 6 ∧ vietaSeqFour 4 = 21 ∧ vietaSeqFour 5 = 77 ∧
      vietaSeqFour 6 = 286 ∧ vietaSeqFour 7 = 1066 ∧ vietaSeqFour 8 = 3977 ∧
      vietaSeqFour 9 = 14841 ∧ vietaSeqFour 10 = 55386 := by
  norm_num [vietaSeqFour_add_two]

/-! ### Complete description of `ratRecipSumSet 4` and main classification -/

private theorem eq_vietaSeqFour_pair_aux :
    ∀ (m : ℕ) (a b : ℤ), (a, b) ∈ ratRecipSumSet 4 → a ≤ b → (a + b).toNat = m →
      ∃ n : ℕ, (a, b) = (vietaSeqFour n, vietaSeqFour (n + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hab_mem hab_le hm
    rcases lt_or_eq_of_le hab_le with hlt | rfl
    · have ha : 0 < a := pos_fst_of_mem_ratRecipSumSet hab_mem
      have hb : 0 < b := pos_snd_of_mem_ratRecipSumSet hab_mem
      set b' := (vietaJumpRight 4 (a, b)).2
      have hjump_mem : (a, b') ∈ ratRecipSumSet 4 := by
        simpa [b'] using vietaJumpRight_mem_ratRecipSumSet hab_mem
      have hswap_mem : (b, a) ∈ ratRecipSumSet 4 := swap_mem_ratRecipSumSet_iff.mpr hab_mem
      have hb'_le : b' ≤ a := by
        simpa [b', vietaJumpRight_snd, vietaJumpLeft_fst] using
          vietaJumpLeft_fst_le_of_gt hswap_mem hlt
      have hb'_pos : 0 < b' := pos_snd_of_mem_ratRecipSumSet hjump_mem
      have hba_mem : (b', a) ∈ ratRecipSumSet 4 := swap_mem_ratRecipSumSet_iff.mpr hjump_mem
      have hlt_nat : (b' + a).toNat < m := by
        rw [← hm]
        omega
      obtain ⟨k, hk⟩ := ih (b' + a).toNat hlt_nat b' a hba_mem hb'_le rfl
      have hb'_eq : b' = vietaSeqFour k := congrArg Prod.fst hk
      have ha_eq : a = vietaSeqFour (k + 1) := congrArg Prod.snd hk
      have hb_eq : b = vietaSeqFour (k + 2) := by
        have hdef : b' = 4 * a - 1 - b := rfl
        rw [vietaSeqFour_add_two, ← ha_eq, ← hb'_eq]
        omega
      exact ⟨k + 1, Prod.ext ha_eq hb_eq⟩
    · rcases diag_mem_ratRecipSumSet_iff.mp hab_mem with ⟨h3, _⟩ | ⟨_, rfl⟩
      · omega
      · exact ⟨0, rfl⟩

/-- Every ordered solution `(a, b) ∈ ratRecipSumSet 4` with `a ≤ b` is of the form
`(vietaSeqFour n, vietaSeqFour (n + 1))` for some `n : ℕ`. -/
theorem exists_vietaSeqFour_of_mem_ratRecipSumSet_four_of_le {a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet 4) (hab : a ≤ b) :
    ∃ n : ℕ, a = vietaSeqFour n ∧ b = vietaSeqFour (n + 1) := by
  obtain ⟨n, hn⟩ := eq_vietaSeqFour_pair_aux (a + b).toNat a b h hab rfl
  exact ⟨n, Prod.mk.inj hn⟩

/-- Complete classification of `ratRecipSumSet 4` in terms of `vietaSeqFour`:
`S_4 = {(b_n, b_{n+1}) : n ≥ 0} ∪ {(b_{n+1}, b_n) : n ≥ 1}`. -/
theorem mem_ratRecipSumSet_four_iff {p : ℤ × ℤ} :
    p ∈ ratRecipSumSet 4 ↔
      (∃ n : ℕ, p = (vietaSeqFour n, vietaSeqFour (n + 1))) ∨
        (∃ n : ℕ, 1 ≤ n ∧ p = (vietaSeqFour (n + 1), vietaSeqFour n)) := by
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    rcases le_or_gt a b with hab | hba
    · obtain ⟨n, hn⟩ := eq_vietaSeqFour_pair_aux (a + b).toNat a b hp hab rfl
      exact Or.inl ⟨n, hn⟩
    · have hswap : (b, a) ∈ ratRecipSumSet 4 := swap_mem_ratRecipSumSet_iff.mpr hp
      obtain ⟨n, hn⟩ := eq_vietaSeqFour_pair_aux (b + a).toNat b a hswap (le_of_lt hba) rfl
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn
        simp only [vietaSeqFour_zero, zero_add, vietaSeqFour_one] at hba
        omega
      exact Or.inr ⟨n, hn1, congrArg Prod.swap hn⟩
  · rintro (⟨n, h⟩ | ⟨n, _, h⟩)
    · rw [h]
      exact vietaSeqFour_pair_mem_ratRecipSumSet n
    · rw [h]
      exact swap_mem_ratRecipSumSet_iff.mp (vietaSeqFour_pair_mem_ratRecipSumSet n)

/-- Set-equality form of `mem_ratRecipSumSet_four_iff`. -/
theorem ratRecipSumSet_four_eq :
    ratRecipSumSet 4 =
      {p : ℤ × ℤ | ∃ n : ℕ, p = (vietaSeqFour n, vietaSeqFour (n + 1))} ∪
        {p : ℤ × ℤ | ∃ n : ℕ, 1 ≤ n ∧ p = (vietaSeqFour (n + 1), vietaSeqFour n)} := by
  ext p
  exact mem_ratRecipSumSet_four_iff

/-- Sample solutions `(1, 1), (2, 1), (6, 2), (21, 6), (77, 21), (286, 77)` belong to
`ratRecipSumSet 4`. -/
theorem sample_mem_ratRecipSumSet_four :
    (1, 1) ∈ ratRecipSumSet 4 ∧ (2, 1) ∈ ratRecipSumSet 4 ∧
      (6, 2) ∈ ratRecipSumSet 4 ∧ (21, 6) ∈ ratRecipSumSet 4 ∧
      (77, 21) ∈ ratRecipSumSet 4 ∧ (286, 77) ∈ ratRecipSumSet 4 := by
  simp only [mem_ratRecipSumSet_iff_quad]
  norm_num

/-- Complete classification of positive integer solutions `(a, b)` to
`(a + 1) / b + (b + 1) / a = k` (`k ∈ ℤ`), showing `k ∈ {3, 4}`, Vieta-flip generation from
the unique minimal-coordinate-sum solutions `(2, 2)` and `(1, 1)` (with the ascending-sequence
converse for distinct coordinates), and the Fibonacci parametrization for `k = 3`. -/
theorem main_classification_theorem {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    (k = 3 ∨ k = 4) ∧
      (a ≠ b → ∃ u : ℤ, IsMinCoordSumSol k (u, u) ∧
        Relation.TransGen (IsVietaFlipStep k) (u, u) (a, b)) ∧
      (∀ p₀ q : ℤ × ℤ, IsMinCoordSumSol k p₀ →
        Relation.ReflTransGen (IsAscendingVietaFlipStep k) p₀ q →
        q ∈ ratRecipSumSet k ∧ (q ≠ p₀ → q.1 ≠ q.2)) ∧
      (k = 3 → (∀ p : ℤ × ℤ, IsMinCoordSumSol 3 p ↔ p = (2, 2)) ∧
        (∀ p ∈ ratRecipSumSet 3, Relation.ReflTransGen (IsVietaFlipStep 3) (2, 2) p) ∧
        (∀ a' b' : ℤ, (a', b') ∈ ratRecipSumSet 3 → a' ≤ b' →
          ∃ n : ℕ, a' = Int.fib (2 * (n : ℤ) - 1) + 1 ∧
            b' = Int.fib (2 * (n : ℤ) + 1) + 1)) ∧
      (k = 4 → (∀ p : ℤ × ℤ, IsMinCoordSumSol 4 p ↔ p = (1, 1)) ∧
        (∀ p ∈ ratRecipSumSet 4, Relation.ReflTransGen (IsVietaFlipStep 4) (1, 1) p)) := by
  refine ⟨eq_three_or_eq_four_of_mem_ratRecipSumSet h, fun hne ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu_min, hchain⟩ := exists_minCoordSumSol_transGen_ascending_of_ne h hne
    exact ⟨u, hu_min, hchain.lift _ fun _ _ hs ↦ hs.toIsVietaFlipStep⟩
  · intro p₀ q hp₀ hsteps
    obtain ⟨hq, _, hne⟩ := mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep hp₀ hsteps
    exact ⟨hq, fun hqp ↦ (hne hqp).2⟩
  · rintro rfl
    refine ⟨fun _ ↦ isMinCoordSumSol_three_iff, fun p hp ↦ ?_,
      fun a' b' h' hab' ↦ exists_fib_of_mem_ratRecipSumSet_three_of_le h' hab'⟩
    obtain ⟨u, hu_min, hchain⟩ := exists_minCoordSumSol_reflTransGen_ascending hp
    have hu_eq : (u, u) = (2, 2) := isMinCoordSumSol_three_iff.mp hu_min
    rw [← hu_eq]
    exact hchain.lift _ fun _ _ hs ↦ hs.toIsVietaFlipStep
  · rintro rfl
    refine ⟨fun _ ↦ isMinCoordSumSol_four_iff, fun p hp ↦ ?_⟩
    obtain ⟨u, hu_min, hchain⟩ := exists_minCoordSumSol_reflTransGen_ascending hp
    have hu_eq : (u, u) = (1, 1) := isMinCoordSumSol_four_iff.mp hu_min
    rw [← hu_eq]
    exact hchain.lift _ fun _ _ hs ↦ hs.toIsVietaFlipStep

end Papers.arxiv_2605_19083
