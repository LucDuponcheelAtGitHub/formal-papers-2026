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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2605_19083.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Generalizations, Limitations of Vieta Jumping, and Open Problems (`arxiv-2605.19083`)

Section 4 of Steven J. Miller, Dimitrios Nikolakopoulos, and Anitha Srinivasan,
*"Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation"*
(`arXiv:2605.19083v2`, `FibNumbVietaJumpRatDiophEq_MNS_v10.tex`, Section 4, lines 879–1018).

## Main declarations

* `ratRecipSumGenSet`, `vietaJumpGenLeft`, `vietaJumpGenRight`, `two_lt_of_mem_ratRecipSumGenSet`,
  `ratRecipSumGenSet_eq_empty_of_le_two`, `diag_mem_ratRecipSumGenSet_iff`,
  `exists_diag_mem_ratRecipSumGenSet_iff`, `vietaJumpGenLeft_fst_bounds_of_gt`,
  `eq_three_or_four_or_six_of_mem_ratRecipSumGenSet_two`, `ratRecipSumGenSet_two_nonempty_iff`,
  `gcd_sq_dvd_two_mul_add_of_mem_ratRecipSumGenSet_two`, `NormalizedSumTwoConjecture`,
  `normalizedSumTwo_attainment_examples`: generalized equation `(a + r) / b + (b + r) / a = k`,
  diagonal characterization, non-diagonal Vieta jump bound, `r = 2` descent classification, and the
  `r = 2` normalized-sum conjecture with attainment witnesses.
* `ratRecipSumThreeVarIntSet`, `ratRecipSumThreeVarRatSet`, `vietaJumpThreeVarFst`,
  `vietaJumpThreeVarSnd`, `vietaJumpThreeVarThd`, `vietaJumpThreeVar_four_seven_fst`,
  `not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum`,
  `vietaJumpThreeVar_four_seven_snd_and_thd_repaired`,
  `no_diag_mem_ratRecipSumThreeVarIntSet_two_seven`,
  `seven_eighteen_forty_mem_ratRecipSumThreeVarIntSet`,
  `sixty_five_le_add_of_mem_ratRecipSumThreeVarIntSet_two_seven`: three-variable cyclic equation
  `(a + r) / b + (b + r) / c + (c + r) / a = k`, rational Vieta jumps, the `r = 4, k = 7` example,
  and minimal sum `65` at `(7, 18, 40)` for `r = 2, k = 7`.
* `ratRecipSumCyclicSet`, `ratRecipSumPolyCyclicSet`, `ratRecipSumThreeVarSymSet`: `m`-variable
  cyclic, polynomial, and symmetric three-variable open-problem solution sets.

## Source correspondence

* `FibNumbVietaJumpRatDiophEq_MNS_v10.tex` (`arXiv:2605.19083v2`):
  - Subsection 4.1 (, , Remark and Conjecture at lines 882–958):
    `ratRecipSumGenSet`, `vietaJumpGenLeft`, `vietaJumpGenRight`,
    `two_lt_of_mem_ratRecipSumGenSet`, `ratRecipSumGenSet_eq_empty_of_le_two`,
    `diag_mem_ratRecipSumGenSet_iff`, `exists_diag_mem_ratRecipSumGenSet_iff`,
    `vietaJumpGenLeft_fst_bounds_of_gt`, `vietaJumpGenLeft_fst_lt_of_two_of_gt`,
    `diag_mem_ratRecipSumGenSet_two_iff`, `exists_diag_reflTransGen_of_mem_ratRecipSumGenSet_two`,
    `eq_three_or_four_or_six_of_mem_ratRecipSumGenSet_two`, `ratRecipSumGenSet_two_nonempty_iff`,
    `gcd_sq_dvd_two_mul_add_of_mem_ratRecipSumGenSet_two`, `NormalizedSumTwoConjecture`,
    `normalizedSumTwo_attainment_examples`.
  - Subsection 4.2 (, , Examples at lines 961–993):
    `ratRecipSumThreeVarIntSet`, `ratRecipSumThreeVarRatSet`, `vietaJumpThreeVarFst`,
    `vietaJumpThreeVarSnd`, `vietaJumpThreeVarThd`, `mul_vietaJumpThreeVarFst_fst_of_mem`,
    `mem_ratRecipSumThreeVarIntSet_four_seven`, `vietaJumpThreeVar_four_seven_fst`,
    `not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum`,
    `vietaJumpThreeVar_four_seven_snd_and_thd_repaired`,
    `no_diag_mem_ratRecipSumThreeVarIntSet_two_seven`,
    `seven_eighteen_forty_mem_ratRecipSumThreeVarIntSet`,
    `sixty_five_le_add_of_mem_ratRecipSumThreeVarIntSet_two_seven`.
  - Subsection 4.3 (, lines 994–1018):
    `ratRecipSumCyclicSet`, `mem_ratRecipSumCyclicSet_two_iff`,
    `mem_ratRecipSumCyclicSet_three_iff`, `ratRecipSumPolyCyclicSet`,
    `ratRecipSumPolyCyclicSet_add_const_eq`, `ratRecipSumThreeVarSymSet`.

## Formalization notes

* Section 4.2, Example 4.3 (`r = 4, k = 7`, lines 981 and 983): the paper swaps the non-integral
  coordinates in the second and third Vieta jumps of `(66, 48, 352)`, printing
  `(66, 39 / 4, 352)` and `(66, 48, 1540 / 3)`. Neither triple is a solution
  (`not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum`); the true Vieta jumps are
  `(66, 1540 / 3, 352)` and `(66, 48, 39 / 4)`
  (`vietaJumpThreeVar_four_seven_snd_and_thd_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2605_19083

open scoped Polynomial

/-! ### Subsection 4.1: Generalized equation `(a + r) / b + (b + r) / a = k` -/

/-- Positive integer solutions `(a, b)` of `((a : ℚ) + r) / b + ((b : ℚ) + r) / a = k`. -/
def ratRecipSumGenSet (r k : ℤ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧
    ((p.1 : ℚ) + (r : ℚ)) / (p.2 : ℚ) + ((p.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) = (k : ℚ)}

/-- Definitional equality for `ratRecipSumGenSet`. -/
theorem ratRecipSumGenSet_def (r k : ℤ) :
    ratRecipSumGenSet r k = {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧
      ((p.1 : ℚ) + (r : ℚ)) / (p.2 : ℚ) + ((p.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) = (k : ℚ)} :=
  rfl

/-- Membership characterization for `(a, b)` in `ratRecipSumGenSet r k`. -/
@[simp, grind =]
theorem mem_ratRecipSumGenSet_iff {r k a b : ℤ} :
    (a, b) ∈ ratRecipSumGenSet r k ↔ 0 < a ∧ 0 < b ∧
      ((a : ℚ) + (r : ℚ)) / (b : ℚ) + ((b : ℚ) + (r : ℚ)) / (a : ℚ) = (k : ℚ) :=
  Iff.rfl

/-- Equivalent cleared quadratic characterization of `ratRecipSumGenSet r k` over `ℤ`. -/
theorem mem_ratRecipSumGenSet_iff_quad {r k a b : ℤ} :
    (a, b) ∈ ratRecipSumGenSet r k ↔
      0 < a ∧ 0 < b ∧ a ^ 2 + r * a + b ^ 2 + r * b = k * a * b := by
  rw [mem_ratRecipSumGenSet_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ?_
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  constructor
  · intro h
    field_simp at h
    exact Int.cast_injective (by push_cast; linarith :
      ((a ^ 2 + r * a + b ^ 2 + r * b : ℤ) : ℚ) = ((k * a * b : ℤ) : ℚ))
  · intro h
    have hq : ((a ^ 2 + r * a + b ^ 2 + r * b : ℤ) : ℚ) = ((k * a * b : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    field_simp
    linarith

/-- Specialization `r = 1` of `ratRecipSumGenSet r k` recovers `ratRecipSumSet k`. -/
theorem ratRecipSumGenSet_one_eq (k : ℤ) : ratRecipSumGenSet 1 k = ratRecipSumSet k := by
  ext ⟨a, b⟩
  rw [mem_ratRecipSumGenSet_iff, mem_ratRecipSumSet_iff]
  norm_num

/-- Symmetry of `ratRecipSumGenSet r k` under coordinate swap. -/
@[simp, grind =]
theorem swap_mem_ratRecipSumGenSet_iff {r k : ℤ} {p : ℤ × ℤ} :
    p.swap ∈ ratRecipSumGenSet r k ↔ p ∈ ratRecipSumGenSet r k := by
  rcases p with ⟨a, b⟩
  simp only [Prod.swap_prod_mk, mem_ratRecipSumGenSet_iff_quad]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linear_combination h3⟩

/-- Generalized left Vieta jump replacing `a` by `k * b - r - a`. -/
def vietaJumpGenLeft (r k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (k * p.2 - r - p.1, p.2)

/-- Definitional equality for `vietaJumpGenLeft`. -/
theorem vietaJumpGenLeft_def (r k : ℤ) (p : ℤ × ℤ) :
    vietaJumpGenLeft r k p = (k * p.2 - r - p.1, p.2) := rfl

/-- Evaluation of `vietaJumpGenLeft` on `(a, b)`. -/
@[simp, grind =]
theorem vietaJumpGenLeft_mk (r k a b : ℤ) :
    vietaJumpGenLeft r k (a, b) = (k * b - r - a, b) := rfl

/-- First coordinate of `vietaJumpGenLeft r k p`. -/
@[simp, grind =]
theorem vietaJumpGenLeft_fst (r k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpGenLeft r k p).1 = k * p.2 - r - p.1 := rfl

/-- Second coordinate of `vietaJumpGenLeft r k p`. -/
@[simp, grind =]
theorem vietaJumpGenLeft_snd (r k : ℤ) (p : ℤ × ℤ) : (vietaJumpGenLeft r k p).2 = p.2 := rfl

/-- `vietaJumpGenLeft r k` is an involution. -/
@[simp]
theorem vietaJumpGenLeft_vietaJumpGenLeft (r k : ℤ) (p : ℤ × ℤ) :
    vietaJumpGenLeft r k (vietaJumpGenLeft r k p) = p := by
  rcases p with ⟨a, b⟩; exact Prod.ext (by dsimp; ring) rfl

/-- Generalized right Vieta jump replacing `b` by `k * a - r - b`. -/
def vietaJumpGenRight (r k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, k * p.1 - r - p.2)

/-- Definitional equality for `vietaJumpGenRight`. -/
theorem vietaJumpGenRight_def (r k : ℤ) (p : ℤ × ℤ) :
    vietaJumpGenRight r k p = (p.1, k * p.1 - r - p.2) := rfl

/-- Evaluation of `vietaJumpGenRight` on `(a, b)`. -/
@[simp, grind =]
theorem vietaJumpGenRight_mk (r k a b : ℤ) :
    vietaJumpGenRight r k (a, b) = (a, k * a - r - b) := rfl

/-- First coordinate of `vietaJumpGenRight r k p`. -/
@[simp, grind =]
theorem vietaJumpGenRight_fst (r k : ℤ) (p : ℤ × ℤ) : (vietaJumpGenRight r k p).1 = p.1 := rfl

/-- Second coordinate of `vietaJumpGenRight r k p`. -/
@[simp, grind =]
theorem vietaJumpGenRight_snd (r k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpGenRight r k p).2 = k * p.1 - r - p.2 := rfl

/-- `vietaJumpGenRight r k` is an involution. -/
@[simp]
theorem vietaJumpGenRight_vietaJumpGenRight (r k : ℤ) (p : ℤ × ℤ) :
    vietaJumpGenRight r k (vietaJumpGenRight r k p) = p := by
  rcases p with ⟨a, b⟩; exact Prod.ext rfl (by dsimp; ring)

/-- Swapping coordinates intertwines `vietaJumpGenLeft` and `vietaJumpGenRight`. -/
theorem swap_vietaJumpGenLeft (r k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpGenLeft r k p).swap = vietaJumpGenRight r k p.swap := rfl

/-- Swapping coordinates intertwines `vietaJumpGenRight` and `vietaJumpGenLeft`. -/
theorem swap_vietaJumpGenRight (r k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpGenRight r k p).swap = vietaJumpGenLeft r k p.swap := rfl

/-- Vieta root-sum relation in the first coordinate for `vietaJumpGenLeft`. -/
theorem add_vietaJumpGenLeft_fst (r k a b : ℤ) :
    a + (vietaJumpGenLeft r k (a, b)).1 = k * b - r := by
  simp only [vietaJumpGenLeft_fst]; ring

/-- Vieta root-product relation in the first coordinate for `vietaJumpGenLeft`. -/
theorem mul_vietaJumpGenLeft_fst_of_mem_ratRecipSumGenSet {r k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet r k) :
    a * (vietaJumpGenLeft r k (a, b)).1 = b ^ 2 + r * b := by
  have hq := (mem_ratRecipSumGenSet_iff_quad.mp h).2.2
  simp only [vietaJumpGenLeft_fst]; linear_combination -hq

/-- Vieta root-sum relation in the second coordinate for `vietaJumpGenRight`. -/
theorem add_vietaJumpGenRight_snd (r k a b : ℤ) :
    b + (vietaJumpGenRight r k (a, b)).2 = k * a - r := by
  simp only [vietaJumpGenRight_snd]; ring

/-- Vieta root-product relation in the second coordinate for `vietaJumpGenRight`. -/
theorem mul_vietaJumpGenRight_snd_of_mem_ratRecipSumGenSet {r k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet r k) :
    b * (vietaJumpGenRight r k (a, b)).2 = a ^ 2 + r * a := by
  have hq := (mem_ratRecipSumGenSet_iff_quad.mp h).2.2
  simp only [vietaJumpGenRight_snd]; linear_combination -hq

/-- When `0 < r`, `ratRecipSumGenSet r k` is closed under `vietaJumpGenLeft r k`. -/
theorem vietaJumpGenLeft_mem_ratRecipSumGenSet {r k : ℤ} (hr : 0 < r) {p : ℤ × ℤ}
    (h : p ∈ ratRecipSumGenSet r k) : vietaJumpGenLeft r k p ∈ ratRecipSumGenSet r k := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumGenSet_iff_quad.mp h
  have hprod : a * (k * b - r - a) = b ^ 2 + r * b := by linear_combination -hq
  have ha' : 0 < k * b - r - a := by nlinarith
  exact mem_ratRecipSumGenSet_iff_quad.mpr ⟨ha', hb, by linear_combination hq⟩

/-- Equivalence for `vietaJumpGenLeft r k p ∈ ratRecipSumGenSet r k` when `0 < r`. -/
@[simp, grind =]
theorem vietaJumpGenLeft_mem_ratRecipSumGenSet_iff {r k : ℤ} (hr : 0 < r) {p : ℤ × ℤ} :
    vietaJumpGenLeft r k p ∈ ratRecipSumGenSet r k ↔ p ∈ ratRecipSumGenSet r k :=
  ⟨fun h ↦ vietaJumpGenLeft_vietaJumpGenLeft r k p ▸
    vietaJumpGenLeft_mem_ratRecipSumGenSet hr h, vietaJumpGenLeft_mem_ratRecipSumGenSet hr⟩

/-- When `0 < r`, `ratRecipSumGenSet r k` is closed under `vietaJumpGenRight r k`. -/
theorem vietaJumpGenRight_mem_ratRecipSumGenSet {r k : ℤ} (hr : 0 < r) {p : ℤ × ℤ}
    (h : p ∈ ratRecipSumGenSet r k) : vietaJumpGenRight r k p ∈ ratRecipSumGenSet r k := by
  rw [← swap_mem_ratRecipSumGenSet_iff, swap_vietaJumpGenRight]
  exact vietaJumpGenLeft_mem_ratRecipSumGenSet hr (swap_mem_ratRecipSumGenSet_iff.mpr h)

/-- Equivalence for `vietaJumpGenRight r k p ∈ ratRecipSumGenSet r k` when `0 < r`. -/
@[simp, grind =]
theorem vietaJumpGenRight_mem_ratRecipSumGenSet_iff {r k : ℤ} (hr : 0 < r) {p : ℤ × ℤ} :
    vietaJumpGenRight r k p ∈ ratRecipSumGenSet r k ↔ p ∈ ratRecipSumGenSet r k :=
  ⟨fun h ↦ vietaJumpGenRight_vietaJumpGenRight r k p ▸
    vietaJumpGenRight_mem_ratRecipSumGenSet hr h, vietaJumpGenRight_mem_ratRecipSumGenSet hr⟩

/-- For `0 < r`, any solution `(a, b) ∈ ratRecipSumGenSet r k` forces `2 < k`. -/
theorem two_lt_of_mem_ratRecipSumGenSet {r k a b : ℤ} (hr : 0 < r)
    (h : (a, b) ∈ ratRecipSumGenSet r k) : 2 < k := by
  obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumGenSet_iff_quad.mp h
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have hpos : 0 < r * a + r * b := add_pos (mul_pos hr ha) (mul_pos hr hb)
  by_contra hk
  have hkm : 0 ≤ (2 - k) * (a * b) := mul_nonneg (by omega) (mul_pos ha hb).le
  linarith

/-- For `0 < r` and `k ≤ 2`, `ratRecipSumGenSet r k` is empty. -/
theorem ratRecipSumGenSet_eq_empty_of_le_two {r k : ℤ} (hr : 0 < r) (hk : k ≤ 2) :
    ratRecipSumGenSet r k = ∅ := by
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := two_lt_of_mem_ratRecipSumGenSet hr h
  omega

/-- Diagonal solutions `(u, u) ∈ ratRecipSumGenSet r k` for `0 < r`. -/
theorem diag_mem_ratRecipSumGenSet_iff {r k u : ℤ} (hr : 0 < r) :
    (u, u) ∈ ratRecipSumGenSet r k ↔ 0 < u ∧ 2 < k ∧ (k - 2) * u = 2 * r := by
  rw [mem_ratRecipSumGenSet_iff_quad]
  constructor
  · rintro ⟨hu, -, hq⟩
    have hmul : (k - 2) * u = 2 * r := by
      have : ((k - 2) * u - 2 * r) * u = 0 := by linear_combination -hq
      rcases mul_eq_zero.mp this with h0 | hu0
      · exact sub_eq_zero.mp h0
      · omega
    exact ⟨hu, by nlinarith, hmul⟩
  · rintro ⟨hu, -, hmul⟩
    exact ⟨hu, hu, by linear_combination -u * hmul⟩

/-- There are no diagonal solutions in `ratRecipSumGenSet r k` for `0 < r` and `k ≤ 2`. -/
theorem not_diag_mem_ratRecipSumGenSet_of_le_two {r k u : ℤ} (hr : 0 < r) (hk : k ≤ 2) :
    (u, u) ∉ ratRecipSumGenSet r k := by
  intro h; have := (diag_mem_ratRecipSumGenSet_iff hr).mp h; omega

/-- Existence of a diagonal solution in `ratRecipSumGenSet r k` (`0 < r`) is equivalent to
`2 < k` and `(k - 2) ∣ 2 * r`. -/
theorem exists_diag_mem_ratRecipSumGenSet_iff {r k : ℤ} (hr : 0 < r) :
    (∃ u : ℤ, (u, u) ∈ ratRecipSumGenSet r k) ↔ 2 < k ∧ (k - 2) ∣ 2 * r := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨-, hk, hmul⟩ := (diag_mem_ratRecipSumGenSet_iff hr).mp hu
    exact ⟨hk, ⟨u, hmul.symm⟩⟩
  · rintro ⟨hk, ⟨u, hu⟩⟩
    exact ⟨u, (diag_mem_ratRecipSumGenSet_iff hr).mpr ⟨by nlinarith, hk, hu.symm⟩⟩

/-- Non-diagonal Vieta-jump bound: for `2 ≤ r` and `(a, b) ∈ ratRecipSumGenSet r k` with
`b < a`, the jumped first coordinate `a'` satisfies `0 < a' < b + (r - 1)`. -/
theorem vietaJumpGenLeft_fst_bounds_of_gt {r k a b : ℤ} (hr : 2 ≤ r)
    (h : (a, b) ∈ ratRecipSumGenSet r k) (hba : b < a) :
    0 < (vietaJumpGenLeft r k (a, b)).1 ∧ (vietaJumpGenLeft r k (a, b)).1 < b + (r - 1) := by
  obtain ⟨ha, hb, -⟩ := mem_ratRecipSumGenSet_iff_quad.mp h
  have hprod := mul_vietaJumpGenLeft_fst_of_mem_ratRecipSumGenSet h
  have ha' : 0 < (vietaJumpGenLeft r k (a, b)).1 := by nlinarith
  have h1 : b * (b + 1) ≤ a * b := by nlinarith
  have h2 : (r - 1) * b < (r - 1) * a := by nlinarith
  have hmul : a * (vietaJumpGenLeft r k (a, b)).1 < a * (b + (r - 1)) := by
    calc a * (vietaJumpGenLeft r k (a, b)).1 = b * (b + 1) + (r - 1) * b := by linarith
      _ < a * b + (r - 1) * a := by linarith
      _ = a * (b + (r - 1)) := by ring
  exact ⟨ha', by nlinarith⟩

/-- When `r = 2` and `b < a`, the left Vieta jump strictly decreases both `a` and `a + b`. -/
theorem vietaJumpGenLeft_fst_lt_of_two_of_gt {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet 2 k) (hba : b < a) :
    (vietaJumpGenLeft 2 k (a, b)).1 < a ∧ (vietaJumpGenLeft 2 k (a, b)).1 + b < a + b := by
  have hbound := (vietaJumpGenLeft_fst_bounds_of_gt (by decide : (2 : ℤ) ≤ 2) h hba).2
  omega

/-- Classification of diagonal solutions at `r = 2`: `(4, 4)` (`k = 3`), `(2, 2)` (`k = 4`),
and `(1, 1)` (`k = 6`). -/
theorem diag_mem_ratRecipSumGenSet_two_iff {k u : ℤ} :
    (u, u) ∈ ratRecipSumGenSet 2 k ↔
      (k = 3 ∧ u = 4) ∨ (k = 4 ∧ u = 2) ∨ (k = 6 ∧ u = 1) := by
  rw [diag_mem_ratRecipSumGenSet_iff (by decide : (0 : ℤ) < 2)]
  constructor
  · rintro ⟨hu, hk, hmul⟩
    have hu_le : u ≤ 4 := by nlinarith
    interval_cases u
    · right; right; exact ⟨by omega, rfl⟩
    · right; left; exact ⟨by omega, rfl⟩
    · omega
    · left; exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- One-step flip or generalized Vieta jump on `ℤ × ℤ` for parameter `r` and `k`. -/
def IsVietaFlipGenStep (r k : ℤ) (p q : ℤ × ℤ) : Prop :=
  q = p.swap ∨ q = vietaJumpGenLeft r k p ∨ q = vietaJumpGenRight r k p

/-- Definitional equivalence for `IsVietaFlipGenStep`. -/
theorem isVietaFlipGenStep_def (r k : ℤ) (p q : ℤ × ℤ) :
    IsVietaFlipGenStep r k p q ↔
      q = p.swap ∨ q = vietaJumpGenLeft r k p ∨ q = vietaJumpGenRight r k p := Iff.rfl

/-- Characterization of `IsVietaFlipGenStep`. -/
@[simp, grind =]
theorem isVietaFlipGenStep_iff {r k : ℤ} {p q : ℤ × ℤ} :
    IsVietaFlipGenStep r k p q ↔
      q = p.swap ∨ q = vietaJumpGenLeft r k p ∨ q = vietaJumpGenRight r k p := Iff.rfl

private theorem exists_diag_reflTransGen_two_aux {k : ℤ} :
    ∀ (n : ℕ) (p : ℤ × ℤ), p ∈ ratRecipSumGenSet 2 k → (p.1 + p.2).toNat = n →
      ∃ u : ℤ, (u, u) ∈ ratRecipSumGenSet 2 k ∧
        Relation.ReflTransGen (IsVietaFlipGenStep 2 k) p (u, u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hn
    rcases p with ⟨a, b⟩
    obtain ⟨ha, hb, -⟩ := mem_ratRecipSumGenSet_iff_quad.mp hp
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hlt := (vietaJumpGenLeft_fst_lt_of_two_of_gt
        (swap_mem_ratRecipSumGenSet_iff.mpr hp) hab).1
      set q := vietaJumpGenRight 2 k (a, b)
      have hq : q ∈ ratRecipSumGenSet 2 k :=
        vietaJumpGenRight_mem_ratRecipSumGenSet (by decide : (0 : ℤ) < 2) hp
      obtain ⟨hqa, hqb, -⟩ := mem_ratRecipSumGenSet_iff_quad.mp hq
      have hlt_nat : (q.1 + q.2).toNat < n := by
        have : q.2 < b := by simpa [q, vietaJumpGenRight_snd, vietaJumpGenLeft_fst] using hlt
        have : q.1 = a := rfl
        rw [← hn]; omega
      obtain ⟨u, hu_mem, hchain⟩ := ih (q.1 + q.2).toNat hlt_nat q hq rfl
      exact ⟨u, hu_mem, .head (Or.inr (Or.inr rfl)) hchain⟩
    · exact ⟨a, hp, .refl⟩
    · have hlt := (vietaJumpGenLeft_fst_lt_of_two_of_gt hp hba).2
      set q := vietaJumpGenLeft 2 k (a, b)
      have hq : q ∈ ratRecipSumGenSet 2 k :=
        vietaJumpGenLeft_mem_ratRecipSumGenSet (by decide : (0 : ℤ) < 2) hp
      obtain ⟨hqa, hqb, -⟩ := mem_ratRecipSumGenSet_iff_quad.mp hq
      have hlt_nat : (q.1 + q.2).toNat < n := by
        rw [← hn]; change (q.1 + b).toNat < (a + b).toNat; omega
      obtain ⟨u, hu_mem, hchain⟩ := ih (q.1 + q.2).toNat hlt_nat q hq rfl
      exact ⟨u, hu_mem, .head (Or.inr (Or.inl rfl)) hchain⟩

/-- For `r = 2`, every solution `(a, b) ∈ ratRecipSumGenSet 2 k` descends in finitely many
Vieta jumps and flips to a diagonal solution `(u, u)`. -/
theorem exists_diag_reflTransGen_of_mem_ratRecipSumGenSet_two {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet 2 k) :
    ∃ u : ℤ, (u, u) ∈ ratRecipSumGenSet 2 k ∧
      Relation.ReflTransGen (IsVietaFlipGenStep 2 k) (a, b) (u, u) :=
  exists_diag_reflTransGen_two_aux (a + b).toNat (a, b) h rfl

/-- When `r = 2`, any solution `(a, b) ∈ ratRecipSumGenSet 2 k` forces `k ∈ {3, 4, 6}`. -/
theorem eq_three_or_four_or_six_of_mem_ratRecipSumGenSet_two {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet 2 k) : k = 3 ∨ k = 4 ∨ k = 6 := by
  obtain ⟨u, hu, -⟩ := exists_diag_reflTransGen_of_mem_ratRecipSumGenSet_two h
  rcases diag_mem_ratRecipSumGenSet_two_iff.mp hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- For `r = 2`, `ratRecipSumGenSet 2 k` is nonempty iff `k ∈ {3, 4, 6}`. -/
theorem ratRecipSumGenSet_two_nonempty_iff {k : ℤ} :
    (ratRecipSumGenSet 2 k).Nonempty ↔ k = 3 ∨ k = 4 ∨ k = 6 := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩; exact eq_three_or_four_or_six_of_mem_ratRecipSumGenSet_two h
  · rintro (rfl | rfl | rfl)
    · exact ⟨(4, 4), diag_mem_ratRecipSumGenSet_two_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(2, 2), diag_mem_ratRecipSumGenSet_two_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨(1, 1), diag_mem_ratRecipSumGenSet_two_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- Unconditional divisibility for `r = 2`: `(gcd a b)^2 ∣ 2 * (a + b)` for every
`(a, b) ∈ ratRecipSumGenSet 2 k`. -/
theorem gcd_sq_dvd_two_mul_add_of_mem_ratRecipSumGenSet_two {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumGenSet 2 k) : ((Int.gcd a b : ℤ) ^ 2) ∣ 2 * (a + b) := by
  have hq := (mem_ratRecipSumGenSet_iff_quad.mp h).2.2
  have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  have hab : (Int.gcd a b : ℤ) ^ 2 ∣ k * a * b := by
    rw [sq, mul_assoc k a b]; exact (mul_dvd_mul ha hb).mul_left k
  have hsum : 2 * (a + b) = k * a * b - a ^ 2 - b ^ 2 := by linear_combination hq
  rw [hsum]
  exact Int.dvd_sub (Int.dvd_sub hab (pow_dvd_pow_of_dvd ha 2)) (pow_dvd_pow_of_dvd hb 2)

/-- Conjecture 4.2 for `r = 2` (Miller–Nikolakopoulos–Srinivasan, `arXiv:2605.19083v2`): for every
solution `(a, b) ∈ ratRecipSumGenSet 2 k`, `2 * (a + b) / gcd(a, b) ^ 2` lies in
`{1, 2, 3, 4, 5, 8}`, taking values `{1, 5}` for `k = 3`, `{2, 3}` for `k = 4`, and `{4, 8}` for
`k = 6`. -/
def NormalizedSumTwoConjecture : Prop :=
  ∀ k a b : ℤ, (a, b) ∈ ratRecipSumGenSet 2 k →
    (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 2, 3, 4, 5, 8} : Set ℚ) ∧
      (k = 3 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 5} : Set ℚ)) ∧
      (k = 4 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({2, 3} : Set ℚ)) ∧
      (k = 6 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({4, 8} : Set ℚ))

/-- Definitional equivalence for `NormalizedSumTwoConjecture`. -/
theorem normalizedSumTwoConjecture_def :
    NormalizedSumTwoConjecture ↔
      ∀ k a b : ℤ, (a, b) ∈ ratRecipSumGenSet 2 k →
        (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 2, 3, 4, 5, 8} : Set ℚ) ∧
          (k = 3 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 5} : Set ℚ)) ∧
          (k = 4 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({2, 3} : Set ℚ)) ∧
          (k = 6 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({4, 8} : Set ℚ)) :=
  Iff.rfl

/-- Characterization of `NormalizedSumTwoConjecture`. -/
@[simp, grind =]
theorem normalizedSumTwoConjecture_iff :
    NormalizedSumTwoConjecture ↔
      ∀ k a b : ℤ, (a, b) ∈ ratRecipSumGenSet 2 k →
        (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 2, 3, 4, 5, 8} : Set ℚ) ∧
          (k = 3 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({1, 5} : Set ℚ)) ∧
          (k = 4 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({2, 3} : Set ℚ)) ∧
          (k = 6 → (2 * ((a : ℚ) + (b : ℚ))) / (Int.gcd a b : ℚ) ^ 2 ∈ ({4, 8} : Set ℚ)) :=
  Iff.rfl

/-- Concrete attainment of all six conjectured normalized values `{1, 2, 3, 4, 5, 8}` for
`r = 2`: `(4, 4)` (`1`), `(6, 4)` (`5`), `(2, 2)` (`2`), `(4, 2)` (`3`), `(1, 1)` (`4`), and
`(3, 1)` (`8`). -/
theorem normalizedSumTwo_attainment_examples :
    ((4, 4) ∈ ratRecipSumGenSet 2 3 ∧
        (2 * ((4 : ℚ) + (4 : ℚ))) / (Int.gcd 4 4 : ℚ) ^ 2 = 1) ∧
      ((6, 4) ∈ ratRecipSumGenSet 2 3 ∧
        (2 * ((6 : ℚ) + (4 : ℚ))) / (Int.gcd 6 4 : ℚ) ^ 2 = 5) ∧
      ((2, 2) ∈ ratRecipSumGenSet 2 4 ∧
        (2 * ((2 : ℚ) + (2 : ℚ))) / (Int.gcd 2 2 : ℚ) ^ 2 = 2) ∧
      ((4, 2) ∈ ratRecipSumGenSet 2 4 ∧
        (2 * ((4 : ℚ) + (2 : ℚ))) / (Int.gcd 4 2 : ℚ) ^ 2 = 3) ∧
      ((1, 1) ∈ ratRecipSumGenSet 2 6 ∧
        (2 * ((1 : ℚ) + (1 : ℚ))) / (Int.gcd 1 1 : ℚ) ^ 2 = 4) ∧
      ((3, 1) ∈ ratRecipSumGenSet 2 6 ∧
        (2 * ((3 : ℚ) + (1 : ℚ))) / (Int.gcd 3 1 : ℚ) ^ 2 = 8) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [mem_ratRecipSumGenSet_iff_quad, show Int.gcd 4 4 = 4 from rfl,
      show Int.gcd 6 4 = 2 from rfl, show Int.gcd 2 2 = 2 from rfl,
      show Int.gcd 4 2 = 2 from rfl, show Int.gcd 1 1 = 1 from rfl,
      show Int.gcd 3 1 = 1 from rfl]

/-! ### Subsection 4.2: Three-variable equation and Vieta-jumping failure -/

/-- Positive integer solutions `(a, b, c)` of `(a + r) / b + (b + r) / c + (c + r) / a = k`. -/
def ratRecipSumThreeVarIntSet (r k : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {p : ℤ × ℤ × ℤ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    ((p.1 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) + ((p.2.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
      ((p.2.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) = (k : ℚ)}

/-- Definitional equality for `ratRecipSumThreeVarIntSet`. -/
theorem ratRecipSumThreeVarIntSet_def (r k : ℤ) :
    ratRecipSumThreeVarIntSet r k = {p : ℤ × ℤ × ℤ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      ((p.1 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) + ((p.2.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
        ((p.2.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) = (k : ℚ)} := rfl

/-- Membership characterization for `(a, b, c)` in `ratRecipSumThreeVarIntSet r k`. -/
@[simp, grind =]
theorem mem_ratRecipSumThreeVarIntSet_iff {r k a b c : ℤ} :
    (a, b, c) ∈ ratRecipSumThreeVarIntSet r k ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧
      ((a : ℚ) + (r : ℚ)) / (b : ℚ) + ((b : ℚ) + (r : ℚ)) / (c : ℚ) +
        ((c : ℚ) + (r : ℚ)) / (a : ℚ) = (k : ℚ) := Iff.rfl

/-- Cleared polynomial characterization of `ratRecipSumThreeVarIntSet r k` over `ℤ`. -/
theorem mem_ratRecipSumThreeVarIntSet_iff_poly {r k a b c : ℤ} :
    (a, b, c) ∈ ratRecipSumThreeVarIntSet r k ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (a + r) * a * c + (b + r) * a * b + (c + r) * b * c = k * a * b * c := by
  rw [mem_ratRecipSumThreeVarIntSet_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ and_congr_right fun hc ↦ ?_
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  constructor
  · intro h
    field_simp at h
    exact Int.cast_injective (by push_cast; linarith :
      (((a + r) * a * c + (b + r) * a * b + (c + r) * b * c : ℤ) : ℚ) =
        ((k * a * b * c : ℤ) : ℚ))
  · intro h
    have hq : (((a + r) * a * c + (b + r) * a * b + (c + r) * b * c : ℤ) : ℚ) =
        ((k * a * b * c : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at hq; field_simp; linarith

/-- Cyclic shift invariance of `ratRecipSumThreeVarIntSet r k`. -/
theorem cyclic_mem_ratRecipSumThreeVarIntSet_iff {r k a b c : ℤ} :
    (b, c, a) ∈ ratRecipSumThreeVarIntSet r k ↔ (a, b, c) ∈ ratRecipSumThreeVarIntSet r k := by
  simp only [mem_ratRecipSumThreeVarIntSet_iff_poly]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h1, h2, by linear_combination h4⟩
  · exact ⟨h2, h3, h1, by linear_combination h4⟩

/-- Positive rational solutions `(a, b, c)` of `(a + r) / b + (b + r) / c + (c + r) / a = k`. -/
def ratRecipSumThreeVarRatSet (r k : ℚ) : Set (ℚ × ℚ × ℚ) :=
  {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    (p.1 + r) / p.2.1 + (p.2.1 + r) / p.2.2 + (p.2.2 + r) / p.1 = k}

/-- Definitional equality for `ratRecipSumThreeVarRatSet`. -/
theorem ratRecipSumThreeVarRatSet_def (r k : ℚ) :
    ratRecipSumThreeVarRatSet r k = {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      (p.1 + r) / p.2.1 + (p.2.1 + r) / p.2.2 + (p.2.2 + r) / p.1 = k} := rfl

/-- Membership characterization for `(a, b, c)` in `ratRecipSumThreeVarRatSet r k`. -/
@[simp, grind =]
theorem mem_ratRecipSumThreeVarRatSet_iff {r k a b c : ℚ} :
    (a, b, c) ∈ ratRecipSumThreeVarRatSet r k ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ (a + r) / b + (b + r) / c + (c + r) / a = k := Iff.rfl

/-- Cleared polynomial characterization of `ratRecipSumThreeVarRatSet r k` over `ℚ`. -/
theorem mem_ratRecipSumThreeVarRatSet_iff_poly {r k a b c : ℚ} :
    (a, b, c) ∈ ratRecipSumThreeVarRatSet r k ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (a + r) * a * c + (b + r) * a * b + (c + r) * b * c = k * a * b * c := by
  rw [mem_ratRecipSumThreeVarRatSet_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ and_congr_right fun hc ↦ ?_
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- Cyclic shift invariance of `ratRecipSumThreeVarRatSet r k`. -/
theorem cyclic_mem_ratRecipSumThreeVarRatSet_iff {r k a b c : ℚ} :
    (b, c, a) ∈ ratRecipSumThreeVarRatSet r k ↔ (a, b, c) ∈ ratRecipSumThreeVarRatSet r k := by
  simp only [mem_ratRecipSumThreeVarRatSet_iff_poly]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h1, h2, by linear_combination h4⟩
  · exact ⟨h2, h3, h1, by linear_combination h4⟩

/-- Embedding of `ratRecipSumThreeVarIntSet r k` into `ratRecipSumThreeVarRatSet r k`. -/
theorem coe_mem_ratRecipSumThreeVarRatSet_iff {r k a b c : ℤ} :
    ((a : ℚ), (b : ℚ), (c : ℚ)) ∈ ratRecipSumThreeVarRatSet (r : ℚ) (k : ℚ) ↔
      (a, b, c) ∈ ratRecipSumThreeVarIntSet r k := by
  simp only [mem_ratRecipSumThreeVarRatSet_iff, mem_ratRecipSumThreeVarIntSet_iff, Int.cast_pos]

/-- Three-variable rational Vieta jump in the first coordinate. -/
def vietaJumpThreeVarFst (r k : ℚ) (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.2.1 * (k - (p.2.1 + r) / p.2.2) - r - p.1, p.2.1, p.2.2)

/-- Definitional equality for `vietaJumpThreeVarFst`. -/
theorem vietaJumpThreeVarFst_def (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarFst r k p =
      (p.2.1 * (k - (p.2.1 + r) / p.2.2) - r - p.1, p.2.1, p.2.2) := rfl

/-- Three-variable rational Vieta jump in the second coordinate. -/
def vietaJumpThreeVarSnd (r k : ℚ) (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.1, p.2.2 * (k - (p.2.2 + r) / p.1) - r - p.2.1, p.2.2)

/-- Definitional equality for `vietaJumpThreeVarSnd`. -/
theorem vietaJumpThreeVarSnd_def (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarSnd r k p =
      (p.1, p.2.2 * (k - (p.2.2 + r) / p.1) - r - p.2.1, p.2.2) := rfl

/-- Three-variable rational Vieta jump in the third coordinate. -/
def vietaJumpThreeVarThd (r k : ℚ) (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.1, p.2.1, p.1 * (k - (p.1 + r) / p.2.1) - r - p.2.2)

/-- Definitional equality for `vietaJumpThreeVarThd`. -/
theorem vietaJumpThreeVarThd_def (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarThd r k p =
      (p.1, p.2.1, p.1 * (k - (p.1 + r) / p.2.1) - r - p.2.2) := rfl

/-- Evaluation of `vietaJumpThreeVarFst` on `(a, b, c)`. -/
@[simp, grind =]
theorem vietaJumpThreeVarFst_mk (r k a b c : ℚ) :
    vietaJumpThreeVarFst r k (a, b, c) = (b * (k - (b + r) / c) - r - a, b, c) := rfl

/-- Evaluation of `vietaJumpThreeVarSnd` on `(a, b, c)`. -/
@[simp, grind =]
theorem vietaJumpThreeVarSnd_mk (r k a b c : ℚ) :
    vietaJumpThreeVarSnd r k (a, b, c) = (a, c * (k - (c + r) / a) - r - b, c) := rfl

/-- Evaluation of `vietaJumpThreeVarThd` on `(a, b, c)`. -/
@[simp, grind =]
theorem vietaJumpThreeVarThd_mk (r k a b c : ℚ) :
    vietaJumpThreeVarThd r k (a, b, c) = (a, b, a * (k - (a + r) / b) - r - c) := rfl

/-- `vietaJumpThreeVarFst r k` is an involution. -/
@[simp]
theorem vietaJumpThreeVarFst_involutive (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarFst r k (vietaJumpThreeVarFst r k p) = p := by
  rcases p with ⟨a, b, c⟩; exact Prod.ext (by dsimp; ring) rfl

/-- `vietaJumpThreeVarSnd r k` is an involution. -/
@[simp]
theorem vietaJumpThreeVarSnd_involutive (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarSnd r k (vietaJumpThreeVarSnd r k p) = p := by
  rcases p with ⟨a, b, c⟩; exact Prod.ext rfl (Prod.ext (by dsimp; ring) rfl)

/-- `vietaJumpThreeVarThd r k` is an involution. -/
@[simp]
theorem vietaJumpThreeVarThd_involutive (r k : ℚ) (p : ℚ × ℚ × ℚ) :
    vietaJumpThreeVarThd r k (vietaJumpThreeVarThd r k p) = p := by
  rcases p with ⟨a, b, c⟩; exact Prod.ext rfl (Prod.ext rfl (by dsimp; ring))

/-- Vieta sum relation in the first coordinate for `vietaJumpThreeVarFst`. -/
theorem add_vietaJumpThreeVarFst_fst (r k a b c : ℚ) :
    a + (vietaJumpThreeVarFst r k (a, b, c)).1 = b * (k - (b + r) / c) - r := by
  simp only [vietaJumpThreeVarFst_mk]; ring

/-- Vieta product relation `a * a' = b * (c + r)` for `vietaJumpThreeVarFst`. -/
theorem mul_vietaJumpThreeVarFst_fst_of_mem {r k a b c : ℚ}
    (h : (a, b, c) ∈ ratRecipSumThreeVarRatSet r k) :
    a * (vietaJumpThreeVarFst r k (a, b, c)).1 = b * (c + r) := by
  obtain ⟨ha, hb, hc, hpoly⟩ := mem_ratRecipSumThreeVarRatSet_iff_poly.mp h
  have hc0 : c ≠ 0 := hc.ne'
  simp only [vietaJumpThreeVarFst_mk]; field_simp; linear_combination -hpoly

/-- Vieta product relation `b * b' = c * (a + r)` for `vietaJumpThreeVarSnd`. -/
theorem mul_vietaJumpThreeVarSnd_snd_of_mem {r k a b c : ℚ}
    (h : (a, b, c) ∈ ratRecipSumThreeVarRatSet r k) :
    b * (vietaJumpThreeVarSnd r k (a, b, c)).2.1 = c * (a + r) := by
  simpa [vietaJumpThreeVarSnd_mk, vietaJumpThreeVarFst_mk] using
    mul_vietaJumpThreeVarFst_fst_of_mem (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr h)

/-- Vieta product relation `c * c' = a * (b + r)` for `vietaJumpThreeVarThd`. -/
theorem mul_vietaJumpThreeVarThd_thd_of_mem {r k a b c : ℚ}
    (h : (a, b, c) ∈ ratRecipSumThreeVarRatSet r k) :
    c * (vietaJumpThreeVarThd r k (a, b, c)).2.2 = a * (b + r) := by
  simpa [vietaJumpThreeVarThd_mk, vietaJumpThreeVarFst_mk] using
    mul_vietaJumpThreeVarFst_fst_of_mem
      (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr
        (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr h))

/-- For `0 < r`, `ratRecipSumThreeVarRatSet r k` is closed under `vietaJumpThreeVarFst r k`. -/
theorem vietaJumpThreeVarFst_mem_ratRecipSumThreeVarRatSet {r k : ℚ} (hr : 0 < r)
    {p : ℚ × ℚ × ℚ} (h : p ∈ ratRecipSumThreeVarRatSet r k) :
    vietaJumpThreeVarFst r k p ∈ ratRecipSumThreeVarRatSet r k := by
  rcases p with ⟨a, b, c⟩
  have hprod : a * (b * (k - (b + r) / c) - r - a) = b * (c + r) :=
    mul_vietaJumpThreeVarFst_fst_of_mem h
  obtain ⟨ha, hb, hc, heq⟩ := mem_ratRecipSumThreeVarRatSet_iff.mp h
  set a' := b * (k - (b + r) / c) - r - a
  have ha' : 0 < a' := (mul_pos_iff_of_pos_left ha).mp (by
    change 0 < a * (b * (k - (b + r) / c) - r - a)
    rw [hprod]; exact mul_pos hb (add_pos hc hr))
  refine mem_ratRecipSumThreeVarRatSet_iff.mpr ⟨ha', hb, hc, ?_⟩
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have ha'0 : a' ≠ 0 := ha'.ne'
  have h1 : (a' + r) / b + (b + r) / c + (c + r) / a' =
      (b * (k - (b + r) / c) - a) / b + (b + r) / c + (a * (c + r)) / (a * a') := by
    congr 1
    · congr 1; dsimp [a']; ring
    · field_simp
  have hprod' : a * a' = b * (c + r) := hprod
  rw [h1, hprod']
  have hcr0 : c + r ≠ 0 := (add_pos hc hr).ne'
  field_simp; ring

/-- For `0 < r`, `ratRecipSumThreeVarRatSet r k` is closed under `vietaJumpThreeVarSnd r k`. -/
theorem vietaJumpThreeVarSnd_mem_ratRecipSumThreeVarRatSet {r k : ℚ} (hr : 0 < r)
    {p : ℚ × ℚ × ℚ} (h : p ∈ ratRecipSumThreeVarRatSet r k) :
    vietaJumpThreeVarSnd r k p ∈ ratRecipSumThreeVarRatSet r k := by
  rcases p with ⟨a, b, c⟩
  have h1 := vietaJumpThreeVarFst_mem_ratRecipSumThreeVarRatSet hr
    (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr h)
  rw [vietaJumpThreeVarFst_mk] at h1
  rw [vietaJumpThreeVarSnd_mk]
  exact (cyclic_mem_ratRecipSumThreeVarRatSet_iff (a := a)
    (b := c * (k - (c + r) / a) - r - b) (c := c)).mp h1

/-- For `0 < r`, `ratRecipSumThreeVarRatSet r k` is closed under `vietaJumpThreeVarThd r k`. -/
theorem vietaJumpThreeVarThd_mem_ratRecipSumThreeVarRatSet {r k : ℚ} (hr : 0 < r)
    {p : ℚ × ℚ × ℚ} (h : p ∈ ratRecipSumThreeVarRatSet r k) :
    vietaJumpThreeVarThd r k p ∈ ratRecipSumThreeVarRatSet r k := by
  rcases p with ⟨a, b, c⟩
  have h1 := vietaJumpThreeVarFst_mem_ratRecipSumThreeVarRatSet hr
    (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr
      (cyclic_mem_ratRecipSumThreeVarRatSet_iff.mpr h))
  rw [vietaJumpThreeVarFst_mk] at h1
  rw [vietaJumpThreeVarThd_mk]
  have h2 := (cyclic_mem_ratRecipSumThreeVarRatSet_iff (a := b)
    (b := a * (k - (a + r) / b) - r - c) (c := a)).mp h1
  exact (cyclic_mem_ratRecipSumThreeVarRatSet_iff (a := a) (b := b)
    (c := a * (k - (a + r) / b) - r - c)).mp h2

/-- Concrete integer solution `(66, 48, 352)` for `r = 4, k = 7`. -/
theorem mem_ratRecipSumThreeVarIntSet_four_seven :
    (66, 48, 352) ∈ ratRecipSumThreeVarIntSet 4 7 := by
  rw [mem_ratRecipSumThreeVarIntSet_iff_poly]; norm_num

/-- First Vieta jump of `(66, 48, 352)` for `r = 4, k = 7` produces the non-integral rational
solution `(2848 / 11, 48, 352)`. -/
theorem vietaJumpThreeVar_four_seven_fst :
    vietaJumpThreeVarFst 4 7 (66, 48, 352) = (2848 / 11, 48, 352) ∧
      (2848 / 11, 48, 352) ∈ ratRecipSumThreeVarRatSet 4 7 ∧
      ¬ ∃ z : ℤ, (z : ℚ) = 2848 / 11 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [vietaJumpThreeVarFst_mk]; norm_num
  · rw [mem_ratRecipSumThreeVarRatSet_iff_poly]; norm_num
  · rintro ⟨z, hz⟩
    have hz' : (11 * z : ℤ) = 2848 :=
      Int.cast_injective (α := ℚ) (by push_cast; rw [hz]; norm_num)
    omega

/-- Neither `(66, 39 / 4, 352)` nor `(66, 48, 1540 / 3)` belongs to
`ratRecipSumThreeVarRatSet 4 7`. -/
theorem not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum :
    (66, 39 / 4, 352) ∉ ratRecipSumThreeVarRatSet 4 7 ∧
      (66, 48, 1540 / 3) ∉ ratRecipSumThreeVarRatSet 4 7 := by
  refine ⟨?_, ?_⟩ <;> simp only [mem_ratRecipSumThreeVarRatSet_iff_poly] <;> norm_num

/-- Repaired second and third Vieta jumps of `(66, 48, 352)` for `r = 4, k = 7`:
`(66, 1540 / 3, 352)` and `(66, 48, 39 / 4)` are valid non-integral rational solutions. -/
theorem vietaJumpThreeVar_four_seven_snd_and_thd_repaired :
    vietaJumpThreeVarSnd 4 7 (66, 48, 352) = (66, 1540 / 3, 352) ∧
      (66, 1540 / 3, 352) ∈ ratRecipSumThreeVarRatSet 4 7 ∧
      (¬ ∃ z : ℤ, (z : ℚ) = 1540 / 3) ∧
      vietaJumpThreeVarThd 4 7 (66, 48, 352) = (66, 48, 39 / 4) ∧
      (66, 48, 39 / 4) ∈ ratRecipSumThreeVarRatSet 4 7 ∧
      ¬ ∃ z : ℤ, (z : ℚ) = 39 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vietaJumpThreeVarSnd_mk]; norm_num
  · rw [mem_ratRecipSumThreeVarRatSet_iff_poly]; norm_num
  · rintro ⟨z, hz⟩
    have hz' : (3 * z : ℤ) = 1540 :=
      Int.cast_injective (α := ℚ) (by push_cast; rw [hz]; norm_num)
    omega
  · simp only [vietaJumpThreeVarThd_mk]; norm_num
  · rw [mem_ratRecipSumThreeVarRatSet_iff_poly]; norm_num
  · rintro ⟨z, hz⟩
    have hz' : (4 * z : ℤ) = 39 :=
      Int.cast_injective (α := ℚ) (by push_cast; rw [hz]; norm_num)
    omega

/-- No symmetric integer solution `(s, s, s)` exists for `r = 2, k = 7`. -/
theorem no_diag_mem_ratRecipSumThreeVarIntSet_two_seven (s : ℤ) :
    (s, s, s) ∉ ratRecipSumThreeVarIntSet 2 7 := by
  intro h
  obtain ⟨hs, -, -, hpoly⟩ := mem_ratRecipSumThreeVarIntSet_iff_poly.mp h
  have hzero : (4 * s - 6) * s ^ 2 = 0 := by linear_combination -hpoly
  rcases mul_eq_zero.mp hzero with hlin | hsq
  · omega
  · have : s = 0 := sq_eq_zero_iff.mp hsq; omega

/-- The triple `(7, 18, 40)` is an integer solution for `r = 2, k = 7` with sum `65`. -/
theorem seven_eighteen_forty_mem_ratRecipSumThreeVarIntSet :
    (7, 18, 40) ∈ ratRecipSumThreeVarIntSet 2 7 := by
  rw [mem_ratRecipSumThreeVarIntSet_iff_poly]; norm_num

private def bsqrtAux (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi + 1) / 2
    if mid * mid ≤ n then bsqrtAux n mid hi fuel
    else bsqrtAux n lo (mid - 1) fuel

private theorem bsqrtAux_eq_of_sq {n s lo hi fuel : ℕ} (hsq : s * s = n)
    (hlo : lo ≤ s) (hhi : s ≤ hi) (hgap : hi - lo < 2 ^ fuel) :
    bsqrtAux n lo hi fuel = s := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hgap
    dsimp [bsqrtAux]
    omega
  | succ k ih =>
    dsimp [bsqrtAux]
    set mid := (lo + hi + 1) / 2
    split_ifs with hle
    · have hms : mid ≤ s := by nlinarith
      exact ih hms hhi (by rw [pow_succ] at hgap; omega)
    · have hsm : s < mid := by nlinarith
      exact ih hlo (by omega) (by rw [pow_succ] at hgap; omega)

private def smallThreeVarCand (a : ℕ) (b : Fin 65) : Bool :=
  let ai : ℤ := a
  let bi : ℤ := b.1
  if ai ≤ bi ∧ 2 * ai + bi ≤ 64 then
    let B : ℤ := 7 * ai * bi - ai ^ 2 - 2 * ai - 2 * bi
    let disc : ℤ := B ^ 2 - 4 * ai * bi ^ 2 * (bi + 2)
    if 0 ≤ disc then
      let d : ℕ := bsqrtAux disc.toNat 0 8191 13
      let c1 : ℤ := (B + d) / (2 * bi)
      let c2 : ℤ := (B - d) / (2 * bi)
      (d * d == disc.toNat) &&
        ((2 * bi * c1 == B + d && ai ≤ c1 && ai + bi + c1 ≤ 64) ||
          (2 * bi * c2 == B - d && ai ≤ c2 && ai + bi + c2 ≤ 64))
    else false
  else false

private theorem smallThreeVarCand_true_of_sol {a b c : ℤ} (ha : 2 ≤ a) (ha10 : a ≤ 10)
    (hab : a ≤ b) (hac : a ≤ c) (hsum : a + b + c ≤ 64)
    (hpoly : (a + 2) * a * c + (b + 2) * a * b + (c + 2) * b * c = 7 * a * b * c) :
    smallThreeVarCand a.toNat ⟨b.toNat, by omega⟩ = true := by
  set aN := a.toNat
  set bF : Fin 65 := ⟨b.toNat, by omega⟩
  have ha_eq : (aN : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hb_eq : (bF.1 : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hb0 : 0 < 2 * b := by omega
  set B : ℤ := 7 * a * b - a ^ 2 - 2 * a - 2 * b
  set disc : ℤ := B ^ 2 - 4 * a * b ^ 2 * (b + 2)
  have hsq : (2 * b * c - B) ^ 2 = disc := by
    dsimp [B, disc]; linear_combination 4 * b * hpoly
  have hdisc_nonneg : 0 ≤ disc := hsq ▸ sq_nonneg (2 * b * c - B)
  set s : ℕ := (2 * b * c - B).natAbs
  have hs_sq_z : (s : ℤ) * (s : ℤ) = (2 * b * c - B) ^ 2 := by
    dsimp [s]
    rw [← sq, Int.natAbs_sq]
  have hs_z : ((s * s : ℕ) : ℤ) = disc := by
    rw [Nat.cast_mul, hs_sq_z, hsq]
  have hs_sq : s * s = disc.toNat :=
    Int.ofNat.inj (hs_z.trans (Int.toNat_of_nonneg hdisc_nonneg).symm)
  have hs_le : s ≤ 8191 := by
    have hbc_nonneg : 0 ≤ 2 * b * c := by nlinarith
    have hbc_le : 2 * b * c ≤ 2000 := by nlinarith [sq_nonneg (b - c)]
    have hB_hi : B ≤ 4500 := by dsimp [B]; nlinarith
    have hB_lo : -300 ≤ B := by dsimp [B]; nlinarith
    have hdiff_hi : 2 * b * c - B ≤ 2300 := by omega
    have hdiff_lo : -4500 ≤ 2 * b * c - B := by omega
    have hsq_bound : (2 * b * c - B) ^ 2 ≤ 4500 ^ 2 := by nlinarith
    nlinarith
  have hd_eq : bsqrtAux disc.toNat 0 8191 13 = s :=
    bsqrtAux_eq_of_sq hs_sq (Nat.zero_le s) hs_le (by decide)
  have hpm : 2 * b * c = B + (s : ℤ) ∨ 2 * b * c = B - (s : ℤ) := by
    have hsq' : (2 * b * c - B) ^ 2 = (s : ℤ) ^ 2 := ((sq (s : ℤ)).trans hs_sq_z).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2 <;> [left; right] <;> omega
  dsimp [smallThreeVarCand]
  rw [ha_eq, hb_eq]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [hd_eq]
    refine ⟨hs_sq, ?_⟩
    rcases hpm with hp | hm
    · left
      have hdiv : (B + (s : ℤ)) / (2 * b) = c := by
        rw [← hp, mul_comm (2 * b) c, Int.mul_ediv_cancel c hb0.ne']
      rw [hdiv]
      dsimp [B] at hp
      exact ⟨⟨hp, hac⟩, hsum⟩
    · right
      have hdiv : (B - (s : ℤ)) / (2 * b) = c := by
        rw [← hm, mul_comm (2 * b) c, Int.mul_ediv_cancel c hb0.ne']
      rw [hdiv]
      dsimp [B] at hm
      exact ⟨⟨hm, hac⟩, hsum⟩
  · exact absurd ⟨hab, by omega⟩ hcond

private theorem smallThreeVarCand_false_range :
    (∀ b : Fin 65, smallThreeVarCand 2 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 3 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 4 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 5 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 6 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 7 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 8 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 9 b = false) ∧
      (∀ b : Fin 65, smallThreeVarCand 10 b = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

private theorem sixty_five_le_add_of_min_fst {a b c : ℤ}
    (h : (a, b, c) ∈ ratRecipSumThreeVarIntSet 2 7) (hab : a ≤ b) (hac : a ≤ c) :
    65 ≤ a + b + c := by
  by_contra hlt
  have hsum : a + b + c ≤ 64 := by omega
  obtain ⟨ha, hb, hc, hpoly⟩ := mem_ratRecipSumThreeVarIntSet_iff_poly.mp h
  have h1 : (a + 2) * a * c ≤ (a + 2) * b * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by omega)) hc.le
  have h2 : (b + 2) * a * b ≤ (b + 2) * c * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hac (by omega)) hb.le
  have hbound_bc : 7 * a * (b * c) ≤ (a + b + c + 6) * (b * c) := by linarith
  have h7a : 7 * a ≤ a + b + c + 6 := le_of_mul_le_mul_right hbound_bc (mul_pos hb hc)
  have ha_le : a ≤ 10 := by omega
  by_cases ha1 : a = 1
  · subst ha1
    have hc_lt : c < 5 := by
      have : (c + 2) * (b * c) < 7 * (b * c) := by nlinarith
      nlinarith
    have hc_le : c ≤ 4 := by omega
    interval_cases c <;> nlinarith [sq_nonneg (b - 2), sq_nonneg (b - 1)]
  · have ht := smallThreeVarCand_true_of_sol (by omega) ha_le hab hac hsum hpoly
    rcases smallThreeVarCand_false_range with ⟨f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    interval_cases a
    · exact absurd rfl ha1
    · rw [show (2 : ℤ).toNat = 2 from rfl, f2] at ht; exact Bool.false_ne_true ht
    · rw [show (3 : ℤ).toNat = 3 from rfl, f3] at ht; exact Bool.false_ne_true ht
    · rw [show (4 : ℤ).toNat = 4 from rfl, f4] at ht; exact Bool.false_ne_true ht
    · rw [show (5 : ℤ).toNat = 5 from rfl, f5] at ht; exact Bool.false_ne_true ht
    · rw [show (6 : ℤ).toNat = 6 from rfl, f6] at ht; exact Bool.false_ne_true ht
    · rw [show (7 : ℤ).toNat = 7 from rfl, f7] at ht; exact Bool.false_ne_true ht
    · rw [show (8 : ℤ).toNat = 8 from rfl, f8] at ht; exact Bool.false_ne_true ht
    · rw [show (9 : ℤ).toNat = 9 from rfl, f9] at ht; exact Bool.false_ne_true ht
    · rw [show (10 : ℤ).toNat = 10 from rfl, f10] at ht; exact Bool.false_ne_true ht

/-- Every integer solution `(a, b, c) ∈ ratRecipSumThreeVarIntSet 2 7` has coordinate sum at
least `65` (achieved by `(7, 18, 40)`). -/
theorem sixty_five_le_add_of_mem_ratRecipSumThreeVarIntSet_two_seven {a b c : ℤ}
    (h : (a, b, c) ∈ ratRecipSumThreeVarIntSet 2 7) : 65 ≤ a + b + c := by
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · exact sixty_five_le_add_of_min_fst h hab hac
    · have h' := cyclic_mem_ratRecipSumThreeVarIntSet_iff.mpr
        (cyclic_mem_ratRecipSumThreeVarIntSet_iff.mpr h)
      have hmin := sixty_five_le_add_of_min_fst h' (by omega) (by omega)
      omega
  · by_cases hbc : b ≤ c
    · have h' := cyclic_mem_ratRecipSumThreeVarIntSet_iff.mpr h
      have hmin := sixty_five_le_add_of_min_fst h' hbc (by omega)
      omega
    · have h' := cyclic_mem_ratRecipSumThreeVarIntSet_iff.mpr
        (cyclic_mem_ratRecipSumThreeVarIntSet_iff.mpr h)
      have hmin := sixty_five_le_add_of_min_fst h' (by omega) (by omega)
      omega

/-! ### Subsection 4.3: Generalizations and open problems -/

/-- Positive integer solutions `a : Fin m → ℤ` (`m ≠ 0`) to the `m`-variable cyclic equation
`∑ i, (a i + r) / a (i + 1 mod m) = k`. -/
def ratRecipSumCyclicSet (m : ℕ) (r k : ℤ) : Set (Fin m → ℤ) :=
  {a : Fin m → ℤ | ∃ hm : m ≠ 0, (∀ i : Fin m, 0 < a i) ∧
    ∑ i : Fin m, ((a i : ℚ) + (r : ℚ)) /
      (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ)}

/-- Definitional equality for `ratRecipSumCyclicSet`. -/
theorem ratRecipSumCyclicSet_def (m : ℕ) (r k : ℤ) :
    ratRecipSumCyclicSet m r k =
      {a : Fin m → ℤ | ∃ hm : m ≠ 0, (∀ i : Fin m, 0 < a i) ∧
        ∑ i : Fin m, ((a i : ℚ) + (r : ℚ)) /
          (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ)} := rfl

/-- Membership characterization for `ratRecipSumCyclicSet m r k` when `m ≠ 0`. -/
@[simp, grind =]
theorem mem_ratRecipSumCyclicSet_iff {m : ℕ} (hm : m ≠ 0) {r k : ℤ} {a : Fin m → ℤ} :
    a ∈ ratRecipSumCyclicSet m r k ↔ (∀ i : Fin m, 0 < a i) ∧
      ∑ i : Fin m, ((a i : ℚ) + (r : ℚ)) /
        (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ) := by
  rw [ratRecipSumCyclicSet_def]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨hm, h1, h2⟩

/-- For `m = 0`, `ratRecipSumCyclicSet 0 r k` is empty. -/
theorem ratRecipSumCyclicSet_zero_eq_empty (r k : ℤ) :
    ratRecipSumCyclicSet 0 r k = ∅ := by
  ext a; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm, -⟩; exact hm rfl

/-- Bridge at `m = 2` between `ratRecipSumCyclicSet 2 r k` and `ratRecipSumGenSet r k`. -/
theorem mem_ratRecipSumCyclicSet_two_iff {r k : ℤ} {a : Fin 2 → ℤ} :
    a ∈ ratRecipSumCyclicSet 2 r k ↔ (a 0, a 1) ∈ ratRecipSumGenSet r k := by
  rw [mem_ratRecipSumCyclicSet_iff (by decide : (2 : ℕ) ≠ 0), mem_ratRecipSumGenSet_iff,
    Fin.sum_univ_two, Fin.forall_fin_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.one_add, Nat.mod_self,
    Nat.one_mod, and_assoc]
  rfl

/-- Bridge at `m = 3` between `ratRecipSumCyclicSet 3 r k` and
`ratRecipSumThreeVarIntSet r k`. -/
theorem mem_ratRecipSumCyclicSet_three_iff {r k : ℤ} {a : Fin 3 → ℤ} :
    a ∈ ratRecipSumCyclicSet 3 r k ↔ (a 0, a 1, a 2) ∈ ratRecipSumThreeVarIntSet r k := by
  have hfin : (∀ i : Fin 3, 0 < a i) ↔ 0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [mem_ratRecipSumCyclicSet_iff (by decide : (3 : ℕ) ≠ 0),
    mem_ratRecipSumThreeVarIntSet_iff, Fin.sum_univ_three, hfin]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, and_assoc]
  rfl

/-- Positive integer solutions `a : Fin m → ℤ` (`m ≠ 0`) to the polynomial cyclic equation
`∑ i, (f i).eval (a i) / a (i + 1 mod m) = k`. -/
def ratRecipSumPolyCyclicSet (m : ℕ) (f : Fin m → ℤ[X]) (k : ℤ) : Set (Fin m → ℤ) :=
  {a : Fin m → ℤ | ∃ hm : m ≠ 0, (∀ i : Fin m, 0 < a i) ∧
    ∑ i : Fin m, (((f i).eval (a i) : ℤ) : ℚ) /
      (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ)}

/-- Definitional equality for `ratRecipSumPolyCyclicSet`. -/
theorem ratRecipSumPolyCyclicSet_def (m : ℕ) (f : Fin m → ℤ[X]) (k : ℤ) :
    ratRecipSumPolyCyclicSet m f k =
      {a : Fin m → ℤ | ∃ hm : m ≠ 0, (∀ i : Fin m, 0 < a i) ∧
        ∑ i : Fin m, (((f i).eval (a i) : ℤ) : ℚ) /
          (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ)} := rfl

/-- Membership characterization for `ratRecipSumPolyCyclicSet m f k` when `m ≠ 0`. -/
@[simp, grind =]
theorem mem_ratRecipSumPolyCyclicSet_iff {m : ℕ} (hm : m ≠ 0) {f : Fin m → ℤ[X]}
    {k : ℤ} {a : Fin m → ℤ} :
    a ∈ ratRecipSumPolyCyclicSet m f k ↔ (∀ i : Fin m, 0 < a i) ∧
      ∑ i : Fin m, (((f i).eval (a i) : ℤ) : ℚ) /
        (a ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℚ) = (k : ℚ) := by
  rw [ratRecipSumPolyCyclicSet_def]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨hm, h1, h2⟩

/-- For `m = 0`, `ratRecipSumPolyCyclicSet 0 f k` is empty. -/
theorem ratRecipSumPolyCyclicSet_zero_eq_empty (f : Fin 0 → ℤ[X]) (k : ℤ) :
    ratRecipSumPolyCyclicSet 0 f k = ∅ := by
  ext a; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm, -⟩; exact hm rfl

/-- Specialization of `ratRecipSumPolyCyclicSet` to `X + C r` recovers
`ratRecipSumCyclicSet m r k`. -/
theorem ratRecipSumPolyCyclicSet_add_const_eq (m : ℕ) (r k : ℤ) :
    ratRecipSumPolyCyclicSet m (fun _ : Fin m ↦ Polynomial.X + Polynomial.C r) k =
      ratRecipSumCyclicSet m r k := by
  ext a
  by_cases hm : m = 0
  · subst hm
    simp only [ratRecipSumCyclicSet_zero_eq_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hm0, -⟩; exact hm0 rfl
  · rw [mem_ratRecipSumPolyCyclicSet_iff hm, mem_ratRecipSumCyclicSet_iff hm]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Int.cast_add]

/-- Positive integer solutions `(a, b, c)` to the symmetric three-variable equation
`(a + r) / b + (a + r) / c + (b + r) / a + (b + r) / c + (c + r) / a + (c + r) / b = k`. -/
def ratRecipSumThreeVarSymSet (r k : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {p : ℤ × ℤ × ℤ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    ((p.1 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) + ((p.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
      ((p.2.1 : ℚ) + (r : ℚ)) / (p.1 : ℚ) + ((p.2.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
      ((p.2.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) + ((p.2.2 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) =
      (k : ℚ)}

/-- Definitional equality for `ratRecipSumThreeVarSymSet`. -/
theorem ratRecipSumThreeVarSymSet_def (r k : ℤ) :
    ratRecipSumThreeVarSymSet r k =
      {p : ℤ × ℤ × ℤ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        ((p.1 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) + ((p.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
          ((p.2.1 : ℚ) + (r : ℚ)) / (p.1 : ℚ) + ((p.2.1 : ℚ) + (r : ℚ)) / (p.2.2 : ℚ) +
          ((p.2.2 : ℚ) + (r : ℚ)) / (p.1 : ℚ) + ((p.2.2 : ℚ) + (r : ℚ)) / (p.2.1 : ℚ) =
          (k : ℚ)} := rfl

/-- Membership characterization for `(a, b, c)` in `ratRecipSumThreeVarSymSet r k`. -/
@[simp, grind =]
theorem mem_ratRecipSumThreeVarSymSet_iff {r k a b c : ℤ} :
    (a, b, c) ∈ ratRecipSumThreeVarSymSet r k ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧
      ((a : ℚ) + (r : ℚ)) / (b : ℚ) + ((a : ℚ) + (r : ℚ)) / (c : ℚ) +
        ((b : ℚ) + (r : ℚ)) / (a : ℚ) + ((b : ℚ) + (r : ℚ)) / (c : ℚ) +
        ((c : ℚ) + (r : ℚ)) / (a : ℚ) + ((c : ℚ) + (r : ℚ)) / (b : ℚ) = (k : ℚ) := Iff.rfl

/-- Invariance of `ratRecipSumThreeVarSymSet r k` under swapping the first two coordinates. -/
theorem swap_fst_snd_mem_ratRecipSumThreeVarSymSet_iff {r k a b c : ℤ} :
    (b, a, c) ∈ ratRecipSumThreeVarSymSet r k ↔ (a, b, c) ∈ ratRecipSumThreeVarSymSet r k := by
  simp only [mem_ratRecipSumThreeVarSymSet_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h2, h1, h3, by linear_combination h4⟩
  · exact ⟨h2, h1, h3, by linear_combination h4⟩

/-- Invariance of `ratRecipSumThreeVarSymSet r k` under swapping the last two coordinates. -/
theorem swap_snd_thd_mem_ratRecipSumThreeVarSymSet_iff {r k a b c : ℤ} :
    (a, c, b) ∈ ratRecipSumThreeVarSymSet r k ↔ (a, b, c) ∈ ratRecipSumThreeVarSymSet r k := by
  simp only [mem_ratRecipSumThreeVarSymSet_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h3, h2, by linear_combination h4⟩
  · exact ⟨h1, h3, h2, by linear_combination h4⟩

/-- Invariance of `ratRecipSumThreeVarSymSet r k` under cyclic permutation. -/
theorem cyclic_mem_ratRecipSumThreeVarSymSet_iff {r k a b c : ℤ} :
    (b, c, a) ∈ ratRecipSumThreeVarSymSet r k ↔ (a, b, c) ∈ ratRecipSumThreeVarSymSet r k := by
  rw [swap_snd_thd_mem_ratRecipSumThreeVarSymSet_iff,
    swap_fst_snd_mem_ratRecipSumThreeVarSymSet_iff]

end Papers.arxiv_2605_19083
