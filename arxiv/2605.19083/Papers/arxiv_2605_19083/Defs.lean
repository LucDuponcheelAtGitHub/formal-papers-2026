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

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solution Set, Vieta Jumping, and Coordinate-Sum Descent (`arxiv-2605.19083`)

Core definitions and Section 2 descent infrastructure for positive integer solutions `(a, b)` of
`(a + 1) / b + (b + 1) / a = k` (`k ∈ ℤ`), from Steven J. Miller, Dimitrios Nikolakopoulos, and
Anitha Srinivasan, *"Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation"*
(`arXiv:2605.19083v2`, `FibNumbVietaJumpRatDiophEq_MNS_v10.tex`, Sections 1 and 2, lines 114–365).

## Main declarations

* `ratRecipSumSet`: the set of positive integer pairs `(a, b)` satisfying
  `((a : ℚ) + 1) / b + ((b : ℚ) + 1) / a = k`, with quadratic characterization
  `mem_ratRecipSumSet_iff_quad` and totalized-division guard
  `not_mem_ratRecipSumSet_zero_one_and_rat_eq`.
* `vietaJumpLeft`, `vietaJumpRight`: the two Vieta-jumping involutions on `ℤ × ℤ`,
  with Vieta sum/product relations (`add_vietaJumpLeft_fst`,
  `mul_vietaJumpLeft_fst_of_mem_ratRecipSumSet`, `add_vietaJumpRight_snd`,
  `mul_vietaJumpRight_snd_of_mem_ratRecipSumSet`) and closure of `ratRecipSumSet`.
* `IsVietaFlipStep`, `IsAscendingVietaJump`, `IsAscendingVietaFlipStep`: single-step
  flip and Vieta-jump relations and solution invariance under `Relation.ReflTransGen`.
* `IsMinCoordSumSol`, `gcd_sq_dvd_add_of_mem_ratRecipSumSet`: minimal coordinate-sum
  solutions and divisibility `(gcd a b)^2 ∣ (a + b)`.
* `two_lt_of_mem_ratRecipSumSet`, `diag_mem_ratRecipSumSet_iff`,
  `isMinCoordSumSol_three_iff`, `isMinCoordSumSol_four_iff`,
  `exists_diag_reflTransGen_of_mem_ratRecipSumSet`,
  `exists_minCoordSumSol_reflTransGen_ascending`,
  `exists_minCoordSumSol_transGen_ascending_of_ne`,
  `mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep`,
  `eq_three_or_eq_four_of_mem_ratRecipSumSet`, `ratRecipSumSet_nonempty_iff`,
  `coord_sum_lt_and_ne_of_isAscendingVietaJump`, `six_three_vieta_chain`,
  `exists_transGen_isVietaFlipStep_diag_three`, `exists_transGen_isVietaFlipStep_diag_four`:
  diagonal classification, coordinate-sum minima, Vieta descent and ascending generation,
  classification `k ∈ {3, 4}`, reverse ascent bounds, concrete `(6, 3)` example, and diagonal
  return witnesses for unrestricted Vieta-flip sequences.

## Source correspondence

* `FibNumbVietaJumpRatDiophEq_MNS_v10.tex` (`arXiv:2605.19083v2`):
  - Core equation  (lines 116–119) and Section 2 solution set
    (lines 200–203): `ratRecipSumSet`, `mem_ratRecipSumSet_iff`, `mem_ratRecipSumSet_iff_quad`.
  - Flipping and Vieta jumping (lines 142–147; , ,
    , lines 271–296): `swap_mem_ratRecipSumSet_iff`, `vietaJumpLeft`,
    `vietaJumpRight`, `IsVietaFlipStep`, `IsAscendingVietaJump`, `IsAscendingVietaFlipStep`.
  - Normalized sum divisibility  (lines 170–175):
    `gcd_sq_dvd_add_of_mem_ratRecipSumSet`.
  - Empty range `k ≤ 2` (lines 207–225): `two_lt_of_mem_ratRecipSumSet`,
    `ratRecipSumSet_eq_empty_of_le_two`.
  - Diagonal solutions  (lines 228–241):
    `diag_mem_ratRecipSumSet_iff`.
  - Minimal coordinate sum  (lines 245–253):
    `four_le_add_of_mem_ratRecipSumSet_three`, `isMinCoordSumSol_three_iff`,
    `two_le_add_of_mem_ratRecipSumSet_four`, `isMinCoordSumSol_four_iff`.
  - Vieta descent  (lines 257–320):
    `vietaJumpLeft_fst_le_of_gt`, `vietaJumpLeft_fst_lt_of_gt`,
    `exists_lt_coord_sum_of_mem_ratRecipSumSet_of_gt`,
    `exists_lt_coord_sum_of_mem_ratRecipSumSet_of_ne`,
    `exists_diag_reflTransGen_of_mem_ratRecipSumSet`,
    `exists_diag_transGen_of_mem_ratRecipSumSet_of_ne`,
    `exists_minCoordSumSol_reflTransGen_ascending`,
    `exists_minCoordSumSol_transGen_ascending_of_ne`,
    `eq_three_or_eq_four_of_mem_ratRecipSumSet`, `ratRecipSumSet_nonempty_iff`.
  - Reverse Vieta jump, concrete example, and ascending converse (lines 156–157, 330–360):
    `add_one_le_vietaJumpRight_snd_of_ge`, `lt_vietaJumpRight_snd_of_ge`,
    `add_one_le_vietaJumpLeft_fst_of_le`, `coord_sum_lt_and_ne_of_isAscendingVietaJump`,
    `mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep`, `six_three_vieta_chain`,
    `exists_transGen_isVietaFlipStep_diag_three`, `exists_transGen_isVietaFlipStep_diag_four`.

## Formalization notes

* Section 1, Theorem 1.1 (lines 156–157): the converse statement asserts that any
  finite sequence of Vieta jumps and flips starting from a solution with minimal coordinate sum
  produces solutions with distinct coordinates. For unrestricted Vieta-flip sequences, every
  reachable pair remains a solution (`mem_ratRecipSumSet_of_reflTransGen_isVietaFlipStep`), but
  non-empty sequences such as `(2, 2) ↦ (3, 2) ↦ (2, 2)` or a flip `(2, 2) ↦ (2, 2)` return to
  `(2, 2)` (`exists_transGen_isVietaFlipStep_diag_three`). Restricting to ascending Vieta-flip
  steps ending away from the initial diagonal solution restores distinctness of coordinates
  (`mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep`).
-/

@[expose] public section

namespace Papers.arxiv_2605_19083

/-! ### Core solution set -/

/-- The set of positive integer pairs `(a, b)` satisfying
`((a : ℚ) + 1) / b + ((b : ℚ) + 1) / a = k`. -/
def ratRecipSumSet (k : ℤ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧
    ((p.1 : ℚ) + 1) / (p.2 : ℚ) + ((p.2 : ℚ) + 1) / (p.1 : ℚ) = (k : ℚ)}

/-- Definitional equality for `ratRecipSumSet`. -/
theorem ratRecipSumSet_def (k : ℤ) :
    ratRecipSumSet k = {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧
      ((p.1 : ℚ) + 1) / (p.2 : ℚ) + ((p.2 : ℚ) + 1) / (p.1 : ℚ) = (k : ℚ)} :=
  rfl

/-- Membership characterization for `(a, b)` in `ratRecipSumSet k`. -/
@[simp, grind =]
theorem mem_ratRecipSumSet_iff {k a b : ℤ} :
    (a, b) ∈ ratRecipSumSet k ↔
      0 < a ∧ 0 < b ∧ ((a : ℚ) + 1) / (b : ℚ) + ((b : ℚ) + 1) / (a : ℚ) = (k : ℚ) :=
  Iff.rfl

/-- Equivalent polynomial characterization of `ratRecipSumSet k` over `ℤ`. -/
theorem mem_ratRecipSumSet_iff_quad {k a b : ℤ} :
    (a, b) ∈ ratRecipSumSet k ↔ 0 < a ∧ 0 < b ∧ a ^ 2 + a + b ^ 2 + b = k * a * b := by
  rw [mem_ratRecipSumSet_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ?_
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  constructor
  · intro h
    field_simp at h
    have hq : ((a ^ 2 + a + b ^ 2 + b : ℤ) : ℚ) = ((k * a * b : ℤ) : ℚ) := by
      push_cast
      linarith
    exact Int.cast_injective hq
  · intro h
    have hq : ((a : ℚ) + 1) * (a : ℚ) + ((b : ℚ) + 1) * (b : ℚ) =
        (k : ℚ) * (a : ℚ) * (b : ℚ) := by
      have h' : ((a ^ 2 + a + b ^ 2 + b : ℤ) : ℚ) = ((k * a * b : ℤ) : ℚ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    field_simp
    linarith

/-- The first coordinate of any pair in `ratRecipSumSet k` is positive. -/
theorem pos_fst_of_mem_ratRecipSumSet {k : ℤ} {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet k) :
    0 < p.1 :=
  h.1

/-- The second coordinate of any pair in `ratRecipSumSet k` is positive. -/
theorem pos_snd_of_mem_ratRecipSumSet {k : ℤ} {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet k) :
    0 < p.2 :=
  h.2.1

/-- Any pair `p ∈ ratRecipSumSet k` satisfies the cleared quadratic equation
`p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 = k * p.1 * p.2`. -/
theorem quad_eq_of_mem_ratRecipSumSet {k : ℤ} {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet k) :
    p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 = k * p.1 * p.2 := by
  rcases p with ⟨a, b⟩
  exact (mem_ratRecipSumSet_iff_quad.mp h).2.2

/-- Guard benchmark against totalized division by zero in `ℚ`: `(0, 1)` satisfies the raw
rational identity for `k = 1` via `2 / 0 = 0`, yet `(0, 1) ∉ ratRecipSumSet 1` because
of the positivity condition `0 < p.1`. -/
theorem not_mem_ratRecipSumSet_zero_one_and_rat_eq :
    (0, 1) ∉ ratRecipSumSet 1 ∧
      (((0 : ℤ) : ℚ) + 1) / ((1 : ℤ) : ℚ) + (((1 : ℤ) : ℚ) + 1) / ((0 : ℤ) : ℚ) = (1 : ℚ) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := pos_fst_of_mem_ratRecipSumSet h
    omega
  · norm_num

/-! ### Flipping and Vieta jumping -/

/-- Symmetry of `ratRecipSumSet k` under swapping coordinates. -/
@[simp, grind =]
theorem swap_mem_ratRecipSumSet_iff {k : ℤ} {p : ℤ × ℤ} :
    p.swap ∈ ratRecipSumSet k ↔ p ∈ ratRecipSumSet k := by
  rcases p with ⟨a, b⟩
  simp only [Prod.swap_prod_mk, mem_ratRecipSumSet_iff_quad]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linear_combination h3⟩

/-- Left Vieta jump of a pair `(a, b)`: replaces `a` with `k * b - 1 - a`. -/
def vietaJumpLeft (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (k * p.2 - 1 - p.1, p.2)

/-- Definitional equality for `vietaJumpLeft`. -/
theorem vietaJumpLeft_def (k : ℤ) (p : ℤ × ℤ) :
    vietaJumpLeft k p = (k * p.2 - 1 - p.1, p.2) :=
  rfl

/-- Evaluation of `vietaJumpLeft` on an explicit pair `(a, b)`. -/
@[simp, grind =]
theorem vietaJumpLeft_mk (k a b : ℤ) :
    vietaJumpLeft k (a, b) = (k * b - 1 - a, b) :=
  rfl

/-- First coordinate of `vietaJumpLeft k p`. -/
@[simp, grind =]
theorem vietaJumpLeft_fst (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpLeft k p).1 = k * p.2 - 1 - p.1 :=
  rfl

/-- Second coordinate of `vietaJumpLeft k p`. -/
@[simp, grind =]
theorem vietaJumpLeft_snd (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpLeft k p).2 = p.2 :=
  rfl

/-- `vietaJumpLeft k` is an involution. -/
@[simp]
theorem vietaJumpLeft_vietaJumpLeft (k : ℤ) (p : ℤ × ℤ) :
    vietaJumpLeft k (vietaJumpLeft k p) = p := by
  rcases p with ⟨a, b⟩
  exact Prod.ext (by dsimp; ring) rfl

/-- Right Vieta jump of a pair `(a, b)`: replaces `b` with `k * a - 1 - b`. -/
def vietaJumpRight (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, k * p.1 - 1 - p.2)

/-- Definitional equality for `vietaJumpRight`. -/
theorem vietaJumpRight_def (k : ℤ) (p : ℤ × ℤ) :
    vietaJumpRight k p = (p.1, k * p.1 - 1 - p.2) :=
  rfl

/-- Evaluation of `vietaJumpRight` on an explicit pair `(a, b)`. -/
@[simp, grind =]
theorem vietaJumpRight_mk (k a b : ℤ) :
    vietaJumpRight k (a, b) = (a, k * a - 1 - b) :=
  rfl

/-- First coordinate of `vietaJumpRight k p`. -/
@[simp, grind =]
theorem vietaJumpRight_fst (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpRight k p).1 = p.1 :=
  rfl

/-- Second coordinate of `vietaJumpRight k p`. -/
@[simp, grind =]
theorem vietaJumpRight_snd (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpRight k p).2 = k * p.1 - 1 - p.2 :=
  rfl

/-- `vietaJumpRight k` is an involution. -/
@[simp]
theorem vietaJumpRight_vietaJumpRight (k : ℤ) (p : ℤ × ℤ) :
    vietaJumpRight k (vietaJumpRight k p) = p := by
  rcases p with ⟨a, b⟩
  exact Prod.ext rfl (by dsimp; ring)

/-- Swapping coordinates intertwines `vietaJumpLeft` and `vietaJumpRight`. -/
theorem swap_vietaJumpLeft (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpLeft k p).swap = vietaJumpRight k p.swap :=
  rfl

/-- Swapping coordinates intertwines `vietaJumpRight` and `vietaJumpLeft`. -/
theorem swap_vietaJumpRight (k : ℤ) (p : ℤ × ℤ) :
    (vietaJumpRight k p).swap = vietaJumpLeft k p.swap :=
  rfl

/-- Vieta root-sum identity in the first coordinate for `vietaJumpLeft`. -/
theorem add_vietaJumpLeft_fst (k a b : ℤ) :
    a + (vietaJumpLeft k (a, b)).1 = k * b - 1 := by
  simp only [vietaJumpLeft_fst]
  ring

/-- Vieta root-product identity in the first coordinate for `vietaJumpLeft`. -/
theorem mul_vietaJumpLeft_fst_of_mem_ratRecipSumSet {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    a * (vietaJumpLeft k (a, b)).1 = b ^ 2 + b := by
  have hq := (mem_ratRecipSumSet_iff_quad.mp h).2.2
  simp only [vietaJumpLeft_fst]
  linear_combination -hq

/-- Vieta root-sum identity in the second coordinate for `vietaJumpRight`. -/
theorem add_vietaJumpRight_snd (k a b : ℤ) :
    b + (vietaJumpRight k (a, b)).2 = k * a - 1 := by
  simp only [vietaJumpRight_snd]
  ring

/-- Vieta root-product identity in the second coordinate for `vietaJumpRight`. -/
theorem mul_vietaJumpRight_snd_of_mem_ratRecipSumSet {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    b * (vietaJumpRight k (a, b)).2 = a ^ 2 + a := by
  have hq := (mem_ratRecipSumSet_iff_quad.mp h).2.2
  simp only [vietaJumpRight_snd]
  linear_combination -hq

/-- `ratRecipSumSet k` is closed under `vietaJumpLeft k`. -/
theorem vietaJumpLeft_mem_ratRecipSumSet {k : ℤ} {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet k) :
    vietaJumpLeft k p ∈ ratRecipSumSet k := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumSet_iff_quad.mp h
  have hprod : a * (k * b - 1 - a) = b ^ 2 + b := by linear_combination -hq
  have ha' : 0 < k * b - 1 - a := by nlinarith
  refine mem_ratRecipSumSet_iff_quad.mpr ⟨ha', hb, ?_⟩
  linear_combination hq

/-- `vietaJumpLeft k p` lies in `ratRecipSumSet k` iff `p` does. -/
@[simp, grind =]
theorem vietaJumpLeft_mem_ratRecipSumSet_iff {k : ℤ} {p : ℤ × ℤ} :
    vietaJumpLeft k p ∈ ratRecipSumSet k ↔ p ∈ ratRecipSumSet k :=
  ⟨fun h ↦ vietaJumpLeft_vietaJumpLeft k p ▸ vietaJumpLeft_mem_ratRecipSumSet h,
    vietaJumpLeft_mem_ratRecipSumSet⟩

/-- `ratRecipSumSet k` is closed under `vietaJumpRight k`. -/
theorem vietaJumpRight_mem_ratRecipSumSet {k : ℤ} {p : ℤ × ℤ} (h : p ∈ ratRecipSumSet k) :
    vietaJumpRight k p ∈ ratRecipSumSet k := by
  rw [← swap_mem_ratRecipSumSet_iff, swap_vietaJumpRight]
  exact vietaJumpLeft_mem_ratRecipSumSet (swap_mem_ratRecipSumSet_iff.mpr h)

/-- `vietaJumpRight k p` lies in `ratRecipSumSet k` iff `p` does. -/
@[simp, grind =]
theorem vietaJumpRight_mem_ratRecipSumSet_iff {k : ℤ} {p : ℤ × ℤ} :
    vietaJumpRight k p ∈ ratRecipSumSet k ↔ p ∈ ratRecipSumSet k :=
  ⟨fun h ↦ vietaJumpRight_vietaJumpRight k p ▸ vietaJumpRight_mem_ratRecipSumSet h,
    vietaJumpRight_mem_ratRecipSumSet⟩

/-! ### Vieta-jump and flip step relations -/

/-- One-step reachability between pairs in `ℤ × ℤ` via flipping (`Prod.swap`) or applying
either Vieta jump for parameter `k`. -/
def IsVietaFlipStep (k : ℤ) (p q : ℤ × ℤ) : Prop :=
  q = p.swap ∨ q = vietaJumpLeft k p ∨ q = vietaJumpRight k p

/-- Definitional equivalence for `IsVietaFlipStep`. -/
theorem isVietaFlipStep_def (k : ℤ) (p q : ℤ × ℤ) :
    IsVietaFlipStep k p q ↔ q = p.swap ∨ q = vietaJumpLeft k p ∨ q = vietaJumpRight k p :=
  Iff.rfl

/-- Characterization of `IsVietaFlipStep`. -/
@[simp, grind =]
theorem isVietaFlipStep_iff {k : ℤ} {p q : ℤ × ℤ} :
    IsVietaFlipStep k p q ↔ q = p.swap ∨ q = vietaJumpLeft k p ∨ q = vietaJumpRight k p :=
  Iff.rfl

/-- `IsVietaFlipStep k` is symmetric. -/
theorem IsVietaFlipStep.symm {k : ℤ} {p q : ℤ × ℤ} (h : IsVietaFlipStep k p q) :
    IsVietaFlipStep k q p := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Prod.swap_swap p).symm
  · exact Or.inr (Or.inl (vietaJumpLeft_vietaJumpLeft k p).symm)
  · exact Or.inr (Or.inr (vietaJumpRight_vietaJumpRight k p).symm)

/-- Symmetry equivalence for `IsVietaFlipStep k`. -/
theorem isVietaFlipStep_comm {k : ℤ} {p q : ℤ × ℤ} :
    IsVietaFlipStep k p q ↔ IsVietaFlipStep k q p :=
  ⟨IsVietaFlipStep.symm, IsVietaFlipStep.symm⟩

/-- Symmetry equivalence for `Relation.ReflTransGen (IsVietaFlipStep k)`. -/
theorem reflTransGen_isVietaFlipStep_comm {k : ℤ} {p q : ℤ × ℤ} :
    Relation.ReflTransGen (IsVietaFlipStep k) p q ↔
      Relation.ReflTransGen (IsVietaFlipStep k) q p := by
  have symm_aux : ∀ {x y : ℤ × ℤ}, Relation.ReflTransGen (IsVietaFlipStep k) x y →
      Relation.ReflTransGen (IsVietaFlipStep k) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih
  exact ⟨symm_aux, symm_aux⟩

/-- A single `IsVietaFlipStep k` step preserves membership in `ratRecipSumSet k`. -/
theorem mem_ratRecipSumSet_of_isVietaFlipStep {k : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ ratRecipSumSet k) (hstep : IsVietaFlipStep k p q) : q ∈ ratRecipSumSet k := by
  rcases hstep with rfl | rfl | rfl
  · exact swap_mem_ratRecipSumSet_iff.mpr hp
  · exact vietaJumpLeft_mem_ratRecipSumSet hp
  · exact vietaJumpRight_mem_ratRecipSumSet hp

/-- Any finite sequence of `IsVietaFlipStep k` steps preserves membership in
`ratRecipSumSet k`. -/
theorem mem_ratRecipSumSet_of_reflTransGen_isVietaFlipStep {k : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ ratRecipSumSet k) (hsteps : Relation.ReflTransGen (IsVietaFlipStep k) p q) :
    q ∈ ratRecipSumSet k := by
  induction hsteps with
  | refl => exact hp
  | tail _ hstep ih => exact mem_ratRecipSumSet_of_isVietaFlipStep ih hstep

/-- Ascending Vieta jump: jumping on the smaller (or equal) coordinate of `p`. -/
def IsAscendingVietaJump (k : ℤ) (p q : ℤ × ℤ) : Prop :=
  (p.1 ≤ p.2 ∧ q = vietaJumpLeft k p) ∨ (p.2 ≤ p.1 ∧ q = vietaJumpRight k p)

/-- Definitional equivalence for `IsAscendingVietaJump`. -/
theorem isAscendingVietaJump_def (k : ℤ) (p q : ℤ × ℤ) :
    IsAscendingVietaJump k p q ↔
      (p.1 ≤ p.2 ∧ q = vietaJumpLeft k p) ∨ (p.2 ≤ p.1 ∧ q = vietaJumpRight k p) :=
  Iff.rfl

/-- Characterization of `IsAscendingVietaJump`. -/
@[simp, grind =]
theorem isAscendingVietaJump_iff {k : ℤ} {p q : ℤ × ℤ} :
    IsAscendingVietaJump k p q ↔
      (p.1 ≤ p.2 ∧ q = vietaJumpLeft k p) ∨ (p.2 ≤ p.1 ∧ q = vietaJumpRight k p) :=
  Iff.rfl

/-- Every `IsAscendingVietaJump` step is an `IsVietaFlipStep`. -/
theorem IsAscendingVietaJump.toIsVietaFlipStep {k : ℤ} {p q : ℤ × ℤ}
    (h : IsAscendingVietaJump k p q) : IsVietaFlipStep k p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Single step consisting of either a coordinate swap or an ascending Vieta jump. -/
def IsAscendingVietaFlipStep (k : ℤ) (p q : ℤ × ℤ) : Prop :=
  q = p.swap ∨ IsAscendingVietaJump k p q

/-- Definitional equivalence for `IsAscendingVietaFlipStep`. -/
theorem isAscendingVietaFlipStep_def (k : ℤ) (p q : ℤ × ℤ) :
    IsAscendingVietaFlipStep k p q ↔ q = p.swap ∨ IsAscendingVietaJump k p q :=
  Iff.rfl

/-- Characterization of `IsAscendingVietaFlipStep`. -/
@[simp, grind =]
theorem isAscendingVietaFlipStep_iff {k : ℤ} {p q : ℤ × ℤ} :
    IsAscendingVietaFlipStep k p q ↔ q = p.swap ∨ IsAscendingVietaJump k p q :=
  Iff.rfl

/-- Every `IsAscendingVietaFlipStep` is an `IsVietaFlipStep`. -/
theorem IsAscendingVietaFlipStep.toIsVietaFlipStep {k : ℤ} {p q : ℤ × ℤ}
    (h : IsAscendingVietaFlipStep k p q) : IsVietaFlipStep k p q := by
  rcases h with rfl | h'
  · exact Or.inl rfl
  · exact h'.toIsVietaFlipStep

/-! ### Minimal coordinate sum and GCD square divisibility -/

/-- A pair `p` in `ratRecipSumSet k` with minimal coordinate sum `p.1 + p.2` among all
solutions in `ratRecipSumSet k`. -/
def IsMinCoordSumSol (k : ℤ) (p : ℤ × ℤ) : Prop :=
  p ∈ ratRecipSumSet k ∧ ∀ q ∈ ratRecipSumSet k, p.1 + p.2 ≤ q.1 + q.2

/-- Definitional equivalence for `IsMinCoordSumSol`. -/
theorem isMinCoordSumSol_def (k : ℤ) (p : ℤ × ℤ) :
    IsMinCoordSumSol k p ↔
      p ∈ ratRecipSumSet k ∧ ∀ q ∈ ratRecipSumSet k, p.1 + p.2 ≤ q.1 + q.2 :=
  Iff.rfl

/-- Characterization of `IsMinCoordSumSol`. -/
@[simp, grind =]
theorem isMinCoordSumSol_iff {k : ℤ} {p : ℤ × ℤ} :
    IsMinCoordSumSol k p ↔
      p ∈ ratRecipSumSet k ∧ ∀ q ∈ ratRecipSumSet k, p.1 + p.2 ≤ q.1 + q.2 :=
  Iff.rfl

/-- For every solution `(a, b) ∈ ratRecipSumSet k`, `(gcd a b) ^ 2` divides `a + b`. -/
theorem gcd_sq_dvd_add_of_mem_ratRecipSumSet {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) :
    ((Int.gcd a b : ℤ) ^ 2) ∣ (a + b) := by
  have hq := (mem_ratRecipSumSet_iff_quad.mp h).2.2
  have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  have ha2 : (Int.gcd a b : ℤ) ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd ha 2
  have hb2 : (Int.gcd a b : ℤ) ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hb 2
  have hab : (Int.gcd a b : ℤ) ^ 2 ∣ k * a * b := by
    rw [sq, mul_assoc k a b]
    exact (mul_dvd_mul ha hb).mul_left k
  have hsum : a + b = k * a * b - a ^ 2 - b ^ 2 := by linear_combination hq
  rw [hsum]
  exact Int.dvd_sub (Int.dvd_sub hab ha2) hb2

/-! ### Diagonal solutions, minimal coordinate sum, descent, and classification of `k` -/

/-- Any solution `(a, b) ∈ ratRecipSumSet k` forces `2 < k`. -/
theorem two_lt_of_mem_ratRecipSumSet {k a b : ℤ} (h : (a, b) ∈ ratRecipSumSet k) : 2 < k := by
  obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumSet_iff_quad.mp h
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  by_contra hk
  have hkm : 0 ≤ (2 - k) * (a * b) := mul_nonneg (by omega) (mul_pos ha hb).le
  linarith

/-- For `k ≤ 2`, the solution set `ratRecipSumSet k` is empty. -/
theorem ratRecipSumSet_eq_empty_of_le_two {k : ℤ} (hk : k ≤ 2) : ratRecipSumSet k = ∅ := by
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := two_lt_of_mem_ratRecipSumSet h
  omega

/-- Classification of diagonal solutions `(u, u) ∈ ratRecipSumSet k`: only `(2, 2)` for
`k = 3` and `(1, 1)` for `k = 4`. -/
theorem diag_mem_ratRecipSumSet_iff {k u : ℤ} :
    (u, u) ∈ ratRecipSumSet k ↔ (k = 3 ∧ u = 2) ∨ (k = 4 ∧ u = 1) := by
  rw [mem_ratRecipSumSet_iff_quad]
  constructor
  · rintro ⟨hu, -, hq⟩
    have hmul : (k - 2) * u = 2 := by
      have : ((k - 2) * u - 2) * u = 0 := by linear_combination -hq
      rcases mul_eq_zero.mp this with h0 | hu0
      · exact sub_eq_zero.mp h0
      · omega
    have hk2 : 0 < k - 2 := by nlinarith
    have hu_le : u ≤ 2 := by nlinarith
    interval_cases u
    · right; exact ⟨by omega, rfl⟩
    · left; exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Every solution in `ratRecipSumSet 3` has coordinate sum at least `4`. -/
theorem four_le_add_of_mem_ratRecipSumSet_three {a b : ℤ} (h : (a, b) ∈ ratRecipSumSet 3) :
    4 ≤ a + b := by
  obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumSet_iff_quad.mp h
  by_contra hlt
  have ha_le : a ≤ 2 := by omega
  have hb_le : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> omega

/-- `(2, 2)` is the unique solution with minimal coordinate sum in `ratRecipSumSet 3`. -/
theorem isMinCoordSumSol_three_iff {p : ℤ × ℤ} : IsMinCoordSumSol 3 p ↔ p = (2, 2) := by
  rw [isMinCoordSumSol_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    rcases p with ⟨a, b⟩
    have h22 : (2, 2) ∈ ratRecipSumSet 3 := diag_mem_ratRecipSumSet_iff.mpr (Or.inl ⟨rfl, rfl⟩)
    have hle : a + b ≤ 4 := hmin (2, 2) h22
    have hge : 4 ≤ a + b := four_le_add_of_mem_ratRecipSumSet_three hp
    obtain ⟨ha, hb, hq⟩ := mem_ratRecipSumSet_iff_quad.mp hp
    have ha_le : a ≤ 3 := by omega
    interval_cases a
    · have : b = 3 := by omega
      subst this
      norm_num at hq
    · have : b = 2 := by omega
      subst this
      rfl
    · have : b = 1 := by omega
      subst this
      norm_num at hq
  · rintro rfl
    refine ⟨diag_mem_ratRecipSumSet_iff.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨a, b⟩ hq
    exact four_le_add_of_mem_ratRecipSumSet_three hq

/-- Every solution in `ratRecipSumSet 4` has coordinate sum at least `2`. -/
theorem two_le_add_of_mem_ratRecipSumSet_four {a b : ℤ} (h : (a, b) ∈ ratRecipSumSet 4) :
    2 ≤ a + b := by
  obtain ⟨ha, hb, -⟩ := mem_ratRecipSumSet_iff_quad.mp h
  omega

/-- `(1, 1)` is the unique solution with minimal coordinate sum in `ratRecipSumSet 4`. -/
theorem isMinCoordSumSol_four_iff {p : ℤ × ℤ} : IsMinCoordSumSol 4 p ↔ p = (1, 1) := by
  rw [isMinCoordSumSol_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    rcases p with ⟨a, b⟩
    have h11 : (1, 1) ∈ ratRecipSumSet 4 := diag_mem_ratRecipSumSet_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    have hle : a + b ≤ 2 := hmin (1, 1) h11
    obtain ⟨ha, hb, -⟩ := mem_ratRecipSumSet_iff_quad.mp hp
    have : a = 1 := by omega
    have : b = 1 := by omega
    subst_vars
    rfl
  · rintro rfl
    refine ⟨diag_mem_ratRecipSumSet_iff.mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨a, b⟩ hq
    exact two_le_add_of_mem_ratRecipSumSet_four hq

/-- When `b < a`, the new first coordinate produced by `vietaJumpLeft k (a, b)` is at
most `b`. -/
theorem vietaJumpLeft_fst_le_of_gt {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hba : b < a) : (vietaJumpLeft k (a, b)).1 ≤ b := by
  have ha := pos_fst_of_mem_ratRecipSumSet h
  have hb := pos_snd_of_mem_ratRecipSumSet h
  have hprod := mul_vietaJumpLeft_fst_of_mem_ratRecipSumSet h
  nlinarith

/-- When `b < a`, the new first coordinate produced by `vietaJumpLeft k (a, b)` is strictly
smaller than `a`. -/
theorem vietaJumpLeft_fst_lt_of_gt {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hba : b < a) : (vietaJumpLeft k (a, b)).1 < a :=
  lt_of_le_of_lt (vietaJumpLeft_fst_le_of_gt h hba) hba

/-- If `(a, b) ∈ ratRecipSumSet k` satisfies `b < a`, then there exists `0 < a' < a` with
`(a', b) ∈ ratRecipSumSet k` and `a' + b < a + b`. -/
theorem exists_lt_coord_sum_of_mem_ratRecipSumSet_of_gt {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hba : b < a) :
    ∃ a' : ℤ, 0 < a' ∧ (a', b) ∈ ratRecipSumSet k ∧ a' < a ∧ a' + b < a + b := by
  have hmem : vietaJumpLeft k (a, b) ∈ ratRecipSumSet k := vietaJumpLeft_mem_ratRecipSumSet h
  have hlt : (vietaJumpLeft k (a, b)).1 < a := vietaJumpLeft_fst_lt_of_gt h hba
  refine ⟨(vietaJumpLeft k (a, b)).1, pos_fst_of_mem_ratRecipSumSet hmem, ?_, hlt, by omega⟩
  simpa [vietaJumpLeft_mk] using hmem

/-- Every non-diagonal solution `(a, b) ∈ ratRecipSumSet k` steps in one Vieta jump to a
solution with strictly smaller coordinate sum. -/
theorem exists_lt_coord_sum_of_mem_ratRecipSumSet_of_ne {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hne : a ≠ b) :
    ∃ p' : ℤ × ℤ, p' ∈ ratRecipSumSet k ∧ p'.1 + p'.2 < a + b ∧ IsVietaFlipStep k (a, b) p' := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hswap : (b, a) ∈ ratRecipSumSet k := swap_mem_ratRecipSumSet_iff.mpr h
    have hlt : (vietaJumpLeft k (b, a)).1 < b := vietaJumpLeft_fst_lt_of_gt hswap hab
    refine ⟨vietaJumpRight k (a, b), vietaJumpRight_mem_ratRecipSumSet h, ?_,
      Or.inr (Or.inr rfl)⟩
    simp only [vietaJumpRight_fst, vietaJumpRight_snd]
    simp only [vietaJumpLeft_fst] at hlt
    omega
  · have hlt : (vietaJumpLeft k (a, b)).1 < a := vietaJumpLeft_fst_lt_of_gt h hba
    refine ⟨vietaJumpLeft k (a, b), vietaJumpLeft_mem_ratRecipSumSet h, ?_,
      Or.inr (Or.inl rfl)⟩
    simp only [vietaJumpLeft_snd]
    omega

private theorem exists_diag_reflTransGen_aux {k : ℤ} :
    ∀ (n : ℕ) (p : ℤ × ℤ), p ∈ ratRecipSumSet k → (p.1 + p.2).toNat = n →
      ∃ u : ℤ, (u, u) ∈ ratRecipSumSet k ∧ IsMinCoordSumSol k (u, u) ∧
        Relation.ReflTransGen (IsVietaFlipStep k) p (u, u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hn
    rcases p with ⟨a, b⟩
    by_cases heq : a = b
    · subst heq
      have hdiag := diag_mem_ratRecipSumSet_iff.mp hp
      refine ⟨a, hp, ?_, .refl⟩
      rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isMinCoordSumSol_three_iff.mpr rfl
      · exact isMinCoordSumSol_four_iff.mpr rfl
    · obtain ⟨p', hp', hsum, hstep⟩ := exists_lt_coord_sum_of_mem_ratRecipSumSet_of_ne hp heq
      have hp'1 := pos_fst_of_mem_ratRecipSumSet hp'
      have hp'2 := pos_snd_of_mem_ratRecipSumSet hp'
      have hlt_nat : (p'.1 + p'.2).toNat < n := by
        rw [← hn]
        omega
      obtain ⟨u, hu_mem, hu_min, hchain⟩ := ih (p'.1 + p'.2).toNat hlt_nat p' hp' rfl
      exact ⟨u, hu_mem, hu_min, .head hstep hchain⟩

/-- Every solution `(a, b) ∈ ratRecipSumSet k` reduces in finitely many Vieta jumps and flips
to a diagonal solution `(u, u)` having minimal coordinate sum. -/
theorem exists_diag_reflTransGen_of_mem_ratRecipSumSet {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) :
    ∃ u : ℤ, (u, u) ∈ ratRecipSumSet k ∧ IsMinCoordSumSol k (u, u) ∧
      Relation.ReflTransGen (IsVietaFlipStep k) (a, b) (u, u) :=
  exists_diag_reflTransGen_aux (a + b).toNat (a, b) h rfl

/-- Every non-diagonal solution `(a, b) ∈ ratRecipSumSet k` (`a ≠ b`) reduces via a non-empty
finite chain of Vieta jumps and flips to a diagonal solution `(u, u)` with minimal coordinate
sum. -/
theorem exists_diag_transGen_of_mem_ratRecipSumSet_of_ne {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hne : a ≠ b) :
    ∃ u : ℤ, (u, u) ∈ ratRecipSumSet k ∧ IsMinCoordSumSol k (u, u) ∧
      Relation.TransGen (IsVietaFlipStep k) (a, b) (u, u) := by
  obtain ⟨u, hu_mem, hu_min, hchain⟩ := exists_diag_reflTransGen_of_mem_ratRecipSumSet h
  have hne_pair : (a, b) ≠ (u, u) := fun heq ↦
    hne ((congrArg Prod.fst heq).trans (congrArg Prod.snd heq).symm)
  exact ⟨u, hu_mem, hu_min,
    (Relation.reflTransGen_iff_eq_or_transGen.mp hchain).resolve_left hne_pair.symm⟩

/-- If `(a, b) ∈ ratRecipSumSet k`, then `k = 3` or `k = 4`. -/
theorem eq_three_or_eq_four_of_mem_ratRecipSumSet {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) : k = 3 ∨ k = 4 := by
  obtain ⟨u, hu, -, -⟩ := exists_diag_reflTransGen_of_mem_ratRecipSumSet h
  rcases diag_mem_ratRecipSumSet_iff.mp hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The solution set `ratRecipSumSet k` is nonempty if and only if `k = 3` or `k = 4`. -/
theorem ratRecipSumSet_nonempty_iff {k : ℤ} :
    (ratRecipSumSet k).Nonempty ↔ k = 3 ∨ k = 4 := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact eq_three_or_eq_four_of_mem_ratRecipSumSet h
  · rintro (rfl | rfl)
    · exact ⟨(2, 2), diag_mem_ratRecipSumSet_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(1, 1), diag_mem_ratRecipSumSet_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- When `b ≤ a`, the right Vieta jump increases the second coordinate to at least `a + 1`. -/
theorem add_one_le_vietaJumpRight_snd_of_ge {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hba : b ≤ a) : a + 1 ≤ (vietaJumpRight k (a, b)).2 := by
  have ha := pos_fst_of_mem_ratRecipSumSet h
  have hb := pos_snd_of_mem_ratRecipSumSet h
  have hprod := mul_vietaJumpRight_snd_of_mem_ratRecipSumSet h
  nlinarith

/-- When `b ≤ a`, the right Vieta jump strictly increases the second coordinate. -/
theorem lt_vietaJumpRight_snd_of_ge {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hba : b ≤ a) : b < (vietaJumpRight k (a, b)).2 := by
  have := add_one_le_vietaJumpRight_snd_of_ge h hba
  omega

/-- When `a ≤ b`, the left Vieta jump increases the first coordinate to at least `b + 1`. -/
theorem add_one_le_vietaJumpLeft_fst_of_le {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hab : a ≤ b) : b + 1 ≤ (vietaJumpLeft k (a, b)).1 := by
  have hswap : (b, a) ∈ ratRecipSumSet k := swap_mem_ratRecipSumSet_iff.mpr h
  simpa [vietaJumpLeft_fst, vietaJumpRight_snd] using
    add_one_le_vietaJumpRight_snd_of_ge hswap hab

/-- Any ascending Vieta jump from `p ∈ ratRecipSumSet k` stays in `ratRecipSumSet k`,
strictly increases the coordinate sum, and produces a non-diagonal pair. -/
theorem coord_sum_lt_and_ne_of_isAscendingVietaJump {k : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ ratRecipSumSet k) (hstep : IsAscendingVietaJump k p q) :
    q ∈ ratRecipSumSet k ∧ p.1 + p.2 < q.1 + q.2 ∧ q.1 ≠ q.2 := by
  rcases p with ⟨a, b⟩
  rcases hstep with ⟨hab, rfl⟩ | ⟨hba, rfl⟩
  · have hbound := add_one_le_vietaJumpLeft_fst_of_le hp hab
    refine ⟨vietaJumpLeft_mem_ratRecipSumSet hp, ?_, ?_⟩ <;>
      simp only [vietaJumpLeft_fst, vietaJumpLeft_snd] at hbound ⊢ <;> omega
  · have hbound := add_one_le_vietaJumpRight_snd_of_ge hp hba
    refine ⟨vietaJumpRight_mem_ratRecipSumSet hp, ?_, ?_⟩ <;>
      simp only [vietaJumpRight_fst, vietaJumpRight_snd] at hbound ⊢ <;> omega

/-- Concrete Vieta-jumping and flipping chain at `k = 3` starting from `(6, 3)`:
descending via `(2, 3)` and `(3, 2)` to `(2, 2)`, and ascending to `(6, 14)`. -/
theorem six_three_vieta_chain :
    (6, 3) ∈ ratRecipSumSet 3 ∧
      vietaJumpLeft 3 (6, 3) = (2, 3) ∧
      (2, 3).swap = (3, 2) ∧
      vietaJumpLeft 3 (3, 2) = (2, 2) ∧
      vietaJumpRight 3 (6, 3) = (6, 14) ∧
      (6, 14) ∈ ratRecipSumSet 3 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [mem_ratRecipSumSet_iff_quad]
    norm_num
  · rw [mem_ratRecipSumSet_iff_quad]
    norm_num

private theorem exists_minCoordSumSol_ascending_aux {k : ℤ} :
    ∀ (n : ℕ) (p : ℤ × ℤ), p ∈ ratRecipSumSet k → (p.1 + p.2).toNat = n →
      ∃ u : ℤ, IsMinCoordSumSol k (u, u) ∧
        Relation.ReflTransGen (IsAscendingVietaFlipStep k) (u, u) p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hn
    rcases p with ⟨a, b⟩
    have ha : 0 < a := pos_fst_of_mem_ratRecipSumSet hp
    have hb : 0 < b := pos_snd_of_mem_ratRecipSumSet hp
    rcases lt_trichotomy a b with hab | rfl | hba
    · set p' := vietaJumpRight k (a, b)
      have hp' : p' ∈ ratRecipSumSet k := vietaJumpRight_mem_ratRecipSumSet hp
      have hp'2 : 0 < p'.2 := pos_snd_of_mem_ratRecipSumSet hp'
      have hswap : (b, a) ∈ ratRecipSumSet k := swap_mem_ratRecipSumSet_iff.mpr hp
      have hle : p'.2 ≤ p'.1 := by
        simpa [p', vietaJumpRight_fst, vietaJumpRight_snd, vietaJumpLeft_fst] using
          vietaJumpLeft_fst_le_of_gt hswap hab
      have hlt_b : p'.2 < b := lt_of_le_of_lt hle hab
      have hlt_nat : (p'.1 + p'.2).toNat < n := by
        rw [← hn]
        change (a + p'.2).toNat < (a + b).toNat
        omega
      obtain ⟨u, hu_min, hchain⟩ := ih (p'.1 + p'.2).toNat hlt_nat p' hp' rfl
      have hstep : IsAscendingVietaFlipStep k p' (a, b) :=
        Or.inr (Or.inr ⟨hle, by simp [p']⟩)
      exact ⟨u, hu_min, hchain.tail hstep⟩
    · refine ⟨a, ?_, .refl⟩
      rcases diag_mem_ratRecipSumSet_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isMinCoordSumSol_three_iff.mpr rfl
      · exact isMinCoordSumSol_four_iff.mpr rfl
    · set p' := vietaJumpLeft k (a, b)
      have hp' : p' ∈ ratRecipSumSet k := vietaJumpLeft_mem_ratRecipSumSet hp
      have hp'1 : 0 < p'.1 := pos_fst_of_mem_ratRecipSumSet hp'
      have hle : p'.1 ≤ p'.2 := vietaJumpLeft_fst_le_of_gt hp hba
      have hlt_a : p'.1 < a := lt_of_le_of_lt hle hba
      have hlt_nat : (p'.1 + p'.2).toNat < n := by
        rw [← hn]
        change (p'.1 + b).toNat < (a + b).toNat
        omega
      obtain ⟨u, hu_min, hchain⟩ := ih (p'.1 + p'.2).toNat hlt_nat p' hp' rfl
      have hstep : IsAscendingVietaFlipStep k p' (a, b) :=
        Or.inr (Or.inl ⟨hle, by simp [p']⟩)
      exact ⟨u, hu_min, hchain.tail hstep⟩

/-- Every solution `(a, b) ∈ ratRecipSumSet k` is obtained from a minimal-coordinate-sum
diagonal solution `(u, u)` via a finite sequence of ascending Vieta jumps and flips. -/
theorem exists_minCoordSumSol_reflTransGen_ascending {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) :
    ∃ u : ℤ, IsMinCoordSumSol k (u, u) ∧
      Relation.ReflTransGen (IsAscendingVietaFlipStep k) (u, u) (a, b) :=
  exists_minCoordSumSol_ascending_aux (a + b).toNat (a, b) h rfl

/-- Every non-diagonal solution `(a, b) ∈ ratRecipSumSet k` (`a ≠ b`) is obtained from a
minimal-coordinate-sum diagonal solution `(u, u)` via a non-empty finite sequence of ascending
Vieta jumps and flips. -/
theorem exists_minCoordSumSol_transGen_ascending_of_ne {k a b : ℤ}
    (h : (a, b) ∈ ratRecipSumSet k) (hne : a ≠ b) :
    ∃ u : ℤ, IsMinCoordSumSol k (u, u) ∧
      Relation.TransGen (IsAscendingVietaFlipStep k) (u, u) (a, b) := by
  obtain ⟨u, hu_min, hchain⟩ := exists_minCoordSumSol_reflTransGen_ascending h
  have hne_pair : (u, u) ≠ (a, b) := fun heq ↦
    hne ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
  exact ⟨u, hu_min,
    (Relation.reflTransGen_iff_eq_or_transGen.mp hchain).resolve_left hne_pair.symm⟩

/-- Any finite sequence of ascending Vieta jumps and flips starting from a minimal-coordinate-sum
solution `p₀` stays in `ratRecipSumSet k`, and whenever `q ≠ p₀`, produces a solution with
strictly larger coordinate sum and distinct coordinates `q.1 ≠ q.2`. -/
theorem mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep {k : ℤ} {p₀ q : ℤ × ℤ}
    (hp₀ : IsMinCoordSumSol k p₀)
    (hsteps : Relation.ReflTransGen (IsAscendingVietaFlipStep k) p₀ q) :
    q ∈ ratRecipSumSet k ∧ p₀.1 + p₀.2 ≤ q.1 + q.2 ∧
      (q ≠ p₀ → p₀.1 + p₀.2 < q.1 + q.2 ∧ q.1 ≠ q.2) := by
  have hinv : q ∈ ratRecipSumSet k ∧ p₀.1 + p₀.2 ≤ q.1 + q.2 := by
    induction hsteps with
    | refl => exact ⟨hp₀.1, le_rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨hx, hle⟩
      rcases hstep with rfl | hasc
      · exact ⟨swap_mem_ratRecipSumSet_iff.mpr hx,
          by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
      · obtain ⟨hy, hlt, _⟩ := coord_sum_lt_and_ne_of_isAscendingVietaJump hx hasc
        exact ⟨hy, le_of_lt (lt_of_le_of_lt hle hlt)⟩
  refine ⟨hinv.1, hinv.2, fun hne ↦ ?_⟩
  have hlt : p₀.1 + p₀.2 < q.1 + q.2 := by
    rcases lt_or_eq_of_le hinv.2 with hlt | heq
    · exact hlt
    · exfalso
      apply hne
      have hq_min : IsMinCoordSumSol k q :=
        ⟨hinv.1, fun r hr ↦ by rw [← heq]; exact hp₀.2 r hr⟩
      rcases eq_three_or_eq_four_of_mem_ratRecipSumSet hp₀.1 with rfl | rfl
      · rw [isMinCoordSumSol_three_iff.mp hp₀, isMinCoordSumSol_three_iff.mp hq_min]
      · rw [isMinCoordSumSol_four_iff.mp hp₀, isMinCoordSumSol_four_iff.mp hq_min]
  refine ⟨hlt, fun hdiag ↦ ?_⟩
  rcases q with ⟨u, v⟩
  simp only at hdiag hlt
  subst hdiag
  rcases diag_mem_ratRecipSumSet_iff.mp hinv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := isMinCoordSumSol_three_iff.mp hp₀
    subst this
    omega
  · have := isMinCoordSumSol_four_iff.mp hp₀
    subst this
    omega

/-- For `k = 3`, starting from the minimal-coordinate-sum solution `(2, 2)`, the non-empty
two-step Vieta-jump sequence `(2, 2) ↦ (3, 2) ↦ (2, 2)` (with zero flips) returns to `(2, 2)`,
witnessing an unrestricted non-empty Vieta-flip walk ending at a solution with equal
coordinates. -/
theorem exists_transGen_isVietaFlipStep_diag_three :
    IsMinCoordSumSol 3 (2, 2) ∧
      Relation.TransGen (IsVietaFlipStep 3) (2, 2) (2, 2) ∧
      ∃ q : ℤ × ℤ, Relation.TransGen (IsVietaFlipStep 3) (2, 2) q ∧
        q ∈ ratRecipSumSet 3 ∧ q.1 = q.2 := by
  have h1 : IsVietaFlipStep 3 (2, 2) (3, 2) := Or.inr (Or.inl rfl)
  have h2 : IsVietaFlipStep 3 (3, 2) (2, 2) := Or.inr (Or.inl rfl)
  have htr : Relation.TransGen (IsVietaFlipStep 3) (2, 2) (2, 2) :=
    Relation.TransGen.tail (Relation.TransGen.single h1) h2
  have hmin : IsMinCoordSumSol 3 (2, 2) := isMinCoordSumSol_three_iff.mpr rfl
  exact ⟨hmin, htr, (2, 2), htr, hmin.1, rfl⟩

/-- For `k = 4`, starting from the minimal-coordinate-sum solution `(1, 1)`, the non-empty
two-step Vieta-jump sequence `(1, 1) ↦ (2, 1) ↦ (1, 1)` returns to `(1, 1)`, witnessing an
unrestricted non-empty Vieta-flip walk ending at a solution with equal coordinates. -/
theorem exists_transGen_isVietaFlipStep_diag_four :
    IsMinCoordSumSol 4 (1, 1) ∧
      Relation.TransGen (IsVietaFlipStep 4) (1, 1) (1, 1) ∧
      ∃ q : ℤ × ℤ, Relation.TransGen (IsVietaFlipStep 4) (1, 1) q ∧
        q ∈ ratRecipSumSet 4 ∧ q.1 = q.2 := by
  have h1 : IsVietaFlipStep 4 (1, 1) (2, 1) := Or.inr (Or.inl rfl)
  have h2 : IsVietaFlipStep 4 (2, 1) (1, 1) := Or.inr (Or.inl rfl)
  have htr : Relation.TransGen (IsVietaFlipStep 4) (1, 1) (1, 1) :=
    Relation.TransGen.tail (Relation.TransGen.single h1) h2
  have hmin : IsMinCoordSumSol 4 (1, 1) := isMinCoordSumSol_four_iff.mpr rfl
  exact ⟨hmin, htr, (1, 1), htr, hmin.1, rfl⟩

end Papers.arxiv_2605_19083
