module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Nonexistence of
   Whirling-Knight Tours at Half Coil Count for $n \equiv 4, 6 \pmod 8$", arXiv:2605.04603,
   https://arxiv.org/abs/2605.04603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04603.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CCW Displacement Identity, Geometric Lemma, and Sharpness

Formalization of the counter-clockwise displacement criterion, the Geometric Lemma for
whirling-knight arcs adjacent to the pivot column in the northern half of an even board, and the
sharpness counterexamples just north of the pivot row, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04603.isCCWArc_iff_delta`,
  `Papers.arxiv_2605_04603.isCCWArc_iff_delta_u`,
  `Papers.arxiv_2605_04603.isCCWArc_two_mul_iff_delta_int`,
  `Papers.arxiv_2605_04603.isCCWArc_two_mul_iff_delta_u_int`:
  CCW orientation test expressed in terms of the step displacement
  `Δ = (v.1 - u.1, v.2 - u.2)`.
- `Papers.arxiv_2605_04603.geometric_lemma_a_delta`,
  `Papers.arxiv_2605_04603.geometric_lemma_a`,
  `Papers.arxiv_2605_04603.geometric_lemma_a_crossing_height`,
  `Papers.arxiv_2605_04603.geometric_lemma_a_crossing`:
  Part (a) of the Geometric Lemma for CCW knight arcs ending at `(i, h - 1)` with `i ≤ h - 2`.
- `Papers.arxiv_2605_04603.geometric_lemma_b_delta`,
  `Papers.arxiv_2605_04603.geometric_lemma_b`,
  `Papers.arxiv_2605_04603.geometric_lemma_b_crossing_height`,
  `Papers.arxiv_2605_04603.geometric_lemma_b_crossing`:
  Part (b) of the Geometric Lemma for CCW knight arcs starting at `(i, h)` with `i ≤ h - 2`.
- `Papers.arxiv_2605_04603.geometric_lemma_sharpness_a`,
  `Papers.arxiv_2605_04603.geometric_lemma_sharpness_b`:
  Sharpness of the row hypothesis `i ≤ h - 2` for both parts when `h ≥ 3`.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04603`):
  Section `\label{sec:lemma}`:
  - `\eqref{eq:CCWdelta}`: `isCCWArc_iff_delta`, `isCCWArc_iff_delta_u`,
    `isCCWArc_two_mul_iff_delta_int`, `isCCWArc_two_mul_iff_delta_u_int`.
  - `\label{lem:G}` (parts (a) and (b)): `geometric_lemma_a_delta`,
    `geometric_lemma_a_crossing_height`, `geometric_lemma_a_crossing`, `geometric_lemma_a`,
    `geometric_lemma_b_delta`, `geometric_lemma_b_crossing_height`,
    `geometric_lemma_b_crossing`, `geometric_lemma_b`.
  - `\label{rem:sharp}`: `geometric_lemma_sharpness_a`, `geometric_lemma_sharpness_b`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04603

/-! ### CCW Displacement Identity -/

section CCWDelta

/-- Displacement form of the CCW orientation test relative to the target `v`: writing
`Δi = v.1 - u.1` and `Δj = v.2 - u.2`, `IsCCWArc n u v` holds iff
`Δj * (v.1 - p) - Δi * (v.2 - p) > 0` where `p = pivotCoord n`. -/
theorem isCCWArc_iff_delta {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      ((v.2 : ℝ) - u.2) * ((v.1 : ℝ) - pivotCoord n) -
        ((v.1 : ℝ) - u.1) * ((v.2 : ℝ) - pivotCoord n) > 0 := by
  rw [isCCWArc_iff]
  have hid :
      ((v.2 : ℝ) - u.2) * ((v.1 : ℝ) - pivotCoord n) -
          ((v.1 : ℝ) - u.1) * ((v.2 : ℝ) - pivotCoord n) =
        ((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) -
          ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n) := by ring
  constructor <;> intro h <;> linarith

/-- Displacement form of the CCW orientation test relative to the source `u`: writing
`Δi = v.1 - u.1` and `Δj = v.2 - u.2`, `IsCCWArc n u v` holds iff
`Δj * (u.1 - p) - Δi * (u.2 - p) > 0` where `p = pivotCoord n`. -/
theorem isCCWArc_iff_delta_u {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      ((v.2 : ℝ) - u.2) * ((u.1 : ℝ) - pivotCoord n) -
        ((v.1 : ℝ) - u.1) * ((u.2 : ℝ) - pivotCoord n) > 0 := by
  rw [isCCWArc_iff]
  have hid :
      ((v.2 : ℝ) - u.2) * ((u.1 : ℝ) - pivotCoord n) -
          ((v.1 : ℝ) - u.1) * ((u.2 : ℝ) - pivotCoord n) =
        ((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) -
          ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n) := by ring
  constructor <;> intro h <;> linarith

/-- Integer displacement form of the CCW orientation test relative to `v` for an arbitrary
board size `n`. -/
theorem isCCWArc_iff_delta_int {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      ((v.2 : ℤ) - u.2) * (2 * (v.1 : ℤ) - ((n : ℤ) - 1)) -
        ((v.1 : ℤ) - u.1) * (2 * (v.2 : ℤ) - ((n : ℤ) - 1)) > 0 := by
  rw [isCCWArc_iff_int]
  have hid :
      2 * (((v.2 : ℤ) - u.2) * (2 * (v.1 : ℤ) - ((n : ℤ) - 1)) -
          ((v.1 : ℤ) - u.1) * (2 * (v.2 : ℤ) - ((n : ℤ) - 1))) =
        (2 * (u.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (v.2 : ℤ) - ((n : ℤ) - 1)) -
          (2 * (v.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (u.2 : ℤ) - ((n : ℤ) - 1)) := by ring
  constructor <;> intro h <;> linarith

/-- Integer displacement form of the CCW orientation test relative to `u` for an arbitrary
board size `n`. -/
theorem isCCWArc_iff_delta_u_int {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      ((v.2 : ℤ) - u.2) * (2 * (u.1 : ℤ) - ((n : ℤ) - 1)) -
        ((v.1 : ℤ) - u.1) * (2 * (u.2 : ℤ) - ((n : ℤ) - 1)) > 0 := by
  rw [isCCWArc_iff_int]
  have hid :
      2 * (((v.2 : ℤ) - u.2) * (2 * (u.1 : ℤ) - ((n : ℤ) - 1)) -
          ((v.1 : ℤ) - u.1) * (2 * (u.2 : ℤ) - ((n : ℤ) - 1))) =
        (2 * (u.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (v.2 : ℤ) - ((n : ℤ) - 1)) -
          (2 * (v.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (u.2 : ℤ) - ((n : ℤ) - 1)) := by ring
  constructor <;> intro h <;> linarith

/-- Even-board integer displacement form of `IsCCWArc (2 * h) u v` relative to `v`. -/
theorem isCCWArc_two_mul_iff_delta_int {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)} :
    IsCCWArc (2 * h) u v ↔
      ((v.2 : ℤ) - u.2) * (2 * (v.1 : ℤ) - (2 * (h : ℤ) - 1)) -
        ((v.1 : ℤ) - u.1) * (2 * (v.2 : ℤ) - (2 * (h : ℤ) - 1)) > 0 := by
  rw [isCCWArc_iff_delta_int]
  have hn : ((2 * h : ℕ) : ℤ) = 2 * (h : ℤ) := by push_cast; rfl
  rw [hn]

/-- Even-board integer displacement form of `IsCCWArc (2 * h) u v` relative to `u`. -/
theorem isCCWArc_two_mul_iff_delta_u_int {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)} :
    IsCCWArc (2 * h) u v ↔
      ((v.2 : ℤ) - u.2) * (2 * (u.1 : ℤ) - (2 * (h : ℤ) - 1)) -
        ((v.1 : ℤ) - u.1) * (2 * (u.2 : ℤ) - (2 * (h : ℤ) - 1)) > 0 := by
  rw [isCCWArc_iff_delta_u_int]
  have hn : ((2 * h : ℕ) : ℤ) = 2 * (h : ℤ) := by push_cast; rfl
  rw [hn]

end CCWDelta

/-! ### Geometric Lemma -/

section GeometricLemma

private lemma ccw_four_steps_of_nonpos_neg_three {a b x : ℤ}
    (hx : x ≤ -3) (hsq : a ^ 2 + b ^ 2 = 5) :
    b * x + a > 0 ↔
      (a = 1 ∧ b = -2) ∨ (a = -1 ∧ b = -2) ∨ (a = 2 ∧ b = -1) ∨ (a = -2 ∧ b = -1) := by
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num at hsq <;> norm_num <;> omega

private lemma ccw_four_steps_of_nonpos_neg_three_sub {a b x : ℤ}
    (hx : x ≤ -3) (hsq : a ^ 2 + b ^ 2 = 5) :
    b * x - a > 0 ↔
      (a = 1 ∧ b = -2) ∨ (a = -1 ∧ b = -2) ∨ (a = 2 ∧ b = -1) ∨ (a = -2 ∧ b = -1) := by
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num at hsq <;> norm_num <;> omega

/-- For a knight step ending at `v = (i, h - 1)` with `i ≤ h - 2`, counter-clockwise
orientation about the pivot holds iff the displacement `Δ = (v.1 - u.1, v.2 - u.2)` is one of
the four vectors `(1, -2)`, `(-1, -2)`, `(2, -1)`, `(-2, -1)`. -/
theorem isCCWArc_two_mul_iff_delta_of_north_west {h : ℕ}
    {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h) (hk : IsKnightStep u v) :
    IsCCWArc (2 * h) u v ↔
      ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = -1) ∨
      ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = -1) := by
  rw [isCCWArc_two_mul_iff_delta_int]
  have hx : 2 * (v.1 : ℤ) - (2 * (h : ℤ) - 1) ≤ -3 := by omega
  have hy : 2 * (v.2 : ℤ) - (2 * (h : ℤ) - 1) = -1 := by omega
  rw [hy]
  have heq :
      ((v.2 : ℤ) - u.2) * (2 * (v.1 : ℤ) - (2 * (h : ℤ) - 1)) - ((v.1 : ℤ) - u.1) * (-1) =
        ((v.2 : ℤ) - u.2) * (2 * (v.1 : ℤ) - (2 * (h : ℤ) - 1)) + ((v.1 : ℤ) - u.1) := by ring
  rw [heq]
  rw [isKnightStep_iff] at hk
  have hsq : ((v.1 : ℤ) - u.1) ^ 2 + ((v.2 : ℤ) - u.2) ^ 2 = 5 := by linarith
  exact ccw_four_steps_of_nonpos_neg_three hx hsq

/-- Part (a) displacement classification: every CCW knight arc `u → v` ending at `v = (i, h - 1)`
with `i ≤ h - 2` has displacement `(v.1 - u.1, v.2 - u.2)` in
`{(1, -2), (-1, -2), (2, -1), (-2, -1)}`. -/
theorem geometric_lemma_a_delta {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = -1) ∨
    ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = -1) := by
  rw [whirlingKnightDigraph_adj] at hadj
  exact (isCCWArc_two_mul_iff_delta_of_north_west hi hj hadj.1).mp hadj.2

/-- Explicit crossing height bound for part (a): any parameter `t` where the segment `u → v`
meets the pivot column has height at most `h - 1 < pivotCoord (2 * h)`. -/
theorem geometric_lemma_a_crossing_height {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v)
    {t : ℝ} (hcol : (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord (2 * h)) :
    (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) ≤ (h : ℝ) - 1 ∧ (h : ℝ) - 1 < pivotCoord (2 * h) := by
  rw [pivotCoord_two_mul] at hcol ⊢
  have hv1 : (v.1 : ℝ) ≤ (h : ℝ) - 2 := by
    have : (v.1.val : ℝ) + 2 ≤ (h : ℝ) := by exact_mod_cast hi
    linarith
  have hv2 : (v.2 : ℝ) = (h : ℝ) - 1 := by
    have : (v.2.val : ℝ) + 1 = (h : ℝ) := by exact_mod_cast hj
    linarith
  have hcase :
      ((u.1 : ℝ) ≤ (v.1 : ℝ) + 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((u.1 : ℝ) ≤ (v.1 : ℝ) + 2 ∧ (v.2 : ℤ) - u.2 = -1) := by
    rcases geometric_lemma_a_delta hi hj hadj with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by linarith [show (v.1 : ℝ) - u.1 = 1 by exact_mod_cast h1], h2⟩
    · exact .inl ⟨by linarith [show (v.1 : ℝ) - u.1 = -1 by exact_mod_cast h1], h2⟩
    · exact .inr ⟨by linarith [show (v.1 : ℝ) - u.1 = 2 by exact_mod_cast h1], h2⟩
    · exact .inr ⟨by linarith [show (v.1 : ℝ) - u.1 = -2 by exact_mod_cast h1], h2⟩
  rcases hcase with ⟨hu1, h2⟩ | ⟨hu1, h2⟩
  · have hu2 : (u.2 : ℝ) = (h : ℝ) + 1 := by
      linarith [show (v.2 : ℝ) - u.2 = -2 by exact_mod_cast h2]
    have ht : t = 3 / 4 := by rw [hu2, hv2] at hcol; linarith
    subst ht; exact ⟨by linarith, by linarith⟩
  · have hu2 : (u.2 : ℝ) = (h : ℝ) := by
      linarith [show (v.2 : ℝ) - u.2 = -1 by exact_mod_cast h2]
    have ht : t = 1 / 2 := by rw [hu2, hv2] at hcol; linarith
    subst ht; exact ⟨by linarith, by linarith⟩

/-- Explicit interior crossing witness for part (a): there exists `t ∈ (0, 1)` where `u → v`
meets column `pivotCoord (2 * h)` at row at most `h - 1 < pivotCoord (2 * h)`. -/
theorem geometric_lemma_a_crossing {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord (2 * h) ∧
      (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) ≤ (h : ℝ) - 1 ∧
      (h : ℝ) - 1 < pivotCoord (2 * h) := by
  have hv2 : (v.2 : ℝ) = (h : ℝ) - 1 := by
    linarith [show (v.2.val : ℝ) + 1 = (h : ℝ) by exact_mod_cast hj]
  have hcol_or : (v.2 : ℤ) - u.2 = -2 ∨ (v.2 : ℤ) - u.2 = -1 := by
    rcases geometric_lemma_a_delta hi hj hadj with
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> [left; left; right; right] <;> exact h2
  rcases hcol_or with h2 | h2
  · have hu2 : (u.2 : ℝ) = (h : ℝ) + 1 := by
      linarith [show (v.2 : ℝ) - u.2 = -2 by exact_mod_cast h2]
    have hcol : (1 - (3 / 4 : ℝ)) * (u.2 : ℝ) + (3 / 4 : ℝ) * (v.2 : ℝ) = pivotCoord (2 * h) := by
      rw [pivotCoord_two_mul, hu2, hv2]; ring
    have hht := geometric_lemma_a_crossing_height hi hj hadj hcol
    exact ⟨3 / 4, by norm_num, by norm_num, hcol, hht.1, hht.2⟩
  · have hu2 : (u.2 : ℝ) = (h : ℝ) := by
      linarith [show (v.2 : ℝ) - u.2 = -1 by exact_mod_cast h2]
    have hcol : (1 - (1 / 2 : ℝ)) * (u.2 : ℝ) + (1 / 2 : ℝ) * (v.2 : ℝ) = pivotCoord (2 * h) := by
      rw [pivotCoord_two_mul, hu2, hv2]; ring
    have hht := geometric_lemma_a_crossing_height hi hj hadj hcol
    exact ⟨1 / 2, by norm_num, by norm_num, hcol, hht.1, hht.2⟩

/-- Geometric Lemma, part (a): every CCW knight arc `u → v` ending at `v = (i, h - 1)` with
`i ≤ h - 2` satisfies `u.2.val ∈ {h, h + 1}` and crosses the north plumb-line. -/
theorem geometric_lemma_a {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    (u.2.val = h ∨ u.2.val = h + 1) ∧ CrossesNorthPlumbLine (2 * h) u v := by
  refine ⟨?_, ?_⟩
  · rcases geometric_lemma_a_delta hi hj hadj with
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · rcases geometric_lemma_a_crossing hi hj hadj with ⟨t, ht0, ht1, hcol, hle, hlt⟩
    rw [crossesNorthPlumbLine_iff]
    exact ⟨t, ht0, ht1, by linarith, hcol⟩

/-- Column lower bound extracted from `geometric_lemma_a`: `h ≤ u.2.val`. -/
theorem geometric_lemma_a_col_ge {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) : h ≤ u.2.val := by
  rcases (geometric_lemma_a hi hj hadj).1 with h0 | h1 <;> omega

/-- North plumb-line crossing extracted from `geometric_lemma_a`. -/
theorem geometric_lemma_a_crosses {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : v.1.val + 2 ≤ h) (hj : v.2.val + 1 = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    CrossesNorthPlumbLine (2 * h) u v :=
  (geometric_lemma_a hi hj hadj).2

/-- For a knight step starting at `u = (i, h)` with `i ≤ h - 2`, counter-clockwise orientation
about the pivot holds iff the displacement `Δ = (v.1 - u.1, v.2 - u.2)` is one of the four
vectors `(1, -2)`, `(-1, -2)`, `(2, -1)`, `(-2, -1)`. -/
theorem isCCWArc_two_mul_iff_delta_of_north_east {h : ℕ}
    {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h) (hk : IsKnightStep u v) :
    IsCCWArc (2 * h) u v ↔
      ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = -1) ∨
      ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = -1) := by
  rw [isCCWArc_two_mul_iff_delta_u_int]
  have hx : 2 * (u.1 : ℤ) - (2 * (h : ℤ) - 1) ≤ -3 := by omega
  have hy : 2 * (u.2 : ℤ) - (2 * (h : ℤ) - 1) = 1 := by omega
  rw [hy, mul_one]
  rw [isKnightStep_iff] at hk
  have hsq : ((v.1 : ℤ) - u.1) ^ 2 + ((v.2 : ℤ) - u.2) ^ 2 = 5 := by linarith
  exact ccw_four_steps_of_nonpos_neg_three_sub hx hsq

/-- Part (b) displacement classification: every CCW knight arc `u → v` starting at `u = (i, h)`
with `i ≤ h - 2` has displacement `(v.1 - u.1, v.2 - u.2)` in
`{(1, -2), (-1, -2), (2, -1), (-2, -1)}`. -/
theorem geometric_lemma_b_delta {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = -1) ∨
    ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = -1) := by
  rw [whirlingKnightDigraph_adj] at hadj
  exact (isCCWArc_two_mul_iff_delta_of_north_east hi hj hadj.1).mp hadj.2

/-- Explicit crossing height bound for part (b): any parameter `t` where the segment `u → v`
meets the pivot column has height at most `h - 1 < pivotCoord (2 * h)`. -/
theorem geometric_lemma_b_crossing_height {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v)
    {t : ℝ} (hcol : (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord (2 * h)) :
    (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) ≤ (h : ℝ) - 1 ∧ (h : ℝ) - 1 < pivotCoord (2 * h) := by
  rw [pivotCoord_two_mul] at hcol ⊢
  have hu1 : (u.1 : ℝ) ≤ (h : ℝ) - 2 := by
    have : (u.1.val : ℝ) + 2 ≤ (h : ℝ) := by exact_mod_cast hi
    linarith
  have hu2 : (u.2 : ℝ) = (h : ℝ) := by exact_mod_cast hj
  have hcase :
      ((v.1 : ℝ) ≤ (u.1 : ℝ) + 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
      ((v.1 : ℝ) ≤ (u.1 : ℝ) + 2 ∧ (v.2 : ℤ) - u.2 = -1) := by
    rcases geometric_lemma_b_delta hi hj hadj with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by linarith [show (v.1 : ℝ) - u.1 = 1 by exact_mod_cast h1], h2⟩
    · exact .inl ⟨by linarith [show (v.1 : ℝ) - u.1 = -1 by exact_mod_cast h1], h2⟩
    · exact .inr ⟨by linarith [show (v.1 : ℝ) - u.1 = 2 by exact_mod_cast h1], h2⟩
    · exact .inr ⟨by linarith [show (v.1 : ℝ) - u.1 = -2 by exact_mod_cast h1], h2⟩
  rcases hcase with ⟨hv1, h2⟩ | ⟨hv1, h2⟩
  · have hv2 : (v.2 : ℝ) = (h : ℝ) - 2 := by
      linarith [show (v.2 : ℝ) - u.2 = -2 by exact_mod_cast h2]
    have ht : t = 1 / 4 := by rw [hu2, hv2] at hcol; linarith
    subst ht; exact ⟨by linarith, by linarith⟩
  · have hv2 : (v.2 : ℝ) = (h : ℝ) - 1 := by
      linarith [show (v.2 : ℝ) - u.2 = -1 by exact_mod_cast h2]
    have ht : t = 1 / 2 := by rw [hu2, hv2] at hcol; linarith
    subst ht; exact ⟨by linarith, by linarith⟩

/-- Explicit interior crossing witness for part (b): there exists `t ∈ (0, 1)` where `u → v`
meets column `pivotCoord (2 * h)` at row at most `h - 1 < pivotCoord (2 * h)`. -/
theorem geometric_lemma_b_crossing {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord (2 * h) ∧
      (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) ≤ (h : ℝ) - 1 ∧
      (h : ℝ) - 1 < pivotCoord (2 * h) := by
  have hu2 : (u.2 : ℝ) = (h : ℝ) := by exact_mod_cast hj
  have hcol_or : (v.2 : ℤ) - u.2 = -2 ∨ (v.2 : ℤ) - u.2 = -1 := by
    rcases geometric_lemma_b_delta hi hj hadj with
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> [left; left; right; right] <;> exact h2
  rcases hcol_or with h2 | h2
  · have hv2 : (v.2 : ℝ) = (h : ℝ) - 2 := by
      linarith [show (v.2 : ℝ) - u.2 = -2 by exact_mod_cast h2]
    have hcol : (1 - (1 / 4 : ℝ)) * (u.2 : ℝ) + (1 / 4 : ℝ) * (v.2 : ℝ) = pivotCoord (2 * h) := by
      rw [pivotCoord_two_mul, hu2, hv2]; ring
    have hht := geometric_lemma_b_crossing_height hi hj hadj hcol
    exact ⟨1 / 4, by norm_num, by norm_num, hcol, hht.1, hht.2⟩
  · have hv2 : (v.2 : ℝ) = (h : ℝ) - 1 := by
      linarith [show (v.2 : ℝ) - u.2 = -1 by exact_mod_cast h2]
    have hcol : (1 - (1 / 2 : ℝ)) * (u.2 : ℝ) + (1 / 2 : ℝ) * (v.2 : ℝ) = pivotCoord (2 * h) := by
      rw [pivotCoord_two_mul, hu2, hv2]; ring
    have hht := geometric_lemma_b_crossing_height hi hj hadj hcol
    exact ⟨1 / 2, by norm_num, by norm_num, hcol, hht.1, hht.2⟩

/-- Geometric Lemma, part (b): every CCW knight arc `u → v` starting at `u = (i, h)` with
`i ≤ h - 2` satisfies `v.2.val ∈ {h - 1, h - 2}` (written `v.2.val + 1 = h ∨ v.2.val + 2 = h`)
and crosses the north plumb-line. -/
theorem geometric_lemma_b {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    (v.2.val + 1 = h ∨ v.2.val + 2 = h) ∧ CrossesNorthPlumbLine (2 * h) u v := by
  refine ⟨?_, ?_⟩
  · rcases geometric_lemma_b_delta hi hj hadj with
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · rcases geometric_lemma_b_crossing hi hj hadj with ⟨t, ht0, ht1, hcol, hle, hlt⟩
    rw [crossesNorthPlumbLine_iff]
    exact ⟨t, ht0, ht1, by linarith, hcol⟩

/-- Column upper bound extracted from `geometric_lemma_b`: `v.2.val < h`. -/
theorem geometric_lemma_b_col_lt {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) : v.2.val < h := by
  rcases (geometric_lemma_b hi hj hadj).1 with h1 | h2 <;> omega

/-- North plumb-line crossing extracted from `geometric_lemma_b`. -/
theorem geometric_lemma_b_crosses {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hi : u.1.val + 2 ≤ h) (hj : u.2.val = h)
    (hadj : (whirlingKnightDigraph (2 * h)).Adj u v) :
    CrossesNorthPlumbLine (2 * h) u v :=
  (geometric_lemma_b hi hj hadj).2

end GeometricLemma

/-! ### Sharpness Remark -/

section Sharpness

/-- Sharpness counterexample for part (a) at any explicit cells `u = (h - 3, h - 2)` and
`w = (h - 1, h - 1)`. -/
theorem geometric_lemma_sharpness_a_of_eq {h : ℕ} {u w : Fin (2 * h) × Fin (2 * h)}
    (hu1 : u.1.val + 3 = h) (hu2 : u.2.val + 2 = h)
    (hw1 : w.1.val + 1 = h) (hw2 : w.2.val + 1 = h) :
    (whirlingKnightDigraph (2 * h)).Adj u w ∧
      u.2.val < h ∧ ¬ CrossesNorthPlumbLine (2 * h) u w := by
  refine ⟨?_, by omega, not_crossesNorthPlumbLine_of_col_lt (by omega) (by omega)⟩
  rw [whirlingKnightDigraph_adj]
  refine ⟨?_, ?_⟩
  · rw [isKnightStep_iff]
    have hdu : (u.1 : ℤ) - w.1 = -2 := by omega
    have hdw : (u.2 : ℤ) - w.2 = -1 := by omega
    rw [hdu, hdw]
    norm_num
  · rw [isCCWArc_two_mul_iff_delta_int]
    have hdw1 : (w.1 : ℤ) - u.1 = 2 := by omega
    have hdw2 : (w.2 : ℤ) - u.2 = 1 := by omega
    have hx : 2 * (w.1 : ℤ) - (2 * (h : ℤ) - 1) = -1 := by omega
    have hy : 2 * (w.2 : ℤ) - (2 * (h : ℤ) - 1) = -1 := by omega
    rw [hdw1, hdw2, hx, hy]
    norm_num

/-- Sharpness of the hypothesis `i ≤ h - 2` in part (a): for `h ≥ 3`, the on-board arc
`(h - 3, h - 2) → (h - 1, h - 1)` lies in `whirlingKnightDigraph (2 * h)` yet satisfies
`u.2.val < h` and does not cross the north plumb-line. -/
theorem geometric_lemma_sharpness_a {h : ℕ} (hh : 3 ≤ h) :
    ∃ u w : Fin (2 * h) × Fin (2 * h),
      u.1.val + 3 = h ∧ u.2.val + 2 = h ∧
      w.1.val + 1 = h ∧ w.2.val + 1 = h ∧
      (whirlingKnightDigraph (2 * h)).Adj u w ∧
      u.2.val < h ∧ ¬ CrossesNorthPlumbLine (2 * h) u w := by
  let u : Fin (2 * h) × Fin (2 * h) := (⟨h - 3, by omega⟩, ⟨h - 2, by omega⟩)
  let w : Fin (2 * h) × Fin (2 * h) := (⟨h - 1, by omega⟩, ⟨h - 1, by omega⟩)
  have hu1 : u.1.val + 3 = h := by dsimp [u]; omega
  have hu2 : u.2.val + 2 = h := by dsimp [u]; omega
  have hw1 : w.1.val + 1 = h := by dsimp [w]; omega
  have hw2 : w.2.val + 1 = h := by dsimp [w]; omega
  have hres := geometric_lemma_sharpness_a_of_eq hu1 hu2 hw1 hw2
  exact ⟨u, w, hu1, hu2, hw1, hw2, hres.1, hres.2.1, hres.2.2⟩

/-- Sharpness counterexample for part (b) at any explicit cells `w = (h - 1, h)` and
`v = (h - 3, h + 1)`. -/
theorem geometric_lemma_sharpness_b_of_eq {h : ℕ} {w v : Fin (2 * h) × Fin (2 * h)}
    (hw1 : w.1.val + 1 = h) (hw2 : w.2.val = h)
    (hv1 : v.1.val + 3 = h) (hv2 : v.2.val = h + 1) :
    (whirlingKnightDigraph (2 * h)).Adj w v ∧
      h ≤ v.2.val ∧ ¬ CrossesNorthPlumbLine (2 * h) w v := by
  refine ⟨?_, by omega, not_crossesNorthPlumbLine_of_le_col (by omega) (by omega)⟩
  rw [whirlingKnightDigraph_adj]
  refine ⟨?_, ?_⟩
  · rw [isKnightStep_iff]
    have hdw1 : (w.1 : ℤ) - v.1 = 2 := by omega
    have hdw2 : (w.2 : ℤ) - v.2 = -1 := by omega
    rw [hdw1, hdw2]
    norm_num
  · rw [isCCWArc_two_mul_iff_delta_u_int]
    have hdv1 : (v.1 : ℤ) - w.1 = -2 := by omega
    have hdv2 : (v.2 : ℤ) - w.2 = 1 := by omega
    have hx : 2 * (w.1 : ℤ) - (2 * (h : ℤ) - 1) = -1 := by omega
    have hy : 2 * (w.2 : ℤ) - (2 * (h : ℤ) - 1) = 1 := by omega
    rw [hdv1, hdv2, hx, hy]
    norm_num

/-- Sharpness of the hypothesis `i ≤ h - 2` in part (b): for `h ≥ 3`, the on-board arc
`(h - 1, h) → (h - 3, h + 1)` lies in `whirlingKnightDigraph (2 * h)` yet satisfies
`h ≤ v.2.val` and does not cross the north plumb-line. -/
theorem geometric_lemma_sharpness_b {h : ℕ} (hh : 3 ≤ h) :
    ∃ w v : Fin (2 * h) × Fin (2 * h),
      w.1.val + 1 = h ∧ w.2.val = h ∧
      v.1.val + 3 = h ∧ v.2.val = h + 1 ∧
      (whirlingKnightDigraph (2 * h)).Adj w v ∧
      h ≤ v.2.val ∧ ¬ CrossesNorthPlumbLine (2 * h) w v := by
  let w : Fin (2 * h) × Fin (2 * h) := (⟨h - 1, by omega⟩, ⟨h, by omega⟩)
  let v : Fin (2 * h) × Fin (2 * h) := (⟨h - 3, by omega⟩, ⟨h + 1, by omega⟩)
  have hw1 : w.1.val + 1 = h := by dsimp [w]; omega
  have hw2 : w.2.val = h := by rfl
  have hv1 : v.1.val + 3 = h := by dsimp [v]; omega
  have hv2 : v.2.val = h + 1 := by rfl
  have hres := geometric_lemma_sharpness_b_of_eq hw1 hw2 hv1 hv2
  exact ⟨w, v, hw1, hw2, hv1, hv2, hres.1, hres.2.1, hres.2.2⟩

end Sharpness

end Papers.arxiv_2605_04603
