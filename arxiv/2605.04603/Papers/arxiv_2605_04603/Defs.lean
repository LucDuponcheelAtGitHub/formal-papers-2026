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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whirling-Knight Digraph, Plumb-Line Crossings, and Cycle-Cover LP Definitions

Core definitions and API for the whirling-knight digraph on an $n \times n$ board, north
plumb-line crossings, whirling tours and coil count, the cycle-cover LP relaxation, and Farkas
infeasibility certificates.

## Main declarations

- `Papers.arxiv_2605_04603.pivotCoord`: center coordinate $(n - 1) / 2$ of the $n \times n$
  board.
- `Papers.arxiv_2605_04603.IsKnightStep`, `Papers.arxiv_2605_04603.IsCCWArc`,
  `Papers.arxiv_2605_04603.whirlingKnightDigraph`: knight step relation, counter-clockwise
  orientation test about the pivot, and the whirling-knight digraph on `Fin n × Fin n`.
- `Papers.arxiv_2605_04603.CrossesNorthPlumbLine`, `Papers.arxiv_2605_04603.plumbWeight`,
  `Papers.arxiv_2605_04603.arcPlumbWeight`: open ray crossing above the pivot and its $\{0, 1\}$
  indicator weight.
- `Papers.arxiv_2605_04603.IsWhirlingTour`, `Papers.arxiv_2605_04603.tourCoilCount`,
  `Papers.arxiv_2605_04603.HasWhirlingTourWithCoils`: Hamiltonian directed cycles and coil count.
- `Papers.arxiv_2605_04603.IsCycleCoverLPFeasible`, `Papers.arxiv_2605_04603.farkasLHS`,
  `Papers.arxiv_2605_04603.farkasRHS`, `Papers.arxiv_2605_04603.IsFarkasCertificate`:
  cycle-cover LP relaxation and Farkas dual certificates.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04603`):
  Section `\label{sec:setup}` (coordinates, CCW digraph, north plumb-line, coil count,
  cycle-cover LP relaxation $(\mathrm{LP}_{n,c})$, and Farkas certificates
  `\eqref{eq:LHS}`–`\eqref{eq:RHS}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04603

open Finset

/-! ### Board Pivot, Knight Steps, and Whirling-Knight Digraph -/

section DigraphDefs

/-- The pivot coordinate $(n - 1) / 2$ of the $n \times n$ board with vertices
`Fin n × Fin n`. -/
noncomputable def pivotCoord (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

/-- Definitional unfolding of `pivotCoord`. -/
lemma pivotCoord_def (n : ℕ) : pivotCoord n = ((n : ℝ) - 1) / 2 := by rfl

/-- Evaluation of `pivotCoord` at an even board size `2 * h`. -/
@[simp, grind =] theorem pivotCoord_two_mul (h : ℕ) :
    pivotCoord (2 * h) = (h : ℝ) - 1 / 2 := by
  rw [pivotCoord_def]; push_cast; ring

/-- For an even board size `2 * h`, the pivot coordinate is half-integral and hence differs from
every integer coordinate `k`. -/
theorem nat_cast_ne_pivotCoord_two_mul (h k : ℕ) : (k : ℝ) ≠ pivotCoord (2 * h) := by
  rw [pivotCoord_two_mul]
  intro heq
  have h2 : (2 * k : ℤ) = 2 * h - 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 2 * h - 1)
  omega

/-- Two cells `(i, j)` and `(i', j')` on `Fin n × Fin n` are separated by a knight step if
$(i - i')^2 + (j - j')^2 = 5$. -/
def IsKnightStep {n : ℕ} (u v : Fin n × Fin n) : Prop :=
  ((u.1 : ℤ) - (v.1 : ℤ)) ^ 2 + ((u.2 : ℤ) - (v.2 : ℤ)) ^ 2 = 5

/-- Definitional unfolding of `IsKnightStep`. -/
lemma isKnightStep_def {n : ℕ} (u v : Fin n × Fin n) :
    IsKnightStep u v = (((u.1 : ℤ) - (v.1 : ℤ)) ^ 2 + ((u.2 : ℤ) - (v.2 : ℤ)) ^ 2 = 5) := by
  rfl

/-- Characterization of `IsKnightStep`. -/
@[simp, grind =] theorem isKnightStep_iff {n : ℕ} {u v : Fin n × Fin n} :
    IsKnightStep u v ↔ ((u.1 : ℤ) - (v.1 : ℤ)) ^ 2 + ((u.2 : ℤ) - (v.2 : ℤ)) ^ 2 = 5 := by
  rfl

/-- Decidable instance for `IsKnightStep`. -/
instance instDecidableRelIsKnightStep (n : ℕ) :
    DecidableRel (IsKnightStep (n := n)) :=
  fun u v ↦ decidable_of_iff
    (((u.1 : ℤ) - (v.1 : ℤ)) ^ 2 + ((u.2 : ℤ) - (v.2 : ℤ)) ^ 2 = 5)
    (isKnightStep_iff (n := n)).symm

private lemma int_sq_add_sq_eq_five {a b : ℤ} (h : a ^ 2 + b ^ 2 = 5) :
    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = -2) ∨ (a = -1 ∧ b = 2) ∨ (a = -1 ∧ b = -2) ∨
    (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = -1) ∨ (a = -2 ∧ b = 1) ∨ (a = -2 ∧ b = -1) := by
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> simp_all

/-- Knight steps connect distinct cells. -/
theorem IsKnightStep.ne {n : ℕ} {u v : Fin n × Fin n} (h : IsKnightStep u v) : u ≠ v := by
  intro heq
  subst heq
  rw [isKnightStep_iff] at h
  simp at h

/-- `IsKnightStep` is symmetric. -/
theorem IsKnightStep.symm {n : ℕ} {u v : Fin n × Fin n} (h : IsKnightStep u v) :
    IsKnightStep v u := by
  rw [isKnightStep_iff] at h ⊢
  linarith [show ((v.1 : ℤ) - u.1) ^ 2 + ((v.2 : ℤ) - u.2) ^ 2 =
    ((u.1 : ℤ) - v.1) ^ 2 + ((u.2 : ℤ) - v.2) ^ 2 by ring]

/-- Every knight step flips the coordinate-sum parity `(i + j) % 2`. -/
theorem IsKnightStep.parity_ne {n : ℕ} {u v : Fin n × Fin n} (h : IsKnightStep u v) :
    (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2 := by
  rw [isKnightStep_iff] at h
  rcases int_sq_add_sq_eq_five h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Enumeration of the eight knight displacement vectors `Δ = (v.1 - u.1, v.2 - u.2)`. -/
theorem IsKnightStep.delta_cases {n : ℕ} {u v : Fin n × Fin n} (h : IsKnightStep u v) :
    ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = 2) ∨
    ((v.1 : ℤ) - u.1 = 1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = 2) ∨
    ((v.1 : ℤ) - u.1 = -1 ∧ (v.2 : ℤ) - u.2 = -2) ∨
    ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = 1) ∨
    ((v.1 : ℤ) - u.1 = 2 ∧ (v.2 : ℤ) - u.2 = -1) ∨
    ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = 1) ∨
    ((v.1 : ℤ) - u.1 = -2 ∧ (v.2 : ℤ) - u.2 = -1) := by
  rw [isKnightStep_iff] at h
  have hsq : ((v.1 : ℤ) - u.1) ^ 2 + ((v.2 : ℤ) - u.2) ^ 2 = 5 := by
    have heq : ((v.1 : ℤ) - u.1) ^ 2 + ((v.2 : ℤ) - u.2) ^ 2 =
        ((u.1 : ℤ) - v.1) ^ 2 + ((u.2 : ℤ) - v.2) ^ 2 := by ring
    linarith
  exact int_sq_add_sq_eq_five hsq

/-- Counter-clockwise orientation test about the board pivot `(p, p)` with `p = pivotCoord n`:
`((i - p)(j' - p) > (i' - p)(j - p))`. -/
def IsCCWArc (n : ℕ) (u v : Fin n × Fin n) : Prop :=
  ((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) >
    ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n)

/-- Definitional unfolding of `IsCCWArc`. -/
lemma isCCWArc_def (n : ℕ) (u v : Fin n × Fin n) :
    IsCCWArc n u v =
      (((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) >
        ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n)) := by rfl

/-- Characterization of `IsCCWArc`. -/
@[simp, grind =] theorem isCCWArc_iff {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      ((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) >
        ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n) := by rfl

/-- Exact determinant-positivity form of `IsCCWArc`. -/
theorem isCCWArc_iff_det_pos {n : ℕ} {u v : Fin n × Fin n} :
    IsCCWArc n u v ↔
      0 < ((u.1 : ℝ) - pivotCoord n) * ((v.2 : ℝ) - pivotCoord n) -
        ((v.1 : ℝ) - pivotCoord n) * ((u.2 : ℝ) - pivotCoord n) := by
  rw [isCCWArc_iff, gt_iff_lt, sub_pos]

/-- Integer-arithmetic characterization of `IsCCWArc`, clearing denominators by a factor of `4`. -/
theorem isCCWArc_iff_int (n : ℕ) (u v : Fin n × Fin n) :
    IsCCWArc n u v ↔
      (2 * (u.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (v.2 : ℤ) - ((n : ℤ) - 1)) >
        (2 * (v.1 : ℤ) - ((n : ℤ) - 1)) * (2 * (u.2 : ℤ) - ((n : ℤ) - 1)) := by
  rw [isCCWArc_iff, pivotCoord_def]
  have hmul :
      (4 : ℝ) * (((u.1 : ℝ) - ((n : ℝ) - 1) / 2) * ((v.2 : ℝ) - ((n : ℝ) - 1) / 2)) =
        ((2 * (u.1 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) *
          ((2 * (v.2 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) := by
    push_cast; ring
  have hmul' :
      (4 : ℝ) * (((v.1 : ℝ) - ((n : ℝ) - 1) / 2) * ((u.2 : ℝ) - ((n : ℝ) - 1) / 2)) =
        ((2 * (v.1 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) *
          ((2 * (u.2 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) := by
    push_cast; ring
  constructor
  · intro h
    have h4 : (4 : ℝ) * (((v.1 : ℝ) - ((n : ℝ) - 1) / 2) * ((u.2 : ℝ) - ((n : ℝ) - 1) / 2)) <
        (4 : ℝ) * (((u.1 : ℝ) - ((n : ℝ) - 1) / 2) * ((v.2 : ℝ) - ((n : ℝ) - 1) / 2)) := by
      linarith
    rw [hmul, hmul'] at h4
    exact_mod_cast h4
  · intro h
    have h4 : ((2 * (v.1 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) *
          ((2 * (u.2 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) <
        ((2 * (u.1 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) *
          ((2 * (v.2 : ℤ) - ((n : ℤ) - 1) : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [← hmul, ← hmul'] at h4
    linarith

/-- Decidable instance for `IsCCWArc`. -/
instance instDecidableRelIsCCWArc (n : ℕ) : DecidableRel (IsCCWArc n) :=
  fun u v ↦ decidable_of_iff _ (isCCWArc_iff_int n u v).symm

/-- `IsCCWArc` is asymmetric. -/
theorem IsCCWArc.not_symm {n : ℕ} {u v : Fin n × Fin n} (h : IsCCWArc n u v) :
    ¬ IsCCWArc n v u := by
  rw [isCCWArc_iff] at h ⊢
  linarith

/-- The whirling-knight digraph on the $n \times n$ board `Fin n × Fin n`, having a directed arc
`u → v` iff `(u, v)` is a knight step and proceeds counter-clockwise about the pivot. -/
def whirlingKnightDigraph (n : ℕ) : Digraph (Fin n × Fin n) where
  Adj u v := IsKnightStep u v ∧ IsCCWArc n u v

/-- Definitional unfolding of `whirlingKnightDigraph`. -/
lemma whirlingKnightDigraph_def (n : ℕ) :
    whirlingKnightDigraph n = ⟨fun u v ↦ IsKnightStep u v ∧ IsCCWArc n u v⟩ := by rfl

/-- Adjacency characterization for `whirlingKnightDigraph`. -/
@[simp, grind =] theorem whirlingKnightDigraph_adj (n : ℕ) (u v : Fin n × Fin n) :
    (whirlingKnightDigraph n).Adj u v ↔ IsKnightStep u v ∧ IsCCWArc n u v := by rfl

/-- Decidable adjacency instance for `whirlingKnightDigraph`. -/
instance instDecidableRelWhirlingKnightDigraph (n : ℕ) :
    DecidableRel (whirlingKnightDigraph n).Adj :=
  fun u v ↦ decidable_of_iff (IsKnightStep u v ∧ IsCCWArc n u v)
    (whirlingKnightDigraph_adj n u v).symm

/-- The whirling-knight digraph is loopless. -/
theorem isLoopless_whirlingKnightDigraph (n : ℕ) : (whirlingKnightDigraph n).IsLoopless :=
  fun _ h ↦ ((whirlingKnightDigraph_adj n _ _).mp h).1.ne rfl

/-- The whirling-knight digraph is oriented (no pair of opposite arcs). -/
theorem isOriented_whirlingKnightDigraph (n : ℕ) : (whirlingKnightDigraph n).IsOriented := by
  intro u v huv hvu
  rw [whirlingKnightDigraph_adj] at huv hvu
  exact huv.2.not_symm hvu.2

end DigraphDefs

/-! ### North Plumb-Line Crossing and Weights -/

section PlumbLine

/-- An arc `u → v` crosses the open north plumb-line `{(x, p) : x < p}` above the pivot `(p, p)`
when some interior point `(1 - t) u + t v` with `0 < t < 1` lies on `{(x, p) : x < p}`. -/
def CrossesNorthPlumbLine (n : ℕ) (u v : Fin n × Fin n) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord n ∧
    (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord n

/-- Definitional unfolding of `CrossesNorthPlumbLine`. -/
lemma crossesNorthPlumbLine_def (n : ℕ) (u v : Fin n × Fin n) :
    CrossesNorthPlumbLine n u v =
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord n ∧
        (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord n) := by rfl

/-- Characterization of `CrossesNorthPlumbLine`. -/
@[simp, grind =] theorem crossesNorthPlumbLine_iff {n : ℕ} {u v : Fin n × Fin n} :
    CrossesNorthPlumbLine n u v ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) < pivotCoord n ∧
        (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) = pivotCoord n := by rfl

/-- Sufficient criterion for `CrossesNorthPlumbLine` by linear interpolation at the crossing
parameter `t = (p - u.2) / (v.2 - u.2)`. -/
theorem crossesNorthPlumbLine_of_interp {n : ℕ} {u v : Fin n × Fin n}
    (hne : (u.2 : ℝ) ≠ (v.2 : ℝ))
    (ht0 : 0 < (pivotCoord n - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)))
    (ht1 : (pivotCoord n - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)) < 1)
    (hi :
      (1 - (pivotCoord n - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ))) * (u.1 : ℝ) +
        ((pivotCoord n - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ))) * (v.1 : ℝ) < pivotCoord n) :
    CrossesNorthPlumbLine n u v := by
  rw [crossesNorthPlumbLine_iff]
  refine ⟨(pivotCoord n - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)), ht0, ht1, hi, ?_⟩
  have hsub : (v.2 : ℝ) - (u.2 : ℝ) ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub]
  ring

/-- On an even-size board `2 * h`, an arc whose both endpoints lie on or east of column `h`
never crosses the north plumb-line. -/
theorem not_crossesNorthPlumbLine_of_le_col {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hu : h ≤ u.2.val) (hv : h ≤ v.2.val) : ¬ CrossesNorthPlumbLine (2 * h) u v := by
  rw [crossesNorthPlumbLine_iff]
  rintro ⟨t, ht0, ht1, -, hcol⟩
  rw [pivotCoord_two_mul] at hcol
  have huR : (h : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hu
  have hvR : (h : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv
  have hge : (h : ℝ) ≤ (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) := by nlinarith
  linarith

/-- On an even-size board `2 * h`, an arc whose both endpoints lie strictly west of column `h`
never crosses the north plumb-line. -/
theorem not_crossesNorthPlumbLine_of_col_lt {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hu : u.2.val < h) (hv : v.2.val < h) : ¬ CrossesNorthPlumbLine (2 * h) u v := by
  rw [crossesNorthPlumbLine_iff]
  rintro ⟨t, ht0, ht1, -, hcol⟩
  rw [pivotCoord_two_mul] at hcol
  have huR : (u.2 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (u.2.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hu
    linarith
  have hvR : (v.2 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (v.2.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hv
    linarith
  have hle : (1 - t) * (u.2 : ℝ) + t * (v.2 : ℝ) ≤ (h : ℝ) - 1 := by nlinarith
  linarith

/-- For an even board `n = 2 * h`, any CCW arc `u → v` crosses the north plumb-line iff `u` lies
east of the pivot column (`h ≤ u.2.val`) and `v` lies west of the pivot column
(`v.2.val < h`). -/
theorem crossesNorthPlumbLine_iff_of_even_of_isCCWArc {h : ℕ} {u v : Fin (2 * h) × Fin (2 * h)}
    (hccw : IsCCWArc (2 * h) u v) :
    CrossesNorthPlumbLine (2 * h) u v ↔ v.2.val < h ∧ h ≤ u.2.val := by
  rw [isCCWArc_iff, pivotCoord_two_mul] at hccw
  rw [crossesNorthPlumbLine_iff]
  constructor
  · rintro ⟨t, ht0, ht1, hi, hcol⟩
    rw [pivotCoord_two_mul] at hi hcol
    have hvu_ne : (u.2 : ℝ) ≠ (v.2 : ℝ) := by
      intro heq
      rw [heq] at hcol
      have hp : (v.2 : ℝ) = pivotCoord (2 * h) := by
        rw [pivotCoord_two_mul]
        linarith
      exact nat_cast_ne_pivotCoord_two_mul h v.2.val hp
    have hsub_ne : (v.2 : ℝ) - (u.2 : ℝ) ≠ 0 := sub_ne_zero.mpr hvu_ne.symm
    have ht_eq : t = ((h : ℝ) - 1 / 2 - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)) := by
      field_simp [hsub_ne]
      linarith
    have h1t_eq : 1 - t = ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) / ((v.2 : ℝ) - (u.2 : ℝ)) := by
      rw [ht_eq]
      field_simp [hsub_ne]
      ring
    have hi_rel :
        (1 - t) * ((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) +
          t * ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) < 0 := by linarith
    have hid :
        (1 - t) * ((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) + t * ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) =
          (((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) -
            ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((u.2 : ℝ) - ((h : ℝ) - 1 / 2))) /
              ((v.2 : ℝ) - (u.2 : ℝ)) := by
      rw [h1t_eq, ht_eq]
      field_simp [hsub_ne]
      ring
    rw [hid] at hi_rel
    have hdet :
        0 < ((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) -
          ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((u.2 : ℝ) - ((h : ℝ) - 1 / 2)) := by
      linarith
    have hvu_lt : (v.2 : ℝ) < (u.2 : ℝ) := by
      by_contra hle
      push Not at hle
      have hsub_nn : 0 ≤ (v.2 : ℝ) - (u.2 : ℝ) := by linarith
      have hdiv_nn :
          0 ≤ (((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) -
            ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((u.2 : ℝ) - ((h : ℝ) - 1 / 2))) /
            ((v.2 : ℝ) - (u.2 : ℝ)) :=
        div_nonneg hdet.le hsub_nn
      linarith
    have hvp : (v.2 : ℝ) < (h : ℝ) - 1 / 2 := by
      have : 0 < (1 - t) * ((u.2 : ℝ) - (v.2 : ℝ)) :=
        mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hvu_lt)
      linarith
    have hpu : (h : ℝ) - 1 / 2 < (u.2 : ℝ) := by
      have : 0 < t * ((u.2 : ℝ) - (v.2 : ℝ)) := mul_pos ht0 (sub_pos.mpr hvu_lt)
      linarith
    have hv_nat : v.2.val < h := by
      by_contra hge
      push Not at hge
      have : (h : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hge
      linarith
    have hu_nat : h ≤ u.2.val := by
      by_contra hlt
      push Not at hlt
      have : (u.2.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hlt
      linarith
    exact ⟨hv_nat, hu_nat⟩
  · rintro ⟨hv, hu⟩
    have hvR : (v.2 : ℝ) ≤ (h : ℝ) - 1 := by
      have : (v.2.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hv
      linarith
    have huR : (h : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hu
    have hvp : (v.2 : ℝ) < (h : ℝ) - 1 / 2 := by linarith
    have hpu : (h : ℝ) - 1 / 2 < (u.2 : ℝ) := by linarith
    have hne : (u.2 : ℝ) ≠ (v.2 : ℝ) := by linarith
    have hnum_neg : (h : ℝ) - 1 / 2 - (u.2 : ℝ) < 0 := by linarith
    have hden_neg : (v.2 : ℝ) - (u.2 : ℝ) < 0 := by linarith
    have ht0 : 0 < (pivotCoord (2 * h) - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)) := by
      rw [pivotCoord_two_mul]; exact div_pos_of_neg_of_neg hnum_neg hden_neg
    have ht1 : (pivotCoord (2 * h) - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ)) < 1 := by
      rw [pivotCoord_two_mul, div_lt_one_of_neg hden_neg]; linarith
    have hc := crossesNorthPlumbLine_of_interp hne ht0 ht1 ?_
    · rw [crossesNorthPlumbLine_iff] at hc; exact hc
    · rw [pivotCoord_two_mul]
      set t : ℝ := ((h : ℝ) - 1 / 2 - (u.2 : ℝ)) / ((v.2 : ℝ) - (u.2 : ℝ))
      have hdet :
          0 < ((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) -
            ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((u.2 : ℝ) - ((h : ℝ) - 1 / 2)) := by
        linarith
      have hsub_ne : (v.2 : ℝ) - (u.2 : ℝ) ≠ 0 := sub_ne_zero.mpr hne.symm
      have hdiff_eq :
          (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) - ((h : ℝ) - 1 / 2) =
            (((u.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((v.2 : ℝ) - ((h : ℝ) - 1 / 2)) -
              ((v.1 : ℝ) - ((h : ℝ) - 1 / 2)) * ((u.2 : ℝ) - ((h : ℝ) - 1 / 2))) /
              ((v.2 : ℝ) - (u.2 : ℝ)) := by
        simp only [t]; field_simp [hsub_ne]; ring
      have hneg : (1 - t) * (u.1 : ℝ) + t * (v.1 : ℝ) - ((h : ℝ) - 1 / 2) < 0 := by
        rw [hdiff_eq]; exact div_neg_of_pos_of_neg hdet hden_neg
      linarith

section PlumbWeight

/-- Indicator weight `w_e ∈ {0, 1}` for crossing the north plumb-line. -/
noncomputable def plumbWeight (n : ℕ) (u v : Fin n × Fin n) : ℝ :=
  @ite ℝ (CrossesNorthPlumbLine n u v) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `plumbWeight`. -/
lemma plumbWeight_def (n : ℕ) (u v : Fin n × Fin n) :
    plumbWeight n u v =
      @ite ℝ (CrossesNorthPlumbLine n u v) (Classical.propDecidable _) 1 0 := by rfl

/-- `plumbWeight` equals `1` when the arc crosses the north plumb-line. -/
theorem plumbWeight_of_crosses {n : ℕ} {u v : Fin n × Fin n}
    (h : CrossesNorthPlumbLine n u v) : plumbWeight n u v = 1 := by
  rw [plumbWeight_def]
  split_ifs
  rfl

/-- `plumbWeight` equals `0` when the arc does not cross the north plumb-line. -/
theorem plumbWeight_of_not_crosses {n : ℕ} {u v : Fin n × Fin n}
    (h : ¬ CrossesNorthPlumbLine n u v) : plumbWeight n u v = 0 := by
  rw [plumbWeight_def]
  split_ifs
  rfl

/-- Characterization of `plumbWeight n u v = 1`. -/
@[simp, grind =] theorem plumbWeight_eq_one_iff {n : ℕ} {u v : Fin n × Fin n} :
    plumbWeight n u v = 1 ↔ CrossesNorthPlumbLine n u v := by
  rw [plumbWeight_def]
  split_ifs with hp
  · exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h ↦ absurd h hp⟩

/-- Characterization of `plumbWeight n u v = 0`. -/
@[simp, grind =] theorem plumbWeight_eq_zero_iff {n : ℕ} {u v : Fin n × Fin n} :
    plumbWeight n u v = 0 ↔ ¬ CrossesNorthPlumbLine n u v := by
  rw [plumbWeight_def]
  split_ifs with hp
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hn ↦ absurd hp hn⟩
  · exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩

/-- `plumbWeight` is nonnegative. -/
theorem plumbWeight_nonneg (n : ℕ) (u v : Fin n × Fin n) : 0 ≤ plumbWeight n u v := by
  rw [plumbWeight_def]
  split_ifs <;> norm_num

/-- `plumbWeight` is at most `1`. -/
theorem plumbWeight_le_one (n : ℕ) (u v : Fin n × Fin n) : plumbWeight n u v ≤ 1 := by
  rw [plumbWeight_def]
  split_ifs <;> norm_num

end PlumbWeight

/-- Arc-indexed plumb-line weight on `(whirlingKnightDigraph n).arcSet`. -/
noncomputable def arcPlumbWeight (n : ℕ) (e : (whirlingKnightDigraph n).arcSet) : ℝ :=
  plumbWeight n e.1.1 e.1.2

/-- Definitional unfolding of `arcPlumbWeight`. -/
lemma arcPlumbWeight_def (n : ℕ) (e : (whirlingKnightDigraph n).arcSet) :
    arcPlumbWeight n e = plumbWeight n e.1.1 e.1.2 := by rfl

/-- Evaluation of `arcPlumbWeight`. -/
@[simp, grind =] theorem arcPlumbWeight_apply (n : ℕ) (e : (whirlingKnightDigraph n).arcSet) :
    arcPlumbWeight n e = plumbWeight n e.1.1 e.1.2 := by rfl

end PlumbLine

/-! ### Whirling Tours and Coil Count -/

section Tours

/-- A cyclic bijection `ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n` is a whirling
knight's tour if every consecutive pair `(ψ t, ψ (t + 1))` is a directed arc of
`whirlingKnightDigraph n`. -/
def IsWhirlingTour (n : ℕ)
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) : Prop :=
  ∀ t : ZMod (Fintype.card (Fin n × Fin n)), (whirlingKnightDigraph n).Adj (ψ t) (ψ (t + 1))

/-- Definitional unfolding of `IsWhirlingTour`. -/
lemma isWhirlingTour_def (n : ℕ)
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) :
    IsWhirlingTour n ψ =
      ∀ t : ZMod (Fintype.card (Fin n × Fin n)),
        (whirlingKnightDigraph n).Adj (ψ t) (ψ (t + 1)) := by rfl

/-- Characterization of `IsWhirlingTour`. -/
@[simp, grind =] theorem isWhirlingTour_iff {n : ℕ}
    {ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n} :
    IsWhirlingTour n ψ ↔
      ∀ t : ZMod (Fintype.card (Fin n × Fin n)),
        (whirlingKnightDigraph n).Adj (ψ t) (ψ (t + 1)) := by rfl

/-- The coil count of a whirling tour `ψ` on an $n \times n$ board: the number of arcs
`(ψ t, ψ (t + 1))` that cross the north plumb-line. -/
noncomputable def tourCoilCount (n : ℕ)
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) : ℕ := by
  classical
  have : NeZero (Fintype.card (Fin n × Fin n)) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hfin : Finite (ZMod (Fintype.card (Fin n × Fin n))) := Finite.of_equiv _ ψ.symm
    rw [h0] at hfin
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin
  exact #{t : ZMod (Fintype.card (Fin n × Fin n)) |
    CrossesNorthPlumbLine n (ψ t) (ψ (t + 1))}

/-- Explicit `Finset.filter` cardinality characterization of `tourCoilCount` given a `NeZero`
instance on `Fintype.card (Fin n × Fin n)`. -/
theorem tourCoilCount_eq_card_filter {n : ℕ}
    [NeZero (Fintype.card (Fin n × Fin n))]
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) :
    tourCoilCount n ψ =
      let : DecidablePred (fun t : ZMod (Fintype.card (Fin n × Fin n)) ↦
        CrossesNorthPlumbLine n (ψ t) (ψ (t + 1))) := Classical.decPred _
      #{t : ZMod (Fintype.card (Fin n × Fin n)) |
        CrossesNorthPlumbLine n (ψ t) (ψ (t + 1))} := by
  classical
  rw [tourCoilCount]

/-- `tourCoilCount n ψ` cast to `ℝ` equals the sum of `plumbWeight` over all tour steps
`t : ZMod (Fintype.card (Fin n × Fin n))`. -/
theorem tourCoilCount_cast_eq_sum {n : ℕ}
    [NeZero (Fintype.card (Fin n × Fin n))]
    (ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n) :
    (tourCoilCount n ψ : ℝ) =
      ∑ t : ZMod (Fintype.card (Fin n × Fin n)), plumbWeight n (ψ t) (ψ (t + 1)) := by
  classical
  rw [tourCoilCount_eq_card_filter]
  change (#{t : ZMod (Fintype.card (Fin n × Fin n)) |
      CrossesNorthPlumbLine n (ψ t) (ψ (t + 1))} : ℝ) = _
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hcross : CrossesNorthPlumbLine n (ψ t) (ψ (t + 1))
  · simp only [hcross, ↓reduceIte, Nat.cast_one]
    exact (plumbWeight_of_crosses hcross).symm
  · simp only [hcross, ↓reduceIte, Nat.cast_zero]
    exact (plumbWeight_of_not_crosses hcross).symm

/-- Existence of an $n \times n$ whirling knight's tour with coil count `c`. -/
def HasWhirlingTourWithCoils (n c : ℕ) : Prop :=
  ∃ ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n,
    IsWhirlingTour n ψ ∧ tourCoilCount n ψ = c

/-- Definitional unfolding of `HasWhirlingTourWithCoils`. -/
lemma hasWhirlingTourWithCoils_def (n c : ℕ) :
    HasWhirlingTourWithCoils n c =
      ∃ ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n,
        IsWhirlingTour n ψ ∧ tourCoilCount n ψ = c := by rfl

/-- Characterization of `HasWhirlingTourWithCoils`. -/
@[simp, grind =] theorem hasWhirlingTourWithCoils_iff {n c : ℕ} :
    HasWhirlingTourWithCoils n c ↔
      ∃ ψ : ZMod (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n,
        IsWhirlingTour n ψ ∧ tourCoilCount n ψ = c := by rfl

end Tours

/-! ### Cycle-Cover LP Relaxation and Farkas Certificates -/

section CycleCoverLP

/-- Feasibility of a real arc assignment `x : D.arcSet → ℝ` for the cycle-cover LP relaxation
$(\mathrm{LP}_{D, w, c})$: every vertex has total incoming weight `1` and outgoing weight `1`,
total arc-weight inner product equals `c`, and `0 ≤ x e ≤ 1` for every arc `e`. -/
def IsCycleCoverLPFeasible {V : Type*} [DecidableEq V] (D : Digraph V)
    [Fintype D.arcSet] (w : D.arcSet → ℝ) (c : ℝ) (x : D.arcSet → ℝ) : Prop :=
  (∀ v : V, (∑ e : D.arcSet with e.1.2 = v, x e) = 1) ∧
  (∀ v : V, (∑ e : D.arcSet with e.1.1 = v, x e) = 1) ∧
  (∑ e : D.arcSet, w e * x e) = c ∧
  (∀ e : D.arcSet, 0 ≤ x e ∧ x e ≤ 1)

/-- Definitional unfolding of `IsCycleCoverLPFeasible`. -/
lemma isCycleCoverLPFeasible_def {V : Type*} [DecidableEq V] (D : Digraph V)
    [Fintype D.arcSet] (w : D.arcSet → ℝ) (c : ℝ) (x : D.arcSet → ℝ) :
    IsCycleCoverLPFeasible D w c x =
      ((∀ v : V, (∑ e : D.arcSet with e.1.2 = v, x e) = 1) ∧
      (∀ v : V, (∑ e : D.arcSet with e.1.1 = v, x e) = 1) ∧
      (∑ e : D.arcSet, w e * x e) = c ∧
      (∀ e : D.arcSet, 0 ≤ x e ∧ x e ≤ 1)) := by rfl

/-- Characterization of `IsCycleCoverLPFeasible`. -/
@[simp, grind =] theorem isCycleCoverLPFeasible_iff {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ} :
    IsCycleCoverLPFeasible D w c x ↔
      (∀ v : V, (∑ e : D.arcSet with e.1.2 = v, x e) = 1) ∧
      (∀ v : V, (∑ e : D.arcSet with e.1.1 = v, x e) = 1) ∧
      (∑ e : D.arcSet, w e * x e) = c ∧
      (∀ e : D.arcSet, 0 ≤ x e ∧ x e ≤ 1) := by rfl

/-- In-degree sum constraint extracted from `IsCycleCoverLPFeasible`. -/
theorem IsCycleCoverLPFeasible.sum_in_eq {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) (v : V) :
    (∑ e : D.arcSet with e.1.2 = v, x e) = 1 :=
  (isCycleCoverLPFeasible_iff.mp hx).1 v

/-- Out-degree sum constraint extracted from `IsCycleCoverLPFeasible`. -/
theorem IsCycleCoverLPFeasible.sum_out_eq {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) (v : V) :
    (∑ e : D.arcSet with e.1.1 = v, x e) = 1 :=
  (isCycleCoverLPFeasible_iff.mp hx).2.1 v

/-- Coil-count equality constraint extracted from `IsCycleCoverLPFeasible`. -/
theorem IsCycleCoverLPFeasible.sum_weight_eq {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) :
    (∑ e : D.arcSet, w e * x e) = c :=
  (isCycleCoverLPFeasible_iff.mp hx).2.2.1

/-- Nonnegativity bound extracted from `IsCycleCoverLPFeasible`. -/
theorem IsCycleCoverLPFeasible.nonneg {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) (e : D.arcSet) : 0 ≤ x e :=
  ((isCycleCoverLPFeasible_iff.mp hx).2.2.2 e).1

/-- Unit upper bound extracted from `IsCycleCoverLPFeasible`. -/
theorem IsCycleCoverLPFeasible.le_one {V : Type*} [DecidableEq V]
    {D : Digraph V} [Fintype D.arcSet] {w : D.arcSet → ℝ} {c : ℝ} {x : D.arcSet → ℝ}
    (hx : IsCycleCoverLPFeasible D w c x) (e : D.arcSet) : x e ≤ 1 :=
  ((isCycleCoverLPFeasible_iff.mp hx).2.2.2 e).2

/-- The per-arc Farkas quantity `LHS_e := α_v + β_u + γ * w_e` for an arc `e = (u, v)`. -/
def farkasLHS {V : Type*} (α β : V → ℝ) (γ : ℝ) {D : Digraph V} (w : D.arcSet → ℝ)
    (e : D.arcSet) : ℝ :=
  α e.1.2 + β e.1.1 + γ * w e

/-- Definitional unfolding of `farkasLHS`. -/
lemma farkasLHS_def {V : Type*} (α β : V → ℝ) (γ : ℝ) {D : Digraph V} (w : D.arcSet → ℝ)
    (e : D.arcSet) :
    farkasLHS α β γ w e = α e.1.2 + β e.1.1 + γ * w e := by rfl

/-- Evaluation of `farkasLHS`. -/
@[simp, grind =] theorem farkasLHS_apply {V : Type*} (α β : V → ℝ) (γ : ℝ) {D : Digraph V}
    (w : D.arcSet → ℝ) (e : D.arcSet) :
    farkasLHS α β γ w e = α e.1.2 + β e.1.1 + γ * w e := by rfl

/-- The scalar Farkas quantity `RHS := ∑ v, α_v + ∑ v, β_v + c * γ`. -/
def farkasRHS {V : Type*} [Fintype V] (α β : V → ℝ) (γ c : ℝ) : ℝ :=
  (∑ v : V, α v) + (∑ v : V, β v) + c * γ

/-- Definitional unfolding of `farkasRHS`. -/
lemma farkasRHS_def {V : Type*} [Fintype V] (α β : V → ℝ) (γ c : ℝ) :
    farkasRHS α β γ c = (∑ v : V, α v) + (∑ v : V, β v) + c * γ := by rfl

/-- Evaluation of `farkasRHS`. -/
@[simp, grind =] theorem farkasRHS_apply {V : Type*} [Fintype V] (α β : V → ℝ) (γ c : ℝ) :
    farkasRHS α β γ c = (∑ v : V, α v) + (∑ v : V, β v) + c * γ := by rfl

/-- A triple `(α, β, γ)` is a Farkas certificate for infeasibility of the cycle-cover LP when
`farkasLHS α β γ w e ≤ 0` on every arc `e` and `0 < farkasRHS α β γ c`. -/
def IsFarkasCertificate {V : Type*} [Fintype V] {D : Digraph V} (w : D.arcSet → ℝ) (c : ℝ)
    (α β : V → ℝ) (γ : ℝ) : Prop :=
  (∀ e : D.arcSet, farkasLHS α β γ w e ≤ 0) ∧ 0 < farkasRHS α β γ c

/-- Definitional unfolding of `IsFarkasCertificate`. -/
lemma isFarkasCertificate_def {V : Type*} [Fintype V] {D : Digraph V} (w : D.arcSet → ℝ) (c : ℝ)
    (α β : V → ℝ) (γ : ℝ) :
    IsFarkasCertificate w c α β γ =
      ((∀ e : D.arcSet, farkasLHS α β γ w e ≤ 0) ∧ 0 < farkasRHS α β γ c) := by rfl

/-- Characterization of `IsFarkasCertificate`. -/
@[simp, grind =] theorem isFarkasCertificate_iff {V : Type*} [Fintype V] {D : Digraph V}
    {w : D.arcSet → ℝ} {c : ℝ} {α β : V → ℝ} {γ : ℝ} :
    IsFarkasCertificate w c α β γ ↔
      (∀ e : D.arcSet, farkasLHS α β γ w e ≤ 0) ∧ 0 < farkasRHS α β γ c := by rfl

/-- Per-arc nonpositivity extracted from `IsFarkasCertificate`. -/
theorem IsFarkasCertificate.lhs_nonpos {V : Type*} [Fintype V] {D : Digraph V}
    {w : D.arcSet → ℝ} {c : ℝ} {α β : V → ℝ} {γ : ℝ}
    (h : IsFarkasCertificate w c α β γ) (e : D.arcSet) : farkasLHS α β γ w e ≤ 0 :=
  (isFarkasCertificate_iff.mp h).1 e

/-- Positive RHS bound extracted from `IsFarkasCertificate`. -/
theorem IsFarkasCertificate.rhs_pos {V : Type*} [Fintype V] {D : Digraph V}
    {w : D.arcSet → ℝ} {c : ℝ} {α β : V → ℝ} {γ : ℝ}
    (h : IsFarkasCertificate w c α β γ) : 0 < farkasRHS α β γ c :=
  (isFarkasCertificate_iff.mp h).2

end CycleCoverLP

end Papers.arxiv_2605_04603
