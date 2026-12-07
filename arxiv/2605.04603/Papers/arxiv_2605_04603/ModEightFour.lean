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
public import Papers.arxiv_2605_04603.CycleCoverLP
public import Papers.arxiv_2605_04603.GeometricLemma
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Whirling-Knight Tours for $n \equiv 4 \pmod 8$

Formalization of Section `\label{sec:T2}` and Theorem `\label{thm:T2}` under standard Lean axioms.
For $n = 8m + 4$ ($m \ge 0$), half-size $h = 4m + 2$, and coil count $c = 4m + 2$, we construct:

- the NE-triangle `T` (`t2Triangle`), its coordinate-sum parity slices `T_even` and `T_odd`
  (`t2TriangleEven`, `t2TriangleOdd`), and the block rows `R = {4k : 0 ≤ k ≤ m}` (`t2BlockRows`)
  together with `t2BlockIn` ($R \times \{h - 1\}$) and `t2BlockOut` ($R \times \{h\}$);
- the row-wise strip parity-counting identity `\eqref{eq:parity}` showing
  `|T_odd| - |T_even| = 2m + 1`;
- the closed-form Farkas certificate `\eqref{eq:T2cert}` (`t2Alpha`, `t2Beta`, `t2Gamma = -1`)
  satisfying `RHS = 1 > 0` and `LHS_e ≤ 0` across all six covering cases (i)–(vi) (including both
  sub-cases $i_u \le h - 2$ and $i_u = h - 1$ of case (ii));
- nonexistence of $(8m + 4) \times (8m + 4)$ whirling tours with $4m + 2$ coils
  (`thm_T2_of_param`), the residue-class formulation `thm_T2` for $n \equiv 4 \pmod 8$,
  the `TauCeti.ArrowWalk` corollary
  `not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_four`, and the worked example $n = 4$
  (`m = 0`).

## Main declarations

- `Papers.arxiv_2605_04603.t2Triangle`, `Papers.arxiv_2605_04603.t2TriangleEven`,
  `Papers.arxiv_2605_04603.t2TriangleOdd`: the NE-triangle and its parity slices.
- `Papers.arxiv_2605_04603.t2BlockRows`, `Papers.arxiv_2605_04603.t2BlockIn`,
  `Papers.arxiv_2605_04603.t2BlockOut`: the block rows and flanking column blocks.
- `Papers.arxiv_2605_04603.card_t2Triangle`,
  `Papers.arxiv_2605_04603.card_t2TriangleOdd_sub_even`:
  triangle cardinality and parity identity `\eqref{eq:parity}`.
- `Papers.arxiv_2605_04603.t2Alpha`, `Papers.arxiv_2605_04603.t2Beta`,
  `Papers.arxiv_2605_04603.t2Gamma`, `Papers.arxiv_2605_04603.farkasRHS_t2`,
  `Papers.arxiv_2605_04603.farkasLHS_t2_nonpos`,
  `Papers.arxiv_2605_04603.isFarkasCertificate_t2`: Farkas certificate `\eqref{eq:T2cert}`.
- `Papers.arxiv_2605_04603.thm_T2_of_param`, `Papers.arxiv_2605_04603.thm_T2`,
  `Papers.arxiv_2605_04603.not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_four`:
  main nonexistence theorems.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04603`):
  `\label{thm:T2}` (lines 84–87) and `\label{sec:T2}` (lines 409–583), including
  `\eqref{eq:T2T}`, `\eqref{eq:T2R}`, `\eqref{eq:T2cert}`, `\eqref{eq:parity}`, and the worked
  example `n = 4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04603

open Finset

/-! ### Board Cast Transport (`8 * m + 4` to `2 * (4 * m + 2)`) -/

section BoardCast

private def castBoard (m : ℕ) (u : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    Fin (2 * (4 * m + 2)) × Fin (2 * (4 * m + 2)) :=
  (Fin.cast (by omega) u.1, Fin.cast (by omega) u.2)

private lemma pivotCoord_eight_four (m : ℕ) :
    pivotCoord (8 * m + 4) = pivotCoord (2 * (4 * m + 2)) := by
  rw [show 8 * m + 4 = 2 * (4 * m + 2) by omega]

private lemma isKnightStep_castBoard_iff (m : ℕ) (u v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    IsKnightStep u v ↔ IsKnightStep (castBoard m u) (castBoard m v) := by
  rw [isKnightStep_iff, isKnightStep_iff]
  rfl

private lemma isCCWArc_castBoard_iff (m : ℕ) (u v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    IsCCWArc (8 * m + 4) u v ↔ IsCCWArc (2 * (4 * m + 2)) (castBoard m u) (castBoard m v) := by
  rw [isCCWArc_iff, isCCWArc_iff, pivotCoord_eight_four]
  rfl

private lemma whirlingKnightDigraph_adj_castBoard_iff (m : ℕ)
    (u v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    (whirlingKnightDigraph (8 * m + 4)).Adj u v ↔
      (whirlingKnightDigraph (2 * (4 * m + 2))).Adj (castBoard m u) (castBoard m v) := by
  rw [whirlingKnightDigraph_adj, whirlingKnightDigraph_adj,
    isKnightStep_castBoard_iff, isCCWArc_castBoard_iff]

private lemma crossesNorthPlumbLine_castBoard_iff (m : ℕ)
    (u v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    CrossesNorthPlumbLine (8 * m + 4) u v ↔
      CrossesNorthPlumbLine (2 * (4 * m + 2)) (castBoard m u) (castBoard m v) := by
  rw [crossesNorthPlumbLine_iff, crossesNorthPlumbLine_iff, pivotCoord_eight_four]
  rfl

private lemma t2_geometric_a {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hi : v.1.val + 2 ≤ 4 * m + 2) (hj : v.2.val + 1 = 4 * m + 2)
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v) :
    (u.2.val = 4 * m + 2 ∨ u.2.val = 4 * m + 3) ∧ CrossesNorthPlumbLine (8 * m + 4) u v := by
  have hadj' := (whirlingKnightDigraph_adj_castBoard_iff m u v).mp hadj
  have hga := geometric_lemma_a (h := 4 * m + 2) (u := castBoard m u) (v := castBoard m v)
    hi hj hadj'
  exact ⟨hga.1, (crossesNorthPlumbLine_castBoard_iff m u v).mpr hga.2⟩

private lemma t2_geometric_b {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hi : u.1.val + 2 ≤ 4 * m + 2) (hj : u.2.val = 4 * m + 2)
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v) :
    (v.2.val + 1 = 4 * m + 2 ∨ v.2.val + 2 = 4 * m + 2) ∧
      CrossesNorthPlumbLine (8 * m + 4) u v := by
  have hadj' := (whirlingKnightDigraph_adj_castBoard_iff m u v).mp hadj
  have hgb := geometric_lemma_b (h := 4 * m + 2) (u := castBoard m u) (v := castBoard m v)
    hi hj hadj'
  exact ⟨hgb.1, (crossesNorthPlumbLine_castBoard_iff m u v).mpr hgb.2⟩

private lemma not_crossesNorthPlumbLine_t2_of_le_col {m : ℕ}
    {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hu : 4 * m + 2 ≤ u.2.val) (hv : 4 * m + 2 ≤ v.2.val) :
    ¬ CrossesNorthPlumbLine (8 * m + 4) u v := by
  rw [crossesNorthPlumbLine_castBoard_iff]
  exact not_crossesNorthPlumbLine_of_le_col (h := 4 * m + 2) hu hv

end BoardCast

/-! ### NE-Triangle `T`, Parity Slices, and Block Rows `R` -/

section TriangleAndBlocks

/-- The NE-triangle `T = {(i, j) | i < h ∧ h ≤ j ∧ i + j < 8m + 4}` for `h = 4m + 2`. -/
def t2Triangle (m : ℕ) : Finset (Fin (8 * m + 4) × Fin (8 * m + 4)) :=
  Finset.univ.filter fun u ↦
    u.1.val < 4 * m + 2 ∧ 4 * m + 2 ≤ u.2.val ∧ u.1.val + u.2.val < 8 * m + 4

/-- Definitional unfolding of `t2Triangle`. -/
lemma t2Triangle_def (m : ℕ) :
    t2Triangle m =
      Finset.univ.filter fun u : Fin (8 * m + 4) × Fin (8 * m + 4) ↦
        u.1.val < 4 * m + 2 ∧ 4 * m + 2 ≤ u.2.val ∧ u.1.val + u.2.val < 8 * m + 4 := by
  rfl

/-- Membership characterization for `t2Triangle`. -/
theorem mem_t2Triangle_iff {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2Triangle m ↔
      u.1.val < 4 * m + 2 ∧ 4 * m + 2 ≤ u.2.val ∧ u.1.val + u.2.val < 8 * m + 4 := by
  rw [t2Triangle_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ u)

/-- Even coordinate-sum slice `T_even` of `t2Triangle m`. -/
def t2TriangleEven (m : ℕ) : Finset (Fin (8 * m + 4) × Fin (8 * m + 4)) :=
  (t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = 0

/-- Definitional unfolding of `t2TriangleEven`. -/
lemma t2TriangleEven_def (m : ℕ) :
    t2TriangleEven m = (t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = 0 := by
  rfl

/-- Membership characterization for `t2TriangleEven` via `t2Triangle`. -/
theorem mem_t2TriangleEven_iff_mem {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2TriangleEven m ↔ u ∈ t2Triangle m ∧ (u.1.val + u.2.val) % 2 = 0 := by
  rw [t2TriangleEven_def, Finset.mem_filter]

/-- Arithmetic membership characterization for `t2TriangleEven`. -/
theorem mem_t2TriangleEven_iff {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2TriangleEven m ↔
      u.1.val < 4 * m + 2 ∧ 4 * m + 2 ≤ u.2.val ∧ u.1.val + u.2.val < 8 * m + 4 ∧
        (u.1.val + u.2.val) % 2 = 0 := by
  simp only [mem_t2TriangleEven_iff_mem, mem_t2Triangle_iff, and_assoc]

/-- Odd coordinate-sum slice `T_odd` of `t2Triangle m`. -/
def t2TriangleOdd (m : ℕ) : Finset (Fin (8 * m + 4) × Fin (8 * m + 4)) :=
  (t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = 1

/-- Definitional unfolding of `t2TriangleOdd`. -/
lemma t2TriangleOdd_def (m : ℕ) :
    t2TriangleOdd m = (t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = 1 := by
  rfl

/-- Membership characterization for `t2TriangleOdd` via `t2Triangle`. -/
theorem mem_t2TriangleOdd_iff_mem {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2TriangleOdd m ↔ u ∈ t2Triangle m ∧ (u.1.val + u.2.val) % 2 = 1 := by
  rw [t2TriangleOdd_def, Finset.mem_filter]

/-- Arithmetic membership characterization for `t2TriangleOdd`. -/
theorem mem_t2TriangleOdd_iff {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2TriangleOdd m ↔
      u.1.val < 4 * m + 2 ∧ 4 * m + 2 ≤ u.2.val ∧ u.1.val + u.2.val < 8 * m + 4 ∧
        (u.1.val + u.2.val) % 2 = 1 := by
  simp only [mem_t2TriangleOdd_iff_mem, mem_t2Triangle_iff, and_assoc]

/-- `t2TriangleEven m` is a subset of `t2Triangle m`. -/
theorem t2TriangleEven_subset_t2Triangle (m : ℕ) : t2TriangleEven m ⊆ t2Triangle m := by
  intro u hu
  exact (mem_t2TriangleEven_iff_mem.mp hu).1

/-- `t2TriangleOdd m` is a subset of `t2Triangle m`. -/
theorem t2TriangleOdd_subset_t2Triangle (m : ℕ) : t2TriangleOdd m ⊆ t2Triangle m := by
  intro u hu
  exact (mem_t2TriangleOdd_iff_mem.mp hu).1

/-- `t2TriangleEven m` and `t2TriangleOdd m` are disjoint. -/
theorem t2TriangleEven_disjoint_t2TriangleOdd (m : ℕ) :
    Disjoint (t2TriangleEven m) (t2TriangleOdd m) := by
  rw [Finset.disjoint_left]
  intro u heven hodd
  have h0 := (mem_t2TriangleEven_iff_mem.mp heven).2
  have h1 := (mem_t2TriangleOdd_iff_mem.mp hodd).2
  omega

/-- `t2TriangleEven m ∪ t2TriangleOdd m = t2Triangle m`. -/
theorem t2TriangleEven_union_t2TriangleOdd (m : ℕ) :
    t2TriangleEven m ∪ t2TriangleOdd m = t2Triangle m := by
  ext u
  rw [Finset.mem_union, mem_t2TriangleEven_iff_mem, mem_t2TriangleOdd_iff_mem]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Nat.mod_two_eq_zero_or_one (u.1.val + u.2.val) with hp | hp
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, hp⟩

/-- Cardinality of the NE-triangle `t2Triangle m`: `|T| = h * (h + 1) / 2` where `h = 4 * m + 2`. -/
theorem card_t2Triangle (m : ℕ) :
    #(t2Triangle m) = (4 * m + 2) * (4 * m + 3) / 2 := by
  have hpart : #(t2Triangle m) = #(t2TriangleOdd m) + #(t2TriangleEven m) := by
    rw [← t2TriangleEven_union_t2TriangleOdd m,
      Finset.card_union_of_disjoint (t2TriangleEven_disjoint_t2TriangleOdd m), add_comm]
  have hmul : 2 * #(t2Triangle m) = (4 * m + 2) * (4 * m + 3) := by
    have hsum_rows : #(t2Triangle m) = ∑ i ∈ Finset.range (4 * m + 2), (4 * m + 2 - i) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun u ↦ u.1.val)
        (t := Finset.range (4 * m + 2))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        symm
        rw [← Finset.card_range (4 * m + 2 - i)]
        refine Finset.card_bij
          (fun k hk ↦ ((⟨i, by omega⟩,
            ⟨4 * m + 2 + k, by rw [Finset.mem_range] at hk; omega⟩) :
              Fin (8 * m + 4) × Fin (8 * m + 4))) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_filter, mem_t2Triangle_iff]
          dsimp only
          exact ⟨⟨by omega, by omega, by omega⟩, rfl⟩
        · intro k₁ _ k₂ _ heq
          have h2 : 4 * m + 2 + k₁ = 4 * m + 2 + k₂ := congrArg (fun u ↦ u.2.val) heq
          omega
        · intro u hu
          rw [Finset.mem_filter, mem_t2Triangle_iff] at hu
          refine ⟨u.2.val - (4 * m + 2), Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> dsimp only <;> omega
      · intro u hu
        rw [Finset.mem_coe, mem_t2Triangle_iff] at hu
        rw [Finset.mem_coe, Finset.mem_range]
        exact hu.1
    rw [hsum_rows]
    have htri : ∀ N : ℕ, 2 * ∑ i ∈ Finset.range N, (N - i) = N * (N + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hmul_add :
            2 * ((∑ k ∈ Finset.range N, (N - k)) + (N + 1)) =
              2 * (∑ k ∈ Finset.range N, (N - k)) + 2 * (N + 1) := by ring
        rw [hmul_add, ih]
        ring
    simpa [Nat.add_assoc] using htri (4 * m + 2)
  omega

/-- The block rows `R = {4k : 0 ≤ k ≤ m}` inside `Fin (8 * m + 4)`. -/
def t2BlockRows (m : ℕ) : Finset (Fin (8 * m + 4)) :=
  (Finset.univ : Finset (Fin (m + 1))).image fun k ↦ ⟨4 * k.val, by have := k.isLt; omega⟩

/-- Definitional unfolding of `t2BlockRows`. -/
lemma t2BlockRows_def (m : ℕ) :
    t2BlockRows m =
      (Finset.univ : Finset (Fin (m + 1))).image
        fun k ↦ ⟨4 * k.val, by have := k.isLt; omega⟩ := by
  rfl

/-- Membership characterization for `t2BlockRows`. -/
theorem mem_t2BlockRows_iff {m : ℕ} {r : Fin (8 * m + 4)} :
    r ∈ t2BlockRows m ↔ ∃ k : ℕ, k ≤ m ∧ r.val = 4 * k := by
  rw [t2BlockRows_def, Finset.mem_image]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, congrArg Fin.val hk.symm⟩
  · rintro ⟨k, hkm, hk⟩
    refine ⟨⟨k, Nat.lt_succ_of_le hkm⟩, Finset.mem_univ _, Fin.ext hk.symm⟩

/-- Modular characterization for `t2BlockRows`. -/
theorem mem_t2BlockRows_iff_mod {m : ℕ} {r : Fin (8 * m + 4)} :
    r ∈ t2BlockRows m ↔ r.val ≤ 4 * m ∧ r.val % 4 = 0 := by
  rw [mem_t2BlockRows_iff]
  constructor
  · rintro ⟨k, hkm, hk⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hle, hmod⟩
    exact ⟨r.val / 4, by omega, by omega⟩

/-- Cardinality of `t2BlockRows m`: `|R| = m + 1`. -/
theorem card_t2BlockRows (m : ℕ) : #(t2BlockRows m) = m + 1 := by
  rw [t2BlockRows_def, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    ext
    have hv : 4 * k₁.val = 4 * k₂.val := congrArg Fin.val h
    omega

/-- The block head cells `R × {h - 1}` directly west of the pivot column. -/
def t2BlockIn (m : ℕ) : Finset (Fin (8 * m + 4) × Fin (8 * m + 4)) :=
  t2BlockRows m ×ˢ {⟨4 * m + 1, by omega⟩}

/-- Definitional unfolding of `t2BlockIn`. -/
lemma t2BlockIn_def (m : ℕ) :
    t2BlockIn m = t2BlockRows m ×ˢ {⟨4 * m + 1, by omega⟩} := by
  rfl

/-- Membership characterization for `t2BlockIn`. -/
theorem mem_t2BlockIn_iff {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2BlockIn m ↔ u.1 ∈ t2BlockRows m ∧ u.2.val = 4 * m + 1 := by
  rw [t2BlockIn_def, Finset.mem_product, Finset.mem_singleton, Fin.ext_iff]

/-- Cardinality of `t2BlockIn m`: `|R × {h - 1}| = m + 1`. -/
theorem card_t2BlockIn (m : ℕ) : #(t2BlockIn m) = m + 1 := by
  rw [t2BlockIn_def, Finset.card_product, Finset.card_singleton, mul_one, card_t2BlockRows]

/-- The block tail cells `R × {h}` directly east of the pivot column. -/
def t2BlockOut (m : ℕ) : Finset (Fin (8 * m + 4) × Fin (8 * m + 4)) :=
  t2BlockRows m ×ˢ {⟨4 * m + 2, by omega⟩}

/-- Definitional unfolding of `t2BlockOut`. -/
lemma t2BlockOut_def (m : ℕ) :
    t2BlockOut m = t2BlockRows m ×ˢ {⟨4 * m + 2, by omega⟩} := by
  rfl

/-- Membership characterization for `t2BlockOut`. -/
theorem mem_t2BlockOut_iff {m : ℕ} {u : Fin (8 * m + 4) × Fin (8 * m + 4)} :
    u ∈ t2BlockOut m ↔ u.1 ∈ t2BlockRows m ∧ u.2.val = 4 * m + 2 := by
  rw [t2BlockOut_def, Finset.mem_product, Finset.mem_singleton, Fin.ext_iff]

/-- Cardinality of `t2BlockOut m`: `|R × {h}| = m + 1`. -/
theorem card_t2BlockOut (m : ℕ) : #(t2BlockOut m) = m + 1 := by
  rw [t2BlockOut_def, Finset.card_product, Finset.card_singleton, mul_one, card_t2BlockRows]

/-- `t2BlockIn m` is disjoint from `t2Triangle m` (column `h - 1` lies west of column `h`). -/
theorem t2BlockIn_disjoint_t2Triangle (m : ℕ) :
    Disjoint (t2BlockIn m) (t2Triangle m) := by
  rw [Finset.disjoint_left]
  intro u hin hT
  have hcol1 := (mem_t2BlockIn_iff.mp hin).2
  have hcol2 := (mem_t2Triangle_iff.mp hT).2.1
  omega

/-- `t2BlockIn m` is disjoint from `t2TriangleEven m`. -/
theorem t2BlockIn_disjoint_t2TriangleEven (m : ℕ) :
    Disjoint (t2BlockIn m) (t2TriangleEven m) :=
  (t2BlockIn_disjoint_t2Triangle m).mono_right (t2TriangleEven_subset_t2Triangle m)

/-- `t2BlockOut m` is contained in `t2TriangleEven m` (both `r ∈ R` and `h = 4m + 2` are even). -/
theorem t2BlockOut_subset_t2TriangleEven (m : ℕ) :
    t2BlockOut m ⊆ t2TriangleEven m := by
  intro u hout
  rw [mem_t2BlockOut_iff, mem_t2BlockRows_iff_mod] at hout
  rw [mem_t2TriangleEven_iff]
  omega

/-- `t2BlockOut m` is disjoint from `t2TriangleOdd m`. -/
theorem t2BlockOut_disjoint_t2TriangleOdd (m : ℕ) :
    Disjoint (t2BlockOut m) (t2TriangleOdd m) :=
  (t2TriangleEven_disjoint_t2TriangleOdd m).mono_left (t2BlockOut_subset_t2TriangleEven m)

end TriangleAndBlocks

/-! ### Parity Counting Identity (`\eqref{eq:parity}`) -/

section ParityCounting

private lemma card_t2Triangle_filter_mod (m p : ℕ) :
    #((t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = p) =
      ∑ i ∈ Finset.range (4 * m + 2),
        #((Finset.range (4 * m + 2 - i)).filter fun k ↦ (i + k) % 2 = p) := by
  let S := (t2Triangle m).filter fun u ↦ (u.1.val + u.2.val) % 2 = p
  change #S = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u ↦ u.1.val) (t := Finset.range (4 * m + 2))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    symm
    refine Finset.card_bij
      (fun k hk ↦ (⟨i, by omega⟩,
        ⟨4 * m + 2 + k, by rw [Finset.mem_filter, Finset.mem_range] at hk; omega⟩)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_filter, mem_t2Triangle_iff]
      dsimp only
      refine ⟨⟨⟨by omega, by omega, by omega⟩, ?_⟩, rfl⟩
      omega
    · intro k₁ _ k₂ _ heq
      have h2 : 4 * m + 2 + k₁ = 4 * m + 2 + k₂ := congrArg (fun u ↦ u.2.val) heq
      omega
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_filter, mem_t2Triangle_iff] at hu
      refine ⟨u.2.val - (4 * m + 2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        omega
      · ext <;> dsimp only <;> omega
  · intro u hu
    dsimp only [S] at hu
    rw [Finset.mem_coe, Finset.mem_filter, mem_t2Triangle_iff] at hu
    rw [Finset.mem_coe, Finset.mem_range]
    exact hu.1.1

private lemma parity_diff_range (i L : ℕ) :
    (#((Finset.range L).filter fun k ↦ (i + k) % 2 = 1) : ℤ) -
      (#((Finset.range L).filter fun k ↦ (i + k) % 2 = 0) : ℤ) =
    if L % 2 = 0 then 0 else if i % 2 = 1 then 1 else -1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hnot : L ∉ Finset.range L := Finset.notMem_range_self
    have h1 :
        #((Finset.range (L + 1)).filter fun k ↦ (i + k) % 2 = 1) =
          #((Finset.range L).filter fun k ↦ (i + k) % 2 = 1) +
            if (i + L) % 2 = 1 then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem, hnot]
    have h0 :
        #((Finset.range (L + 1)).filter fun k ↦ (i + k) % 2 = 0) =
          #((Finset.range L).filter fun k ↦ (i + k) % 2 = 0) +
            if (i + L) % 2 = 0 then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem, hnot]
    rw [h1, h0]
    push_cast
    rcases Nat.mod_two_eq_zero_or_one L with hL | hL <;>
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      simp [hL, hi] at ih ⊢ <;> omega

private lemma sum_odd_indicator_two_mul (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (if i % 2 = 1 then (1 : ℤ) else 0) = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp [h1, h2]

/-- Parity-counting identity on `t2Triangle m`: the number of cells with odd coordinate sum exceeds
the even count by `2 * m + 1`. -/
theorem card_t2TriangleOdd_sub_even (m : ℕ) :
    (#(t2TriangleOdd m) : ℤ) - (#(t2TriangleEven m) : ℤ) = 2 * m + 1 := by
  have hodd :
      #(t2TriangleOdd m) =
        ∑ i ∈ Finset.range (4 * m + 2),
          #((Finset.range (4 * m + 2 - i)).filter fun k ↦ (i + k) % 2 = 1) := by
    rw [t2TriangleOdd_def]
    exact card_t2Triangle_filter_mod m 1
  have heven :
      #(t2TriangleEven m) =
        ∑ i ∈ Finset.range (4 * m + 2),
          #((Finset.range (4 * m + 2 - i)).filter fun k ↦ (i + k) % 2 = 0) := by
    rw [t2TriangleEven_def]
    exact card_t2Triangle_filter_mod m 0
  rw [hodd, heven]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hrow :
      ∑ i ∈ Finset.range (4 * m + 2),
        ((#((Finset.range (4 * m + 2 - i)).filter fun k ↦ (i + k) % 2 = 1) : ℤ) -
          (#((Finset.range (4 * m + 2 - i)).filter fun k ↦ (i + k) % 2 = 0) : ℤ)) =
        ∑ i ∈ Finset.range (4 * m + 2), if i % 2 = 1 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [parity_diff_range]
    rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
    · have hL : (4 * m + 2 - i) % 2 = 0 := by omega
      simp [hpar, hL]
    · have hL : (4 * m + 2 - i) % 2 = 1 := by omega
      simp [hpar, hL]
  rw [hrow, show 4 * m + 2 = 2 * (2 * m + 1) by omega, sum_odd_indicator_two_mul]
  push_cast
  ring

end ParityCounting

/-! ### Farkas Certificate (`\eqref{eq:T2cert}`) -/

section Certificate

/-- Dual multiplier `α` for the in-degree constraints in the `n ≡ 4 [MOD 8]` Farkas certificate:
`-1` on `t2TriangleEven m`, `+1` on `t2BlockIn m`, and `0` elsewhere. -/
def t2Alpha (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) : ℝ :=
  -(if v ∈ t2TriangleEven m then 1 else 0) + (if v ∈ t2BlockIn m then 1 else 0)

/-- Definitional unfolding of `t2Alpha`. -/
lemma t2Alpha_def (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    t2Alpha m v =
      -(if v ∈ t2TriangleEven m then 1 else 0) + (if v ∈ t2BlockIn m then 1 else 0) := by
  rfl

/-- Evaluation of `t2Alpha`. -/
@[simp, grind =] theorem t2Alpha_apply (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    t2Alpha m v =
      -(if v ∈ t2TriangleEven m then 1 else 0) + (if v ∈ t2BlockIn m then 1 else 0) := by
  rfl

/-- `t2Alpha m v = -1` when `v ∈ t2TriangleEven m`. -/
theorem t2Alpha_of_mem_t2TriangleEven {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hv : v ∈ t2TriangleEven m) : t2Alpha m v = -1 := by
  have hnot : v ∉ t2BlockIn m :=
    Finset.disjoint_right.mp (t2BlockIn_disjoint_t2TriangleEven m) hv
  rw [t2Alpha_apply]
  split_ifs; norm_num

/-- `t2Alpha m v = 1` when `v ∈ t2BlockIn m`. -/
theorem t2Alpha_of_mem_t2BlockIn {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hv : v ∈ t2BlockIn m) : t2Alpha m v = 1 := by
  have hnot : v ∉ t2TriangleEven m :=
    Finset.disjoint_left.mp (t2BlockIn_disjoint_t2TriangleEven m) hv
  rw [t2Alpha_apply]
  split_ifs; norm_num

/-- `t2Alpha m v = 0` outside `t2TriangleEven m` and `t2BlockIn m`. -/
theorem t2Alpha_of_not_mem {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (h1 : v ∉ t2TriangleEven m) (h2 : v ∉ t2BlockIn m) : t2Alpha m v = 0 := by
  rw [t2Alpha_apply]
  split_ifs; norm_num

/-- `t2Alpha m v ≤ 0` when `v ∉ t2BlockIn m`. -/
theorem t2Alpha_nonpos_of_not_mem_t2BlockIn {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hv : v ∉ t2BlockIn m) : t2Alpha m v ≤ 0 := by
  rw [t2Alpha_apply]
  split_ifs <;> norm_num

/-- Dual multiplier `β` for the out-degree constraints in the `n ≡ 4 [MOD 8]` Farkas certificate:
`+1` on `t2TriangleOdd m` and `t2BlockOut m`, and `0` elsewhere. -/
def t2Beta (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) : ℝ :=
  (if v ∈ t2TriangleOdd m then 1 else 0) + (if v ∈ t2BlockOut m then 1 else 0)

/-- Definitional unfolding of `t2Beta`. -/
lemma t2Beta_def (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    t2Beta m v =
      (if v ∈ t2TriangleOdd m then 1 else 0) + (if v ∈ t2BlockOut m then 1 else 0) := by
  rfl

/-- Evaluation of `t2Beta`. -/
@[simp, grind =] theorem t2Beta_apply (m : ℕ) (v : Fin (8 * m + 4) × Fin (8 * m + 4)) :
    t2Beta m v =
      (if v ∈ t2TriangleOdd m then 1 else 0) + (if v ∈ t2BlockOut m then 1 else 0) := by
  rfl

/-- `t2Beta m v = 1` when `v ∈ t2TriangleOdd m`. -/
theorem t2Beta_of_mem_t2TriangleOdd {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hv : v ∈ t2TriangleOdd m) : t2Beta m v = 1 := by
  have hnot : v ∉ t2BlockOut m :=
    Finset.disjoint_right.mp (t2BlockOut_disjoint_t2TriangleOdd m) hv
  rw [t2Beta_apply]
  split_ifs; norm_num

/-- `t2Beta m v = 1` when `v ∈ t2BlockOut m`. -/
theorem t2Beta_of_mem_t2BlockOut {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hv : v ∈ t2BlockOut m) : t2Beta m v = 1 := by
  have hnot : v ∉ t2TriangleOdd m :=
    Finset.disjoint_left.mp (t2BlockOut_disjoint_t2TriangleOdd m) hv
  rw [t2Beta_apply]
  split_ifs; norm_num

/-- `t2Beta m v = 0` outside `t2TriangleOdd m` and `t2BlockOut m`. -/
theorem t2Beta_of_not_mem {m : ℕ} {v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (h1 : v ∉ t2TriangleOdd m) (h2 : v ∉ t2BlockOut m) : t2Beta m v = 0 := by
  rw [t2Beta_apply]
  split_ifs; norm_num

/-- Dual multiplier `γ = -1` for the coil-count equation in the `n ≡ 4 [MOD 8]` Farkas
certificate. -/
def t2Gamma : ℝ := -1

/-- Definitional unfolding of `t2Gamma`. -/
lemma t2Gamma_def : t2Gamma = -1 := by rfl

private lemma sum_indicator_eq_card {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ v : V, (if v ∈ S then (1 : ℝ) else 0) = (#S : ℝ) := by
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Verification of `farkasRHS = 1` for the `n ≡ 4 [MOD 8]` Farkas certificate. -/
theorem farkasRHS_t2 (m : ℕ) :
    farkasRHS (t2Alpha m) (t2Beta m) (-1) (4 * m + 2 : ℝ) = 1 := by
  rw [farkasRHS_apply]
  have halpha :
      ∑ v : Fin (8 * m + 4) × Fin (8 * m + 4), t2Alpha m v =
        -(#(t2TriangleEven m) : ℝ) + (#(t2BlockIn m) : ℝ) := by
    simp only [t2Alpha_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_indicator_eq_card]
  have hbeta :
      ∑ v : Fin (8 * m + 4) × Fin (8 * m + 4), t2Beta m v =
        (#(t2TriangleOdd m) : ℝ) + (#(t2BlockOut m) : ℝ) := by
    simp only [t2Beta_apply, Finset.sum_add_distrib, sum_indicator_eq_card]
  have hdiff :
      (#(t2TriangleOdd m) : ℝ) - (#(t2TriangleEven m) : ℝ) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast card_t2TriangleOdd_sub_even m
  have hin : (#(t2BlockIn m) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast card_t2BlockIn m
  have hout : (#(t2BlockOut m) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast card_t2BlockOut m
  rw [halpha, hbeta, hin, hout]
  linarith

private lemma farkasLHS_t2_case_v {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v) (hu : u ∈ t2BlockOut m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have hu' := mem_t2BlockOut_iff.mp hu
  have hrow := mem_t2BlockRows_iff_mod.mp hu'.1
  have hgb := t2_geometric_b (by omega) hu'.2 hadj
  have hbeta : t2Beta m u = 1 := t2Beta_of_mem_t2BlockOut hu
  have hw : plumbWeight (8 * m + 4) u v = 1 := plumbWeight_of_crosses hgb.2
  have hv_not_even : v ∉ t2TriangleEven m := by
    intro hv
    have hv' := mem_t2TriangleEven_iff.mp hv
    rcases hgb.1 with h1 | h2 <;> omega
  have hv_not_in : v ∉ t2BlockIn m := by
    intro hv
    have hv' := mem_t2BlockIn_iff.mp hv
    have hvrow := mem_t2BlockRows_iff_mod.mp hv'.1
    have hk : IsKnightStep u v := ((whirlingKnightDigraph_adj _ _ _).mp hadj).1
    rw [isKnightStep_iff] at hk
    have hcol : ((u.2 : ℤ) - v.2) ^ 2 = 1 := by
      have hsub : (u.2 : ℤ) - v.2 = 1 := by omega
      rw [hsub]; norm_num
    have hsq : ((u.1 : ℤ) - v.1) ^ 2 = 4 := by linarith
    have hbound1 : -2 ≤ (u.1 : ℤ) - v.1 := by nlinarith
    have hbound2 : (u.1 : ℤ) - v.1 ≤ 2 := by nlinarith
    interval_cases hgap : (u.1 : ℤ) - v.1 <;> norm_num at hsq <;> omega
  have halpha : t2Alpha m v = 0 := t2Alpha_of_not_mem hv_not_even hv_not_in
  rw [halpha, hbeta, hw]
  norm_num

private lemma farkasLHS_t2_case_iv {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v) (hv : v ∈ t2BlockIn m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have hv' := mem_t2BlockIn_iff.mp hv
  have hrow := mem_t2BlockRows_iff_mod.mp hv'.1
  have hga := t2_geometric_a (by omega) (by omega) hadj
  have halpha : t2Alpha m v = 1 := t2Alpha_of_mem_t2BlockIn hv
  have hw : plumbWeight (8 * m + 4) u v = 1 := plumbWeight_of_crosses hga.2
  have hk : IsKnightStep u v := ((whirlingKnightDigraph_adj _ _ _).mp hadj).1
  have hu_not_odd : u ∉ t2TriangleOdd m := by
    intro hu
    have hu' := mem_t2TriangleOdd_iff.mp hu
    have hpar := hk.parity_ne
    omega
  have hu_not_out : u ∉ t2BlockOut m := by
    intro hu
    have hu' := mem_t2BlockOut_iff.mp hu
    have hurow := mem_t2BlockRows_iff_mod.mp hu'.1
    rw [isKnightStep_iff] at hk
    have hcol : ((u.2 : ℤ) - v.2) ^ 2 = 1 := by
      have hsub : (u.2 : ℤ) - v.2 = 1 := by omega
      rw [hsub]; norm_num
    have hsq : ((u.1 : ℤ) - v.1) ^ 2 = 4 := by linarith
    have hbound1 : -2 ≤ (u.1 : ℤ) - v.1 := by nlinarith
    have hbound2 : (u.1 : ℤ) - v.1 ≤ 2 := by nlinarith
    interval_cases hgap : (u.1 : ℤ) - v.1 <;> norm_num at hsq <;> omega
  have hbeta : t2Beta m u = 0 := t2Beta_of_not_mem hu_not_odd hu_not_out
  rw [halpha, hbeta, hw]
  norm_num

private lemma farkasLHS_t2_case_i {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v)
    (hu : u ∈ t2Triangle m) (hv : v ∈ t2Triangle m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have huT := mem_t2Triangle_iff.mp hu
  have hvT := mem_t2Triangle_iff.mp hv
  have hncross : ¬ CrossesNorthPlumbLine (8 * m + 4) u v :=
    not_crossesNorthPlumbLine_t2_of_le_col huT.2.1 hvT.2.1
  have hw : plumbWeight (8 * m + 4) u v = 0 := plumbWeight_of_not_crosses hncross
  have hv_not_in : v ∉ t2BlockIn m :=
    Finset.disjoint_right.mp (t2BlockIn_disjoint_t2Triangle m) hv
  have hu_not_out : u ∉ t2BlockOut m := by
    intro huout
    have huout' := mem_t2BlockOut_iff.mp huout
    have hurow := mem_t2BlockRows_iff_mod.mp huout'.1
    have hgb := t2_geometric_b (by omega) huout'.2 hadj
    rcases hgb.1 with h1 | h2 <;> omega
  have hk : IsKnightStep u v := ((whirlingKnightDigraph_adj _ _ _).mp hadj).1
  have hpar := hk.parity_ne
  rcases Nat.mod_two_eq_zero_or_one (u.1.val + u.2.val) with hpu | hpu
  · have hu_not_odd : u ∉ t2TriangleOdd m := by
      intro hmem; have := (mem_t2TriangleOdd_iff_mem.mp hmem).2; omega
    have hv_not_even : v ∉ t2TriangleEven m := by
      intro hmem; have := (mem_t2TriangleEven_iff_mem.mp hmem).2; omega
    rw [t2Alpha_of_not_mem hv_not_even hv_not_in, t2Beta_of_not_mem hu_not_odd hu_not_out, hw]
    norm_num
  · have hu_odd : u ∈ t2TriangleOdd m := mem_t2TriangleOdd_iff_mem.mpr ⟨hu, hpu⟩
    have hv_even : v ∈ t2TriangleEven m := mem_t2TriangleEven_iff_mem.mpr ⟨hv, by omega⟩
    rw [t2Alpha_of_mem_t2TriangleEven hv_even, t2Beta_of_mem_t2TriangleOdd hu_odd, hw]
    norm_num

private lemma farkasLHS_t2_case_ii_le {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v)
    (hu : u ∈ t2TriangleOdd m) (hv : v ∉ t2Triangle m) (hi : u.1.val + 2 ≤ 4 * m + 2) :
    CrossesNorthPlumbLine (8 * m + 4) u v := by
  have hu' := mem_t2TriangleOdd_iff.mp hu
  have hadj_pair := (whirlingKnightDigraph_adj _ _ _).mp hadj
  have hccw_int :=
    (isCCWArc_two_mul_iff_delta_u_int (h := 4 * m + 2)
      (u := castBoard m u) (v := castBoard m v)).mp
      ((isCCWArc_castBoard_iff m u v).mp hadj_pair.2)
  change ((v.2 : ℤ) - u.2) * (2 * (u.1 : ℤ) - (2 * ((4 * m + 2 : ℕ) : ℤ) - 1)) -
    ((v.1 : ℤ) - u.1) * (2 * (u.2 : ℤ) - (2 * ((4 * m + 2 : ℕ) : ℤ) - 1)) > 0 at hccw_int
  have hcol : u.2.val = 4 * m + 2 ∨ u.2.val = 4 * m + 3 ∨ 4 * m + 4 ≤ u.2.val := by omega
  rcases hcol with hbeta0 | hbeta1 | hbeta2
  · exact (t2_geometric_b hi hbeta0 hadj).2
  · rcases hadj_pair.1.delta_cases with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hccw_int; omega
    · rw [crossesNorthPlumbLine_iff]
      refine ⟨3 / 4, by norm_num, by norm_num, ?_, ?_⟩
      · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
        have hu1R : (u.1 : ℝ) ≤ 4 * (m : ℝ) := by
          exact_mod_cast (by omega : u.1.val ≤ 4 * m)
        have hv1R : (v.1 : ℝ) = (u.1 : ℝ) + 1 := by
          exact_mod_cast (by omega : (v.1 : ℤ) = (u.1 : ℤ) + 1)
        linarith
      · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
        have hu2R : (u.2 : ℝ) = 4 * (m : ℝ) + 3 := by exact_mod_cast hbeta1
        have hv2R : (v.2 : ℝ) = 4 * (m : ℝ) + 1 := by
          exact_mod_cast (by omega : (v.2 : ℤ) = 4 * (m : ℤ) + 1)
        linarith
    · rw [h1, h2] at hccw_int; omega
    · rw [crossesNorthPlumbLine_iff]
      refine ⟨3 / 4, by norm_num, by norm_num, ?_, ?_⟩
      · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
        have hu1R : (u.1 : ℝ) ≤ 4 * (m : ℝ) := by
          exact_mod_cast (by omega : u.1.val ≤ 4 * m)
        have hv1R : (v.1 : ℝ) = (u.1 : ℝ) - 1 := by
          exact_mod_cast (by omega : (v.1 : ℤ) = (u.1 : ℤ) - 1)
        linarith
      · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
        have hu2R : (u.2 : ℝ) = 4 * (m : ℝ) + 3 := by exact_mod_cast hbeta1
        have hv2R : (v.2 : ℝ) = 4 * (m : ℝ) + 1 := by
          exact_mod_cast (by omega : (v.2 : ℤ) = 4 * (m : ℤ) + 1)
        linarith
    · rw [h1, h2] at hccw_int; omega
    · rw [h1, h2] at hccw_int
      exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
  · rcases hadj_pair.1.delta_cases with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hccw_int; omega
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · rw [h1, h2] at hccw_int; omega
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · rw [h1, h2] at hccw_int; omega
    · rw [h1, h2] at hccw_int
      exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
    · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv

private lemma farkasLHS_t2_case_ii_eq {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v)
    (hu : u ∈ t2TriangleOdd m) (hv : v ∉ t2Triangle m) (hi : u.1.val + 1 = 4 * m + 2) :
    CrossesNorthPlumbLine (8 * m + 4) u v := by
  have hu' := mem_t2TriangleOdd_iff.mp hu
  have hucol : u.2.val = 4 * m + 2 := by omega
  have hadj_pair := (whirlingKnightDigraph_adj _ _ _).mp hadj
  have hccw_int :=
    (isCCWArc_two_mul_iff_delta_u_int (h := 4 * m + 2)
      (u := castBoard m u) (v := castBoard m v)).mp
      ((isCCWArc_castBoard_iff m u v).mp hadj_pair.2)
  change ((v.2 : ℤ) - u.2) * (2 * (u.1 : ℤ) - (2 * ((4 * m + 2 : ℕ) : ℤ) - 1)) -
    ((v.1 : ℤ) - u.1) * (2 * (u.2 : ℤ) - (2 * ((4 * m + 2 : ℕ) : ℤ) - 1)) > 0 at hccw_int
  rcases hadj_pair.1.delta_cases with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hccw_int; omega
  · rw [crossesNorthPlumbLine_iff]
    refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu1R : (u.1 : ℝ) = 4 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : u.1.val = 4 * m + 1)
      have hv1R : (v.1 : ℝ) = 4 * (m : ℝ) + 2 := by
        exact_mod_cast (by omega : (v.1 : ℤ) = 4 * (m : ℤ) + 2)
      linarith
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu2R : (u.2 : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast hucol
      have hv2R : (v.2 : ℝ) = 4 * (m : ℝ) := by
        exact_mod_cast (by omega : (v.2 : ℤ) = 4 * (m : ℤ))
      linarith
  · rw [h1, h2] at hccw_int; omega
  · rw [crossesNorthPlumbLine_iff]
    refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu1R : (u.1 : ℝ) = 4 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : u.1.val = 4 * m + 1)
      have hv1R : (v.1 : ℝ) = 4 * (m : ℝ) := by
        exact_mod_cast (by omega : (v.1 : ℤ) = 4 * (m : ℤ))
      linarith
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu2R : (u.2 : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast hucol
      have hv2R : (v.2 : ℝ) = 4 * (m : ℝ) := by
        exact_mod_cast (by omega : (v.2 : ℤ) = 4 * (m : ℤ))
      linarith
  · rw [h1, h2] at hccw_int; omega
  · rw [h1, h2] at hccw_int; omega
  · exact absurd (mem_t2Triangle_iff.mpr ⟨by omega, by omega, by omega⟩) hv
  · rw [crossesNorthPlumbLine_iff]
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu1R : (u.1 : ℝ) = 4 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : u.1.val = 4 * m + 1)
      have hv1R : (v.1 : ℝ) = 4 * (m : ℝ) - 1 := by
        exact_mod_cast (by omega : (v.1 : ℤ) = 4 * (m : ℤ) - 1)
      linarith
    · rw [pivotCoord_eight_four, pivotCoord_two_mul]; push_cast
      have hu2R : (u.2 : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast hucol
      have hv2R : (v.2 : ℝ) = 4 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : (v.2 : ℤ) = 4 * (m : ℤ) + 1)
      linarith

private lemma farkasLHS_t2_case_ii {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hadj : (whirlingKnightDigraph (8 * m + 4)).Adj u v)
    (hu : u ∈ t2Triangle m) (hu_not_out : u ∉ t2BlockOut m)
    (hv : v ∉ t2Triangle m) (hv_not_in : v ∉ t2BlockIn m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have hv_not_even : v ∉ t2TriangleEven m :=
    fun hmem ↦ hv (t2TriangleEven_subset_t2Triangle m hmem)
  have halpha : t2Alpha m v = 0 := t2Alpha_of_not_mem hv_not_even hv_not_in
  by_cases hu_odd : u ∈ t2TriangleOdd m
  · have hbeta : t2Beta m u = 1 := t2Beta_of_mem_t2TriangleOdd hu_odd
    have huT := mem_t2Triangle_iff.mp hu
    have hcross : CrossesNorthPlumbLine (8 * m + 4) u v := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt huT.1) with hle | heq
      · exact farkasLHS_t2_case_ii_le hadj hu_odd hv (by omega)
      · exact farkasLHS_t2_case_ii_eq hadj hu_odd hv heq
    have hw : plumbWeight (8 * m + 4) u v = 1 := plumbWeight_of_crosses hcross
    rw [halpha, hbeta, hw]
    norm_num
  · have hbeta : t2Beta m u = 0 := t2Beta_of_not_mem hu_odd hu_not_out
    have hw : 0 ≤ plumbWeight (8 * m + 4) u v := plumbWeight_nonneg _ _ _
    rw [halpha, hbeta]
    linarith

private lemma farkasLHS_t2_case_iii {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hu : u ∉ t2Triangle m) (hu_not_out : u ∉ t2BlockOut m) (hv : v ∈ t2Triangle m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have hu_not_odd : u ∉ t2TriangleOdd m := fun hmem ↦ hu (t2TriangleOdd_subset_t2Triangle m hmem)
  have hv_not_in : v ∉ t2BlockIn m :=
    Finset.disjoint_right.mp (t2BlockIn_disjoint_t2Triangle m) hv
  have halpha : t2Alpha m v ≤ 0 := t2Alpha_nonpos_of_not_mem_t2BlockIn hv_not_in
  have hbeta : t2Beta m u = 0 := t2Beta_of_not_mem hu_not_odd hu_not_out
  have hw : 0 ≤ plumbWeight (8 * m + 4) u v := plumbWeight_nonneg _ _ _
  rw [hbeta]
  linarith

private lemma farkasLHS_t2_case_vi {m : ℕ} {u v : Fin (8 * m + 4) × Fin (8 * m + 4)}
    (hu : u ∉ t2Triangle m) (hu_not_out : u ∉ t2BlockOut m)
    (hv : v ∉ t2Triangle m) (hv_not_in : v ∉ t2BlockIn m) :
    t2Alpha m v + t2Beta m u + (-1) * plumbWeight (8 * m + 4) u v ≤ 0 := by
  have hu_not_odd : u ∉ t2TriangleOdd m := fun hmem ↦ hu (t2TriangleOdd_subset_t2Triangle m hmem)
  have hv_not_even : v ∉ t2TriangleEven m :=
    fun hmem ↦ hv (t2TriangleEven_subset_t2Triangle m hmem)
  have halpha : t2Alpha m v = 0 := t2Alpha_of_not_mem hv_not_even hv_not_in
  have hbeta : t2Beta m u = 0 := t2Beta_of_not_mem hu_not_odd hu_not_out
  have hw : 0 ≤ plumbWeight (8 * m + 4) u v := plumbWeight_nonneg _ _ _
  rw [halpha, hbeta]
  linarith

/-- Verification of `farkasLHS ≤ 0` on every arc of `whirlingKnightDigraph (8 * m + 4)` for the
`n ≡ 4 [MOD 8]` Farkas certificate. -/
theorem farkasLHS_t2_nonpos (m : ℕ)
    (e : (whirlingKnightDigraph (8 * m + 4)).arcSet) :
    farkasLHS (t2Alpha m) (t2Beta m) (-1) (arcPlumbWeight (8 * m + 4)) e ≤ 0 := by
  rw [farkasLHS_apply, arcPlumbWeight_apply]
  rcases e with ⟨⟨u, v⟩, hadj⟩
  dsimp only
  by_cases hu_out : u ∈ t2BlockOut m
  · exact farkasLHS_t2_case_v hadj hu_out
  · by_cases hv_in : v ∈ t2BlockIn m
    · exact farkasLHS_t2_case_iv hadj hv_in
    · by_cases hu_T : u ∈ t2Triangle m
      · by_cases hv_T : v ∈ t2Triangle m
        · exact farkasLHS_t2_case_i hadj hu_T hv_T
        · exact farkasLHS_t2_case_ii hadj hu_T hu_out hv_T hv_in
      · by_cases hv_T : v ∈ t2Triangle m
        · exact farkasLHS_t2_case_iii hu_T hu_out hv_T
        · exact farkasLHS_t2_case_vi hu_T hu_out hv_T hv_in

/-- The triple `(t2Alpha m, t2Beta m, -1)` is a valid Farkas certificate for infeasibility of the
cycle-cover LP at `(8 * m + 4, 4 * m + 2)`. -/
theorem isFarkasCertificate_t2 (m : ℕ) :
    IsFarkasCertificate (arcPlumbWeight (8 * m + 4)) (4 * m + 2 : ℝ)
      (t2Alpha m) (t2Beta m) (-1) := by
  rw [isFarkasCertificate_iff]
  refine ⟨farkasLHS_t2_nonpos m, ?_⟩
  rw [farkasRHS_t2]
  norm_num

end Certificate

/-! ### Main Nonexistence Theorems and Worked Example `n = 4` -/

section MainTheorem

/-- Nonexistence of `(8 * m + 4) × (8 * m + 4)` whirling-knight tours with `4 * m + 2` coils. -/
theorem thm_T2_of_param (m : ℕ) :
    ¬ HasWhirlingTourWithCoils (8 * m + 4) (4 * m + 2) := by
  have hcert :
      IsFarkasCertificate (arcPlumbWeight (8 * m + 4)) ((4 * m + 2 : ℕ) : ℝ)
        (t2Alpha m) (t2Beta m) (-1) := by
    have h := isFarkasCertificate_t2 m
    push_cast
    exact h
  exact not_hasWhirlingTourWithCoils_of_farkasCertificate hcert

/-- Nonexistence of half-coil whirling tours for `n ≡ 4 [MOD 8]`: for every `n ≡ 4 [MOD 8]`
(automatically `4 ≤ n` on `ℕ`), no `n × n` whirling-knight tour with `n / 2` coils exists. -/
theorem thm_T2 {n : ℕ} (hn : n ≡ 4 [MOD 8]) :
    ¬ HasWhirlingTourWithCoils n (n / 2) := by
  have hmod : n % 8 = 4 := hn
  have hn_eq : n = 8 * (n / 8) + 4 := by omega
  have hc_eq : n / 2 = 4 * (n / 8) + 2 := by omega
  have h := thm_T2_of_param (n / 8)
  rw [← hn_eq, ← hc_eq] at h
  exact h

/-- Every natural number `n ≡ 4 [MOD 8]` automatically satisfies `4 ≤ n`. -/
theorem four_le_of_mod_eight_eq_four {n : ℕ} (hn : n ≡ 4 [MOD 8]) : 4 ≤ n := by
  have hmod : n % 8 = 4 := hn
  omega

/-- `TauCeti.ArrowWalk` formulation for `n ≡ 4 [MOD 8]`: no `TauCeti.ArrowWalk` Hamiltonian
cycle with `n / 2` coils exists on `whirlingKnightDigraph n`. -/
theorem not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_four
    {n : ℕ} (hn : n ≡ 4 [MOD 8]) :
    ¬ HasArrowWhirlingTourWithCoils n (n / 2) :=
  not_hasArrowWhirlingTourWithCoils_of_not_hasWhirlingTourWithCoils (thm_T2 hn)

/-- Worked example `n = 4` (`m = 0`): `|t2Triangle 0| = 3`. -/
theorem card_t2Triangle_zero : #(t2Triangle 0) = 3 := by
  have h : t2Triangle 0 = {(0, 2), (0, 3), (1, 2)} := by
    ext ⟨i, j⟩
    rw [mem_t2Triangle_iff]
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  decide

/-- Worked example `n = 4` (`m = 0`): `|t2TriangleOdd 0| = 2`. -/
theorem card_t2TriangleOdd_zero : #(t2TriangleOdd 0) = 2 := by
  have h : t2TriangleOdd 0 = {(0, 3), (1, 2)} := by
    ext ⟨i, j⟩
    rw [mem_t2TriangleOdd_iff]
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  decide

/-- Worked example `n = 4` (`m = 0`): `|t2TriangleEven 0| = 1`. -/
theorem card_t2TriangleEven_zero : #(t2TriangleEven 0) = 1 := by
  have h : t2TriangleEven 0 = {(0, 2)} := by
    ext ⟨i, j⟩
    rw [mem_t2TriangleEven_iff]
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  decide

/-- Worked example `n = 4` (`m = 0`): `|t2BlockRows 0| = 1`. -/
theorem card_t2BlockRows_zero : #(t2BlockRows 0) = 1 :=
  card_t2BlockRows 0

/-- Worked example `n = 4` (`m = 0`): `(0, 2)` lies in the overlap
`t2TriangleEven 0 ∩ t2BlockOut 0`. -/
theorem mem_t2TriangleEven_inter_t2BlockOut_zero :
    ((0 : Fin 4), (2 : Fin 4)) ∈ t2TriangleEven 0 ∩ t2BlockOut 0 := by
  rw [Finset.mem_inter, mem_t2TriangleEven_iff, mem_t2BlockOut_iff, mem_t2BlockRows_iff]
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨⟨0, by decide, rfl⟩, rfl⟩⟩

/-- Worked example `n = 4` (`m = 0`): `t2Alpha 0 (0, 2) = -1`. -/
theorem t2Alpha_zero_zero_two :
    t2Alpha 0 ((0 : Fin 4), (2 : Fin 4)) = -1 :=
  t2Alpha_of_mem_t2TriangleEven (Finset.mem_inter.mp mem_t2TriangleEven_inter_t2BlockOut_zero).1

/-- Worked example `n = 4` (`m = 0`): `t2Beta 0 (0, 2) = 1`. -/
theorem t2Beta_zero_zero_two :
    t2Beta 0 ((0 : Fin 4), (2 : Fin 4)) = 1 :=
  t2Beta_of_mem_t2BlockOut (Finset.mem_inter.mp mem_t2TriangleEven_inter_t2BlockOut_zero).2

/-- Worked example `n = 4` (`m = 0`): `∑ v, t2Alpha 0 v = 0`. -/
theorem sum_t2Alpha_zero :
    ∑ v : Fin 4 × Fin 4, t2Alpha 0 v = 0 := by
  simp only [t2Alpha_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_indicator_eq_card, card_t2TriangleEven_zero, card_t2BlockIn]
  norm_num

/-- Worked example `n = 4` (`m = 0`): `∑ v, t2Beta 0 v = 3`. -/
theorem sum_t2Beta_zero :
    ∑ v : Fin 4 × Fin 4, t2Beta 0 v = 3 := by
  simp only [t2Beta_apply, Finset.sum_add_distrib, sum_indicator_eq_card,
    card_t2TriangleOdd_zero, card_t2BlockOut]
  norm_num

/-- Worked example `n = 4` (`m = 0`): `farkasRHS (t2Alpha 0) (t2Beta 0) (-1) 2 = 1`. -/
theorem farkasRHS_t2_zero :
    farkasRHS (t2Alpha 0) (t2Beta 0) (-1) 2 = 1 := by
  simpa using farkasRHS_t2 0

/-- Worked example `n = 4` (`m = 0`): no `4 × 4` whirling-knight tour with `2` coils exists. -/
theorem thm_T2_four : ¬ HasWhirlingTourWithCoils 4 2 :=
  thm_T2_of_param 0

end MainTheorem

end Papers.arxiv_2605_04603
