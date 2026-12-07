module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscountedMDP
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Markov Decision Process for Rectangular Cluster Growth

Formalizes Section 2.3 (`Final_2.0__October_2025_.tex:564-708`) of Baldassarri and de Jongh
(`arXiv:2603.18903v1`):

1. **Auxiliary state space** `AuxState L`: equivalence classes `(i, j)` of robust rectangular
   clusters with side lengths `i, j ∈ {2, ..., L - 2, L}`.
2. **Auxiliary actions** `AuxAction` and state-dependent available action sets `auxAvail L s`:
   non-corner horizontal/vertical moves `b₁, b₂`, corner horizontal/vertical moves `b₁', b₂'`, and
   the terminal idle action `0` at `(L, L)`.
3. **Transition kernel** `auxTrans L s a s'`: exact rational transition probabilities including
   corner-bar sliding (`1/6` probability when `j < i` for `b₁'` or `i < j` for `b₂'`) and
   border jumps from `L - 2` to `L`, together with nonnegativity and row-sum conservation.
4. **Reward structures & discounted MDPs**: efficiency reward `auxReward1` (`r̂₁`), energy-cost
   reward `auxReward2` (`r̂₂`), bundled `DiscountedMDP` instances `auxMDP1` and `auxMDP2`, and
   coordinate-transpose symmetry `(i, j) ↦ (j, i)`.

## Main declarations

- `Papers.arxiv_2603_18903.auxIndexSet`, `Papers.arxiv_2603_18903.AuxState`,
  `Papers.arxiv_2603_18903.AuxState.i`, `Papers.arxiv_2603_18903.AuxState.j`,
  `Papers.arxiv_2603_18903.AuxState.mk'`,
  `Papers.arxiv_2603_18903.AuxState.swap`.
- `Papers.arxiv_2603_18903.AuxAction`, `Papers.arxiv_2603_18903.AuxAction.swap`.
- `Papers.arxiv_2603_18903.auxAvail`, `Papers.arxiv_2603_18903.auxAvail_nonempty`,
  `Papers.arxiv_2603_18903.mem_auxAvail_zero_iff`,
  `Papers.arxiv_2603_18903.mem_auxAvail_b1_iff`,
  `Papers.arxiv_2603_18903.mem_auxAvail_b2_iff`,
  `Papers.arxiv_2603_18903.mem_auxAvail_b1'_iff`,
  `Papers.arxiv_2603_18903.mem_auxAvail_b2'_iff`.
- `Papers.arxiv_2603_18903.auxTrans`, `Papers.arxiv_2603_18903.auxTrans_nonneg`,
  `Papers.arxiv_2603_18903.sum_auxTrans_eq_one`.
- `Papers.arxiv_2603_18903.auxReward1`, `Papers.arxiv_2603_18903.auxReward2`,
  `Papers.arxiv_2603_18903.auxMDP1`, `Papers.arxiv_2603_18903.auxMDP2`,
  `Papers.arxiv_2603_18903.bellmanOptOp_auxMDP1_swap`,
  `Papers.arxiv_2603_18903.bellmanOptOp_auxMDP2_swap`.

## Source correspondence

Anchored to `Final_2.0__October_2025_.tex` (`arXiv:2603.18903v1`):
- Section 2.1 (`Theorem 2.1`, lines 275–277): `optimality_thm`, `optimality_thm_of_bellmanOptOp_eq`.
- Section 2.3 (lines 569–587, unnumbered display for `Â(i, j)`): `auxIndexSet`, `AuxState`,
  `AuxAction`, `auxAvail`.
- Equations `(2.18)–(2.27)` (lines 591–678):
  `auxTrans`, `auxTrans_nonneg`, `sum_auxTrans_eq_one`.
- Equations `(2.28)–(2.29)` (lines 701–708): `auxReward1`,
  `auxReward2`, `auxMDP1`, `auxMDP2`.

## Formalization Notes

For Section 2.3 there are no discrepancies in the auxiliary MDP definition; policy
characterization notes for Section 2.4 (`Theorem 2.2` and `Theorem 2.3`) are documented in
`README.md`.
-/

public section

namespace Papers.arxiv_2603_18903

open Optimization

/-- **Theorem 2.1 (`Final_2.0__October_2025_.tex:275-277`, Puterman)** — A stationary deterministic
policy `d*` of a finite discounted MDP with `λ ∈ (0, 1)` (in fact `[0, 1)`) is optimal if and only
if its discounted value function `M.valueFunction d*` solves the Bellman optimality equation
`M.bellmanOptOp v = v`. -/
theorem optimality_thm {S : Type*} {A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (M : DiscountedMDP S A) {dStar : S → A}
    (hdStar : M.IsPolicy dStar) :
    M.IsOptimal dStar ↔ M.bellmanOptOp (M.valueFunction dStar) = M.valueFunction dStar :=
  M.isOptimal_iff_bellmanOptOp hdStar

/-- Greedy-action characterization form of Theorem 2.1 (`Final_2.0__October_2025_.tex:275-277`): if
`v` solves the Bellman optimality equation `M.bellmanOptOp v = v`, then an admissible policy `d` is
optimal if and only if `d s ∈ M.optimalActions v s` for every state `s`. -/
theorem optimality_thm_of_bellmanOptOp_eq {S : Type*} {A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (M : DiscountedMDP S A) {v : S → ℝ}
    (hv : M.bellmanOptOp v = v) {d : S → A} (hd : M.IsPolicy d) :
    M.IsOptimal d ↔ ∀ s, d s ∈ M.optimalActions v s :=
  M.isOptimal_iff_of_bellmanOptOp_eq hv hd

/-- The set `{2, ..., L - 2, L}` of admissible rectangular cluster side lengths. -/
def auxIndexSet (L : ℕ) : Finset ℕ :=
  Finset.Icc 2 (L - 2) ∪ {L}

theorem auxIndexSet_def (L : ℕ) :
    auxIndexSet L = Finset.Icc 2 (L - 2) ∪ {L} := by
  unfold auxIndexSet
  rfl

@[simp]
theorem mem_auxIndexSet_iff (L n : ℕ) :
    n ∈ auxIndexSet L ↔ (2 ≤ n ∧ n ≤ L - 2) ∨ n = L := by
  unfold auxIndexSet
  simp [Finset.mem_Icc, or_comm]

theorem two_mem_auxIndexSet {L : ℕ} (hL : 4 ≤ L) : 2 ∈ auxIndexSet L := by
  rw [mem_auxIndexSet_iff]
  left
  omega

theorem sub_two_mem_auxIndexSet {L : ℕ} (hL : 4 ≤ L) : L - 2 ∈ auxIndexSet L := by
  rw [mem_auxIndexSet_iff]
  left
  omega

theorem self_mem_auxIndexSet (L : ℕ) : L ∈ auxIndexSet L := by
  rw [mem_auxIndexSet_iff]
  right
  rfl

theorem add_one_mem_auxIndexSet {L n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ L - 3) :
    n + 1 ∈ auxIndexSet L := by
  rw [mem_auxIndexSet_iff]
  left
  omega

theorem sub_one_mem_auxIndexSet {L n : ℕ} (hn3 : 3 ≤ n) (hn : n ≤ L - 2) :
    n - 1 ∈ auxIndexSet L := by
  rw [mem_auxIndexSet_iff]
  left
  omega

/-- State space `Ŝ = {(i, j) | i, j ∈ {2, ..., L - 2, L}}` of the auxiliary MDP. -/
abbrev AuxState (L : ℕ) : Type :=
  { p : ℕ × ℕ // p.1 ∈ auxIndexSet L ∧ p.2 ∈ auxIndexSet L }

/-- Finite type instance for the auxiliary MDP state space `AuxState L`. -/
scoped instance instFintypeAuxState (L : ℕ) : Fintype (AuxState L) :=
  Fintype.subtype (auxIndexSet L ×ˢ auxIndexSet L) fun p ↦ by simp [Finset.mem_product]

namespace AuxState

/-- First (horizontal) side length `i` of an auxiliary state `(i, j)`. -/
def i {L : ℕ} (s : AuxState L) : ℕ :=
  s.1.1

/-- Second (vertical) side length `j` of an auxiliary state `(i, j)`. -/
def j {L : ℕ} (s : AuxState L) : ℕ :=
  s.1.2

theorem i_mem {L : ℕ} (s : AuxState L) : s.i ∈ auxIndexSet L :=
  s.2.1

theorem j_mem {L : ℕ} (s : AuxState L) : s.j ∈ auxIndexSet L :=
  s.2.2

theorem two_le_i {L : ℕ} (hL : 4 ≤ L) (s : AuxState L) : 2 ≤ s.i := by
  rcases (mem_auxIndexSet_iff L s.i).mp s.i_mem with ⟨h, _⟩ | h <;> omega

theorem two_le_j {L : ℕ} (hL : 4 ≤ L) (s : AuxState L) : 2 ≤ s.j := by
  rcases (mem_auxIndexSet_iff L s.j).mp s.j_mem with ⟨h, _⟩ | h <;> omega

theorem i_le_L {L : ℕ} (s : AuxState L) : s.i ≤ L := by
  rcases (mem_auxIndexSet_iff L s.i).mp s.i_mem with ⟨_, h⟩ | h <;> omega

theorem j_le_L {L : ℕ} (s : AuxState L) : s.j ≤ L := by
  rcases (mem_auxIndexSet_iff L s.j).mp s.j_mem with ⟨_, h⟩ | h <;> omega

theorem i_eq_L_or_le_sub_two {L : ℕ} (s : AuxState L) : s.i = L ∨ s.i ≤ L - 2 := by
  rcases (mem_auxIndexSet_iff L s.i).mp s.i_mem with ⟨_, h⟩ | h
  · exact Or.inr h
  · exact Or.inl h

theorem j_eq_L_or_le_sub_two {L : ℕ} (s : AuxState L) : s.j = L ∨ s.j ≤ L - 2 := by
  rcases (mem_auxIndexSet_iff L s.j).mp s.j_mem with ⟨_, h⟩ | h
  · exact Or.inr h
  · exact Or.inl h

/-- Construct an auxiliary state from coordinates `(i, j)` in `auxIndexSet L`. -/
def mk' {L : ℕ} (i j : ℕ) (hi : i ∈ auxIndexSet L) (hj : j ∈ auxIndexSet L) : AuxState L :=
  ⟨(i, j), hi, hj⟩

@[simp]
theorem i_mk' {L : ℕ} (i j : ℕ) (hi : i ∈ auxIndexSet L) (hj : j ∈ auxIndexSet L) :
    (mk' i j hi hj).i = i := by
  unfold AuxState.i mk'
  rfl

@[simp]
theorem j_mk' {L : ℕ} (i j : ℕ) (hi : i ∈ auxIndexSet L) (hj : j ∈ auxIndexSet L) :
    (mk' i j hi hj).j = j := by
  unfold AuxState.j mk'
  rfl

@[ext]
theorem ext {L : ℕ} {s t : AuxState L} (hi : s.i = t.i) (hj : s.j = t.j) : s = t := by
  apply Subtype.ext
  exact Prod.ext hi hj

/-- Coordinate-transpose involution `(i, j) ↦ (j, i)` on `AuxState L`. -/
def swap {L : ℕ} (s : AuxState L) : AuxState L :=
  ⟨(s.j, s.i), s.2.2, s.2.1⟩

@[simp]
theorem i_swap {L : ℕ} (s : AuxState L) : s.swap.i = s.j := by
  unfold AuxState.i AuxState.swap
  rfl

@[simp]
theorem j_swap {L : ℕ} (s : AuxState L) : s.swap.j = s.i := by
  unfold AuxState.j AuxState.swap
  rfl

@[simp]
theorem swap_swap {L : ℕ} (s : AuxState L) : s.swap.swap = s := by
  ext <;> simp

end AuxState

/-- Actions in the auxiliary MDP: idle action `0`, non-corner horizontal/vertical edge swaps
`b₁, b₂`, and corner horizontal/vertical swaps `b₁', b₂'`. -/
inductive AuxAction
  | zero
  | b1
  | b2
  | b1'
  | b2'
  deriving DecidableEq, Repr

namespace AuxAction

/-- Universal finite set of auxiliary actions. -/
def all : Finset AuxAction :=
  {zero, b1, b2, b1', b2'}

/-- Finite type instance for `AuxAction`. -/
scoped instance instFintypeAuxAction : Fintype AuxAction where
  elems := all
  complete a := by
    cases a <;> simp [all]

/-- Coordinate-transpose involution on actions exchanging horizontal and vertical moves. -/
def swap : AuxAction → AuxAction
  | zero => zero
  | b1 => b2
  | b2 => b1
  | b1' => b2'
  | b2' => b1'

@[simp] theorem swap_zero : swap zero = zero := by unfold swap; rfl
@[simp] theorem swap_b1 : swap b1 = b2 := by unfold swap; rfl
@[simp] theorem swap_b2 : swap b2 = b1 := by unfold swap; rfl
@[simp] theorem swap_b1' : swap b1' = b2' := by unfold swap; rfl
@[simp] theorem swap_b2' : swap b2' = b1' := by unfold swap; rfl

@[simp]
theorem swap_swap (a : AuxAction) : a.swap.swap = a := by
  cases a <;> simp

theorem swap_injective : Function.Injective swap :=
  Function.Involutive.injective swap_swap

end AuxAction

open scoped AuxAction

/-- State-dependent available action set `Â(i, j)` in Section 2.3
(`Final_2.0__October_2025_.tex:575-585`). -/
def auxAvail (L : ℕ) (s : AuxState L) : Finset AuxAction :=
  if s.i = L ∧ s.j = L then {AuxAction.zero}
  else if s.i = L then {AuxAction.b1}
  else if s.j = L then {AuxAction.b2}
  else if s.i = 2 ∧ s.j = 2 then {AuxAction.b1', AuxAction.b2'}
  else if s.i = 2 then {AuxAction.b1', AuxAction.b2, AuxAction.b2'}
  else if s.j = 2 then {AuxAction.b1, AuxAction.b1', AuxAction.b2'}
  else {AuxAction.b1, AuxAction.b1', AuxAction.b2, AuxAction.b2'}

theorem auxAvail_def (L : ℕ) (s : AuxState L) :
    auxAvail L s =
      if s.i = L ∧ s.j = L then {AuxAction.zero}
      else if s.i = L then {AuxAction.b1}
      else if s.j = L then {AuxAction.b2}
      else if s.i = 2 ∧ s.j = 2 then {AuxAction.b1', AuxAction.b2'}
      else if s.i = 2 then {AuxAction.b1', AuxAction.b2, AuxAction.b2'}
      else if s.j = 2 then {AuxAction.b1, AuxAction.b1', AuxAction.b2'}
      else {AuxAction.b1, AuxAction.b1', AuxAction.b2, AuxAction.b2'} := by
  unfold auxAvail
  rfl

theorem auxAvail_nonempty (L : ℕ) (s : AuxState L) : (auxAvail L s).Nonempty := by
  unfold auxAvail
  split_ifs <;> simp

theorem mem_auxAvail_zero_iff (L : ℕ) (s : AuxState L) :
    AuxAction.zero ∈ auxAvail L s ↔ s.i = L ∧ s.j = L := by
  unfold auxAvail
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp [h1]

theorem mem_auxAvail_b1_iff {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) :
    AuxAction.b1 ∈ auxAvail L s ↔ 3 ≤ s.i ∧ s.j ≤ L - 2 := by
  have hi2 := s.two_le_i (by omega)
  have hj2 := s.two_le_j (by omega)
  have hiCase := s.i_eq_L_or_le_sub_two
  have hjCase := s.j_eq_L_or_le_sub_two
  unfold auxAvail
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp <;> omega

theorem mem_auxAvail_b2_iff {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) :
    AuxAction.b2 ∈ auxAvail L s ↔ s.i ≤ L - 2 ∧ 3 ≤ s.j := by
  have hi2 := s.two_le_i (by omega)
  have hj2 := s.two_le_j (by omega)
  have hiCase := s.i_eq_L_or_le_sub_two
  have hjCase := s.j_eq_L_or_le_sub_two
  unfold auxAvail
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp <;> omega

theorem mem_auxAvail_b1'_iff {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) :
    AuxAction.b1' ∈ auxAvail L s ↔ s.i ≤ L - 2 ∧ s.j ≤ L - 2 := by
  have hiCase := s.i_eq_L_or_le_sub_two
  have hjCase := s.j_eq_L_or_le_sub_two
  unfold auxAvail
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp <;> omega

theorem mem_auxAvail_b2'_iff {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) :
    AuxAction.b2' ∈ auxAvail L s ↔ s.i ≤ L - 2 ∧ s.j ≤ L - 2 := by
  have hiCase := s.i_eq_L_or_le_sub_two
  have hjCase := s.j_eq_L_or_le_sub_two
  unfold auxAvail
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp <;> omega

theorem swap_mem_auxAvail_swap_iff {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) (a : AuxAction) :
    a.swap ∈ auxAvail L s.swap ↔ a ∈ auxAvail L s := by
  cases a <;>
    simp [mem_auxAvail_zero_iff, mem_auxAvail_b1_iff hL, mem_auxAvail_b2_iff hL,
      mem_auxAvail_b1'_iff hL, mem_auxAvail_b2'_iff hL, and_comm]

/-- Transition probability kernel `P̂(s' | s, a)` of the auxiliary MDP (equations `(2.18)–(2.27)`).
-/
noncomputable def auxTrans (L : ℕ) (s : AuxState L) (a : AuxAction) (s' : AuxState L) : ℝ :=
  match a with
  | .zero => if s' = s then 1 else 0
  | .b1 =>
    if s.j = L - 2 then
      if s' = s then 1 / 7 else if s'.i = s.i ∧ s'.j = L then 6 / 7 else 0
    else
      if s' = s then 2 / 7 else if s'.i = s.i ∧ s'.j = s.j + 1 then 5 / 7 else 0
  | .b2 =>
    if s.i = L - 2 then
      if s' = s then 1 / 7 else if s'.i = L ∧ s'.j = s.j then 6 / 7 else 0
    else
      if s' = s then 2 / 7 else if s'.i = s.i + 1 ∧ s'.j = s.j then 5 / 7 else 0
  | .b1' =>
    if s.j = L - 2 then
      if s' = s then 1 / 3 else if s'.i = s.i ∧ s'.j = L then 2 / 3 else 0
    else if s.i ≤ s.j then
      if s' = s then 1 / 2 else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 2 else 0
    else
      if s' = s then 1 / 2
      else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 3
      else if s'.i = s.i - 1 ∧ s'.j = s.j + 1 then 1 / 6
      else 0
  | .b2' =>
    if s.i = L - 2 then
      if s' = s then 1 / 3 else if s'.i = L ∧ s'.j = s.j then 2 / 3 else 0
    else if s.j ≤ s.i then
      if s' = s then 1 / 2 else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 2 else 0
    else
      if s' = s then 1 / 2
      else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 3
      else if s'.i = s.i + 1 ∧ s'.j = s.j - 1 then 1 / 6
      else 0

@[simp]
theorem auxTrans_zero_apply (L : ℕ) (s s' : AuxState L) :
    auxTrans L s .zero s' = if s' = s then 1 else 0 := by
  unfold auxTrans
  rfl

@[simp]
theorem auxTrans_b1_apply (L : ℕ) (s s' : AuxState L) :
    auxTrans L s .b1 s' =
      if s.j = L - 2 then
        if s' = s then 1 / 7 else if s'.i = s.i ∧ s'.j = L then 6 / 7 else 0
      else
        if s' = s then 2 / 7 else if s'.i = s.i ∧ s'.j = s.j + 1 then 5 / 7 else 0 := by
  unfold auxTrans
  rfl

@[simp]
theorem auxTrans_b2_apply (L : ℕ) (s s' : AuxState L) :
    auxTrans L s .b2 s' =
      if s.i = L - 2 then
        if s' = s then 1 / 7 else if s'.i = L ∧ s'.j = s.j then 6 / 7 else 0
      else
        if s' = s then 2 / 7 else if s'.i = s.i + 1 ∧ s'.j = s.j then 5 / 7 else 0 := by
  unfold auxTrans
  rfl

@[simp]
theorem auxTrans_b1'_apply (L : ℕ) (s s' : AuxState L) :
    auxTrans L s .b1' s' =
      if s.j = L - 2 then
        if s' = s then 1 / 3 else if s'.i = s.i ∧ s'.j = L then 2 / 3 else 0
      else if s.i ≤ s.j then
        if s' = s then 1 / 2 else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 2 else 0
      else
        if s' = s then 1 / 2
        else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 3
        else if s'.i = s.i - 1 ∧ s'.j = s.j + 1 then 1 / 6
        else 0 := by
  unfold auxTrans
  rfl

@[simp]
theorem auxTrans_b2'_apply (L : ℕ) (s s' : AuxState L) :
    auxTrans L s .b2' s' =
      if s.i = L - 2 then
        if s' = s then 1 / 3 else if s'.i = L ∧ s'.j = s.j then 2 / 3 else 0
      else if s.j ≤ s.i then
        if s' = s then 1 / 2 else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 2 else 0
      else
        if s' = s then 1 / 2
        else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 3
        else if s'.i = s.i + 1 ∧ s'.j = s.j - 1 then 1 / 6
        else 0 := by
  unfold auxTrans
  rfl

theorem auxTrans_nonneg (L : ℕ) (s : AuxState L) (a : AuxAction) (s' : AuxState L) :
    0 ≤ auxTrans L s a s' := by
  unfold auxTrans
  cases a <;> dsimp only <;> split_ifs <;> norm_num

private theorem sum_ite_eq_unique {α : Type*} [Fintype α] [DecidableEq α] (x0 : α) (c : ℝ) :
    ∑ x : α, (if x = x0 then c else 0) = c := by
  simp

private theorem sum_two_points {L : ℕ} (s t : AuxState L) (hst : t ≠ s) (c₁ c₂ : ℝ) :
    ∑ s' : AuxState L, (if s' = s then c₁ else if s' = t then c₂ else 0) = c₁ + c₂ := by
  have hsplit : ∀ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else 0) =
      (if s' = s then c₁ else 0) + (if s' = t then c₂ else 0) := by
    intro s'
    split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ite_eq_unique]

private theorem sum_three_points {L : ℕ} (s t u : AuxState L)
    (hst : t ≠ s) (hsu : u ≠ s) (htu : u ≠ t) (c₁ c₂ c₃ : ℝ) :
    ∑ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else if s' = u then c₃ else 0) =
      c₁ + c₂ + c₃ := by
  have hsplit : ∀ s' : AuxState L,
      (if s' = s then c₁ else if s' = t then c₂ else if s' = u then c₃ else 0) =
      (if s' = s then c₁ else 0) + (if s' = t then c₂ else 0) + (if s' = u then c₃ else 0) := by
    intro s'
    split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ite_eq_unique]

/-- Row-sum conservation: for every available action `a ∈ Â(s)`, the transition probabilities
sum to `1`. -/
theorem sum_auxTrans_eq_one {L : ℕ} (hL : 5 ≤ L) (s : AuxState L) {a : AuxAction}
    (ha : a ∈ auxAvail L s) :
    ∑ s' : AuxState L, auxTrans L s a s' = 1 := by
  have hi2 := s.two_le_i (by omega)
  have hj2 := s.two_le_j (by omega)
  cases a
  · unfold auxTrans
    simp
  · obtain ⟨hi3, hjL2⟩ := (mem_auxAvail_b1_iff hL s).mp ha
    unfold auxTrans
    dsimp only
    split_ifs with hj
    · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
      have hst : t ≠ s := by
        intro h
        have : t.j = s.j := congrArg AuxState.j h
        simp [t] at this
        omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 7 : ℝ) else if s'.i = s.i ∧ s'.j = L then 6 / 7 else 0) =
          (if s' = s then 1 / 7 else if s' = t then 6 / 7 else 0) := by
        intro s'
        have heq : (s'.i = s.i ∧ s'.j = L) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hjL3 : s.j ≤ L - 3 := by omega
      let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 hjL3)
      have hst : t ≠ s := by
        intro h
        have : t.j = s.j := congrArg AuxState.j h
        simp [t] at this
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (2 / 7 : ℝ) else if s'.i = s.i ∧ s'.j = s.j + 1 then 5 / 7 else 0) =
          (if s' = s then 2 / 7 else if s' = t then 5 / 7 else 0) := by
        intro s'
        have heq : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
  · obtain ⟨hiL2, hj3⟩ := (mem_auxAvail_b2_iff hL s).mp ha
    unfold auxTrans
    dsimp only
    split_ifs with hi
    · let t := AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem
      have hst : t ≠ s := by
        intro h
        have : t.i = s.i := congrArg AuxState.i h
        simp [t] at this
        omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 7 : ℝ) else if s'.i = L ∧ s'.j = s.j then 6 / 7 else 0) =
          (if s' = s then 1 / 7 else if s' = t then 6 / 7 else 0) := by
        intro s'
        have heq : (s'.i = L ∧ s'.j = s.j) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hiL3 : s.i ≤ L - 3 := by omega
      let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 hiL3) s.j_mem
      have hst : t ≠ s := by
        intro h
        have : t.i = s.i := congrArg AuxState.i h
        simp [t] at this
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (2 / 7 : ℝ) else if s'.i = s.i + 1 ∧ s'.j = s.j then 5 / 7 else 0) =
          (if s' = s then 2 / 7 else if s' = t then 5 / 7 else 0) := by
        intro s'
        have heq : (s'.i = s.i + 1 ∧ s'.j = s.j) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
  · obtain ⟨hiL2, hjL2⟩ := (mem_auxAvail_b1'_iff hL s).mp ha
    unfold auxTrans
    dsimp only
    split_ifs with hj hij
    · let t := AuxState.mk' s.i L s.i_mem (self_mem_auxIndexSet L)
      have hst : t ≠ s := by
        intro h
        have : t.j = s.j := congrArg AuxState.j h
        simp [t] at this
        omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 3 : ℝ) else if s'.i = s.i ∧ s'.j = L then 2 / 3 else 0) =
          (if s' = s then 1 / 3 else if s' = t then 2 / 3 else 0) := by
        intro s'
        have heq : (s'.i = s.i ∧ s'.j = L) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hjL3 : s.j ≤ L - 3 := by omega
      let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 hjL3)
      have hst : t ≠ s := by
        intro h
        have : t.j = s.j := congrArg AuxState.j h
        simp [t] at this
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 2 : ℝ) else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 2 else 0) =
          (if s' = s then 1 / 2 else if s' = t then 1 / 2 else 0) := by
        intro s'
        have heq : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hjL3 : s.j ≤ L - 3 := by omega
      have hi3 : 3 ≤ s.i := by omega
      let t := AuxState.mk' s.i (s.j + 1) s.i_mem (add_one_mem_auxIndexSet hj2 hjL3)
      let u := AuxState.mk' (s.i - 1) (s.j + 1)
        (sub_one_mem_auxIndexSet hi3 hiL2) (add_one_mem_auxIndexSet hj2 hjL3)
      have hst : t ≠ s := by
        intro h; have : t.j = s.j := congrArg AuxState.j h; simp [t] at this
      have hsu : u ≠ s := by
        intro h; have : u.j = s.j := congrArg AuxState.j h; simp [u] at this
      have htu : u ≠ t := by
        intro h; have : u.i = t.i := congrArg AuxState.i h; simp [u, t] at this; omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 2 : ℝ)
           else if s'.i = s.i ∧ s'.j = s.j + 1 then 1 / 3
           else if s'.i = s.i - 1 ∧ s'.j = s.j + 1 then 1 / 6
           else 0) =
          (if s' = s then 1 / 2 else if s' = t then 1 / 3 else if s' = u then 1 / 6 else 0) := by
        intro s'
        have heq1 : (s'.i = s.i ∧ s'.j = s.j + 1) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        have heq2 : (s'.i = s.i - 1 ∧ s'.j = s.j + 1) ↔ s' = u := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [u, h1, h2]
          · intro h; subst h; simp [u]
        simp_rw [heq1, heq2]
      simp_rw [hcongr]
      rw [sum_three_points s t u hst hsu htu]
      norm_num
  · obtain ⟨hiL2, hjL2⟩ := (mem_auxAvail_b2'_iff hL s).mp ha
    unfold auxTrans
    dsimp only
    split_ifs with hi hji
    · let t := AuxState.mk' L s.j (self_mem_auxIndexSet L) s.j_mem
      have hst : t ≠ s := by
        intro h
        have : t.i = s.i := congrArg AuxState.i h
        simp [t] at this
        omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 3 : ℝ) else if s'.i = L ∧ s'.j = s.j then 2 / 3 else 0) =
          (if s' = s then 1 / 3 else if s' = t then 2 / 3 else 0) := by
        intro s'
        have heq : (s'.i = L ∧ s'.j = s.j) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hiL3 : s.i ≤ L - 3 := by omega
      let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 hiL3) s.j_mem
      have hst : t ≠ s := by
        intro h
        have : t.i = s.i := congrArg AuxState.i h
        simp [t] at this
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 2 : ℝ) else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 2 else 0) =
          (if s' = s then 1 / 2 else if s' = t then 1 / 2 else 0) := by
        intro s'
        have heq : (s'.i = s.i + 1 ∧ s'.j = s.j) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        simp_rw [heq]
      simp_rw [hcongr]
      rw [sum_two_points s t hst]
      norm_num
    · have hiL3 : s.i ≤ L - 3 := by omega
      have hj3 : 3 ≤ s.j := by omega
      let t := AuxState.mk' (s.i + 1) s.j (add_one_mem_auxIndexSet hi2 hiL3) s.j_mem
      let u := AuxState.mk' (s.i + 1) (s.j - 1)
        (add_one_mem_auxIndexSet hi2 hiL3) (sub_one_mem_auxIndexSet hj3 hjL2)
      have hst : t ≠ s := by
        intro h; have : t.i = s.i := congrArg AuxState.i h; simp [t] at this
      have hsu : u ≠ s := by
        intro h; have : u.i = s.i := congrArg AuxState.i h; simp [u] at this
      have htu : u ≠ t := by
        intro h; have : u.j = t.j := congrArg AuxState.j h; simp [u, t] at this; omega
      have hcongr : ∀ s' : AuxState L,
          (if s' = s then (1 / 2 : ℝ)
           else if s'.i = s.i + 1 ∧ s'.j = s.j then 1 / 3
           else if s'.i = s.i + 1 ∧ s'.j = s.j - 1 then 1 / 6
           else 0) =
          (if s' = s then 1 / 2 else if s' = t then 1 / 3 else if s' = u then 1 / 6 else 0) := by
        intro s'
        have heq1 : (s'.i = s.i + 1 ∧ s'.j = s.j) ↔ s' = t := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [t, h1, h2]
          · intro h; subst h; simp [t]
        have heq2 : (s'.i = s.i + 1 ∧ s'.j = s.j - 1) ↔ s' = u := by
          constructor
          · intro ⟨h1, h2⟩; ext <;> simp [u, h1, h2]
          · intro h; subst h; simp [u]
        simp_rw [heq1, heq2]
      simp_rw [hcongr]
      rw [sum_three_points s t u hst hsu htu]
      norm_num

/-- Diagonal transpose symmetry of the auxiliary transition kernel. -/
theorem auxTrans_swap (L : ℕ) (s : AuxState L) (a : AuxAction) (s' : AuxState L) :
    auxTrans L s.swap a.swap s'.swap = auxTrans L s a s' := by
  have heq : (s'.swap = s.swap) ↔ (s' = s) :=
    ⟨fun h ↦ by simpa using congrArg AuxState.swap h, fun h ↦ congrArg AuxState.swap h⟩
  unfold auxTrans
  cases a <;> simp [heq, and_comm]

/-- First reward function `r̂₁((i, j), a) = 1_{(i, j) = (L, L)}` (equation `(2.28)`). -/
def auxReward1 (L : ℕ) (s : AuxState L) (_a : AuxAction) : ℝ :=
  if s.i = L ∧ s.j = L then 1 else 0

theorem auxReward1_def (L : ℕ) :
    auxReward1 L = fun s _ ↦ if s.i = L ∧ s.j = L then 1 else 0 := by
  unfold auxReward1
  rfl

@[simp]
theorem auxReward1_apply (L : ℕ) (s : AuxState L) (a : AuxAction) :
    auxReward1 L s a = if s.i = L ∧ s.j = L then 1 else 0 := by
  unfold auxReward1
  rfl

theorem auxReward1_swap (L : ℕ) (s : AuxState L) (a : AuxAction) :
    auxReward1 L s.swap a.swap = auxReward1 L s a := by
  simp [and_comm]

/-- Second (energy-cost) reward function `r̂₂((i, j), a) = -[H(η^{a'}) - H(η)]` (equation `(2.29)`):
detaching a non-corner edge particle (`b₁, b₂`) costs `3U`, detaching a corner particle
(`b₁', b₂'`) costs `2U`, and idling (`0`) costs `0`. -/
def auxReward2 (U : ℝ) : AuxAction → ℝ
  | .zero => 0
  | .b1 => -3 * U
  | .b2 => -3 * U
  | .b1' => -2 * U
  | .b2' => -2 * U

@[simp] theorem auxReward2_zero (U : ℝ) : auxReward2 U .zero = 0 := by unfold auxReward2; rfl
@[simp] theorem auxReward2_b1 (U : ℝ) : auxReward2 U .b1 = -3 * U := by unfold auxReward2; rfl
@[simp] theorem auxReward2_b2 (U : ℝ) : auxReward2 U .b2 = -3 * U := by unfold auxReward2; rfl
@[simp] theorem auxReward2_b1' (U : ℝ) : auxReward2 U .b1' = -2 * U := by unfold auxReward2; rfl
@[simp] theorem auxReward2_b2' (U : ℝ) : auxReward2 U .b2' = -2 * U := by unfold auxReward2; rfl

@[simp]
theorem auxReward2_swap (U : ℝ) (a : AuxAction) :
    auxReward2 U a.swap = auxReward2 U a := by
  cases a <;> simp

/-- The auxiliary MDP `(Ŝ, Â, P̂, r̂₁, λ)` with hitting-time reward `r̂₁`. -/
noncomputable def auxMDP1 (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    DiscountedMDP (AuxState L) AuxAction where
  avail := auxAvail L
  avail_nonempty := auxAvail_nonempty L
  trans := auxTrans L
  trans_nonneg := auxTrans_nonneg L
  trans_sum_one _ _ ha := sum_auxTrans_eq_one hL _ ha
  reward := auxReward1 L
  discount := lam
  discount_nonneg := hlam0
  discount_lt_one := hlam1

@[simp] theorem auxMDP1_avail (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (auxMDP1 L lam hL hlam0 hlam1).avail = auxAvail L := by unfold auxMDP1; rfl

@[simp] theorem auxMDP1_trans (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (auxMDP1 L lam hL hlam0 hlam1).trans = auxTrans L := by unfold auxMDP1; rfl

@[simp] theorem auxMDP1_reward (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (auxMDP1 L lam hL hlam0 hlam1).reward = auxReward1 L := by unfold auxMDP1; rfl

@[simp] theorem auxMDP1_discount (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    (auxMDP1 L lam hL hlam0 hlam1).discount = lam := by unfold auxMDP1; rfl

/-- The auxiliary MDP `(Ŝ, Â, P̂, r̂₂, λ)` with energy-cost reward `r̂₂`. -/
noncomputable def auxMDP2 (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    DiscountedMDP (AuxState L) AuxAction where
  avail := auxAvail L
  avail_nonempty := auxAvail_nonempty L
  trans := auxTrans L
  trans_nonneg := auxTrans_nonneg L
  trans_sum_one _ _ ha := sum_auxTrans_eq_one hL _ ha
  reward _ a := auxReward2 U a
  discount := lam
  discount_nonneg := hlam0
  discount_lt_one := hlam1

@[simp] theorem auxMDP2_avail (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    (auxMDP2 L U lam hL hlam0 hlam1).avail = auxAvail L := by unfold auxMDP2; rfl

@[simp] theorem auxMDP2_trans (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    (auxMDP2 L U lam hL hlam0 hlam1).trans = auxTrans L := by unfold auxMDP2; rfl

@[simp] theorem auxMDP2_reward (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    (auxMDP2 L U lam hL hlam0 hlam1).reward = fun _ a ↦ auxReward2 U a := by
  unfold auxMDP2; rfl

@[simp] theorem auxMDP2_discount (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    (auxMDP2 L U lam hL hlam0 hlam1).discount = lam := by unfold auxMDP2; rfl

/-- Coordinate-transpose symmetry of the Bellman optimality operator for `auxMDP1`. -/
theorem bellmanOptOp_auxMDP1_swap (L : ℕ) (lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) (hv : ∀ s, v s.swap = v s) (s : AuxState L) :
    (auxMDP1 L lam hL hlam0 hlam1).bellmanOptOp v s.swap =
      (auxMDP1 L lam hL hlam0 hlam1).bellmanOptOp v s := by
  have hq : ∀ a : AuxAction,
      (auxMDP1 L lam hL hlam0 hlam1).qValue v s.swap a.swap =
        (auxMDP1 L lam hL hlam0 hlam1).qValue v s a := by
    intro a
    simp only [DiscountedMDP.qValue_apply, auxMDP1, auxReward1_swap]
    congr 2
    refine (Fintype.sum_bijective AuxState.swap
      (Function.Involutive.bijective AuxState.swap_swap) _ _ fun s' ↦ ?_).symm
    rw [auxTrans_swap, hv]
  apply le_antisymm
  · rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a ha
    have ha' : a.swap ∈ auxAvail L s := by
      apply (swap_mem_auxAvail_swap_iff hL s a.swap).mp
      simpa [auxMDP1] using ha
    have hqa : (auxMDP1 L lam hL hlam0 hlam1).qValue v s.swap a =
        (auxMDP1 L lam hL hlam0 hlam1).qValue v s a.swap := by
      simpa using hq a.swap
    rw [hqa]
    exact (auxMDP1 L lam hL hlam0 hlam1).qValue_le_bellmanOptOp v ha'
  · rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a ha
    have ha' : a.swap ∈ auxAvail L s.swap := (swap_mem_auxAvail_swap_iff hL s a).mpr ha
    rw [← hq a]
    exact (auxMDP1 L lam hL hlam0 hlam1).qValue_le_bellmanOptOp v ha'

/-- Coordinate-transpose symmetry of the Bellman optimality operator for `auxMDP2`. -/
theorem bellmanOptOp_auxMDP2_swap (L : ℕ) (U lam : ℝ) (hL : 5 ≤ L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (v : AuxState L → ℝ) (hv : ∀ s, v s.swap = v s) (s : AuxState L) :
    (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v s.swap =
      (auxMDP2 L U lam hL hlam0 hlam1).bellmanOptOp v s := by
  have hq : ∀ a : AuxAction,
      (auxMDP2 L U lam hL hlam0 hlam1).qValue v s.swap a.swap =
        (auxMDP2 L U lam hL hlam0 hlam1).qValue v s a := by
    intro a
    simp only [DiscountedMDP.qValue_apply, auxMDP2, auxReward2_swap]
    congr 2
    refine (Fintype.sum_bijective AuxState.swap
      (Function.Involutive.bijective AuxState.swap_swap) _ _ fun s' ↦ ?_).symm
    rw [auxTrans_swap, hv]
  apply le_antisymm
  · rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a ha
    have ha' : a.swap ∈ auxAvail L s := by
      apply (swap_mem_auxAvail_swap_iff hL s a.swap).mp
      simpa [auxMDP2] using ha
    have hqa : (auxMDP2 L U lam hL hlam0 hlam1).qValue v s.swap a =
        (auxMDP2 L U lam hL hlam0 hlam1).qValue v s a.swap := by
      simpa using hq a.swap
    rw [hqa]
    exact (auxMDP2 L U lam hL hlam0 hlam1).qValue_le_bellmanOptOp v ha'
  · rw [DiscountedMDP.bellmanOptOp_apply, Finset.sup'_le_iff]
    intro a ha
    have ha' : a.swap ∈ auxAvail L s.swap := (swap_mem_auxAvail_swap_iff hL s a).mpr ha
    rw [← hq a]
    exact (auxMDP2 L U lam hL hlam0 hlam1).qValue_le_bellmanOptOp v ha'

end Papers.arxiv_2603_18903
