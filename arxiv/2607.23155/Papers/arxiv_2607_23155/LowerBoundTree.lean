module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.GeneralBounds

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Underlying Tree and Planar Rotation for the Lower Bound Family `G_r` (Section 3)

This module constructs the vertex set `LowerBoundVert r`, the underlying caterpillar tree
`lowerBoundTree r`, and its explicit planar rotation `lbRotPerm r hr` used to instantiate
the `r`-unit Halin graph `G_r` (`main.tex:184-336`, Figure `fig:G1_G2`).
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-- Vertex set of the `r`-unit Halin graph `G_r`: triangle `{x, y, z}` together with `r` copies
of the 6-vertex unit `U_i = {a_{i1}, …, a_{i6}}` (indexed by `k : Fin 6`, where `k = 0..5`
corresponds to `a_{i1}..a_{i6}`). -/
inductive LowerBoundVert (r : ℕ) where
  | x
  | y
  | z
  | unit (i : Fin r) (k : Fin 6)
  deriving DecidableEq

/-- Explicit equivalence `LowerBoundVert r ≃ Fin 3 ⊕ (Fin r × Fin 6)`. -/
def lowerBoundVertEquiv (r : ℕ) : LowerBoundVert r ≃ Fin 3 ⊕ (Fin r × Fin 6) where
  toFun
    | .x => Sum.inl 0
    | .y => Sum.inl 1
    | .z => Sum.inl 2
    | .unit i k => Sum.inr (i, k)
  invFun
    | Sum.inl 0 => .x
    | Sum.inl 1 => .y
    | Sum.inl 2 => .z
    | Sum.inr (i, k) => .unit i k
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with a | ⟨i, k⟩
    · fin_cases a <;> rfl
    · rfl

/-- `Fintype` instance for `LowerBoundVert r`. -/
instance instFintypeLowerBoundVert (r : ℕ) : Fintype (LowerBoundVert r) :=
  Fintype.ofEquiv _ (lowerBoundVertEquiv r).symm

/-- `Nonempty` instance for `LowerBoundVert r`. -/
instance instNonemptyLowerBoundVert (r : ℕ) : Nonempty (LowerBoundVert r) := ⟨.z⟩

/-- `G_r` has exactly `6r + 3` vertices (`main.tex:345`). -/
theorem card_lowerBoundVert (r : ℕ) : Fintype.card (LowerBoundVert r) = 6 * r + 3 := by
  rw [Fintype.card_congr (lowerBoundVertEquiv r), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Canonical numeral case split on `Fin 6`. -/
theorem fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

/-- Left spine neighbor of `a_{i2}` in `T_r`: `z` for `i = 0`, and `a_{i-1,3}` for `i > 0`. -/
def leftSpine {r : ℕ} (i : Fin r) : LowerBoundVert r :=
  if _ : i.val = 0 then .z else .unit ⟨i.val - 1, by omega⟩ 2

/-- Parent of each vertex in the rooted tree `T_r` rooted at `z`. -/
def lowerBoundParent (r : ℕ) : LowerBoundVert r → LowerBoundVert r
  | .x => .z
  | .y => .z
  | .z => .z
  | .unit i k =>
      if k = 0 then .unit i 1
      else if k = 1 then leftSpine i
      else if k = 2 then .unit i 1
      else .unit i 2

private def lowerBoundDepth (r : ℕ) : LowerBoundVert r → ℕ
  | .z => 0
  | .x => 1
  | .y => 1
  | .unit i k =>
      if k = 0 then 2 * i.val + 2
      else if k = 1 then 2 * i.val + 1
      else if k = 2 then 2 * i.val + 2
      else 2 * i.val + 3

/-- `LowerBoundVert.x ≠ .z`. -/
theorem lb_x_ne_z {r : ℕ} : (LowerBoundVert.x : LowerBoundVert r) ≠ .z := by rintro ⟨⟩

/-- `LowerBoundVert.y ≠ .z`. -/
theorem lb_y_ne_z {r : ℕ} : (LowerBoundVert.y : LowerBoundVert r) ≠ .z := by rintro ⟨⟩

/-- `LowerBoundVert.unit i k ≠ .z`. -/
theorem lb_unit_ne_z {r : ℕ} (i : Fin r) (k : Fin 6) : LowerBoundVert.unit i k ≠ .z := by
  rintro ⟨⟩

private lemma lowerBoundDepth_parent_lt {r : ℕ} {v : LowerBoundVert r} (hv : v ≠ .z) :
    lowerBoundDepth r (lowerBoundParent r v) < lowerBoundDepth r v := by
  cases v with
  | x => simp [lowerBoundParent, lowerBoundDepth]
  | y => simp [lowerBoundParent, lowerBoundDepth]
  | z => exact absurd rfl hv
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [lowerBoundParent, lowerBoundDepth]
    · simp only [lowerBoundParent, lowerBoundDepth, leftSpine, Fin.reduceEq, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceDIte, Fin.reduceEq, ↓reduceIte]; omega
    · simp [lowerBoundParent, lowerBoundDepth]
    · simp [lowerBoundParent, lowerBoundDepth]
    · simp [lowerBoundParent, lowerBoundDepth]
    · simp [lowerBoundParent, lowerBoundDepth]

/-- Underlying tree `T_r` of the `r`-unit Halin graph `G_r`. -/
def lowerBoundTree (r : ℕ) : SimpleGraph (LowerBoundVert r) where
  Adj u v := (u ≠ .z ∧ lowerBoundParent r u = v) ∨ (v ≠ .z ∧ lowerBoundParent r v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hv, heq⟩ | ⟨hv, heq⟩
    · have hlt := lowerBoundDepth_parent_lt hv
      rw [heq] at hlt; exact lt_irrefl _ hlt
    · have hlt := lowerBoundDepth_parent_lt hv
      rw [heq] at hlt; exact lt_irrefl _ hlt⟩

/-- Adjacency characterization for `lowerBoundTree r`. -/
theorem lowerBoundTree_adj_iff {r : ℕ} (u v : LowerBoundVert r) :
    (lowerBoundTree r).Adj u v ↔
      (u ≠ .z ∧ lowerBoundParent r u = v) ∨ (v ≠ .z ∧ lowerBoundParent r v = u) := by rfl

/-- Decidability of adjacency in `lowerBoundTree r`. -/
instance instDecidableRelLowerBoundTree (r : ℕ) : DecidableRel (lowerBoundTree r).Adj :=
  fun u v ↦ decidable_of_iff' _ (lowerBoundTree_adj_iff u v)

/-- `lowerBoundTree r` is a tree for every `r : ℕ`. -/
theorem lowerBoundTree_isTree (r : ℕ) : (lowerBoundTree r).IsTree := by
  have hreach_z : ∀ v : LowerBoundVert r, (lowerBoundTree r).Reachable v .z := by
    intro v
    suffices ∀ d : ℕ, ∀ w : LowerBoundVert r, lowerBoundDepth r w ≤ d →
        (lowerBoundTree r).Reachable w .z from this (lowerBoundDepth r v) v le_rfl
    intro d
    induction d with
    | zero =>
      intro w hw
      by_cases hz : w = .z
      · subst hz; exact SimpleGraph.Reachable.rfl
      · have := lowerBoundDepth_parent_lt hz; omega
    | succ d ih =>
      intro w hw
      by_cases hz : w = .z
      · subst hz; exact SimpleGraph.Reachable.rfl
      · have hlt := lowerBoundDepth_parent_lt hz
        have hadj : (lowerBoundTree r).Adj w (lowerBoundParent r w) := Or.inl ⟨hz, rfl⟩
        exact hadj.reachable.trans (ih _ (by omega))
  have hconn : (lowerBoundTree r).Connected := ⟨fun u v ↦ (hreach_z u).trans (hreach_z v).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let nonRoot : Finset (LowerBoundVert r) := Finset.univ.erase .z
  have hnr_card : nonRoot.card + 1 = Fintype.card (LowerBoundVert r) := by
    have hzmem : (LowerBoundVert.z : LowerBoundVert r) ∈ Finset.univ := Finset.mem_univ _
    simpa [nonRoot] using Finset.card_erase_add_one hzmem
  have hedges : (lowerBoundTree r).edgeFinset =
      nonRoot.image (fun v ↦ s(v, lowerBoundParent r v)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, lowerBoundTree_adj_iff,
        Finset.mem_image, nonRoot, Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
      constructor
      · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
        · exact ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨hw, rfl⟩
        · exact Or.inr ⟨hw, rfl⟩
  have hinj : Set.InjOn (fun v ↦ s(v, lowerBoundParent r v))
      (nonRoot : Set (LowerBoundVert r)) := by
    intro u hu v hv heq
    have hu' : u ≠ .z := (Finset.mem_erase.mp hu).1
    have hv' : v ≠ .z := (Finset.mem_erase.mp hv).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · have hlt1 := lowerBoundDepth_parent_lt hu'
      have hlt2 := lowerBoundDepth_parent_lt hv'
      rw [h2] at hlt1; rw [← h1] at hlt2; omega
  have hecard : (lowerBoundTree r).edgeFinset.card = nonRoot.card := by
    rw [hedges, Finset.card_image_of_injOn hinj]
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hecard,
    Nat.card_eq_fintype_card, hnr_card]

/-- `leftSpine i ≠ unit i 0`. -/
theorem leftSpine_ne_unit_zero {r : ℕ} (i : Fin r) :
    leftSpine i ≠ LowerBoundVert.unit i 0 := by
  dsimp only [leftSpine]
  split_ifs
  · intro heq; cases heq
  · intro heq; exact absurd (LowerBoundVert.unit.inj heq).2 (by decide)

/-- `leftSpine i ≠ unit i 2`. -/
theorem leftSpine_ne_unit_two {r : ℕ} (i : Fin r) :
    leftSpine i ≠ LowerBoundVert.unit i 2 := by
  dsimp only [leftSpine]
  split_ifs
  · intro heq; cases heq
  · intro heq
    have := congrArg Fin.val (LowerBoundVert.unit.inj heq).1
    dsimp only at this; omega

/-- Adjacency `a_{i2} -- leftSpine i` in `T_r`. -/
theorem adj_leftSpine {r : ℕ} (i : Fin r) :
    (lowerBoundTree r).Adj (.unit i 1) (leftSpine i) :=
  Or.inl ⟨lb_unit_ne_z i 1, by simp [lowerBoundParent]⟩

/-- Adjacency `z -- a_{12}` in `T_r`. -/
theorem adj_z_unit0 {r : ℕ} (hr : 1 ≤ r) :
    (lowerBoundTree r).Adj .z (.unit ⟨0, hr⟩ 1) :=
  Or.inr ⟨lb_unit_ne_z _ 1, by simp [lowerBoundParent, leftSpine]⟩

/-- Adjacency `a_{i3} -- a_{i+1,2}` in `T_r`. -/
theorem adj_unit2_succ {r : ℕ} {i : Fin r} (hi : i.val + 1 < r) :
    (lowerBoundTree r).Adj (.unit i 2) (.unit ⟨i.val + 1, hi⟩ 1) :=
  Or.inr ⟨lb_unit_ne_z _ 1, by simp [lowerBoundParent, leftSpine]⟩

/-- Exact neighbors of `z` in `T_r`. -/
theorem lowerBoundTree_neighbors_z {r : ℕ} (hr : 1 ≤ r) {v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj .z v) :
    v = .x ∨ v = .y ∨ v = .unit ⟨0, hr⟩ 1 := by
  rcases h with ⟨hz, _⟩ | ⟨hv, hp⟩
  · exact absurd rfl hz
  · cases v with
    | x => exact Or.inl rfl
    | y => exact Or.inr (Or.inl rfl)
    | z => exact absurd rfl hv
    | unit i k =>
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lowerBoundParent, leftSpine, Fin.reduceEq, ↓reduceIte] at hp
      · cases hp
      · by_cases hi0 : i.val = 0
        · right; right; congr 1; exact Fin.ext hi0
        · simp [hi0] at hp
      · cases hp
      · cases hp
      · cases hp
      · cases hp

/-- Exact neighbors of `a_{i2}` in `T_r`. -/
theorem lowerBoundTree_neighbors_unit1 {r : ℕ} (i : Fin r) {v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj (.unit i 1) v) :
    v = leftSpine i ∨ v = .unit i 0 ∨ v = .unit i 2 := by
  rcases h with ⟨_, hp⟩ | ⟨hv, hp⟩
  · simp only [lowerBoundParent, Fin.reduceEq, ↓reduceIte] at hp; exact Or.inl hp.symm
  · cases v with
    | x => simp [lowerBoundParent] at hp
    | y => simp [lowerBoundParent] at hp
    | z => exact absurd rfl hv
    | unit j k =>
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lowerBoundParent, leftSpine, Fin.reduceEq, ↓reduceIte] at hp
      · have hj := (LowerBoundVert.unit.inj hp).1
        subst hj; exact Or.inr (Or.inl rfl)
      · by_cases hj0 : j.val = 0 <;> simp [hj0] at hp
      · have hj := (LowerBoundVert.unit.inj hp).1
        subst hj; exact Or.inr (Or.inr rfl)
      · exact absurd (LowerBoundVert.unit.inj hp).2 (by decide)
      · exact absurd (LowerBoundVert.unit.inj hp).2 (by decide)
      · exact absurd (LowerBoundVert.unit.inj hp).2 (by decide)

/-- Exact neighbors of `a_{i3}` in `T_r`. -/
theorem lowerBoundTree_neighbors_unit2 {r : ℕ} (i : Fin r) {v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj (.unit i 2) v) :
    v = .unit i 1 ∨ v = .unit i 3 ∨ v = .unit i 4 ∨ v = .unit i 5 ∨
      ∃ hi : i.val + 1 < r, v = .unit ⟨i.val + 1, hi⟩ 1 := by
  rcases h with ⟨_, hp⟩ | ⟨hv, hp⟩
  · simp only [lowerBoundParent, Fin.reduceEq, ↓reduceIte] at hp; exact Or.inl hp.symm
  · cases v with
    | x => simp [lowerBoundParent] at hp
    | y => simp [lowerBoundParent] at hp
    | z => exact absurd rfl hv
    | unit j k =>
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lowerBoundParent, leftSpine, Fin.reduceEq, ↓reduceIte] at hp
      · exact absurd (LowerBoundVert.unit.inj hp).2 (by decide)
      · by_cases hj0 : j.val = 0
        · simp [hj0] at hp
        · simp only [hj0, ↓reduceDIte] at hp
          have heq := congrArg Fin.val (LowerBoundVert.unit.inj hp).1
          dsimp only at heq
          have hi : i.val + 1 < r := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hi, by congr 1; exact Fin.ext (by dsimp only; omega)⟩)))
      · exact absurd (LowerBoundVert.unit.inj hp).2 (by decide)
      · have hj := (LowerBoundVert.unit.inj hp).1
        subst hj; exact Or.inr (Or.inl rfl)
      · have hj := (LowerBoundVert.unit.inj hp).1
        subst hj; exact Or.inr (Or.inr (Or.inl rfl))
      · have hj := (LowerBoundVert.unit.inj hp).1
        subst hj; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Unique tree neighbor of any leaf in `T_r`. -/
theorem lowerBoundTree_leaf_unique {r : ℕ} {u v : LowerBoundVert r}
    (hleaf : u = .x ∨ u = .y ∨ ∃ i : Fin r, u = .unit i 0 ∨ u = .unit i 3 ∨
      u = .unit i 4 ∨ u = .unit i 5)
    (hadj : (lowerBoundTree r).Adj u v) : v = lowerBoundParent r u := by
  rcases hadj with ⟨_, rfl⟩ | ⟨hv, hp⟩
  · rfl
  · exfalso
    have hpar_int : ∀ w : LowerBoundVert r, w ≠ .z →
        lowerBoundParent r w = .z ∨ ∃ j : Fin r,
          lowerBoundParent r w = .unit j 1 ∨ lowerBoundParent r w = .unit j 2 := by
      intro w hw
      cases w with
      | x => exact Or.inl rfl
      | y => exact Or.inl rfl
      | z => exact absurd rfl hw
      | unit j k =>
        rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [lowerBoundParent, leftSpine, Fin.reduceEq, ↓reduceIte]
        · exact Or.inr ⟨j, Or.inl rfl⟩
        · split_ifs
          · exact Or.inl rfl
          · exact Or.inr ⟨_, Or.inr rfl⟩
        · exact Or.inr ⟨j, Or.inl rfl⟩
        · exact Or.inr ⟨j, Or.inr rfl⟩
        · exact Or.inr ⟨j, Or.inr rfl⟩
        · exact Or.inr ⟨j, Or.inr rfl⟩
    have hu_int := hpar_int v hv
    rw [hp] at hu_int
    rcases hu_int with hu | ⟨j, hu | hu⟩ <;>
      rcases hleaf with rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩
    all_goals cases hu

/-- Cyclic successor of neighbor `v` around `u` in the planar rotation of `T_r` (`r ≥ 1`). -/
def lbRotNext (r : ℕ) (hr : 1 ≤ r) (u v : LowerBoundVert r) : LowerBoundVert r :=
  match u with
  | .z =>
      if v = .x then .y
      else if v = .y then .unit ⟨0, hr⟩ 1
      else if v = .unit ⟨0, hr⟩ 1 then .x
      else v
  | .unit i k =>
      if k = 1 then
        if v = leftSpine i then .unit i 0
        else if v = .unit i 0 then .unit i 2
        else if v = .unit i 2 then leftSpine i
        else v
      else if k = 2 then
        if hi : i.val + 1 < r then
          if v = .unit i 1 then .unit i 3
          else if v = .unit i 3 then .unit i 4
          else if v = .unit i 4 then .unit i 5
          else if v = .unit i 5 then .unit ⟨i.val + 1, hi⟩ 1
          else if v = .unit ⟨i.val + 1, hi⟩ 1 then .unit i 1
          else v
        else
          if v = .unit i 1 then .unit i 3
          else if v = .unit i 3 then .unit i 4
          else if v = .unit i 4 then .unit i 5
          else if v = .unit i 5 then .unit i 1
          else v
      else v
  | _ => v

/-- Cyclic predecessor of neighbor `v` around `u` (exact inverse of `lbRotNext`). -/
private def lbRotPrev (r : ℕ) (hr : 1 ≤ r) (u v : LowerBoundVert r) : LowerBoundVert r :=
  match u with
  | .z =>
      if v = .y then .x
      else if v = .unit ⟨0, hr⟩ 1 then .y
      else if v = .x then .unit ⟨0, hr⟩ 1
      else v
  | .unit i k =>
      if k = 1 then
        if v = .unit i 0 then leftSpine i
        else if v = .unit i 2 then .unit i 0
        else if v = leftSpine i then .unit i 2
        else v
      else if k = 2 then
        if hi : i.val + 1 < r then
          if v = .unit i 3 then .unit i 1
          else if v = .unit i 4 then .unit i 3
          else if v = .unit i 5 then .unit i 4
          else if v = .unit ⟨i.val + 1, hi⟩ 1 then .unit i 5
          else if v = .unit i 1 then .unit ⟨i.val + 1, hi⟩ 1
          else v
        else
          if v = .unit i 3 then .unit i 1
          else if v = .unit i 4 then .unit i 3
          else if v = .unit i 5 then .unit i 4
          else if v = .unit i 1 then .unit i 5
          else v
      else v
  | _ => v

/-- `lbRotNext` preserves tree adjacency. -/
theorem lbRotNext_adj {r : ℕ} (hr : 1 ≤ r) {u v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj u v) :
    (lowerBoundTree r).Adj u (lbRotNext r hr u v) := by
  cases u with
  | x => exact h
  | y => exact h
  | z =>
    rcases lowerBoundTree_neighbors_z hr h with rfl | rfl | rfl
    · simp only [lbRotNext, ↓reduceIte]; exact Or.inr ⟨lb_y_ne_z, rfl⟩
    · simp only [lbRotNext, reduceCtorEq, ↓reduceIte]; exact adj_z_unit0 hr
    · simp only [lbRotNext, reduceCtorEq, ↓reduceIte]; exact Or.inr ⟨lb_x_ne_z, rfl⟩
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · have hne0 := leftSpine_ne_unit_zero i
      have hne2 := leftSpine_ne_unit_two i
      rcases lowerBoundTree_neighbors_unit1 i h with rfl | rfl | rfl
      · simp only [lbRotNext, ↓reduceIte]; exact Or.inr ⟨lb_unit_ne_z i 0, rfl⟩
      · simp only [lbRotNext, hne0.symm, ↓reduceIte]
        exact Or.inr ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
      · simp only [lbRotNext, hne2.symm, ↓reduceIte, LowerBoundVert.unit.injEq, Fin.reduceEq,
          and_false]
        exact adj_leftSpine i
    · by_cases hi : i.val + 1 < r
      · rcases lowerBoundTree_neighbors_unit2 i h with rfl | rfl | rfl | rfl | ⟨hi', rfl⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact adj_unit2_succ hi
        · have hne_idx : (⟨i.val + 1, hi⟩ : Fin r) ≠ i := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            hne_idx, false_and, ↓reduceIte, and_self]
          exact Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
      · rcases lowerBoundTree_neighbors_unit2 i h with rfl | rfl | rfl | rfl | ⟨hi', _⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩
        · simp only [lbRotNext, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
        · exact absurd hi' hi
    · exact h
    · exact h
    · exact h

private lemma lbRotPrev_adj {r : ℕ} (hr : 1 ≤ r) {u v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj u v) :
    (lowerBoundTree r).Adj u (lbRotPrev r hr u v) := by
  cases u with
  | x => exact h
  | y => exact h
  | z =>
    rcases lowerBoundTree_neighbors_z hr h with rfl | rfl | rfl
    · simp only [lbRotPrev, reduceCtorEq, ↓reduceIte]; exact adj_z_unit0 hr
    · simp only [lbRotPrev, ↓reduceIte]; exact Or.inr ⟨lb_x_ne_z, rfl⟩
    · simp only [lbRotPrev, reduceCtorEq, ↓reduceIte]; exact Or.inr ⟨lb_y_ne_z, rfl⟩
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · have hne0 := leftSpine_ne_unit_zero i
      have hne2 := leftSpine_ne_unit_two i
      rcases lowerBoundTree_neighbors_unit1 i h with rfl | rfl | rfl
      · simp only [lbRotPrev, hne0, hne2, ↓reduceIte]
        exact Or.inr ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
      · simp only [lbRotPrev, ↓reduceIte]; exact adj_leftSpine i
      · simp only [lbRotPrev, LowerBoundVert.unit.injEq, true_and, Fin.reduceEq, ↓reduceIte]
        exact Or.inr ⟨lb_unit_ne_z i 0, rfl⟩
    · by_cases hi : i.val + 1 < r
      · rcases lowerBoundTree_neighbors_unit2 i h with rfl | rfl | rfl | rfl | ⟨hi', rfl⟩
        · have hne_idx : i ≠ (⟨i.val + 1, hi⟩ : Fin r) := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            hne_idx, false_and, true_and, ↓reduceIte]
          exact adj_unit2_succ hi
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, ↓reduceIte]
          exact Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩
        · have hne_idx : (⟨i.val + 1, hi⟩ : Fin r) ≠ i := by
            intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            hne_idx, false_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩
      · rcases lowerBoundTree_neighbors_unit2 i h with rfl | rfl | rfl | rfl | ⟨hi', _⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, ↓reduceIte]
          exact Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩
        · simp only [lbRotPrev, Fin.reduceEq, hi, ↓reduceDIte, LowerBoundVert.unit.injEq,
            true_and, ↓reduceIte]
          exact Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩
        · exact absurd hi' hi
    · exact h
    · exact h
    · exact h

private lemma lbRotPrev_lbRotNext {r : ℕ} (hr : 1 ≤ r) (u v : LowerBoundVert r) :
    lbRotPrev r hr u (lbRotNext r hr u v) = v := by
  cases u with
  | x => rfl
  | y => rfl
  | z =>
    dsimp only [lbRotNext]
    split_ifs with h1 h2 h3
    · subst h1; simp [lbRotPrev]
    · subst h2; simp [lbRotPrev]
    · subst h3; simp [lbRotPrev]
    · simp [lbRotPrev, h1, h2, h3]
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · have hne0 := leftSpine_ne_unit_zero i
      have hne2 := leftSpine_ne_unit_two i
      simp only [lbRotNext, ↓reduceIte]
      split_ifs with h1 h2 h3
      · subst h1; simp [lbRotPrev]
      · subst h2; simp [lbRotPrev]
      · subst h3; simp [lbRotPrev, hne0, hne2]
      · simp [lbRotPrev, h1, h2, h3]
    · simp only [lbRotNext, Fin.reduceEq, ↓reduceIte]
      split_ifs with hi h1 h2 h3 h4 h5 h1' h2' h3' h4'
      · subst h1; simp [lbRotPrev, hi]
      · subst h2; simp [lbRotPrev, hi]
      · subst h3; simp [lbRotPrev, hi]
      · subst h4
        have hne : (⟨i.val + 1, hi⟩ : Fin r) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp [lbRotPrev, hi, hne]
      · subst h5
        have hne : i ≠ (⟨i.val + 1, hi⟩ : Fin r) := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp [lbRotPrev, hi, hne]
      · simp [lbRotPrev, hi, h1, h2, h3, h4, h5]
      · subst h1'; simp [lbRotPrev, hi]
      · subst h2'; simp [lbRotPrev, hi]
      · subst h3'; simp [lbRotPrev, hi]
      · subst h4'; simp [lbRotPrev, hi]
      · simp [lbRotPrev, hi, h1', h2', h3', h4']
    · rfl
    · rfl
    · rfl

private lemma lbRotNext_lbRotPrev {r : ℕ} (hr : 1 ≤ r) (u v : LowerBoundVert r) :
    lbRotNext r hr u (lbRotPrev r hr u v) = v := by
  cases u with
  | x => rfl
  | y => rfl
  | z =>
    dsimp only [lbRotPrev]
    split_ifs with h1 h2 h3
    · subst h1; simp [lbRotNext]
    · subst h2; simp [lbRotNext]
    · subst h3; simp [lbRotNext]
    · simp [lbRotNext, h1, h2, h3]
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · have hne0 := leftSpine_ne_unit_zero i
      have hne2 := leftSpine_ne_unit_two i
      simp only [lbRotPrev, ↓reduceIte]
      split_ifs with h1 h2 h3
      · subst h1; simp [lbRotNext]
      · subst h2; simp [lbRotNext, hne0.symm]
      · subst h3; simp [lbRotNext, hne2.symm]
      · simp [lbRotNext, h1, h2, h3]
    · simp only [lbRotPrev, Fin.reduceEq, ↓reduceIte]
      split_ifs with hi h1 h2 h3 h4 h5 h1' h2' h3' h4'
      · subst h1; simp [lbRotNext, hi]
      · subst h2; simp [lbRotNext, hi]
      · subst h3; simp [lbRotNext, hi]
      · subst h4; simp [lbRotNext, hi]
      · subst h5
        have hne : (⟨i.val + 1, hi⟩ : Fin r) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp [lbRotNext, hi, hne]
      · simp [lbRotNext, hi, h1, h2, h3, h4, h5]
      · subst h1'; simp [lbRotNext, hi]
      · subst h2'; simp [lbRotNext, hi]
      · subst h3'; simp [lbRotNext, hi]
      · subst h4'; simp [lbRotNext, hi]
      · simp [lbRotNext, hi, h1', h2', h3', h4']
    · rfl
    · rfl
    · rfl

/-- Rotation permutation on darts of `lowerBoundTree r`. -/
def lbRotPerm (r : ℕ) (hr : 1 ≤ r) : Equiv.Perm (lowerBoundTree r).Dart where
  toFun d := ⟨(d.fst, lbRotNext r hr d.fst d.snd), lbRotNext_adj hr d.adj⟩
  invFun d := ⟨(d.fst, lbRotPrev r hr d.fst d.snd), lbRotPrev_adj hr d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (lbRotPrev_lbRotNext hr d.fst d.snd))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (lbRotNext_lbRotPrev hr d.fst d.snd))

/-- `lbRotPerm` preserves the source vertex of each dart. -/
theorem lbRotPerm_fst {r : ℕ} (hr : 1 ≤ r) (d : (lowerBoundTree r).Dart) :
    (lbRotPerm r hr d).fst = d.fst := by rfl

/-- Evaluation of one step of the face permutation `dartRev * lbRotPerm`. -/
theorem lbFacePerm_apply {r : ℕ} (hr : 1 ≤ r) (d : (lowerBoundTree r).Dart) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) d =
      ⟨(lbRotNext r hr d.fst d.snd, d.fst), (lbRotNext_adj hr d.adj).symm⟩ := by rfl

/-- Darts with the same source vertex lie in the same cycle of `lbRotPerm`. -/
theorem lbRotPerm_sameCycle_of_fst_eq {r : ℕ} (hr : 1 ≤ r)
    (d₁ d₂ : (lowerBoundTree r).Dart) (hfst : d₁.fst = d₂.fst) :
    (lbRotPerm r hr).SameCycle d₁ d₂ := by
  have hstep : ∀ d : (lowerBoundTree r).Dart, (lbRotPerm r hr).SameCycle d (lbRotPerm r hr d) :=
    fun d ↦ ⟨1, by simp⟩
  have hreach : ∀ {u : LowerBoundVert r} (v₀ : LowerBoundVert r)
      (hv₀ : (lowerBoundTree r).Adj u v₀),
      (∀ d : (lowerBoundTree r).Dart, d.fst = u →
        (lbRotPerm r hr).SameCycle ⟨(u, v₀), hv₀⟩ d) →
      d₁.fst = u → (lbRotPerm r hr).SameCycle d₁ d₂ :=
    fun v₀ hv₀ hall h1 ↦ (hall d₁ h1).symm.trans (hall d₂ (hfst.symm.trans h1))
  cases hu : d₁.fst with
  | x =>
    have h1 := lowerBoundTree_leaf_unique (Or.inl rfl) (hu ▸ d₁.adj)
    have h2 := lowerBoundTree_leaf_unique (Or.inl rfl) ((hfst.symm.trans hu) ▸ d₂.adj)
    rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]
  | y =>
    have h1 := lowerBoundTree_leaf_unique (Or.inr (Or.inl rfl)) (hu ▸ d₁.adj)
    have h2 := lowerBoundTree_leaf_unique (Or.inr (Or.inl rfl)) ((hfst.symm.trans hu) ▸ d₂.adj)
    rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]
  | z =>
    refine hreach .x (Or.inr ⟨lb_x_ne_z, rfl⟩) (fun d hd ↦ ?_) hu
    rcases d with ⟨⟨u, v⟩, hadj⟩; dsimp only at hd; subst hd
    let d0 : (lowerBoundTree r).Dart := ⟨(.z, .x), Or.inr ⟨lb_x_ne_z, rfl⟩⟩
    have h01 : lbRotPerm r hr d0 = ⟨(.z, .y), Or.inr ⟨lb_y_ne_z, rfl⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp [lbRotPerm, lbRotNext, d0]))
    have h12 : lbRotPerm r hr (lbRotPerm r hr d0) = ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩ := by
      rw [h01]; exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp [lbRotPerm, lbRotNext]))
    rcases lowerBoundTree_neighbors_z hr hadj with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact h01 ▸ hstep d0
    · exact h12 ▸ (hstep d0).trans (hstep _)
  | unit i k =>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) (hu ▸ d₁.adj)
      have h2 := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
        ((hfst.symm.trans hu) ▸ d₂.adj)
      rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]
    · refine hreach (leftSpine i) (adj_leftSpine i) (fun d hd ↦ ?_) hu
      rcases d with ⟨⟨u, v⟩, hadj⟩; dsimp only at hd; subst hd
      have hne0 := leftSpine_ne_unit_zero i
      let d0 : (lowerBoundTree r).Dart := ⟨(.unit i 1, leftSpine i), adj_leftSpine i⟩
      have h01 : lbRotPerm r hr d0 = ⟨(.unit i 1, .unit i 0), Or.inr ⟨lb_unit_ne_z i 0, rfl⟩⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp [lbRotPerm, lbRotNext, d0]))
      have h12 : lbRotPerm r hr (lbRotPerm r hr d0) =
          ⟨(.unit i 1, .unit i 2), Or.inr ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩ := by
        rw [h01]; exact SimpleGraph.Dart.ext _ _
          (Prod.ext rfl (by simp [lbRotPerm, lbRotNext, hne0.symm]))
      rcases lowerBoundTree_neighbors_unit1 i hadj with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact h01 ▸ hstep d0
      · exact h12 ▸ (hstep d0).trans (hstep _)
    · refine hreach (.unit i 1) (Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩)
        (fun d hd ↦ ?_) hu
      rcases d with ⟨⟨u, v⟩, hadj⟩; dsimp only at hd; subst hd
      let d0 : (lowerBoundTree r).Dart :=
        ⟨(.unit i 2, .unit i 1), Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩
      have h01 : lbRotPerm r hr d0 =
          ⟨(.unit i 2, .unit i 3), Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by
          by_cases hi : i.val + 1 < r <;> simp [lbRotPerm, lbRotNext, d0, hi]))
      have h12 : lbRotPerm r hr (lbRotPerm r hr d0) =
          ⟨(.unit i 2, .unit i 4), Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ := by
        rw [h01]; exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by
          by_cases hi : i.val + 1 < r <;> simp [lbRotPerm, lbRotNext, hi]))
      have h23 : lbRotPerm r hr (lbRotPerm r hr (lbRotPerm r hr d0)) =
          ⟨(.unit i 2, .unit i 5), Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ := by
        rw [h12]; exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by
          by_cases hi : i.val + 1 < r <;> simp [lbRotPerm, lbRotNext, hi]))
      rcases lowerBoundTree_neighbors_unit2 i hadj with rfl | rfl | rfl | rfl | ⟨hi, rfl⟩
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact h01 ▸ hstep d0
      · exact h12 ▸ (hstep d0).trans (hstep _)
      · exact h23 ▸ ((hstep d0).trans (hstep _)).trans (hstep _)
      · have h34 : lbRotPerm r hr (lbRotPerm r hr (lbRotPerm r hr (lbRotPerm r hr d0))) =
            ⟨(.unit i 2, .unit ⟨i.val + 1, hi⟩ 1), adj_unit2_succ hi⟩ := by
          rw [h23]; exact SimpleGraph.Dart.ext _ _
            (Prod.ext rfl (by simp [lbRotPerm, lbRotNext, hi]))
        exact h34 ▸ (((hstep d0).trans (hstep _)).trans (hstep _)).trans (hstep _)
    · have h1 := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)) (hu ▸ d₁.adj)
      have h2 := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
        ((hfst.symm.trans hu) ▸ d₂.adj)
      rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]
    · have h1 := lowerBoundTree_leaf_unique
        (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)) (hu ▸ d₁.adj)
      have h2 := lowerBoundTree_leaf_unique
        (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)) ((hfst.symm.trans hu) ▸ d₂.adj)
      rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]
    · have h1 := lowerBoundTree_leaf_unique
        (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)) (hu ▸ d₁.adj)
      have h2 := lowerBoundTree_leaf_unique
        (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)) ((hfst.symm.trans hu) ▸ d₂.adj)
      rw [SimpleGraph.Dart.ext _ _ (Prod.ext hfst (h1.trans h2.symm))]

/-- The face permutation `dartRev * lbRotPerm` of `T_r` consists of a single cycle. -/
theorem lbFacePerm_sameCycle {r : ℕ} (hr : 1 ≤ r)
    (d₁ d₂ : (lowerBoundTree r).Dart) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr).SameCycle d₁ d₂ := by
  let fp := dartRev (lowerBoundTree r) * lbRotPerm r hr
  have hstep : ∀ d : (lowerBoundTree r).Dart, fp.SameCycle d (fp d) := fun d ↦ ⟨1, by simp⟩
  let d0 : (lowerBoundTree r).Dart := ⟨(.x, .z), Or.inl ⟨lb_x_ne_z, rfl⟩⟩
  have hzx : fp d0 = ⟨(.z, .x), Or.inr ⟨lb_x_ne_z, rfl⟩⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, d0]) rfl)
  have hyz : fp ⟨(.z, .x), Or.inr ⟨lb_x_ne_z, rfl⟩⟩ = ⟨(.y, .z), Or.inl ⟨lb_y_ne_z, rfl⟩⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
  have hzy : fp ⟨(.y, .z), Or.inl ⟨lb_y_ne_z, rfl⟩⟩ = ⟨(.z, .y), Or.inr ⟨lb_y_ne_z, rfl⟩⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
  have ha02_z : fp ⟨(.z, .y), Or.inr ⟨lb_y_ne_z, rfl⟩⟩ =
      ⟨(.unit ⟨0, hr⟩ 1, .z), (adj_z_unit0 hr).symm⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
  have hsc_zx : fp.SameCycle d0 ⟨(.z, .x), Or.inr ⟨lb_x_ne_z, rfl⟩⟩ := hzx ▸ hstep d0
  have hsc_yz : fp.SameCycle d0 ⟨(.y, .z), Or.inl ⟨lb_y_ne_z, rfl⟩⟩ := hyz ▸ hsc_zx.trans (hstep _)
  have hsc_zy : fp.SameCycle d0 ⟨(.z, .y), Or.inr ⟨lb_y_ne_z, rfl⟩⟩ := hzy ▸ hsc_yz.trans (hstep _)
  have hsc_a02 : fp.SameCycle d0 ⟨(.unit ⟨0, hr⟩ 1, leftSpine ⟨0, hr⟩), adj_leftSpine _⟩ := by
    have h : (⟨(.unit ⟨0, hr⟩ 1, leftSpine ⟨0, hr⟩), adj_leftSpine _⟩ : (lowerBoundTree r).Dart) =
        ⟨(.unit ⟨0, hr⟩ 1, .z), (adj_z_unit0 hr).symm⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp [leftSpine]))
    rw [h, ← ha02_z]; exact hsc_zy.trans (hstep _)
  have hunit_fwd : ∀ i : Fin r,
      fp.SameCycle d0 ⟨(.unit i 1, leftSpine i), adj_leftSpine i⟩ →
      fp.SameCycle d0 ⟨(.unit i 0, .unit i 1), Or.inl ⟨lb_unit_ne_z i 0, rfl⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 1, .unit i 0), Or.inr ⟨lb_unit_ne_z i 0, rfl⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 2, .unit i 1),
        Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 3, .unit i 2),
        Or.inl ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 2, .unit i 3),
        Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 4, .unit i 2),
        Or.inl ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 2, .unit i 4),
        Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 5, .unit i 2),
        Or.inl ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ ∧
      fp.SameCycle d0 ⟨(.unit i 2, .unit i 5),
        Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ := by
    intro i hent
    have hne0 := leftSpine_ne_unit_zero i
    have s1 : fp ⟨(.unit i 1, leftSpine i), adj_leftSpine i⟩ =
        ⟨(.unit i 0, .unit i 1), Or.inl ⟨lb_unit_ne_z i 0, rfl⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
    have sc1 := s1 ▸ hent.trans (hstep _)
    have s2 : fp ⟨(.unit i 0, .unit i 1), Or.inl ⟨lb_unit_ne_z i 0, rfl⟩⟩ =
        ⟨(.unit i 1, .unit i 0), Or.inr ⟨lb_unit_ne_z i 0, rfl⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
    have sc2 := s2 ▸ sc1.trans (hstep _)
    have s3 : fp ⟨(.unit i 1, .unit i 0), Or.inr ⟨lb_unit_ne_z i 0, rfl⟩⟩ =
        ⟨(.unit i 2, .unit i 1), Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _
        (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, hne0.symm]) rfl)
    have sc3 := s3 ▸ sc2.trans (hstep _)
    have s4 : fp ⟨(.unit i 2, .unit i 1), Or.inl ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 3, .unit i 2), Or.inl ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by
        by_cases hi : i.val + 1 < r <;> simp [fp, lbFacePerm_apply, lbRotNext, hi]) rfl)
    have sc4 := s4 ▸ sc3.trans (hstep _)
    have s5 : fp ⟨(.unit i 3, .unit i 2), Or.inl ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 2, .unit i 3), Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
    have sc5 := s5 ▸ sc4.trans (hstep _)
    have s6 : fp ⟨(.unit i 2, .unit i 3), Or.inr ⟨lb_unit_ne_z i 3, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 4, .unit i 2), Or.inl ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by
        by_cases hi : i.val + 1 < r <;> simp [fp, lbFacePerm_apply, lbRotNext, hi]) rfl)
    have sc6 := s6 ▸ sc5.trans (hstep _)
    have s7 : fp ⟨(.unit i 4, .unit i 2), Or.inl ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 2, .unit i 4), Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
    have sc7 := s7 ▸ sc6.trans (hstep _)
    have s8 : fp ⟨(.unit i 2, .unit i 4), Or.inr ⟨lb_unit_ne_z i 4, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 5, .unit i 2), Or.inl ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by
        by_cases hi : i.val + 1 < r <;> simp [fp, lbFacePerm_apply, lbRotNext, hi]) rfl)
    have sc8 := s8 ▸ sc7.trans (hstep _)
    have s9 : fp ⟨(.unit i 5, .unit i 2), Or.inl ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.unit i 2, .unit i 5), Or.inr ⟨lb_unit_ne_z i 5, by simp [lowerBoundParent]⟩⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext]) rfl)
    exact ⟨sc1, sc2, sc3, sc4, sc5, sc6, sc7, sc8, s9 ▸ sc8.trans (hstep _)⟩
  have hsc_enter : ∀ i : Fin r,
      fp.SameCycle d0 ⟨(.unit i 1, leftSpine i), adj_leftSpine i⟩ := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact hsc_a02
    | succ k ih =>
      have hk' : k < r := by omega
      have hprev := (hunit_fwd ⟨k, hk'⟩ (ih hk')).2.2.2.2.2.2.2.2
      have snext : fp ⟨(.unit ⟨k, hk'⟩ 2, .unit ⟨k, hk'⟩ 5),
            Or.inr ⟨lb_unit_ne_z _ 5, by simp [lowerBoundParent]⟩⟩ =
          ⟨(.unit ⟨k + 1, hk⟩ 1, leftSpine ⟨k + 1, hk⟩), adj_leftSpine ⟨k + 1, hk⟩⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext
          (by simp [fp, lbFacePerm_apply, lbRotNext, hk])
          (by simp [fp, lbFacePerm_apply, leftSpine]))
      exact snext ▸ hprev.trans (hstep _)
  have hsc_ret : ∀ d : ℕ, ∀ (hd : d < r),
      fp.SameCycle d0
        ⟨(.unit ⟨r - 1 - d, by omega⟩ 1, .unit ⟨r - 1 - d, by omega⟩ 2),
          Or.inr ⟨lb_unit_ne_z _ 2, by simp [lowerBoundParent]⟩⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      let last : Fin r := ⟨r - 1, by omega⟩
      have hlast : ¬ (last.val + 1 < r) := by dsimp [last]; omega
      have h9 := (hunit_fwd last (hsc_enter last)).2.2.2.2.2.2.2.2
      have sret : fp ⟨(.unit last 2, .unit last 5),
            Or.inr ⟨lb_unit_ne_z last 5, by simp [lowerBoundParent]⟩⟩ =
          ⟨(.unit last 1, .unit last 2),
            Or.inr ⟨lb_unit_ne_z last 2, by simp [lowerBoundParent]⟩⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, hlast]) rfl)
      simpa [last] using (sret ▸ h9.trans (hstep _))
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let j : Fin r := ⟨r - 1 - d, by omega⟩
      let j' : Fin r := ⟨r - 1 - (d + 1), by omega⟩
      have hj0 : j.val ≠ 0 := by dsimp [j]; omega
      have hj'lt : j'.val + 1 < r := by dsimp [j']; omega
      have hj_eq : (⟨j'.val + 1, hj'lt⟩ : Fin r) = j := Fin.ext (by dsimp [j, j']; omega)
      have hne_idx : j ≠ j' := by
        intro h; have := congrArg Fin.val h; dsimp [j, j'] at this; omega
      have hls : leftSpine j = .unit j' 2 := by
        simp only [leftSpine, hj0, ↓reduceDIte]
        congr 1
      have s1 : fp ⟨(.unit j 1, .unit j 2),
            Or.inr ⟨lb_unit_ne_z j 2, by simp [lowerBoundParent]⟩⟩ =
          ⟨(.unit j' 2, .unit j 1), hj_eq ▸ adj_unit2_succ hj'lt⟩ :=
        SimpleGraph.Dart.ext _ _
          (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, hls, hne_idx]) rfl)
      have sc1 := s1 ▸ hprev.trans (hstep _)
      have s2 : fp ⟨(.unit j' 2, .unit j 1), hj_eq ▸ adj_unit2_succ hj'lt⟩ =
          ⟨(.unit j' 1, .unit j' 2), Or.inr ⟨lb_unit_ne_z j' 2, by simp [lowerBoundParent]⟩⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext (by
          simp [fp, lbFacePerm_apply, lbRotNext, hj'lt, hne_idx, hj_eq]) rfl)
      exact s2 ▸ sc1.trans (hstep _)
  have hsc_ret_i : ∀ i : Fin r,
      fp.SameCycle d0 ⟨(.unit i 1, .unit i 2),
        Or.inr ⟨lb_unit_ne_z i 2, by simp [lowerBoundParent]⟩⟩ := by
    intro i
    have h := hsc_ret (r - 1 - i.val) (by omega)
    have heq : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
    simpa [heq] using h
  have hsc_z_a02 : fp.SameCycle d0 ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩ := by
    have h0 := hsc_ret_i ⟨0, hr⟩
    have s : fp ⟨(.unit ⟨0, hr⟩ 1, .unit ⟨0, hr⟩ 2),
          Or.inr ⟨lb_unit_ne_z _ 2, by simp [lowerBoundParent]⟩⟩ =
        ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩ :=
      SimpleGraph.Dart.ext _ _
        (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, leftSpine]) rfl)
    exact s ▸ h0.trans (hstep _)
  have hreach : ∀ d : (lowerBoundTree r).Dart, fp.SameCycle d0 d := by
    intro ⟨⟨u, v⟩, hadj⟩
    cases u with
    | x =>
      have hv := lowerBoundTree_leaf_unique (Or.inl rfl) hadj
      subst hv; exact Equiv.Perm.SameCycle.refl _ _
    | y =>
      have hv := lowerBoundTree_leaf_unique (Or.inr (Or.inl rfl)) hadj
      subst hv; exact hsc_yz
    | z =>
      rcases lowerBoundTree_neighbors_z hr hadj with rfl | rfl | rfl
      · exact hsc_zx
      · exact hsc_zy
      · exact hsc_z_a02
    | unit i k =>
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · have hv := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) hadj
        subst hv; exact (hunit_fwd i (hsc_enter i)).1
      · rcases lowerBoundTree_neighbors_unit1 i hadj with rfl | rfl | rfl
        · exact hsc_enter i
        · exact (hunit_fwd i (hsc_enter i)).2.1
        · exact hsc_ret_i i
      · rcases lowerBoundTree_neighbors_unit2 i hadj with rfl | rfl | rfl | rfl | ⟨hi, rfl⟩
        · exact (hunit_fwd i (hsc_enter i)).2.2.1
        · exact (hunit_fwd i (hsc_enter i)).2.2.2.2.1
        · exact (hunit_fwd i (hsc_enter i)).2.2.2.2.2.2.1
        · exact (hunit_fwd i (hsc_enter i)).2.2.2.2.2.2.2.2
        · let j : Fin r := ⟨i.val + 1, hi⟩
          have hj0 : j.val ≠ 0 := by dsimp [j]; omega
          have hne_ji : j ≠ i := by
            intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hls : leftSpine j = .unit i 2 := by
            dsimp [leftSpine]
            congr 1
          have s : fp ⟨(.unit j 1, .unit j 2),
                Or.inr ⟨lb_unit_ne_z j 2, by simp [lowerBoundParent]⟩⟩ =
              ⟨(.unit i 2, .unit j 1), adj_unit2_succ hi⟩ :=
            SimpleGraph.Dart.ext _ _
              (Prod.ext (by simp [fp, lbFacePerm_apply, lbRotNext, hls, hne_ji]) rfl)
          exact s ▸ (hsc_ret_i j).trans (hstep _)
      · have hv := lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)) hadj
        subst hv; exact (hunit_fwd i (hsc_enter i)).2.2.2.1
      · have hv := lowerBoundTree_leaf_unique
          (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)) hadj
        subst hv; exact (hunit_fwd i (hsc_enter i)).2.2.2.2.2.1
      · have hv := lowerBoundTree_leaf_unique
          (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)) hadj
        subst hv; exact (hunit_fwd i (hsc_enter i)).2.2.2.2.2.2.2.1
  exact (hreach d₁).symm.trans (hreach d₂)

/-! ### Public API Lemmas for `lowerBoundTree`, `leftSpine`, `lowerBoundParent`, and `lbRotNext` -/

/-- `leftSpine` at `i = 0` is `.z`. -/
theorem leftSpine_of_zero {r : ℕ} {i : Fin r} (h : i.val = 0) : leftSpine i = .z := by
  simp [leftSpine, h]

/-- `leftSpine` at `i > 0` is `.unit ⟨i - 1, _⟩ 2`. -/
theorem leftSpine_of_pos {r : ℕ} {i : Fin r} (h : i.val ≠ 0) :
    leftSpine i = .unit ⟨i.val - 1, by omega⟩ 2 := by
  simp [leftSpine, h]

/-- Tree parent of `x`. -/
theorem lbParent_x {r : ℕ} : lowerBoundParent r .x = .z := by rfl
/-- Tree parent of `y`. -/
theorem lbParent_y {r : ℕ} : lowerBoundParent r .y = .z := by rfl
/-- Tree parent of `a_{i1}`. -/
theorem lbParent_u0 {r : ℕ} (i : Fin r) : lowerBoundParent r (.unit i 0) = .unit i 1 := by rfl
/-- Tree parent of `a_{i3}`. -/
theorem lbParent_u2 {r : ℕ} (i : Fin r) : lowerBoundParent r (.unit i 2) = .unit i 1 := by
  simp [lowerBoundParent]
/-- Tree parent of `a_{i4}`. -/
theorem lbParent_u3 {r : ℕ} (i : Fin r) : lowerBoundParent r (.unit i 3) = .unit i 2 := by
  simp [lowerBoundParent]
/-- Tree parent of `a_{i5}`. -/
theorem lbParent_u4 {r : ℕ} (i : Fin r) : lowerBoundParent r (.unit i 4) = .unit i 2 := by
  simp [lowerBoundParent]
/-- Tree parent of `a_{i6}`. -/
theorem lbParent_u5 {r : ℕ} (i : Fin r) : lowerBoundParent r (.unit i 5) = .unit i 2 := by
  simp [lowerBoundParent]

/-- Tree edge `x -- z`. -/
theorem lbTree_adj_x_z {r : ℕ} : (lowerBoundTree r).Adj .x .z :=
  Or.inl ⟨lb_x_ne_z, rfl⟩
/-- Tree edge `y -- z`. -/
theorem lbTree_adj_y_z {r : ℕ} : (lowerBoundTree r).Adj .y .z :=
  Or.inl ⟨lb_y_ne_z, rfl⟩
/-- Tree edge `a_{i1} -- a_{i2}`. -/
theorem lbTree_adj_u0_u1 {r : ℕ} (i : Fin r) : (lowerBoundTree r).Adj (.unit i 0) (.unit i 1) :=
  Or.inl ⟨lb_unit_ne_z i 0, rfl⟩
/-- Tree edge `a_{i2} -- a_{i3}`. -/
theorem lbTree_adj_u1_u2 {r : ℕ} (i : Fin r) : (lowerBoundTree r).Adj (.unit i 1) (.unit i 2) :=
  Or.inr ⟨lb_unit_ne_z i 2, lbParent_u2 i⟩
/-- Tree edge `a_{i3} -- a_{i4}`. -/
theorem lbTree_adj_u2_u3 {r : ℕ} (i : Fin r) : (lowerBoundTree r).Adj (.unit i 2) (.unit i 3) :=
  Or.inr ⟨lb_unit_ne_z i 3, lbParent_u3 i⟩
/-- Tree edge `a_{i3} -- a_{i5}`. -/
theorem lbTree_adj_u2_u4 {r : ℕ} (i : Fin r) : (lowerBoundTree r).Adj (.unit i 2) (.unit i 4) :=
  Or.inr ⟨lb_unit_ne_z i 4, lbParent_u4 i⟩
/-- Tree edge `a_{i3} -- a_{i6}`. -/
theorem lbTree_adj_u2_u5 {r : ℕ} (i : Fin r) : (lowerBoundTree r).Adj (.unit i 2) (.unit i 5) :=
  Or.inr ⟨lb_unit_ne_z i 5, lbParent_u5 i⟩

/-- Face-permutation step `(x, z) ↦ (z, x)`. -/
theorem lbFace_x_z {r : ℕ} (hr : 1 ≤ r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.x, .z), lbTree_adj_x_z⟩ =
      ⟨(.z, .x), lbTree_adj_x_z.symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(z, x) ↦ (y, z)`. -/
theorem lbFace_z_x {r : ℕ} (hr : 1 ≤ r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.z, .x), lbTree_adj_x_z.symm⟩ =
      ⟨(.y, .z), lbTree_adj_y_z⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(y, z) ↦ (z, y)`. -/
theorem lbFace_y_z {r : ℕ} (hr : 1 ≤ r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.y, .z), lbTree_adj_y_z⟩ =
      ⟨(.z, .y), lbTree_adj_y_z.symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(z, y) ↦ (a_{12}, z)`. -/
theorem lbFace_z_y {r : ℕ} (hr : 1 ≤ r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.z, .y), lbTree_adj_y_z.symm⟩ =
      ⟨(.unit ⟨0, hr⟩ 1, .z), (adj_z_unit0 hr).symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(z, a_{12}) ↦ (x, z)`. -/
theorem lbFace_z_a02 {r : ℕ} (hr : 1 ≤ r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩ =
      ⟨(.x, .z), lbTree_adj_x_z⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i2}, leftSpine i) ↦ (a_{i1}, a_{i2})`. -/
theorem lbFace_enter {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 1, leftSpine i), adj_leftSpine i⟩ =
      ⟨(.unit i 0, .unit i 1), lbTree_adj_u0_u1 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i1}, a_{i2}) ↦ (a_{i2}, a_{i1})`. -/
theorem lbFace_u0_u1 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 0, .unit i 1), lbTree_adj_u0_u1 i⟩ =
      ⟨(.unit i 1, .unit i 0), (lbTree_adj_u0_u1 i).symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i2}, a_{i1}) ↦ (a_{i3}, a_{i2})`. -/
theorem lbFace_u1_u0 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 1, .unit i 0), (lbTree_adj_u0_u1 i).symm⟩ =
      ⟨(.unit i 2, .unit i 1), (lbTree_adj_u1_u2 i).symm⟩ :=
  SimpleGraph.Dart.ext _ _
    (Prod.ext (by simp [lbFacePerm_apply, lbRotNext, (leftSpine_ne_unit_zero i).symm]) rfl)

/-- Face-permutation step `(a_{i3}, a_{i2}) ↦ (a_{i4}, a_{i3})`. -/
theorem lbFace_u2_u1 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 2, .unit i 1), (lbTree_adj_u1_u2 i).symm⟩ =
      ⟨(.unit i 3, .unit i 2), (lbTree_adj_u2_u3 i).symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by
    by_cases hi : i.val + 1 < r <;> simp [lbFacePerm_apply, lbRotNext, hi]) rfl)

/-- Face-permutation step `(a_{i4}, a_{i3}) ↦ (a_{i3}, a_{i4})`. -/
theorem lbFace_u3_u2 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 3, .unit i 2), (lbTree_adj_u2_u3 i).symm⟩ =
      ⟨(.unit i 2, .unit i 3), lbTree_adj_u2_u3 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i3}, a_{i4}) ↦ (a_{i5}, a_{i3})`. -/
theorem lbFace_u2_u3 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 2, .unit i 3), lbTree_adj_u2_u3 i⟩ =
      ⟨(.unit i 4, .unit i 2), (lbTree_adj_u2_u4 i).symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by
    by_cases hi : i.val + 1 < r <;> simp [lbFacePerm_apply, lbRotNext, hi]) rfl)

/-- Face-permutation step `(a_{i5}, a_{i3}) ↦ (a_{i3}, a_{i5})`. -/
theorem lbFace_u4_u2 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 4, .unit i 2), (lbTree_adj_u2_u4 i).symm⟩ =
      ⟨(.unit i 2, .unit i 4), lbTree_adj_u2_u4 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i3}, a_{i5}) ↦ (a_{i6}, a_{i3})`. -/
theorem lbFace_u2_u4 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 2, .unit i 4), lbTree_adj_u2_u4 i⟩ =
      ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by
    by_cases hi : i.val + 1 < r <;> simp [lbFacePerm_apply, lbRotNext, hi]) rfl)

/-- Face-permutation step `(a_{i6}, a_{i3}) ↦ (a_{i3}, a_{i6})`. -/
theorem lbFace_u5_u2 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ =
      ⟨(.unit i 2, .unit i 5), lbTree_adj_u2_u5 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext]) rfl)

/-- Face-permutation step `(a_{i3}, a_{i6}) ↦ (a_{i+1,2}, a_{i3})` when `i + 1 < r`. -/
theorem lbFace_u2_u5_lt {r : ℕ} (hr : 1 ≤ r) {i : Fin r} (hi : i.val + 1 < r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 2, .unit i 5), lbTree_adj_u2_u5 i⟩ =
      ⟨(.unit ⟨i.val + 1, hi⟩ 1, leftSpine ⟨i.val + 1, hi⟩), adj_leftSpine _⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext
    (by simp [lbFacePerm_apply, lbRotNext, hi])
    (by simp [lbFacePerm_apply, leftSpine]))

/-- Face-permutation step `(a_{r-1,3}, a_{r-1,6}) ↦ (a_{r-1,2}, a_{r-1,3})` at the last unit. -/
theorem lbFace_u2_u5_last {r : ℕ} (hr : 1 ≤ r) {i : Fin r} (hi : ¬ (i.val + 1 < r)) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 2, .unit i 5), lbTree_adj_u2_u5 i⟩ =
      ⟨(.unit i 1, .unit i 2), lbTree_adj_u1_u2 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [lbFacePerm_apply, lbRotNext, hi]) rfl)

/-- Face-permutation return step `(a_{i2}, a_{i3}) ↦ (leftSpine i, a_{i2})`. -/
theorem lbFace_u1_u2 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr) ⟨(.unit i 1, .unit i 2), lbTree_adj_u1_u2 i⟩ =
      ⟨(leftSpine i, .unit i 1), (adj_leftSpine i).symm⟩ :=
  SimpleGraph.Dart.ext _ _
    (Prod.ext (by simp [lbFacePerm_apply, lbRotNext, (leftSpine_ne_unit_two i).symm]) rfl)

/-- Face-permutation return step `(a_{i3}, a_{i+1,2}) ↦ (a_{i2}, a_{i3})`. -/
theorem lbFace_u2_succ {r : ℕ} (hr : 1 ≤ r) {i : Fin r} (hi : i.val + 1 < r) :
    (dartRev (lowerBoundTree r) * lbRotPerm r hr)
        ⟨(.unit i 2, .unit ⟨i.val + 1, hi⟩ 1), adj_unit2_succ hi⟩ =
      ⟨(.unit i 1, .unit i 2), lbTree_adj_u1_u2 i⟩ :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (by
    have hne : (⟨i.val + 1, hi⟩ : Fin r) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp [lbFacePerm_apply, lbRotNext, hi, hne]) rfl)

end Papers.arxiv_2607_23155
