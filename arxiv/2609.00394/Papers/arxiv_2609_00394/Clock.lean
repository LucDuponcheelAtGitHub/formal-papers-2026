module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Cyclic Clock Graph and Its Automorphism Group

Formalization of the $2m$-vertex cyclic clock graph $Q_m$ and the classification of its
automorphism group in Sergey Ivanov's paper *Graphs with Long Pseudosimilarity Chains under
Consecutive Vertex Deletions* (`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **The $m$-clock $Q_m$ (`clockGraph`)**: defined on `ZMod m ⊕ ZMod m`, where `.inl i`
   represents the outer cycle vertices $a_0, \ldots, a_{m-1}$ forming the cycle
   $a_0 a_1 \cdots a_{m-1} a_0$ and `.inr i` represents the independent inner vertices
   $b_0, \ldots, b_{m-1}$ with neighborhoods $N(b_i) = \{a_i, a_{i+1}, a_{i+3}\}$.
2. **Structural properties for $m \ge 6$**: vertex counts (`clockGraph_natCard_verts`,
   `clockGraph_card_verts`), outer degree $5$ (`clockGraph_degree_inl`), inner degree $3$
   (`clockGraph_degree_inr`), connectedness (`clockGraph_connected`), and absence of universal
   vertices (`clockGraph_not_isUniversal`).
3. **Automorphism group $\mathrm{Aut}(Q_m) \cong C_m$**: cyclic rotations `clockRotation m d`
   sending $a_i \mapsto a_{i+d}$ and $b_i \mapsto b_{i+d}$, proof that every automorphism for
   $m \ge 6$ is a rotation (`clockRotation_eq_of_aut`), injectivity of the shift parameter
   (`clockRotation_injective`), the multiplicative group isomorphism
   `Multiplicative (ZMod m) ≃* (clockGraph m ≃g clockGraph m)` (`clockAutMulEquiv`), and
   explicit cyclic generation of $\mathrm{Aut}(Q_m)$ of order $m$ by the unit rotation
   `clockRotation m 1` (`clockAut_zpowers_eq_top`, `orderOf_clockRotation_one`).

## Main declarations

- **Graph definition and adjacency**: `clockGraph`, `clockGraph_def`,
  `instDecidableRelClockGraphAdj`, `clockGraph_adj_inl_inl_iff`, `clockGraph_adj_inl_inl`,
  `clockGraph_adj_inr_inl`, `clockGraph_adj_inl_inr`, `clockGraph_adj_inr_inr`.
- **Vertex count, degrees, connectedness, and non-universality**:
  `instFintypeClockGraphNeighborSet`, `clockGraph_natCard_verts`, `clockGraph_card_verts`,
  `clockGraph_degree_inl`, `clockGraph_degree_inr`, `clockGraph_connected`,
  `clockGraph_not_isUniversal`.
- **Rotations and automorphism group**: `clockRotation`, `clockRotation_apply_inl`,
  `clockRotation_apply_inr`, `clockRotation_symm_apply_inl`, `clockRotation_symm_apply_inr`,
  `clockRotation_zero`, `clockRotation_add`, `clockRotation_mul`, `clockRotation_one_pow`,
  `clockRotation_eq_of_aut`, `clockRotation_injective`, `clockAutMulEquiv`,
  `clockAutMulEquiv_apply`, `clockAut_zpowers_eq_top`, `orderOf_clockRotation_one`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`):
  - Section 4 (`Q_m` definition, lines 183–196): `clockGraph`, `clockGraph_natCard_verts`,
    `clockGraph_card_verts`, `clockGraph_degree_inl`, `clockGraph_degree_inr`,
    `clockGraph_connected`, `clockGraph_not_isUniversal`.
  - Lemma 4.1 (`\label{lem:clock-aut}`, lines 198–204) and Appendix A.4 (`\label{app:clock-aut}`,
    lines 473–484): `clockRotation`, `clockRotation_eq_of_aut`, `clockRotation_injective`,
    `clockAutMulEquiv`, `clockAut_zpowers_eq_top`, `orderOf_clockRotation_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

private lemma zmod_natCast_ne_zero {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkm, ZMod.val_zero] at hval
  omega

private lemma zmod_add_sub_eq {m a b : ℕ} (hab : a + b = m) (i : ZMod m) :
    i + (a : ZMod m) = i - (b : ZMod m) := by
  have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
  have hab' : (a : ZMod m) + (b : ZMod m) = 0 := by
    rw [← Nat.cast_add, hab, hm0]
  linear_combination hab'

private lemma zmod_add_ne_add_lt {m : ℕ} (i : ZMod m) {a b : ℕ}
    (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    i + (a : ZMod m) ≠ i + (b : ZMod m) := by
  intro h
  have hcast : (a : ZMod m) = (b : ZMod m) := add_left_cancel h
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

private lemma zmod_ne_add_nat {m : ℕ} (i : ZMod m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    i ≠ i + (k : ZMod m) := by
  simpa using zmod_add_ne_add_lt i (a := 0) (b := k) (by omega) hkm (by omega)

/-- The `2m`-vertex cyclic clock graph `Q_m` on `ZMod m ⊕ ZMod m`, where `.inl i` represents `a_i`
(forming a cycle `a_0 - a_1 - ... - a_{m-1} - a_0`) and `.inr i` represents `b_i` (forming an
independent set with `N(b_i) = {a_i, a_{i+1}, a_{i+3}}`). -/
def clockGraph (m : ℕ) : SimpleGraph (ZMod m ⊕ ZMod m) where
  Adj
    | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
    | .inr _, .inr _ => False
    | .inr i, .inl j => j = i ∨ j = i + 1 ∨ j = i + 3
    | .inl j, .inr i => j = i ∨ j = i + 1 ∨ j = i + 3
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h.1 rfl
    · exact h⟩

/-- Structural definition of `clockGraph m`. -/
theorem clockGraph_def (m : ℕ) :
    clockGraph m =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
          | .inr _, .inr _ => False
          | .inr i, .inl j => j = i ∨ j = i + 1 ∨ j = i + 3
          | .inl j, .inr i => j = i ∨ j = i + 1 ∨ j = i + 3
        symm := ⟨by
          rintro (i | i) (j | j) h
          · exact ⟨h.1.symm, h.2.symm⟩
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          rintro (i | i) h
          · exact h.1 rfl
          · exact h⟩ } := by
  rfl

/-- Exact adjacency characterization between `a_i` and `a_j` in `clockGraph m` for arbitrary
`m`. -/
theorem clockGraph_adj_inl_inl_iff (m : ℕ) (i j : ZMod m) :
    (clockGraph m).Adj (.inl i) (.inl j) ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by
  rfl

/-- Adjacency between `a_i` and `a_j` in `clockGraph m` for `m ≥ 2`. -/
@[simp]
theorem clockGraph_adj_inl_inl {m : ℕ} (hm : 2 ≤ m) (i j : ZMod m) :
    (clockGraph m).Adj (.inl i) (.inl j) ↔ j = i + 1 ∨ i = j + 1 := by
  rw [clockGraph_adj_inl_inl_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h1 | h1 <;>
    · have h0 : (1 : ZMod m) = 0 := by linear_combination -h1
      exact zmod_natCast_ne_zero (m := m) (k := 1) le_rfl hm (by simpa using h0)

/-- Adjacency between `b_i` and `a_j` in `clockGraph m`. -/
@[simp]
theorem clockGraph_adj_inr_inl (m : ℕ) (i j : ZMod m) :
    (clockGraph m).Adj (.inr i) (.inl j) ↔ j = i ∨ j = i + 1 ∨ j = i + 3 := by
  rfl

/-- Adjacency between `a_j` and `b_i` in `clockGraph m`. -/
@[simp]
theorem clockGraph_adj_inl_inr (m : ℕ) (j i : ZMod m) :
    (clockGraph m).Adj (.inl j) (.inr i) ↔ j = i ∨ j = i + 1 ∨ j = i + 3 := by
  rfl

/-- Adjacency between `b_i` and `b_j` in `clockGraph m` is always false. -/
@[simp]
theorem clockGraph_adj_inr_inr (m : ℕ) (i j : ZMod m) :
    (clockGraph m).Adj (.inr i) (.inr j) ↔ False := by
  rfl

/-- Decidable adjacency instance for `clockGraph m`. -/
instance instDecidableRelClockGraphAdj (m : ℕ) : DecidableRel (clockGraph m).Adj
  | .inl i, .inl j =>
      decidable_of_iff (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)) (clockGraph_adj_inl_inl_iff m i j).symm
  | .inr i, .inr j =>
      decidable_of_iff False (clockGraph_adj_inr_inr m i j).symm
  | .inr i, .inl j =>
      decidable_of_iff (j = i ∨ j = i + 1 ∨ j = i + 3) (clockGraph_adj_inr_inl m i j).symm
  | .inl j, .inr i =>
      decidable_of_iff (j = i ∨ j = i + 1 ∨ j = i + 3) (clockGraph_adj_inl_inr m j i).symm

/-- Fintype instance for neighbor sets of `clockGraph m` across all `m : ℕ`. -/
@[instance_reducible]
instance instFintypeClockGraphNeighborSet (m : ℕ) (v : ZMod m ⊕ ZMod m) :
    Fintype ((clockGraph m).neighborSet v) := by
  let s : Finset (ZMod m ⊕ ZMod m) := match v with
    | .inl i => {.inl (i - 1), .inl (i + 1), .inr i, .inr (i - 1), .inr (i - 3)}
    | .inr i => {.inl i, .inl (i + 1), .inl (i + 3)}
  refine Fintype.ofEquiv (s.filter (· ∈ (clockGraph m).neighborSet v))
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨?_, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rcases v with i | i <;> rcases x with ⟨j | j, hx⟩ <;>
    simp only [SimpleGraph.mem_neighborSet, clockGraph_adj_inl_inl_iff, clockGraph_adj_inl_inr,
      clockGraph_adj_inr_inl, clockGraph_adj_inr_inr, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, or_false, s] at hx ⊢
  · rcases hx.2 with h | h
    · exact Or.inr h
    · exact Or.inl (by linear_combination -h)
  · rcases hx with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))
  · exact hx

/-- The cyclic clock `clockGraph m` has `2 * m` vertices for `m ≠ 0`. -/
theorem clockGraph_card_verts (m : ℕ) [NeZero m] :
    Fintype.card (ZMod m ⊕ ZMod m) = 2 * m := by
  rw [Fintype.card_sum, ZMod.card, two_mul]

/-- The cyclic clock `clockGraph m` has `Nat.card` equal to `2 * m` for `m ≥ 1`. -/
theorem clockGraph_natCard_verts {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ZMod m ⊕ ZMod m) = 2 * m := by
  have : NeZero m := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, clockGraph_card_verts]

private lemma clockGraph_neighborFinset_inl {m : ℕ} (hm : 6 ≤ m) (i : ZMod m) :
    (clockGraph m).neighborFinset (.inl i) =
      {.inl (i - 1), .inl (i + 1), .inr i, .inr (i - 1), .inr (i - 3)} := by
  have hm2 : 2 ≤ m := by omega
  ext (j | j)
  · simp only [SimpleGraph.mem_neighborFinset, clockGraph_adj_inl_inl hm2, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor <;> rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linear_combination -h)
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl h
  · simp only [SimpleGraph.mem_neighborFinset, clockGraph_adj_inl_inr, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or]
    constructor <;> rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))

/-- Every outer cycle vertex `a_i` in `clockGraph m` (`m ≥ 6`) has degree `5`. -/
theorem clockGraph_degree_inl {m : ℕ} (hm : 6 ≤ m) (i : ZMod m) :
    (clockGraph m).degree (.inl i) = 5 := by
  have h1 : i - 1 = i + ((m - 1 : ℕ) : ZMod m) := by
    simpa using (zmod_add_sub_eq (a := m - 1) (b := 1) (by omega) i).symm
  have h3 : i - 3 = i + ((m - 3 : ℕ) : ZMod m) := by
    simpa using (zmod_add_sub_eq (a := m - 3) (b := 3) (by omega) i).symm
  have h01 : i ≠ i - 1 := by
    rw [h1]
    exact zmod_ne_add_nat i (by omega) (by omega)
  have h03 : i ≠ i - 3 := by
    rw [h3]
    exact zmod_ne_add_nat i (by omega) (by omega)
  have h13 : i - 1 ≠ i - 3 := by
    rw [h1, h3]
    exact zmod_add_ne_add_lt i (a := m - 1) (b := m - 3) (by omega) (by omega) (by omega)
  have h1p : i - 1 ≠ i + 1 := by
    rw [h1]
    simpa using zmod_add_ne_add_lt i (a := m - 1) (b := 1) (by omega) (by omega) (by omega)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, clockGraph_neighborFinset_inl hm]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h13]
  · simp [h01, h03]
  · simp
  · simp [h1p]

private lemma clockGraph_neighborFinset_inr {m : ℕ} (i : ZMod m) :
    (clockGraph m).neighborFinset (.inr i) =
      {.inl i, .inl (i + 1), .inl (i + 3)} := by
  ext (j | j) <;> simp [SimpleGraph.mem_neighborFinset]

/-- Every inner vertex `b_i` in `clockGraph m` (`m ≥ 6`) has degree `3`. -/
theorem clockGraph_degree_inr {m : ℕ} (hm : 6 ≤ m) (i : ZMod m) :
    (clockGraph m).degree (.inr i) = 3 := by
  have h01 : i ≠ i + 1 := by simpa using zmod_ne_add_nat i (k := 1) (by omega) (by omega)
  have h03 : i ≠ i + 3 := by simpa using zmod_ne_add_nat i (k := 3) (by omega) (by omega)
  have h13 : i + 1 ≠ i + 3 := by
    simpa using zmod_add_ne_add_lt i (a := 1) (b := 3) (by omega) (by omega) (by omega)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, clockGraph_neighborFinset_inr]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h13]
  · simp [h01, h03]

/-- For every `m ≥ 6`, the cyclic clock graph `clockGraph m` is connected. -/
theorem clockGraph_connected {m : ℕ} (hm : 6 ≤ m) : (clockGraph m).Connected := by
  have instNeZero : NeZero m := ⟨by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hwalk_nat : ∀ k : ℕ, (clockGraph m).Reachable (.inl 0) (.inl (k : ZMod m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [clockGraph_adj_inl_inl hm2]
      exact Or.inl (by push_cast; rfl)
  have hreach : ∀ v : ZMod m ⊕ ZMod m, (clockGraph m).Reachable (.inl 0) v := by
    rintro (i | i)
    · rw [← ZMod.natCast_zmod_val i]
      exact hwalk_nat i.val
    · refine (hwalk_nat i.val).trans (SimpleGraph.Adj.reachable ?_)
      rw [ZMod.natCast_zmod_val, clockGraph_adj_inl_inr]
      exact Or.inl rfl
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨.inl 0⟩ }

/-- For every `m ≥ 6`, no vertex of `clockGraph m` is universal. -/
theorem clockGraph_not_isUniversal {m : ℕ} (hm : 6 ≤ m) (v : ZMod m ⊕ ZMod m) :
    ¬ (clockGraph m).IsUniversal v := by
  intro hv
  rcases v with i | i
  · have hadj : (clockGraph m).Adj (.inl i) (.inr (i + 1)) := hv (by simp)
    rw [clockGraph_adj_inl_inr] at hadj
    rcases hadj with h | h | h
    · exact absurd h (by simpa using zmod_ne_add_nat i (k := 1) (by omega) (by omega))
    · have h2 : i + 1 + 1 = i + ((2 : ℕ) : ZMod m) := by push_cast; ring
      rw [h2] at h
      exact absurd h (zmod_ne_add_nat i (by omega) (by omega))
    · have h4 : i + 1 + 3 = i + ((4 : ℕ) : ZMod m) := by push_cast; ring
      rw [h4] at h
      exact absurd h (zmod_ne_add_nat i (by omega) (by omega))
  · have hne : (Sum.inr i : ZMod m ⊕ ZMod m) ≠ .inr (i + 1) := by
      intro h
      exact absurd (Sum.inr.inj h)
        (by simpa using zmod_ne_add_nat i (k := 1) (by omega) (by omega))
    exact (clockGraph_adj_inr_inr m i (i + 1)).mp (hv hne)

/-- Cyclic rotation of `clockGraph m` by `d : ZMod m`, sending `a_i ↦ a_{i + d}` and
`b_i ↦ b_{i + d}`. -/
def clockRotation (m : ℕ) (d : ZMod m) : clockGraph m ≃g clockGraph m where
  toFun
    | .inl i => .inl (i + d)
    | .inr i => .inr (i + d)
  invFun
    | .inl i => .inl (i - d)
    | .inr i => .inr (i - d)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro (i | i) <;> simp
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change ((i + d ≠ j + d ∧ (j + d = i + d + 1 ∨ i + d = j + d + 1))) ↔
        (i ≠ j ∧ (j = i + 1 ∨ i = j + 1))
      refine and_congr (not_congr add_right_cancel_iff) (or_congr ?_ ?_) <;>
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · change (i + d = j + d ∨ i + d = j + d + 1 ∨ i + d = j + d + 3) ↔
        (i = j ∨ i = j + 1 ∨ i = j + 3)
      refine or_congr add_right_cancel_iff (or_congr ?_ ?_) <;>
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · change (j + d = i + d ∨ j + d = i + d + 1 ∨ j + d = i + d + 3) ↔
        (j = i ∨ j = i + 1 ∨ j = i + 3)
      refine or_congr add_right_cancel_iff (or_congr ?_ ?_) <;>
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · exact Iff.rfl

/-- Evaluation of `clockRotation m d` on outer vertices `a_i`. -/
@[simp]
theorem clockRotation_apply_inl (m : ℕ) (d i : ZMod m) :
    clockRotation m d (.inl i) = .inl (i + d) := by
  rfl

/-- Evaluation of `clockRotation m d` on inner vertices `b_i`. -/
@[simp]
theorem clockRotation_apply_inr (m : ℕ) (d i : ZMod m) :
    clockRotation m d (.inr i) = .inr (i + d) := by
  rfl

/-- Inverse evaluation of `clockRotation m d` on outer vertices `a_i`. -/
@[simp]
theorem clockRotation_symm_apply_inl (m : ℕ) (d i : ZMod m) :
    (clockRotation m d).symm (.inl i) = .inl (i - d) := by
  rfl

/-- Inverse evaluation of `clockRotation m d` on inner vertices `b_i`. -/
@[simp]
theorem clockRotation_symm_apply_inr (m : ℕ) (d i : ZMod m) :
    (clockRotation m d).symm (.inr i) = .inr (i - d) := by
  rfl

/-- Rotating `clockGraph m` by `0` gives the identity automorphism. -/
theorem clockRotation_zero (m : ℕ) :
    clockRotation m 0 = SimpleGraph.Iso.refl :=
  RelIso.ext fun v ↦ by rcases v with i | i <;> simp

/-- Rotating `clockGraph m` by `d₁ + d₂` equals composing `clockRotation m d₁` with
`clockRotation m d₂`. -/
theorem clockRotation_add {m : ℕ} (d₁ d₂ : ZMod m) :
    clockRotation m (d₁ + d₂) = (clockRotation m d₁).trans (clockRotation m d₂) :=
  RelIso.ext fun v ↦ by rcases v with i | i <;> simp [add_assoc]

/-- Group multiplication of cyclic rotations adds their shift parameters. -/
theorem clockRotation_mul {m : ℕ} (d₁ d₂ : ZMod m) :
    clockRotation m d₁ * clockRotation m d₂ = clockRotation m (d₁ + d₂) :=
  RelIso.ext fun v ↦ by rcases v with i | i <;> simp [RelIso.mul_apply] <;> ring

/-- The `k`-th power of the unit rotation `clockRotation m 1` is `clockRotation m k`. -/
theorem clockRotation_one_pow (m k : ℕ) :
    (clockRotation m 1) ^ k = clockRotation m k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact (clockRotation_zero m).symm
  | succ k ih =>
    rw [pow_succ, ih, clockRotation_mul, Nat.cast_succ]

private lemma clockGraph_degree_congr {m : ℕ} {u v : ZMod m ⊕ ZMod m} (h : u = v) :
    (clockGraph m).degree u = (clockGraph m).degree v := by
  subst h; rfl

private lemma clockAut_inl_isLeft {m : ℕ} (hm : 6 ≤ m)
    (φ : clockGraph m ≃g clockGraph m) (i : ZMod m) :
    ∃ i' : ZMod m, φ (.inl i) = .inl i' := by
  rcases h : φ (.inl i) with i' | j'
  · exact ⟨i', rfl⟩
  · exfalso
    have hdeg := (clockGraph_degree_congr h).symm.trans (φ.degree_eq (.inl i))
    rw [clockGraph_degree_inr hm j', clockGraph_degree_inl hm i] at hdeg
    omega

private lemma clockAut_inr_isRight {m : ℕ} (hm : 6 ≤ m)
    (φ : clockGraph m ≃g clockGraph m) (i : ZMod m) :
    ∃ i' : ZMod m, φ (.inr i) = .inr i' := by
  rcases h : φ (.inr i) with j' | i'
  · exfalso
    have hdeg := (clockGraph_degree_congr h).symm.trans (φ.degree_eq (.inr i))
    rw [clockGraph_degree_inl hm j', clockGraph_degree_inr hm i] at hdeg
    omega
  · exact ⟨i', rfl⟩

/-- Every automorphism of `clockGraph m` (`m ≥ 6`) is a cyclic rotation `clockRotation m d`. -/
theorem clockRotation_eq_of_aut {m : ℕ} (hm : 6 ≤ m)
    (φ : clockGraph m ≃g clockGraph m) :
    ∃ d : ZMod m, φ = clockRotation m d := by
  have instNeZero : NeZero m := ⟨by omega⟩
  have hm2 : 2 ≤ m := by omega
  let f : ZMod m → ZMod m := fun i ↦ (clockAut_inl_isLeft hm φ i).choose
  have hf : ∀ i : ZMod m, φ (.inl i) = .inl (f i) :=
    fun i ↦ (clockAut_inl_isLeft hm φ i).choose_spec
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Sum.inl.inj (φ.injective (by rw [hf a, hf b, hab]))
  let d : ZMod m := f 0
  have hadj01 : (clockGraph m).Adj (.inl (f 0)) (.inl (f 1)) := by
    rw [← hf 0, ← hf 1, φ.map_rel_iff, clockGraph_adj_inl_inl hm2]
    exact Or.inl (by ring)
  rw [clockGraph_adj_inl_inl hm2] at hadj01
  rcases hadj01 with h1 | h1
  · have hnat : ∀ k : ℕ, f (k : ZMod m) = d + (k : ZMod m) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | n
        · simp [d]
        · simpa using h1
        · have hn1 := ih (n + 1) (by omega)
          have hn0 := ih n (by omega)
          have hcast : ((n + 1 + 1 : ℕ) : ZMod m) = (n : ZMod m) + 1 + 1 := by
            push_cast; ring
          have hadj : (clockGraph m).Adj
              (.inl (f ((n + 1 : ℕ) : ZMod m))) (.inl (f ((n : ZMod m) + 1 + 1))) := by
            rw [← hcast, ← hf, ← hf, φ.map_rel_iff, clockGraph_adj_inl_inl hm2]
            exact Or.inl (by push_cast; ring)
          rw [clockGraph_adj_inl_inl hm2, hn1] at hadj
          rw [hcast]
          rcases hadj with hs | hs
          · push_cast at hs ⊢
            linear_combination hs
          · exfalso
            have hfn2 : f ((n + 2 : ℕ) : ZMod m) = f (n : ZMod m) := by
              rw [show ((n + 2 : ℕ) : ZMod m) = (n : ZMod m) + 1 + 1 by push_cast; ring, hn0]
              push_cast at hs ⊢
              linear_combination -hs
            have hinj := hf_inj hfn2
            have h2zero : ((2 : ℕ) : ZMod m) = 0 := by
              push_cast at hinj ⊢
              linear_combination hinj
            exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega) h2zero
    have hf_rot : ∀ i : ZMod m, f i = i + d := by
      intro i
      rw [← ZMod.natCast_zmod_val i, hnat i.val, add_comm]
    refine ⟨d, RelIso.ext ?_⟩
    rintro (i | i)
    · rw [hf i, hf_rot i, clockRotation_apply_inl]
    · obtain ⟨j, hj⟩ := clockAut_inr_isRight hm φ i
      have hadj_a : (clockGraph m).Adj (.inr j) (.inl (f i)) := by
        rw [← hj, ← hf i, φ.map_rel_iff, clockGraph_adj_inr_inl]
        exact Or.inl rfl
      have hadj_b : (clockGraph m).Adj (.inr j) (.inl (f (i + 1))) := by
        rw [← hj, ← hf (i + 1), φ.map_rel_iff, clockGraph_adj_inr_inl]
        exact Or.inr (Or.inl rfl)
      rw [clockGraph_adj_inr_inl, hf_rot] at hadj_a hadj_b
      have hji : j = i + d := by
        rcases hadj_a with ha | ha | ha
        · exact ha.symm
        · exfalso
          rcases hadj_b with hb | hb | hb
          · exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
              (by push_cast; linear_combination hb - ha)
          · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
              (by push_cast; linear_combination hb - ha)
          · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
              (by push_cast; linear_combination ha - hb)
        · exfalso
          rcases hadj_b with hb | hb | hb
          · exact zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
              (by push_cast; linear_combination hb - ha)
          · exact zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
              (by push_cast; linear_combination hb - ha)
          · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
              (by push_cast; linear_combination hb - ha)
      rw [hj, hji, clockRotation_apply_inr]
  · exfalso
    have hnat : ∀ k : ℕ, f (k : ZMod m) = d - (k : ZMod m) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | n
        · simp [d]
        · simpa using (by linear_combination -h1 : f 1 = d - 1)
        · have hn1 := ih (n + 1) (by omega)
          have hn0 := ih n (by omega)
          have hcast : ((n + 1 + 1 : ℕ) : ZMod m) = (n : ZMod m) + 1 + 1 := by
            push_cast; ring
          have hadj : (clockGraph m).Adj
              (.inl (f ((n + 1 : ℕ) : ZMod m))) (.inl (f ((n : ZMod m) + 1 + 1))) := by
            rw [← hcast, ← hf, ← hf, φ.map_rel_iff, clockGraph_adj_inl_inl hm2]
            exact Or.inl (by push_cast; ring)
          rw [clockGraph_adj_inl_inl hm2, hn1] at hadj
          rw [hcast]
          rcases hadj with hs | hs
          · exfalso
            have hfn2 : f ((n + 2 : ℕ) : ZMod m) = f (n : ZMod m) := by
              rw [show ((n + 2 : ℕ) : ZMod m) = (n : ZMod m) + 1 + 1 by push_cast; ring, hn0]
              push_cast at hs ⊢
              linear_combination hs
            have hinj := hf_inj hfn2
            have h2zero : ((2 : ℕ) : ZMod m) = 0 := by
              push_cast at hinj ⊢
              linear_combination hinj
            exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega) h2zero
          · push_cast at hs ⊢
            linear_combination -hs
    have hf_refl : ∀ i : ZMod m, f i = d - i := by
      intro i
      rw [← ZMod.natCast_zmod_val i, hnat i.val]
    obtain ⟨j, hj⟩ := clockAut_inr_isRight hm φ 0
    have hadj0 : (clockGraph m).Adj (.inr j) (.inl (f 0)) := by
      rw [← hj, ← hf 0, φ.map_rel_iff, clockGraph_adj_inr_inl]
      exact Or.inl rfl
    have hadj1 : (clockGraph m).Adj (.inr j) (.inl (f 1)) := by
      rw [← hj, ← hf 1, φ.map_rel_iff, clockGraph_adj_inr_inl]
      exact Or.inr (Or.inl (by ring))
    have hadj3 : (clockGraph m).Adj (.inr j) (.inl (f 3)) := by
      rw [← hj, ← hf 3, φ.map_rel_iff, clockGraph_adj_inr_inl]
      exact Or.inr (Or.inr (by ring))
    rw [clockGraph_adj_inr_inl, hf_refl] at hadj0 hadj1 hadj3
    rcases hadj0 with h0 | h0 | h0
    · rcases hadj1 with h1' | h1' | h1'
      · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h1')
      · exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h1')
      · exact zmod_natCast_ne_zero (m := m) (k := 4) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h1')
    · rcases hadj3 with h3 | h3 | h3
      · exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h3)
      · exact zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h3)
      · exact zmod_natCast_ne_zero (m := m) (k := 5) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h3)
    · rcases hadj1 with h1' | h1' | h1'
      · exact zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
          (by push_cast; linear_combination h1' - h0)
      · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
          (by push_cast; linear_combination h1' - h0)
      · exact zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
          (by push_cast; linear_combination h0 - h1')

/-- Cyclic rotations `clockRotation m` are injective in the shift parameter `d`. -/
theorem clockRotation_injective {m : ℕ} :
    Function.Injective (clockRotation m) := by
  intro d₁ d₂ h
  have h0 := congrArg (fun φ : clockGraph m ≃g clockGraph m ↦ φ (.inl 0)) h
  simpa using h0

/-- For `m ≥ 6`, the automorphism group of `clockGraph m` is isomorphic to the cyclic group
`Multiplicative (ZMod m)`. -/
noncomputable def clockAutMulEquiv {m : ℕ} (hm : 6 ≤ m) :
    Multiplicative (ZMod m) ≃* (clockGraph m ≃g clockGraph m) := by
  have instNeZero : NeZero m := ⟨by omega⟩
  refine MulEquiv.ofBijective
    ({ toFun := fun x ↦ clockRotation m x.toAdd
       map_one' := clockRotation_zero m
       map_mul' := fun x y ↦ (clockRotation_mul x.toAdd y.toAdd).symm } :
      Multiplicative (ZMod m) →* (clockGraph m ≃g clockGraph m))
    ⟨fun x y h ↦ Multiplicative.toAdd.injective (clockRotation_injective h),
      fun φ ↦ let ⟨d, hd⟩ := clockRotation_eq_of_aut hm φ; ⟨Multiplicative.ofAdd d, hd.symm⟩⟩

/-- Evaluation of `clockAutMulEquiv` sends `x` to `clockRotation m x.toAdd`. -/
@[simp]
theorem clockAutMulEquiv_apply {m : ℕ} (hm : 6 ≤ m) (x : Multiplicative (ZMod m)) :
    clockAutMulEquiv hm x = clockRotation m x.toAdd := by
  rfl

/-- For `m ≥ 6`, the automorphism group of `clockGraph m` is generated as a cyclic group by the
unit rotation `clockRotation m 1`. -/
theorem clockAut_zpowers_eq_top {m : ℕ} (hm : 6 ≤ m) :
    Subgroup.zpowers (clockRotation m 1) = ⊤ := by
  have instNeZero : NeZero m := ⟨by omega⟩
  rw [Subgroup.eq_top_iff']
  intro φ
  obtain ⟨d, rfl⟩ := clockRotation_eq_of_aut hm φ
  rw [← ZMod.natCast_zmod_val d, ← clockRotation_one_pow]
  exact Subgroup.npow_mem_zpowers (clockRotation m 1) d.val

/-- For `m ≥ 6`, the unit rotation `clockRotation m 1` has group order equal to `m`. -/
theorem orderOf_clockRotation_one {m : ℕ} (hm : 6 ≤ m) :
    orderOf (clockRotation m 1) = m := by
  have instNeZero : NeZero m := ⟨by omega⟩
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, fun k hkm hk0 hk1 ↦ ?_⟩
  · rw [clockRotation_one_pow, ZMod.natCast_self]
    exact clockRotation_zero m
  · rw [clockRotation_one_pow] at hk1
    have hk0' : (k : ZMod m) = 0 :=
      clockRotation_injective (hk1.trans (clockRotation_zero m).symm)
    exact zmod_natCast_ne_zero hk0 hkm hk0'

end Papers.arxiv_2609_00394
