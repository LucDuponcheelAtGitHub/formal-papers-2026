module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Abel

/-!
# Degree Bookkeeping for Edge Deletion

This module formalizes the degree-count vector, endpoint-degree vector, shift operator,
deletion identity, and residual identity used in the proof of the class edge-reconstruction
bound for maximal planar graphs.

## Main declarations

* `Papers.arxiv_2609_02389.vdeg`: Decidability-free vertex degree via `Nat.card`.
* `Papers.arxiv_2609_02389.degCountVec`: Finitely supported integer vector of degree
  multiplicities.
* `Papers.arxiv_2609_02389.endpointDegVec`: Endpoint-degree multiplicity vector of a pair
  of vertices.
* `Papers.arxiv_2609_02389.shiftOp`: Injective linear degree-shift operator on `ℕ →₀ ℤ`.
* `Papers.arxiv_2609_02389.degCountVec_deleteEdges_singleton`: Degree-count change under
  single-edge deletion.
* `Papers.arxiv_2609_02389.finsuppPosPart`, `Papers.arxiv_2609_02389.finsuppNegPart`,
  `Papers.arxiv_2609_02389.totalMass`: Positive/negative part decomposition and total mass.
* `Papers.arxiv_2609_02389.residual_dichotomy`: Structural trichotomy for residual degree
  vectors when all edge cards match.

## Source correspondence

Formalizes the definitions, deletion identity, and residual identity from Appendix C (Degree
bookkeeping) of Sergey Ivanov, *The Class Edge-Reconstruction Number of a Maximal Planar Graph Is
One or Two*, arXiv:2609.02389v1 (under standard Lean axioms).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2609_02389

/-! ### Decidability-free vertex degree -/

/-- The degree of a vertex `v` in a graph `X` on a finite vertex type, defined via `Nat.card`
without requiring a `DecidableRel` instance. -/
noncomputable def vdeg {V : Type*} (X : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (X.neighborSet v)

theorem vdeg_def {V : Type*} (X : SimpleGraph V) (v : V) :
    vdeg X v = Nat.card (X.neighborSet v) :=
  rfl

/-- When `V` is a `Fintype` and `X.Adj` is decidable, `vdeg X v` agrees with `X.degree v`. -/
theorem vdeg_eq_degree {V : Type*} [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (v : V) : vdeg X v = X.degree v := by
  rw [vdeg_def, ← X.card_neighborSet_eq_degree, Fintype.card_eq_nat_card]

@[simp]
theorem vdeg_eq_of_iso {V W : Type*}
    {X : SimpleGraph V} {Y : SimpleGraph W} (e : X ≃g Y) (v : V) :
    vdeg Y (e v) = vdeg X v := by
  rw [vdeg_def, vdeg_def]
  exact Nat.card_congr (e.mapNeighborSet v).symm

/-- In a finite graph, any vertex adjacent to another vertex has degree at least `1`. -/
theorem one_le_vdeg_of_adj {V : Type*} [Finite V] {X : SimpleGraph V} {u v : V}
    (h : X.Adj u v) : 1 ≤ vdeg X u := by
  rw [vdeg_def]
  have : Nonempty (X.neighborSet u) := ⟨⟨v, h⟩⟩
  exact Nat.card_pos

private theorem neighborSet_deleteEdges_singleton_left {V : Type*} {X : SimpleGraph V}
    {u v : V} (he : s(u, v) ∈ X.edgeSet) :
    (X.deleteEdges {s(u, v)}).neighborSet u = X.neighborSet u \ {v} := by
  have huv : u ≠ v := (X.mem_edgeSet.mp he).ne
  ext x
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Set.mem_sdiff]
  constructor
  · rintro ⟨hux, hne⟩
    refine ⟨hux, fun hxv ↦ hne ?_⟩
    subst hxv
    rfl
  · rintro ⟨hux, hxv⟩
    refine ⟨hux, fun hEq ↦ ?_⟩
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨huv', _⟩
    · exact hxv rfl
    · exact huv huv'

private theorem neighborSet_deleteEdges_singleton_of_ne {V : Type*} {X : SimpleGraph V}
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (X.deleteEdges {s(u, v)}).neighborSet w = X.neighborSet w := by
  ext x
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · refine fun hwx ↦ ⟨hwx, fun hEq ↦ ?_⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hwu', _⟩ | ⟨hwv', _⟩
    · exact hwu hwu'
    · exact hwv hwv'

private theorem natCard_diff_singleton_of_mem {V : Type*} [Finite V] {s : Set V} {v : V}
    (hv : v ∈ s) : Nat.card (s \ {v} : Set V) = Nat.card s - 1 := by
  classical
  have hs : s.Finite := Set.toFinite s
  have hdiff : (s \ {v} : Set V).Finite := hs.sdiff
  rw [Nat.card_eq_card_finite_toFinset hs, Nat.card_eq_card_finite_toFinset hdiff]
  have hfin : hdiff.toFinset = hs.toFinset.erase v := by
    ext x
    simp [Set.Finite.mem_toFinset, and_comm]
  rw [hfin, Finset.card_erase_of_mem (hs.mem_toFinset.mpr hv)]

/-- Deleting the edge `s(u, v)` decreases the degree of its first endpoint `u` by `1`. -/
theorem vdeg_deleteEdges_singleton_left {V : Type*} [Finite V] {X : SimpleGraph V}
    {u v : V} (he : s(u, v) ∈ X.edgeSet) :
    vdeg (X.deleteEdges {s(u, v)}) u = vdeg X u - 1 := by
  rw [vdeg_def, vdeg_def, neighborSet_deleteEdges_singleton_left he]
  exact natCard_diff_singleton_of_mem (X.mem_edgeSet.mp he)

/-- Deleting the edge `s(u, v)` decreases the degree of its second endpoint `v` by `1`. -/
theorem vdeg_deleteEdges_singleton_right {V : Type*} [Finite V] {X : SimpleGraph V}
    {u v : V} (he : s(u, v) ∈ X.edgeSet) :
    vdeg (X.deleteEdges {s(u, v)}) v = vdeg X v - 1 := by
  rw [Sym2.eq_swap] at he ⊢
  exact vdeg_deleteEdges_singleton_left he

/-- Deleting the edge `s(u, v)` decreases the degree of either endpoint (`w = u` or `w = v`) by
`1`. -/
theorem vdeg_deleteEdges_singleton_of_eq {V : Type*} [Finite V] {X : SimpleGraph V}
    {u v w : V} (he : s(u, v) ∈ X.edgeSet) (hw : w = u ∨ w = v) :
    vdeg (X.deleteEdges {s(u, v)}) w = vdeg X w - 1 := by
  rcases hw with rfl | rfl
  · exact vdeg_deleteEdges_singleton_left he
  · exact vdeg_deleteEdges_singleton_right he

/-- Deleting `s(u, v)` leaves the degree of every vertex `w ∉ {u, v}` unchanged. -/
theorem vdeg_deleteEdges_singleton_of_ne {V : Type*} {X : SimpleGraph V}
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    vdeg (X.deleteEdges {s(u, v)}) w = vdeg X w := by
  rw [vdeg_def, vdeg_def, neighborSet_deleteEdges_singleton_of_ne hwu hwv]

/-- Deleting an edge `e ∈ X.edgeSet` decreases the degree of any vertex `w ∈ e` by `1`. -/
theorem vdeg_deleteEdges_singleton_of_mem {V : Type*} [Finite V] {X : SimpleGraph V}
    {e : Sym2 V} {w : V} (he : e ∈ X.edgeSet) (hw : w ∈ e) :
    vdeg (X.deleteEdges {e}) w = vdeg X w - 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mem_iff] at hw
    exact vdeg_deleteEdges_singleton_of_eq he hw

/-- Deleting an unordered pair `e` leaves the degree of any vertex `w ∉ e` unchanged. -/
theorem vdeg_deleteEdges_singleton_of_notMem {V : Type*} {X : SimpleGraph V}
    {e : Sym2 V} {w : V} (hw : w ∉ e) :
    vdeg (X.deleteEdges {e}) w = vdeg X w := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mem_iff, not_or] at hw
    exact vdeg_deleteEdges_singleton_of_ne hw.1 hw.2

/-! ### Degree-count vector -/

/-- The degree-count vector `ν(X) : ℕ →₀ ℤ` of a finite graph `X`, recording at each degree `d`
the number of vertices of degree `d`. -/
noncomputable def degCountVec {V : Type*} [Finite V] (X : SimpleGraph V) : ℕ →₀ ℤ :=
  let _ := Fintype.ofFinite V
  ∑ v : V, Finsupp.single (vdeg X v) 1

theorem degCountVec_def {V : Type*} [Fintype V] (X : SimpleGraph V) :
    degCountVec X = ∑ v : V, Finsupp.single (vdeg X v) 1 := by
  dsimp [degCountVec]
  have h : Fintype.ofFinite V = ‹Fintype V› := Subsingleton.elim _ _
  rw [h]

/-- At coordinate `d`, `degCountVec X d` counts the vertices of `X` having degree `d`. -/
theorem degCountVec_apply {V : Type*} [Finite V] (X : SimpleGraph V) (d : ℕ) :
    degCountVec X d = (Nat.card {v : V // vdeg X v = d} : ℤ) := by
  classical
  have _ := Fintype.ofFinite V
  rw [degCountVec_def, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- `Fintype` filter-cardinality formula for `degCountVec X d`. -/
theorem degCountVec_apply_fintype {V : Type*} [Fintype V] (X : SimpleGraph V) (d : ℕ) :
    degCountVec X d = ((Finset.univ.filter fun v : V ↦ vdeg X v = d).card : ℤ) := by
  rw [degCountVec_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every coordinate of `degCountVec X` is nonnegative. -/
theorem degCountVec_nonneg {V : Type*} [Finite V] (X : SimpleGraph V) (d : ℕ) :
    0 ≤ degCountVec X d := by
  rw [degCountVec_apply]
  exact Int.natCast_nonneg _

/-- Isomorphic graphs have equal degree-count vectors. -/
theorem degCountVec_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {X : SimpleGraph V} {Y : SimpleGraph W} (h : Nonempty (X ≃g Y)) :
    degCountVec X = degCountVec Y := by
  obtain ⟨e⟩ := h
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite W
  rw [degCountVec_def, degCountVec_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, vdeg_eq_of_iso]

/-! ### Endpoint-degree vector -/

/-- The endpoint-degree vector `A_X(e) : ℕ →₀ ℤ` of an unordered vertex pair `e`, equal to
`ε_{d(u)} + ε_{d(v)}` when `u ≠ v` and `0` on the diagonal. -/
noncomputable def endpointDegVec {V : Type*} (X : SimpleGraph V)
    (e : Sym2 V) : ℕ →₀ ℤ :=
  Sym2.lift ⟨fun u v ↦
    let _ := Classical.propDecidable (u ≠ v)
    if u ≠ v then Finsupp.single (vdeg X u) 1 + Finsupp.single (vdeg X v) 1 else 0,
    fun u v ↦ by
      classical
      dsimp only
      split_ifs with h1 h2 h2
      · exact add_comm _ _
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl⟩ e

theorem endpointDegVec_def {V : Type*} (X : SimpleGraph V) (e : Sym2 V) :
    endpointDegVec X e =
      Sym2.lift ⟨fun u v ↦
        let _ := Classical.propDecidable (u ≠ v)
        if u ≠ v then Finsupp.single (vdeg X u) 1 + Finsupp.single (vdeg X v) 1 else 0,
        fun u v ↦ by
          classical
          dsimp only
          split_ifs with h1 h2 h2
          · exact add_comm _ _
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rfl⟩ e :=
  rfl

@[simp]
theorem endpointDegVec_mk {V : Type*} [DecidableEq V] (X : SimpleGraph V)
    (u v : V) :
    endpointDegVec X s(u, v) =
      if u ≠ v then Finsupp.single (vdeg X u) 1 + Finsupp.single (vdeg X v) 1 else 0 := by
  classical
  dsimp [endpointDegVec]
  split_ifs <;> rfl

/-- For distinct vertices `u ≠ v`, `endpointDegVec X s(u, v)` is the sum of the standard basis
vectors at degrees `vdeg X u` and `vdeg X v`. -/
theorem endpointDegVec_mk_of_ne {V : Type*} (X : SimpleGraph V)
    {u v : V} (h : u ≠ v) :
    endpointDegVec X s(u, v) = Finsupp.single (vdeg X u) 1 + Finsupp.single (vdeg X v) 1 := by
  classical
  rw [endpointDegVec_mk]
  split_ifs
  rfl

/-- On a diagonal pair `s(u, u)`, `endpointDegVec X s(u, u)` vanishes. -/
theorem endpointDegVec_mk_self {V : Type*} (X : SimpleGraph V) (u : V) :
    endpointDegVec X s(u, u) = 0 := by
  classical
  simp

/-- Every coordinate of `endpointDegVec X e` is nonnegative. -/
theorem endpointDegVec_nonneg {V : Type*} (X : SimpleGraph V)
    (e : Sym2 V) (i : ℕ) : 0 ≤ endpointDegVec X e i := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [endpointDegVec_mk]
    split_ifs
    · rw [Finsupp.add_apply]
      have h1 : 0 ≤ Finsupp.single (vdeg X u) (1 : ℤ) i := by
        rw [Finsupp.single_apply]; split_ifs <;> omega
      have h2 : 0 ≤ Finsupp.single (vdeg X v) (1 : ℤ) i := by
        rw [Finsupp.single_apply]; split_ifs <;> omega
      omega
    · simp

/-- For any edge `e ∈ X.edgeSet`, the coordinates of `endpointDegVec X e` sum to `2`. -/
theorem endpointDegVec_sum_eq_two {V : Type*} {X : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ X.edgeSet) :
    (endpointDegVec X e).sum (fun _ c ↦ c) = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (X.mem_edgeSet.mp he).ne
    rw [endpointDegVec_mk_of_ne X huv, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp

/-- Degree-based formula for `endpointDegVec X s(u, v)` when `u ≠ v`. -/
theorem endpointDegVec_eq_of_degree {V : Type*} [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {u v : V} (h : u ≠ v) :
    endpointDegVec X s(u, v) = Finsupp.single (X.degree u) 1 + Finsupp.single (X.degree v) 1 := by
  rw [endpointDegVec_mk_of_ne X h, vdeg_eq_degree, vdeg_eq_degree]

/-! ### Shift operator and deletion identity -/

/-- The linear degree-shift operator `L : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)` defined on basis elements by
`L(ε_0) = -ε_0` and `L(ε_{i+1}) = ε_i - ε_{i+1}`. -/
noncomputable def shiftOp : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) :=
  Finsupp.liftAddHom fun i ↦
    { toFun := fun c ↦ match i with
        | 0 => -Finsupp.single 0 c
        | j + 1 => Finsupp.single j c - Finsupp.single (j + 1) c
      map_zero' := by cases i <;> simp
      map_add' := fun a b ↦ by
        cases i with
        | zero =>
          simp only [Finsupp.single_add]
          abel
        | succ j =>
          simp only [Finsupp.single_add]
          abel }

theorem shiftOp_def (z : ℕ →₀ ℤ) :
    shiftOp z = z.sum fun i c ↦ match i with
      | 0 => -Finsupp.single 0 c
      | j + 1 => Finsupp.single j c - Finsupp.single (j + 1) c :=
  rfl

@[simp]
theorem shiftOp_single_zero :
    shiftOp (Finsupp.single 0 1) = -Finsupp.single 0 1 := by
  rw [shiftOp_def, Finsupp.sum_single_index (by simp)]

@[simp]
theorem shiftOp_single_succ (i : ℕ) :
    shiftOp (Finsupp.single (i + 1) 1) = Finsupp.single i 1 - Finsupp.single (i + 1) 1 := by
  rw [shiftOp_def, Finsupp.sum_single_index (by simp)]

/-- On a positive-index basis vector `Finsupp.single i 1` (`0 < i`), `shiftOp` shifts the weight
down from `i` to `i - 1`. -/
theorem shiftOp_single_of_pos {i : ℕ} (hi : 0 < i) :
    shiftOp (Finsupp.single i 1) = Finsupp.single (i - 1) 1 - Finsupp.single i 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp

/-- Pointwise backward-difference formula `shiftOp z k = z (k + 1) - z k`. -/
theorem shiftOp_apply (z : ℕ →₀ ℤ) (k : ℕ) : shiftOp z k = z (k + 1) - z k := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add i c z _ _ ih =>
    rw [map_add, Finsupp.add_apply, ih, Finsupp.add_apply, Finsupp.add_apply]
    have hs : shiftOp (Finsupp.single i c) k =
        Finsupp.single i c (k + 1) - Finsupp.single i c k := by
      cases i with
      | zero =>
        rw [shiftOp_def, Finsupp.sum_single_index (by simp)]
        cases k with
        | zero => simp
        | succ m => simp
      | succ j =>
        rw [shiftOp_def, Finsupp.sum_single_index (by simp), Finsupp.sub_apply]
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
    rw [hs]
    omega

/-- The shift operator `shiftOp` is injective on `ℕ →₀ ℤ`. -/
theorem shiftOp_injective : Function.Injective shiftOp := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hne
  have hsup : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let k := z.support.max' hsup
  have hk_mem : k ∈ z.support := Finset.max'_mem _ hsup
  have hk_ne : z k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
  have hk1_not : k + 1 ∉ z.support := fun h ↦ by
    have hle := Finset.le_max' z.support (k + 1) h
    omega
  have hk1 : z (k + 1) = 0 := Finsupp.notMem_support_iff.mp hk1_not
  have h0 : shiftOp z k = 0 := by rw [hz, Finsupp.zero_apply]
  rw [shiftOp_apply, hk1, zero_sub] at h0
  exact hk_ne (neg_eq_zero.mp h0)

/-- Deletion identity: deleting an edge `e` from `X` changes its degree-count vector by
`shiftOp (endpointDegVec X e)`. -/
theorem degCountVec_deleteEdges_singleton {V : Type*} [Finite V]
    {X : SimpleGraph V} {e : Sym2 V} (he : e ∈ X.edgeSet) :
    degCountVec (X.deleteEdges {e}) = degCountVec X + shiftOp (endpointDegVec X e) := by
  induction e using Sym2.ind with
  | _ u v =>
    classical
    have _ := Fintype.ofFinite V
    have hadj : X.Adj u v := X.mem_edgeSet.mp he
    have huv : u ≠ v := hadj.ne
    have hdu : 0 < vdeg X u := one_le_vdeg_of_adj hadj
    have hdv : 0 < vdeg X v := one_le_vdeg_of_adj hadj.symm
    let X' := X.deleteEdges {s(u, v)}
    have hX : degCountVec X =
        Finsupp.single (vdeg X u) 1 + Finsupp.single (vdeg X v) 1 +
          ∑ w ∈ (Finset.univ.erase u).erase v, Finsupp.single (vdeg X w) 1 := by
      rw [degCountVec_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      abel
    have hX' : degCountVec X' =
        Finsupp.single (vdeg X u - 1) 1 + Finsupp.single (vdeg X v - 1) 1 +
          ∑ w ∈ (Finset.univ.erase u).erase v, Finsupp.single (vdeg X w) 1 := by
      rw [degCountVec_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        vdeg_deleteEdges_singleton_left he, vdeg_deleteEdges_singleton_right he]
      have hsum :
          ∑ w ∈ (Finset.univ.erase u).erase v, Finsupp.single (vdeg X' w) (1 : ℤ) =
            ∑ w ∈ (Finset.univ.erase u).erase v, Finsupp.single (vdeg X w) 1 := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [vdeg_deleteEdges_singleton_of_ne hwu hwv]
      rw [hsum]
      abel
    have hshift : shiftOp (endpointDegVec X s(u, v)) =
        (Finsupp.single (vdeg X u - 1) 1 - Finsupp.single (vdeg X u) 1) +
          (Finsupp.single (vdeg X v - 1) 1 - Finsupp.single (vdeg X v) 1) := by
      rw [endpointDegVec_mk_of_ne X huv, map_add,
        shiftOp_single_of_pos hdu, shiftOp_single_of_pos hdv]
    change degCountVec X' = degCountVec X + shiftOp (endpointDegVec X s(u, v))
    rw [hX', hX, hshift]
    abel

/-! ### Positive and negative part decomposition and total mass -/

/-- The coordinatewise positive part of a vector in `ℕ →₀ ℤ`. -/
noncomputable def finsuppPosPart (z : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  z.mapRange (fun c ↦ max c 0) (by simp)

/-- The coordinatewise negative part of a vector in `ℕ →₀ ℤ`. -/
noncomputable def finsuppNegPart (z : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  z.mapRange (fun c ↦ max (-c) 0) (by simp)

/-- The total mass (sum of all coordinates) of a finitely supported vector `ℕ →₀ ℤ`. -/
noncomputable def totalMass (z : ℕ →₀ ℤ) : ℤ :=
  z.sum fun _ c ↦ c

theorem finsuppPosPart_def (z : ℕ →₀ ℤ) :
    finsuppPosPart z = z.mapRange (fun c ↦ max c 0) (by simp) :=
  rfl

theorem finsuppNegPart_def (z : ℕ →₀ ℤ) :
    finsuppNegPart z = z.mapRange (fun c ↦ max (-c) 0) (by simp) :=
  rfl

@[simp]
theorem finsuppPosPart_apply (z : ℕ →₀ ℤ) (i : ℕ) :
    finsuppPosPart z i = max (z i) 0 :=
  rfl

@[simp]
theorem finsuppNegPart_apply (z : ℕ →₀ ℤ) (i : ℕ) :
    finsuppNegPart z i = max (-z i) 0 :=
  rfl

/-- Every vector `z : ℕ →₀ ℤ` decomposes as `finsuppPosPart z - finsuppNegPart z`. -/
theorem finsuppPosPart_sub_negPart (z : ℕ →₀ ℤ) :
    finsuppPosPart z - finsuppNegPart z = z := by
  ext i
  simp only [Finsupp.sub_apply, finsuppPosPart_apply, finsuppNegPart_apply]
  omega

/-- The positive and negative parts of `z : ℕ →₀ ℤ` have disjoint supports. -/
theorem finsuppPosPart_negPart_disjoint (z : ℕ →₀ ℤ) :
    Disjoint (finsuppPosPart z).support (finsuppNegPart z).support := by
  refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
  simp only [Finsupp.mem_support_iff, finsuppPosPart_apply, finsuppNegPart_apply] at h1 h2
  omega

/-- Every coordinate of `finsuppPosPart z` is nonnegative. -/
theorem finsuppPosPart_nonneg (z : ℕ →₀ ℤ) (i : ℕ) : 0 ≤ finsuppPosPart z i := by
  simp

/-- Every coordinate of `finsuppNegPart z` is nonnegative. -/
theorem finsuppNegPart_nonneg (z : ℕ →₀ ℤ) (i : ℕ) : 0 ≤ finsuppNegPart z i := by
  simp

/-- If `a` is coordinatewise nonnegative and dominates `z`, then `a` coordinatewise dominates
`finsuppPosPart z`. -/
theorem finsuppPosPart_le_of_sub_nonneg {a z : ℕ →₀ ℤ}
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, 0 ≤ a i - z i) (i : ℕ) :
    finsuppPosPart z i ≤ a i := by
  have h1 := ha i
  have h2 := h i
  rw [finsuppPosPart_apply]
  omega

theorem totalMass_def (z : ℕ →₀ ℤ) : totalMass z = z.sum fun _ c ↦ c :=
  rfl

@[simp]
theorem totalMass_zero : totalMass 0 = 0 := by
  simp [totalMass_def]

@[simp]
theorem totalMass_single (i : ℕ) (c : ℤ) : totalMass (Finsupp.single i c) = c := by
  simp [totalMass_def]

/-- `totalMass` is additive on `ℕ →₀ ℤ`. -/
theorem totalMass_add (z₁ z₂ : ℕ →₀ ℤ) :
    totalMass (z₁ + z₂) = totalMass z₁ + totalMass z₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `totalMass` preserves subtraction on `ℕ →₀ ℤ`. -/
theorem totalMass_sub (z₁ z₂ : ℕ →₀ ℤ) :
    totalMass (z₁ - z₂) = totalMass z₁ - totalMass z₂ :=
  Finsupp.sum_sub_index (fun _ _ _ ↦ rfl)

/-- `totalMass` commutes with negation on `ℕ →₀ ℤ`. -/
theorem totalMass_neg (z : ℕ →₀ ℤ) : totalMass (-z) = -totalMass z := by
  have h := totalMass_sub 0 z
  simpa using h

/-- A coordinatewise nonnegative vector in `ℕ →₀ ℤ` has nonnegative total mass. -/
theorem totalMass_nonneg {z : ℕ →₀ ℤ} (hz : ∀ i, 0 ≤ z i) : 0 ≤ totalMass z :=
  Finsupp.sum_nonneg' hz

/-- `totalMass` is monotone with respect to coordinatewise inequality on `ℕ →₀ ℤ`. -/
theorem totalMass_mono {z₁ z₂ : ℕ →₀ ℤ} (h : ∀ i, z₁ i ≤ z₂ i) :
    totalMass z₁ ≤ totalMass z₂ := by
  have hnn : 0 ≤ totalMass (z₂ - z₁) := totalMass_nonneg fun i ↦ by
    rw [Finsupp.sub_apply]
    have := h i
    omega
  rw [totalMass_sub] at hnn
  omega

/-- A coordinatewise nonnegative vector in `ℕ →₀ ℤ` has zero total mass iff it is `0`. -/
theorem totalMass_eq_zero_iff_eq_zero {z : ℕ →₀ ℤ} (hz : ∀ i, 0 ≤ z i) :
    totalMass z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, totalMass_zero]⟩
  rw [totalMass_def, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hz i)] at h0
  ext i
  by_cases hi : i ∈ z.support
  · exact h0 i hi
  · exact Finsupp.notMem_support_iff.mp hi

/-- If `z₁ ≤ z₂` coordinatewise and `totalMass z₁ = totalMass z₂`, then `z₁ = z₂`. -/
theorem totalMass_eq_iff_eq_of_le {z₁ z₂ : ℕ →₀ ℤ} (h : ∀ i, z₁ i ≤ z₂ i)
    (hm : totalMass z₁ = totalMass z₂) : z₁ = z₂ := by
  have hsub : totalMass (z₂ - z₁) = 0 := by
    rw [totalMass_sub, hm, sub_self]
  have h0 : z₂ - z₁ = 0 := (totalMass_eq_zero_iff_eq_zero fun i ↦ by
    rw [Finsupp.sub_apply]
    have := h i
    omega).mp hsub
  exact (sub_eq_zero.mp h0).symm

/-- For any edge `e ∈ X.edgeSet`, the endpoint-degree vector `endpointDegVec X e` has total mass
`2`. -/
theorem totalMass_endpointDegVec {V : Type*} {X : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ X.edgeSet) :
    totalMass (endpointDegVec X e) = 2 :=
  endpointDegVec_sum_eq_two he

private theorem eq_single_of_totalMass_eq_one {P : ℕ →₀ ℤ}
    (hnn : ∀ i, 0 ≤ P i) (hm : totalMass P = 1) :
    ∃ p : ℕ, P = Finsupp.single p 1 := by
  have hne : P ≠ 0 := fun h0 ↦ by
    rw [h0, totalMass_zero] at hm
    omega
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hp_pos : 1 ≤ P p := by
    have h0 := hnn p
    have hnz : P p ≠ 0 := Finsupp.mem_support_iff.mp hp
    omega
  have hp_le : P p ≤ 1 := by
    calc
      P p ≤ P.sum (fun _ c ↦ c) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (fun i _ ↦ hnn i) hp
      _ = 1 := hm
  have hPp : P p = 1 := by omega
  refine ⟨p, ?_⟩
  symm
  refine totalMass_eq_iff_eq_of_le (fun i ↦ ?_) ?_
  · rw [Finsupp.single_apply]
    split_ifs with hpi
    · subst hpi; omega
    · exact hnn i
  · rw [totalMass_single, hm]

/-- Two sums of two unit basis vectors in `ℕ →₀ ℤ` are equal iff their unordered index pairs
coincide. -/
theorem single_add_single_eq_single_add_single_iff {x y a b : ℕ} :
    Finsupp.single x (1 : ℤ) + Finsupp.single y 1 = Finsupp.single a 1 + Finsupp.single b 1 ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx := DFunLike.congr_fun h x
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hx
    by_cases hxa : x = a
    · subst hxa
      have hy : Finsupp.single y (1 : ℤ) = Finsupp.single b 1 := add_left_cancel h
      exact Or.inl ⟨rfl, (Finsupp.single_left_inj (by norm_num : (1 : ℤ) ≠ 0)).mp hy⟩
    · by_cases hxb : x = b
      · subst hxb
        rw [add_comm (Finsupp.single a (1 : ℤ))] at h
        have hy : Finsupp.single y (1 : ℤ) = Finsupp.single a 1 := add_left_cancel h
        exact Or.inr ⟨rfl, (Finsupp.single_left_inj (by norm_num : (1 : ℤ) ≠ 0)).mp hy⟩
      · split_ifs at hx <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-! ### Residual identity -/

/-- Residual identity for degree-count-matching edge deletions: if `G - e` and `H - e'` have
the same degree-count vector, and `G - g` and `H - h` also have the same degree-count vector,
then `A_G(g) - A_H(h) = A_G(e) - A_H(e')`. -/
theorem residual_eq_of_degCountVec_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {e g : Sym2 V} {e' h : Sym2 W}
    (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : degCountVec (G.deleteEdges {e}) = degCountVec (H.deleteEdges {e'}))
    (hg : g ∈ G.edgeSet) (hh : h ∈ H.edgeSet)
    (hgh : degCountVec (G.deleteEdges {g}) = degCountVec (H.deleteEdges {h})) :
    endpointDegVec G g - endpointDegVec H h = endpointDegVec G e - endpointDegVec H e' := by
  rw [degCountVec_deleteEdges_singleton he, degCountVec_deleteEdges_singleton he'] at hC
  rw [degCountVec_deleteEdges_singleton hg, degCountVec_deleteEdges_singleton hh] at hgh
  have hdiff :
      shiftOp (endpointDegVec G g) - shiftOp (endpointDegVec G e) =
        shiftOp (endpointDegVec H h) - shiftOp (endpointDegVec H e') := by
    calc
      shiftOp (endpointDegVec G g) - shiftOp (endpointDegVec G e)
          = (degCountVec G + shiftOp (endpointDegVec G g)) -
              (degCountVec G + shiftOp (endpointDegVec G e)) := by abel
      _ = (degCountVec H + shiftOp (endpointDegVec H h)) -
            (degCountVec H + shiftOp (endpointDegVec H e')) := by rw [hC, hgh]
      _ = shiftOp (endpointDegVec H h) - shiftOp (endpointDegVec H e') := by abel
  have hshift :
      shiftOp (endpointDegVec G g - endpointDegVec H h) =
        shiftOp (endpointDegVec G e - endpointDegVec H e') := by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp hdiff
  exact shiftOp_injective hshift

/-- Isomorphism form of `residual_eq_of_degCountVec_eq`. -/
theorem residual_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {e g : Sym2 V} {e' h : Sym2 W}
    (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : Nonempty ((G.deleteEdges {e}) ≃g (H.deleteEdges {e'})))
    (hg : g ∈ G.edgeSet) (hh : h ∈ H.edgeSet)
    (hgh : Nonempty ((G.deleteEdges {g}) ≃g (H.deleteEdges {h}))) :
    endpointDegVec G g - endpointDegVec H h = endpointDegVec G e - endpointDegVec H e' :=
  residual_eq_of_degCountVec_eq he he' (degCountVec_eq_of_iso hC) hg hh
    (degCountVec_eq_of_iso hgh)

/-- The positive and negative parts of `Q = A_G(e) - A_H(e')` have equal total mass
`r ∈ {0, 1, 2}`. -/
theorem residual_posPart_negPart_mass {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {e : Sym2 V} {e' : Sym2 W}
    (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet) :
    totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) =
      totalMass (finsuppNegPart (endpointDegVec G e - endpointDegVec H e')) ∧
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 0 ∨
      totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 1 ∨
      totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 2) := by
  let Q := endpointDegVec G e - endpointDegVec H e'
  have hQmass : totalMass Q = 0 := by
    dsimp [Q]
    rw [totalMass_sub, totalMass_endpointDegVec he, totalMass_endpointDegVec he', sub_self]
  have hmass_eq : totalMass (finsuppPosPart Q) = totalMass (finsuppNegPart Q) := by
    have hPN : finsuppPosPart Q - finsuppNegPart Q = Q := finsuppPosPart_sub_negPart Q
    have hsub := congrArg totalMass hPN
    rw [totalMass_sub, hQmass, sub_eq_zero] at hsub
    exact hsub
  have hle : ∀ i, finsuppPosPart Q i ≤ endpointDegVec G e i := by
    refine finsuppPosPart_le_of_sub_nonneg (endpointDegVec_nonneg G e) fun i ↦ ?_
    have hsub : endpointDegVec G e i - Q i = endpointDegVec H e' i := by
      dsimp [Q]
      abel
    rw [hsub]
    exact endpointDegVec_nonneg H e' i
  have hle2 : totalMass (finsuppPosPart Q) ≤ 2 := by
    calc
      totalMass (finsuppPosPart Q) ≤ totalMass (endpointDegVec G e) := totalMass_mono hle
      _ = 2 := totalMass_endpointDegVec he
  have hnn : 0 ≤ totalMass (finsuppPosPart Q) := totalMass_nonneg (finsuppPosPart_nonneg Q)
  refine ⟨hmass_eq, ?_⟩
  change totalMass (finsuppPosPart Q) = 0 ∨ totalMass (finsuppPosPart Q) = 1 ∨
    totalMass (finsuppPosPart Q) = 2
  omega

private theorem posPart_le_endpointDegVec_of_match {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {e g : Sym2 V} {e' : Sym2 W}
    (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : degCountVec (G.deleteEdges {e}) = degCountVec (H.deleteEdges {e'}))
    (hg : g ∈ G.edgeSet)
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ H.edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec (H.deleteEdges {h})) :
    ∀ i, finsuppPosPart (endpointDegVec G e - endpointDegVec H e') i ≤ endpointDegVec G g i := by
  obtain ⟨h, hh, hgh⟩ := hmatch g hg
  have hres := residual_eq_of_degCountVec_eq he he' hC hg hh hgh
  refine finsuppPosPart_le_of_sub_nonneg (endpointDegVec_nonneg G g) fun i ↦ ?_
  have hi : endpointDegVec G g i - (endpointDegVec G e - endpointDegVec H e') i =
      endpointDegVec H h i := by
    rw [← hres, Finsupp.sub_apply]
    abel
  rw [hi]
  exact endpointDegVec_nonneg H h i

/-- Residual dichotomy when every edge card of `G` has a degree-count-matching edge card in
`H`. -/
theorem residual_dichotomy {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {e : Sym2 V} {e' : Sym2 W}
    (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : degCountVec (G.deleteEdges {e}) = degCountVec (H.deleteEdges {e'}))
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ H.edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec (H.deleteEdges {h})) :
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 2 →
      ∀ g ∈ G.edgeSet,
        endpointDegVec G g = finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) ∧
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 1 →
      ∃ p : ℕ, finsuppPosPart (endpointDegVec G e - endpointDegVec H e') = Finsupp.single p 1 ∧
        ∀ u v : V, G.Adj u v → vdeg G u = p ∨ vdeg G v = p) ∧
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 0 →
      endpointDegVec G e - endpointDegVec H e' = 0) := by
  let Q := endpointDegVec G e - endpointDegVec H e'
  let P := finsuppPosPart Q
  let N := finsuppNegPart Q
  refine ⟨?_, ?_, ?_⟩
  · intro hr2 g hg
    have hle := posPart_le_endpointDegVec_of_match he he' hC hg hmatch
    symm
    refine totalMass_eq_iff_eq_of_le hle ?_
    rw [hr2, totalMass_endpointDegVec hg]
  · intro hr1
    obtain ⟨p, hp⟩ := eq_single_of_totalMass_eq_one (finsuppPosPart_nonneg Q) hr1
    refine ⟨p, hp, fun u v huv ↦ ?_⟩
    have hle := posPart_le_endpointDegVec_of_match he he' hC
      (G.mem_edgeSet.mpr huv) hmatch p
    change finsuppPosPart Q p ≤ endpointDegVec G s(u, v) p at hle
    rw [hp, Finsupp.single_eq_same, endpointDegVec_mk_of_ne G huv.ne, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hle
    by_cases hup : vdeg G u = p
    · exact Or.inl hup
    · by_cases hvp : vdeg G v = p
      · exact Or.inr hvp
      · simp only [ite_eq_right (fun h ↦ absurd h hup), ite_eq_right (fun h ↦ absurd h hvp),
          add_zero] at hle
        omega
  · intro hr0
    have hP0 : P = 0 := (totalMass_eq_zero_iff_eq_zero (finsuppPosPart_nonneg Q)).mp hr0
    have hNmass : totalMass N = 0 := by
      have hmass := (residual_posPart_negPart_mass he he').1
      change totalMass P = totalMass N at hmass
      change totalMass P = 0 at hr0
      omega
    have hN0 : N = 0 := (totalMass_eq_zero_iff_eq_zero (finsuppNegPart_nonneg Q)).mp hNmass
    have hPN : P - N = Q := finsuppPosPart_sub_negPart Q
    rw [hP0, hN0, sub_zero] at hPN
    exact hPN.symm

/-- Given `finsuppPosPart (endpointDegVec G e - endpointDegVec H e') = single a 1 + single b 1`
under all-card degree-count matching, every edge of `G` has endpoint degrees `{a, b}`. -/
theorem degree_pair_of_posPart_eq {V W : Type*} [Fintype V] [Finite W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {e : Sym2 V} {e' : Sym2 W} (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : degCountVec (G.deleteEdges {e}) = degCountVec (H.deleteEdges {e'}))
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ H.edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec (H.deleteEdges {h}))
    {a b : ℕ}
    (hP : finsuppPosPart (endpointDegVec G e - endpointDegVec H e') =
      Finsupp.single a 1 + Finsupp.single b 1)
    {u v : V} (huv : G.Adj u v) :
    (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a) := by
  have hr2 : totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 2 := by
    rw [hP, totalMass_add, totalMass_single, totalMass_single]
    rfl
  have h2 := (residual_dichotomy he he' hC hmatch).1 hr2 s(u, v) (G.mem_edgeSet.mpr huv)
  rw [endpointDegVec_eq_of_degree huv.ne, hP] at h2
  exact single_add_single_eq_single_add_single_iff.mp h2

/-- Degree-based convenience version of `residual_dichotomy` when `G` has `[Fintype V]` and
`[DecidableRel G.Adj]`. -/
theorem residual_dichotomy_degree {V W : Type*} [Fintype V] [Finite W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {e : Sym2 V} {e' : Sym2 W} (he : e ∈ G.edgeSet) (he' : e' ∈ H.edgeSet)
    (hC : degCountVec (G.deleteEdges {e}) = degCountVec (H.deleteEdges {e'}))
    (hmatch : ∀ g ∈ G.edgeSet, ∃ h ∈ H.edgeSet,
      degCountVec (G.deleteEdges {g}) = degCountVec (H.deleteEdges {h})) :
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 2 →
      ∃ a b : ℕ,
        finsuppPosPart (endpointDegVec G e - endpointDegVec H e') =
          Finsupp.single a 1 + Finsupp.single b 1 ∧
        ∀ u v : V, G.Adj u v →
          (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a)) ∧
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 1 →
      ∃ p : ℕ, finsuppPosPart (endpointDegVec G e - endpointDegVec H e') = Finsupp.single p 1 ∧
        ∀ u v : V, G.Adj u v → G.degree u = p ∨ G.degree v = p) ∧
    (totalMass (finsuppPosPart (endpointDegVec G e - endpointDegVec H e')) = 0 →
      endpointDegVec G e - endpointDegVec H e' = 0) := by
  obtain ⟨h2, h1, h0⟩ := residual_dichotomy he he' hC hmatch
  refine ⟨?_, ?_, h0⟩
  · intro hr2
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      have hP : finsuppPosPart (endpointDegVec G s(x, y) - endpointDegVec H e') =
          Finsupp.single (G.degree x) 1 + Finsupp.single (G.degree y) 1 := by
        rw [← h2 hr2 s(x, y) he, endpointDegVec_eq_of_degree hxy.ne]
      exact ⟨G.degree x, G.degree y, hP, fun u v huv ↦
        degree_pair_of_posPart_eq he he' hC hmatch hP huv⟩
  · intro hr1
    obtain ⟨p, hp, hcov⟩ := h1 hr1
    refine ⟨p, hp, fun u v huv ↦ ?_⟩
    simpa only [vdeg_eq_degree] using hcov u v huv

end Papers.arxiv_2609_02389
