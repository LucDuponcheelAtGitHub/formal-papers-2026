module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.CycleMatchingPolyRecurrence
public import Papers.arxiv_2610_05722.ForestIdentity
public import Papers.arxiv_2610_05722.PathTree

import Mathlib.Algebra.Field.GeomSum

/-!
# Large-Girth Vertex-Ratio Lower Bounds for $P_H(x, 1)$

Auxiliary path-tree cycle-counting and strong-induction vertex-ratio estimates at $t = 1$ used to
prove the large-girth spanning-forest limit in `Papers.«arxiv-2610.05722».GirthOptimality`
(`arXiv:2610.05722`, Section 1, `\label{rem:sharpness}`):
- Path-tree injection upper bound on the number of cycles of given length through a vertex $v$.
- Chain-deletion telescoping bound for $P_{H - S \cup V(P)}(x, 1) / P_{H - S}(x, 1)$ along
  induced paths.
- Geometric tail bound `sum_cycles_through_vertex_le` and strong-induction lower bound
  `large_girth_vertex_ratio_ge` on $P_H(x, 1) / P_{H - v}(x, 1)$ for graphs of maximum degree at
  most $r$ whose cycles all have length at least $g_0$.

## Main declarations

- `Papers.«arxiv-2610.05722».degree_induce_ne_le_pred`
- `Papers.«arxiv-2610.05722».induceNePairIso`
- `Papers.«arxiv-2610.05722».sum_cycles_through_vertex_le`
- `Papers.«arxiv-2610.05722».large_girth_vertex_ratio_ge`
- `Papers.«arxiv-2610.05722».witness_largeGirthRatio_cycleGraph_four`

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- lines 156–164 (`\label{rem:sharpness}`, large-girth asymptotic input):
  `Papers.«arxiv-2610.05722».sum_cycles_through_vertex_le`,
  `Papers.«arxiv-2610.05722».large_girth_vertex_ratio_ge`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

section LargeGirthRatio

private lemma card_pathTree_length_le :
    ∀ (k : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      {r : ℕ}, H.maxDegree ≤ r → ∀ v : W,
      (Finset.univ.filter fun ω : PathTreeVertex H v ↦ ω.length = k + 2).card ≤
        r * (r - 1) ^ k
  | 0, _, _, H, _, r, hΔ, v => by
    classical
    simp only [zero_add, pow_zero, mul_one]
    have hsub : (Finset.univ.filter fun ω : PathTreeVertex H v ↦ ω.length = 2) ⊆
        pathTreeChildren H v (PathTreeVertex.root H v) := fun ω hω ↦ by
      have hlen : ω.length = 2 := (Finset.mem_filter.mp hω).2
      have hne := (PathTreeVertex.ne_root_iff_two_le_length ω).mpr (by omega)
      have hp := (PathTreeVertex.eq_root_iff_length_eq_one (ω.parent hne)).mpr
        (by have := ω.length_parent hne; omega)
      refine mem_pathTreeChildren_iff.mpr ⟨ω.head, ?_⟩
      rw [PathTreeVertex.head_def, ← hp, PathTreeVertex.revSeq_parent]
      exact (List.cons_head_tail ω.ne_nil).symm
    exact (Finset.card_le_card hsub).trans
      ((card_pathTreeChildren_root H v).trans_le ((H.degree_le_maxDegree v).trans hΔ))
  | k + 1, _, _, H, _, r, hΔ, v => by
    classical
    let P_prev := Finset.univ.filter fun ξ : PathTreeVertex H v ↦ ξ.length = k + 2
    have hsub : (Finset.univ.filter fun ω : PathTreeVertex H v ↦ ω.length = k + 3) ⊆
        P_prev.biUnion (pathTreeChildren H v) := fun ω hω ↦ by
      have hlen : ω.length = k + 3 := (Finset.mem_filter.mp hω).2
      have hne := (PathTreeVertex.ne_root_iff_two_le_length ω).mpr (by omega)
      refine Finset.mem_biUnion.mpr ⟨ω.parent hne,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := ω.length_parent hne; omega⟩,
        mem_pathTreeChildren_iff.mpr ⟨ω.head, ?_⟩⟩
      rw [PathTreeVertex.head_def, PathTreeVertex.revSeq_parent]
      exact (List.cons_head_tail ω.ne_nil).symm
    calc (Finset.univ.filter fun ω : PathTreeVertex H v ↦ ω.length = k + 3).card
        ≤ ∑ ξ ∈ P_prev, (pathTreeChildren H v ξ).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ξ ∈ P_prev, (r - 1) := Finset.sum_le_sum fun ξ hξ ↦ by
          have hne := (PathTreeVertex.ne_root_iff_two_le_length ξ).mpr
            (by have := (Finset.mem_filter.mp hξ).2; omega)
          have hd := (H.degree_le_maxDegree ξ.head).trans hΔ
          exact (card_pathTreeChildren_nonroot_le H hne).trans (by omega)
      _ ≤ (r * (r - 1) ^ k) * (r - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right (r - 1) (card_pathTree_length_le k H hΔ v)
      _ = r * (r - 1) ^ (k + 1) := by rw [mul_assoc, pow_succ]

private lemma mem_chosen_walk_support {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) :
    v ∈ C.exists_ofWalk_eq.choose_spec.choose.support := by
  let c₀ := C.exists_ofWalk_eq.choose_spec.choose
  have hc₀ : c₀.IsCycle := C.exists_ofWalk_eq.choose_spec.choose_spec.1
  have hC : SimpleCycle.ofWalk c₀ hc₀ = C := C.exists_ofWalk_eq.choose_spec.choose_spec.2
  have he : C.edges = (SimpleCycle.ofWalk c₀ hc₀).edges := congrArg SimpleCycle.edges hC.symm
  rw [mem_simpleCycleVertexFinset_iff, he] at hv
  simp_rw [SimpleCycle.mem_edges_ofWalk_iff] at hv
  rwa [← c₀.mem_support_iff_exists_mem_edges_of_not_nil hc₀.not_nil] at hv

private noncomputable def rotatedCycleWalk {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) : H.Walk v v :=
  C.exists_ofWalk_eq.choose_spec.choose.rotate v (mem_chosen_walk_support C hv)

private lemma rotatedCycleWalk_isCycle {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) :
    (rotatedCycleWalk C hv).IsCycle :=
  C.exists_ofWalk_eq.choose_spec.choose_spec.1.rotate (mem_chosen_walk_support C hv)

private lemma ofWalk_rotatedCycleWalk {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) :
    SimpleCycle.ofWalk (rotatedCycleWalk C hv) (rotatedCycleWalk_isCycle C hv) = C := by
  let c₀ := C.exists_ofWalk_eq.choose_spec.choose
  have hc₀ : c₀.IsCycle := C.exists_ofWalk_eq.choose_spec.choose_spec.1
  have hC : SimpleCycle.ofWalk c₀ hc₀ = C := C.exists_ofWalk_eq.choose_spec.choose_spec.2
  exact ((SimpleCycle.ofWalk_eq_ofWalk_iff c₀ hc₀ (rotatedCycleWalk C hv)
    (rotatedCycleWalk_isCycle C hv)).mpr ⟨mem_chosen_walk_support C hv, Or.inl rfl⟩).symm.trans hC

private lemma length_rotatedCycleWalk {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) :
    (rotatedCycleWalk C hv).length = C.length := by
  have h := congrArg SimpleCycle.length (ofWalk_rotatedCycleWalk C hv)
  rwa [SimpleCycle.length_ofWalk] at h

private lemma cycle_dropLast_props {W : Type*} {H : SimpleGraph W} {v : W}
    (c : H.Walk v v) (hc : c.IsCycle) :
    c.support.dropLast = v :: c.support.tail.dropLast ∧
      c.support = c.support.dropLast ++ [v] ∧
      c.support.dropLast.Nodup ∧
      c.support.dropLast.IsChain H.Adj ∧
      c.support.tail.dropLast.Nodup ∧
      (∀ w ∈ c.support.tail.dropLast, w ≠ v) ∧
      c.support.tail.dropLast.length = c.length - 1 := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hsupp_len : c.support.length = c.length + 1 := c.length_support
  have htail_ne : c.support.tail ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_tail, hsupp_len]; omega)
  have hcons : c.support = v :: c.support.tail := by
    cases hc_eq : c with
    | nil => exact (hc.ne_nil hc_eq).elim
    | cons _ _ => rfl
  have hdl_eq : c.support.dropLast = v :: c.support.tail.dropLast := by
    nth_rw 1 [hcons]
    exact List.dropLast_cons_of_ne_nil htail_ne
  have happ : c.support = c.support.dropLast ++ [v] := by
    calc c.support
        = c.support.dropLast ++ [c.support.getLast (Walk.support_ne_nil c)] :=
          (List.dropLast_append_getLast (Walk.support_ne_nil c)).symm
      _ = c.support.dropLast ++ [v] := by rw [c.getLast_support]
  have htail_app : c.support.tail = c.support.tail.dropLast ++ [v] := by
    have h1 : v :: c.support.tail = v :: (c.support.tail.dropLast ++ [v]) :=
      hcons.symm.trans (happ.trans (by rw [hdl_eq, List.cons_append]))
    exact (List.cons.inj h1).2
  have hnd_tail : (c.support.tail.dropLast ++ [v]).Nodup := htail_app ▸ hc.support_nodup
  rw [List.nodup_append] at hnd_tail
  have hnot_v : ∀ w ∈ c.support.tail.dropLast, w ≠ v := fun w hw heq ↦
    hnd_tail.2.2 w hw v (List.mem_singleton_self v) heq
  have hnd_dl : c.support.dropLast.Nodup := by
    rw [hdl_eq, List.nodup_cons]
    exact ⟨fun hv_mem ↦ hnot_v v hv_mem rfl, hnd_tail.1⟩
  have hch_dl : c.support.dropLast.IsChain H.Adj := by
    have hch := c.isChain_adj_support
    rw [happ] at hch
    exact (List.isChain_append.mp hch).1
  have hlen : c.support.tail.dropLast.length = c.length - 1 := by
    rw [List.length_dropLast, List.length_tail, hsupp_len]; omega
  exact ⟨hdl_eq, happ, hnd_dl, hch_dl, hnd_tail.1, hnot_v, hlen⟩

private noncomputable def cycleToPathTreeVertex {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) : PathTreeVertex H v :=
  let hp := cycle_dropLast_props (rotatedCycleWalk C hv) (rotatedCycleWalk_isCycle C hv)
  ⟨(rotatedCycleWalk C hv).support.dropLast.reverse,
    List.reverse_ne_nil_iff.mpr (by rw [hp.1]; exact List.cons_ne_nil _ _),
    by rw [List.getLast?_reverse, hp.1]; rfl,
    List.nodup_reverse.mpr hp.2.2.1,
    List.isChain_reverse.mpr (hp.2.2.2.1.imp fun _ _ h ↦ h.symm)⟩

private lemma length_cycleToPathTreeVertex {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (C : SimpleCycle H) {v : W} (hv : v ∈ simpleCycleVertexFinset C) :
    (cycleToPathTreeVertex C hv).length = C.length := by
  have hp := cycle_dropLast_props (rotatedCycleWalk C hv) (rotatedCycleWalk_isCycle C hv)
  have hlenC := length_rotatedCycleWalk C hv
  have h3 := (rotatedCycleWalk_isCycle C hv).three_le_length
  rw [PathTreeVertex.length_def]
  dsimp only [cycleToPathTreeVertex]
  rw [List.length_reverse, hp.1, List.length_cons, hp.2.2.2.2.2.2, hlenC]
  omega

private lemma card_cycles_through_vertex_length_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hΔ : H.maxDegree ≤ r) (v : W) (k : ℕ) :
    (H.allSimpleCycles.filter fun C ↦
      v ∈ simpleCycleVertexFinset C ∧ C.length = k + 2).card ≤ r * (r - 1) ^ k := by
  suffices hle : (H.allSimpleCycles.filter fun C ↦
      v ∈ simpleCycleVertexFinset C ∧ C.length = k + 2).card ≤
      (Finset.univ.filter fun ω : PathTreeVertex H v ↦ ω.length = k + 2).card from
    hle.trans (card_pathTree_length_le k H hΔ v)
  refine Finset.card_le_card_of_injOn
    (fun C ↦ if hv : v ∈ simpleCycleVertexFinset C then cycleToPathTreeVertex C hv
      else PathTreeVertex.root H v)
    (fun C hC ↦ ?_) (fun C₁ h₁ C₂ h₂ heq ↦ ?_)
  · obtain ⟨_, hv, hlen⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hC)
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hv), length_cycleToPathTreeVertex, hlen]
  · obtain ⟨_, hv₁, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, hv₂, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    dsimp only at heq
    rw [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at heq
    have hrev := List.reverse_injective (congrArg PathTreeVertex.revSeq heq)
    have hp₁ :=
      (cycle_dropLast_props (rotatedCycleWalk C₁ hv₁) (rotatedCycleWalk_isCycle C₁ hv₁)).2.1
    have hp₂ :=
      (cycle_dropLast_props (rotatedCycleWalk C₂ hv₂) (rotatedCycleWalk_isCycle C₂ hv₂)).2.1
    have hsupp : (rotatedCycleWalk C₁ hv₁).support = (rotatedCycleWalk C₂ hv₂).support := by
      rw [hp₁, hp₂]; exact congrArg (· ++ [v]) hrev
    have hw_eq : rotatedCycleWalk C₁ hv₁ = rotatedCycleWalk C₂ hv₂ := Walk.ext_support hsupp
    rw [← ofWalk_rotatedCycleWalk C₁ hv₁, ← ofWalk_rotatedCycleWalk C₂ hv₂]
    congr 1

private def induceCongrIso {W : Type*} (H : SimpleGraph W) {P Q : W → Prop}
    (h : ∀ w, P w ↔ Q w) : H.induce {w : W | P w} ≃g H.induce {w : W | Q w} where
  toFun z := ⟨z.1, (h z.1).mp z.2⟩
  invFun z := ⟨z.1, (h z.1).mpr z.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def induceSdiffInsertIsoLocal {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    (S : Finset W) {u : W} (hu : u ∉ S) :
    (H.induce {w : W | w ∉ S}).induce {z : {w : W | w ∉ S} | z ≠ ⟨u, hu⟩} ≃g
      H.induce {w : W | w ∉ insert u S} where
  toFun z := ⟨z.1.1, fun h ↦ (Finset.mem_insert.mp h).elim (fun hEq ↦ z.2 (Subtype.ext hEq)) z.1.2⟩
  invFun z := ⟨⟨z.1, fun h ↦ z.2 (Finset.mem_insert_of_mem h)⟩,
    fun h ↦ z.2 ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_self u S)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def induceNeToSdiffSingletonIso {W : Type*} (H : SimpleGraph W) (v : W) :
    H.induce {w : W | w ≠ v} ≃g H.induce {w : W | w ∉ ({v} : Finset W)} :=
  induceCongrIso H fun _ ↦ Finset.notMem_singleton.symm

/-- Graph isomorphism identifying `(H - v) - u` with `H - {v, u}`. -/
def induceNePairIso {W : Type*} (H : SimpleGraph W) (v u : W) (huv : u ≠ v) :
    (H.induce {w : W | w ≠ v}).induce {z : {w : W | w ≠ v} | z ≠ ⟨u, huv⟩} ≃g
      H.induce {w : W | w ≠ v ∧ w ≠ u} where
  toFun z := ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma maxDegree_induce_le_local {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (P : W → Prop) [Fintype {w : W | P w}]
    [DecidableRel (H.induce {w : W | P w}).Adj] :
    (H.induce {w : W | P w}).maxDegree ≤ H.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans ?_ (H.degree_le_maxDegree v.1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ (H.mem_neighborFinset _ _).mpr
    (((H.induce _).mem_neighborFinset _ _).mp hu)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_sdiff_le_pred {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hΔ : H.maxDegree ≤ r)
    (S : Finset W) {v₀ u : W} (hv₀ : v₀ ∈ S) (hu : u ∉ S) (hadj : H.Adj v₀ u) :
    (H.induce {w : W | w ∉ S}).degree ⟨u, hu⟩ ≤ r - 1 := by
  have hv₀_mem : v₀ ∈ H.neighborFinset u := (H.mem_neighborFinset u v₀).mpr hadj.symm
  have hle : ((H.induce {w : W | w ∉ S}).neighborFinset ⟨u, hu⟩).card ≤
      ((H.neighborFinset u).erase v₀).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun z hz ↦ Finset.mem_erase.mpr ⟨fun heq ↦ z.2 (heq ▸ hv₀),
        (H.mem_neighborFinset u z.1).mpr (((H.induce _).mem_neighborFinset _ _).mp hz)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  rw [← card_neighborFinset_eq_degree]
  have hd : H.degree u ≤ r := (H.degree_le_maxDegree u).trans hΔ
  rw [Finset.card_erase_of_mem hv₀_mem, H.card_neighborFinset_eq_degree] at hle
  omega

/-- Deleting a neighbor `v` of `u` from a graph of maximum degree `≤ r` leaves `u` with degree at
most `r - 1`. -/
lemma degree_induce_ne_le_pred {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hΔ : H.maxDegree ≤ r)
    {v u : W} (hadj : H.Adj v u) :
    (H.induce {w : W | w ≠ v}).degree ⟨u, hadj.ne.symm⟩ ≤ r - 1 := by
  have hv_mem : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr hadj.symm
  have hle : ((H.induce {w : W | w ≠ v}).neighborFinset ⟨u, hadj.ne.symm⟩).card ≤
      ((H.neighborFinset u).erase v).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun z hz ↦ Finset.mem_erase.mpr ⟨z.2,
        (H.mem_neighborFinset u z.1).mpr (((H.induce _).mem_neighborFinset _ _).mp hz)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  rw [← card_neighborFinset_eq_degree]
  have hd : H.degree u ≤ r := (H.degree_le_maxDegree u).trans hΔ
  rw [Finset.card_erase_of_mem hv_mem, H.card_neighborFinset_eq_degree] at hle
  omega

private lemma chain_induce_sdiff_ratio_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hΔ : H.maxDegree ≤ r)
    {x Y : ℝ} (hx : (r : ℝ) + 1 ≤ x) (hY : 0 < Y)
    (hstep : ∀ S : Finset W, S.Nonempty → ∀ z : {w : W | w ∉ S},
      (H.induce {w : W | w ∉ S}).degree z ≤ r - 1 →
      Y ≤ cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 /
        cycleMatchingPoly ((H.induce {w : W | w ∉ S}).induce {w' | w' ≠ z}) x 1) :
    ∀ (l : List W) (S : Finset W) (v₀ : W),
      v₀ ∈ S → l.Nodup → (∀ w ∈ l, w ∉ S) → (v₀ :: l).IsChain H.Adj →
      cycleMatchingPoly (H.induce {w : W | w ∉ S ∪ l.toFinset}) x 1 /
        cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 ≤ (1 / Y) ^ l.length
  | [], S, _, _, _, _, _ => by
    have hiso : H.induce {w : W | w ∉ S ∪ [].toFinset} ≃g H.induce {w : W | w ∉ S} :=
      induceCongrIso H fun w ↦ by simp
    rw [cycleMatchingPoly_eq_of_iso hiso, List.length_nil, pow_zero]
    have hpos : 0 < cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 := by
      refine cycleMatchingPoly_one_pos_of_maxDegree_le _ ?_
      have h : ((H.induce {w : W | w ∉ S}).maxDegree : ℝ) ≤ r := by
        exact_mod_cast (maxDegree_induce_le_local H _).trans hΔ
      linarith
    rw [div_self hpos.ne']
  | u :: t, S, v₀, hv₀, hnd, hdisj, hch => by
    have hu : u ∉ S := hdisj u List.mem_cons_self
    obtain ⟨hadj, hch_t⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hu_t, hnd_t⟩ := List.nodup_cons.mp hnd
    have hdeg_u := degree_induce_sdiff_le_pred H hΔ S hv₀ hu hadj
    have hratio1 := hstep S ⟨v₀, hv₀⟩ ⟨u, hu⟩ hdeg_u
    rw [cycleMatchingPoly_eq_of_iso (induceSdiffInsertIsoLocal H S hu)] at hratio1
    have hpos_ins : 0 < cycleMatchingPoly (H.induce {w : W | w ∉ insert u S}) x 1 := by
      refine cycleMatchingPoly_one_pos_of_maxDegree_le _ ?_
      have h : ((H.induce {w : W | w ∉ insert u S}).maxDegree : ℝ) ≤ r := by
        exact_mod_cast (maxDegree_induce_le_local H _).trans hΔ
      linarith
    have hpos_S : 0 < cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 := by
      refine cycleMatchingPoly_one_pos_of_maxDegree_le _ ?_
      have h : ((H.induce {w : W | w ∉ S}).maxDegree : ℝ) ≤ r := by
        exact_mod_cast (maxDegree_induce_le_local H _).trans hΔ
      linarith
    have hle1 : cycleMatchingPoly (H.induce {w : W | w ∉ insert u S}) x 1 /
        cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 ≤ 1 / Y := by
      rw [div_le_div_iff₀ hpos_S hY, one_mul]
      linarith [(le_div_iff₀ hpos_ins).mp hratio1]
    have hdisj_t : ∀ w ∈ t, w ∉ insert u S := fun w hw hm ↦
      (Finset.mem_insert.mp hm).elim (fun hEq ↦ hu_t (hEq ▸ hw))
        (hdisj w (List.mem_cons_of_mem u hw))
    have hle2 := chain_induce_sdiff_ratio_le H hΔ hx hY hstep t (insert u S) u
      (Finset.mem_insert_self u S) hnd_t hdisj_t hch_t
    have hiso : H.induce {w : W | w ∉ insert u S ∪ t.toFinset} ≃g
        H.induce {w : W | w ∉ S ∪ (u :: t).toFinset} :=
      induceCongrIso H fun w ↦ by simp
    rw [cycleMatchingPoly_eq_of_iso hiso] at hle2
    calc cycleMatchingPoly (H.induce {w : W | w ∉ S ∪ (u :: t).toFinset}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1
        = (cycleMatchingPoly (H.induce {w : W | w ∉ S ∪ (u :: t).toFinset}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ∉ insert u S}) x 1) *
          (cycleMatchingPoly (H.induce {w : W | w ∉ insert u S}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1) := by
          rw [div_mul_div_cancel₀ hpos_ins.ne']
      _ ≤ (1 / Y) ^ t.length * (1 / Y) :=
          mul_le_mul hle2 hle1 (div_nonneg hpos_ins.le hpos_S.le) (pow_nonneg (by positivity) _)
      _ = (1 / Y) ^ (u :: t).length := by rw [List.length_cons, pow_succ]

/-- Geometric tail bound on the cycle-sum contribution at a vertex `v` in a graph `H` of maximum
degree at most `r` whose cycles all have length at least `g₀`. -/
theorem sum_cycles_through_vertex_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r g₀ : ℕ} (hr : 3 ≤ r) (hg₀ : 3 ≤ g₀)
    (hΔ : H.maxDegree ≤ r) (hg : ∀ C : SimpleCycle H, g₀ ≤ C.length)
    {x Y : ℝ} (hx : (r : ℝ) + 1 ≤ x) (hY : (r : ℝ) - 1 < Y)
    (hstep : ∀ S : Finset W, S.Nonempty → ∀ z : {w : W | w ∉ S},
      (H.induce {w : W | w ∉ S}).degree z ≤ r - 1 →
      Y ≤ cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 /
        cycleMatchingPoly ((H.induce {w : W | w ∉ S}).induce {w' | w' ≠ z}) x 1)
    (v : W) :
    2 * ∑ C ∈ H.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
        cycleMatchingPoly (H.induce {w : W | w ∉ simpleCycleVertexFinset C}) x 1 /
          cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 ≤
      (2 * (r : ℝ) / (Y - ((r : ℝ) - 1))) * (((r : ℝ) - 1) / Y) ^ (g₀ - 2) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hY_pos : 0 < Y := by linarith
  let qY : ℝ := ((r : ℝ) - 1) / Y
  have hqY_pos : 0 < qY := div_pos (by linarith) hY_pos
  have hqY_lt1 : qY < 1 := (div_lt_one hY_pos).mpr hY
  have hC_ratio : ∀ C ∈ H.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
      cycleMatchingPoly (H.induce {w : W | w ∉ simpleCycleVertexFinset C}) x 1 /
        cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 ≤ (1 / Y) ^ (C.length - 1) := by
    intro C hC
    have hv : v ∈ simpleCycleVertexFinset C := (Finset.mem_filter.mp hC).2
    let cw := rotatedCycleWalk C hv
    have hcw : cw.IsCycle := rotatedCycleWalk_isCycle C hv
    obtain ⟨hdl_eq, happ, _, hch_dl, hnd_tl, hnot_v, hlen_tl⟩ := cycle_dropLast_props cw hcw
    rw [hdl_eq] at hch_dl
    have hlenC : cw.length = C.length := length_rotatedCycleWalk C hv
    have hchain := chain_induce_sdiff_ratio_le H hΔ hx hY_pos hstep
      cw.support.tail.dropLast {v} v (Finset.mem_singleton_self v) hnd_tl
      (fun w hw ↦ Finset.notMem_singleton.mpr (hnot_v w hw)) hch_dl
    have heC : C.edges = (SimpleCycle.ofWalk cw hcw).edges :=
      congrArg SimpleCycle.edges (ofWalk_rotatedCycleWalk C hv).symm
    have hisoC : H.induce {w : W | w ∉ ({v} : Finset W) ∪ cw.support.tail.dropLast.toFinset} ≃g
        H.induce {w : W | w ∉ simpleCycleVertexFinset C} :=
      induceCongrIso H fun w ↦ not_congr <| by
        rw [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
          mem_simpleCycleVertexFinset_iff, heC]
        simp_rw [SimpleCycle.mem_edges_ofWalk_iff]
        rw [← cw.mem_support_iff_exists_mem_edges_of_not_nil hcw.not_nil, happ, hdl_eq]
        simp; tauto
    rw [cycleMatchingPoly_eq_of_iso hisoC, hlen_tl, hlenC,
      ← cycleMatchingPoly_eq_of_iso (induceNeToSdiffSingletonIso H v)] at hchain
    exact hchain
  set Fv := H.allSimpleCycles.filter fun C ↦ v ∈ simpleCycleVertexFinset C
  have hsum1 : ∑ C ∈ Fv,
        cycleMatchingPoly (H.induce {w : W | w ∉ simpleCycleVertexFinset C}) x 1 /
          cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 ≤
      ∑ C ∈ Fv, (1 / Y) ^ (C.length - 1) := Finset.sum_le_sum hC_ratio
  have hfib : ∑ C ∈ Fv, (1 / Y) ^ (C.length - 1) =
      ∑ d ∈ Finset.range (Fintype.card W + 1),
        ∑ C ∈ Fv.filter (fun C ↦ C.length - g₀ = d), (1 / Y) ^ (C.length - 1) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun C : SimpleCycle H ↦ C.length - g₀)
      (fun C _ ↦ Finset.mem_range.mpr (by have := C.length_le_card; omega)) _).symm
  have hd_le : ∀ d ∈ Finset.range (Fintype.card W + 1),
      ∑ C ∈ Fv.filter (fun C ↦ C.length - g₀ = d), (1 / Y) ^ (C.length - 1) ≤
        ((r : ℝ) / Y) * qY ^ (g₀ - 2) * qY ^ d := fun d _ ↦ by
    have hcongr : ∑ C ∈ Fv.filter (fun C ↦ C.length - g₀ = d), (1 / Y) ^ (C.length - 1) =
        ∑ _C ∈ Fv.filter (fun C ↦ C.length - g₀ = d), (1 / Y) ^ (g₀ - 1 + d) :=
      Finset.sum_congr rfl fun C hC ↦ by
        have h1 := hg C; have h2 := (Finset.mem_filter.mp hC).2
        congr 1; omega
    have hsub_f : Fv.filter (fun C ↦ C.length - g₀ = d) ⊆
        H.allSimpleCycles.filter (fun C ↦
          v ∈ simpleCycleVertexFinset C ∧ C.length = (g₀ - 2 + d) + 2) := fun C hC ↦ by
      obtain ⟨hFv, hd_eq⟩ := Finset.mem_filter.mp hC
      have h1 := hg C
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFv).1,
        (Finset.mem_filter.mp hFv).2, by omega⟩
    have hcard : ((Fv.filter (fun C ↦ C.length - g₀ = d)).card : ℝ) ≤
        (r : ℝ) * ((r : ℝ) - 1) ^ (g₀ - 2 + d) := by
      have hnat := (Finset.card_le_card hsub_f).trans
        (card_cycles_through_vertex_length_le H hΔ v (g₀ - 2 + d))
      calc ((Fv.filter (fun C ↦ C.length - g₀ = d)).card : ℝ)
          ≤ ((r * (r - 1) ^ (g₀ - 2 + d) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (r : ℝ) * ((r : ℝ) - 1) ^ (g₀ - 2 + d) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    calc ((Fv.filter (fun C ↦ C.length - g₀ = d)).card : ℝ) * (1 / Y) ^ (g₀ - 1 + d)
        ≤ ((r : ℝ) * ((r : ℝ) - 1) ^ (g₀ - 2 + d)) * (1 / Y) ^ (g₀ - 1 + d) :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg (by positivity) _)
      _ = ((r : ℝ) / Y) * qY ^ (g₀ - 2) * qY ^ d := by
          have hexp : g₀ - 1 + d = (g₀ - 2 + d) + 1 := by omega
          rw [hexp, pow_succ, show (r : ℝ) * ((r : ℝ) - 1) ^ (g₀ - 2 + d) *
              ((1 / Y) ^ (g₀ - 2 + d) * (1 / Y)) =
              ((r : ℝ) * (1 / Y)) * (((r : ℝ) - 1) ^ (g₀ - 2 + d) * (1 / Y) ^ (g₀ - 2 + d)) by ring,
            ← mul_pow, mul_one_div, mul_one_div, pow_add]
          dsimp [qY]; ring
  have hgeom : ∑ d ∈ Finset.range (Fintype.card W + 1), qY ^ d ≤ 1 / (1 - qY) := by
    rw [geom_sum_eq hqY_lt1.ne,
      show (qY ^ (Fintype.card W + 1) - 1) / (qY - 1) =
        (1 - qY ^ (Fintype.card W + 1)) / (1 - qY) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hqY_pos.le (Fintype.card W + 1)])
      (by linarith)
  have hsum2 : ∑ d ∈ Finset.range (Fintype.card W + 1),
        ((r : ℝ) / Y) * qY ^ (g₀ - 2) * qY ^ d ≤
      ((r : ℝ) / (Y - ((r : ℝ) - 1))) * qY ^ (g₀ - 2) := by
    rw [← Finset.mul_sum]
    calc ((r : ℝ) / Y) * qY ^ (g₀ - 2) * ∑ d ∈ Finset.range (Fintype.card W + 1), qY ^ d
        ≤ ((r : ℝ) / Y) * qY ^ (g₀ - 2) * (1 / (1 - qY)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((r : ℝ) / (Y - ((r : ℝ) - 1))) * qY ^ (g₀ - 2) := by
          have hsub_ne : Y - ((r : ℝ) - 1) ≠ 0 := by linarith
          have h1q_ne : 1 - qY ≠ 0 := by linarith
          dsimp [qY]; field_simp [hY_pos.ne', hsub_ne, h1q_ne]
  have htot := hsum1.trans (hfib.trans_le ((Finset.sum_le_sum hd_le).trans hsum2))
  calc 2 * ∑ C ∈ Fv,
          cycleMatchingPoly (H.induce {w : W | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1
      ≤ 2 * (((r : ℝ) / (Y - ((r : ℝ) - 1))) * qY ^ (g₀ - 2)) :=
        mul_le_mul_of_nonneg_left htot zero_le_two
    _ = (2 * (r : ℝ) / (Y - ((r : ℝ) - 1))) * (((r : ℝ) - 1) / Y) ^ (g₀ - 2) := by
        dsimp [qY]; ring

private lemma large_girth_vertex_ratio_ge_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → ∀ {r g₀ : ℕ}, 3 ≤ r → 3 ≤ g₀ → H.maxDegree ≤ r →
        (∀ C : SimpleCycle H, g₀ ≤ C.length) → ∀ {x Y : ℝ}, (r : ℝ) + 1 ≤ x →
        (r : ℝ) - 1 < Y →
        (2 * (r : ℝ) / (Y - ((r : ℝ) - 1))) * (((r : ℝ) - 1) / Y) ^ (g₀ - 2) ≤
          x - 2 * ((r : ℝ) - 1) / Y - Y →
        ∀ (v : W), H.degree v ≤ r - 1 →
        Y ≤ cycleMatchingPoly H x 1 / cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro W _ _ H _ hn r g₀ hr hg₀ hΔ hg x Y hx hY htail v hdeg_v
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hY_pos : 0 < Y := by linarith
    have hstep : ∀ S : Finset W, S.Nonempty → ∀ z : {w : W | w ∉ S},
        (H.induce {w : W | w ∉ S}).degree z ≤ r - 1 →
        Y ≤ cycleMatchingPoly (H.induce {w : W | w ∉ S}) x 1 /
          cycleMatchingPoly ((H.induce {w : W | w ∉ S}).induce {w' | w' ≠ z}) x 1 := by
      intro S ⟨s₀, hs₀⟩ z hz_deg
      have hlt : Fintype.card {w : W | w ∉ S} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p := fun w : W ↦ w ∉ S) (x := s₀) (by simp [hs₀])
      exact ih _ hlt (H.induce {w : W | w ∉ S}) rfl hr hg₀
        ((maxDegree_induce_le_local H _).trans hΔ)
        (fun C' ↦ by
          have hlen := length_mapSimpleCycleEmbedding (Embedding.induce {w : W | w ∉ S}) C'
          exact hlen ▸ hg (mapSimpleCycleEmbedding (Embedding.induce {w : W | w ∉ S}) C'))
        hx hY htail z hz_deg
    have hKv_pos : 0 < cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 := by
      refine cycleMatchingPoly_one_pos_of_maxDegree_le _ ?_
      have h : ((H.induce {w : W | w ≠ v}).maxDegree : ℝ) ≤ r := by
        exact_mod_cast (maxDegree_induce_le_local H _).trans hΔ
      linarith
    have hrec := cycleMatchingPoly_vertex_recurrence H v x 1
    have hdiv_eq : cycleMatchingPoly H x 1 / cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 =
        x - 2 * ∑ u ∈ H.neighborFinset v,
              cycleMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x 1 /
                cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 -
          2 * ∑ C ∈ H.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
              cycleMatchingPoly (H.induce {w : W | w ∉ simpleCycleVertexFinset C}) x 1 /
                cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 := by
      rw [hrec, mul_one]
      simp only [sub_div, mul_div_assoc]
      rw [div_self hKv_pos.ne', mul_one]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    have hN_le : 2 * ∑ u ∈ H.neighborFinset v,
          cycleMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 ≤
        2 * ((r : ℝ) - 1) / Y := by
      have hu_le : ∀ u ∈ H.neighborFinset v,
          cycleMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x 1 /
            cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 ≤ 1 / Y := fun u hu ↦ by
        have hadj : H.Adj v u := (H.mem_neighborFinset v u).mp hu
        have huv : u ≠ v := hadj.ne.symm
        have hlt : Fintype.card {w : W | w ≠ v} < n := by
          rw [← hn]; exact Fintype.card_subtype_lt (p := fun w : W ↦ w ≠ v) (x := v) (by simp)
        have hdeg_u := degree_induce_ne_le_pred H hΔ hadj
        have hrat := ih _ hlt (H.induce {w : W | w ≠ v}) rfl hr hg₀
          ((maxDegree_induce_le_local H _).trans hΔ)
          (fun C' ↦ by
            have hlen := length_mapSimpleCycleEmbedding (Embedding.induce {w : W | w ≠ v}) C'
            exact hlen ▸ hg (mapSimpleCycleEmbedding (Embedding.induce {w : W | w ≠ v}) C'))
          hx hY htail ⟨u, huv⟩ hdeg_u
        rw [cycleMatchingPoly_eq_of_iso (induceNePairIso H v u huv)] at hrat
        have hKvu_pos : 0 < cycleMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x 1 := by
          refine cycleMatchingPoly_one_pos_of_maxDegree_le _ ?_
          have h : ((H.induce {w : W | w ≠ v ∧ w ≠ u}).maxDegree : ℝ) ≤ r := by
            exact_mod_cast (maxDegree_induce_le_local H _).trans hΔ
          linarith
        rw [div_le_div_iff₀ hKv_pos hY_pos, one_mul]
        linarith [(le_div_iff₀ hKvu_pos).mp hrat]
      have hs := Finset.sum_le_sum hu_le
      rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul] at hs
      have hdeg_real : (H.degree v : ℝ) ≤ (r : ℝ) - 1 := by
        have hc : (H.degree v : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hdeg_v
        rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hc
      have h1 : (H.degree v : ℝ) * (1 / Y) ≤ ((r : ℝ) - 1) * (1 / Y) :=
        mul_le_mul_of_nonneg_right hdeg_real (by positivity)
      have h2 := hs.trans h1
      rw [mul_one_div] at h2
      rw [mul_div_assoc]; linarith
    have hC_le := (sum_cycles_through_vertex_le H hr hg₀ hΔ hg hx hY hstep v).trans htail
    rw [hdiv_eq]
    linarith

/-- Strong-induction vertex-ratio lower bound: if `H` has maximum degree at most `r` (`r ≥ 3`) and
every simple cycle of `H` has length at least `g₀` (`g₀ ≥ 3`), then at any vertex `v` with
`H.degree v ≤ r - 1` we have `Y ≤ P_H(x, 1) / P_{H - v}(x, 1)` whenever the geometric cycle tail
is bounded by `x - 2(r - 1)/Y - Y`. -/
theorem large_girth_vertex_ratio_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r g₀ : ℕ} (hr : 3 ≤ r) (hg₀ : 3 ≤ g₀)
    (hΔ : H.maxDegree ≤ r) (hg : ∀ C : SimpleCycle H, g₀ ≤ C.length)
    {x Y : ℝ} (hx : (r : ℝ) + 1 ≤ x) (hY : (r : ℝ) - 1 < Y)
    (htail : (2 * (r : ℝ) / (Y - ((r : ℝ) - 1))) * (((r : ℝ) - 1) / Y) ^ (g₀ - 2) ≤
      x - 2 * ((r : ℝ) - 1) / Y - Y)
    {v : W} (hdeg_v : H.degree v ≤ r - 1) :
    Y ≤ cycleMatchingPoly H x 1 / cycleMatchingPoly (H.induce {w : W | w ≠ v}) x 1 :=
  large_girth_vertex_ratio_ge_aux (Fintype.card W) H rfl hr hg₀ hΔ hg hx hY htail v hdeg_v

/-- Concrete witness for `large_girth_vertex_ratio_ge` on `C_4 = cycleGraph 4` (`r = 3`, `g₀ = 4`,
`x = 8`, `Y = 3`). -/
theorem witness_largeGirthRatio_cycleGraph_four :
    (3 : ℝ) ≤ cycleMatchingPoly (cycleGraph 4) 8 1 /
      cycleMatchingPoly ((cycleGraph 4).induce {w : Fin 4 | w ≠ 0}) 8 1 := by
  have hΔ : (cycleGraph 4).maxDegree ≤ 3 :=
    (cycleGraph 4).maxDegree_le_of_forall_degree_le 3 fun v ↦ by
      rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have hdeg0 : (cycleGraph 4).degree 0 ≤ 3 - 1 := by
    rw [← card_neighborFinset_eq_degree]; decide
  have hparity : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → a.1 % 2 ≠ b.1 % 2 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  have hg : ∀ C : SimpleCycle (cycleGraph 4), 4 ≤ C.length := fun C ↦ by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk]
    by_contra hlt
    have h3 := hc.three_le_length
    have hlen3 : c.length = 3 := by omega
    match c, hlen3 with
    | .cons h₁ (.cons h₂ (.cons h₃ .nil)), _ =>
      have p1 := hparity _ _ h₁; have p2 := hparity _ _ h₂; have p3 := hparity _ _ h₃; omega
  exact large_girth_vertex_ratio_ge (cycleGraph 4) (le_refl 3) (by omega : 3 ≤ 4) hΔ hg
    (by norm_num) (by norm_num) (by norm_num) hdeg0

end LargeGirthRatio

end Papers.arxiv_2610_05722
