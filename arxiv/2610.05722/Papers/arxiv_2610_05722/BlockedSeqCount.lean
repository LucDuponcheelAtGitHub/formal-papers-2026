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

public import Papers.arxiv_2610_05722.CycleMatchingPoly
public import Papers.arxiv_2610_05722.RootDefect

import Mathlib.Algebra.Field.GeomSum

/-!
# Cycle-Counting Bound for Blocked Path Extensions

Formalization of the cycle-decomposition and cycle-avoiding path counting upper bound for
blocked path extensions $\mathcal{B}_v$ from Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong,
*A sharp upper bound on the number of spanning forests of regular graphs* (`arXiv:2610.05722`),
Section 2.

## Main declarations

- **Blocked-sequence cycle bound**:
  `Papers.«arxiv-2610.05722».sum_blockedSeqs_le_sum_cycles`.
- **Explicit witness**:
  `Papers.«arxiv-2610.05722».blockedSeqs_bounds_top_fin_four`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`), Section 2:
- lines 998–1042 (`\label{lem:root-defect}`, `\label{eq:blocked-count}`):
  `Papers.«arxiv-2610.05722».sum_blockedSeqs_le_sum_cycles`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

/-! ### 1. Cycle Decomposition and Blocked-Sequence Counting -/

section BlockedSeqCount

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {u : V} (l : List V) {w : V},
      (u :: l).IsChain G.Adj → (u :: l).getLast (List.cons_ne_nil u l) = w → G.Walk u w
  | _, [], _, _, hlast => hlast ▸ Walk.nil
  | _, _ :: t, _, hch, hlast =>
    Walk.cons (List.isChain_cons_cons.mp hch).1
      (walkOfChain t (List.isChain_cons_cons.mp hch).2 (by simpa using hlast))

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {u : V} (l : List V) {w : V} (hch : (u :: l).IsChain G.Adj)
      (hlast : (u :: l).getLast (List.cons_ne_nil u l) = w),
      (walkOfChain l hch hlast).support = u :: l
  | _, [], _, _, hlast => by cases hlast; rfl
  | _, _ :: t, _, hch, hlast => by
    simp only [walkOfChain, Walk.support_cons,
      support_walkOfChain t (List.isChain_cons_cons.mp hch).2 (by simpa using hlast)]

private lemma blocked_take_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) :
    let k := β.toPath.revSeq.idxOf β.target
    β.toPath.revSeq.take (k + 1) = β.toPath.head :: (β.toPath.revSeq.take (k + 1)).tail := by
  intro k
  have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  have hne : β.toPath.revSeq.take (k + 1) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega)
  have hh : (β.toPath.revSeq.take (k + 1)).head hne = β.toPath.head := by
    simp [PathTreeVertex.head_def, List.head_take]
  exact (hh ▸ List.cons_head_tail hne).symm

private lemma blocked_take_last {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) :
    let k := β.toPath.revSeq.idxOf β.target
    (β.toPath.head :: (β.toPath.revSeq.take (k + 1)).tail).getLast (List.cons_ne_nil _ _) =
      β.target := by
  intro k
  have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  have htake : β.toPath.revSeq.take (k + 1) = β.toPath.revSeq.take k ++ [β.toPath.revSeq[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have hl : (β.toPath.head :: (β.toPath.revSeq.take (k + 1)).tail).getLast? = some β.target := by
    rw [← blocked_take_cons β, htake, List.getLast?_concat, List.getElem_idxOf hk]
  exact Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hl)

private def blockedArcWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : G.Walk β.toPath.head β.target :=
  walkOfChain (β.toPath.revSeq.take (β.toPath.revSeq.idxOf β.target + 1)).tail
    (blocked_take_cons β ▸ β.toPath.isChain.take _) (blocked_take_last β)

private lemma support_blockedArcWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) :
    (blockedArcWalk β).support = β.toPath.revSeq.take (β.toPath.revSeq.idxOf β.target + 1) := by
  rw [blockedArcWalk, support_walkOfChain, ← blocked_take_cons β]

private lemma blockedArcWalk_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : (Walk.cons β.adj_head_target.symm (blockedArcWalk β)).IsCycle := by
  let k := β.toPath.revSeq.idxOf β.target
  have hk : k < β.toPath.revSeq.length :=
    List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hnd := β.toPath.nodup
    rw [← List.take_append_drop 2 β.toPath.revSeq, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_take_iff_getElem.mpr ⟨_, by omega, List.getElem_idxOf hk⟩)
      _ β.target_mem_drop rfl
  have hsupp := support_blockedArcWalk β
  have hp : (blockedArcWalk β).IsPath :=
    Walk.IsPath.mk' (hsupp ▸ β.toPath.nodup.sublist (List.take_sublist _ _))
  refine (Walk.cons_isCycle_iff _ _).mpr ⟨hp, fun hm ↦ ?_⟩
  have heq : β.target = (blockedArcWalk β).snd := hp.eq_snd_of_mem_edges (by rwa [Sym2.eq_swap])
  have h1_lt : 1 < (blockedArcWalk β).support.length := by
    rw [hsupp, List.length_take_of_le (by omega)]; omega
  have hk_lt_s : k < (blockedArcWalk β).support.length := by
    rw [hsupp, List.length_take_of_le (by omega)]; omega
  have hsnd_eq : (blockedArcWalk β).support[1] = (blockedArcWalk β).snd :=
    (fun {a b : V} (p : G.Walk a b) (h : 1 < p.support.length) ↦ by
      cases p with | nil => simp at h | cons _ q => cases q <;> simp) _ h1_lt
  have hk_eq : (blockedArcWalk β).support[k] = β.target := by
    simp only [hsupp, List.getElem_take]; exact List.getElem_idxOf hk
  have : 1 = k := Fin.ext_iff.mp (List.nodup_iff_injective_getElem.mp hp.support_nodup
    (a₁ := ⟨1, h1_lt⟩) (a₂ := ⟨k, hk_lt_s⟩) (hsnd_eq.trans (heq.symm.trans hk_eq.symm)))
  omega

private noncomputable def cycleOfBlocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : SimpleCycle G :=
  SimpleCycle.ofWalk (Walk.cons β.adj_head_target.symm (blockedArcWalk β))
    (blockedArcWalk_isCycle β)

private noncomputable def stemOfBlocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : PathTreeVertex G v :=
  ⟨β.toPath.revSeq.drop (β.toPath.revSeq.idxOf β.target),
    List.ne_nil_of_length_pos (by
      rw [List.length_drop]
      have := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop); omega),
    by have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
       rw [List.getLast?_drop, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
       exact β.toPath.getLast_eq,
    β.toPath.nodup.sublist (List.drop_sublist _ _), β.toPath.isChain.drop _⟩

private lemma head_stemOfBlocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : (stemOfBlocked β).head = β.target := by
  have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  simp only [PathTreeVertex.head_def, stemOfBlocked, List.drop_eq_getElem_cons hk,
    List.head_cons, List.getElem_idxOf]

private lemma length_eq_stem_add_cycle_sub_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} (β : BlockedSeq G v) :
    β.length = (stemOfBlocked β).length + (cycleOfBlocked β).length - 1 := by
  have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  have hstem : (stemOfBlocked β).length =
      β.toPath.revSeq.length - β.toPath.revSeq.idxOf β.target := by
    rw [PathTreeVertex.length_def]; exact List.length_drop
  have hcyc : (cycleOfBlocked β).length = β.toPath.revSeq.idxOf β.target + 1 := by
    rw [cycleOfBlocked, SimpleCycle.length_ofWalk, Walk.length_cons]
    have hs := (blockedArcWalk β).length_support
    rw [support_blockedArcWalk, List.length_take_of_le (by omega)] at hs; omega
  rw [BlockedSeq.length_def, PathTreeVertex.length_def, hstem, hcyc]; omega

private lemma target_mem_cycleOfBlocked {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : β.target ∈ simpleCycleVertexFinset (cycleOfBlocked β) :=
  (mem_simpleCycleVertexFinset_iff _ _).mpr
    ⟨s(β.target, β.toPath.head), by simp [cycleOfBlocked], Sym2.mem_mk_left _ _⟩

private lemma card_blocked_fiber_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (C : SimpleCycle G) (ω : PathTreeVertex G v) :
    ((blockedSeqs G v).filter fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω).card ≤ 2 := by
  obtain ⟨u₀, c₀, hc₀, hC⟩ := C.exists_ofWalk_eq
  by_cases hmem : ω.head ∈ c₀.support
  · let l₀ := (c₀.rotate ω.head hmem).support.tail.dropLast ++ ω.revSeq
    let l₁ := ((c₀.rotate ω.head hmem).reverse).support.tail.dropLast ++ ω.revSeq
    have hsub : ((blockedSeqs G v).filter fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω).image
        (fun β ↦ β.toPath.revSeq) ⊆ {l₀, l₁} := fun l hl ↦ by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨_, hcyc, hstem⟩ := Finset.mem_filter.mp hβ
      have ht : β.target = ω.head := (head_stemOfBlocked β).symm.trans (congrArg _ hstem)
      obtain ⟨hw, hdir⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₀ hc₀ _ _).mp (hC.trans hcyc.symm)
      have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
      have htake_eq : ∀ (w : G.Walk β.target β.target),
          Walk.cons β.adj_head_target.symm (blockedArcWalk β) = w →
          β.toPath.revSeq.take (β.toPath.revSeq.idxOf β.target) = w.support.tail.dropLast := by
        rintro _ rfl
        simp only [Walk.support_cons, List.tail_cons, support_blockedArcWalk]
        rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
      have hrev : β.toPath.revSeq =
          β.toPath.revSeq.take (β.toPath.revSeq.idxOf β.target) ++ ω.revSeq :=
        hstem ▸ (List.take_append_drop _ _).symm
      have hrot_eq : ∀ (u₁ u₂ : V) (_ : u₁ = u₂) (hw₁ : u₁ ∈ c₀.support) (hw₂ : u₂ ∈ c₀.support),
          (c₀.rotate u₁ hw₁).support = (c₀.rotate u₂ hw₂).support ∧
            (c₀.rotate u₁ hw₁).reverse.support = (c₀.rotate u₂ hw₂).reverse.support := by
        rintro _ _ rfl _ _; exact ⟨rfl, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hdir.elim (fun heq ↦ Or.inl (by rw [hrev, htake_eq _ heq, (hrot_eq _ _ ht hw hmem).1]))
        (fun heq ↦ Or.inr (by rw [hrev, htake_eq _ heq, (hrot_eq _ _ ht hw hmem).2]))
    have hinj : Set.InjOn (fun β : BlockedSeq G v ↦ β.toPath.revSeq)
        (((blockedSeqs G v).filter fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω) : Set _) :=
      fun β₁ h₁ β₂ h₂ heq ↦ BlockedSeq.ext (PathTreeVertex.ext heq) (by
        rw [← head_stemOfBlocked β₁, ← head_stemOfBlocked β₂,
          (Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2])
    exact (Finset.card_image_of_injOn hinj).symm ▸
      (Finset.card_le_card hsub).trans Finset.card_le_two
  · refine (Nat.le_zero.mpr (Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun β hβ ↦ ?_))).trans (by norm_num)
    obtain ⟨_, hcyc, hstem⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hw, _⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₀ hc₀ _ _).mp (hC.trans hcyc.symm)
    exact hmem ((congrArg PathTreeVertex.head hstem).symm.trans (head_stemOfBlocked β) ▸ hw)

private lemma stem_tail_disjoint_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (β : BlockedSeq G v) : ∀ w ∈ (stemOfBlocked β).revSeq.tail,
      w ∉ simpleCycleVertexFinset (cycleOfBlocked β) := by
  intro w hw hmem
  have hk := List.idxOf_lt_length_of_mem (List.mem_of_mem_drop β.target_mem_drop)
  have hw_drop : w ∈ β.toPath.revSeq.drop (β.toPath.revSeq.idxOf β.target + 1) := by
    simpa [stemOfBlocked, List.drop_eq_getElem_cons hk] using hw
  obtain ⟨e, he, hwe⟩ := (mem_simpleCycleVertexFinset_iff _ _).mp hmem
  have hw_supp : w ∈ (Walk.cons β.adj_head_target.symm (blockedArcWalk β)).support := by
    induction e using Sym2.ind with | _ a b =>
      have he' : s(a, b) ∈ (Walk.cons β.adj_head_target.symm (blockedArcWalk β)).edges := by
        simpa [cycleOfBlocked] using he
      exact (Sym2.mem_iff.mp hwe).elim (fun h ↦ h ▸ Walk.fst_mem_support_of_mem_edges _ he')
        (fun h ↦ h ▸ Walk.snd_mem_support_of_mem_edges _ he')
  simp only [Walk.support_cons, List.mem_cons, support_blockedArcWalk] at hw_supp
  have hw_take : w ∈ β.toPath.revSeq.take (β.toPath.revSeq.idxOf β.target + 1) := by
    rcases hw_supp with rfl | h'
    · exact List.mem_take_iff_getElem.mpr
        ⟨β.toPath.revSeq.idxOf β.target, by omega, List.getElem_idxOf hk⟩
    · exact h'
  have hnd := β.toPath.nodup
  rw [← List.take_append_drop (β.toPath.revSeq.idxOf β.target + 1) β.toPath.revSeq,
    List.nodup_append] at hnd
  exact hnd.2.2 w hw_take w hw_drop rfl

private lemma card_cycle_avoiding_paths_le :
    ∀ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {r : ℕ}, 3 ≤ r → G.IsRegularOfDegree r → ∀ (C : SimpleCycle G) {u : V},
        u ∈ simpleCycleVertexFinset C →
        (Finset.univ.filter fun η : PathTreeVertex G u ↦
          η.length = d + 1 ∧ ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C).card ≤
          if d = 0 then 1 else (r - 2) * (r - 1) ^ (d - 1)
  | 0, _, _, _, G, _, _, _, _, _, _, _ => by
    simp only [↓reduceIte]
    exact Finset.card_le_one.mpr fun η₁ h₁ η₂ h₂ ↦
      ((PathTreeVertex.eq_root_iff_length_eq_one η₁).mpr (Finset.mem_filter.mp h₁).2.1).trans
        ((PathTreeVertex.eq_root_iff_length_eq_one η₂).mpr (Finset.mem_filter.mp h₂).2.1).symm
  | 1, _, _, _, G, _, r, hr, hreg, C, u, huC => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
    have hinc := C.card_edges_incident_of_mem ((mem_simpleCycleVertexFinset_iff C u).mp huC)
    let N_C := (G.neighborFinset u).filter (· ∈ simpleCycleVertexFinset C)
    have h2_le : 2 ≤ N_C.card := by
      have hmap : (C.edges.filter fun e ↦ u ∈ e) ⊆ N_C.image (fun w ↦ s(u, w)) := fun e he ↦ by
        obtain ⟨heC, hue⟩ := Finset.mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset u w).mpr (C.edges_subset_edgeSet heC),
            (mem_simpleCycleVertexFinset_iff C w).mpr ⟨s(u, w), heC, Sym2.mem_mk_right u w⟩⟩, rfl⟩
      exact hinc ▸ (Finset.card_le_card hmap).trans Finset.card_image_le
    have hlen2 : ∀ η : PathTreeVertex G u, η.length = 2 → η.revSeq = [η.head, u] := fun η hl ↦ by
      have hne := (PathTreeVertex.ne_root_iff_two_le_length η).mpr (by omega)
      have hp := (PathTreeVertex.eq_root_iff_length_eq_one (η.parent hne)).mpr
        (by have := η.length_parent hne; omega)
      rw [← List.cons_head_tail η.ne_nil, ← PathTreeVertex.head_def η,
        ← PathTreeVertex.revSeq_parent η hne, hp, PathTreeVertex.revSeq_root]
    have hle_sdiff : (Finset.univ.filter fun η : PathTreeVertex G u ↦
          η.length = 2 ∧ ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C).card ≤
        (G.neighborFinset u \ N_C).card :=
      Finset.card_le_card_of_injOn PathTreeVertex.head
        (fun η hη ↦ by
          obtain ⟨_, hlen, hdisj⟩ := Finset.mem_filter.mp hη
          have hrev := hlen2 η hlen
          have hadj : G.Adj u η.head := by
            have hc := η.isChain; rw [hrev, List.isChain_pair] at hc; exact hc.symm
          exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, fun hm ↦
            hdisj η.head (by simp [hrev]) (Finset.mem_filter.mp hm).2⟩)
        (fun η₁ h₁ η₂ h₂ heq ↦ PathTreeVertex.ext (by
          rw [hlen2 η₁ (Finset.mem_filter.mp h₁).2.1,
            hlen2 η₂ (Finset.mem_filter.mp h₂).2.1, heq]))
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (· ∈ simpleCycleVertexFinset C) (G.neighborFinset u))
    change (G.neighborFinset u \ N_C).card + N_C.card = (G.neighborFinset u).card at hcard_sdiff
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u] at hcard_sdiff
    exact hle_sdiff.trans (by omega)
  | d + 2, _, _, _, G, _, r, hr, hreg, C, u, huC => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    let P_prev := Finset.univ.filter fun ξ : PathTreeVertex G u ↦
      ξ.length = d + 2 ∧ ∀ w ∈ ξ.revSeq.dropLast, w ∉ simpleCycleVertexFinset C
    have hsub : (Finset.univ.filter fun η : PathTreeVertex G u ↦
          η.length = d + 3 ∧ ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C) ⊆
        P_prev.biUnion (pathTreeChildren G u) := fun η hη ↦ by
      obtain ⟨_, hlen, hdisj⟩ := Finset.mem_filter.mp hη
      have hne := (PathTreeVertex.ne_root_iff_two_le_length η).mpr (by omega)
      refine Finset.mem_biUnion.mpr ⟨η.parent hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := η.length_parent hne; omega, fun w hw ↦ hdisj w ?_⟩,
        mem_pathTreeChildren_iff.mpr ⟨η.head, by
          rw [PathTreeVertex.head_def, PathTreeVertex.revSeq_parent]
          exact (List.cons_head_tail η.ne_nil).symm⟩⟩
      have hc : η.revSeq = η.head :: (η.parent hne).revSeq := by
        rw [PathTreeVertex.head_def, PathTreeVertex.revSeq_parent]
        exact (List.cons_head_tail η.ne_nil).symm
      rw [hc, List.dropLast_cons_of_ne_nil (η.parent hne).ne_nil]; exact List.mem_cons_of_mem _ hw
    calc (Finset.univ.filter fun η : PathTreeVertex G u ↦
            η.length = d + 3 ∧ ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C).card
        ≤ ∑ ξ ∈ P_prev, (pathTreeChildren G u ξ).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ξ ∈ P_prev, (r - 1) := Finset.sum_le_sum fun ξ hξ ↦
          (card_pathTreeChildren_nonroot_le G ((PathTreeVertex.ne_root_iff_two_le_length ξ).mpr
            (by have := (Finset.mem_filter.mp hξ).2.1; omega))).trans_eq (by rw [hreg.degree_eq])
      _ ≤ ((r - 2) * (r - 1) ^ d) * (r - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          have hih := card_cycle_avoiding_paths_le (d + 1) G hr hreg C huC
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih
          exact Nat.mul_le_mul_right (r - 1) hih
      _ = (r - 2) * (r - 1) ^ (d + 1) := by rw [mul_assoc, pow_succ]

/-- Root-defect blocked-sequence cycle bound: for an `r`-regular graph `G` (`3 ≤ r`) and
`x > 2√(2(r - 1))`, summing over all vertices `v : V` gives
`∑_v ∑_{β ∈ \mathcal{B}_v} q^{\ell(\beta)} ≤ ∑_C 2 |C| q^{|C|} (1 - q) / (1 - (r - 1) q)`. -/
theorem sum_blockedSeqs_le_sum_cycles {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r)
    {x : ℝ} (hx : spectralDomainConst r < x) :
    ∑ v : V, ∑ β ∈ blockedSeqs G v, (cavityQ r x) ^ β.length ≤
      ∑ C ∈ G.allSimpleCycles,
        2 * (C.length : ℝ) * (cavityQ r x) ^ C.length *
          ((1 - cavityQ r x) / (1 - ((r : ℝ) - 1) * cavityQ r x)) := by
  classical
  let q := cavityQ r x
  have hq_pos := cavityQ_pos hr hx; have hmr_lt := mul_cavityQ_lt_one hr hx
  have hden_pos : 0 < 1 - ((r : ℝ) - 1) * q := sub_pos.mpr hmr_lt
  have hpart_C : ∑ v : V, ∑ β ∈ blockedSeqs G v, q ^ β.length =
      ∑ v : V, ∑ C ∈ G.allSimpleCycles,
        ∑ β ∈ (blockedSeqs G v).filter (fun β ↦ cycleOfBlocked β = C), q ^ β.length :=
    Finset.sum_congr rfl fun v _ ↦ (Finset.sum_fiberwise_of_maps_to (g := cycleOfBlocked)
      (fun β _ ↦ mem_allSimpleCycles G (cycleOfBlocked β)) (fun β ↦ q ^ β.length)).symm
  rw [hpart_C, Finset.sum_comm]; refine Finset.sum_le_sum fun C _ ↦ ?_
  let A (v u : V) := Finset.univ.filter fun ω : PathTreeVertex G v ↦
    ω.head = u ∧ ∀ w ∈ ω.revSeq.tail, w ∉ simpleCycleVertexFinset C
  have hv_le : ∀ v : V,
      ∑ β ∈ (blockedSeqs G v).filter (fun β ↦ cycleOfBlocked β = C), q ^ β.length ≤
        ∑ u ∈ simpleCycleVertexFinset C, ∑ d ∈ Finset.range (Fintype.card V),
          2 * q ^ (d + C.length) *
            (((A v u).filter fun ω ↦ ω.length = d + 1).card : ℝ) := fun v ↦ by
    let A_all := Finset.univ.filter fun ω : PathTreeVertex G v ↦
      ω.head ∈ simpleCycleVertexFinset C ∧ ∀ w ∈ ω.revSeq.tail, w ∉ simpleCycleVertexFinset C
    have hω_le : ∑ β ∈ (blockedSeqs G v).filter (fun β ↦ cycleOfBlocked β = C), q ^ β.length ≤
        ∑ ω ∈ A_all, 2 * q ^ ((ω.length - 1) + C.length) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := stemOfBlocked) (fun _ _ ↦ Finset.mem_univ _)]
      have hsub : ∑ ω : PathTreeVertex G v,
            ∑ β ∈ ((blockedSeqs G v).filter (fun β ↦ cycleOfBlocked β = C)).filter
              (fun β ↦ stemOfBlocked β = ω), q ^ β.length =
          ∑ ω ∈ A_all, ∑ β ∈ (blockedSeqs G v).filter
              (fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω), q ^ β.length := by
        simp_rw [Finset.filter_filter]
        refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun ω _ hnot ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Finset.sum_eq_zero fun β hβ ↦ by
          obtain ⟨_, rfl, rfl⟩ := Finset.mem_filter.mp hβ
          exact (hnot ⟨head_stemOfBlocked β ▸ target_mem_cycleOfBlocked β,
            stem_tail_disjoint_cycle β⟩).elim
      rw [hsub]; refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hcongr : ∑ β ∈ (blockedSeqs G v).filter
            (fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω), q ^ β.length =
          ∑ _β ∈ (blockedSeqs G v).filter
            (fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω),
            q ^ ((ω.length - 1) + C.length) := Finset.sum_congr rfl fun β hβ ↦ by
        obtain ⟨_, hcyc, hstem⟩ := Finset.mem_filter.mp hβ
        have hl := length_eq_stem_add_cycle_sub_one β; have := ω.one_le_length
        rw [hcyc, hstem] at hl
        rw [hl, show ω.length + C.length - 1 = (ω.length - 1) + C.length by omega]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hc2 : (((blockedSeqs G v).filter
          (fun β ↦ cycleOfBlocked β = C ∧ stemOfBlocked β = ω)).card : ℝ) ≤ 2 := by
        exact_mod_cast card_blocked_fiber_le_two C ω
      have := mul_le_mul_of_nonneg_right hc2 (pow_nonneg hq_pos.le ((ω.length - 1) + C.length))
      linarith
    refine hω_le.trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := PathTreeVertex.head)
      (fun ω hω ↦ (Finset.mem_filter.mp hω).2.1)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hAu : A_all.filter (fun ω ↦ ω.head = u) = A v u := by
      ext ω; simp only [A_all, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, ht⟩, h⟩ ↦ ⟨h, ht⟩, fun ⟨h, ht⟩ ↦ ⟨⟨h ▸ hu, ht⟩, h⟩⟩
    rw [hAu, ← Finset.sum_fiberwise_of_maps_to (g := fun ω : PathTreeVertex G v ↦ ω.length - 1)
      (t := Finset.range (Fintype.card V)) (fun ω _ ↦ Finset.mem_range.mpr (by
        have := ω.one_le_length
        have : ω.length ≤ Fintype.card V := by
          rw [PathTreeVertex.length_def]; exact ω.nodup.length_le_card
        omega))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd_eq : (A v u).filter (fun ω ↦ ω.length - 1 = d) =
        (A v u).filter (fun ω ↦ ω.length = d + 1) := by
      ext ω; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by
        have := ω.one_le_length; omega
    rw [hd_eq,
      Finset.sum_congr rfl (fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2, Nat.add_sub_cancel]),
      Finset.sum_const, nsmul_eq_mul]; ring
  have hrev_count : ∀ u ∈ simpleCycleVertexFinset C, ∀ d : ℕ,
      ∑ v : V, ((A v u).filter fun ω ↦ ω.length = d + 1).card =
        (Finset.univ.filter fun η : PathTreeVertex G u ↦
          η.length = d + 1 ∧ ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C).card :=
    fun u _ d ↦ by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p hp ↦
          ⟨p.2.revSeq.reverse, List.reverse_ne_nil_iff.mpr p.2.ne_nil, by
            have hh :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).2.1
            rw [List.getLast?_reverse, ← hh, PathTreeVertex.head_def]
            exact List.head?_eq_some_head p.2.ne_nil,
            List.nodup_reverse.mpr p.2.nodup,
            List.isChain_reverse.mpr (p.2.isChain.imp fun _ _ h ↦ h.symm)⟩)
        (fun p hp ↦ by
          obtain ⟨hA, hlen⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [PathTreeVertex.length_def] using hlen, fun w hw ↦
              (Finset.mem_filter.mp hA).2.2 w
                (by rwa [List.dropLast_reverse, List.mem_reverse] at hw)⟩)
        (fun ⟨v₁, ω₁⟩ _ ⟨v₂, ω₂⟩ _ heq ↦ by
          have hrev := List.reverse_injective (congrArg PathTreeVertex.revSeq heq)
          have hv : v₁ = v₂ := Option.some.inj (ω₁.getLast_eq.symm.trans (hrev ▸ ω₂.getLast_eq))
          subst hv; exact Sigma.ext rfl (heq_of_eq (PathTreeVertex.ext hrev)))
        (fun η hη ↦ by
          obtain ⟨_, hlen, hdl⟩ := Finset.mem_filter.mp hη
          have hlast : η.revSeq.getLast η.ne_nil = u :=
            Option.some.inj ((List.getLast?_eq_some_getLast η.ne_nil).symm.trans η.getLast_eq)
          exact ⟨⟨η.head, ⟨η.revSeq.reverse, List.reverse_ne_nil_iff.mpr η.ne_nil,
              by rw [List.getLast?_reverse, PathTreeVertex.head_def]
                 exact List.head?_eq_some_head η.ne_nil,
              List.nodup_reverse.mpr η.nodup,
              List.isChain_reverse.mpr (η.isChain.imp fun _ _ h ↦ h.symm)⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [PathTreeVertex.head_def, List.head_reverse, hlast],
                fun w hw ↦ hdl w (by simpa [List.tail_reverse] using hw)⟩,
                by simpa [PathTreeVertex.length_def] using hlen⟩⟩,
            PathTreeVertex.ext (List.reverse_reverse _)⟩)
  have hgeom : ∑ d ∈ Finset.range (Fintype.card V), 2 * q ^ (d + C.length) *
        (if d = 0 then (1 : ℝ) else ((r : ℝ) - 2) * ((r : ℝ) - 1) ^ (d - 1)) ≤
      2 * q ^ C.length * ((1 - q) / (1 - ((r : ℝ) - 1) * q)) := by
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    by_cases hN : Fintype.card V = 0
    · rw [hN, Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by positivity) (div_nonneg (by nlinarith) hden_pos.le)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN
      rw [hm, Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_add, mul_one]
      have htail : ∑ k ∈ Finset.range m,
            2 * q ^ (k + 1 + C.length) * (((r : ℝ) - 2) * ((r : ℝ) - 1) ^ k) =
          (2 * ((r : ℝ) - 2) * q * q ^ C.length) *
            ∑ k ∈ Finset.range m, (((r : ℝ) - 1) * q) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, pow_succ, mul_pow]; ring
      have hgeom_le : ∑ k ∈ Finset.range m, (((r : ℝ) - 1) * q) ^ k ≤
          1 / (1 - ((r : ℝ) - 1) * q) := by
        rw [geom_sum_eq hmr_lt.ne]
        have hpow_nn : 0 ≤ (((r : ℝ) - 1) * q) ^ m :=
          pow_nonneg (mul_nonneg (by linarith) hq_pos.le) m
        rw [show ((((r : ℝ) - 1) * q) ^ m - 1) / (((r : ℝ) - 1) * q - 1) =
          (1 - (((r : ℝ) - 1) * q) ^ m) / (1 - ((r : ℝ) - 1) * q) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      have hid : 2 * q ^ C.length +
          (2 * ((r : ℝ) - 2) * q * q ^ C.length) * (1 / (1 - ((r : ℝ) - 1) * q)) =
          2 * q ^ C.length * ((1 - q) / (1 - ((r : ℝ) - 1) * q)) := by
        have h1 : (1 : ℝ) + ((r : ℝ) - 2) * q * (1 / (1 - ((r : ℝ) - 1) * q)) =
            (1 - q) / (1 - ((r : ℝ) - 1) * q) := by
          rw [eq_div_iff hden_pos.ne', add_mul, one_mul, mul_one_div,
            div_mul_cancel₀ _ hden_pos.ne']; ring
        linear_combination 2 * q ^ C.length * h1
      rw [htail, ← hid]
      linarith [mul_le_mul_of_nonneg_left hgeom_le
        (show 0 ≤ 2 * ((r : ℝ) - 2) * q * q ^ C.length by
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hq_pos.le)
            (pow_nonneg hq_pos.le _))]
  calc ∑ v : V, ∑ β ∈ (blockedSeqs G v).filter (fun β ↦ cycleOfBlocked β = C), q ^ β.length
      ≤ ∑ v : V, ∑ u ∈ simpleCycleVertexFinset C, ∑ d ∈ Finset.range (Fintype.card V),
          2 * q ^ (d + C.length) * (((A v u).filter fun ω ↦ ω.length = d + 1).card : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ hv_le v
    _ = ∑ u ∈ simpleCycleVertexFinset C, ∑ d ∈ Finset.range (Fintype.card V),
          2 * q ^ (d + C.length) *
            ((Finset.univ.filter fun η : PathTreeVertex G u ↦
              η.length = d + 1 ∧
                ∀ w ∈ η.revSeq.dropLast, w ∉ simpleCycleVertexFinset C).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.mul_sum, ← Nat.cast_sum, hrev_count u hu d]
    _ ≤ ∑ _u ∈ simpleCycleVertexFinset C,
          2 * q ^ C.length * ((1 - q) / (1 - ((r : ℝ) - 1) * q)) := by
        refine Finset.sum_le_sum fun u hu ↦ (Finset.sum_le_sum fun d _ ↦ ?_).trans hgeom
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbd := card_cycle_avoiding_paths_le d G hr hreg C hu
        split_ifs at hbd ⊢ with hd0
        · exact_mod_cast hbd
        · calc ((Finset.univ.filter fun η : PathTreeVertex G u ↦
                  η.length = d + 1 ∧ ∀ w ∈ η.revSeq.dropLast,
                    w ∉ simpleCycleVertexFinset C).card : ℝ)
              ≤ (((r - 2) * (r - 1) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hbd
            _ = ((r : ℝ) - 2) * ((r : ℝ) - 1) ^ (d - 1) := by
                rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ r),
                  Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
    _ = 2 * (C.length : ℝ) * q ^ C.length * ((1 - q) / (1 - ((r : ℝ) - 1) * q)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_simpleCycleVertexFinset]; ring

end BlockedSeqCount

/-! ### 2. Explicit Witness on Concrete Graphs -/

section Witnesses

private lemma isRegular_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
  rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide

private lemma spectralDomainConst_three_lt_five : spectralDomainConst 3 < 5 := by
  rw [spectralDomainConst_def, Nat.cast_ofNat,
    show (2 * ((3 : ℝ) - 1) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Explicit witness of `cavityG_sub_cavityRootG_bounds` and `sum_blockedSeqs_le_sum_cycles` on
`K_4` at `x = 5`. -/
theorem blockedSeqs_bounds_top_fin_four :
    0 ≤ cavityG 3 5 - cavityRootG (⊤ : SimpleGraph (Fin 4)) 0 5 ∧
      ∑ v : Fin 4, ∑ β ∈ blockedSeqs (⊤ : SimpleGraph (Fin 4)) v, (cavityQ 3 5) ^ β.length ≤
        ∑ C ∈ (⊤ : SimpleGraph (Fin 4)).allSimpleCycles,
          2 * (C.length : ℝ) * (cavityQ 3 5) ^ C.length *
            ((1 - cavityQ 3 5) / (1 - ((3 : ℝ) - 1) * cavityQ 3 5)) :=
  ⟨(cavityG_sub_cavityRootG_bounds (⊤ : SimpleGraph (Fin 4)) 0 (le_refl 3)
      isRegular_top_fin_four spectralDomainConst_three_lt_five).1,
    sum_blockedSeqs_le_sum_cycles (⊤ : SimpleGraph (Fin 4)) (le_refl 3)
      isRegular_top_fin_four spectralDomainConst_three_lt_five⟩

end Witnesses

end Papers.arxiv_2610_05722
