module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outerplanar Temporal Graph Exploration

This module proves that every finite $K_4$-minor-free graph — and in particular every finite
outerplanar graph — has treewidth at most `2` (for `CslibFrontier`'s `SimpleGraph.treewidth`),
and derives the $O(n^{4/3} \log^{2.5} n)$ single-agent exploration theorem for always-connected
outerplanar temporal graphs (`main.tex:441-445`).

## Main results

* `Papers.arxiv_2602_19657.treewidth_le_two_of_not_isMinor_completeGraph_fin4`: every finite
  $K_4$-minor-free simple graph has treewidth at most `2`.
* `Papers.arxiv_2602_19657.treewidth_le_two_of_isOuterplanar`: every finite outerplanar simple
  graph has treewidth at most `2`.
* `Papers.arxiv_2602_19657.outerplanar_exploration`: Theorem (`main.tex:443-445`) — every
  always-connected outerplanar temporal graph on `n ≥ 2` vertices can be explored by a single agent
  in $O(n^{4/3} \log^{2.5} n)$ snapshots.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section WalkHelpers

variable {V : Type u} {G : SimpleGraph V}

/-- Every walk's support induces a connected subgraph. -/
private lemma induce_connected_of_walk {u v : V} (p : G.Walk u v) :
    (G.induce {x : V | x ∈ p.support}).Connected := by
  classical
  have : Nonempty {x : V // x ∈ p.support} := ⟨⟨u, p.start_mem_support⟩⟩
  refine SimpleGraph.Connected.mk ?_
  have hreach_u : ∀ x : {x : V // x ∈ p.support},
      (G.induce {x : V | x ∈ p.support}).Reachable ⟨u, p.start_mem_support⟩ x := by
    intro ⟨x, hx⟩
    let q := p.takeUntil x hx
    have hq_sub : ∀ y ∈ q.support, y ∈ p.support :=
      fun y hy ↦ p.support_takeUntil_subset_support hx hy
    exact ⟨q.induce {z | z ∈ p.support} hq_sub⟩
  intro x y
  exact (hreach_u x).symm.trans (hreach_u y)

/-- Removing the start vertex of a nontrivial path leaves a connected induced subgraph. -/
private lemma induce_connected_path_ne_start {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) :
    (G.induce {x : V | x ∈ p.support ∧ x ≠ u}).Connected := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj q =>
    have hne_u : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hset : {x : V | x ∈ (SimpleGraph.Walk.cons hadj q).support ∧ x ≠ u} =
        {x : V | x ∈ q.support} := by
      ext x
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | hxq, hne⟩
        · exact absurd rfl hne
        · exact hxq
      · intro hxq
        exact ⟨Or.inr hxq, fun h ↦ hne_u (h ▸ hxq)⟩
    rw [hset]
    exact induce_connected_of_walk q

/-- Removing the end vertex of a nontrivial path leaves a connected induced subgraph. -/
private lemma induce_connected_path_ne_end {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) :
    (G.induce {x : V | x ∈ p.support ∧ x ≠ v}).Connected := by
  have hrev : p.reverse.IsPath := SimpleGraph.Walk.IsPath.reverse hp
  have hset : {x : V | x ∈ p.support ∧ x ≠ v} = {x : V | x ∈ p.reverse.support ∧ x ≠ v} := by
    ext x; simp [SimpleGraph.Walk.support_reverse]
  rw [hset]
  exact induce_connected_path_ne_start hrev huv.symm

/-- The interior of a path between distinct nonadjacent vertices induces a connected subgraph. -/
private lemma induce_connected_path_interior {s t : V} {p : G.Walk s t}
    (hp : p.IsPath) (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    (G.induce {x : V | x ∈ p.support ∧ x ≠ s ∧ x ≠ t}).Connected := by
  cases p with
  | nil => exact absurd rfl hst
  | @cons _ w _ hadj q =>
    have hq_path : q.IsPath := hp.of_cons
    have hwt : w ≠ t := fun h ↦ hnadj (h ▸ hadj)
    have hne_s : s ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hset : {x : V | x ∈ (SimpleGraph.Walk.cons hadj q).support ∧ x ≠ s ∧ x ≠ t} =
        {x : V | x ∈ q.support ∧ x ≠ t} := by
      ext x
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | hxq, hxs, hxt⟩
        · exact absurd rfl hxs
        · exact ⟨hxq, hxt⟩
      · rintro ⟨hxq, hxt⟩
        exact ⟨Or.inr hxq, fun h ↦ hne_s (h ▸ hxq), hxt⟩
    rw [hset]
    exact induce_connected_path_ne_end hq_path hwt

/-- The union of two connected induced subgraphs with a common vertex is connected. -/
private lemma induce_connected_union_of_inter_nonempty {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hinter : (A ∩ B).Nonempty) :
    (G.induce (A ∪ B)).Connected := by
  obtain ⟨c, hcA, hcB⟩ := hinter
  have : Nonempty {x : V // x ∈ A ∪ B} := ⟨⟨c, Or.inl hcA⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach_c : ∀ z : {z : V // z ∈ A ∪ B},
      (G.induce (A ∪ B)).Reachable z ⟨c, Or.inl hcA⟩ := by
    intro ⟨z, hz⟩
    rcases hz with hzA | hzB
    · obtain ⟨w⟩ := hA ⟨z, hzA⟩ ⟨c, hcA⟩
      let f : G.induce A →g G.induce (A ∪ B) :=
        ⟨fun u ↦ ⟨u.val, Or.inl u.property⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
    · obtain ⟨w⟩ := hB ⟨z, hzB⟩ ⟨c, hcB⟩
      let f : G.induce B →g G.induce (A ∪ B) :=
        ⟨fun u ↦ ⟨u.val, Or.inr u.property⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
  exact (hreach_c x).trans (hreach_c y).symm

/-- Splitting a path at a vertex `a` produces two halves meeting only at `a`. -/
private lemma eq_of_mem_takeUntil_of_mem_dropUntil [DecidableEq V] {s t a x : V}
    {p : G.Walk s t} (hp : p.IsPath) (ha : a ∈ p.support)
    (h1 : x ∈ (p.takeUntil a ha).support) (h2 : x ∈ (p.dropUntil a ha).support) :
    x = a := by
  by_contra hxa
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← p.take_spec ha, SimpleGraph.Walk.support_append] at hnodup
  have htail : x ∈ (p.dropUntil a ha).support.tail := by
    rw [SimpleGraph.Walk.mem_support_iff] at h2
    exact h2.resolve_left hxa
  exact (List.nodup_append.mp hnodup).2.2 x h1 x htail rfl

/-- If `s ≠ t`, then any walk from `s` to `t` has an edge from `s` to a vertex in
`support \ {s}`. -/
private lemma exists_adj_start_in_tail {s t : V} {p : G.Walk s t}
    (hp : p.IsPath) (hst : s ≠ t) :
    ∃ y : V, y ∈ p.support ∧ y ≠ s ∧ G.Adj s y := by
  cases p with
  | nil => exact absurd rfl hst
  | @cons _ y _ hadj q =>
    exact ⟨y, by simp, hadj.ne', hadj⟩

/-- If `s ≠ t`, then any path from `s` to `t` has a vertex in `support \ {t}` adjacent to `t`. -/
private lemma exists_adj_end_in_init {s t : V} {p : G.Walk s t}
    (hp : p.IsPath) (hst : s ≠ t) :
    ∃ y : V, y ∈ p.support ∧ y ≠ t ∧ G.Adj y t := by
  obtain ⟨y, hy, hyt, hadj⟩ := exists_adj_start_in_tail hp.reverse hst.symm
  exact ⟨y, by simpa [SimpleGraph.Walk.support_reverse] using hy, hyt, hadj.symm⟩

/-- Every $3$-connected graph on at least $4$ vertices contains $K_4$ as a minor. -/
private lemma isMinor_K4_of_three_connected [Fintype V]
    (hcard : 4 ≤ Fintype.card V)
    (hconn3 : ∀ X : Finset V, X.card ≤ 2 → (G.induce (X : Set V)ᶜ).Connected) :
    SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) G := by
  classical
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · let e := (Fintype.equivFin V).symm
    let f : Fin 4 → V := fun i ↦ e (Fin.castLE hcard i)
    have hf : Function.Injective f := fun i j hij ↦
      Fin.ext (by
        have h := congrArg Fin.val (e.injective hij)
        simpa using h)
    exact SimpleGraph.IsMinor.of_injective_of_adj hf (fun _ _ hne ↦ hcomp _ _ (hf.ne hne))
  · push Not at hcomp
    obtain ⟨s, t, hst, hnadj⟩ := hcomp
    -- Apply Menger's theorem to obtain 3 internally disjoint `s`-`t` paths.
    have hmenger : ∀ (X : Finset V) (hs : s ∉ X) (ht : t ∉ X), X.card < 3 →
        (G.induce (X : Set V)ᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro X hs ht hXc
      exact (hconn3 X (by omega)) ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨P, hP_path, hP_disj⟩ :=
      (SimpleGraph.forall_reachable_induce_iff_exists_paths (G := G) (s := s) (t := t) 3).mp hmenger
    let IntP : Fin 3 → Set V := fun i ↦ {x : V | x ∈ (P i).support ∧ x ≠ s ∧ x ≠ t}
    have hInt_conn : ∀ i : Fin 3, (G.induce (IntP i)).Connected :=
      fun i ↦ induce_connected_path_interior (hP_path i) hst hnadj
    have hInt_ne : ∀ i : Fin 3, (IntP i).Nonempty := fun i ↦ by
      obtain ⟨x, hx, hxs, hxt⟩ := SimpleGraph.Walk.exists_mem_support_ne_ne hst hnadj (P i)
      exact ⟨x, hx, hxs, hxt⟩
    have hInt_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (IntP i) (IntP j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases SimpleGraph.Walk.internallyDisjoint_def.mp (hP_disj hij) x hxi.1 hxj.1 with rfl | rfl
      · exact hxi.2.1 rfl
      · exact hxi.2.2 rfl
    -- Find a shortest walk avoiding `{s, t}` from `IntP 0` to `IntP 1 ∪ IntP 2`.
    have hex_walk : ∃ L : ℕ, ∃ a ∈ IntP 0, ∃ b ∈ IntP 1 ∪ IntP 2,
        ∃ q : G.Walk a b, q.length = L ∧ ∀ v ∈ q.support, v ≠ s ∧ v ≠ t := by
      obtain ⟨a₀, ha₀⟩ := hInt_ne 0
      obtain ⟨b₀, hb₀⟩ := hInt_ne 1
      have hXcard : ({s, t} : Finset V).card ≤ 2 := Finset.card_le_two
      have ha₀' : a₀ ∈ (({s, t} : Finset V) : Set V)ᶜ := by simp [ha₀.2.1, ha₀.2.2]
      have hb₀' : b₀ ∈ (({s, t} : Finset V) : Set V)ᶜ := by simp [hb₀.2.1, hb₀.2.2]
      obtain ⟨w⟩ := hconn3 {s, t} hXcard ⟨a₀, ha₀'⟩ ⟨b₀, hb₀'⟩
      let f : G.induce (({s, t} : Finset V) : Set V)ᶜ →g G := ⟨Subtype.val, fun h ↦ h⟩
      let q : G.Walk a₀ b₀ := w.map f
      refine ⟨q.length, a₀, ha₀, b₀, Or.inl hb₀, q, rfl, fun v hv ↦ ?_⟩
      dsimp only [q] at hv
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := hv
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hu
      exact hu
    let Lmin := Nat.find hex_walk
    obtain ⟨a, ha0, b, hb12, q, hq_len, hq_avoid⟩ := Nat.find_spec hex_walk
    have hq_min : ∀ a' ∈ IntP 0, ∀ b' ∈ IntP 1 ∪ IntP 2, ∀ q' : G.Walk a' b',
        (∀ v ∈ q'.support, v ≠ s ∧ v ≠ t) → Lmin ≤ q'.length :=
      fun a' ha' b' hb' q' hq' ↦ Nat.find_min' hex_walk ⟨a', ha', b', hb', q', rfl, hq'⟩
    have hq_path : q.IsPath := by
      by_contra hnp
      have hnodup_false : ¬ q.support.Nodup := fun hnd ↦ hnp (SimpleGraph.Walk.IsPath.mk' hnd)
      have hlt : q.toPath.val.length < q.length := by
        have hsub : q.toPath.val.support.toFinset ⊆ q.support.toFinset := by
          intro v hv
          rw [List.mem_toFinset] at hv ⊢
          exact SimpleGraph.Walk.support_toPath_subset_support q hv
        have hc1 : q.toPath.val.support.length = q.toPath.val.support.toFinset.card :=
          (List.toFinset_card_of_nodup q.toPath.2.support_nodup).symm
        have hc2 : q.toPath.val.support.toFinset.card ≤ q.support.toFinset.card :=
          Finset.card_le_card hsub
        have hc3 : q.support.toFinset.card < q.support.length := by
          rw [List.card_toFinset]
          have hsubl := List.dedup_sublist q.support
          rcases lt_or_eq_of_le hsubl.length_le with h | h
          · exact h
          · exfalso
            have heq := hsubl.eq_of_length h
            exact hnodup_false (heq ▸ List.nodup_dedup q.support)
        have hl1 := SimpleGraph.Walk.length_support q.toPath.val
        have hl2 := SimpleGraph.Walk.length_support q
        omega
      have havoid' : ∀ v ∈ q.toPath.val.support, v ≠ s ∧ v ≠ t :=
        fun v hv ↦ hq_avoid v (SimpleGraph.Walk.support_toPath_subset_support q hv)
      have hge := hq_min a ha0 b hb12 q.toPath.val havoid'
      omega
    have hq_no_int0 : ∀ x ∈ q.support, x ≠ a → x ∉ IntP 0 := by
      intro x hx hxa hx0
      let q' := q.dropUntil x hx
      have hq'_lt : q'.length < q.length := by
        have htake := q.take_spec hx
        have hlen := congrArg SimpleGraph.Walk.length htake
        rw [SimpleGraph.Walk.length_append] at hlen
        have hpos : 0 < (q.takeUntil x hx).length := by
          by_contra h0
          have h0' : (q.takeUntil x hx).length = 0 := by omega
          exact hxa (SimpleGraph.Walk.eq_of_length_eq_zero h0').symm
        dsimp only [q']
        omega
      have havoid' : ∀ v ∈ q'.support, v ≠ s ∧ v ≠ t :=
        fun v hv ↦ hq_avoid v (SimpleGraph.Walk.support_dropUntil_subset_support q hx hv)
      have hge := hq_min x hx0 b hb12 q' havoid'
      omega
    have hq_no_int12 : ∀ x ∈ q.support, x ≠ b → x ∉ IntP 1 ∪ IntP 2 := by
      intro x hx hxb hx12
      let q' := q.takeUntil x hx
      have hq'_lt : q'.length < q.length := by
        have htake := q.take_spec hx
        have hlen := congrArg SimpleGraph.Walk.length htake
        rw [SimpleGraph.Walk.length_append] at hlen
        have hpos : 0 < (q.dropUntil x hx).length := by
          by_contra h0
          have h0' : (q.dropUntil x hx).length = 0 := by omega
          exact hxb (SimpleGraph.Walk.eq_of_length_eq_zero h0')
        dsimp only [q']
        omega
      have havoid' : ∀ v ∈ q'.support, v ≠ s ∧ v ≠ t :=
        fun v hv ↦ hq_avoid v (SimpleGraph.Walk.support_takeUntil_subset_support q hx hv)
      have hge := hq_min a ha0 x hx12 q' havoid'
      omega
    have hab : a ≠ b := by
      intro h; subst h
      rcases hb12 with hb1 | hb2
      · exact Set.disjoint_left.mp (hInt_disj 0 1 (by decide)) ha0 hb1
      · exact Set.disjoint_left.mp (hInt_disj 0 2 (by decide)) ha0 hb2
    -- Relabel the two paths `P 1`, `P 2` so that `b ∈ IntP idx1` and `idx2` is the third path.
    obtain ⟨idx1, idx2, h01, h02, h12, hb1⟩ :
        ∃ idx1 idx2 : Fin 3, (0 : Fin 3) ≠ idx1 ∧ (0 : Fin 3) ≠ idx2 ∧ idx1 ≠ idx2 ∧
          b ∈ IntP idx1 := by
      rcases hb12 with hb1 | hb2
      · exact ⟨1, 2, by decide, by decide, by decide, hb1⟩
      · exact ⟨2, 1, by decide, by decide, by decide, hb2⟩
    -- Build the 4 pairwise-disjoint connected branch sets of `K_4`.
    let p0L := (P 0).takeUntil a ha0.1
    let p0R := (P 0).dropUntil a ha0.1
    have hp0L_path : p0L.IsPath := (hP_path 0).takeUntil ha0.1
    have hp0R_path : p0R.IsPath := (hP_path 0).dropUntil ha0.1
    let B : Fin 4 → Set V := fun i ↦
      match i with
      | ⟨0, _⟩ => {x : V | x ∈ (P idx2).support ∧ x ≠ t}
      | ⟨1, _⟩ => {x : V | x ∈ p0R.support ∧ x ≠ a}
      | ⟨2, _⟩ => {x : V | x ∈ p0L.support ∧ x ≠ s}
      | ⟨3, _⟩ => IntP idx1 ∪ {x : V | x ∈ q.support ∧ x ≠ a}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · -- Nonemptiness of each branch set.
      intro i; fin_cases i
      · exact ⟨s, (P idx2).start_mem_support, hst⟩
      · exact ⟨t, p0R.end_mem_support, ha0.2.2.symm⟩
      · exact ⟨a, p0L.end_mem_support, ha0.2.1⟩
      · exact ⟨b, Or.inl hb1⟩
    · -- Connectivity of each branch set.
      intro i; fin_cases i
      · exact induce_connected_path_ne_end (hP_path idx2) hst
      · exact induce_connected_path_ne_start hp0R_path ha0.2.2
      · exact induce_connected_path_ne_start hp0L_path ha0.2.1.symm
      · exact induce_connected_union_of_inter_nonempty (hInt_conn idx1)
          (induce_connected_path_ne_start hq_path hab) ⟨b, hb1, q.end_mem_support, hab.symm⟩
    · -- Pairwise disjointness of the 4 branch sets.
      have h0_sub : ∀ x ∈ B 0, x = s ∨ x ∈ IntP idx2 := by
        intro x ⟨hx, hxt⟩
        by_cases hxs : x = s
        · exact Or.inl hxs
        · exact Or.inr ⟨hx, hxs, hxt⟩
      have h1_sub : ∀ x ∈ B 1, x = t ∨ x ∈ IntP 0 := by
        intro x ⟨hx, hxa⟩
        have hx0 : x ∈ (P 0).support :=
          SimpleGraph.Walk.support_dropUntil_subset_support (P 0) ha0.1 hx
        by_cases hxt : x = t
        · exact Or.inl hxt
        · refine Or.inr ⟨hx0, fun hxs ↦ ?_, hxt⟩
          have hxL : x ∈ ((P 0).takeUntil a ha0.1).support := by
            rw [hxs]; exact ((P 0).takeUntil a ha0.1).start_mem_support
          have heq := eq_of_mem_takeUntil_of_mem_dropUntil (hP_path 0) ha0.1 hxL hx
          exact ha0.2.1 (hxs.symm.trans heq).symm
      have h2_sub : ∀ x ∈ B 2, x ∈ IntP 0 := by
        intro x ⟨hx, hxs⟩
        have hx0 : x ∈ (P 0).support :=
          SimpleGraph.Walk.support_takeUntil_subset_support (P 0) ha0.1 hx
        refine ⟨hx0, hxs, fun hxt ↦ ?_⟩
        have hxR : x ∈ ((P 0).dropUntil a ha0.1).support := by
          rw [hxt]; exact ((P 0).dropUntil a ha0.1).end_mem_support
        have heq := eq_of_mem_takeUntil_of_mem_dropUntil (hP_path 0) ha0.1 hx hxR
        exact ha0.2.2 (hxt.symm.trans heq).symm
      have h12_disj : Disjoint (B 1) (B 2) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx1.2 (eq_of_mem_takeUntil_of_mem_dropUntil (hP_path 0) ha0.1 hx2.1 hx1.1)
      have h3_no_s : s ∉ B 3 := by
        rintro (hx | ⟨hx, _⟩)
        · exact hx.2.1 rfl
        · exact (hq_avoid s hx).1 rfl
      have h3_no_t : t ∉ B 3 := by
        rintro (hx | ⟨hx, _⟩)
        · exact hx.2.2 rfl
        · exact (hq_avoid t hx).2 rfl
      have h3_no_int0 : Disjoint (B 3) (IntP 0) := by
        rw [Set.disjoint_left]
        rintro x (hx1 | ⟨hxq, hxa⟩) hx0
        · exact Set.disjoint_left.mp (hInt_disj idx1 0 h01.symm) hx1 hx0
        · exact hq_no_int0 x hxq hxa hx0
      have h3_no_int2 : Disjoint (B 3) (IntP idx2) := by
        rw [Set.disjoint_left]
        rintro x (hx1 | ⟨hxq, _⟩) hx2
        · exact Set.disjoint_left.mp (hInt_disj idx1 idx2 h12) hx1 hx2
        · have hxb : x ≠ b := fun h ↦
            Set.disjoint_left.mp (hInt_disj idx1 idx2 h12) hb1 (h ▸ hx2)
          have hmem12 : x ∈ IntP 1 ∪ IntP 2 := by
            fin_cases idx2
            · exact absurd rfl h02
            · exact Or.inl hx2
            · exact Or.inr hx2
          exact hq_no_int12 x hxq hxb hmem12
      intro i j hij
      fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
      · -- B 0 vs B 1
        rw [Set.disjoint_left]; intro x hx0 hx1
        rcases h0_sub x hx0 with rfl | hx0'
        · rcases h1_sub x hx1 with hst' | h0'
          · exact hst hst'
          · exact h0'.2.1 rfl
        · rcases h1_sub x hx1 with rfl | h0'
          · exact hx0'.2.2 rfl
          · exact Set.disjoint_left.mp (hInt_disj idx2 0 h02.symm) hx0' h0'
      · -- B 0 vs B 2
        rw [Set.disjoint_left]; intro x hx0 hx2
        have hx2' := h2_sub x hx2
        rcases h0_sub x hx0 with rfl | hx0'
        · exact hx2'.2.1 rfl
        · exact Set.disjoint_left.mp (hInt_disj idx2 0 h02.symm) hx0' hx2'
      · -- B 0 vs B 3
        rw [Set.disjoint_left]; intro x hx0 hx3
        rcases h0_sub x hx0 with rfl | hx0'
        · exact h3_no_s hx3
        · exact Set.disjoint_left.mp h3_no_int2 hx3 hx0'
      · -- B 1 vs B 0
        rw [Set.disjoint_left]; intro x hx1 hx0
        rcases h0_sub x hx0 with rfl | hx0'
        · rcases h1_sub x hx1 with hst' | h0'
          · exact hst hst'
          · exact h0'.2.1 rfl
        · rcases h1_sub x hx1 with rfl | h0'
          · exact hx0'.2.2 rfl
          · exact Set.disjoint_left.mp (hInt_disj idx2 0 h02.symm) hx0' h0'
      · exact h12_disj
      · -- B 1 vs B 3
        rw [Set.disjoint_left]; intro x hx1 hx3
        rcases h1_sub x hx1 with rfl | h0'
        · exact h3_no_t hx3
        · exact Set.disjoint_left.mp h3_no_int0 hx3 h0'
      · -- B 2 vs B 0
        rw [Set.disjoint_left]; intro x hx2 hx0
        have hx2' := h2_sub x hx2
        rcases h0_sub x hx0 with rfl | hx0'
        · exact hx2'.2.1 rfl
        · exact Set.disjoint_left.mp (hInt_disj idx2 0 h02.symm) hx0' hx2'
      · exact h12_disj.symm
      · exact (Set.disjoint_left.mpr fun x hx2 hx3 ↦
          Set.disjoint_left.mp h3_no_int0 hx3 (h2_sub x hx2))
      · -- B 3 vs B 0
        rw [Set.disjoint_left]; intro x hx3 hx0
        rcases h0_sub x hx0 with rfl | hx0'
        · exact h3_no_s hx3
        · exact Set.disjoint_left.mp h3_no_int2 hx3 hx0'
      · -- B 3 vs B 1
        rw [Set.disjoint_left]; intro x hx3 hx1
        rcases h1_sub x hx1 with rfl | h0'
        · exact h3_no_t hx3
        · exact Set.disjoint_left.mp h3_no_int0 hx3 h0'
      · exact Set.disjoint_left.mpr fun x hx3 hx2 ↦
          Set.disjoint_left.mp h3_no_int0 hx3 (h2_sub x hx2)
    · -- All 6 cross-edges of `K_4`.
      have h01_edge : ∃ x ∈ B 0, ∃ y ∈ B 1, G.Adj x y := by
        obtain ⟨x, hx, hxt, hadj⟩ := exists_adj_end_in_init (hP_path idx2) hst
        exact ⟨x, ⟨hx, hxt⟩, t, ⟨p0R.end_mem_support, ha0.2.2.symm⟩, hadj⟩
      have h02_edge : ∃ x ∈ B 0, ∃ y ∈ B 2, G.Adj x y := by
        obtain ⟨y, hy, hys, hadj⟩ := exists_adj_start_in_tail hp0L_path ha0.2.1.symm
        exact ⟨s, ⟨(P idx2).start_mem_support, hst⟩, y, ⟨hy, hys⟩, hadj⟩
      have h03_edge : ∃ x ∈ B 0, ∃ y ∈ B 3, G.Adj x y := by
        obtain ⟨y, hy, hys, hadj⟩ := exists_adj_start_in_tail (hP_path idx1) hst
        have hyt : y ≠ t := fun h ↦ hnadj (h ▸ hadj)
        exact ⟨s, ⟨(P idx2).start_mem_support, hst⟩, y, Or.inl ⟨hy, hys, hyt⟩, hadj⟩
      have h12_edge : ∃ x ∈ B 1, ∃ y ∈ B 2, G.Adj x y := by
        obtain ⟨x, hx, hxa, hadj⟩ := exists_adj_start_in_tail hp0R_path ha0.2.2
        exact ⟨x, ⟨hx, hxa⟩, a, ⟨p0L.end_mem_support, ha0.2.1⟩, hadj.symm⟩
      have h13_edge : ∃ x ∈ B 1, ∃ y ∈ B 3, G.Adj x y := by
        obtain ⟨y, hy, hyt, hadj⟩ := exists_adj_end_in_init (hP_path idx1) hst
        have hys : y ≠ s := fun h ↦ hnadj (h ▸ hadj)
        exact ⟨t, ⟨p0R.end_mem_support, ha0.2.2.symm⟩, y, Or.inl ⟨hy, hys, hyt⟩, hadj.symm⟩
      have h23_edge : ∃ x ∈ B 2, ∃ y ∈ B 3, G.Adj x y := by
        obtain ⟨y, hy, hya, hadj⟩ := exists_adj_start_in_tail hq_path hab
        exact ⟨a, ⟨p0L.end_mem_support, ha0.2.1⟩, y, Or.inr ⟨hy, hya⟩, hadj⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
      · exact h01_edge
      · exact h02_edge
      · exact h03_edge
      · obtain ⟨x, hx, y, hy, h⟩ := h01_edge; exact ⟨y, hy, x, hx, h.symm⟩
      · exact h12_edge
      · exact h13_edge
      · obtain ⟨x, hx, y, hy, h⟩ := h02_edge; exact ⟨y, hy, x, hx, h.symm⟩
      · obtain ⟨x, hx, y, hy, h⟩ := h12_edge; exact ⟨y, hy, x, hx, h.symm⟩
      · exact h23_edge
      · obtain ⟨x, hx, y, hy, h⟩ := h03_edge; exact ⟨y, hy, x, hx, h.symm⟩
      · obtain ⟨x, hx, y, hy, h⟩ := h13_edge; exact ⟨y, hy, x, hx, h.symm⟩
      · obtain ⟨x, hx, y, hy, h⟩ := h23_edge; exact ⟨y, hy, x, hx, h.symm⟩

end WalkHelpers

section DiracDegreeTwo

variable {V : Type u}

/-- Adding one edge `u ~ v` to the induced subgraph `G[A ∪ {u, v}]` produces a minor of `G`
whenever there is a connected set `K` disjoint from `A ∪ {u, v}` adjacent to both `u` and `v`. -/
private lemma isMinor_induce_add_edge [DecidableEq V] {G : SimpleGraph V} {A K : Finset V} {u v : V}
    (huv : u ≠ v) (hK_conn : (G.induce (K : Set V)).Connected)
    (hK_disj : Disjoint K (A ∪ {u, v}))
    (huK : ∃ b₁ ∈ K, G.Adj u b₁) (hvK : ∃ b₂ ∈ K, G.Adj v b₂) :
    let W := {w : V // w ∈ A ∪ {u, v}}
    let G₁ : SimpleGraph W :=
      { Adj := fun a b ↦ G.Adj a.val b.val ∨
          (a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u)
        symm := ⟨fun _ _ h ↦ by
          rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl hG.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun a h ↦ by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.loopless.irrefl a.val h
          · exact huv (h1.symm.trans h2)
          · exact huv (h2.symm.trans h1)⟩ }
    SimpleGraph.IsMinor G₁ G := by
  classical
  intro W G₁
  let M : W → Set V := fun w ↦ if w.val = u then insert u (K : Set V) else {w.val}
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w.val = u
    · simp [M, hw]
    · simp [M, hw]
  · intro w
    by_cases hw : w.val = u
    · have hMw : M w = insert u (K : Set V) := by simp [M, hw]
      rw [hMw]
      obtain ⟨b₁, hb₁K, hadj⟩ := huK
      have : Nonempty {x : V // x ∈ insert u (K : Set V)} := ⟨⟨u, Set.mem_insert u _⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      have hreach_u : ∀ z : {x : V // x ∈ insert u (K : Set V)},
          (G.induce (insert u (K : Set V))).Reachable z ⟨u, Set.mem_insert u _⟩ := by
        intro ⟨z, hz⟩
        rcases Set.mem_insert_iff.mp hz with rfl | hzK
        · exact SimpleGraph.Reachable.refl _
        · obtain ⟨p⟩ := hK_conn ⟨z, hzK⟩ ⟨b₁, hb₁K⟩
          let f : G.induce (K : Set V) →g G.induce (insert u (K : Set V)) :=
            ⟨fun x ↦ ⟨x.val, Or.inr x.property⟩, fun h ↦ h⟩
          have hp1 : (G.induce (insert u (K : Set V))).Reachable
              ⟨z, Or.inr hzK⟩ ⟨b₁, Or.inr hb₁K⟩ := ⟨p.map f⟩
          have hp2 : (G.induce (insert u (K : Set V))).Adj
              ⟨b₁, Or.inr hb₁K⟩ ⟨u, Set.mem_insert u _⟩ := hadj.symm
          exact hp1.trans hp2.reachable
      exact (hreach_u x).trans (hreach_u y).symm
    · have hMw : M w = {w.val} := by simp [M, hw]
      rw [hMw]
      have : Nonempty {x : V // x ∈ ({w.val} : Set V)} := ⟨⟨w.val, rfl⟩⟩
      refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
      have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
      subst hxy; exact SimpleGraph.Reachable.refl _
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases h1 : w₁.val = u <;> by_cases h2 : w₂.val = u
    · exact hne (Subtype.ext (h1.trans h2.symm))
    · simp only [M, h1, h2, ite_true, ite_false, Set.mem_insert_iff, Finset.mem_coe,
        Set.mem_singleton_iff] at hx1 hx2
      subst hx2
      rcases hx1 with h | hK
      · exact h2 h
      · exact Finset.disjoint_left.mp hK_disj hK w₂.property
    · simp only [M, h1, h2, ite_true, ite_false, Set.mem_insert_iff, Finset.mem_coe,
        Set.mem_singleton_iff] at hx1 hx2
      subst hx1
      rcases hx2 with h | hK
      · exact h1 h
      · exact Finset.disjoint_left.mp hK_disj hK w₁.property
    · simp only [M, h1, h2, ite_false, Set.mem_singleton_iff] at hx1 hx2
      exact hne (Subtype.ext (hx1.symm.trans hx2))
  · intro a b hab
    rcases hab with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨a.val, ?_, b.val, ?_, hG⟩
      · by_cases h : a.val = u <;> simp [M, h]
      · by_cases h : b.val = u <;> simp [M, h]
    · obtain ⟨b₂, hb₂K, hadj⟩ := hvK
      refine ⟨b₂, ?_, v, ?_, hadj.symm⟩
      · simp [M, ha, hb₂K]
      · simp [M, hb, huv.symm]
    · obtain ⟨b₂, hb₂K, hadj⟩ := hvK
      refine ⟨v, ?_, b₂, ?_, hadj⟩
      · simp [M, ha, huv.symm]
      · simp [M, hb, hb₂K]

/-- Dirac's theorem with a forbidden edge: every $K_4$-minor-free graph on at least $3$ vertices
with an edge `x ~ y` contains a vertex `a ∉ {x, y}` of degree at most `2`. -/
private lemma exists_deg_le_two_ne_edge :
    ∀ n : ℕ, 3 ≤ n →
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = n →
        ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) H →
        ∀ x y : W, H.Adj x y →
        ∃ a : W, a ≠ x ∧ a ≠ y ∧ H.degree a ≤ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn W _ H _ hcard hno x y hxy
    classical
    by_cases h3 : n = 3
    · -- Base case `|W| = 3`: the third vertex has degree `≤ 2`.
      have hcard_xy : ({x, y} : Finset W).card = 2 := Finset.card_pair hxy.ne
      have hne_sdiff : (Finset.univ \ ({x, y} : Finset W)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ ({x, y} : Finset W) := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, hcard, hcard_xy] at hle
        omega
      obtain ⟨a, ha⟩ := hne_sdiff
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at ha
      have hdeg : H.degree a ≤ 2 := by
        have hlt := H.degree_lt_card_verts a
        omega
      exact ⟨a, ha.1, ha.2, hdeg⟩
    · -- Inductive step `4 ≤ n`.
      have hn4 : 4 ≤ n := by omega
      have hsep_ex : ∃ k : ℕ, k ≤ 2 ∧
          ∃ X : Finset W, X.card = k ∧ ¬ (H.induce (X : Set W)ᶜ).Connected := by
        by_contra hall
        push Not at hall
        apply hno
        refine isMinor_K4_of_three_connected (by omega) fun X hXc ↦ hall X.card hXc X rfl
      let k := Nat.find hsep_ex
      obtain ⟨hk2, X, hXcard, hXdisconn⟩ := Nat.find_spec hsep_ex
      have hk_min : ∀ Y : Finset W, Y.card < k → (H.induce (Y : Set W)ᶜ).Connected := by
        intro Y hYc
        by_contra hnc
        exact Nat.find_min hsep_ex hYc ⟨by omega, Y, rfl, hnc⟩
      -- Pick a connected component `A` of `H[Xᶜ]` disjoint from `{x, y}` and another component `K`.
      have hXc_ne : Nonempty {w : W // w ∈ (X : Set W)ᶜ} := by
        have hpos : 0 < (Finset.univ \ X).card := by
          have : (Finset.univ \ X).card = Fintype.card W - X.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩⟩
      have hnot_pre : ¬ (H.induce (X : Set W)ᶜ).Preconnected :=
        fun hpre ↦ hXdisconn ⟨hpre⟩
      obtain ⟨u₁, u₂, hu12⟩ : ∃ u₁ u₂ : {w : W // w ∈ (X : Set W)ᶜ},
          ¬ (H.induce (X : Set W)ᶜ).Reachable u₁ u₂ := by
        by_contra hall; push Not at hall; exact hnot_pre hall
      let compOf : {w : W // w ∈ (X : Set W)ᶜ} → Finset W := fun u ↦
        Finset.univ.filter fun w ↦
          ∃ hw : w ∈ (X : Set W)ᶜ, (H.induce (X : Set W)ᶜ).Reachable u ⟨w, hw⟩
      have hcomp_props : ∀ u : {w : W // w ∈ (X : Set W)ᶜ},
          u.val ∈ compOf u ∧ Disjoint (compOf u) X ∧
          (H.induce (compOf u : Set W)).Connected ∧
          ∀ a ∈ compOf u, ∀ w : W, H.Adj a w → w ∈ compOf u ∨ w ∈ X := by
        intro u
        have hu_mem : u.val ∈ compOf u := by
          simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨u.property, SimpleGraph.Reachable.refl u⟩
        refine ⟨hu_mem, ?_, ?_, ?_⟩
        · refine Finset.disjoint_left.mpr fun w hw hx ↦ ?_
          simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact hw.1 hx
        · have : Nonempty {w : W // w ∈ (compOf u : Set W)} := ⟨⟨u.val, hu_mem⟩⟩
          refine SimpleGraph.Connected.mk fun a b ↦ ?_
          have hreach : ∀ z : {w : W // w ∈ (compOf u : Set W)},
              (H.induce (compOf u : Set W)).Reachable ⟨u.val, hu_mem⟩ z := by
            intro ⟨z, hz⟩
            simp only [Finset.mem_coe, compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            obtain ⟨hzX, ⟨p⟩⟩ := hz
            refine ⟨(p.map (SimpleGraph.Embedding.induce (X : Set W)ᶜ).toHom).induce
              (compOf u : Set W) ?_⟩
            intro v hv
            simp only [SimpleGraph.Walk.support_map, List.mem_map] at hv
            obtain ⟨v', hv', rfl⟩ := hv
            simp only [Finset.mem_coe, compOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨v'.property, ⟨p.takeUntil v' hv'⟩⟩
          exact (hreach a).symm.trans (hreach b)
        · intro a ha w hadj
          simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨haX, hru⟩ := ha
          by_cases hwX : w ∈ X
          · exact Or.inr hwX
          · left
            simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hwX, hru.trans (SimpleGraph.Adj.reachable (show (H.induce (X : Set W)ᶜ).Adj
              ⟨a, haX⟩ ⟨w, hwX⟩ from hadj))⟩
      have hcomp_disj : Disjoint (compOf u₁) (compOf u₂) := by
        refine Finset.disjoint_left.mpr fun w h1 h2 ↦ ?_
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨hwX, hr1⟩ := h1
        obtain ⟨_, hr2⟩ := h2
        exact hu12 (hr1.trans hr2.symm)
      -- `{x, y}` cannot meet both `compOf u₁` and `compOf u₂` since `H.Adj x y`.
      have hxy_not_both : ¬ ((x ∈ compOf u₁ ∨ y ∈ compOf u₁) ∧
        (x ∈ compOf u₂ ∨ y ∈ compOf u₂)) := by
        rintro ⟨h1, h2⟩
        have hstep : ∀ a ∈ compOf u₁, ∀ b ∈ compOf u₂, ¬ H.Adj a b := by
          intro a ha b hb hab
          rcases (hcomp_props u₁).2.2.2 a ha b hab with hb1 | hbX
          · exact Finset.disjoint_left.mp hcomp_disj hb1 hb
          · exact Finset.disjoint_left.mp (hcomp_props u₂).2.1 hb hbX
        rcases h1 with hx1 | hy1 <;> rcases h2 with hx2 | hy2
        · exact Finset.disjoint_left.mp hcomp_disj hx1 hx2
        · exact hstep x hx1 y hy2 hxy
        · exact hstep y hy1 x hx2 hxy.symm
        · exact Finset.disjoint_left.mp hcomp_disj hy1 hy2
      obtain ⟨A, K, hA_ne, hK_ne, hA_disj_X, hK_disj_X, hA_disj_K, hA_conn, hK_conn,
          hA_bdry, hK_bdry, hxA, hyA⟩ :
          ∃ A K : Finset W, A.Nonempty ∧ K.Nonempty ∧
            Disjoint A X ∧ Disjoint K X ∧ Disjoint A K ∧
            (H.induce (A : Set W)).Connected ∧ (H.induce (K : Set W)).Connected ∧
            (∀ a ∈ A, ∀ w : W, H.Adj a w → w ∈ A ∪ X) ∧
            (∀ b ∈ K, ∀ w : W, H.Adj b w → w ∈ K ∪ X) ∧
            x ∉ A ∧ y ∉ A := by
        by_cases h1 : x ∈ compOf u₁ ∨ y ∈ compOf u₁
        · have h2 : x ∉ compOf u₂ ∧ y ∉ compOf u₂ := by
            push Not at hxy_not_both; exact hxy_not_both h1
          exact ⟨compOf u₂, compOf u₁, ⟨u₂.val, (hcomp_props u₂).1⟩, ⟨u₁.val, (hcomp_props u₁).1⟩,
            (hcomp_props u₂).2.1, (hcomp_props u₁).2.1, hcomp_disj.symm,
            (hcomp_props u₂).2.2.1, (hcomp_props u₁).2.2.1,
            fun a ha w hw ↦ Finset.mem_union.mpr ((hcomp_props u₂).2.2.2 a ha w hw),
            fun b hb w hw ↦ Finset.mem_union.mpr ((hcomp_props u₁).2.2.2 b hb w hw), h2.1, h2.2⟩
        · push Not at h1
          exact ⟨compOf u₁, compOf u₂, ⟨u₁.val, (hcomp_props u₁).1⟩, ⟨u₂.val, (hcomp_props u₂).1⟩,
            (hcomp_props u₁).2.1, (hcomp_props u₂).2.1, hcomp_disj,
            (hcomp_props u₁).2.2.1, (hcomp_props u₂).2.2.1,
            fun a ha w hw ↦ Finset.mem_union.mpr ((hcomp_props u₁).2.2.2 a ha w hw),
            fun b hb w hw ↦ Finset.mem_union.mpr ((hcomp_props u₂).2.2.2 b hb w hw), h1.1, h1.2⟩
      -- Case split on the minimal separator size `k ∈ {0, 1, 2}`.
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with hk0 | hk1 | hk2'
      · -- `k = 0`: `X = ∅`, `A` is an isolated connected component.
        have hXempty : X = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hXempty
        by_cases hA2 : A.card ≤ 2
        · obtain ⟨a, haA⟩ := hA_ne
          refine ⟨a, fun h ↦ hxA (h ▸ haA), fun h ↦ hyA (h ▸ haA), ?_⟩
          have hsub : H.neighborFinset a ⊆ A.erase a := by
            intro w hw
            have hadj := (SimpleGraph.mem_neighborFinset H a w).mp hw
            have hwA := hA_bdry a haA w hadj
            simp only [Finset.union_empty] at hwA
            exact Finset.mem_erase.mpr ⟨hadj.ne', hwA⟩
          have := (Finset.card_le_card hsub).trans (Finset.card_erase_le)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at this
          have hcard_er : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem haA
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, hcard_er] at hle
          omega
        · -- `3 ≤ A.card < n`: apply IH to `H.induce A`.
          have hA_lt : A.card < n := by
            obtain ⟨b, hbK⟩ := hK_ne
            have hle := Finset.card_le_card (Finset.subset_univ (insert b A))
            rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hA_disj_K hbK),
              Finset.card_univ, hcard] at hle
            omega
          obtain ⟨a₀, ha₀⟩ := hA_ne
          obtain ⟨a₁, ha₁, hne01⟩ : ∃ a₁ ∈ A, a₁ ≠ a₀ := by
            have hpos : 0 < (A.erase a₀).card := by
              rw [Finset.card_erase_of_mem ha₀]; omega
            obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hpos
            exact ⟨a₁, (Finset.mem_erase.mp ha₁).2, (Finset.mem_erase.mp ha₁).1⟩
          obtain ⟨p⟩ := hA_conn ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩
          obtain ⟨v₁, hadj_v1⟩ : ∃ v₁ : {w : W // w ∈ (A : Set W)},
              (H.induce (A : Set W)).Adj ⟨a₀, ha₀⟩ v₁ := by
            cases p with
            | nil => exact absurd rfl hne01
            | @cons _ v₁ _ hadj _ => exact ⟨v₁, hadj⟩
          have hcardA : Fintype.card {w : W // w ∈ (A : Set W)} = A.card := by simp
          have hnoA : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4))
              (H.induce (A : Set W)) :=
            fun hm ↦ hno (hm.trans (SimpleGraph.isMinor_induce H _))
          obtain ⟨a, _, _, hdegA⟩ :=
            ih A.card hA_lt (by omega) (H.induce (A : Set W)) hcardA hnoA ⟨a₀, ha₀⟩ v₁ hadj_v1
          have hdeg_eq : H.degree a.val = (H.induce (A : Set W)).degree a := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) ?_ ?_ ?_
            · have hadj := (SimpleGraph.mem_neighborFinset H a.val w).mp hw
              simpa using hA_bdry a.val a.property w hadj
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              exact hw
            · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
            · intro b hb
              rw [SimpleGraph.mem_neighborFinset] at hb
              exact ⟨b.val, (SimpleGraph.mem_neighborFinset H a.val b.val).mpr hb, rfl⟩
          refine ⟨a.val, fun h ↦ hxA (h ▸ a.property), fun h ↦ hyA (h ▸ a.property), ?_⟩
          omega
      · -- `k = 1`: `X = {z}`.
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
        by_cases hA1 : A.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
          refine ⟨a, fun h ↦ hxA (h ▸ Finset.mem_singleton_self a),
            fun h ↦ hyA (h ▸ Finset.mem_singleton_self a), ?_⟩
          have hsub : H.neighborFinset a ⊆ {z} := by
            intro w hw
            have hadj := (SimpleGraph.mem_neighborFinset H a w).mp hw
            have hw' := hA_bdry a (Finset.mem_singleton_self a) w hadj
            simp only [Finset.mem_union, Finset.mem_singleton] at hw'
            rcases hw' with hwa | hwz
            · exact absurd (hwa ▸ hadj) (H.loopless.irrefl a)
            · exact Finset.mem_singleton.mpr hwz
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
          omega
        · -- `2 ≤ A.card`: `G` is connected (`k = 1` minimal), so `z` has a neighbor `a₀ ∈ A`.
          have hA2 : 2 ≤ A.card := by have := hA_ne.card_pos; omega
          have hGconn : H.Connected := by
            have h0 := hk_min ∅ (by simp; omega)
            have : Nonempty W := ⟨z⟩
            refine SimpleGraph.Connected.mk fun u v ↦ ?_
            obtain ⟨p⟩ := h0 ⟨u, by simp⟩ ⟨v, by simp⟩
            exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
          obtain ⟨a₀, ha₀A, hz_adj⟩ : ∃ a₀ ∈ A, H.Adj z a₀ := by
            obtain ⟨a₁, ha₁A⟩ := hA_ne
            obtain ⟨b₁, hb₁K⟩ := hK_ne
            obtain ⟨p⟩ := hGconn a₁ b₁
            -- Walk from `A` to `K` must exit `A` via `z`.
            have hex_notA : ∃ w ∈ p.support, w ∉ A :=
              ⟨b₁, p.end_mem_support, Finset.disjoint_right.mp hA_disj_K hb₁K⟩
            have hstep : ∀ {u v : W} (q : H.Walk u v), u ∈ A → v ∉ A →
                ∃ a ∈ A, H.Adj z a := by
              intro u v q
              induction q with
              | nil => intro hu hnu; exact absurd hu hnu
              | @cons u' w' v' hadj q' ihq =>
                intro hu' hnv'
                by_cases hw' : w' ∈ A
                · exact ihq hw' hnv'
                · have hw'u := hA_bdry u' hu' w' hadj
                  rcases Finset.mem_union.mp hw'u with h | hz
                  · exact absurd h hw'
                  · rw [Finset.mem_singleton] at hz
                    exact ⟨u', hu', hz ▸ hadj.symm⟩
            exact hstep p ha₁A (Finset.disjoint_right.mp hA_disj_K hb₁K)
          let AZ : Finset W := insert z A
          have hz_notA : z ∉ A := Finset.disjoint_right.mp hA_disj_X (Finset.mem_singleton_self z)
          have hAZ_card : AZ.card = A.card + 1 := Finset.card_insert_of_notMem hz_notA
          have hAZ_lt : AZ.card < n := by
            obtain ⟨b, hbK⟩ := hK_ne
            have hb_notAZ : b ∉ AZ := by
              simp only [AZ, Finset.mem_insert, not_or]
              exact ⟨fun h ↦ Finset.disjoint_left.mp hK_disj_X (h ▸ hbK)
                  (Finset.mem_singleton_self z),
                Finset.disjoint_right.mp hA_disj_K hbK⟩
            have hle := Finset.card_le_card (Finset.subset_univ (insert b AZ))
            rw [Finset.card_insert_of_notMem hb_notAZ, Finset.card_univ, hcard] at hle
            omega
          have hcardAZ : Fintype.card {w : W // w ∈ (AZ : Set W)} = AZ.card := by simp
          have hnoAZ : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4))
              (H.induce (AZ : Set W)) :=
            fun hm ↦ hno (hm.trans (SimpleGraph.isMinor_induce H _))
          obtain ⟨a, ha_nez, _, hdegAZ⟩ :=
            ih AZ.card hAZ_lt (by omega) (H.induce (AZ : Set W)) hcardAZ hnoAZ
              ⟨z, Finset.mem_insert_self z A⟩ ⟨a₀, Finset.mem_insert_of_mem ha₀A⟩ hz_adj
          have haA : a.val ∈ A := by
            have := Finset.mem_insert.mp a.property
            exact this.resolve_left (fun h ↦ ha_nez (Subtype.ext h))
          have hdeg_eq : H.degree a.val = (H.induce (AZ : Set W)).degree a := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) ?_ ?_ ?_
            · have hadj := (SimpleGraph.mem_neighborFinset H a.val w).mp hw
              have hmem := hA_bdry a.val haA w hadj
              simp only [AZ, Finset.mem_coe, Finset.mem_insert]
              rcases Finset.mem_union.mp hmem with h | hz
              · exact Or.inr h
              · exact Or.inl (Finset.mem_singleton.mp hz)
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              exact hw
            · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
            · intro b hb
              rw [SimpleGraph.mem_neighborFinset] at hb
              exact ⟨b.val, (SimpleGraph.mem_neighborFinset H a.val b.val).mpr hb, rfl⟩
          refine ⟨a.val, fun h ↦ hxA (h ▸ haA), fun h ↦ hyA (h ▸ haA), ?_⟩
          omega
      · -- `k = 2`: `X = {u, v}` with `u ≠ v`; `K` has neighbors of both `u` and `v`!
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : X.card = 2)
        have hK_adj_both : ∀ z ∈ ({u, v} : Finset W), ∃ b ∈ K, H.Adj z b := by
          intro z hz
          let other : W := if z = u then v else u
          have hX_eq : ({u, v} : Finset W) = {z, other} := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simp [other]
            · simp [other, huv.symm, Finset.pair_comm]
          have hconn_other : (H.induce (({other} : Finset W) : Set W)ᶜ).Connected :=
            hk_min {other} (by simp; omega)
          obtain ⟨b₀, hb₀K⟩ := hK_ne
          obtain ⟨a₀, ha₀A⟩ := hA_ne
          have hb₀_ne : b₀ ≠ other := fun h ↦
            Finset.disjoint_left.mp hK_disj_X (h ▸ hb₀K) (by rw [hX_eq]; simp)
          have ha₀_ne : a₀ ≠ other := fun h ↦
            Finset.disjoint_left.mp hA_disj_X (h ▸ ha₀A) (by rw [hX_eq]; simp)
          obtain ⟨p⟩ := hconn_other ⟨b₀, by simp [hb₀_ne]⟩ ⟨a₀, by simp [ha₀_ne]⟩
          have hstep : ∀ {c d : {w : W // w ∈ (({other} : Finset W) : Set W)ᶜ}}
              (q : (H.induce (({other} : Finset W) : Set W)ᶜ).Walk c d),
              c.val ∈ K → d.val ∉ K → ∃ b ∈ K, H.Adj z b := by
            intro c d q
            induction q with
            | nil => intro hc hnc; exact absurd hc hnc
            | @cons c' w' d' hadj q' ihq =>
              intro hc' hnd'
              by_cases hw' : w'.val ∈ K
              · exact ihq hw' hnd'
              · have hmem := hK_bdry c'.val hc' w'.val hadj
                rcases Finset.mem_union.mp hmem with h | hX
                · exact absurd h hw'
                · rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hX
                  rcases hX with hwz | hoth
                  · exact ⟨c'.val, hc', hwz ▸ hadj.symm⟩
                  · exfalso; exact w'.property (by simp [hoth])
          exact hstep p hb₀K (Finset.disjoint_left.mp hA_disj_K ha₀A)
        obtain ⟨b₁, hb₁K, huK⟩ := hK_adj_both u (Finset.mem_insert_self u {v})
        obtain ⟨b₂, hb₂K, hvK⟩ :=
          hK_adj_both v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        let W₁ := {w : W // w ∈ A ∪ {u, v}}
        let H₁ : SimpleGraph W₁ :=
          { Adj := fun a b ↦ H.Adj a.val b.val ∨
              (a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u)
            symm := ⟨fun _ _ h ↦ by
              rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl hG.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun a h ↦ by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact H.loopless.irrefl a.val h
              · exact huv (h1.symm.trans h2)
              · exact huv (h2.symm.trans h1)⟩ }
        have hminor1 : SimpleGraph.IsMinor H₁ H :=
          isMinor_induce_add_edge huv hK_conn
            (Finset.disjoint_union_right.mpr ⟨hA_disj_K.symm, hK_disj_X⟩)
            ⟨b₁, hb₁K, huK⟩ ⟨b₂, hb₂K, hvK⟩
        have hno1 : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) H₁ :=
          fun hm ↦ hno (hm.trans hminor1)
        have hcard1 : Fintype.card W₁ = (A ∪ {u, v}).card := Fintype.card_coe (A ∪ {u, v})
        have hcard1_ge3 : 3 ≤ (A ∪ {u, v}).card := by
          rw [Finset.card_union_of_disjoint hA_disj_X, Finset.card_pair huv]
          have := hA_ne.card_pos; omega
        have hcard1_lt : (A ∪ {u, v}).card < n := by
          obtain ⟨b, hbK⟩ := hK_ne
          have hb_not : b ∉ A ∪ {u, v} :=
            Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hA_disj_K.symm,
              hK_disj_X⟩) hbK
          have hle := Finset.card_le_card (Finset.subset_univ (insert b (A ∪ {u, v})))
          rw [Finset.card_insert_of_notMem hb_not, Finset.card_univ, hcard] at hle
          omega
        let u₁ : W₁ := ⟨u, Finset.mem_union_right A (Finset.mem_insert_self u {v})⟩
        let v₁ : W₁ := ⟨v, Finset.mem_union_right A
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
        have huv₁ : H₁.Adj u₁ v₁ := Or.inr (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨a, ha_neu, ha_nev, hdeg1⟩ :=
          ih (A ∪ {u, v}).card hcard1_lt hcard1_ge3 H₁ hcard1 hno1 u₁ v₁ huv₁
        have haA : a.val ∈ A := by
          rcases Finset.mem_union.mp a.property with h | hX
          · exact h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with h | h
            · exact absurd (Subtype.ext h) ha_neu
            · exact absurd (Subtype.ext h) ha_nev
        have ha_ne_u : a.val ≠ u := fun h ↦ ha_neu (Subtype.ext h)
        have ha_ne_v : a.val ≠ v := fun h ↦ ha_nev (Subtype.ext h)
        have hdeg_eq : H.degree a.val = H₁.degree a := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) ?_ ?_ ?_
          · exact hA_bdry a.val haA w ((SimpleGraph.mem_neighborFinset H a.val w).mp hw)
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw ⊢
            exact Or.inl hw
          · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
          · intro b hb
            rw [SimpleGraph.mem_neighborFinset] at hb
            rcases hb with hG | ⟨ha, _⟩ | ⟨ha, _⟩
            · exact ⟨b.val, (SimpleGraph.mem_neighborFinset H a.val b.val).mpr hG, rfl⟩
            · exact absurd ha ha_ne_u
            · exact absurd ha ha_ne_v
        refine ⟨a.val, fun h ↦ hxA (h ▸ haA), fun h ↦ hyA (h ▸ haA), ?_⟩
        omega

end DiracDegreeTwo

section TreewidthTwo

/-- Attaching a new leaf `none` adjacent only to `some t₀` to a tree `T` produces a tree. -/
private def attachLeafGraph {ι : Type*} (T : SimpleGraph ι) (t₀ : ι) :
    SimpleGraph (Option ι) where
  Adj
    | some i, some j => T.Adj i j
    | none, some j => j = t₀
    | some i, none => i = t₀
    | none, none => False
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact T.loopless.irrefl i h⟩

private lemma attachLeafGraph_isTree {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (t₀ : ι) :
    (attachLeafGraph T t₀).IsTree := by
  classical
  let T' := attachLeafGraph T t₀
  let hsome_hom : T →g T' := ⟨Option.some, fun h ↦ h⟩
  have hconn : T'.Connected := by
    have : Nonempty (Option ι) := ⟨none⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have hreach_none : ∀ x : Option ι, T'.Reachable x none := by
      rintro (_ | i)
      · exact SimpleGraph.Reachable.refl none
      · obtain ⟨p⟩ := hT.1 i t₀
        have hr : T'.Reachable (some i) (some t₀) := ⟨p.map hsome_hom⟩
        exact hr.trans (SimpleGraph.Adj.reachable (show T'.Adj (some t₀) none from rfl))
    exact (hreach_none a).trans (hreach_none b).symm
  have hacyc : T'.IsAcyclic := by
    intro u c hc
    by_cases hnone : none ∈ c.support
    · -- A cycle visiting `none` uses the unique incident edge `s(none, some t₀)` twice!
      let c' := c.rotate none hnone
      have hc' : c'.IsCycle := hc.rotate hnone
      cases hc'_eq : c' with
      | nil => exact hc'.ne_nil hc'_eq
      | @cons _ w _ h1 q =>
        have hw : w = some t₀ := by
          cases w with
          | none => exact False.elim h1
          | some j => exact congrArg Option.some h1
        subst hw
        -- The last edge of `q` enters `none`, so it is also `s(none, some t₀)`.
        have hmem_q : s(none, some t₀) ∈ q.edges := by
          cases hrev : q.reverse with
          | @cons _ w₂ _ h2 q₂ =>
            have hw₂ : w₂ = some t₀ := by
              cases w₂ with
              | none => exact False.elim h2
              | some j => exact congrArg Option.some h2
            subst hw₂
            have hmem_rev : s(none, some t₀) ∈ q.reverse.edges := by
              rw [hrev]; exact List.mem_cons_self ..
            simpa [SimpleGraph.Walk.edges_reverse] using hmem_rev
        have hnodup := hc'.edges_nodup
        rw [hc'_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hmem_q
    · -- A cycle avoiding `none` pulls back to a cycle in `T`.
      cases u with
      | none => exact hnone c.start_mem_support
      | some u₀ =>
        have hpull : ∀ {sa sb : Option ι} (p : T'.Walk sa sb),
            none ∉ p.support → ∀ {a b : ι} (ha : sa = some a) (hb : sb = some b),
            ∃ q : T.Walk a b, q.map hsome_hom = p.copy ha hb := by
          intro sa sb p
          induction p with
          | nil =>
            intro _ a b ha hb
            have hab : a = b := Option.some.inj (ha.symm.trans hb)
            subst hab
            subst ha
            exact ⟨SimpleGraph.Walk.nil, rfl⟩
          | @cons x y z hadj p' ihp =>
            intro hno a b ha hb
            subst ha
            cases y with
            | none => exact False.elim (hno (by simp))
            | some y₀ =>
              have hno' : none ∉ p'.support := fun h ↦ hno (by simp [h])
              obtain ⟨q', hq'⟩ := ihp hno' rfl hb
              have hadjT : T.Adj a y₀ := hadj
              refine ⟨SimpleGraph.Walk.cons hadjT q', ?_⟩
              subst hb
              rw [SimpleGraph.Walk.copy_rfl_rfl] at hq' ⊢
              simp [SimpleGraph.Walk.map_cons, hq']
        obtain ⟨q, hq⟩ := hpull c hnone rfl rfl
        have hq_cyc : q.IsCycle := by
          rw [SimpleGraph.Walk.copy_rfl_rfl] at hq
          rw [← hq] at hc
          have htrail : q.IsTrail :=
            ⟨List.Nodup.of_map (Sym2.map hsome_hom)
              (by simpa [SimpleGraph.Walk.edges_map] using hc.edges_nodup)⟩
          have hne : q ≠ SimpleGraph.Walk.nil := fun hnil ↦ hc.ne_nil (by simp [hnil])
          have hnodup : q.support.tail.Nodup := by
            have h1 := hc.support_nodup
            rw [SimpleGraph.Walk.support_map, ← List.map_tail] at h1
            exact List.Nodup.of_map hsome_hom h1
          exact ⟨⟨htrail, hne⟩, hnodup⟩
        exact hT.isAcyclic q hq_cyc
  exact ⟨hconn, hacyc⟩

/-- Removing a vertex `v` of degree at most `2` and joining its neighbors preserves
$K_4$-minor-freeness and drops treewidth induction cleanly. -/
private lemma isMinor_delete_deg_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v ≤ 2) :
    let V' := {w : V // w ≠ v}
    let G' : SimpleGraph V' :=
      { Adj := fun a b ↦ G.Adj a.val b.val ∨ (a ≠ b ∧ G.Adj v a.val ∧ G.Adj v b.val)
        symm := ⟨fun a b h ↦ by
          rcases h with h | ⟨hne, h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun a h ↦ by
          rcases h with h | ⟨hne, _, _⟩
          · exact G.loopless.irrefl a.val h
          · exact hne rfl⟩ }
    SimpleGraph.IsMinor G' G := by
  classical
  intro V' G'
  by_cases hnb : ∃ u₀ : V', G.Adj v u₀.val
  · obtain ⟨u₀, hu₀⟩ := hnb
    let M : V' → Set V := fun w ↦ if w = u₀ then {u₀.val, v} else {w.val}
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro w; by_cases h : w = u₀ <;> simp [M, h]
    · intro w
      by_cases h : w = u₀
      · have hMw : M w = {u₀.val, v} := by simp [M, h]
        rw [hMw]
        have : Nonempty {x : V // x ∈ ({u₀.val, v} : Set V)} := ⟨⟨u₀.val, Or.inl rfl⟩⟩
        refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
        have hvu : (G.induce ({u₀.val, v} : Set V)).Adj ⟨v, Or.inr rfl⟩ ⟨u₀.val, Or.inl rfl⟩ := hu₀
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hvu.symm.reachable
        · exact hvu.reachable
        · exact SimpleGraph.Reachable.refl _
      · have hMw : M w = {w.val} := by simp [M, h]
        rw [hMw]
        have : Nonempty {x : V // x ∈ ({w.val} : Set V)} := ⟨⟨w.val, rfl⟩⟩
        refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
        have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
        subst hxy; exact SimpleGraph.Reachable.refl _
    · intro a b hab
      rw [Set.disjoint_left]
      intro x ha hb
      by_cases h1 : a = u₀ <;> by_cases h2 : b = u₀
      · exact hab (h1.trans h2.symm)
      · simp only [M, h1, h2, ite_true, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          at ha hb
        subst hb
        rcases ha with h | h
        · exact hab (h1.trans (Subtype.ext h.symm))
        · exact b.property h
      · simp only [M, h1, h2, ite_true, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          at ha hb
        subst ha
        rcases hb with h | h
        · exact hab ((Subtype.ext h).trans h2.symm)
        · exact a.property h
      · simp only [M, h1, h2, ite_false, Set.mem_singleton_iff] at ha hb
        exact hab (Subtype.ext (ha.symm.trans hb))
    · intro a b hab
      rcases hab with hG | ⟨hne, ha, hb⟩
      · refine ⟨a.val, ?_, b.val, ?_, hG⟩
        · by_cases h : a = u₀ <;> simp [M, h]
        · by_cases h : b = u₀ <;> simp [M, h]
      · -- Since `deg(v) ≤ 2`, `{a, b}` contains `u₀`!
        have hor : a = u₀ ∨ b = u₀ := by
          by_contra h
          push Not at h
          have hsub : ({u₀.val, a.val, b.val} : Finset V) ⊆ G.neighborFinset v := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [SimpleGraph.mem_neighborFinset]
            rcases hw with rfl | rfl | rfl <;> assumption
          have hcard3 : ({u₀.val, a.val, b.val} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (fun heq ↦ hne (Subtype.ext heq))]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun heq ↦ h.1 (Subtype.ext heq.symm), fun heq ↦ h.2 (Subtype.ext heq.symm)⟩
          have hle := Finset.card_le_card hsub
          rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hle
          omega
        rcases hor with rfl | rfl
        · exact ⟨v, by simp [M], b.val, by simp [M, hne.symm], hb⟩
        · exact ⟨a.val, by simp [M, hne], v, by simp [M], ha.symm⟩
  · push Not at hnb
    have hEq : G' = G.induce ({v}ᶜ : Set V) := by
      ext a b
      simp only [G']
      constructor
      · rintro (h | ⟨_, ha, _⟩)
        · exact h
        · exact absurd ha (hnb a)
      · exact Or.inl
    rw [hEq]
    exact SimpleGraph.isMinor_induce G ({v}ᶜ : Set V)

/-- Every finite $K_4$-minor-free simple graph has treewidth at most `2`. -/
theorem treewidth_le_two_of_not_isMinor_completeGraph_fin4 {V : Type u} [Finite V]
    {G : SimpleGraph V} (hno : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) G) :
    G.treewidth ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) H → H.treewidth ≤ 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ H hcard hnoH
      classical
      by_cases hn3 : n ≤ 3
      · exact (SimpleGraph.treewidth_le_card (G := H)).trans (by omega)
      · by_cases hbot : H = ⊥
        · rw [hbot, SimpleGraph.treewidth_bot]; omega
        · obtain ⟨x, y, hxy⟩ : ∃ x y : W, H.Adj x y := by
            by_contra h; push Not at h
            apply hbot; ext a b; simp [h a b]
          obtain ⟨v, _, _, hdeg⟩ :=
            exists_deg_le_two_ne_edge n (by omega) H hcard hnoH x y hxy
          let W' := {w : W // w ≠ v}
          let H' : SimpleGraph W' :=
            { Adj := fun a b ↦ H.Adj a.val b.val ∨ (a ≠ b ∧ H.Adj v a.val ∧ H.Adj v b.val)
              symm := ⟨fun a b h ↦ by
                rcases h with h | ⟨hne, h1, h2⟩
                · exact Or.inl h.symm
                · exact Or.inr ⟨hne.symm, h2, h1⟩⟩
              loopless := ⟨fun a h ↦ by
                rcases h with h | ⟨hne, _, _⟩
                · exact H.loopless.irrefl a.val h
                · exact hne rfl⟩ }
          have hcard' : Fintype.card W' = n - 1 := by
            have h1 : Fintype.card W' = (Finset.univ.erase v).card := by simp [W']
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hno' : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 4)) H' :=
            fun hm ↦ hnoH (hm.trans (isMinor_delete_deg_le_two H hdeg))
          have htw' : H'.treewidth ≤ 2 := ih (n - 1) (by omega) H' hcard' hno'
          obtain ⟨m, D', hD'w⟩ := SimpleGraph.treewidth_le_iff.mp htw'
          -- Find a bag `t₀` in `D'` containing all neighbors of `v`.
          have ht₀_ex : ∃ t₀ : Fin m, ∀ w : W', H.Adj v w.val → w ∈ D'.bag t₀ := by
            by_cases hnb0 : (H.neighborFinset v).card = 0
            · have hW'ne : Nonempty W' := Fintype.card_pos_iff.mp (by omega)
              obtain ⟨w₀⟩ := hW'ne
              obtain ⟨t₀, _⟩ := D'.exists_mem_bag w₀
              refine ⟨t₀, fun w hw ↦ ?_⟩
              exfalso
              have := Finset.card_pos.mpr ⟨w.val, (SimpleGraph.mem_neighborFinset H v w.val).mpr hw⟩
              omega
            · by_cases hnb1 : (H.neighborFinset v).card = 1
              · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hnb1
                have huv : u ≠ v := by
                  have hmem : u ∈ H.neighborFinset v := by rw [hu]; simp
                  exact ((SimpleGraph.mem_neighborFinset H v u).mp hmem).ne'
                obtain ⟨t₀, ht₀⟩ := D'.exists_mem_bag ⟨u, huv⟩
                refine ⟨t₀, fun w hw ↦ ?_⟩
                have hw_mem : w.val ∈ H.neighborFinset v :=
                  (SimpleGraph.mem_neighborFinset H v w.val).mpr hw
                rw [hu, Finset.mem_singleton] at hw_mem
                exact (Subtype.ext hw_mem : w = ⟨u, huv⟩) ▸ ht₀
              · have hnb2 : (H.neighborFinset v).card = 2 := by
                  have hle2 : (H.neighborFinset v).card ≤ 2 := by
                    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
                  omega
                obtain ⟨u, w, huw, hpair⟩ := Finset.card_eq_two.mp hnb2
                have hu_adj : H.Adj v u :=
                  (SimpleGraph.mem_neighborFinset H v u).mp (by rw [hpair]; simp)
                have hw_adj : H.Adj v w :=
                  (SimpleGraph.mem_neighborFinset H v w).mp (by rw [hpair]; simp)
                let u' : W' := ⟨u, hu_adj.ne'⟩
                let w' : W' := ⟨w, hw_adj.ne'⟩
                have hadj' : H'.Adj u' w' :=
                  Or.inr ⟨fun h ↦ huw (congrArg Subtype.val h), hu_adj, hw_adj⟩
                obtain ⟨t₀, hu't₀, hw't₀⟩ := D'.exists_adj_mem_bag hadj'
                refine ⟨t₀, fun z hz ↦ ?_⟩
                have hz_mem : z.val ∈ H.neighborFinset v :=
                  (SimpleGraph.mem_neighborFinset H v z.val).mpr hz
                rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz_mem
                rcases hz_mem with hzu | hzw
                · exact (Subtype.ext hzu : z = u') ▸ hu't₀
                · exact (Subtype.ext hzw : z = w') ▸ hw't₀
          obtain ⟨t₀, ht₀⟩ := ht₀_ex
          let T' := attachLeafGraph D'.tree t₀
          let bag' : Option (Fin m) → Finset W
            | some t => (D'.bag t).map ⟨Subtype.val, Subtype.val_injective⟩
            | none => insert v (H.neighborFinset v)
          let D : H.TreeDecomposition (Option (Fin m)) :=
            { tree := T'
              isTree := attachLeafGraph_isTree D'.isTree t₀
              bag := bag'
              exists_mem_bag := fun w ↦ by
                by_cases hwv : w = v
                · rw [hwv]; exact ⟨none, Finset.mem_insert_self v _⟩
                · obtain ⟨t, ht⟩ := D'.exists_mem_bag ⟨w, hwv⟩
                  exact ⟨some t, Finset.mem_map.mpr ⟨⟨w, hwv⟩, ht, rfl⟩⟩
              exists_adj_mem_bag := fun a b hab ↦ by
                by_cases hav : a = v
                · rw [hav] at hab ⊢
                  exact ⟨none, Finset.mem_insert_self v _,
                    Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H v b).mpr hab)⟩
                · by_cases hbv : b = v
                  · rw [hbv] at hab ⊢
                    exact ⟨none,
                      Finset.mem_insert_of_mem
                        ((SimpleGraph.mem_neighborFinset H v a).mpr hab.symm),
                      Finset.mem_insert_self v _⟩
                  · obtain ⟨t, hat, hbt⟩ := D'.exists_adj_mem_bag (Or.inl hab :
                      H'.Adj ⟨a, hav⟩ ⟨b, hbv⟩)
                    exact ⟨some t, Finset.mem_map.mpr ⟨⟨a, hav⟩, hat, rfl⟩,
                      Finset.mem_map.mpr ⟨⟨b, hbv⟩, hbt, rfl⟩⟩
              preconnected_bag := fun w ↦ by
                by_cases hwv : w = v
                · subst hwv
                  intro ⟨a, ha⟩ ⟨b, hb⟩
                  have ha_none : a = none := by
                    cases a with
                    | none => rfl
                    | some t =>
                      exfalso
                      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp ha
                      exact u.property hu
                  have hb_none : b = none := by
                    cases b with
                    | none => rfl
                    | some t =>
                      exfalso
                      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hb
                      exact u.property hu
                  subst ha_none hb_none
                  exact SimpleGraph.Reachable.refl _
                · let w' : W' := ⟨w, hwv⟩
                  have hmem_some : ∀ t : Fin m, w ∈ bag' (some t) ↔ w' ∈ D'.bag t := by
                    intro t
                    simp only [bag', Finset.mem_map, Function.Embedding.coeFn_mk]
                    constructor
                    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = w') ▸ hu
                    · intro hw'; exact ⟨w', hw', rfl⟩
                  have hreach_some : ∀ t₁ t₂ : Fin m,
                      (h1 : w ∈ bag' (some t₁)) → (h2 : w ∈ bag' (some t₂)) →
                      (T'.induce {t | w ∈ bag' t}).Reachable ⟨some t₁, h1⟩ ⟨some t₂, h2⟩ := by
                    intro t₁ t₂ h1 h2
                    obtain ⟨p⟩ := D'.preconnected_bag w' ⟨t₁, (hmem_some t₁).mp h1⟩
                      ⟨t₂, (hmem_some t₂).mp h2⟩
                    let f : D'.tree.induce {t | w' ∈ D'.bag t} →g T'.induce {t | w ∈ bag' t} :=
                      ⟨fun x ↦ ⟨some x.val, (hmem_some x.val).mpr x.property⟩, fun hadj ↦ hadj⟩
                    exact ⟨p.map f⟩
                  intro ⟨a, ha⟩ ⟨b, hb⟩
                  cases a with
                  | some t₁ =>
                    cases b with
                    | some t₂ => exact hreach_some t₁ t₂ ha hb
                    | none =>
                      have hvw : H.Adj v w := by
                        have hmem : w ∈ insert v (H.neighborFinset v) := hb
                        exact (SimpleGraph.mem_neighborFinset H v w).mp
                          ((Finset.mem_insert.mp hmem).resolve_left hwv)
                      have ht₀_mem : w ∈ bag' (some t₀) := (hmem_some t₀).mpr (ht₀ w' hvw)
                      have hstep : (T'.induce {t | w ∈ bag' t}).Adj
                          ⟨some t₀, ht₀_mem⟩ ⟨none, hb⟩ := rfl
                      exact (hreach_some t₁ t₀ ha ht₀_mem).trans hstep.reachable
                  | none =>
                    have hvw : H.Adj v w := by
                      have hmem : w ∈ insert v (H.neighborFinset v) := ha
                      exact (SimpleGraph.mem_neighborFinset H v w).mp
                        ((Finset.mem_insert.mp hmem).resolve_left hwv)
                    have ht₀_mem : w ∈ bag' (some t₀) := (hmem_some t₀).mpr (ht₀ w' hvw)
                    have hstep : (T'.induce {t | w ∈ bag' t}).Adj
                        ⟨none, ha⟩ ⟨some t₀, ht₀_mem⟩ := rfl
                    cases b with
                    | none => exact SimpleGraph.Reachable.refl _
                    | some t₂ => exact hstep.reachable.trans (hreach_some t₀ t₂ ht₀_mem hb) }
          have hDw : D.width ≤ 2 := by
            rw [SimpleGraph.TreeDecomposition.width_le_iff]
            rintro (_ | t)
            · simp only [D, bag']
              have h1 := Finset.card_insert_le v (H.neighborFinset v)
              rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
              omega
            · simp only [D, bag', Finset.card_map]
              exact (SimpleGraph.TreeDecomposition.width_le_iff D').mp hD'w t
          exact (SimpleGraph.treewidth_le_width D).trans hDw
  exact hmain (Fintype.card V) G rfl hno

/-- Every finite outerplanar simple graph has treewidth at most `2`. -/
theorem treewidth_le_two_of_isOuterplanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) :
    G.treewidth ≤ 2 :=
  treewidth_le_two_of_not_isMinor_completeGraph_fin4 hG.not_isMinor_completeGraph_fin4

/-- Theorem (Outerplanar Graphs, `main.tex:443-445`):
any always-connected outerplanar temporal graph on `n ≥ 2` vertices can be explored by a single
agent in `O(n^(4/3) * (log n)^(5/2))` snapshots. -/
theorem outerplanar_exploration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T : ℕ} (G : TemporalGraph V T),
        2 ≤ Fintype.card V →
        G.underlying.IsOuterplanar →
        G.IsAlwaysConnected →
        C * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) *
          (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) ≤ (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C₀, hC₀_pos, htw⟩ := treewidth_exploration.{u}
  refine ⟨C₀ * (2 : ℝ) ^ ((11 : ℝ) / 2), by positivity, fun {V} _ {T} G hn2 hout hconn hT ↦ ?_⟩
  apply htw G hn2 (by omega : 1 ≤ 2) (treewidth_le_two_of_isOuterplanar hout) hconn
  calc C₀ * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) * ((2 : ℕ) : ℝ) ^ ((11 : ℝ) / 2) *
          (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2))
      = C₀ * (2 : ℝ) ^ ((11 : ℝ) / 2) * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) *
          (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) := by push_cast; ring
    _ ≤ (T : ℝ) := hT

end TreewidthTwo

end Papers.arxiv_2602_19657
end
