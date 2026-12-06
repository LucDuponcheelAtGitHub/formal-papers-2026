module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.TreeFixedPoint
public import Papers.arxiv_2609_12125.TreeExamples
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# One-Vertex Degree-Two Suppression on Finite Trees (Lemma 4.3)

Formalizes one-vertex degree-two suppression and Lemma 4.3 of
Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*
(`arXiv:2609.12125`), under standard Lean axioms:

* **One-vertex degree-two suppression (`suppressVertex`)**: deletes a degree-2 vertex `v` with
  neighbors `x ≠ y` and adds the edge `s(x, y)`, preserving trees (`suppressVertex_isTree`) and
  all remaining vertex degrees (`suppressVertex_degree`).
* **Lemma 4.3**: `llyDistortion_suppressVertex_le`, proving
  `DN_LLY(T') ≤ DN_LLY(T)` for one-vertex degree-2 suppression via rescaling the smaller-weight
  component and propagating edge-weight monotonicity using `lem:one-outgoing`.

## Source correspondence

Corresponds to Section 4.3 of `arXiv:2609.12125`:

* `suppressVertex`, `suppressVertex_def`, `suppressVertex_adj`, `suppressVertex_adj_of_ne`,
  `instDecidableRelSuppressVertexAdj`, `suppressVertex_isTree`, `suppressVertex_degree`.
* `\label{lem:one-suppression}`: `llyDistortion_suppressVertex_le`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. One-Vertex Degree-Two Suppression (Lemma 4.3) -/

section OneSuppression

variable {V : Type*}

/-- One-vertex degree-two suppression of `v` with neighbors `x, y` in `T`: deletes `v` and adds
an edge between `x` and `y`. -/
def suppressVertex (T : SimpleGraph V) (v x y : V) : SimpleGraph {u : V // u ≠ v} where
  Adj a b := a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma suppressVertex_def (T : SimpleGraph V) (v x y : V) :
    (suppressVertex T v x y).Adj =
      fun a b ↦ a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) := by
  rfl

@[simp, grind =] lemma suppressVertex_adj (T : SimpleGraph V) (v x y : V)
    (a b : {u : V // u ≠ v}) :
    (suppressVertex T v x y).Adj a b ↔
      a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) := by
  rfl

lemma suppressVertex_adj_of_ne (T : SimpleGraph V) (v : V) {x y : V} (hxy : x ≠ y)
    (a b : {u : V // u ≠ v}) :
    (suppressVertex T v x y).Adj a b ↔
      T.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x) := by
  rw [suppressVertex_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fun hab ↦ T.ne_of_adj hadj (congrArg Subtype.val hab)
  · exact fun hab ↦ hxy (congrArg Subtype.val hab)
  · exact fun hab ↦ hxy.symm (congrArg Subtype.val hab)

/-- Decidable adjacency on `suppressVertex T v x y` when `T.Adj` and `V` equality are decidable. -/
instance instDecidableRelSuppressVertexAdj (T : SimpleGraph V) [DecidableRel T.Adj]
    [DecidableEq V] (v x y : V) : DecidableRel (suppressVertex T v x y).Adj :=
  fun a b ↦ decidable_of_iff
    (a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)))
    (suppressVertex_adj T v x y a b).symm

private def suppressVertexSwapIso (T : SimpleGraph V) (v x y : V) :
    suppressVertex T v x y ≃g suppressVertex T v y x where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    simp only [Equiv.refl_apply, suppressVertex_adj]
    tauto

private lemma adj_left_of_neighborFinset_pair {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y : V} (hN : T.neighborFinset v = {x, y}) : T.Adj v x := by
  have hx : x ∈ T.neighborFinset v := by rw [hN]; simp
  exact (T.mem_neighborFinset v x).1 hx

private lemma adj_right_of_neighborFinset_pair {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y : V} (hN : T.neighborFinset v = {x, y}) : T.Adj v y := by
  have hy : y ∈ T.neighborFinset v := by rw [hN]; simp
  exact (T.mem_neighborFinset v y).1 hy

private lemma not_adj_of_neighborFinset_pair {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] (hT : T.IsTree) {v x y : V} (hN : T.neighborFinset v = {x, y})
    (hxy : x ≠ y) : ¬ T.Adj x y := by
  have hx := adj_left_of_neighborFinset_pair hN
  have hy := adj_right_of_neighborFinset_pair hN
  intro h
  let p : T.Walk v v := Walk.cons hx (Walk.cons h (Walk.cons hy.symm Walk.nil))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨by rw [Walk.isTrail_def]; simp [p, hx.ne, hy.ne, hx.ne.symm, hy.ne.symm, hxy],
      by simp [p], by simp [p, hx.ne.symm, hy.ne.symm, hxy]⟩
  exact hT.isAcyclic p hp

private lemma mem_neighborFinset_pair_iff {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y w : V} (hN : T.neighborFinset v = {x, y}) :
    T.Adj v w ↔ w = x ∨ w = y := by
  rw [← T.mem_neighborFinset v w, hN, Finset.mem_insert, Finset.mem_singleton]

private lemma suppressVertex_isBridgeCut_left {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hN : T.neighborFinset v = {x, y})
    (hxy : x ≠ y) :
    let T' := suppressVertex T v x y
    let hx := (adj_left_of_neighborFinset_pair hN).ne.symm
    let hy := (adj_right_of_neighborFinset_pair hN).ne.symm
    T'.IsBridgeCut {u : {w : V // w ≠ v} | u.1 ∈ T.bridgeReachSet x v} ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hx_adj := adj_left_of_neighborFinset_pair hN
  have hy_adj := adj_right_of_neighborFinset_pair hN
  have hx_ne : x ≠ v := hx_adj.ne.symm
  have hy_ne : y ≠ v := hy_adj.ne.symm
  rw [isBridgeCut_def]
  refine ⟨(suppressVertex_adj_of_ne T v hxy _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    T.self_mem_bridgeReachSet x v, ?_, ?_⟩
  · have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet v
      (i := ⟨x, hx_adj⟩) (j := ⟨y, hy_adj⟩) (fun h ↦ hxy (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hdisj.symm (T.self_mem_bridgeReachSet y v)
  · intro c d hcd hcS hdS
    rw [suppressVertex_adj_of_ne T v hxy] at hcd
    rcases hcd with hTcd | ⟨hcx, hdy⟩ | ⟨hcy, hdx⟩
    · have hne_e : s(c.1, d.1) ≠ s(x, v) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨_, hdv⟩ | ⟨hcv, _⟩
        · exact d.2 hdv
        · exact c.2 hcv
      exact absurd ((hTcd.mem_bridgeReachSet_iff hne_e).1 hcS) hdS
    · exact ⟨Subtype.ext hcx, Subtype.ext hdy⟩
    · have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet v
        (i := ⟨x, hx_adj⟩) (j := ⟨y, hy_adj⟩) (fun h ↦ hxy (congrArg Subtype.val h))
      have hcy_mem : y ∈ T.bridgeReachSet x v := hcy ▸ hcS
      exact False.elim (Set.disjoint_left.mp hdisj hcy_mem (T.self_mem_bridgeReachSet y v))

private lemma suppressVertex_connected {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hN : T.neighborFinset v = {x, y})
    (hxy : x ≠ y) : (suppressVertex T v x y).Connected := by
  have hx_adj := adj_left_of_neighborFinset_pair hN
  have hy_adj := adj_right_of_neighborFinset_pair hN
  have hx_ne : x ≠ v := hx_adj.ne.symm
  have hy_ne : y ≠ v := hy_adj.ne.symm
  let x' : {u : V // u ≠ v} := ⟨x, hx_ne⟩
  let y' : {u : V // u ≠ v} := ⟨y, hy_ne⟩
  have hwalk_reach : ∀ {r : V} (hr_adj : T.Adj v r) (hr_ne : r ≠ v) {z : V}
      (hz : z ∈ T.bridgeReachSet r v) (hz_ne : z ≠ v),
      (suppressVertex T v x y).Reachable ⟨r, hr_ne⟩ ⟨z, hz_ne⟩ := by
    intro r hr_adj hr_ne z hz hz_ne
    obtain ⟨p⟩ := mem_bridgeReachSet.1 hz
    let q : T.Walk r z := p.mapLe (deleteEdges_le _)
    have hq_edges : s(r, v) ∉ q.edges := by
      intro hmem
      rw [Walk.edges_mapLe_eq_edges] at hmem
      have hsub := p.edges_subset_edgeSet hmem
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
      exact hsub.2 rfl
    have hsupp_ne : ∀ w ∈ q.support, w ≠ v := by
      intro w hw heq
      have hw_mem := Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
        (T.self_mem_bridgeReachSet r v) hq_edges hw
      rw [heq] at hw_mem
      exact (hT.isBridge_of_adj hr_adj.symm).notMem_bridgeReachSet hw_mem
    have hlift : ∀ {a b : V} (w : T.Walk a b) (ha : a ≠ v) (hb : b ≠ v),
        (∀ u ∈ w.support, u ≠ v) → (suppressVertex T v x y).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | @nil a =>
        intro ha hb _
        exact Reachable.refl _
      | @cons a m b ham w' ih =>
        intro ha hb hsupp
        have hm : m ≠ v := hsupp m (by simp)
        have hstep : (suppressVertex T v x y).Adj ⟨a, ha⟩ ⟨m, hm⟩ :=
          (suppressVertex_adj_of_ne T v hxy _ _).2 (Or.inl ham)
        exact hstep.reachable.trans (ih hm hb fun u hu ↦ hsupp u (by simp [hu]))
    exact hlift q hr_ne hz_ne hsupp_ne
  have hpart : ∀ c : {u : V // u ≠ v}, (suppressVertex T v x y).Reachable x' c := by
    intro c
    have hc_compl : c.1 ∈ ({v}ᶜ : Set V) := c.2
    rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hc_compl
    simp only [Set.mem_iUnion, mem_neighborSet] at hc_compl
    obtain ⟨r, hvr, hcr⟩ := hc_compl
    rcases (mem_neighborFinset_pair_iff hN).1 hvr with hrx | hry
    · rw [hrx] at hcr
      exact hwalk_reach hx_adj hx_ne hcr c.2
    · rw [hry] at hcr
      have hxy' : (suppressVertex T v x y).Adj x' y' :=
        (suppressVertex_adj_of_ne T v hxy _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact hxy'.reachable.trans (hwalk_reach hy_adj hy_ne hcr c.2)
  exact { preconnected := fun a b ↦ (hpart a).symm.trans (hpart b), nonempty := ⟨x'⟩ }

/-- Suppressing a degree-2 vertex in a finite tree yields a tree. -/
theorem suppressVertex_isTree {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (_hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) :
    (suppressVertex T v x y).IsTree := by
  have hx_adj := adj_left_of_neighborFinset_pair hN
  have hy_adj := adj_right_of_neighborFinset_pair hN
  have hconn := suppressVertex_connected hT hN hxy
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  let T' := suppressVertex T v x y
  let x' : {u : V // u ≠ v} := ⟨x, hx_adj.ne.symm⟩
  let y' : {u : V // u ≠ v} := ⟨y, hy_adj.ne.symm⟩
  by_cases hpair : s(a, b) = s(x', y')
  · rw [hpair]
    exact (suppressVertex_isBridgeCut_left hT hN hxy).isBridge
  · have hTab : T.Adj a.1 b.1 := by
      rw [suppressVertex_adj_of_ne T v hxy] at hab
      rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact False.elim (hpair rfl)
      · exact False.elim (hpair Sym2.eq_swap)
    have hx_iff_v : x ∈ T.bridgeReachSet a.1 b.1 ↔ v ∈ T.bridgeReachSet a.1 b.1 := by
      have hne_xv : s(x, v) ≠ s(a.1, b.1) := fun heq ↦ by
        rcases Sym2.eq_iff.1 heq with ⟨_, hbv⟩ | ⟨_, hav⟩
        · exact b.2 hbv.symm
        · exact a.2 hav.symm
      exact hx_adj.symm.mem_bridgeReachSet_iff hne_xv
    have hy_iff_v : y ∈ T.bridgeReachSet a.1 b.1 ↔ v ∈ T.bridgeReachSet a.1 b.1 := by
      have hne_yv : s(y, v) ≠ s(a.1, b.1) := fun heq ↦ by
        rcases Sym2.eq_iff.1 heq with ⟨_, hbv⟩ | ⟨_, hav⟩
        · exact b.2 hbv.symm
        · exact a.2 hav.symm
      exact hy_adj.symm.mem_bridgeReachSet_iff hne_yv
    have hx_iff_y : x ∈ T.bridgeReachSet a.1 b.1 ↔ y ∈ T.bridgeReachSet a.1 b.1 :=
      hx_iff_v.trans hy_iff_v.symm
    have hcut : T'.IsBridgeCut {u : {w : V // w ≠ v} | u.1 ∈ T.bridgeReachSet a.1 b.1} a b := by
      rw [isBridgeCut_def]
      refine ⟨hab, T.self_mem_bridgeReachSet a.1 b.1,
        (hT.isBridge_of_adj hTab).notMem_bridgeReachSet, fun c d hcd hc hd ↦ ?_⟩
      change c.1 ∈ T.bridgeReachSet a.1 b.1 at hc
      change d.1 ∉ T.bridgeReachSet a.1 b.1 at hd
      rw [suppressVertex_adj_of_ne T v hxy] at hcd
      rcases hcd with hTcd | ⟨hcx, hdy⟩ | ⟨hcy, hdx⟩
      · by_cases heq : s(c.1, d.1) = s(a.1, b.1)
        · rcases Sym2.eq_iff.1 heq with ⟨hca, hdb⟩ | ⟨hcb, hda⟩
          · exact ⟨Subtype.ext hca, Subtype.ext hdb⟩
          · exact False.elim (hd (hda ▸ T.self_mem_bridgeReachSet a.1 b.1))
        · exact False.elim (hd ((hTcd.mem_bridgeReachSet_iff heq).1 hc))
      · exact False.elim (hd (hdy ▸ (hx_iff_y.1 (hcx ▸ hc))))
      · exact False.elim (hd (hdx ▸ (hx_iff_y.2 (hcy ▸ hc))))
    exact hcut.isBridge

private lemma neighborFinset_suppressVertex_erase_left {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V}
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) :
    let hx := (adj_left_of_neighborFinset_pair hN).ne.symm
    let hy := (adj_right_of_neighborFinset_pair hN).ne.symm
    (((suppressVertex T v x y).neighborFinset ⟨x, hx⟩).erase ⟨y, hy⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset x).erase v := by
  have hxy_nadj := not_adj_of_neighborFinset_pair hT hN hxy
  ext w
  simp only [Finset.mem_map, Finset.mem_erase, mem_neighborFinset,
    Function.Embedding.coeFn_mk, suppressVertex_adj_of_ne T v hxy]
  constructor
  · rintro ⟨⟨z, hzv⟩, ⟨hzne, hTz | ⟨_, hzy⟩ | ⟨hxy', _⟩⟩, rfl⟩
    · exact ⟨hzv, hTz⟩
    · exact False.elim (hzne (Subtype.ext hzy))
    · exact False.elim (hxy hxy')
  · rintro ⟨hwv, hTxw⟩
    have hwy : w ≠ y := fun h ↦ hxy_nadj (h ▸ hTxw)
    refine ⟨⟨w, hwv⟩, ⟨fun h ↦ hwy (congrArg Subtype.val h), Or.inl hTxw⟩, rfl⟩

private lemma neighborFinset_suppressVertex_of_ne {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v x y : V} (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y)
    {a : {u : V // u ≠ v}} (hax : a.1 ≠ x) (hay : a.1 ≠ y) :
    ((suppressVertex T v x y).neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
      T.neighborFinset a.1 := by
  ext w
  simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk,
    suppressVertex_adj_of_ne T v hxy]
  constructor
  · rintro ⟨z, hTz | ⟨hx', _⟩ | ⟨hy', _⟩, rfl⟩
    · exact hTz
    · exact False.elim (hax hx')
    · exact False.elim (hay hy')
  · intro hTaw
    have hwv : w ≠ v := by
      rintro rfl
      rcases (mem_neighborFinset_pair_iff hN).1 hTaw.symm with h | h
      · exact hax h
      · exact hay h
    exact ⟨⟨w, hwv⟩, Or.inl hTaw, rfl⟩

private lemma suppressVertex_degree_left {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V}
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y)
    {a : {u : V // u ≠ v}} (hax : a.1 = x) :
    (suppressVertex T v x y).degree a = T.degree a.1 := by
  have hx := adj_left_of_neighborFinset_pair hN
  have hy := adj_right_of_neighborFinset_pair hN
  let x' : {u : V // u ≠ v} := ⟨x, hx.ne.symm⟩
  let y' : {u : V // u ≠ v} := ⟨y, hy.ne.symm⟩
  have hax' : a = x' := Subtype.ext hax
  subst hax'
  have hy_mem : y' ∈ (suppressVertex T v x y).neighborFinset x' := by
    rw [mem_neighborFinset, suppressVertex_adj_of_ne T v hxy]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hv_mem : v ∈ T.neighborFinset x := (T.mem_neighborFinset x v).2 hx.symm
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_erase_add_one hy_mem, ← Finset.card_erase_add_one hv_mem,
    ← neighborFinset_suppressVertex_erase_left hT hN hxy, Finset.card_map]

/-- Suppressing a degree-2 vertex preserves the degree of every remaining vertex. -/
theorem suppressVertex_degree {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (_hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) (a : {u : V // u ≠ v}) :
    (suppressVertex T v x y).degree a = T.degree a.1 := by
  by_cases hax : a.1 = x
  · exact suppressVertex_degree_left hT hN hxy hax
  · by_cases hay : a.1 = y
    · rw [← (suppressVertexSwapIso T v x y).degree_eq a]
      exact suppressVertex_degree_left hT (hN.trans (Finset.pair_comm x y)) hxy.symm hay
    · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← neighborFinset_suppressVertex_of_ne hN hxy hax hay, Finset.card_map]

private lemma neighborFinset_suppressVertex_erase_right {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V}
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) :
    let hx := (adj_left_of_neighborFinset_pair hN).ne.symm
    let hy := (adj_right_of_neighborFinset_pair hN).ne.symm
    (((suppressVertex T v x y).neighborFinset ⟨y, hy⟩).erase ⟨x, hx⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset y).erase v := by
  have hxy_nadj := not_adj_of_neighborFinset_pair hT hN hxy
  ext w
  simp only [Finset.mem_map, Finset.mem_erase, mem_neighborFinset,
    Function.Embedding.coeFn_mk, suppressVertex_adj_of_ne T v hxy]
  constructor
  · rintro ⟨⟨z, hzv⟩, ⟨hzne, hTz | ⟨hxy', _⟩ | ⟨_, hzx⟩⟩, rfl⟩
    · exact ⟨hzv, hTz⟩
    · exact False.elim (hxy hxy'.symm)
    · exact False.elim (hzne (Subtype.ext hzx))
  · rintro ⟨hwv, hTyw⟩
    have hwx : w ≠ x := fun h ↦ hxy_nadj (h ▸ hTyw).symm
    refine ⟨⟨w, hwv⟩, ⟨fun h ↦ hwx (congrArg Subtype.val h), Or.inl hTyw⟩, rfl⟩

private lemma llyDistortion_suppressVertex_le_of_isLeaf_left {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) (hx_leaf : T.IsLeaf x) :
    llyDistortion (suppressVertex T v x y) ≤ llyDistortion T := by
  let T' := suppressVertex T v x y
  have hT' := suppressVertex_isTree hT hdeg hN hxy
  have hx := adj_left_of_neighborFinset_pair hN
  have hy := adj_right_of_neighborFinset_pair hN
  let x' : {u : V // u ≠ v} := ⟨x, hx.ne.symm⟩
  let y' : {u : V // u ≠ v} := ⟨y, hy.ne.symm⟩
  have hxy' : T'.Adj x' y' := (suppressVertex_adj_of_ne T v hxy _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hx'_leaf : T'.IsLeaf x' := by
    rw [isLeaf_iff_degree_eq_one, suppressVertex_degree hT hdeg hN hxy]
    exact (T.isLeaf_iff_degree_eq_one).1 hx_leaf
  let wStar := canonicalTreeWeight T hT
  have hwStar_pos := isPosEdgeSetWeight_canonicalTreeWeight hT
  have hwStar_adm := isAdmissibleWeight_canonicalTreeWeight hT
  let b : ℝ := wStar ⟨s(v, y), hy⟩
  let w' : T'.edgeSet → ℝ := fun e ↦
    if e.1 = s(x', y') then b
    else Sym2.lift ⟨fun u w ↦ T.edgeWeightFun wStar u.1 w.1,
      fun u w ↦ T.edgeWeightFun_symm wStar u.1 w.1⟩ e.1
  have hw'_edge {u w : {z : V // z ≠ v}} (huw : T'.Adj u w) (hne : s(u, w) ≠ s(x', y')) :
      T'.edgeWeightFun w' u w = T.edgeWeightFun wStar u.1 w.1 := by
    rw [T'.edgeWeightFun_of_adj w' huw]
    change (if (s(u, w) : Sym2 {z : V // z ≠ v}) = s(x', y') then b else
      T.edgeWeightFun wStar u.1 w.1) = _
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  have hw'_xy : T'.edgeWeightFun w' x' y' = b := by
    rw [T'.edgeWeightFun_of_adj w' hxy']
    change (if (s(x', y') : Sym2 {z : V // z ≠ v}) = s(x', y') then b else _) = b
    simp
  have hw'_pos : T'.IsPosEdgeSetWeight w' := by
    rw [T'.isPosEdgeSetWeight_iff]
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      by_cases hpair : s(u, w) = s(x', y')
      · simp only [w', hpair, ↓reduceIte]; exact hwStar_pos.pos _
      · have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hpair rfl)
          · exact False.elim (hpair Sym2.eq_swap)
        simpa [w', hpair, T.edgeWeightFun_of_adj wStar hTuw] using
          hwStar_pos.pos ⟨s(u.1, w.1), hTuw⟩
  have hdeg_eq : ∀ u : {z : V // z ≠ v}, u ≠ x' →
      T'.edgeWeightedDegree w' u = T.edgeWeightedDegree wStar u.1 := by
    intro u hux
    by_cases huy : u = y'
    · subst huy
      have hx_mem : x' ∈ T'.neighborFinset y' := (T'.mem_neighborFinset y' x').2 hxy'.symm
      have hv_mem : v ∈ T.neighborFinset y := (T.mem_neighborFinset y v).2 hy.symm
      rw [edgeWeightedDegree_def, edgeWeightedDegree_def,
        ← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hv_mem,
        ← neighborFinset_suppressVertex_erase_right hT hN hxy, Finset.sum_map]
      have hfst : T'.edgeWeightFun w' y' x' = T.edgeWeightFun wStar y v := by
        rw [T'.edgeWeightFun_symm, hw'_xy, T.edgeWeightFun_of_adj wStar hy.symm]
        exact congrArg wStar (Subtype.ext Sym2.eq_swap)
      rw [hfst]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun z hz ↦ ?_)
      have hzx : z ≠ x' := Finset.ne_of_mem_erase hz
      have hyz : T'.Adj y' z := (T'.mem_neighborFinset y' z).1 (Finset.mem_of_mem_erase hz)
      exact hw'_edge hyz fun h ↦ by
        rcases Sym2.eq_iff.1 h with ⟨hyx, _⟩ | ⟨_, hzx'⟩
        · exact hxy (congrArg Subtype.val hyx).symm
        · exact hzx hzx'
    · have hux1 : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
      have huy1 : u.1 ≠ y := fun h ↦ huy (Subtype.ext h)
      rw [edgeWeightedDegree_def, edgeWeightedDegree_def,
        ← neighborFinset_suppressVertex_of_ne hN hxy hux1 huy1, Finset.sum_map]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have huz : T'.Adj u z := (T'.mem_neighborFinset u z).1 hz
      exact hw'_edge huz fun h ↦ by
        rcases Sym2.eq_iff.1 h with ⟨hux', _⟩ | ⟨huy', _⟩
        · exact hux hux'
        · exact huy huy'
  have hw'_adm : IsAdmissibleWeight T' w' := by
    refine (isAdmissibleWeight_iff T' w').2 ⟨hw'_pos, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u w =>
      rw [T'.edgeWeightedLinLuYau_mk w' he]
      by_cases hpair : s(u, w) = s(x', y')
      · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (leaf_curvature_formula hw'_pos hx'_leaf he).2.le
        · rw [T'.weightedLinLuYau_comm]
          exact (leaf_curvature_formula hw'_pos hx'_leaf he.symm).2.le
      · have hu_ne : u ≠ x' := fun h ↦ by
          have hw' : w = y' := hx'_leaf.eq_of_adj (h ▸ he) hxy'
          exact hpair (by rw [h, hw'])
        have hw_ne : w ≠ x' := fun h ↦ by
          have hu' : u = y' := hx'_leaf.eq_of_adj (h ▸ he).symm hxy'
          exact hpair (by rw [h, hu', Sym2.eq_swap])
        have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h
          · exact False.elim (hu_ne (Subtype.ext h1))
          · exact False.elim (hw_ne (Subtype.ext h2))
        rw [treeLike_curvature_formula hw'_pos (T'.isTreeLikeEdge_of_isAcyclic hT'.isAcyclic he),
          hw'_edge he hpair, hdeg_eq u hu_ne, hdeg_eq w hw_ne,
          ← treeLike_curvature_formula hwStar_pos (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hTuw),
          ← T.edgeWeightedLinLuYau_mk wStar hTuw]
        exact hwStar_adm.curv_nonneg ⟨s(u.1, w.1), hTuw⟩
  have : Nonempty T'.edgeSet := ⟨⟨s(x', y'), hxy'⟩⟩
  have : Nonempty T.edgeSet := ⟨⟨s(v, x), hx⟩⟩
  let D : ℝ := sSup (Set.range wStar)
  have hbounds : ∀ e : T'.edgeSet, 1 ≤ w' e ∧ w' e ≤ D := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      by_cases hpair : s(u, w) = s(x', y')
      · simp only [w', hpair, ↓reduceIte]
        exact ⟨one_le_canonicalTreeWeight hT _,
          le_csSup (Set.finite_range wStar).bddAbove ⟨⟨s(v, y), hy⟩, rfl⟩⟩
      · have hu_ne : u ≠ x' := fun h ↦ by
          have hw' : w = y' := hx'_leaf.eq_of_adj (h ▸ he) hxy'
          exact hpair (by rw [h, hw'])
        have hw_ne : w ≠ x' := fun h ↦ by
          have hu' : u = y' := hx'_leaf.eq_of_adj (h ▸ he).symm hxy'
          exact hpair (by rw [h, hu', Sym2.eq_swap])
        have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h
          · exact False.elim (hu_ne (Subtype.ext h1))
          · exact False.elim (hw_ne (Subtype.ext h2))
        have heq : w' ⟨s(u, w), he⟩ = wStar ⟨s(u.1, w.1), hTuw⟩ := by
          simpa [T'.edgeWeightFun_of_adj w' he, T.edgeWeightFun_of_adj wStar hTuw] using
            hw'_edge he hpair
        rw [heq]
        exact ⟨one_le_canonicalTreeWeight hT _,
          le_csSup (Set.finite_range wStar).bddAbove ⟨_, rfl⟩⟩
  calc llyDistortion T' ≤ weightDistortion T' w' := llyDistortion_le_of_admissible hw'_adm
    _ ≤ ((D / 1 : ℝ) : EReal) := weightDistortion_le_of_bounds zero_lt_one hbounds
    _ = llyDistortion T := by
      rw [div_one, ← llyDistortion_eq_sSup_canonicalTreeWeight hT]

private lemma llyDistortion_suppressVertex_le_of_not_isLeaf_of_le {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y)
    (hx_nl : ¬ T.IsLeaf x) (hy_nl : ¬ T.IsLeaf y)
    (hle : canonicalTreeWeight T hT ⟨s(x, v), (adj_left_of_neighborFinset_pair hN).symm⟩ ≤
      canonicalTreeWeight T hT ⟨s(v, y), adj_right_of_neighborFinset_pair hN⟩) :
    llyDistortion (suppressVertex T v x y) ≤ llyDistortion T := by
  classical
  let T' := suppressVertex T v x y
  have hT' := suppressVertex_isTree hT hdeg hN hxy
  have hx := adj_left_of_neighborFinset_pair hN
  have hy := adj_right_of_neighborFinset_pair hN
  let x' : {u : V // u ≠ v} := ⟨x, hx.ne.symm⟩
  let y' : {u : V // u ≠ v} := ⟨y, hy.ne.symm⟩
  have hxy' : T'.Adj x' y' := (suppressVertex_adj_of_ne T v hxy _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let S : Set {u : V // u ≠ v} := {u | u.1 ∈ T.bridgeReachSet x v}
  have hcut : T'.IsBridgeCut S x' y' := suppressVertex_isBridgeCut_left hT hN hxy
  have hS_adj : ∀ {u w : {z : V // z ≠ v}}, T'.Adj u w → s(u, w) ≠ s(x', y') → (u ∈ S ↔ w ∈ S) := by
    intro u w huw hne
    have hc := (isBridgeCut_def T' S x' y').1 hcut
    constructor
    · intro hu; by_contra hw
      obtain ⟨rfl, rfl⟩ := hc.2.2.2 huw hu hw; exact hne rfl
    · intro hw; by_contra hu
      obtain ⟨rfl, rfl⟩ := hc.2.2.2 huw.symm hw hu; exact hne Sym2.eq_swap
  let wStar := canonicalTreeWeight T hT
  have hwStar_pos := isPosEdgeSetWeight_canonicalTreeWeight hT
  have hwStar_adm := isAdmissibleWeight_canonicalTreeWeight hT
  let a : ℝ := wStar ⟨s(x, v), hx.symm⟩
  let b : ℝ := wStar ⟨s(v, y), hy⟩
  have ha1 : 1 ≤ a := one_le_canonicalTreeWeight hT _
  have hb1 : 1 ≤ b := one_le_canonicalTreeWeight hT _
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  let c : ℝ := b / a
  have hc_pos : 0 < c := div_pos hb_pos ha_pos
  have hc_ge1 : 1 ≤ c := (one_le_div ha_pos).2 hle
  let w' : T'.edgeSet → ℝ := fun e ↦
    if e.1 = s(x', y') then b
    else (if ∀ z ∈ e.1, z ∈ S then c else 1) *
      Sym2.lift ⟨fun u w ↦ T.edgeWeightFun wStar u.1 w.1,
        fun u w ↦ T.edgeWeightFun_symm wStar u.1 w.1⟩ e.1
  have hw'_xy : T'.edgeWeightFun w' x' y' = b := by
    rw [T'.edgeWeightFun_of_adj w' hxy']
    change (if (s(x', y') : Sym2 {z : V // z ≠ v}) = s(x', y') then b else _) = b
    simp
  have hw'_in {u w : {z : V // z ≠ v}} (huw : T'.Adj u w) (hne : s(u, w) ≠ s(x', y'))
      (huS : u ∈ S) : T'.edgeWeightFun w' u w = c * T.edgeWeightFun wStar u.1 w.1 := by
    have hwS : w ∈ S := (hS_adj huw hne).1 huS
    have hall : ∀ z ∈ (s(u, w) : Sym2 {z : V // z ≠ v}), z ∈ S := by
      intro z hz; simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
    rw [T'.edgeWeightFun_of_adj w' huw]
    change (if (s(u, w) : Sym2 {z : V // z ≠ v}) = s(x', y') then b else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
    rfl
  have hw'_out {u w : {z : V // z ≠ v}} (huw : T'.Adj u w) (hne : s(u, w) ≠ s(x', y'))
      (huS : u ∉ S) : T'.edgeWeightFun w' u w = T.edgeWeightFun wStar u.1 w.1 := by
    have hnall : ¬ ∀ z ∈ (s(u, w) : Sym2 {z : V // z ≠ v}), z ∈ S :=
      fun h ↦ huS (h u (Sym2.mem_mk_left u w))
    rw [T'.edgeWeightFun_of_adj w' huw]
    change (if (s(u, w) : Sym2 {z : V // z ≠ v}) = s(x', y') then b else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnall h), one_mul]
    rfl
  have hw'_pos : T'.IsPosEdgeSetWeight w' := by
    rw [T'.isPosEdgeSetWeight_iff]
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      by_cases hpair : s(u, w) = s(x', y')
      · simp only [w', hpair, ↓reduceIte]; exact hb_pos
      · have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hpair rfl)
          · exact False.elim (hpair Sym2.eq_swap)
        rw [← T'.edgeWeightFun_of_adj w' he]
        by_cases huS : u ∈ S
        · rw [hw'_in he hpair huS, T.edgeWeightFun_of_adj wStar hTuw]
          exact mul_pos hc_pos (hwStar_pos.pos _)
        · rw [hw'_out he hpair huS, T.edgeWeightFun_of_adj wStar hTuw]
          exact hwStar_pos.pos _
  have hload_x : compLoad T' w' x' y' = c * compLoad T wStar x v := by
    rw [compLoad_eq_sum_erase T' w' hxy', compLoad_eq_sum_erase T wStar hx.symm,
      ← neighborFinset_suppressVertex_erase_left hT hN hxy, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzy : z ≠ y' := Finset.ne_of_mem_erase hz
    have hxz : T'.Adj x' z := (T'.mem_neighborFinset x' z).1 (Finset.mem_of_mem_erase hz)
    have hne : s(x', z) ≠ s(x', y') := fun h ↦ by
      rcases Sym2.eq_iff.1 h with ⟨_, hzy'⟩ | ⟨hxy', _⟩
      · exact hzy hzy'
      · exact hxy (congrArg Subtype.val hxy')
    exact hw'_in hxz hne (T.self_mem_bridgeReachSet x v)
  have hload_y : compLoad T' w' y' x' = compLoad T wStar y v := by
    rw [compLoad_eq_sum_erase T' w' hxy'.symm, compLoad_eq_sum_erase T wStar hy.symm,
      ← neighborFinset_suppressVertex_erase_right hT hN hxy, Finset.sum_map]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzx : z ≠ x' := Finset.ne_of_mem_erase hz
    have hyz : T'.Adj y' z := (T'.mem_neighborFinset y' z).1 (Finset.mem_of_mem_erase hz)
    have hne : s(y', z) ≠ s(x', y') := fun h ↦ by
      rcases Sym2.eq_iff.1 h with ⟨hyx, _⟩ | ⟨_, hzx'⟩
      · exact hxy (congrArg Subtype.val hyx).symm
      · exact hzx hzx'
    exact hw'_out hyz hne ((isBridgeCut_def T' S x' y').1 hcut).2.2.1
  have hdeg_in : ∀ u ∈ S, T'.edgeWeightedDegree w' u = c * T.edgeWeightedDegree wStar u.1 := by
    intro u huS
    by_cases hux : u = x'
    · subst hux
      have h1 : T'.edgeWeightedDegree w' x' = T'.edgeWeightFun w' x' y' + compLoad T' w' x' y' := by
        rw [compLoad_def]; ring
      have h2 : T.edgeWeightedDegree wStar x =
          T.edgeWeightFun wStar x v + compLoad T wStar x v := by
        rw [compLoad_def]; ring
      have hca : c * T.edgeWeightFun wStar x v = b := by
        rw [T.edgeWeightFun_of_adj wStar hx.symm]
        change c * a = b; dsimp only [c]; exact div_mul_cancel₀ b ha_pos.ne'
      rw [h1, h2, mul_add, hca, hw'_xy, hload_x]
    · have huy : u ≠ y' := fun h ↦ ((isBridgeCut_def T' S x' y').1 hcut).2.2.1 (h ▸ huS)
      have hux1 : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
      have huy1 : u.1 ≠ y := fun h ↦ huy (Subtype.ext h)
      rw [edgeWeightedDegree_def, edgeWeightedDegree_def,
        ← neighborFinset_suppressVertex_of_ne hN hxy hux1 huy1, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have huz : T'.Adj u z := (T'.mem_neighborFinset u z).1 hz
      have hne : s(u, z) ≠ s(x', y') := fun h ↦ by
        rcases Sym2.eq_iff.1 h with ⟨hux', _⟩ | ⟨huy', _⟩
        · exact hux hux'
        · exact huy huy'
      exact hw'_in huz hne huS
  have hdeg_out : ∀ u ∉ S, T'.edgeWeightedDegree w' u = T.edgeWeightedDegree wStar u.1 := by
    intro u huS
    by_cases huy : u = y'
    · subst huy
      have h1 : T'.edgeWeightedDegree w' y' = T'.edgeWeightFun w' y' x' + compLoad T' w' y' x' := by
        rw [compLoad_def]; ring
      have h2 : T.edgeWeightedDegree wStar y =
          T.edgeWeightFun wStar y v + compLoad T wStar y v := by
        rw [compLoad_def]; ring
      have hby : T'.edgeWeightFun w' y' x' = T.edgeWeightFun wStar y v := by
        rw [T'.edgeWeightFun_symm, hw'_xy, T.edgeWeightFun_of_adj wStar hy.symm]
        exact congrArg wStar (Subtype.ext Sym2.eq_swap)
      rw [h1, h2, hby, hload_y]
    · have hux : u ≠ x' := fun h ↦ huS (h ▸ T.self_mem_bridgeReachSet x v)
      have hux1 : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
      have huy1 : u.1 ≠ y := fun h ↦ huy (Subtype.ext h)
      rw [edgeWeightedDegree_def, edgeWeightedDegree_def,
        ← neighborFinset_suppressVertex_of_ne hN hxy hux1 huy1, Finset.sum_map]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have huz : T'.Adj u z := (T'.mem_neighborFinset u z).1 hz
      have hne : s(u, z) ≠ s(x', y') := fun h ↦ by
        rcases Sym2.eq_iff.1 h with ⟨hux', _⟩ | ⟨huy', _⟩
        · exact hux hux'
        · exact huy huy'
      exact hw'_out huz hne huS
  have hv_nl : ¬ T.IsLeaf v := by
    rw [T.isLeaf_iff_degree_eq_one, hdeg]; decide
  have hload_vx : compLoad T wStar v x = b := by
    rw [compLoad_eq_sum_erase T wStar hx, hN, Finset.erase_insert (by simpa using hxy),
      Finset.sum_singleton, T.edgeWeightFun_of_adj wStar hy]
  have hload_vy : compLoad T wStar v y = a := by
    rw [compLoad_eq_sum_erase T wStar hy, hN, Finset.pair_comm x y,
      Finset.erase_insert (by simpa using hxy.symm), Finset.sum_singleton,
      T.edgeWeightFun_of_adj wStar hx]
    exact congrArg wStar (Subtype.ext Sym2.eq_swap)
  have hAx_eq : compLoad T wStar x v * b = a ^ 2 := by
    have hnp : IsNonPendantEdge T ⟨s(x, v), hx.symm⟩ :=
      (isNonPendantEdge_mk_iff T hx.symm).2 ⟨hx_nl, hv_nl⟩
    have hz := edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hT hnp
    rw [T.edgeWeightedLinLuYau_mk wStar hx.symm,
      treeLike_curvature_eq_zero_iff hwStar_pos
        (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hx.symm),
      ← compLoad_def, T.edgeWeightFun_symm wStar x v, ← compLoad_def,
      T.edgeWeightFun_of_adj wStar hx, hload_vx] at hz
    have hswap : (⟨s(v, x), hx⟩ : T.edgeSet) = ⟨s(x, v), hx.symm⟩ := Subtype.ext Sym2.eq_swap
    rwa [hswap] at hz
  have hAy_eq : a * compLoad T wStar y v = b ^ 2 := by
    have hnp : IsNonPendantEdge T ⟨s(v, y), hy⟩ :=
      (isNonPendantEdge_mk_iff T hy).2 ⟨hv_nl, hy_nl⟩
    have hz := edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hT hnp
    rw [T.edgeWeightedLinLuYau_mk wStar hy,
      treeLike_curvature_eq_zero_iff hwStar_pos (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hy),
      ← compLoad_def, T.edgeWeightFun_symm wStar v y, ← compLoad_def,
      T.edgeWeightFun_of_adj wStar hy.symm, hload_vy] at hz
    have hswap : (⟨s(y, v), hy.symm⟩ : T.edgeSet) = ⟨s(v, y), hy⟩ := Subtype.ext Sym2.eq_swap
    rwa [hswap] at hz
  have hw'_adm : IsAdmissibleWeight T' w' := by
    refine (isAdmissibleWeight_iff T' w').2 ⟨hw'_pos, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u w =>
      rw [T'.edgeWeightedLinLuYau_mk w' he]
      by_cases hpair : s(u, w) = s(x', y')
      · have hxy_curv : 0 ≤ T'.weightedLinLuYau w' x' y' := by
          rw [treeLike_curvature_nonneg_iff hw'_pos
            (T'.isTreeLikeEdge_of_isAcyclic hT'.isAcyclic hxy'),
            ← compLoad_def, T'.edgeWeightFun_symm w' x' y', ← compLoad_def,
            T'.edgeWeightFun_symm w' y' x', hw'_xy, hload_x, hload_y]
          have hprod : c * compLoad T wStar x v * compLoad T wStar y v = b ^ 2 := by
            apply mul_left_cancel₀ ha_pos.ne'
            calc a * (c * compLoad T wStar x v * compLoad T wStar y v)
                = (compLoad T wStar x v * b) * compLoad T wStar y v := by
                    dsimp only [c]; field_simp [ha_pos.ne']
              _ = a ^ 2 * compLoad T wStar y v := by rw [hAx_eq]
              _ = a * (a * compLoad T wStar y v) := by ring
              _ = a * b ^ 2 := by rw [hAy_eq]
          exact hprod.le
        rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy_curv
        · rw [T'.weightedLinLuYau_comm]; exact hxy_curv
      · have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hpair rfl)
          · exact False.elim (hpair Sym2.eq_swap)
        rw [treeLike_curvature_formula hw'_pos (T'.isTreeLikeEdge_of_isAcyclic hT'.isAcyclic he)]
        have hTuw_curv : 0 ≤ 2 * T.edgeWeightFun wStar u.1 w.1 *
            ((T.edgeWeightedDegree wStar u.1)⁻¹ + (T.edgeWeightedDegree wStar w.1)⁻¹) - 2 := by
          rw [← treeLike_curvature_formula hwStar_pos
            (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hTuw),
            ← T.edgeWeightedLinLuYau_mk wStar hTuw]
          exact hwStar_adm.curv_nonneg ⟨s(u.1, w.1), hTuw⟩
        by_cases huS : u ∈ S
        · have hwS : w ∈ S := (hS_adj he hpair).1 huS
          rw [hw'_in he hpair huS, hdeg_in u huS, hdeg_in w hwS]
          have hdu := T.edgeWeightedDegree_pos_of_adj hwStar_pos hTuw
          have hdw := T.edgeWeightedDegree_pos_of_adj hwStar_pos hTuw.symm
          have hsimp : 2 * (c * T.edgeWeightFun wStar u.1 w.1) *
              ((c * T.edgeWeightedDegree wStar u.1)⁻¹ +
                (c * T.edgeWeightedDegree wStar w.1)⁻¹) - 2 =
              2 * T.edgeWeightFun wStar u.1 w.1 *
                ((T.edgeWeightedDegree wStar u.1)⁻¹ +
                  (T.edgeWeightedDegree wStar w.1)⁻¹) - 2 := by
            field_simp [hc_pos.ne', hdu.ne', hdw.ne']
          rw [hsimp]
          exact hTuw_curv
        · have hwS : w ∉ S := fun hw ↦ huS ((hS_adj he hpair).2 hw)
          rw [hw'_out he hpair huS, hdeg_out u huS, hdeg_out w hwS]
          exact hTuw_curv
  have : Nonempty T'.edgeSet := ⟨⟨s(x', y'), hxy'⟩⟩
  have : Nonempty T.edgeSet := ⟨⟨s(v, x), hx⟩⟩
  let D : ℝ := sSup (Set.range wStar)
  have hle_D : ∀ e : T.edgeSet, wStar e ≤ D := fun e ↦
    le_csSup (Set.finite_range wStar).bddAbove ⟨e, rfl⟩
  have hlt_le_a : ∀ {u w : {z : V // z ≠ v}}, a < b → T'.Adj u w → s(u, w) ≠ s(x', y') →
      u ∈ S → T.edgeWeightFun wStar u.1 w.1 ≤ a := by
    intro u w hab huw hne huS
    have hwS : w ∈ S := (hS_adj huw hne).1 huS
    have hTuw : T.Adj u.1 w.1 := by
      rcases (suppressVertex_adj_of_ne T v hxy _ _).1 huw with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact False.elim (hne rfl)
      · exact False.elim (hne Sym2.eq_swap)
    by_cases hp : IsPendantEdge T ⟨s(u.1, w.1), hTuw⟩
    · rw [T.edgeWeightFun_of_adj wStar hTuw]
      dsimp only [wStar]
      rw [canonicalTreeWeight_of_isPendantEdge hT hp]
      exact ha1
    · have hnp : IsNonPendantEdge T ⟨s(u.1, w.1), hTuw⟩ := (isNonPendantEdge_iff _ _).2 hp
      have hAx_lt_b : compLoad T wStar x v < b := by
        have ha2 : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
        nlinarith
      have hdx_lt_dv : T.edgeWeightedDegree wStar x < T.edgeWeightedDegree wStar v := by
        have h1 : T.edgeWeightedDegree wStar x = compLoad T wStar x v + a := by
          rw [compLoad_def, T.edgeWeightFun_of_adj wStar hx.symm]; ring
        have h2 : T.edgeWeightedDegree wStar v = a + b := by
          rw [edgeWeightedDegree_def, hN, Finset.sum_pair hxy, T.edgeWeightFun_of_adj wStar hx,
            T.edgeWeightFun_of_adj wStar hy]
          exact congrArg (· + b) (congrArg wStar (Subtype.ext Sym2.eq_swap))
        linarith
      have hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau wStar e = 0 :=
        fun e he ↦ edgeWeightedLinLuYau_canonicalTreeWeight_of_isNonPendantEdge hT he
      have hmono : ∀ (n : ℕ) {z₁ z₂ : V}, z₁ ∈ hT.sector v x →
          (hc : hT.IsChild v z₁ z₂) → IsNonPendantEdge T ⟨s(z₁, z₂), hc.adj⟩ →
          T.vertexLength v z₁ = n →
          T.edgeWeightedDegree wStar z₂ < T.edgeWeightedDegree wStar z₁ ∧
            T.edgeWeightFun wStar z₁ z₂ < a := by
        intro n
        induction n with
        | zero =>
          intro z₁ z₂ hz₁ _ _ hlen
          have h1 := hT.vertexLength_le_of_isAncestor ((hT.mem_sector_iff).1 hz₁)
          have h2 := hT.vertexLength_pos_of_ne hx.ne.symm
          omega
        | succ n ih =>
          intro z₁ z₂ hz₁ hc hnp_c hlen
          have hz₁_ne_v : z₁ ≠ v := fun h ↦ by rw [h, vertexLength_self] at hlen; omega
          have hz₂_ne_v : z₂ ≠ v := hc.ne_root
          have hnp_c_symm : IsNonPendantEdge T ⟨s(z₂, z₁), hc.adj.symm⟩ := by
            have := (isNonPendantEdge_mk_iff T hc.adj).1 hnp_c
            exact (isNonPendantEdge_mk_iff T hc.adj.symm).2 ⟨this.2, this.1⟩
          by_cases hz₁x : z₁ = x
          · have hxz₂ : T.Adj x z₂ := hz₁x ▸ hc.adj
            have hnp_xz₂ : IsNonPendantEdge T ⟨s(x, z₂), hxz₂⟩ := by
              simpa [hz₁x] using hnp_c
            have hnp_z₂x : IsNonPendantEdge T ⟨s(z₂, x), hxz₂.symm⟩ := by
              simpa [hz₁x] using hnp_c_symm
            have hnp_xv : IsNonPendantEdge T ⟨s(x, v), hx.symm⟩ :=
              (isNonPendantEdge_mk_iff T hx.symm).2 ⟨hx_nl, hv_nl⟩
            have hdz₂ := one_outgoing_edge hT.isAcyclic hwStar_pos hzero hx.symm hxz₂
              hz₂_ne_v hnp_xv hnp_xz₂ hdx_lt_dv
            have hlt_w := edgeWeightFun_lt_along_oriented hT.isAcyclic hwStar_pos hzero
              hxz₂.symm hx.symm hnp_z₂x hnp_xv hdz₂ hdx_lt_dv
            rw [T.edgeWeightFun_symm wStar z₂ x, T.edgeWeightFun_of_adj wStar hx.symm] at hlt_w
            simpa [hz₁x] using And.intro hdz₂ hlt_w
          · let p := hT.treeParent v z₁
            have hp_child : hT.IsChild v p z₁ := hT.isChild_treeParent hz₁_ne_v
            have hp_len : T.vertexLength v p = n := by
              have := hT.vertexLength_treeParent_add_one hz₁_ne_v
              dsimp only [p]; omega
            have hp_sec : p ∈ hT.sector v x := by
              rw [hT.mem_sector_iff] at hz₁ ⊢
              rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hz₁_ne_v).1 hz₁ with h | h
              · exact False.elim (hz₁x h.symm)
              · exact h
            have hnp_p : IsNonPendantEdge T ⟨s(p, z₁), hp_child.adj⟩ := by
              rw [isNonPendantEdge_mk_iff]
              refine ⟨?_, ((isNonPendantEdge_mk_iff T hc.adj).1 hnp_c).1⟩
              by_cases hpx : p = x
              · exact hpx ▸ hx_nl
              · have hp_ne_v : p ≠ v := fun h ↦ by
                  have h1 := hT.vertexLength_le_of_isAncestor ((hT.mem_sector_iff).1 hp_sec)
                  have h2 := hT.vertexLength_pos_of_ne hx.ne.symm
                  rw [h, vertexLength_self] at h1; omega
                intro hp_leaf
                have hq_adj := (hT.adj_treeParent hp_ne_v).symm
                have hqz : hT.treeParent v p = z₁ := hp_leaf.eq_of_adj hq_adj hp_child.adj
                have hl := hT.vertexLength_treeParent_add_one hp_ne_v
                rw [hqz] at hl; omega
            obtain ⟨hd_z₁p, hw_pz₁⟩ := ih hp_sec hp_child hnp_p hp_len
            have hzp : z₂ ≠ p := fun h ↦ by
              have h1 := hc.vertexLength_eq
              rw [h, hp_len, hlen] at h1; omega
            have hnp_p_symm : IsNonPendantEdge T ⟨s(z₁, p), hp_child.adj.symm⟩ := by
              have := (isNonPendantEdge_mk_iff T hp_child.adj).1 hnp_p
              exact (isNonPendantEdge_mk_iff T hp_child.adj.symm).2 ⟨this.2, this.1⟩
            have hdz₂ := one_outgoing_edge hT.isAcyclic hwStar_pos hzero hp_child.adj.symm hc.adj
              hzp hnp_p_symm hnp_c hd_z₁p
            have hlt_w := edgeWeightFun_lt_along_oriented hT.isAcyclic hwStar_pos hzero
              hc.adj.symm hp_child.adj.symm hnp_c_symm hnp_p_symm hdz₂ hd_z₁p
            rw [T.edgeWeightFun_symm wStar z₂ z₁, T.edgeWeightFun_symm wStar z₁ p] at hlt_w
            exact ⟨hdz₂, hlt_w.trans hw_pz₁⟩
      dsimp only [S] at huS hwS
      rw [hT.bridgeReachSet_eq_sector hx] at huS hwS
      rcases (hT.adj_iff_isChild_or_isChild (o := v)).1 hTuw with hc | hc
      · exact (hmono (T.vertexLength v u.1) huS hc hnp rfl).2.le
      · have hnp_symm : IsNonPendantEdge T ⟨s(w.1, u.1), hc.adj⟩ := by
          have := (isNonPendantEdge_mk_iff T hTuw).1 hnp
          exact (isNonPendantEdge_mk_iff T hc.adj).2 ⟨this.2, this.1⟩
        rw [T.edgeWeightFun_symm]
        exact (hmono (T.vertexLength v w.1) hwS hc hnp_symm rfl).2.le
  have hbounds : ∀ e : T'.edgeSet, 1 ≤ w' e ∧ w' e ≤ D := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      by_cases hpair : s(u, w) = s(x', y')
      · simp only [w', hpair, ↓reduceIte]
        exact ⟨hb1, hle_D ⟨s(v, y), hy⟩⟩
      · have hTuw : T.Adj u.1 w.1 := by
          rcases (suppressVertex_adj_of_ne T v hxy _ _).1 he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hpair rfl)
          · exact False.elim (hpair Sym2.eq_swap)
        rw [← T'.edgeWeightFun_of_adj w' he]
        by_cases huS : u ∈ S
        · rw [hw'_in he hpair huS]
          refine ⟨one_le_mul_of_one_le_of_one_le hc_ge1 ?_, ?_⟩
          · rw [T.edgeWeightFun_of_adj wStar hTuw]; exact one_le_canonicalTreeWeight hT _
          · rcases eq_or_lt_of_le hle with hab | hab
            · have hab' : a = b := hab
              have hc1 : c = 1 := by dsimp only [c]; rw [hab', div_self hb_pos.ne']
              rw [hc1, one_mul, T.edgeWeightFun_of_adj wStar hTuw]; exact hle_D _
            · calc c * T.edgeWeightFun wStar u.1 w.1 ≤ c * a :=
                  mul_le_mul_of_nonneg_left (hlt_le_a hab he hpair huS) hc_pos.le
                _ = b := by dsimp only [c]; exact div_mul_cancel₀ b ha_pos.ne'
                _ ≤ D := hle_D ⟨s(v, y), hy⟩
        · rw [hw'_out he hpair huS, T.edgeWeightFun_of_adj wStar hTuw]
          exact ⟨one_le_canonicalTreeWeight hT _, hle_D _⟩
  calc llyDistortion T' ≤ weightDistortion T' w' := llyDistortion_le_of_admissible hw'_adm
    _ ≤ ((D / 1 : ℝ) : EReal) := weightDistortion_le_of_bounds zero_lt_one hbounds
    _ = llyDistortion T := by
      rw [div_one, ← llyDistortion_eq_sSup_canonicalTreeWeight hT]

/-- Suppressing a degree-2 vertex in a finite tree does not increase `DN_LLY`. -/
theorem llyDistortion_suppressVertex_le {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) :
    llyDistortion (suppressVertex T v x y) ≤ llyDistortion T := by
  by_cases hx_leaf : T.IsLeaf x
  · exact llyDistortion_suppressVertex_le_of_isLeaf_left hT hdeg hN hxy hx_leaf
  · by_cases hy_leaf : T.IsLeaf y
    · rw [llyDistortion_eq_of_iso (suppressVertexSwapIso T v x y)]
      exact llyDistortion_suppressVertex_le_of_isLeaf_left hT hdeg
        (hN.trans (Finset.pair_comm x y)) hxy.symm hy_leaf
    · have hx := adj_left_of_neighborFinset_pair hN
      have hy := adj_right_of_neighborFinset_pair hN
      rcases le_total (canonicalTreeWeight T hT ⟨s(x, v), hx.symm⟩)
          (canonicalTreeWeight T hT ⟨s(v, y), hy⟩) with hle | hle
      · exact llyDistortion_suppressVertex_le_of_not_isLeaf_of_le hT hdeg hN hxy
          hx_leaf hy_leaf hle
      · rw [llyDistortion_eq_of_iso (suppressVertexSwapIso T v x y)]
        have hle' : canonicalTreeWeight T hT ⟨s(y, v), hy.symm⟩ ≤
            canonicalTreeWeight T hT ⟨s(v, x), hx⟩ := by
          have h1 : (⟨s(y, v), hy.symm⟩ : T.edgeSet) = ⟨s(v, y), hy⟩ := Subtype.ext Sym2.eq_swap
          have h2 : (⟨s(x, v), hx.symm⟩ : T.edgeSet) = ⟨s(v, x), hx⟩ := Subtype.ext Sym2.eq_swap
          rwa [h1, ← h2]
        exact llyDistortion_suppressVertex_le_of_not_isLeaf_of_le hT hdeg
          (hN.trans (Finset.pair_comm x y)) hxy.symm hy_leaf hx_leaf hle'

end OneSuppression

end Papers.arxiv_2609_12125
