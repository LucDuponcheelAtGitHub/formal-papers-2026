module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Ulyanov, "Graph Puzzles II.1:
   Counterexamples to Jain's Second Unit Vector Flows Conjecture", arXiv:2603.23328 (v1),
   https://arxiv.org/abs/2603.23328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23328.Defs

import Mathlib.Data.Finset.Card
import PaperLib.Combinatorics.NowhereZeroFlow.Reduction
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Cubic Reduction for Nowhere-Zero Integer `k`-Flows and Tutte's `5`-Flow Conjecture

This module proves the classical cubic reduction for nowhere-zero integer `k`-flows on finite
bridgeless multigraphs (`Graph α β`): if every finite bridgeless cubic ($3$-regular) multigraph
admits a nowhere-zero integer `k`-flow (`2 ≤ k`), then every finite bridgeless multigraph admits
one. In particular, `Graph.TutteCubicFiveFlowConjecture` implies `Graph.TutteFiveFlowConjecture`,
and Jain's two conjectures jointly imply `Graph.TutteFiveFlowConjecture`.

## Main declarations

- `Papers.arxiv_2603_23328.forall_exists_isIntKFlow_of_cubic`: reduction from arbitrary finite
  bridgeless multigraphs to finite bridgeless $3$-regular multigraphs for any `2 ≤ k`.
- `Papers.arxiv_2603_23328.tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture`:
  `Graph.TutteCubicFiveFlowConjecture → Graph.TutteFiveFlowConjecture`.
- `Papers.arxiv_2603_23328.tutteFiveFlowConjecture_of_jain`:
  `Graph.JainUnitVectorFlowConjecture → JainSphereNZ5FlowConjecture →`
  `Graph.TutteFiveFlowConjecture`.
-/

public section

open Finset Set
open scoped Graph Sym2

namespace Papers.arxiv_2603_23328

/-! ### 1. Removing Isolated Vertices and Deleting Loops -/

private def nonIsolatedGraph {α β : Type*} (G : Graph α β) : Graph α β where
  vertexSet := {v ∈ V(G) | ∃ e, G.Inc e v}
  edgeSet := E(G)
  IsLink := G.IsLink
  isLink_symm := G.isLink_symm
  eq_or_eq_of_isLink_of_isLink := G.eq_or_eq_of_isLink_of_isLink
  edge_mem_iff_exists_isLink := G.edge_mem_iff_exists_isLink
  left_mem_of_isLink e _ _ h := ⟨h.left_mem, e, h.inc_left⟩

private instance nonIsolatedGraph_finite_vertexSet {α β : Type*} (G : Graph α β) [Finite V(G)] :
    Finite V(nonIsolatedGraph G) :=
  ((Set.toFinite V(G)).subset fun _ (hx : _ ∈ {v ∈ V(G) | ∃ e, G.Inc e v}) ↦ hx.1).to_subtype

private instance nonIsolatedGraph_finite_edgeSet {α β : Type*} (G : Graph α β) [Finite E(G)] :
    Finite E(nonIsolatedGraph G) :=
  inferInstanceAs (Finite E(G))

private lemma nonIsolatedGraph_not_isBridge {α β : Type*} {G : Graph α β}
    (hbr : ∀ e, ¬ G.IsBridge e) : ∀ e, ¬ (nonIsolatedGraph G).IsBridge e := by
  intro e he
  obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp he.isEdgeCut_singleton
  have hcut : G.edgeCut S = (nonIsolatedGraph G).edgeCut S := by
    ext e'
    simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨u, v, huv, huS, hvS⟩
      exact ⟨u, v, huv, huS, hvS⟩
    · rintro ⟨u, v, huv, huS, hvS⟩
      exact ⟨u, v, huv, huS, hvS⟩
  exact hbr e (Graph.isEdgeCut_iff.mpr ⟨S, hcut.trans hS⟩)

private lemma exists_isIntKFlow_of_nonIsolatedGraph {α β : Type*} {G : Graph α β}
    [Finite E(G)] {k : ℕ}
    (h : ∃ (o' : (nonIsolatedGraph G).Orientation) (F' : E(nonIsolatedGraph G) → ℤ),
      o'.IsIntKFlow k F') :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F := by
  let G' := nonIsolatedGraph G
  obtain ⟨o', F', hF'⟩ := h
  have hF'pair := (o'.isIntKFlow_def k F').mp hF'
  have hF'nz := (o'.isNowhereZeroFlow_def F').mp hF'pair.1
  let o : G.Orientation :=
    { tail := fun e ↦ ⟨(o'.tail e).1, (o'.tail e).2.1⟩
      head := fun e ↦ ⟨(o'.head e).1, (o'.head e).2.1⟩
      isLink := fun e ↦ o'.isLink e }
  let F : E(G) → ℤ := fun e ↦ F' e
  refine ⟨o, F, (o.isIntKFlow_def k F).mpr
    ⟨(o.isNowhereZeroFlow_def F).mpr ⟨(o.isFlow_def F).mpr fun v ↦ ?_,
      fun e ↦ hF'nz.2 e⟩, fun e ↦ hF'pair.2 e⟩⟩
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G')
  classical
  rw [o.boundary_eq_sum]
  by_cases hv : v.1 ∈ V(G')
  · have hflow := (o'.isFlow_def F').mp hF'nz.1 ⟨v.1, hv⟩
    rw [o'.boundary_eq_sum] at hflow
    have hsum_eq :
        (∑ e : E(G) with o.head e = v, F e) - (∑ e : E(G) with o.tail e = v, F e) =
          (∑ e : E(G') with o'.head e = ⟨v.1, hv⟩, F' e) -
            (∑ e : E(G') with o'.tail e = ⟨v.1, hv⟩, F' e) := by
      congr 1
      · refine Finset.sum_bij (fun (e : E(G)) _ ↦ (⟨e.1, e.2⟩ : E(G'))) (fun e he ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
          (fun (e : E(G')) he ↦ ⟨⟨e.1, e.2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hv' : (o.head e).1 = v.1 := congrArg Subtype.val he
          exact Subtype.ext hv'
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hv' : (o'.head e).1 = v.1 := congrArg Subtype.val he
          exact Subtype.ext hv'
      · refine Finset.sum_bij (fun (e : E(G)) _ ↦ (⟨e.1, e.2⟩ : E(G'))) (fun e he ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
          (fun (e : E(G')) he ↦ ⟨⟨e.1, e.2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hv' : (o.tail e).1 = v.1 := congrArg Subtype.val he
          exact Subtype.ext hv'
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hv' : (o'.tail e).1 = v.1 := congrArg Subtype.val he
          exact Subtype.ext hv'
    rw [hsum_eq, hflow]
  · have hno : ∀ e : E(G), ¬ G.Inc e.1 v.1 := fun e hinc ↦ hv ⟨v.2, e.1, hinc⟩
    have hh : (Finset.univ.filter fun e : E(G) ↦ o.head e = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      exact hno e (heq ▸ o.head_inc e)
    have ht : (Finset.univ.filter fun e : E(G) ↦ o.tail e = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      exact hno e (heq ▸ o.tail_inc e)
    simp [hh, ht]

private lemma not_isBridge_deleteEdges_of_isLoopAt {α β : Type*} {G : Graph α β}
    (hbr : ∀ e, ¬ G.IsBridge e) {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v) :
    ∀ e, ¬ (G.deleteEdges {ℓ}).IsBridge e := by
  intro e he
  obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp he.isEdgeCut_singleton
  exact hbr e (Graph.isEdgeCut_iff.mpr ⟨S, by
    rw [← hS, G.edgeCut_deleteEdges, sdiff_singleton_eq_self hl.notMem_edgeCut]⟩)

private lemma exists_isIntKFlow_of_deleteLoop {α β : Type*} {G : Graph α β} [Finite E(G)]
    {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v) {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ (o' : (G.deleteEdges {ℓ}).Orientation) (F' : E(G.deleteEdges {ℓ}) → ℤ),
      o'.IsIntKFlow k F') :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F := by
  classical
  let G' := G.deleteEdges {ℓ}
  have _ : Finite E(G') := Graph.instFiniteEdgeSetDeleteEdges {ℓ}
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G')
  obtain ⟨o', F', hF'⟩ := h
  have hF'pair := (o'.isIntKFlow_def k F').mp hF'
  have hF'nz := (o'.isNowhereZeroFlow_def F').mp hF'pair.1
  have hE' : E(G') = E(G) \ {ℓ} := Graph.edgeSet_deleteEdges G {ℓ}
  have hmemE (e : E(G')) : e.1 ∈ E(G) ∧ e.1 ≠ ℓ := by
    have hm : e.1 ∈ E(G) \ {ℓ} := hE' ▸ e.2
    exact ⟨hm.1, fun hc ↦ hm.2 (Set.mem_singleton_iff.mpr hc)⟩
  have hmemG' {e : β} (he : e ∈ E(G)) (hne : e ≠ ℓ) : e ∈ E(G') :=
    hE'.symm ▸ ⟨he, fun hc ↦ hne (Set.mem_singleton_iff.mp hc)⟩
  let o : G.Orientation :=
    { tail := fun e ↦ if h : e.1 = ℓ then ⟨v, hl.left_mem⟩
        else ⟨(o'.tail ⟨e.1, hmemG' e.2 h⟩).1,
          Graph.deleteEdges_le.vertexSet_mono (o'.tail ⟨e.1, hmemG' e.2 h⟩).2⟩
      head := fun e ↦ if h : e.1 = ℓ then ⟨v, hl.left_mem⟩
        else ⟨(o'.head ⟨e.1, hmemG' e.2 h⟩).1,
          Graph.deleteEdges_le.vertexSet_mono (o'.head ⟨e.1, hmemG' e.2 h⟩).2⟩
      isLink := fun e ↦ by
        split_ifs with h
        · exact h ▸ hl
        · exact ((G.deleteEdges_isLink {ℓ} e.1 _ _).mp
            (o'.isLink ⟨e.1, hmemG' e.2 h⟩)).1 }
  let F : E(G) → ℤ := fun e ↦ if h : e.1 = ℓ then 1 else F' ⟨e.1, hmemG' e.2 h⟩
  let e₀ : E(G) := ⟨ℓ, hl.edge_mem⟩
  have hhead_loop : o.head e₀ = o.tail e₀ := by simp [o, e₀]
  refine ⟨o, F, (o.isIntKFlow_def k F).mpr ⟨(o.isNowhereZeroFlow_def F).mpr
    ⟨(o.isFlow_def F).mpr fun x ↦ ?_, fun e ↦ ?_⟩, fun e ↦ ?_⟩⟩
  · have hsplit (fn : E(G) → V(G)) (fn' : E(G') → V(G'))
        (hfn : ∀ e : E(G'), (fn' e).1 = (fn ⟨e.1, (hmemE e).1⟩).1) :
        (∑ e : E(G) with fn e = x, F e) =
          (∑ e : E(G') with fn' e = ⟨x.1, x.2⟩, F' e) + (if fn e₀ = x then (1 : ℤ) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), add_comm]
      congr 1
      · refine (Finset.sum_bij (fun (e : E(G')) _ ↦ (⟨e.1, (hmemE e).1⟩ : E(G)))
          (fun e _ ↦ Finset.mem_erase.mpr
            ⟨fun hc ↦ (hmemE e).2 (congrArg (fun y : E(G) ↦ y.1) hc), Finset.mem_univ _⟩)
          (fun _ _ _ _ hc ↦ Subtype.ext (congrArg (fun y : E(G) ↦ y.1) hc))
          (fun e he ↦ ⟨⟨e.1, hmemG' e.2 (fun hm ↦
            (Finset.mem_erase.mp he).1 (Subtype.ext hm))⟩,
            Finset.mem_univ _, rfl⟩) fun e _ ↦ ?_).symm
        have he_ne : e.1 ≠ ℓ := (hmemE e).2
        have he_sub : (⟨e.1, hmemG' (hmemE e).1 he_ne⟩ : E(G')) = e := Subtype.ext rfl
        simp [F, he_ne, he_sub, Subtype.ext_iff, hfn e]
      · simp [F, e₀]
    rw [o.boundary_eq_sum]
    rw [hsplit o.head o'.head (fun e ↦ by
      have he_ne : e.1 ≠ ℓ := (hmemE e).2
      have he_sub : (⟨e.1, hmemG' (hmemE e).1 he_ne⟩ : E(G')) = e := Subtype.ext rfl
      simp [o, he_ne, he_sub])]
    rw [hsplit o.tail o'.tail (fun e ↦ by
      have he_ne : e.1 ≠ ℓ := (hmemE e).2
      have he_sub : (⟨e.1, hmemG' (hmemE e).1 he_ne⟩ : E(G')) = e := Subtype.ext rfl
      simp [o, he_ne, he_sub])]
    rw [hhead_loop]
    have hb0 := (o'.isFlow_def F').mp hF'nz.1 ⟨x.1, x.2⟩
    rw [o'.boundary_eq_sum] at hb0
    rw [add_sub_add_right_eq_sub, hb0]
  · dsimp only [F]; split_ifs with h
    · exact one_ne_zero
    · exact hF'nz.2 _
  · dsimp only [F]; split_ifs with h
    · norm_num; omega
    · exact hF'pair.2 _

/-! ### 2. Degree-1 Obstruction and Degree-2 Split-Off Reduction -/

private lemma ne_one_degree_of_loopless_bridgeless {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite E(G)] (hbr : ∀ e, ¬ G.IsBridge e) {v : α} (hv : v ∈ V(G)) :
    G.degree v ≠ 1 := by
  intro hdeg
  have hfinI : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hloop : G.loopSet v = ∅ := by
    ext e; simp
  have hncard : (G.incidenceSet v).ncard = 1 := by
    have hsplit := G.degree_eq_ncard_add_ncard hfinI
    rw [hloop, Set.ncard_empty, add_zero, hdeg] at hsplit
    exact hsplit.symm
  have hcut : G.edgeCut {v} = G.incidenceSet v := by
    ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff, Graph.mem_incidenceSet]
    constructor
    · rintro ⟨x, y, hxy, rfl, _⟩; exact hxy.inc_left
    · rintro ⟨y, hxy⟩
      refine ⟨v, y, hxy, rfl, fun hy ↦ G.not_isLoopAt e v (hy ▸ hxy)⟩
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (hcut.symm ▸ hncard)
  exact hbr e (Graph.isEdgeCut_iff.mpr ⟨{v}, he⟩)

private lemma exists_two_inc_of_degree_two {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite E(G)] {v : α} (hdeg : G.degree v = 2) :
    ∃ (u w : α) (e₁ e₂ : β) (_ : G.IsLink e₁ u v) (_ : G.IsLink e₂ v w), e₁ ≠ e₂ := by
  have hfinI : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hloop : G.loopSet v = ∅ := by
    ext e; simp
  have hncard : (G.incidenceSet v).ncard = 2 := by
    have hsplit := G.degree_eq_ncard_add_ncard hfinI
    rw [hloop, Set.ncard_empty, add_zero, hdeg] at hsplit
    exact hsplit.symm
  obtain ⟨e₁, e₂, hne, hset⟩ := Set.ncard_eq_two.mp hncard
  have he₁ : e₁ ∈ G.incidenceSet v := hset ▸ Set.mem_insert _ _
  have he₂ : e₂ ∈ G.incidenceSet v := hset ▸ Set.mem_insert_of_mem _ rfl
  obtain ⟨u, hu⟩ := he₁
  obtain ⟨w, hw⟩ := he₂
  exact ⟨u, w, e₁, e₂, hu.symm, hw, hne⟩

private lemma not_isBridge_splitOff_of_degree_two {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite E(G)] (hbr : ∀ e, ¬ G.IsBridge e) {v u w : α} {e₁ e₂ : β}
    (hdeg : G.degree v = 2) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    ∀ e, ¬ (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsBridge e := by
  classical
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  have hdeg0 : G'.degree v = 0 := by
    have h := G.splitOff_degree_self v u w e₁ e₂ h₁ h₂ hne
    change G'.degree v + 2 = G.degree v at h
    omega
  have hnoinc : ∀ e' : β, ¬ G'.Inc e' v := by
    intro e' hinc
    have hfinI := G'.finite_incidenceSet v
    have hsplit := G'.degree_eq_ncard_add_ncard hfinI
    rw [hdeg0] at hsplit
    have h0 : (G'.incidenceSet v).ncard = 0 := by omega
    have hne_empty : (G'.incidenceSet v).Nonempty := ⟨e', hinc⟩
    have hpos : 0 < (G'.incidenceSet v).ncard := (Set.ncard_pos hfinI).mpr hne_empty
    omega
  have hu_ne : u ≠ v := fun hc ↦ G.not_isLoopAt e₁ v (hc ▸ h₁)
  have hw_ne : v ≠ w := fun hc ↦ G.not_isLoopAt e₂ v (hc ▸ h₂)
  have hcut_diff : ∀ (S T : Set α) {e' : β},
      (∀ x : α, x ≠ v → (x ∈ S ↔ x ∈ T)) → e' ≠ e₁ → e' ≠ e₂ →
      (e' ∈ G'.edgeCut S ↔ e' ∈ G.edgeCut T) := by
    intro S T e' hST he'1 he'2
    simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hxy, hxS, hyS⟩
      have hx_ne : x ≠ v := fun hc ↦ hnoinc e' (hc ▸ hxy.inc_left)
      have hy_ne : y ≠ v := fun hc ↦ hnoinc e' (hc ▸ hxy.inc_right)
      rw [G.splitOff_isLink_old v u w e₁ e₂ h₁ h₂ hne he'1 he'2] at hxy
      exact ⟨x, y, hxy, (hST x hx_ne).mp hxS, mt (hST y hy_ne).mpr hyS⟩
    · rintro ⟨x, y, hxy, hxT, hyT⟩
      have hxy' : G'.IsLink e' x y :=
        (G.splitOff_isLink_old v u w e₁ e₂ h₁ h₂ hne he'1 he'2).mpr hxy
      have hx_ne : x ≠ v := fun hc ↦ hnoinc e' (hc ▸ hxy'.inc_left)
      have hy_ne : y ≠ v := fun hc ↦ hnoinc e' (hc ▸ hxy'.inc_right)
      exact ⟨x, y, hxy', (hST x hx_ne).mpr hxT, mt (hST y hy_ne).mp hyT⟩
  intro e he
  obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp he.isEdgeCut_singleton
  have he_mem : e ∈ G'.edgeCut S := hS ▸ Set.mem_singleton e
  by_cases hsame : (u ∈ S ↔ w ∈ S)
  · have he_ne1 : e ≠ e₁ := by
      intro he1
      rw [he1] at he_mem
      rcases Graph.mem_edgeCut_iff.mp he_mem with ⟨x, y, hxy, hxS, hyS⟩
      rcases (G.splitOff_isLink_iff v u w e₁ e₂ h₁ h₂ hne e₁ x y).mp hxy with
        ⟨_, hs⟩ | ⟨hnc, _, _⟩
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyS (hsame.mp hxS)
        · exact hyS (hsame.mpr hxS)
      · exact hnc rfl
    let T : Set α := if u ∈ S then insert v S else S \ {v}
    have hST : ∀ x : α, x ≠ v → (x ∈ S ↔ x ∈ T) := fun x hxv ↦ by
      dsimp only [T]; split_ifs <;> simp [hxv]
    have hcut_eq : G.edgeCut T = {e} := by
      ext e'
      rw [Set.mem_singleton_iff]
      by_cases he'1 : e' = e₁
      · rw [he'1]
        constructor
        · intro hc
          rcases Graph.mem_edgeCut_iff.mp hc with ⟨x, y, hxy, hxT, hyT⟩
          rcases h₁.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [T] at hxT hyT; split_ifs at hxT hyT with hu <;> simp_all
          · dsimp only [T] at hxT hyT; split_ifs at hxT hyT with hu <;> simp_all
        · intro hc; exact absurd hc he_ne1.symm
      · by_cases he'2 : e' = e₂
        · rw [he'2]
          constructor
          · intro hc
            rcases Graph.mem_edgeCut_iff.mp hc with ⟨x, y, hxy, hxT, hyT⟩
            rcases h₂.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · by_cases hu : u ∈ S
              · exact absurd ((hST w hw_ne.symm).mp (hsame.mp hu)) hyT
              · dsimp only [T] at hxT; simp [hu] at hxT
            · by_cases hu : u ∈ S
              · dsimp only [T] at hyT; simp [hu] at hyT
              · exact absurd (hsame.mpr ((hST w hw_ne.symm).mpr hxT)) hu
          · intro hc
            exfalso
            rcases Graph.mem_edgeCut_iff.mp (hc ▸ he_mem) with ⟨x, y, hxy, _, _⟩
            rcases (G.splitOff_isLink_iff v u w e₁ e₂ h₁ h₂ hne e₂ x y).mp hxy with
              ⟨he21, _⟩ | ⟨_, h22, _⟩
            · exact hne he21.symm
            · exact h22 rfl
        · rw [← hcut_diff S T hST he'1 he'2, hS, Set.mem_singleton_iff]
    exact hbr e (Graph.isEdgeCut_iff.mpr ⟨T, hcut_eq⟩)
  · have h1_mem : e₁ ∈ G'.edgeCut S := by
      have hlink : G'.IsLink e₁ u w := G.splitOff_isLink_new v u w e₁ e₂ h₁ h₂ hne
      by_cases hu : u ∈ S
      · have hw : w ∉ S := fun hw ↦ hsame (iff_of_true hu hw)
        exact Graph.mem_edgeCut_iff.mpr ⟨u, w, hlink, hu, hw⟩
      · have hw : w ∈ S := by
          by_contra hw; exact hsame (iff_of_false hu hw)
        exact Graph.mem_edgeCut_iff.mpr ⟨w, u, hlink.symm, hw, hu⟩
    have he_eq : e = e₁ := by
      have hm := hS ▸ h1_mem
      exact (Set.mem_singleton_iff.mp hm).symm
    let T : Set α := if u ∈ S then insert v S else S \ {v}
    have hST : ∀ x : α, x ≠ v → (x ∈ S ↔ x ∈ T) := fun x hxv ↦ by
      dsimp only [T]; split_ifs <;> simp [hxv]
    have hcut_eq : G.edgeCut T = {e₂} := by
      ext e'
      rw [Set.mem_singleton_iff]
      by_cases he'1 : e' = e₁
      · rw [he'1]
        constructor
        · intro hc
          rcases Graph.mem_edgeCut_iff.mp hc with ⟨x, y, hxy, hxT, hyT⟩
          rcases h₁.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [T] at hxT hyT; split_ifs at hxT hyT with hu <;> simp_all
          · dsimp only [T] at hxT hyT; split_ifs at hxT hyT with hu <;> simp_all
        · intro hc; exact absurd hc hne
      · by_cases he'2 : e' = e₂
        · rw [he'2]
          refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
          by_cases hu : u ∈ S
          · have hw : w ∉ S := fun hw ↦ hsame (iff_of_true hu hw)
            have hvT : v ∈ T := by dsimp only [T]; simp [hu]
            have hwT : w ∉ T := fun h ↦ hw ((hST w hw_ne.symm).mpr h)
            exact Graph.mem_edgeCut_iff.mpr ⟨v, w, h₂, hvT, hwT⟩
          · have hw : w ∈ S := by
              by_contra hw; exact hsame (iff_of_false hu hw)
            have hvT : v ∉ T := by dsimp only [T]; simp [hu]
            have hwT : w ∈ T := (hST w hw_ne.symm).mp hw
            exact Graph.mem_edgeCut_iff.mpr ⟨w, v, h₂.symm, hwT, hvT⟩
        · rw [← hcut_diff S T hST he'1 he'2, hS, Set.mem_singleton_iff, he_eq]
          exact ⟨fun hc ↦ absurd hc he'1, fun hc ↦ absurd hc he'2⟩
    exact hbr e₂ (Graph.isEdgeCut_iff.mpr ⟨T, hcut_eq⟩)

private lemma exists_isIntKFlow_of_splitOff {α β : Type*} {G : Graph α β} [G.Loopless]
    [Finite E(G)] {v u w : α} {e₁ e₂ : β} (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w)
    (hne : e₁ ≠ e₂) {k : ℕ}
    (h : ∃ (o₁ : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Orientation)
      (F₁ : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → ℤ), o₁.IsIntKFlow k F₁) :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F := by
  classical
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  have _ : Finite E(G') := Graph.instFiniteEdgeSetSplitOff v u w e₁ e₂ h₁ h₂ hne
  obtain ⟨o₁, F₁, hF₁⟩ := h
  let o : G.Orientation := Graph.Orientation.ofEdgeEnds G
  let o' := Graph.splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let F' : E(G') → ℤ := o₁.transportFlow o' F₁
  have hF' : o'.IsIntKFlow k F' := (o₁.isIntKFlow_transportFlow_iff o' k F₁).mpr hF₁
  have hF'pair := (o'.isIntKFlow_def k F').mp hF'
  let F : E(G) → ℤ := Graph.splitOffLift o v u w e₁ e₂ h₁ h₂ hne F'
  have hnz : o.IsNowhereZeroFlow F := by
    have h := (Graph.splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne ⟨F', hF'pair.1⟩).2.1
    simpa [Graph.coe_splitOffLiftEquiv_apply] using h
  refine ⟨o, F, (o.isIntKFlow_def k F).mpr ⟨hnz, fun e ↦ ?_⟩⟩
  by_cases he1 : e.1 = e₁
  · have he_eq : e = ⟨e₁, h₁.edge_mem⟩ := Subtype.ext he1
    rw [he_eq]
    have hov := Graph.splitOffLift_outwardVal_e₁ o v u w e₁ e₂ h₁ h₂ hne F'
    have hne_th : o.tail ⟨e₁, h₁.edge_mem⟩ ≠ o.head ⟨e₁, h₁.edge_mem⟩ := fun hc ↦
      G.not_isLoopAt e₁ (o.tail ⟨e₁, h₁.edge_mem⟩).1 ((o.tail_eq_head_iff_isLoopAt _).mp hc)
    rcases h₁.inc_right.eq_or_eq_of_isLink (o.isLink ⟨e₁, h₁.edge_mem⟩) with ht | hh
    · have ht' : o.tail ⟨e₁, h₁.edge_mem⟩ = ⟨v, h₁.right_mem⟩ := Subtype.ext ht.symm
      rw [o.outwardVal_eq_of_tail _ ht' (fun hc ↦ hne_th (ht'.trans hc.symm))] at hov
      have hval : F ⟨e₁, h₁.edge_mem⟩ = -F' ⟨e₁, h₁.edge_mem, hne⟩ := hov
      rw [hval, abs_neg]
      exact hF'pair.2 ⟨e₁, h₁.edge_mem, hne⟩
    · have hh' : o.head ⟨e₁, h₁.edge_mem⟩ = ⟨v, h₁.right_mem⟩ := Subtype.ext hh.symm
      rw [o.outwardVal_eq_of_head _ (fun hc ↦ hne_th (hc.trans hh'.symm)) hh'] at hov
      have hval : F ⟨e₁, h₁.edge_mem⟩ = F' ⟨e₁, h₁.edge_mem, hne⟩ := by linarith
      rw [hval]
      exact hF'pair.2 ⟨e₁, h₁.edge_mem, hne⟩
  · by_cases he2 : e.1 = e₂
    · have he_eq : e = ⟨e₂, h₂.edge_mem⟩ := Subtype.ext he2
      rw [he_eq]
      have hov := Graph.splitOffLift_outwardVal_e₂ o v u w e₁ e₂ h₁ h₂ hne F'
      have hne_th : o.tail ⟨e₂, h₂.edge_mem⟩ ≠ o.head ⟨e₂, h₂.edge_mem⟩ := fun hc ↦
        G.not_isLoopAt e₂ (o.tail ⟨e₂, h₂.edge_mem⟩).1 ((o.tail_eq_head_iff_isLoopAt _).mp hc)
      rcases h₂.inc_left.eq_or_eq_of_isLink (o.isLink ⟨e₂, h₂.edge_mem⟩) with ht | hh
      · have ht' : o.tail ⟨e₂, h₂.edge_mem⟩ = ⟨v, h₂.left_mem⟩ := Subtype.ext ht.symm
        rw [o.outwardVal_eq_of_tail _ ht' (fun hc ↦ hne_th (ht'.trans hc.symm))] at hov
        dsimp only [F]
        rw [hov]
        exact hF'pair.2 ⟨e₁, h₁.edge_mem, hne⟩
      · have hh' : o.head ⟨e₂, h₂.edge_mem⟩ = ⟨v, h₂.left_mem⟩ := Subtype.ext hh.symm
        rw [o.outwardVal_eq_of_head _ (fun hc ↦ hne_th (hc.trans hh'.symm)) hh'] at hov
        have hval : F ⟨e₂, h₂.edge_mem⟩ = -F' ⟨e₁, h₁.edge_mem, hne⟩ := by linarith
        rw [hval, abs_neg]
        exact hF'pair.2 ⟨e₁, h₁.edge_mem, hne⟩
    · dsimp only [F]
      rw [Graph.splitOffLift_apply_old o v u w e₁ e₂ h₁ h₂ hne F' e he1 he2]
      exact hF'pair.2 ⟨e.1, e.2, he2⟩

/-! ### 3. Cycle Expansion of Loopless Multigraphs with Minimum Degree `≥ 3` -/

section CycleExpansion

@[reducible]
private def CycleVert {α β : Type*} (G : Graph α β) :=
  {x : V(G) × E(G) // G.Inc x.2.1 x.1.1}

@[reducible]
private def CycleEdge {α β : Type*} (G : Graph α β) :=
  E(G) ⊕ (Σ v : V(G), Fin (G.degree v.1))

private noncomputable def incEquivFin {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (v : V(G)) : Fin (G.degree v.1) ≃ {e : E(G) // G.Inc e.1 v.1} := by
  classical
  let _ := Fintype.ofFinite E(G)
  have hfinI : (G.incidenceSet v.1).Finite := G.finite_incidenceSet v.1
  have hloop : G.loopSet v.1 = ∅ := by
    ext e; simp
  have hncard : (G.incidenceSet v.1).ncard = G.degree v.1 := by
    have hsplit := G.degree_eq_ncard_add_ncard hfinI
    rw [hloop, Set.ncard_empty, add_zero] at hsplit
    exact hsplit.symm
  let eInc : {e : E(G) // G.Inc e.1 v.1} ≃ G.incidenceSet v.1 :=
    { toFun := fun e ↦ ⟨e.1.1, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.edge_mem⟩, e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Fintype (G.incidenceSet v.1) := hfinI.fintype
  have hcard : Fintype.card {e : E(G) // G.Inc e.1 v.1} = G.degree v.1 := by
    rw [Fintype.card_congr eInc, ← Nat.card_eq_fintype_card]
    exact hncard
  exact (Fintype.equivFinOfCardEq hcard).symm

private noncomputable def cycleVertOfInc {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (v : V(G)) (i : Fin (G.degree v.1)) : CycleVert G :=
  ⟨(v, (incEquivFin G v i).1), (incEquivFin G v i).2⟩

private lemma cycleVertOfInc_injective {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (v : V(G)) : Function.Injective (cycleVertOfInc G v) := by
  intro i j h
  apply (incEquivFin G v).injective
  apply Subtype.ext
  exact congrArg (fun x : CycleVert G ↦ x.1.2) h

private lemma fin_add_one_ne_self {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := add_left_cancel (by simpa only [add_zero] using h)
  have hval := congrArg Fin.val h1
  simp only [Fin.val_zero, Fin.val_one'] at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma fin_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : Fin n) = 0 := by
    have hsub : (i + 1) - (i - 1) = (2 : Fin n) := by
      calc
        (i + 1) - (i - 1) = (1 + 1 : Fin n) := by abel
        _ = (2 : Fin n) := by
          ext
          change ((1 : Fin n).val + (1 : Fin n).val) % n = 2 % n
          simp only [Fin.val_one']
          have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m]
    exact hsub.symm.trans (sub_eq_zero.mpr h)
  have hval := congrArg Fin.val h2
  simp only [Fin.val_zero] at hval
  change (2 : ℕ) % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private noncomputable def cycleExpand {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) : Graph (CycleVert G) (CycleEdge G) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e' x y := match e' with
    | Sum.inl e => x.1.2 = e ∧ y.1.2 = e ∧ x.1.1 ≠ y.1.1
    | Sum.inr ⟨v, i⟩ =>
        have _ : NeZero (G.degree v.1) := ⟨by have := hmin v.1 v.2; omega⟩
        s(x, y) = s(cycleVertOfInc G v i, cycleVertOfInc G v (i + 1))
  isLink_symm e' _ :=
    { symm x y h := by
        cases e' with
        | inl e => exact ⟨h.2.1, h.1, h.2.2.symm⟩
        | inr vi => rcases vi with ⟨v, i⟩; simpa [Sym2.eq_swap] using h }
  eq_or_eq_of_isLink_of_isLink e' x y a b hxy hab := by
    cases e' with
    | inl e =>
      rcases hxy with ⟨hx, hy, hxy_ne⟩
      rcases hab with ⟨ha, hb, hab_ne⟩
      have hxinc : G.Inc e.1 x.1.1.1 := hx ▸ x.2
      have hyinc : G.Inc e.1 y.1.1.1 := hy ▸ y.2
      have hainc : G.Inc e.1 a.1.1.1 := ha ▸ a.2
      have hbinc : G.Inc e.1 b.1.1.1 := hb ▸ b.2
      have hlink_xy : G.IsLink e.1 x.1.1.1 y.1.1.1 := by
        obtain ⟨z, hz⟩ := hxinc
        rcases hyinc.eq_or_eq_of_isLink hz with h | h
        · exact absurd (Subtype.ext h.symm) hxy_ne
        · exact h ▸ hz
      have hx_eq : x.1.1 = a.1.1 ∨ x.1.1 = b.1.1 := by
        rcases hainc.eq_or_eq_of_isLink hlink_xy with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · rcases hbinc.eq_or_eq_of_isLink hlink_xy with h' | h'
          · exact Or.inr (Subtype.ext h'.symm)
          · exact absurd (Subtype.ext (h.trans h'.symm)) hab_ne
      rcases hx_eq with hxa | hxb
      · left; exact Subtype.ext (Prod.ext hxa (hx.trans ha.symm))
      · right; exact Subtype.ext (Prod.ext hxb (hx.trans hb.symm))
    | inr vi =>
      rcases vi with ⟨v, i⟩
      exact Sym2.eq_iff.mp (hxy.trans hab.symm) |>.imp And.left And.left
  edge_mem_iff_exists_isLink e' := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    cases e' with
    | inl e =>
      obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet e.2
      have hne : (⟨u, huw.left_mem⟩ : V(G)) ≠ ⟨w, huw.right_mem⟩ := fun hc ↦ by
        have huw' : u = w := Subtype.ext_iff.mp hc
        rw [← huw'] at huw
        exact G.not_isLoopAt e.1 u huw
      exact ⟨⟨(⟨u, huw.left_mem⟩, e), huw.inc_left⟩,
        ⟨(⟨w, huw.right_mem⟩, e), huw.inc_right⟩, rfl, rfl, hne⟩
    | inr vi =>
      rcases vi with ⟨v, i⟩
      have _ : NeZero (G.degree v.1) := ⟨by have := hmin v.1 v.2; omega⟩
      exact ⟨cycleVertOfInc G v i, cycleVertOfInc G v (i + 1), rfl⟩
  left_mem_of_isLink _ _ _ _ := trivial

private instance cycleExpand_finite_vertexSet {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite V(G)] [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    Finite V(cycleExpand G hmin) := by
  have _ : Finite (CycleVert G) := inferInstanceAs (Finite {x : V(G) × E(G) // G.Inc x.2.1 x.1.1})
  exact Set.finite_univ.to_subtype

private instance cycleExpand_finite_edgeSet {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite V(G)] [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    Finite E(cycleExpand G hmin) := by
  have _ : Finite (CycleEdge G) :=
    inferInstanceAs (Finite (E(G) ⊕ (Σ v : V(G), Fin (G.degree v.1))))
  exact Set.finite_univ.to_subtype

private lemma cycleExpand_loopless {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    (cycleExpand G hmin).Loopless := by
  refine ⟨fun e' x hx ↦ ?_⟩
  cases e' with
  | inl e => exact hx.2.2 rfl
  | inr vi =>
    rcases vi with ⟨v, i⟩
    have hdeg := hmin v.1 v.2
    have _ : NeZero (G.degree v.1) := ⟨by omega⟩
    rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fin_add_one_ne_self hdeg i (cycleVertOfInc_injective G v (h2.symm.trans h1))
    · exact fin_add_one_ne_self hdeg i (cycleVertOfInc_injective G v (h1.symm.trans h2))

private lemma cycleExpand_degree_eq_three {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite V(G)] [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    ∀ x ∈ V(cycleExpand G hmin), (cycleExpand G hmin).degree x = 3 := by
  let H := cycleExpand G hmin
  have _ := cycleExpand_loopless G hmin
  intro x _
  rcases x with ⟨⟨v, e⟩, hve⟩
  let x₀ : CycleVert G := ⟨(v, e), hve⟩
  let i : Fin (G.degree v.1) := (incEquivFin G v).symm ⟨e, hve⟩
  have hdeg := hmin v.1 v.2
  have _ : NeZero (G.degree v.1) := ⟨by omega⟩
  have hx_eq : x₀ = cycleVertOfInc G v i := by
    have h := (incEquivFin G v).apply_symm_apply ⟨e, hve⟩
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val h).symm)
  have hinc_set : H.incidenceSet x₀ =
      {Sum.inl e, Sum.inr ⟨v, i⟩, Sum.inr ⟨v, i - 1⟩} := by
    ext e'
    rw [Graph.mem_incidenceSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy⟩
      cases e' with
      | inl e₀ => left; exact congrArg Sum.inl hy.1.symm
      | inr vj =>
        rcases vj with ⟨v', j⟩
        have _ : NeZero (G.degree v'.1) := ⟨by have := hmin v'.1 v'.2; omega⟩
        have hx' : x₀ = cycleVertOfInc G v' j ∨
            x₀ = cycleVertOfInc G v' (j + 1) := by
          rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        rcases hx' with h1 | h1
        · have hv' : v = v' := congrArg (fun z : CycleVert G ↦ z.1.1) h1
          subst hv'
          have hj : i = j := cycleVertOfInc_injective G v (hx_eq.symm.trans h1)
          subst hj; right; left; rfl
        · have hv' : v = v' := congrArg (fun z : CycleVert G ↦ z.1.1) h1
          subst hv'
          have hj : i = j + 1 := cycleVertOfInc_injective G v (hx_eq.symm.trans h1)
          have hj' : j = i - 1 := eq_sub_of_add_eq hj.symm
          subst hj'; right; right; rfl
    · rintro (rfl | rfl | rfl)
      · have hne : v ≠ ⟨hve.other, hve.isLink_other.right_mem⟩ := fun hc ↦ by
          have hv_eq : hve.other = v.1 := (congrArg Subtype.val hc).symm
          have hlink : G.IsLink e.1 v.1 v.1 := by
            have h0 : G.IsLink e.1 v.1 hve.other := hve.isLink_other
            rwa [hv_eq] at h0
          exact G.not_isLoopAt e.1 v.1 hlink
        exact ⟨⟨(⟨hve.other, hve.isLink_other.right_mem⟩, e), hve.isLink_other.inc_right⟩,
          rfl, rfl, hne⟩
      · exact ⟨cycleVertOfInc G v (i + 1), by dsimp [H, cycleExpand]; rw [hx_eq]⟩
      · refine ⟨cycleVertOfInc G v (i - 1), ?_⟩
        dsimp [H, cycleExpand]
        rw [hx_eq, sub_add_cancel, Sym2.eq_swap]
  have hloop : H.loopSet x₀ = ∅ := by
    ext e'; simp
  have hsplit := H.degree_eq_ncard_add_ncard (H.finite_incidenceSet x₀)
  rw [hloop, Set.ncard_empty, add_zero] at hsplit
  change H.degree x₀ = 3
  rw [hsplit, hinc_set]
  have hne1 : (Sum.inl e : CycleEdge G) ≠ Sum.inr ⟨v, i⟩ := by simp
  have hne2 : (Sum.inl e : CycleEdge G) ≠ Sum.inr ⟨v, i - 1⟩ := by simp
  have hne3 : (Sum.inr ⟨v, i⟩ : CycleEdge G) ≠ Sum.inr ⟨v, i - 1⟩ := by
    intro h
    have hi : (⟨v, i⟩ : Σ w : V(G), Fin (G.degree w.1)) = ⟨v, i - 1⟩ := Sum.inr.inj h
    have hi' : i = i - 1 := eq_of_heq (Sigma.ext_iff.mp hi).2
    exact fin_add_one_ne_self hdeg (i - 1) (by rw [sub_add_cancel, ← hi'])
  rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
    Set.ncard_pair hne3]

private lemma cycleExpand_not_isBridge {α β : Type*} (G : Graph α β) [G.Loopless]
    [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v)
    (hbr : ∀ e, ¬ G.IsBridge e) : ∀ e', ¬ (cycleExpand G hmin).IsBridge e' := by
  let H := cycleExpand G hmin
  intro e' he'
  obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp he'.isEdgeCut_singleton
  have he'_mem : e' ∈ H.edgeCut S := hS ▸ Set.mem_singleton e'
  cases e' with
  | inr vi =>
    rcases vi with ⟨v, i⟩
    have hdeg := hmin v.1 v.2
    have _ : NeZero (G.degree v.1) := ⟨by omega⟩
    let p : Fin (G.degree v.1) → Prop := fun k ↦ cycleVertOfInc G v k ∈ S
    have hdiff : ¬ (p i ↔ p (i + 1)) := by
      rcases Graph.mem_edgeCut_iff.mp he'_mem with ⟨x, y, hxy, hxS, hyS⟩
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun hc ↦ hyS (hc.mp hxS)
      · exact fun hc ↦ hyS (hc.mpr hxS)
    have hwalk : ∀ (m : ℕ) (hm : m < G.degree v.1),
        (p (i + 1 + ⟨m, hm⟩) ↔ p (i + 1)) ∨
          ∃ (n : ℕ) (hn : n < m),
            ¬ (p (i + 1 + ⟨n, by omega⟩) ↔ p (i + 1 + ⟨n + 1, by omega⟩)) := by
      intro m hm
      induction m with
      | zero => left; simp
      | succ m ih =>
        rcases ih (by omega) with hm_eq | ⟨n, hn, hdn⟩
        · by_cases hnext : p (i + 1 + ⟨m + 1, hm⟩) ↔ p (i + 1)
          · left; exact hnext
          · right; refine ⟨m, Nat.lt_succ_self m, ?_⟩
            intro hstep
            exact hnext (hstep.symm.trans hm_eq)
        · right; exact ⟨n, Nat.lt_succ_of_lt hn, hdn⟩
    have hstep_exists : ∃ (n : ℕ) (hn : n + 1 < G.degree v.1),
        ¬ (p (i + 1 + ⟨n, by omega⟩) ↔ p (i + 1 + ⟨n + 1, hn⟩)) := by
      have hlast : (i + 1 + ⟨G.degree v.1 - 1, by omega⟩ : Fin (G.degree v.1)) = i := by
        ext
        simp only [Fin.val_add, Fin.val_one']
        have hlt : 1 < G.degree v.1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hmod1 : (i.1 + 1) % G.degree v.1 + (G.degree v.1 - 1) =
            i.1 + 1 + (G.degree v.1 - 1) -
              (if i.1 + 1 < G.degree v.1 then 0 else G.degree v.1) := by
          split_ifs with h
          · rw [Nat.mod_eq_of_lt h, Nat.sub_zero]
          · have : i.1 + 1 = G.degree v.1 := by omega
            rw [this, Nat.mod_self, Nat.zero_add]; omega
        rw [hmod1]
        split_ifs with h
        · have hsum : i.1 + 1 + (G.degree v.1 - 1) - 0 = i.1 + G.degree v.1 := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have : i.1 + 1 = G.degree v.1 := by omega
          have hsub : i.1 + 1 + (G.degree v.1 - 1) - G.degree v.1 = G.degree v.1 - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
      rcases hwalk (G.degree v.1 - 1) (by omega) with h_eq | ⟨n, hn, hdn⟩
      · rw [hlast] at h_eq; exact absurd h_eq hdiff
      · exact ⟨n, by omega, hdn⟩
    rcases hstep_exists with ⟨n, hn, hdn⟩
    let j : Fin (G.degree v.1) := i + 1 + ⟨n, by omega⟩
    have hj1 : j + 1 = i + 1 + ⟨n + 1, hn⟩ := by
      ext; simp [j, Fin.val_add, Nat.add_assoc]
    have hj_mem : Sum.inr ⟨v, j⟩ ∈ H.edgeCut S := by
      by_cases hjS : cycleVertOfInc G v j ∈ S
      · have hj1S : cycleVertOfInc G v (j + 1) ∉ S := fun h ↦
          hdn (iff_of_true hjS (hj1 ▸ h))
        exact Graph.mem_edgeCut_iff.mpr ⟨_, _, by dsimp [H, cycleExpand], hjS, hj1S⟩
      · have hj1S : cycleVertOfInc G v (j + 1) ∈ S := by
          by_contra h
          exact hdn (iff_of_false hjS (fun h' ↦ h (hj1 ▸ h')))
        exact Graph.mem_edgeCut_iff.mpr
          ⟨_, _, by dsimp [H, cycleExpand]; rw [Sym2.eq_swap], hj1S, hjS⟩
    have hj_eq : (Sum.inr ⟨v, j⟩ : CycleEdge G) = Sum.inr ⟨v, i⟩ :=
      Set.mem_singleton_iff.mp (hS ▸ hj_mem)
    have hji : j = i := by simpa using hj_eq
    have hdiff_mod : (1 + n) % G.degree v.1 = 0 := by
      have h1 : (i + (⟨1 + n, by omega⟩ : Fin (G.degree v.1))) = i := by
        convert hji using 1
        ext; simp [j, Fin.val_add, Nat.add_assoc]
      have h2 := add_left_cancel (by simp only [add_zero]; exact h1 :
        i + ⟨1 + n, by omega⟩ = i + 0)
      simpa using congrArg Fin.val h2
    rw [Nat.mod_eq_of_lt (by omega)] at hdiff_mod
    omega
  | inl e =>
    have hcycle_same : ∀ (v : V(G)) (k : Fin (G.degree v.1)),
        cycleVertOfInc G v k ∈ S ↔
          cycleVertOfInc G v
            (Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hmin v.1 v.2))) ∈ S := by
      intro v k
      have hdeg := hmin v.1 v.2
      have _ : NeZero (G.degree v.1) := ⟨by omega⟩
      have hstep : ∀ j : Fin (G.degree v.1),
          cycleVertOfInc G v j ∈ S ↔ cycleVertOfInc G v (j + 1) ∈ S := by
        intro j
        by_contra hne_side
        have hj_mem : Sum.inr ⟨v, j⟩ ∈ H.edgeCut S := by
          by_cases hjS : cycleVertOfInc G v j ∈ S
          · have hj1S : cycleVertOfInc G v (j + 1) ∉ S := fun h ↦ hne_side (iff_of_true hjS h)
            exact Graph.mem_edgeCut_iff.mpr ⟨_, _, by dsimp [H, cycleExpand], hjS, hj1S⟩
          · have hj1S : cycleVertOfInc G v (j + 1) ∈ S := by
              by_contra h; exact hne_side (iff_of_false hjS h)
            exact Graph.mem_edgeCut_iff.mpr
              ⟨_, _, by dsimp [H, cycleExpand]; rw [Sym2.eq_swap], hj1S, hjS⟩
        have h_eq : (Sum.inr ⟨v, j⟩ : CycleEdge G) = Sum.inl e :=
          Set.mem_singleton_iff.mp (hS ▸ hj_mem)
        simp at h_eq
      rcases k with ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk_lt : k < G.degree v.1 := by omega
        have hsucc : (⟨k + 1, hk⟩ : Fin (G.degree v.1)) = ⟨k, hk_lt⟩ + 1 := by
          ext; simp only [Fin.val_add, Fin.val_one']
          have h1 : 1 < G.degree v.1 := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]
        rw [hsucc]
        exact (hstep ⟨k, hk_lt⟩).symm.trans (ih hk_lt)
    have hvert_same : ∀ x : CycleVert G,
        x ∈ S ↔
          cycleVertOfInc G x.1.1
            (Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hmin x.1.1.1 x.1.1.2))) ∈ S := by
      rintro ⟨⟨v, e₀⟩, hve⟩
      let k := (incEquivFin G v).symm ⟨e₀, hve⟩
      have hx : (⟨(v, e₀), hve⟩ : CycleVert G) = cycleVertOfInc G v k := by
        have h := (incEquivFin G v).apply_symm_apply ⟨e₀, hve⟩
        exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val h).symm)
      rw [hx]
      exact hcycle_same v k
    let T : Set α := {v : α | ∃ hv : v ∈ V(G),
      cycleVertOfInc G ⟨v, hv⟩
        (Fin.mk 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hmin v hv))) ∈ S}
    have hcut_eq : G.edgeCut T = {e.1} := by
      ext e₀
      rw [Set.mem_singleton_iff]
      constructor
      · intro he₀
        rcases Graph.mem_edgeCut_iff.mp he₀ with ⟨u, w, huw, huT, hwT⟩
        let e₀' : E(G) := ⟨e₀, huw.edge_mem⟩
        have hu_mem : u ∈ V(G) := huw.left_mem
        have hw_mem : w ∈ V(G) := huw.right_mem
        let xu : CycleVert G := ⟨(⟨u, hu_mem⟩, e₀'), huw.inc_left⟩
        let xw : CycleVert G := ⟨(⟨w, hw_mem⟩, e₀'), huw.inc_right⟩
        have hne_uw : (⟨u, hu_mem⟩ : V(G)) ≠ ⟨w, hw_mem⟩ := fun hc ↦ by
          have huw' : u = w := Subtype.ext_iff.mp hc
          rw [← huw'] at huw
          exact G.not_isLoopAt e₀ u huw
        have hxuS : xu ∈ S := by
          rw [hvert_same xu]; obtain ⟨_, h⟩ := huT; exact h
        have hxwS : xw ∉ S := by
          rw [hvert_same xw]; exact fun h ↦ hwT ⟨hw_mem, h⟩
        have he₀_cut : Sum.inl e₀' ∈ H.edgeCut S :=
          Graph.mem_edgeCut_iff.mpr ⟨xu, xw, ⟨rfl, rfl, hne_uw⟩, hxuS, hxwS⟩
        have h_eq : (Sum.inl e₀' : CycleEdge G) = Sum.inl e :=
          Set.mem_singleton_iff.mp (hS ▸ he₀_cut)
        exact congrArg Subtype.val (Sum.inl.inj h_eq)
      · rintro rfl
        have hS_e : Sum.inl e ∈ H.edgeCut S := he'_mem
        rcases Graph.mem_edgeCut_iff.mp hS_e with ⟨x, y, hxy, hxS, hyS⟩
        rcases hxy with ⟨hx_eq, hy_eq, hne_xy⟩
        have hxinc : G.Inc e.1 x.1.1.1 := hx_eq ▸ x.2
        have hyinc : G.Inc e.1 y.1.1.1 := hy_eq ▸ y.2
        have hlink : G.IsLink e.1 x.1.1.1 y.1.1.1 := by
          obtain ⟨z, hz⟩ := hxinc
          rcases hyinc.eq_or_eq_of_isLink hz with h | h
          · exact absurd (Subtype.ext h.symm) hne_xy
          · exact h ▸ hz
        have hxT : x.1.1.1 ∈ T := ⟨x.1.1.2, (hvert_same x).mp hxS⟩
        have hyT : y.1.1.1 ∉ T := fun ⟨_, h⟩ ↦ hyS ((hvert_same y).mpr h)
        exact Graph.mem_edgeCut_iff.mpr ⟨x.1.1.1, y.1.1.1, hlink, hxT, hyT⟩
    exact hbr e.1 (Graph.isEdgeCut_iff.mpr ⟨T, hcut_eq⟩)

private lemma exists_isIntKFlow_of_cycleExpand {α β : Type*} {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] (hmin : ∀ v ∈ V(G), 3 ≤ G.degree v) {k : ℕ}
    (h : ∃ (oH : (cycleExpand G hmin).Orientation)
      (FH : E(cycleExpand G hmin) → ℤ), oH.IsIntKFlow k FH) :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F := by
  let H := cycleExpand G hmin
  let _ := Fintype.ofFinite V(H)
  let _ := Fintype.ofFinite E(H)
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  obtain ⟨oH, FH, hFH⟩ := h
  have hFHpair := (oH.isIntKFlow_def k FH).mp hFH
  have hFHnz := (oH.isNowhereZeroFlow_def FH).mp hFHpair.1
  have hoH_link : ∀ e : E(G), G.IsLink e.1
      (oH.tail ⟨Sum.inl e, trivial⟩).1.1.1.1 (oH.head ⟨Sum.inl e, trivial⟩).1.1.1.1 := by
    intro e
    rcases oH.isLink ⟨Sum.inl e, trivial⟩ with ⟨ht_e, hh_e, hne⟩
    have ht_inc : G.Inc e.1 (oH.tail ⟨Sum.inl e, trivial⟩).1.1.1.1 := by
      have h' := (oH.tail ⟨Sum.inl e, trivial⟩).1.2
      rwa [ht_e] at h'
    have hh_inc : G.Inc e.1 (oH.head ⟨Sum.inl e, trivial⟩).1.1.1.1 := by
      have h' := (oH.head ⟨Sum.inl e, trivial⟩).1.2
      rwa [hh_e] at h'
    obtain ⟨z, hz⟩ := ht_inc
    rcases hh_inc.eq_or_eq_of_isLink hz with h' | h'
    · exact absurd (Subtype.ext h'.symm) hne
    · exact h' ▸ hz
  let o : G.Orientation :=
    { tail := fun e ↦ (oH.tail ⟨Sum.inl e, trivial⟩).1.1.1
      head := fun e ↦ (oH.head ⟨Sum.inl e, trivial⟩).1.1.1
      isLink := hoH_link }
  let F : E(G) → ℤ := fun e ↦ FH ⟨Sum.inl e, trivial⟩
  refine ⟨o, F, (o.isIntKFlow_def k F).mpr ⟨(o.isNowhereZeroFlow_def F).mpr
    ⟨(o.isFlow_def F).mpr fun v ↦ ?_,
      fun e ↦ hFHnz.2 ⟨Sum.inl e, trivial⟩⟩,
    fun e ↦ hFHpair.2 ⟨Sum.inl e, trivial⟩⟩⟩
  have hsum_zero : ∑ x : V(H) with x.1.1.1 = v, oH.boundary FH x = 0 :=
    Finset.sum_eq_zero fun x _ ↦ (oH.isFlow_def FH).mp hFHnz.1 x
  have hsum_split :
      ∑ x : V(H) with x.1.1.1 = v, oH.boundary FH x =
        (∑ e' : E(H), if (oH.head e').1.1.1 = v then FH e' else 0) -
          (∑ e' : E(H), if (oH.tail e').1.1.1 = v then FH e' else 0) := by
    have hswap : ∀ (fn : E(H) → V(H)),
        (∑ x : V(H) with x.1.1.1 = v, ∑ e' : E(H) with fn e' = x, FH e') =
          ∑ e' : E(H), if (fn e').1.1.1 = v then FH e' else 0 := by
      intro fn
      simp only [Finset.sum_filter]
      trans ∑ x : V(H), ∑ e' : E(H),
          if x.1.1.1 = v ∧ fn e' = x then FH e' else 0
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hx <;> simp [hx]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ ↦ ?_
        have hite :
            (∑ x : V(H), if x.1.1.1 = v ∧ fn e' = x then FH e' else 0) =
              ∑ x : V(H), if fn e' = x then (if x.1.1.1 = v then FH e' else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp_all
        rw [hite, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [oH.boundary_eq_sum, Finset.sum_sub_distrib]
    rw [hswap oH.head, hswap oH.tail]
  have hcancel_inr : ∀ (w : V(G)) (i : Fin (G.degree w.1)),
      (oH.head ⟨Sum.inr ⟨w, i⟩, trivial⟩).1.1.1 = w ∧
      (oH.tail ⟨Sum.inr ⟨w, i⟩, trivial⟩).1.1.1 = w := by
    intro w i
    have hl := oH.isLink ⟨Sum.inr ⟨w, i⟩, trivial⟩
    have _ : NeZero (G.degree w.1) := ⟨by have := hmin w.1 w.2; omega⟩
    dsimp [H, cycleExpand] at hl
    rcases Sym2.eq_iff.mp hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨congrArg (fun z : CycleVert G ↦ z.1.1) hh,
        congrArg (fun z : CycleVert G ↦ z.1.1) ht⟩
    · exact ⟨congrArg (fun z : CycleVert G ↦ z.1.1) hh,
        congrArg (fun z : CycleVert G ↦ z.1.1) ht⟩
  have hdecomp : ∀ (fn : E(H) → V(H)),
      (∑ e' : E(H), if (fn e').1.1.1 = v then FH e' else 0) =
        (∑ e : E(G), if (fn ⟨Sum.inl e, trivial⟩).1.1.1 = v then F e else 0) +
          (∑ wi : (Σ w : V(G), Fin (G.degree w.1)),
            if (fn ⟨Sum.inr wi, trivial⟩).1.1.1 = v then FH ⟨Sum.inr wi, trivial⟩ else 0) := by
    intro fn
    let eEquiv : E(G) ⊕ (Σ w : V(G), Fin (G.degree w.1)) ≃ E(H) :=
      { toFun := fun s ↦ ⟨s, trivial⟩
        invFun := fun s ↦ s.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eEquiv]
    exact Fintype.sum_sum_type _
  rw [hsum_split, hdecomp oH.head, hdecomp oH.tail] at hsum_zero
  have hinr_eq :
      (∑ wi : (Σ w : V(G), Fin (G.degree w.1)),
        if (oH.head ⟨Sum.inr wi, trivial⟩).1.1.1 = v then FH ⟨Sum.inr wi, trivial⟩ else 0) =
      (∑ wi : (Σ w : V(G), Fin (G.degree w.1)),
        if (oH.tail ⟨Sum.inr wi, trivial⟩).1.1.1 = v then FH ⟨Sum.inr wi, trivial⟩ else 0) := by
    refine Finset.sum_congr rfl fun ⟨w, i⟩ _ ↦ ?_
    rw [(hcancel_inr w i).1, (hcancel_inr w i).2]
  rw [hinr_eq, add_sub_add_right_eq_sub] at hsum_zero
  rw [o.boundary_eq_sum]
  simp only [Finset.sum_filter, o, F, Subtype.ext_iff] at hsum_zero ⊢
  exact hsum_zero

end CycleExpansion

/-! ### 4. Main Cubic Reduction Theorem -/

private lemma exists_isIntKFlow_of_cubic_aux {k : ℕ} (hk : 2 ≤ k)
    (hCubic : ∀ {α' β' : Type} (H : Graph α' β') [Finite V(H)] [Finite E(H)],
      (∀ x ∈ V(H), H.degree x = 3) → (∀ e', ¬ H.IsBridge e') →
      ∃ (oH : H.Orientation) (FH : E(H) → ℤ), oH.IsIntKFlow k FH) :
    ∀ n : ℕ, ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard = n → (∀ e, ¬ G.IsBridge e) →
      ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G _ _ hcard hbr
    let G₀ := nonIsolatedGraph G
    have hbr₀ : ∀ e, ¬ G₀.IsBridge e := nonIsolatedGraph_not_isBridge hbr
    have hcard₀ : E(G₀).ncard = n := hcard
    apply exists_isIntKFlow_of_nonIsolatedGraph
    by_cases hloop : ∃ (ℓ : β) (v : α), G₀.IsLoopAt ℓ v
    · obtain ⟨ℓ, v, hl⟩ := hloop
      let G₁ := G₀.deleteEdges {ℓ}
      have _ : Finite V(G₁) := inferInstanceAs (Finite V(G₀))
      have _ : Finite E(G₁) := Graph.instFiniteEdgeSetDeleteEdges {ℓ}
      have hcard₁ : E(G₁).ncard < n := by
        have hadd := Set.ncard_sdiff_singleton_add_one hl.edge_mem (Set.toFinite E(G₀))
        have hE₁ : E(G₁) = E(G₀) \ {ℓ} := Graph.edgeSet_deleteEdges G₀ {ℓ}
        rw [← hE₁, hcard₀] at hadd
        omega
      exact exists_isIntKFlow_of_deleteLoop hl hk
        (ih E(G₁).ncard hcard₁ G₁ rfl (not_isBridge_deleteEdges_of_isLoopAt hbr₀ hl))
    · have _ : G₀.Loopless := ⟨fun ℓ v hlv ↦ hloop ⟨ℓ, v, hlv⟩⟩
      by_cases hsmall : ∃ v ∈ V(G₀), G₀.degree v < 3
      · obtain ⟨v, hv, hdeg_lt⟩ := hsmall
        have hpos : 0 < G₀.degree v := by
          obtain ⟨e, he⟩ := hv.2
          have hfinI := G₀.finite_incidenceSet v
          have hsplit := G₀.degree_eq_ncard_add_ncard hfinI
          have hposI : 0 < (G₀.incidenceSet v).ncard := (Set.ncard_pos hfinI).mpr ⟨e, he⟩
          omega
        have hne1 : G₀.degree v ≠ 1 := ne_one_degree_of_loopless_bridgeless hbr₀ hv
        have hdeg2 : G₀.degree v = 2 := by omega
        obtain ⟨u, w, e₁, e₂, h₁, h₂, hne⟩ := exists_two_inc_of_degree_two hdeg2
        let G₁ := G₀.splitOff v u w e₁ e₂ h₁ h₂ hne
        have _ : Finite V(G₁) := Graph.instFiniteVertexSetSplitOff v u w e₁ e₂ h₁ h₂ hne
        have _ : Finite E(G₁) := Graph.instFiniteEdgeSetSplitOff v u w e₁ e₂ h₁ h₂ hne
        have hcard₁ : E(G₁).ncard < n := by
          have h := G₀.splitOff_ncard_edgeSet v u w e₁ e₂ h₁ h₂ hne
          change E(G₁).ncard + 1 = E(G₀).ncard at h
          omega
        exact exists_isIntKFlow_of_splitOff h₁ h₂ hne
          (ih E(G₁).ncard hcard₁ G₁ rfl
            (not_isBridge_splitOff_of_degree_two hbr₀ hdeg2 h₁ h₂ hne))
      · have hmin : ∀ v ∈ V(G₀), 3 ≤ G₀.degree v := fun v hv ↦ by
          by_contra hlt
          exact hsmall ⟨v, hv, Nat.lt_of_not_le hlt⟩
        let H := cycleExpand G₀ hmin
        exact exists_isIntKFlow_of_cycleExpand hmin
          (hCubic H (cycleExpand_degree_eq_three G₀ hmin)
            (cycleExpand_not_isBridge G₀ hmin hbr₀))

/-- **Cubic Reduction for Nowhere-Zero Integer `k`-Flows**: if `2 ≤ k` and every finite
bridgeless $3$-regular multigraph admits a nowhere-zero integer `k`-flow, then every finite
bridgeless multigraph admits a nowhere-zero integer `k`-flow. -/
theorem forall_exists_isIntKFlow_of_cubic {k : ℕ} (hk : 2 ≤ k)
    (hCubic : ∀ {α β : Type} (H : Graph α β) [Finite V(H)] [Finite E(H)],
      (∀ x ∈ V(H), H.degree x = 3) → (∀ e, ¬ H.IsBridge e) →
      ∃ (o : H.Orientation) (F : E(H) → ℤ), o.IsIntKFlow k F) :
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      (∀ e, ¬ G.IsBridge e) → ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow k F :=
  fun G _ _ hbr ↦ exists_isIntKFlow_of_cubic_aux hk hCubic E(G).ncard G rfl hbr

/-- **Classical Equivalence of Tutte's 5-Flow Conjectures**: Tutte's cubic `5`-flow conjecture
(`Graph.TutteCubicFiveFlowConjecture`) implies full Tutte's `5`-flow conjecture
(`Graph.TutteFiveFlowConjecture`) for all finite bridgeless multigraphs. -/
theorem tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture
    (hT : Graph.TutteCubicFiveFlowConjecture) : Graph.TutteFiveFlowConjecture := by
  rw [Graph.tutteFiveFlowConjecture_iff]
  exact forall_exists_isIntKFlow_of_cubic (by decide) fun H _ _ hcub hbr ↦
    hT.exists_isIntKFlow H hcub hbr

/-- **Jain's Conjectures Imply Full Tutte's $5$-Flow Conjecture**: combining
`tutteCubicFiveFlowConjecture_of_jain` with the classical cubic reduction
`tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture`, Jain's two conjectures jointly imply
`Graph.TutteFiveFlowConjecture` for all finite bridgeless multigraphs. -/
theorem tutteFiveFlowConjecture_of_jain (h1 : Graph.JainUnitVectorFlowConjecture)
    (h2 : JainSphereNZ5FlowConjecture) : Graph.TutteFiveFlowConjecture :=
  tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture
    (tutteCubicFiveFlowConjecture_of_jain h1 h2)

end Papers.arxiv_2603_23328
