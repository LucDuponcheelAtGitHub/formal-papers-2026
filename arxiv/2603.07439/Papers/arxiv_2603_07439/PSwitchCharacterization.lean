module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs
public import Papers.arxiv_2603_07439.PSwitches
public import Papers.arxiv_2603_07439.UnicyclicSwitches

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Characterization of P-Switches

This module formalizes Theorem `\label{pswitchcaract}` of Section 5 (`\label{sec-p-switch}`,
L673–696) of `arXiv:2603.07439v3` (*2-switch: transition and stability on forests and
pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume) on canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Part (1)**: `pswitchcaract_part1` — when `ab` and `cd` lie in distinct components of
  `\mathrm{For}(U)` inside a unicyclic component `U`, `τ` is a p-switch iff `τ` is a t-switch on
  `U - e` for every `e ∈ E(\mathrm{Cyc}(U))`.
- **Repaired Part (2)**: `pswitchcaract_part2_of_not_isAcyclic`, `pswitchcaract_part2` — when `ab`
  and `cd` lie in `\mathrm{For}(U)` and `\mathrm{For}(U')` for distinct unicyclic components
  `U ≠ U'`, `τ` is a p-switch iff either the residual components containing `b, c` are both trees
  or those containing `a, d` are both trees.
- **Repaired Part (3)**: `pswitchcaract_part3_of_cycle`, `pswitchcaract_part3_of_acyclic_comp`,
  `pswitchcaract_part3_of_separates`, `pswitchcaract_part3`, and combined `pswitchcaract`.

## Source correspondence

- Section 5 (`\label{sec-p-switch}`, L673–696): Theorem `\label{pswitchcaract}` (1)–(3).

## Formalization Notes

1. Theorem `\label{pswitchcaract}` (2) (L680–683) omits the symmetric case where the residual
   components containing `a` and `d` are trees; repaired in `pswitchcaract_part2` and witnessed in
   `Papers/arxiv_2603_07439/Errata.lean`.
2. Theorem `\label{pswitchcaract}` (3) (L684) claims every remaining 2-switch on a pseudoforest is
   a p-switch, which fails when `ab` and `cd` lie in the same component of `\mathrm{For}(U)` on
   two distinct branches at a cycle vertex; repaired in `pswitchcaract_part3` and witnessed on
   `Fin 7` in `Papers/arxiv_2603_07439/Errata.lean`.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

section PSwitchCharacterization

variable {V : Type*}

/-- **Theorem `\label{pswitchcaract}` (1)** (Section 5, L678): if `ab` and `cd` lie in different
components of `For(U)` for a unicyclic component `U` of a pseudoforest `G`, then `τ` is a p-switch
on `G` if and only if `τ` is a t-switch on `U - e` for every `e ∈ E(Cyc(U))`. -/
theorem pswitchcaract_part1 [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) {C : G.ConnectedComponent}
    [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj]
    (hU : (G.induce C.supp).IsUnicyclic)
    (ha : τ.a ∈ C.supp) (hb : τ.b ∈ C.supp) (hc : τ.c ∈ C.supp) (hd : τ.d ∈ C.supp)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet)
    (hdiff : (forestSubgraph (G.induce C.supp)).connectedComponentMk ⟨τ.a, ha⟩ ≠
      (forestSubgraph (G.induce C.supp)).connectedComponentMk ⟨τ.c, hc⟩) :
    IsPSwitch τ G ↔
      ∀ e ∈ (cyclesSpanning (G.induce C.supp)).edgeSet,
        IsTSwitch ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
          ((G.induce C.supp).deleteEdges {e}) := by
  classical
  let U := G.induce C.supp
  let τU : TwoSwitch C.supp := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
  have hτU : τU.IsValid U := hτ.induce ha hb hc hd
  have hfor_U : ∀ {x y : C.supp}, s(x.1, y.1) ∈ (forestSubgraph G).edgeSet →
      s(x, y) ∈ (forestSubgraph U).edgeSet := fun {x y} hxy ↦ by
    have hbrG := (pseudoforest_isBridge_iff_mem_forestSubgraph hG
      (edgeSet_mono (forestSubgraph_le G) hxy)).mpr hxy
    have hadjU : U.Adj x y := edgeSet_mono (forestSubgraph_le G) hxy
    refine (unicyclic_isBridge_iff_mem_forestSubgraph hU hadjU).mp ?_
    rw [isBridge_iff] at hbrG ⊢
    intro hr; apply hbrG
    exact hr.map ⟨Subtype.val, fun h ↦ deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1, fun heq ↦
      (deleteEdges_adj.mp h).2 (by
        rw [Set.mem_singleton_iff] at heq ⊢
        rcases Sym2.eq_iff.mp heq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx1, Subtype.ext hy1⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx1, Subtype.ext hy1⟩))⟩⟩
  have habU : s(τU.a, τU.b) ∈ (forestSubgraph U).edgeSet := hfor_U hab
  have hcdU : s(τU.c, τU.d) ∈ (forestSubgraph U).edgeSet := hfor_U hcd
  have hbet : τU.IsBetween U s(τU.a, τU.b) s(τU.c, τU.d) :=
    (τU.isBetween_iff U _ _).mpr ⟨hτU, Or.inl ⟨rfl, rfl⟩⟩
  rw [isPSwitch_iff_induce_of_mem_component hG hτ ha hb hc hd,
    ← uswitchcaract_part1 hU hbet habU hcdU]
  refine ⟨fun hp ↦ ?_, IsUSwitch.isPSwitch⟩
  have hreach_S : ∀ v : C.supp, ∃ w ∈ cycleVerts U, (forestSubgraph U).Reachable v w := fun v ↦ by
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨u₀, c₀, hc₀, _⟩ := γ.exists_ofWalk_eq
    have hu₀ : u₀ ∈ cycleVerts U :=
      (mem_cycleVerts U u₀).mpr ⟨u₀, c₀, hc₀, c₀.start_mem_support⟩
    obtain ⟨p⟩ := hU.1 v u₀
    refine p.recOn (motive := fun x r _ ↦ r ∈ cycleVerts U →
        ∃ w ∈ cycleVerts U, (forestSubgraph U).Reachable x w)
      (fun h ↦ ⟨_, h, .rfl⟩) ?_ hu₀
    intro x y _ hxy _ ih hr
    by_cases hxS : x ∈ cycleVerts U
    · exact ⟨x, hxS, .rfl⟩
    · obtain ⟨w, hwS, hrw⟩ := ih hr
      exact ⟨w, hwS, ((forestSubgraph_adj U x y).mpr ⟨hxy, fun h ↦ hxS h.1⟩).reachable.trans hrw⟩
  let U' := U.deleteEdges {s(τU.a, τU.b), s(τU.c, τU.d)}
  have hreach_root (x y z w : C.supp)
      (hsep : (forestSubgraph U).connectedComponentMk x ≠
        (forestSubgraph U).connectedComponentMk z)
      (hU'_eq : U' = (U.deleteEdges {s(z, w)}).deleteEdges {s(x, y)}) :
      ∃ r ∈ cycleVerts U, U'.Reachable r x ∨ U'.Reachable r y := by
    obtain ⟨r, hr, ⟨p⟩⟩ := hreach_S x
    have hnot_zw : ∀ e ∈ p.edges, e ≠ s(z, w) := fun e he heq ↦ by
      have hrz : (forestSubgraph U).Reachable x z := by
        induction e using Sym2.ind with | _ u v =>
          have hu := (p.takeUntil u (p.fst_mem_support_of_mem_edges he)).reachable
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu
          · exact hu.trans (p.adj_of_mem_edges he).reachable
      exact hsep (ConnectedComponent.sound hrz)
    have hdel : (U.deleteEdges {s(z, w)}).Reachable r x :=
      ⟨p.reverse.transfer _ fun e he ↦ by
        rw [edgeSet_deleteEdges]
        exact ⟨edgeSet_mono (forestSubgraph_le U) (p.edges_subset_edgeSet
            (by simpa [Walk.edges_reverse] using he)),
          fun hmem ↦ hnot_zw e (by simpa [Walk.edges_reverse] using he)
            (Set.mem_singleton_iff.mp hmem)⟩⟩
    rcases reachable_deleteEdges_singleton_cases_loc hdel with h | h | h
    · exact ⟨r, hr, Or.inl (hU'_eq ▸ h)⟩
    · exact ⟨r, hr, Or.inl (hU'_eq ▸ h)⟩
    · exact ⟨r, hr, Or.inr (hU'_eq ▸ h)⟩
  have hreach_root_a := hreach_root τU.a τU.b τU.c τU.d hdiff (by
    rw [deleteEdges_deleteEdges, Set.singleton_union, Set.pair_comm])
  have hreach_root_c := hreach_root τU.c τU.d τU.a τU.b hdiff.symm (by
    rw [deleteEdges_deleteEdges, Set.singleton_union])
  obtain ⟨r_a, hra, ha_or_b⟩ := hreach_root_a
  obtain ⟨r_c, hrc, hc_or_d⟩ := hreach_root_c
  have hdisjU := disjoint_edgeSet_cyclesSpanning_forestSubgraph U
  have hcyc_in_U' : cyclesSpanning U ≤ U' := fun x y hxy ↦ deleteEdges_adj.mpr
    ⟨cyclesSpanning_le U hxy, fun hmem ↦ by
      rcases hmem with h | h
      · exact Set.disjoint_left.mp hdisjU (h ▸ hxy) habU
      · exact Set.disjoint_left.mp hdisjU (h ▸ hxy) hcdU⟩
  have hra_rc : U'.Reachable r_a r_c := by
    have hC := unicyclic_cyclesSubgraph_connected hU ⟨r_a, hra⟩ ⟨r_c, hrc⟩
    exact hC.map ⟨Subtype.val, fun h ↦ hcyc_in_U' ((cyclesSpanning_adj U _ _).mpr
      ⟨h, Subtype.prop _, Subtype.prop _⟩)⟩
  have hnot_acyc_ra : ¬ (U'.induce (U'.connectedComponentMk r_a).supp).IsAcyclic := by
    intro hacyc
    obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
    obtain ⟨u₀, c₀, hc₀, _⟩ := γ.exists_ofWalk_eq
    have hu₀_cyc : u₀ ∈ cycleVerts U :=
      (mem_cycleVerts U u₀).mpr ⟨u₀, c₀, hc₀, c₀.start_mem_support⟩
    have hC := unicyclic_cyclesSubgraph_connected hU ⟨r_a, hra⟩ ⟨u₀, hu₀_cyc⟩
    have hra_u₀ : U'.Reachable r_a u₀ := hC.map ⟨Subtype.val, fun h ↦
      hcyc_in_U' ((cyclesSpanning_adj U _ _).mpr ⟨h, Subtype.prop _, Subtype.prop _⟩)⟩
    have hsupp : ∀ z ∈ c₀.support, z ∈ (U'.connectedComponentMk r_a).supp := fun z hz ↦
      (ConnectedComponent.mem_supp_iff _ z).mpr (ConnectedComponent.sound (hra_u₀.trans
        ((unicyclic_cyclesSubgraph_connected hU ⟨u₀, hu₀_cyc⟩ ⟨z, (mem_cycleVerts U z).mpr
          ⟨u₀, c₀, hc₀, hz⟩⟩).map ⟨Subtype.val, fun h ↦
            hcyc_in_U' ((cyclesSpanning_adj U _ _).mpr ⟨h, Subtype.prop _, Subtype.prop _⟩)⟩)).symm)
    let cTr := c₀.transfer U' fun _ he ↦ edgeSet_mono hcyc_in_U'
      (mem_edgeSet_cyclesSpanning_of_isCycle hc₀ he)
    let c' : (U'.induce (U'.connectedComponentMk r_a).supp).Walk ⟨u₀, hsupp u₀
        c₀.start_mem_support⟩ ⟨u₀, hsupp u₀ c₀.start_mem_support⟩ :=
      (cTr.induce _ fun z hz ↦ hsupp z (by simpa [cTr, Walk.support_transfer] using hz)).copy
        rfl rfl
    have hcTr : cTr.IsCycle := (Walk.isCycle_transfer _).mpr hc₀
    exact hacyc c' ((Walk.isCycle_map_iff_of_injective
      (f := (Embedding.induce _).toHom) Subtype.val_injective).mp
      (by simpa [c', Walk.map_induce] using hcTr))
  have hfor := (isPSwitch_iff_forall_mem_forestSubgraph hU.isPseudoforest hτU habU hcdU).mp hp
  have h_cross : U'.Reachable τU.a τU.d ∨ U'.Reachable τU.b τU.c := by
    rcases ha_or_b with hra_a | hra_b <;> rcases hc_or_d with hrc_c | hrc_d
    · exfalso
      have ha_eq : U'.connectedComponentMk τU.a = U'.connectedComponentMk r_a :=
        ConnectedComponent.sound hra_a.symm
      have hc_eq : U'.connectedComponentMk τU.c = U'.connectedComponentMk r_a :=
        ConnectedComponent.sound (hra_rc.trans hrc_c).symm
      rcases hfor.1 with h | h <;> [rw [ha_eq] at h; rw [hc_eq] at h] <;> exact hnot_acyc_ra h
    · exact Or.inl (hra_a.symm.trans (hra_rc.trans hrc_d))
    · exact Or.inr (hra_b.symm.trans (hra_rc.trans hrc_c))
    · exfalso
      have hb_eq : U'.connectedComponentMk τU.b = U'.connectedComponentMk r_a :=
        ConnectedComponent.sound hra_b.symm
      have hd_eq : U'.connectedComponentMk τU.d = U'.connectedComponentMk r_a :=
        ConnectedComponent.sound (hra_rc.trans hrc_d).symm
      rcases hfor.2 with h | h <;> [rw [hb_eq] at h; rw [hd_eq] at h] <;> exact hnot_acyc_ra h
  have hConn' : (τU.apply U).Connected := by
    have : Nonempty C.supp := ⟨τU.a⟩
    have hle : U' ≤ τU.apply U := deleteEdges_le_apply hτU
    have hac' : (τU.apply U).Adj τU.a τU.c := by simp [τU.adj_apply_of_isValid hτU]
    have hbd' : (τU.apply U).Adj τU.b τU.d := by simp [τU.adj_apply_of_isValid hτU]
    have hall : ∀ z ∈ ({τU.a, τU.b, τU.c, τU.d} : Set C.supp),
        (τU.apply U).Reachable z τU.a := by
      rcases h_cross with had | hbc
      · have had' := had.mono hle
        rintro z (rfl | rfl | rfl | rfl)
        · exact .rfl
        · exact hbd'.reachable.trans had'.symm
        · exact hac'.symm.reachable
        · exact had'.symm
      · have hbc' := hbc.mono hle
        rintro z (rfl | rfl | rfl | rfl)
        · exact .rfl
        · exact hbc'.trans hac'.symm.reachable
        · exact hac'.symm.reachable
        · exact hbd'.symm.reachable.trans (hbc'.trans hac'.symm.reachable)
    have hstep : ∀ p q : C.supp, U.Adj p q → (τU.apply U).Reachable p q := fun p q hpq ↦ by
      by_cases h1 : s(p, q) = s(τU.a, τU.b)
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hall _ (by simp)).trans (hall _ (by simp)).symm
        · exact (hall _ (by simp)).trans (hall _ (by simp)).symm
      · by_cases h2 : s(p, q) = s(τU.c, τU.d)
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hall _ (by simp)).trans (hall _ (by simp)).symm
          · exact (hall _ (by simp)).trans (hall _ (by simp)).symm
        · exact (hle (deleteEdges_adj.mpr ⟨hpq, fun hm ↦ hm.elim h1 h2⟩)).reachable
    have hreach_U : ∀ {x y : C.supp}, U.Walk x y → (τU.apply U).Reachable x y := by
      intro x y w
      induction w with
      | nil => exact .rfl
      | cons hpq _ ih => exact (hstep _ _ hpq).trans ih
    exact ⟨fun x y ↦ hreach_U (hU.1 x y).some⟩
  have hcard : (τU.apply U).edgeFinset.card = Fintype.card C.supp := by
    let dC : C.supp → ℕ := fun v ↦ (U.neighborSet v).ncard
    exact (card_edgeFinset_eq_of_hasDegreeSeq
      (τU.hasDegreeSeq_apply ((hasDegreeSeq_iff dC U).mpr fun _ ↦ rfl))
      ((hasDegreeSeq_iff dC U).mpr fun _ ↦ rfl)).trans hU.2
  exact (isUSwitch_iff τU U).mpr ⟨hU, hτU, (SimpleGraph.isUnicyclic_iff).mpr ⟨hConn', hcard⟩⟩

private lemma opp_acyc_of_unicyclic_comp [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {K : G.ConnectedComponent} (hnot : ¬ (G.induce K.supp).IsAcyclic)
    {x y : V} (hx : x ∈ K.supp) (hy : y ∈ K.supp)
    (hxy : s(x, y) ∈ (forestSubgraph G).edgeSet)
    {e' : Sym2 V} (he' : ∀ u v : V, e' = s(u, v) → ¬ (u ∈ K.supp ∧ v ∈ K.supp)) :
    ((G.deleteEdges {s(x, y), e'}).induce
      ((G.deleteEdges {s(x, y), e'}).connectedComponentMk x).supp).IsAcyclic ↔
      ¬ ((G.deleteEdges {s(x, y), e'}).induce
        ((G.deleteEdges {s(x, y), e'}).connectedComponentMk y).supp).IsAcyclic := by
  classical
  let G' := G.deleteEdges {s(x, y), e'}
  let comp : V → G'.ConnectedComponent := G'.connectedComponentMk
  let acyc (z : V) : Prop := (G'.induce (comp z).supp).IsAcyclic
  have hG'_le : G' ≤ G := deleteEdges_le _
  have hne_xy : comp x ≠ comp y := not_reachable_deleteEdges_of_mem_forestSubgraph hG e' hxy
  have hsub (z : V) (hz : z ∈ K.supp) : (comp z).supp ⊆ K.supp := fun w hw ↦
    (ConnectedComponent.mem_supp_iff K w).mpr
      ((ConnectedComponent.sound ((ConnectedComponent.exact hw).mono hG'_le)).trans
        ((ConnectedComponent.mem_supp_iff K z).mp hz))
  have hnot_both_cyc : ¬ (¬ acyc x ∧ ¬ acyc y) := fun ⟨hnx, hny⟩ ↦
    not_two_nonacyclic_in_same_comp hG hG'_le hne_xy (hsub x hx) (hsub y hy) hnx hny
  have hnot_both_acyc : ¬ (acyc x ∧ acyc y) := by
    rintro ⟨hax, hay⟩
    rw [not_isAcyclic_iff_exists_isCycle] at hnot
    obtain ⟨u₀, c₀, hc₀⟩ := hnot
    let cG : G.Walk u₀.1 u₀.1 := c₀.map (Embedding.induce K.supp).toHom
    have hcG : cG.IsCycle := hc₀.map Subtype.val_injective
    have hdisj := disjoint_edgeSet_cyclesSpanning_forestSubgraph G
    have hnot_e' : ∀ (w₁ w₂ : K.supp) (q : (G.induce K.supp).Walk w₁ w₂) {e : Sym2 V},
        e ∈ (q.map (Embedding.induce K.supp).toHom).edges → e ≠ e' := by
      intro w₁ w₂ q e he heq
      simp only [Walk.edges_map, List.mem_map] at he
      obtain ⟨e₀, _, he₀_eq⟩ := he
      revert he₀_eq
      induction e₀ using Sym2.ind with | _ u v =>
        intro he₀_eq
        exact he' u.1 v.1 (heq.symm.trans he₀_eq.symm) ⟨u.2, v.2⟩
    have hcG_mem : ∀ e ∈ cG.edges, e ∈ G'.edgeSet := fun e he ↦ by
      rw [edgeSet_deleteEdges]
      refine ⟨cG.edges_subset_edgeSet he, fun hmem ↦ ?_⟩
      rcases hmem with rfl | rfl
      · exact Set.disjoint_left.mp hdisj (mem_edgeSet_cyclesSpanning_of_isCycle hcG he) hxy
      · exact hnot_e' u₀ u₀ c₀ he rfl
    let c' : G'.Walk u₀.1 u₀.1 := cG.transfer G' hcG_mem
    have hc' : c'.IsCycle := (Walk.isCycle_transfer _).mpr hcG
    have hnot_acyc_u₀ : ¬ acyc u₀.1 := by
      intro hacyc
      have hsupp : ∀ z ∈ c'.support, z ∈ (comp u₀.1).supp := fun z hz ↦
        (ConnectedComponent.mem_supp_iff _ z).mpr
          (ConnectedComponent.sound (c'.takeUntil z hz).reachable.symm)
      exact hacyc (c'.induce (comp u₀.1).supp hsupp)
        ((Walk.isCycle_map_iff_of_injective (f := (Embedding.induce _).toHom)
          Subtype.val_injective).mp (by simpa [Walk.map_induce] using hc'))
    have hreach_or : comp u₀.1 = comp x ∨ comp u₀.1 = comp y := by
      let _ : Fintype K.supp := Fintype.ofFinite _
      let _ : DecidableRel (G.induce K.supp).Adj := Classical.decRel _
      obtain ⟨w₀⟩ := K.connected_toSimpleGraph u₀ ⟨x, hx⟩
      let wG : G.Walk u₀.1 x := w₀.map (Embedding.induce K.supp).toHom
      have hw_del : (G.deleteEdges {e'}).Reachable u₀.1 x :=
        ⟨wG.transfer _ fun e he ↦ by
          rw [edgeSet_deleteEdges]
          exact ⟨wG.edges_subset_edgeSet he, fun hmem ↦
            hnot_e' u₀ ⟨x, hx⟩ w₀ he (Set.mem_singleton_iff.mp hmem)⟩⟩
      have hG'_eq : G' = (G.deleteEdges {e'}).deleteEdges {s(x, y)} := by
        rw [deleteEdges_deleteEdges, Set.singleton_union, Set.pair_comm]
      rcases reachable_deleteEdges_singleton_cases_loc hw_del with h | h | h
      · exact Or.inl (ConnectedComponent.sound (hG'_eq ▸ h))
      · exact Or.inl (ConnectedComponent.sound (hG'_eq ▸ h))
      · exact Or.inr (ConnectedComponent.sound (hG'_eq ▸ h))
    dsimp only [acyc] at hnot_acyc_u₀ hax hay
    rcases hreach_or with hux | huy
    · rw [hux] at hnot_acyc_u₀; exact hnot_acyc_u₀ hax
    · rw [huy] at hnot_acyc_u₀; exact hnot_acyc_u₀ hay
  change acyc x ↔ ¬ acyc y
  tauto

/-- **Repaired Theorem `\label{pswitchcaract}` (2)** (Section 5, L680–683, `[Finite V]` /
`¬ IsAcyclic` form): if `ab ∈ E(For(U))` and `cd ∈ E(For(U'))` for distinct non-acyclic
(unicyclic) components `U ≠ U'` of a pseudoforest `G`, then `τ` is a p-switch iff either the
residual components containing `b, c` are both acyclic, or those containing `a, d` are both acyclic
(equivalently, `comp(b)` is acyclic iff `comp(c)` is acyclic). -/
theorem pswitchcaract_part2_of_not_isAcyclic [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G)
    {U U' : G.ConnectedComponent} (hne : U ≠ U')
    (hU : ¬ (G.induce U.supp).IsAcyclic) (hU' : ¬ (G.induce U'.supp).IsAcyclic)
    (ha : τ.a ∈ U.supp) (hb : τ.b ∈ U.supp) (hc : τ.c ∈ U'.supp) (hd : τ.d ∈ U'.supp)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) :
    let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
    (IsPSwitch τ G ↔
      (((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∧
        (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∨
       ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∧
        (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic))) ∧
    (IsPSwitch τ G ↔
      ((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ↔
       (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic)) := by
  intro G'
  let comp : V → G'.ConnectedComponent := G'.connectedComponentMk
  let acyc (z : V) : Prop := (G'.induce (comp z).supp).IsAcyclic
  have hdisj_U : ∀ u v : V, s(τ.c, τ.d) = s(u, v) → ¬ (u ∈ U.supp ∧ v ∈ U.supp) := by
    intro u v heq ⟨hu, _⟩
    have hcu : u = τ.c ∨ u = τ.d := Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v)
    rcases hcu with rfl | rfl
    · exact hne (((ConnectedComponent.mem_supp_iff U τ.c).mp hu).symm.trans
        ((ConnectedComponent.mem_supp_iff U' τ.c).mp hc))
    · exact hne (((ConnectedComponent.mem_supp_iff U τ.d).mp hu).symm.trans
        ((ConnectedComponent.mem_supp_iff U' τ.d).mp hd))
  have hdisj_U' : ∀ u v : V, s(τ.a, τ.b) = s(u, v) → ¬ (u ∈ U'.supp ∧ v ∈ U'.supp) := by
    intro u v heq ⟨hu, _⟩
    have hau : u = τ.a ∨ u = τ.b := Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v)
    rcases hau with rfl | rfl
    · exact hne (((ConnectedComponent.mem_supp_iff U τ.a).mp ha).symm.trans
        ((ConnectedComponent.mem_supp_iff U' τ.a).mp hu))
    · exact hne (((ConnectedComponent.mem_supp_iff U τ.b).mp hb).symm.trans
        ((ConnectedComponent.mem_supp_iff U' τ.b).mp hu))
  have h_ab : acyc τ.a ↔ ¬ acyc τ.b := opp_acyc_of_unicyclic_comp hG hU ha hb hab hdisj_U
  have h_cd_raw := opp_acyc_of_unicyclic_comp hG hU' hc hd hcd hdisj_U'
  rw [Set.pair_comm] at h_cd_raw
  have h_cd : acyc τ.c ↔ ¬ acyc τ.d := h_cd_raw
  have hchar : IsPSwitch τ G ↔ (acyc τ.a ∨ acyc τ.c) ∧ (acyc τ.b ∨ acyc τ.d) :=
    isPSwitch_iff_forall_mem_forestSubgraph hG hτ hab hcd
  change (IsPSwitch τ G ↔ (acyc τ.b ∧ acyc τ.c) ∨ (acyc τ.a ∧ acyc τ.d)) ∧
    (IsPSwitch τ G ↔ (acyc τ.b ↔ acyc τ.c))
  rw [hchar]
  constructor <;> tauto

/-- **Repaired Theorem `\label{pswitchcaract}` (2)** (Section 5, L680–683): if `ab ∈ E(For(U))`
and `cd ∈ E(For(U'))` for distinct unicyclic components `U ≠ U'` of a pseudoforest `G`, then
`τ` is a p-switch iff either the residual components containing `b, c` are both acyclic, or those
containing `a, d` are both acyclic (equivalently, `comp(b)` is acyclic iff `comp(c)` is acyclic).
-/
theorem pswitchcaract_part2 [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) {U U' : G.ConnectedComponent} (hne : U ≠ U')
    [Fintype U.supp] [Fintype U'.supp]
    [DecidableRel (G.induce U.supp).Adj] [DecidableRel (G.induce U'.supp).Adj]
    (hU : (G.induce U.supp).IsUnicyclic) (hU' : (G.induce U'.supp).IsUnicyclic)
    (ha : τ.a ∈ U.supp) (hb : τ.b ∈ U.supp) (hc : τ.c ∈ U'.supp) (hd : τ.d ∈ U'.supp)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) :
    let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
    (IsPSwitch τ G ↔
      (((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∧
        (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∨
       ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∧
        (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic))) ∧
    (IsPSwitch τ G ↔
      ((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ↔
       (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic)) :=
  pswitchcaract_part2_of_not_isAcyclic hG hτ hne hU.not_isAcyclic hU'.not_isAcyclic
    ha hb hc hd hab hcd

/-- Case of `pswitchcaract_part3` where at least one removed edge lies in `Cyc(G)`: `τ` is always
a p-switch on `G`. -/
theorem pswitchcaract_part3_of_cycle [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hcyc : s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet ∨
      s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet) :
    IsPSwitch τ G := by
  have hab_u : s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet ∨
      s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet := by
    rw [← Set.mem_union, ← edgeSet_cyclesSpanning_union_forestSubgraph]
    exact ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1
  have hcd_u : s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet ∨
      s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet := by
    rw [← Set.mem_union, ← edgeSet_cyclesSpanning_union_forestSubgraph]
    exact ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.2.1
  rcases hcyc with hab | hcd
  · rcases hcd_u with hcd | hcd
    · exact lema2switchpswitch hG hτ (Or.inr ⟨hab, hcd⟩)
    · rw [isPSwitch_iff, ← τ.swapRows_apply hτ]
      have hp := lema2switchpswitch hG (τ.swapRows_isValid_iff.mpr hτ)
        (Or.inl ⟨by simpa using hcd, by simpa using hab⟩)
      exact ⟨hG, hτ, ((isPSwitch_iff _ _).mp hp).2.2⟩
  · rcases hab_u with hab | hab
    · exact lema2switchpswitch hG hτ (Or.inr ⟨hab, hcd⟩)
    · exact lema2switchpswitch hG hτ (Or.inl ⟨hab, hcd⟩)

/-- Case of `pswitchcaract_part3` where both removed edges lie in `For(G)` and at least one lies
in an acyclic component of `G`: `τ` is always a p-switch on `G`. -/
theorem pswitchcaract_part3_of_acyclic_comp [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet)
    (hacyc : (G.induce (G.connectedComponentMk τ.a).supp).IsAcyclic ∨
      (G.induce (G.connectedComponentMk τ.c).supp).IsAcyclic) :
    IsPSwitch τ G := by
  rcases hacyc with ha | hc
  · exact lem2switchpswitch_part2 hG hτ ha hcd
  · rw [isPSwitch_iff, ← τ.swapRows_apply hτ]
    rw [← τ.swapRows_a] at hc
    have hp := lem2switchpswitch_part2 hG (τ.swapRows_isValid_iff.mpr hτ) hc (by simpa using hab)
    exact ⟨hG, hτ, ((isPSwitch_iff _ _).mp hp).2.2⟩

/-- Sufficient condition in the remaining case where `ab` and `cd` lie in the same component of
`For(U)`: if deleting `ab` places `c` in an acyclic component (or deleting `cd` places `a` in an
acyclic component), then `τ` is a p-switch on `G`. -/
theorem pswitchcaract_part3_of_separates [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet)
    (hsep : ((G.deleteEdges {s(τ.a, τ.b)}).induce
        ((G.deleteEdges {s(τ.a, τ.b)}).connectedComponentMk τ.c).supp).IsAcyclic ∨
      ((G.deleteEdges {s(τ.c, τ.d)}).induce
        ((G.deleteEdges {s(τ.c, τ.d)}).connectedComponentMk τ.a).supp).IsAcyclic) :
    IsPSwitch τ G := by
  have hchar := isPSwitch_iff_forall_mem_forestSubgraph hG hτ hab hcd
  dsimp only at hchar
  rw [hchar]
  rcases (τ.isValid_iff G).mp hτ with ⟨_, hac, had, _, _, _, eab, ecd, _, _⟩
  have hne_edges : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac h1.symm; exact had h2.symm]
  rcases hsep with hc | ha
  · have hd : ((G.deleteEdges {s(τ.a, τ.b)}).induce
        ((G.deleteEdges {s(τ.a, τ.b)}).connectedComponentMk τ.d).supp).IsAcyclic := by
      have hadj : (G.deleteEdges {s(τ.a, τ.b)}).Adj τ.c τ.d := deleteEdges_adj.mpr ⟨ecd, hne_edges⟩
      rwa [ConnectedComponent.sound hadj.symm.reachable]
    have hG' : G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} =
        (G.deleteEdges {s(τ.a, τ.b)}).deleteEdges {s(τ.c, τ.d)} := by
      rw [deleteEdges_deleteEdges, Set.singleton_union]
    rw [hG']
    exact ⟨Or.inr (isAcyclic_induce_deleteEdges_of_comp hc),
      Or.inr (isAcyclic_induce_deleteEdges_of_comp hd)⟩
  · have hb : ((G.deleteEdges {s(τ.c, τ.d)}).induce
        ((G.deleteEdges {s(τ.c, τ.d)}).connectedComponentMk τ.b).supp).IsAcyclic := by
      have hadj : (G.deleteEdges {s(τ.c, τ.d)}).Adj τ.a τ.b :=
        deleteEdges_adj.mpr ⟨eab, hne_edges.symm⟩
      rwa [ConnectedComponent.sound hadj.symm.reachable]
    have hG' : G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} =
        (G.deleteEdges {s(τ.c, τ.d)}).deleteEdges {s(τ.a, τ.b)} := by
      rw [deleteEdges_deleteEdges, Set.singleton_union, Set.pair_comm]
    rw [hG']
    exact ⟨Or.inl (isAcyclic_induce_deleteEdges_of_comp ha),
      Or.inl (isAcyclic_induce_deleteEdges_of_comp hb)⟩

/-- **Repaired Theorem `\label{pswitchcaract}` (3)** (Section 5, L684): remaining cases for a
valid 2-switch `τ` on a finite pseudoforest `G`:
- whenever at least one edge lies in `Cyc(G)`, `τ` is a p-switch;
- whenever both edges lie in `For(G)` and at least one lies in an acyclic component, `τ` is a
  p-switch;
- whenever both edges lie in the same component of `For(U)` for a unicyclic component `U`, `τ` is
  a p-switch iff neither `ac` nor `bd` connects two non-acyclic components of `G - ab - cd` (in
  particular whenever one edge separates the other from the cycle). -/
theorem pswitchcaract_part3 [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    ((s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet ∨
        s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet) → IsPSwitch τ G) ∧
    ((s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet ∧
        s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) →
      ((G.induce (G.connectedComponentMk τ.a).supp).IsAcyclic ∨
        (G.induce (G.connectedComponentMk τ.c).supp).IsAcyclic) → IsPSwitch τ G) ∧
    ((s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet ∧
        s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) →
      G.connectedComponentMk τ.a = G.connectedComponentMk τ.c →
      (forestSubgraph G).connectedComponentMk τ.a =
        (forestSubgraph G).connectedComponentMk τ.c →
      (IsPSwitch τ G ↔
        let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
        ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∨
          (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∧
        ((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∨
          (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic))) :=
  ⟨fun h ↦ pswitchcaract_part3_of_cycle hG hτ h,
   fun ⟨hab, hcd⟩ ha ↦ pswitchcaract_part3_of_acyclic_comp hG hτ hab hcd ha,
   fun ⟨hab, hcd⟩ _ _ ↦ isPSwitch_iff_forall_mem_forestSubgraph hG hτ hab hcd⟩

/-- **Repaired Theorem `\label{pswitchcaract}`** (Section 5, L673–686): complete characterization
of p-switches on a finite pseudoforest `G`, combining parts (1), repaired (2), and repaired (3). -/
theorem pswitchcaract [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    (∀ (U : G.ConnectedComponent) [Fintype U.supp] [DecidableRel (G.induce U.supp).Adj],
      (G.induce U.supp).IsUnicyclic →
      ∀ (ha : τ.a ∈ U.supp) (hb : τ.b ∈ U.supp) (hc : τ.c ∈ U.supp) (hd : τ.d ∈ U.supp),
        s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet →
        s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet →
        (forestSubgraph (G.induce U.supp)).connectedComponentMk ⟨τ.a, ha⟩ ≠
          (forestSubgraph (G.induce U.supp)).connectedComponentMk ⟨τ.c, hc⟩ →
        (IsPSwitch τ G ↔
          ∀ e ∈ (cyclesSpanning (G.induce U.supp)).edgeSet,
            IsTSwitch ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
              ((G.induce U.supp).deleteEdges {e}))) ∧
    (∀ (U U' : G.ConnectedComponent), U ≠ U' →
      ∀ [Fintype U.supp] [Fintype U'.supp]
        [DecidableRel (G.induce U.supp).Adj] [DecidableRel (G.induce U'.supp).Adj],
      (G.induce U.supp).IsUnicyclic → (G.induce U'.supp).IsUnicyclic →
      τ.a ∈ U.supp → τ.b ∈ U.supp → τ.c ∈ U'.supp → τ.d ∈ U'.supp →
      s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet →
      s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet →
      let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
      (IsPSwitch τ G ↔
        (((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∧
          (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∨
         ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∧
          (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic)))) ∧
    ((s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet ∨
        s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet) → IsPSwitch τ G) ∧
    ((s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet ∧
        s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) →
      ((G.induce (G.connectedComponentMk τ.a).supp).IsAcyclic ∨
        (G.induce (G.connectedComponentMk τ.c).supp).IsAcyclic) → IsPSwitch τ G) ∧
    ((s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet ∧
        s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) →
      G.connectedComponentMk τ.a = G.connectedComponentMk τ.c →
      (forestSubgraph G).connectedComponentMk τ.a =
        (forestSubgraph G).connectedComponentMk τ.c →
      (IsPSwitch τ G ↔
        let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
        ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∨
          (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∧
        ((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∨
          (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic))) :=
  ⟨fun _ _ _ hU ha hb hc hd hab hcd hdiff ↦ pswitchcaract_part1 hG hτ hU ha hb hc hd hab hcd hdiff,
   fun _ _ hne _ _ _ _ hU hU' ha hb hc hd hab hcd ↦
     (pswitchcaract_part2 hG hτ hne hU hU' ha hb hc hd hab hcd).1,
   (pswitchcaract_part3 hG hτ).1,
   (pswitchcaract_part3 hG hτ).2.1,
   (pswitchcaract_part3 hG hτ).2.2⟩

end PSwitchCharacterization

end Papers.arxiv_2603_07439
