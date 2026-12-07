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
public import Papers.arxiv_2603_07439.Forests
public import Papers.arxiv_2603_07439.BergeTaylor
public import Papers.arxiv_2603_07439.UnicyclicSwitches

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# P-Switches and Structural Lemmas on Pseudoforests

This module formalizes the foundational Section 5 lemmas of
`arXiv:2603.07439v3` (*2-switch: transition and stability on forests and pseudoforests* by
Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume) on canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Switch inclusions and cyclicity**: `IsTSwitch.isPSwitch`, `IsFSwitch.isPSwitch`,
  `IsUSwitch.isPSwitch`, `isPseudoforest_iff_hasCyclicityLe_one`,
  `isPseudoforest_iff_cyclicity_le_one`, `pseudoforest_isBridge_iff_mem_forestSubgraph`.
- **Counting and component helpers**: `edgeSet_induce_image_val`,
  `ncard_edgeSet_induce_of_isAcyclic_or_isUnicyclic`, `deleteEdges_le_apply`.
- **Section 5 lemmas**: `lem2switchpswitch_part1`, `lem2switchpswitch_part2`,
  `twoSwitch_in_C_U_eq_pswitch`, `lema2switchpswitch`,
  `isPSwitch_iff_forall_mem_forestSubgraph`.

## Source correspondence

- Section 5 (`\label{sec-p-switch}`, L610–670): inclusion of t-, f-, and u-switches in p-switches,
  cyclicity `≤ 1` characterization, Lemma `\label{lem2switchpswitch}`, Lemma
  `\label{2switch.in.C_U=pswitch.in.U}`, Lemma `\label{lema2switchpswitch}`, and the forest-edge
  characterization `isPSwitch_iff_forall_mem_forestSubgraph` used in `\label{pswitchcaract}`.

## Formalization Notes

None (theorem `\label{pswitchcaract}` and its repaired statements live in
`Papers/arxiv_2603_07439/PSwitchCharacterization.lean`).
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Switch Inclusions, Cyclicity, and Bridge Decomposition -/

section PSwitchTheory

variable {V : Type*}

/-- Every t-switch on a tree is a p-switch (Section 5, L612). -/
theorem IsTSwitch.isPSwitch {τ : TwoSwitch V} {T : SimpleGraph V} (h : IsTSwitch τ T) :
    IsPSwitch τ T := by
  rcases (isTSwitch_iff τ T).mp h with ⟨hT, hτ, hT'⟩
  exact (isPSwitch_iff τ T).mpr ⟨hT.isAcyclic.isPseudoforest, hτ, hT'.isAcyclic.isPseudoforest⟩

/-- Every f-switch on a forest is a p-switch (Section 5, L612). -/
theorem IsFSwitch.isPSwitch {τ : TwoSwitch V} {F : SimpleGraph V} (h : IsFSwitch τ F) :
    IsPSwitch τ F := by
  rcases (isFSwitch_iff τ F).mp h with ⟨hF, hτ, hF'⟩
  exact (isPSwitch_iff τ F).mpr ⟨hF.isPseudoforest, hτ, hF'.isPseudoforest⟩

/-- Every u-switch on a unicyclic graph is a p-switch (Section 5, L612). -/
theorem IsUSwitch.isPSwitch [Fintype V] {τ : TwoSwitch V} {U : SimpleGraph V}
    (h : IsUSwitch τ U) : IsPSwitch τ U := by
  classical
  rcases (isUSwitch_iff τ U).mp h with ⟨hU, hτ, hU'⟩
  exact (isPSwitch_iff τ U).mpr ⟨hU.isPseudoforest, hτ, hU'.isPseudoforest⟩

private lemma finite_simpleCycle [Finite V] (G : SimpleGraph V) : Finite (SimpleCycle G) :=
  Finite.of_injective SimpleCycle.edges fun _ _ h ↦ SimpleCycle.ext h

/-- Section 5 (L640): a finite graph is a pseudoforest iff every component has at most one simple
cycle (`HasCyclicityLe G 1`). -/
theorem isPseudoforest_iff_hasCyclicityLe_one [Finite V] {G : SimpleGraph V} :
    G.IsPseudoforest ↔ HasCyclicityLe G 1 := by
  rw [isPseudoforest_iff, hasCyclicityLe_iff]
  refine forall_congr' fun C ↦ ?_
  let _ : Finite (SimpleCycle (G.induce C.supp)) := finite_simpleCycle _
  let _ : Fintype (SimpleCycle (G.induce C.supp)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]

/-- Section 5 (L640): a finite graph is a pseudoforest iff its cyclicity satisfies
`cyclicity G ≤ 1`. -/
theorem isPseudoforest_iff_cyclicity_le_one [Finite V] {G : SimpleGraph V} :
    G.IsPseudoforest ↔ cyclicity G ≤ 1 := by
  rw [isPseudoforest_iff_hasCyclicityLe_one, cyclicity_le_iff]

lemma mem_cycleVerts_induce_of_mem {G : SimpleGraph V} {C : G.ConnectedComponent} {x : V}
    (hx : x ∈ C.supp) (hx_cyc : x ∈ cycleVerts G) :
    (⟨x, hx⟩ : C.supp) ∈ cycleVerts (G.induce C.supp) := by
  classical
  obtain ⟨u, c, hc, hxc⟩ := (mem_cycleVerts G x).mp hx_cyc
  let c' := c.rotate x hxc
  have hc' : c'.IsCycle := hc.rotate hxc
  have hsupp : ∀ z ∈ c'.support, z ∈ C.supp := fun z hz ↦
    (ConnectedComponent.mem_supp_iff C z).mpr
      ((ConnectedComponent.sound (c'.takeUntil z hz).reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff C x).mp hx))
  refine (mem_cycleVerts _ _).mpr
    ⟨⟨x, hx⟩, (c'.induce C.supp hsupp).copy rfl rfl, ?_, Walk.start_mem_support _⟩
  exact ((Walk.isCycle_map_iff_of_injective
    (f := (Embedding.induce C.supp).toHom) Subtype.val_injective).mp
    (by simpa [Walk.map_induce] using hc'))

lemma pseudoforest_comp_isUnicyclic_and_deleteEdge_isTree_of_mem_cyclesSpanning [Finite V]
    {G : SimpleGraph V} (hG : G.IsPseudoforest) {u v : V}
    (huv : s(u, v) ∈ (cyclesSpanning G).edgeSet) :
    let C := G.connectedComponentMk u
    let _ : Fintype C.supp := Fintype.ofFinite _
    let _ : DecidableRel (G.induce C.supp).Adj := Classical.decRel _
    (G.induce C.supp).IsUnicyclic ∧ ((G.deleteEdges {s(u, v)}).induce C.supp).IsTree := by
  classical
  rcases (cyclesSpanning_adj G u v).mp huv with ⟨hadj, hu_cyc, hv_cyc⟩
  let C := G.connectedComponentMk u
  let _ : Fintype C.supp := Fintype.ofFinite _
  have huC : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hvC : v ∈ C.supp :=
    (ConnectedComponent.mem_supp_iff C v).mpr (ConnectedComponent.sound hadj.symm.reachable)
  have hu_sub := mem_cycleVerts_induce_of_mem huC hu_cyc
  have hv_sub := mem_cycleVerts_induce_of_mem hvC hv_cyc
  have hnot_acyc : ¬ (G.induce C.supp).IsAcyclic := by
    intro hacyc
    obtain ⟨w, c, hc, _⟩ := (mem_cycleVerts _ _).mp hu_sub
    exact hacyc c hc
  have hU : (G.induce C.supp).IsUnicyclic :=
    ((isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic.mp hG C).resolve_left
      hnot_acyc)
  have huv_sub : s(⟨u, huC⟩, ⟨v, hvC⟩) ∈ (cyclesSpanning (G.induce C.supp)).edgeSet :=
    (cyclesSpanning_adj _ _ _).mpr ⟨hadj, hu_sub, hv_sub⟩
  have hT_sub := unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning hU huv_sub
  have heq_del : (G.deleteEdges {s(u, v)}).induce C.supp =
      (G.induce C.supp).deleteEdges {s(⟨u, huC⟩, ⟨v, hvC⟩)} := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff]
  exact ⟨by convert hU, heq_del ▸ hT_sub⟩

/-- In any finite pseudoforest `G`, the bridges of `G` are precisely the edges of
`forestSubgraph G`. -/
theorem pseudoforest_isBridge_iff_mem_forestSubgraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ e ∈ (forestSubgraph G).edgeSet := by
  constructor
  · intro hbr
    have hnot_cyc : e ∉ (cyclesSpanning G).edgeSet := fun hcyc ↦ by
      induction e using Sym2.ind with | _ u v =>
        obtain ⟨_, hT⟩ :=
          pseudoforest_comp_isUnicyclic_and_deleteEdge_isTree_of_mem_cyclesSpanning hG hcyc
        let C := G.connectedComponentMk u
        have huC : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr
          (ConnectedComponent.sound (cyclesSpanning_le G hcyc).symm.reachable)
        exact (isBridge_iff.mp hbr) ((hT.connected ⟨u, huC⟩ ⟨v, hvC⟩).map
          (Embedding.induce C.supp).toHom)
    rw [edgeSet_cyclesSpanning_union_forestSubgraph G, Set.mem_union] at he
    exact he.resolve_left hnot_cyc
  · intro hfor
    have hnot := Set.disjoint_right.mp (disjoint_edgeSet_cyclesSpanning_forestSubgraph G) hfor
    rw [isBridge_iff_forall_cycle_notMem he]
    exact fun _ _ hc hec ↦ hnot (mem_edgeSet_cyclesSpanning_of_isCycle hc hec)

/-- Image of `(H.induce S).edgeSet` in `Sym2 V` consists of `H`-edges with both endpoints in
`S`. -/
lemma edgeSet_induce_image_val {H : SimpleGraph V} {S : Set V} :
    Sym2.map Subtype.val '' (H.induce S).edgeSet = {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ S} := by
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_image, Set.mem_sep_iff, mem_edgeSet]
    constructor
    · rintro ⟨p, hp, heq⟩
      induction p using Sym2.ind with | _ x y =>
        have hxy : H.Adj x.1 y.1 := hp
        change s(x.1, y.1) = s(u, v) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _⟩
        · exact ⟨hxy.symm, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _⟩
    · rintro ⟨huv, hmem⟩
      exact ⟨s(⟨u, hmem u (Sym2.mem_mk_left _ _)⟩, ⟨v, hmem v (Sym2.mem_mk_right _ _)⟩),
        huv, rfl⟩

/-- In any finite pseudoforest `H`, each component `D` satisfies `|E(D)| + [D is acyclic] =
|V(D)|`. -/
lemma ncard_edgeSet_induce_of_isAcyclic_or_isUnicyclic [Finite V] {H : SimpleGraph V}
    {D : H.ConnectedComponent} :
    H.IsPseudoforest →
      (H.induce D.supp).edgeSet.ncard +
        (by classical exact if (H.induce D.supp).IsAcyclic then 1 else 0) = D.supp.ncard := by
  classical
  intro hH
  let _ : Fintype D.supp := Fintype.ofFinite _
  let _ : DecidableRel H.Adj := Classical.decRel _
  rcases isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic.mp hH D with
    hacyc | huni
  · split_ifs
    have hT : (H.induce D.supp).IsTree := ⟨D.connected_toSimpleGraph, hacyc⟩
    have hcard := hT.ncard_edgeSet_add_one
    rwa [Nat.card_coe_set_eq] at hcard
  · have hnot : ¬ (H.induce D.supp).IsAcyclic := huni.not_isAcyclic
    split_ifs
    rw [add_zero, ← (H.induce D.supp).coe_edgeFinset, Set.ncard_coe_finset,
      (SimpleGraph.isUnicyclic_iff.mp huni).2, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Residual graph `G - ab - cd` is a subgraph of `τ.apply G` for any valid `τ`. -/
lemma deleteEdges_le_apply {G : SimpleGraph V} {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} ≤ τ.apply G := by
  intro u v h
  rw [τ.adj_apply_of_isValid hτ]
  rcases deleteEdges_adj.mp h with ⟨huv, hnot⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact Or.inl ⟨huv, hnot.1, hnot.2⟩

private lemma twoSwitch_addedEdges_ne {G : SimpleGraph V} {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    s(τ.a, τ.c) ≠ s(τ.b, τ.d) := by
  rcases (τ.isValid_iff G).mp hτ with ⟨hab, _, had, _, _, _, _, _, _, _⟩
  rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hab h1; exact had h1]

lemma reachable_deleteEdges_singleton_cases_loc {W : Type*} {H : SimpleGraph W}
    {x y u v : W} (hr : H.Reachable u v) :
    (H.deleteEdges {s(x, y)}).Reachable u v ∨
      (H.deleteEdges {s(x, y)}).Reachable u x ∨ (H.deleteEdges {s(x, y)}).Reachable u y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Or.inl .rfl
  | @cons p q _ hadj _ ih =>
    by_cases heq : s(p, q) = s(x, y)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inl .rfl)
      · exact Or.inr (Or.inr .rfl)
    · have hadj' : (H.deleteEdges {s(x, y)}).Adj p q := deleteEdges_adj.mpr ⟨hadj, heq⟩
      exact ih.imp hadj'.reachable.trans (Or.imp hadj'.reachable.trans hadj'.reachable.trans)

private lemma isPSwitch_iff_count [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    IsPSwitch τ G ↔
      ∀ C : (τ.apply G).ConnectedComponent,
        (by
          classical
          exact (if τ.a ∈ C.supp then 1 else 0) + (if τ.b ∈ C.supp then 1 else 0) ≤
            {D : (G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).ConnectedComponent |
              Quot.liftOn D (τ.apply G).connectedComponentMk
                (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
              ((G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).induce D.supp).IsAcyclic}.ncard) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (τ.apply G).ConnectedComponent := Fintype.ofFinite _
  let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  let f : G'.ConnectedComponent → (τ.apply G).ConnectedComponent :=
    fun D ↦ Quot.liftOn D (τ.apply G).connectedComponentMk
      (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ)))
  have hG' : G'.IsPseudoforest := hG.anti (deleteEdges_le _)
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  have hne_ac_bd := twoSwitch_addedEdges_ne hτ
  have hac_adj : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
  have hbd_adj : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
  rcases (τ.isValid_iff G).mp hτ with ⟨_, _, _, _, _, _, _, _, hnac, hnbd⟩
  have hdisj_supp : ∀ {D₁ D₂ : G'.ConnectedComponent}, D₁ ≠ D₂ → Disjoint D₁.supp D₂.supp :=
    fun {_ _} hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne (((ConnectedComponent.mem_supp_iff _ x).mp hx₁).symm.trans
        ((ConnectedComponent.mem_supp_iff _ x).mp hx₂))
  have hcount : ∀ C : (τ.apply G).ConnectedComponent,
      ((τ.apply G).induce C.supp).edgeSet.ncard ≤ C.supp.ncard ↔
        (if τ.a ∈ C.supp then 1 else 0) + (if τ.b ∈ C.supp then 1 else 0) ≤
          {D : G'.ConnectedComponent | f D = C ∧ (G'.induce D.supp).IsAcyclic}.ncard := by
    intro C
    let FC : Finset G'.ConnectedComponent := Finset.univ.filter fun D ↦ f D = C
    have hV_eq : C.supp.ncard = ∑ D ∈ FC, D.supp.ncard := by
      let SC : Finset V := Finset.univ.filter (· ∈ C.supp)
      have hSC : SC.card = C.supp.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [SC]
      have hsum_univ :
          SC.card = ∑ D : G'.ConnectedComponent,
            (SC.filter fun x ↦ G'.connectedComponentMk x = D).card :=
        Finset.card_eq_sum_card_fiberwise (f := G'.connectedComponentMk)
          (t := (Finset.univ : Finset G'.ConnectedComponent)) (fun _ _ ↦ Finset.mem_univ _)
      have hsum_fc :
          ∑ D ∈ FC, (SC.filter fun x ↦ G'.connectedComponentMk x = D).card =
            ∑ D : G'.ConnectedComponent,
              (SC.filter fun x ↦ G'.connectedComponentMk x = D).card := by
        refine Finset.sum_subset (Finset.subset_univ FC) fun D _ hD ↦ ?_
        have hnot : f D ≠ C := fun h ↦ hD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxeq
        have hxC : x ∈ C.supp := (Finset.mem_filter.mp hx).2
        have hfx : f D = (τ.apply G).connectedComponentMk x := by rw [← hxeq]; rfl
        exact hnot (hfx.trans ((ConnectedComponent.mem_supp_iff C x).mp hxC))
      rw [← hSC, hsum_univ, ← hsum_fc]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [← Set.ncard_coe_finset]; congr 1; ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, ConnectedComponent.mem_supp_iff, SC]
      rw [and_iff_right_iff_imp]
      intro hx; exact (ConnectedComponent.mem_supp_iff C x).mpr (by
        have : f D = (τ.apply G).connectedComponentMk x := by rw [← hx]; rfl
        exact this.symm.trans (Finset.mem_filter.mp hD).2)
    let ImgC := Sym2.map Subtype.val '' ((τ.apply G).induce C.supp).edgeSet
    let ImgD (D : G'.ConnectedComponent) := Sym2.map Subtype.val '' (G'.induce D.supp).edgeSet
    let EaddC : Set (Sym2 V) := ImgC ∩ {s(τ.a, τ.c), s(τ.b, τ.d)}
    have hImgC_card : ((τ.apply G).induce C.supp).edgeSet.ncard = ImgC.ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    have hImgD_card (D : G'.ConnectedComponent) :
        (G'.induce D.supp).edgeSet.ncard = (ImgD D).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    have hImgC_eq : ImgC = (⋃ D ∈ (FC : Set G'.ConnectedComponent), ImgD D) ∪ EaddC := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [ImgC, ImgD, EaddC, edgeSet_induce_image_val, Set.mem_union, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Finset.mem_coe, mem_edgeSet]
        constructor
        · rintro ⟨huv, hmem⟩
          rw [τ.adj_apply_of_isValid hτ] at huv
          rcases huv with ⟨hGuv, h1, h2⟩ | h | h
          · left; refine ⟨G'.connectedComponentMk u, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (ConnectedComponent.mem_supp_iff C u).mp (hmem u (Sym2.mem_mk_left _ _))⟩
            · have huv' : G'.Adj u v := deleteEdges_adj.mpr ⟨hGuv, fun hm ↦ hm.elim h1 h2⟩
              refine ⟨huv', fun z hz ↦ ?_⟩
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact ConnectedComponent.connectedComponentMk_mem
              · exact ConnectedComponent.sound huv'.symm.reachable
          · right; exact ⟨⟨by rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inl h),
              hmem⟩, Or.inl h⟩
          · right; exact ⟨⟨by rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr h),
              hmem⟩, Or.inr h⟩
        · rintro (⟨D, hDC, hG'uv, hDmem⟩ | ⟨⟨huv, hmem⟩, _⟩)
          · refine ⟨deleteEdges_le_apply hτ hG'uv, fun z hz ↦ ?_⟩
            have hzD : z ∈ D.supp := hDmem z hz
            exact (ConnectedComponent.mem_supp_iff C z).mpr (by
              have hz_eq := (ConnectedComponent.mem_supp_iff D z).mp hzD
              have : f D = (τ.apply G).connectedComponentMk z := by rw [← hz_eq]; rfl
              exact this.symm.trans (Finset.mem_filter.mp hDC).2)
          · exact ⟨huv, hmem⟩
    have hdisj_D : (FC : Set G'.ConnectedComponent).PairwiseDisjoint ImgD := fun D₁ _ D₂ _ hne ↦
      Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
        induction e using Sym2.ind with | _ u v =>
          dsimp only [ImgD] at he₁ he₂
          rw [edgeSet_induce_image_val] at he₁ he₂
          exact Set.disjoint_left.mp (hdisj_supp hne)
            (he₁.2 u (Sym2.mem_mk_left _ _)) (he₂.2 u (Sym2.mem_mk_left _ _))
    have hdisj_add : Disjoint (⋃ D ∈ (FC : Set G'.ConnectedComponent), ImgD D) EaddC :=
      Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
        rw [Set.mem_iUnion₂] at he₁
        rcases he₁ with ⟨D, _, hD⟩
        dsimp only [ImgD] at hD
        rw [edgeSet_induce_image_val] at hD
        rcases he₂.2 with rfl | rfl
        · exact hnac (deleteEdges_le _ hD.1)
        · exact hnbd (deleteEdges_le _ hD.1)
    have hEadd_card : EaddC.ncard =
        (if τ.a ∈ C.supp then 1 else 0) + (if τ.b ∈ C.supp then 1 else 0) := by
      have hpair_mem (x y : V) (hxy : (τ.apply G).Adj x y) (hmem : s(x, y) ∈ ({s(τ.a, τ.c),
          s(τ.b, τ.d)} : Set (Sym2 V))) : s(x, y) ∈ EaddC ↔ x ∈ C.supp := by
        simp only [EaddC, ImgC, Set.mem_inter_iff, edgeSet_induce_image_val, Set.mem_sep_iff,
          mem_edgeSet, hmem, and_true]
        refine ⟨fun ⟨_, h⟩ ↦ h _ (Sym2.mem_mk_left _ _), fun hx ↦ ⟨hxy, fun z hz ↦ ?_⟩⟩
        rcases Sym2.mem_iff.mp hz with hzx | hzy
        · exact hzx ▸ hx
        · exact hzy ▸ (ConnectedComponent.mem_supp_iff C y).mpr
            ((ConnectedComponent.sound hxy.symm.reachable).trans
              ((ConnectedComponent.mem_supp_iff C x).mp hx))
      have hac_mem := hpair_mem τ.a τ.c hac_adj (Or.inl rfl)
      have hbd_mem := hpair_mem τ.b τ.d hbd_adj (Or.inr rfl)
      let A : Set (Sym2 V) := if τ.a ∈ C.supp then {s(τ.a, τ.c)} else ∅
      let B : Set (Sym2 V) := if τ.b ∈ C.supp then {s(τ.b, τ.d)} else ∅
      have heq : EaddC = A ∪ B := by
        ext e; simp only [A, B, Set.mem_union]
        by_cases ha : τ.a ∈ C.supp <;> by_cases hb : τ.b ∈ C.supp <;>
          simp only [ha, hb, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            or_false, false_or]
        · exact ⟨fun h ↦ h.2.imp id id, fun h ↦ h.elim (fun he ↦ he ▸ hac_mem.mpr ha)
            (fun he ↦ he ▸ hbd_mem.mpr hb)⟩
        · refine ⟨fun h ↦ h.2.elim id (fun he ↦ absurd (he ▸ h) (fun hh ↦ hb (hbd_mem.mp hh))),
            fun he ↦ he ▸ hac_mem.mpr ha⟩
        · refine ⟨fun h ↦ h.2.elim (fun he ↦ absurd (he ▸ h) (fun hh ↦ ha (hac_mem.mp hh))) id,
            fun he ↦ he ▸ hbd_mem.mpr hb⟩
        · exact ⟨fun h ↦ h.2.elim (fun he ↦ ha (hac_mem.mp (he ▸ h)))
            (fun he ↦ hb (hbd_mem.mp (he ▸ h))), False.elim⟩
      have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun e hA hB ↦ by
        dsimp only [A, B] at hA hB
        split_ifs at hA hB <;> simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false] at hA hB
        exact hne_ac_bd (hA.symm.trans hB)
      rw [heq, Set.ncard_union_eq hdisj_AB (Set.toFinite _) (Set.toFinite _)]
      dsimp only [A, B]; split_ifs <;> simp
    have hE_eq : ((τ.apply G).induce C.supp).edgeSet.ncard =
        (∑ D ∈ FC, (G'.induce D.supp).edgeSet.ncard) +
          ((if τ.a ∈ C.supp then 1 else 0) + (if τ.b ∈ C.supp then 1 else 0)) := by
      rw [hImgC_card, hImgC_eq, Set.ncard_union_eq hdisj_add (Set.toFinite _) (Set.toFinite _),
        hEadd_card]
      congr 1
      let ImgDFin (D : G'.ConnectedComponent) : Finset (Sym2 V) := Finset.univ.filter (· ∈ ImgD D)
      have hImgDFin_coe (D : G'.ConnectedComponent) : (ImgDFin D : Set (Sym2 V)) = ImgD D := by
        ext e; simp [ImgDFin]
      have hbi_eq : (⋃ D ∈ (FC : Set G'.ConnectedComponent), ImgD D) =
          ((FC.biUnion ImgDFin : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rw [Finset.coe_biUnion]; ext e; simp [hImgDFin_coe]
      rw [hbi_eq, Set.ncard_coe_finset, Finset.card_biUnion fun D₁ h₁ D₂ h₂ hne ↦
        Finset.disjoint_coe.mp (by rw [hImgDFin_coe, hImgDFin_coe]; exact hdisj_D h₁ h₂ hne)]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [← Set.ncard_coe_finset, hImgDFin_coe, hImgD_card]
    have hsum_rel : (∑ D ∈ FC, (G'.induce D.supp).edgeSet.ncard) +
        (FC.filter fun D ↦ (G'.induce D.supp).IsAcyclic).card = C.supp.ncard := by
      rw [hV_eq, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D _ ↦ ncard_edgeSet_induce_of_isAcyclic_or_isUnicyclic hG'
    have hcard_set : (FC.filter fun D ↦ (G'.induce D.supp).IsAcyclic).card =
        {D : G'.ConnectedComponent | f D = C ∧ (G'.induce D.supp).IsAcyclic}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext D; simp [FC]
    rw [hE_eq, ← hsum_rel, hcard_set]; omega
  rw [isPSwitch_iff]
  refine ⟨fun ⟨_, _, h⟩ C ↦ ?_, fun h ↦ ⟨hG, hτ, ?_⟩⟩
  · rw [isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le] at h
    convert (hcount C).mp (h C)
  · rw [isPseudoforest_iff_forall_connectedComponent_ncard_edgeSet_le]
    intro C
    convert (hcount C).mpr (by convert h C)

private lemma isPSwitch_of_two_acyclic [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) {x y : V}
    (hx : x = τ.a ∨ x = τ.c) (hy : y = τ.b ∨ y = τ.d)
    (hx_acyc : ((G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).induce
      ((G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk x).supp).IsAcyclic)
    (hy_acyc : ((G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).induce
      ((G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk y).supp).IsAcyclic)
    (hne : (G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk x ≠
      (G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk y) :
    IsPSwitch τ G := by
  classical
  rw [isPSwitch_iff_count hG hτ]
  intro C
  let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  let S : Set G'.ConnectedComponent :=
    {D : G'.ConnectedComponent |
      Quot.liftOn D (τ.apply G).connectedComponentMk
        (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
      (G'.induce D.supp).IsAcyclic}
  have hac : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
  have hbd : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
  have hx_iff : x ∈ C.supp ↔ τ.a ∈ C.supp := by
    rcases hx with rfl | rfl
    · exact Iff.rfl
    · simp only [ConnectedComponent.mem_supp_iff]
      exact ⟨fun h ↦ (ConnectedComponent.sound hac.reachable).trans h,
        fun h ↦ (ConnectedComponent.sound hac.symm.reachable).trans h⟩
  have hy_iff : y ∈ C.supp ↔ τ.b ∈ C.supp := by
    rcases hy with rfl | rfl
    · exact Iff.rfl
    · simp only [ConnectedComponent.mem_supp_iff]
      exact ⟨fun h ↦ (ConnectedComponent.sound hbd.reachable).trans h,
        fun h ↦ (ConnectedComponent.sound hbd.symm.reachable).trans h⟩
  by_cases ha : τ.a ∈ C.supp <;> by_cases hb : τ.b ∈ C.supp
  · have hsub : ({G'.connectedComponentMk x, G'.connectedComponentMk y} :
        Set G'.ConnectedComponent) ⊆ S :=
      Set.pair_subset_iff.mpr
        ⟨⟨(ConnectedComponent.mem_supp_iff C x).mp (hx_iff.mpr ha), hx_acyc⟩,
         ⟨(ConnectedComponent.mem_supp_iff C y).mp (hy_iff.mpr hb), hy_acyc⟩⟩
    have hpair := Set.ncard_le_ncard hsub (Set.toFinite S)
    rw [Set.ncard_pair hne] at hpair; simpa [ha, hb] using hpair
  · have hneS : S.Nonempty :=
      ⟨G'.connectedComponentMk x,
        ⟨(ConnectedComponent.mem_supp_iff C x).mp (hx_iff.mpr ha), hx_acyc⟩⟩
    have hs := (Set.ncard_pos (Set.toFinite S)).mpr hneS
    simpa [S, ha, hb] using Nat.succ_le_of_lt hs
  · have hneS : S.Nonempty :=
      ⟨G'.connectedComponentMk y,
        ⟨(ConnectedComponent.mem_supp_iff C y).mp (hy_iff.mpr hb), hy_acyc⟩⟩
    have hs := (Set.ncard_pos (Set.toFinite S)).mpr hneS
    simpa [S, ha, hb] using Nat.succ_le_of_lt hs
  · simp [ha, hb]

lemma isAcyclic_induce_deleteEdges_of_comp {G : SimpleGraph V} {S : Set (Sym2 V)}
    {x : V} (hF : (G.induce (G.connectedComponentMk x).supp).IsAcyclic) :
    ((G.deleteEdges S).induce ((G.deleteEdges S).connectedComponentMk x).supp).IsAcyclic := by
  intro v c hc
  let G' := G.deleteEdges S
  have hsub : (G'.connectedComponentMk x).supp ⊆ (G.connectedComponentMk x).supp := fun z hz ↦
    (ConnectedComponent.mem_supp_iff _ z).mpr
      (ConnectedComponent.sound ((ConnectedComponent.exact hz).mono (deleteEdges_le _)))
  let f : G'.induce (G'.connectedComponentMk x).supp →g
      G.induce (G.connectedComponentMk x).supp :=
    ⟨fun z ↦ ⟨z.1, hsub z.2⟩, fun {_ _} h ↦ (deleteEdges_le _ : G' ≤ G) h⟩
  exact hF (c.map f) (hc.map fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : (G.connectedComponentMk x).supp → V) h))

private lemma not_mem_cycleVerts_of_isAcyclic_comp {G : SimpleGraph V} {x : V}
    (hF : (G.induce (G.connectedComponentMk x).supp).IsAcyclic) : x ∉ cycleVerts G := by
  intro hx
  obtain ⟨w, c, hc, _⟩ := (mem_cycleVerts _ _).mp
    (mem_cycleVerts_induce_of_mem ConnectedComponent.connectedComponentMk_mem hx)
  exact hF c hc

lemma not_reachable_deleteEdges_of_mem_forestSubgraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {u v : V} (e' : Sym2 V) (huv : s(u, v) ∈ (forestSubgraph G).edgeSet) :
    (G.deleteEdges {s(u, v), e'}).connectedComponentMk u ≠
      (G.deleteEdges {s(u, v), e'}).connectedComponentMk v := by
  intro h
  have hbr := (pseudoforest_isBridge_iff_mem_forestSubgraph hG
    (edgeSet_mono (forestSubgraph_le G) huv)).mpr huv
  exact (isBridge_iff.mp hbr) ((ConnectedComponent.exact h).mono fun _ _ h' ↦
    deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h').1,
      fun h1 ↦ (deleteEdges_adj.mp h').2 ((Set.mem_singleton_iff.mp h1) ▸ Or.inl rfl)⟩)

lemma not_two_nonacyclic_in_same_comp {G H : SimpleGraph V}
    (hG : G.IsPseudoforest) (hHG : H ≤ G) {C : G.ConnectedComponent}
    {D₁ D₂ : H.ConnectedComponent} (hne : D₁ ≠ D₂)
    (h₁ : D₁.supp ⊆ C.supp) (h₂ : D₂.supp ⊆ C.supp)
    (hn₁ : ¬ (H.induce D₁.supp).IsAcyclic) (hn₂ : ¬ (H.induce D₂.supp).IsAcyclic) : False := by
  rw [not_isAcyclic_iff_exists_isCycle] at hn₁ hn₂
  obtain ⟨u₁, c₁, hc₁⟩ := hn₁
  obtain ⟨u₂, c₂, hc₂⟩ := hn₂
  let f₁ : H.induce D₁.supp →g G.induce C.supp := ⟨fun x ↦ ⟨x.1, h₁ x.2⟩, fun h ↦ hHG h⟩
  let f₂ : H.induce D₂.supp →g G.induce C.supp := ⟨fun x ↦ ⟨x.1, h₂ x.2⟩, fun h ↦ hHG h⟩
  let γ₁ := SimpleCycle.ofWalk (c₁.map f₁)
    (hc₁.map fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C.supp → V) h))
  let γ₂ := SimpleCycle.ofWalk (c₂.map f₂)
    (hc₂.map fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C.supp → V) h))
  have heq : γ₁.edges = γ₂.edges := congrArg SimpleCycle.edges ((hG C).elim γ₁ γ₂)
  obtain ⟨e, he⟩ : γ₁.edges.Nonempty :=
    Finset.card_pos.mp (by have := γ₁.three_le_length; rw [← SimpleCycle.length_def]; omega)
  have he' : e ∈ γ₂.edges := heq ▸ he
  simp only [γ₁, γ₂, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at he he'
  obtain ⟨e₁, _, rfl⟩ := he
  obtain ⟨e₂, _, heq'⟩ := he'
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq'
      rcases heq' with ⟨hx, _⟩ | ⟨_, hy⟩
      · have hval : x₂.1 = x₁.1 := congrArg (Subtype.val : C.supp → V) hx
        exact hne (((ConnectedComponent.mem_supp_iff D₁ x₁.1).mp x₁.2).symm.trans
          (hval ▸ (ConnectedComponent.mem_supp_iff D₂ x₂.1).mp x₂.2))
      · have hval : y₂.1 = x₁.1 := congrArg (Subtype.val : C.supp → V) hy
        exact hne (((ConnectedComponent.mem_supp_iff D₁ x₁.1).mp x₁.2).symm.trans
          (hval ▸ (ConnectedComponent.mem_supp_iff D₂ y₂.1).mp y₂.2))

private lemma subsingleton_simpleCycle_of_injective {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : H₁ →g H₂) (hf : Function.Injective f)
    (h₂ : Subsingleton (SimpleCycle H₂)) : Subsingleton (SimpleCycle H₁) := ⟨fun γ₁ γ₂ ↦ by
  obtain ⟨_, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨_, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
  have heq := congrArg SimpleCycle.edges
    (h₂.elim (SimpleCycle.ofWalk (c₁.map f) (hc₁.map hf))
      (SimpleCycle.ofWalk (c₂.map f) (hc₂.map hf)))
  have hmem : ∀ {u : W₁} {c : H₁.Walk u u} (hc : c.IsCycle) (e : Sym2 W₁),
      e ∈ (SimpleCycle.ofWalk c hc).edges ↔
        Sym2.map f e ∈ (SimpleCycle.ofWalk (c.map f) (hc.map hf)).edges := by
    intro u c hc e
    simp only [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
    exact ⟨fun h ↦ ⟨e, h, rfl⟩, fun ⟨e', he', heq'⟩ ↦ (Sym2.map.injective hf heq') ▸ he'⟩
  ext e; rw [hmem hc₁ e, hmem hc₂ e, heq]⟩

lemma isPSwitch_iff_induce_of_mem_component {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G) {C : G.ConnectedComponent}
    (ha : τ.a ∈ C.supp) (hb : τ.b ∈ C.supp) (hc : τ.c ∈ C.supp) (hd : τ.d ∈ C.supp) :
    IsPSwitch τ G ↔
      IsPSwitch ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩ (G.induce C.supp) := by
  classical
  let τC : TwoSwitch C.supp := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
  have hτC : τC.IsValid (G.induce C.supp) := hτ.induce ha hb hc hd
  have hind_eq : (τ.apply G).induce C.supp = τC.apply (G.induce C.supp) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have sym2_sub (x y : C.supp) : s(⟨u, hu⟩, ⟨v, hv⟩) = s(x, y) ↔ s(u, v) = s(x.1, y.1) := by
      simp only [Sym2.eq_iff, Subtype.ext_iff]
    rw [induce_adj, τ.adj_apply_of_isValid hτ, τC.adj_apply_of_isValid hτC, induce_adj]
    dsimp only [τC]; simp only [ne_eq, sym2_sub]
  rw [isPSwitch_iff, isPSwitch_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact ⟨hG.induce C.supp, hτC, hind_eq ▸ h.induce C.supp⟩
  · rintro ⟨_, _, h⟩; refine ⟨hG, hτ, ?_⟩; rw [isPseudoforest_iff]; intro D
    by_cases hsub : D.supp ⊆ C.supp
    · obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
      let E := (τC.apply (G.induce C.supp)).connectedComponentMk ⟨x₀, hsub hx₀⟩
      let fE : (τ.apply G).induce D.supp →g (τC.apply (G.induce C.supp)).induce E.supp :=
        { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, ConnectedComponent.sound (by
            obtain ⟨w⟩ := D.reachable_of_mem_supp hx₀ x.2
            have hw_supp : ∀ z ∈ w.support, z ∈ D.supp := fun z hz ↦
              (ConnectedComponent.mem_supp_iff D z).mpr
                ((ConnectedComponent.sound (w.takeUntil z hz).reachable.symm).trans
                  ((ConnectedComponent.mem_supp_iff D x₀).mp hx₀))
            let g : (τ.apply G).induce C.supp →g τC.apply (G.induce C.supp) :=
              ⟨id, fun hadj ↦
                (congrFun (congrFun (congrArg SimpleGraph.Adj hind_eq) _) _).mp hadj⟩
            exact ((w.induce C.supp fun z hz ↦ hsub (hw_supp z hz)).map g).reachable.symm)⟩
          map_rel' := fun {a b} hadj ↦ by
            have hadjC : ((τ.apply G).induce C.supp).Adj ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := hadj
            exact (congrFun (congrFun (congrArg SimpleGraph.Adj hind_eq) _) _).mp hadjC }
      exact subsingleton_simpleCycle_of_injective fE
        (fun _ _ hh ↦ Subtype.ext (congrArg (fun z : E.supp ↦ z.1.1) hh)) (h E)
    · rw [Set.not_subset] at hsub; obtain ⟨x₀, hx₀D, hx₀C⟩ := hsub
      have hnot_C : ∀ {u v : V}, (τ.apply G).Adj u v → (u ∈ C.supp ↔ v ∈ C.supp) := fun {u v} h ↦ by
        rw [τ.adj_apply_of_isValid hτ] at h
        rcases h with ⟨huv, _, _⟩ | h1 | h2
        · simp only [ConnectedComponent.mem_supp_iff]
          exact ⟨fun hu ↦ (ConnectedComponent.sound huv.symm.reachable).trans hu,
            fun hv ↦ (ConnectedComponent.sound huv.reachable).trans hv⟩
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hc]
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hb, hd]
      have hnot_walk : ∀ {u v : V}, (τ.apply G).Walk u v → (u ∈ C.supp ↔ v ∈ C.supp) :=
        fun w ↦ by induction w with
          | nil => exact Iff.rfl
          | cons hadj _ ih => exact (hnot_C hadj).trans ih
      have hdisj_D : ∀ z ∈ D.supp, z ∉ C.supp := fun z hzD hzC ↦
        hx₀C ((hnot_walk (D.reachable_of_mem_supp hx₀D hzD).some).mpr hzC)
      have hG_step : ∀ {u v : V}, u ∉ C.supp → ((τ.apply G).Adj u v ↔ G.Adj u v) :=
        fun {u v} hu ↦ by
          rw [τ.adj_apply_of_isValid hτ]
          have hne : ∀ {p q : V}, p ∈ C.supp → q ∈ C.supp → s(u, v) ≠ s(p, q) :=
            fun {p q} hp hq h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hu hp
              · exact hu hq
          have hne_ab : s(u, v) ≠ s(τ.a, τ.b) := hne ha hb
          have hne_cd : s(u, v) ≠ s(τ.c, τ.d) := hne hc hd
          have hne_ac : s(u, v) ≠ s(τ.a, τ.c) := hne ha hc
          have hne_bd : s(u, v) ≠ s(τ.b, τ.d) := hne hb hd
          simp [hne_ab, hne_cd, hne_ac, hne_bd]
      have hsub_G : D.supp ⊆ (G.connectedComponentMk x₀).supp := fun z hz ↦ by
        obtain ⟨w⟩ := D.reachable_of_mem_supp hx₀D hz
        have hwG : G.Walk x₀ z := w.transfer G fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
            have huD : u ∈ D.supp :=
              (ConnectedComponent.mem_supp_iff D u).mpr
                ((ConnectedComponent.sound (w.takeUntil u
                  (w.fst_mem_support_of_mem_edges he)).reachable.symm).trans
                  ((ConnectedComponent.mem_supp_iff D x₀).mp hx₀D))
            exact (hG_step (hdisj_D u huD)).mp (w.adj_of_mem_edges he)
        exact (ConnectedComponent.mem_supp_iff _ z).mpr
          (ConnectedComponent.sound hwG.reachable.symm)
      let fG : (τ.apply G).induce D.supp →g G.induce (G.connectedComponentMk x₀).supp :=
        ⟨fun x ↦ ⟨x.1, hsub_G x.2⟩, fun {x y} hadj ↦ (hG_step (hdisj_D x.1 x.2)).mp hadj⟩
      exact subsingleton_simpleCycle_of_injective fG
        (fun _ _ hh ↦ Subtype.ext (congrArg (Subtype.val : (G.connectedComponentMk x₀).supp → V)
          hh))
        (hG (G.connectedComponentMk x₀))

/-- **Lemma `\label{lem2switchpswitch}` (1)** (Section 5, L619): every valid 2-switch on a finite
forest is a p-switch. -/
theorem lem2switchpswitch_part1 [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    {τ : TwoSwitch V} (hτ : τ.IsValid F) : IsPSwitch τ F :=
  isPSwitch_of_two_acyclic hF.isPseudoforest hτ (Or.inl rfl) (Or.inl rfl)
    ((hF.anti (deleteEdges_le _)).induce _) ((hF.anti (deleteEdges_le _)).induce _)
    (not_reachable_deleteEdges_of_mem_forestSubgraph hF.isPseudoforest _
      ((forestSubgraph_adj F _ _).mpr ⟨((τ.isValid_iff F).mp hτ).2.2.2.2.2.2.1,
        fun ⟨hx, _⟩ ↦ not_mem_cycleVerts_of_isAcyclic_comp (hF.induce _) hx⟩))

/-- **Lemma `\label{lem2switchpswitch}` (2)** (Section 5, L620–621): if `G` is a finite
pseudoforest, `s(τ.a, τ.b)` lies in an acyclic component of `G`, and `s(τ.c, τ.d)` lies in
`forestSubgraph G`, then `τ` is a p-switch on `G`. -/
theorem lem2switchpswitch_part2 [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hF : (G.induce (G.connectedComponentMk τ.a).supp).IsAcyclic)
    (_hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) : IsPSwitch τ G := by
  have hab : G.Adj τ.a τ.b := ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1
  have hb_acyc : (G.induce (G.connectedComponentMk τ.b).supp).IsAcyclic := by
    rw [ConnectedComponent.sound hab.symm.reachable]; exact hF
  exact isPSwitch_of_two_acyclic hG hτ (Or.inl rfl) (Or.inl rfl)
    (isAcyclic_induce_deleteEdges_of_comp hF) (isAcyclic_induce_deleteEdges_of_comp hb_acyc)
    (not_reachable_deleteEdges_of_mem_forestSubgraph hG _
      ((forestSubgraph_adj G _ _).mpr
        ⟨hab, fun ⟨hx, _⟩ ↦ not_mem_cycleVerts_of_isAcyclic_comp hF hx⟩))

/-- **Lemma `\label{2switch.in.C_U=pswitch.in.U}`** (Section 5, L631–638): every valid 2-switch
between two edges of `Cyc(U)` in a unicyclic graph `U` is a p-switch on `U`. -/
theorem twoSwitch_in_C_U_eq_pswitch [Fintype V] {U : SimpleGraph V} [DecidableRel U.Adj]
    (hU : U.IsUnicyclic) {τ : TwoSwitch V} (hτ : τ.IsValid U)
    (hab : s(τ.a, τ.b) ∈ (cyclesSpanning U).edgeSet)
    (_hcd : s(τ.c, τ.d) ∈ (cyclesSpanning U).edgeSet) : IsPSwitch τ U := by
  let U₁ := U.deleteEdges {s(τ.a, τ.b)}
  have hT₁ : U₁.IsTree := unicyclic_deleteEdge_isTree_of_mem_cyclesSpanning hU hab
  have hG'_eq : U.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} = U₁.deleteEdges {s(τ.c, τ.d)} := by
    rw [deleteEdges_deleteEdges, Set.singleton_union]
  have hG'_acyc : (U.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).IsAcyclic :=
    hG'_eq ▸ hT₁.isAcyclic.anti (deleteEdges_le _)
  have hne_edges : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rcases (τ.isValid_iff U).mp hτ with ⟨_, hac, had, _, _, _, _, _, _, _⟩
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac h1.symm; exact had h2.symm]
  have hcd_U₁ : U₁.Adj τ.c τ.d :=
    deleteEdges_adj.mpr ⟨((τ.isValid_iff U).mp hτ).2.2.2.2.2.2.2.1, hne_edges⟩
  have hnot_cd : (U.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk τ.c ≠
      (U.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).connectedComponentMk τ.d := fun h ↦
    (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₁.isAcyclic hcd_U₁))
      (hG'_eq ▸ ConnectedComponent.exact h)
  exact isPSwitch_of_two_acyclic hU.isPseudoforest hτ (Or.inr rfl) (Or.inr rfl)
    (hG'_acyc.induce _) (hG'_acyc.induce _) hnot_cd

/-- **Lemma `\label{lema2switchpswitch}`** (Section 5, L642–658): if `G` is a finite pseudoforest
and `τ` is valid on `G` with either one edge in `For(G)` and one in `Cyc(G)`, or both edges in
`Cyc(G)`, then `τ` is a p-switch on `G`. -/
theorem lema2switchpswitch [Finite V] {G : SimpleGraph V} (hG : G.IsPseudoforest)
    {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hcond : (s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet ∧ s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet)
      ∨ (s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet ∧ s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet)) :
    IsPSwitch τ G := by
  classical
  let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  have hG'_le : G' ≤ G := deleteEdges_le _
  have hdel_acyc : ∀ {u v z : V}, s(u, v) ∈ (cyclesSpanning G).edgeSet →
      s(u, v) ∈ ({s(τ.a, τ.b), s(τ.c, τ.d)} : Set (Sym2 V)) →
      G.connectedComponentMk z = G.connectedComponentMk u →
      (G'.induce (G'.connectedComponentMk z).supp).IsAcyclic := by
    intro u v z huv hmem hz_eq
    obtain ⟨_, hT⟩ :=
      pseudoforest_comp_isUnicyclic_and_deleteEdge_isTree_of_mem_cyclesSpanning hG huv
    have hsub : (G'.connectedComponentMk z).supp ⊆ (G.connectedComponentMk u).supp := fun w hw ↦
      (ConnectedComponent.mem_supp_iff _ w).mpr
        ((ConnectedComponent.sound ((ConnectedComponent.exact hw).mono hG'_le)).trans hz_eq)
    let f : G'.induce (G'.connectedComponentMk z).supp →g
        (G.deleteEdges {s(u, v)}).induce (G.connectedComponentMk u).supp :=
      ⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun hadj ↦ deleteEdges_adj.mpr
        ⟨(deleteEdges_adj.mp hadj).1,
          fun h ↦ (deleteEdges_adj.mp hadj).2 ((Set.mem_singleton_iff.mp h) ▸ hmem)⟩⟩
    exact fun _ c hc ↦ hT.isAcyclic (c.map f)
      (hc.map fun _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : (G.connectedComponentMk u).supp → V) h))
  have hcd_del : s(τ.c, τ.d) ∈ (cyclesSpanning G).edgeSet →
      (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic ∧
        (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic := fun hcd ↦
    ⟨hdel_acyc hcd (Or.inr rfl) rfl, hdel_acyc hcd (Or.inr rfl)
      (ConnectedComponent.sound (cyclesSpanning_le G hcd).symm.reachable)⟩
  rcases hcond with ⟨hab_for, hcd_cyc⟩ | ⟨hab_cyc, hcd_cyc⟩
  · obtain ⟨hc_acyc, hd_acyc⟩ := hcd_del hcd_cyc
    have hne_ab : G'.connectedComponentMk τ.a ≠ G'.connectedComponentMk τ.b :=
      not_reachable_deleteEdges_of_mem_forestSubgraph hG _ hab_for
    by_cases hsame : G.connectedComponentMk τ.a = G.connectedComponentMk τ.c
    · have ha_acyc := hdel_acyc hcd_cyc (Or.inr rfl) hsame
      have hb_acyc := hdel_acyc hcd_cyc (Or.inr rfl)
        ((ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1.symm.reachable).trans
          hsame)
      exact isPSwitch_of_two_acyclic hG hτ (Or.inl rfl) (Or.inl rfl) ha_acyc hb_acyc hne_ab
    · have ha_sub : (G'.connectedComponentMk τ.a).supp ⊆ (G.connectedComponentMk τ.a).supp :=
        fun w hw ↦ (ConnectedComponent.mem_supp_iff _ w).mpr
          (ConnectedComponent.sound ((ConnectedComponent.exact hw).mono hG'_le))
      have hb_sub : (G'.connectedComponentMk τ.b).supp ⊆ (G.connectedComponentMk τ.a).supp :=
        fun w hw ↦ (ConnectedComponent.mem_supp_iff _ w).mpr (ConnectedComponent.sound
          (((ConnectedComponent.exact hw).mono hG'_le).trans
            ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1.symm.reachable))
      have hnot_G' : ∀ {x y : V}, G.connectedComponentMk x ≠ G.connectedComponentMk y →
          G'.connectedComponentMk x ≠ G'.connectedComponentMk y :=
        fun hne h ↦ hne (ConnectedComponent.sound ((ConnectedComponent.exact h).mono hG'_le))
      by_cases ha_acyc : (G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic
      · exact isPSwitch_of_two_acyclic hG hτ (Or.inl rfl) (Or.inr rfl) ha_acyc hd_acyc
          (hnot_G' (by
            have hcd_eq : G.connectedComponentMk τ.d = G.connectedComponentMk τ.c :=
              ConnectedComponent.sound (cyclesSpanning_le G hcd_cyc).symm.reachable
            rw [hcd_eq]; exact hsame))
      · have hb_acyc : (G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic := by
          by_contra hb_not
          exact not_two_nonacyclic_in_same_comp hG hG'_le hne_ab ha_sub hb_sub ha_acyc hb_not
        exact isPSwitch_of_two_acyclic hG hτ (Or.inr rfl) (Or.inl rfl) hc_acyc hb_acyc
          (hnot_G' (by
            have hab_eq : G.connectedComponentMk τ.b = G.connectedComponentMk τ.a :=
              ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1.symm.reachable
            rw [hab_eq]; exact Ne.symm hsame))
  · by_cases hsame : G.connectedComponentMk τ.a = G.connectedComponentMk τ.c
    · let CU := G.connectedComponentMk τ.a
      have haC : τ.a ∈ CU.supp := ConnectedComponent.connectedComponentMk_mem
      have hbC : τ.b ∈ CU.supp := (ConnectedComponent.mem_supp_iff CU τ.b).mpr
        (ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1.symm.reachable)
      have hcC : τ.c ∈ CU.supp := (ConnectedComponent.mem_supp_iff CU τ.c).mpr hsame.symm
      have hdC : τ.d ∈ CU.supp := (ConnectedComponent.mem_supp_iff CU τ.d).mpr
        ((ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.2.1.symm.reachable).trans
          hsame.symm)
      obtain ⟨hU, _⟩ :=
        pseudoforest_comp_isUnicyclic_and_deleteEdge_isTree_of_mem_cyclesSpanning hG hab_cyc
      rw [isPSwitch_iff_induce_of_mem_component hG hτ haC hbC hcC hdC]
      let τU : TwoSwitch CU.supp := ⟨⟨τ.a, haC⟩, ⟨τ.b, hbC⟩, ⟨τ.c, hcC⟩, ⟨τ.d, hdC⟩⟩
      have hτU : τU.IsValid (G.induce CU.supp) := hτ.induce haC hbC hcC hdC
      have hab_sub : s(τU.a, τU.b) ∈ (cyclesSpanning (G.induce CU.supp)).edgeSet := by
        rcases (cyclesSpanning_adj G τ.a τ.b).mp hab_cyc with ⟨e1, ha_c, hb_c⟩
        exact (cyclesSpanning_adj _ _ _).mpr
          ⟨e1, mem_cycleVerts_induce_of_mem haC ha_c, mem_cycleVerts_induce_of_mem hbC hb_c⟩
      have hcd_sub : s(τU.c, τU.d) ∈ (cyclesSpanning (G.induce CU.supp)).edgeSet := by
        rcases (cyclesSpanning_adj G τ.c τ.d).mp hcd_cyc with ⟨e2, hc_c, hd_c⟩
        exact (cyclesSpanning_adj _ _ _).mpr
          ⟨e2, mem_cycleVerts_induce_of_mem hcC hc_c, mem_cycleVerts_induce_of_mem hdC hd_c⟩
      let _ : Fintype CU.supp := Fintype.ofFinite CU.supp
      exact twoSwitch_in_C_U_eq_pswitch hU hτU hab_sub hcd_sub
    · have ha_acyc := hdel_acyc hab_cyc (Or.inl rfl) rfl
      obtain ⟨_, hd_acyc⟩ := hcd_del hcd_cyc
      have hne_ad : G'.connectedComponentMk τ.a ≠ G'.connectedComponentMk τ.d := fun h ↦ hsame (by
        have hd_eq : G.connectedComponentMk τ.d = G.connectedComponentMk τ.c :=
          ConnectedComponent.sound (cyclesSpanning_le G hcd_cyc).symm.reachable
        exact (ConnectedComponent.sound ((ConnectedComponent.exact h).mono hG'_le)).trans hd_eq)
      exact isPSwitch_of_two_acyclic hG hτ (Or.inl rfl) (Or.inr rfl) ha_acyc hd_acyc hne_ad

/-- Complete characterization of p-switches on a finite pseudoforest `G` when both removed edges
belong to `For(G)`: letting `G' = G - ab - cd`, `τ` is a p-switch iff neither `ac` nor `bd`
joins two unicyclic (non-acyclic) components of `G'`. -/
theorem isPSwitch_iff_forall_mem_forestSubgraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hab : s(τ.a, τ.b) ∈ (forestSubgraph G).edgeSet)
    (hcd : s(τ.c, τ.d) ∈ (forestSubgraph G).edgeSet) :
    let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
    IsPSwitch τ G ↔
      ((G'.induce (G'.connectedComponentMk τ.a).supp).IsAcyclic ∨
        (G'.induce (G'.connectedComponentMk τ.c).supp).IsAcyclic) ∧
      ((G'.induce (G'.connectedComponentMk τ.b).supp).IsAcyclic ∨
        (G'.induce (G'.connectedComponentMk τ.d).supp).IsAcyclic) := by
  classical
  intro G'
  let comp : V → G'.ConnectedComponent := G'.connectedComponentMk
  let acyc (x : V) : Prop := (G'.induce (comp x).supp).IsAcyclic
  have hG'_le : G' ≤ G := deleteEdges_le _
  have hne_ab : comp τ.a ≠ comp τ.b := not_reachable_deleteEdges_of_mem_forestSubgraph hG _ hab
  have hne_cd : comp τ.c ≠ comp τ.d := by
    have h := not_reachable_deleteEdges_of_mem_forestSubgraph hG (s(τ.a, τ.b)) hcd
    dsimp only [comp, G']
    rwa [Set.pair_comm]
  have hbr_ab : G.IsBridge s(τ.a, τ.b) :=
    (pseudoforest_isBridge_iff_mem_forestSubgraph hG
      (edgeSet_mono (forestSubgraph_le G) hab)).mpr hab
  have hne_edges : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rcases (τ.isValid_iff G).mp hτ with ⟨_, hac, had, _, _, _, _, _, _, _⟩
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac h1.symm; exact had h2.symm]
  have hle_ab : G' ≤ G.deleteEdges {s(τ.a, τ.b)} := fun _ _ h ↦
    deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1, fun h1 ↦ (deleteEdges_adj.mp h).2 (Or.inl h1)⟩
  have hcd_del : (G.deleteEdges {s(τ.a, τ.b)}).Adj τ.c τ.d :=
    deleteEdges_adj.mpr ⟨((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.2.1, hne_edges⟩
  have hnot_ac_bd : ¬ (comp τ.a = comp τ.c ∧ comp τ.b = comp τ.d) := fun ⟨hac, hbd⟩ ↦
    (isBridge_iff.mp hbr_ab)
      (((ConnectedComponent.exact hac).mono hle_ab).trans
        (hcd_del.reachable.trans ((ConnectedComponent.exact hbd).symm.mono hle_ab)))
  have hnot_ad_bc : ¬ (comp τ.a = comp τ.d ∧ comp τ.b = comp τ.c) := fun ⟨had, hbc⟩ ↦
    (isBridge_iff.mp hbr_ab)
      (((ConnectedComponent.exact had).mono hle_ab).trans
        (hcd_del.symm.reachable.trans ((ConnectedComponent.exact hbc).symm.mono hle_ab)))
  rw [isPSwitch_iff_count hG hτ]
  by_cases hcross : comp τ.a = comp τ.d ∨ comp τ.b = comp τ.c
  · have hsame_G : G.connectedComponentMk τ.a = G.connectedComponentMk τ.c := by
      have hab_G : G.Adj τ.a τ.b := ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1
      have hcd_G : G.Adj τ.c τ.d := ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.2.1
      rcases hcross with had | hbc
      · exact ConnectedComponent.sound
          (((ConnectedComponent.exact had).mono hG'_le).trans hcd_G.symm.reachable)
      · exact ConnectedComponent.sound
          (hab_G.reachable.trans ((ConnectedComponent.exact hbc).mono hG'_le))
    let K := G.connectedComponentMk τ.a
    have hsub_K (x : V) (hx : G.connectedComponentMk x = K) : (comp x).supp ⊆ K.supp :=
      fun z hz ↦ (ConnectedComponent.mem_supp_iff K z).mpr
        ((ConnectedComponent.sound ((ConnectedComponent.exact hz).mono hG'_le)).trans hx)
    have haK : G.connectedComponentMk τ.a = K := rfl
    have hbK : G.connectedComponentMk τ.b = K :=
      ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1.symm.reachable
    have hcK : G.connectedComponentMk τ.c = K := hsame_G.symm
    have hdK : G.connectedComponentMk τ.d = K :=
      (ConnectedComponent.sound ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.2.1.symm.reachable).trans
        hsame_G.symm
    have hpair_at_most_one : ∀ {x y : V}, G.connectedComponentMk x = K →
        G.connectedComponentMk y = K → comp x ≠ comp y → acyc x ∨ acyc y := by
      intro x y hx hy hne
      by_contra hnot; push Not at hnot
      exact not_two_nonacyclic_in_same_comp hG hG'_le hne (hsub_K x hx) (hsub_K y hy) hnot.1 hnot.2
    have hrhs : (acyc τ.a ∨ acyc τ.c) ∧ (acyc τ.b ∨ acyc τ.d) := by
      rcases hcross with had | hbc
      · have h_ac : comp τ.a ≠ comp τ.c := fun h ↦ hne_cd (h.symm.trans had)
        have h_bc : comp τ.b ≠ comp τ.c := fun h ↦ hnot_ad_bc ⟨had, h⟩
        have h1 := hpair_at_most_one haK hbK hne_ab
        have h2 := hpair_at_most_one haK hcK h_ac
        have h3 := hpair_at_most_one hbK hcK h_bc
        have had_acyc : acyc τ.a ↔ acyc τ.d := by dsimp only [acyc]; rw [had]
        tauto
      · have h_ad : comp τ.a ≠ comp τ.d := fun h ↦ hnot_ad_bc ⟨h, hbc⟩
        have h_bd : comp τ.b ≠ comp τ.d := fun h ↦ hne_cd (hbc.symm.trans h)
        have h1 := hpair_at_most_one haK hbK hne_ab
        have h2 := hpair_at_most_one haK hdK h_ad
        have h3 := hpair_at_most_one hbK hdK h_bd
        have hbc_acyc : acyc τ.b ↔ acyc τ.c := by dsimp only [acyc]; rw [hbc]
        tauto
    have hlhs : ∀ C : (τ.apply G).ConnectedComponent,
        (if τ.a ∈ C.supp then 1 else 0) + (if τ.b ∈ C.supp then 1 else 0) ≤
          {D : G'.ConnectedComponent |
            Quot.liftOn D (τ.apply G).connectedComponentMk
              (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
            (G'.induce D.supp).IsAcyclic}.ncard := by
      intro C
      have h_ab_same : (τ.apply G).connectedComponentMk τ.a =
          (τ.apply G).connectedComponentMk τ.b := by
        have hac' : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
        have hbd' : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
        rcases hcross with had | hbc
        · exact ConnectedComponent.sound
            (((ConnectedComponent.exact had).mono (deleteEdges_le_apply hτ)).trans
              hbd'.symm.reachable)
        · exact ConnectedComponent.sound
            (hac'.reachable.trans ((ConnectedComponent.exact hbc).symm.mono
              (deleteEdges_le_apply hτ)))
      by_cases haC : τ.a ∈ C.supp
      · have hbC : τ.b ∈ C.supp := (ConnectedComponent.mem_supp_iff C τ.b).mpr
          (h_ab_same.symm.trans ((ConnectedComponent.mem_supp_iff C τ.a).mp haC))
        have h2 : ∃ x y : V, (x = τ.a ∨ x = τ.c) ∧ (y = τ.b ∨ y = τ.d) ∧
            comp x ≠ comp y ∧ acyc x ∧ acyc y := by
          rcases hrhs with ⟨hxa | hxc, hyb | hyd⟩
          · exact ⟨τ.a, τ.b, Or.inl rfl, Or.inl rfl, hne_ab, hxa, hyb⟩
          · by_cases had' : comp τ.a = comp τ.d
            · rcases hpair_at_most_one hbK hcK (fun h ↦ hnot_ad_bc ⟨had', h⟩) with hb' | hc'
              · exact ⟨τ.a, τ.b, Or.inl rfl, Or.inl rfl, hne_ab, hxa, hb'⟩
              · exact ⟨τ.c, τ.d, Or.inr rfl, Or.inr rfl, hne_cd, hc', hyd⟩
            · exact ⟨τ.a, τ.d, Or.inl rfl, Or.inr rfl, had', hxa, hyd⟩
          · by_cases hbc' : comp τ.c = comp τ.b
            · rcases hpair_at_most_one haK hdK (fun h ↦ hnot_ad_bc ⟨h, hbc'.symm⟩) with ha' | hd'
              · exact ⟨τ.a, τ.b, Or.inl rfl, Or.inl rfl, hne_ab, ha', hyb⟩
              · exact ⟨τ.c, τ.d, Or.inr rfl, Or.inr rfl, hne_cd, hxc, hd'⟩
            · exact ⟨τ.c, τ.b, Or.inr rfl, Or.inl rfl, hbc', hxc, hyb⟩
          · exact ⟨τ.c, τ.d, Or.inr rfl, Or.inr rfl, hne_cd, hxc, hyd⟩
        rcases h2 with ⟨x, y, hx_col, hy_col, hxy_ne, hx_a, hy_a⟩
        have hac' : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
        have hbd' : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
        have hxC : x ∈ C.supp := hx_col.elim (fun h ↦ h ▸ haC) fun h ↦ h ▸
          ((ConnectedComponent.mem_supp_iff C τ.c).mpr
            ((ConnectedComponent.sound hac'.symm.reachable).trans
              ((ConnectedComponent.mem_supp_iff C τ.a).mp haC)))
        have hyC : y ∈ C.supp := hy_col.elim (fun h ↦ h ▸ hbC) fun h ↦ h ▸
          ((ConnectedComponent.mem_supp_iff C τ.d).mpr
            ((ConnectedComponent.sound hbd'.symm.reachable).trans
              ((ConnectedComponent.mem_supp_iff C τ.b).mp hbC)))
        let S : Set G'.ConnectedComponent :=
          {D : G'.ConnectedComponent |
            Quot.liftOn D (τ.apply G).connectedComponentMk
              (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
            (G'.induce D.supp).IsAcyclic}
        have hsub : ({comp x, comp y} : Set G'.ConnectedComponent) ⊆ S :=
          Set.pair_subset_iff.mpr
            ⟨⟨(ConnectedComponent.mem_supp_iff C x).mp hxC, hx_a⟩,
             ⟨(ConnectedComponent.mem_supp_iff C y).mp hyC, hy_a⟩⟩
        have hpair := Set.ncard_le_ncard hsub (Set.toFinite S)
        rw [Set.ncard_pair hxy_ne] at hpair; simpa [haC, hbC] using hpair
      · have hbC : τ.b ∉ C.supp := fun hb ↦ haC ((ConnectedComponent.mem_supp_iff C τ.a).mpr
          (h_ab_same.trans ((ConnectedComponent.mem_supp_iff C τ.b).mp hb)))
        simp [haC, hbC]
    exact ⟨fun _ ↦ hrhs, fun _ ↦ hlhs⟩
  · push Not at hcross
    obtain ⟨hnad, hnbc⟩ := hcross
    let Sac : Set V := {x : V | comp x = comp τ.a ∨ comp x = comp τ.c}
    have hSac_step : ∀ {u v : V}, (τ.apply G).Adj u v → (u ∈ Sac ↔ v ∈ Sac) := by
      intro u v huv
      rw [τ.adj_apply_of_isValid hτ] at huv
      rcases huv with ⟨hGuv, h1, h2⟩ | h | h
      · have hG'uv : G'.Adj u v := deleteEdges_adj.mpr ⟨hGuv, fun hm ↦ hm.elim h1 h2⟩
        have hceq : comp u = comp v := ConnectedComponent.sound hG'uv.reachable
        simp only [Sac, Set.mem_ofPred_eq, hceq]
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sac]
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Sac, hne_ab.symm, hnbc, hnad.symm, hne_cd.symm]
    have hSac_walk : ∀ {u v : V}, (τ.apply G).Walk u v → (u ∈ Sac ↔ v ∈ Sac) := fun w ↦ by
      induction w with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hSac_step h).trans ih
    have hSac_reach : ∀ x : V, (τ.apply G).Reachable τ.a x → x ∈ Sac := fun x ⟨w⟩ ↦
      (hSac_walk w).mp (Or.inl rfl)
    let Ca := (τ.apply G).connectedComponentMk τ.a
    let Cb := (τ.apply G).connectedComponentMk τ.b
    have hCa_ne_Cb : Ca ≠ Cb := fun h ↦ by
      have hb_in := hSac_reach τ.b (ConnectedComponent.exact h)
      rcases hb_in with hba | hbc
      · exact hne_ab hba.symm
      · exact hnbc hbc
    have ha_nCb : τ.a ∉ Cb.supp := fun h ↦ hCa_ne_Cb
      ((ConnectedComponent.mem_supp_iff Cb τ.a).mp h)
    have hb_nCa : τ.b ∉ Ca.supp := fun h ↦ hCa_ne_Cb.symm
      ((ConnectedComponent.mem_supp_iff Ca τ.b).mp h)
    have hCa_fiber : ∀ D : G'.ConnectedComponent,
        Quot.liftOn D (τ.apply G).connectedComponentMk
          (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = Ca →
        D = comp τ.a ∨ D = comp τ.c := fun D hDC ↦ by
      obtain ⟨x, hx⟩ := D.nonempty_supp
      have hx_eq : G'.connectedComponentMk x = D := (ConnectedComponent.mem_supp_iff D x).mp hx
      have hreach : (τ.apply G).Reachable τ.a x :=
        ConnectedComponent.exact (by
          have : Quot.liftOn D (τ.apply G).connectedComponentMk
              (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) =
              (τ.apply G).connectedComponentMk x := by rw [← hx_eq]; rfl
          exact (hDC.symm.trans this))
      have hx_mem := hSac_reach x hreach
      change comp x = comp τ.a ∨ comp x = comp τ.c at hx_mem
      rwa [show comp x = D from hx_eq] at hx_mem
    let Sbd : Set V := {x : V | comp x = comp τ.b ∨ comp x = comp τ.d}
    have hSbd_step : ∀ {u v : V}, (τ.apply G).Adj u v → (u ∈ Sbd ↔ v ∈ Sbd) := by
      intro u v huv
      rw [τ.adj_apply_of_isValid hτ] at huv
      rcases huv with ⟨hGuv, h1, h2⟩ | h | h
      · have hG'uv : G'.Adj u v := deleteEdges_adj.mpr ⟨hGuv, fun hm ↦ hm.elim h1 h2⟩
        have hceq : comp u = comp v := ConnectedComponent.sound hG'uv.reachable
        simp only [Sbd, Set.mem_ofPred_eq, hceq]
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Sbd, hne_ab, hnad, hnbc.symm, hne_cd]
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sbd]
    have hSbd_reach : ∀ x : V, (τ.apply G).Reachable τ.b x → x ∈ Sbd := fun x ⟨w⟩ ↦ by
      have : ∀ {u v : V} (q : (τ.apply G).Walk u v), u ∈ Sbd ↔ v ∈ Sbd := fun q ↦ by
        induction q with
        | nil => exact Iff.rfl
        | cons h _ ih => exact (hSbd_step h).trans ih
      exact (this w).mp (Or.inl rfl)
    have hCb_fiber : ∀ D : G'.ConnectedComponent,
        Quot.liftOn D (τ.apply G).connectedComponentMk
          (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = Cb →
        D = comp τ.b ∨ D = comp τ.d := fun D hDC ↦ by
      obtain ⟨x, hx⟩ := D.nonempty_supp
      have hx_eq : G'.connectedComponentMk x = D := (ConnectedComponent.mem_supp_iff D x).mp hx
      have hreach : (τ.apply G).Reachable τ.b x :=
        ConnectedComponent.exact (by
          have : Quot.liftOn D (τ.apply G).connectedComponentMk
              (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) =
              (τ.apply G).connectedComponentMk x := by rw [← hx_eq]; rfl
          exact (hDC.symm.trans this))
      have hx_mem := hSbd_reach x hreach
      change comp x = comp τ.b ∨ comp x = comp τ.d at hx_mem
      rwa [show comp x = D from hx_eq] at hx_mem
    constructor
    · intro h
      have haCa : τ.a ∈ Ca.supp := ConnectedComponent.connectedComponentMk_mem
      have ha_pos := h Ca
      simp only [haCa, ↓reduceIte, hb_nCa, add_zero] at ha_pos
      obtain ⟨D₁, hD₁f, hD₁a⟩ := (Set.ncard_pos (Set.toFinite _)).mp ha_pos
      have hbCb : τ.b ∈ Cb.supp := ConnectedComponent.connectedComponentMk_mem
      have hb_pos := h Cb
      simp only [ha_nCb, ↓reduceIte, hbCb, zero_add] at hb_pos
      obtain ⟨D₂, hD₂f, hD₂a⟩ := (Set.ncard_pos (Set.toFinite _)).mp hb_pos
      refine ⟨?_, ?_⟩
      · rcases hCa_fiber D₁ hD₁f with rfl | rfl <;> [exact Or.inl hD₁a; exact Or.inr hD₁a]
      · rcases hCb_fiber D₂ hD₂f with rfl | rfl <;> [exact Or.inl hD₂a; exact Or.inr hD₂a]
    · rintro ⟨ha_or_c, hb_or_d⟩ C
      have hac' : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
      have hbd' : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
      by_cases haC : τ.a ∈ C.supp
      · have hC_eq : C = Ca := ((ConnectedComponent.mem_supp_iff C τ.a).mp haC).symm
        have hbC : τ.b ∉ C.supp := hC_eq ▸ hb_nCa
        have hcC : τ.c ∈ C.supp := (ConnectedComponent.mem_supp_iff C τ.c).mpr
          ((ConnectedComponent.sound hac'.symm.reachable).trans
            ((ConnectedComponent.mem_supp_iff C τ.a).mp haC))
        have hne0 : {D : G'.ConnectedComponent |
            Quot.liftOn D (τ.apply G).connectedComponentMk
              (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
            (G'.induce D.supp).IsAcyclic}.Nonempty := by
          rcases ha_or_c with ha' | hc'
          · exact ⟨comp τ.a, (ConnectedComponent.mem_supp_iff C τ.a).mp haC, ha'⟩
          · exact ⟨comp τ.c, (ConnectedComponent.mem_supp_iff C τ.c).mp hcC, hc'⟩
        have hs := (Set.ncard_pos (Set.toFinite _)).mpr hne0
        simpa [haC, hbC] using Nat.succ_le_of_lt hs
      · by_cases hbC : τ.b ∈ C.supp
        · have hC_eq : C = Cb := ((ConnectedComponent.mem_supp_iff C τ.b).mp hbC).symm
          have hdC : τ.d ∈ C.supp := (ConnectedComponent.mem_supp_iff C τ.d).mpr
            ((ConnectedComponent.sound hbd'.symm.reachable).trans
              ((ConnectedComponent.mem_supp_iff C τ.b).mp hbC))
          have hne0 : {D : G'.ConnectedComponent |
              Quot.liftOn D (τ.apply G).connectedComponentMk
                (fun _ _ h ↦ ConnectedComponent.sound (h.mono (deleteEdges_le_apply hτ))) = C ∧
              (G'.induce D.supp).IsAcyclic}.Nonempty := by
            rcases hb_or_d with hb' | hd'
            · exact ⟨comp τ.b, (ConnectedComponent.mem_supp_iff C τ.b).mp hbC, hb'⟩
            · exact ⟨comp τ.d, (ConnectedComponent.mem_supp_iff C τ.d).mp hdC, hd'⟩
          have hs := (Set.ncard_pos (Set.toFinite _)).mpr hne0
          simpa [haC, hbC] using Nat.succ_le_of_lt hs
        · simp [haC, hbC]

end PSwitchTheory

end Papers.arxiv_2603_07439
