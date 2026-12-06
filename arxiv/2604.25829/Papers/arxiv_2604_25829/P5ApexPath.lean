module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.P5ThreeConnected
public import Papers.arxiv_2604_25829.EdgeAmalgam

/-!
# 2-Cut Completion and Apex-Dominated Path Structure for `Theorem \ref{P_5}`

Formalizes the 2-cut completion lemma (`main.tex:1218`) and the apex-dominated connected path
structure lemma (`main.tex:1223`) used in the proof of **Theorem 1.4 (`\label{P_5}`)** of
`arXiv:2604.25829` under standard Lean axioms:

* `addCliqueOn_two_cut_isInducedSubgraphFree_pathFive` (`main.tex:1218`): adding the missing edge
  between a 2-vertex cut `{x, y}` of a 2-connected $P_5^{\mathrm{ind}}$-free graph preserves
  $P_5^{\mathrm{ind}}$-freeness.
* `apex_dominated_iso_pathGraph_and_le_four` & `apex_dominated_closed_edges_split`
  (`main.tex:1223`): any nonempty connected subset `S` completely joined to an adjacent pair `u - v`
  outside `S` in a $P_5^{\mathrm{ind}}$-free planar graph induces `pathGraph S.ncard` with
  `1 ≤ S.ncard ≤ 4`, and when its external neighborhood is `{u, v}`, deleting `S` removes exactly
  `3 * S.ncard - 1` edges.

## Main declarations

* `addCliqueOn_two_cut_isInducedSubgraphFree_pathFive`.
* `apex_dominated_iso_pathGraph_and_le_four`, `apex_dominated_closed_edges_split`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1218–1224: `addCliqueOn_two_cut_isInducedSubgraphFree_pathFive`,
  `apex_dominated_iso_pathGraph_and_le_four`, `apex_dominated_closed_edges_split`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Adding an Edge Across a 2-Cut Preserves $P_5^{\mathrm{ind}}$-Freeness -/

section TwoCutPathFiveFree

variable {V : Type*}

private def pathGraphRev (m : ℕ) : pathGraph m ≃g pathGraph m where
  toFun i := ⟨m - 1 - i.1, by omega⟩
  invFun i := ⟨m - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)
  map_rel_iff' := @fun i j ↦ by
    simp only [pathGraph_adj, Equiv.coe_fn_mk]
    omega

/-- Existence of a second connected component of `G.induce Xᶜ` when `G.induce Xᶜ` is
disconnected. -/
theorem exists_other_comp_of_not_connected {G : SimpleGraph V} {X : Set V}
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent) :
    ∃ H' : (G.induce Xᶜ).ConnectedComponent, H' ≠ H := by
  obtain ⟨a₀, _⟩ := H.exists_rep
  let _ : Nonempty ↥Xᶜ := ⟨a₀⟩
  have hnp : ¬ (G.induce Xᶜ).Preconnected := fun hp ↦ hnc ⟨hp⟩
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨a, b, hnr⟩ := hnp
  by_cases ha : (G.induce Xᶜ).connectedComponentMk a = H
  · exact ⟨(G.induce Xᶜ).connectedComponentMk b,
      fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
  · exact ⟨(G.induce Xᶜ).connectedComponentMk a, ha⟩

private lemma two_cut_end_edge_absurd {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {X : Set V} {x y : V} (hxy : x ≠ y) (hX_eq : X = {x, y})
    (hnc : ¬ (G.induce Xᶜ).Connected)
    (f : pathGraph 5 ↪g addCliqueOn G X) (hf0 : f 0 = x) (hf1 : f 1 = y) : False := by
  classical
  have hX : X.ncard = 2 := hX_eq ▸ Set.ncard_pair hxy
  have hy_in_X : y ∈ X := hX_eq ▸ Or.inr rfl
  have hnotX : ∀ i : Fin 5, 2 ≤ i.1 → f i ∈ Xᶜ := fun i hi hm ↦ by
    have hm' : f i ∈ ({x, y} : Set V) := hX_eq ▸ hm
    rcases hm' with hfx | hfy
    · have := congrArg Fin.val (f.injective (hfx.trans hf0.symm)); dsimp at this; omega
    · have := congrArg Fin.val (f.injective (hfy.trans hf1.symm)); dsimp at this; omega
  have hG_adj : ∀ i j : Fin 5, ¬ (i.1 ≤ 1 ∧ j.1 ≤ 1) →
      ((addCliqueOn G X).Adj (f i) (f j) ↔ G.Adj (f i) (f j)) := fun i j hij ↦ by
    rw [addCliqueOn_adj]
    refine ⟨fun h ↦ h.elim id fun ⟨_, hiX, hjX⟩ ↦ ?_, Or.inl⟩
    exfalso; apply hij
    refine ⟨?_, ?_⟩
    · by_contra hgt; exact hnotX i (by omega) hiX
    · by_contra hgt; exact hnotX j (by omega) hjX
  have hy2 : G.Adj y (f 2) := by
    rw [← hf1, ← hG_adj 1 2 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have h23 : G.Adj (f 2) (f 3) := by
    rw [← hG_adj 2 3 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have h34 : G.Adj (f 3) (f 4) := by
    rw [← hG_adj 3 4 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have hny3 : ¬ G.Adj y (f 3) := fun h ↦ by
    rw [← hf1, ← hG_adj 1 3 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hny4 : ¬ G.Adj y (f 4) := fun h ↦ by
    rw [← hf1, ← hG_adj 1 4 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hn24 : ¬ G.Adj (f 2) (f 4) := fun h ↦ by
    rw [← hG_adj 2 4 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hf2X : f 2 ∈ Xᶜ := hnotX 2 (by decide)
  let H₁ := (G.induce Xᶜ).connectedComponentMk ⟨f 2, hf2X⟩
  have hf2H : f 2 ∈ cutCompSet G X H₁ := ⟨hf2X, rfl⟩
  have hf3H : f 3 ∈ cutCompSet G X H₁ := mem_cutCompSet_of_adj hf2H (hnotX 3 (by decide)) h23
  have hf4H : f 4 ∈ cutCompSet G X H₁ := mem_cutCompSet_of_adj hf3H (hnotX 4 (by decide)) h34
  obtain ⟨H₂, hH₂⟩ := exists_other_comp_of_not_connected hnc H₁
  obtain ⟨w, hwH₂, hyw⟩ :=
    obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₂ hy_in_X
  have hw_mem : w.1 ∈ cutCompSet G X H₂ := ⟨w.2, hwH₂⟩
  have hdisj := disjoint_cutCompSet_of_ne hH₂
  exact mkInducedP5Absurd hfree hyw.symm hy2 h23 h34
    (fun h ↦ Set.disjoint_left.mp hdisj hw_mem (h ▸ hf2H))
    (fun h ↦ Set.disjoint_left.mp hdisj hw_mem (h ▸ hf3H))
    (fun h ↦ Set.disjoint_left.mp hdisj hw_mem (h ▸ hf4H))
    (fun h ↦ absurd (f.injective (hf1.trans h)) (by decide))
    (fun h ↦ absurd (f.injective (hf1.trans h)) (by decide))
    (f.injective.ne (by decide))
    (not_adj_cutCompSet_of_ne hH₂ hw_mem hf2H)
    (not_adj_cutCompSet_of_ne hH₂ hw_mem hf3H)
    (not_adj_cutCompSet_of_ne hH₂ hw_mem hf4H)
    hny3 hny4 hn24

private lemma two_cut_mid_edge_absurd {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {X : Set V} {x y : V} (hxy : x ≠ y) (hX_eq : X = {x, y}) (hnxy : ¬ G.Adj x y)
    (hnc : ¬ (G.induce Xᶜ).Connected)
    (f : pathGraph 5 ↪g addCliqueOn G X) (hf1 : f 1 = x) (hf2 : f 2 = y) : False := by
  classical
  have hX : X.ncard = 2 := hX_eq ▸ Set.ncard_pair hxy
  have hx_in_X : x ∈ X := hX_eq ▸ Or.inl rfl
  have hy_in_X : y ∈ X := hX_eq ▸ Or.inr rfl
  have hnotX : ∀ i : Fin 5, i ≠ 1 → i ≠ 2 → f i ∈ Xᶜ := fun i hi1 hi2 hm ↦ by
    have hm' : f i ∈ ({x, y} : Set V) := hX_eq ▸ hm
    rcases hm' with hfx | hfy
    · exact hi1 (f.injective (hfx.trans hf1.symm))
    · exact hi2 (f.injective (hfy.trans hf2.symm))
  have hG_adj : ∀ i j : Fin 5, ¬ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) →
      ((addCliqueOn G X).Adj (f i) (f j) ↔ G.Adj (f i) (f j)) := fun i j hij ↦ by
    rw [addCliqueOn_adj]
    refine ⟨fun h ↦ h.elim id fun ⟨_, hiX, hjX⟩ ↦ ?_, Or.inl⟩
    exfalso; apply hij
    refine ⟨?_, ?_⟩
    · by_contra hni; push Not at hni; exact hnotX i hni.1 hni.2 hiX
    · by_contra hnj; push Not at hnj; exact hnotX j hnj.1 hnj.2 hjX
  have h0x : G.Adj (f 0) x := by
    rw [← hf1, ← hG_adj 0 1 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have hy3 : G.Adj y (f 3) := by
    rw [← hf2, ← hG_adj 2 3 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have h34 : G.Adj (f 3) (f 4) := by
    rw [← hG_adj 3 4 (by decide)]; exact f.map_rel_iff.mpr (by decide)
  have hn0y : ¬ G.Adj (f 0) y := fun h ↦ by
    rw [← hf2, ← hG_adj 0 2 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hn03 : ¬ G.Adj (f 0) (f 3) := fun h ↦ by
    rw [← hG_adj 0 3 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hnx3 : ¬ G.Adj x (f 3) := fun h ↦ by
    rw [← hf1, ← hG_adj 1 3 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hny4 : ¬ G.Adj y (f 4) := fun h ↦ by
    rw [← hf2, ← hG_adj 2 4 (by decide)] at h; exact absurd (f.map_rel_iff.mp h) (by decide)
  have hf0X : f 0 ∈ Xᶜ := hnotX 0 (by decide) (by decide)
  have hf3X : f 3 ∈ Xᶜ := hnotX 3 (by decide) (by decide)
  have hf4X : f 4 ∈ Xᶜ := hnotX 4 (by decide) (by decide)
  let H₁ := (G.induce Xᶜ).connectedComponentMk ⟨f 3, hf3X⟩
  have hf3H₁ : f 3 ∈ cutCompSet G X H₁ := ⟨hf3X, rfl⟩
  have hf4H₁ : f 4 ∈ cutCompSet G X H₁ := mem_cutCompSet_of_adj hf3H₁ hf4X h34
  let H₀ := (G.induce Xᶜ).connectedComponentMk ⟨f 0, hf0X⟩
  by_cases hH : H₀ = H₁
  · have hf0H₁ : f 0 ∈ cutCompSet G X H₁ := ⟨hf0X, hH⟩
    obtain ⟨H₂, hH₂⟩ := exists_other_comp_of_not_connected hnc H₁
    let S₂ := cutCompSet G X H₂
    have hdisj := disjoint_cutCompSet_of_ne hH₂
    let Nx : Set V := {w ∈ S₂ | G.Adj x w}
    let Ny : Set V := {w ∈ S₂ | G.Adj y w}
    obtain ⟨wx, hwxH₂, hxw⟩ :=
      obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₂ hx_in_X
    obtain ⟨wy, hwyH₂, hyw⟩ :=
      obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₂ hy_in_X
    have hNx_ne : Nx.Nonempty := ⟨wx.1, ⟨wx.2, hwxH₂⟩, hxw⟩
    have hNy_ne : Ny.Nonempty := ⟨wy.1, ⟨wy.2, hwyH₂⟩, hyw⟩
    by_cases hinter : (Nx ∩ Ny).Nonempty
    · obtain ⟨w, ⟨hwS₂, hxw'⟩, _, hyw'⟩ := hinter
      exact mkInducedP5Absurd hfree h0x hxw' hyw'.symm hy3
        (fun h ↦ Set.disjoint_left.mp hdisj hwS₂ (h.symm ▸ hf0H₁))
        (fun h ↦ hf0X (h ▸ hy_in_X))
        (f.injective.ne (by decide))
        hxy
        (fun h ↦ hf3X (h ▸ hx_in_X))
        (fun h ↦ Set.disjoint_left.mp hdisj hwS₂ (h ▸ hf3H₁))
        (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ hwS₂)
        hn0y hn03 hnxy hnx3
        (not_adj_cutCompSet_of_ne hH₂ hwS₂ hf3H₁)
    · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hinter
      obtain ⟨d, hd1, p, hp0, hpd, hpS₂, hp_int, _, _⟩ :=
        exists_induced_path_between_sets (A := Nx) (B := Ny) (cutCompSet_connected G X H₂)
          (fun _ h ↦ h.1) (fun _ h ↦ h.1) hNx_ne hNy_ne hinter
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        have hp01 : G.Adj (p 0) (p 1) := p.map_rel_iff.mpr (by decide)
        have hny_p0 : ¬ G.Adj y (p 0) := fun h ↦
          Set.disjoint_left.mp hinter hp0 ⟨hpS₂ 0, h⟩
        have hnx_p1 : ¬ G.Adj x (p 1) := fun h ↦
          Set.disjoint_left.mp hinter ⟨hpS₂ 1, h⟩ hpd
        exact mkInducedP5Absurd hfree h0x hp0.2 hp01 hpd.2.symm
          (fun h ↦ Set.disjoint_left.mp hdisj (hpS₂ 0) (h.symm ▸ hf0H₁))
          (fun h ↦ Set.disjoint_left.mp hdisj (hpS₂ 1) (h.symm ▸ hf0H₁))
          (fun h ↦ hf0X (h ▸ hy_in_X))
          (fun h ↦ (hpS₂ 1).1 (h ▸ hx_in_X))
          hxy
          (fun h ↦ (hpS₂ 0).1 (h ▸ hy_in_X))
          (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ (hpS₂ 0))
          (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ (hpS₂ 1))
          hn0y hnx_p1 hnxy
          (fun h ↦ hny_p0 h.symm)
      · have hd2 : 2 ≤ d := by omega
        let p₀ := p ⟨0, by omega⟩
        let p₁ := p ⟨1, by omega⟩
        let p₂ := p ⟨2, by omega⟩
        have hp01 : G.Adj p₀ p₁ := p.map_rel_iff.mpr (by rw [pathGraph_adj]; left; rfl)
        have hp12 : G.Adj p₁ p₂ := p.map_rel_iff.mpr (by rw [pathGraph_adj]; left; rfl)
        have hnp02 : ¬ G.Adj p₀ p₂ := fun h ↦ by
          have hadj := p.map_rel_iff.mp h
          rw [pathGraph_adj] at hadj; dsimp only at hadj; omega
        have hnx_p1 : ¬ G.Adj x p₁ := fun h ↦
          (hp_int ⟨1, by omega⟩ Nat.zero_lt_one (show 1 < d by omega)).1 ⟨hpS₂ _, h⟩
        have hnx_p2 : ¬ G.Adj x p₂ := by
          by_cases hd_eq2 : d = 2
          · intro h
            have hp2_eq : p₂ = p ⟨d, Nat.lt_succ_self d⟩ :=
              congrArg p (Fin.ext hd_eq2.symm)
            have hp2_mem : p₂ ∈ Ny := hp2_eq.symm ▸ hpd
            exact Set.disjoint_left.mp hinter ⟨hpS₂ _, h⟩ hp2_mem
          · exact fun h ↦
              (hp_int ⟨2, by omega⟩ (Nat.zero_lt_succ 1) (show 2 < d by omega)).1 ⟨hpS₂ _, h⟩
        exact mkInducedP5Absurd hfree h0x hp0.2 hp01 hp12
          (fun h ↦ Set.disjoint_left.mp hdisj (hpS₂ _) (h.symm ▸ hf0H₁))
          (fun h ↦ Set.disjoint_left.mp hdisj (hpS₂ _) (h.symm ▸ hf0H₁))
          (fun h ↦ Set.disjoint_left.mp hdisj (hpS₂ _) (h.symm ▸ hf0H₁))
          (fun h ↦ (hpS₂ _).1 (h ▸ hx_in_X))
          (fun h ↦ (hpS₂ _).1 (h ▸ hx_in_X))
          (fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp [p₀, p₂] at this; omega)
          (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ (hpS₂ _))
          (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ (hpS₂ _))
          (not_adj_cutCompSet_of_ne hH₂.symm hf0H₁ (hpS₂ _))
          hnx_p1 hnx_p2 hnp02
  · have hp_H₁ : HasInducedPathInto G X y H₁ 3 :=
      mkHasInducedPathThree hy_in_X hf3H₁ hf4H₁ hy3 h34 hny4
    have hp_H₀ : HasInducedPathInto G X y H₀ 3 :=
      obs6_exists_indPathThree_of_nonadj_component hfree hconn (by decide) hX hnc H₀
        hy_in_X (u := ⟨f 0, hf0X⟩) rfl (fun h ↦ hn0y h.symm)
    exact obs5_not_indPathThree_both_components hfree hH hy_in_X ⟨hp_H₀, hp_H₁⟩

/-- Adding the missing edge across a 2-cut `{x, y}` of a 2-connected $P_5^{\mathrm{ind}}$-free
graph `G` preserves $P_5^{\mathrm{ind}}$-freeness (`main.tex:1218`). -/
theorem addCliqueOn_two_cut_isInducedSubgraphFree_pathFive {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x y : V} (hxy : x ≠ y) (hnc : ¬ (G.induce ({x, y} : Set V)ᶜ).Connected) :
    (addCliqueOn G {x, y}).IsInducedSubgraphFree (pathGraph 5) := by
  classical
  by_cases hadj_xy : G.Adj x y
  · have heq : addCliqueOn G {x, y} = G := by
      ext u v
      rw [addCliqueOn_adj]
      refine ⟨fun h ↦ h.elim id fun ⟨hne, hu, hv⟩ ↦ ?_, Or.inl⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj_xy
      · exact hadj_xy.symm
      · exact (hne rfl).elim
    rwa [heq]
  · rintro ⟨f⟩
    have hex_edge : ∃ i : Fin 4,
        (f i.castSucc = x ∧ f i.succ = y) ∨ (f i.castSucc = y ∧ f i.succ = x) := by
      by_contra hnone
      push Not at hnone
      refine hfree ⟨⟨⟨f, f.injective⟩, @fun a b ↦ ?_⟩⟩
      change G.Adj (f a) (f b) ↔ (pathGraph 5).Adj a b
      rw [← f.map_rel_iff, addCliqueOn_adj]
      refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨hne_ab, haX, hbX⟩ ↦ ?_⟩
      have hab_adj : (pathGraph 5).Adj a b :=
        f.map_rel_iff.mp (addCliqueOn_adj.mpr (Or.inr ⟨hne_ab, haX, hbX⟩))
      rw [pathGraph_adj] at hab_adj
      rcases hab_adj with h1 | h2
      · let i : Fin 4 := ⟨a.1, by omega⟩
        have hai : i.castSucc = a := Fin.ext rfl
        have hbi : i.succ = b := Fin.ext h1
        rw [← hai] at haX; rw [← hbi] at hbX
        rcases haX with hax | hay <;> rcases hbX with hbx | hby
        · exact absurd (f.injective (hax.trans hbx.symm))
            (Fin.ne_of_val_ne (by dsimp [i]; omega))
        · exact ((hnone i).1 hax hby).elim
        · exact ((hnone i).2 hay hbx).elim
        · exact absurd (f.injective (hay.trans hby.symm))
            (Fin.ne_of_val_ne (by dsimp [i]; omega))
      · let i : Fin 4 := ⟨b.1, by omega⟩
        have hbi : i.castSucc = b := Fin.ext rfl
        have hai : i.succ = a := Fin.ext h2
        rw [← hai] at haX; rw [← hbi] at hbX
        rcases hbX with hbx | hby <;> rcases haX with hax | hay
        · exact absurd (f.injective (hbx.trans hax.symm))
            (Fin.ne_of_val_ne (by dsimp [i]; omega))
        · exact ((hnone i).1 hbx hay).elim
        · exact ((hnone i).2 hby hax).elim
        · exact absurd (f.injective (hby.trans hay.symm))
            (Fin.ne_of_val_ne (by dsimp [i]; omega))
    have hswap : ({x, y} : Set V) = {y, x} := Set.pair_comm x y
    obtain ⟨i, hdir⟩ := hex_edge
    fin_cases i
    · rcases hdir with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact two_cut_end_edge_absurd hconn hfree hxy rfl hnc f h0 h1
      · exact two_cut_end_edge_absurd hconn hfree hxy.symm hswap hnc f h0 h1
    · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact two_cut_mid_edge_absurd hconn hfree hxy rfl hadj_xy hnc f h1 h2
      · exact two_cut_mid_edge_absurd hconn hfree hxy.symm hswap (fun h ↦ hadj_xy h.symm)
          hnc f h1 h2
    · let f' : pathGraph 5 ↪g addCliqueOn G {x, y} := (pathGraphRev 5).toRelEmbedding.trans f
      rcases hdir with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact two_cut_mid_edge_absurd hconn hfree hxy.symm hswap (fun h ↦ hadj_xy h.symm)
          hnc f' h3 h2
      · exact two_cut_mid_edge_absurd hconn hfree hxy rfl hadj_xy hnc f' h3 h2
    · let f' : pathGraph 5 ↪g addCliqueOn G {x, y} := (pathGraphRev 5).toRelEmbedding.trans f
      rcases hdir with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact two_cut_end_edge_absurd hconn hfree hxy.symm hswap hnc f' h4 h3
      · exact two_cut_end_edge_absurd hconn hfree hxy rfl hnc f' h4 h3

end TwoCutPathFiveFree

/-! ### 2. Connected Apex-Dominated Path Structure (`main.tex:1223`) -/

section ApexDominatedPath

variable {V : Type*}

private lemma walk_avoid_leaf {W : Type*} {M : SimpleGraph W}
    {s₁ r : W} (hleaf : ∀ z : W, M.Adj s₁ z → z = r) :
    ∀ {a b : W} (p : M.Walk a b), p.IsPath → a ≠ s₁ → b ≠ s₁ → ∀ z ∈ p.support, z ≠ s₁
  | a, _, .nil, _, ha, _, z, hz => by
    rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | a, b, .cons hxy q, hp, ha, hb, z, hz => by
    rename_i y
    rw [Walk.cons_isPath_iff] at hp
    by_cases hys₁ : y = s₁
    · subst hys₁
      cases q with
      | nil => exact (hb rfl).elim
      | @cons _ w _ hs₁w q' =>
        have hxr : a = r := hleaf a hxy.symm
        have hwr : w = r := hleaf w hs₁w
        have hmem : a ∈ (Walk.cons hs₁w q').support := by
          rw [hxr, ← hwr, Walk.support_cons]
          exact List.mem_cons_of_mem y (Walk.start_mem_support q')
        exact (hp.2 hmem).elim
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · exact ha
      · exact walk_avoid_leaf hleaf q hp.1 hys₁ hb z hzq

private lemma induce_sdiff_leaf_connected [Finite V] {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) {s₁ r : V} (hs₁ : s₁ ∈ S) (hr : r ∈ S) (hrs₁ : r ≠ s₁)
    (hleaf : ∀ z ∈ S, G.Adj s₁ z → z = r) :
    (G.induce (S \ {s₁})).Connected := by
  classical
  let M := G.induce S
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  let _ : DecidableRel M.Adj := Classical.decRel M.Adj
  refine (connected_iff _).mpr ⟨fun ⟨a, haS, has₁⟩ ⟨b, hbS, hbs₁⟩ ↦ ?_, ⟨⟨r, hr, hrs₁⟩⟩⟩
  obtain ⟨p, hp⟩ := (hconn.preconnected ⟨a, haS⟩ ⟨b, hbS⟩).exists_isPath
  have havoid : ∀ z ∈ p.support, z ≠ ⟨s₁, hs₁⟩ :=
    walk_avoid_leaf (r := ⟨r, hr⟩)
      (fun z hz ↦ Subtype.ext (hleaf z.1 z.2 (induce_adj.mp hz))) p hp
      (fun h ↦ has₁ (congrArg Subtype.val h)) (fun h ↦ hbs₁ (congrArg Subtype.val h))
  have hlift : ∀ {x y : ↥S} (q : M.Walk x y), (∀ z ∈ q.support, z ≠ ⟨s₁, hs₁⟩) →
      ∀ (hx : x.1 ∈ S \ {s₁}) (hy : y.1 ∈ S \ {s₁}),
        (G.induce (S \ {s₁})).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro _ _ _; exact Reachable.refl _
    | @cons p₁ p₂ _ hp₁₂ q' ih =>
      intro hav hx hy
      have hp₂_ne : p₂.1 ≠ s₁ := fun h ↦
        hav p₂ (List.mem_cons_of_mem _ (Walk.start_mem_support q')) (Subtype.ext h)
      have hp₂_mem : p₂.1 ∈ S \ {s₁} := ⟨p₂.2, hp₂_ne⟩
      have hstep : (G.induce (S \ {s₁})).Adj ⟨p₁.1, hx⟩ ⟨p₂.1, hp₂_mem⟩ :=
        induce_adj.mpr (induce_adj.mp hp₁₂)
      exact hstep.reachable.trans
        (ih (fun z hz ↦ hav z (List.mem_cons_of_mem _ hz)) hp₂_mem hy)
  exact hlift p havoid ⟨haS, has₁⟩ ⟨hbS, hbs₁⟩

private lemma apex_max_deg_le_two {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {S : Set V} {u v : V} (huS : u ∉ S) (hvS : v ∉ S)
    (huv : G.Adj u v) (hdom : ∀ z ∈ S, G.Adj u z ∧ G.Adj v z)
    [Fintype ↥S] [DecidableRel (G.induce S).Adj] (z : ↥S) :
    (G.induce S).degree z ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨T, hTS, hT3⟩ :=
    Finset.exists_subset_card_eq (show 3 ≤ ((G.induce S).neighborFinset z).card by
      rw [card_neighborFinset_eq_degree]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT3
  rw [hTeq] at hTS
  have ha : G.Adj z.1 a.1 :=
    induce_adj.mp (((G.induce S).mem_neighborFinset z a).mp (hTS (by simp)))
  have hb : G.Adj z.1 b.1 :=
    induce_adj.mp (((G.induce S).mem_neighborFinset z b).mp (hTS (by simp)))
  have hc : G.Adj z.1 c.1 :=
    induce_adj.mp (((G.induce S).mem_neighborFinset z c).mp (hTS (by simp)))
  exact not_k33_singletons hpl (u₀ := u) (u₁ := v) (u₂ := z.1)
    (v₀ := a.1) (v₁ := b.1) (v₂ := c.1)
    huv.ne (fun h ↦ huS (h ▸ z.2)) (fun h ↦ hvS (h ▸ z.2))
    (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hac) (Subtype.coe_ne_coe.mpr hbc)
    (hdom a.1 a.2).1 (hdom b.1 b.2).1 (hdom c.1 c.2).1
    (hdom a.1 a.2).2 (hdom b.1 b.2).2 (hdom c.1 c.2).2
    ha hb hc

private lemma apex_exists_leaf_of_two_le [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {S : Set V} (hS2 : 2 ≤ S.ncard)
    (hconn : (G.induce S).Connected) {u v : V} (huS : u ∉ S) (hvS : v ∉ S)
    (huv : G.Adj u v) (hdom : ∀ z ∈ S, G.Adj u z ∧ G.Adj v z) :
    ∃ s₀ ∈ S, ∃ r ∈ S, r ≠ s₀ ∧ G.Adj s₀ r ∧ ∀ z ∈ S, G.Adj s₀ z → z = r := by
  classical
  let M := G.induce S
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  let _ : DecidableRel M.Adj := Classical.decRel M.Adj
  have hcard_S : Fintype.card ↥S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hdeg_pos : ∀ z : ↥S, 1 ≤ M.degree z := fun z ↦ by
    obtain ⟨w₀, hw₀S, hw₀z⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) z.1
    obtain ⟨p⟩ := hconn.preconnected z ⟨w₀, hw₀S⟩
    cases p with
    | nil => exact (hw₀z rfl).elim
    | @cons _ y _ hzy _ =>
      rw [← M.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (M.mem_neighborFinset z y).mpr hzy⟩
  by_cases hex1 : ∃ s₀ : ↥S, M.degree s₀ = 1
  · obtain ⟨s₀, hd1⟩ := hex1
    rw [← M.card_neighborFinset_eq_degree] at hd1
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hd1
    have hs₀r : M.Adj s₀ r :=
      (M.mem_neighborFinset s₀ r).mp (by rw [hr_eq]; exact Finset.mem_singleton_self r)
    refine ⟨s₀.1, s₀.2, r.1, r.2, Subtype.coe_ne_coe.mpr hs₀r.ne.symm, induce_adj.mp hs₀r,
      fun z hzS hsz ↦ ?_⟩
    have hmem : (⟨z, hzS⟩ : ↥S) ∈ M.neighborFinset s₀ :=
      (M.mem_neighborFinset s₀ ⟨z, hzS⟩).mpr (induce_adj.mpr hsz)
    rw [hr_eq, Finset.mem_singleton] at hmem
    exact congrArg Subtype.val hmem
  · exfalso
    have hall2 : ∀ z : ↥S, M.degree z = 2 := fun z ↦ by
      have hle := apex_max_deg_le_two hpl huS hvS huv hdom z
      have hge := hdeg_pos z
      have hne1 : M.degree z ≠ 1 := fun h ↦ hex1 ⟨z, h⟩
      dsimp only [M] at hge hne1 ⊢
      omega
    obtain ⟨x₀, hx₀S⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
    let s₀ : ↥S := ⟨x₀, hx₀S⟩
    have hcard3 : 3 ≤ S.ncard := by
      have hlt := M.degree_lt_card_verts s₀
      rw [hall2 s₀, hcard_S] at hlt
      omega
    have hns₀ : (M.neighborFinset s₀).card = 2 := by
      rw [M.card_neighborFinset_eq_degree]; exact hall2 s₀
    obtain ⟨s₁, s₂, hs12, hs₀_eq⟩ := Finset.card_eq_two.mp hns₀
    have hs₀1 : G.Adj s₀.1 s₁.1 :=
      induce_adj.mp ((M.mem_neighborFinset s₀ s₁).mp (hs₀_eq ▸ by simp))
    have hs₀2 : G.Adj s₀.1 s₂.1 :=
      induce_adj.mp ((M.mem_neighborFinset s₀ s₂).mp (hs₀_eq ▸ by simp))
    have hs₀_iff : ∀ z : ↥S, G.Adj s₀.1 z.1 ↔ z = s₁ ∨ z = s₂ := fun z ↦ by
      rw [← induce_adj (G := G) (s := S), ← mem_neighborFinset, hs₀_eq, Finset.mem_insert,
        Finset.mem_singleton]
    let S' : Set V := S \ {s₀.1}
    let M' := G.induce S'
    let _ : Fintype ↥S' := Fintype.ofFinite ↥S'
    let _ : DecidableRel M'.Adj := Classical.decRel M'.Adj
    let s₁' : ↥S' := ⟨s₁.1, s₁.2, hs₀1.ne.symm⟩
    let s₂' : ↥S' := ⟨s₂.1, s₂.2, hs₀2.ne.symm⟩
    have hdeg_M' : ∀ w : ↥S',
        M'.degree w = if w = s₁' ∨ w = s₂' then 1 else 2 := fun w ↦ by
      let wS : ↥S := ⟨w.1, w.2.1⟩
      let emb : ↥S' ↪ ↥S :=
        ⟨fun t ↦ ⟨t.1, t.2.1⟩,
          fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ↥S → V) h)⟩
      by_cases hw12 : w = s₁' ∨ w = s₂'
      · have hadj₀ : M.Adj wS s₀ := by
          rcases hw12 with rfl | rfl
          exacts [induce_adj.mpr hs₀1.symm, induce_adj.mpr hs₀2.symm]
        have hpart : M.neighborFinset wS = insert s₀ ((M'.neighborFinset w).map emb) := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, emb]
          constructor
          · intro hzw
            by_cases hzs₀ : z = s₀
            · exact Or.inl hzs₀
            · refine Or.inr ⟨⟨z.1, z.2, Subtype.coe_ne_coe.mpr hzs₀⟩, ?_, rfl⟩
              exact induce_adj.mpr (induce_adj.mp hzw)
          · rintro (rfl | ⟨t, hwt, rfl⟩)
            · exact hadj₀
            · exact induce_adj.mpr (induce_adj.mp hwt)
        have hnotMem : s₀ ∉ (M'.neighborFinset w).map emb := by
          simp only [Finset.mem_map, emb, not_exists, not_and]
          intro t _ hts₀
          exact t.2.2 (congrArg (Subtype.val : ↥S → V) hts₀)
        have hc := congrArg Finset.card hpart
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map,
          M.card_neighborFinset_eq_degree, M'.card_neighborFinset_eq_degree, hall2 wS] at hc
        simp only [hw12, ↓reduceIte]; omega
      · have hnadj₀ : ¬ M.Adj wS s₀ := fun h ↦ by
          rcases (hs₀_iff wS).mp (induce_adj.mp h.symm) with h1 | h2
          · exact hw12 (Or.inl (Subtype.ext (congrArg (Subtype.val : ↥S → V) h1)))
          · exact hw12 (Or.inr (Subtype.ext (congrArg (Subtype.val : ↥S → V) h2)))
        have hpart : M.neighborFinset wS = (M'.neighborFinset w).map emb := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_map, emb]
          constructor
          · intro hzw
            have hzs₀ : z ≠ s₀ := fun h ↦ hnadj₀ (h ▸ hzw)
            exact ⟨⟨z.1, z.2, Subtype.coe_ne_coe.mpr hzs₀⟩,
              induce_adj.mpr (induce_adj.mp hzw), rfl⟩
          · rintro ⟨t, hwt, rfl⟩
            exact induce_adj.mpr (induce_adj.mp hwt)
        have hc := congrArg Finset.card hpart
        rw [Finset.card_map, M.card_neighborFinset_eq_degree,
          M'.card_neighborFinset_eq_degree, hall2 wS] at hc
        simp only [hw12, ↓reduceIte]; omega
    have hreach_12 : M'.Reachable s₁' s₂' := by
      by_contra hnr
      let K₁ := indCompSet G S' (M'.connectedComponentMk s₁')
      have hs₁K : s₁.1 ∈ K₁ := ⟨s₁'.2, rfl⟩
      have hs₂_notK : s₂.1 ∉ K₁ := fun ⟨_, h⟩ ↦ hnr (ConnectedComponent.exact h.symm)
      let N := G.induce K₁
      let _ : Fintype ↥K₁ := Fintype.ofFinite ↥K₁
      let _ : DecidableRel N.Adj := Classical.decRel N.Adj
      let s₁K : ↥K₁ := ⟨s₁.1, hs₁K⟩
      have hdeg_N : ∀ z : ↥K₁, N.degree z = if z = s₁K then 1 else 2 := fun z ↦ by
        let z' : ↥S' := ⟨z.1, z.2.1⟩
        let embK : ↥K₁ ↪ ↥S' :=
          ⟨fun t ↦ ⟨t.1, t.2.1⟩,
            fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ↥S' → V) h)⟩
        have hpart : M'.neighborFinset z' = (N.neighborFinset z).map embK := by
          ext t
          simp only [mem_neighborFinset, Finset.mem_map, embK]
          constructor
          · intro hzt
            have htK : t.1 ∈ K₁ := indCompSet_closed_in z.2 t.2 (induce_adj.mp hzt)
            exact ⟨⟨t.1, htK⟩, induce_adj.mpr (induce_adj.mp hzt), rfl⟩
          · rintro ⟨q, hzq, rfl⟩
            exact induce_adj.mpr (induce_adj.mp hzq)
        have hc := congrArg Finset.card hpart
        rw [Finset.card_map, M'.card_neighborFinset_eq_degree,
          N.card_neighborFinset_eq_degree, hdeg_M' z'] at hc
        have hiff : (z' = s₁' ∨ z' = s₂') ↔ z = s₁K := by
          constructor
          · rintro (h1 | h2)
            · exact Subtype.ext (congrArg (Subtype.val : ↥S' → V) h1)
            · exact (hs₂_notK ((congrArg (Subtype.val : ↥S' → V) h2) ▸ z.2)).elim
          · rintro rfl; exact Or.inl rfl
        simpa only [hiff] using hc.symm
      have hsum_even := N.sum_degrees_eq_twice_card_edges
      have hsplit := (Finset.add_sum_erase Finset.univ (fun z : ↥K₁ ↦ N.degree z)
        (Finset.mem_univ s₁K)).symm
      have herase : ∀ z ∈ Finset.univ.erase s₁K, N.degree z = 2 := fun z hz ↦ by
        have hne : z ≠ s₁K := (Finset.mem_erase.mp hz).1
        simp only [hdeg_N z, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl herase, Finset.sum_const, smul_eq_mul,
        show N.degree s₁K = 1 by simp [hdeg_N s₁K]] at hsplit
      omega
    have hM'_conn : M'.Connected := by
      have hto_12 : ∀ w : ↥S', M'.Reachable w s₁' ∨ M'.Reachable w s₂' := fun w ↦ by
        obtain ⟨p, hp⟩ := (hconn.preconnected ⟨w.1, w.2.1⟩ s₁).exists_isPath
        have hwalk : ∀ {a b : ↥S} (q : M.Walk a b), b = s₁ → q.IsPath → ∀ ha : a.1 ∈ S',
            M'.Reachable ⟨a.1, ha⟩ s₁' ∨ M'.Reachable ⟨a.1, ha⟩ s₂' := by
          intro a b q
          induction q with
          | nil => rintro rfl _ _; exact Or.inl (Reachable.refl _)
          | @cons p₁ p₂ _ hp₁₂ q' ih =>
            rintro rfl hq ha
            rw [Walk.cons_isPath_iff] at hq
            by_cases hp₂s₀ : p₂ = s₀
            · subst hp₂s₀
              rcases (hs₀_iff p₁).mp (induce_adj.mp hp₁₂).symm with rfl | rfl
              · exact Or.inl (Reachable.refl _)
              · exact Or.inr (Reachable.refl _)
            · have hp₂' : p₂.1 ∈ S' := ⟨p₂.2, Subtype.coe_ne_coe.mpr hp₂s₀⟩
              have hstep : M'.Adj ⟨p₁.1, ha⟩ ⟨p₂.1, hp₂'⟩ :=
                induce_adj.mpr (induce_adj.mp hp₁₂)
              rcases ih rfl hq.1 hp₂' with hr1 | hr2
              · exact Or.inl (hstep.reachable.trans hr1)
              · exact Or.inr (hstep.reachable.trans hr2)
        exact hwalk p rfl hp w.2
      have hto_1 : ∀ w : ↥S', M'.Reachable w s₁' := fun w ↦
        (hto_12 w).elim id fun hr2 ↦ hr2.trans hreach_12.symm
      exact (connected_iff _).mpr ⟨fun a b ↦ (hto_1 a).trans (hto_1 b).symm, ⟨s₁'⟩⟩
    have hns₁' : (M'.neighborFinset s₁').card = 1 := by
      rw [M'.card_neighborFinset_eq_degree, hdeg_M' s₁']
      simp
    obtain ⟨r', hr'_eq⟩ := Finset.card_eq_one.mp hns₁'
    have hs₁r' : M'.Adj s₁' r' :=
      (M'.mem_neighborFinset s₁' r').mp (by rw [hr'_eq]; exact Finset.mem_singleton_self r')
    have hleaf_s₁ : ∀ z ∈ S', G.Adj s₁.1 z → z = r'.1 := fun z hzS' hsz ↦ by
      have hmem : (⟨z, hzS'⟩ : ↥S') ∈ M'.neighborFinset s₁' :=
        (M'.mem_neighborFinset s₁' ⟨z, hzS'⟩).mpr (induce_adj.mpr hsz)
      rw [hr'_eq, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
    let C₄ : Set V := S' \ {s₁.1}
    have hC₄_conn : (G.induce C₄).Connected :=
      induce_sdiff_leaf_connected hM'_conn s₁'.2 r'.2
        (Subtype.coe_ne_coe.mpr hs₁r'.ne.symm) hleaf_s₁
    have hs₂C₄ : s₂.1 ∈ C₄ := ⟨s₂'.2, Subtype.coe_ne_coe.mpr hs12.symm⟩
    have hrC₄ : r'.1 ∈ C₄ := ⟨r'.2, Subtype.coe_ne_coe.mpr hs₁r'.ne.symm⟩
    exact not_k5_three_sing_two_conn hpl (C₃ := {s₁.1}) (C₄ := C₄)
      huv (hdom s₀.1 s₀.2).1 (hdom s₀.1 s₀.2).2
      ⟨s₁.1, rfl⟩ ⟨s₂.1, hs₂C₄⟩ (singleton_connected G s₁.1) hC₄_conn
      (Set.disjoint_left.mpr fun z hz1 hz4 ↦ hz4.2 hz1)
      (fun z hz ↦ by
        rcases hz with rfl | ⟨⟨hzS, hzs₀⟩, _⟩
        · exact ⟨fun h ↦ huS (h ▸ s₁.2), fun h ↦ hvS (h ▸ s₁.2), hs₀1.ne.symm⟩
        · exact ⟨fun h ↦ huS (h ▸ hzS), fun h ↦ hvS (h ▸ hzS), hzs₀⟩)
      ⟨s₁.1, rfl, (hdom s₁.1 s₁.2).1⟩ ⟨s₁.1, rfl, (hdom s₁.1 s₁.2).2⟩ ⟨s₁.1, rfl, hs₀1⟩
      ⟨s₂.1, hs₂C₄, (hdom s₂.1 s₂.2).1⟩ ⟨s₂.1, hs₂C₄, (hdom s₂.1 s₂.2).2⟩ ⟨s₂.1, hs₂C₄, hs₀2⟩
      ⟨s₁.1, rfl, r'.1, hrC₄, induce_adj.mp hs₁r'⟩

/-- In a finite $P_5^{\mathrm{ind}}$-free topologically planar graph `G`, any nonempty connected
vertex set `S` completely joined to an adjacent pair `u - v` outside `S` induces a path
`pathGraph S.ncard` and satisfies `S.ncard ≤ 4` (`main.tex:1223`). -/
theorem apex_dominated_iso_pathGraph_and_le_four [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {S : Set V} (hSne : S.Nonempty) (hconn : (G.induce S).Connected)
    {u v : V} (huS : u ∉ S) (hvS : v ∉ S) (huv : G.Adj u v)
    (hdom : ∀ z ∈ S, G.Adj u z ∧ G.Adj v z) :
    Nonempty (pathGraph S.ncard ≃g G.induce S) ∧ S.ncard ≤ 4 := by
  have hiso : ∀ (m : ℕ), 1 ≤ m → ∀ {T : Set V}, T.ncard = m → (G.induce T).Connected →
      u ∉ T → v ∉ T → (∀ z ∈ T, G.Adj u z ∧ G.Adj v z) →
      Nonempty (pathGraph m ≃g G.induce T) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      intro T hTm hTconn huT hvT hdomT
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hTm
        refine ⟨{
          toFun := fun _ ↦ ⟨x₀, rfl⟩
          invFun := fun _ ↦ 0
          left_inv := fun i ↦ Fin.ext (by omega)
          right_inv := fun ⟨z, hz⟩ ↦ by rw [Set.mem_singleton_iff] at hz; subst hz; rfl
          map_rel_iff' := @fun i j ↦ iff_of_false ((G.induce _).loopless.irrefl _)
            (by
              have hij : i = j := Fin.ext (by omega)
              rw [hij]
              exact (pathGraph 1).loopless.irrefl _) }⟩
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨s₀, hs₀T, r, hrT, hrs₀, hs₀r, hleaf⟩ :=
          apex_exists_leaf_of_two_le hpl (by omega : 2 ≤ T.ncard) hTconn huT hvT huv hdomT
        let T' : Set V := T \ {s₀}
        have hT'_card : T'.ncard = k := by
          dsimp only [T']
          have := Set.ncard_sdiff_singleton_add_one hs₀T (Set.toFinite T)
          omega
        have hT'_conn : (G.induce T').Connected :=
          induce_sdiff_leaf_connected hTconn hs₀T hrT hrs₀ hleaf
        obtain ⟨e₀⟩ := ih hk1 hT'_card hT'_conn (fun h ↦ huT h.1) (fun h ↦ hvT h.1)
          (fun z hz ↦ hdomT z hz.1)
        let r' : ↥T' := ⟨r, hrT, hrs₀⟩
        let i₀ : Fin k := e₀.symm r'
        have hi₀_end : i₀.1 = 0 ∨ i₀.1 = k - 1 := by
          by_contra hmid
          push Not at hmid
          let a : Fin k := ⟨i₀.1 - 1, by omega⟩
          let b : Fin k := ⟨i₀.1 + 1, by omega⟩
          have hai₀ : (pathGraph k).Adj i₀ a := by rw [pathGraph_adj]; right; dsimp [a]; omega
          have hbi₀ : (pathGraph k).Adj i₀ b := by rw [pathGraph_adj]; left; rfl
          have hra : G.Adj r (e₀ a).1 := by
            have h := e₀.map_rel_iff.mpr hai₀
            rw [e₀.apply_symm_apply] at h; exact induce_adj.mp h
          have hrb : G.Adj r (e₀ b).1 := by
            have h := e₀.map_rel_iff.mpr hbi₀
            rw [e₀.apply_symm_apply] at h; exact induce_adj.mp h
          have hab_ne : (e₀ a).1 ≠ (e₀ b).1 := fun h ↦ by
            have := e₀.injective (Subtype.ext h)
            have := congrArg Fin.val this; dsimp [a, b] at this; omega
          exact not_k33_singletons hpl (u₀ := u) (u₁ := v) (u₂ := r)
            (v₀ := (e₀ a).1) (v₁ := (e₀ b).1) (v₂ := s₀)
            huv.ne (fun h ↦ huT (h ▸ hrT)) (fun h ↦ hvT (h ▸ hrT))
            hab_ne (e₀ a).2.2 (e₀ b).2.2
            (hdomT (e₀ a).1 (e₀ a).2.1).1 (hdomT (e₀ b).1 (e₀ b).2.1).1 (hdomT s₀ hs₀T).1
            (hdomT (e₀ a).1 (e₀ a).2.1).2 (hdomT (e₀ b).1 (e₀ b).2.1).2 (hdomT s₀ hs₀T).2
            hra hrb hs₀r.symm
        have hex_end : ∃ e : pathGraph k ≃g G.induce T', e ⟨k - 1, by omega⟩ = r' := by
          rcases hi₀_end with hi0 | hik
          · refine ⟨(pathGraphRev k).trans e₀, ?_⟩
            change e₀ ⟨k - 1 - (k - 1), _⟩ = r'
            have heq : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = i₀ :=
              Fin.ext (show k - 1 - (k - 1) = i₀.1 by omega)
            rw [heq]; exact e₀.apply_symm_apply r'
          · refine ⟨e₀, ?_⟩
            have heq : (⟨k - 1, by omega⟩ : Fin k) = i₀ := Fin.ext hik.symm
            rw [heq]; exact e₀.apply_symm_apply r'
        obtain ⟨e, he_end⟩ := hex_end
        classical
        refine ⟨{
          toFun := fun i ↦
            if h : i.1 < k then ⟨(e ⟨i.1, h⟩).1, (e ⟨i.1, h⟩).2.1⟩ else ⟨s₀, hs₀T⟩
          invFun := fun z ↦
            if hz : z.1 = s₀ then ⟨k, Nat.lt_succ_self k⟩
            else ⟨(e.symm ⟨z.1, z.2, hz⟩).1,
              Nat.lt_succ_of_lt (e.symm ⟨z.1, z.2, hz⟩).isLt⟩
          left_inv := fun i ↦ by
            dsimp only
            by_cases h : i.1 < k
            · have hne : (e ⟨i.1, h⟩).1 ≠ s₀ := (e ⟨i.1, h⟩).2.2
              simp only [h, ↓reduceDIte, hne]
              have happ : e.symm ⟨(e ⟨i.1, h⟩).1, (e ⟨i.1, h⟩).2.1, hne⟩ = ⟨i.1, h⟩ :=
                (congrArg e.symm (Subtype.ext rfl)).trans (e.symm_apply_apply ⟨i.1, h⟩)
              exact Fin.ext (show (e.symm ⟨(e ⟨i.1, h⟩).1, (e ⟨i.1, h⟩).2.1, hne⟩).1 = i.1 from
                congrArg Fin.val happ)
            · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by omega)
              subst hi_eq; simp
          right_inv := fun z ↦ by
            dsimp only
            by_cases hz : z.1 = s₀
            · simp only [hz, ↓reduceDIte, lt_irrefl]
              exact Subtype.ext hz.symm
            · simp only [hz, ↓reduceDIte, (e.symm ⟨z.1, z.2, hz⟩).isLt]
              have happ : (e (e.symm ⟨z.1, z.2, hz⟩)).1 = z.1 :=
                congrArg Subtype.val (e.apply_symm_apply ⟨z.1, z.2, hz⟩)
              exact Subtype.ext happ
          map_rel_iff' := @fun i j ↦ by
            by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;>
              simp only [Equiv.coe_fn_mk, hi, hj, ↓reduceDIte]
            · change G.Adj (e ⟨i.1, hi⟩).1 (e ⟨j.1, hj⟩).1 ↔ (pathGraph (k + 1)).Adj i j
              have hrel := e.map_rel_iff (a := ⟨i.1, hi⟩) (b := ⟨j.1, hj⟩)
              rw [induce_adj] at hrel
              rw [hrel, pathGraph_adj, pathGraph_adj]
            · have hj_eq : j.1 = k := by omega
              change G.Adj (e ⟨i.1, hi⟩).1 s₀ ↔ (pathGraph (k + 1)).Adj i j
              rw [pathGraph_adj]
              constructor
              · intro hadj
                have hr_eq : (e ⟨i.1, hi⟩).1 = r := hleaf _ (e ⟨i.1, hi⟩).2.1 hadj.symm
                have hfin := e.injective (Subtype.ext (hr_eq.trans
                  (congrArg Subtype.val he_end).symm))
                have hval := congrArg Fin.val hfin
                dsimp only at hval; omega
              · intro hadj
                have hi_eq : i.1 = k - 1 := by omega
                have hfin : (⟨i.1, hi⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hi_eq
                rw [hfin, he_end]; exact hs₀r.symm
            · have hi_eq : i.1 = k := by omega
              change G.Adj s₀ (e ⟨j.1, hj⟩).1 ↔ (pathGraph (k + 1)).Adj i j
              rw [pathGraph_adj]
              constructor
              · intro hadj
                have hr_eq : (e ⟨j.1, hj⟩).1 = r := hleaf _ (e ⟨j.1, hj⟩).2.1 hadj
                have hfin := e.injective (Subtype.ext (hr_eq.trans
                  (congrArg Subtype.val he_end).symm))
                have hval := congrArg Fin.val hfin
                dsimp only at hval; omega
              · intro hadj
                have hj_eq : j.1 = k - 1 := by omega
                have hfin : (⟨j.1, hj⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hj_eq
                rw [hfin, he_end]; exact hs₀r
            · have hij : i = j := Fin.ext (by omega)
              subst hij
              exact iff_of_false (G.loopless.irrefl _) ((pathGraph (k + 1)).loopless.irrefl _) }⟩
  have hm1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hSne
  obtain ⟨e⟩ := hiso S.ncard hm1 rfl hconn huS hvS hdom
  refine ⟨⟨e⟩, ?_⟩
  by_contra hgt
  have h5 : 5 ≤ S.ncard := by omega
  let emb : pathGraph 5 ↪g G :=
    { toFun := fun i ↦ (e (Fin.castLE h5 i)).1
      inj' := fun a b h ↦ Fin.castLE_injective h5 (e.injective (Subtype.ext h))
      map_rel_iff' := @fun a b ↦ by
        change G.Adj (e (Fin.castLE h5 a)).1 (e (Fin.castLE h5 b)).1 ↔ (pathGraph 5).Adj a b
        have hrel := e.map_rel_iff (a := Fin.castLE h5 a) (b := Fin.castLE h5 b)
        rw [induce_adj] at hrel
        rw [hrel, pathGraph_adj, pathGraph_adj, Fin.val_castLE, Fin.val_castLE] }
  exact hfree ⟨emb⟩

private lemma ncard_edgeSet_pathGraph_local {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).edgeSet.ncard = m - 1 := by
  classical
  cases m with
  | zero => omega
  | succ k =>
    rw [← (pathGraph (k + 1)).coe_edgeFinset, Set.ncard_coe_finset]
    refine (Finset.card_bij (fun (i : Fin k) _ ↦ s(Fin.castSucc i, Fin.succ i)) ?_ ?_ ?_).symm.trans
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    · intro i _; rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; simp
    · intro i₁ _ i₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective k h1
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      rcases he with hab | hba
      · exact ⟨⟨a.1, by omega⟩, Finset.mem_univ _, Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext hab⟩)⟩
      · exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext hba⟩)⟩

/-- Exact edge-deletion formula when `S` is a nonempty connected set completely joined to an
adjacent pair `u - v` outside `S` and having no other neighbors outside `S` (`main.tex:1223`). -/
theorem apex_dominated_closed_edges_split [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {S : Set V} (hSne : S.Nonempty) (hconn : (G.induce S).Connected)
    {u v : V} (huS : u ∉ S) (hvS : v ∉ S) (huv : G.Adj u v)
    (hdom : ∀ z ∈ S, G.Adj u z ∧ G.Adj v z)
    (hclosed : ∀ ⦃z w : V⦄, z ∈ S → w ∉ S → G.Adj z w → w = u ∨ w = v) :
    1 ≤ S.ncard ∧ S.ncard ≤ 4 ∧
      G.edgeSet.ncard = (G.induce Sᶜ).edgeSet.ncard + (3 * S.ncard - 1) := by
  classical
  have hm1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hSne
  obtain ⟨⟨e_iso⟩, hm4⟩ :=
    apex_dominated_iso_pathGraph_and_le_four hpl hfree hSne hconn huS hvS huv hdom
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite ↥Sᶜ
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (G.induce S).Adj := Classical.decRel (G.induce S).Adj
  let _ : DecidableRel (G.induce Sᶜ).Adj := Classical.decRel (G.induce Sᶜ).Adj
  let embS : Sym2 ↥S ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let embSc : Sym2 ↥Sᶜ ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let embCross : Fin 2 × ↥S ↪ Sym2 V :=
    ⟨fun p ↦ match p.1 with | ⟨0, _⟩ => s(u, p.2.1) | ⟨_ + 1, _⟩ => s(v, p.2.1), by
      rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩ h
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨_, hz⟩ | ⟨hu_z, _⟩
        · exact Prod.ext rfl (Subtype.ext hz)
        · exact (huS (hu_z ▸ z₂.2)).elim
      · rcases h with ⟨huv', _⟩ | ⟨hu_z, _⟩
        · exact (huv.ne huv').elim
        · exact (huS (hu_z ▸ z₂.2)).elim
      · rcases h with ⟨hvu', _⟩ | ⟨hv_z, _⟩
        · exact (huv.ne hvu'.symm).elim
        · exact (hvS (hv_z ▸ z₂.2)).elim
      · rcases h with ⟨_, hz⟩ | ⟨hv_z, _⟩
        · exact Prod.ext rfl (Subtype.ext hz)
        · exact (hvS (hv_z ▸ z₂.2)).elim⟩
  let E_in := (G.induce S).edgeFinset.map embS
  let E_out := (G.induce Sᶜ).edgeFinset.map embSc
  let E_cross := (Finset.univ : Finset (Fin 2 × ↥S)).map embCross
  have hpart : G.edgeFinset = E_out ∪ (E_in ∪ E_cross) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E_out, E_in, E_cross,
      Finset.mem_map, Finset.mem_univ, true_and, embS, embSc, embCross,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hab
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · refine Or.inr (Or.inl ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), ?_, rfl⟩)
        exact (G.induce S).mem_edgeSet.mpr
          (induce_adj.mpr hab : (G.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩)
      · rcases hclosed haS hbS hab with rfl | rfl
        · exact Or.inr (Or.inr ⟨(0, ⟨a, haS⟩), Sym2.eq_swap⟩)
        · exact Or.inr (Or.inr ⟨(1, ⟨a, haS⟩), Sym2.eq_swap⟩)
      · rcases hclosed hbS haS hab.symm with rfl | rfl
        · exact Or.inr (Or.inr ⟨(0, ⟨b, hbS⟩), rfl⟩)
        · exact Or.inr (Or.inr ⟨(1, ⟨b, hbS⟩), rfl⟩)
      · refine Or.inl ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), ?_, rfl⟩
        exact (G.induce Sᶜ).mem_edgeSet.mpr
          (induce_adj.mpr hab : (G.induce Sᶜ).Adj ⟨a, haS⟩ ⟨b, hbS⟩)
    · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩ | ⟨⟨i, z⟩, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
        have hadj_xy : G.Adj x.1 y.1 := induce_adj.mp ((G.induce Sᶜ).mem_edgeSet.mp he')
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj_xy, hadj_xy.symm]
      · induction e' using Sym2.ind with | _ x y =>
        have hadj_xy : G.Adj x.1 y.1 := induce_adj.mp ((G.induce S).mem_edgeSet.mp he')
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj_xy, hadj_xy.symm]
      · rcases ((by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) i) with rfl | rfl
        · change s(u, z.1) = s(a, b) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [(hdom z.1 z.2).1, (hdom z.1 z.2).1.symm]
        · change s(v, z.1) = s(a, b) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [(hdom z.1 z.2).2, (hdom z.1 z.2).2.symm]
  have hd_in_cross : Disjoint E_in E_cross := by
    refine Finset.disjoint_left.mpr fun e hin hcr ↦ ?_
    simp only [E_in, E_cross, Finset.mem_map, Finset.mem_univ, true_and, embS, embCross,
      Function.Embedding.coeFn_mk] at hin hcr
    rcases hin with ⟨e₁, _, rfl⟩
    rcases hcr with ⟨⟨i, z⟩, heq⟩
    induction e₁ using Sym2.ind with | _ x y =>
    rcases ((by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) i) with rfl | rfl
    · change s(u, z.1) = s(x.1, y.1) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact huS (h.symm ▸ x.2)
      · exact huS (h.symm ▸ y.2)
    · change s(v, z.1) = s(x.1, y.1) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hvS (h.symm ▸ x.2)
      · exact hvS (h.symm ▸ y.2)
  have hd_out_rest : Disjoint E_out (E_in ∪ E_cross) := by
    refine Finset.disjoint_left.mpr fun e hout hrest ↦ ?_
    simp only [E_out, E_in, E_cross, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      embSc, embS, embCross, Function.Embedding.coeFn_mk] at hout hrest
    rcases hout with ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with | _ x y =>
    rcases hrest with ⟨e₁, _, heq⟩ | ⟨⟨i, z⟩, heq⟩
    · induction e₁ using Sym2.ind with | _ p q =>
      change s(p.1, q.1) = s(x.1, y.1) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact x.2 (h ▸ p.2)
      · exact y.2 (h ▸ p.2)
    · rcases ((by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) i) with rfl | rfl
      · change s(u, z.1) = s(x.1, y.1) at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact y.2 (h ▸ z.2)
        · exact x.2 (h ▸ z.2)
      · change s(v, z.1) = s(x.1, y.1) at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact y.2 (h ▸ z.2)
        · exact x.2 (h ▸ z.2)
  let _ : DecidableRel (pathGraph S.ncard).Adj := Classical.decRel _
  have hiso_card : (G.induce S).edgeFinset.card = (pathGraph S.ncard).edgeFinset.card := by
    refine (Finset.card_bij (fun e _ ↦ Sym2.map e_iso e) ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      exact (G.induce S).mem_edgeFinset.mpr ((G.induce S).mem_edgeSet.mpr
        (e_iso.map_rel_iff.mpr
          ((pathGraph S.ncard).mem_edgeSet.mp ((pathGraph S.ncard).mem_edgeFinset.mp he))))
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective e_iso.injective h
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨s(e_iso.symm a, e_iso.symm b), ?_, ?_⟩
      · exact (pathGraph S.ncard).mem_edgeFinset.mpr ((pathGraph S.ncard).mem_edgeSet.mpr
          (e_iso.symm.map_rel_iff.mpr
            ((G.induce S).mem_edgeSet.mp ((G.induce S).mem_edgeFinset.mp he))))
      · change s(e_iso (e_iso.symm a), e_iso (e_iso.symm b)) = s(a, b)
        rw [e_iso.apply_symm_apply, e_iso.apply_symm_apply]
  have hc_in : E_in.card = S.ncard - 1 := by
    rw [Finset.card_map, hiso_card, ← Set.ncard_coe_finset, (pathGraph S.ncard).coe_edgeFinset,
      ncard_edgeSet_pathGraph_local hm1]
  have hc_out : E_out.card = (G.induce Sᶜ).edgeSet.ncard := by
    rw [Finset.card_map, ← Set.ncard_coe_finset, (G.induce Sᶜ).coe_edgeFinset]
  have hc_cross : E_cross.card = 2 * S.ncard := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨hm1, hm4, ?_⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hpart,
    Finset.card_union_of_disjoint hd_out_rest, Finset.card_union_of_disjoint hd_in_cross,
    hc_out, hc_in, hc_cross]
  omega

end ApexDominatedPath

end Papers.arxiv_2604_25829
