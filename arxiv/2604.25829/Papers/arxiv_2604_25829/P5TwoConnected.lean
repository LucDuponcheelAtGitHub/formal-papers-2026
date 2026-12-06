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

public import Papers.arxiv_2604_25829.P5ApexPath

/-!
# Separating-Pair Reduction (`two_cut_exists_apex_path_subset`) for `Theorem \ref{P_5}`

Formalizes the 2-connected separating-pair analysis (`main.tex:1220-1236`) used in the proof of
**Theorem 1.4 (`\label{P_5}`)** of `arXiv:2604.25829` under standard Lean axioms:

* `two_cut_exists_apex_path_subset` (`main.tex:1220-1236`): in any 2-connected
  $P_5^{\mathrm{ind}}$-free topologically planar graph on `13 ≤ Nat.card V` vertices with minimum
  degree `≥ 3` and an adjacent separating pair `{x, y}`, there exists a nonempty connected subset
  `S` (`3 ≤ (Sᶜ).ncard`) completely joined to an adjacent pair `u - v` outside `S` and having no
  other external neighbors.

## Main declarations

* `two_cut_exists_apex_path_subset`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1220–1236: `two_cut_exists_apex_path_subset`.

## Formalization notes

* Prose note (`main.tex:1230`): when `|Y| = 1` (`Y = {y₁}`) and `G'[C]` has two path components
  `K₁, K₂` with `|K₁| + |K₂| ≥ 5`, `main.tex:1230` states that if `K₁ ≅ P_3`, `y₁`'s neighbor `c₁`
  must be an endpoint of `K₁`; if instead `c₁` is the middle vertex of `P_3`, `|K₂| ≥ 2` gives an
  induced $P_5$ `p₁ - c₁ - y₁ - c₂ - q₁` across both components (`two_cut_exists_apex_path_subset`
  handles all `|K₁| = 4`, `|K₂| = 4`, and `2 ≤ |K₁|, |K₂| ≤ 3` cases uniformly).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section TwoCutApexSubset

variable {V : Type*}

private lemma pathFour_start_indPathThree (i : Fin 4) :
    ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧
      (pathGraph 4).Adj i j ∧ (pathGraph 4).Adj j k ∧ ¬ (pathGraph 4).Adj i k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma two_cut_side_analysis {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 2)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    [Fintype V] [DecidableRel G.Adj] (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    {X : Set V} {x y : V} (hX_eq : X = {x, y}) (hxy : G.Adj x y)
    (hnc : ¬ (G.induce Xᶜ).Connected)
    (H₁ : (G.induce Xᶜ).ConnectedComponent)
    (hH1_ge6 : 6 ≤ (cutCompSet G X H₁).ncard)
    (hx_all : ∀ z ∈ cutCompSet G X H₁, G.Adj x z)
    (hY_ne : ({z ∈ cutCompSet G X H₁ | ¬ G.Adj y z}).Nonempty) :
    ∃ (S : Set V) (u v : V),
      S.Nonempty ∧ (G.induce S).Connected ∧ 3 ≤ (Sᶜ : Set V).ncard ∧
      u ∉ S ∧ v ∉ S ∧ G.Adj u v ∧
      (∀ z ∈ S, G.Adj u z ∧ G.Adj v z) ∧
      (∀ ⦃z w : V⦄, z ∈ S → w ∉ S → G.Adj z w → w = u ∨ w = v) := by
  classical
  have hX : X.ncard = 2 := hX_eq ▸ Set.ncard_pair hxy.ne
  have hx_in_X : x ∈ X := hX_eq ▸ Or.inl rfl
  have hy_in_X : y ∈ X := hX_eq ▸ Or.inr rfl
  let S₁ := cutCompSet G X H₁
  let Y : Set V := {z ∈ S₁ | ¬ G.Adj y z}
  let C : Set V := {z ∈ S₁ | G.Adj y z}
  have hYC_disj : Disjoint Y C := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hYC_u : Y ∪ C = S₁ := by
    ext z; simp only [Set.mem_union]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hz ↦ if hy : G.Adj y z then Or.inr ⟨hz, hy⟩ else Or.inl ⟨hz, hy⟩⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨w, hwH₁, hyw⟩ :=
      obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H₁ hy_in_X
    exact ⟨w.1, ⟨w.2, hwH₁⟩, hyw⟩
  have hY_closed_out : ∀ {z w : V}, z ∈ Y → G.Adj z w → w = x ∨ w ∈ C ∨ w ∈ Y :=
    fun {z w} hz hzw ↦ by
      by_cases hwX : w ∈ X
      · rw [hX_eq] at hwX
        rcases hwX with rfl | rfl
        · exact Or.inl rfl
        · exact (hz.2 hzw.symm).elim
      · have hwS₁ : w ∈ S₁ := mem_cutCompSet_of_adj hz.1 hwX hzw
        by_cases hyw : G.Adj y w
        · exact Or.inr (Or.inl ⟨hwS₁, hyw⟩)
        · exact Or.inr (Or.inr ⟨hwS₁, hyw⟩)
  have hYC_deg_pos : ∀ z ∈ Y, (G.neighborSet z ∩ C).Nonempty := fun z hz ↦ by
    obtain ⟨d, hd1, p, hp0, hpd, hpS₁, hp_int, _, _⟩ :=
      exists_induced_path_between_sets (A := C) (B := {z}) (cutCompSet_connected G X H₁)
        (fun _ h ↦ h.1) (Set.singleton_subset_iff.mpr hz.1) hC_ne ⟨z, rfl⟩
        (Set.disjoint_singleton_right.mpr fun hC ↦ hz.2 hC.2)
    have hpd_eq : p ⟨d, Nat.lt_succ_self d⟩ = z := Set.mem_singleton_iff.mp hpd
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hadj01 : G.Adj (p 0) z := hpd_eq ▸ p.map_rel_iff.mpr (by decide)
      exact ⟨p 0, hadj01.symm, hp0⟩
    · exfalso
      have hd2 : 2 ≤ d := by omega
      let p₀ := p ⟨0, by omega⟩
      let p₁ := p ⟨1, by omega⟩
      let p₂ := p ⟨2, by omega⟩
      have hp01 : G.Adj p₀ p₁ := p.map_rel_iff.mpr (by rw [pathGraph_adj]; left; rfl)
      have hp12 : G.Adj p₁ p₂ := p.map_rel_iff.mpr (by rw [pathGraph_adj]; left; rfl)
      have hnp02 : ¬ G.Adj p₀ p₂ := fun h ↦ by
        have hadj := p.map_rel_iff.mp h; rw [pathGraph_adj] at hadj; dsimp only at hadj; omega
      have hny1 : ¬ G.Adj y p₁ := fun h ↦
        (hp_int ⟨1, by omega⟩ Nat.zero_lt_one (show 1 < d by omega)).1 ⟨hpS₁ _, h⟩
      have hny2 : ¬ G.Adj y p₂ := by
        by_cases hd_eq2 : d = 2
        · have hp2_z : p₂ = z :=
            (congrArg p (Fin.ext hd_eq2.symm)).trans hpd_eq
          rw [hp2_z]; exact hz.2
        · exact fun h ↦
            (hp_int ⟨2, by omega⟩ (Nat.zero_lt_succ 1) (show 2 < d by omega)).1 ⟨hpS₁ _, h⟩
      exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H₁ hy_in_X
        (mkHasInducedPathFour hy_in_X (hpS₁ _) (hpS₁ _) (hpS₁ _)
          hp0.2 hp01 hp12
          (fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp [p₀, p₂] at this; omega)
          hny1 hny2 hnp02)
  have hYC_deg_le2 : ∀ z ∈ Y, (G.neighborSet z ∩ C).ncard ≤ 2 := fun z hz ↦ by
    by_contra hgt
    obtain ⟨T, hTS, hT3⟩ :=
      Set.exists_subset_card_eq (show 3 ≤ (G.neighborSet z ∩ C).ncard by omega)
    obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, rfl⟩ := Set.ncard_eq_three.mp hT3
    have h1 := hTS (show c₁ ∈ _ by simp)
    have h2 := hTS (show c₂ ∈ _ by simp)
    have h3 := hTS (show c₃ ∈ _ by simp)
    exact not_k33_singletons hpl (u₀ := x) (u₁ := y) (u₂ := z)
      (v₀ := c₁) (v₁ := c₂) (v₂ := c₃)
      hxy.ne (fun h ↦ hz.1.1 (h ▸ hx_in_X))
      (fun h ↦ hz.1.1 (h ▸ hy_in_X)) hc12 hc13 hc23
      (hx_all c₁ h1.2.1) (hx_all c₂ h2.2.1) (hx_all c₃ h3.2.1)
      h1.2.2 h2.2.2 h3.2.2 h1.1 h2.1 h3.1
  have hY_ge1 : 1 ≤ Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr hY_ne
  by_cases hY1 : Y.ncard = 1
  · exfalso
    obtain ⟨y₁, hy₁_eq⟩ := Set.ncard_eq_one.mp hY1
    have hy₁Y : y₁ ∈ Y := hy₁_eq ▸ Set.mem_singleton y₁
    have hN_sub : G.neighborSet y₁ ⊆ insert x (G.neighborSet y₁ ∩ C) := fun w hw ↦ by
      rcases hY_closed_out hy₁Y hw with rfl | hwC | hwY
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, hwC⟩
      · exact (G.loopless.irrefl y₁ ((Set.mem_singleton_iff.mp (hy₁_eq ▸ hwY)) ▸ hw)).elim
    have hN_ncard : 3 ≤ (G.neighborSet y₁).ncard := by
      have : G.neighborSet y₁ = ↑(G.neighborFinset y₁) := by ext w; simp
      rw [this, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
      exact hdeg3 y₁
    have hNC_eq2 : (G.neighborSet y₁ ∩ C).ncard = 2 := by
      have hle := hYC_deg_le2 y₁ hy₁Y
      have hins : (G.neighborSet y₁).ncard ≤ 1 + (G.neighborSet y₁ ∩ C).ncard := by
        calc (G.neighborSet y₁).ncard
          _ ≤ (insert x (G.neighborSet y₁ ∩ C)).ncard :=
              Set.ncard_le_ncard hN_sub (Set.toFinite _)
          _ ≤ (G.neighborSet y₁ ∩ C).ncard + 1 := Set.ncard_insert_le _ _
          _ = 1 + (G.neighborSet y₁ ∩ C).ncard := Nat.add_comm _ _
      omega
    obtain ⟨c₁, c₂, hc12, hNC⟩ := Set.ncard_eq_two.mp hNC_eq2
    have hc₁_mem : c₁ ∈ G.neighborSet y₁ ∩ C := hNC ▸ by simp
    have hc₂_mem : c₂ ∈ G.neighborSet y₁ ∩ C := hNC ▸ by simp
    have hy₁C_iff : ∀ c ∈ C, G.Adj y₁ c → c = c₁ ∨ c = c₂ := fun c hc hadj ↦ by
      have hm : c ∈ ({c₁, c₂} : Set V) := hNC ▸ ⟨hadj, hc⟩
      simpa using hm
    have hC_ge5 : 5 ≤ C.ncard := by
      have hsum := Set.ncard_union_eq hYC_disj (Set.toFinite Y) (Set.toFinite C)
      rw [hYC_u, hY1] at hsum
      dsimp only [S₁] at hsum
      omega
    let K₁ := (G.induce C).connectedComponentMk ⟨c₁, hc₁_mem.2⟩
    let K₂ := (G.induce C).connectedComponentMk ⟨c₂, hc₂_mem.2⟩
    let C₁ := indCompSet G C K₁
    let C₂ := indCompSet G C K₂
    have hc₁C₁ : c₁ ∈ C₁ := ⟨hc₁_mem.2, rfl⟩
    have hc₂C₂ : c₂ ∈ C₂ := ⟨hc₂_mem.2, rfl⟩
    have hC_part : C = C₁ ∪ C₂ := by
      ext z
      refine ⟨fun hzC ↦ ?_, fun h ↦ h.elim (fun hz ↦ hz.1) (fun hz ↦ hz.1)⟩
      let Kz := (G.induce C).connectedComponentMk ⟨z, hzC⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      let Cz := indCompSet G C Kz
      have hzCz : z ∈ Cz := ⟨hzC, rfl⟩
      have hc₁_not : c₁ ∉ Cz := fun ⟨_, h⟩ ↦ hnot.1 ⟨hzC, h.symm⟩
      have hc₂_not : c₂ ∉ Cz := fun ⟨_, h⟩ ↦ hnot.2 ⟨hzC, h.symm⟩
      obtain ⟨p⟩ := (cutCompSet_connected G X H₁).preconnected
        ⟨z, hzC.1⟩ ⟨c₁, hc₁_mem.2.1⟩
      have hstay : ∀ {a b : ↥S₁}, (G.induce S₁).Walk a b → a.1 ∈ Cz → b.1 ∈ Cz := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons p₁ p₂ _ hp₁₂ _ ih =>
          intro hp₁Cz
          refine ih ?_
          have hadj := induce_adj.mp hp₁₂
          have hp₂_YC : p₂.1 ∈ Y ∪ C := hYC_u.symm ▸ (p₂.2 : p₂.1 ∈ S₁)
          rcases hp₂_YC with hp₂Y | hp₂C
          · have hp₂_eq : p₂.1 = y₁ := Set.mem_singleton_iff.mp (hy₁_eq ▸ hp₂Y)
            subst hp₂_eq
            rcases hy₁C_iff p₁.1 hp₁Cz.1 hadj.symm with h1 | h2
            · exact (hc₁_not (h1 ▸ hp₁Cz)).elim
            · exact (hc₂_not (h2 ▸ hp₁Cz)).elim
          · exact indCompSet_closed_in hp₁Cz hp₂C hadj
      exact hc₁_not (hstay p hzCz)
    obtain ⟨⟨e₁⟩, hC₁_le4⟩ := apex_dominated_iso_pathGraph_and_le_four hpl hfree ⟨c₁, hc₁C₁⟩
      (indCompSet_connected G C K₁)
      (fun h ↦ h.1.1.1 hx_in_X) (fun h ↦ h.1.1.1 hy_in_X) hxy
      (fun z hz ↦ ⟨hx_all z hz.1.1, hz.1.2⟩)
    obtain ⟨⟨e₂⟩, hC₂_le4⟩ := apex_dominated_iso_pathGraph_and_le_four hpl hfree ⟨c₂, hc₂C₂⟩
      (indCompSet_connected G C K₂)
      (fun h ↦ h.1.1.1 hx_in_X) (fun h ↦ h.1.1.1 hy_in_X) hxy
      (fun z hz ↦ ⟨hx_all z hz.1.1, hz.1.2⟩)
    have hK_ne : K₁ ≠ K₂ := fun heq ↦ by
      have hsub : C = C₁ := by
        rw [hC_part]; change C₁ ∪ indCompSet G C K₂ = C₁; rw [← heq]; simp [C₁]
      rw [hsub] at hC_ge5; omega
    have hC12_disj : Disjoint C₁ C₂ := disjoint_indCompSet_of_ne hK_ne
    have hC12_sum : C₁.ncard + C₂.ncard = C.ncard := by
      rw [hC_part, Set.ncard_union_eq hC12_disj (Set.toFinite _) (Set.toFinite _)]
    have hpath4_absurd : ∀ {K_a K_b : (G.induce C).ConnectedComponent} {ca cb : V},
        K_a ≠ K_b → (indCompSet G C K_a).ncard = 4 →
        ca ∈ indCompSet G C K_a → cb ∈ indCompSet G C K_b →
        (∀ w, (w = c₁ ∨ w = c₂) → w = ca ∨ w = cb) →
        G.Adj y₁ ca → G.Adj y₁ cb → False := by
      intro K_a K_b ca cb hKne hcard4 hca hcb hcab_iff hyca hycb
      obtain ⟨⟨ea⟩, _⟩ := apex_dominated_iso_pathGraph_and_le_four hpl hfree ⟨ca, hca⟩
        (indCompSet_connected G C K_a)
        (fun h ↦ h.1.1.1 hx_in_X) (fun h ↦ h.1.1.1 hy_in_X) hxy
        (fun z hz ↦ ⟨hx_all z hz.1.1, hz.1.2⟩)
      let ea4 : pathGraph 4 ≃g G.induce (indCompSet G C K_a) := hcard4 ▸ ea
      let ia : Fin 4 := ea4.symm ⟨ca, hca⟩
      obtain ⟨ja, ka, hji, hki, _, hij_a, hjk_a, hnik_a⟩ := pathFour_start_indPathThree ia
      let p₁ := (ea4 ja).1
      let p₂ := (ea4 ka).1
      have hp₁_mem : p₁ ∈ indCompSet G C K_a := (ea4 ja).2
      have hp₂_mem : p₂ ∈ indCompSet G C K_a := (ea4 ka).2
      have hca_eq : (ea4 ia).1 = ca := congrArg Subtype.val (ea4.apply_symm_apply ⟨ca, hca⟩)
      have hcp₁ : G.Adj ca p₁ := by
        rw [← hca_eq]; exact induce_adj.mp (ea4.map_rel_iff.mpr hij_a)
      have hp₁p₂ : G.Adj p₁ p₂ := induce_adj.mp (ea4.map_rel_iff.mpr hjk_a)
      have hncp₂ : ¬ G.Adj ca p₂ := fun h ↦ by
        rw [← hca_eq] at h
        exact hnik_a (ea4.map_rel_iff.mp (induce_adj.mpr h))
      have hp₁_ne_ca : p₁ ≠ ca := fun h ↦
        hji (ea4.injective (Subtype.ext (h.trans hca_eq.symm)))
      have hp₂_ne_ca : p₂ ≠ ca := fun h ↦
        hki (ea4.injective (Subtype.ext (h.trans hca_eq.symm)))
      have hp₁_ne_cb : p₁ ≠ cb := fun h ↦
        Set.disjoint_left.mp (disjoint_indCompSet_of_ne hKne) hp₁_mem (h ▸ hcb)
      have hp₂_ne_cb : p₂ ≠ cb := fun h ↦
        Set.disjoint_left.mp (disjoint_indCompSet_of_ne hKne) hp₂_mem (h ▸ hcb)
      have hny₁p₁ : ¬ G.Adj y₁ p₁ := fun h ↦
        (hcab_iff p₁ (hy₁C_iff p₁ hp₁_mem.1 h)).elim hp₁_ne_ca hp₁_ne_cb
      have hny₁p₂ : ¬ G.Adj y₁ p₂ := fun h ↦
        (hcab_iff p₂ (hy₁C_iff p₂ hp₂_mem.1 h)).elim hp₂_ne_ca hp₂_ne_cb
      exact mkInducedP5Absurd hfree hycb.symm hyca hcp₁ hp₁p₂
        (fun h ↦ Set.disjoint_left.mp (disjoint_indCompSet_of_ne hKne.symm) hcb (h ▸ hca))
        hp₁_ne_cb.symm hp₂_ne_cb.symm
        (fun h ↦ hy₁Y.2 (h ▸ hp₁_mem.1.2))
        (fun h ↦ hy₁Y.2 (h ▸ hp₂_mem.1.2))
        hp₂_ne_ca.symm
        (not_adj_indCompSet_of_ne hKne.symm hcb hca)
        (not_adj_indCompSet_of_ne hKne.symm hcb hp₁_mem)
        (not_adj_indCompSet_of_ne hKne.symm hcb hp₂_mem)
        hny₁p₁ hny₁p₂ hncp₂
    by_cases hC₁_4 : C₁.ncard = 4
    · exact hpath4_absurd hK_ne hC₁_4 hc₁C₁ hc₂C₂ (fun _ ↦ id) hc₁_mem.1 hc₂_mem.1
    · by_cases hC₂_4 : C₂.ncard = 4
      · exact hpath4_absurd hK_ne.symm hC₂_4 hc₂C₂ hc₁C₁ (fun _ ↦ Or.symm) hc₂_mem.1 hc₁_mem.1
      · obtain ⟨p₁, hp₁C₁, hp₁_ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < C₁.ncard) c₁
        obtain ⟨q₁, hq₁C₂, hq₁_ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < C₂.ncard) c₂
        obtain ⟨w₁⟩ := (indCompSet_connected G C K₁).preconnected ⟨c₁, hc₁C₁⟩ ⟨p₁, hp₁C₁⟩
        obtain ⟨w₂⟩ := (indCompSet_connected G C K₂).preconnected ⟨c₂, hc₂C₂⟩ ⟨q₁, hq₁C₂⟩
        have hex_nb₁ : ∃ a ∈ C₁, G.Adj c₁ a := by
          cases w₁ with
          | nil => exact (hp₁_ne rfl).elim
          | @cons _ a _ ha _ => exact ⟨a.1, a.2, induce_adj.mp ha⟩
        have hex_nb₂ : ∃ b ∈ C₂, G.Adj c₂ b := by
          cases w₂ with
          | nil => exact (hq₁_ne rfl).elim
          | @cons _ b _ hb _ => exact ⟨b.1, b.2, induce_adj.mp hb⟩
        obtain ⟨a, haC₁, hc₁a⟩ := hex_nb₁
        obtain ⟨b, hbC₂, hc₂b⟩ := hex_nb₂
        have hny₁a : ¬ G.Adj y₁ a := fun h ↦ by
          rcases hy₁C_iff a haC₁.1 h with rfl | rfl
          · exact hc₁a.ne rfl
          · exact Set.disjoint_left.mp hC12_disj haC₁ hc₂C₂
        have hny₁b : ¬ G.Adj y₁ b := fun h ↦ by
          rcases hy₁C_iff b hbC₂.1 h with rfl | rfl
          · exact Set.disjoint_left.mp hC12_disj hc₁C₁ hbC₂
          · exact hc₂b.ne rfl
        exact mkInducedP5Absurd hfree hc₁a.symm hc₁_mem.1.symm hc₂_mem.1 hc₂b
          (fun h ↦ hy₁Y.2 (h ▸ haC₁.1.2))
          (fun h ↦ Set.disjoint_left.mp hC12_disj haC₁ (h ▸ hc₂C₂))
          (fun h ↦ Set.disjoint_left.mp hC12_disj haC₁ (h ▸ hbC₂))
          hc12
          (fun h ↦ Set.disjoint_left.mp hC12_disj hc₁C₁ (h ▸ hbC₂))
          (fun h ↦ hy₁Y.2 (h ▸ hbC₂.1.2))
          (fun h ↦ hny₁a h.symm)
          (not_adj_indCompSet_of_ne hK_ne haC₁ hc₂C₂)
          (not_adj_indCompSet_of_ne hK_ne haC₁ hbC₂)
          (not_adj_indCompSet_of_ne hK_ne hc₁C₁ hc₂C₂)
          (not_adj_indCompSet_of_ne hK_ne hc₁C₁ hbC₂)
          hny₁b
  · have hY2 : 2 ≤ Y.ncard := by omega
    by_cases hex_deg2 : ∃ y₁ ∈ Y, 2 ≤ (G.neighborSet y₁ ∩ C).ncard
    · obtain ⟨y₁, hy₁Y, hd_ge2⟩ := hex_deg2
      have hd_eq2 : (G.neighborSet y₁ ∩ C).ncard = 2 :=
        le_antisymm (hYC_deg_le2 y₁ hy₁Y) hd_ge2
      obtain ⟨c₁, c₂, hc12, hNC₁⟩ := Set.ncard_eq_two.mp hd_eq2
      have hc₁_mem : c₁ ∈ G.neighborSet y₁ ∩ C := hNC₁ ▸ by simp
      have hc₂_mem : c₂ ∈ G.neighborSet y₁ ∩ C := hNC₁ ▸ by simp
      have hy₁_noY : ∀ z ∈ Y, ¬ G.Adj y₁ z := fun z hzY hadj ↦ by
        by_cases hzc₁ : G.Adj c₁ z
        · by_cases hzc₂ : G.Adj c₂ z
          · exact not_k33_singletons hpl (u₀ := x) (u₁ := c₁) (u₂ := c₂)
              (v₀ := y) (v₁ := y₁) (v₂ := z)
              (fun h ↦ hc₁_mem.2.1.1 (h ▸ hx_in_X))
              (fun h ↦ hc₂_mem.2.1.1 (h ▸ hx_in_X)) hc12
              (fun h ↦ hy₁Y.1.1 (h ▸ hy_in_X)) (fun h ↦ hzY.1.1 (h ▸ hy_in_X)) hadj.ne
              hxy (hx_all y₁ hy₁Y.1) (hx_all z hzY.1)
              hc₁_mem.2.2.symm hc₁_mem.1.symm hzc₁
              hc₂_mem.2.2.symm hc₂_mem.1.symm hzc₂
          · exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H₁ hy_in_X
              (mkHasInducedPathFour hy_in_X hc₂_mem.2.1 hy₁Y.1 hzY.1
                hc₂_mem.2.2 hc₂_mem.1.symm hadj (fun h ↦ hzY.2 (h ▸ hc₂_mem.2.2))
                hy₁Y.2 hzY.2 hzc₂)
        · exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H₁ hy_in_X
            (mkHasInducedPathFour hy_in_X hc₁_mem.2.1 hy₁Y.1 hzY.1
              hc₁_mem.2.2 hc₁_mem.1.symm hadj (fun h ↦ hzY.2 (h ▸ hc₁_mem.2.2))
              hy₁Y.2 hzY.2 hzc₁)
      have hz_sub_12 : ∀ z ∈ Y \ {y₁}, G.neighborSet z ∩ C ⊆ {c₁, c₂} := by
        intro z ⟨hzY, hzy₁⟩ c₃ ⟨hzc₃, hc₃C⟩
        by_contra hnot12
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot12
        have hny₁c₃ : ¬ G.Adj y₁ c₃ := fun h ↦ by
          have hm : c₃ ∈ ({c₁, c₂} : Set V) := hNC₁ ▸ ⟨h, hc₃C⟩
          exact (Set.mem_insert_iff.mp hm).elim hnot12.1 hnot12.2
        have hnot_both : ¬ ((G.Adj c₁ z ∨ G.Adj c₁ c₃) ∧ (G.Adj c₂ z ∨ G.Adj c₂ c₃)) := by
          rintro ⟨hc₁_or, hc₂_or⟩
          exact not_k33_three_sing_vs_conn hpl
            (u₀ := x) (u₁ := c₁) (u₂ := c₂)
            (R₀ := {y}) (R₁ := {y₁}) (R₂ := {z, c₃})
            (fun h ↦ hc₁_mem.2.1.1 (h ▸ hx_in_X))
            (fun h ↦ hc₂_mem.2.1.1 (h ▸ hx_in_X)) hc12
            ⟨y, rfl⟩ ⟨y₁, rfl⟩ ⟨z, Or.inl rfl⟩
            (singleton_connected G y) (singleton_connected G y₁) (pair_connected hzc₃)
            (Set.disjoint_singleton.mpr fun h ↦ hy₁Y.1.1 (h ▸ hy_in_X))
            (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
              rw [Set.mem_singleton_iff] at hw1; subst hw1
              rcases hw2 with rfl | rfl
              · exact hzY.1.1 hy_in_X
              · exact hc₃C.1.1 hy_in_X)
            (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
              rw [Set.mem_singleton_iff] at hw1; subst hw1
              rcases hw2 with hwz | rfl
              · exact hzy₁ hwz.symm
              · exact hy₁Y.2 hc₃C.2)
            (fun r hr ↦ by
              rcases hr with (rfl | rfl) | (rfl | rfl)
              · exact ⟨hxy.ne.symm, fun h ↦ hc₁_mem.2.1.1 (h ▸ hy_in_X),
                  fun h ↦ hc₂_mem.2.1.1 (h ▸ hy_in_X)⟩
              · exact ⟨fun h ↦ hy₁Y.1.1 (h ▸ hx_in_X), fun h ↦ hy₁Y.2 (h ▸ hc₁_mem.2.2),
                  fun h ↦ hy₁Y.2 (h ▸ hc₂_mem.2.2)⟩
              · exact ⟨fun h ↦ hzY.1.1 (h ▸ hx_in_X), fun h ↦ hzY.2 (h ▸ hc₁_mem.2.2),
                  fun h ↦ hzY.2 (h ▸ hc₂_mem.2.2)⟩
              · exact ⟨fun h ↦ hc₃C.1.1 (h ▸ hx_in_X), hnot12.1, hnot12.2⟩)
            ⟨y, rfl, hxy⟩ ⟨y₁, rfl, hx_all y₁ hy₁Y.1⟩ ⟨z, Or.inl rfl, hx_all z hzY.1⟩
            ⟨y, rfl, hc₁_mem.2.2.symm⟩ ⟨y₁, rfl, hc₁_mem.1.symm⟩
            (hc₁_or.elim (fun h ↦ ⟨z, Or.inl rfl, h⟩) (fun h ↦ ⟨c₃, Or.inr rfl, h⟩))
            ⟨y, rfl, hc₂_mem.2.2.symm⟩ ⟨y₁, rfl, hc₂_mem.1.symm⟩
            (hc₂_or.elim (fun h ↦ ⟨z, Or.inl rfl, h⟩) (fun h ↦ ⟨c₃, Or.inr rfl, h⟩))
        have hp5_of : ∀ {ca : V}, ca ∈ G.neighborSet y₁ ∩ C → ca ≠ c₃ →
            ¬ G.Adj ca z → ¬ G.Adj ca c₃ → False := fun {ca} hca hca_ne hncaz hncac₃ ↦
          mkInducedP5Absurd hfree hzc₃ hc₃C.2.symm hca.2.2 hca.1.symm
            (fun h ↦ hzY.1.1 (h ▸ hy_in_X))
            (fun h ↦ hzY.2 (h ▸ hca.2.2))
            hzy₁
            hca_ne.symm
            (fun h ↦ hy₁Y.2 (h.symm ▸ hc₃C.2))
            (fun h ↦ hy₁Y.1.1 (h.symm ▸ hy_in_X))
            (fun h ↦ hzY.2 h.symm)
            (fun h ↦ hncaz h.symm)
            (fun h ↦ hy₁_noY z hzY h.symm)
            (fun h ↦ hncac₃ h.symm)
            (fun h ↦ hny₁c₃ h.symm)
            hy₁Y.2
        by_cases hc₁_or : G.Adj c₁ z ∨ G.Adj c₁ c₃
        · have hc₂_nor : ¬ G.Adj c₂ z ∧ ¬ G.Adj c₂ c₃ :=
            not_or.mp fun h2 ↦ hnot_both ⟨hc₁_or, h2⟩
          exact hp5_of hc₂_mem (Ne.symm hnot12.2) hc₂_nor.1 hc₂_nor.2
        · push Not at hc₁_or
          exact hp5_of hc₁_mem (Ne.symm hnot12.1) hc₁_or.1 hc₁_or.2
      have hz_not_both12 : ∀ z ∈ Y \ {y₁}, ¬ (G.Adj c₁ z ∧ G.Adj c₂ z) :=
        fun z ⟨hzY, hzy₁⟩ ⟨h1, h2⟩ ↦
          not_k33_singletons hpl (u₀ := x) (u₁ := c₁) (u₂ := c₂)
            (v₀ := y) (v₁ := y₁) (v₂ := z)
            (fun h ↦ hc₁_mem.2.1.1 (h ▸ hx_in_X))
            (fun h ↦ hc₂_mem.2.1.1 (h ▸ hx_in_X)) hc12
            (fun h ↦ hy₁Y.1.1 (h ▸ hy_in_X)) (fun h ↦ hzY.1.1 (h ▸ hy_in_X)) (Ne.symm hzy₁)
            hxy (hx_all y₁ hy₁Y.1) (hx_all z hzY.1)
            hc₁_mem.2.2.symm hc₁_mem.1.symm h1
            hc₂_mem.2.2.symm hc₂_mem.1.symm h2
      let Y₁ : Set V := {z ∈ Y \ {y₁} | G.Adj c₁ z}
      let Y₂ : Set V := {z ∈ Y \ {y₁} | G.Adj c₂ z}
      have hY_part : Y \ {y₁} = Y₁ ∪ Y₂ := by
        ext z
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        obtain ⟨c, hc⟩ := hYC_deg_pos z hz.1
        rcases hz_sub_12 z hz hc with rfl | rfl
        · exact Or.inl ⟨hz, hc.1.symm⟩
        · exact Or.inr ⟨hz, hc.1.symm⟩
      have hno_cross12 : ∀ z₁ ∈ Y₁, ∀ z₂ ∈ Y₂, ¬ G.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hadj ↦
        obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H₁ hy_in_X
          (mkHasInducedPathFour hy_in_X hc₁_mem.2.1 hz₁.1.1.1 hz₂.1.1.1
            hc₁_mem.2.2 hz₁.2 hadj (fun h ↦ hz₂.1.1.2 (h ▸ hc₁_mem.2.2))
            hz₁.1.1.2 hz₂.1.1.2
            (fun hc₁z₂ ↦ hz_not_both12 z₂ hz₂.1 ⟨hc₁z₂, hz₂.2⟩))
      have hY_rem_ne : (Y \ {y₁}).Nonempty := by
        obtain ⟨z, hzY, hzy₁⟩ := Set.exists_ne_of_one_lt_ncard hY2 y₁
        exact ⟨z, hzY, hzy₁⟩
      have hbranch : ∀ (Ya Yb : Set V) (ca cb : V),
          Ya.Nonempty → ca ∈ C → cb ∈ C →
          (∀ w, (w = c₁ ∨ w = c₂) → w = ca ∨ w = cb) →
          (∀ z ∈ Ya, z ∈ Y \ {y₁} ∧ G.Adj ca z ∧ ¬ G.Adj cb z) →
          (∀ z ∈ Y \ {y₁}, z ∈ Ya ∨ z ∈ Yb) →
          (∀ z₁ ∈ Ya, ∀ z₂ ∈ Yb, ¬ G.Adj z₁ z₂) →
          ∃ (S : Set V) (u v : V),
            S.Nonempty ∧ (G.induce S).Connected ∧ 3 ≤ (Sᶜ : Set V).ncard ∧
            u ∉ S ∧ v ∉ S ∧ G.Adj u v ∧
            (∀ z ∈ S, G.Adj u z ∧ G.Adj v z) ∧
            (∀ ⦃z w : V⦄, z ∈ S → w ∉ S → G.Adj z w → w = u ∨ w = v) := by
        intro Ya Yb ca cb ⟨z₀, hz₀⟩ hcaC _ hcab_iff hYa_prop hpart12 hnocross
        let K := (G.induce Ya).connectedComponentMk ⟨z₀, hz₀⟩
        let S := indCompSet G Ya K
        have hSc_ge3 : 3 ≤ (Sᶜ : Set V).ncard := by
          have hsub : ({x, y, y₁} : Set V) ⊆ Sᶜ := by
            rintro w (rfl | rfl | rfl) hwS
            · exact (hYa_prop _ hwS.1).1.1.1.1 hx_in_X
            · exact (hYa_prop _ hwS.1).1.1.1.1 hy_in_X
            · exact (hYa_prop _ hwS.1).1.2 rfl
          have hc3 : ({x, y, y₁} : Set V).ncard = 3 :=
            Set.ncard_eq_three.mpr ⟨x, y, y₁, hxy.ne,
              fun h ↦ hy₁Y.1.1 (h ▸ hx_in_X), fun h ↦ hy₁Y.1.1 (h ▸ hy_in_X), rfl⟩
          exact hc3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
        refine ⟨S, x, ca, indCompSet_nonempty G Ya K, indCompSet_connected G Ya K, hSc_ge3,
          fun h ↦ (hYa_prop _ h.1).1.1.1.1 hx_in_X,
          fun h ↦ (hYa_prop _ h.1).1.1.2 hcaC.2,
          hx_all ca hcaC.1,
          fun z hzS ↦ ⟨hx_all z (hYa_prop z hzS.1).1.1.1, (hYa_prop z hzS.1).2.1⟩,
          fun z w hzS hw_notS hzw ↦ ?_⟩
        obtain ⟨hzY', _, hncbz⟩ := hYa_prop z hzS.1
        rcases hY_closed_out hzY'.1 hzw with rfl | hwC | hwY
        · exact Or.inl rfl
        · rcases hcab_iff w (hz_sub_12 z hzY' ⟨hzw, hwC⟩) with rfl | rfl
          · exact Or.inr rfl
          · exact (hncbz hzw.symm).elim
        · have hwy₁ : w ≠ y₁ := fun h ↦ hy₁_noY z hzY'.1 (h ▸ hzw.symm)
          rcases hpart12 w ⟨hwY, hwy₁⟩ with hwYa | hwYb
          · exact (hw_notS (indCompSet_closed_in hzS hwYa hzw)).elim
          · exact (hnocross z hzS.1 w hwYb hzw).elim
      rw [hY_part] at hY_rem_ne
      rcases hY_rem_ne with ⟨z₀, hz₀ | hz₀⟩
      · exact hbranch Y₁ Y₂ c₁ c₂ ⟨z₀, hz₀⟩ hc₁_mem.2 hc₂_mem.2 (fun _ ↦ id)
          (fun z hz ↦ ⟨hz.1, hz.2, fun h2 ↦ hz_not_both12 z hz.1 ⟨hz.2, h2⟩⟩)
          (fun z hz ↦ (hY_part ▸ hz : z ∈ Y₁ ∪ Y₂))
          hno_cross12
      · exact hbranch Y₂ Y₁ c₂ c₁ ⟨z₀, hz₀⟩ hc₂_mem.2 hc₁_mem.2 (fun _ ↦ Or.symm)
          (fun z hz ↦ ⟨hz.1, hz.2, fun h1 ↦ hz_not_both12 z hz.1 ⟨h1, hz.2⟩⟩)
          (fun z hz ↦ (hY_part ▸ hz : z ∈ Y₁ ∪ Y₂).symm)
          (fun z₁ hz₁ z₂ hz₂ h ↦ hno_cross12 z₂ hz₂ z₁ hz₁ h.symm)
    · push Not at hex_deg2
      have hall_deg1 : ∀ z ∈ Y, (G.neighborSet z ∩ C).ncard = 1 := fun z hz ↦ by
        have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (hYC_deg_pos z hz)
        have hlt := hex_deg2 z hz
        omega
      obtain ⟨y₀, hy₀Y⟩ := hY_ne
      obtain ⟨c₀, hc₀_eq⟩ := Set.ncard_eq_one.mp (hall_deg1 y₀ hy₀Y)
      have hc₀_mem : c₀ ∈ G.neighborSet y₀ ∩ C := hc₀_eq ▸ Set.mem_singleton c₀
      let K := (G.induce Y).connectedComponentMk ⟨y₀, hy₀Y⟩
      let S := indCompSet G Y K
      have hsame_c : ∀ z ∈ S, G.neighborSet z ∩ C = {c₀} := by
        intro z ⟨hzY, hzK⟩
        obtain ⟨p⟩ := ConnectedComponent.exact hzK.symm
        have hwalk : ∀ {a b : ↥Y}, (G.induce Y).Walk a b →
            G.neighborSet a.1 ∩ C = {c₀} → G.neighborSet b.1 ∩ C = {c₀} := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons p₁ p₂ _ hp₁₂ _ ih =>
            intro hp₁_eq
            refine ih ?_
            obtain ⟨c', hc'_eq⟩ := Set.ncard_eq_one.mp (hall_deg1 p₂.1 p₂.2)
            by_cases hcc' : c' = c₀
            · exact hcc' ▸ hc'_eq
            · exfalso
              have hc₀_p₁ : c₀ ∈ G.neighborSet p₁.1 ∩ C := hp₁_eq ▸ Set.mem_singleton c₀
              have hnc₀_p₂ : ¬ G.Adj c₀ p₂.1 := fun h ↦
                hcc' (Set.mem_singleton_iff.mp (hc'_eq ▸ ⟨h.symm, hc₀_p₁.2⟩)).symm
              exact obs4_no_indPathFour_from_cut hfree hconn (by decide) hX hnc H₁ hy_in_X
                (mkHasInducedPathFour hy_in_X hc₀_p₁.2.1 p₁.2.1 p₂.2.1
                  hc₀_p₁.2.2 hc₀_p₁.1.symm (induce_adj.mp hp₁₂)
                  (fun h ↦ p₂.2.2 (h ▸ hc₀_p₁.2.2)) p₁.2.2 p₂.2.2 hnc₀_p₂)
        exact hwalk p hc₀_eq
      have hSc_ge3 : 3 ≤ (Sᶜ : Set V).ncard := by
        have hsub : ({x, y, c₀} : Set V) ⊆ Sᶜ := by
          rintro w (rfl | rfl | rfl) hwS
          · exact hwS.1.1.1 hx_in_X
          · exact hwS.1.1.1 hy_in_X
          · exact hwS.1.2 hc₀_mem.2.2
        have hc3 : ({x, y, c₀} : Set V).ncard = 3 :=
          Set.ncard_eq_three.mpr ⟨x, y, c₀, hxy.ne,
            fun h ↦ hc₀_mem.2.1.1 (h ▸ hx_in_X), fun h ↦ hc₀_mem.2.1.1 (h ▸ hy_in_X), rfl⟩
        exact hc3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      refine ⟨S, x, c₀, indCompSet_nonempty G Y K, indCompSet_connected G Y K, hSc_ge3,
        fun h ↦ h.1.1.1 hx_in_X, fun h ↦ h.1.2 hc₀_mem.2.2, hx_all c₀ hc₀_mem.2.1,
        fun z hzS ↦ ⟨hx_all z hzS.1.1,
          ((hsame_c z hzS).symm ▸ Set.mem_singleton c₀).1.symm⟩,
        fun z w hzS hw_notS hzw ↦ ?_⟩
      rcases hY_closed_out hzS.1 hzw with rfl | hwC | hwY
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_singleton_iff.mp (hsame_c z hzS ▸ ⟨hzw, hwC⟩))
      · exact (hw_notS (indCompSet_closed_in hzS hwY hzw)).elim

/-- In any 2-connected $P_5^{\mathrm{ind}}$-free topologically planar graph on `13 ≤ Nat.card V`
vertices with minimum degree `≥ 3` and an adjacent separating pair `{x, y}`, there exists an
apex-dominated induced path subset `S` with `3 ≤ (Sᶜ).ncard` (`main.tex:1220-1236`). -/
theorem two_cut_exists_apex_path_subset {G : SimpleGraph V}
    (hV13 : 13 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected 2)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    [Fintype V] [DecidableRel G.Adj] (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    {x y : V} (hxy : G.Adj x y) (hnc : ¬ (G.induce ({x, y} : Set V)ᶜ).Connected) :
    ∃ (S : Set V) (u v : V),
      S.Nonempty ∧ (G.induce S).Connected ∧ 3 ≤ (Sᶜ : Set V).ncard ∧
      u ∉ S ∧ v ∉ S ∧ G.Adj u v ∧
      (∀ z ∈ S, G.Adj u z ∧ G.Adj v z) ∧
      (∀ ⦃z w : V⦄, z ∈ S → w ∉ S → G.Adj z w → w = u ∨ w = v) := by
  classical
  let X : Set V := {x, y}
  have hX : X.ncard = 2 := Set.ncard_pair hxy.ne
  have hcomp_ge2 : ∀ H : (G.induce Xᶜ).ConnectedComponent, 2 ≤ (cutCompSet G X H).ncard :=
    fun H ↦ by
      obtain ⟨z₀, hz₀⟩ := cutCompSet_nonempty G X H
      have hN_sub : G.neighborSet z₀ ⊆ X ∪ (cutCompSet G X H \ {z₀}) := fun w hw ↦ by
        by_cases hwX : w ∈ X
        · exact Or.inl hwX
        · exact Or.inr ⟨mem_cutCompSet_of_adj hz₀ hwX hw, hw.ne.symm⟩
      have hN_ge3 : 3 ≤ (G.neighborSet z₀).ncard := by
        have : G.neighborSet z₀ = ↑(G.neighborFinset z₀) := by ext w; simp
        rw [this, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
        exact hdeg3 z₀
      have hle := Set.ncard_le_ncard hN_sub (Set.toFinite _)
      have hun := Set.ncard_union_le X (cutCompSet G X H \ {z₀})
      have hsdiff := Set.ncard_sdiff_singleton_add_one hz₀ (Set.toFinite _)
      omega
  by_cases hex_dom : ∃ H : (G.induce Xᶜ).ConnectedComponent,
      ∀ z ∈ cutCompSet G X H, G.Adj x z ∧ G.Adj y z
  · obtain ⟨H, hH_dom⟩ := hex_dom
    obtain ⟨H', hH'⟩ := exists_other_comp_of_not_connected hnc H
    let S := cutCompSet G X H
    have hSc_ge3 : 3 ≤ (Sᶜ : Set V).ncard := by
      have hsub : X ∪ cutCompSet G X H' ⊆ Sᶜ := by
        rintro w (hwX | hwH') hwS
        · exact hwS.1 hwX
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH') hwH' hwS
      have hun := Set.ncard_union_eq (disjoint_cut_cutCompSet G X H')
        (Set.toFinite _) (Set.toFinite _)
      have h2 := hcomp_ge2 H'
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    refine ⟨S, x, y, cutCompSet_nonempty G X H, cutCompSet_connected G X H, hSc_ge3,
      fun h ↦ h.1 (Or.inl rfl), fun h ↦ h.1 (Or.inr rfl), hxy, hH_dom,
      fun z w hzS hw_notS hzw ↦ ?_⟩
    by_cases hwX : w ∈ X
    · exact hwX
    · exact (hw_notS (mem_cutCompSet_of_adj hzS hwX hzw)).elim
  · push Not at hex_dom
    have hnonadj_unique : ∀ {v : V} (hvX : v ∈ X) {Ha Hb : (G.induce Xᶜ).ConnectedComponent},
        Ha ≠ Hb → (∃ z ∈ cutCompSet G X Ha, ¬ G.Adj v z) →
        ∀ w ∈ cutCompSet G X Hb, G.Adj v w := by
      intro v hvX Ha Hb hne ⟨za, hza, hnadj_a⟩ w hw
      by_contra hnadj_b
      have hp_a := obs6_exists_indPathThree_of_nonadj_component hfree hconn (by decide) hX hnc Ha
        hvX (u := ⟨za, hza.1⟩) hza.2 hnadj_a
      have hp_b := obs6_exists_indPathThree_of_nonadj_component hfree hconn (by decide) hX hnc Hb
        hvX (u := ⟨w, hw.1⟩) hw.2 hnadj_b
      exact obs5_not_indPathThree_both_components hfree hne hvX ⟨hp_a, hp_b⟩
    have hXc_ne : (Xᶜ : Set V).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      rw [hemp, Set.ncard_univ] at hX; omega
    let H₁ := (G.induce Xᶜ).connectedComponentMk ⟨hXc_ne.some, hXc_ne.some_mem⟩
    obtain ⟨H₂, hH₂⟩ := exists_other_comp_of_not_connected hnc H₁
    have hall_cc : ∀ H : (G.induce Xᶜ).ConnectedComponent, H = H₁ ∨ H = H₂ := fun H ↦ by
      by_contra hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, hnot₁⟩ := hex_dom H₁
      obtain ⟨z₂, hz₂, hnot₂⟩ := hex_dom H₂
      obtain ⟨z₃, hz₃, hnot₃⟩ := hex_dom H
      by_cases hxz₁ : G.Adj x z₁
      · have hyz₁ : ¬ G.Adj y z₁ := hnot₁ hxz₁
        have hy_H₂ : ∀ w ∈ cutCompSet G X H₂, G.Adj y w :=
          hnonadj_unique (Or.inr rfl) hH₂.symm ⟨z₁, hz₁, hyz₁⟩
        have hxz₂ : ¬ G.Adj x z₂ := fun hx2 ↦ hnot₂ hx2 (hy_H₂ z₂ hz₂)
        have hx_H₃ : ∀ w ∈ cutCompSet G X H, G.Adj x w :=
          hnonadj_unique (Or.inl rfl) hnot.2.symm ⟨z₂, hz₂, hxz₂⟩
        have hy_H₃ : ∀ w ∈ cutCompSet G X H, G.Adj y w :=
          hnonadj_unique (Or.inr rfl) hnot.1.symm ⟨z₁, hz₁, hyz₁⟩
        exact hnot₃ (hx_H₃ z₃ hz₃) (hy_H₃ z₃ hz₃)
      · have hx_H₂ : ∀ w ∈ cutCompSet G X H₂, G.Adj x w :=
          hnonadj_unique (Or.inl rfl) hH₂.symm ⟨z₁, hz₁, hxz₁⟩
        have hyz₂ : ¬ G.Adj y z₂ := hnot₂ (hx_H₂ z₂ hz₂)
        have hx_H₃ : ∀ w ∈ cutCompSet G X H, G.Adj x w :=
          hnonadj_unique (Or.inl rfl) hnot.1.symm ⟨z₁, hz₁, hxz₁⟩
        have hy_H₃ : ∀ w ∈ cutCompSet G X H, G.Adj y w :=
          hnonadj_unique (Or.inr rfl) hnot.2.symm ⟨z₂, hz₂, hyz₂⟩
        exact hnot₃ (hx_H₃ z₃ hz₃) (hy_H₃ z₃ hz₃)
    have hsum_V : 2 + (cutCompSet G X H₁).ncard + (cutCompSet G X H₂).ncard = Nat.card V := by
      have huniv : X ∪ cutCompSet G X H₁ ∪ cutCompSet G X H₂ = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
        by_cases hvX : v ∈ X
        · exact Or.inl (Or.inl hvX)
        · rcases hall_cc ((G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩) with h1 | h2
          · exact Or.inl (Or.inr ⟨hvX, h1⟩)
          · exact Or.inr ⟨hvX, h2⟩
      have hd1 := disjoint_cut_cutCompSet G X H₁
      have hd2 : Disjoint (X ∪ cutCompSet G X H₁) (cutCompSet G X H₂) :=
        Set.disjoint_union_left.mpr ⟨disjoint_cut_cutCompSet G X H₂,
          disjoint_cutCompSet_of_ne hH₂.symm⟩
      have hs := congrArg Set.ncard huniv
      rw [Set.ncard_univ, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _), hX] at hs
      exact hs
    have hrun_on : ∀ Ha Hb : (G.induce Xᶜ).ConnectedComponent,
        Ha ≠ Hb → 6 ≤ (cutCompSet G X Ha).ncard →
        ∃ (S : Set V) (u v : V),
          S.Nonempty ∧ (G.induce S).Connected ∧ 3 ≤ (Sᶜ : Set V).ncard ∧
          u ∉ S ∧ v ∉ S ∧ G.Adj u v ∧
          (∀ z ∈ S, G.Adj u z ∧ G.Adj v z) ∧
          (∀ ⦃z w : V⦄, z ∈ S → w ∉ S → G.Adj z w → w = u ∨ w = v) := by
      intro Ha Hb hne hge6
      obtain ⟨za, hza, hnota⟩ := hex_dom Ha
      obtain ⟨zb, hzb, hnotb⟩ := hex_dom Hb
      by_cases hxza : G.Adj x za
      · have hyza : ¬ G.Adj y za := hnota hxza
        have hy_Hb : ∀ w ∈ cutCompSet G X Hb, G.Adj y w :=
          hnonadj_unique (Or.inr rfl) hne ⟨za, hza, hyza⟩
        have hxzb : ¬ G.Adj x zb := fun hxb ↦ hnotb hxb (hy_Hb zb hzb)
        have hx_Ha : ∀ w ∈ cutCompSet G X Ha, G.Adj x w :=
          hnonadj_unique (Or.inl rfl) hne.symm ⟨zb, hzb, hxzb⟩
        exact two_cut_side_analysis hpl hconn hfree hdeg3 rfl hxy hnc Ha hge6 hx_Ha
          ⟨za, hza, hyza⟩
      · have hx_Hb : ∀ w ∈ cutCompSet G X Hb, G.Adj x w :=
          hnonadj_unique (Or.inl rfl) hne ⟨za, hza, hxza⟩
        have hyzb : ¬ G.Adj y zb := hnotb (hx_Hb zb hzb)
        have hy_Ha : ∀ w ∈ cutCompSet G X Ha, G.Adj y w :=
          hnonadj_unique (Or.inr rfl) hne.symm ⟨zb, hzb, hyzb⟩
        exact two_cut_side_analysis hpl hconn hfree hdeg3 (Set.pair_comm x y) hxy.symm hnc Ha
          hge6 hy_Ha ⟨za, hza, hxza⟩
    by_cases hH1_6 : 6 ≤ (cutCompSet G X H₁).ncard
    · exact hrun_on H₁ H₂ hH₂.symm hH1_6
    · exact hrun_on H₂ H₁ hH₂ (by omega)

end TwoCutApexSubset

end Papers.arxiv_2604_25829
